import Dots.Ordinal.Standard
import Foundation.FirstOrder.Syntax.Classical.Coding
import Mathlib.SetTheory.Cardinal.Regular

/-! # The proof-theoretic ordinal of ZF

Only arithmetic formulas with their displayed argument slots are allowed.
The recursive domain can be empty or finite. Strict linearity is external;
the internal ZF theorem asserts the minimum principle for the literal order.
No well-order certificate or set-theoretic interpretation is a user input. -/
namespace ZFOA

open FFL FirstOrder SetTheory
open scoped Ordinal Cardinal

/-- Fixed translation into the pure language of ZF, not a field of a presentation. -/
abbrev Literal.WO (L : Literal) : SetTheorySentence := (translate L).minimum

structure Presentation where
  literal : Literal
  admissible : Admissible literal
  proof : 𝗭𝗙 ⊢ literal.WO

namespace Presentation

variable (P : Presentation)

abbrev Point := P.literal.Point
abbrev rel := P.literal.rel

instance wellOrder : IsWellOrder P.Point P.rel :=
  Standard.sound P.literal P.admissible P.proof

noncomputable def orderType : Ordinal.{0} := Ordinal.type P.rel

theorem ext {P Q : Presentation} (h : P.literal = Q.literal) : P = Q := by
  cases P; cases Q; cases h; rfl

instance : Countable Presentation := by
  let f (P : Presentation) := (P.literal.δ, P.literal.φ)
  have inj : Function.Injective f := by
    intro P Q e
    apply ext
    exact congrArg₂ Literal.mk (congrArg Prod.fst e) (congrArg Prod.snd e)
  exact inj.countable

end Presentation

/-- Supremum of *actual* order types of recursively presented ZF-provable
orders. The index type is small, and the proof fields are propositions. -/
noncomputable def pto : Ordinal.{0} := ⨆ P : Presentation, P.orderType

theorem Presentation.le_pto (P : Presentation) : P.orderType ≤ pto :=
  Ordinal.le_iSup Presentation.orderType P

theorem pto_le_iff {α : Ordinal.{0}} : pto ≤ α ↔ ∀ P : Presentation, P.orderType ≤ α :=
  Ordinal.iSup_le_iff

theorem lt_pto_iff {α : Ordinal.{0}} : α < pto ↔ ∃ P : Presentation, α < P.orderType :=
  Ordinal.lt_iSup_iff

/-- Clients may establish lower bounds using an order embedding, without
computing the order type of the presentation. -/
theorem Presentation.lower {X : Type} {r : X → X → Prop} [IsWellOrder X r]
    (P : Presentation) (e : r ↪r P.rel) : Ordinal.type r ≤ pto :=
  e.ordinal_type_le.trans P.le_pto

theorem pto_card_le : pto.card ≤ ℵ₀ := by
  apply Ordinal.card_iSup_le Cardinal.mk_le_aleph0
  intro P
  rw [Presentation.orderType, Ordinal.card_type]
  exact Cardinal.mk_le_aleph0

theorem pto_lt_omega_one : pto < ω₁ := by
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord, Cardinal.lt_aleph_one_iff]
  exact pto_card_le

end ZFOA
