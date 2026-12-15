import Dots.Model.Interpret
import Dots.Model.Extensional

/-! ZF on raw names, with bisimilarity as the interpreted equality. -/
namespace Dots.Raw
open FFL FirstOrder SetTheory

variable {V : Type} [SetStructure V] (M : Raw V)

include M in
/-- The collection cover contains representatives of every value, since
uniqueness is up to `Same`. Separation removes all extraneous elements. -/
theorem target_replacement (a : V) (R : V → V → Prop) (hR : ℒₛₑₜ-relation R)
    (congr : ∀ ⦃x x' y y'⦄, Same x x' → Same y y' → (R x y ↔ R x' y'))
    (h : ∀ x, Mem x a → ∃ y, R x y ∧ ∀ z, R x z → Same z y) :
    ∃ b : V, ∀ y, Mem y b ↔ ∃ x, Mem x a ∧ R x y := by
  obtain ⟨c, hc⟩ := M.target_coll a R hR congr fun x hx => (h x hx).imp fun _ => And.left
  obtain ⟨b, hb⟩ := M.target_sep c (fun y => ∃ x, Mem x a ∧ R x y) (by definability)
    (fun _ _ hy => exists_congr fun x => and_congr Iff.rfl (congr (M.same_refl x) hy))
  refine ⟨b, fun y => (hb y).trans ⟨And.right, fun hy => ⟨?_, hy⟩⟩⟩
  obtain ⟨x, hx, hxy⟩ := hy
  obtain ⟨z, hz, hxz⟩ := hc x hx
  obtain ⟨_, _, unique⟩ := h x hx
  have hzy := M.same_trans (unique z hxz) (M.same_symm (unique y hxy))
  exact (M.mem_congr hzy (M.same_refl c)).mp hz

variable [Nonempty V]
local notation "T" => Interpret (Same (V := V)) Mem

attribute [local simp] Interpret.forall_mk Interpret.exists_mk Semiformula.ballMem Semiformula.bexsMem
include M

private theorem models_separation (φ : SetTheorySemiproposition 1) :
    T↓[ℒₛₑₜ] ⊧ Axiom.separationSchema φ := by
  simp [models_iff, Axiom.separationSchema]
  intro p a
  apply M.target_sep a _ (Interpret.predicate_eval φ p)
  intro x x' hx
  apply Interpret.eval_congr M.same_equivalence M.mem_congr φ _ (fun _ => M.same_refl _)
  intro i
  rw [Subsingleton.elim i 0]
  exact hx

private theorem models_replacement (φ : SetTheorySemiproposition 2) :
    T↓[ℒₛₑₜ] ⊧ Axiom.replacementSchema φ := by
  simp [models_iff, Axiom.replacementSchema, Semiformula.existsUnique, Matrix.constant_eq_singleton]
  intro p h a
  refine M.target_replacement a _ (Interpret.relation_eval φ p) ?_ (fun x _ => h x)
  intro x x' y y' hx hy
  apply Interpret.eval_congr M.same_equivalence M.mem_congr φ _ (fun _ => M.same_refl _)
  intro i
  cases i using Fin.cases with
  | zero => exact hx
  | succ j => rw [Subsingleton.elim j 0]; exact hy

theorem models (inf : ∃ I : V, (∀ e, (∀ z, ¬ Mem z e) → Mem e I) ∧
    ∀ x, Mem x I → ∀ y, (∀ z, Mem z y ↔ Same z x ∨ Mem z x) → Mem y I) :
    (Interpret (Same (V := V)) Mem)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  refine models_theory_iff.mpr ?_
  rintro σ ((h | h) | h)
  · cases h with
    | equality σ h =>
      exact models_theory_iff.mp (Interpret.models_eq M.same_equivalence M.mem_congr) σ h
    | empty_set => simpa [models_iff, isEmpty] using! M.target_empty
    | extensionality =>
      simp [models_iff]
      exact fun _ _ => ⟨fun h z => M.mem_congr (M.same_refl z) h, M.ext⟩
    | pairing => simpa [models_iff] using M.target_pair
    | union => simpa [models_iff] using! M.target_union
    | power_set => simpa [models_iff, isSubsetOf] using! M.target_power
    | infinity => simpa [models_iff, isEmpty, isSucc] using! inf
    | foundation => simpa [models_iff, isNonempty] using! M.target_foundation
  · cases h with | separation φ => exact M.models_separation φ
  · cases h with | replacement φ => exact M.models_replacement φ

end Dots.Raw
