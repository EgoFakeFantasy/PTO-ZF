import Dots.Model.Target

/-! Pass from the interpretation on raw names to an ordinary set structure.
The projection preserves formula evaluation even with named parameters. -/
namespace Dots.Raw
open FFL FirstOrder SetTheory

/-- Infinity in the interpreted universe, before taking the quotient. -/
def Infinity (V : Type) [SetStructure V] : Prop :=
  ∃ I : V, (∀ e, (∀ z, ¬ Mem z e) → Mem e I) ∧
    ∀ x, Mem x I → ∀ y, (∀ z, Mem z y ↔ Same z x ∨ Mem z x) → Mem y I

variable {V : Type} [SetStructure V] [Nonempty V]
local notation "T" => Interpret (Same (V := V)) Mem

/-- The infinity hypothesis indexes the normalized type so its ZF instance
is available without a separate model hypothesis. -/
def Normalized (M : Raw V) (_inf : Infinity V) : Type :=
  letI : T↓[ℒₛₑₜ] ⊧* 𝗘𝗤 ℒₛₑₜ := Interpret.models_eq M.same_equivalence M.mem_congr
  QuotNormalize T

variable (M : Raw V) (inf : Infinity V)

instance : Nonempty (M.Normalized inf) := by unfold Normalized; infer_instance
instance : SetStructure (M.Normalized inf) := by unfold Normalized; infer_instance

instance normalized_models : (M.Normalized inf)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  let _ : T↓[ℒₛₑₜ] ⊧* 𝗘𝗤 ℒₛₑₜ := Interpret.models_eq M.same_equivalence M.mem_congr
  change (QuotNormalize T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙
  exact Tarski.Structure.ElementaryEquiv.modelsTheory.mpr (M.models inf)

def val (x : V) : M.Normalized inf :=
  letI : T↓[ℒₛₑₜ] ⊧* 𝗘𝗤 ℒₛₑₜ := Interpret.models_eq M.same_equivalence M.mem_congr
  ⟨⟨⟦(⟨x⟩ : T)⟧⟩⟩

theorem val_surjective : Function.Surjective (M.val inf) := by
  rintro ⟨⟨q⟩⟩
  obtain ⟨⟨x⟩, rfl⟩ := Quotient.exists_rep q
  exact ⟨x, rfl⟩

theorem val_eq_iff (x y : V) : M.val inf x = M.val inf y ↔ Same x y := by
  let _ : T↓[ℒₛₑₜ] ⊧* 𝗘𝗤 ℒₛₑₜ := Interpret.models_eq M.same_equivalence M.mem_congr
  exact (QuotNormalize.equiv' (M := T)).apply_eq_iff_eq.symm.trans
    (Tarski.Structure.Eq.of_eq_of (L := ℒₛₑₜ) (M := T) (a := ⟨x⟩) (b := ⟨y⟩))

variable {ξ : Type*} {n : ℕ}

open Tarski.Structure in
/-- Transfer through both wrappers of the equality quotient. -/
theorem eval_val (φ : SetTheorySemiformula ξ n) (v : Fin n → V) (p : ξ → V) :
    φ.Eval (M.val inf ∘ v) (M.val inf ∘ p) ↔
      φ.Eval ((Interpret.mk : V → T) ∘ v) (Interpret.mk ∘ p) := by
  let _ : T↓[ℒₛₑₜ] ⊧* 𝗘𝗤 ℒₛₑₜ := Interpret.models_eq M.same_equivalence M.mem_congr
  refine Iff.trans ?_ (Eq.QuotEq.eval_mk (M := T) (φ := φ) (bv := Interpret.mk ∘ v)
    (fv := Interpret.mk ∘ p))
  refine Iff.trans ?_ (eval_ofEquiv_iff (Model.equiv ℒₛₑₜ (Eq.QuotEq ℒₛₑₜ T))
    (b := QuotNormalize.equiv ∘ M.val inf ∘ v) (f := QuotNormalize.equiv ∘ M.val inf ∘ p) (φ := φ))
  apply ElementaryEquiv.eval_iff_of_equiv QuotNormalize.equiv (fun _ => rfl) (fun _ => rfl)
  · intro k r a b h
    rcases Language.Set.rel_eq_eq_or_mem r with ⟨rfl, (rfl | rfl)⟩
    · change a 0 = a 1 ↔ _
      rw [← (QuotNormalize.equiv (M := T)).apply_eq_iff_eq, h, h, eq_lang]
    · change a 0 ∈ a 1 ↔ _
      rw [QuotNormalize.mem_def, h, h, mem_lang]
  · intro _ f; cases f

theorem val_mem_iff (x y : V) : M.val inf x ∈ M.val inf y ↔ Mem x y := by
  simpa [Matrix.comp_vecCons'', Empty.eq_elim] using
    M.eval_val inf (“a b. a ∈ b” : SetTheorySemisentence 2) ![x, y] Empty.elim

/-- Evaluation in the equality quotient pulls back to a definable predicate on raw names. -/
theorem definable_eval (φ : SetTheorySemisentence n) :
    (ℒₛₑₜ).Definable (fun v : Fin n → V => φ.Eval (M.val inf ∘ v) Empty.elim) := by
  apply Language.Definable.of_iff (Interpret.definable_eval φ (Empty.elim : Empty → T))
  intro v
  simpa only [Empty.eq_elim] using M.eval_val inf φ v Empty.elim

end Dots.Raw
