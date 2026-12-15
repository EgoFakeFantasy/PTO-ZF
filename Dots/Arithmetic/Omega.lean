import Foundation.FirstOrder.SetTheory.Ordinal
import Foundation.FirstOrder.SetTheory.ZF.ZF
import Dots.Arithmetic.TrueArithmetic
import Dots.SetTheory.Definability

open scoped Dots

namespace ZFOA
open FFL FirstOrder SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_inductiveSet (I : V) : inductiveSet.Eval ![I] Empty.elim ↔ IsInductive I := by
  simp [inductiveSet, IsInductive, Semiformula.eval_substs]

/-- The least inductive set in the model, not necessarily the external naturals. -/
theorem eval_numberDomain (I : V) : numberDomain.Eval ![I] Empty.elim ↔ I = (ω : V) := by
  simp [numberDomain, Semiformula.eval_substs, eval_inductiveSet, isSubsetOf]
  constructor
  · rintro ⟨hi, least⟩
    exact subset_antisymm (least ω ω_isInductive) hi.ω_subset
  · rintro rfl
    exact ⟨ω_isInductive, fun _ hj => hj.ω_subset⟩

theorem TrueArithmeticMinimum.omega_iff {L : Literal} : TrueArithmeticMinimum L ↔
    ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
      ∀ [ORingStructure {x : V // x ∈ (ω : V)}],
        graphs.Correct (ω : V) (fun x : {x : V // x ∈ (ω : V)} => x.val) →
        (∀ σ : Sentence ℒₒᵣ, Nat↓[ℒₒᵣ] ⊧ σ → {x : V // x ∈ (ω : V)}↓[ℒₒᵣ] ⊧ σ) →
        ∀ S : V, (∀ x ∈ S, x ∈ (ω : V)) → (∃ z, z ∈ S) →
          (∀ x : {x : V // x ∈ (ω : V)}, x.val ∈ S → L.δ.Eval ![x] Empty.elim) →
          ∃ x : {x : V // x ∈ (ω : V)}, x.val ∈ S ∧
            ∀ y : {y : V // y ∈ (ω : V)}, y.val ∈ S → ¬ L.φ.Eval ![y,x] Empty.elim := by
  constructor
  · intro h V _ _ _
    exact h V ω ((eval_numberDomain _).mpr rfl)
  · intro h V _ _ _ I hI
    rw [(eval_numberDomain I).mp hI]
    exact h V

namespace GraphSyntax

theorem isZero_iff (z : V) : IsZero z (ω : V) ↔ z = (0 : V) := by
  constructor
  · exact fun hz => isEmpty_iff_eq_empty.mp hz.2
  · rintro rfl
    exact ⟨zero_mem_ω, fun _ => not_mem_empty⟩

theorem succ_iff (x y : V) : Succ x y ↔ y = succ x := by
  rw [mem_ext_iff]
  simp only [Succ, mem_succ_iff]

theorem value_iff_mem_kpair (f x y : V) : Value f x y ↔ ⟨x, y⟩ₖ ∈ f := by
  have pair (p a b : V) : IsPair p a b ↔ p = {a, b} := by
    rw [mem_ext_iff]
    simp [IsPair]
  simp [Value, IsOrderedPair, pair, kpair]

/-- Follow a trace starting at one through the entire internal segment `[0,a]`.
Only the model's induction for a definable predicate is used. -/
theorem adds_one {a z : V} (h : Adds a (1 : V) z (ω : V)) : z = succ a := by
  obtain ⟨_, f, ⟨⟨ha, _, ⟨D, hd, _, dom, uniq⟩, _⟩, ⟨u, hu, base⟩, step⟩, hz⟩ := h
  rw [(isZero_iff _).mp hu] at base
  rw [(succ_iff _ _).mp hd] at dom
  have vals : ∀ i ∈ (ω : V), i ∈ succ a → Value f i (succ i) := by
    refine naturalNumber_induction (fun i => i ∈ succ a → Value f i (succ i))
      (by simp only [value_iff_mem_kpair]; definability_only) (fun _ => base) ?_
    intro i _ ih hi
    have lt : i ∈ a := by
      rcases mem_succ_iff.mp hi with e | lt
      · exact e ▸ mem_succ_self i
      · exact (IsOrdinal.of_mem ha).transitive _ lt _ (mem_succ_self i)
    obtain ⟨j, hj, go⟩ := step i lt
    rw [(succ_iff _ _).mp hj] at go
    obtain ⟨y, hy⟩ := (dom _).mp hi
    have eq := (succ_iff _ _).mp (go _ _ ⟨ih (mem_succ_iff.mpr (.inr lt)), hy⟩)
    exact eq ▸ hy
  exact uniq _ _ _ ⟨hz, vals a ha (mem_succ_self a)⟩

end GraphSyntax

namespace ArithmeticGraphs.Correct

variable [ORingStructure {x : V // x ∈ (ω : V)}]
  (hc : graphs.Correct (ω : V) (fun x : {x : V // x ∈ (ω : V)} => x.val))

include hc

theorem val_zero : (0 : {x : V // x ∈ (ω : V)}).val = (0 : V) := by
  exact (GraphSyntax.isZero_iff _).mp ((GraphSyntax.eval_zero _ _).mp ((hc.zero _).mpr rfl))

theorem val_one : (1 : {x : V // x ∈ (ω : V)}).val = (1 : V) := by
  obtain ⟨_, z, hz, hs⟩ := (GraphSyntax.eval_one _ _).mp ((hc.one _).mpr rfl)
  rw [(GraphSyntax.isZero_iff _).mp hz] at hs
  exact (GraphSyntax.succ_iff _ _).mp hs

theorem val_add_one (x : {x : V // x ∈ (ω : V)}) : (x + 1).val = succ x.val := by
  have h := (GraphSyntax.eval_add _ _ _ _).mp ((hc.add x 1 _).mpr rfl)
  rw [hc.val_one] at h
  exact GraphSyntax.adds_one h

theorem lt_iff_mem (x y : {x : V // x ∈ (ω : V)}) : x < y ↔ x.val ∈ y.val :=
  (hc.lt x y).symm

end ArithmeticGraphs.Correct
end ZFOA
