import Dots.SetTheory.Assignment

/-! A mask keeps the selected coordinates of a valuation and fills the
remaining slots with zero, preserving the internal domain. -/

open scoped Dots

namespace ZFOA

open FFL FirstOrder SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Mask (P : V → Prop) (β f : V) : Prop :=
  Assigned (domain β) f ∧ ∀ i ∈ domain β, (P i → f ‘ i = β ‘ i) ∧ (¬P i → f ‘ i = 0)

namespace Mask

theorem existsUnique (P : V → Prop) (hP : ℒₛₑₜ-predicate P) (β : V) :
    ∃! f, Mask P β f := by
  classical
  let F (i : V) := if P i then β ‘ i else 0
  have slot (i y : V) : y = F i ↔ (P i → y = β ‘ i) ∧ (¬P i → y = 0) := by
    by_cases h : P i <;> simp [F, h]
  have graph : ℒₛₑₜ-relation (fun y i => (P i → y = β ‘ i) ∧ (¬P i → y = 0)) := by
    definability_only
  have hF : ℒₛₑₜ-function₁ F := Language.Definable.of_iff graph (fun _ => slot _ _)
  obtain ⟨f, ⟨hf, vals⟩, uniq⟩ := Assigned.existsUnique (domain β) F hF
  exact ⟨f, ⟨hf, fun i hi => (slot i _).mp (vals i hi)⟩,
    fun g hg => uniq g ⟨hg.1, fun i hi => (slot i _).mpr (hg.2 i hi)⟩⟩

variable {P : V → Prop} {β f D : V}

/-- The bound is needed only on selected coordinates; even transitivity of
`D` is unnecessary. -/
theorem mem_tuples (hf : Mask P β f) (hn : domain β ∈ (ω : V)) (h0 : (0 : V) ∈ D)
    (bound : ∀ i ∈ domain β, P i → β ‘ i ∈ D) : f ∈ Circle.tuples D := by
  refine Circle.mem_tuples_iff.mpr ⟨_, hn, hf.1.mem_function_iff.mpr fun i hi => ?_⟩
  by_cases h : P i
  · rw [(hf.2 i hi).1 h]
    exact bound i hi h
  · rw [(hf.2 i hi).2 h]
    exact h0

end Mask
end ZFOA
