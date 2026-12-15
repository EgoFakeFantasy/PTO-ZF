import Foundation.FirstOrder.SetTheory.Recursion

namespace ZFOA.Cumulative

open FFL FirstOrder SetTheory SetTheory.Replacement

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private noncomputable def step (f : V) : V :=
  ⋃ˢ (repl power (by definability) (range f))

private theorem step_definable : ℒₛₑₜ-function₁[V] step := by
  unfold step
  definability

/-- The cumulative hierarchy computed along the model's own ordinals. -/
noncomputable def stage (α : V) : V := transfiniteRec step step_definable α

instance stage_definable : ℒₛₑₜ-function₁[V] stage :=
  transfiniteRec_definable step_definable

theorem mem_stage_iff {α x : V} (hα : IsOrdinal α) :
    x ∈ stage α ↔ ∃ β ∈ α, x ⊆ stage β := by
  have eq := transfiniteRec_spec step step_definable (⟨α, hα⟩ : SetTheory.Ordinal V)
  unfold stage
  rw [eq]
  simp only [step, mem_sUnion_iff, repl_spec, mem_range_iff, kpair_iff]
  constructor
  · rintro ⟨_, ⟨_, ⟨_, β, hβ, _, rfl⟩, rfl⟩, hx⟩
    exact ⟨β, hβ, mem_power_iff.mp hx⟩
  · rintro ⟨β, hβ, hx⟩
    exact ⟨_, ⟨_, ⟨β, β, hβ, rfl, rfl⟩, rfl⟩, mem_power_iff.mpr hx⟩

end ZFOA.Cumulative
