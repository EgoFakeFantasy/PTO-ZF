import Dots.SetTheory.Cumulative
import Dots.SetTheory.WitnessBound
import Dots.SetTheory.SetRank

open scoped Dots

namespace ZFOA
open FFL FirstOrder SetTheory TransitiveClosure

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace Cumulative

theorem stage_mono {α β : V} (hβ : IsOrdinal β) (lt : α ∈ β) : stage α ⊆ stage β := by
  intro x hx
  obtain ⟨γ, hγ, sub⟩ := (mem_stage_iff (IsOrdinal.of_mem lt)).mp hx
  exact (mem_stage_iff hβ).mpr ⟨γ, IsTransitive.mem_trans inferInstance hγ lt, sub⟩

/-- This is internal induction for a definable property. In particular no
well-foundedness of the external membership relation on V is assumed. -/
theorem exists_stage (x : V) : ∃ α : V, IsOrdinal α ∧ x ∈ stage α := by
  refine SetRank.induction (fun x : V => ∃ α, IsOrdinal α ∧ x ∈ stage α)
    (by definability_only) ?_ x
  intro a ih
  obtain ⟨δ, ord, hδ⟩ := WitnessBound.exists_bound a (fun y α => y ∈ stage α)
    (by definability_only) (fun y hy => ih y (self_subset_transClosure y hy))
  refine ⟨succ δ, ord.succ, (mem_stage_iff ord.succ).mpr ⟨δ, by simp, ?_⟩⟩
  intro y hy
  obtain ⟨α, lt, h⟩ := hδ y hy
  exact stage_mono ord lt _ h

end Cumulative

open Cumulative

/-- Collection for arbitrary definable relations, not necessarily functional.
Replacement is applied to ordinal bounds, never to a chosen witness function. -/
theorem collection (s : V) (P : V → V → Prop) (hP : ℒₛₑₜ-relation P)
    (total : ∀ i ∈ s, ∃ y, P i y) : ∃ t : V, ∀ i ∈ s, ∃ y ∈ t, P i y := by
  have bounds (i : V) (hi : i ∈ s) : ∃ α : V, IsOrdinal α ∧ ∃ y ∈ stage α, P i y := by
    obtain ⟨y, hy⟩ := total i hi
    obtain ⟨α, hα, hmem⟩ := exists_stage y
    exact ⟨α, hα, y, hmem, hy⟩
  obtain ⟨δ, ord, hδ⟩ := WitnessBound.exists_bound s (fun i α => ∃ y ∈ stage α, P i y)
    (by definability_only) bounds
  refine ⟨stage δ, ?_⟩
  intro i hi
  obtain ⟨α, lt, y, mem, hy⟩ := hδ i hi
  exact ⟨y, stage_mono ord lt _ mem, hy⟩

end ZFOA
