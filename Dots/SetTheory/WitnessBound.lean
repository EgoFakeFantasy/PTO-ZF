import Foundation.FirstOrder.SetTheory.Ordinal
import Foundation.FirstOrder.SetTheory.ZF.ZF
import Dots.SetTheory.Definability

open scoped Dots

namespace ZFOA.WitnessBound

open FFL FirstOrder SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Minimize only the ordinal bound, not the witnesses hidden in `Q`. -/
theorem existsUnique_least (Q : V → Prop) (hQ : ℒₛₑₜ-predicate Q)
    (h : ∃ α, IsOrdinal α ∧ Q α) :
    ∃! α, IsOrdinal α ∧ Q α ∧ ∀ β, IsOrdinal β → Q β → α ⊆ β := by
  obtain ⟨γ, hγ, hQγ⟩ := h
  obtain ⟨α, hα, least⟩ := exists_minimal Q hQ ⟨⟨γ, hγ⟩, hQγ⟩
  refine ⟨α.val, ⟨α.ordinal, hα, fun β hβ hQβ => least ⟨β, hβ⟩ hQβ⟩, ?_⟩
  rintro β ⟨hβ, hQβ, lower⟩
  exact subset_antisymm (lower α.val α.ordinal hα) (least ⟨β, hβ⟩ hQβ)

/-- In any ZF model, including a nonstandard one, pointwise satisfiable ordinal
    guards on an internal set have a common strict bound. Replacement collects
    the least ordinals; the successor of their union also covers a maximum. -/
theorem exists_bound (s : V) (P : V → V → Prop) (hP : ℒₛₑₜ-relation P)
    (h : ∀ i ∈ s, ∃ α, IsOrdinal α ∧ P i α) :
    ∃ δ : V, IsOrdinal δ ∧ ∀ i ∈ s, ∃ α ∈ δ, P i α := by
  let R (i α : V) := IsOrdinal α ∧ P i α ∧ ∀ β, IsOrdinal β → P i β → α ⊆ β
  have unique : ∀ i ∈ s, ∃! α, R i α := fun i hi =>
    existsUnique_least (P i) (by definability_only) (h i hi)
  obtain ⟨A, hA⟩ := replacement_rel_exists_of_mem_existsUnique s R unique (by definability_only)
  have ord : IsOrdinal (⋃ˢ A) := by
    apply IsOrdinal.sUnion
    intro α hα
    obtain ⟨i, _, hiα⟩ := (hA α).mp hα
    exact hiα.1
  refine ⟨succ (⋃ˢ A), ord.succ, ?_⟩
  intro i hi
  obtain ⟨α, hα⟩ := (unique i hi).exists
  have mem : α ∈ A := (hA α).mpr ⟨i, hi, hα⟩
  have : IsOrdinal α := hα.1
  exact ⟨α, mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_sUnion_of_mem mem)), hα.2.1⟩

end ZFOA.WitnessBound
