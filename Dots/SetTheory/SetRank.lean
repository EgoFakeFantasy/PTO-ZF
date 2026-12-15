import Foundation.FirstOrder.SetTheory.TransitiveClosure
import Dots.SetTheory.Definability

open scoped Dots

namespace ZFOA.SetRank

open FFL FirstOrder SetTheory TransitiveClosure

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Split off the first step *inside* the model: the points admitting such a
split form a transitive subset of `transClosure x` containing all members of `x`. -/
theorem first_step {x y : V} (hy : y ∈ transClosure x) :
    ∃ z ∈ x, y = z ∨ y ∈ transClosure z := by
  obtain ⟨S, hS⟩ := separation_exists (transClosure x)
    (fun u => ∃ z ∈ x, u = z ∨ u ∈ transClosure z) (by definability_only)
  have hx : x ⊆ S := fun z hz =>
    (hS z).mpr ⟨self_subset_transClosure z hz, z, hz, .inl rfl⟩
  have sub : S ⊆ transClosure x := fun u hu => ((hS u).mp hu).1
  have tr : IsTransitive S := by
    constructor
    intro u hu v hv
    obtain ⟨hu', z, hz, h⟩ := (hS u).mp hu
    refine (hS v).mpr ⟨isTransitive_transClosure.mem_trans hv hu', z, hz, .inr ?_⟩
    rcases h with rfl | h
    · exact self_subset_transClosure v hv
    · exact isTransitive_transClosure.mem_trans hv h
  have eq := eq_transClosure_of_subset_subset hx sub tr
  exact ((hS y).mp (eq.symm ▸ hy)).2

/-- Foundation applied directly to `P` would only exclude immediate members.
Instead minimize the points at or below which `P` holds, inside `TC({a})`. -/
theorem exists_minimal (P : V → Prop) (hP : ℒₛₑₜ-predicate P) (h : ∃ a, P a) :
    ∃ x, P x ∧ ∀ y ∈ transClosure x, ¬ P y := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨S, hS⟩ := separation_exists (transClosure ({a} : V))
    (fun u => P u ∨ ∃ y ∈ transClosure u, P y) (by definability_only)
  have : IsNonempty S :=
    ⟨a, (hS a).mpr ⟨self_subset_transClosure a (mem_singleton_iff.mpr rfl), .inl ha⟩⟩
  obtain ⟨x, hx, least⟩ := foundation S
  obtain ⟨hx', bad⟩ := (hS x).mp hx
  have lower : ∀ y ∈ transClosure x, ¬ P y := by
    intro y hy hPy
    obtain ⟨z, hz, path⟩ := first_step hy
    apply least z _ hz
    refine (hS z).mpr ⟨isTransitive_transClosure.mem_trans hz hx', ?_⟩
    rcases path with rfl | path
    · exact .inl hPy
    · exact .inr ⟨y, path, hPy⟩
  exact ⟨x, bad.resolve_right (fun ⟨y, hy, hPy⟩ => lower y hy hPy), lower⟩

/-- Induction on active points for definable motives, not external well-foundedness. -/
theorem induction (P : V → Prop) (hP : ℒₛₑₜ-predicate P)
    (step : ∀ x, (∀ y ∈ transClosure x, P y) → P x) : ∀ x, P x := by
  by_contra! h
  obtain ⟨x, hx, least⟩ := exists_minimal (fun x => ¬ P x) (by definability_only) h
  exact hx (step x fun y hy => not_not.mp (least y hy))

end ZFOA.SetRank
