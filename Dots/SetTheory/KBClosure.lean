import Foundation.FirstOrder.SetTheory.ZF.ZF
import Dots.SetTheory.Definability

open scoped Dots

namespace ZFOA.KBClosure

open FFL FirstOrder SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Internal ordered-sum / KB closure at a single node. `key x i` places
`x` in child `i`. Every strict predecessor has a key, and its key is equal
to or below that of the target if the target has one. Thus an unkeyed root
may come last. `I` can be the model's natural numbers, even nonstandard:
Foundation is used only on the internal set of occupied keys. -/
theorem minimum_of_fibers {I S : V} (key lt : V → V → Prop)
    (hkey : ℒₛₑₜ-relation key) (ne : ∃ x, x ∈ S)
    (step : ∀ x ∈ S, ∀ y ∈ S, lt y x →
      ∃ j ∈ I, key y j ∧ ∀ i ∈ I, key x i → j = i ∨ j ∈ i)
    (ih : ∀ i ∈ I, ∀ T : V, (∀ x, x ∈ T ↔ x ∈ S ∧ key x i) →
      (∃ x, x ∈ T) → ∃ x ∈ T, ∀ y ∈ T, ¬ lt y x) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ lt y x := by
  obtain ⟨C, hC⟩ := separation_exists I (fun i => ∃ x ∈ S, key x i) (by definability_only)
  by_cases hc : ∃ i, i ∈ C
  · have : IsNonempty C := isNonempty_def.mpr hc
    obtain ⟨i, hi, least⟩ := foundation C
    obtain ⟨hiI, z, hz, hzi⟩ := (hC i).mp hi
    obtain ⟨T, hT⟩ := separation_exists S (fun x => key x i) (by definability_only)
    obtain ⟨x, hx, minT⟩ := ih i hiI T hT ⟨z, (hT z).mpr ⟨hz, hzi⟩⟩
    obtain ⟨hxS, hxi⟩ := (hT x).mp hx
    refine ⟨x, hxS, ?_⟩
    intro y hy hlt
    obtain ⟨j, hj, hyj, le⟩ := step x hxS y hy hlt
    rcases le i hiI hxi with rfl | hji
    · exact minT y ((hT y).mpr ⟨hy, hyj⟩) hlt
    · exact least j ((hC j).mpr ⟨hj, y, hy, hyj⟩) hji
  · obtain ⟨x, hx⟩ := ne
    refine ⟨x, hx, ?_⟩
    intro y hy hlt
    obtain ⟨j, hj, hyj, _⟩ := step x hx y hy hlt
    exact hc ⟨j, (hC j).mpr ⟨hj, y, hy, hyj⟩⟩

end ZFOA.KBClosure
