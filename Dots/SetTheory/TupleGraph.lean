import Dots.SetTheory.Circle

/-! Internal input vectors. All slots are quantified over a set of the model;
no enumeration of a possibly nonstandard arity is needed. -/

namespace ZFOA.Circle

open FFL FirstOrder SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {D E n f g i y : V}

theorem tuple_value_eq (hf : f ∈ D ^ n) (h : ⟨i, y⟩ₖ ∈ f) : f ‘ i = y := by
  have := IsFunction.of_mem hf
  ext z
  rw [value, mem_sep_iff]
  constructor
  · rintro ⟨_, w, hz, hw⟩
    exact IsFunction.unique hw h ▸ hz
  · intro hz
    exact ⟨mem_sUnion_iff.mpr ⟨y, mem_range_of_kpair_mem h, hz⟩, y, hz, h⟩

theorem tuple_slot_iff (hf : f ∈ D ^ n) (hi : i ∈ n) : ⟨i, y⟩ₖ ∈ f ↔ f ‘ i = y := by
  refine ⟨tuple_value_eq hf, fun eq => ?_⟩
  obtain ⟨w, _, hw⟩ := exists_of_mem_function hf i hi
  rwa [← eq, tuple_value_eq hf hw]

/-- Matching uses the whole vector, even when the two ambient circles differ. -/
theorem tuple_ext (hf : f ∈ D ^ n) (hg : g ∈ E ^ n) (h : ∀ i ∈ n, f ‘ i = g ‘ i) :
    f = g := by
  apply function_ext (mem_function_of_mem_function_of_subset hf (subset_union_left D E))
    (mem_function_of_mem_function_of_subset hg (subset_union_right D E))
  intro i hi y _ hy
  exact (tuple_slot_iff hg hi).mpr ((h i hi).symm.trans (tuple_value_eq hf hy))

theorem mem_tuple_range_iff (hf : f ∈ D ^ n) : y ∈ range f ↔ ∃ i ∈ n, f ‘ i = y := by
  constructor
  · intro hy
    obtain ⟨i, hi⟩ := mem_range_iff.mp hy
    exact ⟨i, (mem_of_mem_functions hf hi).1, tuple_value_eq hf hi⟩
  · rintro ⟨i, hi, rfl⟩
    exact value_mem_range hf hi

end ZFOA.Circle
