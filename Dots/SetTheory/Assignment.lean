import Dots.SetTheory.TupleGraph

/-! Internal assignments on an arbitrary set of slots. No common circle of
values or external enumeration of the slots is required. -/

open scoped Dots

namespace ZFOA

open FFL FirstOrder SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Assigned (n f : V) : Prop := IsFunction f ∧ domain f = n

namespace Assigned

variable {n f g i y D : V}

instance definable : ℒₛₑₜ-relation[V] Assigned := by unfold Assigned; definability_only

theorem of_mem (h : f ∈ D ^ n) : Assigned n f :=
  ⟨IsFunction.of_mem h, domain_eq_of_mem_function h⟩

theorem mem_function (hf : Assigned n f) : f ∈ range f ^ n :=
  hf.2 ▸ isFunction_iff.mp hf.1

theorem value_mem_range (hf : Assigned n f) (hi : i ∈ n) : f ‘ i ∈ range f :=
  SetTheory.value_mem_range hf.mem_function hi

theorem mem_range_iff (hf : Assigned n f) : y ∈ range f ↔ ∃ i ∈ n, f ‘ i = y :=
  Circle.mem_tuple_range_iff hf.mem_function

theorem slot_iff (hf : Assigned n f) (hi : i ∈ n) : ⟨i, y⟩ₖ ∈ f ↔ f ‘ i = y :=
  Circle.tuple_slot_iff hf.mem_function hi

theorem ext (hf : Assigned n f) (hg : Assigned n g) (eq : ∀ i ∈ n, f ‘ i = g ‘ i) : f = g :=
  Circle.tuple_ext hf.mem_function hg.mem_function eq

/-- A circle bound can be checked after the assignment is built. -/
theorem mem_function_iff (hf : Assigned n f) : f ∈ D ^ n ↔ ∀ i ∈ n, f ‘ i ∈ D := by
  refine ⟨fun h i hi => range_subset_of_mem_function h _ (hf.value_mem_range hi),
    fun h => mem_function_of_mem_function_of_subset hf.mem_function ?_⟩
  intro y hy
  obtain ⟨i, hi, rfl⟩ := hf.mem_range_iff.mp hy
  exact h i hi

/-- Replacement collects the ordered pairs directly, before any bound on
`F` is available. The domain need not even be an ordinal. -/
theorem existsUnique (n : V) (F : V → V) (hF : ℒₛₑₜ-function₁ F) :
    ∃! f, Assigned n f ∧ ∀ i ∈ n, f ‘ i = F i := by
  obtain ⟨f, graph⟩ := replacement_exists n (fun i => ⟨i, F i⟩ₖ) (by definability_only)
  have slot (i y : V) : ⟨i, y⟩ₖ ∈ f ↔ i ∈ n ∧ y = F i := by
    simp [graph, kpair_iff]
  have hf : Assigned n f := by
    apply of_mem (D := range f)
    refine mem_function.intro ?_ (fun i hi => ?_)
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := (graph p).mp hp
      exact kpair_mem_iff.mpr ⟨hi, mem_range_of_kpair_mem hp⟩
    · simp [slot, hi]
  have vals (i : V) (hi : i ∈ n) : f ‘ i = F i :=
    (hf.slot_iff hi).mp ((slot i _).mpr ⟨hi, rfl⟩)
  exact ⟨f, ⟨hf, vals⟩, fun g hg => hg.1.ext hf fun i hi => (hg.2 i hi).trans (vals i hi).symm⟩

/-- Use the domain itself as the fresh slot, by Foundation. -/
noncomputable def extend (f x : V) : V := insert ⟨domain f, x⟩ₖ f

theorem extend_spec (hf : Assigned n f) (x : V) :
    Assigned (succ n) (extend f x) ∧ (∀ i ∈ n, (extend f x) ‘ i = f ‘ i) ∧
      (extend f x) ‘ n = x := by
  have he : Assigned (succ n) (extend f x) :=
    ⟨IsFunction.insert f _ x (by simp) (hf := hf.1), by simp [extend, hf.2, succ]⟩
  refine ⟨he, fun i hi => ?_, ?_⟩
  · exact Circle.tuple_value_eq he.mem_function (mem_insert.mpr (.inr ((hf.slot_iff hi).mpr rfl)))
  · exact Circle.tuple_value_eq he.mem_function (by simp [extend, hf.2])

end Assigned
end ZFOA
