import Dots.Model.Target
import Dots.Arithmetic.Elementary

/-! Infinity on raw names, before assuming any target model of ZF. -/
namespace Dots
open FFL FirstOrder SetTheory ZFOA Raw

/-- Each index can have many witnesses. Only a failure of agreement modulo
`Same` needs a first index, not an arbitrary external predicate on `M`. -/
structure RawRows (M V : Type) [ORingStructure M] [SetStructure V] where
  R : M → V → Prop
  I : V
  total : ∀ i, ∃ x, R i x
  openMem : ∀ {i x z}, R i x → z ∈ x → ∃ j, j < i ∧ R j z
  pack : ∀ {i x}, R i x → ∀ j, j < i → ∃ z, R j z ∧ z ∈ x
  inside : ∀ i, ∃ x, R i x ∧ x ∈ I
  cover : ∀ {x}, x ∈ I → ∃ i, R i x
  uniqueMin : (∃ i x y, R i x ∧ R i y ∧ ¬ Same x y) →
    ∃ i, (∃ x y, R i x ∧ R i y ∧ ¬ Same x y) ∧
      ∀ j, j < i → ¬ ∃ x y, R j x ∧ R j y ∧ ¬ Same x y

namespace RawRows

variable {M V : Type} [ORingStructure M] [SetStructure V]
  (A : RawRows M V) (hM : ElemArithmetic M) (N : Raw V) {i : M} {x y z : V}

include N

/-- At a first disagreement, the two rows pack equivalent representatives
of every earlier row. Hence they have the same interpreted members. -/
theorem unique (hx : A.R i x) (hy : A.R i y) : Same x y := by
  by_contra h
  obtain ⟨k, ⟨a, b, ha, hb, ne⟩, first⟩ := A.uniqueMin ⟨i, x, y, hx, hy, h⟩
  have sub {u v w : V} (hu : A.R k u) (hv : A.R k v) (hw : Mem w u) : Mem w v := by
    obtain ⟨s, hs, hws⟩ := hw
    obtain ⟨j, hj, hsj⟩ := A.openMem hu hs
    obtain ⟨t, htj, ht⟩ := A.pack hv j hj
    refine ⟨t, ht, N.same_trans hws ?_⟩
    by_contra hst
    exact first j hj ⟨s, t, hsj, htj, hst⟩
  exact ne (N.ext fun _ => ⟨sub ha hb, sub hb ha⟩)

theorem mem_iff (hx : A.R i x) : Mem z x ↔ ∃ j, j < i ∧ ∃ w, A.R j w ∧ Same z w := by
  constructor
  · rintro ⟨w, hw, hzw⟩
    obtain ⟨j, hj, hwj⟩ := A.openMem hx hw
    exact ⟨j, hj, w, hwj, hzw⟩
  · rintro ⟨j, hj, w, hwj, hzw⟩
    obtain ⟨t, htj, ht⟩ := A.pack hx j hj
    exact ⟨t, ht, N.same_trans hzw (A.unique N hwj htj)⟩

theorem mem_I (hx : A.R i x) : Mem x A.I := by
  obtain ⟨y, hy, h⟩ := A.inside i
  exact ⟨y, h, A.unique N hx hy⟩

include hM

omit N in
theorem zero_empty (hx : A.R 0 x) : ∀ z, ¬ Mem z x := by
  have min : ∀ j : M, ¬ j < 0 := by
    simpa [models_iff] using hM “∀ j, j ≮ 0” (by simp [models_iff])
  rintro z ⟨w, hw, _⟩
  obtain ⟨j, hj, _⟩ := A.openMem hx hw
  exact min j hj

theorem succ_mem (hx : A.R i x) (hy : A.R (i + 1) y) :
    ∀ z, Mem z y ↔ Same z x ∨ Mem z x := by
  have cut : ∀ j i : M, j < i + 1 ↔ j = i ∨ j < i := by
    simpa [models_iff] using hM “∀ j i, j < i + 1 ↔ j = i ∨ j < i”
      (by simp [models_iff]; intros; omega)
  intro z
  rw [A.mem_iff N hy, A.mem_iff N hx]
  constructor
  · rintro ⟨j, hj, w, hw, hzw⟩
    rcases (cut j i).mp hj with rfl | h
    · exact .inl (N.same_trans hzw (A.unique N hw hx))
    · exact .inr ⟨j, h, w, hw, hzw⟩
  · rintro (h | ⟨j, hj, hw⟩)
    · exact ⟨i, (cut i i).mpr (.inl rfl), x, hx, h⟩
    · exact ⟨j, (cut j i).mpr (.inr hj), hw⟩

theorem inductive_I : (∀ e, (∀ z, ¬ Mem z e) → Mem e A.I) ∧
    ∀ x, Mem x A.I → ∀ y, (∀ z, Mem z y ↔ Same z x ∨ Mem z x) → Mem y A.I := by
  constructor
  · intro e he
    obtain ⟨w, hw, hwI⟩ := A.inside 0
    exact ⟨w, hwI, N.ext fun z => iff_of_false (he z) (A.zero_empty hM hw z)⟩
  · rintro x ⟨u, hu, hxu⟩ y hy
    obtain ⟨i, hui⟩ := A.cover hu
    obtain ⟨w, hw, hwI⟩ := A.inside (i + 1)
    refine ⟨w, hwI, N.ext fun z => ?_⟩
    rw [hy z, A.succ_mem hM N hui hw z]
    exact or_congr (N.same_congr (N.same_refl z) hxu) (N.mem_congr (N.same_refl z) hxu)

include A in
/-- The infinity hypothesis of `Raw.models`. -/
theorem infinity : ∃ I : V, (∀ e, (∀ z, ¬ Mem z e) → Mem e I) ∧
    ∀ x, Mem x I → ∀ y, (∀ z, Mem z y ↔ Same z x ∨ Mem z x) → Mem y I :=
  ⟨A.I, A.inductive_I hM N⟩

end RawRows
end Dots
