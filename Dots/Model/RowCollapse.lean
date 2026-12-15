import Dots.Arithmetic.Elementary
import Foundation.FirstOrder.SetTheory.Ordinal
import Foundation.FirstOrder.SetTheory.ZF.ZF

namespace ZFOA.Source

open FFL FirstOrder SetTheory

/-- Row witnesses need not be functional a priori. Only two kinds of
counterexample are required to have a first index. -/
structure Rows (M V : Type) [ORingStructure M] [SetStructure V] where
  R : M → V → Prop
  I : V
  total : ∀ i, ∃ x, R i x
  openMem : ∀ {i x z}, R i x → z ∈ x → ∃ j, j < i ∧ R j z
  pack : ∀ {i x}, R i x → ∀ j, j < i → ∃ z, R j z ∧ z ∈ x
  inside : ∀ i, ∃ x, R i x ∧ x ∈ I
  cover : ∀ {x}, x ∈ I → ∃ i, R i x
  uniqueMin : (∃ i x y, R i x ∧ R i y ∧ x ≠ y) →
    ∃ i, (∃ x y, R i x ∧ R i y ∧ x ≠ y) ∧ ∀ j, j < i → ¬ ∃ x y, R j x ∧ R j y ∧ x ≠ y
  memMin : ∀ W : V, (∃ i x, R i x ∧ x ∉ W) →
    ∃ i, (∃ x, R i x ∧ x ∉ W) ∧ ∀ j, j < i → ¬ ∃ x, R j x ∧ x ∉ W

namespace Rows

variable {M V : Type} [ORingStructure M] [SetStructure V]
  (A : Rows M V) (hM : ElemArithmetic M) {i j : M} {x y z : V}

section Collapse

variable (ext : ∀ x y : V, (∀ z, z ∈ x ↔ z ∈ y) → x = y)

include ext

/-- At a first disagreement, every element on either side has an earlier
index, and the other side contains a witness for that very index. -/
theorem unique (hx : A.R i x) (hy : A.R i y) : x = y := by
  by_contra h
  obtain ⟨k, ⟨a, b, ha, hb, ne⟩, first⟩ := A.uniqueMin ⟨i, x, y, hx, hy, h⟩
  have sub {u v w : V} (hu : A.R k u) (hv : A.R k v) (hw : w ∈ u) : w ∈ v := by
    obtain ⟨l, hl, hwl⟩ := A.openMem hu hw
    obtain ⟨t, ht, htv⟩ := A.pack hv l hl
    have eq : t = w := by
      by_contra hne
      exact first l hl ⟨t, w, ht, hwl, hne⟩
    exact eq ▸ htv
  exact ne (ext a b fun _ => ⟨sub ha hb, sub hb ha⟩)

theorem mem_iff (hx : A.R i x) : z ∈ x ↔ ∃ j, j < i ∧ A.R j z := by
  refine ⟨A.openMem hx, ?_⟩
  rintro ⟨j, hj, hz⟩
  obtain ⟨w, hw, h⟩ := A.pack hx j hj
  exact A.unique ext hw hz ▸ h

theorem mem_I (hx : A.R i x) : x ∈ A.I := by
  obtain ⟨y, hy, h⟩ := A.inside i
  exact A.unique ext hy hx ▸ h

include hM

omit ext in
theorem zero_empty (hx : A.R 0 x) : ∀ z, z ∉ x := by
  have min : ∀ j : M, ¬ j < 0 := by
    simpa [models_iff] using hM “∀ j, j ≮ 0” (by simp [models_iff])
  intro z hz
  obtain ⟨j, hj, _⟩ := A.openMem hx hz
  exact min j hj

theorem succ_mem (hx : A.R i x) (hy : A.R (i + 1) y) : ∀ z, z ∈ y ↔ z = x ∨ z ∈ x := by
  have cut : ∀ j i : M, j < i + 1 ↔ j = i ∨ j < i := by
    simpa [models_iff] using hM “∀ j i, j < i + 1 ↔ j = i ∨ j < i”
      (by simp [models_iff]; intros; omega)
  intro z
  rw [A.mem_iff ext hy, A.mem_iff ext hx]
  constructor
  · rintro ⟨j, hj, hz⟩
    rcases (cut j i).mp hj with rfl | h
    · exact .inl (A.unique ext hz hx)
    · exact .inr ⟨j, h, hz⟩
  · rintro (rfl | ⟨j, hj, hz⟩)
    · exact ⟨i, (cut i i).mpr (.inl rfl), hx⟩
    · exact ⟨j, (cut j i).mpr (.inr hj), hz⟩

theorem inductive_I : (∀ e : V, (∀ z, z ∉ e) → e ∈ A.I) ∧
    ∀ x ∈ A.I, ∀ y, (∀ z, z ∈ y ↔ z = x ∨ z ∈ x) → y ∈ A.I := by
  constructor
  · intro e he
    obtain ⟨x, hx, h⟩ := A.inside 0
    have eq := ext x e fun z => iff_of_false (A.zero_empty hM hx z) (he z)
    exact eq ▸ h
  · intro x h y hy
    obtain ⟨i, hx⟩ := A.cover h
    obtain ⟨w, hw, hwI⟩ := A.inside (i + 1)
    have eq := ext w y fun z => (A.succ_mem hM ext hx hw z).trans (hy z).symm
    exact eq ▸ hwI

theorem least (W : V) (empty : ∀ e : V, (∀ z, z ∉ e) → e ∈ W)
    (step : ∀ x ∈ W, ∀ y, (∀ z, z ∈ y ↔ z = x ∨ z ∈ x) → y ∈ W) :
    ∀ x ∈ A.I, x ∈ W := by
  intro a ha
  by_contra h
  obtain ⟨k, hk⟩ := A.cover ha
  obtain ⟨i, ⟨x, hx, hnot⟩, first⟩ := A.memMin W ⟨k, a, hk, h⟩
  have casesM : ∀ i : M, i = 0 ∨ ∃ j, j < i ∧ i = j + 1 := by
    simpa [models_iff] using hM “∀ i, i = 0 ∨ ∃ j, j < i ∧ i = j + 1” (by
      simp [models_iff]
      intro i
      cases i with
      | zero => exact .inl rfl
      | succ j => exact .inr ⟨j, Nat.lt_succ_self j, rfl⟩)
  apply hnot
  rcases casesM i with rfl | ⟨j, hj, rfl⟩
  · exact empty x (A.zero_empty hM hx)
  · obtain ⟨y, hy⟩ := A.total j
    have hw : y ∈ W := by
      by_contra hn
      exact first j hj ⟨y, hy, hn⟩
    exact step y hw x (A.succ_mem hM ext hy hx)

end Collapse

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem zf_ext (x y : V) : (∀ z, z ∈ x ↔ z ∈ y) → x = y := mem_ext

include hM in
theorem I_eq_omega : A.I = (ω : V) := by
  obtain ⟨empty, step⟩ := A.inductive_I hM zf_ext
  have hi : IsInductive A.I :=
    ⟨empty ∅ (fun _ => not_mem_empty), fun x hx => step x hx (succ x) fun _ => mem_succ_iff⟩
  refine subset_antisymm (A.least hM zf_ext ω ?_ ?_) hi.ω_subset
  · intro e he
    rw [isEmpty_iff_eq_empty.mp he]
    exact empty_mem_ω
  · intro x hx y hy
    have eq : y = succ x := mem_ext fun z => (hy z).trans mem_succ_iff.symm
    exact eq.symm ▸ ω_succ_closed hx

/-- The target is the model's internal omega, not the standard naturals. -/
noncomputable def val (i : M) : {x : V // x ∈ (ω : V)} :=
  ⟨(A.total i).choose, A.I_eq_omega hM ▸ A.mem_I zf_ext (A.total i).choose_spec⟩

theorem val_spec (i : M) : A.R i (A.val hM i).val := (A.total i).choose_spec

theorem mem_of_lt (h : i < j) : (A.val hM i).val ∈ (A.val hM j).val :=
  (A.mem_iff zf_ext (A.val_spec hM j)).mpr ⟨i, h, A.val_spec hM i⟩

/-- Foundation rules out a repeated row, since the earlier value is a
member of the later one. -/
theorem injective : Function.Injective (A.val hM) := by
  have tri : ∀ i j : M, i < j ∨ i = j ∨ j < i := by
    simpa [models_iff] using hM “∀ i j, i < j ∨ i = j ∨ j < i”
      (by simp [models_iff]; intros; omega)
  intro i j he
  have eq := congrArg Subtype.val he
  rcases tri i j with h | h | h
  · exact (ne_of_mem (A.mem_of_lt hM h) eq).elim
  · exact h
  · exact (ne_of_mem (A.mem_of_lt hM h) eq.symm).elim

theorem surjective : Function.Surjective (A.val hM) := by
  rintro ⟨x, hx⟩
  rw [← A.I_eq_omega hM] at hx
  obtain ⟨i, hi⟩ := A.cover hx
  exact ⟨i, Subtype.ext (A.unique zf_ext (A.val_spec hM i) hi)⟩

theorem bijective : Function.Bijective (A.val hM) := ⟨A.injective hM, A.surjective hM⟩

theorem lt_iff_mem (i j : M) : i < j ↔ (A.val hM i).val ∈ (A.val hM j).val := by
  refine ⟨A.mem_of_lt hM, fun h => ?_⟩
  obtain ⟨k, hk, hki⟩ := A.openMem (A.val_spec hM j) h
  have eq : k = i := A.injective hM (Subtype.ext (A.unique zf_ext (A.val_spec hM k) hki))
  exact eq ▸ hk

end Rows
end ZFOA.Source
