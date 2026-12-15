import Dots.SetTheory.Assignment

/-! Concatenate two internal assignments. The arithmetic of ordinal addition
is needed only to partition the output slots; no subtraction is required. -/
namespace Dots
open FFL FirstOrder SetTheory ZFOA

variable {V : Type*} [SetStructure V]

structure JoinLayout (add : V → V → V) (m n w : V) : Prop where
  left : ∀ i ∈ m, i ∈ w
  right : ∀ j ∈ n, add m j ∈ w
  disjoint : ∀ j ∈ n, add m j ∉ m
  inj : ∀ j ∈ n, ∀ k ∈ n, add m j = add m k → j = k
  cover : ∀ i ∈ w, i ∈ m ∨ ∃ j ∈ n, i = add m j

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {add : V → V → V} {m n w : V}

/-- Replacement only needs the two input reads, so the result holds even
without hypotheses on the graphs outside the prescribed input slots. -/
theorem JoinLayout.concat [ℒₛₑₜ-function₂ add] (L : JoinLayout add m n w) (β α : V) :
    ∃! η, Assigned w η ∧ (∀ i ∈ m, β ‘ i = η ‘ i) ∧ ∀ j ∈ n, α ‘ j = η ‘ (add m j) := by
  let R (y i : V) := (i ∈ m → β ‘ i = y) ∧ (∀ j ∈ n, i = add m j → α ‘ j = y) ∧
    (i ∉ w → y = 0)
  have unique (i : V) : ∃! y, R y i := by
    by_cases hi : i ∈ w
    · rcases L.cover i hi with h | ⟨j,hj,rfl⟩
      · refine ⟨β ‘ i, ⟨fun _ => rfl, ?_, fun no => (no hi).elim⟩, fun y hy => (hy.1 h).symm⟩
        rintro j hj rfl
        exact (L.disjoint j hj h).elim
      · refine ⟨α ‘ j, ⟨fun h => (L.disjoint j hj h).elim, ?_, fun no => (no hi).elim⟩,
          fun y hy => (hy.2.1 j hj rfl).symm⟩
        intro k hk eq
        rw [L.inj j hj k hk eq]
    · refine ⟨0, ⟨fun h => (hi (L.left i h)).elim, ?_, fun _ => rfl⟩, fun y hy => hy.2.2 hi⟩
      rintro j hj rfl
      exact (hi (L.right j hj)).elim
  let F (i : V) := (unique i).exists.choose
  have slot (y i : V) : y = F i ↔ R y i :=
    ⟨fun e => e.symm ▸ (unique i).exists.choose_spec,
      fun h => (unique i).unique h (unique i).exists.choose_spec⟩
  have graph : ℒₛₑₜ-relation R := by unfold R; definability_only
  have hF : ℒₛₑₜ-function₁ F := Language.Definable.of_iff graph (fun _ => slot _ _)
  obtain ⟨η,⟨hη,vals⟩,uniq⟩ := Assigned.existsUnique w F hF
  refine ⟨η, ⟨hη, fun i hi => ((slot _ _).mp (vals i (L.left i hi))).1 hi,
    fun j hj => ((slot _ _).mp (vals _ (L.right j hj))).2.1 j hj rfl⟩, ?_⟩
  rintro ξ ⟨hξ,left,right⟩
  apply uniq ξ
  refine ⟨hξ, fun i hi => (slot _ _).mpr ⟨left i, ?_, fun no => (no hi).elim⟩⟩
  rintro j hj rfl
  exact right j hj

end Dots
