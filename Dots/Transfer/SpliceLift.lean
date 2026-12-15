import Dots.Transfer.Binding

namespace Dots.Binding
open FFL FirstOrder SetTheory ZFOA

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  [ORingStructure (N V)] {A : Ops (N V)} {D : Table V} {n : Nat} (B : Binding D A n)
  {a b : N V}
include B

theorem copy {f : N V → N V} {g : V → V} (e : ∀ i, g i.val = (f i).val)
    (h : A.Copy a b f) : D.Copy a.val b.val g := by
  constructor
  all_goals simp only [B.width, allBelow, B.lt, e, B.tick, B.idx, B.off, B.add, Subtype.val_inj]
  · exact fun i hi => (h i hi).1
  · exact fun i hi => (h i hi).2.1
  · exact fun i hi j hj => ((h i hi).2.2.2 j hj).1
  · exact fun i hi => (h i hi).2.2.1
  · exact fun i hi j hj => ((h i hi).2.2.2 j hj).2

theorem copy_id (h : A.Copy a b id) : D.Copy a.val b.val id :=
  B.copy (fun _ => rfl) h

theorem cut (h : A.Cut a b) : D.Cut a.val b.val := by
  obtain ⟨hb, width, copy, keep, edges⟩ := h
  refine ⟨(B.node b).mpr hb, ?_, ?_, ?_, ?_, B.copy_id copy, ?_, ?_, ?_⟩
  · rw [B.width, B.width, width]
  · simp only [B.width, allBelow, B.lt, B.dark]
    exact fun i hi => (keep i hi).1
  · intro i j hij
    obtain ⟨hi, hj⟩ := B.sameNat _ _ _ hij
    exact (B.same a ⟨i,hi⟩ ⟨j,hj⟩).mpr ((edges _ _).1 ((B.same b _ _).mp hij))
  · intro i j hij
    obtain ⟨hi, hj⟩ := B.downNat _ _ _ hij
    exact (B.down a ⟨i,hi⟩ ⟨j,hj⟩).mpr ((edges _ _).2 ((B.down b _ _).mp hij))
  · simp only [B.width, allBelow, B.lt, B.off, Subtype.val_inj]
    exact fun i hi => (keep i hi).2.1
  · simp only [B.width, allBelow, B.lt, B.bound, Subtype.val_inj]
    exact fun i hi => (keep i hi).2.2.1
  · simp only [B.width, allBelow, B.lt, B.bridge]
    exact fun i hi => (keep i hi).2.2.2

theorem splice {p c z : V} (h : D.join p c z) : D.Splice p c z := by
  obtain ⟨hp, hc, hz⟩ := B.joinNat _ _ _ h
  let P : N V := ⟨p,hp⟩
  let C : N V := ⟨c,hc⟩
  let Z : N V := ⟨z,hz⟩
  obtain ⟨np, _, nz, left, right, split, keep, hidden, next, clip, ctrl, pin⟩ :=
    (B.join P C Z).mp h
  change D.Splice P.val C.val Z.val
  refine ⟨B.copy_id left, B.copy ?_ right, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [B.width, B.add]
  · simp only [B.width, allBelow, exBelow, B.lt, B.add, Subtype.val_inj]
    exact split
  · simp only [B.width, allBelow, B.lt, B.off, Subtype.val_inj]
    exact fun i hi => (keep i hi).1
  · simp only [B.width, allBelow, B.lt, B.bridge]
    exact fun i hi => (keep i hi).2.1
  · simp only [B.width, allBelow, B.lt, B.bound, Subtype.val_inj]
    exact fun i hi => (keep i hi).2.2
  · simp only [B.width, allBelow, B.lt, B.add, B.off, Ne, ← B.zero, Subtype.val_inj]
    exact hidden
  · simp only [B.width, allBelow, B.lt, B.add, B.bridge, ← B.succ_eq, Subtype.val_inj]
    exact next
  · simp only [B.width, allBelow, B.lt, B.add, B.bound, B.ctrl]
    intro j hj x hx
    let X : N V := ⟨x,B.natural x hx⟩
    rw [B.ctrl X, B.lt, B.lt, B.lt]
    exact clip j hj X ((B.node X).mp hx)
  · have pp := (B.node P).mpr np
    have zz := (B.node Z).mpr nz
    have eq : D.ctrl Z.val = D.ctrl P.val := by rw [B.ctrl, B.ctrl, ctrl]
    apply Nat.le_antisymm <;> apply Nat.le_of_not_lt
    · rw [← B.small _ pp _ zz, eq, B.small _ pp _ pp]
      exact Nat.lt_irrefl _
    · rw [← B.small _ zz _ pp, eq, B.small _ pp _ pp]
      exact Nat.lt_irrefl _
  · intro i
    have iff (hi : i ∈ (ω : V)) :=
      (B.pin Z ⟨i,hi⟩).trans ((pin _).trans (B.pin P _).symm)
    exact ⟨fun hi => (iff (B.pinNat _ _ hi)).mp hi, fun hi => (iff (B.pinNat _ _ hi)).mpr hi⟩

end Dots.Binding
