import Dots.Transfer.FoldLift
import Dots.Transfer.WriteLift

/-! A numerical certificate is sufficient for the set-theoretic safety
argument. The only induction predicate on the public game is accessibility. -/
namespace Dots.Binding
open FFL FirstOrder SetTheory ZFOA ArithmeticPullback
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  [ORingStructure (N V)] {D : Table V} {A : Ops (N V)} {n : Nat} (B : Binding D A n)

include B

theorem drops {a z : N V} (h : A.Drops a z) : D.Drops a.val z.val := by
  obtain ⟨cut,i,p,down⟩ := h
  refine ⟨B.cut cut,i.val,(B.pin z i).mpr p,fun j hj => ?_⟩
  let x : N V := ⟨j,B.pinNat _ _ hj⟩
  exact (B.down a i x).mpr (down x ((B.pin a x).mp hj))

theorem laws (basic : A.Basic) (bounds : A.Bounded) (cases : A.Cases)
    (acc : ∀ a : N V, A.node a → (∀ z : N V, A.node z → A.edge z a → z.val ∈ D.good) → a.val ∈ D.good) :
    D.Laws n where
  toLayout := B.layout basic
  scope a ha i hi := by
    let x : N V := ⟨a,B.natural _ ha⟩
    let y : N V := ⟨i,B.pinNat _ _ hi⟩
    have small := (basic x ((B.node x).mp ha)).2.2.1 y ((B.pin x y).mp hi)
    change y.val ∈ D.width x.val
    rw [B.width,B.lt]
    exact small
  unique a ha i j hi hj := by
    let x : N V := ⟨a,B.natural _ ha⟩
    let y : N V := ⟨i,B.pinNat _ _ hi⟩
    let z : N V := ⟨j,B.pinNat _ _ hj⟩
    exact congrArg Subtype.val ((basic x ((B.node x).mp ha)).2.2.2 y z
      ((B.pin x y).mp hi) ((B.pin x z).mp hj))
  splice _ _ _ := B.splice
  progress a ha next := by
    let x : N V := ⟨a,B.natural _ ha⟩
    have hx := (B.node x).mp ha
    refine acc x hx fun z _ edge => next z.val ?_
    rcases cases x z hx edge with d | w | f
    · exact .inl (B.drops d)
    · exact .inr (.inl (B.writes bounds hx w))
    · exact .inr (.inr (B.fold hx f))

/-- There is nothing to pay for on the empty sheet. -/
theorem empty {a : N V} (node : A.node a) (width : A.width a = 0)
    (blank : ∀ i j, ¬ A.same a i j ∧ ¬ A.down a i j) : ∃ α, D.Correct n a.val α := by
  have w := (B.width a).trans ((congrArg Subtype.val width).trans B.zero)
  obtain ⟨α,⟨assigned,_⟩,_⟩ := Assigned.existsUnique (D.width a.val) (fun _ => (0 : V)) (by definability)
  refine ⟨α,⟨(B.node a).mpr node,assigned,?_,?_,?_⟩,?_,?_⟩
  · simp [w,zero_def]
  · intro i j e
    obtain ⟨hi,hj⟩ := B.sameNat _ _ _ e
    exact ((blank ⟨i,hi⟩ ⟨j,hj⟩).1 ((B.same _ _ _).mp e)).elim
  · intro i j e
    obtain ⟨hi,hj⟩ := B.downNat _ _ _ e
    exact ((blank ⟨i,hi⟩ ⟨j,hj⟩).2 ((B.down _ _ _).mp e)).elim
  · simp [Table.Incoming,w,zero_def]
  · simp [w,zero_def]

end Dots.Binding
