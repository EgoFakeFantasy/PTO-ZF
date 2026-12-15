import Dots.Upper.Key
import Dots.Upper.Write

/-! The last birth bookmarks the preceding batch, including its spare dot.
Any earlier tagged birth in the batch can use that same bookmark. -/
namespace Dots.Site

variable {L : ZFOA.Literal} {ι : Type}

theorem batch_key (a : Site L ι) {b : Site L ι} {s j k : Nat} {l : ι} {x : Option Nat}
    (fuel : s+1 ≤ a.state.now.q)
    (state : b.state = (a.state.control (a.state.now.q-1) a.state.now.pin).batch a.n x (k+2))
    (hj : j < k) (tag : b.label (a.state.past.length+j) = some l) :
    ∃ p : b.Obj, Key b s p l (a.state.now.width+j) 0 ∧ (b.Black p ↔ x = none) := by
  let c := a.state.control (a.state.now.q-1) a.state.now.pin
  let B := (c.batch a.n x (k+1)).now
  have sound : B.Sound := State.push_sound _ _ _
  have carry : Page.Carry s B b.state.now 0 := by
    rw [state, State.batch]
    exact Page.Carry.push s sound _ _
  have stored : Stored b B 0 := by
    refine ⟨?_, sound, carry.toMap⟩
    rw [state]
    exact ⟨_, _, c.batch_dot a.n x (Nat.lt_succ_self (k+1)), rfl,
      c.batch_past a.n x (Nat.lt_succ_self (k+1))⟩
  have q : s ≤ B.q := by
    unfold B
    rw [State.batch_q]
    exact Nat.le_sub_one_of_lt fuel
  have bound : s ≤ a.n := (Nat.le_of_lt fuel).trans a.origin.shape.now.q
  have dot : b.state.now.dots[a.state.now.width+j]? =
      some ⟨x.isNone, a.state.past.length+j, 0, a.n⟩ := by
    rw [state]
    exact c.batch_dot a.n x (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hj))
  let i : b.Slot := ⟨_, (List.getElem?_eq_some_iff.mp dot).choose⟩
  refine ⟨b.obj i, ?_, ?_⟩
  · refine ⟨?_, B, _, _, _, stored, carry, q, c.batch_dot a.n x (Nat.lt_succ_of_lt hj),
      rfl, tag, bound, Nat.add_lt_add_left hj _, c.batch_dot a.n x (Nat.lt_succ_self k), rfl, bound⟩
    rw [Nat.zero_add]
    exact ⟨i.isLt, rfl⟩
  · rw [b.black_obj]
    simp [i, dot]

theorem white (a : Site L ι) (s : Nat) (l : ι) (x : a.Obj) (fuel : s+1 ≤ a.state.now.q) :
    ∃ (b : Site L ι) (m : Move s a b 0) (p : b.Obj),
      Key b s p l a.state.now.width 0 ∧ ¬ b.Black p ∧ b.Down (m.obj x) p ∧
      ∀ y, a.Black y → a.Down x y → b.Down p (m.obj y) := by
  induction x using Quotient.inductionOn with
  | _ i =>
    obtain ⟨b, state, move, tags, _⟩ := a.write (some i.val) 2
      (fun j => if j = 0 then some l else none) (Nat.zero_lt_of_lt fuel) (by simp [i.isLt])
    obtain ⟨p, key, colour⟩ := a.batch_key fuel state (Nat.lt_succ_self 0) (tags 0 (by decide))
    let m := move.weaken (Nat.le_sub_one_of_lt fuel)
    have pt := key.1
    rw [Nat.zero_add] at pt
    refine ⟨b, m, p, key, ?_, ?_, ?_⟩
    · simp [colour]
    · have src : a.At i.val (a.obj i) := ⟨i.isLt, rfl⟩
      apply ((src.map m).down pt).mpr
      rw [Nat.zero_add, state]
      exact State.batch_white_lower (j := 0) a.n i.isLt (by decide)
    · intro y
      induction y using Quotient.inductionOn with
      | _ w =>
        intro black down
        obtain ⟨z, hz, dark⟩ := (a.black_obj w).mp black
        have dst : a.At w.val (a.obj w) := ⟨w.isLt, rfl⟩
        apply (pt.down (dst.map m)).mpr
        rw [Nat.zero_add, state]
        exact State.batch_white_upper (j := 0) a.n hz dark ((a.down_obj i w).mp down) (by decide)

end Dots.Site
