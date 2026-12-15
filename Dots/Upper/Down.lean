import Dots.Upper.Site
import Dots.Generic.Regular

/-! Strong edges and colours on alias classes, and strict cursor resets. -/
namespace Dots.Site
open Relation

variable {L : ZFOA.Literal} {ι : Type} {a b c : Site L ι} {s d : Nat}

def Down (a : Site L ι) : a.Obj → a.Obj → Prop :=
  Quotient.lift₂ (fun i j : a.Slot => (i.val, j.val) ∈ a.state.now.graph.down)
    fun _ _ _ _ hi hj => propext
      ⟨fun h => a.sound.same_down_same (a.sound.same_symm hi) h hj,
       fun h => a.sound.same_down_same hi h (a.sound.same_symm hj)⟩

theorem down_obj (a : Site L ι) (i j : a.Slot) :
    a.Down (a.obj i) (a.obj j) ↔ (i.val, j.val) ∈ a.state.now.graph.down := Iff.rfl

theorem Down.trans {x y z : a.Obj} (h : a.Down x y) (k : a.Down y z) : a.Down x z := by
  induction x, y, z using Quotient.inductionOn₃ with
  | _ i j l => exact a.sound.down_trans h k

theorem Move.map_down (m : Move s a b d) {x y : a.Obj} (h : a.Down x y) :
    b.Down (m.obj x) (m.obj y) := by
  induction x, y using Quotient.inductionOn₂ with
  | _ i j => exact m.down h

def Black (a : Site L ι) : a.Obj → Prop :=
  Quotient.lift (fun i : a.Slot => ∃ z, a.state.now.dots[i.val]? = some z ∧ z.black = true) (by
    intro i j h
    obtain ⟨z,w,hi,hj,_⟩ := a.origin.now h
    rw [hi, hj]
    simp [a.origin.same_black hi hj h])

theorem black_obj (a : Site L ι) (i : a.Slot) :
    a.Black (a.obj i) ↔ ∃ z, a.state.now.dots[i.val]? = some z ∧ z.black = true := Iff.rfl

theorem Move.map_black (m : Move s a b d) {x : a.Obj} (h : a.Black x) : b.Black (m.obj x) := by
  induction x using Quotient.inductionOn with
  | _ i =>
    obtain ⟨z,hz,hb⟩ := (a.black_obj i).mp h
    obtain ⟨w,hw,_,he,_⟩ := m.dot hz
    exact (b.black_obj (m.slot i)).mpr ⟨w,hw,he.trans hb⟩

/-- A strict future is witnessed by a nonempty play at the same level. -/
def Later (b a : Site L ι) : Prop :=
  b.n = a.n ∧ TransGen (Step a.n) b.state a.state

private theorem acc_later {n : Nat} {u : State} (hu : Acc (TransGen (Step n)) u) :
    ∀ a : Site L ι, a.n = n → a.state = u → Acc Later a := by
  induction hu with
  | intro u _ ih =>
    rintro a hn rfl
    refine ⟨a, fun b h => ih b.state ?_ b (h.1.trans hn) rfl⟩
    exact hn ▸ h.2

theorem later_wf : WellFounded (Later (L := L) (ι := ι)) :=
  ⟨fun a => acc_later a.bad.acc_trans a rfl rfl⟩

theorem Later.trans_move (h : Later b a) (m : Move s b c d) : Later c a :=
  ⟨m.level.trans h.1, h.2.trans_right (h.1 ▸ m.future)⟩

theorem Move.trans_later (m : Move s a b d) (h : Later c b) : Later c a :=
  ⟨h.1.trans m.level, (m.level ▸ h.2 : TransGen (Step a.n) c.state b.state).trans_left m.future⟩

/-- The cursor selects an occurrence, but the pin names its entire class. -/
def pinned (a : Site L ι) (x : a.Obj) : Prop :=
  ∃ i : a.Slot, a.state.now.pin = some i.val ∧ a.obj i = x

private theorem reset_slot (i : a.Slot)
    (ok : (a.state.now.pin.all fun j => a.state.now.graph.down.contains (i.val,j)) = true) :
    ∃ b, ∃ m : Move a.n a b 0, Later b a ∧ b.state.now.q = a.n ∧ b.pinned (m.obj (a.obj i)) := by
  have hd : a.state.descend a.n i.val = some (a.state.control a.n (some i.val)) := by
    unfold State.descend
    rw [ok]
    simp [guard, i.isLt]
  have hs : Step a.n (a.state.control a.n (some i.val)) a.state := by
    refine ⟨3 * i.val, ?_⟩
    simpa [step, Nat.mul_div_cancel_left] using hd
  let b : Site L ι := {
    a with state := a.state.control a.n (some i.val)
           bad := a.bad.persist (.single hs)
           origin := a.origin.descend hd
           sound := ⟨a.sound.same_bounds, a.sound.down_bounds, a.sound.same_refl,
             a.sound.same_symm, a.sound.same_trans, a.sound.down_trans, a.sound.same_down_same⟩
           fresh := a.fresh }
  have m : Move a.n a b 0 := {
    toCarry := Page.Carry.control a.state a.n (some i.val) le_rfl
    level := rfl
    future := .single hs
    ledger := fun _ h => h
    past := List.prefix_rfl
    frozen := fun _ _ => rfl }
  exact ⟨b, m, ⟨rfl, .single hs⟩, rfl, m.slot i, congrArg some (Nat.zero_add i.val).symm, rfl⟩

theorem reset_sky (hp : a.state.now.pin = none) (u : a.Obj) :
    ∃ b, ∃ m : Move a.n a b 0, Later b a ∧ b.state.now.q = a.n ∧ b.pinned (m.obj u) := by
  induction u using Quotient.inductionOn with
  | _ i => exact reset_slot i (by simp [hp])

theorem reset_down {x u : a.Obj} (hp : a.pinned x) (hu : a.Down u x) :
    ∃ b, ∃ m : Move a.n a b 0, Later b a ∧ b.state.now.q = a.n ∧ b.pinned (m.obj u) := by
  obtain ⟨j,hj,rfl⟩ := hp
  induction u using Quotient.inductionOn with
  | _ i =>
    apply reset_slot i
    rw [hj]
    exact List.contains_iff_mem.mpr ((a.down_obj i j).mp hu)

end Dots.Site
