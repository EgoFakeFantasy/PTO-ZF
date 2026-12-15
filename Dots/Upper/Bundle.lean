import Dots.Upper.Write
import Dots.Upper.Down
import Dots.Upper.Key

/-! A collecting pair consists of a key and its black neighbour. A third
surface dot lets us restore both, through the bookmark of the fourth. -/
namespace Dots.Site

variable {L : ZFOA.Literal} {ι : Type} {a b : Site L ι} {r s j d e : Nat} {p Q : a.Obj}

/-- The positions `j, j+1, j+2` belong to the frozen page. The live copy
may be nested at displacement `d`. No label is required for the key. -/
def Bundle (a : Site L ι) (s : Nat) (p Q : a.Obj) (j d : Nat) : Prop :=
  a.At (d+j) p ∧ a.At (d+(j+1)) Q ∧ ∃ (B : Page) (h u g : Dot),
    Stored a B d ∧ Page.Carry s B a.state.now d ∧ s ≤ B.q ∧
    B.dots[j]? = some h ∧ h.off = 0 ∧ h.black = true ∧ s ≤ h.bound ∧
    B.dots[j+1]? = some u ∧ u.off = 0 ∧ u.black = true ∧ s ≤ u.bound ∧
    B.dots[j+2]? = some g ∧ g.off = 0 ∧ s ≤ g.bound

theorem Bundle.map (h : Bundle a s p Q j d) (m : Move s a b e) :
    Bundle b s (m.obj p) (m.obj Q) j (e+d) := by
  obtain ⟨hp,hQ,B,k,u,g,stored,carry,rest⟩ := h
  refine ⟨?_,?_,B,k,u,g,stored.map m,carry.trans m.toCarry,rest⟩
  · rw [Nat.add_assoc]; exact hp.map m
  · rw [Nat.add_assoc]; exact hQ.map m

/-- The one write prepays the pair and places every old object below the key. -/
theorem Bundle.create (a : Site L ι) (tags : Nat → Option ι) (hr : r+1 ≤ a.state.now.q) :
    ∃ (b : Site L ι) (m : Move r a b 0) (p Q : b.Obj), Bundle b r p Q a.state.now.width 0 ∧
      (∀ x, b.Down (m.obj x) p) ∧ b.Black Q ∧ b.state.now.pin = a.state.now.pin ∧
      r ≤ b.state.now.q ∧ b.label (a.state.past.length+1) = tags 1 := by
  obtain ⟨b,hb,m,tags',_⟩ := write a none 3 tags (Nat.zero_lt_of_lt hr) rfl
  let A := a.state.control (a.state.now.q-1) a.state.now.pin
  let B := A.batch a.n none 3
  let j := a.state.now.width
  have paid : r ≤ a.state.now.q-1 := Nat.le_sub_one_of_lt hr
  have fund : r ≤ a.n := (Nat.le_of_lt hr).trans a.origin.shape.now.q
  have sound : B.now.Sound := State.push_sound _ _ _
  have carry : Page.Carry r B.now b.state.now 0 := by
    rw [hb]; exact Page.Carry.push r sound _ _
  have stored : Stored b B.now 0 := by
    refine ⟨⟨j+3,⟨true,A.past.length+3,0,a.n⟩,?_,rfl,?_⟩,sound,carry.toMap⟩
    · rw [hb]; exact A.batch_dot a.n none (show 3 < 4 by decide)
    · rw [hb]; exact A.batch_past a.n none (show 3 < 4 by decide)
  have width : b.state.now.width = j+4 := by rw [hb,State.batch_width]; rfl
  let i : b.Slot := ⟨j, by omega⟩
  let l : b.Slot := ⟨j+1, by omega⟩
  refine ⟨b,m.weaken paid,b.obj i,b.obj l,?_,?_,?_,?_,?_,tags' 1 (by decide)⟩
  · refine ⟨?_,?_,B.now,_,_,_,stored,carry,?_,A.batch_dot a.n none (show 0 < 3 by decide),
      rfl,rfl,fund,A.batch_dot a.n none (show 1 < 3 by decide),rfl,rfl,fund,
      A.batch_dot a.n none (show 2 < 3 by decide),rfl,fund⟩
    · rw [Nat.zero_add]; exact ⟨i.isLt,rfl⟩
    · rw [Nat.zero_add]; exact ⟨l.isLt,rfl⟩
    · rw [State.batch_q]; exact paid
  · intro x
    induction x using Quotient.inductionOn with
    | _ w =>
      change (0+w.val,j) ∈ b.state.now.graph.down
      rw [Nat.zero_add,hb]
      exact State.batch_black (a := A) a.n w.isLt (show 0 < 4 by decide)
  · apply (b.black_obj l).mpr
    change ∃ z, b.state.now.dots[j+1]? = some z ∧ z.black = true
    rw [hb]
    exact ⟨_,A.batch_dot a.n none (show 1 < 4 by decide),rfl⟩
  · rw [hb,State.batch_pin]; rfl
  · rw [hb,State.batch_q]; exact paid

end Dots.Site
