import Dots.Upper.Labels.Labels
import Dots.Upper.Write

/-! A whole row, a labelled head, or a black enclosure costs one write. -/
namespace Dots.Site.Label

variable {L : ZFOA.Literal} {a b : Site L Label}

private theorem oldSlot {s : Nat} (m : Move s a b 0) (i : a.Slot) :
    b.At i.val (m.obj (a.obj i)) := by
  simpa only [Nat.zero_add] using (show a.At i.val (a.obj i) from ⟨i.isLt,rfl⟩).map m

private theorem white {p : State} {N u j k : Nat} {l : Label}
    (hb : b.state = p.batch N (some u) k) (hj : j < k)
    (tag : b.label (p.past.length+j) = some l) :
    ∃ y, b.At (p.now.width+j) y ∧ ¬b.Black y ∧ Has b y l := by
  have hd : b.state.now.dots[p.now.width+j]? = some ⟨false,p.past.length+j,0,N⟩ := by
    rw [hb]; exact p.batch_dot N (some u) hj
  let i : b.Slot := ⟨_,(List.getElem?_eq_some_iff.mp hd).choose⟩
  have hi : b.At (p.now.width+j) (b.obj i) := ⟨i.isLt,rfl⟩
  refine ⟨b.obj i,hi,?_,_,_,hi,hd,tag⟩
  rw [b.black_obj]
  simp [i,hd]

/-- All predecessors in the row are certified in the very same final page. -/
theorem draw {x W : a.Obj} (h : a.Down x W) (hw : a.Black W) (n : Nat)
    (q : 0 < a.state.now.q) :
    ∃ (b : Site L Label) (m : Move (a.state.now.q-1) a b 0) (y : b.Obj),
      Row b n y ∧ b.Down y (m.obj W) ∧ ¬b.Black y := by
  induction x, W using Quotient.inductionOn₂ with
  | _ i w =>
    obtain ⟨z,hz,black⟩ := (a.black_obj w).mp hw
    let p := a.state.control (a.state.now.q-1) a.state.now.pin
    obtain ⟨b,hb,m,tags,_⟩ := a.write (some i.val) n (fun j => some (.row j)) q
      (by simp [i.isLt])
    have cert : ∀ j < n+1, ∃ y, b.At (p.now.width+j) y ∧ Row b j y ∧ ¬b.Black y := by
      intro j
      induction j with
      | zero =>
        intro hj
        obtain ⟨y,hy,wy,ty⟩ := white hb hj (tags 0 hj)
        exact ⟨y,hy,by rw [Row]; exact ⟨wy,ty⟩,wy⟩
      | succ j ih =>
        intro hj
        obtain ⟨y,hy,wy,ty⟩ := white hb hj (tags _ hj)
        obtain ⟨v,hv,rv,_⟩ := ih (Nat.lt_of_succ_lt hj)
        refine ⟨y,hy,?_,wy⟩
        rw [Row]
        refine ⟨wy,ty,v,(hv.down hy).mpr ?_,rv⟩
        rw [hb]
        exact p.batch_chain a.n _ (Nat.lt_succ_self j) hj
    obtain ⟨y,hy,ry,wy⟩ := cert n (Nat.lt_succ_self n)
    refine ⟨b,m,y,ry,(hy.down (oldSlot m w)).mpr ?_,wy⟩
    rw [hb]
    exact State.batch_white_upper (a := p) a.n hz black ((a.down_obj i w).mp h) (Nat.lt_succ_self n)

/-- Use `.numbers` or `.answers` to place the corresponding head above `W`. -/
theorem drawHead (W : a.Obj) (l : Label) (q : 0 < a.state.now.q) :
    ∃ (b : Site L Label) (m : Move (a.state.now.q-1) a b 0) (y : b.Obj),
      Has b y l ∧ b.Down (m.obj W) y ∧ ¬b.Black y := by
  induction W using Quotient.inductionOn with
  | _ w =>
    obtain ⟨b,hb,m,tags,_⟩ := a.write (some w.val) 0 (fun _ => some l) q (by simp [w.isLt])
    obtain ⟨y,hy,wy,ty⟩ := white hb (Nat.lt_succ_self 0) (tags 0 (Nat.lt_succ_self 0))
    refine ⟨b,m,y,ty,((oldSlot m w).down hy).mpr ?_,wy⟩
    rw [hb]
    exact State.batch_white_lower a.n w.isLt (Nat.lt_succ_self 0)

/-- A black birth encloses every old alias class. -/
theorem enclose (a : Site L Label) (q : 0 < a.state.now.q) :
    ∃ (b : Site L Label) (m : Move (a.state.now.q-1) a b 0) (y : b.Obj),
      b.Black y ∧ ∀ x, b.Down (m.obj x) y := by
  obtain ⟨b,hb,m,_,_⟩ := a.write none 0 (fun _ => none) q rfl
  let p := a.state.control (a.state.now.q-1) a.state.now.pin
  have hd : b.state.now.dots[p.now.width]? = some ⟨true,p.past.length,0,a.n⟩ := by
    rw [hb]; exact p.batch_dot a.n none (Nat.lt_succ_self 0)
  let i : b.Slot := ⟨_,(List.getElem?_eq_some_iff.mp hd).choose⟩
  refine ⟨b,m,b.obj i,(b.black_obj i).mpr ⟨_,hd,rfl⟩,fun x => ?_⟩
  induction x using Quotient.inductionOn with
  | _ j =>
    apply ((oldSlot m j).down (show b.At p.now.width (b.obj i) from ⟨i.isLt,rfl⟩)).mpr
    rw [hb]
    exact State.batch_black (a := p) a.n j.isLt (Nat.lt_succ_self 0)

end Dots.Site.Label
