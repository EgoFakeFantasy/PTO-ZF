import Dots.Upper.Site
import Dots.Upper.Batch
import Dots.Upper.Write
import Dots.Upper.Open

/-! One black batch prepays arbitrarily many restorations. Each pop
uses the last pair of the remaining batch and restores its shorter prefix. -/
namespace Dots.Site

variable {L : ZFOA.Literal} {ι : Type} {a b c : Site L ι} {r s k e : Nat}
  {l : a.Obj → b.Obj}

def reserve (r : Nat) (a : Site L ι) : Prop := r ≤ a.state.now.q ∧ 3 ≤ a.n

def sky (r : Nat) (a : Site L ι) : Prop := reserve r a ∧ a.state.now.pin = none

private def paid (a : Site L ι) : State := a.state.control (a.state.now.q-1) a.state.now.pin

private def book (a : Site L ι) (k : Nat) : State := (paid a).batch a.n none (k+1)

private theorem book_q (ha : reserve (r+1) a) (k : Nat) : r ≤ (book a k).now.q := by
  rw [book, State.batch_q]
  exact Nat.le_sub_one_of_lt ha.1

private theorem book_carry (ha : reserve (r+1) a) (k : Nat) :
    Page.Carry r a.state.now (book a k).now 0 := by
  have sound : (paid a).now.Sound := { a.sound with }
  exact (Page.Carry.control a.state _ _ (Nat.le_sub_one_of_lt ha.1)).trans
    (Page.Carry.batch r sound a.n none (k+1))

/-- The book lives at offset zero, even after a pop has added an arbitrary
caller on the right. Its immutable history includes the pages needed later. -/
private structure Ready (r s k : Nat) {a b : Site L ι} (l : a.Obj → b.Obj) : Prop where
  left : Move r a b 0
  obj : left.obj = l
  pin : b.state.now.pin = a.state.now.pin
  source : reserve (r+1) a
  grade : s+1 ≤ r
  copy : Page.Carry r (book a k).now b.state.now 0
  past : (book a k).past <+: b.state.past

private theorem Ready.good (h : Ready r s k l) : reserve r b :=
  ⟨(le_min le_rfl (book_q h.source k)).trans h.copy.credit, h.left.level.symm ▸ h.source.2⟩

private theorem Ready.pop (h : Ready r s (k+1) l) (f : Move (s+1) b c e) :
    ∃ (d : Site L ι) (m : Move r a d 0) (g : Move s c d (book a k).now.width),
      Ready r s k m.obj ∧ g.obj ∘ f.obj ∘ l = m.obj := by
  let j := a.state.now.width + k
  let B := (book a k).now
  have pre := h.past.trans f.past
  have copy := (h.copy.weaken h.grade).trans f.toCarry
  have pivot := (paid a).batch_dot a.n none (Nat.lt_succ_self k)
  have first := (paid a).batch_dot a.n none (Nat.lt_succ_of_lt (Nat.lt_succ_self k))
  have last := (paid a).batch_dot a.n none (Nat.lt_succ_self (k+1))
  obtain ⟨key, hi, _, _, off⟩ := copy.dot first
  obtain ⟨mark, ht, tick, _, off'⟩ := copy.dot last
  have saved : c.state.past[mark.tick]? = some B := by
    have hp := (paid a).batch_past a.n none (Nat.lt_succ_self (k+1))
    obtain ⟨_, eq⟩ := pre
    rw [tick, ← eq]
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hp).choose).trans hp
  have hk : s < key.bound :=
    (le_min le_rfl (h.grade.trans ((Nat.le_of_lt h.source.1).trans a.origin.shape.now.q))).trans
      (copy.fund first hi)
  have hq : s < c.state.now.q := (le_min le_rfl (h.grade.trans (book_q h.source _))).trans copy.credit
  have hb : s < B.q := h.grade.trans (book_q h.source k)
  change key.off = e at off
  change mark.off = e at off'
  have same : (e+j,mark.off+j) ∈ c.state.now.graph.same := by
    rw [off']
    exact c.sound.same_refl (List.getElem?_eq_some_iff.mp hi).choose
  obtain ⟨d, _, g, keep, state, pin, _⟩ :=
    openFold hi ht saved pivot (congrArg (· + j) off) rfl same hq hk hb
  have restored := keep r (State.push_sound _ _ _)
  -- The actual future is the composite, but the high-grade embedding is
  -- the restored left prefix, not the clipped image of the caller.
  have path := ((h.left.weaken h.grade).trans f).weaken (Nat.le_succ s) |>.trans g
  have m : Move r a d 0 := { path with toCarry := (book_carry h.source k).trans restored }
  refine ⟨d, m, g, ⟨m, rfl, pin.trans (State.batch_pin _ _ _ _), h.source, h.grade,
    restored, ?_⟩, ?_⟩
  · exact (State.batch_prefix (paid a) a.n none (Nat.le_succ (k+1))).1.trans (pre.trans g.past)
  · rw [← h.obj]
    funext x
    induction x using Quotient.inductionOn with
    | _ i =>
      symm
      apply (d.obj_eq_iff _ _).mpr
      change (0+i.val,B.width+(e+(0+i.val))) ∈ d.state.now.graph.same
      rw [Nat.zero_add, state, off]
      have lt : i.val < j := i.isLt.trans_le (Nat.le_add_right _ _)
      exact Page.paste_prefix lt (lt.trans (List.getElem?_eq_some_iff.mp pivot).choose)
        ((Nat.add_lt_add_left lt e).trans (List.getElem?_eq_some_iff.mp hi).choose)

/-- Both versions use exactly the same book. A further condition on the
source may be carried along provided it is restored with the pin. -/
private def squares (Good : Nat → Site L ι → Prop)
    (forget : ∀ {r a}, Good r a → reserve r a)
    (restore : ∀ {r a b}, Good (r+1) a → reserve r b →
      b.state.now.pin = a.state.now.pin → Good r b) : (frame L ι).Squares Good where
  Ready r s k {a b} l := Good (r+1) a ∧ Site.Ready r s k l
  pay := by
    intro r s a k hs ha
    have hr := forget ha
    obtain ⟨b, state, m, _⟩ := write a none k (fun _ => none) (Nat.zero_lt_of_lt hr.1) rfl
    have left := m.weaken (Nat.le_sub_one_of_lt hr.1)
    refine ⟨b, left.obj, ha, left, rfl, ?_, hr, hs, ?_, ?_⟩
    · rw [state, State.batch_pin]; rfl
    · rw [state]; exact Page.Carry.refl _ _
    · rw [state]; exact List.prefix_rfl
  left := by
    rintro _ _ _ _ _ _ ⟨_, h⟩
    exact ⟨0, h.left, h.obj⟩
  good := by
    rintro _ _ _ _ _ _ ⟨ha, h⟩
    exact restore ha h.good h.pin
  pop := by
    rintro _ _ _ _ _ _ _ _ ⟨ha, h⟩ ⟨_, f, rfl⟩
    obtain ⟨d, m, g, hm, eq⟩ := h.pop f
    exact ⟨d, m.obj, g.obj, ⟨ha, hm⟩, ⟨_, g, rfl⟩, eq⟩

def reserveSquares (L : ZFOA.Literal) (ι : Type) : (frame L ι).Squares reserve :=
  squares reserve (fun h => h) (fun _ hb _ => hb)

def skySquares (L : ZFOA.Literal) (ι : Type) : (frame L ι).Squares sky :=
  squares sky (fun h => h.1) (fun ha hb pin => ⟨hb, pin.trans ha.2⟩)

/-- Regularity needs the physical image of the cursor, not just its class. -/
theorem ready_left (h : (reserveSquares L ι).Ready r s k l) :
    ∃ m : Move r a b 0, m.obj = l ∧ b.state.now.pin = a.state.now.pin :=
  ⟨h.2.left, h.2.obj, h.2.pin⟩

end Dots.Site
