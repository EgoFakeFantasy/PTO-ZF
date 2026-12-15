import Dots.Coding.Code

/-! Table projections on natural keys. A failed decode reads as the empty
zero-control page; missing dots and bookmarks have numeric value zero. -/
namespace Dots.Fields
open Primrec

private def state (a : Nat) : State := (Encodable.decode a).getD (seed 0)
private def page (a : Nat) : Page := (state a).now
private def slot (a i : Nat) : Option Dot := (page a).dots[i]?

def width (a : Nat) : Nat := (page a).width
def ctrl (a : Nat) : Nat := (page a).q
def pin (a i : Nat) : Prop := (page a).pin = some i
def dark (a i : Nat) : Prop := (slot a i).map Dot.black = some true
def off (a i : Nat) : Nat := ((slot a i).map Dot.off).getD 0
def bound (a i : Nat) : Nat := ((slot a i).map Dot.bound).getD 0
def idx (a i : Nat) : Nat := ((slot a i).map (fun z => i - z.off)).getD 0

/-- The key of a bookmark includes only the history preceding that bookmark. -/
private def saved (past : List Page) (t : Nat) : Option Nat :=
  past[t]?.map fun r => Encodable.encode (State.mk (past.take t) r)

def tick (a i : Nat) : Nat :=
  ((slot a i).bind (fun z => saved (state a).past z.tick)).getD 0

def bridge (a i : Nat) : Prop := (page a).bridge i (off a i) = true
def same (a i j : Nat) : Prop := (page a).graph.same.contains (i,j) = true
def down (a i j : Nat) : Prop := (page a).graph.down.contains (i,j) = true

private theorem state_primrec : Primrec state :=
  option_getD.comp Primrec.decode (const (seed 0))

private theorem page_primrec : Primrec page := State.now_primrec.comp state_primrec

private theorem slot_primrec : Primrec₂ slot :=
  .mk (list_getElem?.comp (Page.dots_primrec.comp (page_primrec.comp fst)) snd)

theorem width_primrec : Primrec width := Page.width_primrec.comp page_primrec
theorem ctrl_primrec : Primrec ctrl := Page.q_primrec.comp page_primrec

theorem pin_primrec : PrimrecRel pin :=
  Primrec.eq.comp (Page.pin_primrec.comp (page_primrec.comp fst)) (option_some.comp snd)

theorem dark_primrec : PrimrecRel dark :=
  Primrec.eq.comp ((option_map₁ Dot.black_primrec).comp (slot_primrec.comp fst snd))
    (const (some true))

theorem off_primrec : Primrec₂ off :=
  option_getD.comp₂ ((option_map₁ Dot.off_primrec).comp₂ slot_primrec) (.const 0)

theorem bound_primrec : Primrec₂ bound :=
  option_getD.comp₂ ((option_map₁ Dot.bound_primrec).comp₂ slot_primrec) (.const 0)

theorem idx_primrec : Primrec₂ idx :=
  .mk (option_getD.comp (option_map (slot_primrec.comp fst snd)
    (nat_sub.comp (snd.comp fst) (Dot.off_primrec.comp snd)).to₂) (const 0))

private theorem saved_primrec : Primrec₂ saved :=
  .mk (option_map (list_getElem?.comp fst snd) (Primrec.encode.comp (State.mk_primrec.comp
    (list_take.comp (snd.comp fst) (fst.comp fst)) snd)).to₂)

theorem tick_primrec : Primrec₂ tick :=
  .mk (option_getD.comp (option_bind (slot_primrec.comp fst snd) (saved_primrec.comp
    (State.past_primrec.comp (state_primrec.comp (fst.comp fst))) (Dot.tick_primrec.comp snd)).to₂)
    (const 0))

theorem bridge_primrec : PrimrecRel bridge := by
  have test : Primrec₂ (fun (x : Nat × Nat) (z : Dot) => z.off == off x.1 x.2 && z.black) :=
    .mk (Primrec.and.comp (Primrec.beq.comp (Dot.off_primrec.comp snd)
      (off_primrec.comp (fst.comp fst) (snd.comp fst))) (Dot.black_primrec.comp snd))
  have next := slot_primrec.comp fst (Primrec.succ.comp snd)
  refine PrimrecPred.of_eq (Primrec.eq.comp (option_casesOn next (const false) test) (const true)) ?_
  intro x
  unfold bridge Page.bridge slot
  cases (page x.1).dots[x.2+1]? <;> rfl

theorem same_primrec : PrimrecPred fun x : Nat × Nat × Nat => same x.1 x.2.1 x.2.2 :=
  Primrec.eq.comp (list_contains.comp (Graph.same_primrec.comp
    (Page.graph_primrec.comp (page_primrec.comp fst))) snd) (const true)

theorem down_primrec : PrimrecPred fun x : Nat × Nat × Nat => down x.1 x.2.1 x.2.2 :=
  Primrec.eq.comp (list_contains.comp (Graph.down_primrec.comp
    (Page.graph_primrec.comp (page_primrec.comp fst))) snd) (const true)

open Encodable

private theorem state_encode (a : State) : state (encode a) = a := by simp [state]
private theorem page_encode (a : State) : page (encode a) = a.now := by rw [page, state_encode]

theorem width_encode (a : State) : width (encode a) = a.now.width := by rw [width, page_encode]
theorem ctrl_encode (a : State) : ctrl (encode a) = a.now.q := by rw [ctrl, page_encode]

theorem pin_encode (a : State) (i : Nat) : pin (encode a) i ↔ a.now.pin = some i := by
  rw [pin, page_encode]

theorem same_encode (a : State) (i j : Nat) :
    same (encode a) i j ↔ a.now.graph.same.contains (i,j) = true := by rw [same, page_encode]

theorem down_encode (a : State) (i j : Nat) :
    down (encode a) i j ↔ a.now.graph.down.contains (i,j) = true := by rw [down, page_encode]

variable {a : State} {i : Nat} {z : Dot} {r : Page}

theorem dark_encode (hz : a.now.dots[i]? = some z) : dark (encode a) i ↔ z.black = true := by
  simp [dark, slot, page_encode, hz]

theorem off_encode (hz : a.now.dots[i]? = some z) : off (encode a) i = z.off := by
  simp [off, slot, page_encode, hz]

theorem bound_encode (hz : a.now.dots[i]? = some z) : bound (encode a) i = z.bound := by
  simp [bound, slot, page_encode, hz]

theorem idx_encode (hz : a.now.dots[i]? = some z) : idx (encode a) i = i - z.off := by
  simp [idx, slot, page_encode, hz]

theorem tick_encode (hz : a.now.dots[i]? = some z) (hr : a.past[z.tick]? = some r) :
    tick (encode a) i = encode (State.mk (a.past.take z.tick) r) := by
  simp [tick, slot, page_encode, hz, saved, state_encode, hr]

theorem bridge_encode (hz : a.now.dots[i]? = some z) :
    bridge (encode a) i ↔ a.now.bridge i z.off = true := by
  rw [bridge, page_encode, off_encode hz]

end Dots.Fields
