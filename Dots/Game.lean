import Dots.Graph
import Mathlib.Data.Nat.Pairing
import Dots.History.Replay

/-! Bookmarks are immutable snapshots. `off` and `bound` flatten the brackets:
the start of a dot's own scope and the minimum credit of its enclosing folds.
Slot indices below are zero based; the public numbers in DOTS.md start at one. -/
namespace Dots
open ZFOA

structure Dot where
  black : Bool
  tick : Nat
  off : Nat
  bound : Nat
  deriving DecidableEq, Repr

structure Page where
  dots : List Dot
  graph : Graph
  q : Nat
  pin : Option Nat
  deriving Repr

structure State where
  past : List Page
  now : Page
  deriving Repr

abbrev Page.width (p : Page) := p.dots.length

def seed (n : Nat) : State := ⟨[], ⟨[], ⟨[],[]⟩, n, none⟩⟩

def State.control (a : State) (q : Nat) (pin : Option Nat) : State :=
  { a with now := { a.now with q, pin } }

def State.descend (a : State) (n i : Nat) : Option State := do
  guard (i < a.now.width)
  guard (a.now.pin.all fun j => a.now.graph.down.contains (i,j))
  return a.control n (some i)

/-- The only new arrows at a white birth are from x and towards its old
black upper bounds. A black birth puts the new dot above every old dot. -/
def Page.arrows (p : Page) : Option Nat → Edges
  | none => (List.range p.width).map (·,p.width)
  | some x => (x,p.width) :: ((List.range p.width).filter (fun i =>
      (p.dots[i]?.any Dot.black) && p.graph.down.contains (x,i))).map (p.width,·)

def State.push (a : State) (n : Nat) (x : Option Nat) : State :=
  let p := a.now
  let dot : Dot := ⟨x.isNone, a.past.length, 0, n⟩
  let graph := Graph.saturate (p.width+1) p.graph.same (p.graph.down ++ p.arrows x)
  ⟨a.past ++ [p], { p with dots := p.dots ++ [dot], graph }⟩

def State.batch (a : State) (n : Nat) (x : Option Nat) : Nat → State
  | 0 => a
  | k+1 =>
    let b := a.batch n x k
    b.push n (if k = 0 then x else x.map fun _ => b.now.width-1)

/-- k counts extra dots after the first. -/
def State.write (a : State) (n : Nat) (x : Option Nat) (k : Nat) : Option State := do
  guard (0 < a.now.q)
  guard (x.all fun i => decide (i < a.now.width))
  return (a.control (a.now.q-1) a.now.pin).batch n x (k+1)

def Dot.inside (m q : Nat) (z : Dot) : Dot :=
  { z with off := m+z.off, bound := min q z.bound }

def shift (m : Nat) (es : Edges) : Edges := es.map fun (i,j) => (m+i,m+j)

def Page.bridge (p : Page) (i off : Nat) : Bool :=
  p.dots[i+1]?.any fun z => z.off == off && z.black

/-- b is the left, restored page; p is the whole caller, inserted on the
right. The prefix uses the key offset; the strict ideal uses the bookmark offset. -/
def Page.paste (b p : Page) (off d j q : Nat) : Page :=
  let m := b.width
  let support := (List.range j).map fun i => (i,m+(off+i))
  let ideal := ((List.range m).filter fun i => b.graph.down.contains (i,j)).map
    fun i => (i,m+(d+i))
  let bridge := if p.bridge (off+j) off then
      (List.range m).map fun i => (i,m+(off+j+1)) else []
  let graph := Graph.saturate (m+p.width)
    (b.graph.same ++ shift m p.graph.same ++ support ++ ideal)
    (b.graph.down ++ shift m p.graph.down ++ bridge)
  { b with dots := b.dots ++ p.dots.map (Dot.inside m q), graph }

def State.fold (a : State) (i t : Nat) : Option State := do
  let p := a.now
  let key ← p.dots[i]?
  let mark ← p.dots[t]?
  let b ← a.past[mark.tick]?
  let j := i - key.off
  let pivot ← b.dots[j]?
  guard (key.off ≤ i && pivot.off == 0 && p.graph.same.contains (i,mark.off+j))
  let credit := min p.q (min key.bound b.q)
  guard (0 < credit)
  return ⟨a.past, b.paste p key.off mark.off j (credit-1)⟩

def step (n : Nat) (a : State) (c : Nat) : Option State :=
  let v := c / 3
  let (x,k) := Nat.unpair v
  if c % 3 = 0 then a.descend n v else
  if c % 3 = 1 then a.write n (if x = 0 then none else some (x-1)) k else
  a.fold x k

def machine : Replay State := ⟨seed,step⟩
abbrev tree := machine.histories

def Step (n : Nat) (b a : State) := ∃ c, step n a c = some b

end Dots
