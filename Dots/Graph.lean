import Std

/-! Finite diagrams. Take the equivalence closure first. A strict path must
use at least one genuine arrow, with free changes of name at either end. -/
namespace Dots

abbrev Edges := List (Nat × Nat)

structure Graph where
  same : Edges
  down : Edges
  deriving Repr

namespace Graph

def select (n : Nat) (p : Nat → Nat → Bool) : Edges :=
  (List.range n).flatMap fun i => ((List.range n).filter (p i)).map (i, ·)

def close (n : Nat) (e : Edges) : Edges :=
  (List.range n).foldl (fun r k => select n fun i j =>
    r.contains (i,j) || (r.contains (i,k) && r.contains (k,j))) e

def saturate (n : Nat) (glue arrows : Edges) : Graph :=
  let eq := close n (select n fun i j => i == j || glue.contains (i,j) || glue.contains (j,i))
  let step := select n fun i j => arrows.any fun (x,y) => eq.contains (i,x) && eq.contains (y,j)
  ⟨eq, close n step⟩

end Graph
end Dots
