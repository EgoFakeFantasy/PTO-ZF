import Dots.Upper.Seal
import Dots.Upper.Labels.Replies

/-! Numbers are certified by a finite chain, not by a recursive call to
membership. Only white separation predicates need a guarded declaration. -/
namespace Dots.Site
open FFL FirstOrder ZFOA LogicBridge

inductive Label where
  | cut (A : Core ℒₛₑₜ Nat 1) (env : Nat → Nat)
  | row (i : Nat)
  | numbers
  | answers

namespace Label
variable {L : Literal}

def Has (a : Site L Label) (x : a.Obj) (l : Label) : Prop :=
  ∃ (i : Nat) (z : Dot), a.At i x ∧ a.state.now.dots[i]? = some z ∧ a.label z.tick = some l

def Row (a : Site L Label) : Nat → a.Obj → Prop
  | 0, x => ¬a.Black x ∧ Has a x (.row 0)
  | j+1, x => ¬a.Black x ∧ Has a x (.row (j+1)) ∧ ∃ y, a.Down y x ∧ Row a j y

def base (L : Literal) : (frame L Label).Edge := fun a u p =>
  (∃ i j, Has a p (.row i) ∧ j < i ∧ Row a j u) ∨
  (Has a p .numbers ∧ ∃ i, Row a i u) ∨
  (Has a p .answers ∧ ∃ i, a.Received i ∧ Row a i u)

def enabled : Label → Prop
  | .cut .. => True
  | _ => False

def grade : Label → Nat
  | .cut A _ => A.rank
  | _ => 0

def Env (a : Site L Label) (j d : Nat) (v : Nat → Nat) (ρ : Nat → a.Obj) : Prop :=
  ∀ i, v i < j ∧ a.At (d + v i) (ρ i)

def body : Label → (frame L Label).Edge → (a : Site L Label) → Nat → Nat → a.Obj → Prop
  | .cut A v, E, a, j, d, u => ∃ ρ, Env a j d v ρ ∧
      (frame L Label).force E A a (Sum.elim (fun _ => u) ρ)
  | _, _, _, _, _, _ => False

end Label
end Dots.Site
