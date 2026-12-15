import Dots.Upper.Key
import Dots.Generic.Formula

/-! A sealed declaration tests its body in strict futures restoring the saved page.
Black dots need no declaration: their extension is the whole strict ideal. -/
namespace Dots.Site
open ZFOA
variable {L : Literal} {ι : Type} {s d j : Nat} {a b : Site L ι} {u p : a.Obj} {l : ι}

/-- A physical occurrence of a label. `d` is the scope displacement, `j`
the position of the pivot within that scope. -/
def Tagged (a : Site L ι) (p : a.Obj) (l : ι) (j d : Nat) : Prop :=
  a.At (d+j) p ∧ ∃ h : Dot, a.state.now.dots[d+j]? = some h ∧ h.off = d ∧ a.label h.tick = some l

/-- A saved payload already containing the argument, prior to the mark. -/
structure Ticket (a : Site L ι) (u p : a.Obj) (l : ι) (P : Page) (j x d : Nat) : Prop where
  stored : Stored a P d
  pivot : ∃ h : Dot, P.dots[j]? = some h ∧ h.off = 0 ∧ a.label h.tick = some l
  input : (x,j) ∈ P.graph.down
  arg : a.At (d+x) u
  carrier : a.At (d+j) p

variable {P : Page} {x e : Nat}

theorem Ticket.map (h : Ticket a u p l P j x d) (m : Move s a b e) :
    Ticket b (m.obj u) (m.obj p) l P j x (e+d) := by
  obtain ⟨z,hz,off,tag⟩ := h.pivot
  refine ⟨h.stored.map m,⟨z,hz,off,m.tag tag⟩,h.input,?_,?_⟩
  · rw [Nat.add_assoc]; exact h.arg.map m
  · rw [Nat.add_assoc]; exact h.carrier.map m

structure Language (L : Literal) (ι : Type) where
  grade : ι → Nat
  enabled : ι → Prop
  base : (frame L ι).Edge
  stable : (frame L ι).EdgeStable base
  body : ι → (frame L ι).Edge → (a : Site L ι) → Nat → Nat → a.Obj → Prop
  locality : ∀ l {E F} {a : Site L ι}, (frame L ι).EdgeAgree E F a → ∀ j d x,
    body l E a j d x ↔ body l F a j d x
  keep : ∀ l {E}, (frame L ι).EdgeStable E → ∀ {a b : Site L ι} {e}
    (m : Move (grade l) a b e) j d x, body l E a j d x → body l E b j (e+d) (m.obj x)

namespace Language
variable (D : Language L ι)

def Sealed (E : (frame L ι).Edge) (a : Site L ι) (u p : a.Obj) : Prop :=
  ∃ l P j x d, D.enabled l ∧ Ticket a u p l P j x d ∧ D.grade l + 2 ≤ P.q ∧
    ∀ z : Site L ι, Later z a → a.ledger ⊆ z.ledger →
      (∀ i < a.state.past.length, z.label i = a.label i) →
      Page.Carry P.q P z.state.now 0 → ∀ y, z.At x y → D.body l E z j 0 y

def operator (E : (frame L ι).Edge) : (frame L ι).Edge :=
  fun a u p => a.Down u p ∧ (a.Black p ∨ D.base a u p ∨ D.Sealed E a u p)

end Language
end Dots.Site
