import Dots.Game.Origin
import Dots.Generic.Kripke
import Dots.Upper.Bad
import Dots.Game.Transport
import Dots.Upper.Carry

/-! Bad positions with persistent labels. Objects are alias classes of current
slots; the empty page is allowed. -/
namespace Dots

structure Site (L : ZFOA.Literal) (ι : Type) where
  n : Nat
  state : State
  ledger : List L.Point
  bad : Bad L.rel n state ledger
  origin : state.Origin n
  sound : state.now.Sound
  label : Nat → Option ι
  fresh : ∀ i, state.past.length ≤ i → label i = none

namespace Site

variable {L : ZFOA.Literal} {ι : Type}

abbrev Slot (a : Site L ι) := Fin a.state.now.width

def «alias» (a : Site L ι) : Setoid a.Slot where
  r i j := (i.val, j.val) ∈ a.state.now.graph.same
  iseqv := {
    refl := fun i => a.sound.same_refl i.isLt
    symm := fun h => a.sound.same_symm h
    trans := fun h k => a.sound.same_trans h k }

abbrev Obj (a : Site L ι) := Quotient a.alias

def obj (a : Site L ι) : a.Slot → a.Obj := Quotient.mk a.alias

theorem obj_eq_iff (a : Site L ι) (i j : a.Slot) :
    a.obj i = a.obj j ↔ (i.val, j.val) ∈ a.state.now.graph.same :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := a.alias) h⟩

structure Move (s : Nat) (a b : Site L ι) (d : Nat) : Prop
    extends Page.Carry s a.state.now b.state.now d where
  level : b.n = a.n
  future : Relation.ReflTransGen (Step a.n) b.state a.state
  ledger : a.ledger ⊆ b.ledger
  past : a.state.past <+: b.state.past
  frozen : ∀ i < a.state.past.length, b.label i = a.label i

namespace Move

variable {a b c : Site L ι} {s t d e : Nat}

def slot (m : Move s a b d) (i : a.Slot) : b.Slot :=
  ⟨d + i.val, lt_of_lt_of_le (Nat.add_lt_add_left i.isLt d) m.width⟩

def obj (m : Move s a b d) : a.Obj → b.Obj :=
  Quotient.lift (fun i => b.obj (m.slot i)) fun _ _ h => Quotient.sound (m.same h)

theorem refl (s : Nat) (a : Site L ι) : Move s a a 0 where
  toCarry := Page.Carry.refl s a.state.now
  level := rfl
  future := .refl
  ledger := fun _ h => h
  past := ⟨[], List.append_nil _⟩
  frozen := fun _ _ => rfl

theorem trans (m : Move s a b d) (k : Move s b c e) : Move s a c (e + d) where
  toCarry := m.toCarry.trans k.toCarry
  level := k.level.trans m.level
  future := (m.level ▸ k.future : Relation.ReflTransGen (Step a.n) c.state b.state).trans m.future
  ledger := fun _ h => k.ledger (m.ledger h)
  past := m.past.trans k.past
  frozen := fun i hi => (k.frozen i (lt_of_lt_of_le hi m.past.length_le)).trans (m.frozen i hi)

theorem weaken (m : Move t a b d) (hst : s ≤ t) : Move s a b d :=
  { m with toCarry := m.toCarry.weaken hst }

theorem obj_refl (s : Nat) (a : Site L ι) : (refl s a).obj = id := by
  funext x
  induction x using Quotient.inductionOn with
  | _ i => exact congrArg a.obj (Fin.ext (Nat.zero_add i.val))

theorem obj_trans (m : Move s a b d) (k : Move s b c e) :
    (m.trans k).obj = k.obj ∘ m.obj := by
  funext x
  induction x using Quotient.inductionOn with
  | _ i => exact congrArg c.obj (Fin.ext (Nat.add_assoc e d i.val))

theorem obj_weaken (m : Move t a b d) (hst : s ≤ t) : (m.weaken hst).obj = m.obj := rfl

end Move

/-- Forget the offset but retain the induced map of alias classes. -/
def frame (L : ZFOA.Literal) (ι : Type) : Frame where
  Site := Site L ι
  Obj := Obj
  Move s {a b} f := ∃ d, ∃ m : Move s a b d, m.obj = f
  refl s a := ⟨0, Move.refl s a, Move.obj_refl s a⟩
  comp := by
    rintro s a b c f g ⟨d, m, rfl⟩ ⟨e, k, rfl⟩
    exact ⟨e + d, m.trans k, m.obj_trans k⟩
  weaken := by
    rintro s t a b f hst ⟨d, m, rfl⟩
    exact ⟨d, m.weaken hst, m.obj_weaken hst⟩

end Site
end Dots
