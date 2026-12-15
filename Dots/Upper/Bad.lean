import Dots.Game
import Dots.History.Events
import Dots.Ordinal.PTO

/-! The opponent plays on actual states. A reply is chosen before the
nonempty continuation that pays for it, and works for every such continuation. -/
namespace Dots
open ZFOA Events Relation

variable {X : Type} {r : X → X → Prop} {n : Nat} {a b : State} {s : List X}

def Winning (r : X → X → Prop) (n : Nat) (a : State) (s : List X) : Prop :=
  ∃ live, Progress (TransGen (Step n)) r live ∧ live a s

def Bad (r : X → X → Prop) (n : Nat) (a : State) (s : List X) : Prop :=
  ¬ Winning r n a s

/-- Adjoin the bad position to the union of progressing families. Progress
must fail somewhere, and only the new position can be responsible. -/
private theorem Bad.stuck (h : Bad r n a s) :
    (∀ b, TransGen (Step n) b a → Bad r n b s) ∧
    ∀ q : Query s, ∃ x, Reply r q x ∧ ∀ b, TransGen (Step n) b a → Bad r n b (x :: s) := by
  let U (b : State) (t : List X) := Winning r n b t ∨ (b = a ∧ t = s)
  have fail : ¬ Progress (TransGen (Step n)) r U := fun p => h ⟨U, p, .inr ⟨rfl, rfl⟩⟩
  unfold Progress at fail
  push Not at fail
  obtain ⟨b, t, hb, silent, ask⟩ := fail
  rcases hb with ⟨P, p, hp⟩ | ⟨rfl, rfl⟩
  · rcases p b t hp with ⟨c, e, hc⟩ | ⟨q, resume⟩
    · exact (silent c e (.inl ⟨P, p, hc⟩)).elim
    · obtain ⟨x, hx, stop⟩ := ask q
      obtain ⟨c, e, hc⟩ := resume x hx
      exact (stop c e (.inl ⟨P, p, hc⟩)).elim
  · refine ⟨fun c e w => silent c e (.inl w), fun q => ?_⟩
    obtain ⟨x, hx, stop⟩ := ask q
    exact ⟨x, hx, fun c e w => stop c e (.inl w)⟩

theorem Bad.persist (h : Bad r n a s) (e : TransGen (Step n) b a) : Bad r n b s :=
  h.stuck.1 b e

theorem Bad.reply (h : Bad r n a s) (q : Query s) :
    ∃ x, Reply r q x ∧ ∀ ⦃b⦄, TransGen (Step n) b a → Bad r n b (x :: s) :=
  h.stuck.2 q

theorem Bad.first (h : Bad r n a s) :
    ∃ x, ∀ ⦃b⦄, TransGen (Step n) b a → Bad r n b (x :: s) := by
  obtain ⟨x, _, pay⟩ := h.reply .first
  exact ⟨x, pay⟩

theorem Bad.next (h : Bad r n a s) {y : X} (hy : y ∈ s) :
    ∃ x, r x y ∧ ∀ ⦃b⦄, TransGen (Step n) b a → Bad r n b (x :: s) :=
  h.reply (.next y hy)

theorem Bad.acc (h : Bad r n a s) : Acc (Step n) a := by
  by_contra ha
  refine h ⟨fun b _ => ¬ Acc (Step n) b, ?_, ha⟩
  intro b t hb
  left
  by_contra! stop
  exact hb ⟨b, fun c e => stop c (.single e)⟩

theorem Bad.acc_trans (h : Bad r n a s) : Acc (TransGen (Step n)) a := h.acc.transGen

end Dots
