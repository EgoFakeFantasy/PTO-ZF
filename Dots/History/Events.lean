import Mathlib.SetTheory.Ordinal.Basic

/-! Queries, replies, and progress for a family of live positions. -/
namespace ZFOA.Events

variable {X H : Type}

inductive Query (S : List X) where
  | first
  | next (a : X) (received : a ∈ S)

def Reply (r : X → X → Prop) {S : List X} : Query S → X → Prop
  | .first, _ => True
  | .next a _, x => r x a

def Below (r : X → X → Prop) (S : List X) (x : X) : Prop := ∀ a ∈ S, r x a

/-- `step b a` records one *completed* event. Auxiliary state can be hidden
existentially in `live`. The question, but not the successor, precedes the reply. -/
def Progress (step : H → H → Prop) (r : X → X → Prop) (live : H → List X → Prop) : Prop :=
  ∀ a s, live a s → (∃ b, step b a ∧ live b s) ∨
    ∃ q : Query s, ∀ x, Reply r q x → ∃ b, step b a ∧ live b (x :: s)

end ZFOA.Events
