import Dots.History.History

namespace ZFOA

/-- A control chooses a tree of action codes. No syntax of pages or proof
terms occurs in this interface. -/
structure Histories where
  legal : Nat → List Nat → Prop
  empty : ∀ n, legal n []
  closed : ∀ n, History.PrefixClosed (legal n)

namespace Histories

variable (K : Histories)

abbrev Node (n : Nat) := Subtype (K.legal n)

def root (n : Nat) : K.Node n := ⟨[], K.empty n⟩

abbrev block (n : Nat) := History.order (K.legal n)

end Histories

/-- Deterministic replay under one fixed control. A rejected action aborts the history. -/
structure Replay (State : Type) where
  seed : Nat → State
  next : Nat → State → Nat → Option State

namespace Replay

variable {State : Type} (R : Replay State)

def evalFrom (n : Nat) (a : State) (xs : List Nat) : Option State :=
  xs.foldl (fun s c => s.bind (fun b => R.next n b c)) (some a)

def eval (n : Nat) (xs : List Nat) : Option State := R.evalFrom n (R.seed n) xs

@[simp] theorem eval_nil (n : Nat) : R.eval n [] = some (R.seed n) := rfl

private theorem resume (n : Nat) (s : Option State) (xs : List Nat) :
    xs.foldl (fun s c => s.bind (fun b => R.next n b c)) s =
      s.bind (fun a => R.evalFrom n a xs) := by
  cases s with
  | some => rfl
  | none =>
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih

theorem eval_append (n : Nat) (xs ys : List Nat) :
    R.eval n (xs ++ ys) = (R.eval n xs).bind (fun a => R.evalFrom n a ys) := by
  unfold eval evalFrom
  rw [List.foldl_append]
  exact R.resume n _ ys

theorem eval_snoc (n : Nat) (xs : List Nat) (c : Nat) :
    R.eval n (xs ++ [c]) = (R.eval n xs).bind (fun a => R.next n a c) :=
  R.eval_append n xs [c]

theorem eval_snoc_iff {n c : Nat} {xs : List Nat} {b : State} :
    R.eval n (xs ++ [c]) = some b ↔ ∃ a, R.eval n xs = some a ∧ R.next n a c = some b := by
  rw [R.eval_snoc, Option.bind_eq_some_iff]

def legal (n : Nat) (xs : List Nat) : Prop := ∃ a, R.eval n xs = some a

theorem empty (n : Nat) : R.legal n [] := ⟨_, R.eval_nil n⟩

theorem closed (n : Nat) : History.PrefixClosed (R.legal n) := by
  rintro xs _ ⟨ys, rfl⟩ ⟨b, hb⟩
  rw [R.eval_append, Option.bind_eq_some_iff] at hb
  obtain ⟨a, ha, _⟩ := hb
  exact ⟨a, ha⟩

def histories : Histories := ⟨R.legal, R.empty, R.closed⟩

end Replay
end ZFOA
