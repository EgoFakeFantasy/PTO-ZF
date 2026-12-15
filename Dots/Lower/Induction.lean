import Dots.Lower.Definable
import Dots.SetTheory.SetRank

namespace Dots.Table
open FFL FirstOrder SetTheory TransitiveClosure ZFOA
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (D : Table V)

/-- The sky is `none`. Requiring uniqueness in the test makes the graph
of a concrete focus definable even off the set of legal pages. -/
noncomputable def focus (a α : V) : Option V := by
  classical
  exact if h : ∃! i, D.pin a i then some (α ‘ h.exists.choose) else none

variable {a α i x : V} {n : Nat}

theorem focus_pin (unique : ∀ i j, D.pin a i → D.pin a j → i = j) (hi : D.pin a i) :
    D.focus a α = some (α ‘ i) := by
  have h : ∃! j, D.pin a j := ⟨i, hi, fun j hj => unique j i hj hi⟩
  rw [focus, dite_eq_left h, h.unique h.exists.choose_spec hi]

theorem focus_none (hp : ∀ i, ¬ D.pin a i) : D.focus a α = none := by
  rw [focus, dite_eq_right (show ¬ ∃! i, D.pin a i from fun ⟨i, hi, _⟩ => hp i hi)]

theorem focus_some_iff : D.focus a α = some x ↔
    ∃ i, D.pin a i ∧ (∀ j, D.pin a j → j = i) ∧ α ‘ i = x := by
  constructor
  · unfold focus
    split
    · next h =>
        exact fun e => ⟨_, h.exists.choose_spec, fun _ hj => h.unique hj h.exists.choose_spec,
          Option.some.inj e⟩
    · intro e; cases e
  · rintro ⟨i, hi, u, rfl⟩
    exact D.focus_pin (fun j k hj hk => (u j hj).trans (u k hk).symm) hi

instance focus_def : ℒₛₑₜ-relation₃ (fun a α x => D.focus a α = some x) := by
  simp only [focus_some_iff]
  definability_only

/-- Every concrete point is below the sky, which is below nothing. -/
def Lower : Option V → Option V → Prop
  | some y, some x => y ∈ transClosure x
  | some _, none => True
  | none, _ => False

private theorem motive_def {P : V → V → Prop} (hP : ℒₛₑₜ-relation P)
    {F : V → V → V → Prop} (hF : ℒₛₑₜ-relation₃ F)
    (n : Nat) : ℒₛₑₜ-predicate (fun x => ∀ a α, D.Correct n a α → F a α x → P a α) := by
  definability_only

/-- The inner induction runs over all external control values. Its bound
never enters the definable motive of the internal point induction. -/
theorem induction (P : V → V → Prop) (hP : ℒₛₑₜ-relation P)
    (step : ∀ a α, D.Correct n a α →
      (∀ b β, D.Correct n b β → (Lower (D.focus b β) (D.focus a α) ∨
        D.focus b β = D.focus a α ∧ D.q b < D.q a) → P b β) → P a α) :
    ∀ a α, D.Correct n a α → P a α := by
  have atFocus (t : Option V)
      (below : ∀ b β, D.Correct n b β → Lower (D.focus b β) t → P b β) :
      ∀ a α, D.Correct n a α → D.focus a α = t → P a α := by
    intro a α ok e
    induction hk : D.q a using Nat.strong_induction_on generalizing a α with
    | ind k ih =>
      apply step a α ok
      intro b β ok' drop
      rw [e] at drop
      rcases drop with lt | ⟨same, lt⟩
      · exact below b β ok' lt
      · exact ih (D.q b) (lt.trans_eq hk) b β ok' same rfl
  have concrete : ∀ x : V, ∀ a α, D.Correct n a α → D.focus a α = some x → P a α := by
    refine SetRank.induction _ (D.motive_def hP D.focus_def n) ?_
    intro x ih
    refine atFocus (some x) ?_
    intro b β ok lt
    cases e : D.focus b β <;> rw [e] at lt
    · exact False.elim lt
    · exact ih _ lt b β ok e
  intro a α ok
  cases e : D.focus a α with
  | some x => exact concrete x a α ok e
  | none =>
    refine atFocus none ?_ a α ok e
    intro b β ok' lt
    cases f : D.focus b β with
    | none => rw [f] at lt; exact False.elim lt
    | some y => exact concrete y b β ok' f

end Dots.Table
