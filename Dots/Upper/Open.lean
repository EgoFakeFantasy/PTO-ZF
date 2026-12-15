import Dots.Upper.Site

/-! A fold opens a saved page on the left and pays for the caller on the
right. The two occurrences selecting the key and the bookmark may differ. -/
namespace Dots.Site

theorem step_fold (n : Nat) (a : State) (i t : Nat) :
    step n a (Nat.pair i t * 3 + 2) = a.fold i t := by
  have div : (Nat.pair i t * 3 + 2) / 3 = Nat.pair i t := by omega
  have rem : (Nat.pair i t * 3 + 2) % 3 = 2 := by omega
  simp [step, div, rem]

variable {L : ZFOA.Literal} {ι : Type} {a : Site L ι}
  {i t j s : Nat} {key mark pivot : Dot} {B : Page}

/-- The restored page retains its full credit and pin. Only the caller is
clipped, so one unit above `s` in the three budgets suffices for a move at `s`. -/
theorem openFold (hi : a.state.now.dots[i]? = some key)
    (ht : a.state.now.dots[t]? = some mark) (hB : a.state.past[mark.tick]? = some B)
    (hp : B.dots[j]? = some pivot) (hj : key.off + j = i) (ho : pivot.off = 0)
    (hs : (i,mark.off+j) ∈ a.state.now.graph.same)
    (hq : s < a.state.now.q) (hk : s < key.bound) (hb : s < B.q) :
    ∃ b : Site L ι, Step a.n b.state a.state ∧ Move s a b B.width ∧
      (∀ r, B.Sound → Page.Carry r B b.state.now 0) ∧
      b.state = ⟨a.state.past, B.paste a.state.now key.off mark.off j
        (min a.state.now.q (min key.bound B.q) - 1)⟩ ∧
      b.state.now.pin = B.pin ∧ b.state.now.q = B.q := by
  let credit := min a.state.now.q (min key.bound B.q)
  have paid : s < credit := lt_min hq (lt_min hk hb)
  let next : State := ⟨a.state.past, B.paste a.state.now key.off mark.off j (credit-1)⟩
  have e : Step a.n next a.state := by
    refine ⟨Nat.pair i t * 3 + 2, ?_⟩
    rw [step_fold]
    have le : key.off ≤ i := by omega
    have sub : i - key.off = j := by omega
    simp [State.fold, hi, ht, hB, sub, hp, le, ho, hs, guard, next, credit,
      Nat.zero_lt_of_lt hq, Nat.zero_lt_of_lt hk, Nat.zero_lt_of_lt hb]
  let b : Site L ι := {
    n := a.n
    state := next
    ledger := a.ledger
    bad := a.bad.persist (.single e)
    origin := a.origin.step e
    sound := Page.paste_sound _ _ _ _ _ _
    label := a.label
    fresh := a.fresh }
  refine ⟨b, e, ?_, fun r h => Page.Carry.paste_left r h _ _ _ _ _, rfl, rfl, rfl⟩
  exact {
    toCarry := Page.Carry.paste_right B a.sound key.off mark.off j (credit-1)
      (by omega) hb.le
    level := rfl
    future := .single e
    ledger := fun _ h => h
    past := ⟨[], List.append_nil _⟩
    frozen := fun _ _ => rfl }

end Dots.Site
