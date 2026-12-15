import Dots.Upper.Site
import Dots.Upper.Batch

/-! Public writes at labelled sites. A single unlabelled black birth also
pays for either ledger query, after the opponent has chosen its reply. -/
namespace Dots.Site

variable {L : ZFOA.Literal} {ι : Type}

/-- Encode the choice of anchor and number of extra dots as one public move. -/
theorem write_step {a b : State} {n k : Nat} {x : Option Nat}
    (h : a.write n x k = some b) : Step n b a := by
  let u := x.elim 0 Nat.succ
  let v := Nat.pair u k
  have decode : (if u = 0 then none else some (u-1)) = x := by cases x <;> simp [u]
  refine ⟨3*v+1, ?_⟩
  have div : (3*v+1)/3 = v := by omega
  have rem : (3*v+1)%3 = 1 := by omega
  simpa only [step, div, rem, v, Nat.unpair_pair, Nat.one_ne_zero, ↓reduceIte, decode] using h

private theorem writeWith (a : Site L ι) (x : Option Nat) (k : Nat)
    (q : 0 < a.state.now.q) (valid : (x.all fun i => decide (i < a.state.now.width)) = true)
    (ledger : List L.Point) (sub : a.ledger ⊆ ledger)
    (pay : ∀ ⦃b⦄, Relation.TransGen (Step a.n) b a.state → Bad L.rel a.n b ledger)
    (label : Nat → Option ι) (old : ∀ i < a.state.past.length, label i = a.label i)
    (fresh : ∀ i, a.state.past.length + (k+1) ≤ i → label i = none) :
    ∃ b : Site L ι, b.state = (a.state.control (a.state.now.q-1) a.state.now.pin).batch a.n x (k+1) ∧
      Move (a.state.now.q-1) a b 0 ∧ b.label = label ∧ b.ledger = ledger := by
  let p := a.state.control (a.state.now.q-1) a.state.now.pin
  have hw : a.state.write a.n x k = some (p.batch a.n x (k+1)) := by
    simp [State.write, guard, q, valid, p]
  have e := write_step hw
  have hs : p.now.Sound := { a.sound with }
  have hf : ∀ i, (p.batch a.n x (k+1)).past.length ≤ i → label i = none := by
    rw [State.batch_past_length]
    exact fresh
  refine ⟨⟨a.n, _, ledger, pay (.single e), a.origin.write hw,
    State.batch_sound hs _ _ _, label, hf⟩, rfl, ?_, rfl, rfl⟩
  exact ⟨(Page.Carry.control a.state _ _ le_rfl).trans (Page.Carry.batch _ hs _ _ _),
    rfl, .single e, sub, State.batch_past_prefix p _ _ _, old⟩

/-- One counter unit buys the whole batch. Its new labels are indexed from zero. -/
theorem write (a : Site L ι) (x : Option Nat) (k : Nat) (tags : Nat → Option ι)
    (q : 0 < a.state.now.q) (valid : (x.all fun i => decide (i < a.state.now.width)) = true) :
    ∃ b : Site L ι, b.state = (a.state.control (a.state.now.q-1) a.state.now.pin).batch a.n x (k+1) ∧
      Move (a.state.now.q-1) a b 0 ∧ (∀ j < k+1, b.label (a.state.past.length+j) = tags j) ∧
      b.ledger = a.ledger := by
  let label := fun i => if i < a.state.past.length then a.label i else
    if i < a.state.past.length + (k+1) then tags (i-a.state.past.length) else none
  obtain ⟨b, hb, m, hl, he⟩ := writeWith a x k q valid a.ledger (fun _ h => h)
    (fun _ e => a.bad.persist e) label (fun _ hi => ite_eq_left hi) (by
      intro i hi
      exact (ite_eq_right (by omega)).trans (ite_eq_right (not_lt.mpr hi)))
  refine ⟨b, hb, m, ?_, he⟩
  intro j hj
  rw [hl]
  simp [label, hj]

private theorem record (a : Site L ι) (q : 0 < a.state.now.q) (x : L.Point)
    (pay : ∀ ⦃b⦄, Relation.TransGen (Step a.n) b a.state → Bad L.rel a.n b (x :: a.ledger)) :
    ∃ b : Site L ι, Move (a.state.now.q-1) a b 0 ∧ b.ledger = x :: a.ledger ∧ b.label = a.label ∧
      b.state = (a.state.control (a.state.now.q-1) a.state.now.pin).batch a.n none 1 := by
  obtain ⟨b, hb, m, hl, he⟩ := writeWith a none 0 q rfl (x :: a.ledger)
    (fun _ h => List.mem_cons_of_mem _ h) pay a.label (fun _ _ => rfl)
    (fun i hi => a.fresh i (by omega))
  exact ⟨b, m, he, hl, hb⟩

theorem first (a : Site L ι) (q : 0 < a.state.now.q) :
    ∃ (x : L.Point) (b : Site L ι), Move (a.state.now.q-1) a b 0 ∧
      b.ledger = x :: a.ledger ∧ b.label = a.label ∧
      b.state = (a.state.control (a.state.now.q-1) a.state.now.pin).batch a.n none 1 := by
  obtain ⟨x, pay⟩ := a.bad.first
  exact ⟨x, record a q x pay⟩

theorem next (a : Site L ι) (q : 0 < a.state.now.q) {y : L.Point} (hy : y ∈ a.ledger) :
    ∃ (x : L.Point) (b : Site L ι), L.rel x y ∧ Move (a.state.now.q-1) a b 0 ∧
      b.ledger = x :: a.ledger ∧ b.label = a.label ∧
      b.state = (a.state.control (a.state.now.q-1) a.state.now.pin).batch a.n none 1 := by
  obtain ⟨x, hx, pay⟩ := a.bad.next hy
  obtain ⟨b, hb⟩ := record a q x pay
  exact ⟨x, b, hx, hb⟩

/-- The first black dot provides a nonempty domain at the sky, at any reserve. -/
theorem initial (bad : ∀ n, Bad L.rel n (seed n) []) (r : Nat) :
    ∃ a : Site L ι, r ≤ a.state.now.q ∧ 3 ≤ a.n ∧ a.state.now.pin = none ∧ Nonempty a.Obj := by
  let n := r+3
  let a : Site L ι := ⟨n, seed n, [], bad n, seed_origin n, Page.seed_sound n,
    fun _ => none, fun _ _ => rfl⟩
  obtain ⟨_, b, m, _, _, hb⟩ := first a (Nat.succ_pos _)
  refine ⟨b, ?_, ?_, ?_, ⟨b.obj ⟨0, ?_⟩⟩⟩
  · rw [hb, State.batch_q]
    exact Nat.le_add_right r 2
  · rw [m.level]
    exact Nat.le_add_left 3 r
  · rw [hb, State.batch_pin]
    rfl
  · rw [hb, State.batch_width]
    exact Nat.succ_pos _

end Dots.Site
