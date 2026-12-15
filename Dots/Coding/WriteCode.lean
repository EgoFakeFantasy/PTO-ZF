import Dots.Coding.GraphCode

namespace Dots
open Primrec

private theorem option_all {α β : Type} [Primcodable α] [Primcodable β]
    {x : α → Option β} {p : α → β → Bool} (hx : Primrec x) (hp : Primrec₂ p) :
    Primrec fun a => (x a).all (p a) := by
  refine (option_casesOn hx (const true) hp).of_eq ?_
  intro a
  cases x a <;> rfl

private theorem guarded {α β : Type} [Primcodable α] [Primcodable β]
    {p : α → Prop} [DecidablePred p] {f : α → Option β}
    (hp : PrimrecPred p) (hf : Primrec f) : Primrec (fun a => do
      guard (p a)
      f a) := by
  refine (Primrec.ite hp hf (const none)).of_eq ?_
  intro a
  by_cases h : p a <;> simp [guard, h]

theorem State.control_primrec : Primrec fun t : State × Nat × Option Nat =>
    t.1.control t.2.1 t.2.2 := by
  have h : Primrec fun t : State × Nat × Option Nat => t.1.now := State.now_primrec.comp fst
  exact State.mk_primrec.comp (State.past_primrec.comp fst) <| Page.mk_primrec.comp <|
    (Page.dots_primrec.comp h).pair ((Page.graph_primrec.comp h).pair snd)

theorem State.descend_primrec : Primrec fun t : State × Nat × Nat =>
    t.1.descend t.2.1 t.2.2 := by
  have h : Primrec fun t : State × Nat × Nat => t.1.now := State.now_primrec.comp fst
  have hp := option_all (p := fun t j => t.1.now.graph.down.contains (t.2.2,j))
    (Page.pin_primrec.comp h) (.mk (list_contains.comp
      (Graph.down_primrec.comp (Page.graph_primrec.comp (h.comp fst)))
      ((snd.comp (snd.comp fst)).pair snd)))
  exact guarded (nat_lt.comp (snd.comp snd) (Page.width_primrec.comp h)) <|
    guarded (Primrec.eq.comp hp (const true)) <| option_some.comp <|
      State.control_primrec.comp (fst.pair ((fst.comp snd).pair (option_some.comp (snd.comp snd))))

private theorem blackAt_primrec : Primrec fun z : Option Dot => z.any Dot.black := by
  refine (option_casesOn Primrec.id (const false) (g := fun _ => Dot.black)
    (Dot.black_primrec.comp snd).to₂).of_eq ?_
  rintro (_ | z) <;> rfl

private theorem arrows_some : Primrec₂ fun (p : Page) (x : Nat) => p.arrows (some x) := by
  have hw := Page.width_primrec.comp (fst (β := Nat))
  have hp : Primrec fun t : (Page × Nat) × Nat => t.1.1 := fst.comp fst
  have hb := blackAt_primrec.comp (list_getElem?.comp (Page.dots_primrec.comp hp) snd)
  have hd := list_contains.comp (Graph.down_primrec.comp (Page.graph_primrec.comp hp))
    ((snd.comp fst).pair snd)
  have hi := list_filter (list_range.comp hw) (Primrec.and.comp hb hd).to₂
  exact .mk (list_cons.comp (snd.pair hw) (list_map hi ((hw.comp fst).pair snd).to₂))

theorem Page.arrows_primrec : Primrec₂ Page.arrows := by
  have hw := Page.width_primrec.comp (fst (β := Option Nat))
  have hn := list_map (list_range.comp hw) (snd.pair (hw.comp fst)).to₂
  refine Primrec₂.mk ((option_casesOn snd hn (arrows_some.comp (fst.comp fst) snd).to₂).of_eq ?_)
  rintro ⟨p, _ | x⟩ <;> rfl

theorem State.push_primrec : Primrec fun t : State × Nat × Option Nat =>
    t.1.push t.2.1 t.2.2 := by
  have hp : Primrec fun t : State × Nat × Option Nat => t.1.now := State.now_primrec.comp fst
  have hs := State.past_primrec.comp (fst (β := Nat × Option Nat))
  have hx : Primrec fun t : State × Nat × Option Nat => t.2.2 := snd.comp snd
  have hn : Primrec fun t : State × Nat × Option Nat => t.2.2.isNone := by
    refine (Primrec.not.comp (option_isSome.comp hx)).of_eq ?_
    intro t
    cases t.2.2 <;> rfl
  have hd := Dot.mk_primrec.comp (hn.pair ((list_length.comp hs).pair
    ((const 0).pair (fst.comp snd))))
  have hg := Page.graph_primrec.comp hp
  have harrows := list_append.comp (Graph.down_primrec.comp hg) (Page.arrows_primrec.comp hp hx)
  have hsat := Graph.saturate_primrec.comp ((succ.comp (Page.width_primrec.comp hp)).pair
    ((Graph.same_primrec.comp hg).pair harrows))
  exact State.mk_primrec.comp (list_concat.comp hs hp) <| Page.mk_primrec.comp <|
    (list_concat.comp (Page.dots_primrec.comp hp) hd).pair
      (hsat.pair ((Page.q_primrec.comp hp).pair (Page.pin_primrec.comp hp)))

/-- The batch counter is the primitive recursion index; only the current state
    is threaded through the recursion. -/
theorem State.batch_primrec : Primrec fun t : State × Nat × Option Nat × Nat =>
    t.1.batch t.2.1 t.2.2.1 t.2.2.2 := by
  let advance (t : State × Nat × Option Nat × Nat) (kb : Nat × State) :=
    kb.2.push t.2.1 (if kb.1 = 0 then t.2.2.1 else t.2.2.1.map fun _ => kb.2.now.width - 1)
  have hstep : Primrec₂ advance := by
    have hx : Primrec fun t : (State × Nat × Option Nat × Nat) × Nat × State =>
        t.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
    have hw := Page.width_primrec.comp (State.now_primrec.comp
      (snd.comp (snd (α := State × Nat × Option Nat × Nat) (β := Nat × State))))
    exact .mk (State.push_primrec.comp ((snd.comp snd).pair ((fst.comp (snd.comp fst)).pair
      (Primrec.ite (Primrec.eq.comp (fst.comp snd) (const 0)) hx
        (option_map hx (.mk ((nat_sub.comp hw (const 1)).comp fst)))))))
  refine (nat_rec' (snd.comp (snd.comp snd)) fst hstep).of_eq ?_
  intro t
  induction t.2.2.2 with
  | zero => rfl
  | succ k ih => exact congrArg (fun b => advance t (k,b)) ih

theorem State.write_primrec : Primrec fun t : State × Nat × Option Nat × Nat =>
    t.1.write t.2.1 t.2.2.1 t.2.2.2 := by
  have hp : Primrec fun t : State × Nat × Option Nat × Nat => t.1.now := State.now_primrec.comp fst
  have hq := Page.q_primrec.comp hp
  have hx := option_all (x := fun t : State × Nat × Option Nat × Nat => t.2.2.1)
    (p := fun t i => decide (i < t.1.now.width)) (fst.comp (snd.comp snd))
    (.mk (nat_lt.comp snd (Page.width_primrec.comp (hp.comp fst))).decide)
  have hc := State.control_primrec.comp (fst.pair
    ((nat_sub.comp hq (const 1)).pair (Page.pin_primrec.comp hp)))
  exact guarded (nat_lt.comp (const 0) hq) <| guarded (Primrec.eq.comp hx (const true)) <|
    option_some.comp <| State.batch_primrec.comp (hc.pair ((fst.comp snd).pair
      ((fst.comp (snd.comp snd)).pair (succ.comp (snd.comp (snd.comp snd))))))

end Dots
