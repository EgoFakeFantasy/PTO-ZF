import Dots.Coding.GraphCode

namespace Dots
open Primrec

namespace Dot

theorem inside_primrec : Primrec (fun x : Nat × Nat × Dot => inside x.1 x.2.1 x.2.2) := by
  have z : Primrec (fun x : Nat × Nat × Dot => x.2.2) := snd.comp snd
  exact mk_primrec.comp ((black_primrec.comp z).pair ((tick_primrec.comp z).pair
    ((nat_add.comp fst (off_primrec.comp z)).pair
      (nat_min.comp (fst.comp snd) (bound_primrec.comp z)))))

end Dot

namespace Page

theorem bridge_primrec : Primrec (fun x : Page × Nat × Nat => x.1.bridge x.2.1 x.2.2) := by
  have dot : Primrec (fun x : Page × Nat × Nat => x.1.dots[x.2.1+1]?) :=
    list_getElem?.comp (dots_primrec.comp fst) (Primrec.succ.comp (fst.comp snd))
  have test : Primrec₂ (fun (x : Page × Nat × Nat) (z : Dot) => z.off == x.2.2 && z.black) :=
    .mk (Primrec.and.comp (Primrec.beq.comp (Dot.off_primrec.comp snd) (snd.comp (snd.comp fst)))
      (Dot.black_primrec.comp snd))
  refine (option_casesOn dot (const false) test).of_eq ?_
  intro x
  unfold bridge
  cases x.1.dots[x.2.1+1]? <;> rfl

theorem paste_primrec : Primrec (fun x : Page × Page × Nat × Nat × Nat × Nat =>
    x.1.paste x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  let T := Page × Page × Nat × Nat × Nat × Nat
  have b : Primrec (fun x : T => x.1) := fst
  have p : Primrec (fun x : T => x.2.1) := fst.comp snd
  have off : Primrec (fun x : T => x.2.2.1) := fst.comp (snd.comp snd)
  have d : Primrec (fun x : T => x.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have j : Primrec (fun x : T => x.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have q : Primrec (fun x : T => x.2.2.2.2.2) := snd.comp (snd.comp (snd.comp (snd.comp snd)))
  have m := width_primrec.comp b
  have bg := graph_primrec.comp b
  have pg := graph_primrec.comp p
  have down := Graph.down_primrec.comp bg
  have support := list_map (list_range.comp j)
    (snd.pair (nat_add.comp (m.comp fst) (nat_add.comp (off.comp fst) snd))).to₂
  have indices := list_filter (list_range.comp m)
    (list_contains.comp (down.comp fst) (snd.pair (j.comp fst))).to₂
  have ideal := list_map indices
    (snd.pair (nat_add.comp (m.comp fst) (nat_add.comp (d.comp fst) snd))).to₂
  have atJ := nat_add.comp off j
  have bridged := bridge_primrec.comp (p.pair (atJ.pair off))
  have extra := Primrec.ite (Primrec.eq.comp bridged (const true))
    (list_map (list_range.comp m) (snd.pair ((nat_add.comp m (Primrec.succ.comp atJ)).comp fst)).to₂)
    (const [])
  have glue := list_append.comp (list_append.comp (list_append.comp (Graph.same_primrec.comp bg)
    (shift_primrec.comp m (Graph.same_primrec.comp pg))) support) ideal
  have arrows := list_append.comp (list_append.comp down
    (shift_primrec.comp m (Graph.down_primrec.comp pg))) extra
  have graph := Graph.saturate_primrec.comp
    ((nat_add.comp m (width_primrec.comp p)).pair (glue.pair arrows))
  have dots := list_append.comp (dots_primrec.comp b) (list_map (dots_primrec.comp p)
    (Dot.inside_primrec.comp ((m.comp fst).pair ((q.comp fst).pair snd))).to₂)
  exact mk_primrec.comp (dots.pair (graph.pair ((q_primrec.comp b).pair (pin_primrec.comp b))))

end Page

namespace State

private theorem guarded {α β : Type} [Primcodable α] [Primcodable β]
    {p : α → Prop} [DecidablePred p] {f : α → Option β} (hp : PrimrecPred p) (hf : Primrec f) :
    Primrec (fun x => do guard (p x); f x) := by
  refine (Primrec.ite hp hf (const none)).of_eq ?_
  intro x
  unfold guard
  split <;> rfl

/-- The four partial lookups pick the key, the mark, the restored page and the pivot,
respectively. Only after all four succeed do we test the guards and paste. -/
theorem fold_primrec : Primrec (fun p : State × Nat × Nat => p.1.fold p.2.1 p.2.2) := by
  let T := State × Nat × Nat
  have dots : Primrec (fun x : T => x.1.now.dots) := Page.dots_primrec.comp (now_primrec.comp fst)
  have i : Primrec (fun x : T => x.2.1) := fst.comp snd
  have t : Primrec (fun x : T => x.2.2) := snd.comp snd
  unfold fold
  refine option_bind (list_getElem?.comp dots i) (.mk ?_)
  refine option_bind (list_getElem?.comp (dots.comp fst) (t.comp fst)) (.mk ?_)
  have past : Primrec (fun x : (T × Dot) × Dot => x.1.1.1.past) :=
    past_primrec.comp (fst.comp (fst.comp fst))
  refine option_bind (list_getElem?.comp past (Dot.tick_primrec.comp snd)) (.mk ?_)
  have j : Primrec (fun x : ((T × Dot) × Dot) × Page => x.1.1.1.2.1 - x.1.1.2.off) :=
    nat_sub.comp (i.comp (fst.comp (fst.comp fst))) (Dot.off_primrec.comp (snd.comp (fst.comp fst)))
  refine option_bind (list_getElem?.comp (Page.dots_primrec.comp snd) j) (.mk ?_)
  let U := (((T × Dot) × Dot) × Page) × Dot
  have input : Primrec (fun x : U => x.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have a := fst.comp input
  have key : Primrec (fun x : U => x.1.1.1.2) := snd.comp (fst.comp (fst.comp fst))
  have mark : Primrec (fun x : U => x.1.1.2) := snd.comp (fst.comp fst)
  have b : Primrec (fun x : U => x.1.2) := snd.comp fst
  have p := now_primrec.comp a
  have off := Dot.off_primrec.comp key
  have d := Dot.off_primrec.comp mark
  have idx := i.comp input
  have pos := j.comp (fst (β := Dot))
  have same := Graph.same_primrec.comp (Page.graph_primrec.comp p)
  have valid := Primrec.and.comp (Primrec.and.comp (nat_le.decide.comp off idx)
    (Primrec.beq.comp (Dot.off_primrec.comp snd) (const 0)))
    (list_contains.comp same (idx.pair (nat_add.comp d pos)))
  have credit := nat_min.comp (Page.q_primrec.comp p)
    (nat_min.comp (Dot.bound_primrec.comp key) (Page.q_primrec.comp b))
  -- Keep unification on the projections rather than unfolding the product encodings.
  with_reducible_and_instances
    refine guarded (Primrec.eq.comp valid (const true)) ?_
    refine guarded (nat_lt.comp (const 0) credit) ?_
    exact option_some.comp (mk_primrec.comp (past_primrec.comp a) (Page.paste_primrec.comp
      (b.pair (p.pair (off.pair (d.pair (pos.pair (nat_sub.comp credit (const 1)))))))))

end State
end Dots
