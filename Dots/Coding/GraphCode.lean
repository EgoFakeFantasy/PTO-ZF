import Dots.Coding.Code

/-! The graph computation is bounded by explicit ranges. In particular,
`close` is a fold over the permitted intermediate vertices. -/
namespace Dots
open Primrec

namespace Graph

theorem select_primrec {α : Type*} [Primcodable α] {n : α → Nat}
    {p : α → Nat → Nat → Bool} (hn : Primrec n)
    (hp : Primrec₂ (fun x : α × Nat => p x.1 x.2)) :
    Primrec (fun x => select (n x) (p x)) :=
  list_flatMap (list_range.comp hn) (.mk <|
    list_map (list_filter (list_range.comp (hn.comp fst)) hp)
      (.mk ((snd.comp fst).pair snd)))

theorem close_primrec : Primrec₂ close := by
  refine .mk <| list_foldl (h := fun (x : Nat × Edges) (rk : Edges × Nat) =>
    select x.1 fun i j =>
    rk.1.contains (i,j) || (rk.1.contains (i,rk.2) && rk.1.contains (rk.2,j)))
    (list_range.comp fst) snd (.mk ?_)
  refine select_primrec (fst.comp fst) (.mk ?_)
  have rk : Primrec (fun x : (((Nat × Edges) × Edges × Nat) × Nat) × Nat =>
      x.1.1.2) := snd.comp (fst.comp fst)
  exact Primrec.or.comp (list_contains.comp (fst.comp rk) ((snd.comp fst).pair snd))
    (Primrec.and.comp (list_contains.comp (fst.comp rk) ((snd.comp fst).pair (snd.comp rk)))
      (list_contains.comp (fst.comp rk) ((snd.comp rk).pair snd)))

theorem saturate_primrec : Primrec (fun x : Nat × Edges × Edges =>
    saturate x.1 x.2.1 x.2.2) := by
  let eqs (x : Nat × Edges × Edges) := close x.1 (select x.1 fun i j =>
    i == j || x.2.1.contains (i,j) || x.2.1.contains (j,i))
  have he : Primrec eqs := by
    refine close_primrec.comp fst (select_primrec fst (.mk ?_))
    have glue : Primrec (fun x : ((Nat × Edges × Edges) × Nat) × Nat =>
        x.1.1.2.1) := fst.comp (snd.comp (fst.comp fst))
    exact Primrec.or.comp (Primrec.or.comp (Primrec.beq.comp (snd.comp fst) snd)
      (list_contains.comp glue ((snd.comp fst).pair snd)))
      (list_contains.comp glue (snd.pair (snd.comp fst)))
  refine mk_primrec.comp he (close_primrec.comp fst (select_primrec fst (.mk ?_)))
  refine list_any (snd.comp (snd.comp (fst.comp fst))) (.mk ?_)
  have hr : Primrec (fun x : (((Nat × Edges × Edges) × Nat) × Nat) × (Nat × Nat) =>
      eqs x.1.1.1) := he.comp (fst.comp (fst.comp fst))
  exact Primrec.and.comp
    (list_contains.comp hr ((snd.comp (fst.comp fst)).pair (fst.comp snd)))
    (list_contains.comp hr ((snd.comp snd).pair (snd.comp fst)))

end Graph

theorem shift_primrec : Primrec₂ shift :=
  .mk <| list_map snd (.mk <| (nat_add.comp (fst.comp fst) (fst.comp snd)).pair
    (nat_add.comp (fst.comp fst) (snd.comp snd)))

end Dots
