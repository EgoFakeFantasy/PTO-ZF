import Dots.Lower
import Dots.Upper
import Dots.History.ProgressRank

/-! # The rank of the bookmark game

Only the three operations matter. An entire batch is one turn, and different
choices leading to the same state count as the same successor. -/
namespace Dots
open ZFOA

/-- `Turn n b a` means that one public action takes `a` to `b`.
As in `State.write`, `k` is the number of dots after the first. -/
def Turn (n : Nat) (b a : State) : Prop :=
  (∃ i, a.descend n i = some b) ∨ (∃ x k, a.write n x k = some b) ∨
  (∃ i t, a.fold i t = some b)

theorem turn_eq_step (n : Nat) : Turn n = Step n := by
  funext b a
  refine propext ⟨?_, Step.cases⟩
  rintro (⟨i,h⟩ | ⟨x,k,h⟩ | ⟨i,t,h⟩)
  · exact ⟨3*i, by simpa [step, Nat.mul_div_cancel_left] using h⟩
  · exact Site.write_step h
  · exact ⟨Nat.pair i t * 3 + 2, (Site.step_fold n a i t).trans h⟩

/-- Each successor lifts to a child of the given history. Its rank is
therefore bounded by a strictly earlier point of this one block. -/
theorem rank_bound {n : Nat} (u : tree.Node n) {a : State} (run : machine.eval n u.val = some a) :
    ∃ h : Acc (Turn n) a, h.rank ≤ Ordinal.typein (tree.block n) u := by
  induction u using (block_wellOrder n).wf.induction generalizing a with
  | h u ih =>
    have child (b : State) (e : Turn n b a) :
        ∃ h : Acc (Turn n) b, h.rank < Ordinal.typein (tree.block n) u := by
      rw [turn_eq_step] at e
      obtain ⟨c,hc⟩ := e
      have next := machine.eval_snoc_iff.mpr ⟨a, run, show machine.next n a c = some b from hc⟩
      let v : tree.Node n := ⟨u.val ++ [c], b, next⟩
      have lt : tree.block n v u := History.extension (List.prefix_append _ [c]) (by simp [v])
      obtain ⟨h,le⟩ := ih v lt next
      exact ⟨h, le.trans_lt ((Ordinal.typein_lt_typein _).mpr lt)⟩
    refine ⟨⟨a, fun b e => (child b e).choose⟩, ?_⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun b => Order.succ_le_iff.mpr (child b.val b.property).choose_spec

theorem seed_acc (n : Nat) : Acc (Turn n) (seed n) :=
  (rank_bound (tree.root n) (a := seed n) rfl).choose

/-- A terminal state has rank zero. In general take the supremum of
`rank(b) + 1` over all successors `b`, with no order on the actions. -/
noncomputable def levelRank (n : Nat) : Ordinal.{0} := (seed_acc n).rank

noncomputable def gameRank : Ordinal.{0} := ⨆ n, levelRank n

theorem levelRank_lt_block (n : Nat) : levelRank n < Ordinal.type (tree.block n) :=
  (rank_bound (tree.root n) (a := seed n) rfl).choose_spec.trans_lt (Ordinal.typein_lt_type _ _)

theorem levelRank_lt_pto (n : Nat) : levelRank n < pto :=
  (levelRank_lt_block n).trans_le (fixed_cover n).le_pto

theorem gameRank_le_pto : gameRank ≤ pto :=
  Ordinal.iSup_le fun n => (levelRank_lt_pto n).le

/-- A position is an exact budget for the reply game. In the reverse
implication it suffices to ask below the most recent answer every time. -/
theorem winning_iff_le_rank {X : Type} {r : X → X → Prop} [IsWellOrder X r]
    {n : Nat} {a : State} (ha : Acc (Turn n) a) :
    Winning r n a [] ↔ Ordinal.type r ≤ ha.rank := by
  unfold Winning
  rw [← turn_eq_step]
  constructor
  · rintro ⟨live, progress, start⟩
    exact progress.rank_bound start ha
  · intro bound
    let cost : List X → Ordinal.{0}
      | [] => Ordinal.type r
      | x :: _ => Ordinal.typein r x
    refine ⟨fun b s => ∃ h : Acc (Turn n) b, cost s ≤ h.rank, ?_, ha, bound⟩
    rintro b s ⟨h,le⟩
    have ask : ∃ q : Events.Query s, ∀ x, Events.Reply r q x → Ordinal.typein r x < cost s := by
      cases s with
      | nil => exact ⟨.first, fun x _ => Ordinal.typein_lt_type r x⟩
      | cons y t => exact ⟨.next y (by simp), fun _ e => (Ordinal.typein_lt_typein r).mpr e⟩
    obtain ⟨q,ok⟩ := ask
    right
    refine ⟨q, fun x hx => ?_⟩
    have lt := (ok x hx).trans_le le
    rw [Acc.rank_eq, Ordinal.lt_iSup_iff] at lt
    obtain ⟨⟨c,e⟩,hc⟩ := lt
    exact ⟨c, .single e, h.inv e, Order.lt_succ_iff.mp hc⟩

/-- Every presentation is bounded by the rank at a single control level. -/
theorem presentation_le_levelRank (P : Presentation) : ∃ n, P.orderType ≤ levelRank n := by
  obtain ⟨n, win⟩ := compile P
  exact ⟨n, (winning_iff_le_rank (seed_acc n)).mp win⟩

theorem pto_le_gameRank : pto ≤ gameRank := by
  apply pto_le_iff.mpr
  intro P
  obtain ⟨n,h⟩ := presentation_le_levelRank P
  exact h.trans (Ordinal.le_iSup levelRank n)

theorem zf_pto_rank : pto = gameRank := le_antisymm pto_le_gameRank gameRank_le_pto

end Dots
