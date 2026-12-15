import Dots.History.Events
import Mathlib.SetTheory.Ordinal.Rank

namespace ZFOA.Events

open Ordinal

/-- If the root rank were below the order type, `typein_surj` would give a reply
at that rank. Each move lowers the rank, so the next such reply lies strictly
below every previous reply, contradicting well-foundedness. -/
theorem Progress.rank_bound {X H : Type} {r : X → X → Prop} [IsWellOrder X r]
    {step : H → H → Prop} {live : H → List X → Prop} {root : H}
    (p : Progress (Relation.TransGen step) r live) (init : live root []) (acc : Acc step root) :
    Ordinal.type r ≤ acc.rank := by
  have down {b a} (e : Relation.TransGen step b a) (ha : Acc step a) :
      ∃ hb : Acc step b, hb.rank < ha.rank := by
    induction e with
    | single h => exact ⟨ha.inv h, ha.rank_lt_of_rel h⟩
    | tail _ h ih =>
      obtain ⟨hb, lt⟩ := ih (ha.inv h)
      exact ⟨hb, lt.trans (ha.rank_lt_of_rel h)⟩
  apply le_of_not_gt
  intro lt
  obtain ⟨x, hx⟩ := typein_surj r lt
  have low : Below r [] x := by simp [Below]
  generalize [] = s at init low
  clear lt
  induction x using (IsWellOrder.wf (r := r)).induction generalizing root s with
  | h x ih =>
    have lower {y} (hy : r y x) : Below r s y := fun z hz => trans_of r hy (low z hz)
    have descend {b t} (e : Relation.TransGen step b root) (ht : live b t)
        (keep : ∀ y, r y x → Below r t y) : False := by
      obtain ⟨hb, hlt⟩ := down e acc
      rw [← hx] at hlt
      obtain ⟨y, hy⟩ := typein_surj r (hlt.trans (typein_lt_type r x))
      have yx := (typein_lt_typein r).mp (hy.trans_lt hlt)
      exact ih y yx hb hy t ht (keep y yx)
    rcases p root s init with ⟨b, e, hb⟩ | ⟨q, resume⟩
    · exact descend e hb fun _ => lower
    · have reply : Reply r q x := by cases q with
      | first => trivial
      | next z hz => exact low z hz
      obtain ⟨b, e, hb⟩ := resume x reply
      apply descend e hb
      intro y hy z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact lower hy z hz

end ZFOA.Events
