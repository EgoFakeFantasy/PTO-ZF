import Dots.Upper.Labels.RowTruth
import Dots.Model.Collapse

/-! The reply ledger becomes an actual set of the target model. In raw
semantics a given numeral may have many distinct representatives. -/
namespace Dots.Site.Label
open ZFOA Filter
variable {L : Literal} (G : Limit L)

abbrev ReceivedName (t : Names L) := ∀ᶠ x in G.filter, x.a.Received (x.num t)

private theorem open_answer {a : Site L Label} {u p : a.Obj}
    (tag : Has a p .answers) (white : ¬ a.Black p) (h : (lang L).strong a u p) :
    ∃ i, a.Received i ∧ Row a i u := by
  rcases base_of_white tag white id h with ⟨_,_,other,_⟩ | ⟨other,_⟩ | ⟨_,r⟩
  · cases tag.unique other
  · cases tag.unique other
  · exact r

theorem answerBank : ∃ S : (world G).V,
    (∀ z ∈ S, ∃ t, ReceivedName G t ∧ Represents G (G.native.num t) z) ∧
    ∀ t, ReceivedName G t → ∃ z ∈ S, Represents G (G.native.num t) z := by
  obtain ⟨p,hp,all⟩ := bank G .answers
  refine ⟨(world G).val p,?_,?_⟩
  · intro z mem
    obtain ⟨u,rfl⟩ := (world G).surj z
    have h : ∀ᶠ s in G.filter, ∃ i, s.a.Received i ∧ Row s.a i (s.obj u) := by
      filter_upwards [hp, ((world G).mem_iff u p).mp mem] with s hh he
      exact open_answer hh.1 hh.2 he
    obtain ⟨t,r⟩ := pickRow G u (h.mono fun _ ⟨i,_,hi⟩ => ⟨i,hi⟩)
    refine ⟨t,?_,t,u,rfl,rfl,r⟩
    filter_upwards [h,r] with s hit row
    obtain ⟨i,hi,cert⟩ := hit
    exact Label.row.inj (cert.has.unique row.has) ▸ hi
  · intro t ht
    obtain ⟨u,r,d⟩ := all t
    refine ⟨(world G).val u,((world G).mem_iff u p).mpr ?_,t,u,rfl,rfl,r⟩
    filter_upwards [hp,ht,r,((world G).down_iff u p).mp d] with s head recd cert down
    exact ((lang L).strong_iff _ _ _).mpr ⟨down,.inr (.inl (.inr (.inr ⟨head.1,_,recd,cert⟩)))⟩

/-- Normalize only to use the library's literal arithmetic graph lemmas.
The interpreted equality axioms were already proved on the raw carrier. -/
theorem answerSet (R : Raw (world G).V) (inf : Raw.Infinity (world G).V)
    (c : G.native.M → R.Normalized inf)
    (eval : ∀ i z, Represents G i z → c i = R.val inf z) :
    ∃ S : R.Normalized inf, ∀ z, z ∈ S ↔ ∃ t, ReceivedName G t ∧ c (G.native.num t) = z := by
  obtain ⟨A,read,write⟩ := answerBank G
  refine ⟨R.val inf A,fun z => ?_⟩
  obtain ⟨x,rfl⟩ := R.val_surjective inf z
  rw [R.val_mem_iff]
  constructor
  · rintro ⟨y,hy,eq⟩
    obtain ⟨t,h,r⟩ := read y hy
    exact ⟨t,h,(eval _ _ r).trans ((R.val_eq_iff _ _ _).mpr eq).symm⟩
  · rintro ⟨t,h,e⟩
    obtain ⟨y,hy,r⟩ := write t h
    exact ⟨y,hy,(R.val_eq_iff _ _ _).mp (e.symm.trans (eval _ _ r))⟩

end Dots.Site.Label
