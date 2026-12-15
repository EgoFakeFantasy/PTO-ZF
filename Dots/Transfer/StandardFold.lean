import Dots.Transfer.Rules
import Dots.Transfer.StandardCopy
import Dots.Transfer.StandardInk
import Dots.Transfer.StandardJoin

/-! A successful fold pastes the saved page to the left of the clipped caller.
The support uses the key's offset; the strict ideal uses the bookmark's. -/
namespace Dots.Ops
open Encodable

variable {n i t q : Nat} {a p z : State} {key mark : Dot}

private theorem old_edges {m w x y : Nat} {left right : Edges}
    (hl : ∀ {u v}, (u,v) ∈ left → u < m ∧ v < m)
    (hr : ∀ {u v}, (u,v) ∈ right → u < w ∧ v < w)
    (h : (x,y) ∈ left ++ shift m right) :
    (x < m ∧ y < m ∧ (x,y) ∈ left) ∨
    ∃ u v, u < w ∧ v < w ∧ (u,v) ∈ right ∧ x = m+u ∧ y = m+v := by
  rcases List.mem_append.mp h with h | h
  · exact .inl ⟨(hl h).1,(hl h).2,h⟩
  · obtain ⟨⟨u,v⟩,huv,e⟩ := List.mem_map.mp h
    cases e
    exact .inr ⟨u,v,(hr huv).1,(hr huv).2,huv,rfl,rfl⟩

private theorem fold_ink (ha : Reach n a) (hp : Reach n p)
    (hi : a.now.dots[i]? = some key) (hm : a.now.dots[t]? = some mark)
    (ho : key.off ≤ i) (hj : i - key.off < p.now.width) (ht : mark.off + p.now.width = t)
    (hz : Reach n z) (paste : z.now = p.now.paste a.now key.off mark.off (i-key.off) q) :
    (standard n).Ink (encode z)
      ((standard n).Glue (encode a) i t (encode p) (encode (a.control q a.now.pin)))
      ((standard n).Arrow (encode a) i (encode p) (encode (a.control q a.now.pin))) := by
  have hg := congrArg Page.graph paste
  dsimp only [Page.paste] at hg
  refine standard_ink_of_width hz ((congrArg Page.width paste).trans (Page.paste_width _ _ _ _ _ _))
    hg ?_ ?_
  · intro x y h
    simp only [Glue, Old, standard, Fields.width_encode, Fields.same_encode, Fields.down_encode,
      Fields.idx_encode hi, Fields.off_encode hi, Fields.off_encode hm, List.contains_iff_mem]
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact .inl (old_edges hp.sound.same_bounds ha.sound.same_bounds h)
      · obtain ⟨k,hk,e⟩ := List.mem_map.mp h
        cases e
        have hx := List.mem_range.mp hk
        have hi' : i < a.now.width := (List.getElem?_eq_some_iff.mp hi).choose
        exact .inr (.inl ⟨hx.trans hj,hx,show key.off+x < a.now.width by omega,rfl⟩)
    · obtain ⟨k,hk,e⟩ := List.mem_map.mp h
      cases e
      obtain ⟨hx,hd⟩ := List.mem_filter.mp hk
      have hx' := List.mem_range.mp hx
      have ht' : t < a.now.width := (List.getElem?_eq_some_iff.mp hm).choose
      exact .inr (.inr ⟨hx',List.contains_iff_mem.mp hd,show mark.off+x < a.now.width by omega,rfl⟩)
  · intro x y h
    simp only [Arrow, Old, standard, Fields.width_encode, Fields.down_encode, Fields.bridge_encode hi,
      List.contains_iff_mem]
    rcases List.mem_append.mp h with h | h
    · exact .inl (old_edges hp.sound.down_bounds ha.sound.down_bounds h)
    rw [Nat.add_sub_of_le ho] at h
    split at h
    · rename_i hb
      obtain ⟨k,hk,e⟩ := List.mem_map.mp h
      cases e
      refine .inr ⟨List.mem_range.mp hk,hb,?_,rfl⟩
      change i+1 < a.now.width
      by_contra hle
      simp [Page.bridge, List.getElem?_eq_none (Nat.le_of_not_lt hle)] at hb
    · simp at h

theorem std_fold (ha : Reach n a) (run : a.fold i t = some z) :
    (standard n).Fold (encode a) (encode z) := by
  have hz := ha.fold run
  obtain ⟨key,mark,r,pivot,hi,hm,hr,hpivot,ho,hzero,hs,pos,hz'⟩ := State.fold_spec run
  obtain ⟨_,hr',hp⟩ := ha.tick hm
  rw [hr] at hr'
  cases Option.some.inj hr'
  obtain ⟨_,_,hr',ht,_⟩ := ha.shape.now.dot hm
  rw [hr] at hr'
  cases Option.some.inj hr'
  let p : State := ⟨a.past.take mark.tick,r⟩
  let q := min a.now.q (min key.bound r.q) - 1
  have hq : q < min a.now.q (min key.bound r.q) := Nat.sub_lt pos (by decide)
  obtain ⟨hqa,hq'⟩ := lt_min_iff.mp hq
  obtain ⟨hqb,hqr⟩ := lt_min_iff.mp hq'
  have hc := ha.clip (q := q) (hqa.le.trans ha.shape.now.q)
  have hj : i - key.off < r.width := (List.getElem?_eq_some_iff.mp hpivot).choose
  have past : a.past = z.past := (congrArg State.past hz').symm
  have paste : z.now = r.paste a.now key.off mark.off (i-key.off) q := congrArg State.now hz'
  obtain ⟨join,split⟩ := std_join hp hc hz
    ⟨a.past.drop mark.tick,(List.take_append_drop _ _).trans past⟩ past paste (Nat.zero_lt_of_lt hj)
  refine ⟨_,i,t,encode p,std_cut ha hc,?_,?_,reachCode_encode.mpr hp,Fields.tick_encode hm hr,
    ?_,?_,?_,?_,?_,?_,join,split,fold_ink ha hp hi hm ho hj ht hz paste⟩
  all_goals simp only [standard, Fields.width_encode, Fields.ctrl_encode, Fields.bound_encode hi,
    Fields.idx_encode hi, Fields.off_encode hm, Fields.same_encode]
  · exact (List.getElem?_eq_some_iff.mp hi).choose
  · exact (List.getElem?_eq_some_iff.mp hm).choose
  · exact hj
  · exact (Fields.off_encode (a := p) hpivot).trans hzero
  · exact hs
  · exact hqa
  · exact hqb
  · exact hqr

end Dots.Ops
