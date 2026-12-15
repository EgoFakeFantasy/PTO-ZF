import Dots.Upper.Labels.Universe
import Dots.Upper.Labels.Draw

namespace Dots.Site.Label
open ZFOA Filter

variable {L : Literal} (G : Limit L)

theorem base_of_white {a : Site L Label} {u p : a.Obj} {l : Label}
    (tag : Has a p l) (white : ¬a.Black p) (off : ¬enabled l)
    (h : (lang L).strong a u p) : base L a u p := by
  rcases ((lang L).strong_iff a u p).mp h with ⟨_,black | basic | hs⟩
  · exact (white black).elim
  · exact basic
  · exact (off (sealed_label l tag hs)).elim

theorem pickRow (u : Names L) (h : ∀ᶠ s in G.filter, ∃ i, Row s.a i (s.obj u)) :
    ∃ t, Draws G t u := by
  refine G.pick_num (s := 0) (α := Unit) (β := Empty) (fun a z _ i => Row a i (z ()))
    ?_ (fun _ => u) Empty.elim ?_
  · rintro _ i a b f ⟨_,m,rfl⟩ z row
    exact Row.map row m
  · filter_upwards [h] with s hs
    obtain ⟨i,hi⟩ := hs
    exact ⟨s.a,id,i,(frame L Label).refl _ _,hi⟩

private theorem row_lt {a : Site L Label} {u p : a.Obj} {i : Nat} (r : Row a i p)
    (h : (lang L).strong a u p) : ∃ j, j < i ∧ Row a j u := by
  rcases base_of_white r.has r.white id h with ⟨k,j,tag,lt,row⟩ | ⟨tag,_⟩ | ⟨tag,_⟩
  · exact ⟨j,Label.row.inj (tag.unique r.has) ▸ lt,row⟩
  · cases r.has.unique tag
  · cases r.has.unique tag

theorem openMem {i : G.native.M} {x z : (world G).V} (hx : Represents G i x) (hz : z ∈ x) :
    ∃ j, j < i ∧ Represents G j z := by
  obtain ⟨t,p,rfl,rfl,r⟩ := hx
  obtain ⟨u,rfl⟩ := (world G).surj z
  have h : ∀ᶠ s in G.filter, ∃ j, j < s.num t ∧ Row s.a j (s.obj u) := by
    filter_upwards [r,((world G).mem_iff u p).mp hz] with s hr he
    exact row_lt hr he
  obtain ⟨v,hv⟩ := pickRow G u (h.mono fun _ ⟨j,_,hj⟩ => ⟨j,hj⟩)
  refine ⟨G.native.num v,(G.native.lt_iff v t).mpr ?_,v,u,rfl,rfl,hv⟩
  filter_upwards [h,hv] with s hs hr
  obtain ⟨j,lt,rj⟩ := hs
  change s.num v < s.num t
  exact Label.row.inj (rj.has.unique hr.has) ▸ lt

/-- The requested index and the upper bound travel on separate coordinates. -/
private theorem rowBelow (t p : Names L)
    (h : ∀ᶠ s in G.filter, ∃ (b : Site L Label) (f : s.a.Obj → b.Obj) (y : b.Obj),
      (frame L Label).Move 1 f ∧ Row b (s.num t) y ∧ b.Down y (f (s.obj p))) :
    ∃ u, Draws G t u ∧ (world G).Down ((world G).val u) ((world G).val p) := by
  let R : (frame L Label).Rel := fun a z y => Row a (z 0).1 y.2 ∧ a.Down y.2 (z 1).2
  have stable : (frame L Label).RStable 0 R := by
    rintro a b f ⟨_,m,rfl⟩ z y ⟨r,d⟩
    exact ⟨r.map m,m.map_down d⟩
  let e : Nat → Names L := fun n => if n = 0 then t else p
  have possible : ∀ᶠ s in G.filter, (frame L Label).Possible 0 R s.a (s.v ∘ e) := by
    filter_upwards [h] with s hs
    obtain ⟨b,f,y,hf,r,d⟩ := hs
    exact ⟨b,f,(0,y),hf,r,d⟩
  obtain ⟨u,hu⟩ := G.witness stable e possible
  exact ⟨u,hu.mono fun _ h => h.1,hu.mono fun _ h => h.2⟩

theorem pack {i : G.native.M} {x : (world G).V} (hx : Represents G i x)
    (j : G.native.M) (hj : j < i) : ∃ z, Represents G j z ∧ z ∈ x := by
  obtain ⟨t,p,rfl,rfl,r⟩ := hx
  obtain ⟨v,rfl⟩ := G.native.surj j
  have lt : ∀ᶠ s in G.filter, s.num v < s.num t := (G.native.lt_iff v t).mp hj
  obtain ⟨u,hu,d⟩ := rowBelow G v p (by
    filter_upwards [r,lt] with s hr hlt
    obtain ⟨y,dy,ry⟩ := hr.prev hlt
    exact ⟨s.a,id,y,(frame L Label).refl _ _,ry,dy⟩)
  refine ⟨(world G).val u,⟨v,u,rfl,rfl,hu⟩,((world G).mem_iff u p).mpr ?_⟩
  filter_upwards [r,lt,hu,((world G).down_iff u p).mp d] with s hr hlt hrow hd
  exact ((lang L).strong_iff _ _ _).mpr ⟨hd,.inr (.inl (.inl ⟨_,_,hr.has,hlt,hrow⟩))⟩

/-- Fix the black enclosure first. Its white head then works for every native
index, even though each row can require a different subsequent write. -/
theorem bank (l : Label) :
    ∃ p : Names L, (∀ᶠ s in G.filter, Has s.a (s.obj p) l ∧ ¬s.a.Black (s.obj p)) ∧
      ∀ t : Names L, ∃ u, Draws G t u ∧ (world G).Down ((world G).val u) ((world G).val p) := by
  let B : (frame L Label).Pred (Option Unit) := fun a z =>
    a.Black (z none) ∧ a.Down (z (some ())) (z none)
  have stableB : (frame L Label).Stable 0 B := by
    rintro a b f ⟨_,m,rfl⟩ z ⟨black,d⟩
    exact ⟨m.map_black black,m.map_down d⟩
  obtain ⟨W,hW⟩ := G.pick stableB (fun _ => .seed) (by
    filter_upwards [G.good 2] with s hs
    have q := hs.1.1
    obtain ⟨b,m,y,black,d⟩ := enclose s.a (by omega)
    exact ⟨b,m.obj,⟨0,m.weaken (by omega),rfl⟩,y,black,d (s.obj .seed)⟩)
  let H : (frame L Label).Pred (Option Unit) := fun a z =>
    Has a (z none) l ∧ ¬a.Black (z none) ∧ a.Down (z (some ())) (z none)
  have stableH : (frame L Label).Stable 0 H := by
    rintro a b f ⟨_,m,rfl⟩ z ⟨tag,white,d⟩
    exact ⟨tag.map m,m.map_white white,m.map_down d⟩
  obtain ⟨p,hp⟩ := G.pick stableH (fun _ => W) (by
    filter_upwards [G.good 2] with s hs
    have q := hs.1.1
    obtain ⟨b,m,y,tag,d,white⟩ := drawHead (s.obj W) l (by omega)
    exact ⟨b,m.obj,⟨0,m.weaken (by omega),rfl⟩,y,tag,white,d⟩)
  refine ⟨p,hp.mono fun _ h => ⟨h.1,h.2.1⟩,fun t => rowBelow G t p ?_⟩
  filter_upwards [G.good 2,hW,hp] with s hs hw hh
  have q := hs.1.1
  obtain ⟨b,m,y,ry,d,_⟩ := draw hw.2 hw.1 (s.num t) (by omega)
  exact ⟨b,m.obj,y,⟨0,m.weaken (by omega),rfl⟩,ry,d.trans (m.map_down hh.2.2)⟩

theorem Limit.numbers : ∃ I : (world G).V, (∀ i, ∃ x, Represents G i x ∧ x ∈ I) ∧
    ∀ {x}, x ∈ I → ∃ i, Represents G i x := by
  obtain ⟨p,hp,rows⟩ := bank G .numbers
  refine ⟨(world G).val p,?_,?_⟩
  · intro i
    obtain ⟨t,rfl⟩ := G.native.surj i
    obtain ⟨u,r,d⟩ := rows t
    refine ⟨(world G).val u,⟨t,u,rfl,rfl,r⟩,((world G).mem_iff u p).mpr ?_⟩
    filter_upwards [hp,r,((world G).down_iff u p).mp d] with s head hr hd
    exact ((lang L).strong_iff _ _ _).mpr ⟨hd,.inr (.inl (.inr (.inl ⟨head.1,_,hr⟩)))⟩
  · intro x hx
    obtain ⟨u,rfl⟩ := (world G).surj x
    have h : ∀ᶠ s in G.filter, ∃ i, Row s.a i (s.obj u) := by
      filter_upwards [hp,((world G).mem_iff u p).mp hx] with s head he
      rcases base_of_white head.1 head.2 id he with ⟨_,_,tag,_⟩ | ⟨_,row⟩ | ⟨tag,_⟩
      · cases head.1.unique tag
      · exact row
      · cases head.1.unique tag
    obtain ⟨t,r⟩ := pickRow G u h
    exact ⟨_,t,u,rfl,rfl,r⟩

end Dots.Site.Label
