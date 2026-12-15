import Dots.Upper.Bundle

/-! Collection at a live site. The first fold brings the key and collecting
neighbour to the surface. The second fold produces two different maps of
the caller: only the arguments of the predicate must agree. -/
namespace Dots.Site.Bundle

variable {L : ZFOA.Literal} {ι α : Type} {a : Site L ι} {s j d : Nat} {p Q x y : a.Obj}

private def Surface (a : Site L ι) (r : Nat) (p Q : a.Obj) (j : Nat) : Prop :=
  a.At j p ∧ a.At (j+1) Q ∧ r ≤ a.state.now.q ∧ ∃ h u : Dot,
    a.state.now.dots[j]? = some h ∧ h.off = 0 ∧ r ≤ h.bound ∧
    a.state.now.dots[j+1]? = some u ∧ u.off = 0 ∧ u.black = true

/-- Folding at the spare, rather than at the key, identifies both members
of the pair and all earlier captures with their surface copies. -/
private theorem activate (h : Bundle a (s+3) p Q j d) :
    ∃ (b : Site L ι) (e : Nat) (m : Move (s+2) a b e),
      Surface b (s+3) (m.obj p) (m.obj Q) j ∧
      ∀ {i} {u : a.Obj}, i < j → a.At (d+i) u → b.At i (m.obj u) := by
  obtain ⟨hp,hQ,B,k,u,g,stored,carry,q,hk,ko,_,kf,hu,uo,ub,_,hg,go,gf⟩ := h
  obtain ⟨t,mark,ht,mo,saved⟩ := stored.mark
  obtain ⟨key,hi,_,_,off⟩ := carry.dot hg
  rw [go,Nat.add_zero] at off
  have hq : s+2 < a.state.now.q := (le_min le_rfl q).trans carry.credit
  have hf : s+2 < key.bound := (le_min le_rfl gf).trans (carry.fund hg hi)
  have right : d+(j+2) < a.state.now.width := (List.getElem?_eq_some_iff.mp hi).choose
  have left : j+2 < B.width := (List.getElem?_eq_some_iff.mp hg).choose
  have same : (d+(j+2),mark.off+(j+2)) ∈ a.state.now.graph.same := by
    rw [mo]; exact a.sound.same_refl right
  obtain ⟨b,_,m,_,state,_,credit⟩ :=
    openFold hi ht saved hg (congrArg (· + (j+2)) off) go same hq hf q
  have align : ∀ {i} {v : a.Obj}, i < j+2 → a.At (d+i) v → b.At i (m.obj v) := by
    intro i v lt atv
    apply (atv.map m).rename
    apply b.sound.same_symm
    rw [state,off]
    exact Page.paste_prefix lt (lt.trans left) atv.lt
  refine ⟨b,_,m,⟨align (by omega) hp,align (by omega) hQ,credit.symm ▸ q,
    k,u,?_,ko,kf,?_,uo,ub⟩,fun lt => align (by omega)⟩
  · rw [state]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).choose).trans hk
  · rw [state]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hu).choose).trans hu

/-- Save the entire active caller and open that page at `p`. The bridge
lands at the right `Q`; ideal and prefix glue do not identify arbitrary witnesses. -/
private theorem square (h : Surface a (s+3) p Q j) :
    ∃ (z : Site L ι) (e : Nat) (m : Move (s+1) a z e) (l : Move (s+1) a z 0),
      (∀ y, z.Down (l.obj y) (m.obj Q)) ∧
      ∀ v, (a.Down v p ∨ ∃ i < j, a.At i v) → l.obj v = m.obj v := by
  obtain ⟨hp,hQ,q,k,u,hk,ko,kf,hu,uo,ub⟩ := h
  let A := a.state.control (a.state.now.q-1) a.state.now.pin
  have sound : A.now.Sound := { a.sound with }
  have paid : s+2 ≤ A.now.q := Nat.le_sub_one_of_lt q
  obtain ⟨b,hb,w,_,_⟩ := write a none 0 (fun _ => none) (Nat.zero_lt_of_lt q) rfl
  have mark : b.state.now.dots[A.now.width]? = some ⟨true,A.past.length,0,a.n⟩ := by
    rw [hb]; exact A.batch_dot a.n none (show 0 < 1 by decide)
  have saved : b.state.past[A.past.length]? = some A.now := by
    rw [hb]; exact A.batch_past a.n none (show 0 < 1 by decide)
  have pivot : A.now.dots[j]? = some k := hk
  have hi : b.state.now.dots[j]? = some k := by
    rw [hb]; exact (List.getElem?_append_left hp.lt).trans hk
  have bridge : b.state.now.bridge (0+j) 0 = true := by
    have next : b.state.now.dots[j+1]? = some u := by
      rw [hb]; exact (List.getElem?_append_left hQ.lt).trans hu
    simp [Page.bridge,next,uo,ub]
  have hq : s+1 < b.state.now.q := by rw [hb,State.batch_q]; exact paid
  have same : (j,0+j) ∈ b.state.now.graph.same := by
    rw [Nat.zero_add]; exact b.sound.same_refl (List.getElem?_eq_some_iff.mp hi).choose
  obtain ⟨z,_,r,keep,state,_⟩ := openFold hi mark saved pivot
    (by rw [ko,Nat.zero_add]) ko same hq (by omega) paid
  have m : Move (s+1) a z (A.now.width+0) := (w.weaken (Nat.le_of_succ_le paid)).trans r
  have l : Move (s+1) a z 0 := { m with toCarry :=
    (Page.Carry.control a.state _ _ (Nat.le_of_succ_le paid)).trans (keep _ sound) }
  refine ⟨z,_,m,l,?_,?_⟩
  · intro y
    induction y using Quotient.inductionOn with
    | _ i =>
      have atY : a.At i.val (a.obj i) := ⟨i.isLt,rfl⟩
      apply ((atY.map l).down (hQ.map m)).mpr
      rw [Nat.zero_add,Nat.add_assoc,state,ko]
      exact Page.paste_bridge i.isLt bridge
  · have agree : ∀ {i} {v : a.Obj}, a.At i v → (i < j ∨ (i,j) ∈ a.state.now.graph.down) →
        l.obj v = m.obj v := by
      intro i v atv test
      apply ((atv.map l).eq (atv.map m)).mpr
      rw [Nat.zero_add,Nat.add_assoc,state,ko]
      rcases test with lt | down
      · exact Page.paste_prefix lt atv.lt (atv.map w).lt
      · exact Page.paste_ideal down atv.lt (atv.map w).lt
    rintro v (down | ⟨i,lt,atv⟩)
    · induction v using Quotient.inductionOn with
      | _ i =>
        have atv : a.At i.val (a.obj i) := ⟨i.isLt,rfl⟩
        exact agree atv (.inr ((atv.down hp).mp down))
    · exact agree atv (.inl lt)

/-- Transport the test along the left map, but retain the right image of
all its free parameters and of the chosen collecting object. -/
theorem boundWitness {F : (frame L ι).Pred (Option α)}
    (h : Bundle a (s+3) p Q j d) (hx : a.Down x p) (stable : (frame L ι).Stable s F)
    (ρ : α → a.Obj) (arg : ∀ i, ρ i = x ∨ ∃ k < j, a.At (d+k) (ρ i))
    (hy : F a (fun i => Option.elim i y ρ)) :
    ∃ (z : Site L ι) (e : Nat) (m : Move (s+1) a z e) (y' : z.Obj),
      z.Down y' (m.obj Q) ∧ F z (fun i => Option.elim i y' (m.obj ∘ ρ)) := by
  obtain ⟨b,_,w,surface,captured⟩ := activate h
  obtain ⟨z,_,m,l,down,agree⟩ := square surface
  let f := w.weaken (Nat.le_succ (s+1))
  refine ⟨z,_,f.trans m,l.obj (w.obj y),?_,?_⟩
  · rw [f.obj_trans m]; exact down _
  · rw [f.obj_trans m]
    refine stable.transport (f := (f.trans l).obj) ⟨_,(f.trans l).weaken (Nat.le_succ s),rfl⟩ ?_ hy
    rw [f.obj_trans l]
    intro i
    cases i with
    | none => rfl
    | some i =>
      apply agree (w.obj (ρ i))
      rcases arg i with eq | ⟨k,lt,atv⟩
      · rw [eq]; exact .inl (w.map_down hx)
      · exact .inr ⟨k,lt,captured lt atv⟩

end Dots.Site.Bundle
