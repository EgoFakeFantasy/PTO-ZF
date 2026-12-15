import Dots.Upper.Seal
import Dots.Upper.Write

/-! The spare opens the key's whole scope. A single black birth then saves
that scope together with the argument, ready for any future restoration. -/
namespace Dots.Site
open ZFOA
variable {L : Literal} {ι : Type} {a b : Site L ι} {s d j : Nat} {u p : a.Obj} {l : ι}

/-- Fold at the spare, so the prefix glued by the fold includes the key itself. -/
theorem Key.activate (key : Key a (s+1) p l j d) :
    ∃ b e, ∃ m : Move s a b e, s+1 ≤ b.state.now.q ∧ b.At j (m.obj p) ∧
      (∃ dot, b.state.now.dots[j]? = some dot ∧ dot.off = 0 ∧ b.label dot.tick = some l) ∧
      (∀ i < j, ∀ x, a.At (d+i) x → b.At i (m.obj x)) := by
  obtain ⟨pt,B,h,g,spare,stored,carry,q,hj,ho,tag,_,lt,hg,hgo,hgs⟩ := key
  obtain ⟨t,mark,ht,hm,saved⟩ := stored.mark
  obtain ⟨actual,ha,_,_,off⟩ := carry.dot hg
  rw [hgo,Nat.add_zero] at off
  have same : (d+g,mark.off+g) ∈ a.state.now.graph.same := by
    rw [hm]
    exact a.sound.same_refl (List.getElem?_eq_some_iff.mp ha).choose
  have hq : s < a.state.now.q := (le_min le_rfl q).trans carry.credit
  have hk : s < actual.bound := (le_min le_rfl hgs).trans (carry.fund hg ha)
  obtain ⟨b,_,m,left,state,_,credit⟩ :=
    openFold ha ht saved hg (congrArg (· + g) off) hgo same hq hk q
  have align : ∀ i < g, ∀ x, a.At (d+i) x → b.At i (m.obj x) := by
    intro i hi x hx
    apply (hx.map m).rename
    apply b.sound.same_symm
    rw [state,off]
    exact Page.paste_prefix hi (hi.trans (List.getElem?_eq_some_iff.mp hg).choose) hx.lt
  obtain ⟨dot,hd,tick,_,offset⟩ := (left 0 stored.sound).dot hj
  rw [Nat.zero_add] at hd
  exact ⟨b,_,m,credit.symm ▸ q,align j lt p pt,
    ⟨dot,hd,by rw [offset,ho],by rw [tick]; exact m.tag tag⟩,
    fun i hi => align i (hi.trans lt)⟩

private theorem step_past {n : Nat} {x y : State} (h : Step n y x) : x.past <+: y.past := by
  rcases h.cases with ⟨_,hd⟩ | ⟨anchor,k,hw⟩ | ⟨_,_,hf⟩
  · obtain ⟨_,_,rfl⟩ := State.descend_spec hd
    exact List.prefix_rfl
  · obtain ⟨_,_,rfl⟩ := State.write_spec hw
    exact State.batch_past_prefix (x.control (x.now.q-1) x.now.pin) n anchor (k+1)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := State.fold_spec hf
    exact List.prefix_rfl

theorem Later.past (h : Later b a) : a.state.past <+: b.state.past := by
  have pre {n : Nat} {x y : State} (path : Relation.TransGen (Step n) y x) : x.past <+: y.past := by
    induction path with
    | single e => exact step_past e
    | tail _ e ih => exact (step_past e).trans ih
  exact pre h.2

/-- The body is established in the activated scope. Its subsequent transport
uses the saved left page, not the clipped image of the caller. -/
theorem Language.pack (D : Language L ι) {E : (frame L ι).Edge}
    (stable : (frame L ι).EdgeStable E) (key : Key a (D.grade l+3) p l j d)
    (hl : D.enabled l) (edge : a.Down u p)
    (body : ∀ b e (m : Move (D.grade l+2) a b e),
      (∀ i < j, ∀ x, a.At (d+i) x → b.At i (m.obj x)) → D.body l E b j 0 (m.obj u)) :
    ∃ z e, ∃ m : Move 1 a z e, D.Sealed E z (m.obj u) (m.obj p) := by
  obtain ⟨b,e,m,q,carrier,⟨dot,hd,off,tag⟩,align⟩ := key.activate
  have ready := body b e m align
  obtain ⟨i,hi⟩ := Quotient.exists_rep (m.obj u)
  have arg : b.At i.val (m.obj u) := ⟨i.isLt,hi⟩
  have input := (arg.down carrier).mp (m.map_down edge)
  let paid := b.state.control (b.state.now.q-1) b.state.now.pin
  have sound : paid.now.Sound := { b.sound with }
  have budget : D.grade l+2 ≤ paid.now.q := Nat.le_sub_one_of_lt q
  obtain ⟨z,hz,w,_⟩ := b.write none 0 (fun _ => none) (by omega) rfl
  have stored : Stored z paid.now 0 := by
    refine ⟨?_,sound,?_⟩
    · rw [hz]
      exact ⟨_,_,paid.batch_dot b.n none (Nat.lt_succ_self 0),rfl,
        paid.batch_past b.n none (Nat.lt_succ_self 0)⟩
    · rw [hz]
      exact State.batch_map sound b.n none 1
  have w1 := w.weaken (show 1 ≤ b.state.now.q-1 by omega)
  have m1 := m.weaken (show 1 ≤ D.grade l+2 by omega)
  refine ⟨z,_,m1.trans w1,?_⟩
  rw [m1.obj_trans w1]
  refine ⟨l,paid.now,j,i.val,0,hl,⟨stored,⟨dot,hd,off,w.tag tag⟩,input,arg.map w,carrier.map w⟩,
    budget,?_⟩
  intro c later ledger frozen left y hy
  have path := w.trans_later later
  have control : Page.Carry (D.grade l) b.state.now paid.now 0 :=
    Page.Carry.control b.state _ _ (by omega)
  have restore : Move (D.grade l) b c 0 := {
    toCarry := control.trans (left.weaken (by omega))
    level := path.1
    future := path.2.to_reflTransGen
    ledger := fun _ h => ledger (w.ledger h)
    past := path.past
    frozen := fun k hk => (frozen k (hk.trans_le w.past.length_le)).trans (w.frozen k hk) }
  have here := arg.map restore
  rw [Nat.zero_add] at here
  rw [(hy.eq here).mpr (c.sound.same_refl hy.lt)]
  exact D.keep l stable restore j 0 _ ready

end Dots.Site
