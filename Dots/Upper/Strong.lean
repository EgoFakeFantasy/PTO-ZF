import Dots.Upper.Seal

/-! Strong membership by recursion on strict futures. A seal only consults the
recursive edge inside the future cone of a site strictly later than its own. -/
namespace Dots.Site.Language

variable {L : ZFOA.Literal} {ι : Type} (D : Language L ι)

/-- Extend the recursive answers by false outside the strict future. -/
private def guarded (a : Site L ι)
    (rec : (b : Site L ι) → Later b a → b.Obj → b.Obj → Prop) : (frame L ι).Edge :=
  fun b u p => ∃ h : Later b a, rec b h u p

private def strongStep (a : Site L ι)
    (rec : (b : Site L ι) → Later b a → b.Obj → b.Obj → Prop) : a.Obj → a.Obj → Prop :=
  D.operator (guarded a rec) a

noncomputable def strong : (frame L ι).Edge :=
  later_wf.fix (C := fun a : Site L ι => a.Obj → a.Obj → Prop) D.strongStep

theorem strong_iff (a : Site L ι) (u p : a.Obj) :
    D.strong a u p ↔ a.Down u p ∧ (a.Black p ∨ D.base a u p ∨ D.Sealed D.strong a u p) := by
  let E := guarded a (fun b _ => D.strong b)
  have eq : D.strong a = D.operator E a := WellFounded.fix_eq _ _ _
  have agree (z : Site L ι) (hz : Later z a) : (frame L ι).EdgeAgree E D.strong z := by
    rintro b f ⟨e,m,rfl⟩ x y
    exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨hz.trans_move m,h⟩⟩
  rw [eq]
  refine and_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_))
  unfold Sealed
  refine exists_congr fun l => exists_congr fun P => exists_congr fun j =>
    exists_congr fun x => exists_congr fun d => ?_
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  refine forall_congr' fun z => imp_congr_right fun hz => ?_
  refine imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr Iff.rfl ?_))
  exact forall_congr' fun y => imp_congr Iff.rfl (D.locality l (agree z hz) j 0 y)

theorem down {a : Site L ι} {u p : a.Obj} (h : D.strong a u p) : a.Down u p :=
  ((D.strong_iff a u p).mp h).1

/-- Moving a seal restricts its promise: the target's future extends the
source's ledger and still agrees on the source's frozen labels. -/
theorem Sealed.map {D : Language L ι} {E : (frame L ι).Edge} {a b : Site L ι}
    {u p : a.Obj} {s e : Nat} (h : D.Sealed E a u p) (m : Move s a b e) :
    D.Sealed E b (m.obj u) (m.obj p) := by
  obtain ⟨l,P,j,x,d,enabled,ticket,grade,promise⟩ := h
  refine ⟨l,P,j,x,e+d,enabled,ticket.map m,grade,?_⟩
  intro z hz ledger frozen
  exact promise z (m.trans_later hz) (fun _ hi => ledger (m.ledger hi))
    (fun i hi => (frozen i (lt_of_lt_of_le hi m.past.length_le)).trans (m.frozen i hi))

theorem persistent : (frame L ι).EdgeStable D.strong := by
  rintro a b f ⟨e,m,rfl⟩ u p h
  obtain ⟨hd,reason⟩ := (D.strong_iff a u p).mp h
  refine (D.strong_iff b _ _).mpr ⟨m.map_down hd, ?_⟩
  rcases reason with hb | hb | hs
  · exact Or.inl (m.map_black hb)
  · exact Or.inr (Or.inl (D.stable ⟨e,m,rfl⟩ hb))
  · exact Or.inr (Or.inr (hs.map m))

end Dots.Site.Language
