import Dots.Transfer.Binding
import Dots.Transfer.InkLift
import Dots.Transfer.SpliceLift

/-! Transfer the two blocks of a numerical fold and their raw ink to the table. -/
namespace Dots.Binding
open FFL FirstOrder SetTheory ZFOA

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  [ORingStructure (N V)] {D : Table V} {A : Ops (N V)} {n : Nat} (B : Binding D A n)
  {a i t p c z : N V}

include B

private theorem foldLayout (join : A.Join p c z) (split : A.Split p c z) :
    JoinLayout D.add (D.width p.val) (D.width c.val) (D.width z.val) := by
  constructor <;> simp only [B.width, allBelow, exBelow, B.add, B.lt, Subtype.val_inj]
  · exact fun x hx => (split.1 x hx).1
  · exact fun y hy => (split.2.1 y hy).1
  · exact fun y hy => (split.2.1 y hy).2.1
  · exact fun x hx y hy => split.2.2 x y hx hy
  · intro x hx
    rcases join.2.2.2.2.2.1 x hx with h | ⟨y,hy,e⟩
    · exact .inl h
    · exact .inr ⟨y,hy,e.symm⟩

private theorem foldGlue (x y : N V) (h : A.Glue a i t p c x y) :
    D.pasteGlue a.val i.val t.val p.val c.val x.val y.val := by
  simpa only [Table.pasteGlue, Table.pasteEdges, B.width, exBelow, B.idx, B.off, B.add,
    B.lt, B.same, B.down, Subtype.val_inj, Ops.Glue, Ops.Old, exists_and_left] using h

private theorem foldArrow (x y : N V) (h : A.Arrow a i p c x y) :
    D.pasteArrow a.val i.val p.val c.val x.val y.val := by
  simpa only [Table.pasteArrow, Table.pasteEdges, B.width, exBelow, ← B.succ_eq, B.add,
    B.lt, B.down, B.bridge, Subtype.val_inj, Ops.Arrow, Ops.Old, exists_and_left] using h

theorem fold (ha : A.node a) (h : A.Fold a z) :
    ∃ c, D.Cut a.val c ∧ D.Return n a.val c z.val := by
  obtain ⟨c,i,t,p,cut,hi,ht,hp,tick,idx,off,same,small,credit,drop,join,split,ink⟩ := h
  have paste : D.PasteInk a.val i.val t.val p.val c.val z.val := by
    refine ⟨(B.join p c z).mpr join, B.foldLayout join split, ?_, ?_,
      B.ink ink B.foldGlue B.foldArrow⟩
    · simp only [B.width, allBelow, B.lt, B.dark]
      exact fun x hx => (split.1 x hx).2
    · simp only [B.width, allBelow, B.lt, B.add, B.dark]
      exact fun y hy => (split.2.1 y hy).2.2
  have page := (B.node a).mpr ha
  have clip := B.cut cut
  have low : D.q c.val < n := by
    apply Nat.lt_of_lt_of_le _ (B.limit _ page)
    rw [← B.small _ clip.pages _ page, B.ctrl, B.ctrl, B.lt]
    exact small
  refine ⟨c.val,clip,i.val,?_,t.val,?_,p.val,(B.node p).mpr hp,?_,?_,?_,low,?_,?_,paste.foldFit⟩
  · rwa [B.width, B.lt]
  · rwa [B.width, B.lt]
  · rw [B.tick, tick]
  · unfold Table.Surface
    rw [B.idx, B.width, B.lt, B.off, off, B.zero]
    exact ⟨idx,rfl⟩
  · rwa [B.off, B.idx, B.add, B.same]
  · rwa [B.ctrl, B.bound, B.lt]
  · rwa [B.ctrl, B.ctrl, B.lt]

end Dots.Binding
