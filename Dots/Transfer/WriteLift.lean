import Dots.Transfer.Binding
import Dots.Lower.BirthInk
import Dots.Transfer.InkLift
import Dots.Transfer.SpliceLift

/-! Lift each birth certificate and the definable sequence of a write.
The sequence length is an internal natural, not an external list length. -/
namespace Dots.Binding
open FFL FirstOrder SetTheory ZFOA

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  [ORingStructure (N V)] {D : Table V} {A : Ops (N V)} {n : Nat} (B : Binding D A n)

include B

private theorem writePins {a b : N V} (pin : ∀ i, A.pin b i ↔ A.pin a i) :
    ∀ i, D.pin b.val i ↔ D.pin a.val i := by
  intro i
  have eq (hi : i ∈ (ω : V)) :=
    (B.pin b ⟨i,hi⟩).trans ((pin _).trans (B.pin a _).symm)
  exact ⟨fun h => (eq (B.pinNat _ _ h)).mp h, fun h => (eq (B.pinNat _ _ h)).mpr h⟩

theorem append (bounds : A.Bounded) {a b : N V} (h : A.Append a b) :
    D.Append a.val b.val := by
  obtain ⟨ha,⟨copy,width,tick,off,last,old,ctrl,pin⟩,ink⟩ := h
  have page := (B.node a).mpr ha
  have bounded (i j : V) (e : D.same a.val i j ∨ D.down a.val i j) :
      i ∈ D.width a.val ∧ j ∈ D.width a.val := by
    obtain ⟨hi,hj⟩ := e.elim (B.sameNat _ _ _) (B.downNat _ _ _)
    let x : N V := ⟨i,hi⟩
    let y : N V := ⟨j,hj⟩
    obtain ⟨hx,hy⟩ := bounds a ha x y (e.imp (B.same a x y).mp (B.down a x y).mp)
    rw [B.width]
    exact ⟨(B.lt x _).mpr hx,(B.lt y _).mpr hy⟩
  apply Table.BirthInk.append
  refine ⟨B.copy_id copy,?_,?_,?_,?_,?_,?_,B.writePins pin,
    fun i j e => bounded i j (.inl e),fun i j e => bounded i j (.inr e),?_⟩
  · rw [B.width,B.width,width,B.succ_eq]
  · rw [B.width,B.tick,tick]
  · rw [B.width,B.off,off,B.zero]
  · rw [B.width,B.bridge]; exact last
  · simpa only [B.width,allBelow,B.lt,B.off,B.bound,B.dark,B.bridge,← B.zero,
      ← B.succ_eq,Subtype.val_inj] using old
  · have hb : b.val ∈ D.pages := by
      rcases ink with ⟨_,h⟩ | ⟨_,_,_,h⟩ <;> exact (B.node b).mpr h.1
    have eq : D.ctrl b.val = D.ctrl a.val := by rw [B.ctrl,B.ctrl,ctrl]
    apply Nat.le_antisymm <;> apply Nat.le_of_not_lt
    · rw [← B.small _ page _ hb,eq]; exact mem_irrefl _
    · rw [← B.small _ hb _ page,eq]; exact mem_irrefl _
  · rw [B.width,B.dark]
    have glue := fun i j => (B.same a i j).mpr
    rcases ink with ⟨dark,h⟩ | ⟨white,x,hx,h⟩
    · refine .inl ⟨dark,B.ink h glue ?_⟩
      intro i j e
      simpa only [B.down,B.lt,Subtype.val_inj] using e
    · refine .inr ⟨white,x.val,(B.lt _ _).mpr hx,B.ink h glue ?_⟩
      intro i j e
      simpa only [B.down,B.lt,B.dark,Subtype.val_inj] using e

theorem writes (bounds : A.Bounded) {a b : N V} (ha : A.node a) (h : A.Writes a b) :
    D.Writes a.val b.val := by
  obtain ⟨k,w,stop,cut,lt,pin,step⟩ := h
  obtain ⟨f,hf,atSeq⟩ := B.sequence w
  refine ⟨k.val,k.property,f,hf,?_,?_⟩
  · rw [atSeq,stop]
  rw [← B.zero,atSeq]
  have start := B.cut cut
  refine ⟨start,?_,B.writePins pin,?_⟩
  · rw [← B.small _ start.pages _ ((B.node a).mpr ha),B.ctrl,B.ctrl,B.lt]
    exact lt
  · rw [allBelow]
    intro i hi
    rw [← B.succ_eq,atSeq,atSeq]
    exact B.append bounds (step i ((B.lt _ _).mp hi))

end Dots.Binding
