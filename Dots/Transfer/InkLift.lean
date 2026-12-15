import Dots.Transfer.Binding

namespace Dots.Binding
open FFL FirstOrder SetTheory ZFOA

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [ORingStructure (N V)]
  {D : Table V} {A : Ops (N V)} {n : Nat} (B : Binding D A n)

include B

/-- The initial and successor clauses are guarded by the width. Only the final
clause needs a separate guarantee that both endpoints are natural numbers. -/
private theorem liftTrace {w : N V} {input output : N V → N V → Prop} {I O : V → V → Prop}
    (h : A.Trace w input output) (start : ∀ i j : N V, input i j → I i.val j.val)
    (bounds : ∀ i j, O i j → i ∈ (ω : V) ∧ j ∈ (ω : V))
    (finish : ∀ i j : N V, O i.val j.val ↔ output i j) :
    Table.Ink.Trace w.val I O := by
  obtain ⟨g, base, step, last⟩ := h
  obtain ⟨S, defS, link⟩ := B.stages g
  refine ⟨S, defS, ?_, ?_, ?_⟩
  · rw [allBelow w]
    intro i hi
    rw [allBelow w]
    intro j hj hij
    rw [← B.zero] at hij
    exact start i j (base i j ((B.lt i w).mp hi) ((B.lt j w).mp hj) ((link 0 i j).mp hij))
  · rw [allBelow w]
    intro k hk
    rw [allBelow w]
    intro i hi
    rw [allBelow w]
    intro j hj hij
    rw [← B.succ_eq k] at hij
    rcases step k i j ((B.lt k w).mp hk) ((B.lt i w).mp hi) ((B.lt j w).mp hj)
      ((link (k+1) i j).mp hij) with h₀ | ⟨h₁, h₂⟩
    · exact Or.inl ((link k i j).mpr h₀)
    · exact Or.inr ⟨(link k i k).mpr h₁, (link k k j).mpr h₂⟩
  · intro i j hij
    obtain ⟨hi, hj⟩ := bounds i j hij
    let x : N V := ⟨i, hi⟩
    let y : N V := ⟨j, hj⟩
    obtain ⟨hx, hy, hxy⟩ := last x y ((finish x y).mp hij)
    exact ⟨(B.lt x w).mpr hx, (B.lt y w).mpr hy, (link w x y).mpr hxy⟩

theorem ink {b : N V} {g e : N V → N V → Prop} {G E : V → V → Prop}
    (h : A.Ink b g e) (glue : ∀ i j : N V, g i j → G i.val j.val)
    (arrow : ∀ i j : N V, e i j → E i.val j.val) : D.Ink b.val G E := by
  obtain ⟨node, same, down⟩ := h
  refine ⟨(B.node b).mpr node, ?_, ?_, ?_⟩
  · rw [B.width b]
    exact (A.width b).property
  · rw [B.width b]
    refine B.liftTrace same ?_ (B.sameNat b.val) (B.same b)
    intro i j hij
    exact hij.imp (congrArg Subtype.val) (Or.imp (glue i j) (glue j i))
  · rw [B.width b]
    refine B.liftTrace down ?_ (B.downNat b.val) (B.down b)
    rintro i j ⟨x, y, hxy, hix, hyj⟩
    exact ⟨x.val, y.val, arrow x y hxy, (B.same b i x).mpr hix, (B.same b y j).mpr hyj⟩

end Dots.Binding
