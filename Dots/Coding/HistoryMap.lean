import Dots.Coding.ConeTransfer
import Dots.Arithmetic.Elementary
import Dots.Arithmetic.ArithmeticPullback
import Dots.Arithmetic.Omega
import Dots.SetTheory.InternalAcc

/-! In a ZF model satisfying `ElemArithmetic`, the first-order simulation laws
transfer to the internal naturals. A definable graph then pulls back accessibility. -/
namespace ZFOA.History.HistoryMap

open FFL FirstOrder SetTheory ArithmeticPullback

/-- Both endpoints of a history edge must be legal. The child is in slot zero. -/
structure Maps (A B : Semisentence ℒₒᵣ 1) (step R : Semisentence ℒₒᵣ 2)
    {M : Type*} [ORingStructure M] (f : M → M) : Prop where
  point : ∀ x, A.Eval ![x] Empty.elim → B.Eval ![f x] Empty.elim
  edge : ∀ y x, A.Eval ![y] Empty.elim → A.Eval ![x] Empty.elim →
    step.Eval ![y,x] Empty.elim → R.Eval ![f y,f x] Empty.elim

variable {A B : Semisentence ℒₒᵣ 1} {step R : Semisentence ℒₒᵣ 2}
  {F : Nat → Nat} (hF : Computable F)

/-- The same arithmetic formula is used throughout, with output before input. -/
noncomputable def graph : Semisentence ℒₒᵣ 2 :=
  ElemArithmetic.code (ElemArithmetic.definable₁ hF)

theorem graph_spec (y x : Nat) : (graph hF).Eval ![y,x] Empty.elim ↔ y = F x :=
  ElemArithmetic.code_spec (ElemArithmetic.definable₁ hF) ![y,x]

theorem graph_zero : (graph hF).Eval ![F 0,0] Empty.elim :=
  (graph_spec hF _ _).mpr rfl

section Arithmetic
variable {M : Type*} [ORingStructure M] (hM : ElemArithmetic M)

theorem graph_eval (y x : M) : (graph hF).Eval ![y,x] Empty.elim ↔ y = hM.lift₁ hF x :=
  hM.graph_iff (ElemArithmetic.definable₁ hF) ![x] y

/-- At the root, the lifted output is the interpretation of the closed numeral
for `F 0`. This does not identify arbitrary model elements with numerals. -/
theorem lift_zero : hM.lift₁ hF 0 = (↑(F 0) : ClosedSemiterm ℒₒᵣ 0).val ![] Empty.elim := by
  let σ : Sentence ℒₒᵣ := graph hF ⇜ ![(↑(F 0) : ClosedSemiterm ℒₒᵣ 0), ↑(0 : Nat)]
  have hn : Nat↓[ℒₒᵣ] ⊧ σ := by
    simpa [σ, models_iff, Semiformula.eval_substs] using graph_zero hF
  apply Eq.symm
  apply (graph_eval hF hM _ _).mp
  simpa [σ, models_iff, Semiformula.eval_substs] using hM σ hn

theorem transfer (h : Maps A B step R F) : Maps A B step R (hM.lift₁ hF) := by
  refine ⟨hM.map_pred hF A B h.point, ?_⟩
  let E : Semisentence ℒₒᵣ 2 := “y x. !A y ∧ !A x ∧ !step y x”
  have hn (y x : Nat) : E.Evalb ![y,x] → R.Evalb ![F y,F x] := by
    simpa [E, Semiformula.eval_substs] using h.edge y x
  intro y x hy hx e
  exact hM.map_rel hF E R hn y x (by simpa [E, Semiformula.eval_substs] using And.intro hy ⟨hx,e⟩)

end Arithmetic

section Internal
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [ORingStructure {x : V // x ∈ (ω : V)}]
variable (hc : graphs.Correct (ω : V) (fun x : {x : V // x ∈ (ω : V)} => x.val))
  (hM : ElemArithmetic {x : V // x ∈ (ω : V)})
local notation "D" => {x : V // x ∈ (ω : V)}

/-- For simulation we write the source first, switching the arithmetic slots. -/
def rel (I : V) (x b : V) : Prop := two I (graph hF) b x

instance rel_definable (I : V) : ℒₛₑₜ-relation (rel hF I) := by
  unfold rel
  definability

include hc in
theorem rel_eval (x b : D) : rel hF ω x.val b.val ↔ b = hM.lift₁ hF x :=
  (two_eval hc (graph hF) b x).trans (graph_eval hF hM b x)

include hc in
theorem rel_zero : rel hF (ω : V) 0 (hM.lift₁ hF 0).val :=
  hc.val_zero ▸ (rel_eval hF hc hM 0 _).mpr rfl

include hc hM in
theorem simulation (h : Maps A B step R F) :
    ∀ x ∈ domain (ω : V) A, ∀ b ∈ domain (ω : V) B, rel hF ω x b →
      ∀ y ∈ domain (ω : V) A, two ω step y x →
        ∃ c ∈ domain (ω : V) B, two ω R c b ∧ rel hF ω y c := by
  intro x hx b hb g y hy e
  let X : D := ⟨x, (mem_domain.mp hx).1⟩
  let Y : D := ⟨y, (mem_domain.mp hy).1⟩
  let Z : D := ⟨b, (mem_domain.mp hb).1⟩
  have ax := (one_eval hc A X).mp (mem_domain.mp hx).2
  have ay := (one_eval hc A Y).mp (mem_domain.mp hy).2
  have f := transfer (M := D) hF hM h
  let C := hM.lift₁ hF Y
  refine ⟨C.val, mem_domain.mpr ⟨C.property, (one_eval hc B C).mpr (f.point Y ay)⟩,
    (two_eval hc R C Z).mpr ?_, (rel_eval hF hc hM Y C).mpr rfl⟩
  rw [(rel_eval hF hc hM X Z).mp g]
  exact f.edge Y X ay ax ((two_eval hc step Y X).mp e)

include hc in
/-- The only accessibility premise is at the image of the root, computed
with the very graph whose standard interpretation takes `0` to `F 0`. -/
theorem pullback (h : Maps A B step R F) (root : A.Eval ![(0 : Nat)] Empty.elim)
    (safe : (hM.lift₁ hF 0).val ∈ InternalAcc.acc (domain (ω : V) B) (two_definable ω R)) :
    (0 : V) ∈ InternalAcc.acc (domain (ω : V) A) (two_definable ω step) := by
  have h0 : A.Eval ![(0 : D)] Empty.elim := by
    let σ : Sentence ℒₒᵣ := “!A 0”
    have hn : Nat↓[ℒₒᵣ] ⊧ σ := by
      simpa [σ, models_iff, Semiformula.eval_substs] using root
    simpa [σ, models_iff, Semiformula.eval_substs] using hM σ hn
  refine InternalAcc.pullback (rel_definable hF ω) (simulation hF hc hM h) safe
    (rel_zero hF hc hM) ?_
  exact hc.val_zero ▸ mem_domain.mpr ⟨(0 : D).property, (one_eval hc A 0).mpr h0⟩

end Internal
end ZFOA.History.HistoryMap
