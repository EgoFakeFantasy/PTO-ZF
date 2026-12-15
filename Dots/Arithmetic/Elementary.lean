import Dots.Arithmetic.Represent

/-! Transfer from standard arithmetic to the arithmetic structures tested by
`TrueArithmeticMinimum`. Only first-order assertions transfer, not arbitrary
external subsets or well-foundedness. Graphs have their output in slot zero. -/

namespace ZFOA

open FFL FirstOrder

/-- The arithmetic hypothesis of `TrueArithmeticMinimum`, with no standardness
assumption on the target. -/
def ElemArithmetic (M : Type*) [ORingStructure M] : Prop :=
  ∀ σ : Sentence ℒₒᵣ, Nat↓[ℒₒᵣ] ⊧ σ → M↓[ℒₒᵣ] ⊧ σ

namespace ElemArithmetic

variable {M : Type*} [ORingStructure M] {n : Nat}

/-- Transfer the universal closure, including the case of no argument slots. -/
theorem transfer (hM : ElemArithmetic M) (φ : Semisentence ℒₒᵣ n)
    (h : ∀ v : Fin n → Nat, φ.Eval v Empty.elim) : ∀ v : Fin n → M, φ.Eval v Empty.elim := by
  simpa only [models_iff, Semiformula.eval_allClosure] using
    hM (∀¹* φ) (by simpa only [models_iff, Semiformula.eval_allClosure] using h)

theorem existsUnique (hM : ElemArithmetic M) (φ : Semisentence ℒₒᵣ (n + 1))
    (h : ∀ v : Fin n → Nat, ∃! y, φ.Evalb (y :> v)) (v : Fin n → M) :
    ∃! y, φ.Evalb (y :> v) := by
  simpa using hM.transfer (∃¹! φ) (by simpa using h) v

variable {P : (Fin n → Nat) → Prop}

/-- Foundation's `Definable` allows parameters. In the source model every
parameter can be replaced by its numeral before taking the universal closure. -/
noncomputable def code (hP : (ℒₒᵣ).Definable P) : Semisentence ℒₒᵣ n :=
  Rew.rewrite (fun i : Nat => (i : Semiterm ℒₒᵣ Empty n)) ▹ hP.definable.choose

theorem code_spec (hP : (ℒₒᵣ).Definable P) : IsDefinedBy P (code hP) := by
  intro v
  simpa [code, Semiformula.eval_rewrite] using! hP.definable.choose_spec v

noncomputable def liftPred (M : Type*) [ORingStructure M] (hP : (ℒₒᵣ).Definable P)
    (v : Fin n → M) : Prop := (code hP).Evalb v

variable {G : (Fin (n + 1) → Nat) → Prop}

theorem lift_existsUnique (hM : ElemArithmetic M) (hG : (ℒₒᵣ).Definable G)
    (h : ∀ v, ∃! y, G (y :> v)) (v : Fin n → M) : ∃! y, liftPred M hG (y :> v) :=
  hM.existsUnique (code hG) (by simpa only [code_spec hG] using h) v

variable {f : (Fin n → Nat) → Nat}

theorem graph_existsUnique (hM : ElemArithmetic M) (hf : (ℒₒᵣ).DefinableFunction f)
    (v : Fin n → M) : ∃! y, liftPred M hf (y :> v) :=
  hM.lift_existsUnique hf (by simp) v

noncomputable def liftFun (hM : ElemArithmetic M) (hf : (ℒₒᵣ).DefinableFunction f)
    (v : Fin n → M) : M := (hM.graph_existsUnique hf v).choose

theorem graph_iff (hM : ElemArithmetic M) (hf : (ℒₒᵣ).DefinableFunction f)
    (v : Fin n → M) (y : M) : liftPred M hf (y :> v) ↔ y = hM.liftFun hf v := by
  have hx := (hM.graph_existsUnique hf v).choose_spec
  exact ⟨hx.2 y, fun e => e.symm ▸ hx.1⟩

theorem liftFun_defined (hM : ElemArithmetic M) (hf : (ℒₒᵣ).DefinableFunction f) :
    DefinedFunction (hM.liftFun hf) (code hf) := by
  constructor
  intro w
  obtain ⟨y, v, rfl⟩ : ∃ y v, w = y :> v := ⟨w 0, _, (Fin.cons_self_tail w).symm⟩
  exact hM.graph_iff hf v y

/-! Curried interfaces for computable functions, using Foundation's Σ₁
representability theorems only in the standard model. -/

section Computable

variable {u : Nat → Nat} {b : Nat → Nat → Nat}

theorem definable₁ (hu : Computable u) : ℒₒᵣ-function₁ u := by
  obtain ⟨φ, hφ⟩ := (Arithmetic.computable_iff_sigma1.mp hu).definable
  exact ⟨φ.val, hφ⟩

theorem definable₂ (hb : Computable₂ b) : ℒₒᵣ-function₂ b := by
  obtain ⟨φ, hφ⟩ := (Arithmetic.computable₂_iff_sigma1.mp hb).definable
  exact ⟨φ.val, hφ⟩

noncomputable abbrev lift₁ (hM : ElemArithmetic M) (hu : Computable u) (x : M) : M :=
  hM.liftFun (definable₁ hu) ![x]

noncomputable abbrev lift₂ (hM : ElemArithmetic M) (hb : Computable₂ b) (x y : M) : M :=
  hM.liftFun (definable₂ hb) ![x,y]

theorem map_pred (hM : ElemArithmetic M) (hu : Computable u) (φ ψ : Semisentence ℒₒᵣ 1)
    (h : ∀ x : Nat, φ.Evalb ![x] → ψ.Evalb ![u x]) (x : M) :
    φ.Evalb ![x] → ψ.Evalb ![hM.lift₁ hu x] := by
  let G := code (definable₁ hu)
  let σ : Semisentence ℒₒᵣ 1 := “x. ∀ a, !G a x → !φ x → !ψ a”
  have hn (w : Fin 1 → Nat) : σ.Evalb w := by
    simpa [σ, G, Semiformula.eval_substs, code_spec (definable₁ hu)] using h (w 0)
  simpa [σ, G, Semiformula.eval_substs, (hM.liftFun_defined (definable₁ hu)).iff,
    Matrix.constant_eq_singleton, lift₁] using hM.transfer σ hn ![x]

/-- A recursive map preserves a comparison on all model elements whenever
it does so in `Nat`. The displayed formulas can already include guards. -/
theorem map_rel (hM : ElemArithmetic M) (hu : Computable u) (φ ψ : Semisentence ℒₒᵣ 2)
    (h : ∀ x y : Nat, φ.Evalb ![x,y] → ψ.Evalb ![u x,u y]) (x y : M) :
    φ.Evalb ![x,y] → ψ.Evalb ![hM.lift₁ hu x,hM.lift₁ hu y] := by
  let G := code (definable₁ hu)
  let σ : Semisentence ℒₒᵣ 2 := “x y. ∀ a b, !G a x → !G b y → !φ x y → !ψ a b”
  have hn (w : Fin 2 → Nat) : σ.Evalb w := by
    simpa [σ, G, Semiformula.eval_substs, code_spec (definable₁ hu)] using h (w 0) (w 1)
  simpa [σ, G, Semiformula.eval_substs, (hM.liftFun_defined (definable₁ hu)).iff,
    Matrix.constant_eq_singleton, lift₁] using hM.transfer σ hn ![x,y]

end Computable

end ElemArithmetic

end ZFOA
