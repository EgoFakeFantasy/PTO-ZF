import Dots.Ordinal.Standard
import Foundation.FirstOrder.SetTheory.ZF.ZF

namespace ZFOA.ArithmeticPullback

open FFL FirstOrder SetTheory

variable {V : Type*} [SetStructure V]

/-- The translated predicates are defined on all of `V`; only their evaluation
on members of `I` uses correctness of the arithmetic graphs. -/
def one (I : V) (δ : Semisentence ℒₒᵣ 1) (x : V) : Prop :=
  (graphs.formula δ).Eval ![x,I] Empty.elim

def two (I : V) (φ : Semisentence ℒₒᵣ 2) (x y : V) : Prop :=
  (graphs.formula φ).Eval ![x,y,I] Empty.elim

def three (I : V) (ψ : Semisentence ℒₒᵣ 3) (x y z : V) : Prop :=
  (graphs.formula ψ).Eval ![x,y,z,I] Empty.elim

instance one_definable (I : V) (δ : Semisentence ℒₒᵣ 1) : ℒₛₑₜ-predicate (one I δ) :=
  ⟨Rew.embSubsts ![#0, &I] ▹ graphs.formula δ, fun _ => by simp [one]⟩

instance two_definable (I : V) (φ : Semisentence ℒₒᵣ 2) : ℒₛₑₜ-relation (two I φ) :=
  ⟨Rew.embSubsts ![#0, #1, &I] ▹ graphs.formula φ, fun _ => by simp [two]⟩

instance three_definable (I : V) (ψ : Semisentence ℒₒᵣ 3) : ℒₛₑₜ-relation₃ (three I ψ) :=
  ⟨Rew.embSubsts ![#0, #1, #2, &I] ▹ graphs.formula ψ, fun _ => by simp [three]⟩

instance three_param_definable (I : V) (ψ : Semisentence ℒₒᵣ 3) (p : V) :
    ℒₛₑₜ-relation (three I ψ p) := by definability

section Evaluation

variable {I : V} [ORingStructure {x : V // x ∈ I}]
variable (hc : graphs.Correct I (fun x : {x : V // x ∈ I} => x.val))
include hc

theorem one_eval (δ : Semisentence ℒₒᵣ 1) (x : {x : V // x ∈ I}) :
    one I δ x.val ↔ δ.Eval ![x] Empty.elim := by
  have h := hc.eval_formula δ ![x]
  rw [Matrix.fun_eq_vec_two (_ <: I)] at h
  exact h

theorem two_eval (φ : Semisentence ℒₒᵣ 2) (x y : {x : V // x ∈ I}) :
    two I φ x.val y.val ↔ φ.Eval ![x,y] Empty.elim := by
  have h := hc.eval_formula φ ![x,y]
  rw [Matrix.fun_eq_vec_three (_ <: I)] at h
  exact h

theorem three_eval (ψ : Semisentence ℒₒᵣ 3) (x y z : {x : V // x ∈ I}) :
    three I ψ x.val y.val z.val ↔ ψ.Eval ![x,y,z] Empty.elim := by
  have h := hc.eval_formula ψ ![x,y,z]
  rw [Matrix.fun_eq_vec_four (_ <: I)] at h
  exact h

end Evaluation

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def domain (I : V) (δ : Semisentence ℒₒᵣ 1) : V :=
  {x ∈ I ; one I δ x}

@[simp] theorem mem_domain {I x : V} {δ : Semisentence ℒₒᵣ 1} :
    x ∈ domain I δ ↔ x ∈ I ∧ one I δ x := mem_sep_iff

end ZFOA.ArithmeticPullback
