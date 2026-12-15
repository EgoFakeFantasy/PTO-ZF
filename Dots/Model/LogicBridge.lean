import Foundation.FirstOrder.SetTheory.ZF.Basic

/-! Source syntax for forcing. Unlike Foundation’s NNF, it represents implications
as nodes rather than abbreviations. -/

namespace ZFOA.LogicBridge

open FFL FirstOrder SetTheory

/-- `ξ` names the free parameters; `Fin n` indexes the bound variables in terms.
For `ℒₛₑₜ` there are only variable terms and the two binary relations. -/
inductive Core (L : Language) (ξ : Type*) : Nat → Type _ where
  | atom {n k : Nat} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : Core L ξ n
  | bot {n : Nat} : Core L ξ n
  | imp {n : Nat} (A B : Core L ξ n) : Core L ξ n
  | all {n : Nat} (A : Core L ξ (n + 1)) : Core L ξ n

variable {L : Language} {ξ : Type*} {n : Nat}

namespace Core

def neg (A : Core L ξ n) := imp A bot
def conj (A B : Core L ξ n) := neg (imp A B.neg)
def disj (A B : Core L ξ n) := imp A.neg B.neg.neg
def ex (A : Core L ξ (n + 1)) := neg (all A.neg)

def readback {n : Nat} : Core L ξ n → Semiformula L ξ n
  | .atom r v => .rel r v
  | .bot => ⊥
  | .imp A B => A.readback 🡒 B.readback
  | .all A => ∀¹ A.readback

/-- Number of grades reserved by a formula, after expanding abbreviations. -/
def rank {n : Nat} : Core L ξ n → Nat
  | .atom .. | .bot => 0
  | .imp A B => 1 + max A.rank (B.rank + 1)
  | .all A => A.rank + 2

end Core

/-- Encode the actual NNF tree, without guessing which subtrees used to be implications. -/
def encode {n : Nat} : Semiformula L ξ n → Core L ξ n
  | ⊤ => .imp .bot .bot
  | ⊥ => .bot
  | .rel r v => .atom r v
  | .nrel r v => .neg (.atom r v)
  | p ⋏ q => .conj (encode p) (encode q)
  | p ⋎ q => .disj (encode p) (encode q)
  | ∀¹ p => .all (encode p)
  | ∃¹ p => .ex (encode p)

@[simp] theorem eval_encode {M : Type*} [Tarski.Structure L M] (p : Semiformula L ξ n)
    (b : Fin n → M) (f : ξ → M) : (encode p).readback.Eval b f ↔ p.Eval b f := by
  induction p using Semiformula.rec' <;>
    simp [encode, Core.readback, Core.conj, Core.disj, Core.ex, Core.neg, *, or_iff_not_imp_left]

end ZFOA.LogicBridge
