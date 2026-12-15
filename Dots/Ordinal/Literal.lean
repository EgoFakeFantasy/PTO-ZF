import Foundation.FirstOrder.Arithmetic.Basic.Model
import Mathlib.Computability.RE

namespace ZFOA

open FFL FirstOrder

/-- Arithmetic syntax, closed except for the displayed argument slots. -/
structure Literal where
  δ : Semisentence ℒₒᵣ 1
  φ : Semisentence ℒₒᵣ 2

def Literal.domain (L : Literal) (n : Nat) := L.δ.Eval ![n] Empty.elim

abbrev Literal.Point (L : Literal) := Subtype L.domain

def Literal.rel (L : Literal) (x y : L.Point) := L.φ.Eval ![x.val,y.val] Empty.elim

/-- The comparison outside the domain is immaterial. -/
def Literal.guarded (L : Literal) (p : Nat × Nat) : Prop :=
  L.domain p.1 ∧ L.domain p.2 ∧ L.φ.Eval ![p.1,p.2] Empty.elim

/-- External conditions only. In particular, neither inhabitedness nor
well-foundedness nor a proof of linearity in ZF is part of this record. -/
structure Admissible (L : Literal) : Prop where
  domain_recursive : ComputablePred L.domain
  relation_recursive : ComputablePred L.guarded
  linear : IsStrictTotalOrder _ L.rel

end ZFOA
