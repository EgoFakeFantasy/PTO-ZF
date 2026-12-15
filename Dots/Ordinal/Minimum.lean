import Foundation.FirstOrder.SetTheory.ZF.Basic

namespace ZFOA

open FFL FirstOrder SetTheory

def inductiveSet : SetTheorySemisentence 1 :=
  “I. (∃ e ∈ I, !isEmpty e) ∧ ∀ x ∈ I, ∃ y ∈ I, !isSucc y x”

def numberDomain : SetTheorySemisentence 1 :=
  “I. !inductiveSet I ∧ ∀ J, !inductiveSet J → I ⊆ J”

/-- Set-language output of the arithmetic translation. The last argument of
both predicates is the same number domain. The predecessor comes first. -/
structure OrderFormula where
  domain : SetTheorySemisentence 2
  lt : SetTheorySemisentence 3

namespace OrderFormula

def minimum (P : OrderFormula) : SetTheorySentence :=
  “∀ I, !numberDomain I → ∀ S, (∀ x ∈ S, x ∈ I ∧ !P.domain x I) →
    (∃ z, z ∈ S) → ∃ x ∈ S, ∀ y ∈ S, ¬ !P.lt y x I”

def HasMinimum (P : OrderFormula) (V : Type*) [SetStructure V] : Prop :=
  ∀ I : V, numberDomain.Eval ![I] Empty.elim →
    ∀ S : V, (∀ x ∈ S, x ∈ I ∧ P.domain.Eval ![x,I] Empty.elim) → (∃ z, z ∈ S) →
      ∃ x ∈ S, ∀ y ∈ S, ¬ P.lt.Eval ![y,x,I] Empty.elim

theorem models_minimum (P : OrderFormula) (V : Type*) [SetStructure V] [Nonempty V] :
    V↓[ℒₛₑₜ] ⊧ P.minimum ↔ P.HasMinimum V := by
  simp [models_iff, minimum, HasMinimum, Semiformula.eval_substs]

/-- Uses all models, including nonstandard ones, not just the external naturals. -/
theorem provable_iff (P : OrderFormula) : 𝗭𝗙 ⊢ P.minimum ↔
    ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙], P.HasMinimum V := by
  constructor
  · intro h V _ _ hV
    exact (P.models_minimum V).mp (Theory.Proof.sound h hV)
  · intro h
    apply SetTheory.complete.{0}
    intro V _ _ _
    exact (P.models_minimum V).mpr (h V)

end OrderFormula
end ZFOA
