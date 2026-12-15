import Foundation.FirstOrder.SetTheory.ZF.Model

/-! A nonextensional universe. A cover may contain junk; it only has to
supply one copy of every subset which is already represented. -/
namespace Dots
open FFL FirstOrder SetTheory

def Separates (V : Type*) [SetStructure V] : Prop :=
  ∀ (a : V) (P : V → Prop), (ℒₛₑₜ-predicate P) → ∃ b : V, ∀ x, x ∈ b ↔ x ∈ a ∧ P x

def Collects (V : Type*) [SetStructure V] : Prop :=
  ∀ (a : V) (R : V → V → Prop), (ℒₛₑₜ-relation R) →
    (∀ x ∈ a, ∃ y, R x y) → ∃ b : V, ∀ x ∈ a, ∃ y ∈ b, R x y

structure Raw (V : Type) [SetStructure V] : Prop where
  empty : ∃ e : V, ∀ x, x ∉ e
  pair : ∀ a b : V, ∃ p : V, ∀ x, x ∈ p ↔ x = a ∨ x = b
  union : ∀ a : V, ∃ b : V, ∀ x, x ∈ b ↔ ∃ y ∈ a, x ∈ y
  regular : ∀ a : V, (∃ x, x ∈ a) → ∃ x ∈ a, ∀ y ∈ a, y ∉ x
  envelope : ∀ a : V, ∃ u : V, a ∈ u ∧ ∀ x ∈ u, ∀ y ∈ x, y ∈ u
  cover : ∀ a : V, ∃ p : V, ∀ x : V, (∀ y ∈ x, y ∈ a) → ∃ z ∈ p, ∀ y, y ∈ z ↔ y ∈ x
  sep : Separates V
  coll : Collects V

end Dots
