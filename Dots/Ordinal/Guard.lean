import Dots.Ordinal.PTO

/-! Restricting a literal by an arithmetic guard. Truth on the external naturals
preserves the order, but the translated guard remains a hypothesis in each ZF model. -/
namespace ZFOA
open FFL FirstOrder SetTheory

namespace Literal

variable (L : Literal) (g : Semisentence ℒₒᵣ 1)

/-- Conjoin `g` to the domain, leaving the comparison unchanged. -/
def guard : Literal := ⟨L.δ ⋏ g, L.φ⟩

theorem guard_domain (x : Nat) :
    (L.guard g).domain x ↔ L.domain x ∧ g.Eval ![x] Empty.elim := Iff.rfl

/-- Apply `.mpr` to reason directly with the two translated hypotheses on each
member of `S`. No correctness of the arithmetic graphs in `V` is assumed. -/
theorem guard_provable_iff : 𝗭𝗙 ⊢ (L.guard g).WO ↔
    ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
      ∀ I : V, numberDomain.Eval ![I] Empty.elim →
        ∀ S : V, (∀ x ∈ S, x ∈ I ∧ (translate L).domain.Eval ![x,I] Empty.elim ∧
          (graphs.formula g).Eval ![x,I] Empty.elim) → (∃ z, z ∈ S) →
          ∃ x ∈ S, ∀ y ∈ S, ¬ (translate L).lt.Eval ![y,x,I] Empty.elim :=
  (translate (L.guard g)).provable_iff

variable (hg : ∀ x : Nat, g.Eval ![x] Empty.elim)

/-- The external isomorphism is the identity on codes. -/
def guardIso : (L.guard g).rel ≃r L.rel where
  toFun x := ⟨x.val, ((L.guard_domain g _).mp x.property).1⟩
  invFun x := ⟨x.val, (L.guard_domain g _).mpr ⟨x.property, hg _⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Literal

variable {L : Literal} (g : Semisentence ℒₒᵣ 1) (hg : ∀ x : Nat, g.Eval ![x] Empty.elim)

include hg in
theorem Admissible.guard (ok : Admissible L) : Admissible (L.guard g) := by
  let _ := ok.linear
  refine ⟨ok.domain_recursive.of_eq ?_, ok.relation_recursive.of_eq ?_,
    (L.guardIso g hg).toRelEmbedding.isStrictTotalOrder⟩
  · intro x; simp only [Literal.guard_domain, hg, and_true]
  · intro p; simp only [Literal.guarded, Literal.guard_domain, hg, and_true]; rfl

end ZFOA
