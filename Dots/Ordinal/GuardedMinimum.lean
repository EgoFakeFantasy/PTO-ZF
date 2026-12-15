import Dots.Arithmetic.GoodArithmetic
import Dots.Ordinal.Guard

namespace ZFOA
open FFL FirstOrder SetTheory

/-- Only internal subsets `S : V` are tested, even if `I` is nonstandard.
The same arithmetic structure interprets the guards, domain and comparison. -/
def GuardedMinimum (L : Literal) (Γ : List (Sentence ℒₒᵣ)) : Prop :=
  ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
    ∀ I : V, numberDomain.Eval ![I] Empty.elim →
      ∀ [ORingStructure {x : V // x ∈ I}],
        graphs.Correct I (fun x : {x : V // x ∈ I} => x.val) →
        (∀ σ ∈ Γ, {x : V // x ∈ I}↓[ℒₒᵣ] ⊧ σ) →
        ∀ S : V, (∀ x ∈ S, x ∈ I) → (∃ z, z ∈ S) →
          (∀ x : {x : V // x ∈ I}, x.val ∈ S → L.δ.Eval ![x] Empty.elim) →
          ∃ x : {x : V // x ∈ I}, x.val ∈ S ∧
            ∀ y : {y : V // y ∈ I}, y.val ∈ S → ¬ L.φ.Eval ![y,x] Empty.elim

namespace GuardedMinimum

/-- The extra sentences are closed: one member of `S` supplies all of them. -/
def guard (Γ : List (Sentence ℒₒᵣ)) : Semisentence ℒₒᵣ 1 :=
  GoodArithmetic.guard ⋏ (Rew.bShift ▹ ⋀Γ)

private theorem eval_sentences (Γ : List (Sentence ℒₒᵣ)) {M : Type} [ORingStructure M] (x : M) :
    (Rew.bShift ▹ ⋀Γ).Eval ![x] Empty.elim ↔ ∀ σ ∈ Γ, M↓[ℒₒᵣ] ⊧ σ := by
  rw [Semiformula.eval_bShift]
  change M↓[ℒₒᵣ] ⊧ ⋀Γ ↔ _
  simp

theorem standard {Γ : List (Sentence ℒₒᵣ)} (hΓ : ∀ σ ∈ Γ, Nat↓[ℒₒᵣ] ⊧ σ) (x : Nat) :
    (guard Γ).Eval ![x] Empty.elim :=
  ⟨GoodArithmetic.standard x, (eval_sentences Γ x).mpr hΓ⟩

end GuardedMinimum

/-- The guarded ZF proof uses no transfer of standard truth to arbitrary models.
Nonemptiness supplies the graph guard before any arithmetic evaluation on `I`. -/
theorem Literal.guardedMinimum (L : Literal) (Γ : List (Sentence ℒₒᵣ))
    (h : GuardedMinimum L Γ) : 𝗭𝗙 ⊢ (L.guard (GuardedMinimum.guard Γ)).WO := by
  apply (L.guard_provable_iff _).mpr
  intro V _ _ _ I hI S hs ne
  have sub (x : V) (hx : x ∈ S) := (hs x hx).1
  obtain ⟨z, hz⟩ := ne
  obtain ⟨A, hc⟩ := GoodArithmetic.correct (x := z) (I := I) (hs z hz).2.2.1
  let a : {x : V // x ∈ I} := ⟨z, sub z hz⟩
  have hg := (hc.eval_domain (L.guard (GuardedMinimum.guard Γ)) a).mp (hs z hz).2
  have hΓ := (GuardedMinimum.eval_sentences Γ a).mp hg.2.2
  obtain ⟨x, hx, least⟩ := h V I hI hc hΓ S sub ⟨z, hz⟩
    (fun y hy => (hc.eval_domain L y).mp (hs y.val hy).2.1)
  refine ⟨x.val, hx, ?_⟩
  intro y hy hlt
  exact least ⟨y, sub y hy⟩ hy ((hc.eval_lt L ⟨y, sub y hy⟩ x).mp hlt)

end ZFOA
