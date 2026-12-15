import Dots.Ordinal.GuardedMinimum

namespace ZFOA
open FFL FirstOrder SetTheory

/-- Test internal subsets only when the arithmetic on `I` satisfies every
sentence true in the standard natural numbers. `I` need not be standard. -/
def TrueArithmeticMinimum (L : Literal) : Prop :=
  ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
    ∀ I : V, numberDomain.Eval ![I] Empty.elim →
      ∀ [ORingStructure {x : V // x ∈ I}],
        graphs.Correct I (fun x : {x : V // x ∈ I} => x.val) →
        (∀ σ : Sentence ℒₒᵣ, Nat↓[ℒₒᵣ] ⊧ σ → {x : V // x ∈ I}↓[ℒₒᵣ] ⊧ σ) →
        ∀ S : V, (∀ x ∈ S, x ∈ I) → (∃ z, z ∈ S) →
          (∀ x : {x : V // x ∈ I}, x.val ∈ S → L.δ.Eval ![x] Empty.elim) →
          ∃ x : {x : V // x ∈ I}, x.val ∈ S ∧
            ∀ y : {y : V // y ∈ I}, y.val ∈ S → ¬ L.φ.Eval ![y,x] Empty.elim

namespace TrueArithmeticMinimum

private def condition (σ : Sentence ℒₒᵣ) : SetTheorySentence :=
  ∀¹ (numberDomain 🡒 graphs.formula σ)

private def theory : SetTheory :=
  𝗭𝗙 ∪ condition '' {σ | Nat↓[ℒₒᵣ] ⊧ σ}

variable {V : Type} [SetStructure V] [Nonempty V]

private theorem models_condition (σ : Sentence ℒₒᵣ) :
    V↓[ℒₛₑₜ] ⊧ condition σ ↔ ∀ I : V, numberDomain.Eval ![I] Empty.elim →
      (graphs.formula σ).Eval ![I] Empty.elim := by
  simp [models_iff, condition]

omit [Nonempty V] in
private theorem eval_sentence {I : V} [ORingStructure {x : V // x ∈ I}]
    (hc : graphs.Correct I (fun x : {x : V // x ∈ I} => x.val)) (σ : Sentence ℒₒᵣ) :
    (graphs.formula σ).Eval ![I] Empty.elim ↔ {x : V // x ∈ I}↓[ℒₒᵣ] ⊧ σ := by
  simpa [models_iff, Matrix.empty_eq] using hc.eval_formula σ ![]

/-- Extensionality makes the least inductive set unique, even in nonstandard models. -/
private theorem unique [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {I J : V}
    (hI : numberDomain.Eval ![I] Empty.elim) (hJ : numberDomain.Eval ![J] Empty.elim) :
    I = J := by
  have ext : ∀ x y : V, x = y ↔ ∀ z, z ∈ x ↔ z ∈ y := by
    simpa [models_iff, IsBasicSetTheoryAxiom.extensionality] using
      Theory.models V 𝗭𝗙 (.inl (.inl IsBasicSetTheoryAxiom.extensionality))
  simp [numberDomain, Semiformula.eval_substs, isSubsetOf] at hI hJ
  exact (ext I J).mpr fun z => ⟨hI.2 J hJ.1 z, hJ.2 I hI.1 z⟩

variable {L : Literal}

/-- In the expanded theory, one member of the tested set supplies the graph guard.
The extra axioms then give true arithmetic for the resulting structure. -/
private theorem provable (h : TrueArithmeticMinimum L) :
    theory ⊢ (L.guard GoodArithmetic.guard).WO := by
  have : 𝗘𝗤 _ ⪯ theory := Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 _ ⪯ 𝗭𝗙)
    (Entailment.WeakerThan.ofSubset Set.subset_union_left)
  apply SetTheory.complete.{0}
  intro V _ _ hV
  have : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := models_theory_iff.mpr fun τ hτ =>
    models_theory_iff.mp hV τ (.inl hτ)
  apply (OrderFormula.models_minimum _ V).mpr
  intro I hI S hs ne
  have sub (x : V) (hx : x ∈ S) := (hs x hx).1
  obtain ⟨z, hz⟩ := ne
  obtain ⟨A, hc⟩ := GoodArithmetic.correct (x := z) (I := I) (hs z hz).2.2
  have ha (σ : Sentence ℒₒᵣ) (hσ : Nat↓[ℒₒᵣ] ⊧ σ) : {x : V // x ∈ I}↓[ℒₒᵣ] ⊧ σ :=
    (eval_sentence hc σ).mp <| (models_condition σ).mp
      (Theory.models V theory (.inr ⟨σ, hσ, rfl⟩)) I hI
  obtain ⟨x, hx, least⟩ := h V I hI hc ha S sub ⟨z, hz⟩
    (fun y hy => (hc.eval_domain L y).mp (hs y.val hy).2.1)
  refine ⟨x.val, hx, ?_⟩
  intro y hy hlt
  exact least ⟨y, sub y hy⟩ hy ((hc.eval_lt L ⟨y, sub y hy⟩ x).mp hlt)

/-- Compactness extracts a single finite list, uniform in the model and the subset.
Only extra axioms used by the proof need to be pulled back to arithmetic. -/
theorem finite (h : TrueArithmeticMinimum L) :
    ∃ Γ : List (Sentence ℒₒᵣ), (∀ σ ∈ Γ, Nat↓[ℒₒᵣ] ⊧ σ) ∧ GuardedMinimum L Γ := by
  obtain ⟨T, hT, hfin, hp⟩ := Entailment.Compact.finite_provable h.provable
  have hsub : T \ 𝗭𝗙 ⊆ condition '' {σ | Nat↓[ℒₒᵣ] ⊧ σ} :=
    fun _ hτ => (hT hτ.1).resolve_left hτ.2
  have hf : (T \ 𝗭𝗙).Finite := Set.Finite.subset hfin Set.sdiff_subset
  obtain ⟨s, hs, fs, he⟩ := hf.exists_subset_finite_image_eq hsub
  refine ⟨fs.toFinset.toList, fun σ hσ => hs (by simpa using hσ), ?_⟩
  intro V _ _ _ I hI _ hc ha S sub ne dom
  have hVT : V↓[ℒₛₑₜ] ⊧* T := by
    apply models_theory_iff.mpr
    intro τ hτ
    by_cases hz : τ ∈ 𝗭𝗙
    · exact Theory.models V 𝗭𝗙 hz
    have ht : τ ∈ condition '' s := he.symm ▸ (show τ ∈ T \ 𝗭𝗙 from ⟨hτ, hz⟩)
    obtain ⟨σ, hσ, rfl⟩ := ht
    apply (models_condition σ).mpr
    intro J hJ
    rw [unique hJ hI]
    exact (eval_sentence hc σ).mpr (ha σ (by simpa using hσ))
  have good (x : {x : V // x ∈ I}) : GoodArithmetic.guard.Eval ![x] Empty.elim := by
    simp [GoodArithmetic.guard]
  have hm := (OrderFormula.models_minimum _ V).mp (Theory.Proof.sound hp hVT)
  obtain ⟨x, hx, least⟩ := hm I hI S (fun y hy => ⟨sub y hy,
    (hc.eval_domain (L.guard GoodArithmetic.guard) ⟨y, sub y hy⟩).mpr
      ⟨dom _ hy, good _⟩⟩) ne
  exact ⟨⟨x, sub x hx⟩, hx, fun y hy hlt =>
    least y.val hy ((hc.eval_lt L y ⟨x, sub x hx⟩).mpr hlt)⟩

end TrueArithmeticMinimum

end ZFOA
