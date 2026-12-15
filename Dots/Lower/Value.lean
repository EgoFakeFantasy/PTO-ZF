import Dots.SetTheory.Circle

/-! Dot values and the two choices of domain at birth, internal to a model of ZF. -/
namespace Dots.Value

open FFL FirstOrder SetTheory TransitiveClosure ZFOA ZFOA.Cumulative

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def dom (x : V) : V := kpair.π₁ x
noncomputable def tokens (x : V) : V := kpair.π₂ x

def Ok (x : V) : Prop :=
  x = ⟨dom x, tokens x⟩ₖ ∧ IsTransitive (dom x) ∧ (ω : V) ∈ dom x

def Dark (x : V) : Prop :=
  ∃ κ : V, IsLimit κ ∧ (ω : V) ∈ κ ∧ dom x = stage κ

def Below (x y : V) : Prop := x ∈ dom y

noncomputable def whiteDom (X : V) : V := transClosure ({ω, X} : V)

instance dom.definable : ℒₛₑₜ-function₁[V] dom := kpair.π₁.definable
instance tokens.definable : ℒₛₑₜ-function₁[V] tokens := kpair.π₂.definable
instance Ok.definable : ℒₛₑₜ-predicate[V] Ok := by unfold Ok; definability_only
instance Below.definable : ℒₛₑₜ-relation[V] Below := by unfold Below; definability_only

instance Dark.definable : ℒₛₑₜ-predicate[V] Dark := by
  have limit : ℒₛₑₜ-predicate[V] IsLimit := by
    have h : ℒₛₑₜ-predicate (fun κ : V =>
        IsOrdinal κ ∧ IsNonempty κ ∧ ∀ α ∈ κ, succ α ∈ κ) := by definability_only
    exact Language.Definable.of_iff h fun _ =>
      ⟨fun l => ⟨l.ordinal, l.nonempty, l.succ_mem⟩, fun l => ⟨l.1, l.2.1, l.2.2⟩⟩
  unfold Dark
  definability_only

@[simp] theorem dom_pair (D H : V) : dom ⟨D, H⟩ₖ = D := kpair.π₁_kpair D H
@[simp] theorem tokens_pair (D H : V) : tokens ⟨D, H⟩ₖ = H := kpair.π₂_kpair D H

variable {x y z D : V}

theorem ok_pair (H : V) (hD : IsTransitive D) (hω : (ω : V) ∈ D) : Ok ⟨D, H⟩ₖ := by
  rw [Ok, dom_pair, tokens_pair]
  exact ⟨rfl, hD, hω⟩

theorem Ok.zero_mem (hx : Ok x) : (0 : V) ∈ dom x :=
  hx.2.1.mem_trans zero_mem_ω hx.2.2

/-- A transitive set containing the members of a value contains its first component. -/
theorem Ok.dom_mem_of_subset (hx : Ok x) (hD : IsTransitive D) (sub : x ⊆ D) : dom x ∈ D := by
  have hs : ({dom x} : V) ∈ ⟨dom x, tokens x⟩ₖ := by simp [kpair]
  rw [← hx.1] at hs
  exact hD.mem_trans (mem_singleton_iff.mpr rfl) (sub _ hs)

theorem Below.trans (hxy : Below x y) (hyz : Below y z) (hy : Ok y) (hz : Ok z) :
    Below x z := hz.2.1.mem_trans hxy (hy.dom_mem_of_subset hz.2.1 (hz.2.1.transitive y hyz))

theorem Below.mem_tc (hxy : Below x y) (hy : Ok y) : x ∈ transClosure y :=
  isTransitive_transClosure.mem_trans hxy
    (hy.dom_mem_of_subset isTransitive_transClosure self_subset_transClosure)

/-- The same white value works simultaneously below every dark upper bound of `X`.
Only the bound on the token set is needed, not its defining equation. -/
theorem white (X H : V) (hH : H ⊆ Circle.I (whiteDom X)) :
    Ok ⟨whiteDom X, H⟩ₖ ∧ Below X ⟨whiteDom X, H⟩ₖ ∧
      ∀ y : V, Dark y → Below X y → Below ⟨whiteDom X, H⟩ₖ y := by
  have sub : ({ω, X} : V) ⊆ whiteDom X := self_subset_transClosure
  refine ⟨ok_pair H isTransitive_transClosure (sub _ (by simp)), ?_, ?_⟩
  · rw [Below, dom_pair]
    exact sub _ (by simp)
  · rintro y ⟨κ, hκ, hω, eq⟩ hX
    rw [Below, eq] at hX ⊢
    have hd : whiteDom X ∈ stage κ := transClosure_mem_stage hκ.ordinal
      (pair_mem_stage hκ (omega_mem_stage hκ.ordinal hω) hX)
    exact kpair_mem_stage hκ hd (mem_stage_of_subset hκ.ordinal (Circle.I_mem_stage hκ hω hd) hH)

/-- Choose the black domain before the tokens, covering an arbitrary collected bound. -/
theorem black (A : V) : ∃ D : V, A ⊆ D ∧ ∀ H : V, Ok ⟨D, H⟩ₖ ∧ Dark ⟨D, H⟩ₖ := by
  obtain ⟨κ, hκ, hω, hA⟩ := exists_limit_stage A
  exact ⟨stage κ, subset_stage_of_mem hκ.ordinal hA, fun H =>
    ⟨ok_pair H (stage_transitive hκ.ordinal) (omega_mem_stage hκ.ordinal hω),
      κ, hκ, hω, dom_pair _ _⟩⟩

end Dots.Value
