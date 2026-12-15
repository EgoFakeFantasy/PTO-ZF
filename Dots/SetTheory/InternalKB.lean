import Dots.SetTheory.InternalAcc
import Dots.SetTheory.KBClosure

/-! Internal Kleene–Brouwer minimality in an arbitrary model of ZF. Histories,
sets of histories and the alphabet all belong to the model. -/

namespace ZFOA.InternalKB

open FFL FirstOrder SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `ext x p` means that `x` properly extends `p`. -/
def Cone (ext : V → V → Prop) (p x : V) : Prop := x = p ∨ ext x p

/-- `key p x i` places `x` in the branch starting with action `i` after `p`.
Only occupied branches need a child, and containment in its cone suffices.
`step` may be immediate extension or all proper extensions. For the comparison
we only need that the root cannot precede a point in its cone and a later
branch cannot precede an earlier one. -/
structure Decomposition (A root : V) (step ext kb : V → V → Prop)
    (key : V → V → V → Prop) : Prop where
  rooted : ∀ x ∈ A, Cone ext root x
  key_def : ∀ p ∈ A, ℒₛₑₜ-relation (key p)
  cover : ∀ p ∈ A, ∀ x ∈ A, ext x p → ∃ i ∈ (ω : V), key p x i
  fiber : ∀ p ∈ A, ∀ i ∈ (ω : V), (∃ x ∈ A, key p x i) →
    ∃ c ∈ A, step c p ∧ ∀ x ∈ A, key p x i → Cone ext c x
  last : ∀ p ∈ A, ∀ x ∈ A, Cone ext p x → ¬ kb p x
  siblings : ∀ p ∈ A, ∀ x ∈ A, ∀ y ∈ A, ∀ i ∈ (ω : V), ∀ j ∈ (ω : V),
    key p x i → key p y j → i ∈ j → ¬ kb y x

variable {A root : V} {step ext kb : V → V → Prop} {key : V → V → V → Prop}

/-- The induction motive quantifies over model sets, so it is definable from
`A`, `ext` and `kb`. The keys are needed only locally at the induction step. -/
theorem cone_minimum (D : Decomposition A root step ext kb key)
    (hext : ℒₛₑₜ-relation ext) (hkb : ℒₛₑₜ-relation kb) (hstep : ℒₛₑₜ-relation step) :
    ∀ p ∈ InternalAcc.acc A hstep, ∀ S : V, (∀ x ∈ S, x ∈ A ∧ Cone ext p x) →
      (∃ x, x ∈ S) → ∃ x ∈ S, ∀ y ∈ S, ¬ kb y x := by
  refine InternalAcc.induction (fun p => ∀ S : V, (∀ x ∈ S, x ∈ A ∧ Cone ext p x) →
    (∃ x, x ∈ S) → ∃ x ∈ S, ∀ y ∈ S, ¬ kb y x) (by unfold Cone; definability) ?_
  intro p hp ih S sub ne
  have hpA := InternalAcc.subset p hp
  refine KBClosure.minimum_of_fibers (I := (ω : V)) (key p) kb (D.key_def p hpA) ne ?_ ?_
  · intro x hx y hy hlt
    obtain ⟨hxA, hxp⟩ := sub x hx
    obtain ⟨hyA, eq | hyp⟩ := sub y hy
    · subst y
      exact (D.last p hpA x hxA hxp hlt).elim
    obtain ⟨j, hj, hyj⟩ := D.cover p hpA y hyA hyp
    refine ⟨j, hj, hyj, fun i hi hxi => ?_⟩
    rcases IsOrdinal.ω.trichotomy j hj i hi with h | h | h
    · exact Or.inr h
    · exact Or.inl h
    · exact (D.siblings p hpA x hxA y hyA i hi j hj hxi hyj h hlt).elim
  · intro i hi T hT hne
    obtain ⟨z, hz⟩ := hne
    obtain ⟨hzS, hzi⟩ := (hT z).mp hz
    obtain ⟨c, hc, hcp, branch⟩ := D.fiber p hpA i hi ⟨z, (sub z hzS).1, hzi⟩
    refine ih c hc hcp T ?_ ⟨z, hz⟩
    intro x hx
    obtain ⟨hxS, hxi⟩ := (hT x).mp hx
    have hxA := (sub x hxS).1
    exact ⟨hxA, branch x hxA hxi⟩

theorem minimum_of_acc (D : Decomposition A root step ext kb key)
    (hext : ℒₛₑₜ-relation ext) (hkb : ℒₛₑₜ-relation kb) {hstep : ℒₛₑₜ-relation step}
    (acc : root ∈ InternalAcc.acc A hstep) :
    ∀ S : V, S ⊆ A → (∃ x, x ∈ S) → ∃ x ∈ S, ∀ y ∈ S, ¬ kb y x := by
  intro S sub
  exact cone_minimum D hext hkb hstep root acc S fun x hx =>
    ⟨sub x hx, D.rooted x (sub x hx)⟩

end ZFOA.InternalKB
