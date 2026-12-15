import Foundation.FirstOrder.SetTheory.Ordinal
import Foundation.FirstOrder.SetTheory.ZF.ZF

/-! `r y x` means that `y` is a child of `x`. Both endpoints
are restricted to the state set, and all subsets tested are internal sets. -/

namespace ZFOA.InternalAcc

open FFL FirstOrder SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {r : V → V → Prop}

/-- Intersection of the inductively closed members of the internal power set. -/
noncomputable def acc (A : V) (hr : ℒₛₑₜ-relation r) : V :=
  ⋂ˢ {X ∈ ℘ A ; ∀ x ∈ A, (∀ y ∈ A, r y x → y ∈ X) → x ∈ X}

variable {A x : V} {hr : ℒₛₑₜ-relation r}

theorem mem_iff_closed : x ∈ acc A hr ↔
    ∀ X : V, X ⊆ A → (∀ z ∈ A, (∀ y ∈ A, r y z → y ∈ X) → z ∈ X) → x ∈ X := by
  rw [acc, mem_sInter_iff]
  refine ⟨fun h X sub step => h.2 X (mem_sep_iff.mpr ⟨mem_power_iff.mpr sub, step⟩), ?_⟩
  intro h
  refine ⟨isNonempty_def.mpr ⟨A, mem_sep_iff.mpr ⟨self_mem_power A, fun _ hz _ => hz⟩⟩, ?_⟩
  intro X hX
  obtain ⟨sub, step⟩ := mem_sep_iff.mp hX
  exact h X (mem_power_iff.mp sub) step

theorem subset : acc A hr ⊆ A :=
  fun _ hx => mem_iff_closed.mp hx A (fun _ h => h) (fun _ h _ => h)

theorem intro_mem (hx : x ∈ A) (children : ∀ y ∈ A, r y x → y ∈ acc A hr) :
    x ∈ acc A hr := by
  refine mem_iff_closed.mpr fun X sub step => step x hx ?_
  exact fun y hy e => mem_iff_closed.mp (children y hy e) X sub step

/-- The step need only hold at accessible states. Separation is applied to the
conjunction of accessibility and the definable motive, not an external class. -/
theorem induction (P : V → Prop) (hP : ℒₛₑₜ-predicate P)
    (step : ∀ x ∈ acc A hr, (∀ y ∈ A, r y x → P y) → P x) : ∀ x ∈ acc A hr, P x := by
  obtain ⟨X, hX⟩ := separation_exists A (fun z => z ∈ acc A hr ∧ P z) (by definability)
  intro x hx
  refine ((hX x).mp (mem_iff_closed.mp hx X (fun z hz => ((hX z).mp hz).1) ?_)).2.2
  intro z hz ih
  have children := fun y hy e => ((hX y).mp (ih y hy e)).2
  have ha := intro_mem hz (fun y hy e => (children y hy e).1)
  exact (hX z).mpr ⟨hz, ha, step z ha (fun y hy e => (children y hy e).2)⟩

variable {B b : V} {step next R : V → V → Prop}
variable {hstep : ℒₛₑₜ-relation step} {hnext : ℒₛₑₜ-relation next}

/-- Pull back internal accessibility one edge at a time. The motive covers
all representatives, so no choice of a matching function is required. -/
theorem pullback (hR : ℒₛₑₜ-relation R)
    (sim : ∀ x ∈ A, ∀ b ∈ B, R x b → ∀ y ∈ A, step y x → ∃ c ∈ B, next c b ∧ R y c)
    (hb : b ∈ acc B hnext) (hxb : R x b) (hx : x ∈ A) : x ∈ acc A hstep := by
  refine induction (fun d => ∀ z ∈ A, R z d → z ∈ acc A hstep)
    (by definability) ?_ b hb x hx hxb
  intro d hd ih z hz hzd
  refine intro_mem hz fun y hy e => ?_
  obtain ⟨c, hc, hcd, hyc⟩ := sim z hz d (subset d hd) hzd y hy e
  exact ih c hc hcd y hy hyc

end ZFOA.InternalAcc
