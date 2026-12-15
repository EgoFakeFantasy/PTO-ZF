import Dots.Transfer.Binding
import Dots.Arithmetic.ArithmeticPullback

/-! Read arithmetic operations on the internal naturals as total set operations.
Only the definability proofs need correctness of the arithmetic graphs. -/
namespace Dots.Read
open FFL FirstOrder SetTheory ZFOA ArithmeticPullback

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

open Classical in
noncomputable def f1 (f : N V → N V) (x : V) : V :=
  if hx : x ∈ (ω : V) then (f ⟨x,hx⟩).val else 0

open Classical in
noncomputable def f2 (f : N V → N V → N V) (x y : V) : V :=
  if h : x ∈ (ω : V) ∧ y ∈ (ω : V) then (f ⟨x,h.1⟩ ⟨y,h.2⟩).val else 0

def p2 (P : N V → N V → Prop) (x y : V) : Prop :=
  ∃ (hx : x ∈ (ω : V)) (hy : y ∈ (ω : V)), P ⟨x,hx⟩ ⟨y,hy⟩

def p3 (P : N V → N V → N V → Prop) (x y z : V) : Prop :=
  ∃ (hx : x ∈ (ω : V)) (hy : y ∈ (ω : V)) (hz : z ∈ (ω : V)), P ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩

@[simp] theorem f1_val (f : N V → N V) (x : N V) : f1 f x.val = (f x).val :=
  dite_eq_left x.property

@[simp] theorem f2_val (f : N V → N V → N V) (x y : N V) : f2 f x.val y.val = (f x y).val :=
  dite_eq_left ⟨x.property,y.property⟩

theorem f1_off (f : N V → N V) {x : V} (h : x ∉ (ω : V)) : f1 f x = 0 := dite_eq_right h

theorem f2_off (f : N V → N V → N V) {x y : V} (h : ¬ (x ∈ (ω : V) ∧ y ∈ (ω : V))) :
    f2 f x y = 0 := dite_eq_right h

@[simp] theorem p2_val (P : N V → N V → Prop) (x y : N V) : p2 P x.val y.val ↔ P x y :=
  ⟨by rintro ⟨_,_,h⟩; exact h, fun h => ⟨x.property,y.property,h⟩⟩

@[simp] theorem p3_val (P : N V → N V → N V → Prop) (x y z : N V) :
    p3 P x.val y.val z.val ↔ P x y z :=
  ⟨by rintro ⟨_,_,_,h⟩; exact h, fun h => ⟨x.property,y.property,z.property,h⟩⟩

theorem p2_nat {P : N V → N V → Prop} {x y : V} (h : p2 P x y) :
    x ∈ (ω : V) ∧ y ∈ (ω : V) := by
  obtain ⟨hx,hy,_⟩ := h
  exact ⟨hx,hy⟩

theorem p3_nat {P : N V → N V → N V → Prop} {x y z : V} (h : p3 P x y z) :
    x ∈ (ω : V) ∧ y ∈ (ω : V) ∧ z ∈ (ω : V) := by
  obtain ⟨hx,hy,hz,_⟩ := h
  exact ⟨hx,hy,hz⟩

variable [ORingStructure (N V)] (hc : graphs.Correct (ω : V) (fun x : N V => x.val))
include hc

theorem p2_def (P : N V → N V → Prop) {Q : (Fin 2 → Nat) → Prop}
    (hP : Paired Q (fun v => P (v 0) (v 1))) : ℒₛₑₜ-relation (p2 P) := by
  obtain ⟨φ,_,hφ⟩ := hP
  have d : ℒₛₑₜ-relation (fun x y : V => x ∈ (ω : V) ∧ y ∈ (ω : V) ∧ two ω φ x y) := by
    definability
  have ev (x y : N V) : two ω φ x.val y.val ↔ P x y := (two_eval hc φ x y).trans (hφ ![x,y])
  refine Language.Definable.of_iff d (fun v => ?_)
  exact ⟨by rintro ⟨hx,hy,h⟩; exact ⟨hx,hy,(ev ⟨_,hx⟩ ⟨_,hy⟩).mpr h⟩,
    by rintro ⟨hx,hy,h⟩; exact ⟨hx,hy,(ev ⟨_,hx⟩ ⟨_,hy⟩).mp h⟩⟩

theorem p3_def (P : N V → N V → N V → Prop) {Q : (Fin 3 → Nat) → Prop}
    (hP : Paired Q (fun v => P (v 0) (v 1) (v 2))) : ℒₛₑₜ-relation₃ (p3 P) := by
  obtain ⟨φ,_,hφ⟩ := hP
  have d : ℒₛₑₜ-relation₃ (fun x y z : V =>
      x ∈ (ω : V) ∧ y ∈ (ω : V) ∧ z ∈ (ω : V) ∧ three ω φ x y z) := by definability
  have ev (x y z : N V) : three ω φ x.val y.val z.val ↔ P x y z :=
    (three_eval hc φ x y z).trans (hφ ![x,y,z])
  refine Language.Definable.of_iff d (fun v => ?_)
  exact ⟨by rintro ⟨hx,hy,hz,h⟩; exact ⟨hx,hy,hz,(ev ⟨_,hx⟩ ⟨_,hy⟩ ⟨_,hz⟩).mpr h⟩,
    by rintro ⟨hx,hy,hz,h⟩; exact ⟨hx,hy,hz,(ev ⟨_,hx⟩ ⟨_,hy⟩ ⟨_,hz⟩).mp h⟩⟩

-- The output slot comes first in both `PairedFun` and the set-theoretic graph.
theorem f1_def (f : N V → N V) {g : (Fin 1 → Nat) → Nat}
    (hf : PairedFun g (fun v => f (v 0))) : ℒₛₑₜ-function₁ (f1 f) := by
  have dg := p2_def hc (fun r x => r = f x) hf
  have d : ℒₛₑₜ-relation (fun r x : V => p2 (fun r x => r = f x) r x ∨
      (x ∉ (ω : V) ∧ r = 0)) := by definability
  have eq (r x : V) : r = f1 f x ↔ p2 (fun r x => r = f x) r x ∨ (x ∉ (ω : V) ∧ r = 0) := by
    by_cases hx : x ∈ (ω : V)
    · rw [show f1 f x = _ from f1_val f ⟨x,hx⟩]
      constructor
      · rintro rfl; exact .inl ⟨(f ⟨x,hx⟩).property,hx,rfl⟩
      · rintro (⟨_,_,h⟩ | ⟨h,_⟩)
        · exact congrArg Subtype.val h
        · exact (h hx).elim
    · rw [f1_off f hx]
      simp [p2,hx]
  exact Language.Definable.of_iff d (fun _ => eq _ _)

theorem f2_def (f : N V → N V → N V) {g : (Fin 2 → Nat) → Nat}
    (hf : PairedFun g (fun v => f (v 0) (v 1))) : ℒₛₑₜ-function₂ (f2 f) := by
  have dg := p3_def hc (fun r x y => r = f x y) hf
  have d : ℒₛₑₜ-relation₃ (fun r x y : V => p3 (fun r x y => r = f x y) r x y ∨
      (¬ (x ∈ (ω : V) ∧ y ∈ (ω : V)) ∧ r = 0)) := by definability
  have eq (r x y : V) : r = f2 f x y ↔ p3 (fun r x y => r = f x y) r x y ∨
      (¬ (x ∈ (ω : V) ∧ y ∈ (ω : V)) ∧ r = 0) := by
    by_cases h : x ∈ (ω : V) ∧ y ∈ (ω : V)
    · rw [show f2 f x y = _ from f2_val f ⟨x,h.1⟩ ⟨y,h.2⟩]
      constructor
      · rintro rfl; exact .inl ⟨(f ⟨x,h.1⟩ ⟨y,h.2⟩).property,h.1,h.2,rfl⟩
      · rintro (⟨_,_,_,e⟩ | ⟨hn,_⟩)
        · exact congrArg Subtype.val e
        · exact (hn h).elim
    · rw [f2_off f h]
      exact ⟨fun e => .inr ⟨h,e⟩, fun e => e.elim (fun hp => (h (p3_nat hp).2).elim) And.right⟩
  exact Language.Definable.of_iff d (fun _ => eq _ _ _)

end Dots.Read
