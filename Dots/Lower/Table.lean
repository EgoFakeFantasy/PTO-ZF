import Dots.Lower.Value
import Dots.SetTheory.Masked

/-! Internal finite tables in an arbitrary ZF model. A key identifies a page
with its frozen past. Offsets are zero on the surface, and `bound` stores
the minimum of the enclosing controls, not including the current control. -/
namespace Dots
open FFL FirstOrder SetTheory ZFOA Value

structure Table (V : Type) [SetStructure V] where
  pages : V
  good : V
  width : V → V
  ctrl : V → V
  q : V → Nat
  pin : V → V → Prop
  dark : V → V → Prop
  off : V → V → V
  bound : V → V → V
  tick : V → V → V
  idx : V → V → V
  bridge : V → V → Prop
  same : V → V → V → Prop
  down : V → V → V → Prop
  add : V → V → V
  join : V → V → V → Prop
  w_def : ℒₛₑₜ-function₁ width
  c_def : ℒₛₑₜ-function₁ ctrl
  q_def : ∀ k, ℒₛₑₜ-predicate fun a => q a = k
  pin_def : ℒₛₑₜ-relation pin
  dark_def : ℒₛₑₜ-relation dark
  off_def : ℒₛₑₜ-function₂ off
  bound_def : ℒₛₑₜ-function₂ bound
  tick_def : ℒₛₑₜ-function₂ tick
  idx_def : ℒₛₑₜ-function₂ idx
  bridge_def : ℒₛₑₜ-relation bridge
  same_def : ℒₛₑₜ-relation₃ same
  down_def : ℒₛₑₜ-relation₃ down
  add_def : ℒₛₑₜ-function₂ add
  join_def : ℒₛₑₜ-relation₃ join

namespace Table
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (D : Table V)

attribute [instance] w_def c_def pin_def dark_def off_def bound_def tick_def idx_def
  bridge_def same_def down_def add_def join_def

/-- A basic valuation has no recursive correctness requirement. -/
def Val (a α : V) : Prop :=
  a ∈ D.pages ∧ Assigned (D.width a) α ∧
  (∀ i ∈ D.width a, Ok (α ‘ i) ∧ (D.dark a i → Dark (α ‘ i))) ∧
  (∀ i j, D.same a i j → α ‘ i = α ‘ j) ∧
  (∀ i j, D.down a i j → Below (α ‘ i) (α ‘ j))

def Surface (a i : V) : Prop := i ∈ D.width a ∧ D.off a i = 0

def Agree (p β α d : V) : Prop := ∀ i ∈ D.width p, β ‘ i = α ‘ (D.add d i)

def Prefix (m β α : V) : Prop := ∀ i ∈ m, β ‘ i = α ‘ i

/-- Every bookmark supplies one simultaneous receipt for each surface pivot. -/
def Incoming (a α : V) : Prop :=
  ∀ t ∈ D.width a, ∀ p, D.tick a t = p → ∀ j, D.Surface p j →
    ∃ f, ⟨p,f⟩ₖ ∈ tokens (α ‘ (D.add (D.off a t) j)) ∧
      ∀ x ∈ D.width p, D.down p x j → f ‘ x = α ‘ (D.add (D.off a t) x)

def Local (p β : V) : Prop := ∀ j, D.Surface p j →
  ∃ f, Mask (fun i => D.down p i j) β f ∧ ⟨p,f⟩ₖ ∈ tokens (β ‘ j)

/-- The first offset belongs to the key, while the mask comes from the payload. -/
def Matches (a α i z p β : V) : Prop :=
  D.Val p β ∧ D.Surface p (D.idx a i) ∧
  (∀ j ∈ D.idx a i, β ‘ j = α ‘ (D.add (D.off a i) j)) ∧
  (∃ f, z = ⟨p,f⟩ₖ ∧ Mask (fun x => D.down p x (D.idx a i)) β f) ∧
  (D.bridge a i → range β ⊆ dom (α ‘ (succ i)))

def Fits (p β c ξ z : V) : Prop :=
  D.join p c z ∧ ∃ η, D.Val z η ∧ Prefix (D.width p) β η ∧ D.Agree c ξ η (D.width p)

instance val_def : ℒₛₑₜ-relation D.Val := by unfold Val; definability_only
instance surface_def : ℒₛₑₜ-relation D.Surface := by unfold Surface; definability_only
instance agree_def : ℒₛₑₜ-relation₄ D.Agree := by unfold Agree; definability_only
instance prefix_def : ℒₛₑₜ-relation₃[V] Prefix := by unfold Prefix; definability_only
instance incoming_def : ℒₛₑₜ-relation D.Incoming := by unfold Incoming; definability_only
instance fits_def : ℒₛₑₜ-relation₅ D.Fits := by unfold Fits; definability_only

end Table
end Dots
