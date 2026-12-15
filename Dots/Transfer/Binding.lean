import Dots.Transfer.Rules
import Dots.Lower.Safety
import Dots.Lower.PasteInk

/-! The interpretation of an arithmetic signature on the internal naturals.
A predicate whose inputs may escape a guarded quantifier has explicit bounds. -/
namespace Dots
open FFL FirstOrder SetTheory ZFOA

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
abbrev N (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] := {x : V // x ∈ (ω : V)}
variable [ORingStructure (N V)]

structure Binding (D : Table V) (A : Ops (N V)) (n : Nat) : Prop where
  zero : (0 : N V).val = 0
  succ_eq : ∀ x : N V, (x+1).val = succ x.val
  lt : ∀ x y : N V, x.val ∈ y.val ↔ x < y
  add : ∀ x y : N V, D.add x.val y.val = (x+y).val
  zero_add : ∀ x : N V, 0 + x = x
  natural : ∀ a ∈ D.pages, a ∈ (ω : V)
  node : ∀ a : N V, a.val ∈ D.pages ↔ A.node a
  width : ∀ a : N V, D.width a.val = (A.width a).val
  ctrl : ∀ a : N V, D.ctrl a.val = (A.ctrl a).val
  limit : ∀ a ∈ D.pages, D.q a ≤ n
  small : ∀ a ∈ D.pages, ∀ b ∈ D.pages, D.ctrl a ∈ D.ctrl b ↔ D.q a < D.q b
  pin : ∀ a i : N V, D.pin a.val i.val ↔ A.pin a i
  pinNat : ∀ a i, D.pin a i → i ∈ (ω : V)
  dark : ∀ a i : N V, D.dark a.val i.val ↔ A.dark a i
  off : ∀ a i : N V, D.off a.val i.val = (A.off a i).val
  bound : ∀ a i : N V, D.bound a.val i.val = (A.bound a i).val
  tick : ∀ a i : N V, D.tick a.val i.val = (A.tick a i).val
  idx : ∀ a i : N V, D.idx a.val i.val = (A.idx a i).val
  bridge : ∀ a i : N V, D.bridge a.val i.val ↔ A.bridge a i
  same : ∀ a i j : N V, D.same a.val i.val j.val ↔ A.same a i j
  down : ∀ a i j : N V, D.down a.val i.val j.val ↔ A.down a i j
  sameNat : ∀ a i j, D.same a i j → i ∈ (ω : V) ∧ j ∈ (ω : V)
  downNat : ∀ a i j, D.down a i j → i ∈ (ω : V) ∧ j ∈ (ω : V)
  join : ∀ p c z : N V, D.join p.val c.val z.val ↔ A.Join p c z
  joinNat : ∀ p c z, D.join p c z → p ∈ (ω : V) ∧ c ∈ (ω : V) ∧ z ∈ (ω : V)
  stages : ∀ g, ∃ S : V → V → V → Prop, (ℒₛₑₜ-relation₃ S) ∧
    ∀ k i j : N V, S k.val i.val j.val ↔ A.link (A.stage g k) i j
  sequence : ∀ w, ∃ f : V → V, (ℒₛₑₜ-function₁ f) ∧ ∀ i : N V, f i.val = (A.seq w i).val

def Ops.Bounded {M : Type} [ORingStructure M] (A : Ops M) := ∀ a, A.node a →
  ∀ i j, A.same a i j ∨ A.down a i j → i < A.width a ∧ j < A.width a

namespace Binding
variable {D : Table V} {A : Ops (N V)} {n : Nat} (B : Binding D A n)

omit [ORingStructure (N V)] in
theorem allBelow (i : N V) (P : V → Prop) :
    (∀ x ∈ i.val, P x) ↔ ∀ x : N V, x.val ∈ i.val → P x.val :=
  ⟨fun h x => h x.val,fun h x hx => h ⟨x,IsTransitive.ω.mem_trans hx i.property⟩ hx⟩

omit [ORingStructure (N V)] in
theorem exBelow (i : N V) (P : V → Prop) :
    (∃ x ∈ i.val, P x) ↔ ∃ x : N V, x.val ∈ i.val ∧ P x.val :=
  ⟨by rintro ⟨x,hx,h⟩; exact ⟨⟨x,IsTransitive.ω.mem_trans hx i.property⟩,hx,h⟩,
   by rintro ⟨x,hx,h⟩; exact ⟨x.val,hx,h⟩⟩

include B in
theorem layout (basic : A.Basic) : D.Layout n where
  natural := B.natural
  width a ha := (B.width ⟨a,B.natural a ha⟩).symm ▸ (A.width ⟨a,B.natural a ha⟩).property
  limit := B.limit
  lt := B.small
  idx a ha i hi := by
    let u : N V := ⟨a,B.natural a ha⟩
    have hp := (B.node u).mp ha
    have h : i ∈ (A.width u).val := (B.width u) ▸ hi.1
    let x : N V := ⟨i,IsTransitive.ω.mem_trans h (A.width u).property⟩
    have z := (B.off u x).symm.trans (hi.2.trans B.zero.symm)
    exact (B.idx u x).trans (congrArg Subtype.val ((basic u hp).1 x ((B.lt _ _).mp h) (Subtype.ext z)))
  bridge a ha i hi br := by
    let u : N V := ⟨a,B.natural a ha⟩
    have h : i ∈ (A.width u).val := (B.width u) ▸ hi
    let x : N V := ⟨i,IsTransitive.ω.mem_trans h (A.width u).property⟩
    have e := (basic u ((B.node u).mp ha)).2.1 x ((B.lt _ _).mp h) ((B.bridge u x).mp br)
    exact (B.succ_eq x).symm ▸ (B.width u).symm ▸ (B.lt _ _).mpr e
  add i hi := by
    let x : N V := ⟨i,hi⟩
    rw [← B.zero]
    exact (B.add 0 x).trans (congrArg Subtype.val (B.zero_add x))

end Binding
end Dots
