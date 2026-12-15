import Init

/-! Graded Kripke semantics and the abstract bookmark square.
Moves act on objects, not on representatives; they need not be injective. -/
namespace Dots

structure Frame where
  Site : Type
  Obj : Site → Type
  Move (s : Nat) {a b : Site} (f : Obj a → Obj b) : Prop
  refl (s : Nat) (a : Site) : Move s (id : Obj a → Obj a)
  comp {s : Nat} {a b c : Site} {f : Obj a → Obj b} {g : Obj b → Obj c} :
    Move s f → Move s g → Move s (g ∘ f)
  weaken {s t : Nat} {a b : Site} {f : Obj a → Obj b} : s ≤ t → Move t f → Move s f

namespace Frame

variable (F : Frame) {α : Type}

abbrev Pred (α : Type) := (a : F.Site) → (α → F.Obj a) → Prop

def Stable (s : Nat) (P : F.Pred α) : Prop :=
  ∀ ⦃a b : F.Site⦄ ⦃f : F.Obj a → F.Obj b⦄, F.Move s f →
    ∀ ⦃x : α → F.Obj a⦄, P a x → P b (f ∘ x)

def conj (P Q : F.Pred α) : F.Pred α := fun a x => P a x ∧ Q a x

/-- `none` denotes the bound variable, `some i` a free variable. -/
def ex (P : F.Pred (Option α)) : F.Pred α :=
  fun a x => ∃ y, P a (fun i => Option.elim i y x)

/-- Negating a grade-`s` test costs one extra grade. -/
def neg (s : Nat) (P : F.Pred α) : F.Pred α := fun a x =>
  ∀ ⦃b : F.Site⦄ ⦃f : F.Obj a → F.Obj b⦄, F.Move (s + 1) f → ¬ P b (f ∘ x)

variable {F} {s t : Nat} {P Q : F.Pred α} {a b : F.Site}
  {x : α → F.Obj a} {y : α → F.Obj b} {f : F.Obj a → F.Obj b}

theorem Stable.weaken (h : F.Stable s P) (hst : s ≤ t) : F.Stable t P :=
  fun _ _ _ hf => h (F.weaken hst hf)

theorem Stable.transport (h : F.Stable s P) (hf : F.Move s f)
    (e : ∀ i, f (x i) = y i) (hp : P a x) : P b y := by
  rw [← show f ∘ x = y from funext e]
  exact h hf hp

theorem Stable.conj (h : F.Stable s P) (h' : F.Stable s Q) : F.Stable s (F.conj P Q) :=
  fun _ _ _ hf _ hp => ⟨h hf hp.1, h' hf hp.2⟩

theorem Stable.ex {R : F.Pred (Option α)} (h : F.Stable s R) : F.Stable s (F.ex R) := by
  rintro a b f hf x ⟨y, hy⟩
  exact ⟨f y, h.transport hf (fun i => by cases i <;> rfl) hy⟩

theorem stable_neg (F : Frame) (s : Nat) (P : F.Pred α) : F.Stable (s + 1) (F.neg s P) :=
  fun _ _ _ hf _ hn _ _ hg => hn (F.comp hf hg)

theorem clash (F : Frame) {P : F.Pred α} {a : F.Site} {x : α → F.Obj a}
    (hn : F.neg s P a x) (hp : P a x) : False := hn (F.refl _ a) hp

/-- `Good r` is a lower bound on the available reserve, possibly with a cursor
condition. `Ready r s k l` keeps track of `k` prepaid callbacks on the left
image `l` of the original site. Agreement is only on that original image. -/
structure Squares (F : Frame) (Good : Nat → F.Site → Prop) where
  Ready (r s k : Nat) {a b : F.Site} (l : F.Obj a → F.Obj b) : Prop
  pay {r s : Nat} {a : F.Site} (k : Nat) : s + 1 ≤ r → Good (r + 1) a →
    ∃ (b : F.Site) (l : F.Obj a → F.Obj b), Ready r s k l
  left {r s k : Nat} {a b : F.Site} {l : F.Obj a → F.Obj b} :
    Ready r s k l → F.Move r l
  good {r s k : Nat} {a b : F.Site} {l : F.Obj a → F.Obj b} :
    Ready r s k l → Good r b
  pop {r s k : Nat} {a b c : F.Site} {l : F.Obj a → F.Obj b} {f : F.Obj b → F.Obj c} :
    Ready r s (k + 1) l → F.Move (s + 1) f →
    ∃ (d : F.Site) (l' : F.Obj a → F.Obj d) (g : F.Obj c → F.Obj d),
      Ready r s k l' ∧ F.Move s g ∧ g ∘ f ∘ l = l'

/-- One paid callback decides a stable test without lowering the reserve
of the original parameters below `r`. -/
theorem Squares.decide {Good : Nat → F.Site → Prop} (B : F.Squares Good)
    {r : Nat} (h : F.Stable s P) (hs : s + 1 ≤ r) (ha : Good (r + 1) a)
    (x : α → F.Obj a) :
    ∃ (b : F.Site) (l : F.Obj a → F.Obj b),
      F.Move r l ∧ Good r b ∧ (P b (l ∘ x) ∨ F.neg s P b (l ∘ x)) := by
  obtain ⟨b, l, hl⟩ := B.pay 1 hs ha
  by_cases hpos : ∃ (c : F.Site) (f : F.Obj b → F.Obj c),
      F.Move (s + 1) f ∧ P c (f ∘ l ∘ x)
  · obtain ⟨c, f, hf, hp⟩ := hpos
    obtain ⟨d, l', g, hl', hg, e⟩ := B.pop hl hf
    exact ⟨d, l', B.left hl', B.good hl', Or.inl (h.transport hg (fun i => congrFun e (x i)) hp)⟩
  · exact ⟨b, l, B.left hl, B.good hl, Or.inr fun c f hf hp => hpos ⟨c, f, hf, hp⟩⟩

end Frame
end Dots
