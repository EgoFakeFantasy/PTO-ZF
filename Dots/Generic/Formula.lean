import Dots.Generic.Kripke
import Dots.Model.LogicBridge

/-! Graded forcing for set formulas. Keep the edge relation as a parameter:
locality is needed before its stability is available, in the recursion on sites. -/
namespace Dots.Frame
open FFL FirstOrder SetTheory ZFOA.LogicBridge

variable (F : Frame) {α β : Type} {k m : Nat}

abbrev Edge := (a : F.Site) → F.Obj a → F.Obj a → Prop

def EdgeStable (E : F.Edge) : Prop :=
  ∀ ⦃a b : F.Site⦄ ⦃f : F.Obj a → F.Obj b⦄, F.Move 0 f →
    ∀ ⦃x y : F.Obj a⦄, E a x y → E b (f x) (f y)

def reindex (ρ : α → β) (P : F.Pred α) : F.Pred β := fun a x => P a (x ∘ ρ)

theorem Stable.reindex {F : Frame} {s : Nat} {P : F.Pred α} (h : F.Stable s P)
    (ρ : α → β) : F.Stable s (F.reindex ρ P) := fun _ _ _ hf _ hp => h hf hp

/-- One tuple for the bound variables and free parameters. -/
abbrev Vars (k : Nat) := Fin k ⊕ Nat

def termVar : SetTheorySemiterm Nat k → Vars k
  | .bvar i => .inl i
  | .fvar j => .inr j
  | .func f _ => nomatch f

/-- Convert the de Bruijn convention of `Core` to the `Option` convention of `ex`. -/
def bindVar : Vars (k + 1) → Option (Vars k)
  | .inl i => Fin.cases none (fun j => some (.inl j)) i
  | .inr j => some (.inr j)

section Valuation
variable {M : Type*} (b : Fin k → M) (p : Nat → M)

theorem termVar_val [Tarski.Structure ℒₛₑₜ M] (t : SetTheorySemiterm Nat k) :
    Sum.elim b p (termVar t) = t.val b p := by
  cases t with
  | bvar | fvar => rfl
  | func f => cases f

theorem bindVar_val (y : M) :
    (fun i => Option.elim i y (Sum.elim b p)) ∘ bindVar = Sum.elim (Matrix.vecCons y b) p := by
  funext i
  cases i with
  | inl i => cases i using Fin.cases <;> rfl
  | inr j => rfl
end Valuation

def forceAtom (E : F.Edge) (r : Language.Set.Rel m) (v : Fin m → SetTheorySemiterm Nat k) :
    F.Pred (Vars k) :=
  match r with
  | .eq => fun _ x => x (termVar (v 0)) = x (termVar (v 1))
  | .mem => fun a x => E a (x (termVar (v 0))) (x (termVar (v 1)))

/-- Implication excludes a counterexample, as does universal quantification.
The two negations have distinct grades, exactly as in `Core.rank`. -/
def force (E : F.Edge) {k : Nat} : Core ℒₛₑₜ Nat k → F.Pred (Vars k)
  | .atom r v => F.forceAtom E r v
  | .bot => fun _ _ => False
  | .imp A B => F.neg (max A.rank (B.rank + 1))
      (F.conj (force E A) (F.neg B.rank (force E B)))
  | .all A => F.neg (A.rank + 1) (F.ex (F.reindex bindVar (F.neg A.rank (force E A))))

theorem stable_force {E : F.Edge} (hE : F.EdgeStable E) (A : Core ℒₛₑₜ Nat k) :
    F.Stable A.rank (F.force E A) := by
  cases A with
  | atom r v =>
    cases r with
    | eq => exact fun _ _ f _ _ h => congrArg f h
    | mem => exact fun _ _ _ hf _ h => hE hf h
  | bot => exact fun _ _ _ _ _ h => h
  | imp A B =>
    rw [Core.rank, Nat.add_comm 1, force]
    exact F.stable_neg _ _
  | all A =>
    rw [Core.rank, force]
    exact F.stable_neg _ _

/-- Agreement includes the current site, and all objects of each future site,
not merely those in the image of the move. -/
def EdgeAgree (E E' : F.Edge) (a : F.Site) : Prop :=
  ∀ ⦃b : F.Site⦄ ⦃f : F.Obj a → F.Obj b⦄, F.Move 0 f → ∀ x y, E b x y ↔ E' b x y

theorem EdgeAgree.move {F : Frame} {E E' : F.Edge} {a b : F.Site} {s : Nat}
    {f : F.Obj a → F.Obj b} (h : F.EdgeAgree E E' a) (hf : F.Move s f) :
    F.EdgeAgree E E' b := fun _ _ hg => h (F.comp (F.weaken (Nat.zero_le s) hf) hg)

theorem neg_local {s : Nat} {P Q : F.Pred α} {a : F.Site} (x : α → F.Obj a)
    (h : ∀ ⦃b : F.Site⦄ ⦃f : F.Obj a → F.Obj b⦄, F.Move (s + 1) f →
      (P b (f ∘ x) ↔ Q b (f ∘ x))) : F.neg s P a x ↔ F.neg s Q a x :=
  ⟨fun hp _ _ hf hq => hp hf ((h hf).mpr hq), fun hq _ _ hf hp => hq hf ((h hf).mp hp)⟩

theorem force_local {E E' : F.Edge} {a : F.Site} (h : F.EdgeAgree E E' a)
    (A : Core ℒₛₑₜ Nat k) (x : Vars k → F.Obj a) : F.force E A a x ↔ F.force E' A a x := by
  induction A generalizing a with
  | atom r v =>
    cases r with
    | eq => rfl
    | mem => exact h (F.refl 0 a) _ _
  | bot => rfl
  | imp A B ihA ihB =>
    rw [force, force]
    apply F.neg_local
    intro b f hf
    apply and_congr (ihA (h.move hf) _)
    exact F.neg_local _ fun _ _ hg => ihB ((h.move hf).move hg) _
  | all A ih =>
    rw [force, force]
    apply F.neg_local
    intro b f hf
    apply exists_congr
    intro y
    exact F.neg_local _ fun _ _ hg => ih ((h.move hf).move hg) _

end Dots.Frame
