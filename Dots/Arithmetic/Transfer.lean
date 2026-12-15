import Dots.Arithmetic.Elementary

/-! Semantic first-order transfer. A pair shares a single parameter-free
formula. Formation rules need no assumption of elementary equivalence;
`ElemArithmetic` enters only at transfer and for the canonical function lift. -/
namespace Dots
open FFL FirstOrder ZFOA

variable {M : Type} [ORingStructure M] {k m : Nat}

/-- One definition interpreted in both structures, with `k` input slots. -/
def Paired (P : (Fin k → Nat) → Prop) (Q : (Fin k → M) → Prop) : Prop :=
  ∃ φ : Semisentence ℒₒᵣ k, IsDefinedBy P φ ∧ IsDefinedBy Q φ

/-- As in `DefinedFunction`, the graph's output occupies slot zero. -/
def PairedFun (f : (Fin k → Nat) → Nat) (g : (Fin k → M) → M) : Prop :=
  Paired (k := k + 1) (fun w => w 0 = f (w ·.succ)) (fun w => w 0 = g (w ·.succ))

namespace Paired
variable {P R : (Fin k → Nat) → Prop} {Q S : (Fin k → M) → Prop}

theorem lift (hP : (ℒₒᵣ).Definable P) : Paired P (ElemArithmetic.liftPred M hP) :=
  ⟨_, ElemArithmetic.code_spec hP, fun _ => Iff.rfl⟩

theorem transferAll (hp : Paired P Q) (h : ElemArithmetic M) (hn : ∀ v, P v) : ∀ v, Q v := by
  obtain ⟨φ, hs, ht⟩ := hp
  exact fun v => (ht v).mp (h.transfer φ (fun w => (hs w).mpr (hn w)) v)

theorem transfer {p q : Prop} (hp : Paired (M := M) (k := 0) (fun _ => p) (fun _ => q))
    (h : ElemArithmetic M) (hn : p) : q :=
  hp.transferAll h (fun _ => hn) ![]

theorem and (hp : Paired P Q) (hr : Paired R S) :
    Paired (fun v => P v ∧ R v) (fun v => Q v ∧ S v) := by
  obtain ⟨φ, a, b⟩ := hp
  obtain ⟨ψ, c, d⟩ := hr
  exact ⟨φ ⋏ ψ, fun v => by simp [a, c], fun v => by simp [b, d]⟩

theorem or (hp : Paired P Q) (hr : Paired R S) :
    Paired (fun v => P v ∨ R v) (fun v => Q v ∨ S v) := by
  obtain ⟨φ, a, b⟩ := hp
  obtain ⟨ψ, c, d⟩ := hr
  exact ⟨φ ⋎ ψ, fun v => by simp [a, c], fun v => by simp [b, d]⟩

theorem imp (hp : Paired P Q) (hr : Paired R S) :
    Paired (fun v => P v → R v) (fun v => Q v → S v) := by
  obtain ⟨φ, a, b⟩ := hp
  obtain ⟨ψ, c, d⟩ := hr
  exact ⟨φ 🡒 ψ, fun v => by simp [a, c], fun v => by simp [b, d]⟩

theorem iff (hp : Paired P Q) (hr : Paired R S) :
    Paired (fun v => P v ↔ R v) (fun v => Q v ↔ S v) := by
  obtain ⟨φ, a, b⟩ := hp
  obtain ⟨ψ, c, d⟩ := hr
  exact ⟨φ 🡘 ψ, fun v => by simp [a, c], fun v => by simp [b, d]⟩

theorem not (hp : Paired P Q) : Paired (fun v => ¬P v) (fun v => ¬Q v) := by
  obtain ⟨φ, a, b⟩ := hp
  exact ⟨∼φ, fun v => by simp [a], fun v => by simp [b]⟩

/-- The new variable is at the head, the old environment in the tail. -/
theorem all {P : (Fin k → Nat) → Nat → Prop} {Q : (Fin k → M) → M → Prop}
    (hp : Paired (k := k + 1) (fun w => P (w ·.succ) (w 0)) (fun w => Q (w ·.succ) (w 0))) :
    Paired (fun v => ∀ x, P v x) (fun v => ∀ x, Q v x) := by
  obtain ⟨φ, a, b⟩ := hp
  exact ⟨∀¹ φ, fun v => forall_congr' (fun x => a (x :> v)),
    fun v => forall_congr' (fun x => b (x :> v))⟩

theorem ex {P : (Fin k → Nat) → Nat → Prop} {Q : (Fin k → M) → M → Prop}
    (hp : Paired (k := k + 1) (fun w => P (w ·.succ) (w 0)) (fun w => Q (w ·.succ) (w 0))) :
    Paired (fun v => ∃ x, P v x) (fun v => ∃ x, Q v x) := by
  obtain ⟨φ, a, b⟩ := hp
  exact ⟨∃¹ φ, fun v => exists_congr (fun x => a (x :> v)),
    fun v => exists_congr (fun x => b (x :> v))⟩

theorem rename (hp : Paired P Q) (r : Fin k → Fin m) :
    Paired (fun v => P (fun i => v (r i))) (fun v => Q (fun i => v (r i))) := by
  obtain ⟨φ, a, b⟩ := hp
  exact ⟨(Rew.subst fun i => #(r i)) ▹ φ, fun v => by simp [Function.comp_def, a],
    fun v => by simp [Function.comp_def, b]⟩

end Paired

namespace PairedFun

theorem lift (h : ElemArithmetic M) {f : (Fin k → Nat) → Nat}
    (hf : (ℒₒᵣ).DefinableFunction f) : PairedFun f (h.liftFun hf) :=
  ⟨_, ElemArithmetic.code_spec hf, (h.liftFun_defined hf).iff⟩

theorem proj (i : Fin k) : PairedFun (M := M) (fun v => v i) (fun v => v i) :=
  ⟨“x. x = #i.succ”, fun _ => by simp, fun _ => by simp⟩

theorem zero : PairedFun (M := M) (k := k) (fun _ => 0) (fun _ => 0) :=
  ⟨“x. x = 0”, fun _ => by simp, fun _ => by simp⟩

theorem one : PairedFun (M := M) (k := k) (fun _ => 1) (fun _ => 1) :=
  ⟨“x. x = 1”, fun _ => by simp, fun _ => by simp⟩

end PairedFun

section Substitution
variable {f : Fin m → (Fin k → Nat) → Nat} {g : Fin m → (Fin k → M) → M}

/-- Bind all graph outputs together and test the predicate on that tuple.
The input environment occupies the free variables inside the closure. -/
theorem Paired.app {P : (Fin m → Nat) → Prop} {Q : (Fin m → M) → Prop}
    (hp : Paired P Q) (hf : ∀ i, PairedFun (f i) (g i)) :
    Paired (fun v => P (fun i => f i v)) (fun v => Q (fun i => g i v)) := by
  obtain ⟨φ, a, b⟩ := hp
  unfold PairedFun Paired at hf
  choose G hs ht using hf
  let ψ : Semisentence ℒₒᵣ k := Rew.bind ![] (#·) ▹ (∀¹* ((Matrix.conj fun i =>
    Rew.bind (#i :> (&·)) Empty.elim ▹ G i) 🡒 Rewriting.emb φ))
  refine ⟨ψ, ?_, ?_⟩
  · intro v
    simp [ψ, Semiformula.eval_rew, Function.comp_def, Matrix.empty_eq,
      Matrix.comp_vecCons', Empty.eq_elim, hs, ← funext_iff, a]
  · intro v
    simp [ψ, Semiformula.eval_rew, Function.comp_def, Matrix.empty_eq,
      Matrix.comp_vecCons', Empty.eq_elim, ht, ← funext_iff, b]

/-- Apply substitution to the graph, leaving its output slot unchanged. -/
theorem PairedFun.comp {F : (Fin m → Nat) → Nat} {G : (Fin m → M) → M}
    (hF : PairedFun F G) (hf : ∀ i, PairedFun (f i) (g i)) :
    PairedFun (fun v => F (fun i => f i v)) (fun v => G (fun i => g i v)) := by
  unfold PairedFun at hF ⊢
  exact hF.app (f := (· 0) :> fun i w => f i (w ·.succ))
    (g := (· 0) :> fun i w => g i (w ·.succ)) (by
      intro i
      cases i using Fin.cases with
      | zero => exact PairedFun.proj 0
      | succ i => exact Paired.rename (hf i) (0 :> (·.succ.succ)))

end Substitution

section Curried
variable {f f' f'' : (Fin k → Nat) → Nat} {g g' g'' : (Fin k → M) → M}

theorem Paired.app1 {P : Nat → Prop} {Q : M → Prop}
    (hp : Paired (k := 1) (fun v => P (v 0)) (fun v => Q (v 0)))
    (hf : PairedFun f g) : Paired (fun v => P (f v)) (fun v => Q (g v)) :=
  hp.app (f := ![f]) (g := ![g]) (by simp [hf])

theorem Paired.app2 {P : Nat → Nat → Prop} {Q : M → M → Prop}
    (hp : Paired (k := 2) (fun v => P (v 0) (v 1)) (fun v => Q (v 0) (v 1)))
    (hf : PairedFun f g) (hf' : PairedFun f' g') :
    Paired (fun v => P (f v) (f' v)) (fun v => Q (g v) (g' v)) :=
  hp.app (f := ![f, f']) (g := ![g, g']) (by simp [Fin.forall_fin_succ, hf, hf'])

theorem Paired.app3 {P : Nat → Nat → Nat → Prop} {Q : M → M → M → Prop}
    (hp : Paired (k := 3) (fun v => P (v 0) (v 1) (v 2)) (fun v => Q (v 0) (v 1) (v 2)))
    (hf : PairedFun f g) (hf' : PairedFun f' g') (hf'' : PairedFun f'' g'') :
    Paired (fun v => P (f v) (f' v) (f'' v)) (fun v => Q (g v) (g' v) (g'' v)) :=
  hp.app (f := ![f, f', f'']) (g := ![g, g', g''])
    (by simp [Fin.forall_fin_succ, hf, hf', hf''])

namespace PairedFun

theorem comp1 {F : Nat → Nat} {G : M → M}
    (hF : PairedFun (k := 1) (fun v => F (v 0)) (fun v => G (v 0)))
    (hf : PairedFun f g) : PairedFun (fun v => F (f v)) (fun v => G (g v)) :=
  hF.comp (f := ![f]) (g := ![g]) (by simp [hf])

theorem comp2 {F : Nat → Nat → Nat} {G : M → M → M}
    (hF : PairedFun (k := 2) (fun v => F (v 0) (v 1)) (fun v => G (v 0) (v 1)))
    (hf : PairedFun f g) (hf' : PairedFun f' g') :
    PairedFun (fun v => F (f v) (f' v)) (fun v => G (g v) (g' v)) :=
  hF.comp (f := ![f, f']) (g := ![g, g']) (by simp [Fin.forall_fin_succ, hf, hf'])

theorem comp3 {F : Nat → Nat → Nat → Nat} {G : M → M → M → M}
    (hF : PairedFun (k := 3) (fun v => F (v 0) (v 1) (v 2)) (fun v => G (v 0) (v 1) (v 2)))
    (hf : PairedFun f g) (hf' : PairedFun f' g') (hf'' : PairedFun f'' g'') :
    PairedFun (fun v => F (f v) (f' v) (f'' v)) (fun v => G (g v) (g' v) (g'' v)) :=
  hF.comp (f := ![f, f', f'']) (g := ![g, g', g''])
    (by simp [Fin.forall_fin_succ, hf, hf', hf''])

theorem eq (hf : PairedFun f g) (hf' : PairedFun f' g') :
    Paired (fun v => f v = f' v) (fun v => g v = g' v) :=
  Paired.app2 (P := Eq) (Q := Eq) ⟨“x y. x = y”, fun _ => by simp, fun _ => by simp⟩ hf hf'

theorem lt (hf : PairedFun f g) (hf' : PairedFun f' g') :
    Paired (fun v => f v < f' v) (fun v => g v < g' v) :=
  Paired.app2 (P := (· < ·)) (Q := (· < ·))
    ⟨“x y. x < y”, fun _ => by simp, fun _ => by simp⟩ hf hf'

theorem add (hf : PairedFun f g) (hf' : PairedFun f' g') :
    PairedFun (fun v => f v + f' v) (fun v => g v + g' v) :=
  comp2 (F := (· + ·)) (G := (· + ·))
    ⟨“x y z. x = y + z”, fun _ => by simp, fun _ => by simp⟩ hf hf'

end PairedFun
end Curried
end Dots
