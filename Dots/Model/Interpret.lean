import Dots.Model.Raw

/-! A direct interpretation on names. Only the underlying universe has standard
set semantics: the wrapper interprets equality and membership by two relations. -/
namespace Dots
open FFL FirstOrder SetTheory

structure Interpret {V : Type} (R S : V → V → Prop) where
  val : V

namespace Interpret
variable {V : Type} {R S : V → V → Prop} {ξ : Type*} {n k : ℕ}

instance [Nonempty V] : Nonempty (Interpret R S) := Nonempty.map mk inferInstance

instance : Tarski.Structure ℒₛₑₜ (Interpret R S) where
  func := fun _ f => Empty.elim f
  rel := fun _ r => match r with
    | Language.Set.Rel.eq => fun v => R (v 0).val (v 1).val
    | Language.Set.Rel.mem => fun v => S (v 0).val (v 1).val

theorem forall_mk {P : Interpret R S → Prop} : (∀ x, P x) ↔ ∀ x : V, P ⟨x⟩ :=
  ⟨fun h x => h ⟨x⟩, fun h x => h x.val⟩

theorem exists_mk {P : Interpret R S → Prop} : (∃ x, P x) ↔ ∃ x : V, P ⟨x⟩ :=
  ⟨fun ⟨x, h⟩ => ⟨x.val, h⟩, fun ⟨x, h⟩ => ⟨⟨x⟩, h⟩⟩

@[simp] theorem eq_val (v : Fin 2 → Interpret R S) :
    (@Semiformula.Operator.Eq.eq ℒₛₑₜ _).val v ↔ R (v 0).val (v 1).val := Iff.rfl

@[simp] theorem mem_val (v : Fin 2 → Interpret R S) :
    (@Semiformula.Operator.Mem.mem ℒₛₑₜ _).val v ↔ S (v 0).val (v 1).val := Iff.rfl

section Translation
variable [SetStructure V] [hR : ℒₛₑₜ-relation R] [hS : ℒₛₑₜ-relation S]

/-- Instantiate the two defining formulas with the arguments of an atom. -/
private noncomputable def atom (p : ξ → Interpret R S) (r : Language.Set.Rel k)
    (t : Fin k → SetTheorySemiterm ξ n) : SetTheorySemiformula V n :=
  match r with
  | .eq => hR.definable.choose ⇜ (Rew.rewriteMap (val ∘ p) ∘ t)
  | .mem => hS.definable.choose ⇜ (Rew.rewriteMap (val ∘ p) ∘ t)

/-- Free variables and parameters of the defining formulas become parameters of `V`.
Bound variables are unchanged, including beneath quantifiers. -/
noncomputable def translate (p : ξ → Interpret R S) {n : ℕ} :
    SetTheorySemiformula ξ n → SetTheorySemiformula V n
  | ⊤ => ⊤
  | ⊥ => ⊥
  | .rel r t => atom p r t
  | .nrel r t => ∼(atom p r t)
  | φ ⋏ ψ => translate p φ ⋏ translate p ψ
  | φ ⋎ ψ => translate p φ ⋎ translate p ψ
  | ∀¹ φ => ∀¹ translate p φ
  | ∃¹ φ => ∃¹ translate p φ

omit hR hS in
private theorem val_term (t : SetTheorySemiterm ξ n) (v : Fin n → V) (p : ξ → Interpret R S) :
    (Rew.rewriteMap (val ∘ p) t).val v id = (t.val (mk ∘ v) p).val := by
  cases t with
  | bvar | fvar => rfl
  | func f => cases f

private theorem eval_atom (p : ξ → Interpret R S) (r : Language.Set.Rel k)
    (t : Fin k → SetTheorySemiterm ξ n) (v : Fin n → V) :
    (atom p r t).Eval v id ↔ (Semiformula.rel (L := ℒₛₑₜ) r t).Eval (mk ∘ v) p := by
  cases r <;> simp only [atom, Semiformula.eval_substs, hR.definable.choose_spec.iff,
    hS.definable.choose_spec.iff, Function.comp_apply, val_term] <;> rfl

theorem eval_translate (φ : SetTheorySemiformula ξ n) (p : ξ → Interpret R S) (v : Fin n → V) :
    (translate p φ).Eval v id ↔ φ.Eval (mk ∘ v) p := by
  induction φ using Semiformula.rec' with
  | hverum | hfalsum => simp [translate]
  | hrel r t => exact eval_atom p r t v
  | hnrel r t => simpa [translate] using not_congr (eval_atom p r t v)
  | hand _ _ ih jh | hor _ _ ih jh => simp [translate, ih, jh]
  | hall _ ih => simp only [translate, Semiformula.eval_all, forall_mk, ih, Matrix.comp_vecCons'']
  | hexs _ ih => simp only [translate, Semiformula.eval_ex, exists_mk, ih, Matrix.comp_vecCons'']

theorem definable_eval (φ : SetTheorySemiformula ξ n) (p : ξ → Interpret R S) :
    (ℒₛₑₜ).Definable (fun v : Fin n → V => φ.Eval (mk ∘ v) p) :=
  ⟨⟨translate p φ, eval_translate φ p⟩⟩

theorem predicate_eval (φ : SetTheorySemiformula ξ 1) (p : ξ → Interpret R S) :
    ℒₛₑₜ-predicate[V] (fun x => φ.Eval ![⟨x⟩] p) := by
  apply Language.Definable.of_iff (definable_eval φ p)
  intro v
  rw [Matrix.fun_eq_vec_one (mk ∘ v)]
  rfl

theorem relation_eval (φ : SetTheorySemiformula ξ 2) (p : ξ → Interpret R S) :
    ℒₛₑₜ-relation[V] (fun x y => φ.Eval ![⟨x⟩, ⟨y⟩] p) := by
  apply Language.Definable.of_iff (definable_eval φ p)
  intro v
  rw [Matrix.fun_eq_vec_two (mk ∘ v)]
  rfl

end Translation

section Equality
variable (hR : Equivalence R)
  (hS : ∀ {x x' y y'}, R x x' → R y y' → (S x y ↔ S x' y'))
include hR hS

private theorem rel_congr (r : Language.Set.Rel k) {v w : Fin k → Interpret R S}
    (h : ∀ i, R (v i).val (w i).val) :
    Tarski.Structure.rel (L := ℒₛₑₜ) r v ↔ Tarski.Structure.rel (L := ℒₛₑₜ) r w := by
  cases r with
  | eq => exact ⟨fun e => hR.trans (hR.symm (h 0)) (hR.trans e (h 1)),
      fun e => hR.trans (h 0) (hR.trans e (hR.symm (h 1)))⟩
  | mem => exact hS (h 0) (h 1)

/-- Equality in the interpreted model is not required to be Lean equality. -/
theorem models_eq [Nonempty V] : (Interpret R S)↓[ℒₛₑₜ] ⊧* 𝗘𝗤 ℒₛₑₜ := by
  refine models_theory_iff.mpr ?_
  intro σ hσ
  cases hσ with
  | refl => simp [models_iff, hR.refl]
  | symm => simp [models_iff]; exact fun _ _ => hR.symm
  | trans => simp [models_iff]; exact fun _ _ _ => hR.trans
  | funcExt f => cases f
  | relExt r =>
    simp [models_iff, Theory.Eq.relExt, Function.comp_def]
    intro v h
    exact (rel_congr hR hS r h).mp

/-- Invariance under simultaneous changes of names for bound and free variables. -/
theorem eval_congr (φ : SetTheorySemiformula ξ n) {b b' : Fin n → Interpret R S}
    {p p' : ξ → Interpret R S} (hb : ∀ i, R (b i).val (b' i).val)
    (hp : ∀ i, R (p i).val (p' i).val) : φ.Eval b p ↔ φ.Eval b' p' := by
  induction φ using Semiformula.rec' with
  | hverum | hfalsum => simp
  | hrel r t | hnrel r t =>
    have hv (i) : R ((t i).val b p).val ((t i).val b' p').val := by
      cases t i with
      | bvar j => exact hb j
      | fvar j => exact hp j
      | func f => cases f
    have hr := rel_congr hR hS r (v := Semiterm.val b p ∘ t) (w := Semiterm.val b' p' ∘ t) hv
    simp only [Semiformula.eval_rel, Semiformula.eval_nrel, hr]
  | hand _ _ ih jh => exact and_congr (ih hb) (jh hb)
  | hor _ _ ih jh => exact or_congr (ih hb) (jh hb)
  | hall _ ih | hexs _ ih =>
    first | apply forall_congr' | apply exists_congr
    intro x
    apply ih
    intro i
    cases i using Fin.cases with
    | zero => exact hR.refl _
    | succ j => exact hb j

end Equality
end Interpret
end Dots
