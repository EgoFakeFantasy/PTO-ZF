import Dots.Generic.Formula
import Dots.Generic.Lift

/-! The generic set structure and the truth lemma for the readback of graded formulas. -/
namespace Dots.Frame
open Filter FFL FirstOrder SetTheory ZFOA.LogicBridge

variable {F : Frame} {Good : Nat → F.Site → Prop}

namespace Generic
variable (G : F.Generic Good)

/-- Only the object coordinate of a name contributes to equality. -/
def nameSetoid : Setoid F.Name where
  r u v := ∀ᶠ x in G.filter, x.obj u = x.obj v
  iseqv := {
    refl := fun _ => Eventually.of_forall fun _ => rfl
    symm := fun h => h.mono fun _ e => e.symm
    trans := by
      intro u v w h k
      exact (h.and k).mono fun _ e => e.1.trans e.2 }

abbrev V := Quotient G.nameSetoid

def val : F.Name → G.V := Quotient.mk G.nameSetoid

theorem surj : Function.Surjective G.val := Quotient.exists_rep

theorem eq_iff (u v : F.Name) : G.val u = G.val v ↔ ∀ᶠ x in G.filter, x.obj u = x.obj v :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := G.nameSetoid) h⟩

end Generic

/-- Bundling the edge ensures the quotient carries an unambiguous membership relation. -/
structure Model (F : Frame) (Good : Nat → F.Site → Prop) where
  G : F.Generic Good
  E : F.Edge
  stable : F.EdgeStable E

namespace Model
variable (M : F.Model Good) {k : Nat}

structure V where
  obj : M.G.V

def val (u : F.Name) : M.V := ⟨M.G.val u⟩

instance : Nonempty M.V := ⟨M.val .seed⟩

theorem surj : Function.Surjective M.val := by
  rintro ⟨q⟩
  obtain ⟨u, rfl⟩ := M.G.surj q
  exact ⟨u, rfl⟩

theorem eq_iff (u v : F.Name) : M.val u = M.val v ↔ ∀ᶠ x in M.G.filter, x.obj u = x.obj v :=
  V.mk.injEq .. |>.to_iff.trans (M.G.eq_iff u v)

instance : SetStructure M.V where
  mem v u := Quotient.lift₂ (fun a b => ∀ᶠ x in M.G.filter, M.E x.a (x.obj a) (x.obj b))
    (by
      intro a b c d ha hb
      apply propext
      apply eventually_congr
      apply (Eventually.and ha hb).mono
      intro x h
      rw [h.1, h.2]) u.obj v.obj

theorem mem_iff (u v : F.Name) : M.val u ∈ M.val v ↔
    ∀ᶠ x in M.G.filter, M.E x.a (x.obj u) (x.obj v) := Iff.rfl

private theorem term_val (b : Fin k → F.Name) (p : Nat → F.Name) (t : SetTheorySemiterm Nat k) :
    t.val (M.val ∘ b) (M.val ∘ p) = M.val (Sum.elim b p (termVar t)) := by
  rw [← termVar_val]
  cases termVar t <;> rfl

private theorem map_cons {α : Type} (f : F.Name → α) (u : F.Name) (b : Fin k → F.Name) :
    f ∘ Matrix.vecCons u b = Matrix.vecCons (f u) (f ∘ b) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem bind_obj (x : F.Sample) (u : F.Name) (b : Fin k → F.Name) (p : Nat → F.Name) :
    (fun i => Option.elim i (x.obj u) (x.obj ∘ Sum.elim b p)) ∘ bindVar =
      x.obj ∘ Sum.elim (Matrix.vecCons u b) p := by
  rw [← bindVar_val b p u]
  funext i
  simp only [Function.comp_apply]
  cases bindVar i <;> rfl

/-- Readback is evaluated by Foundation's ordinary set-theoretic semantics.
For a universal formula, a counterexample supplied by the generic is itself a name. -/
theorem truth (A : Core ℒₛₑₜ Nat k) (b : Fin k → F.Name) (p : Nat → F.Name) :
    A.readback.Eval (M.val ∘ b) (M.val ∘ p) ↔
      ∀ᶠ x in M.G.filter, F.force M.E A x.a (x.obj ∘ Sum.elim b p) := by
  induction A with
  | atom r v =>
    cases r with
    | eq =>
      change (v 0).val (M.val ∘ b) (M.val ∘ p) = (v 1).val (M.val ∘ b) (M.val ∘ p) ↔ _
      rw [M.term_val, M.term_val, M.eq_iff]
      rfl
    | mem =>
      change (v 0).val (M.val ∘ b) (M.val ∘ p) ∈ (v 1).val (M.val ∘ b) (M.val ∘ p) ↔ _
      rw [M.term_val, M.term_val, M.mem_iff]
      rfl
  | bot => simp [Core.readback, force, (inferInstance : NeBot M.G.filter).ne]
  | imp A B ihA ihB =>
    have hA := (F.stable_force M.stable A).weaken (le_max_left A.rank (B.rank + 1))
    have hB := (F.stable_neg B.rank (F.force M.E B)).weaken (le_max_right A.rank _)
    rw [force, M.G.neg_iff (hA.conj hB)]
    simp only [conj, eventually_and, M.G.neg_iff (F.stable_force M.stable B)]
    simp [Core.readback, ihA, ihB, not_and]
  | all A ih =>
    have h := (F.stable_neg A.rank (F.force M.E A)).reindex bindVar
    rw [Core.readback, Semiformula.eval_all, force, M.G.neg_iff h.ex, M.G.ex_iff h,
      not_exists, M.surj.forall]
    apply forall_congr'
    intro u
    simp only [reindex, bind_obj, M.G.neg_iff (F.stable_force M.stable A), not_not]
    rw [← map_cons, ih]

end Model
end Dots.Frame
