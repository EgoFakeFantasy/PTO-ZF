import Dots.Ordinal.Literal
import Foundation.FirstOrder.Arithmetic.R0.Representation

/-! Representation in the standard natural numbers only. These are Lean metatheorems,
not assertions that ZF proves linearity, well-foundedness, or the minimum principle. -/

namespace ZFOA

open FFL FirstOrder

/-- A binary r.e. predicate is the domain of an arithmetically represented partial
function. Existentially bind its output, keeping both input slots in order. -/
theorem exists_binary_semisentence {P : Nat × Nat → Prop} (hP : REPred P) :
    ∃ φ : Semisentence ℒₒᵣ 2, ∀ x y : Nat, φ.Eval ![x, y] Empty.elim ↔ P (x, y) := by
  obtain ⟨f, hf, hdom⟩ := REPred.iff'.mp hP
  let g : List.Vector Nat 2 →. Nat := fun v => (f (v.get 0, v.get 1)).map fun _ => 0
  have args : Computable fun v : List.Vector Nat 2 => (v.get 0, v.get 1) :=
    Primrec.to_comp (by primrec)
  have hg : Nat.Partrec' g := Nat.Partrec'.of_part <|
    Partrec.map (hf.comp args) (Computable.const 0).to₂
  refine ⟨∃¹ Arithmetic.codeOfPartrec' g, fun x y => ?_⟩
  rw [Semiformula.eval_ex, hdom]
  refine (exists_congr fun z => Arithmetic.codeOfPartrec'_spec hg (v := ![x, y]) (y := z)).trans ?_
  rw [← Part.dom_iff_mem]
  simp [g]

/-- Any recursive domain and strict total order with recursive guarded comparison
have an admissible arithmetic literal. No behavior off the domain is required of `r`. -/
theorem exists_admissible_literal {D : Nat → Prop} {r : Nat → Nat → Prop}
    (hD : ComputablePred D)
    (hr : ComputablePred (fun p : Nat × Nat => D p.1 ∧ D p.2 ∧ r p.1 p.2))
    (hlin : IsStrictTotalOrder (Subtype D) (fun x y => r x.val y.val)) :
    ∃ L : Literal, Admissible L ∧ L.domain = D ∧
      L.guarded = (fun p => D p.1 ∧ D p.2 ∧ r p.1 p.2) ∧
      Nonempty (L.rel ≃r (fun x y : Subtype D => r x.val y.val)) := by
  obtain ⟨φ, hφ⟩ := exists_binary_semisentence hr.to_re
  let L : Literal := ⟨Arithmetic.codeOfREPred D, φ⟩
  have dom (x : Nat) : L.domain x ↔ D x := Arithmetic.codeOfREPred_spec hD.to_re
  have guard : L.guarded = (fun p => D p.1 ∧ D p.2 ∧ r p.1 p.2) := by
    funext p
    unfold Literal.guarded
    rw [dom, dom, show L.φ = φ from rfl, hφ]
    exact propext ⟨fun h => h.2.2, fun h => ⟨h.1, h.2.1, h⟩⟩
  let e : L.rel ≃r (fun x y : Subtype D => r x.val y.val) := {
    toEquiv := Equiv.subtypeEquivRight dom
    map_rel_iff' := by
      intro x y
      change r x.val y.val ↔ φ.Eval ![x.val, y.val] Empty.elim
      rw [hφ]
      simp only [(dom x.val).mp x.property, (dom y.val).mp y.property, true_and] }
  refine ⟨L, ⟨hD.of_eq (fun x => (dom x).symm), guard.symm ▸ hr, ?_⟩,
    funext fun x => propext (dom x), guard, ⟨e⟩⟩
  exact e.toRelEmbedding.isStrictTotalOrder

end ZFOA
