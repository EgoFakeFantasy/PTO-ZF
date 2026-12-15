import Dots.Transfer.Signature

/-! Extend any chosen presentation of the game graph to the numerical signature.
The graph formulas are retained verbatim; the other symbols use PR definitions. -/
namespace Dots
open FFL FirstOrder ZFOA

open Primrec in
theorem Ops.seqAt_primrec : Primrec₂ Ops.seqAt :=
  .mk (option_getD.comp (list_getElem?.comp ((Primrec.ofNat (List Nat)).comp fst) snd) (const 0))

namespace K
variable {n : Nat} {M : Type} [ORingStructure M]

private theorem unary (h : ElemArithmetic M) {f : Nat → Nat} (hf : Primrec f) :
    ∃ g : M → M, PairedFun (k := 1) (fun v => f (v 0)) (fun v => g (v 0)) := by
  obtain ⟨φ, hs, ht⟩ := PairedFun.lift h (ElemArithmetic.definable₁ hf.to_comp)
  exact ⟨h.lift₁ hf.to_comp, φ, hs, IsDefinedBy.of_vec_two fun y x => ht ![y,x]⟩

private theorem binary (h : ElemArithmetic M) {f : Nat → Nat → Nat} (hf : Primrec₂ f) :
    ∃ g : M → M → M, PairedFun (k := 2) (fun v => f (v 0) (v 1)) (fun v => g (v 0) (v 1)) := by
  obtain ⟨φ, hs, ht⟩ := PairedFun.lift h (ElemArithmetic.definable₂ hf.to_comp)
  exact ⟨h.lift₂ hf.to_comp, φ, hs, IsDefinedBy.of_vec_three fun z x y => ht ![z,x,y]⟩

private theorem rel₂ {P : Nat → Nat → Prop} (hp : PrimrecRel P) :
    ∃ Q : M → M → Prop, Paired (k := 2) (fun v => P (v 0) (v 1)) (fun v => Q (v 0) (v 1)) := by
  obtain ⟨ψ, hψ⟩ := exists_binary_semisentence hp.computablePred.to_re
  have d : ℒₒᵣ-relation P := Defined.to_definable (φ := ψ) ⟨IsDefinedBy.of_vec_two hψ⟩
  obtain ⟨φ, hs, ht⟩ := Paired.lift (M := M) d
  exact ⟨fun x y => ElemArithmetic.liftPred M d ![x,y], φ, hs,
    IsDefinedBy.of_vec_two fun x y => ht ![x,y]⟩

private theorem rel₃ {P : Nat → Nat → Nat → Prop}
    (hp : PrimrecPred fun t : Nat × Nat × Nat => P t.1 t.2.1 t.2.2) :
    ∃ Q : M → M → M → Prop, Paired (k := 3) (fun v => P (v 0) (v 1) (v 2))
      (fun v => Q (v 0) (v 1) (v 2)) := by
  obtain ⟨f, hf, hdom⟩ := REPred.iff'.mp hp.computablePred.to_re
  let g : List.Vector Nat 3 →. Nat := fun v => (f (v.get 0, v.get 1, v.get 2)).map fun _ => 0
  have args : Computable fun v : List.Vector Nat 3 => (v.get 0, v.get 1, v.get 2) :=
    Primrec.to_comp (by primrec)
  have hg : Nat.Partrec' g := Nat.Partrec'.of_part <|
    Partrec.map (hf.comp args) (Computable.const 0).to₂
  have d : ℒₒᵣ-relation₃ P := by
    refine Defined.to_definable (φ := ∃¹ Arithmetic.codeOfPartrec' g)
      ⟨IsDefinedBy.of_vec_three fun x y z => ?_⟩
    rw [Semiformula.eval_ex]
    refine (exists_congr fun a => Arithmetic.codeOfPartrec'_spec hg (v := ![x,y,z]) (y := a)).trans ?_
    rw [← Part.dom_iff_mem]
    simpa [g] using (hdom (x,y,z)).symm
  obtain ⟨φ, hs, ht⟩ := Paired.lift (M := M) d
  exact ⟨fun x y z => ElemArithmetic.liftPred M d ![x,y,z], φ, hs,
    IsDefinedBy.of_vec_three fun x y z => ht ![x,y,z]⟩

/-- The chosen node and edge formulas agree with the extended operations on
all elements of the target arithmetic structure. -/
theorem extension (k : K n) (h : ElemArithmetic M) :
    ∃ A : Ops M, Ops.Shared n A ∧ (∀ x, A.node x ↔ k.node.Eval ![x] Empty.elim) ∧
      (∀ y x, A.edge y x ↔ k.edge.Eval ![y,x] Empty.elim) := by
  obtain ⟨width, hw⟩ := unary h Fields.width_primrec
  obtain ⟨ctrl, hc⟩ := unary h Fields.ctrl_primrec
  obtain ⟨pin, hp⟩ := rel₂ (M := M) Fields.pin_primrec
  obtain ⟨dark, hd⟩ := rel₂ (M := M) Fields.dark_primrec
  obtain ⟨off, ho⟩ := binary h Fields.off_primrec
  obtain ⟨bound, hb⟩ := binary h Fields.bound_primrec
  obtain ⟨tick, ht⟩ := binary h Fields.tick_primrec
  obtain ⟨idx, hi⟩ := binary h Fields.idx_primrec
  obtain ⟨bridge, hbr⟩ := rel₂ (M := M) Fields.bridge_primrec
  obtain ⟨same, hs⟩ := rel₃ (M := M) Fields.same_primrec
  obtain ⟨down, hdn⟩ := rel₃ (M := M) Fields.down_primrec
  obtain ⟨stage, hst⟩ := binary h Warshall.stage_primrec
  obtain ⟨link, hl⟩ := rel₃ (M := M) Warshall.edge_primrec
  obtain ⟨seq, hseq⟩ := binary h Ops.seqAt_primrec
  refine ⟨⟨fun x => k.node.Eval ![x] Empty.elim, fun y x => k.edge.Eval ![y,x] Empty.elim,
    width, ctrl, pin, dark, off, bound, tick, idx, bridge, same, down, stage, link, seq⟩,
    ⟨?_, ?_, hw, hc, hp, hd, ho, hb, ht, hi, hbr, hs, hdn, hst, hl, hseq⟩,
    fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  · exact ⟨k.node, IsDefinedBy.of_vec_one k.node_spec, IsDefinedBy.of_vec_one fun _ => Iff.rfl⟩
  · exact ⟨k.edge, IsDefinedBy.of_vec_two k.edge_spec, IsDefinedBy.of_vec_two fun _ _ => Iff.rfl⟩

end K
end Dots
