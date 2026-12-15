import Dots.Arithmetic.Represent
import Dots.History.Comparison
import Dots.Ordinal.Guard

namespace ZFOA.Histories

open History Denumerable FFL FirstOrder SetTheory

variable (K : Histories)

/-- At a fixed level the code need only store the history, not the level.
The domain and guarded comparison equations hold on the standard naturals. -/
theorem exists_block_literal (h : K.Recursive) (k : Nat) :
    ∃ L : Literal, Admissible L ∧
      L.domain = (fun n => K.legal k (ofNat (List Nat) n)) ∧
      L.guarded = (fun p =>
        let s := ofNat (List Nat) p.1
        let t := ofNat (List Nat) p.2
        K.legal k s ∧ K.legal k t ∧ KB s t) ∧
      Nonempty (L.rel ≃r K.block k) := by
  have legal : ComputablePred (K.legal k) := by
    classical
    unfold Recursive at h
    have fixLevel : Primrec (fun s : List Nat => (k, s)) :=
      (Primrec.const k).pair Primrec.id
    exact (h.decide.comp fixLevel.to_comp).computablePred
  let D := fun n => K.legal k (ofNat (List Nat) n)
  let r := fun a b => KB (ofNat (List Nat) a) (ofNat (List Nat) b)
  let decodeIso : (fun x y : Subtype D => r x.val y.val) ≃r K.block k := {
    toEquiv := Equiv.subtypeEquiv (Denumerable.eqv (List Nat)).symm (fun _ => Iff.rfl)
    map_rel_iff' := Iff.rfl }
  obtain ⟨L, ok, dom, guard, ⟨e⟩⟩ := exists_admissible_literal (D := D) (r := r)
    (coded_domain_computable legal) (coded_relation_computable (guarded_KB_computable legal))
    decodeIso.toRelEmbedding.isStrictTotalOrder
  exact ⟨L, ok, dom, guard, ⟨e.trans decodeIso⟩⟩

/-- Keep the guarded syntax and its actual ZF proof. Standard truth of the
 guard is used only for external admissibility and the embedding of the block. -/
theorem blockCovers_of_guard {k : Nat} {L : Literal} (ok : Admissible L)
    (iso : Nonempty (L.rel ≃r K.block k)) (g : Semisentence ℒₒᵣ 1)
    (hg : ∀ x : Nat, g.Eval ![x] Empty.elim) (proof : 𝗭𝗙 ⊢ (L.guard g).WO) :
    K.BlockCovers k := by
  obtain ⟨e⟩ := iso
  exact ⟨⟨L.guard g, ok.guard g hg, proof⟩, ⟨((L.guardIso g hg).trans e).symm.toRelEmbedding⟩⟩

end ZFOA.Histories
