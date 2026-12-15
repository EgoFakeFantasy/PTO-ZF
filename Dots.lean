import Dots.Rank
import Dots.History.Codes
import Dots.History.Fan
import Dots.Coding.FanAccess

/-! # A primitive recursive well-order for the Dots rank

`Dots.Rank` proves the main theorem without ordering the moves in the
rank definition. Here we recover the same ordinal by ordering histories. -/
namespace Dots
open ZFOA

abbrev domain := tree.domain
abbrev order := tree.coded

theorem domain_primrec : PrimrecPred domain :=
  legal_primrec.comp (Primrec.ofNat (Nat × List Nat))

theorem comparison_primrec : PrimrecPred (fun p : Nat × Nat =>
    domain p.1 ∧ domain p.2 ∧ History.levelKB (Histories.decode p.1) (Histories.decode p.2)) := by
  have d : Primrec Histories.decode := Primrec.ofNat _
  exact (domain_primrec.comp Primrec.fst).and ((domain_primrec.comp Primrec.snd).and
    (History.levelKB_primrec.comp ((d.comp Primrec.fst).pair (d.comp Primrec.snd))))

theorem domain_computable : ComputablePred domain := domain_primrec.computablePred

theorem comparison_computable : ComputablePred (fun p : Nat × Nat =>
    domain p.1 ∧ domain p.2 ∧ History.levelKB (Histories.decode p.1) (Histories.decode p.2)) :=
  comparison_primrec.computablePred

theorem order_wellOrder : IsWellOrder _ order := tree.coding.symm.toRelEmbedding.isWellOrder

noncomputable def delta : Ordinal.{0} := @Ordinal.type _ order order_wellOrder

theorem delta_eq : delta = Ordinal.type (Blocks.total tree.block) := by
  let _ := order_wellOrder
  exact tree.coding.symm.ordinalType_congr

/-- Copy a largest block under a fresh root, rather than summing ZF proofs.
The whole finite prefix then fits inside a single position budget. -/
theorem prefix_le_levelRank (k : Nat) :
    ∃ n, @Ordinal.type _ (Blocks.prefixOrder tree.block k)
      (Blocks.prefixOrder_isWellOrder tree.block k) ≤ levelRank n := by
  obtain ⟨m, ⟨f⟩⟩ := prefix_fan tree k
  have access : RootSafe (fan tree) m := fan_root (roots m) fun _ => Iff.rfl
  obtain ⟨P, ⟨g⟩⟩ := blockCovers _ (fan_recursive recursive) m access
  obtain ⟨n,h⟩ := presentation_le_levelRank P
  let _ := Blocks.prefixOrder_isWellOrder tree.block k
  exact ⟨n, (f.trans g).ordinal_type_le.trans h⟩

theorem gameRank_eq_delta : gameRank = delta := by
  rw [delta_eq]
  apply le_antisymm
  · exact Ordinal.iSup_le fun n => (levelRank_lt_block n).le.trans (Blocks.block_le_total tree.block n)
  · apply Blocks.total_le_of_prefixOrder_le
    intro k
    obtain ⟨n,h⟩ := prefix_le_levelRank k
    exact h.trans (Ordinal.le_iSup levelRank n)

/-- The recursive order formulation is a corollary of the rank theorem. -/
theorem zf_pto_dots : pto = delta := zf_pto_rank.trans gameRank_eq_delta

theorem delta_le_pto : delta ≤ pto := zf_pto_dots.ge
theorem pto_le_delta : pto ≤ delta := zf_pto_dots.le

end Dots
