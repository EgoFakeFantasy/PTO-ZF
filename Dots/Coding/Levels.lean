import Dots.History.HistoryLiteral
import Dots.Coding.ConeMinimum

namespace Dots
open FFL FirstOrder ZFOA ZFOA.History

/-- At a fixed external level, prove internal root accessibility for formulas
reading legal histories and one-step extension. No KB comparison is assumed. -/
def RootSafe (K : Histories) (n : Nat) : Prop :=
  ∀ (δ : Semisentence ℒₒᵣ 1) (S : Semisentence ℒₒᵣ 2),
    (∀ x : Nat, δ.Eval ![x] Empty.elim ↔ K.legal n (ConeCode.decode x)) →
    (∀ x p : Nat, S.Eval ![x,p] Empty.elim ↔ ConeCode.step x p) →
    ConeSyntax.Accessible S δ

/-- The finite arithmetic guard extracted at this level preserves the standard
block and turns its internal minimum principle into an actual ZF proof. -/
theorem blockCovers (K : Histories) (recK : K.Recursive) (n : Nat) (safe : RootSafe K n) :
    K.BlockCovers n := by
  obtain ⟨L, ok, dom, cmp, iso⟩ := K.exists_block_literal recK n
  obtain ⟨C, reads⟩ := ConeSyntax.exists_reads
  have laws := C.standard L (K.closed n) reads dom cmp
  have acc := safe L.δ C.step (fun x => Iff.of_eq (congrFun dom x)) reads.step
  obtain ⟨Γ, hΓ, hm⟩ := (ConeSyntax.minimum laws acc).finite
  exact K.blockCovers_of_guard ok iso _ (GuardedMinimum.standard hΓ) (L.guardedMinimum Γ hm)

end Dots
