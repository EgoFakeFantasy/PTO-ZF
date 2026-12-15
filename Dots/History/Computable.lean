module

public import Dots.History.History
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.RE

@[expose] public section

namespace ZFOA.History

/-- The comparison is decided at the first differing entry, or where `t` ends. -/
theorem KB_iff_exists_lt (s t : List Nat) :
    KB s t ↔ ∃ i < s.length, t.take i = s.take i ∧
      (t.length = i ∨ s.getD i 0 < t.getD i 0) := by
  unfold KB
  induction s generalizing t with
  | nil => simp
  | cons a s ih =>
    cases t with
    | nil => exact ⟨fun _ => ⟨0, Nat.zero_lt_succ _, rfl, Or.inl rfl⟩, fun _ => .nil⟩
    | cons b t =>
      by_cases h : b = a <;>
        simp [List.cons_lex_cons_iff, Nat.exists_lt_succ_left, h, ih, gt_iff_lt]

open Primrec in
theorem KB_primrec : PrimrecPred (fun p : List Nat × List Nat => KB p.1 p.2) := by
  have step : PrimrecRel (fun (i : Nat) (p : List Nat × List Nat) =>
      p.2.take i = p.1.take i ∧ (p.2.length = i ∨ p.1.getD i 0 < p.2.getD i 0)) := by
    apply PrimrecPred.and
    · exact Primrec.eq.comp (list_take.comp fst (snd.comp snd))
        (list_take.comp fst (fst.comp snd))
    · exact (Primrec.eq.comp (list_length.comp (snd.comp snd)) fst).or
        (nat_lt.comp ((list_getD 0).comp (fst.comp snd) fst)
          ((list_getD 0).comp (snd.comp snd) fst))
  refine (step.exists_mem_list.comp (list_range.comp (list_length.comp fst)) Primrec.id).of_eq ?_
  intro p
  simp only [id_eq, List.mem_range, KB_iff_exists_lt]

/-- Compare levels first, then histories within a level. -/
def levelKB (x y : Nat × List Nat) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ KB x.2 y.2)

open Primrec in
theorem levelKB_primrec : PrimrecPred (fun p : (Nat × List Nat) × (Nat × List Nat) =>
    levelKB p.1 p.2) := by
  unfold levelKB
  apply PrimrecPred.or
  · exact nat_lt.comp (fst.comp fst) (fst.comp snd)
  · exact (Primrec.eq.comp (fst.comp fst) (fst.comp snd)).and
      (KB_primrec.comp ((snd.comp fst).pair (snd.comp snd)))

section
variable {α β : Type} [Primcodable α] [Primcodable β]

private theorem precomp {P : β → Prop} {f : α → β} (hP : ComputablePred P)
    (hf : Primrec f) : ComputablePred fun x => P (f x) := by
  classical
  exact (hP.decide.comp hf.to_comp).computablePred

private theorem conj {P Q : α → Prop} (hP : ComputablePred P) (hQ : ComputablePred Q) :
    ComputablePred fun x => P x ∧ Q x := by
  classical
  apply Computable.computablePred
  exact (Primrec.and.to_comp.comp hP.decide hQ.decide).of_eq fun x => (Bool.decide_and _ _).symm

private theorem guard {H : α → Prop} {R : α × α → Prop}
    (hH : ComputablePred H) (hR : PrimrecPred R) :
    ComputablePred (fun p : α × α => H p.1 ∧ H p.2 ∧ R p) :=
  conj (precomp hH Primrec.fst) (conj (precomp hH Primrec.snd) hR.computablePred)

end

theorem guarded_KB_computable {H : List Nat → Prop} (hH : ComputablePred H) :
    ComputablePred (fun p : List Nat × List Nat => H p.1 ∧ H p.2 ∧ KB p.1 p.2) :=
  guard hH KB_primrec

open Denumerable

theorem coded_domain_computable {α : Type} [Denumerable α] {H : α → Prop}
    (hH : ComputablePred H) : ComputablePred (fun n => H (ofNat α n)) :=
  precomp hH (Primrec.ofNat α)

theorem coded_relation_computable {α : Type} [Denumerable α] {R : α × α → Prop}
    (hR : ComputablePred R) : ComputablePred (fun p : Nat × Nat =>
      R (ofNat α p.1, ofNat α p.2)) :=
  precomp hR (((Primrec.ofNat α).comp Primrec.fst).pair ((Primrec.ofNat α).comp Primrec.snd))

end ZFOA.History
