import Dots.Ordinal.Numerals
import Dots.Ordinal.Pairing
import Dots.Ordinal.Translation

namespace ZFOA

open FFL FirstOrder SetTheory GraphSyntax

/-- Fix the arithmetic graphs once, independently of the source presentation. -/
def graphs : ArithmeticGraphs := ⟨zero, one, add, mul⟩

def translate : Literal → OrderFormula := graphs.translate

namespace Standard

private abbrev U := Universe.{0}
private noncomputable abbrev num := Universe.ofNat.{0}
private noncomputable abbrev I := Universe.omega.{0}

private theorem mem_segment (x : U) (n : Nat) :
    x ∈ num n ↔ ∃ i, i < n ∧ num i = x := by
  constructor
  · induction n with
    | zero => exact fun h => (Universe.mem_empty_iff h).elim
    | succ n ih =>
      intro h
      rcases Universe.mem_insert_iff.mp h with rfl | h
      · exact ⟨n, Nat.lt_succ_self _, rfl⟩
      · obtain ⟨i, hi, e⟩ := ih h
        exact ⟨i, Nat.lt_succ_of_lt hi, e⟩
  · rintro ⟨i, hi, rfl⟩
    exact (nat_lt i n).mpr hi

/-- The graph of `g` on [0,a], as a single internal set. -/
private theorem tabulate (a b : Nat) (g : Nat → Nat) :
    ∃ f, TraceDomain I (num a) (num b) f ∧ ∀ i ≤ a, Value f (num i) (num (g i)) := by
  let xs (i : Fin (a+1)) := num i.val
  let ys (i : Fin (a+1)) := num (g i.val)
  refine ⟨graph xs ys, ⟨nat_mem a, nat_mem b, ⟨num (a+1), (succ_iff a _).mpr rfl,
    graph_pairs xs ys, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x
    rw [mem_segment]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, (graph_value xs ys _ _).mpr ⟨⟨i, hi⟩, rfl, rfl⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨i, rfl, _⟩ := (graph_value xs ys _ _).mp hy
      exact ⟨i, i.isLt, rfl⟩
  · rintro x y z ⟨hy, hz⟩
    obtain ⟨i, rfl, rfl⟩ := (graph_value xs ys _ _).mp hy
    obtain ⟨j, he, rfl⟩ := (graph_value xs ys _ _).mp hz
    exact congrArg ys (Fin.ext (nat_inj he.symm))
  · intro x y h
    obtain ⟨i, _, rfl⟩ := (graph_value xs ys _ _).mp h
    exact nat_mem _
  · intro i hi
    exact (graph_value xs ys _ _).mpr ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl, rfl⟩

/-- Shared verification of addition and multiplication. The forward direction
uses the domain and functionality of an arbitrary purported trace. -/
private theorem trace_iff (a b : Nat) (z : U) (g : Nat → Nat) (step : U → U → Prop)
    (law : ∀ i y, step (num (g i)) y ↔ y = num (g (i+1))) :
    (z ∈ I ∧ ∃ f, (TraceDomain I (num a) (num b) f ∧ Value f (num 0) (num (g 0)) ∧
      ∀ i ∈ num a, ∃ j, Succ i j ∧ ∀ d e, (Value f i d ∧ Value f j e) → step d e) ∧
      Value f (num a) z) ↔ z = num (g a) := by
  constructor
  · rintro ⟨_, f, ⟨⟨_, _, ⟨D, hd, _, domain, unique⟩, _⟩, base, next⟩, hz⟩
    rw [(succ_iff a _).mp hd] at domain
    have values (i : Nat) (hi : i ≤ a) : Value f (num i) (num (g i)) := by
      induction i with
      | zero => exact base
      | succ i ih =>
        obtain ⟨j, hj, go⟩ := next (num i) ((nat_lt i a).mpr hi)
        rw [(succ_iff i _).mp hj] at go
        obtain ⟨e, he⟩ := (domain (num (i+1))).mp
          ((nat_lt _ _).mpr (Nat.succ_lt_succ hi))
        have eq := (law i e).mp (go _ _ ⟨ih (Nat.le_of_succ_le hi), he⟩)
        exact eq ▸ he
    exact unique _ _ _ ⟨hz, values a le_rfl⟩
  · rintro rfl
    obtain ⟨f, ht, val⟩ := tabulate a b g
    refine ⟨nat_mem _, f, ⟨ht, val 0 (Nat.zero_le _), ?_⟩, val _ le_rfl⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := (mem_segment x a).mp hx
    refine ⟨_, (succ_iff i _).mpr rfl, ?_⟩
    obtain ⟨_, _, ⟨_, _, _, _, unique⟩, _⟩ := ht
    rintro d e ⟨hd, he⟩
    rw [unique _ _ _ ⟨hd, val i hi.le⟩, unique _ _ _ ⟨he, val (i+1) hi⟩]
    exact (law i _).mpr rfl

theorem adds_iff (a b : Nat) (z : U) : Adds (num a) (num b) z I ↔ z = num (a+b) := by
  have h := trace_iff a b z (fun i => i + b) Succ (by
    intro i y
    rw [Nat.succ_add, succ_iff])
  simpa only [Adds, AddTrace, zero_iff, exists_eq_left, Nat.zero_add] using h

theorem correct : graphs.Correct I num := by
  refine ⟨nat_mem, fun x => (mem_nat x).mp, nat_inj, nat_lt, ?_, ?_, ?_, ?_⟩
  · intro z
    exact (eval_zero _ _).trans (zero_iff z)
  · intro z
    rw [graphs, eval_one]
    simp only [zero_iff, exists_eq_left, succ_iff]
    exact ⟨And.right, fun e => ⟨e.symm ▸ nat_mem 1, e⟩⟩
  · intro a b z
    exact (eval_add _ _ _ _).trans (adds_iff a b z)
  · intro a b z
    refine (eval_mul _ _ _ _).trans ?_
    have h := trace_iff a b z (fun i => i * b) (fun d e => Adds d (num b) e I) (by
      intro i y
      rw [Nat.succ_mul, adds_iff])
    simpa only [MulTrace, zero_iff, exists_eq_left, Nat.zero_mul] using h

/-- Every external subset of the source domain, not just a definable one,
is represented in the concrete ZF model. No soundness axiom is required. -/
theorem wellFounded (L : Literal) (proof : 𝗭𝗙 ⊢ (translate L).minimum) : WellFounded L.rel := by
  have hw := ((translate L).models_minimum U).mp (models_of_provable Universe.models_zf proof)
  apply WellFounded.wellFounded_iff_has_min.mpr
  rintro S ⟨x, hx⟩
  let code (i : S) := num i.val.val
  have domain : ∀ z ∈ Universe.mkFun code, z ∈ I ∧ (translate L).domain.Eval ![z,I] Empty.elim := by
    intro z hz
    obtain ⟨i, rfl⟩ := Universe.mem_mkFun.mp hz
    exact ⟨nat_mem _, (correct.eval_domain L _).mpr i.val.property⟩
  obtain ⟨z, hz, least⟩ := hw I omega_domain _ domain
    ⟨code ⟨x,hx⟩, Universe.mem_mkFun.mpr ⟨_,rfl⟩⟩
  obtain ⟨m, rfl⟩ := Universe.mem_mkFun.mp hz
  refine ⟨m.val, m.property, ?_⟩
  intro y hy e
  exact least _ (Universe.mem_mkFun.mpr ⟨⟨y, hy⟩, rfl⟩)
    ((correct.eval_lt L y.val m.val.val).mpr e)

theorem sound (L : Literal) (ok : Admissible L) (proof : 𝗭𝗙 ⊢ (translate L).minimum) :
    IsWellOrder _ L.rel := by
  let _ := ok.linear
  exact { wf := wellFounded L proof }

end Standard
end ZFOA
