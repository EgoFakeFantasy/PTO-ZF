import Dots.Coding.GraphCode
import Dots.Game.Closure
import Dots.SetTheory.Circle

/-! The arithmetic trace of `Graph.close` and its elimination inside a ZF model.
Only the stage and edge fields need arithmetic codes. The relation into which
we eliminate may use arbitrary set parameters of the model. -/
namespace Dots.Warshall

section Arithmetic
open Primrec Encodable

private def graph (g : Nat) : Nat × Edges := (decode g).getD (0, [])

private def run (x : Nat × Edges) (k : Nat) : Edges :=
  (List.range k).foldl (fun r m => Graph.select x.1 fun i j =>
    r.contains (i,j) || (r.contains (i,m) && r.contains (m,j))) x.2

def width (g : Nat) : Nat := (graph g).1
def raw (g : Nat) : Nat := encode (graph g).2

/-- Use the same width at every stage; only the number of pivots varies. -/
def stage (g k : Nat) : Nat := encode (run (graph g) k)

def edge (e i j : Nat) : Prop :=
  ((decode (α := Edges) e).getD []).contains (i,j) = true

private theorem graph_primrec : Primrec graph :=
  option_getD.comp Primrec.decode (const (0, []))

private theorem run_primrec : Primrec₂ run := by
  refine .mk <| list_foldl (h := fun (x : (Nat × Edges) × Nat) (rk : Edges × Nat) =>
    Graph.select x.1.1 fun i j =>
      rk.1.contains (i,j) || (rk.1.contains (i,rk.2) && rk.1.contains (rk.2,j)))
    (list_range.comp snd) (snd.comp fst) (.mk ?_)
  refine Graph.select_primrec (fst.comp (fst.comp fst)) (.mk ?_)
  have rk : Primrec (fun x : ((((Nat × Edges) × Nat) × Edges × Nat) × Nat) × Nat =>
      x.1.1.2) := snd.comp (fst.comp fst)
  exact Primrec.or.comp (list_contains.comp (fst.comp rk) ((snd.comp fst).pair snd))
    (Primrec.and.comp (list_contains.comp (fst.comp rk) ((snd.comp fst).pair (snd.comp rk)))
      (list_contains.comp (fst.comp rk) ((snd.comp rk).pair snd)))

theorem stage_primrec : Primrec₂ stage :=
  .mk (Primrec.encode.comp (run_primrec.comp (graph_primrec.comp fst) snd))

theorem edge_primrec : PrimrecPred fun x : Nat × Nat × Nat => edge x.1 x.2.1 x.2.2 :=
  Primrec.eq.comp (list_contains.comp
    (option_getD.comp (Primrec.decode.comp fst) (const ([] : Edges))) snd) (const true)

theorem raw_encode (n : Nat) (e : Edges) : raw (encode (n,e)) = encode e := by
  simp [raw, graph]

theorem edge_encode (e : Edges) (i j : Nat) : edge (encode e) i j ↔ (i,j) ∈ e := by
  simp [edge]

theorem stage_zero (g : Nat) : stage g 0 = raw g := rfl

/-- A first-order recursion law on numbers, valid even for unbounded raw edges. -/
theorem edge_succ (g k i j : Nat) :
    edge (stage g (k+1)) i j ↔ i < width g ∧ j < width g ∧
      (edge (stage g k) i j ∨ edge (stage g k) i k ∧ edge (stage g k) k j) := by
  simp only [stage, edge_encode, run, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil, Graph.mem_select, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem,
    width]

theorem stage_close (n : Nat) (e : Edges) :
    stage (encode (n,e)) n = encode (Graph.close n e) := by
  simp [stage, graph, run, Graph.close]

end Arithmetic

section Internal
open FFL FirstOrder SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  (S : V → V → V → Prop) (R : V → V → Prop) [ℒₛₑₜ-relation₃ S] [ℒₛₑₜ-relation R]

/-- On a bounded graph we need transitivity only at vertices and the recursion
law only up to the last pivot. The induction is internal, including when `n`
is nonstandard. -/
theorem stages_subset (n : V)
    (trans : ∀ i ∈ n, ∀ k ∈ n, ∀ j ∈ n, R i k → R k j → R i j)
    (base : ∀ i ∈ n, ∀ j ∈ n, S 0 i j → R i j)
    (step : ∀ k ∈ n, ∀ i ∈ n, ∀ j ∈ n,
      S (succ k) i j → S k i j ∨ S k i k ∧ S k k j) :
    ∀ k ∈ (ω : V), k ⊆ n → ∀ i ∈ n, ∀ j ∈ n, S k i j → R i j := by
  refine naturalNumber_induction (fun k => k ⊆ n → ∀ i ∈ n, ∀ j ∈ n, S k i j → R i j)
    (by definability) (fun _ => base) ?_
  intro k _ ih sub i hi j hj h
  have hk := sub _ (mem_succ_self k)
  have prev := ih (subset_trans (by simp) sub)
  rcases step k hk i hi j hj h with old | ⟨left, right⟩
  · exact prev i hi j hj old
  · exact trans i hi k hk j hj (prev i hi k hk left) (prev k hk j hj right)

/-- The first three inclusions are arithmetic transfer obligations. Neither
input nor output enters the induction formula; `R` need only be set-definable. -/
theorem elim {n : V} (hn : n ∈ (ω : V)) {input out : V → V → Prop}
    (base : ∀ i ∈ n, ∀ j ∈ n, S 0 i j → input i j)
    (step : ∀ k ∈ n, ∀ i ∈ n, ∀ j ∈ n,
      S (succ k) i j → S k i j ∨ S k i k ∧ S k k j)
    (final : ∀ i j, out i j → i ∈ n ∧ j ∈ n ∧ S n i j)
    (trans : ∀ i ∈ n, ∀ k ∈ n, ∀ j ∈ n, R i k → R k j → R i j)
    (init : ∀ i ∈ n, ∀ j ∈ n, input i j → R i j) :
    ∀ i j, out i j → R i j := by
  intro i j h
  obtain ⟨hi, hj, he⟩ := final i j h
  exact stages_subset S R n trans (fun x hx y hy e => init x hx y hy (base x hx y hy e))
    step n hn (subset_refl n) i hi j hj he

end Internal
end Dots.Warshall
