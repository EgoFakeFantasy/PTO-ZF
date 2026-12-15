import Dots.Lower.Table
import Dots.Coding.Warshall

/-! A two-pass certificate for the ink on a page. Only the stage relations
enter internal induction; the raw relations need not be definable. -/
namespace Dots.Table
open FFL FirstOrder SetTheory ZFOA Value

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (D : Table V)

/-- Once a definable stage relation is chosen, the remaining obligations
are first-order inclusions, independent of the valuation. -/
def Ink.Trace (n : V) (input out : V → V → Prop) : Prop :=
  ∃ S : V → V → V → Prop, (ℒₛₑₜ-relation₃ S) ∧
    (∀ i ∈ n, ∀ j ∈ n, S 0 i j → input i j) ∧
    (∀ k ∈ n, ∀ i ∈ n, ∀ j ∈ n, S (succ k) i j → S k i j ∨ S k i k ∧ S k k j) ∧
    (∀ i j, out i j → i ∈ n ∧ j ∈ n ∧ S n i j)

/-- The inputs mirror `Graph.saturate`: first close reflexive symmetric
glue, then close genuine arrows with a change of name at each end. -/
structure Ink (b : V) (glue arrow : V → V → Prop) : Prop where
  page : b ∈ D.pages
  width : D.width b ∈ (ω : V)
  same : Ink.Trace (D.width b) (fun i j => i = j ∨ glue i j ∨ glue j i) (D.same b)
  down : Ink.Trace (D.width b)
    (fun i j => ∃ x y, arrow x y ∧ D.same b i x ∧ D.same b y j) (D.down b)

variable {D} {b β : V} {glue arrow : V → V → Prop}

theorem Ink.val_on (h : D.Ink b glue arrow) (asg : Assigned (D.width b) β)
    (ok : ∀ i ∈ D.width b, Ok (β ‘ i) ∧ (D.dark b i → Dark (β ‘ i)))
    (hg : ∀ i ∈ D.width b, ∀ j ∈ D.width b, glue i j → β ‘ i = β ‘ j)
    (ha : ∀ i ∈ D.width b, ∀ j ∈ D.width b, arrow i j → Below (β ‘ i) (β ‘ j)) :
    D.Val b β := by
  obtain ⟨E, hE, base, step, last⟩ := h.same
  have eq : ∀ i j, D.same b i j → β ‘ i = β ‘ j := by
    have de : ℒₛₑₜ-relation (fun i j => β ‘ i = β ‘ j) := by definability_only
    refine Warshall.elim E (fun i j => β ‘ i = β ‘ j) h.width base step last
      (fun _ _ _ _ _ _ => Eq.trans) ?_
    rintro i hi j hj (rfl | g | g)
    · rfl
    · exact hg i hi j hj g
    · exact (hg j hj i hi g).symm
  refine ⟨h.page, asg, ok, eq, ?_⟩
  obtain ⟨A, hA, start, next, finish⟩ := h.down
  have da : ℒₛₑₜ-relation (fun i j => Below (β ‘ i) (β ‘ j)) := by definability_only
  refine Warshall.elim A (fun i j => Below (β ‘ i) (β ‘ j)) h.width start next finish ?_ ?_
  · exact fun _ _ k hk j hj left right => Below.trans left right (ok k hk).1 (ok j hj).1
  · rintro i _ j _ ⟨x, y, a, ix, yj⟩
    rw [eq i x ix, ← eq y j yj]
    exact ha x (last i x ix).2.1 y (last y j yj).1 a

theorem Ink.val (h : D.Ink b glue arrow) (asg : Assigned (D.width b) β)
    (ok : ∀ i ∈ D.width b, Ok (β ‘ i) ∧ (D.dark b i → Dark (β ‘ i)))
    (hg : ∀ i j, glue i j → β ‘ i = β ‘ j)
    (ha : ∀ i j, arrow i j → Below (β ‘ i) (β ‘ j)) : D.Val b β :=
  h.val_on asg ok (fun i _ j _ => hg i j) (fun i _ j _ => ha i j)

end Dots.Table
