module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Sigma.Lex
public import Mathlib.SetTheory.Ordinal.Basic

@[expose] public section

namespace ZFOA.Blocks

variable {X : Nat → Type} (r : ∀ n, X n → X n → Prop)

/-- The ordered sum of all blocks, in increasing order of their indices. -/
def total : (Σ n, X n) → (Σ n, X n) → Prop := Sigma.Lex (· < ·) r

/-- The ordered sum of the first `k` blocks. -/
def prefixOrder (k : Nat) : (Σ i : Fin k, X i.val) → (Σ i : Fin k, X i.val) → Prop :=
  Sigma.Lex (· < ·) (fun i => r i.val)

private theorem lex_isWellOrder {ι : Type} [LT ι] [IsWellOrder ι (· < ·)] {Y : ι → Type}
    (s : ∀ i, Y i → Y i → Prop) [∀ i, IsWellOrder _ (s i)] :
    IsWellOrder _ (Sigma.Lex (· < ·) s) where
  wf := by
    have hw : WellFounded (PSigma.Lex (· < ·) s) :=
      WellFounded.psigma_lex IsWellOrder.wf fun _ => IsWellOrder.wf
    refine (hw.onFun (f := fun x : Σ i, Y i => ⟨x.1, x.2⟩)).mono ?_
    rintro _ _ (⟨a, b, h⟩ | ⟨a, b, h⟩)
    · exact PSigma.Lex.left _ _ h
    · exact PSigma.Lex.right _ h

variable [∀ n, IsWellOrder _ (r n)]

instance total_isWellOrder : IsWellOrder _ (total r) := lex_isWellOrder r

instance prefixOrder_isWellOrder (k : Nat) : IsWellOrder _ (prefixOrder r k) :=
  lex_isWellOrder (fun i : Fin k => r i.val)

theorem block_le_total (n : Nat) : Ordinal.type (r n) ≤ Ordinal.type (total r) := by
  apply (RelEmbedding.ofMonotone (Sigma.mk n) ?_).ordinal_type_le
  exact fun _ _ h => Sigma.Lex.right _ _ h

/-- Forgetting the `Fin` bound identifies each prefix with an initial segment. -/
def prefixInitial (k : Nat) : InitialSeg (prefixOrder r k) (total r) where
  toRelEmbedding := RelEmbedding.ofMonotone (fun x => ⟨x.1.val, x.2⟩) (by
    rintro _ _ (⟨a, b, h⟩ | ⟨a, b, h⟩)
    · exact Sigma.Lex.left _ _ h
    · exact Sigma.Lex.right _ _ h)
  mem_range_of_rel' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    change Sigma.Lex (· < ·) r ⟨j, y⟩ ⟨i.val, x⟩ at h
    have hj : j ≤ i.val := by
      rcases Sigma.lex_iff.mp h with h | ⟨h, _⟩
      · exact Nat.le_of_lt h
      · exact Nat.le_of_eq h
    exact ⟨⟨⟨j, lt_of_le_of_lt hj i.isLt⟩, y⟩, rfl⟩

/-- Every point, together with all its predecessors, lies in a finite prefix. -/
theorem total_le_of_prefixOrder_le {δ : Ordinal} (h : ∀ k, Ordinal.type (prefixOrder r k) ≤ δ) :
    Ordinal.type (total r) ≤ δ := by
  by_contra! hlt
  obtain ⟨⟨n, x⟩, rfl⟩ := Ordinal.typein_surj (total r) hlt
  let a : Σ i : Fin (n + 1), X i.val := ⟨⟨n, Nat.lt_succ_self n⟩, x⟩
  have he := Ordinal.typein_apply (prefixInitial r (n + 1)) a
  exact (he.trans_lt (Ordinal.typein_lt_type _ a)).not_ge (h (n + 1))

end ZFOA.Blocks
