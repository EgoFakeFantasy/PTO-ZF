import Dots.Generic.Kripke
import Mathlib.Data.Nat.Find

namespace Dots.Frame

variable {F : Frame} {Good : Nat → F.Site → Prop} {α : Type}
  {P : Nat → F.Pred α} {r s k : Nat} {a : F.Site} {x : α → F.Obj a}

/-- A lower successful challenge costs one callback and strictly decreases
our candidate, so the shared reserve is independent of the initial witness. -/
theorem Squares.minimum (B : F.Squares Good) (h : ∀ i, F.Stable s (P i))
    (hs : s + 1 ≤ r) (ha : Good (r + 1) a) (hk : P k a x) :
    ∃ (b : F.Site) (l : F.Obj a → F.Obj b), F.Move r l ∧ Good r b ∧
      ∃ j ≤ k, P j b (l ∘ x) ∧ ∀ i < j, F.neg s (P i) b (l ∘ x) := by
  classical
  let Can (i : Nat) := ∃ (b : F.Site) (l : F.Obj a → F.Obj b) (m : Nat),
    i ≤ m ∧ B.Ready r s m l ∧ P i b (l ∘ x)
  have start : Can k := by
    obtain ⟨b, l, hl⟩ := B.pay k hs ha
    exact ⟨b, l, k, le_rfl, hl, (h k).weaken (Nat.le_of_succ_le hs) (B.left hl) hk⟩
  have hex : ∃ i, Can i := ⟨k, start⟩
  obtain ⟨b, l, m, hm, hl, hp⟩ := Nat.find_spec hex
  refine ⟨b, l, B.left hl, B.good hl, Nat.find hex, Nat.find_min' hex start, hp, ?_⟩
  intro i hi c f hf hi'
  apply Nat.find_min hex hi
  cases m with
  | zero => exact (Nat.not_lt_zero i (Nat.lt_of_lt_of_le hi hm)).elim
  | succ m =>
    obtain ⟨d, l', g, hl', hg, e⟩ := B.pop hl hf
    have him : i ≤ m := Nat.le_of_succ_le_succ (Nat.lt_of_lt_of_le hi hm)
    exact ⟨d, l', m, him, hl', (h i).transport hg (fun t => congrFun e (x t)) hi'⟩

end Dots.Frame
