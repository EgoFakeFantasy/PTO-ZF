import Dots.Graph
import Mathlib.Logic.Relation

/-! Correctness of the finite closure algorithms, including the requirement that
strict paths use at least one arrow. -/
namespace Dots.Graph
open Relation

variable {n i j k l : Nat} {e glue arrows : Edges}

theorem mem_select {p : Nat → Nat → Bool} :
    (i,j) ∈ select n p ↔ i < n ∧ j < n ∧ p i j = true := by
  simp [select]

private theorem select_bounds {p : Nat → Nat → Bool} (h : (i,j) ∈ select n p) :
    i < n ∧ j < n := ⟨(mem_select.mp h).1, (mem_select.mp h).2.1⟩

private def advance (n : Nat) (r : Edges) (k : Nat) : Edges :=
  select n fun i j => r.contains (i,j) || (r.contains (i,k) && r.contains (k,j))

/-- After processing `m` pivots, one can compose at any slot below `m`. -/
private structure Invariant (n : Nat) (e : Edges) (m : Nat) (r : Edges) : Prop where
  bounds : ∀ {x y}, (x,y) ∈ r → x < n ∧ y < n
  incl : ∀ {x y}, (x,y) ∈ e → (x,y) ∈ r
  sound : ∀ {x y}, (x,y) ∈ r → TransGen (fun a b => (a,b) ∈ e) x y
  compose : ∀ {x y z}, y < m → (x,y) ∈ r → (y,z) ∈ r → (x,z) ∈ r

private theorem Invariant.next {m : Nat} {r : Edges} (inv : Invariant n e m r) :
    Invariant n e (m+1) (advance n r m) := by
  have step {x y} : (x,y) ∈ advance n r m ↔
      (x,y) ∈ r ∨ (x,m) ∈ r ∧ (m,y) ∈ r := by
    simp only [advance, mem_select, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem]
    refine ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
    · exact h.elim (fun a => (inv.bounds a).1) (fun a => (inv.bounds a.1).1)
    · exact h.elim (fun a => (inv.bounds a).2) (fun a => (inv.bounds a.2).2)
  constructor
  · exact select_bounds
  · exact fun h => step.mpr (.inl (inv.incl h))
  · intro x y h
    rcases step.mp h with h | ⟨a,b⟩
    · exact inv.sound h
    · exact (inv.sound a).trans (inv.sound b)
  · intro x y z hy a b
    apply step.mpr
    rw [step] at a b
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with h | rfl
    · rcases a with a | ⟨a,c⟩ <;> rcases b with b | ⟨d,b⟩
      · exact .inl (inv.compose h a b)
      · exact .inr ⟨inv.compose h a d, b⟩
      · exact .inr ⟨a, inv.compose h c b⟩
      · exact .inr ⟨a,b⟩
    · exact .inr ⟨a.elim id And.left, b.elim id And.right⟩

private theorem invariant (hb : ∀ {x y}, (x,y) ∈ e → x < n ∧ y < n) (m : Nat) :
    Invariant n e m ((List.range m).foldl (advance n) e) := by
  induction m with
  | zero => exact ⟨hb, fun h => h, fun h => .single h, fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    exact ih.next

theorem close_bounds (hb : ∀ {x y}, (x,y) ∈ e → x < n ∧ y < n) :
    (i,j) ∈ close n e → i < n ∧ j < n := (invariant hb n).bounds

theorem mem_close (hb : ∀ {x y}, (x,y) ∈ e → x < n ∧ y < n) :
    (i,j) ∈ close n e ↔ TransGen (fun x y => (x,y) ∈ e) i j := by
  have inv : Invariant n e n (close n e) := invariant hb n
  have : IsTrans Nat (fun x y => (x,y) ∈ close n e) :=
    ⟨fun _ _ _ a b => inv.compose (inv.bounds a).2 a b⟩
  exact ⟨inv.sound, transGen_minimal (fun _ _ => inv.incl) i j⟩

theorem same_bounds (h : (i,j) ∈ (saturate n glue arrows).same) :
    i < n ∧ j < n := close_bounds select_bounds h

theorem down_bounds (h : (i,j) ∈ (saturate n glue arrows).down) :
    i < n ∧ j < n := close_bounds select_bounds h

theorem same_iff : (i,j) ∈ (saturate n glue arrows).same ↔
    TransGen (fun x y => x < n ∧ y < n ∧ (x = y ∨ (x,y) ∈ glue ∨ (y,x) ∈ glue)) i j := by
  simp only [saturate, mem_close select_bounds, mem_select, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem, or_assoc]

theorem down_iff : (i,j) ∈ (saturate n glue arrows).down ↔
    TransGen (fun a b => a < n ∧ b < n ∧ ∃ x y, (x,y) ∈ arrows ∧
      (a,x) ∈ (saturate n glue arrows).same ∧ (y,b) ∈ (saturate n glue arrows).same) i j := by
  simp only [saturate, mem_close select_bounds, mem_select, List.any_eq_true, Prod.exists,
    Bool.and_eq_true, List.contains_iff_mem]

theorem same_refl (hi : i < n) : (i,i) ∈ (saturate n glue arrows).same :=
  same_iff.mpr (.single ⟨hi, hi, .inl rfl⟩)

theorem same_symm (h : (i,j) ∈ (saturate n glue arrows).same) :
    (j,i) ∈ (saturate n glue arrows).same := by
  rw [same_iff] at h ⊢
  refine transGen_swap.mp (TransGen.mono ?_ i j h)
  exact fun _ _ h => ⟨h.2.1, h.1, h.2.2.imp Eq.symm Or.symm⟩

theorem same_trans (a : (i,j) ∈ (saturate n glue arrows).same)
    (b : (j,k) ∈ (saturate n glue arrows).same) : (i,k) ∈ (saturate n glue arrows).same :=
  same_iff.mpr ((same_iff.mp a).trans (same_iff.mp b))

theorem down_trans (a : (i,j) ∈ (saturate n glue arrows).down)
    (b : (j,k) ∈ (saturate n glue arrows).down) : (i,k) ∈ (saturate n glue arrows).down :=
  down_iff.mpr ((down_iff.mp a).trans (down_iff.mp b))

theorem same_down_same (a : (i,j) ∈ (saturate n glue arrows).same)
    (h : (j,k) ∈ (saturate n glue arrows).down) (b : (k,l) ∈ (saturate n glue arrows).same) :
    (i,l) ∈ (saturate n glue arrows).down := by
  rw [down_iff] at h
  induction h using TransGen.trans_induction_on generalizing i l with
  | single h =>
    obtain ⟨_, _, x, y, hxy, hx, hy⟩ := h
    exact down_iff.mpr (.single ⟨(same_bounds a).1, (same_bounds b).2, x, y, hxy,
      same_trans a hx, same_trans hy b⟩)
  | trans h _ ih₁ ih₂ =>
    have hm := same_refl (glue := glue) (arrows := arrows) (down_bounds (down_iff.mpr h)).2
    exact down_trans (ih₁ a hm) (ih₂ hm b)

theorem same_of_glue (hi : i < n) (hj : j < n) (h : (i,j) ∈ glue) :
    (i,j) ∈ (saturate n glue arrows).same :=
  same_iff.mpr (.single ⟨hi, hj, .inr (.inl h)⟩)

theorem down_of_arrow (hi : i < n) (hj : j < n) (h : (i,j) ∈ arrows) :
    (i,j) ∈ (saturate n glue arrows).down :=
  down_iff.mpr (.single ⟨hi, hj, i, j, h, same_refl hi, same_refl hj⟩)

theorem same_elim {E : Nat → Nat → Prop} (he : Equivalence E) (hg : ∀ {x y}, (x,y) ∈ glue → E x y)
    (h : (i,j) ∈ (saturate n glue arrows).same) : E i j := by
  have : IsTrans Nat E := ⟨fun _ _ _ => he.trans⟩
  refine transGen_minimal ?_ i j (same_iff.mp h)
  rintro x y ⟨_, _, rfl | hxy | hyx⟩
  · exact he.refl _
  · exact hg hxy
  · exact he.symm (hg hyx)

end Dots.Graph
