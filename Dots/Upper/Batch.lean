import Dots.Game.Transport
import Dots.Game.Shape

/-! A batch appends a chain of births together with their pre-birth pages.
Every nonempty prefix is saturated, even when the initial page is not. -/
namespace Dots.State

variable {a : State} {n i j k w u : Nat} {x : Option Nat}

theorem batch_past_length (a : State) (n : Nat) (x : Option Nat) (k : Nat) :
    (a.batch n x k).past.length = a.past.length + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [batch, push, List.length_append, List.length_singleton, ih, Nat.add_assoc]

theorem batch_q (a : State) (n : Nat) (x : Option Nat) (k : Nat) :
    (a.batch n x k).now.q = a.now.q := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem batch_pin (a : State) (n : Nat) (x : Option Nat) (k : Nat) :
    (a.batch n x k).now.pin = a.now.pin := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem batch_prefix (a : State) (n : Nat) (x : Option Nat) (h : j ≤ k) :
    List.IsPrefix (a.batch n x j).past (a.batch n x k).past ∧
    List.IsPrefix (a.batch n x j).now.dots (a.batch n x k).now.dots := by
  induction h with
  | refl => exact ⟨List.prefix_rfl, List.prefix_rfl⟩
  | step _ ih => exact ⟨List.prefix_append_of_prefix ih.1, List.prefix_append_of_prefix ih.2⟩

theorem batch_past_prefix (a : State) (n : Nat) (x : Option Nat) (k : Nat) :
    List.IsPrefix a.past (a.batch n x k).past := (batch_prefix a n x (Nat.zero_le k)).1

theorem batch_dots_prefix (a : State) (n : Nat) (x : Option Nat) (k : Nat) :
    List.IsPrefix a.now.dots (a.batch n x k).now.dots := (batch_prefix a n x (Nat.zero_le k)).2

private theorem agree {α : Type} {l r : List α} (h : List.IsPrefix l r)
    (hi : i < l.length) : r[i]? = l[i]? := by
  obtain ⟨_,rfl⟩ := h
  exact List.getElem?_append_left hi

theorem batch_dot_agree (n : Nat) (x : Option Nat) (h : j ≤ k) (hi : i < a.now.width+j) :
    (a.batch n x k).now.dots[i]? = (a.batch n x j).now.dots[i]? :=
  agree (batch_prefix a n x h).2 (show i < (a.batch n x j).now.width by rwa [batch_width])

theorem batch_past_agree (n : Nat) (x : Option Nat) (h : j ≤ k) (hi : i < a.past.length+j) :
    (a.batch n x k).past[i]? = (a.batch n x j).past[i]? :=
  agree (batch_prefix a n x h).1 (by rwa [batch_past_length])

theorem batch_past (a : State) (n : Nat) (x : Option Nat) (hj : j < k) :
    (a.batch n x k).past[a.past.length+j]? = some (a.batch n x j).now := by
  refine (batch_past_agree n x (Nat.succ_le_of_lt hj) ?_).trans ?_
  · exact Nat.lt_succ_self _
  rw [← batch_past_length a n x j]
  exact List.getElem?_concat_length

theorem batch_dot (a : State) (n : Nat) (x : Option Nat) (hj : j < k) :
    (a.batch n x k).now.dots[a.now.width+j]? = some ⟨x.isNone, a.past.length+j, 0, n⟩ := by
  refine (batch_dot_agree n x (Nat.succ_le_of_lt hj) ?_).trans ?_
  · exact Nat.lt_succ_self _
  rw [← batch_width a n x j, ← batch_past_length a n x j]
  cases x <;> cases j <;> exact List.getElem?_concat_length

private theorem batch_pos_sound (hk : 0 < k) : (a.batch n x k).now.Sound := by
  cases k with
  | zero => contradiction
  | succ k => exact push_sound _ _ _

/-- A strict arrow on any nonempty prefix persists through the batch. -/
theorem batch_down (hj : 0 < j) (hjk : j ≤ k)
    (h : (i,w) ∈ (a.batch n x j).now.graph.down) : (i,w) ∈ (a.batch n x k).now.graph.down := by
  induction hjk with
  | refl => exact h
  | @step l hl ih =>
    rw [batch]
    rw [← Nat.zero_add i, ← Nat.zero_add w]
    exact (push_map (batch_pos_sound (hj.trans_le hl)) n _).down ih

private theorem push_black (n : Nat) (hi : i < a.now.width) :
    (i,a.now.width) ∈ (a.push n none).now.graph.down := by
  apply Graph.down_of_arrow (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self _)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

private theorem push_white (n : Nat) (hi : i < a.now.width) :
    (i,a.now.width) ∈ (a.push n (some i)).now.graph.down := by
  apply Graph.down_of_arrow (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self _)
  exact List.mem_append_right _ List.mem_cons_self

theorem batch_black (n : Nat) (hi : i < a.now.width+j) (hj : j < k) :
    (i,a.now.width+j) ∈ (a.batch n none k).now.graph.down := by
  apply batch_down (Nat.succ_pos j) hj
  rw [batch, ← batch_width a n none j]
  rw [← batch_width a n none j] at hi
  simpa using push_black n hi

private theorem batch_white_step (a : State) (n u j : Nat) :
    a.batch n (some u) (j+2) = (a.batch n (some u) (j+1)).push n (some (a.now.width+j)) := by
  rw [batch]
  simp [batch_width, ← Nat.add_assoc]

private theorem batch_next (a : State) (n : Nat) (x : Option Nat) (hj : j+1 < k) :
    (a.now.width+j,a.now.width+(j+1)) ∈ (a.batch n x k).now.graph.down := by
  cases x with
  | none => exact batch_black n (Nat.lt_succ_self _) hj
  | some u =>
    apply batch_down (Nat.succ_pos (j+1)) hj
    rw [batch_white_step, ← batch_width a n (some u) (j+1)]
    apply push_white
    rw [batch_width]; exact Nat.lt_succ_self _

theorem batch_chain (a : State) (n : Nat) (x : Option Nat) (hi : i < j) (hj : j < k) :
    (a.now.width+i,a.now.width+j) ∈ (a.batch n x k).now.graph.down := by
  change i+1 ≤ j at hi
  induction hi with
  | refl => exact batch_next a n x hj
  | @step l _ ih =>
    exact (batch_pos_sound (Nat.zero_lt_of_lt hj)).down_trans
      (ih (Nat.lt_of_succ_lt hj)) (batch_next a n x hj)

theorem batch_white_lower (n : Nat) (hu : u < a.now.width) (hj : j < k) :
    (u,a.now.width+j) ∈ (a.batch n (some u) k).now.graph.down := by
  have hk := Nat.zero_lt_of_lt hj
  have first : (u,a.now.width) ∈ (a.batch n (some u) k).now.graph.down :=
    batch_down (Nat.succ_pos 0) hk (push_white n hu)
  cases j with
  | zero => exact first
  | succ j => exact (batch_pos_sound hk).down_trans first (batch_chain a n _ (Nat.succ_pos j) hj)

private theorem push_white_upper (n : Nat) {z : Dot} (hw : a.now.dots[w]? = some z)
    (hb : z.black = true) (h : (u,w) ∈ a.now.graph.down) :
    (a.now.width,w) ∈ (a.push n (some u)).now.graph.down := by
  have hw' : w < a.now.width := (List.getElem?_eq_some_iff.mp hw).choose
  apply Graph.down_of_arrow (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hw')
  refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w,?_,rfl⟩))
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hw',by simp [hw,hb,h]⟩

theorem batch_white_upper (n : Nat) {z : Dot} (hw : a.now.dots[w]? = some z)
    (hb : z.black = true) (h : (u,w) ∈ a.now.graph.down) (hj : j < k) :
    (a.now.width+j,w) ∈ (a.batch n (some u) k).now.graph.down := by
  apply batch_down (Nat.succ_pos j) hj
  clear hj
  induction j with
  | zero => exact push_white_upper n hw hb h
  | succ j ih =>
    rw [batch_white_step, ← batch_width a n (some u) (j+1)]
    refine push_white_upper n ?_ hb ih
    exact (agree (batch_dots_prefix a n (some u) (j+1)) (List.getElem?_eq_some_iff.mp hw).choose).trans hw

end Dots.State
