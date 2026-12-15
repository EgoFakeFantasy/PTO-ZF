import Dots.Game

/-! Successful moves and the layout of immutable bookmarks. No properties of
saturation or of the arrows are needed for the layout invariant. -/
namespace Dots

variable {n i t k : Nat} {a b : State} {x : Option Nat}

theorem Step.cases (h : Step n b a) :
    (∃ i, a.descend n i = some b) ∨ (∃ x k, a.write n x k = some b) ∨
    (∃ i t, a.fold i t = some b) := by
  obtain ⟨c,h⟩ := h
  unfold step at h
  dsimp only at h
  split at h
  · exact .inl ⟨_,h⟩
  split at h
  · exact .inr (.inl ⟨_,_,h⟩)
  · exact .inr (.inr ⟨_,_,h⟩)

theorem State.descend_spec (h : a.descend n i = some b) :
    i < a.now.width ∧ (a.now.pin.all fun j => a.now.graph.down.contains (i,j)) = true ∧
    b = a.control n (some i) := by
  simp [descend, guard, Option.bind_eq_some_iff] at h
  exact ⟨h.1,h.2.1,h.2.2.symm⟩

theorem State.write_spec (h : a.write n x k = some b) :
    0 < a.now.q ∧ (x.all fun i => decide (i < a.now.width)) = true ∧
    b = (a.control (a.now.q-1) a.now.pin).batch n x (k+1) := by
  simp [write, guard, Option.bind_eq_some_iff] at h
  exact ⟨Nat.pos_of_ne_zero h.1,h.2.1,h.2.2.symm⟩

theorem State.fold_spec (h : a.fold i t = some b) :
    ∃ key mark r pivot, a.now.dots[i]? = some key ∧ a.now.dots[t]? = some mark ∧
      a.past[mark.tick]? = some r ∧ r.dots[i-key.off]? = some pivot ∧
      key.off ≤ i ∧ pivot.off = 0 ∧
      a.now.graph.same.contains (i,mark.off+(i-key.off)) = true ∧
      0 < min a.now.q (min key.bound r.q) ∧
      b = ⟨a.past, r.paste a.now key.off mark.off (i-key.off)
        (min a.now.q (min key.bound r.q) - 1)⟩ := by
  simp [fold, Option.bind_eq_some_iff, guard] at h
  obtain ⟨key,hk,mark,hm,r,hr,pivot,hp,h⟩ := h
  refine ⟨key,mark,r,pivot,hk,hm,hr,hp,?_⟩
  simpa [eq_comm, and_assoc, Nat.pos_iff_ne_zero] using h

/-- Within the saved prefix, each occurrence keeps its timestamp and colour,
and the starting index of its own scope moves with the prefix. -/
def Page.Copies (p r : Page) (off : Nat) : Prop :=
  ∀ {i w}, r.dots[i]? = some w → ∃ y, p.dots[off+i]? = some y ∧
    y.tick = w.tick ∧ y.black = w.black ∧ y.off = off + w.off

structure Page.Shape (p : Page) (past : List Page) (n : Nat) : Prop where
  q : p.q ≤ n
  pin : ∀ {i}, p.pin = some i → i < p.width
  dot : ∀ {i z}, p.dots[i]? = some z → z.bound ≤ n ∧
    ∃ r, past[z.tick]? = some r ∧ z.off + r.width = i ∧ r.q ≤ n ∧ p.Copies r z.off

structure State.Shape (a : State) (n : Nat) : Prop where
  now : a.now.Shape a.past n
  past : ∀ {t : Nat} {p : Page}, a.past[t]? = some p → p.Shape a.past n

theorem seed_shape (n : Nat) : (seed n).Shape n := by
  constructor
  · constructor <;> simp [seed]
  · simp [seed]

private theorem keep {α : Type} {xs : List α} {w : α} (h : xs[i]? = some w)
    (ys : List α) : getElem? (xs ++ ys) i = some w := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose, h]

private theorem from_append {α : Type} {xs ys : List α} {w : α}
    (h : getElem? (xs ++ ys) i = some w) :
    xs[i]? = some w ∨ ∃ j, i = xs.length+j ∧ ys[j]? = some w := by
  rw [List.getElem?_append] at h
  split at h
  · exact .inl h
  · exact .inr ⟨_, by omega, h⟩

private theorem from_snoc {α : Type} {xs : List α} {w v : α}
    (h : getElem? (xs ++ [v]) i = some w) :
    xs[i]? = some w ∨ i = xs.length ∧ w = v := by
  rcases from_append h with h₁ | ⟨j,rfl,h₂⟩
  · exact .inl h₁
  · cases j with
    | zero => exact .inr ⟨rfl,(Option.some.inj h₂).symm⟩
    | succ j => simp at h₂

variable {p r : Page} {past : List Page}

theorem Page.Shape.extend (hp : p.Shape past n) (more : List Page) :
    p.Shape (past ++ more) n := by
  refine ⟨hp.q, hp.pin, ?_⟩
  intro i z hz
  obtain ⟨hb,b,ht,hs⟩ := hp.dot hz
  exact ⟨hb,b,keep ht more,hs⟩

theorem State.Shape.control (ha : a.Shape n) {q : Nat} {pin : Option Nat}
    (hq : q ≤ n) (hp : ∀ {i}, pin = some i → i < a.now.width) :
    (a.control q pin).Shape n :=
  ⟨⟨hq,hp,ha.now.dot⟩,ha.past⟩

/-- Left occurrences are unchanged by both a birth and a paste. -/
private theorem Page.Shape.left (hp : p.Shape past n) {s : Page} {more : List Dot}
    (hd : s.dots = p.dots ++ more) {z : Dot} (hz : p.dots[i]? = some z) :
    z.bound ≤ n ∧ ∃ b, past[z.tick]? = some b ∧ z.off + b.width = i ∧
      b.q ≤ n ∧ s.Copies b z.off := by
  obtain ⟨hb,b,ht,he,hq,hc⟩ := hp.dot hz
  refine ⟨hb,b,ht,he,hq,?_⟩
  intro j w hw
  obtain ⟨y,hy,hs⟩ := hc hw
  exact ⟨y,hd ▸ keep hy more,hs⟩

theorem State.Shape.push (ha : a.Shape n) (x : Option Nat) : (a.push n x).Shape n := by
  constructor
  · refine ⟨ha.now.q, ?_, ?_⟩
    · intro i hi
      exact lt_of_lt_of_le (ha.now.pin hi) (by simp [State.push, Page.width])
    · intro i z hz
      dsimp only [State.push] at hz
      rcases from_snoc hz with h | ⟨rfl,rfl⟩
      · exact (ha.now.extend [a.now]).left rfl h
      · refine ⟨le_rfl,a.now,?_,Nat.zero_add _,ha.now.q,?_⟩
        · simp [State.push]
        · intro j w hw
          refine ⟨w,?_,rfl,rfl,(Nat.zero_add _).symm⟩
          simpa [State.push] using keep hw [⟨x.isNone,a.past.length,0,n⟩]
  · intro t p ht
    dsimp only [State.push] at ht
    rcases from_snoc ht with h | ⟨_,rfl⟩
    · exact (ha.past h).extend [a.now]
    · exact ha.now.extend [a.now]

/-- The right side of a paste adds the same width to every occurrence
and every saved start. No restriction on the graph parameters is needed. -/
theorem Page.Shape.paste (hr : r.Shape past n) (hp : p.Shape past n)
    (off d j q : Nat) : (r.paste p off d j q).Shape past n := by
  refine ⟨hr.q, ?_, ?_⟩
  · intro i hi
    exact lt_of_lt_of_le (hr.pin hi) (by simp [Page.paste, Page.width])
  · intro i z hz
    dsimp only [Page.paste] at hz
    rcases from_append hz with h | ⟨k,rfl,hk⟩
    · exact hr.left rfl h
    rw [List.getElem?_map, Option.map_eq_some_iff] at hk
    obtain ⟨w,hw,rfl⟩ := hk
    obtain ⟨hb,b,ht,he,hq,hc⟩ := hp.dot hw
    refine ⟨le_trans (min_le_right q w.bound) hb,b,ht,?_,hq,?_⟩
    · change r.width + w.off + b.width = r.width + k
      rw [Nat.add_assoc,he]
    · intro l u hu
      obtain ⟨y,hy,hty,hby,hoy⟩ := hc hu
      refine ⟨y.inside r.width q,?_,hty,hby,?_⟩
      · dsimp only [Page.paste, Dot.inside, Page.width]
        rw [Nat.add_assoc,List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left,List.getElem?_map,hy]
        rfl
      · exact (congrArg (r.width + ·) hoy).trans (Nat.add_assoc _ _ _).symm

theorem State.Shape.fold (ha : a.Shape n) (h : a.fold i t = some b) : b.Shape n := by
  obtain ⟨_,_,_,_,_,_,hr,_,_,_,_,_,rfl⟩ := State.fold_spec h
  exact ⟨(ha.past hr).paste ha.now _ _ _ _,ha.past⟩

end Dots
