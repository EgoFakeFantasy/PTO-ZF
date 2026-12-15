import Dots.Game.Transport
import Mathlib.Order.MinMax

/-! Page maps at level `s` preserve both current credit and the funds of
individual occurrences up to `s`. At level zero only the diagram matters. -/
namespace Dots.Page

structure Carry (s : Nat) (a b : Page) (d : Nat) : Prop extends Map a b d where
  credit : min s a.q ≤ b.q
  fund : ∀ {i x y}, a.dots[i]? = some x → b.dots[d+i]? = some y → min s x.bound ≤ y.bound

variable {a b c p : Page} {s t d e : Nat}

namespace Carry

theorem refl (s : Nat) (p : Page) : Carry s p p 0 := by
  refine ⟨.refl _, min_le_right _ _, ?_⟩
  intro i x y hx hy
  rw [Nat.zero_add, hx] at hy
  exact Option.some.inj hy ▸ min_le_right _ _

theorem trans (h : Carry s a b d) (k : Carry s b c e) : Carry s a c (e+d) := by
  refine ⟨h.toMap.trans k.toMap, (le_min (min_le_left _ _) h.credit).trans k.credit, ?_⟩
  intro i x z hx hz
  obtain ⟨y,hy,_⟩ := h.dot hx
  rw [Nat.add_assoc] at hz
  exact (le_min (min_le_left _ _) (h.fund hx hy)).trans (k.fund hy hz)

theorem weaken (h : Carry s a b d) (ht : t ≤ s) : Carry t a b d :=
  ⟨h.toMap, (min_le_min_right _ ht).trans h.credit,
    fun hx hy => (min_le_min_right _ ht).trans (h.fund hx hy)⟩

private theorem prefix_map (h : Map a b 0) {more : List Dot}
    (hd : b.dots = a.dots ++ more) (hq : b.q = a.q) : Carry s a b 0 := by
  refine ⟨h, hq.symm ▸ min_le_right _ _, ?_⟩
  intro i x y hx hy
  rw [Nat.zero_add, hd, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).choose,
    hx] at hy
  exact Option.some.inj hy ▸ min_le_right _ _

theorem paste_left (s : Nat) (hb : b.Sound) (p : Page) (off d j clip : Nat) :
    Carry s b (b.paste p off d j clip) 0 :=
  prefix_map (Page.paste_left hb p off d j clip) rfl rfl

theorem paste_right (b : Page) (hp : p.Sound) (off d j clip : Nat)
    (hc : s ≤ clip) (hq : s ≤ b.q) : Carry s p (b.paste p off d j clip) b.width := by
  refine ⟨Page.paste_right b hp off d j clip, (min_le_left _ _).trans hq, ?_⟩
  intro i x y hx hy
  dsimp only [paste, width] at hy
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_map, hx] at hy
  have he : x.inside b.width clip = y := Option.some.inj hy
  rw [← he]
  exact min_le_min_right _ hc

variable {a : State}

theorem control (a : State) (q : Nat) (pin : Option Nat) (hq : s ≤ q) :
    Carry s a.now (a.control q pin).now 0 := by
  have h := refl s a.now
  exact ⟨⟨h.width, h.same, h.down, h.dot⟩, (min_le_left _ _).trans hq, h.fund⟩

theorem push (s : Nat) (ha : a.now.Sound) (n : Nat) (x : Option Nat) :
    Carry s a.now (a.push n x).now 0 :=
  prefix_map (State.push_map ha n x) rfl rfl

theorem batch (s : Nat) (ha : a.now.Sound) (n : Nat) (x : Option Nat) (k : Nat) :
    Carry s a.now (a.batch n x k).now 0 := by
  induction k with
  | zero => exact refl _ _
  | succ k ih => exact ih.trans (push s (State.batch_sound ha n x k) n _)

end Carry
end Dots.Page
