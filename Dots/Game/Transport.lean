import Dots.Game.Closure
import Dots.Game

/-! A page map transports a diagram and its dot occurrences, independently of
credit. Pasting preserves both input diagrams and adds two kinds of aliases
and, when present, a strict bridge. -/
namespace Dots
namespace Page

/-- The finite equivalence and strict relations of a saturated page.
Reflexivity is only required at slots of the page. -/
structure Sound (p : Page) : Prop where
  same_bounds : ∀ {i j}, (i,j) ∈ p.graph.same → i < p.width ∧ j < p.width
  down_bounds : ∀ {i j}, (i,j) ∈ p.graph.down → i < p.width ∧ j < p.width
  same_refl : ∀ {i}, i < p.width → (i,i) ∈ p.graph.same
  same_symm : ∀ {i j}, (i,j) ∈ p.graph.same → (j,i) ∈ p.graph.same
  same_trans : ∀ {i j k}, (i,j) ∈ p.graph.same → (j,k) ∈ p.graph.same → (i,k) ∈ p.graph.same
  down_trans : ∀ {i j k}, (i,j) ∈ p.graph.down → (j,k) ∈ p.graph.down → (i,k) ∈ p.graph.down
  same_down_same : ∀ {i j k l}, (i,j) ∈ p.graph.same → (j,k) ∈ p.graph.down →
    (k,l) ∈ p.graph.same → (i,l) ∈ p.graph.down

structure Map (a b : Page) (d : Nat) : Prop where
  width : d + a.width ≤ b.width
  same : ∀ {i j}, (i,j) ∈ a.graph.same → (d+i,d+j) ∈ b.graph.same
  down : ∀ {i j}, (i,j) ∈ a.graph.down → (d+i,d+j) ∈ b.graph.down
  dot : ∀ {i x}, a.dots[i]? = some x → ∃ y, b.dots[d+i]? = some y ∧
    y.tick = x.tick ∧ y.black = x.black ∧ y.off = d + x.off

variable {a b c p : Page} {d e off j q i : Nat}

theorem Map.refl (p : Page) : Map p p 0 := by
  constructor
  · simp
  · simp
  · simp
  · intro i x hx
    exact ⟨x, by simpa using hx, rfl, rfl, (Nat.zero_add _).symm⟩

theorem Map.trans (h : Map a b d) (k : Map b c e) : Map a c (e+d) := by
  constructor
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left h.width e).trans k.width
  · intro i j hij
    simpa only [Nat.add_assoc] using k.same (h.same hij)
  · intro i j hij
    simpa only [Nat.add_assoc] using k.down (h.down hij)
  · intro i x hx
    obtain ⟨y,hy,ht,hb,ho⟩ := h.dot hx
    obtain ⟨z,hz,ht',hb',ho'⟩ := k.dot hy
    rw [Nat.add_assoc]
    exact ⟨z,hz,ht'.trans ht,hb'.trans hb,by rw [ho',ho,Nat.add_assoc]⟩

private theorem sound_of_saturate {n : Nat} {glue arrows : Edges}
    (hw : p.width = n) (hg : p.graph = Graph.saturate n glue arrows) : p.Sound := by
  constructor <;> rw [hg] <;> try rw [hw]
  · exact Graph.same_bounds
  · exact Graph.down_bounds
  · exact Graph.same_refl
  · exact Graph.same_symm
  · exact Graph.same_trans
  · exact Graph.down_trans
  · exact Graph.same_down_same

theorem seed_sound (n : Nat) : (seed n).now.Sound := by
  constructor <;> simp [seed, width]

theorem paste_width (b p : Page) (off d j q : Nat) :
    (b.paste p off d j q).width = b.width + p.width := by
  simp [paste, width]

theorem paste_sound (b p : Page) (off d j q : Nat) : (b.paste p off d j q).Sound :=
  sound_of_saturate (paste_width b p off d j q) rfl

/-- Both a birth and the left inclusion of a paste retain an unchanged prefix. -/
private theorem map_left (ha : a.Sound) {more : List Dot} {n : Nat} {glue arrows : Edges}
    (hd : b.dots = a.dots ++ more) (hw : b.width = n)
    (hg : b.graph = Graph.saturate n glue arrows)
    (hs : a.graph.same ⊆ glue) (hr : a.graph.down ⊆ arrows) : Map a b 0 := by
  have le : a.width ≤ b.width := by simp [width, hd]
  have hn : a.width ≤ n := hw ▸ le
  constructor
  · simpa using le
  · intro i j h
    obtain ⟨hi,hj⟩ := ha.same_bounds h
    rw [Nat.zero_add, Nat.zero_add, hg]
    exact Graph.same_of_glue (hi.trans_le hn) (hj.trans_le hn) (hs h)
  · intro i j h
    obtain ⟨hi,hj⟩ := ha.down_bounds h
    rw [Nat.zero_add, Nat.zero_add, hg]
    exact Graph.down_of_arrow (hi.trans_le hn) (hj.trans_le hn) (hr h)
  · intro i x hx
    refine ⟨x,?_,rfl,rfl,(Nat.zero_add _).symm⟩
    rw [Nat.zero_add, hd, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).choose, hx]

theorem paste_left (hb : b.Sound) (p : Page) (off d j q : Nat) :
    Map b (b.paste p off d j q) 0 := by
  refine map_left hb rfl (paste_width b p off d j q) rfl ?_ ?_
  · exact fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  · exact fun _ h => List.mem_append_left _ (List.mem_append_left _ h)

private theorem mem_shift {es : Edges} (m : Nat) (h : (i,j) ∈ es) :
    (m+i,m+j) ∈ shift m es := List.mem_map.mpr ⟨(i,j),h,rfl⟩

theorem paste_right (b : Page) (hp : p.Sound) (off d j q : Nat) :
    Map p (b.paste p off d j q) b.width := by
  constructor
  · exact (paste_width b p off d j q).symm.le
  · intro i k h
    obtain ⟨hi,hk⟩ := hp.same_bounds h
    dsimp only [paste]
    exact Graph.same_of_glue (Nat.add_lt_add_left hi _) (Nat.add_lt_add_left hk _)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_shift _ h))))
  · intro i k h
    obtain ⟨hi,hk⟩ := hp.down_bounds h
    dsimp only [paste]
    exact Graph.down_of_arrow (Nat.add_lt_add_left hi _) (Nat.add_lt_add_left hk _)
      (List.mem_append_left _ (List.mem_append_right _ (mem_shift _ h)))
  · intro i x hx
    refine ⟨x.inside b.width q,?_,rfl,rfl,rfl⟩
    dsimp only [paste, width]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_map, hx]
    rfl

theorem paste_prefix (hi : i < j) (hb : i < b.width) (hp : off+i < p.width) :
    (i,b.width+(off+i)) ∈ (b.paste p off d j q).graph.same := by
  dsimp only [paste]
  refine Graph.same_of_glue (hb.trans_le (Nat.le_add_right _ _)) (Nat.add_lt_add_left hp _)
    (List.mem_append_left _ (List.mem_append_right _ ?_))
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem paste_ideal (hi : (i,j) ∈ b.graph.down) (hb : i < b.width) (hp : d+i < p.width) :
    (i,b.width+(d+i)) ∈ (b.paste p off d j q).graph.same := by
  dsimp only [paste]
  refine Graph.same_of_glue (hb.trans_le (Nat.le_add_right _ _)) (Nat.add_lt_add_left hp _)
    (List.mem_append_right _ (List.mem_map.mpr ⟨i,?_,rfl⟩))
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hb,List.contains_iff_mem.mpr hi⟩

theorem paste_bridge (hi : i < b.width) (h : p.bridge (off+j) off = true) :
    (i,b.width+(off+j+1)) ∈ (b.paste p off d j q).graph.down := by
  have hp : off+j+1 < p.width := by
    by_contra hle
    simp [bridge, List.getElem?_eq_none (Nat.le_of_not_lt hle)] at h
  dsimp only [paste]
  refine Graph.down_of_arrow (hi.trans_le (Nat.le_add_right _ _)) (Nat.add_lt_add_left hp _)
    (List.mem_append_right _ ?_)
  rw [ite_eq_left h]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

end Page
namespace State

variable {a : State}

theorem push_width (a : State) (n : Nat) (x : Option Nat) :
    (a.push n x).now.width = a.now.width + 1 := by simp [push, Page.width]

theorem push_sound (a : State) (n : Nat) (x : Option Nat) : (a.push n x).now.Sound :=
  Page.sound_of_saturate (push_width a n x) rfl

theorem push_map (ha : a.now.Sound) (n : Nat) (x : Option Nat) :
    Page.Map a.now (a.push n x).now 0 := by
  refine Page.map_left ha rfl (push_width a n x) rfl ?_ ?_
  · exact fun _ h => h
  · exact fun _ h => List.mem_append_left _ h

theorem batch_width (a : State) (n : Nat) (x : Option Nat) (k : Nat) :
    (a.batch n x k).now.width = a.now.width + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [batch, push_width, ih, Nat.add_assoc]

theorem batch_sound (ha : a.now.Sound) (n : Nat) (x : Option Nat) (k : Nat) :
    (a.batch n x k).now.Sound := by
  cases k with
  | zero => exact ha
  | succ k => exact push_sound _ _ _

theorem batch_map (ha : a.now.Sound) (n : Nat) (x : Option Nat) (k : Nat) :
    Page.Map a.now (a.batch n x k).now 0 := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact ih.trans (push_map (batch_sound ha n x k) n _)

end State
end Dots
