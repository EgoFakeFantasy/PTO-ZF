import Dots.Upper.Open
import Dots.Upper.Down

/-! Coordinates name physical occurrences; the object they name is an alias
class. A key remembers a later spare dot in a funded frozen prefix. -/
namespace Dots.Site
open ZFOA
variable {L : Literal} {ι : Type} {a b : Site L ι} {s d e i j g : Nat} {x y p : a.Obj}

def At (a : Site L ι) (i : Nat) (x : a.Obj) : Prop := ∃ h, a.obj ⟨i,h⟩ = x

theorem At.lt (h : a.At i x) : i < a.state.now.width := h.choose

theorem At.eq (h : a.At i x) (k : a.At j y) : x = y ↔ (i,j) ∈ a.state.now.graph.same := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := k
  exact a.obj_eq_iff _ _

theorem At.down (h : a.At i x) (k : a.At j y) : a.Down x y ↔ (i,j) ∈ a.state.now.graph.down := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := k
  exact a.down_obj _ _

theorem At.map (h : a.At i x) (m : Move s a b d) : b.At (d+i) (m.obj x) := by
  obtain ⟨hi,rfl⟩ := h
  exact ⟨(m.slot ⟨i,hi⟩).isLt,rfl⟩

theorem At.rename (h : a.At i x) (same : (i,j) ∈ a.state.now.graph.same) : a.At j x := by
  have lt := (a.sound.same_bounds same).2
  exact ⟨lt,((h.eq (show a.At j (a.obj ⟨j,lt⟩) from ⟨lt,rfl⟩)).mpr same).symm⟩

theorem Move.tag (m : Move s a b d) {l : ι} (h : a.label i = some l) : b.label i = some l := by
  have hi : i < a.state.past.length := by
    by_contra! e
    rw [a.fresh _ e] at h
    contradiction
  exact (m.frozen _ hi).trans h

theorem Move.saved (m : Move s a b d) {P : Page} (h : a.state.past[i]? = some P) :
    b.state.past[i]? = some P := by
  obtain ⟨_,e⟩ := m.past
  rw [← e]
  exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose).trans h

structure Stored (a : Site L ι) (P : Page) (d : Nat) : Prop where
  mark : ∃ (t : Nat) (z : Dot), a.state.now.dots[t]? = some z ∧ z.off = d ∧ a.state.past[z.tick]? = some P
  sound : P.Sound
  copy : Page.Map P a.state.now d

theorem Stored.map {P : Page} (h : Stored a P d) (m : Move s a b e) : Stored b P (e+d) := by
  obtain ⟨t,z,hz,rfl,hp⟩ := h.mark
  obtain ⟨w,hw,eq,_,off⟩ := m.dot hz
  exact ⟨⟨_,w,hw,off,by rw [eq]; exact m.saved hp⟩,h.sound,h.copy.trans m.toMap⟩

/-- `j` is the position at birth, `d` the current displacement. -/
def Key (a : Site L ι) (s : Nat) (p : a.Obj) (l : ι) (j d : Nat) : Prop :=
  a.At (d+j) p ∧ ∃ (B : Page) (h : Dot) (g : Nat) (spare : Dot),
    Stored a B d ∧ Page.Carry s B a.state.now d ∧ s ≤ B.q ∧
    B.dots[j]? = some h ∧ h.off = 0 ∧ a.label h.tick = some l ∧ s ≤ h.bound ∧
    j < g ∧ B.dots[g]? = some spare ∧ spare.off = 0 ∧ s ≤ spare.bound

variable {l : ι}

theorem Key.map (key : Key a s p l j d) (m : Move s a b e) :
    Key b s (m.obj p) l j (e+d) := by
  obtain ⟨pt,B,h,g,t,stored,carry,q,hi,ho,tag,hs,lt,hg,to',ts⟩ := key
  refine ⟨?_,B,h,g,t,stored.map m,carry.trans m.toCarry,q,hi,ho,m.tag tag,hs,lt,hg,to',ts⟩
  rw [Nat.add_assoc]; exact pt.map m

end Dots.Site
