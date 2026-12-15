import Dots.Transfer.Rules
import Dots.Game.Transport
import Dots.Coding.Reach

/-! A copied occurrence names the same saved state, even if the ledger
has grown since the source page was current. -/
namespace Dots.Ops
open Encodable

variable {n : Nat} {a b p : State}

theorem std_basic (n : Nat) : (standard n).Basic := by
  rintro _ ⟨a,ha,rfl⟩
  simp only [standard, Fields.width_encode, Fields.pin_encode]
  refine ⟨?_,?_,fun _ h => ha.shape.now.pin h,fun _ _ hi hj => Option.some.inj (hi.symm.trans hj)⟩
  · intro i hi
    have hz := List.getElem?_eq_getElem hi
    rw [Fields.off_encode hz, Fields.idx_encode hz]
    intro h
    rw [h, Nat.sub_zero]
  · intro i hi hb
    rw [Fields.bridge_encode (List.getElem?_eq_getElem hi)] at hb
    by_contra h
    simp [Page.bridge, List.getElem?_eq_none (Nat.le_of_not_lt h)] at hb

/-- A translated strip with an extended ledger preserves the book key,
its width and the indexing of every slot of the saved strip. -/
theorem std_copy (ha : Reach n a) (h : a.past <+: b.past) {d : Nat}
    (hc : b.now.Copies a.now d) :
    (standard n).Copy (encode a) (encode b) (d + ·) := by
  simp only [Copy, standard, Fields.width_encode]
  intro i hi
  let z := a.now.dots[i]
  have hz : a.now.dots[i]? = some z := List.getElem?_eq_getElem hi
  obtain ⟨_,r,hr,hw,_⟩ := ha.shape.now.dot hz
  obtain ⟨y,hy,ht,_,ho⟩ := hc hz
  obtain ⟨more,he⟩ := h
  have lt : z.tick < a.past.length := (List.getElem?_eq_some_iff.mp hr).choose
  have hr' : b.past[y.tick]? = some r := by
    rw [ht, ← he, List.getElem?_append_left lt, hr]
  rw [Fields.tick_encode hy hr', Fields.tick_encode hz hr, Fields.width_encode,
    Fields.idx_encode hz, Fields.idx_encode hy, Fields.off_encode hz, Fields.off_encode hy,
    ht, ← he, List.take_append_of_le_length lt.le, ho]
  refine ⟨rfl,by omega,by change r.width = _; omega,?_⟩
  intro j hj
  exact ⟨by omega, Nat.add_assoc _ _ _⟩

private theorem std_copy_prefix (ha : Reach n a) (h : a.past <+: b.past)
    (hd : a.now.dots <+: b.now.dots) : (standard n).Copy (encode a) (encode b) id := by
  have hc : b.now.Copies a.now 0 := by
    intro i z hz
    obtain ⟨_,he⟩ := hd
    refine ⟨z,?_,rfl,rfl,(Nat.zero_add _).symm⟩
    rw [Nat.zero_add, ← he, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hz).choose, hz]
  rw [show (id : Nat → Nat) = (0 + ·) from funext fun i => (Nat.zero_add i).symm]
  exact std_copy ha h hc

theorem std_cut (ha : Reach n a) {q : Nat} {pin : Option Nat}
    (hc : Reach n (a.control q pin)) :
    (standard n).Cut (encode a) (encode (a.control q pin)) := by
  refine ⟨reachCode_encode.mpr hc, ?_, std_copy_prefix ha List.prefix_rfl List.prefix_rfl, ?_, ?_⟩
  · simp only [standard, Fields.width_encode, State.control]
  · simp only [standard, Fields.width_encode]
    intro i hi
    have hz := List.getElem?_eq_getElem hi
    have hy : (a.control q pin).now.dots[i]? = some a.now.dots[i] := hz
    rw [Fields.dark_encode hy, Fields.dark_encode hz, Fields.off_encode hy, Fields.off_encode hz,
      Fields.bound_encode hy, Fields.bound_encode hz, Fields.bridge_encode hy, Fields.bridge_encode hz]
    exact ⟨Iff.rfl,rfl,rfl,id⟩
  · simp only [standard, Fields.same_encode, Fields.down_encode]
    exact fun _ _ => ⟨id,id⟩

theorem std_copy_push (ha : Reach n a) (x : Option Nat) :
    (standard n).Copy (encode a) (encode (a.push n x)) id :=
  std_copy_prefix ha ⟨[a.now],rfl⟩ ⟨[⟨x.isNone,a.past.length,0,n⟩],rfl⟩

theorem std_copy_left (hp : Reach n p) (a : State) (h : p.past <+: a.past) (off d j q : Nat) :
    (standard n).Copy (encode p) (encode (State.mk a.past (p.now.paste a.now off d j q))) id :=
  std_copy_prefix hp h ⟨a.now.dots.map (Dot.inside p.now.width q),rfl⟩

theorem std_copy_right (ha : Reach n a) (r : Page) (off d j q : Nat) :
    (standard n).Copy (encode a) (encode (State.mk a.past (r.paste a.now off d j q)))
      (r.width + ·) := by
  refine std_copy (b := ⟨a.past, r.paste a.now off d j q⟩) ha List.prefix_rfl ?_
  intro i z hz
  refine ⟨z.inside r.width q,?_,rfl,rfl,rfl⟩
  dsimp only [Page.paste, Page.width]
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_map, hz]
  rfl

end Dots.Ops
