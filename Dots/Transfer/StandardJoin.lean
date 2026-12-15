import Dots.Transfer.Rules
import Dots.Transfer.StandardCopy

/-! The two blocks of a paste on numerical keys. The seam cannot create a
bridge: a left offset is below the seam, and every right offset is at least it. -/
namespace Dots.Ops
open Encodable Fields

variable {n off d j : Nat} {p c z : State}

theorem std_join (hp : Reach n p) (hc : Reach n c) (hz : Reach n z)
    (pp : p.past <+: z.past) (cp : c.past = z.past)
    (paste : z.now = p.now.paste c.now off d j c.now.q) (pos : 0 < p.now.width) :
    (standard n).Join (encode p) (encode c) (encode z) ∧
    (standard n).Split (encode p) (encode c) (encode z) := by
  have lc := std_copy_left hp c (by rw [cp]; exact pp) off d j c.now.q
  have rc := std_copy_right hc p.now off d j c.now.q
  rw [cp, ← paste] at lc rc
  have width : z.now.width = p.now.width + c.now.width := by rw [paste, Page.paste_width]
  have left (i : Nat) (hi : i < p.now.width) : z.now.dots[i]? = some p.now.dots[i] := by
    rw [paste, Page.paste]
    exact (List.getElem?_append_left hi).trans (List.getElem?_eq_getElem hi)
  have right (i : Nat) : z.now.dots[p.now.width+i]? =
      c.now.dots[i]?.map (Dot.inside p.now.width c.now.q) := by
    rw [paste]
    dsimp only [Page.paste, Page.width]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_map]
  have shifted (i : Nat) (hi : i < c.now.width) : z.now.dots[p.now.width+i]? =
      some (c.now.dots[i].inside p.now.width c.now.q) := by
    rw [right, List.getElem?_eq_getElem hi]; rfl
  refine ⟨⟨⟨_,hp,rfl⟩,⟨_,hc,rfl⟩,⟨_,hz,rfl⟩,lc,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp only [standard, width_encode, width, ctrl_encode, pin_encode]
  · exact rc
  · intro i hi
    by_cases h : i < p.now.width
    · exact .inl h
    · exact .inr ⟨i - p.now.width, by omega, by omega⟩
  · intro i hi
    have h := List.getElem?_eq_getElem hi
    rw [off_encode (left i hi), off_encode h, bound_encode (left i hi), bound_encode h,
      bridge_encode (left i hi), bridge_encode h]
    refine ⟨rfl, ?_, rfl⟩
    intro br
    rw [Page.bridge] at br ⊢
    by_cases hn : i+1 < p.now.width
    · rwa [left _ hn, ← List.getElem?_eq_getElem hn] at br
    obtain ⟨_,r,_,he,_⟩ := hp.shape.now.dot h
    rw [show i+1 = p.now.width+0 by omega, right] at br
    cases h0 : c.now.dots[0]? with
    | none => simp [h0] at br
    | some w =>
      have ne : p.now.width + w.off ≠ p.now.dots[i].off := by omega
      simp [h0, Dot.inside, ne] at br
  · intro i hi
    rw [off_encode (shifted i hi)]
    exact Nat.ne_of_gt (Nat.add_pos_left pos _)
  · intro i hi br
    rw [bridge_encode (shifted i hi), Page.bridge, Nat.add_assoc, right] at br
    refine ⟨?_, Nat.add_assoc _ _ _⟩
    rw [bridge_encode (List.getElem?_eq_getElem hi), Page.bridge]
    cases h : c.now.dots[i+1]? <;> simp [h, Dot.inside] at br ⊢
    exact br
  · intro i hi x _ lt
    rw [bound_encode (shifted i hi)] at lt
    rw [bound_encode (List.getElem?_eq_getElem hi)]
    exact lt_min_iff.mp lt
  · rw [paste]; rfl
  · intro i; rw [paste]; rfl
  · intro i hi
    rw [dark_encode (left i hi), dark_encode (List.getElem?_eq_getElem hi)]
    exact ⟨by omega, id⟩
  · intro i hi
    rw [dark_encode (shifted i hi), dark_encode (List.getElem?_eq_getElem hi)]
    exact ⟨by omega, by omega, id⟩
  · exact fun _ _ _ _ => Nat.add_left_cancel

end Dots.Ops
