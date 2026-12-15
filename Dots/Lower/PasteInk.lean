import Dots.Lower.FoldSafety
import Dots.Lower.Ink
import Dots.Lower.JoinValue

/-! Raw ink of a fold, before the two graph closures. The restored page `p`
is on the left; the clipped caller `c` is shifted by the width of `p`. -/
namespace Dots.Table
open FFL FirstOrder SetTheory ZFOA Value

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (D : Table V)

/-- The two old graphs, with the same shift for glue and arrows. -/
def pasteEdges (E : V → V → V → Prop) (p c x y : V) : Prop :=
  (x ∈ D.width p ∧ y ∈ D.width p ∧ E p x y) ∨
  ∃ u ∈ D.width c, ∃ v ∈ D.width c, E c u v ∧
    x = D.add (D.width p) u ∧ y = D.add (D.width p) v

/-- The prefix uses the key offset and the strict ideal uses the bookmark offset. -/
def pasteGlue (a i t p c x y : V) : Prop :=
  D.pasteEdges D.same p c x y ∨
  (x ∈ D.width p ∧ x ∈ D.idx a i ∧ D.add (D.off a i) x ∈ D.width c ∧
    y = D.add (D.width p) (D.add (D.off a i) x)) ∨
  (x ∈ D.width p ∧ D.down p x (D.idx a i) ∧ D.add (D.off a t) x ∈ D.width c ∧
    y = D.add (D.width p) (D.add (D.off a t) x))

def pasteArrow (a i p c x y : V) : Prop :=
  D.pasteEdges D.down p c x y ∨
  (x ∈ D.width p ∧ D.bridge a i ∧ succ i ∈ D.width c ∧ y = D.add (D.width p) (succ i))

/-- Only page, slot, colour and graph facts; no assignments or tokens. -/
structure PasteInk (a i t p c z : V) : Prop where
  join : D.join p c z
  layout : JoinLayout D.add (D.width p) (D.width c) (D.width z)
  left : ∀ x ∈ D.width p, D.dark z x → D.dark p x
  right : ∀ x ∈ D.width c, D.dark z (D.add (D.width p) x) → D.dark c x
  ink : D.Ink z (D.pasteGlue a i t p c) (D.pasteArrow a i p c)

variable {D} {a i t p c z : V}

theorem PasteInk.foldFit (h : D.PasteInk a i t p c z) : D.FoldFit a i t p c z := by
  intro α β _ caller restored pre frozen bridge
  obtain ⟨η,⟨asg,left,right⟩,_⟩ := h.layout.concat β α
  refine ⟨h.join,η,h.ink.val asg ?_ ?_ ?_,left,right⟩
  · intro x hx
    rcases h.layout.cover x hx with l | ⟨u,hu,rfl⟩
    · rw [← left x l]
      obtain ⟨ok,dark⟩ := restored.2.2.1 x l
      exact ⟨ok, fun hd => dark (h.left x l hd)⟩
    · rw [← right u hu]
      obtain ⟨ok,dark⟩ := caller.2.2.1 u hu
      exact ⟨ok, fun hd => dark (h.right u hu hd)⟩
  · rintro x y ((⟨hx,hy,e⟩ | ⟨u,hu,v,hv,e,rfl,rfl⟩) | ⟨hx,k,hy,rfl⟩ | ⟨hx,d,hy,rfl⟩)
    · rw [← left x hx, ← left y hy]
      exact restored.2.2.2.1 x y e
    · rw [← right u hu, ← right v hv]
      exact caller.2.2.2.1 u v e
    · rw [← left x hx, ← right _ hy]
      exact pre x k
    · rw [← left x hx, ← right _ hy]
      exact frozen x hx d
  · rintro x y ((⟨hx,hy,e⟩ | ⟨u,hu,v,hv,e,rfl,rfl⟩) | ⟨hx,b,hy,rfl⟩)
    · rw [← left x hx, ← left y hy]
      exact restored.2.2.2.2 x y e
    · rw [← right u hu, ← right v hv]
      exact caller.2.2.2.2 u v e
    · rw [← left x hx, ← right _ hy]
      exact bridge b _ (restored.2.1.value_mem_range hx)

end Dots.Table
