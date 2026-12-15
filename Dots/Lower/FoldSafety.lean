import Dots.Lower.Layout

namespace Dots.Table
open FFL FirstOrder SetTheory ZFOA Value
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (D : Table V)

/-- The paste obligation for a fold. The prefix is read at the key's offset,
but the strict ideal is read at the bookmark's offset. -/
def FoldFit (a i t p c z : V) : Prop :=
  ∀ α β, D.Val a α → D.Val c α → D.Val p β →
    (∀ x ∈ D.idx a i, β ‘ x = α ‘ (D.add (D.off a i) x)) →
    (∀ x ∈ D.width p, D.down p x (D.idx a i) → β ‘ x = α ‘ (D.add (D.off a t) x)) →
    (D.bridge a i → range β ⊆ dom (α ‘ (succ i))) → D.Fits p β c α z

/-- A fold from `a` through clipped caller `c` to `z`. Correctness of the
unchanged valuation on `c` is supplied separately to `Return.good`. -/
def Return (n : Nat) (a c z : V) : Prop :=
  ∃ i ∈ D.width a, ∃ t ∈ D.width a, ∃ p ∈ D.pages,
    D.tick a t = p ∧ D.Surface p (D.idx a i) ∧
    D.same a i (D.add (D.off a t) (D.idx a i)) ∧
    D.q c < n ∧ D.ctrl c ∈ D.bound a i ∧ D.ctrl c ∈ D.ctrl p ∧ D.FoldFit a i t p c z

variable {D} {n : Nat} {a c z α : V}

/-- The bookmark supplies a single token at the carrier. Aliasing puts it
at the key, where payment recovers one valuation for the whole frozen ideal. -/
theorem Return.good (h : D.Return n a c z) (L : D.Layout n)
    (ok : D.Correct n a α) (clip : D.Correct n c α) : z ∈ D.good := by
  obtain ⟨i,hi,t,ht,p,_,tick,surf,same,small,credit,drop,fit⟩ := h
  have ready := ok.ready L (Nat.le_refl n)
  obtain ⟨f,token,frozen⟩ := ready.2.1 t ht p tick _ surf
  rw [← ready.1.2.2.2.1 _ _ same] at token
  obtain ⟨r,β,⟨val,_,pre,⟨g,e,mask⟩,bridge⟩,rest⟩ := ready.2.2 i hi _ token
  obtain ⟨rfl,rfl⟩ := kpair_iff.mp e
  apply rest.use small credit drop (clip.ready L small.le)
  refine fit α β ok.1 clip.1 val pre ?_ bridge
  intro x hx down
  have hx' : x ∈ domain β := by rwa [val.2.1.2]
  exact ((mask.2 x hx').1 down).symm.trans (frozen x hx down)

end Dots.Table
