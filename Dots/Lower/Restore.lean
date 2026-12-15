import Dots.Lower.Copy
import Dots.Lower.Birth

/-! Reattaching a clipped caller needs no recursive descent through the
brackets. All its points become hidden; their payment is already available. -/
namespace Dots.Table
open FFL FirstOrder SetTheory ZFOA Value
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  {D : Table V} {n : Nat} {a c z α ξ η i : V}

/-- Used for both a restored prefix and the unchanged part of a write. -/
theorem Correct.keep (ok : D.Correct n a α) (L : D.Layout n) (copy : D.Copy a z id)
    (pre : Prefix (D.width a) α η) (hi : i ∈ D.width a)
    (off : D.off z i = D.off a i) (budget : D.bound z i = D.bound a i)
    (next : D.bridge z i → D.bridge a i) :
    (D.off z i = 0 → D.Equation n z η i) ∧
    (D.off z i ≠ 0 → D.Paid (D.Rest n) z η i) := by
  rw [off]
  obtain ⟨vis,hid⟩ := ok.2.2 i hi
  constructor
  · have tr : IsTransitive (D.width a) := (IsOrdinal.of_mem (L.width a ok.1.1)).toIsTransitive
    exact fun h => (vis h).transfer (fun j hj => pre j (tr.mem_trans hj hi)) (pre i hi)
      next (fun br => pre _ (L.bridge a ok.1.1 i hi (next br)))
  · exact fun h => copy.paid L ok.1.1 pre hi (fun br => ⟨next br,rfl⟩)
      (fun _ _ lt e => ⟨lt,by rwa [← budget]⟩) (hid h)

theorem Correct.restore (ok : D.Correct n a α) (L : D.Layout n)
    (ready : D.Ready (D.Rest (D.q c)) c ξ) (splice : D.Splice a c z)
    (val : D.Val z η) (pre : Prefix (D.width a) α η) (agree : D.Agree c ξ η (D.width a)) :
    D.Correct n z η := by
  refine ⟨val,?_,?_⟩
  · intro t ht
    rcases splice.split t ht with h | ⟨j,h,rfl⟩
    · exact splice.left.incoming pre ok.2.1 h
    · exact splice.right.incoming agree ready.2.1 h
  · intro i hi
    rcases splice.split i hi with h | ⟨j,h,rfl⟩
    · exact ok.keep L splice.left pre h (splice.visible i h) (splice.leftBound i h) (splice.leftNext i h)
    · refine ⟨fun e => (splice.hidden j h e).elim,fun _ => ?_⟩
      apply splice.right.paid L ready.1.1 agree h (splice.rightNext j h) _ (ready.2.2 j h)
      intro x hx _ e
      obtain ⟨small,funded⟩ := splice.clip j h x hx e
      exact ⟨(L.lt x hx c ready.1.1).mp small,funded⟩

/-- At a fixed cursor and counter, accessibility is proved first. Only
then is the new universal restoration promise issued. -/
theorem Correct.promise (ok : D.Correct n a α) (L : D.Layout n)
    (joins : ∀ p c z, D.join p c z → D.Splice p c z)
    (all : ∀ u z η, D.Splice a u z → Prefix (D.width a) α η → D.Correct n z η → z ∈ D.good) :
    D.Rest n (D.ctrl a) a α := by
  apply Rest.intro
  rintro u β w _ _ _ r ⟨j,γ,v,p,e⟩
  have s := joins _ _ _ j
  exact all u w γ s p (ok.restore L r s v p e)

end Dots.Table
