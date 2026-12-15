import Dots.Generic.Truth
import Dots.Generic.Regular

/-! Regularity in the generic universe. -/
namespace Dots.Frame.Model
open Filter

variable {F : Frame} {Good : Nat → F.Site → Prop}

/-- Pick a member together with the persistent exclusion of common members.
The conjunction has grade one, so the search needs a grade-two move. -/
theorem regular (M : F.Model Good) (B : F.Squares Good) (D : F.Descent M.E Good) :
    ∀ a : M.V, (∃ x, x ∈ a) → ∃ x ∈ a, ∀ y ∈ a, y ∉ x := by
  rintro a ⟨x, hx⟩
  obtain ⟨A, rfl⟩ := M.surj a
  obtain ⟨u, rfl⟩ := M.surj x
  let member : F.Pred (Option Unit) := fun b z => M.E b (z none) (z (some ()))
  let common : F.Pred (Option Unit) := fun b z => ∃ w, M.E b w (z none) ∧ M.E b w (z (some ()))
  have hm : F.Stable 1 member := fun _ _ _ hf _ h => M.stable (F.weaken (Nat.zero_le _) hf) h
  have hs := hm.conj (F.stable_neg 0 common)
  have hp : ∀ᶠ s in M.G.filter, ∃ (b : F.Site) (f : F.Obj s.a → F.Obj b),
      F.Move 2 f ∧ F.ex (F.conj member (F.neg 0 common)) b (fun _ => f (s.obj A)) := by
    apply ((M.G.good 3).and ((M.mem_iff u A).mp hx)).mono
    intro s h
    obtain ⟨b, f, hf, _, y, hy, hn⟩ := B.regular D (le_refl 2) h.1 h.2
    exact ⟨b, f, hf, y, hy, hn⟩
  obtain ⟨v, hv⟩ := M.G.pick hs (fun _ => A) hp
  refine ⟨M.val v, (M.mem_iff v A).mpr (hv.mono fun _ h => h.1), ?_⟩
  intro y hy hyv
  obtain ⟨w, rfl⟩ := M.surj y
  obtain ⟨s, h, hwv, hwA⟩ := (hv.and (((M.mem_iff w v).mp hyv).and ((M.mem_iff w A).mp hy))).exists
  exact F.clash h.2 ⟨s.obj w, hwv, hwA⟩

end Dots.Frame.Model
