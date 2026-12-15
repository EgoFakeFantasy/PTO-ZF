import Dots.Generic.Kripke

/-! Raw regularity. The inner square protects the cursor during a
common-member test. The outer square protects the sky for the entire search. -/
namespace Dots.Frame

/-- `Sky` and `Credit` may both restrict to levels with reset limit at least
three. Only a restored left leg of `kernel` needs to retain the pin: arbitrary
moves, even high-grade ones, need not do so. `reset` descends along a strong
edge there, giving a strict future of the original pinned site. -/
structure Descent (F : Frame) (E : (a : F.Site) → F.Obj a → F.Obj a → Prop)
    (Sky : Nat → F.Site → Prop) where
  persist {a b : F.Site} {f : F.Obj a → F.Obj b} {x A : F.Obj a} :
    F.Move 0 f → E a x A → E b (f x) (f A)
  Pin (a : F.Site) (x : F.Obj a) : Prop
  Credit : Nat → F.Site → Prop
  kernel : F.Squares Credit
  later : F.Site → F.Site → Prop
  wf : WellFounded later
  start {r : Nat} {a : F.Site} : 2 ≤ r → Sky r a → ∀ x : F.Obj a,
    ∃ (b : F.Site) (f : F.Obj a → F.Obj b), F.Move 2 f ∧ Credit 3 b ∧ Pin b (f x)
  reset {a b : F.Site} {l : F.Obj a → F.Obj b} {x : F.Obj a} {u : F.Obj b} :
    Pin a x → kernel.Ready 2 0 0 l → E b u (l x) →
    ∃ (c : F.Site) (g : F.Obj b → F.Obj c), later c a ∧ F.Move 2 g ∧ Credit 3 c ∧ Pin c (g u)

variable {F : Frame} {E : (a : F.Site) → F.Obj a → F.Obj a → Prop}
  {Sky : Nat → F.Site → Prop} {a : F.Site} {x A : F.Obj a}

private theorem Descent.pinned (D : F.Descent E Sky) (ha : D.Credit 3 a)
    (hp : D.Pin a x) (hx : E a x A) :
    ∃ (b : F.Site) (l : F.Obj a → F.Obj b), F.Move 2 l ∧ ∃ y, E b y (l A) ∧
      ∀ ⦃c : F.Site⦄ ⦃f : F.Obj b → F.Obj c⦄, F.Move 1 f → ¬ ∃ u, E c u (f y) ∧ E c u (f (l A)) := by
  induction a using D.wf.induction with
  | h a ih =>
    obtain ⟨b, l, hl⟩ := D.kernel.pay (s := 0) 1 (by decide : 1 ≤ 2) ha
    by_cases pos : ∃ (c : F.Site) (f : F.Obj b → F.Obj c), F.Move 1 f ∧
        ∃ u, E c u (f (l x)) ∧ E c u (f (l A))
    · obtain ⟨c, f, hf, u, hux, huA⟩ := pos
      obtain ⟨d, m, g, hm, hg, agree⟩ := D.kernel.pop hl hf
      have lift (z : F.Obj a) (hu : E c u (f (l z))) : E d (g u) (m z) := by
        rw [← congrFun agree z]
        exact D.persist hg hu
      obtain ⟨e, i, he, hi, hc, hpin⟩ := D.reset hp hm (lift x hux)
      obtain ⟨t, j, hj, hy⟩ := ih e he hc hpin (D.persist (F.weaken (Nat.zero_le _) hi) (lift A huA))
      exact ⟨t, j ∘ i ∘ m, F.comp (F.comp (D.kernel.left hm) hi) hj, hy⟩
    · exact ⟨b, l, D.kernel.left hl, l x, D.persist (F.weaken (Nat.zero_le _) (D.kernel.left hl)) hx,
        fun c f hf hu => pos ⟨c, f, hf, hu⟩⟩

/-- One sky payment suffices, independently of the number of strict resets.
The grade-one return leg transports the stable exclusion, not just the edge. -/
theorem Squares.regular (B : F.Squares Sky) (D : F.Descent E Sky) {r : Nat}
    (hr : 2 ≤ r) (ha : Sky (r + 1) a) (hx : E a x A) :
    ∃ (b : F.Site) (l : F.Obj a → F.Obj b), F.Move r l ∧ Sky r b ∧ ∃ y, E b y (l A) ∧
      ∀ ⦃c : F.Site⦄ ⦃f : F.Obj b → F.Obj c⦄, F.Move 1 f → ¬ ∃ u, E c u (f y) ∧ E c u (f (l A)) := by
  obtain ⟨b, l, hl⟩ := B.pay (s := 1) 1 hr ha
  obtain ⟨c, i, hi, hc, hp⟩ := D.start hr (B.good hl) (l x)
  have hx' := D.persist (F.weaken (Nat.zero_le _) (F.comp (F.weaken hr (B.left hl)) hi)) hx
  obtain ⟨d, j, hj, y, hy, hn⟩ := D.pinned hc hp hx'
  obtain ⟨e, m, g, hm, hg, agree⟩ := B.pop hl (F.comp hi hj)
  refine ⟨e, m, B.left hm, B.good hm, g y, ?_⟩
  rw [← congrFun agree A]
  exact ⟨D.persist (F.weaken (Nat.zero_le _) hg) hy, fun _ _ hf => hn (F.comp hg hf)⟩

end Dots.Frame
