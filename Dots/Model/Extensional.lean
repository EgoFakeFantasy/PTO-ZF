import Dots.Model.Bisim

/-! Set axioms on the original names, with equality `Same` and membership `Mem`. -/
namespace Dots.Raw
open FFL FirstOrder SetTheory

variable {V : Type} [SetStructure V] (M : Raw V)
include M

theorem target_empty : ∃ e : V, ∀ x, ¬ Mem x e := by
  obtain ⟨e, he⟩ := M.empty
  exact ⟨e, fun _ ⟨u, hu, _⟩ => he u hu⟩

theorem target_pair (a b : V) : ∃ p : V, ∀ x, Mem x p ↔ Same x a ∨ Same x b := by
  obtain ⟨p, hp⟩ := M.pair a b
  refine ⟨p, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu, h⟩
    rcases (hp u).mp hu with rfl | rfl
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact ⟨a, (hp a).mpr (.inl rfl), h⟩
    · exact ⟨b, (hp b).mpr (.inr rfl), h⟩

theorem target_union (a : V) : ∃ b : V, ∀ x, Mem x b ↔ ∃ y, Mem y a ∧ Mem x y := by
  obtain ⟨b, hb⟩ := M.union a
  refine ⟨b, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu, hxu⟩
    obtain ⟨y, hy, huy⟩ := (hb u).mp hu
    exact ⟨y, M.mem_of_raw hy, u, huy, hxu⟩
  · rintro ⟨y, ⟨v, hv, hyv⟩, hxy⟩
    obtain ⟨u, hu, hxu⟩ := (M.mem_congr (M.same_refl x) hyv).mp hxy
    exact ⟨u, (hb u).mpr ⟨v, hv, hu⟩, hxu⟩

omit M in
/-- The same calculation works for any coextensive copy of a separation. -/
private theorem mem_sep {a b : V} {P : V → Prop} (hb : ∀ u, u ∈ b ↔ u ∈ a ∧ P u)
    (congr : ∀ ⦃x x'⦄, Same x x' → (P x ↔ P x')) (x : V) :
    Mem x b ↔ Mem x a ∧ P x := by
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨ha, hp⟩ := (hb u).mp hu
    exact ⟨⟨u, ha, h⟩, (congr h).mpr hp⟩
  · rintro ⟨⟨u, hu, h⟩, hp⟩
    exact ⟨u, (hb u).mpr ⟨hu, (congr h).mp hp⟩, h⟩

theorem target_sep (a : V) (P : V → Prop) (hP : ℒₛₑₜ-predicate P)
    (congr : ∀ ⦃x x'⦄, Same x x' → (P x ↔ P x')) :
    ∃ b : V, ∀ x, Mem x b ↔ Mem x a ∧ P x := by
  obtain ⟨b, hb⟩ := M.sep a P hP
  exact ⟨b, mem_sep hb congr⟩

theorem target_coll (a : V) (R : V → V → Prop) (hR : ℒₛₑₜ-relation R)
    (congr : ∀ ⦃x x' y y'⦄, Same x x' → Same y y' → (R x y ↔ R x' y'))
    (total : ∀ x, Mem x a → ∃ y, R x y) :
    ∃ b : V, ∀ x, Mem x a → ∃ y, Mem y b ∧ R x y := by
  obtain ⟨b, hb⟩ := M.coll a R hR fun x hx => total x (M.mem_of_raw hx)
  refine ⟨b, ?_⟩
  rintro x ⟨u, hu, hxu⟩
  obtain ⟨y, hy, h⟩ := hb u hu
  exact ⟨y, M.mem_of_raw hy, (congr hxu (M.same_refl y)).mpr h⟩

/-- Filter the cover by interpreted inclusion. A subset `z` is represented
by a copy of the raw restriction of `a` to interpreted members of `z`. -/
theorem target_power (a : V) : ∃ b : V, ∀ z, Mem z b ↔ ∀ w, Mem w z → Mem w a := by
  obtain ⟨p, hp⟩ := M.cover a
  obtain ⟨b, hb⟩ := M.target_sep p (fun z => ∀ w, Mem w z → Mem w a) (by definability)
    (fun _ _ h => forall_congr' fun w => imp_congr (M.mem_congr (M.same_refl w) h) Iff.rfl)
  refine ⟨b, fun z => (hb z).trans ⟨And.right, fun hz => ⟨?_, hz⟩⟩⟩
  obtain ⟨s, hs⟩ := M.sep a (fun u => Mem u z) (by definability)
  obtain ⟨c, hc, he⟩ := hp s fun u hu => ((hs u).mp hu).1
  have h := mem_sep (fun u => (he u).trans (hs u)) (fun _ _ h => M.mem_congr h (M.same_refl z))
  exact ⟨c, hc, M.ext fun w => ⟨fun hw => (h w).mpr ⟨hz w hw, hw⟩, fun hw => ((h w).mp hw).2⟩⟩

/-- Minimize in the saturated part of a transitive envelope, so every
interpreted predecessor has a raw representative in the search domain. -/
theorem target_foundation (a : V) (ha : ∃ x, Mem x a) :
    ∃ x, Mem x a ∧ ∀ y, Mem y a → ¬ Mem y x := by
  obtain ⟨_, u, hu, _⟩ := ha
  obtain ⟨U, haU, closed⟩ := M.envelope a
  obtain ⟨s, hs⟩ := M.sep U (fun x => Mem x a) (by definability)
  obtain ⟨x, hx, minimal⟩ := M.regular s ⟨u, (hs u).mpr ⟨closed a haU u hu, M.mem_of_raw hu⟩⟩
  obtain ⟨hxU, hxa⟩ := (hs x).mp hx
  refine ⟨x, hxa, ?_⟩
  rintro y hy ⟨v, hv, hyv⟩
  exact minimal v ((hs v).mpr ⟨closed x hxU v hv, (M.mem_congr hyv (M.same_refl a)).mp hy⟩) hv

end Dots.Raw
