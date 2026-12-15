import Dots.Model.Raw

/-! Raw Kuratowski pairs need not be unique, but each code determines its
coordinates. Two covers therefore suffice to bound codes for a relation. -/
namespace Dots.Raw
open FFL FirstOrder SetTheory

variable {V : Type} [SetStructure V]

def KP (p a b : V) : Prop :=
  ∃ s t : V, (∀ z, z ∈ p ↔ z = s ∨ z = t) ∧
    (∀ z, z ∈ s ↔ z = a) ∧ (∀ z, z ∈ t ↔ z = a ∨ z = b)

instance KP.definable : ℒₛₑₜ-relation₃[V] KP := by unfold KP; definability

def Holds (R x y : V) : Prop := ∃ p ∈ R, KP p x y

instance Holds.definable : ℒₛₑₜ-relation₃[V] Holds := by unfold Holds; definability

variable {p a b c d : V}

/-- Every member of the code contains the first coordinate and no elements
other than the two coordinates. -/
private theorem KP.bounds (h : KP p a b) (z : V) (hz : z ∈ p) :
    a ∈ z ∧ ∀ x ∈ z, x = a ∨ x = b := by
  obtain ⟨s, t, hp, hs, ht⟩ := h
  rcases (hp z).mp hz with rfl | rfl
  · exact ⟨(hs a).mpr rfl, fun x hx => Or.inl ((hs x).mp hx)⟩
  · exact ⟨(ht a).mpr (.inl rfl), fun x => (ht x).mp⟩

private theorem KP.compare (h : KP p a b) (k : KP p c d) : a = c ∧ (b = c ∨ b = d) := by
  obtain ⟨s, t, hp, hs, ht⟩ := h
  exact ⟨((hs c).mp (k.bounds s ((hp s).mpr (.inl rfl))).1).symm,
    (k.bounds t ((hp t).mpr (.inr rfl))).2 b ((ht b).mpr (.inr rfl))⟩

theorem KP.unique (h : KP p a b) (k : KP p c d) : a = c ∧ b = d := by
  obtain ⟨rfl, hb⟩ := h.compare k
  refine ⟨rfl, ?_⟩
  rcases hb with rfl | rfl
  · symm
    simpa only [or_self] using (k.compare h).2
  · rfl

private theorem cover_pairs (M : Raw V) (U : V) :
    ∃ C : V, ∀ a ∈ U, ∀ b ∈ U, ∃ p ∈ C, ∀ z, z ∈ p ↔ z = a ∨ z = b := by
  obtain ⟨C, hC⟩ := M.cover U
  refine ⟨C, fun a ha b hb => ?_⟩
  obtain ⟨q, hq⟩ := M.pair a b
  obtain ⟨p, hp, he⟩ := hC q (by
    intro z hz
    rcases (hq z).mp hz with rfl | rfl <;> assumption)
  exact ⟨p, hp, fun z => (he z).trans (hq z)⟩

theorem encode (M : Raw V) (U : V) (P : V → V → Prop) (hP : ℒₛₑₜ-relation P) :
    ∃ R : V, ∀ x y, Holds R x y ↔ x ∈ U ∧ y ∈ U ∧ P x y := by
  obtain ⟨C, hC⟩ := M.cover_pairs U
  obtain ⟨D, hD⟩ := M.cover_pairs C
  obtain ⟨R, hR⟩ := M.sep D (fun p => ∃ x ∈ U, ∃ y ∈ U, KP p x y ∧ P x y) (by definability)
  refine ⟨R, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨a, ha, b, hb, k, hab⟩ := ((hR p).mp hp).2
    obtain ⟨rfl, rfl⟩ := h.unique k
    exact ⟨ha, hb, hab⟩
  · rintro ⟨hx, hy, hxy⟩
    obtain ⟨s, hs, hsing⟩ := hC x hx x hx
    obtain ⟨t, ht, hpair⟩ := hC x hx y hy
    obtain ⟨p, hp, hcode⟩ := hD s hs t ht
    have h : KP p x y := ⟨s, t, hcode, by simpa only [or_self] using hsing, hpair⟩
    exact ⟨p, (hR p).mpr ⟨hp, x, hx, y, hy, h, hxy⟩, h⟩

end Dots.Raw
