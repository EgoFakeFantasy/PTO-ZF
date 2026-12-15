import Dots.Ordinal.GraphSyntax
import Foundation.FirstOrder.SetTheory.Universe

namespace ZFOA.Standard

open FFL FirstOrder SetTheory ZFOA.GraphSyntax

private noncomputable def upair (a b : Universe.{0}) : Universe.{0} :=
  a.insert (b.insert Universe.empty)

private theorem upair_spec (a b : Universe.{0}) : IsPair (upair a b) a b := by
  intro t
  simp [upair]

private noncomputable def kuratowski (a b : Universe.{0}) : Universe.{0} :=
  upair (upair a a) (upair a b)

private theorem kuratowski_spec (a b : Universe.{0}) : IsOrderedPair (kuratowski a b) a b :=
  ⟨_, _, upair_spec a a, upair_spec a b, upair_spec _ _⟩

private theorem coordinates {p x y a b : Universe.{0}} (h : IsOrderedPair p x y)
    (h' : IsOrderedPair p a b) : x = a ∧ y = b := by
  have right {u v c d : Universe.{0}} (h₁ : IsOrderedPair p u v)
      (h₂ : IsOrderedPair p c d) : v = c ∨ v = d := by
    obtain ⟨s, t, _, ht, hp⟩ := h₁
    obtain ⟨r, w, hr, hw, hq⟩ := h₂
    have hv := (ht v).2 (Or.inr rfl)
    rcases (hq t).1 ((hp t).2 (Or.inr rfl)) with rfl | rfl
    · exact Or.inl (or_self_iff.mp ((hr v).1 hv))
    · exact (hw v).1 hv
  have left : x = a := by
    obtain ⟨s, t, hs, ht, hp⟩ := h
    obtain ⟨r, w, hr, _, hq⟩ := h'
    apply or_self_iff.mp ∘ (hr x).1
    rcases (hp r).1 ((hq r).2 (Or.inl rfl)) with rfl | rfl
    · exact (hs x).2 (Or.inl rfl)
    · exact (ht x).2 (Or.inl rfl)
  refine ⟨left, ?_⟩
  rcases right h h' with hy | hy
  · rcases right h' h with hb | hb
    · exact hy.trans (left.symm.trans hb.symm)
    · exact hb.symm
  · exact hy

noncomputable def graph {ι : Type} (x y : ι → Universe.{0}) : Universe.{0} :=
  Universe.mkFun fun i => kuratowski (x i) (y i)

theorem graph_value {ι : Type} (x y : ι → Universe.{0}) (a b : Universe.{0}) :
    Value (graph x y) a b ↔ ∃ i, x i = a ∧ y i = b := by
  constructor
  · rintro ⟨p, hp, hab⟩
    obtain ⟨i, rfl⟩ := Universe.mem_mkFun.mp hp
    exact ⟨i, coordinates (kuratowski_spec _ _) hab⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨_, Universe.mem_mkFun.mpr ⟨i, rfl⟩, kuratowski_spec _ _⟩

theorem graph_pairs {ι : Type} (x y : ι → Universe.{0}) :
    ∀ p ∈ graph x y, ∃ a b, IsOrderedPair p a b := by
  intro p hp
  obtain ⟨i, rfl⟩ := Universe.mem_mkFun.mp hp
  exact ⟨x i, y i, kuratowski_spec _ _⟩

end ZFOA.Standard
