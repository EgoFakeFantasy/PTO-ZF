import Dots.Model.Pairs

/-! Bisimilarity is first-order on raw names. A definable class bisimulation
can be coded locally, without collecting the class of all related pairs. -/
namespace Dots.Raw
open FFL FirstOrder SetTheory

variable {V : Type} [SetStructure V]

def Bis (P : V → V → Prop) : Prop :=
  ∀ x y, P x y → (∀ u ∈ x, ∃ v ∈ y, P u v) ∧ (∀ v ∈ y, ∃ u ∈ x, P u v)

def Same (x y : V) : Prop := ∃ R, Bis (Holds R) ∧ Holds R x y

def Mem (x y : V) : Prop := ∃ u ∈ y, Same x u

instance Same.definable : ℒₛₑₜ-relation[V] Same := by unfold Same; definability

instance Mem.definable : ℒₛₑₜ-relation[V] Mem := by unfold Mem; definability

theorem same_bis : Bis (Same (V := V)) := by
  rintro x y ⟨R, hR, hxy⟩
  obtain ⟨forth, back⟩ := hR x y hxy
  constructor
  · intro u hu
    obtain ⟨v, hv, huv⟩ := forth u hu
    exact ⟨v, hv, R, hR, huv⟩
  · intro v hv
    obtain ⟨u, hu, huv⟩ := back v hv
    exact ⟨u, hu, R, hR, huv⟩

variable (M : Raw V) {x y z x' y' : V}
include M

private theorem common_envelope (x y : V) :
    ∃ U : V, x ∈ U ∧ y ∈ U ∧ ∀ a ∈ U, ∀ b ∈ a, b ∈ U := by
  obtain ⟨X, hx, hX⟩ := M.envelope x
  obtain ⟨Y, hy, hY⟩ := M.envelope y
  obtain ⟨p, hp⟩ := M.pair X Y
  obtain ⟨U, hU⟩ := M.union p
  refine ⟨U, (hU x).mpr ⟨X, (hp X).mpr (.inl rfl), hx⟩,
    (hU y).mpr ⟨Y, (hp Y).mpr (.inr rfl), hy⟩, ?_⟩
  intro a ha b hb
  obtain ⟨A, hA, haA⟩ := (hU a).mp ha
  refine (hU b).mpr ⟨A, hA, ?_⟩
  rcases (hp A).mp hA with rfl | rfl
  · exact hX a haA b hb
  · exact hY a haA b hb

/-- Restrict to the common envelope; both matching witnesses stay inside it. -/
theorem same_of_bis (P : V → V → Prop) (hP : ℒₛₑₜ-relation P) (bis : Bis P)
    (hxy : P x y) : Same x y := by
  obtain ⟨U, hx, hy, closed⟩ := M.common_envelope x y
  obtain ⟨R, hR⟩ := M.encode U P hP
  refine ⟨R, ?_, (hR x y).mpr ⟨hx, hy, hxy⟩⟩
  intro a b hab
  obtain ⟨ha, hb, h⟩ := (hR a b).mp hab
  obtain ⟨forth, back⟩ := bis a b h
  constructor
  · intro u hu
    obtain ⟨v, hv, huv⟩ := forth u hu
    exact ⟨v, hv, (hR u v).mpr ⟨closed a ha u hu, closed b hb v hv, huv⟩⟩
  · intro v hv
    obtain ⟨u, hu, huv⟩ := back v hv
    exact ⟨u, hu, (hR u v).mpr ⟨closed a ha u hu, closed b hb v hv, huv⟩⟩

theorem same_refl (x : V) : Same x x := by
  refine M.same_of_bis (fun a b => a = b) (by definability) ?_ rfl
  rintro a _ rfl
  exact ⟨fun u hu => ⟨u, hu, rfl⟩, fun u hu => ⟨u, hu, rfl⟩⟩

theorem same_symm (h : Same x y) : Same y x := by
  refine M.same_of_bis (fun a b => Same b a) (by definability) ?_ h
  intro a b hab
  exact (same_bis b a hab).symm

theorem same_trans (hxy : Same x y) (hyz : Same y z) : Same x z := by
  refine M.same_of_bis (fun a c => ∃ b, Same a b ∧ Same b c) (by definability) ?_
    ⟨y, hxy, hyz⟩
  rintro a c ⟨b, hab, hbc⟩
  constructor
  · intro u hu
    obtain ⟨v, hv, huv⟩ := (same_bis a b hab).1 u hu
    obtain ⟨w, hw, hvw⟩ := (same_bis b c hbc).1 v hv
    exact ⟨w, hw, v, huv, hvw⟩
  · intro w hw
    obtain ⟨v, hv, hvw⟩ := (same_bis b c hbc).2 w hw
    obtain ⟨u, hu, huv⟩ := (same_bis a b hab).2 v hv
    exact ⟨u, hu, v, huv, hvw⟩

theorem same_equivalence : Equivalence (Same (V := V)) :=
  ⟨M.same_refl, M.same_symm, M.same_trans⟩

theorem same_congr (hx : Same x x') (hy : Same y y') : Same x y ↔ Same x' y' :=
  ⟨fun h => M.same_trans (M.same_symm hx) (M.same_trans h hy),
    fun h => M.same_trans hx (M.same_trans h (M.same_symm hy))⟩

theorem mem_of_raw (h : x ∈ y) : Mem x y := ⟨x, h, M.same_refl x⟩

theorem mem_congr (hx : Same x x') (hy : Same y y') : Mem x y ↔ Mem x' y' := by
  constructor
  · rintro ⟨u, hu, hxu⟩
    obtain ⟨v, hv, huv⟩ := (same_bis y y' hy).1 u hu
    exact ⟨v, hv, (M.same_congr hx huv).mp hxu⟩
  · rintro ⟨v, hv, hxv⟩
    obtain ⟨u, hu, huv⟩ := (same_bis y y' hy).2 v hv
    exact ⟨u, hu, (M.same_congr hx huv).mpr hxv⟩

/-- Equal interpreted sections let us adjoin the single pair `(x, y)` to
bisimilarity. The resulting definable bisimulation is already contained in it. -/
theorem ext (h : ∀ z, Mem z x ↔ Mem z y) : Same x y := by
  refine M.same_of_bis (fun a b => Same a b ∨ a = x ∧ b = y) (by definability) ?_
    (.inr ⟨rfl, rfl⟩)
  intro a b hab
  have sections : ∀ u, Mem u a ↔ Mem u b := by
    rcases hab with hab | ⟨rfl, rfl⟩
    · exact fun u => M.mem_congr (M.same_refl u) hab
    · exact h
  constructor
  · intro u hu
    obtain ⟨v, hv, huv⟩ := (sections u).mp (M.mem_of_raw hu)
    exact ⟨v, hv, .inl huv⟩
  · intro v hv
    obtain ⟨u, hu, hvu⟩ := (sections v).mpr (M.mem_of_raw hv)
    exact ⟨u, hu, .inl (M.same_symm hvu)⟩

end Dots.Raw
