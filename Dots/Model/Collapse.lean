import Dots.Model.Normalize
import Dots.Model.RawRows
import Dots.Model.RowCollapse
import Dots.Model.NumericBridge

/-! Project row witnesses to the equality quotient, keeping the minimum
hypotheses entirely on raw names. -/
namespace Dots.RawRows
open FFL FirstOrder SetTheory ZFOA ZFOA.Source

variable {M V : Type} [ORingStructure M] [SetStructure V] (A : RawRows M V)

/-- First failure of interpreted membership in an arbitrary raw set. -/
def MemMinimum : Prop :=
  ∀ W : V, (∃ i x, A.R i x ∧ ¬ Raw.Mem x W) →
    ∃ i, (∃ x, A.R i x ∧ ¬ Raw.Mem x W) ∧ ∀ j < i, ¬ ∃ x, A.R j x ∧ ¬ Raw.Mem x W

/-- Definable binary tests on the input and expected output rows. Parameters
are allowed, but neither the rows nor the arithmetic have to be definable in V. -/
def MixedMinimum : Prop :=
  ∀ f : M → M → M, (f = (· + ·) ∨ f = (· * ·)) → ∀ (b : M) (Q : V → V → Prop),
    (ℒₛₑₜ-relation Q) →
    let hit := fun i => ∃ x y, A.R i x ∧ A.R (f i b) y ∧ Q x y
    (∃ i, hit i) → ∃ i, hit i ∧ ∀ j < i, ¬ hit j

variable (hM : ElemArithmetic M) (N : Raw V)

include A hM N in
/-- Give the infinity proof its named type for normalized instance search. -/
theorem inf : Raw.Infinity V := A.infinity hM N

variable [Nonempty V] (hmin : A.MemMinimum)
local notation "π₀" => N.val (A.inf hM N)

/-- The row relation is the direct image, not a choice of raw representatives. -/
def rows : Rows M (N.Normalized (A.inf hM N)) where
  R i x := ∃ u, A.R i u ∧ π₀ u = x
  I := π₀ A.I
  total i := by
    obtain ⟨u, hu⟩ := A.total i
    exact ⟨_, u, hu, rfl⟩
  openMem := by
    rintro i _ z ⟨u, hu, rfl⟩ hz
    obtain ⟨v, rfl⟩ := N.val_surjective (A.inf hM N) z
    obtain ⟨w, hw, hvw⟩ := (N.val_mem_iff _ _ _).mp hz
    obtain ⟨j, hj, hwj⟩ := A.openMem hu hw
    exact ⟨j, hj, w, hwj, ((N.val_eq_iff _ _ _).mpr hvw).symm⟩
  pack := by
    rintro i _ ⟨u, hu, rfl⟩ j hj
    obtain ⟨w, hw, hw'⟩ := A.pack hu j hj
    exact ⟨_, ⟨w, hw, rfl⟩, (N.val_mem_iff _ _ _).mpr ⟨w, hw', N.same_refl w⟩⟩
  inside i := by
    obtain ⟨u, hu⟩ := A.total i
    exact ⟨_, ⟨u, hu, rfl⟩, (N.val_mem_iff _ _ _).mpr (A.mem_I N hu)⟩
  cover := by
    intro x hx
    obtain ⟨u, rfl⟩ := N.val_surjective (A.inf hM N) x
    obtain ⟨v, hv, huv⟩ := (N.val_mem_iff _ _ _).mp hx
    obtain ⟨i, hi⟩ := A.cover hv
    exact ⟨i, v, hi, ((N.val_eq_iff _ _ _).mpr huv).symm⟩
  uniqueMin := by
    rintro ⟨i, _, _, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hne⟩
    exact (hne ((N.val_eq_iff _ _ _).mpr (A.unique N hu hv))).elim
  memMin := by
    intro W
    obtain ⟨w, rfl⟩ := N.val_surjective (A.inf hM N) W
    rintro ⟨k, _, ⟨u, hu, rfl⟩, hn⟩
    obtain ⟨i, ⟨v, hv, hnv⟩, first⟩ := hmin w ⟨k, u, hu, mt (N.val_mem_iff _ _ _).mpr hn⟩
    refine ⟨i, ⟨_, ⟨v, hv, rfl⟩, mt (N.val_mem_iff _ _ _).mp hnv⟩, ?_⟩
    rintro j hj ⟨_, ⟨x, hx, rfl⟩, hn'⟩
    exact first j hj ⟨x, hx, mt (N.val_mem_iff _ _ _).mpr hn'⟩

/-- A raw representative for the canonical value chosen by `Rows.val`. -/
theorem rows_val_spec (i : M) :
    ∃ x, A.R i x ∧ π₀ x = ((A.rows hM N hmin).val hM i).val :=
  (A.rows hM N hmin).val_spec hM i

theorem rows_val_eq {i : M} {x : V} (hx : A.R i x) :
    ((A.rows hM N hmin).val hM i).val = π₀ x := by
  obtain ⟨u, hu, he⟩ := A.rows_val_spec hM N hmin i
  exact he.symm.trans ((N.val_eq_iff _ _ _).mpr (A.unique N hu hx))

private theorem definable_failure (inf : Raw.Infinity V) (φ : SetTheorySemisentence 4)
    (b w : N.Normalized inf) :
    ℒₛₑₜ-relation[V] (fun x y => ¬ φ.Eval ![N.val inf x, b, N.val inf y, w] Empty.elim) := by
  obtain ⟨u, rfl⟩ := N.val_surjective inf b
  obtain ⟨v, rfl⟩ := N.val_surjective inf w
  let P := fun x a y z => φ.Eval ![N.val inf x, N.val inf a, N.val inf y, N.val inf z] Empty.elim
  have hP : ℒₛₑₜ-relation₄ P := by
    apply Language.Definable.of_iff (N.definable_eval inf φ)
    intro t
    rw [Matrix.fun_eq_vec_four (N.val inf ∘ t)]
    rfl
  change ℒₛₑₜ-relation[V] (fun x y => ¬ P x u y v)
  clear_value P
  definability

/-- The same pullback works for either arithmetic graph. -/
private theorem firstFailure (hmixed : A.MixedMinimum) (f : M → M → M)
    (hf : f = (· + ·) ∨ f = (· * ·)) (b : M) (φ : SetTheorySemisentence 4) :
    let c := fun i => ((A.rows hM N hmin).val hM i).val
    NumericBridge.FirstFailure (fun i => φ.Eval ![c i, c b, c (f i b), ω] Empty.elim) := by
  let c := fun i => ((A.rows hM N hmin).val hM i).val
  let Q := fun x y => ¬ φ.Eval ![π₀ x, c b, π₀ y, ω] Empty.elim
  have bad (i : M) : (∃ x y, A.R i x ∧ A.R (f i b) y ∧ Q x y) ↔
      ¬ φ.Eval ![c i, c b, c (f i b), ω] Empty.elim := by
    constructor
    · rintro ⟨x, y, hx, hy, h⟩
      rw [show c i = _ from A.rows_val_eq hM N hmin hx,
        show c (f i b) = _ from A.rows_val_eq hM N hmin hy]
      exact h
    · intro h
      obtain ⟨x, hx, ex⟩ := A.rows_val_spec hM N hmin i
      obtain ⟨y, hy, ey⟩ := A.rows_val_spec hM N hmin (f i b)
      refine ⟨x, y, hx, hy, ?_⟩
      unfold Q
      rw [ex, ey]
      exact h
  simpa only [bad, not_not, NumericBridge.FirstFailure, c] using
    hmixed f hf b Q (definable_failure N _ φ (c b) ω)

theorem mixedMinimum (hmixed : A.MixedMinimum) :
    NumericBridge.MixedMinimum ((A.rows hM N hmin).val hM) where
  add b := A.firstFailure hM N hmin hmixed (· + ·) (.inl rfl) b graphs.add
  mul b := A.firstFailure hM N hmin hmixed (· * ·) (.inr rfl) b graphs.mul

end Dots.RawRows
