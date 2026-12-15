import Dots.Upper.Limit
import Dots.Model.Fabric

/-! The order and colour of a generic dot depend only on its alias class.
It suffices to construct roofs and formula cuts on names, before quotienting. -/
namespace Dots.Frame.Model
open Filter FFL FirstOrder SetTheory ZFOA.LogicBridge

variable {L : ZFOA.Literal} {ι : Type} (M : (Site.frame L ι).Model Site.sky)

def Down (u v : M.V) : Prop :=
  Quotient.lift₂ (fun a b => ∀ᶠ s in M.G.filter, Site.Down s.a (s.obj a) (s.obj b))
    (by
      intro a b c d ha hb
      apply propext
      apply eventually_congr
      exact (Eventually.and ha hb).mono fun _ h => by rw [h.1, h.2]) u.obj v.obj

def Black (u : M.V) : Prop :=
  Quotient.lift (fun a => ∀ᶠ s in M.G.filter, Site.Black s.a (s.obj a))
    (by
      intro a b ha
      apply propext
      apply eventually_congr
      exact Eventually.mono ha fun _ h => by rw [h]) u.obj

theorem down_iff (a b : (Site.frame L ι).Name) : M.Down (M.val a) (M.val b) ↔
    ∀ᶠ s in M.G.filter, Site.Down s.a (s.obj a) (s.obj b) := Iff.rfl

theorem black_iff (a : (Site.frame L ι).Name) : M.Black (M.val a) ↔
    ∀ᶠ s in M.G.filter, Site.Black s.a (s.obj a) := Iff.rfl

theorem Down.trans {M : (Site.frame L ι).Model Site.sky} {x y z : M.V}
    (h : M.Down x y) (k : M.Down y z) : M.Down x z := by
  obtain ⟨a,rfl⟩ := M.surj x
  obtain ⟨b,rfl⟩ := M.surj y
  obtain ⟨c,rfl⟩ := M.surj z
  rw [M.down_iff] at h k ⊢
  exact (h.and k).mono fun _ H => H.1.trans H.2

-- Instance search does not unfold `Site.frame` to match the domain of `Site.sky`.
instance skySetStructure : SetStructure M.V := instSetStructureV M
instance skyNonempty : Nonempty M.V := instNonemptyV M

def EdgeDown : Prop := ∀ a : Dots.Site L ι, ∀ x y, M.E a x y → a.Down x y

theorem mem_down (edge : M.EdgeDown) {x y : M.V} (h : x ∈ y) : M.Down x y := by
  obtain ⟨a,rfl⟩ := M.surj x
  obtain ⟨b,rfl⟩ := M.surj y
  exact (M.down_iff a b).mpr (((M.mem_iff a b).mp h).mono fun _ => edge _ _ _)

theorem regularity (edge : M.EdgeDown) :
    ∀ a : M.V, (∃ x, x ∈ a) → ∃ x ∈ a, ∀ y ∈ a, y ∉ x :=
  M.regular (Site.skySquares L ι) (Site.descent M edge)

def Roofs : Prop :=
  ∀ a b, ∃ p, M.Black (M.val p) ∧ M.Down (M.val a) (M.val p) ∧ M.Down (M.val b) (M.val p) ∧
    ∀ z, M.val z ∈ M.val p ↔ M.Down (M.val z) (M.val p)

def Cuts : Prop :=
  ∀ a b, M.Black (M.val b) → M.Down (M.val a) (M.val b) →
    ∀ (A : Core ℒₛₑₜ Nat 1) (env : Nat → (Site.frame L ι).Name),
    ∃ p, M.Down (M.val a) (M.val p) ∧ M.Down (M.val p) (M.val b) ∧
      ∀ z, M.val z ∈ M.val p ↔ M.Down (M.val z) (M.val p) ∧
        ∀ᶠ s in M.G.filter, (Site.frame L ι).force M.E A s.a (s.obj ∘ Sum.elim ![z] env)

/-- Enumerate the finitely many parameters of any definable test and choose
names for them once, independently of the tuple under test. -/
theorem nameFormula {k : Nat} {P : (Fin k → M.V) → Prop} (hp : (ℒₛₑₜ).Definable P) :
    ∃ (A : Core ℒₛₑₜ Nat k) (env : Nat → (Site.frame L ι).Name),
      ∀ v, A.readback.Eval v (M.val ∘ env) ↔ P v := by
  classical
  let : Inhabited M.V := ⟨M.val .seed⟩
  obtain ⟨φ,hφ⟩ := hp
  choose env he using fun i => M.surj (φ.enumerateFVar i)
  refine ⟨encode (Rew.rewriteMap φ.idxOfFVar ▹ φ), env, fun v => ?_⟩
  rw [show M.val ∘ env = φ.enumerateFVar from funext he]
  simp [Semiformula.eval_rewriteMap, hφ.iff]

def fabric (edge : M.EdgeDown) (roofs : M.Roofs) (cuts : M.Cuts) : Fabric M.V where
  down := M.Down
  black := M.Black
  trans := Down.trans
  edge := M.mem_down edge
  roof := by
    intro x y
    obtain ⟨a,rfl⟩ := M.surj x
    obtain ⟨b,rfl⟩ := M.surj y
    obtain ⟨p,hp,ha,hb,h⟩ := roofs a b
    exact ⟨M.val p,hp,ha,hb,M.surj.forall.mpr h⟩
  cut := by
    intro x y hy hxy P hp
    obtain ⟨a,rfl⟩ := M.surj x
    obtain ⟨b,rfl⟩ := M.surj y
    obtain ⟨A,env,hA⟩ := M.nameFormula hp
    obtain ⟨p,ha,hb,h⟩ := cuts a b hy hxy A env
    refine ⟨M.val p,ha,hb,M.surj.forall.mpr fun z => (h z).trans (and_congr_right fun _ => ?_)⟩
    rw [← M.truth]
    exact hA _

theorem raw (edge : M.EdgeDown) (roofs : M.Roofs) (cuts : M.Cuts) (collect : Collects M.V) :
    Raw M.V :=
  (M.fabric edge roofs cuts).raw collect (M.regularity edge)

end Dots.Frame.Model
