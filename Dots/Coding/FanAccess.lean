import Dots.Coding.Levels
import Dots.Coding.HistoryMap

namespace Dots
open FFL FirstOrder ZFOA ZFOA.History SetTheory ArithmeticPullback

/-- A fresh root over copies of the same tree preserves internal accessibility. -/
theorem fan_root {K F : Histories} {n : Nat} (h : RootSafe K n)
    (fan : ∀ s : List Nat, F.legal n s ↔ K.legal n s.tail) : RootSafe F n := by
  intro δ S legal edge
  have nil : ConeCode.decode 0 = [] := Denumerable.ofNat_encode ([] : List Nat)
  let q := fun x => Encodable.encode (0 :: ConeCode.decode x)
  have hq : Computable q := (Primrec.encode.comp
    (Primrec.list_cons.comp (Primrec.const 0) ConeCode.decode_primrec)).to_comp
  let Q := HistoryMap.graph hq
  let B : Semisentence ℒₒᵣ 1 := “x. ∃ y, !Q y x ∧ !δ y”
  have readB (x : Nat) : B.Eval ![x] Empty.elim ↔ K.legal n (ConeCode.decode x) := by
    simp [B, Q, Semiformula.eval_substs, HistoryMap.graph_spec, legal, fan, q, ConeCode.decode]
  let p := fun x => Encodable.encode (ConeCode.decode x).tail
  have hp : Computable p := (Primrec.encode.comp
    (Primrec.list_tail.comp ConeCode.decode_primrec)).to_comp
  let G := HistoryMap.graph hp
  let T : Semisentence ℒₒᵣ 2 := “y x. !S y x ∧ ¬ (x = 0)”
  have maps : HistoryMap.Maps δ B T S p := by
    constructor
    · intro x hx
      apply (readB _).mpr
      simpa [p, ConeCode.decode] using (fan _).mp ((legal x).mp hx)
    · intro y x _ _ e
      have ⟨s, ne⟩ : S.Eval ![y,x] Empty.elim ∧ x ≠ 0 := by
        simpa [T, Semiformula.eval_substs] using e
      obtain ⟨i, hi⟩ := (edge y x).mp s
      refine (edge _ _).mpr ⟨i, ?_⟩
      simp only [p, ConeCode.decode, Denumerable.ofNat_encode]
      change (ConeCode.decode y).tail = (ConeCode.decode x).tail ++ [i]
      rw [hi]
      cases hx : ConeCode.decode x with
      | nil => exact (ne ((Denumerable.eqv (List Nat)).symm.injective (hx.trans nil.symm))).elim
      | cons => rfl
  let σ : Sentence ℒₒᵣ := “!δ 0 ∧ (∀ x, ¬ !S 0 x) ∧ ∀ y, !S y 0 → !G 0 y”
  have std : Nat↓[ℒₒᵣ] ⊧ σ := by
    simp [σ, models_iff, Semiformula.eval_substs, G, HistoryMap.graph_spec, legal, edge,
      ConeCode.step, nil, F.empty]
    intro y i hi
    simp [p, hi]
  intro V _ _ _ _ hc elem
  let M := {x : V // x ∈ (ω : V)}
  have safe := h B S readB edge V hc elem
  have ⟨root, nz, first⟩ : δ.Eval ![(0 : M)] Empty.elim ∧
      (∀ x : M, ¬ S.Eval ![0,x] Empty.elim) ∧
      ∀ y : M, S.Eval ![y,0] Empty.elim → G.Eval ![0,y] Empty.elim := by
    simpa [M, σ, models_iff, Semiformula.eval_substs] using elem σ std
  have nonzero (y x : V) (hx : x ∈ domain (ω : V) δ)
      (e : two (ω : V) S y x) : y ≠ 0 := by
    rintro rfl
    apply nz ⟨x, (mem_domain.mp hx).1⟩
    apply (two_eval hc S 0 _).mp
    rwa [hc.val_zero]
  have root_mem : (0 : V) ∈ domain (ω : V) δ := hc.val_zero ▸ mem_domain.mpr
    ⟨(0 : M).property, (one_eval hc δ 0).mpr root⟩
  refine InternalAcc.intro_mem root_mem ?_
  intro y hy e
  let R := fun x z : V => x ≠ 0 ∧ HistoryMap.rel hp ω x z
  have defR : ℒₛₑₜ-relation R := by unfold R; definability
  refine InternalAcc.pullback defR ?_ safe ⟨?_, ?_⟩ hy
  · rintro x hx b hb ⟨nx,g⟩ z hz s
    let X : M := ⟨x, (mem_domain.mp hx).1⟩
    let Z : M := ⟨z, (mem_domain.mp hz).1⟩
    have t : two ω T z x := by
      apply (two_eval hc T Z X).mpr
      have ne : X ≠ 0 := fun eq => nx ((congrArg Subtype.val eq).trans hc.val_zero)
      simpa [T, Semiformula.eval_substs] using And.intro ((two_eval hc S Z X).mp s) ne
    obtain ⟨c, h₁, h₂, h₃⟩ := HistoryMap.simulation hp hc elem maps x hx b hb g z hz t
    exact ⟨c, h₁, h₂, nonzero z x hx s, h₃⟩
  · exact nonzero y 0 root_mem e
  · let Y : M := ⟨y, (mem_domain.mp hy).1⟩
    exact hc.val_zero ▸ (two_eval hc G 0 Y).mpr (first Y ((two_eval hc S Y 0).mp
      (by rwa [hc.val_zero])))

end Dots
