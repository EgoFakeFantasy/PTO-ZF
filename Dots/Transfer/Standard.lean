import Dots.Transfer.Binding
import Dots.Transfer.StandardCopy
import Dots.Transfer.StandardInk
import Dots.Transfer.StandardWrite
import Dots.Transfer.StandardFold
import Dots.Arithmetic.PairedTac

/-! Numerical certificates for public moves and the empty initial page. -/
namespace Dots.Ops
open Encodable FFL FirstOrder ZFOA

variable {n i : Nat} {a b : State}

theorem std_descend (ha : Reach n a) (hd : a.descend n i = some b) :
    (standard n).Drops (encode a) (encode b) ∧ (standard n).ctrl (encode b) = n := by
  have hb := ha.descend hd
  obtain ⟨_,down,rfl⟩ := State.descend_spec hd
  refine ⟨⟨std_cut ha hb,i,(Fields.pin_encode _ _).mpr rfl,?_⟩,Fields.ctrl_encode _⟩
  intro j hj
  apply (Fields.down_encode _ _ _).mpr
  rw [(Fields.pin_encode _ _).mp hj] at down
  exact down

theorem std_cases (n : Nat) : (standard n).Cases := by
  rintro _ _ ha ⟨b,a,rfl,rfl,step⟩
  have reach := reachCode_encode.mp ha
  rcases step.cases with ⟨_,hd⟩ | ⟨_,_,hw⟩ | ⟨_,_,hf⟩
  · exact .inl (std_descend reach hd).1
  · exact .inr (.inl (std_write reach hw))
  · exact .inr (.inr (std_fold reach hf))

theorem std_bounded (n : Nat) : (standard n).Bounded := by
  rintro _ ⟨a,ha,rfl⟩ i j
  simp only [standard, Fields.width_encode, Fields.same_encode, Fields.down_encode,
    List.contains_iff_mem]
  exact fun h => h.elim ha.sound.same_bounds ha.sound.down_bounds

variable {M : Type} [ORingStructure M]

/-- Substitute the numeral before transfer, so only the initial page, not
arbitrary points of the model, is required to have a standard name. -/
theorem Shared.seed {A : Ops M} (s : Shared n A) (h : ElemArithmetic M) :
    let z := ((↑(K.root n) : ClosedSemiterm ℒₒᵣ 0).val ![] Empty.elim : M)
    A.node z ∧ A.width z = 0 ∧ (∀ i j, ¬A.same z i j ∧ ¬A.down z i j) := by
  have hp : Paired (k := 1)
      (fun v => (standard n).node (v 0) ∧ (standard n).width (v 0) = 0 ∧
        ∀ i j, ¬(standard n).same (v 0) i j ∧ ¬(standard n).down (v 0) i j)
      (fun v => A.node (v 0) ∧ A.width (v 0) = 0 ∧
        ∀ i j, ¬A.same (v 0) i j ∧ ¬A.down (v 0) i j) := by paired [s]
  obtain ⟨φ,hs,ht⟩ := hp
  have init : φ.Eval ![K.root n] Empty.elim := by
    apply (hs _).mpr
    refine ⟨reachCode_encode.mpr (Reach.seed n),Fields.width_encode _,?_⟩
    simp [standard, K.root, Fields.same_encode, Fields.down_encode, Dots.seed]
  let σ : Sentence ℒₒᵣ := φ ⇜ ![(↑(K.root n) : ClosedSemiterm ℒₒᵣ 0)]
  have hn : Nat↓[ℒₒᵣ] ⊧ σ := by
    simpa [σ, models_iff, Semiformula.eval_substs] using init
  intro z
  apply (ht ![z]).mp
  simpa [σ, models_iff, Semiformula.eval_substs, z] using h σ hn

end Dots.Ops
