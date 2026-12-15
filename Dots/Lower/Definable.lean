import Dots.Lower.Rest

namespace Dots.Table
open FFL FirstOrder SetTheory ZFOA Value
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (D : Table V)

attribute [local definability] Language.DefinableRel₅.comp

instance local_def : ℒₛₑₜ-relation D.Local := by unfold Local; definability_only

instance paid_def (r : V → V → V → Prop) [ℒₛₑₜ-relation₃ r] :
    ℒₛₑₜ-relation₃ (D.Paid r) := by unfold Paid Matches; definability_only

instance ready_def (r : V → V → V → Prop) [ℒₛₑₜ-relation₃ r] :
    ℒₛₑₜ-relation (D.Ready r) := by unfold Ready; definability_only

instance rest_def (n : Nat) : ℒₛₑₜ-relation₃ (D.Rest n) := by
  induction n with
  | zero => rw [Rest]; definability_only
  | succ k ih =>
    let Q := fun c => D.q c = k
    have hq : ℒₛₑₜ-predicate Q := D.q_def k
    rw [Rest]
    simp only [show ∀ c, D.q c = k ↔ Q c from fun _ => Iff.rfl]
    clear_value Q
    definability_only

instance witness_def (n : Nat) : ℒₛₑₜ-relation₄ (D.Witness n) := by unfold Witness; definability_only
instance equation_def (n : Nat) : ℒₛₑₜ-relation₃ (D.Equation n) := by unfold Equation; definability_only
instance correct_def (n : Nat) : ℒₛₑₜ-relation (D.Correct n) := by unfold Correct; definability_only

end Dots.Table
