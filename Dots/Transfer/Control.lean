import Dots.Transfer.Binding
import Dots.Transfer.Extension
import Dots.SetTheory.Definability

/-! The control bound is standard even when the page codes are not. Transfer
its finite disjunction of numeral tests, then read off a definable fibre at
each external index. -/
namespace Dots.Binding
open FFL FirstOrder SetTheory ZFOA

section
variable {M : Type} [ORingStructure M] {k : Nat}

private def mark : Nat → M
  | 0 => 0
  | i+1 => mark i + 1

private theorem pairedMark (i : Nat) :
    PairedFun (M := M) (k := k) (fun _ => i) (fun _ => mark i) := by
  induction i with
  | zero => exact PairedFun.zero
  | succ i ih => exact ih.add PairedFun.one

private theorem pairedBound {f : (Fin k → Nat) → Nat} {g : (Fin k → M) → M}
    (p : PairedFun f g) (n : Nat) :
    Paired (fun v => f v ≤ n) (fun v => ∃ i ≤ n, g v = mark i) := by
  induction n with
  | zero => simpa only [Nat.le_zero, exists_eq_left] using p.eq (pairedMark 0)
  | succ n ih =>
    have step (i : Nat) : i ≤ n+1 ↔ i ≤ n ∨ i = n+1 := by omega
    simp only [step, or_and_right, exists_or, exists_eq_left]
    exact ih.or (p.eq (pairedMark (n+1)))

private theorem mark_lt (h : ElemArithmetic M) (i j : Nat) :
    (mark i : M) < mark j ↔ i < j := by
  have p := (pairedMark (M := M) (k := 0) i).lt (pairedMark j)
  exact ⟨fun lt => by_contra fun hn => p.not.transfer h hn lt, p.transfer h⟩

end

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  [ORingStructure (N V)] {n : Nat} {A : Ops (N V)}

theorem control (shared : Ops.Shared n A) (h : ElemArithmetic (N V))
    (hc : graphs.Correct (ω : V) (fun x : N V => x.val))
    (pages : V) (ctrl : V → V) [ℒₛₑₜ-function₁ ctrl]
    (natural : ∀ x ∈ pages, x ∈ (ω : V)) (node : ∀ a : N V, a.val ∈ pages ↔ A.node a)
    (control : ∀ a : N V, ctrl a.val = (A.ctrl a).val) :
    ∃ q : V → Nat, (∀ i, ℒₛₑₜ-predicate fun x => q x = i) ∧
      (∀ a ∈ pages, q a ≤ n) ∧
      (∀ a ∈ pages, ∀ b ∈ pages, ctrl a ∈ ctrl b ↔ q a < q b) := by
  classical
  have bound := (shared.node.imp (pairedBound shared.ctrl n)).transferAll h (by
    intro v hv
    change Fields.ctrl (v 0) ≤ n
    obtain ⟨a,ha,e⟩ := hv
    rw [← e, Fields.ctrl_encode]
    exact ha.shape.now.q)
  let num (i : Nat) := (mark i : N V).val
  have lt (i j : Nat) : num i ∈ num j ↔ i < j :=
    (hc.lt (mark i) (mark j)).trans (mark_lt h i j)
  have inj : Function.Injective num := by
    intro i j e
    have t : i < j ↔ j < i := by rw [← lt, ← lt, e]
    omega
  have total (x : V) : ∃ i ≤ n, (if x ∈ pages then ctrl x else num 0) = num i := by
    by_cases hx : x ∈ pages
    · let a : N V := ⟨x, natural x hx⟩
      obtain ⟨i,hi,eq⟩ := bound ![a] ((node a).mp hx)
      exact ⟨i,hi,(ite_eq_left hx).trans ((control a).trans (congrArg Subtype.val eq))⟩
    · exact ⟨0,Nat.zero_le _,ite_eq_right hx⟩
  choose q limit spec using total
  refine ⟨q, ?_, fun a _ => limit a, ?_⟩
  · intro i
    have d : ℒₛₑₜ-predicate (fun x => (x ∈ pages ∧ ctrl x = num i) ∨
        (x ∉ pages ∧ num 0 = num i)) := by definability_only
    refine Language.Definable.of_iff d fun v => ?_
    by_cases hx : v 0 ∈ pages <;> simp [← inj.eq_iff, ← spec, hx]
  · have read (a : V) (ha : a ∈ pages) : ctrl a = num (q a) := by
      simpa only [ite_eq_left ha] using spec a
    intro a ha b hb
    rw [read a ha, read b hb, lt]

end Dots.Binding
