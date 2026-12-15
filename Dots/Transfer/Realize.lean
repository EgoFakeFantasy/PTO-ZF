import Dots.Transfer.Read
import Dots.Transfer.Control
import Dots.Transfer.RulesTransfer

/-! Interpret the numerical fields by the *fixed* arithmetic graphs. The
control is the only field read as an external natural. -/
namespace Dots
open FFL FirstOrder SetTheory ZFOA ArithmeticPullback Read
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  [ORingStructure (N V)] {n : Nat} {A : Ops (N V)}
  (hc : graphs.Correct (ω : V) (fun x : N V => x.val))

include hc in
private theorem stages (s : Ops.Shared n A) (g : N V) :
    ∃ S : V → V → V → Prop, (ℒₛₑₜ-relation₃ S) ∧
      ∀ k i j : N V, S k.val i.val j.val ↔ A.link (A.stage g k) i j := by
  have stage := f2_def hc A.stage s.stage
  have link := p3_def hc A.link s.link
  refine ⟨fun k i j => p3 A.link (f2 A.stage g.val k) i j,by definability,?_⟩
  intro k i j
  simp only [f2_val,p3_val]

include hc in
private theorem sequence (s : Ops.Shared n A) (w : N V) :
    ∃ f : V → V, (ℒₛₑₜ-function₁ f) ∧ ∀ i : N V, f i.val = (A.seq w i).val := by
  have seq := f2_def hc A.seq s.seq
  exact ⟨f2 A.seq w.val,by definability,fun i => f2_val _ _ i⟩

include hc in
theorem realize (s : Ops.Shared n A) (h : ElemArithmetic (N V)) (pages good : V)
    (natural : ∀ x ∈ pages, x ∈ (ω : V)) (node : ∀ x : N V, x.val ∈ pages ↔ A.node x) :
    ∃ D : Table V, Binding D A n ∧ D.pages = pages ∧ D.good = good := by
  have ctrl := f1_def hc A.ctrl s.ctrl
  obtain ⟨q,defq,lim,small⟩ := Binding.control s h hc pages (f1 A.ctrl) natural node (f1_val _)
  have add : PairedFun (k := 2) (fun v => v 0 + v 1) (fun v : Fin 2 → N V => v 0 + v 1) :=
    (PairedFun.proj 0).add (PairedFun.proj 1)
  let D : Table V := {
    pages, good, q
    width := f1 A.width, ctrl := f1 A.ctrl
    pin := p2 A.pin, dark := p2 A.dark
    off := f2 A.off, bound := f2 A.bound, tick := f2 A.tick, idx := f2 A.idx
    bridge := p2 A.bridge, same := p3 A.same, down := p3 A.down
    add := f2 (· + ·), join := p3 A.Join
    w_def := f1_def hc _ s.width, c_def := ctrl, q_def := defq
    pin_def := p2_def hc _ s.pin, dark_def := p2_def hc _ s.dark
    off_def := f2_def hc _ s.off, bound_def := f2_def hc _ s.bound
    tick_def := f2_def hc _ s.tick, idx_def := f2_def hc _ s.idx
    bridge_def := p2_def hc _ s.bridge, same_def := p3_def hc _ s.same
    down_def := p3_def hc _ s.down, add_def := f2_def hc _ add
    join_def := p3_def hc _ s.join }
  have left : ∀ x : N V, 0 + x = x := by
    simpa [models_iff] using h “∀ x, 0 + x = x” (by simp [models_iff])
  refine ⟨D,?_,rfl,rfl⟩
  exact {
    zero := hc.val_zero, succ_eq := hc.val_add_one, lt := fun x y => (hc.lt_iff_mem x y).symm
    add := f2_val _ , zero_add := left, natural, node, width := f1_val _, ctrl := f1_val _
    limit := lim, small, pin := p2_val _, pinNat := fun _ _ hp => (p2_nat hp).2
    dark := p2_val _, off := f2_val _, bound := f2_val _, tick := f2_val _, idx := f2_val _
    bridge := p2_val _, same := p3_val _, down := p3_val _
    sameNat := fun _ _ _ he => (p3_nat he).2, downNat := fun _ _ _ he => (p3_nat he).2
    join := p3_val _, joinNat := fun _ _ _ he => p3_nat he
    stages := stages hc s, sequence := sequence hc s }

end Dots
