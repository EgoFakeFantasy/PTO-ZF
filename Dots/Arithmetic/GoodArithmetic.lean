import Dots.Ordinal.Standard

namespace ZFOA.GoodArithmetic

open FFL FirstOrder SetTheory

/-- The dummy parameter makes this a domain guard. -/
def guard : Semisentence ℒₒᵣ 1 :=
  “x. (∃ z, z = 0 ∧ ∀ y, y = 0 → y = z) ∧
      (∃ z, z = 1 ∧ ∀ y, y = 1 → y = z) ∧
      (∀ a b, ∃ z, z = a + b ∧ ∀ y, y = a + b → y = z) ∧
      (∀ a b, ∃ z, z = a * b ∧ ∀ y, y = a * b → y = z)”

theorem standard (x : Nat) : guard.Eval ![x] Empty.elim := by
  simp [guard]

variable {V : Type*} [SetStructure V] {n m : Nat}

private theorem lift_castSucc :
    (Fin.castSucc : Fin (n+1) → Fin (n+2)) = 0 :> (Fin.succ ∘ Fin.castSucc) := by
  funext j
  cases j using Fin.cases <;> rfl

private theorem eval_all (p : Semisentence ℒₒᵣ (n+1)) (b : Fin (n+1) → V) :
    (graphs.formula (∀¹ p)).Eval b Empty.elim ↔
      ∀ x ∈ b (Fin.last n), (graphs.formula p).Eval (x :> b) Empty.elim := by
  unfold ArithmeticGraphs.formula
  rw [lift_castSucc]
  simp_rw [imp_iff_not_or]
  rfl

private theorem eval_ex (p : Semisentence ℒₒᵣ (n+1)) (b : Fin (n+1) → V) :
    (graphs.formula (∃¹ p)).Eval b Empty.elim ↔
      ∃ x ∈ b (Fin.last n), (graphs.formula p).Eval (x :> b) Empty.elim := by
  unfold ArithmeticGraphs.formula
  rw [lift_castSucc]
  rfl

/-- In `#j = t`, the two bounded witnesses of the translated atom must both
be the assigned value of `#j`. This uses no functionality assumption about `t`. -/
private theorem eval_eq (j : Fin n) (t : ClosedSemiterm ℒₒᵣ n) (b : Fin (n+1) → V) :
    (graphs.formula “#j = !!t”).Eval b Empty.elim ↔
      b j.castSucc ∈ b (Fin.last n) ∧
      (graphs.term t (fun i => i.castSucc.succ.succ) (Fin.last n).succ.succ 0).Eval
        (b j.castSucc :> b j.castSucc :> b) Empty.elim := by
  change (∃ u ∈ b (Fin.last n), ∃ v ∈ b (Fin.last n), u = b j.castSucc ∧
    (graphs.term t (fun i => i.castSucc.succ.succ) (Fin.last n).succ.succ 0).Eval
      (v :> u :> b) Empty.elim ∧ u = v) ↔ _
  simp

private theorem eval_and (p q : Semisentence ℒₒᵣ n) (b : Fin (n+1) → V) :
    (graphs.formula (p ⋏ q)).Eval b Empty.elim ↔
      (graphs.formula p).Eval b Empty.elim ∧ (graphs.formula q).Eval b Empty.elim := Iff.rfl

/-- The negative atom in the uniqueness clause negates exactly the same graph
query as the positive atom in the existence clause. -/
private theorem eval_imp (j : Fin n) (t : ClosedSemiterm ℒₒᵣ n) (p : Semisentence ℒₒᵣ n)
    (b : Fin (n+1) → V) :
    (graphs.formula (“#j = !!t” 🡒 p)).Eval b Empty.elim ↔
      ((graphs.formula “#j = !!t”).Eval b Empty.elim →
        (graphs.formula p).Eval b Empty.elim) := by
  change (∼(graphs.formula “#j = !!t”) ⋎ graphs.formula p).Eval b Empty.elim ↔ _
  simp [imp_iff_not_or]

private theorem eval_var (j : Fin n) (σ : Fin n → Fin m) (i z : Fin m) (b : Fin m → V) :
    (graphs.term #j σ i z).Eval b Empty.elim ↔ b z = b (σ j) := Iff.rfl

private theorem eval_zero (σ : Fin n → Fin m) (i z : Fin m) (b : Fin m → V) :
    (graphs.term ‘0’ σ i z).Eval b Empty.elim ↔ graphs.zero.Eval ![b z,b i] Empty.elim := by
  change (graphs.zero ⇜ ![#z,#i]).Eval b Empty.elim ↔ _
  simp

private theorem eval_one (σ : Fin n → Fin m) (i z : Fin m) (b : Fin m → V) :
    (graphs.term ‘1’ σ i z).Eval b Empty.elim ↔ graphs.one.Eval ![b z,b i] Empty.elim := by
  change (graphs.one ⇜ ![#z,#i]).Eval b Empty.elim ↔ _
  simp

private theorem eval_add (a d : Fin n) (σ : Fin n → Fin m) (i z : Fin m) (b : Fin m → V) :
    (graphs.term ‘#a + #d’ σ i z).Eval b Empty.elim ↔
      b (σ a) ∈ b i ∧ b (σ d) ∈ b i ∧ graphs.add.Eval ![b (σ a),b (σ d),b z,b i] Empty.elim := by
  change (∃ u ∈ b i, ∃ v ∈ b i, u = b (σ a) ∧ v = b (σ d) ∧
    (graphs.add ⇜ ![#1,#0,#z.succ.succ,#i.succ.succ]).Eval (v :> u :> b) Empty.elim) ↔ _
  simp

private theorem eval_mul (a d : Fin n) (σ : Fin n → Fin m) (i z : Fin m) (b : Fin m → V) :
    (graphs.term ‘#a * #d’ σ i z).Eval b Empty.elim ↔
      b (σ a) ∈ b i ∧ b (σ d) ∈ b i ∧ graphs.mul.Eval ![b (σ a),b (σ d),b z,b i] Empty.elim := by
  change (∃ u ∈ b i, ∃ v ∈ b i, u = b (σ a) ∧ v = b (σ d) ∧
    (graphs.mul ⇜ ![#1,#0,#z.succ.succ,#i.succ.succ]).Eval (v :> u :> b) Empty.elim) ↔ _
  simp

/-- Existence and uniqueness as tested by the bounded quantifiers of the translation. -/
def UniqueIn (I : V) (P : V → Prop) : Prop := ∃ z ∈ I, P z ∧ ∀ y ∈ I, P y → y = z

theorem eval_guard (x I : V) : (graphs.formula guard).Eval ![x,I] Empty.elim ↔
    UniqueIn I (fun z => graphs.zero.Eval ![z,I] Empty.elim) ∧
    UniqueIn I (fun z => graphs.one.Eval ![z,I] Empty.elim) ∧
    (∀ a ∈ I, ∀ b ∈ I, UniqueIn I (fun z => graphs.add.Eval ![a,b,z,I] Empty.elim)) ∧
    (∀ a ∈ I, ∀ b ∈ I, UniqueIn I (fun z => graphs.mul.Eval ![a,b,z,I] Empty.elim)) := by
  simp +contextual [guard, eval_and, eval_imp, eval_all, eval_ex, eval_eq, eval_var, eval_zero,
    eval_one, eval_add, eval_mul, UniqueIn, and_assoc]

/-- The graph itself rules out further outputs outside the quantifier domain. -/
private theorem UniqueIn.value {I : V} {P : V → Prop} (h : UniqueIn I P)
    (mem : ∀ z, P z → z ∈ I) : ∃ c : {a : V // a ∈ I}, ∀ z, P z ↔ z = c.val := by
  obtain ⟨c,hc,hp,uniq⟩ := h
  exact ⟨⟨c,hc⟩, fun z => ⟨fun hz => uniq z (mem z hz) hz, fun e => e.symm ▸ hp⟩⟩

/-- The guard produces operations, not a proof of the arithmetic axioms.
The constants already witness nonemptiness, and the parameter `x` need not belong to `I`. -/
theorem correct {x I : V} (h : (graphs.formula guard).Eval ![x,I] Empty.elim) :
    ∃ _ : ORingStructure {a : V // a ∈ I},
      graphs.Correct I (fun a : {a : V // a ∈ I} => a.val) := by
  obtain ⟨h₀,h₁,ha,hm⟩ := (eval_guard x I).mp h
  obtain ⟨z,hz⟩ := h₀.value (fun y hy => ((GraphSyntax.eval_zero y I).mp hy).1)
  obtain ⟨u,hu⟩ := h₁.value (fun y hy => ((GraphSyntax.eval_one y I).mp hy).1)
  let D := {a : V // a ∈ I}
  choose add hadd using fun a b : D => (ha a.val a.property b.val b.property).value
    (fun y hy => ((GraphSyntax.eval_add a.val b.val y I).mp hy).1)
  choose mul hmul using fun a b : D => (hm a.val a.property b.val b.property).value
    (fun y hy => ((GraphSyntax.eval_mul a.val b.val y I).mp hy).1)
  let A : ORingStructure D :=
    { zero := z, one := u, add := add, mul := mul, lt := fun a b => a.val ∈ b.val }
  exact ⟨A, fun a => a.property, fun y hy => ⟨⟨y,hy⟩,rfl⟩, Subtype.val_injective,
    fun _ _ => Iff.rfl, hz, hu, hadd, hmul⟩

end ZFOA.GoodArithmetic
