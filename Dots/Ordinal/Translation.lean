import Dots.Ordinal.Minimum
import Dots.Ordinal.Literal

namespace ZFOA

open FFL FirstOrder SetTheory Language

/-- Finite set-language definitions. The argument order is `[z,I]` for constants
and `[x,y,z,I]` for the graphs of binary operations, with output `z`. -/
structure ArithmeticGraphs where
  zero : SetTheorySemisentence 2
  one : SetTheorySemisentence 2
  add : SetTheorySemisentence 4
  mul : SetTheorySemisentence 4

namespace ArithmeticGraphs

variable (G : ArithmeticGraphs) {n m k : Nat}

private def eqAt (x y : Fin m) : SetTheorySemisentence m :=
  (show SetTheorySemisentence 2 from “a b. a = b”) ⇜ ![#x, #y]

private def memAt (x y : Fin m) : SetTheorySemisentence m :=
  (show SetTheorySemisentence 2 from “a b. a ∈ b”) ⇜ ![#x, #y]

/-- In the body of the two bounded existentials, x is #1 and y is #0. -/
private def pair (i : Fin m) (p q r : SetTheorySemisentence (m + 2)) : SetTheorySemisentence m :=
  ∃¹[memAt 0 i.succ] (∃¹[memAt 0 i.succ.succ] (p ⋏ (q ⋏ r)))

private def lift₂ (σ : Fin n → Fin m) (j : Fin n) := (σ j).succ.succ

/-- Graph of an arithmetic term in a target context: `σ` renames its variables,
`i` points to the common domain and `z` to the proposed value. -/
def term (G : ArithmeticGraphs) (t : ClosedSemiterm ℒₒᵣ n) {m : Nat} (σ : Fin n → Fin m) (i z : Fin m) :
    SetTheorySemisentence m :=
  match t with
  | .bvar j => eqAt z (σ j)
  | .fvar e => nomatch e
  | .func .zero _ => G.zero ⇜ ![#z, #i]
  | .func .one _ => G.one ⇜ ![#z, #i]
  | .func .add v => pair i (G.term (v 0) (lift₂ σ) i.succ.succ 1)
      (G.term (v 1) (lift₂ σ) i.succ.succ 0) (G.add ⇜ ![#1, #0, #z.succ.succ, #i.succ.succ])
  | .func .mul v => pair i (G.term (v 0) (lift₂ σ) i.succ.succ 1)
      (G.term (v 1) (lift₂ σ) i.succ.succ 0) (G.mul ⇜ ![#1, #0, #z.succ.succ, #i.succ.succ])

private def atom (r : ORing.Rel k) (v : Fin k → ClosedSemiterm ℒₒᵣ n)
    (σ : Fin n → Fin m) (i : Fin m) : SetTheorySemisentence m :=
  match k, r, v with
  | _, .eq, w => pair i (G.term (w 0) (lift₂ σ) i.succ.succ 1)
      (G.term (w 1) (lift₂ σ) i.succ.succ 0) (eqAt 1 0)
  | _, .lt, w => pair i (G.term (w 0) (lift₂ σ) i.succ.succ 1)
      (G.term (w 1) (lift₂ σ) i.succ.succ 0) (memAt 1 0)

private def render (G : ArithmeticGraphs) {n : Nat} (p : Semisentence ℒₒᵣ n) {m : Nat} (σ : Fin n → Fin m) (i : Fin m) :
    SetTheorySemisentence m :=
  match p with
  | ⊤ => ⊤
  | ⊥ => ⊥
  | .rel r v => G.atom r v σ i
  | .nrel r v => ∼(G.atom r v σ i)
  | p ⋏ q => G.render p σ i ⋏ G.render q σ i
  | p ⋎ q => G.render p σ i ⋎ G.render q σ i
  | ∀¹ p => ∀¹[memAt 0 i.succ] G.render p (0 :> (Fin.succ ∘ σ)) i.succ
  | ∃¹ p => ∃¹[memAt 0 i.succ] G.render p (0 :> (Fin.succ ∘ σ)) i.succ

/-- Append the domain as the final argument, preserving the source order. -/
def formula (p : Semisentence ℒₒᵣ n) : SetTheorySemisentence (n + 1) :=
  G.render p Fin.castSucc (Fin.last n)

def translate (L : Literal) : OrderFormula := ⟨G.formula L.δ, G.formula L.φ⟩

section Semantics

variable {M V : Type*} [ORingStructure M] [SetStructure V] {I : V} {c : M → V}

/-- Interpretation hypotheses in one set structure at one I, not an assertion
that ZF proves these hypotheses. The arithmetic structure need not be standard. -/
structure Correct (I : V) (c : M → V) : Prop where
  into : ∀ a, c a ∈ I
  onto : ∀ x ∈ I, ∃ a, c a = x
  inj : Function.Injective c
  lt : ∀ a b, c a ∈ c b ↔ a < b
  zero : ∀ z, G.zero.Eval ![z,I] Empty.elim ↔ z = c 0
  one : ∀ z, G.one.Eval ![z,I] Empty.elim ↔ z = c 1
  add : ∀ a b z, G.add.Eval ![c a,c b,z,I] Empty.elim ↔ z = c (a + b)
  mul : ∀ a b z, G.mul.Eval ![c a,c b,z,I] Empty.elim ↔ z = c (a * b)

private theorem eval_eqAt (b : Fin m → V) (x y : Fin m) :
    (eqAt x y).Eval b Empty.elim ↔ b x = b y := by simp [eqAt]

private theorem eval_memAt (b : Fin m → V) (x y : Fin m) :
    (memAt x y).Eval b Empty.elim ↔ b x ∈ b y := by simp [memAt]

variable {G}

private theorem eval_pair {b : Fin m → V} {i : Fin m} {p q r : SetTheorySemisentence (m + 2)}
    {x y : V} (hx : x ∈ b i) (hy : y ∈ b i)
    (hp : ∀ u v, p.Eval (v :> u :> b) Empty.elim ↔ u = x)
    (hq : ∀ u v, q.Eval (v :> u :> b) Empty.elim ↔ v = y) :
    (pair i p q r).Eval b Empty.elim ↔ r.Eval (y :> x :> b) Empty.elim := by
  simp [pair, eval_memAt, hp, hq, hx, hy]

theorem Correct.eval_term (h : G.Correct I c) (t : ClosedSemiterm ℒₒᵣ n)
    (e : Fin n → M) (b : Fin m → V) (σ : Fin n → Fin m) (i z : Fin m)
    (hi : b i = I) (he : ∀ j, b (σ j) = c (e j)) :
    (G.term t σ i z).Eval b Empty.elim ↔ b z = c (t.val e Empty.elim) := by
  induction t generalizing m with
  | bvar j => simp [term, eval_eqAt, he]
  | fvar x => cases x
  | func f v ih =>
    cases f with
    | zero => simp [term, hi, h.zero]; rfl
    | one => simp [term, hi, h.one]; rfl
    | add | mul =>
      rw [term]
      refine (eval_pair (x := c ((v 0).val e Empty.elim)) (y := c ((v 1).val e Empty.elim))
        (by rw [hi]; apply h.into) (by rw [hi]; apply h.into) ?_ ?_).trans ?_
      · intro u w
        simpa using ih 0 (w :> u :> b) (lift₂ σ) i.succ.succ 1 (by simp [hi]) (by simp [lift₂, he])
      · intro u w
        simpa using ih 1 (w :> u :> b) (lift₂ σ) i.succ.succ 0 (by simp [hi]) (by simp [lift₂, he])
      · simp [hi, h.add, h.mul]; rfl

private theorem Correct.eval_atom (h : G.Correct I c) (r : ORing.Rel k)
    (v : Fin k → ClosedSemiterm ℒₒᵣ n) (e : Fin n → M) (b : Fin m → V)
    (σ : Fin n → Fin m) (i : Fin m) (hi : b i = I) (he : ∀ j, b (σ j) = c (e j)) :
    (G.atom r v σ i).Eval b Empty.elim ↔ (Semiformula.rel (L := ℒₒᵣ) r v).Eval e Empty.elim := by
  cases r with
  | eq | lt =>
    rw [atom]
    refine (eval_pair (x := c ((v 0).val e Empty.elim)) (y := c ((v 1).val e Empty.elim))
      (by rw [hi]; apply h.into) (by rw [hi]; apply h.into) ?_ ?_).trans ?_
    · intro u w
      simpa using h.eval_term (v 0) e (w :> u :> b) (lift₂ σ) i.succ.succ 1
        (by simp [hi]) (by simp [lift₂, he])
    · intro u w
      simpa using h.eval_term (v 1) e (w :> u :> b) (lift₂ σ) i.succ.succ 0
        (by simp [hi]) (by simp [lift₂, he])
    · simp [eval_eqAt, eval_memAt, h.inj.eq_iff, h.lt]; rfl

private theorem Correct.eval_render (h : G.Correct I c) (p : Semisentence ℒₒᵣ n)
    (e : Fin n → M) (b : Fin m → V) (σ : Fin n → Fin m) (i : Fin m)
    (hi : b i = I) (he : ∀ j, b (σ j) = c (e j)) :
    (G.render p σ i).Eval b Empty.elim ↔ p.Eval e Empty.elim := by
  induction p using Semiformula.rec' generalizing m with
  | hverum | hfalsum => simp [render]
  | hrel r v => exact h.eval_atom r v e b σ i hi he
  | hnrel r v => simpa [render] using not_congr (h.eval_atom r v e b σ i hi he)
  | hand p q hp hq | hor p q hp hq =>
    simp [render, hp e b σ i hi he, hq e b σ i hi he]
  | hall p ih | hexs p ih =>
    have step (a : M) := ih (a :> e) (c a :> b) (0 :> (Fin.succ ∘ σ)) i.succ
      (by simp [hi]) (by intro j; cases j using Fin.cases <;> simp [he])
    simp [render, eval_memAt, hi]
    first
    | exact ⟨fun H a => (step a).mp (H (c a) (h.into a)), by
        intro H x hx
        obtain ⟨a,rfl⟩ := h.onto x hx
        exact (step a).mpr (H a)⟩
    | constructor
      · rintro ⟨x,hx,H⟩
        obtain ⟨a,rfl⟩ := h.onto x hx
        exact ⟨a,(step a).mp H⟩
      · rintro ⟨a,H⟩
        exact ⟨c a,h.into a,(step a).mpr H⟩

/-- The translation preserves truth for every assignment into the same domain I. -/
theorem Correct.eval_formula (h : G.Correct I c) (φ : Semisentence ℒₒᵣ n) (e : Fin n → M) :
    (G.formula φ).Eval ((c ∘ e) <: I) Empty.elim ↔ φ.Eval e Empty.elim := by
  exact h.eval_render φ e _ Fin.castSucc (Fin.last n) (by simp) (by simp)

theorem Correct.eval_domain (h : G.Correct I c) (L : Literal) (x : M) :
    (G.translate L).domain.Eval ![c x,I] Empty.elim ↔ L.δ.Eval ![x] Empty.elim := by
  exact h.eval_render L.δ ![x] ![c x,I] Fin.castSucc (Fin.last 1) rfl
    (by intro j; rw [Fin.eq_zero j]; rfl)

theorem Correct.eval_lt (h : G.Correct I c) (L : Literal) (x y : M) :
    (G.translate L).lt.Eval ![c x,c y,I] Empty.elim ↔ L.φ.Eval ![x,y] Empty.elim := by
  exact h.eval_render L.φ ![x,y] ![c x,c y,I] Fin.castSucc (Fin.last 2) rfl
    (by intro j; cases j using Fin.cases with
        | zero => rfl
        | succ j => rw [Fin.eq_zero j]; rfl)

end Semantics
end ArithmeticGraphs
end ZFOA
