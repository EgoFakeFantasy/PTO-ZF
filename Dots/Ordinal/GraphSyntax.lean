import Dots.Ordinal.Minimum

namespace ZFOA.GraphSyntax

open FFL FirstOrder SetTheory

def zero : SetTheorySemisentence 2 :=
  “z I. z ∈ I ∧ !isEmpty z”

def one : SetTheorySemisentence 2 :=
  “u I. u ∈ I ∧ ∃ z, !zero z I ∧ !isSucc u z”

/-- Unordered pair, allowing both entries to coincide. -/
def pair : SetTheorySemisentence 3 :=
  “p x y. ∀ t, t ∈ p ↔ t = x ∨ t = y”

/-- Kuratowski's ⟨x,y⟩ = {{x},{x,y}}. -/
def orderedPair : SetTheorySemisentence 3 :=
  “p x y. ∃ s t, !pair s x x ∧ !pair t x y ∧ !pair p s t”

def value : SetTheorySemisentence 3 :=
  “f x y. ∃ p ∈ f, !orderedPair p x y”

def funOn : SetTheorySemisentence 2 :=
  “f D. (∀ p ∈ f, ∃ x y, !orderedPair p x y) ∧
    (∀ x, x ∈ D ↔ ∃ y, !value f x y) ∧
    ∀ x y z, (!value f x y ∧ !value f x z) → y = z”

def rangeIn : SetTheorySemisentence 2 :=
  “f I. ∀ x y, !value f x y → y ∈ I”

/-- Both traces have domain S(a) and recurse on the first argument. -/
def traceDomain : SetTheorySemisentence 4 :=
  “I a b f. a ∈ I ∧ b ∈ I ∧ (∃ D, !isSucc D a ∧ !funOn f D) ∧ !rangeIn f I”

def addTrace : SetTheorySemisentence 4 :=
  “I a b f. !traceDomain I a b f ∧ (∃ z, !zero z I ∧ !value f z b) ∧
    ∀ i ∈ a, ∃ j, !isSucc j i ∧ ∀ d e, (!value f i d ∧ !value f j e) → !isSucc e d”

def add : SetTheorySemisentence 4 :=
  “a b c I. c ∈ I ∧ ∃ f, !addTrace I a b f ∧ !value f a c”

def mulTrace : SetTheorySemisentence 4 :=
  “I a b f. !traceDomain I a b f ∧ (∃ z, !zero z I ∧ !value f z z) ∧
    ∀ i ∈ a, ∃ j, !isSucc j i ∧ ∀ d e, (!value f i d ∧ !value f j e) → !add d b e I”

def mul : SetTheorySemisentence 4 :=
  “a b c I. c ∈ I ∧ ∃ f, !mulTrace I a b f ∧ !value f a c”

/-! The witnesses below are elements of the structure, not external finite lists.
No set-theoretic axioms are needed to read off the meaning of the formulas. -/

variable {V : Type*} [SetStructure V]

def IsZero (z I : V) : Prop := z ∈ I ∧ ∀ t, t ∉ z

def Succ (a b : V) : Prop := ∀ t, t ∈ b ↔ t = a ∨ t ∈ a

def IsPair (p x y : V) : Prop := ∀ t, t ∈ p ↔ t = x ∨ t = y

def IsOrderedPair (p x y : V) : Prop :=
  ∃ s t, IsPair s x x ∧ IsPair t x y ∧ IsPair p s t

def Value (f x y : V) : Prop := ∃ p ∈ f, IsOrderedPair p x y

def FunOn (f D : V) : Prop :=
  (∀ p ∈ f, ∃ x y, IsOrderedPair p x y) ∧
  (∀ x, x ∈ D ↔ ∃ y, Value f x y) ∧
  ∀ x y z, (Value f x y ∧ Value f x z) → y = z

def RangeIn (f I : V) : Prop := ∀ x y, Value f x y → y ∈ I

def TraceDomain (I a b f : V) : Prop :=
  a ∈ I ∧ b ∈ I ∧ (∃ D, Succ a D ∧ FunOn f D) ∧ RangeIn f I

def AddTrace (I a b f : V) : Prop :=
  TraceDomain I a b f ∧ (∃ z, IsZero z I ∧ Value f z b) ∧
  ∀ i ∈ a, ∃ j, Succ i j ∧ ∀ d e, (Value f i d ∧ Value f j e) → Succ d e

def Adds (a b c I : V) : Prop := c ∈ I ∧ ∃ f, AddTrace I a b f ∧ Value f a c

def MulTrace (I a b f : V) : Prop :=
  TraceDomain I a b f ∧ (∃ z, IsZero z I ∧ Value f z z) ∧
  ∀ i ∈ a, ∃ j, Succ i j ∧ ∀ d e, (Value f i d ∧ Value f j e) → Adds d b e I

theorem eval_isEmpty (z : V) : isEmpty.Eval ![z] Empty.elim ↔ ∀ t, t ∉ z := by
  simp [isEmpty]

theorem eval_isSucc (a b : V) : isSucc.Eval ![b,a] Empty.elim ↔ Succ a b := by
  simp [isSucc, Succ]

theorem eval_zero (z I : V) : zero.Eval ![z,I] Empty.elim ↔ IsZero z I := by
  simp [zero, IsZero, Semiformula.eval_substs, eval_isEmpty]

theorem eval_one (u I : V) : one.Eval ![u,I] Empty.elim ↔
    u ∈ I ∧ ∃ z, IsZero z I ∧ Succ z u := by
  simp [one, Semiformula.eval_substs, eval_zero, eval_isSucc]

theorem eval_pair (p x y : V) : pair.Eval ![p,x,y] Empty.elim ↔ IsPair p x y := by
  simp [pair, IsPair]

theorem eval_orderedPair (p x y : V) : orderedPair.Eval ![p,x,y] Empty.elim ↔
    IsOrderedPair p x y := by
  simp [orderedPair, IsOrderedPair, Semiformula.eval_substs, eval_pair]

theorem eval_value (f x y : V) : value.Eval ![f,x,y] Empty.elim ↔ Value f x y := by
  simp [value, Value, Semiformula.eval_substs, eval_orderedPair]

theorem eval_funOn (f D : V) : funOn.Eval ![f,D] Empty.elim ↔ FunOn f D := by
  simp [funOn, FunOn, Semiformula.eval_substs, eval_orderedPair, eval_value]

theorem eval_rangeIn (f I : V) : rangeIn.Eval ![f,I] Empty.elim ↔ RangeIn f I := by
  simp [rangeIn, RangeIn, Semiformula.eval_substs, eval_value]

theorem eval_traceDomain (I a b f : V) : traceDomain.Eval ![I,a,b,f] Empty.elim ↔
    TraceDomain I a b f := by
  simp [traceDomain, TraceDomain, Semiformula.eval_substs, eval_isSucc, eval_funOn, eval_rangeIn]

theorem eval_addTrace (I a b f : V) : addTrace.Eval ![I,a,b,f] Empty.elim ↔
    AddTrace I a b f := by
  simp [addTrace, AddTrace, Semiformula.eval_substs, eval_traceDomain, eval_zero, eval_value,
    eval_isSucc]

theorem eval_add (a b c I : V) : add.Eval ![a,b,c,I] Empty.elim ↔ Adds a b c I := by
  simp [add, Adds, Semiformula.eval_substs, eval_addTrace, eval_value]

theorem eval_mulTrace (I a b f : V) : mulTrace.Eval ![I,a,b,f] Empty.elim ↔
    MulTrace I a b f := by
  simp [mulTrace, MulTrace, Semiformula.eval_substs, eval_traceDomain, eval_zero, eval_value,
    eval_isSucc, eval_add]

theorem eval_mul (a b c I : V) : mul.Eval ![a,b,c,I] Empty.elim ↔
    c ∈ I ∧ ∃ f, MulTrace I a b f ∧ Value f a c := by
  simp [mul, Semiformula.eval_substs, eval_mulTrace, eval_value]

end ZFOA.GraphSyntax
