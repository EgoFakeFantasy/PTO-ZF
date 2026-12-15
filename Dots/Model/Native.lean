import Dots.Arithmetic.Elementary
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Arithmetic on names modulo eventual equality. The names need not represent
all functions on the sample space: finitary closure suffices for witnesses. -/

namespace ZFOA.Source
open FFL FirstOrder Filter

structure Native (X T : Type) where
  U : Ultrafilter X
  v : X → T → Nat
  closed : ∀ (k : Nat) (f : (Fin k → Nat) → Nat) (e : Fin k → T),
    ∃ t, ∀ᶠ x in (U : Filter X), v x t = f (v x ∘ e)

namespace Native
variable {X T : Type} (N : Native X T) {k n : Nat}

private def same : Setoid T where
  r a b := ∀ᶠ x in (N.U : Filter X), N.v x a = N.v x b
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun h => h.mono fun _ e => e.symm,
    fun h g => (h.and g).mono fun _ e => e.1.trans e.2⟩

def M : Type := Quotient N.same

def num : T → N.M := Quotient.mk N.same

theorem surj : Function.Surjective N.num := Quotient.mk_surjective

theorem eq_iff (a b : T) : N.num a = N.num b ↔
    ∀ᶠ x in (N.U : Filter X), N.v x a = N.v x b := Quotient.eq

noncomputable section

/-- A representative is used only inside eventual assertions. -/
private def coord (x : X) (a : N.M) := N.v x (Quotient.out a)

private theorem coord_num (t : T) :
    ∀ᶠ x in (N.U : Filter X), N.coord x (N.num t) = N.v x t :=
  (N.eq_iff _ t).mp (Quotient.out_eq (N.num t))

private theorem eq_coord (a b : N.M) : a = b ↔
    ∀ᶠ x in (N.U : Filter X), N.coord x a = N.coord x b := by
  have hn (c : N.M) : N.num (Quotient.out c) = c := Quotient.out_eq c
  simpa only [hn, coord] using N.eq_iff (Quotient.out a) (Quotient.out b)

private def op (f : (Fin k → Nat) → Nat) (e : Fin k → N.M) : N.M :=
  N.num (N.closed k f (Quotient.out ∘ e)).choose

private theorem coord_op (f : (Fin k → Nat) → Nat) (e : Fin k → N.M) :
    ∀ᶠ x in (N.U : Filter X), N.coord x (N.op f e) = f (N.coord x ∘ e) := by
  let h := N.closed k f (Quotient.out ∘ e)
  exact ((N.coord_num h.choose).and h.choose_spec).mono fun _ g => g.1.trans g.2

instance : ORingStructure N.M where
  zero := N.op (fun _ => 0) ![]
  one := N.op (fun _ => 1) ![]
  add a b := N.op (fun z => z 0 + z 1) ![a,b]
  mul a b := N.op (fun z => z 0 * z 1) ![a,b]
  lt a b := ∀ᶠ x in (N.U : Filter X), N.coord x a < N.coord x b

private theorem coord_val (t : ClosedSemiterm ℒₒᵣ n) (e : Fin n → N.M) :
    ∀ᶠ x in (N.U : Filter X),
      N.coord x (t.val e Empty.elim) = t.val (N.coord x ∘ e) Empty.elim := by
  induction t with
  | bvar i => exact Eventually.of_forall fun _ => rfl
  | fvar i => cases i
  | func f v ih =>
    let u := Semiterm.val e Empty.elim ∘ v
    have hop : Tarski.Structure.func f u = N.op (Tarski.Structure.func f) u := by
      cases f with
      | zero | one => rw [Matrix.empty_eq u]; rfl
      | add | mul => rw [Matrix.fun_eq_vec_two u]; rfl
    simp only [Semiterm.val_func]
    rw [hop]
    filter_upwards [N.coord_op (Tarski.Structure.func f) u, eventually_all.mpr ih] with x hx hi
    rw [hx, show N.coord x ∘ u = Semiterm.val (N.coord x ∘ e) Empty.elim ∘ v from funext hi]

private theorem atom (r : Language.ORing.Rel k) (t : Fin k → ClosedSemiterm ℒₒᵣ n)
    (e : Fin n → N.M) :
    (Semiformula.rel (L := ℒₒᵣ) r t).Eval e Empty.elim ↔
    ∀ᶠ x in (N.U : Filter X),
      (Semiformula.rel (L := ℒₒᵣ) r t).Eval (N.coord x ∘ e) Empty.elim := by
  cases r with
  | eq | lt =>
    let a := (t 0).val e Empty.elim
    let b := (t 1).val e Empty.elim
    first
    | refine (N.eq_coord a b).trans ?_
    | refine (Iff.rfl : a < b ↔ ∀ᶠ x in (N.U : Filter X), N.coord x a < N.coord x b).trans ?_
    apply eventually_congr
    filter_upwards [N.coord_val (t 0) e, N.coord_val (t 1) e] with x ha hb
    unfold a b
    rw [ha, hb]
    rfl

/-- Choose a witness as a function of the finite tuple, not of the sample. -/
private theorem ex_coord (e : Fin n → N.M) (P : (Fin n → Nat) → Nat → Prop) :
    (∃ a, ∀ᶠ x in (N.U : Filter X), P (N.coord x ∘ e) (N.coord x a)) ↔
    ∀ᶠ x in (N.U : Filter X), ∃ y, P (N.coord x ∘ e) y := by
  constructor
  · rintro ⟨a, h⟩
    exact h.mono fun x hx => ⟨N.coord x a, hx⟩
  · intro h
    let f := fun w => Classical.epsilon (P w)
    refine ⟨N.op f e, ?_⟩
    filter_upwards [N.coord_op f e, h] with x hx hy
    rw [hx]
    exact Classical.epsilon_spec hy

private theorem all_coord (e : Fin n → N.M) (P : (Fin n → Nat) → Nat → Prop) :
    (∀ a, ∀ᶠ x in (N.U : Filter X), P (N.coord x ∘ e) (N.coord x a)) ↔
    ∀ᶠ x in (N.U : Filter X), ∀ y, P (N.coord x ∘ e) y := by
  simpa only [← not_forall, Ultrafilter.eventually_not, not_not] using
    not_congr (N.ex_coord e (fun w y => ¬ P w y))

private theorem los_coord (φ : Semisentence ℒₒᵣ n) (e : Fin n → N.M) :
    φ.Eval e Empty.elim ↔
      ∀ᶠ x in (N.U : Filter X), φ.Eval (N.coord x ∘ e) Empty.elim := by
  induction φ using Semiformula.rec' with
  | hverum => simp
  | hfalsum => simp [Filter.NeBot.ne]
  | hrel r t => exact N.atom r t e
  | hnrel r t => exact (not_congr (N.atom r t e)).trans Ultrafilter.eventually_not.symm
  | hand p q hp hq => exact (and_congr (hp e) (hq e)).trans eventually_and.symm
  | hor p q hp hq => exact (or_congr (hp e) (hq e)).trans Ultrafilter.eventually_or.symm
  | hall p ih =>
    simp only [Semiformula.eval_all, ih, Matrix.comp_vecCons'']
    exact N.all_coord e (fun w y => p.Eval (y :> w) Empty.elim)
  | hexs p ih =>
    simp only [Semiformula.eval_ex, ih, Matrix.comp_vecCons'']
    exact N.ex_coord e (fun w y => p.Eval (y :> w) Empty.elim)

/-- Łoś for arithmetic with any finite assignment of names. -/
theorem los (φ : Semisentence ℒₒᵣ n) (e : Fin n → T) :
    φ.Eval (N.num ∘ e) Empty.elim ↔
      ∀ᶠ x in (N.U : Filter X), φ.Eval (N.v x ∘ e) Empty.elim := by
  refine (N.los_coord φ _).trans (eventually_congr ?_)
  have h : ∀ᶠ x in (N.U : Filter X), ∀ i, N.coord x (N.num (e i)) = N.v x (e i) :=
    eventually_all.mpr fun i => N.coord_num (e i)
  filter_upwards [h] with x hx
  rw [show N.coord x ∘ (N.num ∘ e) = N.v x ∘ e from funext hx]

theorem lt_iff (a b : T) : N.num a < N.num b ↔
    ∀ᶠ x in (N.U : Filter X), N.v x a < N.v x b := by
  simpa using N.los “x y. x < y” ![a,b]

theorem add_iff (a b c : T) : N.num a + N.num b = N.num c ↔
    ∀ᶠ x in (N.U : Filter X), N.v x a + N.v x b = N.v x c := by
  simpa using N.los “x y z. x + y = z” ![a,b,c]

theorem mul_iff (a b c : T) : N.num a * N.num b = N.num c ↔
    ∀ᶠ x in (N.U : Filter X), N.v x a * N.v x b = N.v x c := by
  simpa using N.los “x y z. x * y = z” ![a,b,c]

theorem elem : ElemArithmetic N.M := by
  intro σ h
  simpa [models_iff, Matrix.empty_eq] using (N.los σ ![]).mpr
    (Eventually.of_forall fun _ => by simpa [models_iff, Matrix.empty_eq] using h)

end
end Native
end ZFOA.Source
