import Dots.Arithmetic.Elementary
import Dots.Arithmetic.Omega

namespace ZFOA.Source.NumericBridge

open FFL FirstOrder SetTheory GraphSyntax

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  {M : Type*} [ORingStructure M]

local notation "D" => {x : V // x ∈ (ω : V)}

/-- If a query ever fails, it first fails at some argument of `M`. -/
def FirstFailure (P : M → Prop) : Prop :=
  (∃ a, ¬ P a) → ∃ a, ¬ P a ∧ ∀ i < a, P i

/-- Only two families of mixed predicates, each with one parameter `b`. The
queries ask for *existence* of the trace with the expected output, not for
uniqueness, and neither `val` nor the arithmetic operations need be coded in `V`. -/
structure MixedMinimum (val : M → D) : Prop where
  add : ∀ b, FirstFailure (fun a =>
    graphs.add.Eval ![(val a).val, (val b).val, (val (a + b)).val, ω] Empty.elim)
  mul : ∀ b, FirstFailure (fun a =>
    graphs.mul.Eval ![(val a).val, (val b).val, (val (a * b)).val, ω] Empty.elim)

/-! Common trace operations in the set model. -/

private def Run (b start : V) (step : V → V → Prop) (a z : V) : Prop :=
  z ∈ (ω : V) ∧ ∃ f, a ∈ (ω : V) ∧ b ∈ (ω : V) ∧ FunOn f (succ a) ∧ RangeIn f ω ∧
    Value f 0 start ∧ (∀ i ∈ a, ∀ d e, (Value f i d ∧ Value f (succ i) e) → step d e) ∧
    Value f a z

private theorem add_run (a b z : V) :
    Adds a b z ω ↔ Run b b Succ a z := by
  simp only [Adds, AddTrace, TraceDomain, Run, isZero_iff, succ_iff, exists_eq_left, and_assoc]

private theorem mul_run (a b z : V) :
    graphs.mul.Eval ![a,b,z,ω] Empty.elim ↔ Run b 0 (fun d e => Adds d b e ω) a z := by
  rw [graphs, eval_mul]
  simp only [MulTrace, TraceDomain, Run, isZero_iff, succ_iff, exists_eq_left, and_assoc]

private theorem value_insert {f a z i y : V} :
    Value (insert ⟨a,z⟩ₖ f) i y ↔ (i = a ∧ y = z) ∨ Value f i y := by
  simp only [value_iff_mem_kpair, mem_insert, kpair_iff]

/-- Extend a function whose domain is `A` by one fresh pair at `A` itself. -/
private theorem extend {f A z : V} (hf : FunOn f A) (hr : RangeIn f ω) (hz : z ∈ (ω : V)) :
    FunOn (insert ⟨A,z⟩ₖ f) (succ A) ∧ RangeIn (insert ⟨A,z⟩ₖ f) ω := by
  obtain ⟨pairs, dom, unique⟩ := hf
  have fresh (y : V) (h : Value f A y) : False := mem_irrefl A ((dom A).mpr ⟨y,h⟩)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact ⟨A,z,{A},{A,z},by simp [IsPair],by simp [IsPair],by simp [IsPair,kpair]⟩
    · exact pairs p h
  · intro i
    simp only [mem_succ_iff, dom, value_insert, exists_or, exists_and_left, exists_eq, and_true]
  · intro i y w
    simp only [value_insert]
    grind only
  · intro i y h
    exact (value_insert.mp h).elim (fun h => h.2.symm ▸ hz) (hr i y)

variable {b start a z w : V} {step : V → V → Prop}

private theorem Run.initial (hb : b ∈ (ω : V)) (hs : start ∈ (ω : V)) :
    Run b start step 0 start := by
  have empty : FunOn (∅ : V) 0 ∧ RangeIn (∅ : V) ω := by
    simp [FunOn, RangeIn, zero_def, value_iff_mem_kpair]
  obtain ⟨hf,hr⟩ := extend empty.1 empty.2 hs
  have h : Value (insert ⟨0,start⟩ₖ ∅) 0 start := value_insert.mpr (.inl ⟨rfl,rfl⟩)
  exact ⟨hs,_,zero_mem_ω,hb,hf,hr,h,fun _ hi => (not_mem_empty hi).elim,h⟩

private theorem Run.next (run : Run b start step a z) (hw : w ∈ (ω : V)) (go : step z w) :
    Run b start step (succ a) w := by
  obtain ⟨_,f,ha,hb,hf,hr,base,next,hz⟩ := run
  obtain ⟨hf',hr'⟩ := extend hf hr hw
  have last : Value (insert ⟨succ a,w⟩ₖ f) (succ a) w := value_insert.mpr (.inl ⟨rfl,rfl⟩)
  refine ⟨hw,_,ω_succ_closed ha,hb,hf',hr',value_insert.mpr (.inr base),?_,last⟩
  rintro i hi d e ⟨hd,he⟩
  have old := (value_insert.mp hd).resolve_left (fun h => ne_of_mem hi h.1)
  rcases mem_succ_iff.mp hi with rfl | hi
  · rw [hf.2.2 _ _ _ ⟨old,hz⟩,hf'.2.2 _ _ _ ⟨he,last⟩]
    exact go
  · exact next i hi d e ⟨old,(value_insert.mp he).resolve_left
      (fun h => ne_of_mem hi (succ_inj.mp h.1))⟩

/-- The comparison predicate mentions only two internal sets of ordered pairs.
Ordinary set-language induction suffices, even for nonstandard trace lengths. -/
private theorem Run.unique (det : ∀ d e e', step d e → step d e' → e = e')
    (r : Run b start step a z) (s : Run b start step a w) : z = w := by
  obtain ⟨_,f,ha,_,⟨_,df,uf⟩,_,bf,nf,hz⟩ := r
  obtain ⟨_,g,_,_,⟨_,dg,ug⟩,_,bg,ng,hw⟩ := s
  have agree : ∀ i ∈ (ω : V), ∀ x, Value f i x → Value g i x := by
    apply naturalNumber_induction
    · let φ : SetTheorySemisentence 3 := “i f g. ∀ x, !value f i x → !value g i x”
      exact ⟨Rew.embSubsts ![#0,&f,&g] ▹ φ, fun _ => by
        simp only [Semiformula.eval_embSubsts]
        simp [φ, Semiformula.eval_substs, eval_value]⟩
    · intro x hx
      exact (uf _ _ _ ⟨hx,bf⟩).symm ▸ bg
    · intro i _ ih x hx
      have hsucc := (df _).mpr ⟨x,hx⟩
      have hi : i ∈ a := by
        rcases mem_succ_iff.mp hsucc with h | h
        · exact h ▸ mem_succ_self i
        · exact (IsOrdinal.of_mem ha).transitive _ h _ (mem_succ_self i)
      obtain ⟨d,hd⟩ := (df _).mp (mem_succ_iff.mpr (.inr hi))
      obtain ⟨y,hy⟩ := (dg _).mp hsucc
      have eq := det d x y (nf i hi d x ⟨hd,hx⟩) (ng i hi d y ⟨ih d hd,hy⟩)
      exact eq.symm ▸ hy
  exact ug a z w ⟨agree a ha z hz,hw⟩

private theorem succ_det (d e e' : V) (h : Succ d e) (h' : Succ d e') : e = e' :=
  ((succ_iff _ _).mp h).trans ((succ_iff _ _).mp h').symm

private theorem add_det (b d e e' : V) (h : Adds d b e ω) (h' : Adds d b e' ω) : e = e' :=
  Run.unique succ_det ((add_run _ _ _).mp h) ((add_run _ _ _).mp h')

/-! Transfer only the elementary arithmetic needed to identify the endpoints. -/

private theorem FirstFailure.all {P : M → Prop} (first : FirstFailure P)
    (hM : ElemArithmetic M) (base : P 0) (next : ∀ i, P i → P (i + 1)) : ∀ a, P a := by
  have pred : ∀ a : M, a = 0 ∨ ∃ i, i < a ∧ a = i + 1 := by
    simpa [models_iff] using hM “∀ a, a = 0 ∨ ∃ i, i < a ∧ a = i + 1” (by
      simp only [models_iff]; intro a; cases a with
      | zero => exact .inl rfl
      | succ i => exact .inr ⟨i,Nat.lt_succ_self i,rfl⟩)
  intro a
  by_contra bad
  obtain ⟨x,hx,prior⟩ := first ⟨a,bad⟩
  rcases pred x with rfl | ⟨i,hi,rfl⟩
  · exact hx base
  · exact hx (next i (prior i hi))

private theorem run_correct (hM : ElemArithmetic M) (c : M → V)
    (into : ∀ i, c i ∈ (ω : V)) (zero : c 0 = 0) (successor : ∀ i, c (i + 1) = succ (c i))
    (hb : b ∈ (ω : V)) (g : M → M) (base : c (g 0) = start)
    (law : ∀ i, step (c (g i)) (c (g (i + 1))))
    (det : ∀ d e e', step d e → step d e' → e = e')
    (first : FirstFailure (fun i => Run b start step (c i) (c (g i)))) (i : M) (y : V) :
    Run b start step (c i) y ↔ y = c (g i) := by
  have expected : Run b start step (c i) (c (g i)) := by
    refine first.all hM ?_ ?_ i
    · rw [zero,base]
      exact Run.initial hb (base ▸ into (g 0))
    · intro j hj
      rw [successor]
      exact hj.next (into _) (law j)
  exact ⟨fun h => Run.unique det h expected, fun e => e.symm ▸ expected⟩

/-- The fixed set-language graphs, including both directions for arbitrary
outputs in `V`, interpret `M` on the full internal omega. -/
theorem correct (hM : ElemArithmetic M) (val : M → D) (bij : Function.Bijective val)
    (lt : ∀ a b, a < b ↔ (val a).val ∈ (val b).val) (mixed : MixedMinimum val) :
    graphs.Correct (ω : V) (fun a => (val a).val) := by
  let c (a : M) := (val a).val
  have into (a : M) : c a ∈ (ω : V) := (val a).property
  have onto (x : V) (hx : x ∈ (ω : V)) : ∃ a, c a = x := by
    obtain ⟨a,ha⟩ := bij.2 ⟨x,hx⟩
    exact ⟨a,congrArg Subtype.val ha⟩
  have inj : Function.Injective c := fun _ _ h => bij.1 (Subtype.ext h)
  have mem (x : V) (a : M) : x ∈ c a ↔ ∃ i, i < a ∧ x = c i := by
    constructor
    · intro hx
      obtain ⟨i,rfl⟩ := onto x (IsTransitive.ω.mem_trans hx (into a))
      exact ⟨i,(lt i a).mpr hx,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact (lt i a).mp hi
  have zero : c 0 = 0 := by
    have least : ∀ i : M, ¬ i < 0 := by
      simpa [models_iff] using hM “∀ i, ¬ i < 0” (by simp [models_iff])
    exact (isZero_iff _).mp ⟨into 0, by simp [mem, least]⟩
  have successor (a : M) : c (a + 1) = succ (c a) := by
    have below : ∀ i j : M, i < j + 1 ↔ i = j ∨ i < j := by
      simpa [models_iff] using hM “∀ i j, i < j + 1 ↔ i = j ∨ i < j”
        (by simp [models_iff]; omega)
    refine mem_ext fun x => ?_
    simp only [mem_succ_iff, mem, below, or_and_right, exists_or, exists_eq_left]
  have init : ∀ b : M, 0 + b = b ∧ 0 * b = 0 := by
    simpa [models_iff] using hM “∀ b, 0 + b = b ∧ 0 * b = 0” (by simp [models_iff])
  have recs : ∀ i b : M, (i + 1) + b = (i + b) + 1 ∧ (i + 1) * b = i * b + b := by
    simpa [models_iff] using hM “∀ i b, (i + 1) + b = (i + b) + 1 ∧ (i + 1) * b = i * b + b”
      (by simp [models_iff]; exact fun i b => ⟨Nat.succ_add i b, Nat.succ_mul i b⟩)
  have adds (a b : M) (y : V) : Adds (c a) (c b) y ω ↔ y = c (a + b) := by
    rw [add_run]
    refine run_correct hM c into zero successor (into b) (fun i => i + b)
      (congrArg c (init b).1) ?_ succ_det ?_ a y
    · intro i
      exact (succ_iff _ _).mpr ((congrArg c (recs i b).1).trans (successor _))
    · simpa only [graphs, eval_add, add_run, c] using mixed.add b
  refine ⟨into,onto,inj,fun a b => (lt a b).symm,?_,?_,?_,?_⟩
  · intro y
    exact (eval_zero _ _).trans ((isZero_iff y).trans (by rw [← zero]))
  · intro y
    have one : c 1 = succ (0 : V) := by rw [← (init 1).1,successor,zero]
    change GraphSyntax.one.Eval ![y,ω] Empty.elim ↔ y = c 1
    rw [one,eval_one]
    simp only [isZero_iff,exists_eq_left,succ_iff]
    exact ⟨And.right,fun h => ⟨h.symm ▸ ω_succ_closed zero_mem_ω,h⟩⟩
  · intro a b y
    exact (eval_add _ _ _ _).trans (adds a b y)
  · intro a b y
    refine (mul_run _ _ _).trans (run_correct hM c into zero successor (into b)
      (fun i => i * b) ((congrArg c (init b).2).trans zero) ?_ (add_det _) ?_ a y)
    · intro i
      exact (adds _ _ _).mpr (congrArg c (recs i b).2)
    · simpa only [mul_run,c] using mixed.mul b

end ZFOA.Source.NumericBridge
