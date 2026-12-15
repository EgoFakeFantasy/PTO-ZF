import Dots.Coding.ConeCode
import Dots.Ordinal.Literal
import Dots.Arithmetic.Represent

namespace ZFOA.History
open FFL FirstOrder

/-- A fixed vocabulary for coded trees. The root is code zero. -/
structure ConeSyntax where
  step : Semisentence ℒₒᵣ 2
  ext : Semisentence ℒₒᵣ 2
  key : Semisentence ℒₒᵣ 3

namespace ConeSyntax
variable (C : ConeSyntax) (L : Literal)

def laws : Sentence ℒₒᵣ :=
  let A := L.δ
  let B := L.φ
  let E := C.ext
  let S := C.step
  let K := C.key
  “(∀ x, !A x → x = 0 ∨ !E x 0) ∧
   (∀ p x, !A p → !A x → !E x p → ∃ i, !K p x i) ∧
   (∀ p i, !A p → (∃ x, !A x ∧ !K p x i) →
     ∃ c, !A c ∧ !S c p ∧ ∀ x, !A x → !K p x i → x = c ∨ !E x c) ∧
   (∀ p x, !A p → !A x → (x = p ∨ !E x p) → ¬ !B p x) ∧
   (∀ p x y i j, !A p → !A x → !A y → !K p x i → !K p y j → i < j → ¬ !B y x)”

def Holds (M : Type*) [ORingStructure M] :=
  ConeLaws M (fun x => L.δ.Eval ![x] Empty.elim) 0
    (fun x y => C.step.Eval ![x,y] Empty.elim) (fun x y => C.ext.Eval ![x,y] Empty.elim)
    (fun x y => L.φ.Eval ![x,y] Empty.elim) (fun p x i => C.key.Eval ![p,x,i] Empty.elim)

theorem models_iff_holds (M : Type*) [ORingStructure M] : M↓[ℒₒᵣ] ⊧ C.laws L ↔ C.Holds L M := by
  simp [Holds, laws, models_iff]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a, fun p hp x => b p x hp, fun p hp i ⟨x,hx,k⟩ => c p i hp x hx k,
      fun p hp x => d p x hp, fun p hp x hx y hy i j => e p x y i j hp hx hy⟩
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a, fun p x hp => b p hp x, fun p i hp x hx k => c p hp i ⟨x,hx,k⟩,
      fun p x hp => d p hp x, fun p x y i j hp hx hy => e p hp x hx y hy i j⟩

theorem transfer {M : Type*} [ORingStructure M] (h : C.Holds L Nat)
    (elementary : ∀ σ : Sentence ℒₒᵣ, Nat↓[ℒₒᵣ] ⊧ σ → M↓[ℒₒᵣ] ⊧ σ) : C.Holds L M :=
  (C.models_iff_holds L M).mp (elementary _ ((C.models_iff_holds L Nat).mpr h))

structure Reads : Prop where
  step : ∀ x p : Nat, C.step.Eval ![x,p] Empty.elim ↔ ConeCode.step x p
  ext : ∀ x p : Nat, C.ext.Eval ![x,p] Empty.elim ↔ ConeCode.ext x p
  key : ∀ p x i : Nat, C.key.Eval ![p,x,i] Empty.elim ↔ ConeCode.key p x i

theorem exists_reads : ∃ C : ConeSyntax, C.Reads := by
  obtain ⟨s, hs⟩ := exists_binary_semisentence ConeCode.step_primrec.computablePred.to_re
  obtain ⟨e, he⟩ := exists_binary_semisentence ConeCode.ext_primrec.computablePred.to_re
  obtain ⟨f, hf, hdom⟩ := REPred.iff'.mp ConeCode.key_computable.to_re
  let g : List.Vector Nat 3 →. Nat := fun v => (f (v.get 0, v.get 1, v.get 2)).map fun _ => 0
  have args : Computable fun v : List.Vector Nat 3 => (v.get 0, v.get 1, v.get 2) :=
    Primrec.to_comp (by primrec)
  have hg : Nat.Partrec' g := Nat.Partrec'.of_part <|
    Partrec.map (hf.comp args) (Computable.const 0).to₂
  refine ⟨⟨s,e,∃¹ Arithmetic.codeOfPartrec' g⟩, hs, he, fun p x i => ?_⟩
  change (∃¹ Arithmetic.codeOfPartrec' g).Eval ![p,x,i] Empty.elim ↔ _
  rw [Semiformula.eval_ex]
  refine (exists_congr fun z => Arithmetic.codeOfPartrec'_spec hg (v := ![p,x,i]) (y := z)).trans ?_
  rw [← Part.dom_iff_mem]
  simpa [g] using (hdom (p,x,i)).symm

theorem standard {H : List Nat → Prop} (closed : PrefixClosed H) (reads : C.Reads)
    (dom : L.domain = fun x => H (ConeCode.decode x))
    (cmp : L.guarded = fun p => H (ConeCode.decode p.1) ∧ H (ConeCode.decode p.2) ∧
      ConeCode.kb p.1 p.2) : C.Holds L Nat := by
  have h := ConeCode.coneLaws closed
  have eq (x y : Nat) (hx : H (ConeCode.decode x)) (hy : H (ConeCode.decode y))
      (lt : L.φ.Eval ![x,y] Empty.elim) : ConeCode.kb x y := by
    have hh : L.guarded (x,y) := ⟨by rw [dom]; exact hx, by rw [dom]; exact hy, lt⟩
    rw [cmp] at hh
    exact hh.2.2
  change ConeLaws Nat L.domain _ _ _ _ _
  rw [dom]
  simp_rw [reads.step, reads.ext, reads.key]
  exact ⟨h.rooted, h.cover, h.fiber, fun p hp x hx cone lt => h.last p hp x hx cone (eq p x hp hx lt),
    fun p hp x hx y hy i j a b ij lt => h.siblings p hp x hx y hy i j a b ij (eq y x hy hx lt)⟩

end ConeSyntax
end ZFOA.History
