module

public import Dots.History.Computable

@[expose] public section

namespace ZFOA.History

/-- The order-theoretic fields of `InternalKB.Decomposition`, with the alphabet
and node codes ranging over the entire ambient order. -/
structure ConeLaws (M : Type*) [LT M] (A : M → Prop) (root : M) (step ext kb : M → M → Prop)
    (key : M → M → M → Prop) : Prop where
  rooted : ∀ x, A x → x = root ∨ ext x root
  cover : ∀ p, A p → ∀ x, A x → ext x p → ∃ i, key p x i
  fiber : ∀ p, A p → ∀ i, (∃ x, A x ∧ key p x i) →
    ∃ c, A c ∧ step c p ∧ ∀ x, A x → key p x i → x = c ∨ ext x c
  last : ∀ p, A p → ∀ x, A x → (x = p ∨ ext x p) → ¬ kb p x
  siblings : ∀ p, A p → ∀ x, A x → ∀ y, A y → ∀ i j,
    key p x i → key p y j → i < j → ¬ kb y x

namespace ConeCode

abbrev decode := Denumerable.ofNat (List Nat)

def root := Encodable.encode ([] : List Nat)

theorem root_eq_zero : root = 0 := rfl

def ext (x p : Nat) : Prop := decode p <+: decode x ∧ decode p ≠ decode x

def step (x p : Nat) : Prop := ∃ i, decode x = decode p ++ [i]

def kb (x y : Nat) : Prop := KB (decode x) (decode y)

def key (p x i : Nat) : Prop := decode p ++ [i] <+: decode x

theorem step_iff (x p : Nat) : step x p ↔
    decode p <+: decode x ∧ (decode x).length = (decode p).length.succ := by
  constructor
  · rintro ⟨i, hi⟩
    rw [hi]
    exact ⟨List.prefix_append _ _, by simp⟩
  · rintro ⟨⟨s, hs⟩, hlen⟩
    rw [← hs, List.length_append] at hlen
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp (Nat.add_left_cancel hlen)
    exact ⟨i, hs.symm⟩

section
open Primrec

theorem decode_primrec : Primrec decode := Primrec.ofNat _

private theorem prefix_primrec : PrimrecRel (fun s t : List Nat => s <+: t) := by
  exact (Primrec.eq.comp fst (list_take.comp (list_length.comp fst) snd)).of_eq
    fun _ => List.prefix_iff_eq_take.symm

theorem ext_primrec : PrimrecRel ext := by
  exact (prefix_primrec.comp (decode_primrec.comp snd) (decode_primrec.comp fst)).and
    (Primrec.eq.comp (decode_primrec.comp snd) (decode_primrec.comp fst)).not

theorem step_primrec : PrimrecRel step := by
  have len := list_length.comp decode_primrec
  exact ((prefix_primrec.comp (decode_primrec.comp snd) (decode_primrec.comp fst)).and
    (Primrec.eq.comp (len.comp fst) (Primrec.succ.comp (len.comp snd)))).of_eq
    fun q => (step_iff q.1 q.2).symm

theorem key_primrec : PrimrecPred (fun q : Nat × Nat × Nat => key q.1 q.2.1 q.2.2) :=
  prefix_primrec.comp (list_concat.comp (decode_primrec.comp fst) (snd.comp snd))
    (decode_primrec.comp (fst.comp snd))

theorem key_computable : ComputablePred (fun q : Nat × Nat × Nat => key q.1 q.2.1 q.2.2) :=
  key_primrec.computablePred

end

theorem cone_iff (p x : Nat) : x = p ∨ ext x p ↔ decode p <+: decode x := by
  constructor
  · rintro (rfl | h)
    · exact List.prefix_refl _
    · exact h.1
  · intro h
    by_cases e : decode p = decode x
    · exact Or.inl ((Denumerable.eqv (List Nat)).symm.injective e.symm)
    · exact Or.inr ⟨h, e⟩

/-- No assumption of nonemptiness or well-foundedness is needed. Prefix closure
is used only to ensure that an occupied branch has a legal immediate child. -/
theorem coneLaws {H : List Nat → Prop} (closed : PrefixClosed H) :
    ConeLaws Nat (fun x => H (decode x)) root step ext kb key where
  rooted x _ := (cone_iff root x).mpr (by simp [decode, root])
  cover p _ x _ hx := by
    obtain ⟨⟨s, hs⟩, ne⟩ := hx
    cases s with
    | nil => exact (ne (by simpa using hs)).elim
    | cons i s => exact ⟨i, s, by simpa using hs⟩
  fiber p _ i occupied := by
    obtain ⟨z, hz, hzi⟩ := occupied
    refine ⟨Encodable.encode (decode p ++ [i]), ?_, ?_, ?_⟩
    · rw [decode, Denumerable.ofNat_encode]
      exact closed hzi hz
    · exact ⟨i, Denumerable.ofNat_encode _⟩
    · intro x _ hx
      apply (cone_iff _ _).mpr
      rw [decode, Denumerable.ofNat_encode]
      exact hx
  last p _ x _ hx := by
    rcases hx with rfl | ⟨h, ne⟩
    · exact irrefl_of KB _
    · exact asymm_of KB (extension h ne)
  siblings p _ x _ y _ i j hx hy hij := by
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    unfold kb
    rw [← hs, ← ht, List.append_assoc, List.append_assoc, List.singleton_append,
      List.singleton_append]
    exact asymm_of KB (History.siblings (decode p) hij s t)

end ConeCode
end ZFOA.History
