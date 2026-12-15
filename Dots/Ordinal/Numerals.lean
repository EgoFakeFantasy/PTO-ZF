import Foundation.FirstOrder.SetTheory.Universe
import Dots.Ordinal.GraphSyntax

namespace ZFOA.Standard

open FFL FirstOrder SetTheory ZFOA.GraphSyntax

private theorem mem_of_lt {m n : Nat} (h : m < n) :
    Universe.ofNat.{0} m ∈ Universe.ofNat n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero m h)
  | succ n ih =>
    apply Universe.mem_insert_iff.mpr
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | lt
    · exact Or.inl (congrArg Universe.ofNat e)
    · exact Or.inr (ih lt)

theorem nat_inj : Function.Injective Universe.ofNat.{0} := by
  intro m n e
  rcases lt_trichotomy m n with h | h | h
  · exact False.elim (Universe.wellFounded.irrefl.irrefl _ (e ▸ mem_of_lt h))
  · exact h
  · exact False.elim (Universe.wellFounded.irrefl.irrefl _ (e ▸ mem_of_lt h))

theorem nat_lt (m n : Nat) : Universe.ofNat.{0} m ∈ Universe.ofNat n ↔ m < n := by
  induction n with
  | zero => simp [Universe.ofNat]
  | succ n ih =>
    rw [Universe.ofNat, Universe.mem_insert_iff, nat_inj.eq_iff, ih]
    omega

theorem mem_nat (x : Universe.{0}) : x ∈ Universe.omega ↔ ∃ n, Universe.ofNat n = x := by
  simp only [Universe.omega, Universe.mem_mk, Set.mem_range]

theorem nat_mem (n : Nat) : Universe.ofNat.{0} n ∈ Universe.omega :=
  (mem_nat _).mpr ⟨n, rfl⟩

theorem succ_iff (n : Nat) (x : Universe.{0}) :
    Succ (Universe.ofNat n) x ↔ x = Universe.ofNat (n+1) := by
  rw [Universe.ofNat, Universe.ext_iff]
  simp only [Succ, Universe.mem_insert_iff]

theorem zero_iff (x : Universe.{0}) : IsZero x Universe.omega ↔ x = Universe.ofNat 0 := by
  constructor
  · exact fun h => Universe.isEmpty_iff_eq_empty.mp h.2
  · rintro rfl
    exact ⟨nat_mem 0, fun _ => Universe.mem_empty_iff⟩

theorem omega_domain : numberDomain.Eval ![Universe.omega.{0}] Empty.elim := by
  simp [numberDomain, inductiveSet, Semiformula.eval_substs, eval_isSucc, isSubsetOf]
  constructor
  · refine ⟨⟨Universe.empty, Universe.empty_mem_omega, fun _ => Universe.mem_empty_iff⟩, ?_⟩
    intro x hx
    exact ⟨x.insert x, Universe.omega_succ hx, fun _ => Universe.mem_insert_iff⟩
  · intro J z hz he hs x hx
    obtain ⟨n, rfl⟩ := (mem_nat x).mp hx
    clear hx
    induction n with
    | zero =>
      rw [Universe.isEmpty_iff_eq_empty.mp he] at hz
      exact hz
    | succ n ih =>
      obtain ⟨y, hy, h⟩ := hs _ ih
      exact (succ_iff n y).mp h ▸ hy

end ZFOA.Standard
