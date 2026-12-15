import Dots.Lower.Table

/-! Each hidden dot carries a promise at its own clipped credit. `Rest (k+1)`
retains `Rest k` and adds the test for callers at control `k`. One witness
must agree on the entire lower ideal. -/
namespace Dots.Table
open FFL FirstOrder SetTheory ZFOA Value
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (D : Table V)

/-- `r h p β` tests restoring p at a ceiling h on the clipping credit. -/
def Paid (r : V → V → V → Prop) (a α i : V) : Prop :=
  ∀ z ∈ tokens (α ‘ i), ∃ p β, D.Matches a α i z p β ∧ r (D.bound a i) p β

def Ready (r : V → V → V → Prop) (a α : V) : Prop :=
  D.Val a α ∧ D.Incoming a α ∧ ∀ i ∈ D.width a, D.Paid r a α i

def Rest : Nat → V → V → V → Prop
  | 0 => fun _ _ _ => True
  | k+1 => fun h p β => Rest k h p β ∧
      ∀ c ξ z, D.q c = k → D.ctrl c ∈ h → D.ctrl c ∈ D.ctrl p →
        D.Ready (Rest k) c ξ → D.Fits p β c ξ z → z ∈ D.good

/-- At a surface point the key offset is zero. Its token set is chosen
before the next dot is known. A potential bridge is a separate obligation. -/
def Witness (n : Nat) (j α z β : V) : Prop :=
  ∃ p f, z = ⟨p,f⟩ₖ ∧ D.Surface p j ∧ D.Val p β ∧ Prefix j β α ∧
    Mask (fun x => D.down p x j) β f ∧ D.Rest n (D.ctrl p) p β

def Equation (n : Nat) (a α j : V) : Prop :=
  (∀ z, z ∈ tokens (α ‘ j) ↔ z ∈ Circle.I (dom (α ‘ j)) ∧ ∃ β, D.Witness n j α z β) ∧
  (D.bridge a j → ∀ z ∈ tokens (α ‘ j), ∃ β, D.Witness n j α z β ∧ range β ⊆ dom (α ‘ (succ j)))

def Correct (n : Nat) (a α : V) : Prop :=
  D.Val a α ∧ D.Incoming a α ∧ ∀ i ∈ D.width a,
    (D.off a i = 0 → D.Equation n a α i) ∧ (D.off a i ≠ 0 → D.Paid (D.Rest n) a α i)

variable {D} {n k : Nat} {p β h c ξ z a α i : V}

theorem Rest.use (r : D.Rest n h p β) (small : D.q c < n)
    (credit : D.ctrl c ∈ h) (drop : D.ctrl c ∈ D.ctrl p)
    (ready : D.Ready (D.Rest (D.q c)) c ξ) (fit : D.Fits p β c ξ z) : z ∈ D.good := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [Rest] at r
    rcases Nat.lt_succ_iff_lt_or_eq.mp small with lt|e
    · exact ih r.1 lt
    · rw [e] at ready
      exact r.2 c ξ z e credit drop ready fit

theorem Rest.intro (f : ∀ c ξ z, D.q c < n → D.ctrl c ∈ h → D.ctrl c ∈ D.ctrl p →
    D.Ready (D.Rest (D.q c)) c ξ → D.Fits p β c ξ z → z ∈ D.good) : D.Rest n h p β := by
  induction n with
  | zero => trivial
  | succ k ih =>
    refine ⟨ih fun c ξ z lt => f c ξ z (by omega),?_⟩
    intro c ξ z e
    simpa only [e] using f c ξ z (by omega)

/-- Restrict a promise to a smaller counter, to a smaller enclosing
budget, or to both. In particular this is how a copied surface dot hides. -/
theorem Rest.restrict {m : Nat} {g : V} (r : D.Rest n h p β)
    (le : ∀ c ∈ D.pages, D.q c < m → D.ctrl c ∈ g → D.ctrl c ∈ D.ctrl p →
      D.q c < n ∧ D.ctrl c ∈ h) : D.Rest m g p β := by
  apply Rest.intro
  intro c ξ z lt hg drop ready fit
  obtain ⟨small,credit⟩ := le c ready.1.1 lt hg drop
  exact r.use small credit drop ready fit

end Dots.Table
