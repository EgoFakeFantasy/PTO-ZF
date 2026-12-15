import Dots.Lower.Induction
import Dots.Lower.Append
import Dots.Lower.FoldSafety

/-! The fixed-level induction. A real fold uses a paid witness, not an
induction hypothesis for a higher cursor. The proof-only splice is used
only *after* accessibility at the same cursor and control is available. -/
namespace Dots.Table
open FFL FirstOrder SetTheory ZFOA Value
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (D : Table V)

structure Cut (a b : V) : Prop where
  pages : b ∈ D.pages
  width : D.width b = D.width a
  dark : ∀ i ∈ D.width a, D.dark b i ↔ D.dark a i
  same : ∀ i j, D.same b i j → D.same a i j
  down : ∀ i j, D.down b i j → D.down a i j
  copy : D.Copy a b id
  off : ∀ i ∈ D.width a, D.off b i = D.off a i
  bound : ∀ i ∈ D.width a, D.bound b i = D.bound a i
  bridge : ∀ i ∈ D.width a, D.bridge b i → D.bridge a i

/-- An internally finite batch is given by its sequence of partial states.
No external list is assumed to enumerate the positions in this sequence. -/
def Writes (a z : V) : Prop :=
  ∃ k ∈ (ω : V), ∃ f : V → V, (ℒₛₑₜ-function₁ f) ∧ f k = z ∧ D.Cut a (f 0) ∧
    D.q (f 0) < D.q a ∧ (∀ i, D.pin (f 0) i ↔ D.pin a i) ∧
    ∀ i ∈ k, D.Append (f i) (f (succ i))

def Drops (a z : V) : Prop :=
  D.Cut a z ∧ ∃ i, D.pin z i ∧ ∀ j, D.pin a j → D.down a i j

def Case (n : Nat) (a z : V) : Prop :=
  D.Drops a z ∨ D.Writes a z ∨ ∃ c, D.Cut a c ∧ D.Return n a c z

structure Laws (n : Nat) : Prop extends D.Layout n where
  scope : ∀ a ∈ D.pages, ∀ i, D.pin a i → i ∈ D.width a
  unique : ∀ a ∈ D.pages, ∀ i j, D.pin a i → D.pin a j → i = j
  splice : ∀ a c z, D.join a c z → D.Splice a c z
  progress : ∀ a ∈ D.pages, (∀ z, D.Case n a z → z ∈ D.good) → a ∈ D.good

variable {D} {n : Nat} {a b α β : V}

theorem Cut.keep (h : D.Cut a b) (L : D.Layout n) (ok : D.Correct n a α) : D.Correct n b α := by
  refine ⟨⟨h.pages, h.width.symm ▸ ok.1.2.1, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [h.width]
    exact fun i hi => ⟨(ok.1.2.2.1 i hi).1, fun e => (ok.1.2.2.1 i hi).2 ((h.dark i hi).mp e)⟩
  · exact fun i j e => ok.1.2.2.2.1 i j (h.same i j e)
  · exact fun i j e => ok.1.2.2.2.2 i j (h.down i j e)
  · intro t ht
    rw [h.width] at ht
    exact h.copy.incoming (fun _ _ => rfl) ok.2.1 ht
  · rw [h.width]
    exact fun i hi => ok.keep L h.copy (fun _ _ => rfl) hi (h.off i hi) (h.bound i hi) (h.bridge i hi)

theorem Laws.focus_eq (L : D.Laws n) (ha : a ∈ D.pages) (hb : b ∈ D.pages)
    (pin : ∀ i, D.pin b i ↔ D.pin a i) (pre : Prefix (D.width a) α β) :
    D.focus b β = D.focus a α := by
  by_cases h : ∃ i, D.pin a i
  · obtain ⟨i,hi⟩ := h
    rw [D.focus_pin (L.unique b hb) ((pin i).mpr hi),D.focus_pin (L.unique a ha) hi,
      pre i (L.scope a ha i hi)]
  · exact (D.focus_none (fun i e => h ⟨i,(pin i).mp e⟩)).trans
      (D.focus_none (fun i e => h ⟨i,e⟩)).symm

/-- A descent moves the focus from the sky to a value, or into the
transitive closure of the previous value. -/
theorem Drops.lower (h : D.Drops a b) (L : D.Laws n) (ok : D.Correct n a α) :
    Lower (D.focus b α) (D.focus a α) := by
  obtain ⟨cut,i,hi,down⟩ := h
  rw [D.focus_pin (L.unique b cut.pages) hi]
  cases e : D.focus a α with
  | none => trivial
  | some x =>
    obtain ⟨j,hj,_,rfl⟩ := D.focus_some_iff.mp e
    exact (ok.1.2.2.2.2 _ _ (down j hj)).mem_tc (ok.1.2.2.1 j (L.scope a ok.1.1 j hj)).1

private theorem batch {k : V} (hk : k ∈ (ω : V)) (P : V → Prop)
    (hP : ℒₛₑₜ-predicate P) (init : P 0) (step : ∀ i ∈ k, P i → P (succ i)) : P k := by
  have h : ∀ i ∈ (ω : V), i ⊆ k → P i := by
    refine naturalNumber_induction (fun i => i ⊆ k → P i) (by definability) (fun _ => init) ?_
    exact fun i _ ih sub => step i (sub _ (mem_succ_self i)) (ih (subset_trans (by simp) sub))
  exact h k hk (subset_refl _)

private theorem invariant_def {A : V → V → Prop} {F : V → V → V → Prop} {Q : V → Prop}
    {f : V → V} (hA : ℒₛₑₜ-relation A) (hF : ℒₛₑₜ-relation₃ F) (hQ : ℒₛₑₜ-predicate Q)
    (hf : ℒₛₑₜ-function₁ f) (t : Option V) : ℒₛₑₜ-predicate (fun i => ∃ η, A (f i) η ∧
      (match t with | none => ∀ x, ¬ F (f i) η x | some x => F (f i) η x) ∧ Q (f i)) := by
  cases t <;> dsimp <;> definability

theorem Writes.good (h : D.Writes a b) (L : D.Laws n) (ok : D.Correct n a α)
    (low : ∀ z η, D.Correct n z η → D.focus z η = D.focus a α → D.q z < D.q a →
      z ∈ D.good ∧ D.Local z η) : b ∈ D.good := by
  obtain ⟨k,hk,f,hf,rfl,cut,lt,pin,step⟩ := h
  let P (i : V) := ∃ η, D.Correct n (f i) η ∧ D.focus (f i) η = D.focus a α ∧ D.q (f i) = D.q (f 0)
  have hq := D.q_def (D.q (f 0))
  have hp : ℒₛₑₜ-predicate P := by
    have h := invariant_def (D.correct_def n) D.focus_def hq hf (D.focus a α)
    unfold P
    generalize D.focus a α = t at h ⊢
    cases t with
    | some x => exact h
    | none => simp only [Option.eq_none_iff_forall_not_mem]; exact h
  have init : P 0 := ⟨α,cut.keep L.toLayout ok,
    L.focus_eq ok.1.1 cut.pages pin (fun _ _ => rfl),rfl⟩
  obtain ⟨η,correct,eq,q⟩ := batch hk P hp init (by
    rintro i hi ⟨ξ,hξ,e,q⟩
    have move := step i hi
    obtain ⟨γ,hγ,pre⟩ := move.extend L.toLayout hξ (low _ _ hξ e (q.trans_lt lt)).2
    exact ⟨γ,hγ,(L.focus_eq hξ.1.1 hγ.1.1 move.pin pre).trans e, move.q.trans q⟩)
  exact (low _ _ correct eq (q.trans_lt lt)).1

/-- The inner goal is proved at every assignment with the same focus and
counter before restoring an arbitrary compatible right extension. -/
theorem safety (L : D.Laws n) : ∀ a α, D.Correct n a α →
    a ∈ D.good ∧ D.Rest n (D.ctrl a) a α ∧ D.Local a α := by
  refine D.induction _ (by definability) ?_
  intro a α ok ih
  have same (p β) (hp : D.Correct n p β) (e : D.focus p β = D.focus a α) (q : D.q p = D.q a) :
      p ∈ D.good := by
    apply L.progress p hp.1.1
    intro z step
    rcases step with drop|write|⟨c,cut,fold⟩
    · exact (ih z β (drop.1.keep L.toLayout hp) (.inl (e ▸ drop.lower L hp))).1
    · apply write.good L hp
      intro b γ correct eq lt
      have prev := ih b γ correct (.inr ⟨eq.trans e,lt.trans_eq q⟩)
      exact ⟨prev.1,prev.2.2⟩
    · exact fold.good L.toLayout hp (cut.keep L.toLayout hp)
  have rest := ok.promise L.toLayout L.splice fun _ _ _ s pre hz =>
    same _ _ hz (L.focus_eq ok.1.1 hz.1.1 s.pin pre) s.q
  exact ⟨same a α ok rfl rfl,rest,ok.localTokens L.toLayout rest⟩

end Dots.Table
