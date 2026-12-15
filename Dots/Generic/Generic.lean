import Dots.Generic.Kripke
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Ordinal.Family

/-! Countably branching Skolem names. A sample can settle any prescribed
finite family of requests, keeping their possibly infinite input tuples intact. -/

namespace Dots.Frame
open Filter

variable (F : Frame)

abbrev Val (a : F.Site) := Nat × F.Obj a
abbrev Rel := (a : F.Site) → (Nat → F.Val a) → F.Val a → Prop

def RStable (s : Nat) (R : F.Rel) : Prop :=
  ∀ ⦃a b : F.Site⦄ ⦃f : F.Obj a → F.Obj b⦄, F.Move s f →
    ∀ ⦃z : Nat → F.Val a⦄ ⦃y : F.Val a⦄, R a z y → R b (Prod.map id f ∘ z) (Prod.map id f y)

def Possible (s : Nat) (R : F.Rel) (a : F.Site) (z : Nat → F.Val a) : Prop :=
  ∃ (b : F.Site) (f : F.Obj a → F.Obj b) (y : F.Val b),
    F.Move (s + 1) f ∧ R b (Prod.map id f ∘ z) y

inductive Name where
  | seed
  | sk (s : Nat) (R : F.Rel) (h : F.RStable s R) (e : Nat → Name)

structure Sample where
  a : F.Site
  v : F.Name → F.Val a

structure Generic (Good : Nat → F.Site → Prop) where
  U : Ultrafilter F.Sample
  good (r : Nat) : ∀ᶠ x in (U : Filter F.Sample), Good r x.a
  witness {s : Nat} {R : F.Rel} (h : F.RStable s R) (e : Nat → F.Name) :
    (∀ᶠ x in (U : Filter F.Sample), F.Possible s R x.a (x.v ∘ e)) →
      ∃ t, ∀ᶠ x in (U : Filter F.Sample), R x.a (x.v ∘ e) (x.v t)

variable {F} {Good : Nat → F.Site → Prop} {s r : Nat} {R : F.Rel}

private noncomputable def Name.rank : F.Name → Ordinal.{0}
  | .seed => 0
  | .sk _ _ _ e => ⨆ i, Order.succ (rank (e i))

/-- All inputs of a request of rank at most `n.rank` survive an update at `n`. -/
private theorem Sample.inputs {x y : F.Sample} {f : F.Obj x.a → F.Obj y.a} {n : F.Name}
    (hv : ∀ u, u ≠ n → y.v u = Prod.map id f (x.v u))
    (h : F.RStable s R) (e : Nat → F.Name) (hle : (Name.sk s R h e).rank ≤ n.rank) :
    y.v ∘ e = Prod.map id f ∘ x.v ∘ e := by
  funext i
  have hi : (e i).rank < (Name.sk s R h e).rank :=
    (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun j => Order.succ (e j).rank) i)
  exact hv _ fun eq => hi.not_ge (eq ▸ hle)

private def Name.cost : F.Name → Nat
  | .seed => 0
  | .sk s _ _ _ => s + 1

private def Sample.settled (x : F.Sample) : F.Name → Prop
  | .seed => True
  | .sk s R h e => F.Possible s R x.a (x.v ∘ e) → R x.a (x.v ∘ e) (x.v (.sk s R h e))

/-- Overwriting a fresh maximal-rank name cannot affect an earlier request. -/
private theorem Sample.keep {x y : F.Sample} {f : F.Obj x.a → F.Obj y.a} {t n : F.Name}
    (hf : F.Move r f) (hv : ∀ u, u ≠ n → y.v u = Prod.map id f (x.v u))
    (hne : t ≠ n) (hlt : t.rank ≤ n.rank) (hc : t.cost ≤ r) (ht : x.settled t) :
    y.settled t := by
  cases t with
  | seed => trivial
  | sk s R h e =>
    change s + 1 ≤ r at hc
    simp only [Sample.settled] at ht ⊢
    rw [Sample.inputs hv h e hlt, hv _ hne]
    rintro ⟨b, g, w, hg, hw⟩
    exact h (F.weaken (Nat.le_of_succ_le hc) hf)
      (ht ⟨b, g ∘ f, w, F.comp (F.weaken hc hf) hg, hw⟩)

/-- Freeze the native coordinates and decide the existential on the dot tuple. -/
private theorem Squares.step (B : F.Squares Good) {a : F.Site} (ha : Good (r + 1) a)
    (h : F.RStable s R) (hc : s + 1 ≤ r) (z : Nat → F.Val a) :
    ∃ (b : F.Site) (f : F.Obj a → F.Obj b) (y : F.Val b), F.Move r f ∧ Good r b ∧
      (F.Possible s R b (Prod.map id f ∘ z) → R b (Prod.map id f ∘ z) y) := by
  let P : F.Pred Nat := fun b u => ∃ y, R b (fun i => ((z i).1, u i)) y
  have hp : F.Stable s P := by
    rintro b c g hg u ⟨y, hy⟩
    exact ⟨Prod.map id g y, h hg hy⟩
  obtain ⟨b, f, hf, hb, (⟨y, hy⟩ | hn)⟩ := B.decide hp hc ha (Prod.snd ∘ z)
  · exact ⟨b, f, y, hf, hb, fun _ => hy⟩
  · refine ⟨b, f, Prod.map id f (z 0), hf, hb, ?_⟩
    rintro ⟨c, g, y, hg, hy⟩
    exact (hn hg ⟨y, hy⟩).elim

variable (B : F.Squares Good)
  (start : ∀ r, ∃ a, Good r a ∧ Nonempty (F.Obj a))
include B start in
private theorem Squares.finite (d : Finset F.Name) (r : Nat) (hc : ∀ t ∈ d, t.cost ≤ r) :
    ∃ x : F.Sample, Good r x.a ∧ ∀ t ∈ d, x.settled t := by
  classical
  induction d using Finset.induction_on_max_value Name.rank generalizing r with
  | empty =>
    obtain ⟨a, ha, ⟨u⟩⟩ := start r
    exact ⟨⟨a, fun _ => (0, u)⟩, ha, by simp⟩
  | insert n d hn hl ih =>
    simp only [Finset.forall_mem_insert] at hc ⊢
    cases n with
    | seed => simpa only [Sample.settled, true_and] using ih r hc.2
    | sk s R h e =>
      let n := Name.sk s R h e
      obtain ⟨x, hx, hx'⟩ := ih (r + 1) fun t ht => Nat.le_succ_of_le (hc.2 t ht)
      obtain ⟨b, f, w, hf, hb, hw⟩ := B.step hx h hc.1 (x.v ∘ e)
      let y : F.Sample := ⟨b, Function.update (Prod.map id f ∘ x.v) n w⟩
      have hv : ∀ u, u ≠ n → y.v u = Prod.map id f (x.v u) :=
        fun _ hu => Function.update_of_ne hu _ _
      refine ⟨y, hb, ?_, fun t ht => Sample.keep hf hv (ne_of_mem_of_not_mem ht hn)
        (hl t ht) (hc.2 t ht) (hx' t ht)⟩
      have hy : y.v (.sk s R h e) = w := Function.update_self ..
      simpa only [Sample.settled, Sample.inputs hv h e le_rfl, hy] using hw

/-- Refine the directed family of finite requirements and final reserves.
No countable completeness or infinite play is needed. -/
noncomputable def Squares.generic
    (down : ∀ {r t a}, r ≤ t → Good t a → Good r a)
    (start : ∀ r, ∃ a, Good r a ∧ Nonempty (F.Obj a)) : F.Generic Good := by
  classical
  let I := Nat × Finset F.Name
  choose x hx ht using fun i : I => B.finite start i.2 (max i.1 (i.2.sup Name.cost))
    (fun _ h => le_max_of_le_right (Finset.le_sup h))
  let L := map x atTop
  have tail {P : F.Sample → Prop} (i : I) (h : ∀ j ≥ i, P (x j)) :
      ∀ᶠ y in (Ultrafilter.of L : Filter F.Sample), P y :=
    Eventually.filter_mono (Ultrafilter.of_le L) (eventually_map.mpr (eventually_atTop.mpr ⟨i, h⟩))
  refine ⟨Ultrafilter.of L, fun r => tail (r, ∅) ?_, ?_⟩
  · exact fun i hi => down (le_max_of_le_left hi.1) (hx i)
  · intro s R h e hp
    let n := Name.sk s R h e
    refine ⟨n, hp.mp (tail (0, {n}) ?_)⟩
    exact fun i hi => ht i n (hi.2 (Finset.mem_singleton_self _))

end Dots.Frame
