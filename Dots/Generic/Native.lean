import Dots.Generic.Generic
import Dots.Generic.Lift
import Dots.Generic.Minimum
import Dots.Model.Native

/-! Native arithmetic and mixed minimization on the generic names. -/
namespace Dots.Frame.Generic
open Filter

variable {F : Frame} {Good : Nat → F.Site → Prop} (G : F.Generic Good)
  {α β : Type} [Countable α] [Countable β] {s : Nat}

/-- Pack both parameter tuples into one request. Only the object coordinates
move, and the unused object coordinate of the result can come from the seed. -/
theorem pick_num (R : (a : F.Site) → (α → F.Obj a) → (β → Nat) → Nat → Prop)
    (h : ∀ ν i, F.Stable s (fun a σ => R a σ ν i)) (e : α → F.Name) (d : β → F.Name)
    (hp : ∀ᶠ x in G.filter, ∃ (b : F.Site) (f : F.Obj x.a → F.Obj b) (i : Nat),
      F.Move (s + 1) f ∧ R b (f ∘ x.obj ∘ e) (x.num ∘ d) i) :
    ∃ t, ∀ᶠ x in G.filter, R x.a (x.obj ∘ e) (x.num ∘ d) (x.num t) := by
  obtain ⟨k, hk⟩ := Countable.exists_injective_nat (α ⊕ β)
  let w := Function.extend k (Sum.elim e d) (fun _ => Name.seed)
  have hw : w ∘ k = Sum.elim e d := Function.extend_comp hk _ (fun _ => Name.seed)
  have he : w ∘ k ∘ Sum.inl = e := funext fun i => congrFun hw (.inl i)
  have hd : w ∘ k ∘ Sum.inr = d := funext fun i => congrFun hw (.inr i)
  let T : F.Rel := fun a z y =>
    R a (Prod.snd ∘ z ∘ k ∘ Sum.inl) (Prod.fst ∘ z ∘ k ∘ Sum.inr) y.1
  have ht : F.RStable s T := fun _ _ _ hf _ _ hy => h _ _ hf hy
  rw [← he, ← hd] at hp ⊢
  apply G.witness ht w
  apply hp.mono
  rintro x ⟨b, f, i, hf, hi⟩
  exact ⟨b, f, (i, f (x.obj .seed)), hf, hi⟩

/-- Arbitrary finitary numeric operations are stable already at grade zero. -/
def native : ZFOA.Source.Native F.Sample F.Name where
  U := G.U
  v := Sample.num
  closed _ f e := G.pick_num (s := 0) (α := Empty) (fun _ _ ν i => i = f ν)
    (fun _ _ _ _ _ _ _ hi => hi) Empty.elim e
    (Eventually.of_forall fun x => ⟨x.a, id, f (x.num ∘ e), F.refl _ _, rfl⟩)

/-- Minimize coordinatewise with the numeric parameters frozen. The persistent
exclusions below the chosen index all travel in the same witness request. -/
theorem mixed_minimum (B : F.Squares Good)
    (R : (a : F.Site) → (α → F.Obj a) → (β → Nat) → Nat → Prop)
    (h : ∀ ν i, F.Stable s (fun a σ => R a σ ν i)) (e : α → F.Name) (d : β → F.Name)
    (hex : ∃ k, ∀ᶠ x in G.filter, R x.a (x.obj ∘ e) (x.num ∘ d) (x.num k)) :
    ∃ t, (∀ᶠ x in G.filter, R x.a (x.obj ∘ e) (x.num ∘ d) (x.num t)) ∧
      ∀ u, (∀ᶠ x in G.filter, x.num u < x.num t) →
        ¬ (∀ᶠ x in G.filter, R x.a (x.obj ∘ e) (x.num ∘ d) (x.num u)) := by
  let P (ν : β → Nat) (i : Nat) : F.Pred α := fun a σ => R a σ ν i
  let M := fun (a : F.Site) (σ : α → F.Obj a) (ν : β → Nat) (j : Nat) =>
    P ν j a σ ∧ ∀ i < j, F.neg s (P ν i) a σ
  have hm (ν j) : F.Stable (s + 1) (fun a σ => M a σ ν j) := by
    intro a b f hf σ hj
    exact ⟨(h ν j).weaken (Nat.le_succ s) hf hj.1,
      fun i hi => F.stable_neg s (P ν i) hf (hj.2 i hi)⟩
  obtain ⟨k, hk⟩ := hex
  have hp : ∀ᶠ x in G.filter, ∃ (b : F.Site) (f : F.Obj x.a → F.Obj b) (j : Nat),
      F.Move (s + 2) f ∧ M b (f ∘ x.obj ∘ e) (x.num ∘ d) j := by
    filter_upwards [G.good (s + 3), hk] with x hx hxk
    obtain ⟨b, f, hf, _, j, _, hj⟩ :=
      B.minimum (P := P (x.num ∘ d)) (h _) (Nat.le_succ _) hx hxk
    exact ⟨b, f, j, hf, hj⟩
  obtain ⟨t, ht⟩ := G.pick_num M hm e d hp
  refine ⟨t, ht.mono fun _ hx => hx.1, ?_⟩
  intro u hlt hu
  obtain ⟨x, hj, hi, hxi⟩ := (ht.and (hlt.and hu)).exists
  exact F.clash (hj.2 (x.num u) hi) hxi

end Dots.Frame.Generic
