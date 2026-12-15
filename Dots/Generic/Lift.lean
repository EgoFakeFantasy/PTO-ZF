import Dots.Generic.Generic

/-! Lifting countable dot tests to the generic filter. -/
namespace Dots.Frame
open Filter

variable {F : Frame} {Good : Nat → F.Site → Prop}

abbrev Sample.obj (x : F.Sample) (t : F.Name) : F.Obj x.a := (x.v t).2
abbrev Sample.num (x : F.Sample) (t : F.Name) : Nat := (x.v t).1

namespace Generic
variable (G : F.Generic Good)

abbrev filter : Filter F.Sample := G.U

variable {α : Type} [Countable α] {s : Nat} {P : F.Pred α} {R : F.Pred (Option α)}

/-- Pad the input names to a sequence, reading only the original coordinates.
The extra native coordinate of the output is immaterial. -/
theorem pick (h : F.Stable s R) (e : α → F.Name)
    (hp : ∀ᶠ x in G.filter, ∃ (b : F.Site) (f : F.Obj x.a → F.Obj b),
      F.Move (s + 1) f ∧ F.ex R b (f ∘ x.obj ∘ e)) :
    ∃ u, ∀ᶠ x in G.filter, R x.a (fun i => Option.elim i (x.obj u) (x.obj ∘ e)) := by
  obtain ⟨k, hk⟩ := Countable.exists_injective_nat α
  let d := Function.extend k e (fun _ => Name.seed)
  have hd : d ∘ k = e := funext (hk.extend_apply e (fun _ => Name.seed))
  let T : F.Rel := fun a z y => R a (fun i => Option.elim i y.2 (Prod.snd ∘ z ∘ k))
  have ht : F.RStable s T := by
    intro a b f hf z y hy
    exact h.transport hf (fun i => by cases i <;> rfl) hy
  rw [← hd] at hp ⊢
  apply G.witness ht d
  apply hp.mono
  rintro x ⟨b, f, hf, y, hy⟩
  exact ⟨b, f, (0, y), hf, hy⟩

/-- Ignore the output name when only a test on the parameters is needed. -/
theorem close (h : F.Stable s P) (e : α → F.Name)
    (hp : ∀ᶠ x in G.filter, ∃ (b : F.Site) (f : F.Obj x.a → F.Obj b),
      F.Move (s + 1) f ∧ P b (f ∘ x.obj ∘ e)) :
    ∀ᶠ x in G.filter, P x.a (x.obj ∘ e) := by
  let R : F.Pred (Option α) := fun a z => P a (z ∘ some)
  have hr : F.Stable s R := fun _ _ _ hf _ hy => h hf hy
  suffices ∀ᶠ x in G.filter, ∃ (b : F.Site) (f : F.Obj x.a → F.Obj b),
      F.Move (s + 1) f ∧ F.ex R b (f ∘ x.obj ∘ e) from (G.pick hr e this).choose_spec
  apply hp.mono
  rintro x ⟨b, f, hf, hy⟩
  exact ⟨b, f, hf, f (x.obj .seed), hy⟩

theorem neg_iff (h : F.Stable s P) (e : α → F.Name) :
    (∀ᶠ x in G.filter, F.neg s P x.a (x.obj ∘ e)) ↔ ¬ (∀ᶠ x in G.filter, P x.a (x.obj ∘ e)) := by
  constructor
  · intro hn hp
    obtain ⟨_, hx, hy⟩ := (hn.and hp).exists
    exact F.clash hx hy
  · intro hn
    by_contra he
    apply hn
    apply G.close h e
    apply (Ultrafilter.eventually_not.mpr he).mono
    intro x hx
    by_contra ho
    exact hx fun b f hf hy => ho ⟨b, f, hf, hy⟩

theorem ex_iff (h : F.Stable s R) (e : α → F.Name) :
    (∀ᶠ x in G.filter, F.ex R x.a (x.obj ∘ e)) ↔
      ∃ u, ∀ᶠ x in G.filter, R x.a (fun i => Option.elim i (x.obj u) (x.obj ∘ e)) := by
  constructor
  · intro hp
    exact G.pick h e (hp.mono fun x hx => ⟨x.a, id, F.refl _ _, hx⟩)
  · rintro ⟨u, hu⟩
    exact hu.mono fun x hx => ⟨x.obj u, hx⟩

end Generic
end Dots.Frame
