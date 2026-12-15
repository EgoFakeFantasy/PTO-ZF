import Dots.Upper.Labels.Universe
import Dots.Model.Collapse

/-! Minimize a definable test on two rows without choosing a representative
of either row in advance. -/
namespace Dots.Site.Label
open ZFOA Filter FFL FirstOrder SetTheory ZFOA.LogicBridge

variable {L : Literal} (G : Limit L)

private theorem mapPair {α β : Type} (f : α → β) (u v : α) (σ : Nat → α) :
    f ∘ Sum.elim ![u,v] σ = Sum.elim ![f u,f v] (f ∘ σ) := by
  rw [Sum.comp_elim, Matrix.fun_eq_vec_two (f ∘ ![u,v])]
  rfl

private def pairAt (A : Core ℒₛₑₜ Nat 2) (a : Site L Label) (σ : Nat → a.Obj)
    (i j : Nat) (u v : a.Obj) : Prop :=
  Row a i u ∧ Row a j v ∧ (frame L Label).force (world G).E A a (Sum.elim ![u,v] σ)

private theorem pairAt_map {A : Core ℒₛₑₜ Nat 2} {a b : Site L Label}
    {f : a.Obj → b.Obj} (hf : (frame L Label).Move A.rank f)
    {σ : Nat → a.Obj} {i j : Nat} {u v : a.Obj} (h : pairAt G A a σ i j u v) :
    pairAt G A b (f ∘ σ) i j (f u) (f v) := by
  obtain ⟨d,m,rfl⟩ := hf
  refine ⟨h.1.map m,h.2.1.map m,?_⟩
  exact ((frame L Label).stable_force (world G).stable A).transport (f := m.obj)
    ⟨d,m,rfl⟩ (congrFun (mapPair m.obj u v σ)) h.2.2

/-- Name the first object while retaining the existence of a compatible
second one. The second request includes that first name among its parameters. -/
private theorem namePair (A : Core ℒₛₑₜ Nat 2) (env : Nat → Names L) (t d : Names L) :
    (∀ᶠ x in G.filter, ∃ u v, pairAt G A x.a (x.obj ∘ env) (x.num t) (x.num d) u v) ↔
      ∃ u v, ∀ᶠ x in G.filter,
        pairAt G A x.a (x.obj ∘ env) (x.num t) (x.num d) (x.obj u) (x.obj v) := by
  refine ⟨fun h => ?_, fun ⟨u,v,h⟩ => h.mono fun x hx => ⟨x.obj u,x.obj v,hx⟩⟩
  let e : Nat → Names L := fun | 0 => t | 1 => d | n+2 => env n
  let rows := fun (a : Site L Label) (z : Nat → (frame L Label).Val a) =>
    pairAt G A a (fun n => (z (n+2)).2) (z 0).1 (z 1).1
  let P : (frame L Label).Rel := fun a z y => ∃ v, rows a z y.2 v
  have hp : (frame L Label).RStable A.rank P := by
    rintro a b f hf z y ⟨v,hv⟩
    exact ⟨f v,pairAt_map G hf hv⟩
  obtain ⟨u,hu⟩ := G.witness hp e (h.mono fun x ⟨w,hw⟩ =>
    ⟨x.a,id,(0,w),(frame L Label).refl _ _,hw⟩)
  let e' : Nat → Names L := fun | 0 => u | n+1 => e n
  let P' : (frame L Label).Rel := fun a z y =>
    rows a (z ∘ Nat.succ) (z 0).2 y.2
  have hp' : (frame L Label).RStable A.rank P' := fun _ _ _ hf _ _ hv => pairAt_map G hf hv
  exact ⟨u,G.witness hp' e' (hu.mono fun x ⟨w,hw⟩ =>
    ⟨x.a,id,(0,w),(frame L Label).refl _ _,hw⟩)⟩

/-- Freeze the second numeric input and the object parameters. At each
candidate index the two objects are existentially quantified together. -/
theorem firstPair (f : G.native.M → G.native.M → G.native.M)
    (hf : f = (fun i _ => i) ∨ f = (· + ·) ∨ f = (· * ·)) (b : G.native.M)
    (Q : (world G).V → (world G).V → Prop) (hQ : ℒₛₑₜ-relation Q) :
    let hit := fun i => ∃ x y, Represents G i x ∧ Represents G (f i b) y ∧ Q x y
    (∃ i, hit i) → ∃ i, hit i ∧ ∀ j < i, ¬ hit j := by
  obtain ⟨c,rfl⟩ := G.native.surj b
  obtain ⟨g,hg⟩ : ∃ g : Nat → Nat → Nat, ∀ t d : Names L,
      f (G.native.num t) (G.native.num c) = G.native.num d →
        ∀ᶠ x in G.filter, g (x.num t) (x.num c) = x.num d := by
    rcases hf with rfl|rfl|rfl
    · exact ⟨fun i _ => i,fun t d => (G.native.eq_iff t d).mp⟩
    · exact ⟨(· + ·),fun t d => (G.native.add_iff t c d).mp⟩
    · exact ⟨(· * ·),fun t d => (G.native.mul_iff t c d).mp⟩
  obtain ⟨A,env,hA⟩ := (world G).nameFormula hQ
  have test (u v : Names L) := ((world G).truth A ![u,v] env).symm.trans (hA _)
  simp only [mapPair] at test
  let R := fun (a : Site L Label) (σ : Nat → a.Obj) (ν : Unit → Nat) (i : Nat) =>
    ∃ u v, pairAt G A a σ i (g i (ν ())) u v
  have stable (ν i) : (frame L Label).Stable A.rank (fun a σ => R a σ ν i) := by
    rintro a b f hf σ ⟨u,v,h⟩
    exact ⟨f u,f v,pairAt_map G hf h⟩
  intro hit
  have equiv (t : Names L) : hit (G.native.num t) ↔
      ∀ᶠ x in G.filter, R x.a (x.obj ∘ env) (fun _ => x.num c) (x.num t) := by
    obtain ⟨d,hd⟩ := G.native.surj (f (G.native.num t) (G.native.num c))
    suffices h : hit (G.native.num t) ↔ ∀ᶠ x in G.filter,
        ∃ u v, pairAt G A x.a (x.obj ∘ env) (x.num t) (x.num d) u v by
      refine h.trans (eventually_congr ?_)
      filter_upwards [hg t d hd.symm] with x hx
      unfold R
      rw [hx]
    unfold hit
    rw [← hd, namePair]
    simp only [represents_iff, pairAt, eventually_and]
    constructor
    · rintro ⟨_,_,⟨u,rfl,hu⟩,⟨v,rfl,hv⟩,h⟩
      exact ⟨u,v,hu,hv,(test u v).mpr h⟩
    · rintro ⟨u,v,hu,hv,h⟩
      exact ⟨_,_,⟨u,rfl,hu⟩,⟨v,rfl,hv⟩,(test u v).mp h⟩
  intro hex
  obtain ⟨k,hk⟩ := G.native.surj.exists.mp hex
  obtain ⟨t,ht,first⟩ := G.mixed_minimum (skySquares L Label) R stable env (fun _ => c)
    ⟨k,(equiv k).mp hk⟩
  exact ⟨_,(equiv t).mpr ht,G.native.surj.forall.mpr fun u lt hu =>
    first u ((G.native.lt_iff u t).mp lt) ((equiv u).mp hu)⟩

theorem uniqueMin : (∃ i x y, Represents G i x ∧ Represents G i y ∧ ¬ Raw.Same x y) →
    ∃ i, (∃ x y, Represents G i x ∧ Represents G i y ∧ ¬ Raw.Same x y) ∧
      ∀ j < i, ¬ ∃ x y, Represents G j x ∧ Represents G j y ∧ ¬ Raw.Same x y :=
  firstPair G (fun i _ => i) (.inl rfl) 0 (fun x y => ¬ Raw.Same x y) (by definability)

theorem memMin (W : (world G).V) : (∃ i x, Represents G i x ∧ ¬ Raw.Mem x W) →
    ∃ i, (∃ x, Represents G i x ∧ ¬ Raw.Mem x W) ∧
      ∀ j < i, ¬ ∃ x, Represents G j x ∧ ¬ Raw.Mem x W := by
  rintro ⟨i,x,hx,h⟩
  obtain ⟨k,⟨u,_,hu,_,hn⟩,first⟩ := firstPair G (fun i _ => i) (.inl rfl) 0
    (fun x _ => ¬ Raw.Mem x W) (by definability) ⟨i,x,x,hx,hx,h⟩
  refine ⟨k,⟨u,hu,hn⟩,?_⟩
  rintro j lt ⟨y,hy,hn'⟩
  exact first j lt ⟨y,y,hy,hy,hn'⟩

end Dots.Site.Label
