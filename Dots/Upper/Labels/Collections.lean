import Dots.Upper.Labels.Universe
import Dots.Upper.Labels.Draw
import Dots.Upper.Bundle
import Dots.Upper.BoundWitness

/-! Black roofs and collection. The collecting name is fixed before the input
is chosen; the key and its position only need to exist in each sample. -/
namespace Dots.Site.Label
open ZFOA Filter FFL FirstOrder SetTheory ZFOA.LogicBridge

variable {L : Literal} (G : Limit L)

private theorem black_mem {Q : Names L} (hQ : (world G).Black ((world G).val Q)) (z : Names L) :
    (world G).val z ∈ (world G).val Q ↔ (world G).Down ((world G).val z) ((world G).val Q) := by
  refine ⟨(world G).mem_down (edgeDown G), fun h => ?_⟩
  rw [(world G).mem_iff]
  filter_upwards [((world G).black_iff Q).mp hQ, ((world G).down_iff z Q).mp h] with w hb hd
  exact ((lang L).strong_iff _ _ _).mpr ⟨hd,.inl hb⟩

theorem roofs : (world G).Roofs := by
  intro a b
  let R : (frame L Label).Pred (Option Bool) := fun c z =>
    Black c (z none) ∧ Down c (z (some false)) (z none) ∧ Down c (z (some true)) (z none)
  have stable : (frame L Label).Stable 0 R := by
    rintro c d f ⟨_,m,rfl⟩ z ⟨hb,hl,hr⟩
    exact ⟨m.map_black hb,m.map_down hl,m.map_down hr⟩
  have pick : ∃ p, ∀ᶠ w in G.filter,
      Black w.a (w.obj p) ∧ Down w.a (w.obj a) (w.obj p) ∧ Down w.a (w.obj b) (w.obj p) := by
    apply G.pick stable (fun i => if i then b else a)
    filter_upwards [G.good 2] with w h
    obtain ⟨c,m,p,black,old⟩ := enclose w.a (Nat.zero_lt_of_lt h.1.1)
    exact ⟨c,m.obj,⟨0,m.weaken (Nat.le_sub_one_of_lt h.1.1),rfl⟩,p,black,old _,old _⟩
  obtain ⟨p,hp⟩ := pick
  have black := ((world G).black_iff p).mpr (hp.mono fun _ h => h.1)
  exact ⟨p,black,((world G).down_iff a p).mpr (hp.mono fun _ h => h.2.1),
    ((world G).down_iff b p).mpr (hp.mono fun _ h => h.2.2),black_mem G black⟩

private def cons {α β : Type} (y : β) (ρ : α → β) (i : Option α) := Option.elim i y ρ

/-- The support records physical occurrences of the domain and every parameter
before the key, even though different parameters can share a slot. -/
private def certificate (L : Literal) (s : Nat) : (frame L Label).Pred (Option (Option Nat)) :=
  fun a z => Black a (z none) ∧ ∃ p j d, Bundle a s p (z none) j d ∧
    Down a (z (some none)) p ∧ ∀ i, ∃ k < j, At a (d+k) (z (some i))

private theorem chooseBundle (s : Nat) (A : Names L) (ρ : Nat → Names L) :
    ∃ Q, ∀ᶠ w in G.filter, certificate L s w.a (cons (w.obj Q) (w.obj ∘ cons A ρ)) := by
  have stable : (frame L Label).Stable s (certificate L s) := by
    rintro a b f ⟨e,m,rfl⟩ z ⟨black,p,j,d,h,lt,prior⟩
    refine ⟨m.map_black black,_,j,e+d,h.map m,m.map_down lt,fun i => ?_⟩
    obtain ⟨k,hk,atv⟩ := prior i
    exact ⟨k,hk,by rw [Nat.add_assoc]; exact atv.map m⟩
  apply G.pick stable (cons A ρ)
  filter_upwards [G.good (s+2)] with w hw
  obtain ⟨b,m,p,Q,h,down,black,_⟩ := Bundle.create (r := s+1) w.a (fun _ => none) hw.1.1
  refine ⟨b,m.obj,⟨0,m,rfl⟩,Q,black,p,w.a.state.now.width,0,?_,down _,fun i => ?_⟩
  · obtain ⟨hp,hQ,B,k,u,g,stored,carry,q,hk,ko,kb,kf,hu,uo,ub,uf,hg,go,gf⟩ := h
    exact ⟨hp,hQ,B,k,u,g,stored,carry.weaken (Nat.le_succ s),Nat.le_of_succ_le q,
      hk,ko,kb,Nat.le_of_succ_le kf,hu,uo,ub,Nat.le_of_succ_le uf,hg,go,Nat.le_of_succ_le gf⟩
  · obtain ⟨k,hk⟩ := Quotient.exists_rep (w.obj (cons A ρ i))
    exact ⟨k.val,k.isLt,(show At w.a k.val (w.obj (cons A ρ i)) from ⟨k.isLt,hk⟩).map m⟩

/-- The witness coordinate is `none`, while the input occupies `some none`. -/
private def two : Frame.Vars 2 → Option (Option Nat) :=
  Sum.elim ![some none,none] (some ∘ some)

private theorem truth_two (F : Core ℒₛₑₜ Nat 2) (x y : Names L) (ρ : Nat → Names L) :
    F.readback.Eval ![(world G).val x,(world G).val y] ((world G).val ∘ ρ) ↔
      ∀ᶠ w in G.filter, (frame L Label).reindex two ((frame L Label).force (world G).E F)
        w.a (cons (w.obj y) (w.obj ∘ cons x ρ)) := by
  have eq : (world G).val ∘ ![x,y] = ![(world G).val x,(world G).val y] := by
    exact funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  rw [← eq, (world G).truth]
  apply eventually_congr
  exact Eventually.of_forall fun w => by
    unfold Frame.reindex
    have he : w.obj ∘ Sum.elim ![x,y] ρ = cons (w.obj y) (w.obj ∘ cons x ρ) ∘ two := by
      apply funext
      rintro (i | i)
      · revert i
        exact Fin.forall_fin_two.mpr ⟨rfl,rfl⟩
      · rfl
    rw [he]

private theorem collectWitness {s : Nat} {P : (frame L Label).Pred (Option (Option Nat))}
    (stable : (frame L Label).Stable s P) {A Q x y : Names L} {ρ : Nat → Names L}
    (cert : ∀ᶠ w in G.filter, certificate L (s+3) w.a (cons (w.obj Q) (w.obj ∘ cons A ρ)))
    (hx : (world G).val x ∈ (world G).val A)
    (hy : ∀ᶠ w in G.filter, P w.a (cons (w.obj y) (w.obj ∘ cons x ρ))) :
    ∃ u, (world G).val u ∈ (world G).val Q ∧
      ∀ᶠ w in G.filter, P w.a (cons (w.obj u) (w.obj ∘ cons x ρ)) := by
  let R : (frame L Label).Pred (Option (Option (Option Nat))) := fun a z =>
    Down a (z none) (z (some none)) ∧ P a (cons (z none) (fun i => z (some (some i))))
  have keep : (frame L Label).Stable s R := by
    rintro a b f ⟨e,m,rfl⟩ z ⟨hd,hP⟩
    exact ⟨m.map_down hd,stable.transport (f := m.obj) ⟨e,m,rfl⟩ (fun i => by cases i <;> rfl) hP⟩
  have pick : ∃ u, ∀ᶠ w in G.filter, Down w.a (w.obj u) (w.obj Q) ∧
      P w.a (cons (w.obj u) (w.obj ∘ cons x ρ)) := by
    apply G.pick keep (cons Q (cons x ρ))
    filter_upwards [cert,((world G).mem_iff x A).mp hx,hy] with w hc edge force
    obtain ⟨_,p,j,d,bundle,lt,prior⟩ := hc
    have arg : ∀ i, (w.obj ∘ cons x ρ) i = w.obj x ∨
        ∃ k < j, At w.a (d+k) ((w.obj ∘ cons x ρ) i) := by
      rintro (_ | i)
      · exact .inl rfl
      · exact .inr (prior (some i))
    obtain ⟨b,e,m,u,down,hu⟩ := bundle.boundWitness (((lang L).down edge).trans lt)
      stable (w.obj ∘ cons x ρ) arg force
    exact ⟨b,m.obj,⟨e,m,rfl⟩,u,down,hu⟩
  obtain ⟨u,hu⟩ := pick
  have black := ((world G).black_iff Q).mpr (cert.mono fun _ h => h.1)
  exact ⟨u,(black_mem G black u).mpr (((world G).down_iff u Q).mpr (hu.mono fun _ h => h.1)),
    hu.mono fun _ h => h.2⟩

theorem collects : Collects (world G).V := by
  intro a R hR total
  obtain ⟨A,rfl⟩ := (world G).surj a
  obtain ⟨F,ρ,hF⟩ := (world G).nameFormula hR
  obtain ⟨Q,cert⟩ := chooseBundle G (F.rank+3) A ρ
  refine ⟨(world G).val Q,fun v hv => ?_⟩
  obtain ⟨x,rfl⟩ := (world G).surj v
  obtain ⟨w,hw⟩ := total _ hv
  obtain ⟨y,rfl⟩ := (world G).surj w
  have stable := ((frame L Label).stable_force (world G).stable F).reindex two
  obtain ⟨u,hu,force⟩ := collectWitness G stable cert hv
    ((truth_two G F x y ρ).mp ((hF ![(world G).val x,(world G).val y]).mpr hw))
  exact ⟨(world G).val u,hu,(hF ![(world G).val x,(world G).val u]).mp
    ((truth_two G F x u ρ).mpr force)⟩

end Dots.Site.Label
