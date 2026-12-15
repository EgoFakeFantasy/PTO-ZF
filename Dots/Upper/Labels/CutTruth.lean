import Dots.Upper.Labels.Universe
import Dots.Upper.Pack
import Dots.Upper.Unseal
import Dots.Upper.Allocate

/-! A cut records the positions of its parameters at birth. Opening its scope
restores those positions, hence the same parameters, in either direction. -/
namespace Dots.Site.Label
open ZFOA Filter FFL FirstOrder ZFOA.LogicBridge

variable {L : Literal} {a b : Site L Label} {A : Core ℒₛₑₜ Nat 1}

private def CutKey (A : Core ℒₛₑₜ Nat 1) (a : Site L Label) (p : a.Obj) (ρ : Nat → a.Obj) :=
  ∃ j d v, Key a (A.rank+3) p (.cut A v) j d ∧ ¬a.Black p ∧ Env a j d v ρ

private theorem Env.restore {s j d e : Nat} {v : Nat → Nat} {ρ : Nat → a.Obj}
    (h : Env a j d v ρ) (m : Move s a b e)
    (align : ∀ i < j, ∀ x, a.At (d+i) x → b.At i (m.obj x)) :
    Env b j 0 v (m.obj ∘ ρ) := by
  intro i
  rw [Nat.zero_add]
  exact ⟨(h i).1, align _ (h i).1 _ (h i).2⟩

private theorem cut_sealed {u p : a.Obj} {v : Nat → Nat} (label : Has a p (.cut A v))
    (white : ¬a.Black p) (h : (lang L).strong a u p) :
    (lang L).Sealed (lang L).strong a u p := by
  rcases ((lang L).strong_iff a u p).mp h |>.2 with dark | basic | sealed
  · exact (white dark).elim
  · rcases basic with ⟨_,_,tag,_⟩ | ⟨tag,_⟩ | ⟨tag,_⟩ <;> cases label.unique tag
  · exact sealed

variable (G : Limit L)

private theorem pick_cut (x y : Names L) (hy : (world G).Black ((world G).val y))
    (hxy : (world G).Down ((world G).val x) ((world G).val y))
    (A : Core ℒₛₑₜ Nat 1) (env : Nat → Names L) :
    ∃ p, (world G).Down ((world G).val x) ((world G).val p) ∧
      (world G).Down ((world G).val p) ((world G).val y) ∧
      ∀ᶠ w in G.filter, CutKey A w.a (w.obj p) (w.obj ∘ env) := by
  let e : Nat → Names L
    | 0 => x
    | 1 => y
    | i+2 => env i
  let R : (frame L Label).Pred (Option Nat) := fun a z =>
    Down a (z (some 0)) (z none) ∧ Down a (z none) (z (some 1)) ∧
      CutKey A a (z none) (fun i => z (some (i+2)))
  have stable : (frame L Label).Stable (A.rank+3) R := by
    rintro a b f ⟨e,m,rfl⟩ z ⟨lo,hi,j,d,v,key,white,pars⟩
    exact ⟨m.map_down lo,m.map_down hi,j,e+d,v,key.map m,m.map_white white,pars.map m⟩
  have possible : ∀ᶠ w in G.filter, ∃ (b : Site L Label) (f : Obj w.a → b.Obj),
      (frame L Label).Move (A.rank+4) f ∧ (frame L Label).ex R b (f ∘ w.obj ∘ e) := by
    filter_upwards [G.good (A.rank+5), (world G).black_iff y |>.mp hy,
      (world G).down_iff x y |>.mp hxy] with w fuel dark down
    choose r hr using fun i => Quotient.exists_rep (w.obj (env i) : Obj w.a)
    let v := fun i => (r i).val
    obtain ⟨b,m,p,key,white,lo,hi⟩ := Site.white w.a (A.rank+4) (.cut A v) (w.obj x) fuel.1.1
    refine ⟨b,m.obj,⟨0,m,rfl⟩,p,lo,hi _ dark down,w.a.state.now.width,0,v,?_,white,?_⟩
    · obtain ⟨pt,B,h,g,t,stored,carry,q,hj,off,tag,bound,lt,hg,toff,fund⟩ := key
      exact ⟨pt,B,h,g,t,stored,carry.weaken (Nat.le_succ _),Nat.le_of_succ_le q,hj,off,tag,
        Nat.le_of_succ_le bound,lt,hg,toff,Nat.le_of_succ_le fund⟩
    · intro i
      have at_i : At w.a (v i) (w.obj (env i)) := ⟨(r i).isLt,hr i⟩
      exact ⟨(r i).isLt,at_i.map m⟩
  obtain ⟨p,hp⟩ := G.pick stable e possible
  exact ⟨p,hp.mono fun _ h => h.1,hp.mono fun _ h => h.2.1,hp.mono fun _ h => h.2.2⟩

private theorem cut_args {α β γ : Type} (f : β → γ) (g : α → β) (z : α) (env : Nat → α) :
    f ∘ g ∘ Sum.elim ![z] env = Sum.elim (fun _ => f (g z)) (f ∘ g ∘ env) := by
  funext i
  cases i with
  | inl i => rw [Subsingleton.elim i 0]; rfl
  | inr i => rfl

theorem cuts : (world G).Cuts := by
  intro x y hy hxy A env
  obtain ⟨p,lo,hi,hp⟩ := pick_cut G x y hy hxy A env
  refine ⟨p,lo,hi,fun z => ?_⟩
  have stable := (frame L Label).stable_force (world G).stable A
  rw [(world G).mem_iff, (world G).down_iff]
  constructor
  · intro hz
    refine ⟨hz.mono fun _ => (lang L).down, G.close stable (Sum.elim ![z] env) ?_⟩
    filter_upwards [hp,hz] with w h edge
    obtain ⟨j,d,v,key,white,pars⟩ := h
    obtain ⟨b,e,m,⟨ρ,hρ,force⟩,align⟩ :=
      (lang L).«unseal» (l := .cut A v) key (cut_sealed key.has white edge)
    rw [hρ.unique (pars.restore m align)] at force
    refine ⟨b,m.obj,⟨e,m,rfl⟩,?_⟩
    exact (cut_args m.obj w.obj z env).symm ▸ force
  · rintro ⟨hz,hA⟩
    let member : (frame L Label).Pred (Fin 2) := fun a t => (world G).E a (t 0) (t 1)
    have hm : (frame L Label).Stable 0 member := fun _ _ _ hf _ h => (world G).stable hf h
    apply G.close hm ![z,p]
    filter_upwards [hp,hz,hA] with w h down force
    obtain ⟨j,d,v,key,_,pars⟩ := h
    obtain ⟨b,e,m,sealed⟩ := (lang L).pack (l := .cut A v) (world G).stable key (by trivial) down (by
      intro b e m align
      refine ⟨_,pars.restore m align,?_⟩
      exact stable.transport (f := m.obj) ⟨e,m.weaken (Nat.le_add_right A.rank 2),rfl⟩
        (congrFun (cut_args m.obj w.obj z env)) force)
    exact ⟨b,m.obj,⟨e,m,rfl⟩,((lang L).strong_iff b _ _).mpr
      ⟨m.map_down down,.inr (.inr sealed)⟩⟩

end Dots.Site.Label
