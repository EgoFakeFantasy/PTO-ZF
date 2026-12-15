import Dots.Upper.Labels.Labels

/-! Labels are read at physical occurrences, but their meaning is independent
of the representative of an alias class. -/
namespace Dots.Site
open ZFOA
variable {L : Literal} {s d e j k i : Nat} {P : Page}

section
variable {ι : Type} {a b : Site L ι} {x u p : a.Obj} {l : ι}

theorem Move.map_white (m : Move s a b d) (h : ¬a.Black x) : ¬b.Black (m.obj x) := by
  induction x using Quotient.inductionOn with
  | _ r =>
    have hr := List.getElem?_eq_getElem r.isLt
    obtain ⟨z,hz,_,color,_⟩ := m.dot hr
    intro hb
    obtain ⟨w,hw,black⟩ := (b.black_obj (m.slot r)).mp hb
    have eq : z = w := Option.some.inj (hz.symm.trans hw)
    exact h ((a.black_obj r).mpr ⟨_,hr,color.symm.trans (eq ▸ black)⟩)

private theorem stored_tagged (h : Stored a P d) (hp : a.At (d+j) p)
    (tag : ∃ z : Dot, P.dots[j]? = some z ∧ z.off = 0 ∧ a.label z.tick = some l) :
    Tagged a p l j d := by
  obtain ⟨z,hz,off,hl⟩ := tag
  obtain ⟨w,hw,tick,_,shift⟩ := h.copy.dot hz
  exact ⟨hp,w,hw,by rw [shift,off,Nat.add_zero],by rw [tick,hl]⟩

theorem Ticket.tagged (h : Ticket a u p l P j i d) : Tagged a p l j d :=
  stored_tagged h.stored h.carrier h.pivot

theorem Key.tagged (h : Key a s p l j d) : Tagged a p l j d := by
  obtain ⟨hp,_,z,_,_,stored,_,_,hz,off,hl,_⟩ := h
  exact stored_tagged stored hp ⟨z,hz,off,hl⟩
end

variable {a b : Site L Label} {x u p : a.Obj} {l l' : Label}

theorem Tagged.has (h : Tagged a p l j d) : Label.Has a p l := by
  obtain ⟨hp,z,hz,_,hl⟩ := h
  exact ⟨_,z,hp,hz,hl⟩

theorem Ticket.has (h : Ticket a u p l P j i d) : Label.Has a p l := h.tagged.has

theorem Key.has (h : Key a s p l j d) : Label.Has a p l := h.tagged.has

namespace Label

theorem Has.map (h : Has a x l) (m : Move s a b d) : Has b (m.obj x) l := by
  obtain ⟨_,z,hx,hz,hl⟩ := h
  obtain ⟨w,hw,tick,_,_⟩ := m.dot hz
  exact ⟨_,w,hx.map m,hw,by rw [tick]; exact m.tag hl⟩

theorem Has.unique (h : Has a x l) (h' : Has a x l') : l = l' := by
  obtain ⟨_,_,hi,hz,hl⟩ := h
  obtain ⟨_,_,hj,hw,hl'⟩ := h'
  rw [a.origin.same_tick hz hw ((hi.eq hj).mp rfl)] at hl
  exact Option.some.inj (hl.symm.trans hl')

theorem Row.map (h : Row a j x) (m : Move s a b d) : Row b j (m.obj x) := by
  induction j generalizing x with
  | zero => exact ⟨m.map_white h.1,h.2.map m⟩
  | succ j ih =>
    obtain ⟨white,tag,y,down,row⟩ := h
    exact ⟨m.map_white white,tag.map m,_,m.map_down down,ih row⟩

theorem Row.white (h : Row a j x) : ¬a.Black x := by
  cases j <;> exact h.1

theorem Row.has (h : Row a j x) : Has a x (.row j) := by
  cases j
  · exact h.2
  · exact h.2.1

theorem Row.prev (h : Row a j x) (hk : k < j) : ∃ y, a.Down y x ∧ Row a k y := by
  induction j generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ j ih =>
    obtain ⟨_,_,y,down,row⟩ := h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt | rfl
    · obtain ⟨z,hz,rz⟩ := ih row lt
      exact ⟨z,hz.trans down,rz⟩
    · exact ⟨y,down,row⟩

theorem stable_base (L : Literal) : (frame L Label).EdgeStable (base L) := by
  rintro a b f ⟨_,m,rfl⟩ u p h
  rcases h with ⟨i,j,tag,lt,row⟩ | ⟨tag,i,row⟩ | ⟨tag,i,received,row⟩
  · exact .inl ⟨i,j,tag.map m,lt,row.map m⟩
  · exact .inr (.inl ⟨tag.map m,i,row.map m⟩)
  · exact .inr (.inr ⟨tag.map m,i,received.persist m,row.map m⟩)

variable {v : Nat → Nat} {ρ σ : Nat → a.Obj}

theorem Env.map (h : Env a j d v ρ) (m : Move s a b e) : Env b j (e+d) v (m.obj ∘ ρ) := by
  intro i
  rw [Nat.add_assoc]
  exact ⟨(h i).1,(h i).2.map m⟩

theorem Env.unique (h : Env a j d v ρ) (h' : Env a j d v σ) : ρ = σ := by
  funext i
  exact ((h i).2.eq (h' i).2).mpr (a.sound.same_refl (h i).2.lt)

def lang (L : Literal) : Site.Language L Label where
  grade := grade
  enabled := enabled
  base := base L
  stable := stable_base L
  body := body
  locality := by
    intro l E F a agree j d x
    cases l with
    | cut A v =>
      exact exists_congr fun ρ => and_congr_right fun _ =>
        (frame L Label).force_local agree A (Sum.elim (fun _ => x) ρ)
    | _ => rfl
  keep := by
    intro l E stable a b e m j d x h
    cases l with
    | cut A v =>
      obtain ⟨ρ,env,force⟩ := h
      exact ⟨_,env.map m,((frame L Label).stable_force stable A).transport
        (f := m.obj) ⟨e,m,rfl⟩ (fun i => by cases i <;> rfl) force⟩
    | _ => exact h

end Label
end Dots.Site
