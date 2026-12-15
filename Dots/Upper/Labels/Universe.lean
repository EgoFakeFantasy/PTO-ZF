import Dots.Upper.Labels.Geometry
import Dots.Upper.Labels.Meaning
import Dots.Upper.Strong

namespace Dots.Site.Label
open ZFOA Filter

abbrev Names (L : Literal) := (frame L Label).Name
abbrev Limit (L : Literal) := (frame L Label).Generic sky

variable {L : Literal} (G : Limit L)

noncomputable def world : (frame L Label).Model sky :=
  ⟨G, (lang L).strong, (lang L).persistent⟩

theorem edgeDown : (world G).EdgeDown := fun _ _ _ => (lang L).down

abbrev Draws (i u : Names L) := ∀ᶠ x in G.filter, Row x.a (x.num i) (x.obj u)

def Represents (i : G.native.M) (x : (world G).V) :=
  ∃ t u : Names L, G.native.num t = i ∧ (world G).val u = x ∧ Draws G t u

theorem represents_iff (t : Names L) (x : (world G).V) :
    Represents G (G.native.num t) x ↔ ∃ u, (world G).val u = x ∧ Draws G t u := by
  constructor
  · rintro ⟨v,u,e,h,r⟩
    have eq : ∀ᶠ w in G.filter, w.num v = w.num t := (G.native.eq_iff v t).mp e
    refine ⟨u,h,?_⟩
    filter_upwards [eq,r] with w he hw
    exact he ▸ hw
  · rintro ⟨u,h,r⟩
    exact ⟨t,u,rfl,h,r⟩

theorem sealed_label {a : Site L Label} {u p : a.Obj} (l : Label) (hl : Has a p l)
    (h : (lang L).Sealed (lang L).strong a u p) : enabled l := by
  obtain ⟨l',_,_,_,_,active,ticket,_⟩ := h
  rw [hl.unique ticket.has]
  exact active

end Dots.Site.Label
