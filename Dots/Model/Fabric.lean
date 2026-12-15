import Dots.Model.Raw

/-! At the generic limit there are only two set constructors. Black dots
contain their whole lower ideal. A white dot can filter its own ideal by a
formula with unrestricted parameters. No local equality program is needed. -/
namespace Dots
open FFL FirstOrder SetTheory

structure Fabric (V : Type) [SetStructure V] where
  down : V → V → Prop
  black : V → Prop
  trans : ∀ {x y z}, down x y → down y z → down x z
  edge : ∀ {x y}, x ∈ y → down x y
  roof : ∀ a b : V, ∃ p, black p ∧ down a p ∧ down b p ∧ ∀ z, z ∈ p ↔ down z p
  cut : ∀ a b, black b → down a b → ∀ P : V → Prop, (ℒₛₑₜ-predicate P) →
    ∃ p, down a p ∧ down p b ∧ ∀ z, z ∈ p ↔ down z p ∧ P z

namespace Fabric
variable {V : Type} [SetStructure V] (F : Fabric V)

/-- White insertion has to work even when X is not below the black bound. -/
theorem subsetCopy (a b X : V) (hb : F.black b) (lt : F.down a b)
    (sub : ∀ y ∈ X, y ∈ a) : ∃ z, F.down z b ∧ ∀ y, y ∈ z ↔ y ∈ X := by
  obtain ⟨z,az,under,hz⟩ := F.cut a b hb lt (fun y => y ∈ X) (by definability)
  exact ⟨z,under,fun y => (hz y).trans ⟨And.right,fun h => ⟨F.trans (F.edge (sub y h)) az,h⟩⟩⟩

include F in
theorem separates : Separates V := by
  intro a P hP
  obtain ⟨b,hb,lt,_⟩ := F.roof a a
  obtain ⟨p,ap,_,hp⟩ := F.cut a b hb lt (fun z => z ∈ a ∧ P z) (by definability)
  exact ⟨p,fun z => (hp z).trans ⟨And.right,fun h => ⟨F.trans (F.edge h.1) ap,h⟩⟩⟩

include F in
theorem raw [Nonempty V] (collect : Collects V)
    (regular : ∀ a : V, (∃ x, x ∈ a) → ∃ x ∈ a, ∀ y ∈ a, y ∉ x) : Raw V := by
  have sep := F.separates
  refine ⟨?_,?_,?_,regular,?_,?_,sep,collect⟩
  · obtain ⟨a⟩ := ‹Nonempty V›
    obtain ⟨e,he⟩ := sep a (fun _ => False) (by definability)
    exact ⟨e,fun x h => ((he x).mp h).2⟩
  · intro a b
    obtain ⟨p,_,ap,bp,hp⟩ := F.roof a b
    obtain ⟨z,hz⟩ := sep p (fun x => x = a ∨ x = b) (by definability)
    refine ⟨z,fun x => (hz x).trans ⟨And.right,fun e => ⟨(hp x).mpr ?_,e⟩⟩⟩
    rcases e with rfl|rfl <;> assumption
  · intro a
    obtain ⟨p,_,ap,_,hp⟩ := F.roof a a
    obtain ⟨z,hz⟩ := sep p (fun x => ∃ y ∈ a, x ∈ y) (by definability)
    refine ⟨z,fun x => (hz x).trans ⟨And.right,fun e => ⟨(hp x).mpr ?_,e⟩⟩⟩
    obtain ⟨y,ya,xy⟩ := e
    exact F.trans (F.edge xy) (F.trans (F.edge ya) ap)
  · intro a
    obtain ⟨p,_,ap,_,hp⟩ := F.roof a a
    exact ⟨p,(hp a).mpr ap,fun x hx y hy => (hp y).mpr (F.trans (F.edge hy) ((hp x).mp hx))⟩
  · intro a
    obtain ⟨p,h,ap,_,hp⟩ := F.roof a a
    refine ⟨p,fun X sub => ?_⟩
    obtain ⟨z,zp,hz⟩ := F.subsetCopy a p X h ap sub
    exact ⟨z,(hp z).mpr zp,hz⟩

end Fabric
end Dots
