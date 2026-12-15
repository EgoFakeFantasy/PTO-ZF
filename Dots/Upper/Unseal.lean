import Dots.Upper.Seal

namespace Dots.Site.Language
open ZFOA
variable {L : Literal} {ι : Type} (D : Language L ι)
  {a : Site L ι} {u p : a.Obj} {l : ι} {j d : Nat}

/-- Open the ticket at the key's occurrence. Prefix glue restores the key's
support, while ideal glue restores the argument from the ticket's copy. -/
theorem «unseal» {E} (key : Key a (D.grade l+3) p l j d) (h : D.Sealed E a u p) :
    ∃ (b : Site L ι) (e : Nat) (m : Move (D.grade l+1) a b e),
      D.body l E b j 0 (m.obj u) ∧ ∀ i < j, ∀ x, a.At (d+i) x → b.At i (m.obj x) := by
  obtain ⟨pt,B,z,_,_,_,carry,q,hz,oz,tag,fund,_⟩ := key
  obtain ⟨l',P,j',x,d',_,ticket,paid,promise⟩ := h
  obtain ⟨t,mark,ht,rfl,saved⟩ := ticket.stored.mark
  obtain ⟨pivot,hp,op,tag'⟩ := ticket.pivot
  obtain ⟨k,hk,tk,_,ok⟩ := carry.dot hz
  obtain ⟨w,hw,tw,_,ow⟩ := ticket.stored.copy.dot hp
  rw [oz,Nat.add_zero] at ok
  rw [op,Nat.add_zero] at ow
  have same := (pt.eq ticket.carrier).mp rfl
  rw [← tk,a.origin.same_tick hk hw same,tw,tag'] at tag
  have labels := Option.some.inj tag
  subst l'
  have slot := a.origin.same_slot hk hw same
  rw [ok,ow,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at slot
  subst j'
  have credit : D.grade l+3 ≤ a.state.now.q := (le_min le_rfl q).trans carry.credit
  have bound : D.grade l+3 ≤ k.bound := (le_min le_rfl fund).trans (carry.fund hz hk)
  obtain ⟨b,step,m,keep,state,_,_⟩ := openFold hk ht saved hp (congrArg (· + j) ok) op same
    ((Nat.le_succ _).trans credit) ((Nat.le_succ _).trans bound) paid
  refine ⟨b,P.width,m,?_,?_⟩
  · apply promise b ⟨m.level,.single step⟩ m.ledger m.frozen (keep P.q ticket.stored.sound)
    apply (ticket.arg.map m).rename
    apply b.sound.same_symm
    rw [state]
    exact Page.paste_ideal ticket.input (ticket.stored.sound.down_bounds ticket.input).1 ticket.arg.lt
  · intro i hi y hy
    apply (hy.map m).rename
    apply b.sound.same_symm
    rw [state,ok]
    exact Page.paste_prefix hi (hi.trans (List.getElem?_eq_some_iff.mp hp).choose) hy.lt

end Dots.Site.Language
