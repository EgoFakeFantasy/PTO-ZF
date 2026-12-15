import Dots.Upper.Square
import Dots.Upper.Down
import Dots.Generic.GenericRegular
import Dots.Generic.Native

/-! Apply the abstract decision and regularity theorems to actual Dots
positions. No frame completeness or regularity hypothesis is required. -/
namespace Dots.Site
open ZFOA
variable {L : Literal} {ι : Type}

noncomputable def generic (L : Literal) (ι : Type) (bad : ∀ n, Bad L.rel n (seed n) []) :
    (frame L ι).Generic sky :=
  (skySquares L ι).generic (fun le h => ⟨⟨le.trans h.1.1,h.1.2⟩,h.2⟩) fun r => by
    obtain ⟨a,hq,hn,pin,inh⟩ := initial (ι := ι) bad r
    exact ⟨a,⟨⟨hq,hn⟩,pin⟩,inh⟩

theorem pinned.keep {a b : Site L ι} {x : a.Obj} {s : Nat} (h : a.pinned x) (m : Move s a b 0)
    (same : b.state.now.pin = a.state.now.pin) : b.pinned (m.obj x) := by
  obtain ⟨i,pin,rfl⟩ := h
  exact ⟨m.slot i,(same.trans pin).trans (congrArg some (Nat.zero_add i.val).symm),rfl⟩

variable (M : (frame L ι).Model sky)

/-- Membership needs only to persist and follow the graph. Actual cursor
resets supply all the well-founded search used for the raw Foundation axiom. -/
def descent (down : ∀ a : Site L ι, ∀ x y, M.E a x y → a.Down x y) :
    (frame L ι).Descent M.E sky where
  persist := fun hf h => M.stable hf h
  Pin := pinned
  Credit := reserve
  kernel := reserveSquares L ι
  later := Later
  wf := later_wf
  start := by
    intro r a _ ha x
    obtain ⟨b,m,_,q,pin⟩ := reset_sky ha.2 x
    have hn := ha.1.2
    exact ⟨b,m.obj,⟨0,m.weaken (by omega),rfl⟩,⟨q.symm ▸ hn,m.level.symm ▸ hn⟩,pin⟩
  reset := by
    intro a b l x u pin ready h
    obtain ⟨m,rfl,same⟩ := ready_left ready
    obtain ⟨c,g,lt,q,whereAt⟩ := reset_down (pin.keep m same) (down _ _ _ h)
    have hn := ((reserveSquares L ι).good ready).2
    exact ⟨c,g.obj,m.trans_later lt,⟨0,g.weaken (by omega),rfl⟩,
      ⟨q.symm ▸ hn,g.level.symm ▸ hn⟩,whereAt⟩

end Dots.Site
