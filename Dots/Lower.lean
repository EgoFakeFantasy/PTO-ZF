import Dots.Transfer.Standard
import Dots.Transfer.Apply
import Dots.Transfer.Realize
import Dots.Transfer.Extension

/-! In each elementary arithmetic expansion we take accessibility for
public moves on the actual state codes.
The private domain also contains all the intermediate bookmarks. -/
namespace Dots
open FFL FirstOrder SetTheory ZFOA ArithmeticPullback

namespace K
variable {n : Nat} (k : K n)

theorem seedSafe : k.SeedSafe := by
  intro V _ _ _ _ hc h
  obtain ⟨A,s,node,edge⟩ := k.extension h
  let pages := ArithmeticPullback.domain (ω : V) k.node
  let good := InternalAcc.acc pages (two_definable (ω : V) k.edge)
  have natural : ∀ x ∈ pages, x ∈ (ω : V) := fun _ hx => (mem_domain.mp hx).1
  have read (x : N V) : x.val ∈ pages ↔ A.node x := by
    rw [mem_domain,one_eval hc k.node x,← node]
    exact and_iff_right x.property
  obtain ⟨D,B,hpages,hgood⟩ := realize hc s h pages good natural read
  have laws : D.Laws n := by
    refine B.laws (s.basic h (Ops.std_basic n)) (s.bounded h (Ops.std_bounded n))
      (s.cases h (Ops.std_cases n)) ?_
    intro a ha children
    rw [hgood]
    apply InternalAcc.intro_mem ((read a).mpr ha)
    intro y hy hyx
    let z : N V := ⟨y,natural y hy⟩
    have e := (edge z a).mpr ((two_eval hc k.edge z a).mp hyx)
    have child := children z ((read z).mp hy) e
    rw [hgood] at child
    exact child
  obtain ⟨start,width,blank⟩ := s.seed h
  obtain ⟨α,ok⟩ := B.empty start width blank
  have access := (Table.safety laws _ α ok).1
  rw [hgood] at access
  exact access

end K

theorem roots (n : Nat) : RootSafe tree n := (K.get n).rootSafe (K.get n).seedSafe

theorem recursive : tree.Recursive := legal_primrec.computablePred

theorem fixed_cover (n : Nat) : tree.BlockCovers n :=
  blockCovers tree recursive n (roots n)

instance block_wellOrder (n : Nat) : IsWellOrder _ (tree.block n) :=
  (fixed_cover n).wellOrder

end Dots
