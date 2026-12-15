import Dots

open Dots ZFOA

#check Dots.zf_pto_rank
#check Dots.gameRank_eq_delta
#check Dots.levelRank_lt_pto
#check Dots.presentation_le_levelRank
#check Dots.legal_primrec
#check Dots.domain_primrec
#check Dots.comparison_primrec
#check Dots.domain_computable
#check Dots.comparison_computable
#check Dots.order_wellOrder
#check Dots.delta_le_pto
#check Dots.pto_le_delta
#check Dots.zf_pto_dots

example : (⨆ P : Presentation, P.orderType) =
    ⨆ n : Nat, (Dots.seed_acc n).rank := Dots.zf_pto_rank

example : (⨆ P : Presentation, P.orderType) =
    @Ordinal.type (Subtype Dots.domain) Dots.order Dots.order_wellOrder := Dots.zf_pto_dots

example {X : Type} {r : X → X → Prop} [IsWellOrder X r] {n : Nat} {a : State}
    (ha : Acc (Dots.Turn n) a) :
    Dots.Winning r n a [] ↔ Ordinal.type r ≤ ha.rank := Dots.winning_iff_le_rank ha

#print axioms Dots.winning_iff_le_rank
#print axioms Dots.zf_pto_rank
#print axioms Dots.domain_primrec
#print axioms Dots.comparison_primrec
#print axioms Dots.legal_primrec
#print axioms Dots.roots
#print axioms Dots.compile
#print axioms Dots.order_wellOrder
#print axioms Dots.zf_pto_dots
