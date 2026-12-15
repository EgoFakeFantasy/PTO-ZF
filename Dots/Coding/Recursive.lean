import Dots.Coding.WriteCode
import Dots.Coding.FoldCode
import Dots.History.ReplayComputable

namespace Dots
open Primrec

theorem seed_primrec : Primrec seed :=
  State.mk_primrec.comp (const []) (Page.mk_primrec.comp
    ((const []).pair ((const (Graph.mk [] [])).pair (Primrec.id.pair (const none)))))

/-- Decode the command by its residue modulo three, then unpair the payload
    for writes and folds. -/
theorem step_primrec : Primrec fun p : Nat × State × Nat => step p.1 p.2.1 p.2.2 := by
  have hc : Primrec fun p : Nat × State × Nat => p.2.2 := snd.comp snd
  have hr := nat_mod.comp hc (const 3)
  have hv := nat_div.comp hc (const 3)
  have hk := unpair.comp hv
  have hx := fst.comp hk
  have hopt := Primrec.ite (Primrec.eq.comp hx (const 0)) (const none)
    (option_some.comp (nat_sub.comp hx (const 1)))
  exact Primrec.ite (Primrec.eq.comp hr (const 0))
    (State.descend_primrec.comp ((fst.comp snd).pair (fst.pair hv)))
    (Primrec.ite (Primrec.eq.comp hr (const 1))
      (State.write_primrec.comp ((fst.comp snd).pair (fst.pair (hopt.pair (snd.comp hk)))))
      (State.fold_primrec.comp ((fst.comp snd).pair hk)))

theorem legal_primrec : PrimrecPred fun p : Nat × List Nat => tree.legal p.1 p.2 :=
  machine.legal_primrec seed_primrec step_primrec

end Dots
