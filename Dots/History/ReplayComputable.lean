import Dots.History.Replay
import Dots.History.Computable

namespace ZFOA.Histories

def Recursive (K : Histories) : Prop := ComputablePred (fun p : Nat × List Nat => K.legal p.1 p.2)

end ZFOA.Histories

namespace ZFOA.Replay

variable {State : Type} [Primcodable State] (R : Replay State)

open Primrec in
theorem eval_primrec (hs : Primrec R.seed)
    (hn : Primrec (fun p : Nat × State × Nat => R.next p.1 p.2.1 p.2.2)) :
    Primrec (fun p : Nat × List Nat => R.eval p.1 p.2) := by
  refine list_foldl (h := fun p sc => sc.1.bind (fun a => R.next p.1 a sc.2))
    snd (option_some.comp (hs.comp fst)) (.mk ?_)
  refine option_bind (fst.comp snd) (.mk ?_)
  exact hn.comp ((fst.comp (fst.comp fst)).pair (snd.pair (snd.comp (snd.comp fst))))

theorem legal_primrec (hs : Primrec R.seed)
    (hn : Primrec (fun p : Nat × State × Nat => R.next p.1 p.2.1 p.2.2)) :
    PrimrecPred (fun p : Nat × List Nat => R.legal p.1 p.2) := by
  classical
  apply Primrec.primrecPred
  refine (Primrec.option_isSome.comp (R.eval_primrec hs hn)).of_eq ?_
  intro p
  simp [legal, ← Option.isSome_iff_exists]

end ZFOA.Replay
