import Dots.Transfer.Binding
import Dots.Arithmetic.PairedTac

/-! Transfer of the numerical certificate along a shared arithmetic signature. -/
namespace Dots.Ops.Shared
open FFL FirstOrder ZFOA

variable {M : Type} [ORingStructure M] {n : Nat} {A : Ops M} (s : Shared n A)
include s

theorem basic (h : ElemArithmetic M) (hs : (standard n).Basic) : A.Basic := by
  refine Paired.transfer ?_ h hs
  unfold Basic
  paired [s]

theorem bounded (h : ElemArithmetic M) (hs : (standard n).Bounded) : A.Bounded := by
  refine Paired.transfer ?_ h hs
  unfold Bounded
  paired [s]

theorem cases (h : ElemArithmetic M) (hs : (standard n).Cases) : A.Cases := by
  refine Paired.transfer ?_ h hs
  unfold Cases Drops Writes Fold Cut Join Split Append Birth Copy Ink Trace Glue Arrow Old
  paired [s]

theorem join : Paired (k := 3) (fun v => (standard n).Join (v 0) (v 1) (v 2))
    (fun v => A.Join (v 0) (v 1) (v 2)) := by
  unfold Join Copy
  paired [s]

end Dots.Ops.Shared
