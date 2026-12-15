import Dots.Coding.Projection
import Dots.Coding.Fields
import Dots.Arithmetic.Transfer
import Dots.Coding.Warshall

/-! One numerical language for the standard and the internal tables. Only
the operations of this finite signature need arithmetical definitions. -/
namespace Dots
open FFL FirstOrder ZFOA

structure Ops (M : Type) where
  node : M → Prop
  edge : M → M → Prop
  width : M → M
  ctrl : M → M
  pin : M → M → Prop
  dark : M → M → Prop
  off : M → M → M
  bound : M → M → M
  tick : M → M → M
  idx : M → M → M
  bridge : M → M → Prop
  same : M → M → M → Prop
  down : M → M → M → Prop
  stage : M → M → M
  link : M → M → M → Prop
  seq : M → M → M

namespace Ops
variable {M : Type} [ORingStructure M] {n : Nat}

def seqAt (w i : Nat) : Nat := (getElem? (Denumerable.ofNat (List Nat) w) i).getD 0

def standard (n : Nat) : Ops Nat where
  node := ReachCode n
  edge y x := ∃ b a : State, Encodable.encode b = y ∧ Encodable.encode a = x ∧ Step n b a
  width := Fields.width
  ctrl := Fields.ctrl
  pin := Fields.pin
  dark := Fields.dark
  off := Fields.off
  bound := Fields.bound
  tick := Fields.tick
  idx := Fields.idx
  bridge := Fields.bridge
  same := Fields.same
  down := Fields.down
  stage := Warshall.stage
  link := Warshall.edge
  seq := seqAt

structure Shared (n : Nat) (A : Ops M) : Prop where
  node : Paired (k := 1) (fun v => (standard n).node (v 0)) (fun v => A.node (v 0))
  edge : Paired (k := 2) (fun v => (standard n).edge (v 0) (v 1)) (fun v => A.edge (v 0) (v 1))
  width : PairedFun (k := 1) (fun v => (standard n).width (v 0)) (fun v => A.width (v 0))
  ctrl : PairedFun (k := 1) (fun v => (standard n).ctrl (v 0)) (fun v => A.ctrl (v 0))
  pin : Paired (k := 2) (fun v => (standard n).pin (v 0) (v 1)) (fun v => A.pin (v 0) (v 1))
  dark : Paired (k := 2) (fun v => (standard n).dark (v 0) (v 1)) (fun v => A.dark (v 0) (v 1))
  off : PairedFun (k := 2) (fun v => (standard n).off (v 0) (v 1)) (fun v => A.off (v 0) (v 1))
  bound : PairedFun (k := 2) (fun v => (standard n).bound (v 0) (v 1)) (fun v => A.bound (v 0) (v 1))
  tick : PairedFun (k := 2) (fun v => (standard n).tick (v 0) (v 1)) (fun v => A.tick (v 0) (v 1))
  idx : PairedFun (k := 2) (fun v => (standard n).idx (v 0) (v 1)) (fun v => A.idx (v 0) (v 1))
  bridge : Paired (k := 2) (fun v => (standard n).bridge (v 0) (v 1)) (fun v => A.bridge (v 0) (v 1))
  same : Paired (k := 3) (fun v => (standard n).same (v 0) (v 1) (v 2)) (fun v => A.same (v 0) (v 1) (v 2))
  down : Paired (k := 3) (fun v => (standard n).down (v 0) (v 1) (v 2)) (fun v => A.down (v 0) (v 1) (v 2))
  stage : PairedFun (k := 2) (fun v => (standard n).stage (v 0) (v 1)) (fun v => A.stage (v 0) (v 1))
  link : Paired (k := 3) (fun v => (standard n).link (v 0) (v 1) (v 2)) (fun v => A.link (v 0) (v 1) (v 2))
  seq : PairedFun (k := 2) (fun v => (standard n).seq (v 0) (v 1)) (fun v => A.seq (v 0) (v 1))

end Ops
end Dots
