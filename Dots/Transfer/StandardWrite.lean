import Dots.Transfer.Rules
import Dots.Transfer.StandardCopy
import Dots.Transfer.StandardInk

/-! A write is one control cut followed by the recorded sequence of births.
Each new bookmark encodes exactly the state preceding that birth. -/
namespace Dots.Ops
open Encodable

variable {n k : Nat} {a b : State} {x : Option Nat}

private theorem push_dot (a : State) (n : Nat) (x : Option Nat) :
    (a.push n x).now.dots[a.now.width]? = some ⟨x.isNone,a.past.length,0,n⟩ :=
  List.getElem?_concat_length

private theorem std_birth (ha : Reach n a) (x : Option Nat) :
    (standard n).Birth (encode a) (encode (a.push n x)) := by
  have last := push_dot a n x
  refine ⟨std_copy_push ha x,?_⟩
  simp only [standard, Fields.width_encode, Fields.ctrl_encode, Fields.pin_encode]
  refine ⟨?_,?_,Fields.off_encode last,?_,?_,rfl,fun _ => Iff.rfl⟩
  · simp [State.push, Page.width]
  · rw [Fields.tick_encode last (r := a.now) (by simp [State.push])]
    simp [State.push]
  · rw [Fields.bridge_encode last]
    simp [Page.bridge, State.push, Page.width]
  · intro i hi
    have old := List.getElem?_eq_getElem hi
    have kept : (a.push n x).now.dots[i]? = some a.now.dots[i] :=
      (List.getElem?_append_left hi).trans old
    rw [Fields.off_encode kept, Fields.off_encode old, Fields.bound_encode kept,
      Fields.bound_encode old, Fields.dark_encode kept, Fields.dark_encode old,
      Fields.bridge_encode kept, Fields.bridge_encode old]
    refine ⟨rfl,rfl,id,?_⟩
    intro bridge
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with eq | lt
    · change i+1 = a.now.width at eq
      rw [Page.bridge,eq,last] at bridge
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at bridge
      exact .inr ⟨bridge.1.symm,eq,(Fields.dark_encode last).mpr bridge.2⟩
    · left
      simpa only [Page.bridge, State.push, List.getElem?_append_left lt] using bridge

private theorem push_ink (ha : Reach n a)
    (hx : (x.all fun i => decide (i < a.now.width)) = true) {R : Nat → Nat → Prop}
    (arrows : ∀ i j, (i,j) ∈ a.now.arrows x → R i j) :
    (standard n).Ink (encode (a.push n x)) (Fields.same (encode a))
      (fun i j => Fields.down (encode a) i j ∨ R i j) := by
  refine standard_ink_of_width (ha.push hx) (w := a.now.width+1)
    (es := a.now.graph.same) (fs := a.now.graph.down ++ a.now.arrows x)
    (by simp [State.push, Page.width]) rfl ?_ ?_
  · intro i j h
    exact (Fields.same_encode _ _ _).mpr (List.contains_iff_mem.mpr h)
  · intro i j h
    rcases List.mem_append.mp h with old | new
    · exact .inl ((Fields.down_encode _ _ _).mpr (List.contains_iff_mem.mpr old))
    · exact .inr (arrows i j new)

private theorem std_append (ha : Reach n a)
    (hx : (x.all fun i => decide (i < a.now.width)) = true) :
    (standard n).Append (encode a) (encode (a.push n x)) := by
  refine ⟨reachCode_encode.mpr ha, std_birth ha x, ?_⟩
  simp only [standard, Fields.width_encode, Fields.dark_encode (push_dot a n x)]
  cases x with
  | none =>
    refine .inl ⟨rfl,push_ink ha hx ?_⟩
    intro i j h
    obtain ⟨w,hw,e⟩ := List.mem_map.mp h
    cases e
    exact ⟨List.mem_range.mp hw,rfl⟩
  | some u =>
    refine .inr ⟨by simp,u,by simpa using hx,push_ink ha hx ?_⟩
    intro i j h
    rcases List.mem_cons.mp h with e | h
    · cases e; exact .inl ⟨rfl,rfl⟩
    obtain ⟨w,hw,e⟩ := List.mem_map.mp h
    cases e
    obtain ⟨hw,h⟩ := List.mem_filter.mp hw
    have lt := List.mem_range.mp hw
    obtain ⟨black,down⟩ := Bool.and_eq_true_iff.mp h
    have dot := List.getElem?_eq_getElem lt
    rw [dot] at black
    exact .inr ⟨rfl,lt,(Fields.dark_encode dot).mpr black,(Fields.down_encode _ _ _).mpr down⟩

theorem std_write (ha : Reach n a) (run : a.write n x k = some b) :
    (standard n).Writes (encode a) (encode b) := by
  obtain ⟨pos,hx,rfl⟩ := State.write_spec run
  let p := a.control (a.now.q-1) a.now.pin
  have hp : Reach n p := ha.clip ((Nat.sub_le _ 1).trans ha.shape.now.q)
  let f := encode (List.ofFn fun i : Fin (k+2) => encode (p.batch n x i))
  have atCode (i : Nat) (hi : i ≤ k+1) :
      (standard n).seq f i = encode (p.batch n x i) := by
    simp only [standard, seqAt, f, Denumerable.ofNat_encode, List.getElem?_ofFn,
      Nat.lt_succ_of_le hi, ↓reduceDIte, Option.getD_some]
  refine ⟨k+1,f,atCode _ le_rfl,?_⟩
  rw [atCode 0 (Nat.zero_le _),State.batch]
  refine ⟨std_cut ha hp,?_,?_,?_⟩
  · simp only [standard, Fields.ctrl_encode, p, State.control]
    omega
  · intro i
    simp only [standard, Fields.pin_encode, p, State.control]
  · intro i hi
    rw [atCode i hi.le,atCode (i+1) hi,State.batch]
    apply std_append (hp.batch hx i)
    cases i with
    | zero => exact hx
    | succ i => cases x <;> simp [State.batch, State.push, Page.width]

end Dots.Ops
