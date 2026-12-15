import Dots.Transfer.Rules
import Dots.Game.Transport

/-! The two closures computed by saturation supply the numerical traces for
both births and folds. Saved pages inherit soundness via `Reach.saved`. -/
namespace Dots

variable {n : Nat} {b : State}

theorem Reach.sound (hb : Reach n b) : b.now.Sound := by
  induction hb with
  | seed => exact Page.seed_sound n
  | clip _ _ ih => exact { ih with }
  | push => exact State.push_sound _ _ _
  | descend _ hd ih =>
    obtain ⟨_,_,rfl⟩ := State.descend_spec hd
    exact { ih with }
  | fold _ hf _ =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := State.fold_spec hf
    exact Page.paste_sound _ _ _ _ _ _

namespace Ops
open Encodable

private theorem standard_trace {w : Nat} {e : Edges} {input : Nat → Nat → Prop}
    (bounds : ∀ {i j}, (i,j) ∈ Graph.close w e → i < w ∧ j < w)
    (base : ∀ i j, (i,j) ∈ e → input i j) :
    (standard n).Trace w input (fun i j => (i,j) ∈ Graph.close w e) := by
  refine ⟨encode (w,e), ?_, ?_, ?_⟩
  · intro i j _ _ h
    apply base i j
    simpa only [standard, Warshall.stage_zero, Warshall.raw_encode, Warshall.edge_encode] using h
  · intro k i j _ _ _ h
    exact ((Warshall.edge_succ _ k i j).mp h).2.2
  · intro i j h
    obtain ⟨hi,hj⟩ := bounds h
    refine ⟨hi,hj,?_⟩
    simpa only [standard, Warshall.stage_close, Warshall.edge_encode] using h

variable {es fs : Edges} {glue arrow : Nat → Nat → Prop}

/-- The computed width can be supplied separately so the graph equation at
`State.push` and `Page.paste` is definitional. -/
theorem standard_ink_of_width {w : Nat} (hb : Reach n b) (hw : b.now.width = w)
    (hg : b.now.graph = Graph.saturate w es fs)
    (he : ∀ x y, (x,y) ∈ es → glue x y) (hf : ∀ x y, (x,y) ∈ fs → arrow x y) :
    (standard n).Ink (encode b) glue arrow := by
  have hs : (standard n).same (encode b) = fun i j => (i,j) ∈ (Graph.saturate w es fs).same := by
    funext i j
    simp only [standard, Fields.same_encode, List.contains_iff_mem, hg]
  have hd : (standard n).down (encode b) = fun i j => (i,j) ∈ (Graph.saturate w es fs).down := by
    funext i j
    simp only [standard, Fields.down_encode, List.contains_iff_mem, hg]
  have width : (standard n).width (encode b) = w := (Fields.width_encode b).trans hw
  refine ⟨reachCode_encode.mpr hb, ?_⟩
  rw [width, hs, hd]
  constructor
  · refine standard_trace (Graph.same_bounds (glue := es) (arrows := fs)) ?_
    intro i j h
    simp only [Graph.mem_select, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, or_assoc] at h
    exact h.2.2.imp_right (Or.imp (he i j) (he j i))
  · refine standard_trace (Graph.down_bounds (glue := es) (arrows := fs)) ?_
    intro i j h
    simp only [Graph.mem_select, List.any_eq_true, Prod.exists, Bool.and_eq_true,
      List.contains_iff_mem] at h
    obtain ⟨_,_,x,y,hxy,hx,hy⟩ := h
    exact ⟨x,y,hf x y hxy,hx,hy⟩

end Ops
end Dots
