import Dots.History.ReplayComputable
import Dots.History.Blocks

namespace Dots
open ZFOA

/-- Each first move selects a fresh copy of the same tree. -/
def fan (K : Histories) : Histories where
  legal n s := K.legal n s.tail
  empty := K.empty
  closed n := by
    intro s t hp ht
    exact K.closed n (t := t.tail) (by simpa only [List.drop_one] using hp.drop 1) ht

open Primrec in
theorem fan_recursive {K : Histories} (h : K.Recursive) : (fan K).Recursive := by
  classical
  unfold Histories.Recursive at h
  have ht : Primrec (fun p : Nat × List Nat => (p.1, p.2.tail)) :=
    fst.pair (list_tail.comp snd)
  exact (h.decide.comp ht.to_comp).computablePred

/-- Embed the prefix into separate branches of a block of maximal type. -/
theorem prefix_fan (K : Histories) [∀ n, IsWellOrder _ (K.block n)] (k : Nat) :
    ∃ n, Nonempty (Blocks.prefixOrder K.block k ↪r (fan K).block n) := by
  -- Include zero so that the empty prefix needs no separate case.
  obtain ⟨n, _, hn⟩ := Finset.exists_max_image (insert 0 (Finset.range k))
    (fun i => Ordinal.type (K.block i)) (Finset.insert_nonempty _ _)
  have emb (i : Fin k) : Nonempty (K.block i.val ↪r K.block n) :=
    Ordinal.type_le_iff'.mp (hn i.val (Finset.mem_insert_of_mem (Finset.mem_range.mpr i.isLt)))
  let f (i : Fin k) := (emb i).some
  unfold Blocks.prefixOrder
  refine ⟨n, ⟨RelEmbedding.ofMonotone
    (fun x => ⟨x.1.val :: (f x.1 x.2).val, (f x.1 x.2).property⟩) ?_⟩⟩
  rintro _ _ (⟨a, b, h⟩ | ⟨a, b, h⟩)
  · exact History.siblings [] h _ _
  · exact List.Lex.cons ((f _).map_rel_iff.mpr h)

end Dots
