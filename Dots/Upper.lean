import Dots.Upper.Labels.AnswerSet
import Dots.Upper.Labels.CutTruth
import Dots.Upper.Labels.Collections
import Dots.Upper.Labels.Least

/-! Dots alone supplies all the moves in this argument. A common failure of
all starting bounds would put the ledger inside a model of the very theory
which proves that it has a least element. -/
namespace Dots
open FFL FirstOrder SetTheory ZFOA

namespace Site.Label
variable {L : Literal} (G : Limit L)

theorem raw : Raw (world G).V :=
  (world G).raw (edgeDown G) (roofs G) (cuts G) (collects G)

noncomputable def rows : RawRows G.native.M (world G).V := by
  let I := (Limit.numbers G).choose
  have h := (Limit.numbers G).choose_spec
  exact { R := Represents G, I := I, total := fun i => (h.1 i).imp fun _ r => r.1,
          openMem := openMem G, pack := pack G, inside := h.1, cover := h.2,
          uniqueMin := uniqueMin G }

include G in
theorem excludes : ¬ 𝗭𝗙 ⊢ L.WO := by
  let R := raw G
  let A := rows G
  have h := G.native.elem
  have m : A.MemMinimum := memMin G
  have mix : A.MixedMinimum := fun f hf => firstPair G f (.inr hf)
  let r := A.rows h R m
  have hc := Source.NumericBridge.correct h (r.val h) (r.bijective h) (r.lt_iff_mem h)
    (A.mixedMinimum h R m mix)
  obtain ⟨S,hS⟩ := answerSet G R (A.inf h R) (fun i => (r.val h i).val)
    (fun _ _ hx => A.rows_val_eq h R m hx)
  exact received_contradiction G hc hS

end Site.Label

theorem exclude (L : Literal) (_ : Admissible L) (proof : 𝗭𝗙 ⊢ L.WO) :
    ¬ ∀ n, Bad L.rel n (seed n) [] := fun bad =>
  Site.Label.excludes (Site.generic L Site.Label bad) proof

theorem compile (P : Presentation) : ∃ n, Winning P.rel n (seed n) [] :=
  not_forall_not.mp (exclude P.literal P.admissible P.proof)

end Dots
