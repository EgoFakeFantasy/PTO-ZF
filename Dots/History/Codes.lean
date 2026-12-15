import Dots.History.ReplayComputable
import Dots.History.Blocks

namespace ZFOA.Histories
open History Denumerable

variable (K : Histories)

abbrev decode (n : Nat) := ofNat (Nat × List Nat) n

def domain (n : Nat) := K.legal (decode n).1 (decode n).2

def coded (a b : Subtype K.domain) := levelKB (decode a.val) (decode b.val)

/-- This is an order isomorphism, not merely a computable injection of codes. -/
def coding : Blocks.total K.block ≃r K.coded where
  -- Decode first, then move the legality proof to the history in its level.
  toEquiv := ((Equiv.subtypeEquiv (eqv (Nat × List Nat)).symm (fun _ => Iff.rfl)).trans
    (Equiv.subtypeProdEquivSigmaSubtype K.legal)).symm
  map_rel_iff' := by
    rintro ⟨n,h⟩ ⟨m,t⟩
    change levelKB (decode (Encodable.encode (n,h.val))) (decode (Encodable.encode (m,t.val))) ↔ _
    rw [decode, decode, ofNat_encode, ofNat_encode, Blocks.total, Sigma.lex_iff]
    simp only [levelKB]
    by_cases e : n = m
    · subst m
      simp [block, order]
    · simp [e]

end ZFOA.Histories
