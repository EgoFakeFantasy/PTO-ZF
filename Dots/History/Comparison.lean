import Dots.History.ReplayComputable
import Dots.Ordinal.PTO

/-! A single level embeds into a ZF-provable presentation. This gives both
well-foundedness and a bound on its order type, without adding levels. -/
namespace ZFOA.Histories

def BlockCovers (K : Histories) (n : Nat) : Prop :=
  ∃ P : Presentation, Nonempty (K.block n ↪r P.rel)

variable {K : Histories} {n : Nat}

theorem BlockCovers.wellOrder (h : K.BlockCovers n) : IsWellOrder _ (K.block n) := by
  obtain ⟨P, ⟨f⟩⟩ := h
  exact f.isWellOrder

theorem BlockCovers.le_pto (h : K.BlockCovers n) :
    @Ordinal.type _ (K.block n) h.wellOrder ≤ pto := by
  let _ := h.wellOrder
  obtain ⟨P, ⟨f⟩⟩ := h
  exact P.lower f

end ZFOA.Histories
