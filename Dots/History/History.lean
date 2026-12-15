module

public import Mathlib.Data.List.Lex
public import Mathlib.Order.WellFounded

@[expose] public section

namespace ZFOA.History

/-- Kleene–Brouwer order on chronological histories. Reversing both the
alphabet and the lexicographic comparison puts extensions before their
prefixes while retaining the natural order of siblings. -/
def KB (s t : List Nat) : Prop := List.Lex (· > ·) t s

instance : IsStrictTotalOrder (List Nat) KB :=
  inferInstanceAs (IsStrictTotalOrder (List (OrderDual Nat)) (· > ·))

def order (H : List Nat → Prop) (s t : Subtype H) : Prop := KB s.val t.val

instance (H : List Nat → Prop) : IsStrictTotalOrder _ (order H) :=
  InvImage.isStrictTotalOrder (r := KB) (Subtype.val_injective (p := H))

theorem extension {s t : List Nat} (h : s <+: t) (ne : s ≠ t) : KB t s := by
  obtain ⟨u, rfl⟩ := h
  cases u with
  | nil => simp at ne
  | cons a u =>
    simpa only [KB, List.append_nil] using List.Lex.append_left (· > ·)
      (show List.Lex (· > ·) [] (a :: u) from .nil) s

theorem siblings (p : List Nat) {a b : Nat} (h : a < b) (s t : List Nat) :
    KB (p ++ a :: s) (p ++ b :: t) :=
  List.Lex.append_left (· > ·) (.rel h) p

def PrefixClosed (H : List Nat → Prop) : Prop :=
  ∀ ⦃s t : List Nat⦄, s <+: t → H t → H s

end ZFOA.History
