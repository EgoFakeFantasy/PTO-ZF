import Dots.Game
import Mathlib.Computability.Primrec.List

/-! Product codes for the game records. In both directions the maps between
records and tuples are primitive recursive for the transported coding. -/
namespace Dots
open Primrec

namespace Dot

private def fields : Dot ≃ Bool × Nat × Nat × Nat where
  toFun z := (z.black, z.tick, z.off, z.bound)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Dot := Primcodable.ofEquiv _ fields

theorem mk_primrec : Primrec (fun x : Bool × Nat × Nat × Nat =>
    Dot.mk x.1 x.2.1 x.2.2.1 x.2.2.2) := of_equiv_symm (e := fields)

theorem black_primrec : Primrec Dot.black := fst.comp (of_equiv (e := fields))
theorem tick_primrec : Primrec Dot.tick := fst.comp (snd.comp (of_equiv (e := fields)))
theorem off_primrec : Primrec Dot.off := fst.comp (snd.comp (snd.comp (of_equiv (e := fields))))
theorem bound_primrec : Primrec Dot.bound := snd.comp (snd.comp (snd.comp (of_equiv (e := fields))))

end Dot

namespace Graph

private def fields : Graph ≃ Edges × Edges where
  toFun g := (g.same, g.down)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Graph := Primcodable.ofEquiv _ fields

theorem mk_primrec : Primrec₂ Graph.mk := .mk (of_equiv_symm (e := fields))
theorem same_primrec : Primrec Graph.same := fst.comp (of_equiv (e := fields))
theorem down_primrec : Primrec Graph.down := snd.comp (of_equiv (e := fields))

end Graph

namespace Page

private def fields : Page ≃ List Dot × Graph × Nat × Option Nat where
  toFun p := (p.dots, p.graph, p.q, p.pin)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Page := Primcodable.ofEquiv _ fields

theorem mk_primrec : Primrec (fun x : List Dot × Graph × Nat × Option Nat =>
    Page.mk x.1 x.2.1 x.2.2.1 x.2.2.2) := of_equiv_symm (e := fields)

theorem dots_primrec : Primrec Page.dots := fst.comp (of_equiv (e := fields))
theorem graph_primrec : Primrec Page.graph := fst.comp (snd.comp (of_equiv (e := fields)))
theorem q_primrec : Primrec Page.q := fst.comp (snd.comp (snd.comp (of_equiv (e := fields))))
theorem pin_primrec : Primrec Page.pin := snd.comp (snd.comp (snd.comp (of_equiv (e := fields))))
theorem width_primrec : Primrec Page.width := list_length.comp dots_primrec

end Page

namespace State

private def fields : State ≃ List Page × Page where
  toFun a := (a.past, a.now)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable State := Primcodable.ofEquiv _ fields

theorem mk_primrec : Primrec₂ State.mk := .mk (of_equiv_symm (e := fields))
theorem past_primrec : Primrec State.past := fst.comp (of_equiv (e := fields))
theorem now_primrec : Primrec State.now := snd.comp (of_equiv (e := fields))

end State

variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem list_filter {l : α → List β} {f : α → β → Bool} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec (fun x => (l x).filter (f x)) := by
  simp only [← List.filterMap_eq_filter]
  exact listFilterMap hl (.mk (Primrec.ite (Primrec.eq.comp (hf.comp fst snd) (const true))
    (option_some.comp snd) (const none)))

theorem list_contains [BEq α] [LawfulBEq α] :
    Primrec₂ (fun (l : List α) (a : α) => l.contains a) := by
  classical
  exact (@Primrec.eq α _).exists_mem_list.decide.of_eq fun l a => by simp

end Dots
