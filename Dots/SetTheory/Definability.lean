import Foundation.FirstOrder.Tarski.Definability

/-! These set-theoretic formulas are already in the form expected by Foundation's
composition rules. Avoid simplifying the whole context at every subgoal. -/
namespace Dots

scoped macro "definability_only" : tactic =>
  `(tactic| aesop (config := { terminal := true, enableSimp := false })
    (rule_sets := [$(Lean.mkIdent `Definability):ident, -default, -builtin]))

end Dots
