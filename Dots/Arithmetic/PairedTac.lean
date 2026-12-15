import Dots.Arithmetic.Transfer

/-! `paired` proves `Paired` and `PairedFun` goals using the local context.
Use `paired [h.width, h.same]` for extra proofs or `paired [h]` for all fields of a structure.
Give a binary predicate as `Paired (k := 2) (fun v => R (v 0) (v 1))
(fun v => S (v 0) (v 1))`; similarly for `PairedFun` and arities one and three. -/

namespace Dots
open FFL FirstOrder

variable {M : Type} [ORingStructure M] {k : Nat}
  {f f' : (Fin k → Nat) → Nat} {g g' : (Fin k → M) → M}

theorem PairedFun.mul (hf : PairedFun f g) (hf' : PairedFun f' g') :
    PairedFun (fun v => f v * f' v) (fun v => g v * g' v) :=
  comp2 (F := (· * ·)) (G := (· * ·))
    ⟨“x y z. x = y * z”, fun _ => by simp, fun _ => by simp⟩ hf hf'

theorem PairedFun.ne (hf : PairedFun f g) (hf' : PairedFun f' g') :
    Paired (fun v => f v ≠ f' v) (fun v => g v ≠ g' v) := (hf.eq hf').not

private theorem pairedTrue : Paired (M := M) (k := k) (fun _ => True) (fun _ => True) :=
  ⟨⊤, fun _ => by simp, fun _ => by simp⟩

private theorem pairedFalse : Paired (M := M) (k := k) (fun _ => False) (fun _ => False) :=
  ⟨⊥, fun _ => by simp, fun _ => by simp⟩

open Lean Meta Elab Tactic

-- Every quantifier adds another beta redex to older projections.
private partial def reduceHead (e : Expr) : Expr :=
  if e.isHeadBetaTarget then reduceHead e.headBeta else
  if e.isAppOfArity ``id 2 then reduceHead e.appArg! else
  match e with
  | .letE _ _ v b _ => reduceHead (b.instantiate1 v)
  | .mdata _ b => reduceHead b
  | _ => e

private def builtin? (p : Expr) : Option Name :=
  if p.isForall then some (if p.bindingDomain!.isConstOf ``Nat then ``Paired.all else ``Paired.imp)
  else if p.getAppFn.isBVar then some ``PairedFun.proj
  else match p.getAppFn.constName? with
  | some ``And => some ``Paired.and
  | some ``Or => some ``Paired.or
  | some ``Iff => some ``Paired.iff
  | some ``Not => some ``Paired.not
  | some ``Exists => some ``Paired.ex
  | some ``True => some ``pairedTrue
  | some ``False => some ``pairedFalse
  | some ``Eq => some ``PairedFun.eq
  | some ``Ne => some ``PairedFun.ne
  | some ``LT.lt | some ``GT.gt => some ``PairedFun.lt
  | some ``HAdd.hAdd => some ``PairedFun.add
  | some ``HMul.hMul => some ``PairedFun.mul
  | some ``OfNat.ofNat => match p.getAppArgs[1]!.rawNatLit? with
    | some 0 => some ``PairedFun.zero
    | some 1 => some ``PairedFun.one
    | _ => none
  | _ => none

-- Split the head from its arguments explicitly: applying `app2` directly would
-- require unifying `?P (?f v) (?f' v)` with an arbitrary compound predicate.
private def splitApp (p : Expr) (n : Nat) : MetaM (Expr × Array Expr) := do
  guard p.isLambda
  let body := reduceHead p.bindingBody!
  let fn := body.getBoundedAppFn n
  guard (!fn.hasLooseBVars && n ≤ body.getAppNumArgs)
  return (fn, (body.getBoundedAppArgs n).map fun a =>
    mkLambda `v .default p.bindingDomain! a)

private def isPaired (e : Expr) : Bool := e.isAppOf ``Paired || e.isAppOf ``PairedFun

private partial def solvePaired (facts : Array Expr) (goal : MVarId) : MetaM Unit := do
  let t := reduceHead (← instantiateMVars (← goal.getType))
  unless isPaired t do throwTacticEx `paired goal "expected Paired or PairedFun"
  let #[m, inst, arity, p, q] := t.getAppArgs | unreachable!
  if let some rule := builtin? (reduceHead (mkApp p (mkBVar 0))) then
    for g in ← goal.applyConst rule do solvePaired facts g
    return
  for h in facts do
    if ← withReducible <| isDefEqGuarded (← inferType h) t then goal.assign h; return
  let rules := if t.isAppOf ``Paired then #[``Paired.app1, ``Paired.app2, ``Paired.app3]
    else #[``PairedFun.comp1, ``PairedFun.comp2, ``PairedFun.comp3]
  for rule in rules, n in [1:4] do
    let some e ← observing? (do
      let (a, xs) ← splitApp p n
      let (b, ys) ← splitApp q n
      mkAppOptM rule ((#[m, inst, arity] ++ xs ++ ys ++ #[a,b]).map some)) | continue
    let need := (← inferType e).bindingDomain!
    for h in facts do
      if ← withReducible <| isDefEqGuarded (← inferType h) need then
        for g in ← goal.apply (mkApp e h) do solvePaired facts g
        return
  throwTacticEx `paired goal "no matching paired primitive"

syntax "paired" (" [" term,* "]")? : tactic
elab_rules : tactic
| `(tactic| paired $[[$hs,*]]?) => withMainContext do
  let mut facts := #[]
  for d in ← getLCtx do
    if isPaired (reduceHead (← instantiateMVars d.type)) then facts := facts.push d.toExpr
  if let some args := hs then
    for arg in args.getElems do
      let h ← elabTerm arg none
      let type := reduceHead (← inferType h)
      if isPaired type then facts := facts.push h
      else if let some s := type.getAppFn.constName? then
        for field in getStructureFields (← getEnv) s do
          facts := facts.push (← mkProjection h field)
  solvePaired facts (← getMainGoal)
  replaceMainGoal []

end Dots
