import Lean

/-!
# `omega` on what matters

The handler proofs keep many address facts `(p + c).toNat = p.toNat + c` in context, and `omega` reads every one
of them on every call: each brings in an atom `(p + c).toNat` it must relate through `% 2 ^ 64`, so a call costs
time and memory in the number of such facts, used or not. `aomega` clears first the address facts whose left side
occurs in neither the goal nor another fact `omega` reads. In a file that sets `launchpad.aomega`, `omega` tries
`aomega` and falls back to the plain tactic if that fails; elsewhere it is the plain tactic. Only the search
changes: what is proved, and the kernel's check of it, are the same.
-/

namespace LaunchpadProofs

open Lean Meta Elab Tactic

/-- Whether `t` is an address fact `(p + c).toNat = …`; its left side if so. -/
def addrFactLhs? (t : Expr) : Option Expr :=
  match t.eq? with
  | some (_, lhs, _) =>
    if lhs.isAppOfArity ``UInt64.toNat 1 && lhs.appArg!.isAppOfArity ``HAdd.hAdd 6 then some lhs else none
  | none => none

/-- Whether `t` is a fact `omega` reads: an order, an equation or disequation of numbers, or a connective of
them (to depth `n`). -/
def arithFact : Nat → Expr → MetaM Bool
  | 0, _ => return false
  | n + 1, t => do
    let t ← whnfR t
    match t.getAppFn.constName?, t.getAppNumArgs with
    | some ``LE.le, 4 | some ``LT.lt, 4 | some ``GE.ge, 4 | some ``GT.gt, 4 => return true
    | some ``Eq, 3 | some ``Ne, 3 =>
      let ty ← whnfR (t.getArg! 0)
      return ty.isConstOf ``Nat || ty.isConstOf ``Int
    | some ``Not, 1 => arithFact n (t.getArg! 0)
    | some ``And, 2 | some ``Or, 2 | some ``Iff, 2 =>
      return (← arithFact n (t.getArg! 0)) || (← arithFact n (t.getArg! 1))
    | _, _ => return false

/-- `omega` on what matters: the address facts `(p + c).toNat = …` whose left side occurs in neither the goal nor
another fact `omega` reads are cleared first, so that each call carries only the address facts it can use. -/
elab "aomega" : tactic => do
  let g ← getMainGoal
  let g' ← g.withContext do
    let mut facts : Array (FVarId × Expr) := #[]
    let mut others : Array Expr := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      match addrFactLhs? d.type with
      | some lhs => facts := facts.push (d.fvarId, ← instantiateMVars lhs)
      | none => if (← arithFact 8 d.type) then others := others.push (← instantiateMVars d.type)
    if facts.isEmpty then return g
    others := others.push (← instantiateMVars (← g.getType))
    let mut toClear : Array FVarId := #[]
    for (fv, lhs) in facts do
      unless others.any (fun e => (e.find? (· == lhs)).isSome) do
        toClear := toClear.push fv
    g.tryClearMany toClear
  replaceMainGoal [g']
  evalTactic (← `(tactic| omega (config := {})))

/-- `omega` through `aomega`, where set (the handler proofs whose contexts carry many address facts). -/
register_option launchpad.aomega : Bool := {
  defValue := false
  descr := "run omega through aomega (clear the address facts the goal does not mention first)"
}

/-- `omega`, or with `launchpad.aomega` set, `aomega` and, if that fails, `omega`. -/
elab "omega_sel" : tactic => do
  if launchpad.aomega.get (← getOptions) then
    evalTactic (← `(tactic| first | aomega | omega (config := {})))
  else
    evalTactic (← `(tactic| omega (config := {})))

macro_rules
  | `(tactic| omega) => `(tactic| omega_sel)

end LaunchpadProofs
