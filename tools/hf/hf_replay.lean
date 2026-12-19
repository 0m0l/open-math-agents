import Lean
/-!
tools/hf/hf_replay.lean: the HF witness's own check of one compiled submission (tools/hf/DESIGN.md, step W3).

Checked on Lean v4.33.1 (the pinned toolchain) by tools/hf/replay_selftest.py in an HF Job: see DESIGN.md D6.

  lake env lean --run tools/hf/hf_replay.lean <olean> <import> <kind> <solution> <target> [args] -- <theorem> [skip ...]

hf_witness.py runs it in a fresh sandbox uid (lts_sandbox.py) that can only read the olean, the toolchain, the
Mathlib/formal-conjectures cache and the merged modules the harness built from main BEFORE the submission's phase.
It never elaborates source and never runs code from the olean (initializers stay disabled):
  1. reads the submission module's constants from <olean>;
  2. refuses any import other than `Init`, <import> (lint's `imports`) and `Mathlib`/`Mathlib.*`, as tools/lint.py
     allows in the source (and any `import all`), then imports only those (trusted oleans);
  3. refuses an olean whose constant names and constants differ (in number or name), a name declared twice, any
     submission constant that reuses an imported name, and any unsafe or partial constant (`Environment.replay`
     skips those without a word) except the `_unsafe_rec` companion of a safe definition of the submission; then
     re-adds every constant of the submission through the kernel (`Environment.replay`), so a forged or truncated
     olean, or one built against a different statement, fails here;
  4. on the replayed environment, rebuilds the statement guard exactly as tools/oma_guard.lean does (expected type
     from constants only, kernel check of `theorem _ : <expected> := @<solution>` under a fixed budget);
  5. collects the axioms of <theorem> as tools/oma_audit.lean does (values of the `skip` placeholders not looked at).
Output: one JSON line {schema: "lts/hf-replay/1", replayed, constants, theorem, guard, axioms, imports, search_path}
(the modules imported, and the search path they were read from, which the witness checks). Any error: exit 1.
The witness decides; this program only reports.
-/
open Lean

namespace HFReplay

def budget : Options := maxRecDepth.set (maxHeartbeats.set {} 200000) 512

def parseName (s : String) : IO Name := do
  let s := if s.startsWith "@" then s.drop 1 else s
  match Syntax.decodeNameLit ("`" ++ s) with
  | some n => pure n
  | none => throw <| IO.userError s!"bad name {s}"

/-- Constants are looked up in the submission's replayed constants, then in the trusted imports. (On v4.33.1
`Environment.find?` of the environment `Environment.replay` returns does not see the replayed constants.) The two
are disjoint: `main` refuses any submission constant with an imported name before the replay. A name the guard
needs from the imports (the target, a value problem's placeholder) is read from the imports only (`imported`). -/
abbrev Lookup := Name → Option ConstantInfo

def find (look : Lookup) (n : Name) : IO ConstantInfo := do
  match look n with
  | some c => pure c
  | none => throw <| IO.userError s!"unknown constant {n}"

def kindTag : ConstantInfo → Nat
  | .axiomInfo _ => 0 | .defnInfo _ => 1 | .thmInfo _ => 2 | .opaqueInfo _ => 3
  | .quotInfo _ => 4 | .inductInfo _ => 5 | .ctorInfo _ => 6 | .recInfo _ => 7

def sameDecl (a b : ConstantInfo) : Bool :=
  a.name == b.name && kindTag a == kindTag b && a.levelParams == b.levelParams && a.type == b.type

/-- The constant `n` of an imported (trusted) module, read from the imports only, never from the submission; and
whatever `look` would return for `n` must be that very constant. -/
def imported (base : Environment) (look : Lookup) (n : Name) : IO ConstantInfo := do
  let some c := base.find? n | throw <| IO.userError s!"{n} is not an imported constant"
  if (base.getModuleIdxFor? n).isNone || c.name != n then
    throw <| IO.userError s!"{n} is not an imported constant"
  match look n with
  | some c' => unless sameDecl c c' do throw <| IO.userError s!"{n} is redeclared by the submission"
  | none => throw <| IO.userError s!"{n} is not an imported constant"
  pure c

/-- `Environment.replay` skips unsafe and partial constants (never added, never checked). Only the `_unsafe_rec`
companion Lean compiles next to a well-founded recursive definition may be partial, and that definition must be a
safe one of the submission; nothing replayed can use a skipped constant (the kernel would not know it). -/
def skippedOk (fresh : Std.HashMap Name ConstantInfo) (n : Name) (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && (!ci.isPartial || match n with
    | .str p "_unsafe_rec" => match fresh[p]? with
      | some (.defnInfo d) => d.safety == .safe
      | _ => false
    | _ => false)

def kernelCheck (env : Environment) (decl : Declaration) : Option Kernel.Exception :=
  match Kernel.Environment.addDecl env.toKernelEnv budget decl with
  | .ok _ => none
  | .error e => some e

def runMeta (env : Environment) (x : Meta.MetaM α) : IO α := do
  let ctx : Core.Context := { fileName := "<hf_replay>", fileMap := default, options := budget }
  let st : Core.State := { env }
  let (a, _) ← (x.run' {} {}).toIO ctx st
  pure a

def levelOrder (e : Expr) : List Name :=
  (collectLevelParams {} e).params.toList

def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun l => (List.range (l.length + 1)).map fun i => l.take i ++ x :: l.drop i

/-- tools/lint.py: the first import is the target's module, any further one is `Mathlib` or `Mathlib.*`; `Init` is
the implicit prelude. Nothing else (no other merged module, no `Lean`, no `import all`) may be in the olean's header. -/
def allowedImport (allow : Name) (i : Import) : Bool :=
  !i.importAll && (i.module == `Init || i.module == allow || (`Mathlib).isPrefixOf i.module)

/-- tools/oma_guard.lean `elabOmaGuard`, as a function of the replayed environment. -/
def guard (env base : Environment) (fresh : Std.HashMap Name ConstantInfo) (look : Lookup) (kind : String)
    (solS tgtS : String) (restS : List String) : IO Unit := do
  let sol ← parseName solS
  let isType := tgtS.startsWith "@"
  let tgt ← parseName tgtS
  let rest ← restS.mapM parseName
  unless fresh.contains sol do throw <| IO.userError s!"{sol} is not the submission's"
  let s ← find look sol
  unless s matches .thmInfo _ do throw <| IO.userError s!"{s.name} is not a theorem"
  let us := s.levelParams.map Level.param
  let t ← imported base look tgt
  let S := if isType then t.type else mkConst t.name (t.levelParams.map Level.param)
  unless t.levelParams.length == s.levelParams.length do
    throw <| IO.userError "universe parameters differ"
  let wrap : Expr → Expr ← match kind, rest with
    | "proof", [] => pure id
    | "disproof", [] => pure mkNot
    | "value", [ph] => do
        let p ← imported base look ph
        let a ← find look `OMA.answer
        unless p.levelParams.isEmpty && a.levelParams.isEmpty do
          throw <| IO.userError "universe polymorphic value"
        let dv : DefinitionVal :=
          { name := Name.mkNum `_oma_guard 1, levelParams := [], type := p.type, value := mkConst a.name,
            hints := .opaque, safety := .safe }
        if (kernelCheck env (.defnDecl dv)).isSome then
          throw <| IO.userError "OMA.answer does not have the placeholder's type"
        let lvl ← runMeta base (Meta.getLevel p.type)
        pure fun S => mkForall `h .default (mkApp3 (mkConst ``Eq [lvl]) p.type (mkConst p.name) (mkConst a.name)) S
    | "reduction", hs => do
        let mut cs : Array Name := #[]
        for h in hs do
          let c ← find look h
          unless c.levelParams.isEmpty do throw <| IO.userError "universe polymorphic hypothesis"
          cs := cs.push c.name
        pure fun S => cs.foldr (fun c e => mkForall `h .default (mkConst c) e) S
    | _, _ => throw <| IO.userError "bad guard spec"
  let tOrder := levelOrder t.type ++ t.levelParams.filter (!(levelOrder t.type).contains ·)
  let sOrder := levelOrder s.type ++ s.levelParams.filter (!(levelOrder s.type).contains ·)
  let firstFor := t.levelParams.map fun n => Level.param (sOrder.getD (tOrder.idxOf n) n)
  let others := if us.length ≤ 5 then (perms us).filter (· != firstFor) else []
  for ls in firstFor :: others do
    let expected := wrap (S.instantiateLevelParams t.levelParams ls)
    let tv : TheoremVal :=
      { name := Name.mkNum `_oma_guard 0, levelParams := s.levelParams, type := expected, value := mkConst s.name us }
    if (kernelCheck env (.thmDecl tv)).isNone then
      return
  throw <| IO.userError s!"{s.name} does not have the catalogued statement's type"

/-- tools/oma_audit.lean `omaCollect`, pure. -/
partial def collect (look : Lookup) (skip : NameSet) (c : Name) : StateM (NameSet × Array Name) Unit := do
  if (← get).1.contains c then return
  modify fun (v, a) => (v.insert c, a)
  let go (e : Expr) : StateM (NameSet × Array Name) Unit := e.getUsedConstants.forM (collect look skip)
  match look c with
  | some (.axiomInfo _) => modify fun (v, a) => (v, a.push c)
  | some (.defnInfo d) => do go d.type; unless skip.contains c do go d.value
  | some (.thmInfo t) => do go t.type; unless skip.contains c do go t.value
  | some (.opaqueInfo o) => do go o.type; unless skip.contains c do go o.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo ct) => go ct.type
  | some (.recInfo r) => go r.type
  | some (.inductInfo i) => do go i.type; i.ctors.forM (collect look skip)
  | none => modify fun (v, a) => (v, a.push (`missing ++ c))

end HFReplay

open HFReplay in
def main (args : List String) : IO UInt32 := do
  try
    let (olean, allowS, rest) ← match args with
      | o :: a :: r => pure (o, a, r)
      | _ => throw <| IO.userError "usage"
    let allow ← parseName allowS
    let spec := rest.takeWhile (· != "--")
    let after := (rest.dropWhile (· != "--")).drop 1
    let (thmS, skipS) ← match after with
      | t :: s => pure (t, s)
      | [] => throw <| IO.userError "usage: no theorem"
    let (kind, solS, tgtS, restS) ← match spec with
      | k :: s :: t :: r => pure (k, s, t, r)
      | _ => throw <| IO.userError "usage: bad guard spec"
    initSearchPath (← findSysroot)
    let (mod, _region) ← readModuleData olean
    for i in mod.imports do
      unless allowedImport allow i do throw <| IO.userError s!"import {i.module} not allowed"
    unless mod.constNames.size == mod.constants.size do
      throw <| IO.userError "malformed olean: constant names and constants differ in number"
    let base ← importModules mod.imports {}
    let mut fresh : Std.HashMap Name ConstantInfo := {}
    for name in mod.constNames, ci in mod.constants do
      unless ci.name == name do throw <| IO.userError s!"malformed olean: {name} holds the constant {ci.name}"
      if fresh.contains name then throw <| IO.userError s!"{name} is declared twice"
      if base.contains name then throw <| IO.userError s!"{name} redeclares an imported constant"
      fresh := fresh.insert name ci
    for (name, ci) in fresh.toList do
      unless skippedOk fresh name ci do throw <| IO.userError s!"{name} is unsafe or partial: never replayed"
    let env ← base.replay fresh
    let thm ← parseName thmS
    unless fresh.contains thm do throw <| IO.userError "the theorem is not the submission's"
    let look : Lookup := fun n => fresh[n]? <|> base.find? n
    IO.eprintln s!"hf_replay: replayed {fresh.size} constants; theorem visible in the replayed env: {env.contains thm}"
    let guardRes ← try guard env base fresh look kind solS tgtS restS; pure "ok" catch e => pure s!"fail: {e}"
    let mut skip : NameSet := {}
    for s in skipS do skip := skip.insert (← parseName s)
    let ((), (_, axs)) := (collect look skip thm).run ({}, #[])
    let axs := (axs.qsort Name.lt).toList.map (·.toString)
    let sp ← searchPathRef.get
    IO.println <| Json.compress <| Json.mkObj [
      ("schema", "lts/hf-replay/1"), ("replayed", true), ("constants", toJson fresh.size),
      ("theorem", toJson thm.toString), ("guard", toJson guardRes), ("axioms", toJson axs),
      ("imports", toJson (mod.imports.toList.map (·.module.toString))), ("search_path", toJson (sp.map (·.toString)))]
    return 0
  catch e =>
    IO.eprintln s!"hf_replay: {e}"
    return 1
