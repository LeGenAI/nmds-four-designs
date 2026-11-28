import ComparatorChallenges.NMDSFourDesignsSolution

/-!
Dependency edges of the formal proofs, read from the proof terms.

For each certified statement `NMDSFourDesigns.Formal.<name>`, walk the constants used by its proof, through
every auxiliary declaration defined in a module of the project (`CodingTheoryLib.*`, `ComparatorChallenges.*`), and stop at
another certified statement (a direct edge) or at an axiom of `Cited.lean`, `CitedUnique.lean` or `Computed.lean`.
Mathlib is not entered.
Run from the repository root: `lake env lean papers/nmds_four_designs/verification/formal_dag.lean`.
Output lines: `EDGE <user> <used>` and `CITED <user> <axiom>`.
-/

open Lean Elab Command

def nodeIds : List String :=
  ["lem_2_5_arith", "lem_2_5_field", "lem_2_8_1", "lem_2_8_2", "lem_2_8_2_stable", "lem_3_1", "cor_3_2",
   "lem_3_3_1", "lem_3_3_2", "prop_3_4_1", "prop_3_4", "prop_3_4_4_blocks", "eq_3_1", "eq_3_1_members",
   "prop_3_5", "prop_3_5_N5", "thm_1_1_1", "thm_1_1_2", "thm_1_1_3", "thm_3_7", "cor_3_8_1", "cor_3_8_2",
   "prop_4_1_1", "prop_4_1_2", "prop_4_1_tau4", "prop_4_1_3", "prop_4_1", "prop_4_1_tau4_schur",
   "prop_4_1_3_schur", "lem_4_2_of_overgroup", "lem_4_2", "prop_4_3", "prop_4_3_1", "prop_4_3_2",
   "thm_1_2_of_overgroup", "thm_1_2", "cor_4_4_of_overgroup", "cor_4_4", "thm_4_5_1", "thm_4_5_2",
   "prop_3_9_1", "prop_3_9_2", "eq_1", "prop_6_1",
   "lem_5_1", "lem_5_2", "lem_5_3", "prop_5_4", "lem_5_5_1", "lem_5_5_2", "lem_5_5_3", "lem_5_6", "lem_5_7_1",
   "lem_5_7_2", "lem_5_8_1", "lem_5_8_2", "thm_5_9", "thm_1_3_1", "thm_1_3_2"]

def formalName (s : String) : Name := (`NMDSFourDesigns.Formal).str s

def usedBy (ci : ConstantInfo) : Array Name :=
  ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[]) ++ ci.type.getUsedConstants

def collect (env : Environment) (nodes : NameSet) (start : Name) : NameSet × NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut deps : NameSet := {}
  let mut cited : NameSet := {}
  let mut stack : Array Name := #[]
  if let some ci := env.find? start then
    stack := usedBy ci
  let mut fuel := 2000000
  while stack.size > 0 && fuel > 0 do
    fuel := fuel - 1
    let c := stack.back!
    stack := stack.pop
    if visited.contains c || c == start then continue
    visited := visited.insert c
    if nodes.contains c then
      deps := deps.insert c
      continue
    if (`NMDSFourDesigns.Cited).isPrefixOf c || (`NMDSFourDesigns.Computed).isPrefixOf c then
      cited := cited.insert c
      continue
    let inProject := match env.getModuleIdxFor? c with
      | some i => let m := env.header.moduleNames[i.toNat]!
                  (`CodingTheoryLib).isPrefixOf m || (`ComparatorChallenges).isPrefixOf m
      | none => true  -- declared in this file
    if inProject then
      if let some ci := env.find? c then
        stack := stack ++ usedBy ci
  return (deps, cited)

run_cmd do
  let env ← getEnv
  let nodes : NameSet := nodeIds.foldl (fun s n => s.insert (formalName n)) {}
  for n in nodeIds do
    let nm := formalName n
    unless env.contains nm do
      logInfo m!"MISSING {nm}"
      continue
    let (deps, cited) := collect env nodes nm
    for d in deps.toList do
      IO.println s!"EDGE {n} {d.componentsRev.head!}"
    for c in cited.toList do
      IO.println s!"CITED {n} {c}"
  IO.println "DONE"
