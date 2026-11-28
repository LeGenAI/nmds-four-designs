import Lake
open Lake DSL

package NMDSFourDesigns where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "1ea3462986d06c85c98fb18c10082274043405e4"

/-- Every numbered result of the paper, restated and proved (`ComparatorChallenges/NMDSFourDesignsSolution.lean`). -/
@[default_target]
lean_lib NMDSFourDesigns

/-- Definitions and proofs. -/
lean_lib CodingTheoryLib where
  srcDir := "."

/-- Comparator statements (with `sorry` by design; not built by default), solution and axiom audit. -/
lean_lib ComparatorChallenges where
  srcDir := "."
