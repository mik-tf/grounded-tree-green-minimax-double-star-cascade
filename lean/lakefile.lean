import Lake
open Lake DSL

package tree_green_doublestar where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover/mathlib4" @ "v4.36.0"

@[default_target] lean_lib TreeGreenDoublestar
