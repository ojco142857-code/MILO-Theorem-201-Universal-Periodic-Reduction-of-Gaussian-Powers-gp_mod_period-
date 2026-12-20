import Lake
open Lake DSL

package «Teorema201ReduccionPeriodica» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema201ReduccionPeriodica» where
  roots := #[`Teorema201ReduccionPeriodica, `Teorema201ReduccionPeriodicaVerificado]
