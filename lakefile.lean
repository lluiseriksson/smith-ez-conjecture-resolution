import Lake
open Lake DSL

package «smith_ez» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib «SmithEZ» where
  srcDir := "lean"

lean_exe «audit_axioms» where
  srcDir := "lean"
  root := `AuditAxioms
