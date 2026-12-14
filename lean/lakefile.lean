import Lake
open Lake DSL

package «lee_conjecture» where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib «LeeConjecture» where
  roots := #[`LeeConjecture]

lean_lib «AuditAxioms» where
  roots := #[`AuditAxioms]
