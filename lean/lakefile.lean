import Lake
open Lake DSL

-- Standalone: no external library is required.
package courantboxes where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target] lean_lib CourantBoxes
