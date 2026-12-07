import Lake
open Lake DSL

package «quantum-entanglement-catalysis» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib QuantumEntanglementCatalysis where
  roots := #[`QuantumEntanglementCatalysis]
