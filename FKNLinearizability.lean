module

public import IntegrableSystems.HeavenlyLattice.FKNModelComparison
public import IntegrableSystems.HeavenlyLattice.FKNCayleyClassification
public import IntegrableSystems.HeavenlyLattice.FKNSingleMapContinuation
public import IntegrableSystems.HeavenlyLattice.FKNRealOrbitClassification
public import IntegrableSystems.HeavenlyLattice.FKNExplicitRealFormSolutions
public import IntegrableSystems.HeavenlyLattice.FKNAxiomAudit

/-!
# Linearisability of Higher-Dimensional Dispersionless Hirota Equations (FKN-5D)

Root library entrypoint importing the complete pure-Mathlib Lean 4 formalization of:
- `FKNModelComparison` & `FKNSingleMapContinuation`: Theorem 1.1 ($d \ge 5$ formal
  Gibbons–Tsarev linearizability and connected chart-overlap continuation);
- `FKNCayleyClassification`: Theorem 1.2 ($n \ge 4$ local two-flat classification into
  the trace hyperplane and the split/conjugate Cayley models);
- `FKNExplicitRealFormSolutions`: Theorem 1.3 ($n \ge 4$ explicit real-analytic non-flat
  solutions on every real determinant orbit);
- `FKNRealOrbitClassification`: Theorem 1.4 ($n \ge 3$ complete classification and exact
  census of real forms of $\{\det U = 1\}$ under $\operatorname{Sp}(2n, \mathbb{R})$);
- `FKNAxiomAudit`: exhaustive foundational audit of all 1,418 public declarations.
-/
