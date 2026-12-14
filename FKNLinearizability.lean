module

public import IntegrableSystems.HeavenlyLattice.FKNModelComparison
public import IntegrableSystems.HeavenlyLattice.FKNCayleyClassification
public import IntegrableSystems.HeavenlyLattice.FKNSingleMapContinuation
public import IntegrableSystems.HeavenlyLattice.FKNRealOrbitClassification
public import IntegrableSystems.HeavenlyLattice.FKNExplicitRealFormSolutions
public import IntegrableSystems.HeavenlyLattice.FKNAxiomAudit

/-!
# Linearisability of Higher-Dimensional Dispersionless Hirota Equations (FKN-5D)

Root library entrypoint importing the pure-Mathlib Lean 4 formalization of the verified
cores of manuscript Theorems 1.4, 1.5(i), 1.7(ii), 1.8, and Lemma 2.3(ii):
- `FKNModelComparison` & `FKNSingleMapContinuation`: Theorem 1.4 (second-order-normalised
  definite-symbol $d \ge 5$ formal Gibbons–Tsarev linearizability and connected continuation);
- `FKNCayleyClassification`: Theorem 1.5(i) (local second-order-normalised definite-symbol
  $n \ge 4$ two-flat classification into the trace hyperplane and split/conjugate Cayley models);
- `FKNExplicitRealFormSolutions`: Theorem 1.7(ii) (explicit $n \ge 4$ real-analytic non-flat
  solution on every canonical real determinant orbit);
- `FKNRealOrbitClassification`: Theorem 1.7(ii) (orbit-classification clause) & Lemma 2.3(ii)
  ($n \ge 3$ $\operatorname{Sp}(2n, \mathbb{R})$ classification and realization of real forms of
  $\{\det U = 1\}$);
- `FKNAxiomAudit`: exhaustive foundational audit of all 1,418 public declarations.
-/
