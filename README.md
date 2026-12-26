# Fractional and Permutation Cut Distances

Lean formalization for the English manuscript of 26 December 2026. The mathematical arguments are those of the manuscript, with the proof differences listed below. The Lean proofs were developed with AI assistance. This package contains no manuscript.

## Build

Use Lean 4.30.0 and Mathlib v4.30.0. The toolchain file and Lake manifest pin the dependencies. Install Git and elan and run these commands in the project root.

```sh
lake exe cache get
lake build
```

Import `Papers.CutDistanceRounding` and open `CutDistanceRounding`. The entry point checks the types and prints the axioms of 23 key declarations. The inspected declarations use only Lean's standard `propext`, `Classical.choice` and `Quot.sound`. No external mathematical theorems are assumed as additional hypotheses of the main results.

## Statements

| Manuscript | Lean declarations | Scope |
| --- | --- | --- |
| Theorem 1, upper bound | `given_coupling`, `Algorithm.weighted`, `zero_cost` | A supplied doubly stochastic coupling of two real symmetric arrays gives a single permutation acting on both indices. Includes zero cost. |
| Section 1, graph interpretation | `graphs_given`, `step_costs_eq`, `simple_step_comparison`, `fr_blowups` | Ordinary simple graphs, equal-mass kernels, and the infimum over common integer copies. |
| Theorem 2 | `electrical_pairing`, `Pairing.energy_iff`, `Network.dual_maxima` | A single pairing of unit demands within components works for every real potential. Includes all reorientations of that pairing. |
| Theorem 3 | `optimal_constants`, `constants_upper`, `Pairing.reverse` | Least constants with both comparison directions, including the sharper upper bound in (4.3). |
| Theorem 1, lower bound | `simple_supremum`, `simple_lub`, `above` | The supremum of ratios on simple graph pairs with positive fractional distance is at least √(2+√5). Every smaller threshold is exceeded. |
| Theorem 1, deterministic guarantee | `Algorithm.guarantee`, `Algorithm.deterministic` | For a supplied rational coupling, `Algorithm.deterministic` verifies a separate exhaustive selector with the same factor 81000. The manuscript’s polynomial-time implementation, its runtime and its bit complexity remain outside this verification. |

The arrays use row and column sums one for couplings. Overlay masses are divided by the order, and both costs divide the unnormalized rectangle maximum by its square. The network stores one orientation for each undirected branch. Parallel branches and zero conductances are allowed. Energy on balanced charges is obtained by solving the Laplacian equation and pairing any solution against the charge. The choice of solution does not affect that value.

## Proof map

The tables follow the manuscript’s continuous numbering. Some comments in the Lean files retain the earlier section-based numbering.

| Lemma | Declaration | Content |
| --- | --- | --- |
| 4 | `stable_capacity` | Removal of weak cuts |
| 5 | `resistance_bound` | Effective resistance and the spanning-tree bound |
| 6 | `VectorSystem.barrier` | Spectral barrier estimate |
| 7 | `SameSupport.strong` | Pairing in components with a cut lower bound |
| 8 | `matrix_factor` | Factorization over the compact matrix set |
| 9 | `row_matching` | Matching two lists of rows |
| 10 | `Network.binary_cuts` | Complement-symmetric rational binary law and the energy identity |
| 11 | `SDP.cube_weights` | Rational weights and the quadratic bound, excluding computation time |

* Sections 2–3 use `stable_capacity`, `resistance_bound`, `VectorSystem.barrier` and `SameSupport.strong`. The cut, spectral and pairing bounds keep the respective constants 10, 1/80, 4000 and 252. The network implementation also handles components with a singular Laplacian.
* Section 4 uses `matrix_factor`, `row_matching`, `permuted_le` and `electrical_weighted`. The finite sign version can use positive weights with arbitrarily small slack and then pass to the limit. The general compact matrix statement is proved separately.
* Section 5 uses `Pairing.controlled`, `Network.binary_cuts`, `bip_exact`, `preserve_labels`, `Smooth.uniform` and `Binary.compare_moments`. The proof splits flows by cycle rounding, uses a determinant argument for complement-symmetric finite laws and compares the two marker averages by Gaussian replacement. It uses a larger auxiliary clique, and approximates real conductances from above on a connected enlarged support before passing to the limit over finitely many pairing profiles.
* Section 6 uses `Triple.contract`, `Triple.energy`, `Triple.family` and `Triple.depth`. Local elimination of outer pairs implements the alternating path and cycle argument. All depths and unrestricted perfect matchings are covered.
* Section 7 uses `groth_ten_thirds`, `SDP.certificate`, `SDP.cube_weights`, `Algorithm.pair` and `Algorithm.permutation`. A finite sign argument proves the sufficient bound 10/3 on the real Grothendieck constant. Direct separation and rational grids give the two-block quadratic certificate, the positive rational weights and the 16D² bound. The stronger Krivine estimate and the ellipsoid implementation are not formalized. The reference implementation `Algorithm.select` enumerates permutations and checks the intermediate signed row bound exhaustively. It is distinct from the manuscript's polynomial-time implementation.

## Version and license

The `v1.0.0` tag corresponds to the first version of this paper proposed for Hexagon. The verification covers the statements and proof steps identified above.

The original Lean sources, build configuration and documentation in this repository are licensed under the [Apache License, Version 2.0](LICENSE). The manuscript is outside the scope of this license. Lean, Mathlib and other dependencies obtained during the build retain their own licenses.
