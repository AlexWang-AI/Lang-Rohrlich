# Lean formalization of the Fermat period reduction

This directory is a self-contained Lake project with one direct dependency, Mathlib. The toolchain and dependency revisions are fixed in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

## Check the file

Install elan and Git. In this directory run

```sh
lake exe cache get
lake env lean -DwarningAsError=true LRBridge.lean
```

The first command downloads dependencies and the Mathlib cache. On a prepared installation only the second command is needed. The default target of `lake build` is the library `LRBridge`.

[LRBridge.lean](LRBridge.lean) has 735 lines and 44 theorems. The final commands print the two main theorem types and the axiom dependencies of every theorem. [verification.txt](verification.txt) records a successful run on Lean 4.33.0. The output uses only `propext`, `Classical.choice` and `Quot.sound`. There are no uses of `sorry`, `admit`, `native_decide` or custom axioms. Axiom reports concern global dependencies. The theorem signatures give the mathematical hypotheses.

## Proof map

| Part of the paper | Lean declarations | Verified implication |
|---|---|---|
| Lemma 3.3 and Proposition 3.2 | `dirichlet_quotient`, `rowPoly_coefficients`, `rational_scale`, `normalized_eq` | The iterated beta product and the common normalization give the specified powers of Gamma values. |
| Proposition 2.2 and Theorem 4.5 | `charRank_eq`, `kernel_saturated` | Odd spanning implies the character quotient has rank $1+\varphi(N)/2$. The integral kernel is saturated. |
| Corollary 4.3 and Theorem 4.5 | `separate_powers`, `laurent_separation` | Distinct weights and the valuation law imply separation after taking powers and finite Vandermonde elimination. |
| Proposition 4.7 | `factor_from_row`, `inv_entries`, `periodField_eq`, `grid_trdeg` | Algebraic column lines and one rational row give the factorization. Inverting the comparison preserves the entry field. Gamma reflection and power relations give the transcendence degree identity. |
| Proposition 4.7, parts (1) and (3) | [`matrix_iff`](LRBridge.lean#L618) | The full-grid equality is equivalent to the monodromy dimension bound under the inputs below. |
| Theorem 1.2 | [`conditional_full_grid`](LRBridge.lean#L632) | The period bound implies the dimension formula and algebraic independence of the selected powers. |

Forty theorems concern the period calculation. The last four are independent real inequalities and are not used by the two main statements.

## Mathematical inputs

The grid contains every numerator $1\le a<N$. The coefficient field `Qbar` is the algebraic closure of the rationals inside the complex numbers. For $N>2$ the main statements take the following data.

- `OddSpan` supplies the odd spanning conclusion of Lemma 2.1.
- `PowerRelations` supplies the cleared multiplicative relations of Proposition 2.2 for the chosen index family. The upper bound and independence conclusion are derived in Lean.
- `hζ` and `hM` specify a primitive root of unity and an invertible comparison matrix. `AlgebraicLines` and `PeriodRow` record the column lines and the common rational row computed in Section 3.
- `hgroup` identifies the dimension of the connected arithmetic group with the rank of the character quotient, as proved in Theorem 4.5.
- Only `conditional_full_grid` takes `hP73`, the numerical specialization of the external period bound.

The paper establishes the odd distribution statement, geometric realization, and arithmetic group identification by classical arguments. The formalization covers the equivalence of the dimension statements and the resulting independence theorem. The locus formulation and the relation ideal are proved in the text.

## Supplementary algebra files

- `CoprimeDensity.lean` proves the mod-3 finite obstruction used for the reduced-numerator counterexample.
- `FinitePowerObstruction.lean` packages the same argument for an arbitrary finite residue modulus and gives the mod-3 instance.
- `JacobiCore.lean` adapts Mathlib's proved Gauss/Jacobi identities to the notation used by the paper. It does not formalize the geometric Frobenius correspondence or the Stickelberger valuation theorem.

These files are deliberately independent of the external interfaces `hP73`, `AlgebraicLines`, `PeriodRow` and `hgroup`. They compile with the same Lean and Mathlib revisions as `LRBridge.lean`.

## Contact

Ziqian Wang, Xiamen University · [ORCID](https://orcid.org/0009-0008-0082-2502)  
[37520232205033@stu.xmu.edu.cn](mailto:37520232205033@stu.xmu.edu.cn) · [480267967@qq.com](mailto:480267967@qq.com)
