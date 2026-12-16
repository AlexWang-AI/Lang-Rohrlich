# A Fermat period matrix for the Lang–Rohrlich conjecture

**Ziqian Wang** · Xiamen University · [ORCID 0009-0008-0082-2502](https://orcid.org/0009-0008-0082-2502)  
[37520232205033@stu.xmu.edu.cn](mailto:37520232205033@stu.xmu.edu.cn) · [480267967@qq.com](mailto:480267967@qq.com)

[Read the paper](Lang-Rohrlich.pdf) · [LaTeX source](Lang-Rohrlich.tex) · [Abstract](abstract.txt) · [Lean proofs](lean/LRBridge.lean) · [Supplementary algebra](lean/README.md) · [Verification output](lean/verification.txt)

## Main results

For each integer $N>2$, a single direct summand of the middle cohomology of
$x_1^N+\cdots+x_{N+1}^N=x_0^N$ realizes all the powers $\Gamma(a/N)^N$ in one period row.
The range $1\leq a<N$ includes every divisor of $N$ greater than one as a reduced denominator.

**Theorem 1.1** constructs the period matrix, identifies the connected algebraic monodromy group and proves the equivalence in Proposition 4.7. The connected group is a torus of dimension $1+\varphi(N)/2$. A power of Frobenius at any split prime generates a Zariski dense subgroup.

**Theorem 1.2** assumes the dimension bound of [Theorem 7.3 in *Monodromy and algebraic relations among periods*](https://raw.githubusercontent.com/openai/math/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf#page=41) for this summand. It gives

$$
\mathrm{trdeg}_{\overline{\mathbb Q}}
\overline{\mathbb Q}\bigl(\pi,\Gamma(1/N),\ldots,\Gamma((N-1)/N)\bigr)
=1+\frac{\varphi(N)}2.
$$

The same weights determine the transcendence degree of every finite family of Laurent monomials. Proposition 2.4 describes the ideal of polynomial relations by saturation of a lattice ideal. The proof of the reduction, including the monodromy computation, is independent of the period bound.

## Reading guide

| Paper | Result |
|---|---|
| §2 | Odd distributions, the upper bound, and the relation ideal |
| §3 | The Fermat projector, the simplex cycle, and a simultaneous rational normalization |
| §4.1–4.2 | Jacobi sums, their valuations, and the character lattice of the monodromy torus |
| §4.3 | The matrix field, the equivalence, and the conditional theorem |

## Reproduce the results

The paper is a single pdfLaTeX source with an embedded bibliography. From the repository root run

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error Lang-Rohrlich.tex
```

Alternatively, run `pdflatex Lang-Rohrlich.tex` three times. For the independent Lean project, install elan and Git, then run

```sh
cd lean
lake exe cache get
lake env lean -DwarningAsError=true LRBridge.lean
```

The project pins Lean 4.33.0 and [Mathlib db584cd6](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d).
The [formalization guide](lean/README.md) lists the mathematical inputs. The Lean file checks the scalar, linear algebra and field arguments, including the conditional implications in `matrix_iff` and `conditional_full_grid`. The paper supplies the geometric constructions and the Galois group identification. The external bound appears as the explicit parameter `hP73`.

The Lean directory also contains three independently checked algebra files. `CoprimeDensity.lean` and `FinitePowerObstruction.lean` cover the finite residue obstruction used in the reduced-numerator analysis. `JacobiCore.lean` adapts Mathlib's proved Gauss/Jacobi identities. These files leave the geometric Frobenius correspondence and the Stickelberger valuation theorem as explicit external mathematics.

## Acknowledgments

The author designed the project and directed the research. GPT-6.3 Astra assisted with the mathematical derivations and the examination of intermediate arguments.
