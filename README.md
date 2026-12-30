# Five Squarings for an Extremal Odd Polynomial

**Samuil Petkov** · [Hexagon 2612.12074v1](https://hexagonmath.org/2612.12074) · [Read the paper](paper/main.pdf) · [Lean proofs](lean/) · [Verification guide](lean/README.md)

Among odd polynomials of degree at most 33 that map the unit interval into itself, one has the largest slope at zero. How much work does it take to evaluate it?

Write the maximizer as $F(x)=x h(x^2)$. Start with two storage locations holding $t$ and an affine polynomial in $t$. At each step, keep one value and replace the other by

$$
a S^2+T,
$$

where $S$ and $T$ are affine functions of both old values. Their coefficients are arbitrary real numbers. We count the steps to compute $h(t)$, excluding the initial substitution and final multiplication by $x$.

**Exactly five steps are necessary and sufficient.** Four successive squarings reach degree 16, the degree of $h$. The obstruction lies in a relation among six coefficients that every four-step output satisfies. Even limits of admissible four-step maps lose more than $9/200$ in slope at zero. Without imposing the range constraint, the uniform error of the odd map on $[0,1]$ still exceeds $1/80$.

The [construction on page 4](paper/main.pdf#page=4) is a useful starting point. Every monic polynomial of degree eight can be written in four steps. The optimal factor is a scaled square of one such polynomial. If the squared input must itself be the value that survives the write, the [last section](paper/main.pdf#page=9) shows why even extra steps fail. The optimizer sends eight positive inputs to zero, so a large slope alone does not make it a good polar iteration.

## Checking the results

- [Quantitative gaps](lean/Paper46CertifiedConclusion.lean) gives the unique optimizer and both lower bounds. [Exact cost](lean/Paper46Five.lean) proves the matching upper bound. [Compression](lean/Paper46Tower.lean) treats the more restrictive rule at arbitrary depth.
- The [Lean project](lean/README.md) pins Lean 4.37.0 and mathlib. From `lean/`, run `lake exe cache get` followed by `python replay.py`. The [inventory](lean/verified.txt) records source digests and 553 explicit declaration checks across 30 modules.
- Four optional Python scripts independently check arithmetic from the Lean sources. They use the standard library only. Run `python checks/endpoints.py`, `python checks/columns.py`, `python checks/rays.py` and `python checks/cone.py` with assertions enabled. These test parts of the dyadic certificate. Section 7 presents a separate rational calculation with shorter inputs.
- To rebuild the [article](paper/main.tex), run `pdflatex -halt-on-error main.tex` twice in `paper/`.

OpenAI Codex and Gemini 4 Neon contributed to the arguments, formalization and writing.

## Licenses

The [manuscript and LaTeX source](paper/) are © 2026 Samuil Petkov, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean proofs, supporting code and documentation are available under the [Apache License 2.0](LICENSE).
