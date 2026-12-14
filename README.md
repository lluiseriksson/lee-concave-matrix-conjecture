# Sharp Frobenius Subadditivity for Concave Functions of Matrix Sums

This repository accompanies the manuscript *Sharp Frobenius Subadditivity for Concave Functions of Matrix Sums: Resolution of the Lee-Audenaert-Kittaneh Conjecture for All Dimensions, Summands, and Hilbert-Schmidt Operators*, which resolves in full generality the concave-function Frobenius conjecture of Eun-Young Lee (*Operators and Matrices* 6 (2012), 613-619; Audenaert and Kittaneh, arXiv:1201.5232, Problem 1, Eq. (Fc)) across all matrix dimensions $n \ge 1$, all numbers of summands $m \ge 1$, all nonnegative concave functions $f : [0, \infty) \to [0, \infty)$, and infinite-dimensional Hilbert-Schmidt operators:

$$
\left\| f\!\left(\left|\sum_{k=1}^m A_k\right|\right) \right\|_2
\;\le\;
\sqrt{\frac{1 + \sqrt{\min(m, n)}}{2}}
\left\| \sum_{k=1}^m f(|A_k|) \right\|_2.
$$

## Companion Verification Layers

1. **Zero-float exact algebraic and rational-interval verification** (`verify/verify_zero_float.py`): AST-audited `(0, 0, 0)` (zero floating-point literals, zero `float()` calls, zero floating-point imports), operating strictly in $\mathbb{Q}$, exact quadratic extensions $\mathbb{Q}(\sqrt{d})$, and monotone Newton rational-interval enclosures.
2. **100-digit arbitrary-precision verification** (`verify/hp_check.py`): `mpmath` checks verifying exact sharpness, strict nonlinear bounds, infinitesimal approach, non-normal $3 \times 3$ matrices, discontinuous concave functions with a jump at $0$, and Schatten $p$-norm power witnesses.
3. **Adversarial test suite** (`tests/test_verify.py`): executed under `pytest -W error`, including negative controls (non-concave $f(t)=t^2$, suboptimal constants, unit-constant failure above $\alpha = 2/3$, and AST float-injection checks).
4. **Lean 4.36.0 `Init`-only scalar/algebraic kernel formalization** (`lean/LeeConjecture.lean`, `lean/AuditAxioms.lean`): built with `-DwarningAsError=true` and zero external dependencies, formally verifying 11 scalar and integer-algebraic kernel identities (with axioms strictly inside `{propext, Quot.sound}`). Operator-theoretic and matrix-analytic steps are proved analytically in the manuscript.
5. **Typeset manuscript** (`paper/main.tex`, `paper/main.pdf`): compiles cleanly with `pdflatex` with zero warnings and zero overfull or underfull boxes.

## Reproducing All Verification Layers

```bash
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
pytest -W error -v
cd lean && lake build LeeConjecture && lake env lean -DwarningAsError=true AuditAxioms.lean
```

## License

Released under the MIT License (see `LICENSE`).
