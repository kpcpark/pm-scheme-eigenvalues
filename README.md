# Elementary Resolution of Conjectures 1.3 and 6.1 for the Perfect Matching Association Scheme

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified in **Lean 4.36.0 + Mathlib4** (`24,377` total lines across `6` modular proof files plus barrel entry in independent namespace `PMScheme`, `468` bare / `480` attribute-inclusive source `theorem`/`lemma` declarations, `519` kernel theorems / `2,983` declarations, `0` `sorry` placeholders, `0` proof linter warnings, `69` audited principal theorems depending strictly on `[propext, Classical.choice, Quot.sound]`), accompanied by an exact **Python 3.10+ stdlib + SymPy** verification suite (`verify/requirements.txt`, zero floating-point arithmetic, `12,646` exact Jack zonal pairs for $n = 2,\dots,12$, `7/7` `pytest` passing, `max_abs_error = 0`) and a self-contained full-proof manuscript (`paper/Main.tex`).

> **Elementary Resolution of Conjectures 1.3 and 6.1 for the Perfect Matching Association Scheme**
> Yoon-Jong Lee (2026)
> Resolving Conjecture 1.3, Conjecture 6.1, and the Section 6 absolute-value characterization of Himanshu Gupta, Allen Herman, Alice Lacaze-Masmonteil, Roghayeh Maleki, and Karen Meagher, *On the Second Largest Eigenvalue of Certain Graphs in the Perfect Matching Association Scheme*, *The Electronic Journal of Combinatorics* **33**(3) (2026), **#P3.39** (DOI [`10.37236/15092`](https://doi.org/10.37236/15092), [`arXiv:2510.17135v2`](https://arxiv.org/abs/2510.17135)).

- **Repository:** [`kpcpark/pm-scheme-eigenvalues`](https://github.com/kpcpark/pm-scheme-eigenvalues)
- **Concept DOI (all versions):** [`10.5281/zenodo.24773722`](https://doi.org/10.5281/zenodo.24773722)
- **Version DOI (`v1.0.1`):** [`10.5281/zenodo.24777887`](https://doi.org/10.5281/zenodo.24777887)

---

## 1. Main Theorems Formalized & Explicit Attribution

Using **zero representation theory** (no Jack polynomials or zonal spherical character tables) and **zero finite matrix enumeration**, we resolve all three open problems via the canonical star filtration $`W_{\le r}^{(n)} = \operatorname{span}\{\mathbf{1}_{B_E} \mid E \in M_r\}`$, $`W_{\ge r+1}^{(n)} = (W_{\le r}^{(n)})^\perp`$, $`W_r^{(n)} = W_{\le r}^{(n)} \cap W_{\ge r}^{(n)}`$ on the $(2n-1)!!$ perfect matchings $`\mathcal{M}_{2n}`$:

1. **Novel Theorem T1 — Complete Resolution of Conjecture 6.1 (`theorem_T1_conjecture_6_1`, `theorem_T1_flip_gap_exact`, $\forall n \ge 5$):**
   - For every integer $n \ge 5$, every partition $`\mu \vdash n`$ with $`\mu \notin \{[1^n], [2,1^{n-2}]\}`$, and every nonzero $`f \in W_{\ge 1}^{(n)} = \mathbf{1}^\perp`$,
     $`(2n - 1)\|f\|^2 < v_\mu \|f\|^2 - \langle f, A_\mu f \rangle`$,
     whereas the flip graph $`A_{[2,1^{n-2}]}`$ attains the exact spectral gap $2n - 1$ on $`W_1^{(n)} \ne \{0\}`$.
   - Proved via $\mu$-preserving flips (`L2`), 2-step Dirichlet-form comparison (`L3`, giving $`\lambda_{\mathrm{gap}}(A_\mu) \ge \frac{v_\mu}{4n(n-1)}(2n-1)`$), a uniform factorial valency bound $`v_\mu > 4n(n-1)`$ (with exactly 3 exceptions $(5,[3,1,1])$, $(5,[2,2,1])$, $(6,[2,2,2])$ for all $n \ge 5$), and zero-enumeration algebraic closure of those 3 graphs.

2. **Novel Theorem T2 — Complete Resolution of Conjecture 1.3 (`theorem_T2_conjecture_1_3`, $\forall n \ge 2$):**
   - For every integer $n \ge 2$, every partition $`\mu \vdash n`$ satisfying $`r_1(\mu) \ge 2`$ or ($`\mu = [n-1,1]`$ and $n \ne 4$), and every $`f \in W_{\ge 2}^{(n)}`$,
     $`\langle f, A_\mu f \rangle \le v_\mu \, \omega^{[n-1,1]}(\mu) \, \|f\|^2`$, where $`\omega^{[n-1,1]}(\mu) = \frac{(2n-1)r_1(\mu) - n}{2n(n-1)}`$.
   - Because $`A_\mu`$ is symmetric and preserves the orthogonal decomposition $`\mathbb{R}^{\mathcal{M}_{2n}} = W_0^{(n)} \oplus W_1^{(n)} \oplus W_{\ge 2}^{(n)}`$ (`A_op_isSymmetric`, `A_op_mapsTo_W_*`, `W_le_zero_eq_span_ones`, and `A_op_onesPM`, private in `PMScheme/Conjecture13.lean`), with $`A_\mu \mathbf{1} = v_\mu \mathbf{1}`$ and $`A_\mu|_{W_1^{(n)}} = v_\mu \omega^{[n-1,1]}(\mu) I`$, the second largest eigenvalue of $`A_\mu`$ is unconditionally attained on the $n(2n-3)$-dimensional eigenspace $`W_1^{(n)} \cong V_{[2n-2,2]}`$ (including the degenerate equality $`\lambda_1 = \lambda_2 = 1`$ for $`\mu = [1^n]`$, matching Conjecture 1.3 verbatim).

3. **Novel Theorem T2-Abs — Section 6 Absolute-Value Bound (`theorem_T2_sec6_abs_value`, $`\forall n \ge 5, r_1(\mu) \ge 2`$):**
   - For every integer $n \ge 5$, every partition $`\mu \vdash n`$ with $`r_1(\mu) \ge 2`$, and every $`f \in W_{\ge 2}^{(n)}`$,
     $`\lvert \langle f, A_\mu f \rangle \rvert \le v_\mu \, \omega^{[n-1,1]}(\mu) \, \|f\|^2`$.
   - Proved by strong induction on $n \ge 5$ combining 1-part peeling (`L4`), commuting vertex-0 single-cycle factorization (`L5`, `L6`), $`W_r`$-poset Möbius localization (`L7` with certificates `(I4)`–`(I5)`), subset averaging (`L8`), division-free cubic Garland decay (`L9`), the uniform $`W_{\ge 4}`$ flip gap (`L10`), Johnson harmonics (`L11`), and explicit positive polynomial certificates `(I1)`–`(I3)`.

4. **External Representation-Theory Bridge ($`W_1^{(n)} \cong V_{[2n-2,2]}`$):**
   - Inside Lean 4, `PMScheme.Base` directly proves $`S_{2n}`$-equivariance on star generators (`permAction_indB`), commutativity `A_op_comm_permAction`, $`\ker(T : \mathbb{R}^{M_1} \to W_{\le 1}^{(n)}) \cong Z`$ ($`\dim Z = 2n - 1`$), `L0_W1_ne_bot`, and `L0_finrank_W1` ($`\dim W_1^{(n)} = n(2n - 3)`$).
   - Pairing these kernel-verified facts with the standard external symmetric-group decomposition $`M^{[2n-2,2]} \cong V_{[2n]} \oplus V_{[2n-1,1]} \oplus V_{[2n-2,2]}`$ uniquely forces $`W_1^{(n)} \cong V_{[2n-2,2]}`$ (`IsSimpleModule` is not separately formalized inside Lean).

5. **Formalized Classical Companions & Prior Partial Progress (Explicitly Attributed — NOT Novel):**
   - **I. G. Macdonald (*Symmetric Functions and Hall Polynomials*, Ch. VII.2):** valencies $`v_\mu`$, $`W_1`$ scalar action (`L0_A_op_W1`, `L0_finrank_W1`), and alternating layer $`W_{n-1}`$ action (`L6_alternating_layer`, $`v_\mu (-1/2)^{n-\ell(\mu)}`$).
   - **P. Diaconis & S. Holmes (2002):** flip-graph $`A_{[2,1^{n-2}]}`$ spectral gap $2n - 1$ (`L1_flip_gap_W1`, `L1_flip_gap_Wge1`).
   - **Gupta, Herman, Lacaze-Masmonteil, Maleki, & Meagher (*EJC* 33(3) #P3.39, 2026 §3–§4):** prior partial results via §3 Theorem 3.1 (large-`n` trace bound for $`[n-k, \mu']`$) and §4 Proposition 4.1 & Theorems 4.3–4.8 (7 explicit partition families + SageMath verification for $n \le 15$).

### Five Sharp Boundary Witnesses (Certified at `max_abs_error = 0`)

| Witness $(n, \mu)$ | Exact Invariants (`int` / `Fraction`) | Violation | Sharpness Established |
| :--- | :--- | :--- | :--- |
| **`(4, [2, 2])`** | $`v = 12`$, $`\phi^{[2,2]} = 7`$ (`eig7_coeffs = [3, -2, 8]`) | $`\mathrm{gap} = 5 < 7`$ | Conjecture 6.1 requires $n \ge 5$ |
| **`(4, [3, 1])`** | $`v = 32`$, $`\phi^{[3,1]} = 4`$, $`\phi^{[1^4]} = 8`$ (24-support Pfaffian) | $`8 > 4`$ | Conjecture 1.3 requires $n \ne 4$ for $`[n-1, 1]`$ |
| **`(4, [2, 1, 1])`** | $`r_1 = 2`$, $`v = 12`$, $`\phi^{[3,1]} = 5`$, $`\phi^{[1^4]} = -6`$ | $`\lvert -6 \rvert = 6 > 5`$ | Theorem T2-Abs requires $n \ge 5$ |
| **`(5, [2, 2, 1])`** | $`r_1 = 1`$, $`v = 60`$, $`\omega^{[4,1]} = 1/10`$, $`\omega^{[1^5]} = 1/4`$ | $`1/4 > 1/10`$ ($`15 > 6`$) | Conjecture 1.3 requires $`r_1 \ge 2`$ off $`[n-1, 1]`$ |
| **`(5, [4, 1])`** | $`r_1 = 1`$, $`v = 240`$, $`\omega^{[4,1]} = 1/10`$, $`\omega^{[1^5]} = -1/8`$ | $`\lvert -1/8 \rvert > 1/10`$ | Theorem T2-Abs requires $`r_1 \ge 2`$ |

### Explicit Open Boundaries Preserved
- **Partitions with $`r_1(\mu) \le 1`$ and Section 6 absolute-value exceptions:** Classifying the exact second largest eigenvalue for partitions with $`r_1(\mu) \le 1`$ outside $`[n-1,1]`$ (e.g. `(5, [2,2,1])`) and characterizing all Section 6 absolute-value exceptions with $`r_1(\mu) \le 1`$ (even for $`[n-1,1]`$, witnessed by `(5, [4,1])`) remain open.
- **Internal Mathlib4 `IsSimpleModule` bridge:** Formalizing the irreducibility of the Specht module $`V_{[2n-2,2]}`$ directly inside Mathlib4 remains future formalization work.
- **Higher-uniformity & $q$-analog schemes:** Extending this representation-free star-filtration, Garland decay, and Johnson-harmonics framework to $k$-uniform hypergraph matching schemes ($k \ge 3$) or symplectic/bilinear $q$-analog schemes remains open.

---

## 2. Repository Layout

| Path | Lines | Src Thms | Scope |
| :--- | ---: | ---: | :--- |
| `PMScheme.lean` | 124 | 1 | Barrel entry & `main_pm_scheme_summary` |
| `PMScheme/Base.lean` | 5,223 | 130 | `PM n`, `A_op`, `W_le`/`W_ge`/`W_layer`, `L0` (`finrank W_1`), `L1`, `L4`, `L8` |
| `PMScheme/SingleCycle.lean` | 3,205 | 66 | Commuting `A_flip0`/`A_sub0`, `L6` alternating layer, `L5` single-cycle & Piece A |
| `PMScheme/Localization.lean` | 7,085 | 141 | `L7` master Möbius localization, exact `W_2`/`W_3`, pole-free $n = 5$, asymmetric $n = 6$ |
| `PMScheme/GarlandAndJohnson.lean` | 4,493 | 76 | `L9` division-free cubic Garland decay, `L10` $`W_{\ge 4}`$ flip gap, `L11` Johnson harmonics |
| `PMScheme/Conjecture61.lean` | 1,635 | 29 | `L2`, `L3`, uniform valency bound, 3 zero-enum cases, **Theorem T1 (Conjecture 6.1)** |
| `PMScheme/Conjecture13.lean` | 2,612 | 37 | `B_val`/`C_bound`, `(I1)`–`(I5)`, strong induction, **Theorems T2 & T2-Abs** |
| `scripts/check_axioms.lean` | 90 | — | `#print axioms` audit over 69 principal theorems |
| `verify/pm_scheme_verify.py` | 1,184 | — | Exact Python 3.10+ stdlib + SymPy verifier (`12,646` zonal pairs, 5 sharp witnesses) |
| `verify/run_verify.py` & `verify/test_pm_scheme_verify.py` | 231 | — | Standalone CLI runner, `requirements.txt`, and 7 `pytest` suites (`max_abs_error = 0`) |
| `paper/Main.tex` | 1,156 | — | Self-contained full-proof manuscript with classical attributions, AI disclosure, & open boundaries |

*(Total standalone Lean 4.36.0 library: `24,377` lines across 6 implementation modules plus barrel entry `PMScheme.lean`, `468` bare / `480` attribute-inclusive source `theorem`/`lemma` declarations, `519` kernel theorems / `2,983` declarations in independent namespace `PMScheme`.)*

---

## 3. Quick Reproduction

### Lean 4.36.0 Kernel and Axiom Verification
Requires [elan / Lean 4.36.0](https://github.com/leanprover/elan) matching `lean-toolchain` and pinned Mathlib4 (`lake-manifest.json`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):
```bash
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
```
All `69` audited principal theorems depend strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorry` placeholders, zero proof linter warnings, and zero custom or `native_decide` axioms.

### Exact Python / SymPy Verification Suite
Requires **Python 3.10+ standard library and `sympy`** (`verify/requirements.txt`; `pytest` is used solely to run the unit test suite). Uses zero floating-point arithmetic (`int`, `fractions.Fraction`, `sympy.Rational`/`Poly`; `max_abs_error == "0"`):
```bash
pip install -r verify/requirements.txt
python verify/run_verify.py
pytest verify/test_pm_scheme_verify.py -v
```

### Manuscript Compilation
```bash
pdflatex paper/Main.tex
pdflatex paper/Main.tex
```

---

## 4. AI-Assistance and Methodology Disclosure

In the interest of complete scholarly transparency regarding attribution: exploratory proof design (including the $`W_r`$-poset Möbius localization, division-free cubic Garland recursion, and Johnson-harmonics bounding architecture), the Lean 4.36.0 + Mathlib4 formalization, the Python/SymPy verification scripts, and the drafting of the manuscript text (`paper/Main.tex`) were predominantly AI-assisted under the direction of the author. The human author selected Conjectures 1.3 and 6.1 from Gupta, Herman, Lacaze-Masmonteil, Maleki, and Meagher (*EJC* 33(3) #P3.39, 2026 / `arXiv:2510.17135v2`), defined mathematical soundness and zero-enumeration verification constraints, audited every exported theorem statement, definition convention, classical attribution (Macdonald Ch. VII.2, Diaconis–Holmes 2002, GHLM² §3–§4), external representation-theory bridge ($`W_1^{(n)} \cong V_{[2n-2,2]}`$), and all five sharp boundary witnesses against primary sources, and enforced strict kernel and publication review throughout. **All mathematical claims and theorems presented in `paper/Main.tex` are independently and deterministically verified** by the Lean 4.36.0 kernel (typechecking against `mathlib4 v4.36.0` using only `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`s) and the standalone exact Python/SymPy verification suite (`max_abs_error = 0`).

---

## 5. Citation

- **Repository:** `https://github.com/kpcpark/pm-scheme-eigenvalues`
- **Concept DOI (all versions):** `https://doi.org/10.5281/zenodo.24773722`
- **Version DOI (`v1.0.1`):** `https://doi.org/10.5281/zenodo.24777887`
- **Primary Open-Problem Source:**
  - Himanshu Gupta, Allen Herman, Alice Lacaze-Masmonteil, Roghayeh Maleki, and Karen Meagher, *On the Second Largest Eigenvalue of Certain Graphs in the Perfect Matching Association Scheme*, *The Electronic Journal of Combinatorics* **33**(3) (2026), **#P3.39**, DOI `10.37236/15092`, `arXiv:2510.17135v2` (Conjecture 1.3, Conjecture 6.1, and Section 6).

```bibtex
@misc{Lee2026PMSchemeEigenvalues,
  author       = {Lee, Yoon-Jong},
  title        = {Elementary Resolution of Conjectures 1.3 and 6.1 for the Perfect Matching Association Scheme},
  year         = {2026},
  howpublished = {Zenodo preprint and Lean 4 formalization},
  doi          = {10.5281/zenodo.24777887},
  url          = {https://doi.org/10.5281/zenodo.24777887}
}
```
