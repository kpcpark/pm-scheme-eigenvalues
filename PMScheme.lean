import PMScheme.Base
import PMScheme.SingleCycle
import PMScheme.Localization
import PMScheme.GarlandAndJohnson
import PMScheme.Conjecture61
import PMScheme.Conjecture13

/-!
# Complete Elementary Resolution of Conjectures 1.3 & 6.1 for the Perfect Matching Association Scheme

Standalone Lean 4.36.0 + Mathlib4 barrel entrypoint importing the 6 modular proof files
(`PMScheme.Base`, `PMScheme.SingleCycle`, `PMScheme.Localization`, `PMScheme.GarlandAndJohnson`,
`PMScheme.Conjecture61`, `PMScheme.Conjecture13`) and bundling the complete,
zero-representation-theory, zero-matrix-enumeration resolution of the two headline open
conjectures and §6 absolute-value characterization of:

- H. Gupta, A. Herman, A. Lacaze-Masmonteil, R. Maleki, and K. Meagher,
  *"On the Second Largest Eigenvalue of Certain Graphs in the Perfect Matching Association Scheme"*,
  *The Electronic Journal of Combinatorics* **33**(3) (2026), **#P3.39**
  (`DOI: 10.37236/15092`, `arXiv:2510.17135v2`),
  §1 Conjecture 1.3, §6 Conjecture 6.1, and §6 absolute-value characterization.

## Bundled Results & Explicit Attribution
1. **Novel Theorem T1 (`theorem_T1_conjecture_6_1`, `theorem_T1_flip_gap_exact`) — Conjecture 6.1 (`∀ n ≥ 5`):**
   For every `n ≥ 5`, every partition `μ ⊢ n` with `μ ∉ {[1^n], [2, 1^{n-2}]}`, and every nonzero
   `f ∈ W_ge n 1 = 1^⊥`, the spectral gap of `A_μ` strictly exceeds `2n - 1`:
   `(2n - 1) ‖f‖² < v_μ ‖f‖² - ⟪f, A_μ f⟫`, whereas `A_{[2, 1^{n-2}]}` attains exact gap `2n - 1`
   on `W_1^{(n)} ≠ ⊥`.
2. **Novel Theorem T2 (`theorem_T2_conjecture_1_3`) — Conjecture 1.3 (`∀ n ≥ 2`):**
   For every `n ≥ 2`, every partition `μ ⊢ n` with `r_1(μ) ≥ 2` or `(μ = [n - 1, 1] ∧ n ≠ 4)`, and
   every `f ∈ W_ge n 2`, `⟪f, A_μ f⟫ ≤ v_μ ω^{[n-1, 1]}(μ) ‖f‖²`, attained on the `n(2n - 3)`-dimensional
   eigenspace `W_1^{(n)}` (including the degenerate equality `λ_1 = λ_2 = 1` for `μ = [1^n]`).
3. **Novel Theorem T2-Abs (`theorem_T2_sec6_abs_value`) — §6 Absolute-Value Bound (`∀ n ≥ 5, r_1 ≥ 2`):**
   For every `n ≥ 5`, every partition `μ ⊢ n` with `r_1(μ) ≥ 2`, and every `f ∈ W_ge n 2`,
   `|⟪f, A_μ f⟫| ≤ v_μ ω^{[n-1, 1]}(μ) ‖f‖²`.
4. **Formalized Classical Companions & Prior Partial Progress (Explicitly Attributed — NOT novel):**
   - **I. G. Macdonald (*Symmetric Functions and Hall Polynomials*, Ch. VII.2):**
     valencies `v_μ`, `L0_A_op_W1`, `L0_W1_ne_bot`, `L0_finrank_W1` (`dim W_1 = n(2n - 3)`),
     and `L6_alternating_layer` (`A_μ|_{W_{n-1}} = v_μ (-1/2)^{n - ℓ(μ)} I`).
   - **P. Diaconis & S. Holmes (*Random Walks on Trees and Matchings*, 2002):**
     `L1_flip_gap_W1` and `L1_flip_gap_Wge1` (flip-graph spectral gap `2n - 1` for all `n ≥ 2`).
   - **Gupta–Herman–Lacaze-Masmonteil–Maleki–Meagher (*EJC* 2026 §3–§4):**
     prior partial progress via §3 Theorem 3.1 (large-`n` trace for `[n - k, μ']`) and
     §4 Proposition 4.1 & Theorems 4.3–4.8 (7 specific families + SageMath verification for `n ≤ 15`).

## External Representation-Theory Bridge (`W_1^{(n)} ≅ V_{[2n-2, 2]}`) & Spectral Completeness
- Inside Lean 4, `PMScheme.Base` proves `permAction_indB`, `A_op_comm_permAction`, `ker T ≅ Z`
  (`dim Z = 2n - 1`), `L0_W1_ne_bot`, and `L0_finrank_W1` (`finrank ℝ (W_layer n 1) = n * (2 * n - 3)`),
  while `A_op_isSymmetric`, `A_op_mapsTo_W_{le,ge,layer}`, `W_le_zero_eq_span_ones`, and
  `A_op_onesPM` (private in `PMScheme.Conjecture13`) establish orthogonal block-diagonalization
  `ℝ^{PM n} = W_0^{(n)} ⊕ W_1^{(n)} ⊕ W_{\ge 2}^{(n)}`.
- Combining these kernel-verified facts with the standard external symmetric-group decomposition
  `M^{[2n-2, 2]} ≅ V_{[2n]} ⊕ V_{[2n-1, 1]} ⊕ V_{[2n-2, 2]}` uniquely forces `W_1^{(n)} ≅ V_{[2n-2, 2]}`
  (`IsSimpleModule` is not separately formalized inside Lean).

## Five Sharp Boundary Witnesses & Explicit Open Boundaries
1. `(4, [2, 2])`: `v = 12`, `φ^{[2,2]} = 7` (`gap = 5 < 7 = gap(A_{[2,1,1]})`) — sharpness of `n ≥ 5` in Conjecture 6.1.
2. `(4, [3, 1])`: `v = 32`, `φ^{[1^4]} = 8 > 4 = φ^{[3,1]}` — sharpness of `n ≠ 4` for `[n - 1, 1]` in Conjecture 1.3.
3. `(4, [2, 1, 1])`: `r_1 = 2`, `|φ^{[1^4]}| = |-6| = 6 > 5 = φ^{[3,1]}` — sharpness of `n ≥ 5` in Theorem T2-Abs.
4. `(5, [2, 2, 1])`: `r_1 = 1`, `ω^{[1^5]} = 1/4 > 1/10 = ω^{[4,1]}` — sharpness of `r_1 ≥ 2` outside `[n - 1, 1]` in Conjecture 1.3.
5. `(5, [4, 1])`: `r_1 = 1`, `|ω^{[1^5]}| = |-1/8| > 1/10 = ω^{[4,1]}` — sharpness of `r_1 ≥ 2` in Theorem T2-Abs.
- **Still Open:** characterizing the exact second largest eigenvalue and §6 absolute-value exceptions
  for general partitions with `r_1(μ) ≤ 1`, formalizing `IsSimpleModule` for `V_{[2n-2, 2]}` inside
  Mathlib4, and extending the method to `k`-uniform hypergraph matching schemes (`k ≥ 3`) or `q`-analogs.

Zero `sorry`, zero custom `axiom`, zero `native_decide`, standard Lean 4 axioms only.
-/

namespace PMScheme

/-- **Master Summary (`main_pm_scheme_summary`):**
    Complete formal resolution of Gupta–Herman–Lacaze-Masmonteil–Maleki–Meagher
    (*EJC* 33(3) #P3.39, 2026 / `arXiv:2510.17135v2`) Conjecture 6.1 (`∀ n ≥ 5`, strict gap
    uniqueness of the flip graph), Conjecture 1.3 (`∀ n ≥ 2`, second largest eigenvalue on
    `W_1 = V_{[2n-2, 2]}`), and the §6 absolute-value second-eigenvalue bound (`∀ n ≥ 5, r_1 ≥ 2`),
    together with self-contained formalized classical companions (Macdonald Ch. VII.2;
    Diaconis–Holmes 2002). -/
theorem main_pm_scheme_summary :
    -- (1) Novel Theorem T1 (Conjecture 6.1, EJC 2026 §6): strict spectral-gap minimality of A_{[2, 1^{n-2}]} for all n ≥ 5
    ((∀ (n : ℕ) (hn : 5 ≤ n) (μ : Nat.Partition n),
        μ ≠ idPart n → μ ≠ flipPart n (by omega) →
        ∀ (f : PMVec n), f ∈ W_ge n 1 → f ≠ 0 →
          (2 * (n : ℝ) - 1) * ‖f‖ ^ 2 < (valency n μ : ℝ) * ‖f‖ ^ 2 - inner ℝ f (A_op μ f)) ∧
     (∀ (n : ℕ) (hn : 5 ≤ n),
        (∃ f : PMVec n, f ∈ W_ge n 1 ∧ f ≠ 0 ∧
          (valency n (flipPart n (by omega)) : ℝ) * ‖f‖ ^ 2 -
            inner ℝ f (A_op (flipPart n (by omega)) f) = (2 * (n : ℝ) - 1) * ‖f‖ ^ 2) ∧
        (∀ f : PMVec n, f ∈ W_ge n 1 →
          (2 * (n : ℝ) - 1) * ‖f‖ ^ 2 ≤
            (valency n (flipPart n (by omega)) : ℝ) * ‖f‖ ^ 2 -
              inner ℝ f (A_op (flipPart n (by omega)) f)))) ∧
    -- (2) Novel Theorem T2 (Conjecture 1.3, EJC 2026 §1): second largest eigenvalue on W_1 for all n ≥ 2
    (∀ (n : ℕ) (hn : 2 ≤ n) (μ : Nat.Partition n),
      (2 ≤ partCount μ 1 ∨ (μ = pieceA_part1 n hn ∧ n ≠ 4)) →
      ∀ (f : PMVec n), f ∈ W_ge n 2 →
        inner ℝ f (A_op μ f) ≤ (valency n μ : ℝ) * omegaW1 n μ * ‖f‖ ^ 2) ∧
    -- (3) Novel Theorem T2-Abs (EJC 2026 §6): absolute-value second-eigenvalue bound for all n ≥ 5, r_1 ≥ 2
    (∀ (n : ℕ) (hn : 5 ≤ n) (μ : Nat.Partition n),
      2 ≤ partCount μ 1 →
      ∀ (f : PMVec n), f ∈ W_ge n 2 →
        |inner ℝ f (A_op μ f)| ≤ (valency n μ : ℝ) * omegaW1 n μ * ‖f‖ ^ 2) ∧
    -- (4) Formalized Classical Companions (Macdonald Ch. VII.2 & Diaconis–Holmes 2002 — explicitly attributed, NOT novel)
    ((∀ (n : ℕ) (hn : 2 ≤ n),
        W_layer n 1 ≠ ⊥ ∧
        Module.finrank ℝ (W_layer n 1) = n * (2 * n - 3) ∧
        (∀ (μ : Nat.Partition n) (f : PMVec n), f ∈ W_layer n 1 →
          A_op μ f = ((valency n μ : ℝ) * omegaW1 n μ) • f) ∧
        (∀ (μ : Nat.Partition n) (f : PMVec n), f ∈ W_ge n (n - 1) →
          A_op μ f = ((valency n μ : ℝ) * (-1 / 2 : ℝ) ^ (n - μ.parts.card)) • f)) ∧
     (∀ (n : ℕ) (hn : 2 ≤ n) (f : PMVec n),
        (f ∈ W_layer n 1 → L_flip n hn f = (2 * (n : ℝ) - 1) • f) ∧
        (f ∈ W_ge n 1 → (2 * (n : ℝ) - 1) * ‖f‖ ^ 2 ≤ inner ℝ f (L_flip n hn f)))) :=
  ⟨⟨fun _ hn _ hid hfl _ hf hf0 => theorem_T1_conjecture_6_1 hn hid hfl hf hf0,
    fun _ hn => theorem_T1_flip_gap_exact hn⟩,
   fun _ hn _ hμ _ hf => theorem_T2_conjecture_1_3 hn hμ hf,
   fun _ hn _ hr1 _ hf => theorem_T2_sec6_abs_value hn hr1 hf,
   ⟨fun _ hn =>
      ⟨L0_W1_ne_bot hn, L0_finrank_W1 hn,
       fun μ _ hf => L0_A_op_W1 hn μ hf,
       fun μ f hf => L6_alternating_layer _ μ f hf⟩,
    fun n hn f =>
      ⟨fun hf => L1_flip_gap_W1 hn hf, (L1_flip_gap_Wge1 n hn f).1⟩⟩⟩

end PMScheme
