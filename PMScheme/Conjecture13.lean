import PMScheme.Base
import PMScheme.SingleCycle
import PMScheme.Localization
import PMScheme.GarlandAndJohnson
import PMScheme.Conjecture61

/-!
# Module 6 (`PMScheme.Conjecture13`): Complete Resolution of Conjecture 1.3 (`∀ n ≥ 2`) & §6 Absolute-Value Bound (`∀ n ≥ 5, r_1 ≥ 2`)

Primary source:
- H. Gupta, A. Herman, A. Lacaze-Masmonteil, R. Maleki, K. Meagher,
  *"On the Second Largest Eigenvalue of Certain Graphs in the Perfect Matching Association Scheme"*,
  *Electronic Journal of Combinatorics* **33**(3) (2026), #P3.39 (`DOI: 10.37236/15092`,
  `arXiv:2510.17135v2`), §1 Conjecture 1.3 & §6 absolute-value second-eigenvalue problem.
- Classical & prior partial attribution: I. G. Macdonald (*Symmetric Functions and Hall Polynomials*, Ch. VII.2)
  for valencies `v_μ` and `W_1` eigenvalues `φ_μ^{[n-1,1]}`; P. Diaconis & S. Holmes (2002)
  for the flip-graph spectrum (`L1`); GHLM² (*EJC* 2026 §3 Thm 3.1 & §4 Prop. 4.1, Thms 4.3–4.8)
  for prior large-`n` and 7-family partial results.

Novel results formalized in this module:
1. All-`n` positive polynomial certificates `(I1)–(I5)` and explicit zero-enumeration `W_2, W_3 ≤ C(n)`
   simplex-vertex bounds for `n = 7..10` and `≤ B(n)` for all `n ≥ 6`.
2. Orthogonal 2-way (`c = 2, 3`) and 4-way (`c ≥ 4`) tensor-product spectral bounds for
   `L8_subset_avg_bilinear` via `L9_cubic_decay`, `L10_flip_gap_W_ge_4`, `L11_q00_bound`, and
   `L5_singleCycle_abs_Wge1`.
3. Strong induction on `n ≥ 5` proving `|⟪f, A_μ f⟫| ≤ C(n) v_μ ‖f‖² ≤ B(n) v_μ ‖f‖²` on `W_ge n 2`
   for all `r_1(μ) = 2`, lifted to all `r_1(μ) ≥ 2` by `L4_reduce_r1_ge_3_to_2`.
4. **`theorem_T2_sec6_abs_value`**: `∀ n ≥ 5, ∀ μ ⊢ n, 2 ≤ r_1(μ) → ∀ f ∈ W_ge n 2`,
   `|⟪f, A_μ f⟫| ≤ v_μ * ω^{[n-1,1]}(μ) * ‖f‖²`.
5. **`theorem_T2_conjecture_1_3`**: `∀ n ≥ 2, ∀ μ ⊢ n`, if `2 ≤ r_1(μ)` or
   `(μ = [n - 1, 1] ∧ n ≠ 4)`, then `∀ f ∈ W_ge n 2, ⟪f, A_μ f⟫ ≤ v_μ * ω^{[n-1,1]}(μ) * ‖f‖²`
   (including degenerate equality `λ_1 = λ_2 = 1` for `μ = [1^n]`, with orthogonal completeness
   `W_0 ⊕ W_1 ⊕ W_{≥2}` via `A_op_isSymmetric`, `A_op_mapsTo_W_*`, `W_le_zero_eq_span_ones`, and
   `A_op_onesPM`). Sharp boundary witnesses: `(4, [3, 1])` (`φ^{[1^4]} = 8 > 4`),
   `(4, [2, 1, 1])` (`|φ^{[1^4]}| = 6 > 5`), `(5, [2, 2, 1])` (`ω^{[1^5]} = 1/4 > 1/10`),
   and `(5, [4, 1])` (`|ω^{[1^5]}| = 1/8 > 1/10`).

Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/

namespace PMScheme

noncomputable section

open Finset BigOperators Equiv.Perm

/-! ### 1. Target Constants `B_val`, `C_bound`, and Polynomial Certificates `(I1)–(I5)` -/

/-- Normalized `W_1` eigenvalue at `r_1(μ) = 2`: `B(n) = (3n - 2) / (2 n (n - 1))`. -/
def B_val (n : ℕ) : ℝ :=
  (3 * (n : ℝ) - 2) / (2 * (n : ℝ) * ((n : ℝ) - 1))

/-- Explicit zero-enumeration inductive envelope `C(n) ≤ B(n)` for `n ≥ 5`. -/
def C_bound (n : ℕ) : ℝ :=
  if n = 5 then 1 / 4
  else if n = 6 then 1 / 4
  else if n = 7 then 7 / 36
  else if n = 8 then 5 / 28
  else if n = 9 then 301 / 1944
  else if n = 10 then 109 / 756
  else B_val n

lemma C_bound_eq_B_val {n : ℕ} (hn : 11 ≤ n) : C_bound n = B_val n := by
  unfold C_bound
  split_ifs <;> first | rfl | omega

lemma omegaW1_r1_eq_2 {n : ℕ} {μ : Nat.Partition n} (h1 : partCount μ 1 = 2) :
    omegaW1 n μ = B_val n := by
  unfold omegaW1 B_val
  rw [h1]
  push_cast
  ring

lemma B_val_pos {n : ℕ} (hn : 2 ≤ n) : 0 < B_val n := by
  unfold B_val
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (0 : ℝ) < 3 * (n : ℝ) - 2 := by linarith
  have h2 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  positivity

lemma C_bound_le_B_val {n : ℕ} (hn : 5 ≤ n) : C_bound n ≤ B_val n := by
  rcases (show n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | h11
  · unfold C_bound B_val; norm_num
  · unfold C_bound B_val; norm_num
  · unfold C_bound B_val; norm_num
  · unfold C_bound B_val; norm_num
  · unfold C_bound B_val; norm_num
  · unfold C_bound B_val; norm_num
  · rw [C_bound_eq_B_val h11]

lemma C_bound_nonneg {n : ℕ} (hn : 5 ≤ n) : 0 ≤ C_bound n := by
  rcases (show n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | h11
  · unfold C_bound; norm_num
  · unfold C_bound; norm_num
  · unfold C_bound; norm_num
  · unfold C_bound; norm_num
  · unfold C_bound; norm_num
  · unfold C_bound; norm_num
  · rw [C_bound_eq_B_val h11]
    exact le_of_lt (B_val_pos (by omega))

/-- Piece A bound `1 / (2(n - 3)) ≤ C(n)` for all `n ≥ 7`. -/
lemma pieceA_bound_le_C {n : ℕ} (hn : 7 ≤ n) :
    1 / (2 * ((n : ℝ) - 3)) ≤ C_bound n := by
  rcases (show n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n by omega) with
    rfl | rfl | rfl | rfl | h11
  · unfold C_bound; norm_num
  · unfold C_bound; norm_num
  · unfold C_bound; norm_num
  · unfold C_bound; norm_num
  · rw [C_bound_eq_B_val h11]; unfold B_val
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h11
    push_cast
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdiff : (3 * ((k : ℝ) + 11) - 2) / (2 * ((k : ℝ) + 11) * (((k : ℝ) + 11) - 1)) -
        1 / (2 * (((k : ℝ) + 11) - 3)) =
        (2 * (k : ℝ) ^ 2 + 34 * (k : ℝ) + 138) /
          (2 * ((k : ℝ) + 11) * ((k : ℝ) + 10) * ((k : ℝ) + 8)) := by
      rw [show ((k : ℝ) + 11) - 1 = (k : ℝ) + 10 by ring,
          show ((k : ℝ) + 11) - 3 = (k : ℝ) + 8 by ring]
      field_simp; ring
    have hnn : 0 ≤ (2 * (k : ℝ) ^ 2 + 34 * (k : ℝ) + 138) /
        (2 * ((k : ℝ) + 11) * ((k : ℝ) + 10) * ((k : ℝ) + 8)) := by positivity
    linarith

/-- Certificate `(I1)`: for all `n ≥ 13`,
    `((2 + (1 - 4(2n-7)/(n(n-1)))) / 3) * B(n - 2) ≤ B(n)`. -/
lemma cert_I1 {n : ℕ} (hn : 13 ≤ n) :
    ((2 + (1 - 4 * (2 * (n : ℝ) - 7) / ((n : ℝ) * ((n : ℝ) - 1)))) / 3) * B_val (n - 2) ≤
      B_val n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub : k + 13 - 2 = k + 11 := by omega
  rw [hsub]; unfold B_val
  push_cast
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hdiff :
      (3 * ((k : ℝ) + 13) - 2) / (2 * ((k : ℝ) + 13) * (((k : ℝ) + 13) - 1)) -
      ((2 + (1 - 4 * (2 * ((k : ℝ) + 13) - 7) / (((k : ℝ) + 13) * (((k : ℝ) + 13) - 1)))) / 3) *
        ((3 * ((k : ℝ) + 11) - 2) / (2 * ((k : ℝ) + 11) * (((k : ℝ) + 11) - 1))) =
      (6 * (k : ℝ) ^ 2 + 68 * (k : ℝ) + 58) /
        (6 * ((k : ℝ) + 13) * ((k : ℝ) + 12) * ((k : ℝ) + 11) * ((k : ℝ) + 10)) := by
    rw [show ((k : ℝ) + 13) - 1 = (k : ℝ) + 12 by ring,
        show ((k : ℝ) + 11) - 1 = (k : ℝ) + 10 by ring]
    field_simp; ring
  have hnn : 0 ≤ (6 * (k : ℝ) ^ 2 + 68 * (k : ℝ) + 58) /
      (6 * ((k : ℝ) + 13) * ((k : ℝ) + 12) * ((k : ℝ) + 11) * ((k : ℝ) + 10)) := by positivity
  linarith

/-- Small-`n` `c = 2` propagation (`n = 7, 9, 10, 11, 12`, using `C_bound (n - 2)`). -/
lemma cert_c2_small {n : ℕ} (hn : n = 7 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12) :
    ((2 + (1 - 4 * (2 * (n : ℝ) - 7) / ((n : ℝ) * ((n : ℝ) - 1)))) / 3) * C_bound (n - 2) ≤
      C_bound n := by
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    simp only [C_bound, B_val] <;> norm_num

/-- Certificate `(I2)`: for all `n ≥ 8`,
    `(p3 + (1 - p3) / 4) * B(n - 3) ≤ B(n)` where `p3 = (n-3)(n-5)/((n-1)(n-2))`. -/
lemma cert_I2 {n : ℕ} (hn : 8 ≤ n) :
    let p3 : ℝ := (((n : ℝ) - 3) * ((n : ℝ) - 5)) / (((n : ℝ) - 1) * ((n : ℝ) - 2))
    (p3 + (1 - p3) / 4) * B_val (n - 3) ≤ B_val n := by
  dsimp only
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub : k + 8 - 3 = k + 5 := by omega
  rw [hsub]; unfold B_val
  push_cast
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hdiff :
      (3 * ((k : ℝ) + 8) - 2) / (2 * ((k : ℝ) + 8) * (((k : ℝ) + 8) - 1)) -
      ((((((k : ℝ) + 8) - 3) * (((k : ℝ) + 8) - 5)) / ((((k : ℝ) + 8) - 1) * (((k : ℝ) + 8) - 2))) +
        (1 - ((((k : ℝ) + 8) - 3) * (((k : ℝ) + 8) - 5)) / ((((k : ℝ) + 8) - 1) * (((k : ℝ) + 8) - 2))) / 4) *
        ((3 * ((k : ℝ) + 5) - 2) / (2 * ((k : ℝ) + 5) * (((k : ℝ) + 5) - 1))) =
      (9 * (k : ℝ) ^ 3 + 162 * (k : ℝ) ^ 2 + 885 * (k : ℝ) + 1512) /
        (8 * ((k : ℝ) + 8) * ((k : ℝ) + 7) * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4)) := by
    rw [show ((k : ℝ) + 8) - 1 = (k : ℝ) + 7 by ring,
        show ((k : ℝ) + 8) - 2 = (k : ℝ) + 6 by ring,
        show ((k : ℝ) + 5) - 1 = (k : ℝ) + 4 by ring]
    field_simp; ring
  have hnn : 0 ≤ (9 * (k : ℝ) ^ 3 + 162 * (k : ℝ) ^ 2 + 885 * (k : ℝ) + 1512) /
      (8 * ((k : ℝ) + 8) * ((k : ℝ) + 7) * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4)) := by
    positivity
  linarith

/-- Small-`n` `c = 3` propagation (`n = 8, 9, 10`) directly into `C_bound n`. -/
lemma cert_c3_le_C {n : ℕ} (hn : 8 ≤ n) :
    let p3 : ℝ := (((n : ℝ) - 3) * ((n : ℝ) - 5)) / (((n : ℝ) - 1) * ((n : ℝ) - 2))
    (p3 + (1 - p3) / 4) * B_val (n - 3) ≤ C_bound n := by
  dsimp only
  rcases (show n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n by omega) with rfl | rfl | rfl | h11
  · simp only [C_bound, B_val]; norm_num
  · simp only [C_bound, B_val]; norm_num
  · simp only [C_bound, B_val]; norm_num
  · rw [C_bound_eq_B_val h11]
    exact cert_I2 hn

/-- Certificate `(I3)`: for all `n ≥ 10` and `4 ≤ c` with `2c ≤ n - 2`,
    `9/(2 C(n,4)) + p_{n-c}/(2(c-1)) + (p_c + (1-p_c)/(2(c-1))) B(n - c) ≤ B(n)`. -/
lemma cert_I3 {n c : ℕ} (hn : 10 ≤ n) (hc4 : 4 ≤ c) (h2c : 2 * c ≤ n - 2) :
    let pc : ℝ := (((n : ℝ) - (c : ℝ)) * ((n : ℝ) - (c : ℝ) - 1) * ((n : ℝ) - (c : ℝ) - 2)) /
      (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))
    let pnc : ℝ := ((c : ℝ) * ((c : ℝ) - 1) * ((c : ℝ) - 2)) /
      (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))
    108 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) +
      pnc / (2 * ((c : ℝ) - 1)) +
      (pc + (1 - pc) / (2 * ((c : ℝ) - 1))) * B_val (n - c) ≤ B_val n := by
  dsimp only
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hc4
  obtain ⟨b, hnb⟩ := Nat.exists_eq_add_of_le' (show 10 + 2 * a ≤ n by omega)
  have hnc : n - (a + 4) = b + a + 6 := by omega
  rw [hnc]; subst hnb; unfold B_val
  push_cast
  set x : ℝ := (a : ℝ)
  set y : ℝ := (b : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg a
  have hy : 0 ≤ y := Nat.cast_nonneg b
  rw [show y + (10 + 2 * x) - 1 = y + 2 * x + 9 by ring,
      show y + (10 + 2 * x) - 2 = y + 2 * x + 8 by ring,
      show y + (10 + 2 * x) - 3 = y + 2 * x + 7 by ring,
      show y + (10 + 2 * x) - 4 = y + 2 * x + 6 by ring,
      show x + 4 - 1 = x + 3 by ring,
      show x + 4 - 2 = x + 2 by ring,
      show y + (10 + 2 * x) - (x + 4) = y + x + 6 by ring,
      show y + x + 6 - 1 = y + x + 5 by ring,
      show y + x + 6 - 2 = y + x + 4 by ring]
  set N0 := y + (10 + 2 * x)
  set N1 := y + 2 * x + 9
  set N2 := y + 2 * x + 8
  set N3 := y + 2 * x + 7
  set N4 := y + 2 * x + 6
  set M0 := y + x + 6
  set M1 := y + x + 5
  set C1 := x + 3
  have hD_pos : 0 < 4 * N0 * C1 * M0 * N4 * N3 * N2 * N1 * M1 := by positivity
  have hN0 : N0 ≠ 0 := by positivity
  have hN1 : N1 ≠ 0 := by positivity
  have hN2 : N2 ≠ 0 := by positivity
  have hN3 : N3 ≠ 0 := by positivity
  have hN4 : N4 ≠ 0 := by positivity
  have hM0 : M0 ≠ 0 := by positivity
  have hM1 : M1 ≠ 0 := by positivity
  have hC1 : C1 ≠ 0 := by positivity
  set D : ℝ := 4 * N0 * C1 * M0 * N4 * N3 * N2 * N1 * M1
  have hmul :
      D * ((3 * N0 - 2) / (2 * N0 * N1) -
        (108 / (N0 * N1 * N2 * N3) +
          ((x + 4) * C1 * (x + 2)) / (N1 * N2 * N4) / (2 * C1) +
          ((M0 * M1 * (y + x + 4)) / (N1 * N2 * N4) +
            (1 - (M0 * M1 * (y + x + 4)) / (N1 * N2 * N4)) / (2 * C1)) *
            ((3 * M0 - 2) / (2 * M0 * M1)))) =
      64 * x ^ 7 + 240 * x ^ 6 * y + 1724 * x ^ 6 + 352 * x ^ 5 * y ^ 2 + 5348 * x ^ 5 * y +
      19474 * x ^ 5 + 252 * x ^ 4 * y ^ 3 + 6227 * x ^ 4 * y ^ 2 + 48335 * x ^ 4 * y +
      118372 * x ^ 4 + 88 * x ^ 3 * y ^ 4 + 3316 * x ^ 3 * y ^ 3 + 42501 * x ^ 3 * y ^ 2 +
      223599 * x ^ 3 * y + 411074 * x ^ 3 + 12 * x ^ 2 * y ^ 5 + 764 * x ^ 2 * y ^ 4 +
      15497 * x ^ 2 * y ^ 3 + 137033 * x ^ 2 * y ^ 2 + 545132 * x ^ 2 * y + 791220 * x ^ 2 +
      51 * x * y ^ 5 + 2009 * x * y ^ 4 + 29570 * x * y ^ 3 + 201590 * x * y ^ 2 +
      634924 * x * y + 732704 * x + 48 * y ^ 5 + 1564 * y ^ 4 + 18532 * y ^ 3 +
      100544 * y ^ 2 + 245648 * y + 203520 := by
    have h1 : D * ((3 * N0 - 2) / (2 * N0 * N1)) =
        2 * C1 * M0 * N4 * N3 * N2 * M1 * (3 * N0 - 2) := by
      dsimp only [D]; field_simp [hN0, hN1]; ring
    have h2 : D * (108 / (N0 * N1 * N2 * N3)) =
        432 * C1 * M0 * N4 * M1 := by
      dsimp only [D]; field_simp [hN0, hN1, hN2, hN3]; ring
    have h3 : D * (((x + 4) * C1 * (x + 2)) / (N1 * N2 * N4) / (2 * C1)) =
        2 * N0 * M0 * N3 * M1 * ((x + 4) * C1 * (x + 2)) := by
      dsimp only [D]; field_simp [hN1, hN2, hN4, hC1]; ring
    have h4 : D * (((M0 * M1 * (y + x + 4)) / (N1 * N2 * N4) +
          (1 - (M0 * M1 * (y + x + 4)) / (N1 * N2 * N4)) / (2 * C1)) *
          ((3 * M0 - 2) / (2 * M0 * M1))) =
        N0 * N3 * (3 * M0 - 2) *
          ((2 * C1 - 1) * (M0 * M1 * (y + x + 4)) + N1 * N2 * N4) := by
      dsimp only [D]; field_simp [hN1, hN2, hN4, hC1, hM0, hM1]; ring
    have hD_rhs : D * (108 / (N0 * N1 * N2 * N3) +
        ((x + 4) * C1 * (x + 2)) / (N1 * N2 * N4) / (2 * C1) +
        ((M0 * M1 * (y + x + 4)) / (N1 * N2 * N4) +
          (1 - (M0 * M1 * (y + x + 4)) / (N1 * N2 * N4)) / (2 * C1)) *
          ((3 * M0 - 2) / (2 * M0 * M1))) =
        432 * C1 * M0 * N4 * M1 +
        2 * N0 * M0 * N3 * M1 * ((x + 4) * C1 * (x + 2)) +
        N0 * N3 * (3 * M0 - 2) * ((2 * C1 - 1) * (M0 * M1 * (y + x + 4)) + N1 * N2 * N4) := by
      rw [mul_add, mul_add, h2, h3, h4]
    rw [mul_sub, h1, hD_rhs]
    dsimp only [N0, N1, N2, N3, N4, M0, M1, C1]
    ring
  have hpoly_nn : 0 ≤
      64 * x ^ 7 + 240 * x ^ 6 * y + 1724 * x ^ 6 + 352 * x ^ 5 * y ^ 2 + 5348 * x ^ 5 * y +
      19474 * x ^ 5 + 252 * x ^ 4 * y ^ 3 + 6227 * x ^ 4 * y ^ 2 + 48335 * x ^ 4 * y +
      118372 * x ^ 4 + 88 * x ^ 3 * y ^ 4 + 3316 * x ^ 3 * y ^ 3 + 42501 * x ^ 3 * y ^ 2 +
      223599 * x ^ 3 * y + 411074 * x ^ 3 + 12 * x ^ 2 * y ^ 5 + 764 * x ^ 2 * y ^ 4 +
      15497 * x ^ 2 * y ^ 3 + 137033 * x ^ 2 * y ^ 2 + 545132 * x ^ 2 * y + 791220 * x ^ 2 +
      51 * x * y ^ 5 + 2009 * x * y ^ 4 + 29570 * x * y ^ 3 + 201590 * x * y ^ 2 +
      634924 * x * y + 732704 * x + 48 * y ^ 5 + 1564 * y ^ 4 + 18532 * y ^ 3 +
      100544 * y ^ 2 + 245648 * y + 203520 := by positivity
  have hsub_nn : 0 ≤ (3 * N0 - 2) / (2 * N0 * N1) -
      (108 / (N0 * N1 * N2 * N3) +
        ((x + 4) * C1 * (x + 2)) / (N1 * N2 * N4) / (2 * C1) +
        ((M0 * M1 * (y + x + 4)) / (N1 * N2 * N4) +
          (1 - (M0 * M1 * (y + x + 4)) / (N1 * N2 * N4)) / (2 * C1)) *
          ((3 * M0 - 2) / (2 * M0 * M1))) := by
    by_contra hlt
    push Not at hlt
    have hneg := mul_neg_of_pos_of_neg hD_pos hlt
    linarith
  linarith

/-- `c ≥ 4` propagation directly into `C_bound n` for all `n ≥ 10, 4 ≤ c, 2c ≤ n - 2`. -/
lemma cert_c4_le_C {n c : ℕ} (hn : 10 ≤ n) (hc4 : 4 ≤ c) (h2c : 2 * c ≤ n - 2) :
    let pc : ℝ := (((n : ℝ) - (c : ℝ)) * ((n : ℝ) - (c : ℝ) - 1) * ((n : ℝ) - (c : ℝ) - 2)) /
      (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))
    let pnc : ℝ := ((c : ℝ) * ((c : ℝ) - 1) * ((c : ℝ) - 2)) /
      (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))
    108 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) +
      pnc / (2 * ((c : ℝ) - 1)) +
      (pc + (1 - pc) / (2 * ((c : ℝ) - 1))) * B_val (n - c) ≤ C_bound n := by
  dsimp only
  by_cases hn10 : n = 10
  · subst hn10
    have hc_eq : c = 4 := by omega
    subst hc_eq
    simp only [C_bound, B_val]; norm_num
  · rw [C_bound_eq_B_val (by omega)]
    exact cert_I3 hn hc4 h2c

/-- Exact `9 / (2 * C(n, 4)) = 108 / (n (n - 1) (n - 2) (n - 3))` for `n ≥ 4`. -/
lemma nine_div_two_choose_four {n : ℕ} (hn : 4 ≤ n) :
    (9 : ℝ) / (2 * (Nat.choose n 4 : ℝ)) =
      108 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
  have hchoose : 24 * Nat.choose n 4 = n * (n - 1) * (n - 2) * (n - 3) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 4 ≤ n by omega)
    have h4 : Nat.factorial 4 = 24 := by decide
    have hfac : Nat.factorial n = n * (n - 1) * (n - 2) * (n - 3) * Nat.factorial (n - 4) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hsub : k + 4 - 4 = k := by omega
      have h1 : k + 4 - 1 = k + 3 := by omega
      have h2 : k + 4 - 2 = k + 2 := by omega
      have h3 : k + 4 - 3 = k + 1 := by omega
      rw [hsub, h1, h2, h3]
      simp only [Nat.factorial_succ]
      ring
    rw [h4, hfac] at h
    have hpos : 0 < Nat.factorial (n - 4) := Nat.factorial_pos _
    have hmul : (24 * Nat.choose n 4) * Nat.factorial (n - 4) =
        (n * (n - 1) * (n - 2) * (n - 3)) * Nat.factorial (n - 4) := by linarith
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  have hcast : (24 : ℝ) * (Nat.choose n 4 : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    have hc : ((24 * Nat.choose n 4 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) * (n - 3) : ℕ) : ℝ) := by
      exact_mod_cast hchoose
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
               Nat.cast_sub (by omega : 3 ≤ n)] at hc
    exact hc
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : (0 : ℝ) < (n : ℝ) := by linarith
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have h3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have hprod_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    positivity
  have hch_pos : (0 : ℝ) < (Nat.choose n 4 : ℝ) := by linarith
  rw [div_eq_div_iff (by positivity) (ne_of_gt hprod_pos)]
  linarith

/-! ### 2. Affine Convexity Helpers, `(I4)` (`W_2`), `(I5)` (`W_3`), and `W_2, W_3 ≤ C(n)` -/

private lemma abs_affine_interval_le {a0 a2 M r2 B : ℝ} (hM : 0 < M)
    (hr2_nn : 0 ≤ r2) (hr2_le : 2 * r2 ≤ M)
    (hv0 : |a0| ≤ B) (hv2 : |a0 + a2 * (M / 2)| ≤ B) :
    |a0 + a2 * r2| ≤ B := by
  have hlam0 : 0 ≤ 1 - 2 * r2 / M := by
    rw [sub_nonneg, div_le_one hM]; exact hr2_le
  have hlam2 : 0 ≤ 2 * r2 / M := div_nonneg (by linarith) (le_of_lt hM)
  have hconv : a0 + a2 * r2 = (1 - 2 * r2 / M) * a0 + (2 * r2 / M) * (a0 + a2 * (M / 2)) := by
    field_simp [hM.ne']; ring
  rw [hconv]
  have h1 := abs_add_le ((1 - 2 * r2 / M) * a0) ((2 * r2 / M) * (a0 + a2 * (M / 2)))
  rw [abs_mul, abs_mul, abs_of_nonneg hlam0, abs_of_nonneg hlam2] at h1
  have h2 := mul_le_mul_of_nonneg_left hv0 hlam0
  have h3 := mul_le_mul_of_nonneg_left hv2 hlam2
  linarith

private lemma abs_affine_simplex_le {a0 a2 a3 M r2 r3 B : ℝ} (hM : 0 < M)
    (hr2_nn : 0 ≤ r2) (hr3_nn : 0 ≤ r3) (hsum : 2 * r2 + 3 * r3 ≤ M)
    (hv0 : |a0| ≤ B) (hv2 : |a0 + a2 * (M / 2)| ≤ B) (hv3 : |a0 + a3 * (M / 3)| ≤ B) :
    |a0 + a2 * r2 + a3 * r3| ≤ B := by
  have hlam0 : 0 ≤ 1 - (2 * r2 + 3 * r3) / M := by
    rw [sub_nonneg, div_le_one hM]; exact hsum
  have hlam2 : 0 ≤ 2 * r2 / M := div_nonneg (by linarith) (le_of_lt hM)
  have hlam3 : 0 ≤ 3 * r3 / M := div_nonneg (by linarith) (le_of_lt hM)
  have hconv : a0 + a2 * r2 + a3 * r3 =
      (1 - (2 * r2 + 3 * r3) / M) * a0 + (2 * r2 / M) * (a0 + a2 * (M / 2)) +
      (3 * r3 / M) * (a0 + a3 * (M / 3)) := by
    field_simp [hM.ne']; ring
  rw [hconv]
  have h1 := abs_add_le
    ((1 - (2 * r2 + 3 * r3) / M) * a0 + (2 * r2 / M) * (a0 + a2 * (M / 2)))
    ((3 * r3 / M) * (a0 + a3 * (M / 3)))
  have h2 := abs_add_le ((1 - (2 * r2 + 3 * r3) / M) * a0) ((2 * r2 / M) * (a0 + a2 * (M / 2)))
  rw [abs_mul, abs_of_nonneg hlam3] at h1
  rw [abs_mul, abs_mul, abs_of_nonneg hlam0, abs_of_nonneg hlam2] at h2
  have hb0 := mul_le_mul_of_nonneg_left hv0 hlam0
  have hb2 := mul_le_mul_of_nonneg_left hv2 hlam2
  have hb3 := mul_le_mul_of_nonneg_left hv3 hlam3
  have hsumB : (1 - (2 * r2 + 3 * r3) / M) * B + 2 * r2 / M * B + 3 * r3 / M * B = B := by ring
  linarith

/-- Exact affine form of `omegaW2_2` and `omegaW2_11` at `r_1 = 2`. -/
private lemma omegaW2_r1_eq_2_affine {n : ℕ} (hn : 4 ≤ n) {μ : Nat.Partition n}
    (h1 : partCount μ 1 = 2) :
    let N : ℝ := (n : ℝ)
    let r2 : ℝ := (partCount μ 2 : ℝ)
    omegaW2_2 n μ =
      (((2 * N - 3) * (2 * N - 5) * 2 - 4 * (N - 2) * (2 * N - 3) - N * (N - 3)) /
        (4 * N * (N - 1) * (N - 2) * (N - 3))) +
      (((2 * N - 3) * (2 * N - 5) * 2) / (4 * N * (N - 1) * (N - 2) * (N - 3))) * r2 ∧
    omegaW2_11 n μ =
      ((N - 2 * (2 * N - 1) + 2 * (2 * N - 2)) / (2 * N * (N - 1) * (N - 2))) +
      (-(2 * N - 2) / (2 * N * (N - 1) * (N - 2))) * r2 := by
  dsimp only
  rw [omegaW2_2_eq hn μ, omegaW2_11_eq hn μ, h1]
  push_cast
  constructor <;> ring

/-- Certificate `(I4)`: for ALL `n ≥ 6` and `μ ⊢ n` with `r_1(μ) = 2`,
    both `W_2^{(n)}` eigenvalues satisfy `|ω| ≤ B(n)`. -/
lemma cert_I4_W2_abs_le_B {n : ℕ} (hn : 6 ≤ n) {μ : Nat.Partition n} (h1 : partCount μ 1 = 2) :
    |omegaW2_2 n μ| ≤ B_val n ∧ |omegaW2_11 n μ| ≤ B_val n := by
  have hsum_nat := partCount_sum_123_le μ
  rw [h1] at hsum_nat
  have hr2_nn : (0 : ℝ) ≤ (partCount μ 2 : ℝ) := Nat.cast_nonneg _
  have hr2_le : 2 * (partCount μ 2 : ℝ) ≤ (n : ℝ) - 2 := by
    have h : 2 * partCount μ 2 + 2 ≤ n := by omega
    have hR : ((2 * partCount μ 2 + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    push_cast at hR; linarith
  have haff := omegaW2_r1_eq_2_affine (by omega) h1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hM : (0 : ℝ) < ((k + 6 : ℕ) : ℝ) - 2 := by push_cast; linarith
  have hsub1 : ((k : ℝ) + 6) - 1 = (k : ℝ) + 5 := by ring
  have hsub2 : ((k : ℝ) + 6) - 2 = (k : ℝ) + 4 := by ring
  have hsub3 : ((k : ℝ) + 6) - 3 = (k : ℝ) + 3 := by ring
  constructor
  · rw [haff.1]
    refine abs_affine_interval_le hM hr2_nn hr2_le ?_ ?_
    · rw [abs_le]; unfold B_val; push_cast; rw [hsub1, hsub2, hsub3]; constructor
      · have hd : (3 * ((k : ℝ) + 6) - 2) / (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5)) +
            ((2 * ((k : ℝ) + 6) - 3) * (2 * ((k : ℝ) + 6) - 5) * 2 -
             4 * ((k : ℝ) + 4) * (2 * ((k : ℝ) + 6) - 3) - ((k : ℝ) + 6) * ((k : ℝ) + 3)) /
            (4 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4) * ((k : ℝ) + 3)) =
            (6 * (k : ℝ) ^ 3 + 73 * (k : ℝ) ^ 2 + 283 * (k : ℝ) + 348) /
              (4 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4) * ((k : ℝ) + 3)) := by
          field_simp; ring
        have hnn : 0 ≤ (6 * (k : ℝ) ^ 3 + 73 * (k : ℝ) ^ 2 + 283 * (k : ℝ) + 348) /
            (4 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4) * ((k : ℝ) + 3)) := by positivity
        linarith
      · have hd : (3 * ((k : ℝ) + 6) - 2) / (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5)) -
            ((2 * ((k : ℝ) + 6) - 3) * (2 * ((k : ℝ) + 6) - 5) * 2 -
             4 * ((k : ℝ) + 4) * (2 * ((k : ℝ) + 6) - 3) - ((k : ℝ) + 6) * ((k : ℝ) + 3)) /
            (4 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4) * ((k : ℝ) + 3)) =
            (6 * (k : ℝ) ^ 3 + 75 * (k : ℝ) ^ 2 + 309 * (k : ℝ) + 420) /
              (4 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4) * ((k : ℝ) + 3)) := by
          field_simp; ring
        have hnn : 0 ≤ (6 * (k : ℝ) ^ 3 + 75 * (k : ℝ) ^ 2 + 309 * (k : ℝ) + 420) /
            (4 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4) * ((k : ℝ) + 3)) := by positivity
        linarith
    · rw [abs_le]; unfold B_val; push_cast; rw [hsub1, hsub2, hsub3]; constructor
      · have hd : (3 * ((k : ℝ) + 6) - 2) / (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5)) +
            (((2 * ((k : ℝ) + 6) - 3) * (2 * ((k : ℝ) + 6) - 5) * 2 -
              4 * ((k : ℝ) + 4) * (2 * ((k : ℝ) + 6) - 3) - ((k : ℝ) + 6) * ((k : ℝ) + 3)) /
              (4 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4) * ((k : ℝ) + 3)) +
            ((2 * ((k : ℝ) + 6) - 3) * (2 * ((k : ℝ) + 6) - 5) * 2) /
              (4 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4) * ((k : ℝ) + 3)) *
              (((k : ℝ) + 4) / 2)) =
            (10 * (k : ℝ) ^ 3 + 121 * (k : ℝ) ^ 2 + 474 * (k : ℝ) + 600) /
              (4 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4) * ((k : ℝ) + 3)) := by
          field_simp; ring
        have hnn : 0 ≤ (10 * (k : ℝ) ^ 3 + 121 * (k : ℝ) ^ 2 + 474 * (k : ℝ) + 600) /
            (4 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4) * ((k : ℝ) + 3)) := by positivity
        linarith
      · have hd : (3 * ((k : ℝ) + 6) - 2) / (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5)) -
            (((2 * ((k : ℝ) + 6) - 3) * (2 * ((k : ℝ) + 6) - 5) * 2 -
              4 * ((k : ℝ) + 4) * (2 * ((k : ℝ) + 6) - 3) - ((k : ℝ) + 6) * ((k : ℝ) + 3)) /
              (4 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4) * ((k : ℝ) + 3)) +
            ((2 * ((k : ℝ) + 6) - 3) * (2 * ((k : ℝ) + 6) - 5) * 2) /
              (4 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4) * ((k : ℝ) + 3)) *
              (((k : ℝ) + 4) / 2)) =
            (2 * (k : ℝ) ^ 3 + 27 * (k : ℝ) ^ 2 + 118 * (k : ℝ) + 168) /
              (4 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4) * ((k : ℝ) + 3)) := by
          field_simp; ring
        have hnn : 0 ≤ (2 * (k : ℝ) ^ 3 + 27 * (k : ℝ) ^ 2 + 118 * (k : ℝ) + 168) /
            (4 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4) * ((k : ℝ) + 3)) := by positivity
        linarith
  · rw [haff.2]
    refine abs_affine_interval_le hM hr2_nn hr2_le ?_ ?_
    · rw [abs_le]; unfold B_val; push_cast; rw [hsub1, hsub2]; constructor
      · have hd : (3 * ((k : ℝ) + 6) - 2) / (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5)) +
            (((k : ℝ) + 6) - 2 * (2 * ((k : ℝ) + 6) - 1) + 2 * (2 * ((k : ℝ) + 6) - 2)) /
              (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4)) =
            (3 * (k : ℝ) + 17) / (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5)) := by
          field_simp; ring
        have hnn : 0 ≤ (3 * (k : ℝ) + 17) / (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5)) := by positivity
        linarith
      · have hd : (3 * ((k : ℝ) + 6) - 2) / (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5)) -
            (((k : ℝ) + 6) - 2 * (2 * ((k : ℝ) + 6) - 1) + 2 * (2 * ((k : ℝ) + 6) - 2)) /
              (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4)) =
            3 / (2 * ((k : ℝ) + 6)) := by
          field_simp; ring
        have hnn : 0 ≤ 3 / (2 * ((k : ℝ) + 6)) := by positivity
        linarith
    · rw [abs_le]; unfold B_val; push_cast; rw [hsub1, hsub2]; constructor
      · have hd : (3 * ((k : ℝ) + 6) - 2) / (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5)) +
            ((((k : ℝ) + 6) - 2 * (2 * ((k : ℝ) + 6) - 1) + 2 * (2 * ((k : ℝ) + 6) - 2)) /
              (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4)) +
            -(2 * ((k : ℝ) + 6) - 2) /
              (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4)) *
              (((k : ℝ) + 4) / 2)) =
            (2 * (k : ℝ) ^ 2 + 20 * (k : ℝ) + 48) /
              (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4)) := by
          field_simp; ring
        have hnn : 0 ≤ (2 * (k : ℝ) ^ 2 + 20 * (k : ℝ) + 48) /
            (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4)) := by positivity
        linarith
      · have hd : (3 * ((k : ℝ) + 6) - 2) / (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5)) -
            ((((k : ℝ) + 6) - 2 * (2 * ((k : ℝ) + 6) - 1) + 2 * (2 * ((k : ℝ) + 6) - 2)) /
              (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4)) +
            -(2 * ((k : ℝ) + 6) - 2) /
              (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4)) *
              (((k : ℝ) + 4) / 2)) =
            (4 * (k : ℝ) ^ 2 + 36 * (k : ℝ) + 80) /
              (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4)) := by
          field_simp; ring
        have hnn : 0 ≤ (4 * (k : ℝ) ^ 2 + 36 * (k : ℝ) + 80) /
            (2 * ((k : ℝ) + 6) * ((k : ℝ) + 5) * ((k : ℝ) + 4)) := by positivity
        linarith

/-- Explicit `W_2^{(n)}` bound `|ω| ≤ C(n)` for ALL `n ≥ 7` and `r_1(μ) = 2`
    (simplex endpoints verified at `n = 7..10`, `(I4)` for `n ≥ 11`). -/
lemma W2_r1_eq_2_abs_le_C {n : ℕ} (hn : 7 ≤ n) {μ : Nat.Partition n} (h1 : partCount μ 1 = 2) :
    |omegaW2_2 n μ| ≤ C_bound n ∧ |omegaW2_11 n μ| ≤ C_bound n := by
  rcases (show n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n by omega) with
    rfl | rfl | rfl | rfl | h11
  · have hsum_nat := partCount_sum_123_le μ; rw [h1] at hsum_nat
    have hr2_nn : (0 : ℝ) ≤ (partCount μ 2 : ℝ) := Nat.cast_nonneg _
    have hr2_le : 2 * (partCount μ 2 : ℝ) ≤ 5 := by exact_mod_cast (show 2 * partCount μ 2 ≤ 5 by omega)
    have haff := omegaW2_r1_eq_2_affine (by omega) h1
    constructor
    · rw [haff.1]; refine abs_affine_interval_le (M := 5) (by norm_num) hr2_nn hr2_le ?_ ?_ <;>
        (unfold C_bound; norm_num)
    · rw [haff.2]; refine abs_affine_interval_le (M := 5) (by norm_num) hr2_nn hr2_le ?_ ?_ <;>
        (unfold C_bound; norm_num)
  · have hsum_nat := partCount_sum_123_le μ; rw [h1] at hsum_nat
    have hr2_nn : (0 : ℝ) ≤ (partCount μ 2 : ℝ) := Nat.cast_nonneg _
    have hr2_le : 2 * (partCount μ 2 : ℝ) ≤ 6 := by exact_mod_cast (show 2 * partCount μ 2 ≤ 6 by omega)
    have haff := omegaW2_r1_eq_2_affine (by omega) h1
    constructor
    · rw [haff.1]; refine abs_affine_interval_le (M := 6) (by norm_num) hr2_nn hr2_le ?_ ?_ <;>
        (unfold C_bound; norm_num)
    · rw [haff.2]; refine abs_affine_interval_le (M := 6) (by norm_num) hr2_nn hr2_le ?_ ?_ <;>
        (unfold C_bound; norm_num)
  · have hsum_nat := partCount_sum_123_le μ; rw [h1] at hsum_nat
    have hr2_nn : (0 : ℝ) ≤ (partCount μ 2 : ℝ) := Nat.cast_nonneg _
    have hr2_le : 2 * (partCount μ 2 : ℝ) ≤ 7 := by exact_mod_cast (show 2 * partCount μ 2 ≤ 7 by omega)
    have haff := omegaW2_r1_eq_2_affine (by omega) h1
    constructor
    · rw [haff.1]; refine abs_affine_interval_le (M := 7) (by norm_num) hr2_nn hr2_le ?_ ?_ <;>
        (unfold C_bound; norm_num)
    · rw [haff.2]; refine abs_affine_interval_le (M := 7) (by norm_num) hr2_nn hr2_le ?_ ?_ <;>
        (unfold C_bound; norm_num)
  · have hsum_nat := partCount_sum_123_le μ; rw [h1] at hsum_nat
    have hr2_nn : (0 : ℝ) ≤ (partCount μ 2 : ℝ) := Nat.cast_nonneg _
    have hr2_le : 2 * (partCount μ 2 : ℝ) ≤ 8 := by exact_mod_cast (show 2 * partCount μ 2 ≤ 8 by omega)
    have haff := omegaW2_r1_eq_2_affine (by omega) h1
    constructor
    · rw [haff.1]; refine abs_affine_interval_le (M := 8) (by norm_num) hr2_nn hr2_le ?_ ?_ <;>
        (unfold C_bound; norm_num)
    · rw [haff.2]; refine abs_affine_interval_le (M := 8) (by norm_num) hr2_nn hr2_le ?_ ?_ <;>
        (unfold C_bound; norm_num)
  · rw [C_bound_eq_B_val h11]
    exact cert_I4_W2_abs_le_B (by omega) h1

/-- Exact affine form of `omegaW3_3`, `omegaW3_21`, `omegaW3_111` at `r_1 = 2` for `n ≥ 6`. -/
private lemma omegaW3_r1_eq_2_affine {n : ℕ} (hn : 6 ≤ n) {μ : Nat.Partition n}
    (h1 : partCount μ 1 = 2) :
    let N : ℝ := (n : ℝ)
    let r2 : ℝ := (partCount μ 2 : ℝ)
    let r3 : ℝ := (partCount μ 3 : ℝ)
    let D3 : ℝ := 8 * N * (N - 5) * (N - 4) * (N - 3) * (N - 2) ^ 2 * (N - 1) ^ 2
    let D2 : ℝ := 4 * N * (N - 4) * (N - 3) * (N - 2) ^ 2 * (N - 1) ^ 2
    omegaW3_3 n μ =
      ((-39 * N ^ 5 + 498 * N ^ 4 - 2397 * N ^ 3 + 5430 * N ^ 2 - 5772 * N + 2280) / D3) +
      ((72 * N ^ 5 - 984 * N ^ 4 + 5094 * N ^ 3 - 12414 * N ^ 2 + 14112 * N - 5880) / D3) * r2 +
      ((48 * N ^ 5 - 648 * N ^ 4 + 3324 * N ^ 3 - 8046 * N ^ 2 + 9102 * N - 3780) / D3) * r3 ∧
    omegaW3_21 n μ =
      ((-7 * N ^ 4 + 59 * N ^ 3 - 176 * N ^ 2 + 220 * N - 96) / D2) +
      ((6 * N ^ 4 - 52 * N ^ 3 + 162 * N ^ 2 - 212 * N + 96) / D2) * r2 +
      ((-6 * N ^ 4 + 51 * N ^ 3 - 153 * N ^ 2 + 192 * N - 84) / D2) * r3 ∧
    omegaW3_111 n μ =
      ((-3 * N ^ 4 + 27 * N ^ 3 - 84 * N ^ 2 + 108 * N - 48) / D2) +
      ((-18 * N ^ 4 + 156 * N ^ 3 - 462 * N ^ 2 + 564 * N - 240) / D2) * r2 +
      ((6 * N ^ 4 - 51 * N ^ 3 + 147 * N ^ 2 - 174 * N + 72) / D2) * r3 := by
  dsimp only
  have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN0 : (n : ℝ) ≠ 0 := by linarith
  have hN1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hN2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hN3 : (n : ℝ) - 3 ≠ 0 := by linarith
  have hN4 : (n : ℝ) - 4 ≠ 0 := by linarith
  have hN5 : (n : ℝ) - 5 ≠ 0 := by linarith
  have h26 : 2 * (n : ℝ) - 6 ≠ 0 := by linarith
  have h28 : 2 * (n : ℝ) - 8 ≠ 0 := by linarith
  have h210 : 2 * (n : ℝ) - 10 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold omegaW3_3 c3_111_0 c3_21_0 c3_3_0 c3_em P0 P1a P1b P2a P2b P2c P2d P3a P3b P3c
    rw [h1]; push_cast
    field_simp [hN0, hN1, hN2, hN3, hN4, hN5, h26, h28, h210]; ring
  · unfold omegaW3_21 c3_111_0 c3_21_0 c3_3_0 P1a P1b P2a P2b P2c P2d P3a P3b P3c
    rw [h1]; push_cast
    field_simp [hN0, hN1, hN2, hN3, hN4, h26, h28]; ring
  · unfold omegaW3_111 c3_111_0 c3_21_0 c3_3_0 P1a P1b P2a P2b P2c P2d P3a P3b P3c
    rw [h1]; push_cast
    field_simp [hN0, hN1, hN2, hN3, hN4, h26, h28]; ring

/-- Certificate `(I5)`: for ALL `n ≥ 6` and `μ ⊢ n` with `r_1(μ) = 2`,
    all 3 `W_3^{(n)}` eigenvalues satisfy `|ω| ≤ B(n)`. -/
lemma cert_I5_W3_abs_le_B {n : ℕ} (hn : 6 ≤ n) {μ : Nat.Partition n} (h1 : partCount μ 1 = 2) :
    |omegaW3_3 n μ| ≤ B_val n ∧ |omegaW3_21 n μ| ≤ B_val n ∧ |omegaW3_111 n μ| ≤ B_val n := by
  have hsum_nat := partCount_sum_123_le μ; rw [h1] at hsum_nat
  have hr2_nn : (0 : ℝ) ≤ (partCount μ 2 : ℝ) := Nat.cast_nonneg _
  have hr3_nn : (0 : ℝ) ≤ (partCount μ 3 : ℝ) := Nat.cast_nonneg _
  have hsumR : 2 * (partCount μ 2 : ℝ) + 3 * (partCount μ 3 : ℝ) ≤ (n : ℝ) - 2 := by
    have h : 2 * partCount μ 2 + 3 * partCount μ 3 + 2 ≤ n := by omega
    have hR : ((2 * partCount μ 2 + 3 * partCount μ 3 + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    push_cast at hR; linarith
  have haff := omegaW3_r1_eq_2_affine hn h1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set x : ℝ := (k : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg k
  have hM : (0 : ℝ) < ((k + 6 : ℕ) : ℝ) - 2 := by push_cast; linarith
  have hsub1 : (x + 6) - 1 = x + 5 := by ring
  have hsub2 : (x + 6) - 2 = x + 4 := by ring
  have hsub3 : (x + 6) - 3 = x + 3 := by ring
  have hsub4 : (x + 6) - 4 = x + 2 := by ring
  have hsub5 : (x + 6) - 5 = x + 1 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [haff.1]
    refine abs_affine_simplex_le hM hr2_nn hr3_nn hsumR ?_ ?_ ?_
    · rw [abs_le]; unfold B_val; push_cast; rw [hsub1, hsub2, hsub3, hsub4, hsub5]; constructor
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) +
            (-39 * (x + 6) ^ 5 + 498 * (x + 6) ^ 4 - 2397 * (x + 6) ^ 3 +
             5430 * (x + 6) ^ 2 - 5772 * (x + 6) + 2280) /
            (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) =
            (12 * x ^ 6 + 244 * x ^ 5 + 1941 * x ^ 4 + 7624 * x ^ 3 +
             15267 * x ^ 2 + 14272 * x + 4560) /
            (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (12 * x ^ 6 + 244 * x ^ 5 + 1941 * x ^ 4 + 7624 * x ^ 3 +
            15267 * x ^ 2 + 14272 * x + 4560) /
            (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by positivity
        linarith
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) -
            (-39 * (x + 6) ^ 5 + 498 * (x + 6) ^ 4 - 2397 * (x + 6) ^ 3 +
             5430 * (x + 6) ^ 2 - 5772 * (x + 6) + 2280) /
            (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) =
            (12 * x ^ 6 + 244 * x ^ 5 + 2019 * x ^ 4 + 8656 * x ^ 3 +
             20109 * x ^ 2 + 23680 * x + 10800) /
            (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (12 * x ^ 6 + 244 * x ^ 5 + 2019 * x ^ 4 + 8656 * x ^ 3 +
            20109 * x ^ 2 + 23680 * x + 10800) /
            (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by positivity
        linarith
    · rw [abs_le]; unfold B_val; push_cast; rw [hsub1, hsub2, hsub3, hsub4, hsub5]; constructor
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) +
            ((-39 * (x + 6) ^ 5 + 498 * (x + 6) ^ 4 - 2397 * (x + 6) ^ 3 +
              5430 * (x + 6) ^ 2 - 5772 * (x + 6) + 2280) /
              (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) +
            (72 * (x + 6) ^ 5 - 984 * (x + 6) ^ 4 + 5094 * (x + 6) ^ 3 -
             12414 * (x + 6) ^ 2 + 14112 * (x + 6) - 5880) /
              (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) *
              ((x + 4) / 2)) =
            (12 * x ^ 6 + 280 * x ^ 5 + 2529 * x ^ 4 + 11323 * x ^ 3 +
             26394 * x ^ 2 + 30112 * x + 12960) /
            (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (12 * x ^ 6 + 280 * x ^ 5 + 2529 * x ^ 4 + 11323 * x ^ 3 +
            26394 * x ^ 2 + 30112 * x + 12960) /
            (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by positivity
        linarith
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) -
            ((-39 * (x + 6) ^ 5 + 498 * (x + 6) ^ 4 - 2397 * (x + 6) ^ 3 +
              5430 * (x + 6) ^ 2 - 5772 * (x + 6) + 2280) /
              (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) +
            (72 * (x + 6) ^ 5 - 984 * (x + 6) ^ 4 + 5094 * (x + 6) ^ 3 -
             12414 * (x + 6) ^ 2 + 14112 * (x + 6) - 5880) /
              (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) *
              ((x + 4) / 2)) =
            (12 * x ^ 6 + 208 * x ^ 5 + 1431 * x ^ 4 + 4957 * x ^ 3 +
             8982 * x ^ 2 + 7840 * x + 2400) /
            (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (12 * x ^ 6 + 208 * x ^ 5 + 1431 * x ^ 4 + 4957 * x ^ 3 +
            8982 * x ^ 2 + 7840 * x + 2400) /
            (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by positivity
        linarith
    · rw [abs_le]; unfold B_val; push_cast; rw [hsub1, hsub2, hsub3, hsub4, hsub5]; constructor
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) +
            ((-39 * (x + 6) ^ 5 + 498 * (x + 6) ^ 4 - 2397 * (x + 6) ^ 3 +
              5430 * (x + 6) ^ 2 - 5772 * (x + 6) + 2280) /
              (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) +
            (48 * (x + 6) ^ 5 - 648 * (x + 6) ^ 4 + 3324 * (x + 6) ^ 3 -
             8046 * (x + 6) ^ 2 + 9102 * (x + 6) - 3780) /
              (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) *
              ((x + 4) / 3)) =
            (12 * x ^ 6 + 260 * x ^ 5 + 2205 * x ^ 4 + 9308 * x ^ 3 +
             20433 * x ^ 2 + 21842 * x + 8760) /
            (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (12 * x ^ 6 + 260 * x ^ 5 + 2205 * x ^ 4 + 9308 * x ^ 3 +
            20433 * x ^ 2 + 21842 * x + 8760) /
            (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by positivity
        linarith
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) -
            ((-39 * (x + 6) ^ 5 + 498 * (x + 6) ^ 4 - 2397 * (x + 6) ^ 3 +
              5430 * (x + 6) ^ 2 - 5772 * (x + 6) + 2280) /
              (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) +
            (48 * (x + 6) ^ 5 - 648 * (x + 6) ^ 4 + 3324 * (x + 6) ^ 3 -
             8046 * (x + 6) ^ 2 + 9102 * (x + 6) - 3780) /
              (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) *
              ((x + 4) / 3)) =
            (12 * x ^ 6 + 228 * x ^ 5 + 1755 * x ^ 4 + 6972 * x ^ 3 +
             14943 * x ^ 2 + 16110 * x + 6600) /
            (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (12 * x ^ 6 + 228 * x ^ 5 + 1755 * x ^ 4 + 6972 * x ^ 3 +
            14943 * x ^ 2 + 16110 * x + 6600) /
            (8 * (x + 6) * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by positivity
        linarith
  · rw [haff.2.1]
    refine abs_affine_simplex_le hM hr2_nn hr3_nn hsumR ?_ ?_ ?_
    · rw [abs_le]; unfold B_val; push_cast; rw [hsub1, hsub2, hsub3, hsub4]; constructor
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) +
            (-7 * (x + 6) ^ 4 + 59 * (x + 6) ^ 3 - 176 * (x + 6) ^ 2 + 220 * (x + 6) - 96) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) =
            (6 * x ^ 5 + 116 * x ^ 4 + 867 * x ^ 3 + 3115 * x ^ 2 + 5346 * x + 3480) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (6 * x ^ 5 + 116 * x ^ 4 + 867 * x ^ 3 + 3115 * x ^ 2 + 5346 * x + 3480) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by positivity
        linarith
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) -
            (-7 * (x + 6) ^ 4 + 59 * (x + 6) ^ 3 - 176 * (x + 6) ^ 2 + 220 * (x + 6) - 96) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) =
            (6 * x ^ 5 + 116 * x ^ 4 + 881 * x ^ 3 + 3277 * x ^ 2 + 5950 * x + 4200) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (6 * x ^ 5 + 116 * x ^ 4 + 881 * x ^ 3 + 3277 * x ^ 2 + 5950 * x + 4200) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by positivity
        linarith
    · rw [abs_le]; unfold B_val; push_cast; rw [hsub1, hsub2, hsub3, hsub4]; constructor
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) +
            ((-7 * (x + 6) ^ 4 + 59 * (x + 6) ^ 3 - 176 * (x + 6) ^ 2 + 220 * (x + 6) - 96) /
              (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) +
            (6 * (x + 6) ^ 4 - 52 * (x + 6) ^ 3 + 162 * (x + 6) ^ 2 - 212 * (x + 6) + 96) /
              (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) *
              ((x + 4) / 2)) =
            (6 * x ^ 5 + 119 * x ^ 4 + 913 * x ^ 3 + 3376 * x ^ 2 + 5996 * x + 4080) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (6 * x ^ 5 + 119 * x ^ 4 + 913 * x ^ 3 + 3376 * x ^ 2 + 5996 * x + 4080) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by positivity
        linarith
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) -
            ((-7 * (x + 6) ^ 4 + 59 * (x + 6) ^ 3 - 176 * (x + 6) ^ 2 + 220 * (x + 6) - 96) /
              (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) +
            (6 * (x + 6) ^ 4 - 52 * (x + 6) ^ 3 + 162 * (x + 6) ^ 2 - 212 * (x + 6) + 96) /
              (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) *
              ((x + 4) / 2)) =
            (6 * x ^ 5 + 113 * x ^ 4 + 835 * x ^ 3 + 3016 * x ^ 2 + 5300 * x + 3600) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (6 * x ^ 5 + 113 * x ^ 4 + 835 * x ^ 3 + 3016 * x ^ 2 + 5300 * x + 3600) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by positivity
        linarith
    · rw [abs_le]; unfold B_val; push_cast; rw [hsub1, hsub2, hsub3, hsub4]; constructor
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) +
            ((-7 * (x + 6) ^ 4 + 59 * (x + 6) ^ 3 - 176 * (x + 6) ^ 2 + 220 * (x + 6) - 96) /
              (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) +
            (-6 * (x + 6) ^ 4 + 51 * (x + 6) ^ 3 - 153 * (x + 6) ^ 2 + 192 * (x + 6) - 84) /
              (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) *
              ((x + 4) / 3)) =
            (3 * x ^ 5 + 57 * x ^ 4 + 418 * x ^ 3 + 1469 * x ^ 2 + 2453 * x + 1540) /
            (2 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (3 * x ^ 5 + 57 * x ^ 4 + 418 * x ^ 3 + 1469 * x ^ 2 + 2453 * x + 1540) /
            (2 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by positivity
        linarith
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) -
            ((-7 * (x + 6) ^ 4 + 59 * (x + 6) ^ 3 - 176 * (x + 6) ^ 2 + 220 * (x + 6) - 96) /
              (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) +
            (-6 * (x + 6) ^ 4 + 51 * (x + 6) ^ 3 - 153 * (x + 6) ^ 2 + 192 * (x + 6) - 84) /
              (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) *
              ((x + 4) / 3)) =
            (3 * x ^ 5 + 59 * x ^ 4 + 456 * x ^ 3 + 1727 * x ^ 2 + 3195 * x + 2300) /
            (2 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (3 * x ^ 5 + 59 * x ^ 4 + 456 * x ^ 3 + 1727 * x ^ 2 + 3195 * x + 2300) /
            (2 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by positivity
        linarith
  · rw [haff.2.2]
    refine abs_affine_simplex_le hM hr2_nn hr3_nn hsumR ?_ ?_ ?_
    · rw [abs_le]; unfold B_val; push_cast; rw [hsub1, hsub2, hsub3, hsub4]; constructor
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) +
            (-3 * (x + 6) ^ 4 + 27 * (x + 6) ^ 3 - 84 * (x + 6) ^ 2 + 108 * (x + 6) - 48) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) =
            (6 * x ^ 5 + 116 * x ^ 4 + 871 * x ^ 3 + 3163 * x ^ 2 + 5534 * x + 3720) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (6 * x ^ 5 + 116 * x ^ 4 + 871 * x ^ 3 + 3163 * x ^ 2 + 5534 * x + 3720) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by positivity
        linarith
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) -
            (-3 * (x + 6) ^ 4 + 27 * (x + 6) ^ 3 - 84 * (x + 6) ^ 2 + 108 * (x + 6) - 48) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) =
            (6 * x ^ 5 + 116 * x ^ 4 + 877 * x ^ 3 + 3229 * x ^ 2 + 5762 * x + 3960) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (6 * x ^ 5 + 116 * x ^ 4 + 877 * x ^ 3 + 3229 * x ^ 2 + 5762 * x + 3960) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by positivity
        linarith
    · rw [abs_le]; unfold B_val; push_cast; rw [hsub1, hsub2, hsub3, hsub4]; constructor
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) +
            ((-3 * (x + 6) ^ 4 + 27 * (x + 6) ^ 3 - 84 * (x + 6) ^ 2 + 108 * (x + 6) - 48) /
              (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) +
            (-18 * (x + 6) ^ 4 + 156 * (x + 6) ^ 3 - 462 * (x + 6) ^ 2 + 564 * (x + 6) - 240) /
              (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) *
              ((x + 4) / 2)) =
            (6 * x ^ 5 + 107 * x ^ 4 + 733 * x ^ 3 + 2392 * x ^ 2 + 3692 * x + 2160) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (6 * x ^ 5 + 107 * x ^ 4 + 733 * x ^ 3 + 2392 * x ^ 2 + 3692 * x + 2160) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by positivity
        linarith
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) -
            ((-3 * (x + 6) ^ 4 + 27 * (x + 6) ^ 3 - 84 * (x + 6) ^ 2 + 108 * (x + 6) - 48) /
              (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) +
            (-18 * (x + 6) ^ 4 + 156 * (x + 6) ^ 3 - 462 * (x + 6) ^ 2 + 564 * (x + 6) - 240) /
              (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) *
              ((x + 4) / 2)) =
            (6 * x ^ 5 + 125 * x ^ 4 + 1015 * x ^ 3 + 4000 * x ^ 2 + 7604 * x + 5520) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by
          field_simp; ring
        have hnn : 0 ≤ (6 * x ^ 5 + 125 * x ^ 4 + 1015 * x ^ 3 + 4000 * x ^ 2 + 7604 * x + 5520) /
            (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) * (x + 5) ^ 2) := by positivity
        linarith
    · rw [abs_le]; unfold B_val; push_cast; rw [hsub1, hsub2, hsub3, hsub4]; constructor
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) +
            ((-3 * (x + 6) ^ 4 + 27 * (x + 6) ^ 3 - 84 * (x + 6) ^ 2 + 108 * (x + 6) - 48) /
              (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) +
            (6 * (x + 6) ^ 4 - 51 * (x + 6) ^ 3 + 147 * (x + 6) ^ 2 - 174 * (x + 6) + 72) /
              (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) *
              ((x + 4) / 3)) =
            (3 * x + 17) / (2 * (x + 6) * (x + 5)) := by
          field_simp; ring
        have hnn : 0 ≤ (3 * x + 17) / (2 * (x + 6) * (x + 5)) := by positivity
        linarith
      · have hd : (3 * (x + 6) - 2) / (2 * (x + 6) * (x + 5)) -
            ((-3 * (x + 6) ^ 4 + 27 * (x + 6) ^ 3 - 84 * (x + 6) ^ 2 + 108 * (x + 6) - 48) /
              (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) +
            (6 * (x + 6) ^ 4 - 51 * (x + 6) ^ 3 + 147 * (x + 6) ^ 2 - 174 * (x + 6) + 72) /
              (4 * (x + 6) * (x + 2) * (x + 3) * (x + 4) ^ 2 * (x + 5) ^ 2) *
              ((x + 4) / 3)) =
            3 / (2 * (x + 6)) := by
          field_simp; ring
        have hnn : 0 ≤ 3 / (2 * (x + 6)) := by positivity
        linarith

/-- Explicit `W_3^{(n)}` bound `|ω| ≤ C(n)` for ALL `n ≥ 7` and `r_1(μ) = 2`
    (simplex vertices verified at `n = 7..10`, `(I5)` for `n ≥ 11`). -/
lemma W3_r1_eq_2_abs_le_C {n : ℕ} (hn : 7 ≤ n) {μ : Nat.Partition n} (h1 : partCount μ 1 = 2) :
    |omegaW3_3 n μ| ≤ C_bound n ∧ |omegaW3_21 n μ| ≤ C_bound n ∧ |omegaW3_111 n μ| ≤ C_bound n := by
  rcases (show n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n by omega) with
    rfl | rfl | rfl | rfl | h11
  · have hsum_nat := partCount_sum_123_le μ; rw [h1] at hsum_nat
    have hr2_nn : (0 : ℝ) ≤ (partCount μ 2 : ℝ) := Nat.cast_nonneg _
    have hr3_nn : (0 : ℝ) ≤ (partCount μ 3 : ℝ) := Nat.cast_nonneg _
    have hsumR : 2 * (partCount μ 2 : ℝ) + 3 * (partCount μ 3 : ℝ) ≤ 5 := by
      exact_mod_cast (show 2 * partCount μ 2 + 3 * partCount μ 3 ≤ 5 by omega)
    have haff := omegaW3_r1_eq_2_affine (by omega) h1
    refine ⟨?_, ?_, ?_⟩
    · rw [haff.1]; refine abs_affine_simplex_le (M := 5) (by norm_num) hr2_nn hr3_nn hsumR ?_ ?_ ?_ <;>
        (unfold C_bound; norm_num)
    · rw [haff.2.1]; refine abs_affine_simplex_le (M := 5) (by norm_num) hr2_nn hr3_nn hsumR ?_ ?_ ?_ <;>
        (unfold C_bound; norm_num)
    · rw [haff.2.2]; refine abs_affine_simplex_le (M := 5) (by norm_num) hr2_nn hr3_nn hsumR ?_ ?_ ?_ <;>
        (unfold C_bound; norm_num)
  · have hsum_nat := partCount_sum_123_le μ; rw [h1] at hsum_nat
    have hr2_nn : (0 : ℝ) ≤ (partCount μ 2 : ℝ) := Nat.cast_nonneg _
    have hr3_nn : (0 : ℝ) ≤ (partCount μ 3 : ℝ) := Nat.cast_nonneg _
    have hsumR : 2 * (partCount μ 2 : ℝ) + 3 * (partCount μ 3 : ℝ) ≤ 6 := by
      exact_mod_cast (show 2 * partCount μ 2 + 3 * partCount μ 3 ≤ 6 by omega)
    have haff := omegaW3_r1_eq_2_affine (by omega) h1
    refine ⟨?_, ?_, ?_⟩
    · rw [haff.1]; refine abs_affine_simplex_le (M := 6) (by norm_num) hr2_nn hr3_nn hsumR ?_ ?_ ?_ <;>
        (unfold C_bound; norm_num)
    · rw [haff.2.1]; refine abs_affine_simplex_le (M := 6) (by norm_num) hr2_nn hr3_nn hsumR ?_ ?_ ?_ <;>
        (unfold C_bound; norm_num)
    · rw [haff.2.2]; refine abs_affine_simplex_le (M := 6) (by norm_num) hr2_nn hr3_nn hsumR ?_ ?_ ?_ <;>
        (unfold C_bound; norm_num)
  · have hsum_nat := partCount_sum_123_le μ; rw [h1] at hsum_nat
    have hr2_nn : (0 : ℝ) ≤ (partCount μ 2 : ℝ) := Nat.cast_nonneg _
    have hr3_nn : (0 : ℝ) ≤ (partCount μ 3 : ℝ) := Nat.cast_nonneg _
    have hsumR : 2 * (partCount μ 2 : ℝ) + 3 * (partCount μ 3 : ℝ) ≤ 7 := by
      exact_mod_cast (show 2 * partCount μ 2 + 3 * partCount μ 3 ≤ 7 by omega)
    have haff := omegaW3_r1_eq_2_affine (by omega) h1
    refine ⟨?_, ?_, ?_⟩
    · rw [haff.1]; refine abs_affine_simplex_le (M := 7) (by norm_num) hr2_nn hr3_nn hsumR ?_ ?_ ?_ <;>
        (unfold C_bound; norm_num)
    · rw [haff.2.1]; refine abs_affine_simplex_le (M := 7) (by norm_num) hr2_nn hr3_nn hsumR ?_ ?_ ?_ <;>
        (unfold C_bound; norm_num)
    · rw [haff.2.2]; refine abs_affine_simplex_le (M := 7) (by norm_num) hr2_nn hr3_nn hsumR ?_ ?_ ?_ <;>
        (unfold C_bound; norm_num)
  · have hsum_nat := partCount_sum_123_le μ; rw [h1] at hsum_nat
    have hr2_nn : (0 : ℝ) ≤ (partCount μ 2 : ℝ) := Nat.cast_nonneg _
    have hr3_nn : (0 : ℝ) ≤ (partCount μ 3 : ℝ) := Nat.cast_nonneg _
    have hsumR : 2 * (partCount μ 2 : ℝ) + 3 * (partCount μ 3 : ℝ) ≤ 8 := by
      exact_mod_cast (show 2 * partCount μ 2 + 3 * partCount μ 3 ≤ 8 by omega)
    have haff := omegaW3_r1_eq_2_affine (by omega) h1
    refine ⟨?_, ?_, ?_⟩
    · rw [haff.1]; refine abs_affine_simplex_le (M := 8) (by norm_num) hr2_nn hr3_nn hsumR ?_ ?_ ?_ <;>
        (unfold C_bound; norm_num)
    · rw [haff.2.1]; refine abs_affine_simplex_le (M := 8) (by norm_num) hr2_nn hr3_nn hsumR ?_ ?_ ?_ <;>
        (unfold C_bound; norm_num)
    · rw [haff.2.2]; refine abs_affine_simplex_le (M := 8) (by norm_num) hr2_nn hr3_nn hsumR ?_ ?_ ?_ <;>
        (unfold C_bound; norm_num)
  · rw [C_bound_eq_B_val h11]
    exact cert_I5_W3_abs_le_B (by omega) h1

/-! ### 3. Orthogonal Tensor Decomposition Bounds for `L8` (`c = 2, 3`, and `c ≥ 4`) -/

private lemma PiLp_sum_apply {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (g : κ → EuclideanSpace ℝ ι) (i : ι) :
    (∑ k ∈ s, g k) i = ∑ k ∈ s, g k i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma A_op_onesPM {n : ℕ} (μ : Nat.Partition n) :
    A_op μ (onesPM n) = (valency n μ : ℝ) • onesPM n := by
  ext σ
  simp only [A_op_apply, onesPM_apply, PiLp.smul_apply, smul_eq_mul, mul_one]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_filter_pmRel μ σ

private lemma mem_W_ge_one_iff_sum_eq_zero {n : ℕ} (f : PMVec n) :
    f ∈ W_ge n 1 ↔ ∑ σ : PM n, f σ = 0 := by
  change f ∈ (W_le n 0)ᗮ ↔ _
  rw [W_le_zero_eq_span_ones, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm, inner_onesPM]

/-- General spectral tensor bound: if `A_{μ₁}` has operator norm `≤ α` on `W_ge m₁ 1`,
    `A_{μ₂}` preserves `V` with operator norm `≤ β` on `V`, and `g : PM m₁ → PMVec m₂`
    has `∑ σ₁, g σ₁ = 0` and `∀ σ₁, g σ₁ ∈ V`, then
    `|∑_{σ₁ ~_{μ₁} τ₁} ⟪g σ₁, A_{μ₂} (g τ₁)⟫| ≤ α * β * ∑_{σ₁} ‖g σ₁‖²`. -/
private lemma tensor_symm_abs_bound {m₁ m₂ : ℕ} (μ₁ : Nat.Partition m₁) (μ₂ : Nat.Partition m₂)
    (V : Submodule ℝ (PMVec m₂)) (hV : ∀ v ∈ V, A_op μ₂ v ∈ V)
    {α β : ℝ} (_hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h1 : ∀ w : PMVec m₁, w ∈ W_ge m₁ 1 → |inner ℝ w (A_op μ₁ w)| ≤ α * ‖w‖ ^ 2)
    (h2 : ∀ v : PMVec m₂, v ∈ V → |inner ℝ v (A_op μ₂ v)| ≤ β * ‖v‖ ^ 2)
    (g : PM m₁ → PMVec m₂) (hsum : ∑ σ₁ : PM m₁, g σ₁ = 0) (hmem : ∀ σ₁ : PM m₁, g σ₁ ∈ V) :
    |∑ σ₁ : PM m₁, ∑ τ₁ : PM m₁,
        if pmRel μ₁ σ₁ τ₁ then inner ℝ (g σ₁) (A_op μ₂ (g τ₁)) else 0| ≤
      α * β * ∑ σ₁ : PM m₁, ‖g σ₁‖ ^ 2 := by
  let T : V →ₗ[ℝ] V := (A_op μ₂).restrict hV
  have hT : T.IsSymmetric := fun x y => A_op_isSymmetric μ₂ x.val y.val
  let B := hT.eigenvectorBasis (rfl : Module.finrank ℝ V = Module.finrank ℝ V)
  let x : PM m₁ → V := fun σ₁ => ⟨g σ₁, hmem σ₁⟩
  let c : Fin (Module.finrank ℝ V) → PMVec m₁ := fun i => WithLp.toLp 2 (fun σ₁ => B.repr (x σ₁) i)
  have hsum_x : ∑ σ₁ : PM m₁, x σ₁ = 0 := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, ZeroMemClass.coe_zero]
    exact hsum
  have hc_mem : ∀ i, c i ∈ W_ge m₁ 1 := fun i => by
    rw [mem_W_ge_one_iff_sum_eq_zero]
    change ∑ σ₁ : PM m₁, B.repr (x σ₁) i = 0
    have h0 : ∑ σ₁ : PM m₁, B.repr (x σ₁) i = B.repr (∑ σ₁ : PM m₁, x σ₁) i := by
      rw [map_sum, PiLp_sum_apply]
    rw [h0, hsum_x, map_zero]; rfl
  have heig_le : ∀ i, |hT.eigenvalues rfl i| ≤ β := fun i => by
    have hv := hT.hasEigenvector_eigenvectorBasis rfl i
    have hne : (B i : PMVec m₂) ≠ 0 := fun h0 => hv.2 (Subtype.ext h0)
    have hpos : (0 : ℝ) < ‖(B i : PMVec m₂)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hAv : A_op μ₂ (B i : PMVec m₂) = hT.eigenvalues rfl i • (B i : PMVec m₂) := by
      have hTv : T (B i) = hT.eigenvalues rfl i • B i := Module.End.mem_eigenspace_iff.mp hv.1
      exact congrArg Subtype.val hTv
    have hb := h2 (B i : PMVec m₂) (B i).prop
    rw [hAv, inner_smul_right, real_inner_self_eq_norm_sq, abs_mul, abs_of_pos hpos] at hb
    exact le_of_mul_le_mul_right hb hpos
  have hinner_exp : ∀ σ₁ τ₁ : PM m₁,
      inner ℝ (g σ₁) (A_op μ₂ (g τ₁)) =
        ∑ i : Fin (Module.finrank ℝ V), hT.eigenvalues rfl i * (c i σ₁ * c i τ₁) := fun σ₁ τ₁ => by
    change inner ℝ (x σ₁) (T (x τ₁)) = _
    rw [← B.repr.inner_map_map (x σ₁) (T (x τ₁)), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change inner ℝ (B.repr (x σ₁) i) (B.repr (T (x τ₁)) i) = _
    rw [hT.eigenvectorBasis_apply_self_apply rfl (x τ₁) i]
    simp only [RCLike.inner_apply, conj_trivial, RCLike.ofReal_real_eq_id, id, c]
    change (hT.eigenvalues rfl i * B.repr (x τ₁) i) * B.repr (x σ₁) i =
      hT.eigenvalues rfl i * (B.repr (x σ₁) i * B.repr (x τ₁) i)
    ring
  have hnorm_sum : ∑ σ₁ : PM m₁, ‖g σ₁‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ V), ‖c i‖ ^ 2 := by
    have hg : ∀ σ₁ : PM m₁, ‖g σ₁‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ V), (c i σ₁) ^ 2 := fun σ₁ => by
      change ‖x σ₁‖ ^ 2 = _
      rw [← B.repr.norm_map (x σ₁), ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sq, c]
    simp_rw [hg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_sq_PMVec]
  have hquad_eq :
      (∑ σ₁ : PM m₁, ∑ τ₁ : PM m₁,
        if pmRel μ₁ σ₁ τ₁ then inner ℝ (g σ₁) (A_op μ₂ (g τ₁)) else 0) =
      ∑ i : Fin (Module.finrank ℝ V), hT.eigenvalues rfl i * inner ℝ (c i) (A_op μ₁ (c i)) := by
    have hstep : ∀ σ₁ τ₁ : PM m₁,
        (if pmRel μ₁ σ₁ τ₁ then inner ℝ (g σ₁) (A_op μ₂ (g τ₁)) else 0) =
        ∑ i : Fin (Module.finrank ℝ V),
          hT.eigenvalues rfl i * (if pmRel μ₁ σ₁ τ₁ then c i σ₁ * c i τ₁ else 0) := fun σ₁ τ₁ => by
      split_ifs with hrel
      · rw [hinner_exp σ₁ τ₁]
      · simp
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hcomm2 : ∀ σ₁ : PM m₁,
        (∑ τ₁ : PM m₁, ∑ i : Fin (Module.finrank ℝ V),
          hT.eigenvalues rfl i * (if pmRel μ₁ σ₁ τ₁ then c i σ₁ * c i τ₁ else 0)) =
        ∑ i : Fin (Module.finrank ℝ V), ∑ τ₁ : PM m₁,
          hT.eigenvalues rfl i * (if pmRel μ₁ σ₁ τ₁ then c i σ₁ * c i τ₁ else 0) :=
      fun σ₁ => Finset.sum_comm
    -- Exchange outer two sums directly
    calc
      ∑ τ₁ : PM m₁, ∑ σ₁ : PM m₁, ∑ i : Fin (Module.finrank ℝ V),
          hT.eigenvalues rfl i * (if pmRel μ₁ σ₁ τ₁ then c i σ₁ * c i τ₁ else 0)
        = ∑ τ₁ : PM m₁, ∑ i : Fin (Module.finrank ℝ V), ∑ σ₁ : PM m₁,
            hT.eigenvalues rfl i * (if pmRel μ₁ σ₁ τ₁ then c i σ₁ * c i τ₁ else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin (Module.finrank ℝ V), ∑ τ₁ : PM m₁, ∑ σ₁ : PM m₁,
            hT.eigenvalues rfl i * (if pmRel μ₁ σ₁ τ₁ then c i σ₁ * c i τ₁ else 0) :=
          Finset.sum_comm
      _ = ∑ i : Fin (Module.finrank ℝ V), hT.eigenvalues rfl i * inner ℝ (c i) (A_op μ₁ (c i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_PMVec, Finset.mul_sum]
          have hswap : (∑ τ₁ : PM m₁, ∑ σ₁ : PM m₁,
              hT.eigenvalues rfl i * (if pmRel μ₁ σ₁ τ₁ then c i σ₁ * c i τ₁ else 0)) =
            ∑ σ₁ : PM m₁, ∑ τ₁ : PM m₁,
              hT.eigenvalues rfl i * (if pmRel μ₁ σ₁ τ₁ then c i σ₁ * c i τ₁ else 0) :=
            Finset.sum_comm
          rw [hswap]
          refine Finset.sum_congr rfl fun σ₁ _ => ?_
          rw [A_op_apply, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ₁ _ => ?_
          split_ifs <;> ring
  rw [hquad_eq, hnorm_sum, Finset.mul_sum]
  calc
    |∑ i : Fin (Module.finrank ℝ V), hT.eigenvalues rfl i * inner ℝ (c i) (A_op μ₁ (c i))|
      ≤ ∑ i : Fin (Module.finrank ℝ V), |hT.eigenvalues rfl i * inner ℝ (c i) (A_op μ₁ (c i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (Module.finrank ℝ V), |hT.eigenvalues rfl i| * |inner ℝ (c i) (A_op μ₁ (c i))| := by
        refine Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ ≤ ∑ i : Fin (Module.finrank ℝ V), β * (α * ‖c i‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul (heig_le i) (h1 (c i) (hc_mem i)) (abs_nonneg _) hβ
    _ = ∑ i : Fin (Module.finrank ℝ V), α * β * ‖c i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => by ring

/-- Left-average of `restrictSplit S hS f` over `σ₂ ∈ PM (n - c)` (projects onto `W_0^{(n - c)}`). -/
def meanRestrictSplitLeft {n c : ℕ} (S : Finset (Fin (2 * n))) (hS : S.card = 2 * c)
    (f : PMVec n) : PMVec c :=
  WithLp.toLp 2 fun σ₁ =>
    ((oddDoubleFact (n - c) : ℝ)⁻¹) * ∑ σ₂ : PM (n - c), restrictSplit S hS f σ₁ σ₂

/-- Complement-swap identity relating `meanRestrictSplitLeft` on `S` to `meanRestrictSplit` on `Sᶜ`. -/
private lemma norm_sq_meanRestrictSplitLeft_eq_compl {n c : ℕ} (_hcn : c ≤ n)
    (S : Finset (Fin (2 * n))) (hS : S.card = 2 * c)
    (hSc : Sᶜ.card = 2 * (n - c)) (f : PMVec n) :
    ‖meanRestrictSplitLeft S hS f‖ ^ 2 = ‖meanRestrictSplit Sᶜ hSc f‖ ^ 2 := by
  let eS : { x : Fin (2 * n) // x ∈ S } ≃ { x : Fin (2 * n) // x ∉ Sᶜ } :=
    { toFun := fun x => ⟨x.val, by simp [x.prop]⟩
      invFun := fun x => ⟨x.val, by simpa using x.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eC : { x : Fin (2 * n) // x ∉ S } ≃ { x : Fin (2 * n) // x ∈ Sᶜ } :=
    { toFun := fun x => ⟨x.val, Finset.mem_compl.mpr x.prop⟩
      invFun := fun x => ⟨x.val, Finset.mem_compl.mp x.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g₁ : Fin (2 * c) ≃ Fin (2 * (n - (n - c))) :=
    (equivFinOfCard S hS).symm.trans (eS.trans (equivFinComplOfCard Sᶜ hSc))
  let g₂ : Fin (2 * (n - c)) ≃ Fin (2 * (n - c)) :=
    (equivFinComplOfCard S hS).symm.trans (eC.trans (equivFinOfCard Sᶜ hSc))
  let ePM₁ : PM c ≃ PM (n - (n - c)) :=
    { toFun := fun σ => σ.congr g₁
      invFun := fun τ => τ.congr g₁.symm
      left_inv := fun σ => by ext x; simp [FpfInv.congr]
      right_inv := fun τ => by ext x; simp [FpfInv.congr] }
  let ePM₂ : PM (n - c) ≃ PM (n - c) :=
    { toFun := fun σ => σ.congr g₂
      invFun := fun τ => τ.congr g₂.symm
      left_inv := fun σ => by ext x; simp [FpfInv.congr]
      right_inv := fun τ => by ext x; simp [FpfInv.congr] }
  have hval : ∀ (σ₁ : PM c) (σ₂ : PM (n - c)),
      restrictSplit S hS f σ₁ σ₂ = restrictSplit Sᶜ hSc f (ePM₂ σ₂) (ePM₁ σ₁) := fun σ₁ σ₂ => by
    simp only [restrictSplit, WithLp.ofLp_toLp]
    refine congrArg (fun σ : PM n => f σ) ?_
    apply Subtype.ext; apply Equiv.Perm.ext; intro x
    by_cases hx : x ∈ S
    · have h1 := splitEquiv_symm_apply_mem S hS σ₁ σ₂ hx
      have hx' : x ∉ Sᶜ := by simp [hx]
      have h2 := splitEquiv_symm_apply_not_mem Sᶜ hSc (ePM₂ σ₂) (ePM₁ σ₁) hx'
      rw [h1, h2]
      have harg : (ePM₁ σ₁).val ((equivFinComplOfCard Sᶜ hSc) ⟨x, hx'⟩) =
          g₁ (σ₁.val ((equivFinOfCard S hS) ⟨x, hx⟩)) := by
        change (g₁.permCongr σ₁.val) ((equivFinComplOfCard Sᶜ hSc) ⟨x, hx'⟩) = _
        rw [Equiv.permCongr_apply]
        congr 2
        simp only [g₁, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
        rfl
      rw [harg]
      simp only [g₁, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    · have h1 := splitEquiv_symm_apply_not_mem S hS σ₁ σ₂ hx
      have hx' : x ∈ Sᶜ := Finset.mem_compl.mpr hx
      have h2 := splitEquiv_symm_apply_mem Sᶜ hSc (ePM₂ σ₂) (ePM₁ σ₁) hx'
      rw [h1, h2]
      have harg : (ePM₂ σ₂).val ((equivFinOfCard Sᶜ hSc) ⟨x, hx'⟩) =
          g₂ (σ₂.val ((equivFinComplOfCard S hS) ⟨x, hx⟩)) := by
        change (g₂.permCongr σ₂.val) ((equivFinOfCard Sᶜ hSc) ⟨x, hx'⟩) = _
        rw [Equiv.permCongr_apply]
        congr 2
        simp only [g₂, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
        rfl
      rw [harg]
      simp only [g₂, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
  rw [norm_sq_PMVec, norm_sq_PMVec]
  refine Fintype.sum_equiv ePM₁ _ _ fun σ₁ => ?_
  have hinner_eq : (∑ σ₂ : PM (n - c), restrictSplit S hS f σ₁ σ₂) =
      ∑ τ₂ : PM (n - c), restrictSplit Sᶜ hSc f τ₂ (ePM₁ σ₁) :=
    Fintype.sum_equiv ePM₂ _ _ (fun σ₂ => hval σ₁ σ₂)
  have hcoeff : meanRestrictSplitLeft S hS f σ₁ = meanRestrictSplit Sᶜ hSc f (ePM₁ σ₁) := by
    simp only [meanRestrictSplitLeft, meanRestrictSplit, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul]
    rw [PiLp_sum_apply, hinner_eq]
  rw [hcoeff]

/-- Exact sum identity for `meanRestrictSplitLeft` over all `2c`-subsets `S`, obtained via `S ↦ Sᶜ`. -/
lemma sum_meanRestrictSplitLeft_norm_sq {n c : ℕ} (hc1 : 1 ≤ c) (hcn : c ≤ n - 1) (f : PMVec n) :
    ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).attach,
      (oddDoubleFact (n - c) : ℝ) *
        ‖meanRestrictSplitLeft S.val (Finset.mem_powersetCard.mp S.prop).2 f‖ ^ 2 =
      (Nat.choose n c : ℝ) * P0Energy n (n - c) f := by
  have hcompl_card : ∀ S : Finset (Fin (2 * n)), S.card = 2 * c → Sᶜ.card = 2 * (n - c) :=
    fun S hS => by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  have hbij :
      (∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).attach,
        (oddDoubleFact (n - c) : ℝ) *
          ‖meanRestrictSplitLeft S.val (Finset.mem_powersetCard.mp S.prop).2 f‖ ^ 2) =
      ∑ T ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * (n - c))).attach,
        (oddDoubleFact (n - c) : ℝ) *
          ‖meanRestrictSplit T.val (Finset.mem_powersetCard.mp T.prop).2 f‖ ^ 2 := by
    refine Finset.sum_bij
      (fun S _ => ⟨S.valᶜ, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hcompl_card S.val (Finset.mem_powersetCard.mp S.prop).2⟩⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun S₁ _ S₂ _ h => Subtype.ext (compl_injective (congrArg Subtype.val h)))
      (fun T _ => ⟨⟨T.valᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp T.prop).2]; omega⟩⟩,
        Finset.mem_attach _ _, Subtype.ext (compl_compl T.val)⟩)
      (fun S _ => ?_)
    have hS := (Finset.mem_powersetCard.mp S.prop).2
    rw [norm_sq_meanRestrictSplitLeft_eq_compl (by omega) S.val hS (hcompl_card S.val hS) f]
  rw [hbij, sum_meanRestrictSplit_norm_sq (c := n - c) (by omega) f, Nat.choose_symm (by omega)]

/-- Sum of `restrictSplit S hS f σ₁ σ₂` equals `(T_adj n c f) ⟨S, hS⟩`. -/
private lemma sum_restrictSplit_eq_T_adj {n c : ℕ} (S : Finset (Fin (2 * n)))
    (hS : S.card = 2 * c) (f : PMVec n) :
    (∑ σ₁ : PM c, ∑ σ₂ : PM (n - c), restrictSplit S hS f σ₁ σ₂) =
      T_adj n c f ⟨S, hS⟩ := by
  change (∑ σ₁ : PM c, ∑ σ₂ : PM (n - c), f ((splitEquiv S hS).symm (σ₁, σ₂)).val) =
    ∑ σ : PM n, if preservesSet σ S then f σ else 0
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => ((splitEquiv S hS).symm p).val)
    (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((splitEquiv S hS).symm p).prop⟩)
    (fun p₁ _ p₂ _ h => (splitEquiv S hS).symm.injective (Subtype.ext h))
    (fun σ hσ => ⟨splitEquiv S hS ⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _, by
      simp only [Equiv.symm_apply_apply]⟩)
    (fun _ _ => rfl)

/-- `c = 2` symmetric `L8` bound for `f ∈ W_ge n 4` (`n ≥ 7`):
    if `|⟪v, A_{\hat\mu} v⟫| ≤ K * v_{\hat\mu} * ‖v‖²` on `W_ge (n - 2) 2`, then
    `|⟪f, A_μ f⟫| ≤ ((2 + (1 - 4(2n-7)/(n(n-1)))) / 3) * K * v_μ * ‖f‖²`. -/
lemma L8_c2_symm_bound {n : ℕ} (hn : 7 ≤ n) {μ : Nat.Partition n} (h2 : (2 : ℕ) ∈ μ.parts)
    {K : ℝ} (hK : 0 ≤ K)
    (hIH : ∀ v : PMVec (n - 2), v ∈ W_ge (n - 2) 2 →
      |inner ℝ v (A_op (peelPart μ h2) v)| ≤ K * (valency (n - 2) (peelPart μ h2) : ℝ) * ‖v‖ ^ 2)
    {f : PMVec n} (hf : f ∈ W_ge n 4) :
    |inner ℝ f (A_op μ f)| ≤
      ((2 + (1 - 4 * (2 * (n : ℝ) - 7) / ((n : ℝ) * ((n : ℝ) - 1)))) / 3) * K *
        (valency n μ : ℝ) * ‖f‖ ^ 2 := by
  have hL8 := L8_subset_avg_bilinear (c := 2) le_rfl μ h2 f f
  have hrel2_iff : ∀ σ₁ τ₁ : PM 2, pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ ↔ σ₁ ≠ τ₁ := by
    intro σ₁ τ₁
    have hsc_eq : singleCyclePart 2 (by omega) = flipPart 2 le_rfl := by
      apply Nat.Partition.ext; simp [singleCyclePart, flipPart]
    rw [hsc_eq]
    constructor
    · intro h heq; subst heq
      have h4 := (pmRel_flip_iff le_rfl σ₁ σ₁).mp h; rw [σ₁.prop.1] at h4; simp at h4
    · intro hne
      have hcard3 : Fintype.card (PM 2) = 3 := by rw [card_PM]; decide
      have hdeg2 : (Finset.univ.filter (fun τ : PM 2 => pmRel (flipPart 2 le_rfl) σ₁ τ)).card = 2 := by
        rw [card_filter_pmRel, valency_flipPart le_rfl]
      have hsub : Finset.univ.filter (fun τ : PM 2 => pmRel (flipPart 2 le_rfl) σ₁ τ) ⊆ Finset.univ.erase σ₁ := by
        intro τ hτ; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hEq
        have h4 := (pmRel_flip_iff le_rfl τ τ).mp (hEq ▸ (Finset.mem_filter.mp hτ).2)
        rw [τ.prop.1] at h4; simp at h4
      have heq_set : Finset.univ.filter (fun τ : PM 2 => pmRel (flipPart 2 le_rfl) σ₁ τ) = Finset.univ.erase σ₁ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard3, hdeg2])
      have hmem : τ₁ ∈ Finset.univ.erase σ₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← heq_set] at hmem; exact (Finset.mem_filter.mp hmem).2
  set μ' := peelPart μ h2
  set v' : ℝ := (valency (n - 2) μ' : ℝ)
  have hv'_nn : 0 ≤ v' := Nat.cast_nonneg _
  have hslice : ∀ S : { S : Finset (Fin (2 * n)) // S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * 2) },
      |∑ σ₁ : PM 2, ∑ τ₁ : PM 2,
        if pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ then
          inner ℝ (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁)
            (A_op μ' (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f τ₁))
        else 0| ≤
      K * v' * ((oddDoubleFact 2 : ℝ) * ‖meanRestrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f‖ ^ 2 +
        ∑ σ₁ : PM 2, ‖restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁‖ ^ 2) := by
    intro S
    have hS := (Finset.mem_powersetCard.mp S.prop).2
    let u : PM 2 → PMVec (n - 2) := restrictSplit S.val hS f
    let m : PMVec (n - 2) := meanRestrictSplit S.val hS f
    let g : PM 2 → PMVec (n - 2) := fun σ₁ => u σ₁ - m
    have hu_mem : ∀ σ₁ : PM 2, u σ₁ ∈ W_ge (n - 2) 2 := fun σ₁ =>
      L8_restrictSplit_mem_W_ge S.val hS (by omega) hf σ₁
    have hm_mem : m ∈ W_ge (n - 2) 2 := Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ₁ _ => hu_mem σ₁)
    have hg_mem : ∀ σ₁ : PM 2, g σ₁ ∈ W_ge (n - 2) 2 := fun σ₁ => Submodule.sub_mem _ (hu_mem σ₁) hm_mem
    have hcard2 : (Finset.univ : Finset (PM 2)).card = 3 := by rw [Finset.card_univ, card_PM]; decide
    have hodf2 : (oddDoubleFact 2 : ℝ) = 3 := by norm_num [oddDoubleFact]
    have hsum_u : ∑ σ₁ : PM 2, u σ₁ = (3 : ℝ) • m := by
      simp only [m, meanRestrictSplit, hodf2, u, smul_smul]
      rw [show (3 : ℝ) * (3 : ℝ)⁻¹ = 1 by norm_num, one_smul]
    have hsum_g : ∑ σ₁ : PM 2, g σ₁ = 0 := by
      simp only [g, Finset.sum_sub_distrib, hsum_u, Finset.sum_const, hcard2,
                 ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, sub_self]
    have hpyth : ∑ σ₁ : PM 2, ‖g σ₁‖ ^ 2 + 3 * ‖m‖ ^ 2 = ∑ σ₁ : PM 2, ‖u σ₁‖ ^ 2 := by
      have hstep : ∀ σ₁ : PM 2, ‖u σ₁‖ ^ 2 = ‖g σ₁‖ ^ 2 + 2 * inner ℝ (g σ₁) m + ‖m‖ ^ 2 := fun σ₁ => by
        have heq : u σ₁ = g σ₁ + m := by simp [g]
        rw [heq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_comm m (g σ₁), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum_g, inner_zero_left,
               mul_zero, add_zero, Finset.sum_const, hcard2, nsmul_eq_mul]
      push_cast; ring
    have hquad_eq : (∑ σ₁ : PM 2, ∑ τ₁ : PM 2,
        if pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ then
          inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0) =
        6 * inner ℝ m (A_op μ' m) - ∑ σ₁ : PM 2, inner ℝ (g σ₁) (A_op μ' (g σ₁)) := by
      have h1 : ∀ σ₁ τ₁ : PM 2, (if pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ then
          inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0) =
          inner ℝ (u σ₁) (A_op μ' (u τ₁)) -
          (if σ₁ = τ₁ then inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0) := fun σ₁ τ₁ => by
        by_cases h : σ₁ = τ₁
        · subst h; simp [(hrel2_iff σ₁ σ₁).not.mpr (not_not.mpr rfl)]
        · simp [h, (hrel2_iff σ₁ τ₁).mpr h]
      simp_rw [h1, Finset.sum_sub_distrib]
      have htot : ∑ σ₁ : PM 2, ∑ τ₁ : PM 2, inner ℝ (u σ₁) (A_op μ' (u τ₁)) =
          9 * inner ℝ m (A_op μ' m) := by
        simp_rw [← inner_sum, ← map_sum, ← sum_inner, hsum_u, map_smul,
                 real_inner_smul_left, real_inner_smul_right]; ring
      have hdiag : ∑ σ₁ : PM 2, ∑ τ₁ : PM 2, (if σ₁ = τ₁ then inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0) =
          3 * inner ℝ m (A_op μ' m) + ∑ σ₁ : PM 2, inner ℝ (g σ₁) (A_op μ' (g σ₁)) := by
        have hcollapse : ∀ σ₁ : PM 2, (∑ τ₁ : PM 2, if σ₁ = τ₁ then inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0) =
            inner ℝ (u σ₁) (A_op μ' (u σ₁)) := fun σ₁ => by
          rw [Finset.sum_eq_single σ₁]
          · simp
          · intro τ₁ _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hcollapse]
        have hexp_d : ∀ σ₁ : PM 2, inner ℝ (u σ₁) (A_op μ' (u σ₁)) =
            inner ℝ m (A_op μ' m) + 2 * inner ℝ (g σ₁) (A_op μ' m) +
            inner ℝ (g σ₁) (A_op μ' (g σ₁)) := fun σ₁ => by
          have heq : u σ₁ = g σ₁ + m := by simp [g]
          have hsym : inner ℝ m (A_op μ' (g σ₁)) = inner ℝ (g σ₁) (A_op μ' m) := by
            rw [real_inner_comm, A_op_isSymmetric μ' (g σ₁) m]
          rw [heq, map_add, inner_add_left, inner_add_right, inner_add_right, hsym]; ring
        simp_rw [hexp_d]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hcard2, nsmul_eq_mul,
            ← Finset.mul_sum, ← sum_inner, hsum_g, inner_zero_left, mul_zero, add_zero]
        push_cast; ring
      rw [htot, hdiag]; ring
    change |∑ σ₁ : PM 2, ∑ τ₁ : PM 2, if pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ then
        inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0| ≤ _
    rw [hquad_eq, hodf2]
    have hm_le := hIH m hm_mem
    have hg_le : |∑ σ₁ : PM 2, inner ℝ (g σ₁) (A_op μ' (g σ₁))| ≤ K * v' * ∑ σ₁ : PM 2, ‖g σ₁‖ ^ 2 := by
      calc
        |∑ σ₁ : PM 2, inner ℝ (g σ₁) (A_op μ' (g σ₁))|
          ≤ ∑ σ₁ : PM 2, |inner ℝ (g σ₁) (A_op μ' (g σ₁))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ σ₁ : PM 2, K * v' * ‖g σ₁‖ ^ 2 := Finset.sum_le_sum fun σ₁ _ => hIH (g σ₁) (hg_mem σ₁)
        _ = K * v' * ∑ σ₁ : PM 2, ‖g σ₁‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    have htri := abs_sub (6 * inner ℝ m (A_op μ' m)) (∑ σ₁ : PM 2, inner ℝ (g σ₁) (A_op μ' (g σ₁)))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at htri
    have hKv_nn : 0 ≤ K * v' := mul_nonneg hK hv'_nn
    have hcalc : 6 * (K * v' * ‖m‖ ^ 2) + K * v' * ∑ σ₁ : PM 2, ‖g σ₁‖ ^ 2 =
        K * v' * (3 * ‖m‖ ^ 2 + ∑ σ₁ : PM 2, ‖u σ₁‖ ^ 2) := by
      rw [← hpyth]; ring
    linarith
  have hsum_abs : (partCount μ 2 : ℝ) * |inner ℝ f (A_op μ f)| ≤
      K * v' * ((Nat.choose n 2 : ℝ) * P0Energy n 2 f + (Nat.choose n 2 : ℝ) * ‖f‖ ^ 2) := by
    have hcnt_nn : (0 : ℝ) ≤ (partCount μ 2 : ℝ) := Nat.cast_nonneg _
    rw [← abs_of_nonneg hcnt_nn, ← abs_mul, hL8]
    calc
      |∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * 2)).attach,
          ∑ σ₁ : PM 2, ∑ τ₁ : PM 2,
            if pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ then
              inner ℝ (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁)
                (A_op μ' (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f τ₁))
            else 0|
        ≤ ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * 2)).attach,
            |∑ σ₁ : PM 2, ∑ τ₁ : PM 2,
              if pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ then
                inner ℝ (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁)
                  (A_op μ' (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f τ₁))
              else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * 2)).attach,
            K * v' * ((oddDoubleFact 2 : ℝ) * ‖meanRestrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f‖ ^ 2 +
              ∑ σ₁ : PM 2, ‖restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁‖ ^ 2) :=
          Finset.sum_le_sum fun S _ => hslice S
      _ = K * v' * ((Nat.choose n 2 : ℝ) * P0Energy n 2 f + (Nat.choose n 2 : ℝ) * ‖f‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib,
              sum_meanRestrictSplit_norm_sq (by omega) f, norm_sq_restrictSplit_sum f]
  have hP0_le : P0Energy n 2 f ≤
      (1 - 8 * (2 * (n : ℝ) - 7) / (3 * (n : ℝ) * ((n : ℝ) - 1))) * ‖f‖ ^ 2 := by
    have hL := P0Energy_two_eq_of_L_flip (n := n) (by omega) f
    have hgap := L10_flip_gap_W_ge_4 hn hf
    have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : (0 : ℝ) < 3 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    have hstep := mul_le_mul_of_nonneg_left hgap (show (0 : ℝ) ≤ 2 / (3 * (n : ℝ) * ((n : ℝ) - 1)) by positivity)
    rw [hL]
    have halg : ‖f‖ ^ 2 - 2 / (3 * (n : ℝ) * ((n : ℝ) - 1)) * (4 * (2 * (n : ℝ) - 7) * ‖f‖ ^ 2) =
        (1 - 8 * (2 * (n : ℝ) - 7) / (3 * (n : ℝ) * ((n : ℝ) - 1))) * ‖f‖ ^ 2 := by ring
    linarith
  have hv_peel : (partCount μ 2 : ℝ) * (valency n μ : ℝ) = 2 * (Nat.choose n 2 : ℝ) * v' := by
    have hp := valency_peelPart (c := 2) le_rfl μ h2
    have hv2 : valency 2 (singleCyclePart 2 (by omega)) = 2 := by
      rw [show singleCyclePart 2 (by omega) = flipPart 2 le_rfl by
            apply Nat.Partition.ext; simp [singleCyclePart, flipPart],
          valency_flipPart le_rfl]
    rw [hv2] at hp
    have hcast : ((partCount μ 2 * valency n μ : ℕ) : ℝ) =
        ((Nat.choose n 2 * 2 * valency (n - 2) μ' : ℕ) : ℝ) := by exact_mod_cast hp
    push_cast at hcast; linarith
  have hcnt_pos : (0 : ℝ) < (partCount μ 2 : ℝ) := by
    have : 0 < partCount μ 2 := Multiset.count_pos.mpr h2
    exact_mod_cast this
  have hch_nn : (0 : ℝ) ≤ (Nat.choose n 2 : ℝ) := Nat.cast_nonneg _
  have hKv_nn : 0 ≤ K * v' := mul_nonneg hK hv'_nn
  have hrhs_le : K * v' * ((Nat.choose n 2 : ℝ) * P0Energy n 2 f + (Nat.choose n 2 : ℝ) * ‖f‖ ^ 2) ≤
      (partCount μ 2 : ℝ) *
        (((2 + (1 - 4 * (2 * (n : ℝ) - 7) / ((n : ℝ) * ((n : ℝ) - 1)))) / 3) * K *
          (valency n μ : ℝ) * ‖f‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hP0_le hch_nn
    have h2' := mul_le_mul_of_nonneg_left (add_le_add h1 (le_refl ((Nat.choose n 2 : ℝ) * ‖f‖ ^ 2))) hKv_nn
    have heq : K * v' * ((Nat.choose n 2 : ℝ) *
        ((1 - 8 * (2 * (n : ℝ) - 7) / (3 * (n : ℝ) * ((n : ℝ) - 1))) * ‖f‖ ^ 2) +
        (Nat.choose n 2 : ℝ) * ‖f‖ ^ 2) =
      (2 * (Nat.choose n 2 : ℝ) * v') *
        (((2 + (1 - 4 * (2 * (n : ℝ) - 7) / ((n : ℝ) * ((n : ℝ) - 1)))) / 3) * K * ‖f‖ ^ 2) := by
      have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hn0, hn1]; ring
    rw [heq, ← hv_peel] at h2'
    linarith
  exact le_of_mul_le_mul_left (le_trans hsum_abs hrhs_le) hcnt_pos

/-- Asymmetric `n = 8, c = 2` `L8` bound using `L7_n6_r1_eq_2_asymmetric` (`[-1/6, 1/4]` on `W_ge 6 2`),
    yielding `|⟪f, A_μ f⟫| ≤ (5 / 28) * v_μ * ‖f‖²` on `W_ge 8 4`. -/
lemma L8_c2_n8_asym_bound {μ : Nat.Partition 8} (h1 : partCount μ 1 = 2) (h2 : (2 : ℕ) ∈ μ.parts)
    {f : PMVec 8} (hf : f ∈ W_ge 8 4) :
    |inner ℝ f (A_op μ f)| ≤ (5 / 28 : ℝ) * (valency 8 μ : ℝ) * ‖f‖ ^ 2 := by
  have hL8 := L8_subset_avg_bilinear (c := 2) le_rfl μ h2 f f
  set μ' := peelPart μ h2
  have h1' : partCount μ' 1 = 2 := by
    unfold μ' peelPart partCount
    rw [Multiset.count_erase_of_ne (by decide : (1 : ℕ) ≠ 2)]; exact h1
  set v' : ℝ := (valency 6 μ' : ℝ)
  have hv'_nn : 0 ≤ v' := Nat.cast_nonneg _
  have hrel2_iff : ∀ σ₁ τ₁ : PM 2, pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ ↔ σ₁ ≠ τ₁ := by
    intro σ₁ τ₁
    have hsc_eq : singleCyclePart 2 (by omega) = flipPart 2 le_rfl := by
      apply Nat.Partition.ext; simp [singleCyclePart, flipPart]
    rw [hsc_eq]
    constructor
    · intro h heq; subst heq
      have h4 := (pmRel_flip_iff le_rfl σ₁ σ₁).mp h; rw [σ₁.prop.1] at h4; simp at h4
    · intro hne
      have hcard3 : Fintype.card (PM 2) = 3 := by rw [card_PM]; decide
      have hdeg2 : (Finset.univ.filter (fun τ : PM 2 => pmRel (flipPart 2 le_rfl) σ₁ τ)).card = 2 := by
        rw [card_filter_pmRel, valency_flipPart le_rfl]
      have hsub : Finset.univ.filter (fun τ : PM 2 => pmRel (flipPart 2 le_rfl) σ₁ τ) ⊆ Finset.univ.erase σ₁ := by
        intro τ hτ; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hEq
        have h4 := (pmRel_flip_iff le_rfl τ τ).mp (hEq ▸ (Finset.mem_filter.mp hτ).2)
        rw [τ.prop.1] at h4; simp at h4
      have heq_set : Finset.univ.filter (fun τ : PM 2 => pmRel (flipPart 2 le_rfl) σ₁ τ) = Finset.univ.erase σ₁ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard3, hdeg2])
      have hmem : τ₁ ∈ Finset.univ.erase σ₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← heq_set] at hmem; exact (Finset.mem_filter.mp hmem).2
  have hslice : ∀ S : { S : Finset (Fin (2 * 8)) // S ∈ (Finset.univ : Finset (Fin (2 * 8))).powersetCard (2 * 2) },
      -(v' * ((1 / 12 : ℝ) * (oddDoubleFact 2 : ℝ) * ‖meanRestrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f‖ ^ 2 +
        (1 / 4 : ℝ) * ∑ σ₁ : PM 2, ‖restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁‖ ^ 2)) ≤
      (∑ σ₁ : PM 2, ∑ τ₁ : PM 2,
        if pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ then
          inner ℝ (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁)
            (A_op μ' (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f τ₁))
        else 0) ∧
      (∑ σ₁ : PM 2, ∑ τ₁ : PM 2,
        if pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ then
          inner ℝ (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁)
            (A_op μ' (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f τ₁))
        else 0) ≤
      v' * ((1 / 3 : ℝ) * (oddDoubleFact 2 : ℝ) * ‖meanRestrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f‖ ^ 2 +
        (1 / 6 : ℝ) * ∑ σ₁ : PM 2, ‖restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁‖ ^ 2) := by
    intro S
    have hS := (Finset.mem_powersetCard.mp S.prop).2
    let u : PM 2 → PMVec 6 := restrictSplit S.val hS f
    let m : PMVec 6 := meanRestrictSplit S.val hS f
    let g : PM 2 → PMVec 6 := fun σ₁ => u σ₁ - m
    have hu_mem : ∀ σ₁ : PM 2, u σ₁ ∈ W_ge 6 2 := fun σ₁ =>
      L8_restrictSplit_mem_W_ge S.val hS (by omega) hf σ₁
    have hm_mem : m ∈ W_ge 6 2 := Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ₁ _ => hu_mem σ₁)
    have hg_mem : ∀ σ₁ : PM 2, g σ₁ ∈ W_ge 6 2 := fun σ₁ => Submodule.sub_mem _ (hu_mem σ₁) hm_mem
    have hcard2 : (Finset.univ : Finset (PM 2)).card = 3 := by rw [Finset.card_univ, card_PM]; decide
    have hodf2 : (oddDoubleFact 2 : ℝ) = 3 := by norm_num [oddDoubleFact]
    have hsum_u : ∑ σ₁ : PM 2, u σ₁ = (3 : ℝ) • m := by
      simp only [m, meanRestrictSplit, hodf2, u, smul_smul]
      rw [show (3 : ℝ) * (3 : ℝ)⁻¹ = 1 by norm_num, one_smul]
    have hsum_g : ∑ σ₁ : PM 2, g σ₁ = 0 := by
      simp only [g, Finset.sum_sub_distrib, hsum_u, Finset.sum_const, hcard2,
                 ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, sub_self]
    have hpyth : ∑ σ₁ : PM 2, ‖g σ₁‖ ^ 2 + 3 * ‖m‖ ^ 2 = ∑ σ₁ : PM 2, ‖u σ₁‖ ^ 2 := by
      have hstep : ∀ σ₁ : PM 2, ‖u σ₁‖ ^ 2 = ‖g σ₁‖ ^ 2 + 2 * inner ℝ (g σ₁) m + ‖m‖ ^ 2 := fun σ₁ => by
        have heq : u σ₁ = g σ₁ + m := by simp [g]
        rw [heq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_comm m (g σ₁), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum_g, inner_zero_left,
               mul_zero, add_zero, Finset.sum_const, hcard2, nsmul_eq_mul]
      push_cast; ring
    have hquad_eq : (∑ σ₁ : PM 2, ∑ τ₁ : PM 2,
        if pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ then
          inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0) =
        6 * inner ℝ m (A_op μ' m) - ∑ σ₁ : PM 2, inner ℝ (g σ₁) (A_op μ' (g σ₁)) := by
      have h1 : ∀ σ₁ τ₁ : PM 2, (if pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ then
          inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0) =
          inner ℝ (u σ₁) (A_op μ' (u τ₁)) -
          (if σ₁ = τ₁ then inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0) := fun σ₁ τ₁ => by
        by_cases h : σ₁ = τ₁
        · subst h; simp [(hrel2_iff σ₁ σ₁).not.mpr (not_not.mpr rfl)]
        · simp [h, (hrel2_iff σ₁ τ₁).mpr h]
      simp_rw [h1, Finset.sum_sub_distrib]
      have htot : ∑ σ₁ : PM 2, ∑ τ₁ : PM 2, inner ℝ (u σ₁) (A_op μ' (u τ₁)) =
          9 * inner ℝ m (A_op μ' m) := by
        simp_rw [← inner_sum, ← map_sum, ← sum_inner, hsum_u, map_smul,
                 real_inner_smul_left, real_inner_smul_right]; ring
      have hdiag : ∑ σ₁ : PM 2, ∑ τ₁ : PM 2, (if σ₁ = τ₁ then inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0) =
          3 * inner ℝ m (A_op μ' m) + ∑ σ₁ : PM 2, inner ℝ (g σ₁) (A_op μ' (g σ₁)) := by
        have hcollapse : ∀ σ₁ : PM 2, (∑ τ₁ : PM 2, if σ₁ = τ₁ then inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0) =
            inner ℝ (u σ₁) (A_op μ' (u σ₁)) := fun σ₁ => by
          rw [Finset.sum_eq_single σ₁]
          · simp
          · intro τ₁ _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hcollapse]
        have hexp_d : ∀ σ₁ : PM 2, inner ℝ (u σ₁) (A_op μ' (u σ₁)) =
            inner ℝ m (A_op μ' m) + 2 * inner ℝ (g σ₁) (A_op μ' m) +
            inner ℝ (g σ₁) (A_op μ' (g σ₁)) := fun σ₁ => by
          have heq : u σ₁ = g σ₁ + m := by simp [g]
          have hsym : inner ℝ m (A_op μ' (g σ₁)) = inner ℝ (g σ₁) (A_op μ' m) := by
            rw [real_inner_comm, A_op_isSymmetric μ' (g σ₁) m]
          rw [heq, map_add, inner_add_left, inner_add_right, inner_add_right, hsym]; ring
        simp_rw [hexp_d]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hcard2, nsmul_eq_mul,
            ← Finset.mul_sum, ← sum_inner, hsum_g, inner_zero_left, mul_zero, add_zero]
        push_cast; ring
      rw [htot, hdiag]; ring
    have hm_b := L7_n6_r1_eq_2_asymmetric μ' h1' hm_mem
    have hg_lo : -(1 / 6 : ℝ) * v' * ∑ σ₁ : PM 2, ‖g σ₁‖ ^ 2 ≤
        ∑ σ₁ : PM 2, inner ℝ (g σ₁) (A_op μ' (g σ₁)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun σ₁ _ => (L7_n6_r1_eq_2_asymmetric μ' h1' (hg_mem σ₁)).1
    have hg_hi : ∑ σ₁ : PM 2, inner ℝ (g σ₁) (A_op μ' (g σ₁)) ≤
        (1 / 4 : ℝ) * v' * ∑ σ₁ : PM 2, ‖g σ₁‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun σ₁ _ => (L7_n6_r1_eq_2_asymmetric μ' h1' (hg_mem σ₁)).2
    change _ ≤ (∑ σ₁ : PM 2, ∑ τ₁ : PM 2, if pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ then
        inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0) ∧ _
    rw [hquad_eq, hodf2]
    change -(v' * ((1 / 12 : ℝ) * 3 * ‖m‖ ^ 2 + (1 / 4 : ℝ) * ∑ σ₁ : PM 2, ‖u σ₁‖ ^ 2)) ≤ _ ∧
      _ ≤ v' * ((1 / 3 : ℝ) * 3 * ‖m‖ ^ 2 + (1 / 6 : ℝ) * ∑ σ₁ : PM 2, ‖u σ₁‖ ^ 2)
    have h1_eq : -(1 / 6 : ℝ) * v' * ‖m‖ ^ 2 * 6 - (1 / 4 : ℝ) * v' * (∑ σ₁ : PM 2, ‖g σ₁‖ ^ 2) =
        -(v' * ((1 / 12 : ℝ) * 3 * ‖m‖ ^ 2 + (1 / 4 : ℝ) * ∑ σ₁ : PM 2, ‖u σ₁‖ ^ 2)) := by
      rw [← hpyth]; ring
    have h2_eq : 6 * ((1 / 4 : ℝ) * v' * ‖m‖ ^ 2) - (-(1 / 6 : ℝ) * v' * ∑ σ₁ : PM 2, ‖g σ₁‖ ^ 2) =
        v' * ((1 / 3 : ℝ) * 3 * ‖m‖ ^ 2 + (1 / 6 : ℝ) * ∑ σ₁ : PM 2, ‖u σ₁‖ ^ 2) := by
      rw [← hpyth]; ring
    constructor
    · linarith only [hm_b.1, hg_hi, h1_eq]
    · linarith only [hm_b.2, hg_lo, h2_eq]
  have hsum_lo := Finset.sum_le_sum (s := ((Finset.univ : Finset (Fin (2 * 8))).powersetCard (2 * 2)).attach)
    (fun S _ => (hslice S).1)
  have hsum_hi := Finset.sum_le_sum (s := ((Finset.univ : Finset (Fin (2 * 8))).powersetCard (2 * 2)).attach)
    (fun S _ => (hslice S).2)
  rw [← hL8, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum_lo
  rw [← hL8, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum_hi
  have hsum_m := sum_meanRestrictSplit_norm_sq (n := 8) (c := 2) (by omega) f
  have hsum_u := norm_sq_restrictSplit_sum (n := 8) (c := 2) f
  have hsum_m_mul : ∀ a : ℝ,
      (∑ S ∈ ((Finset.univ : Finset (Fin (2 * 8))).powersetCard (2 * 2)).attach,
        a * (oddDoubleFact 2 : ℝ) * ‖meanRestrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f‖ ^ 2) =
      a * ((Nat.choose 8 2 : ℝ) * P0Energy 8 2 f) := fun a => by
    rw [← hsum_m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hsum_u_mul : ∀ a : ℝ,
      (∑ S ∈ ((Finset.univ : Finset (Fin (2 * 8))).powersetCard (2 * 2)).attach,
        a * ∑ σ₁ : PM 2, ‖restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁‖ ^ 2) =
      a * ((Nat.choose 8 2 : ℝ) * ‖f‖ ^ 2) := fun a => by
    rw [← hsum_u, Finset.mul_sum]
  rw [hsum_m_mul (1 / 12), hsum_u_mul (1 / 4)] at hsum_lo
  rw [hsum_m_mul (1 / 3), hsum_u_mul (1 / 6)] at hsum_hi
  have hP0_le : P0Energy 8 2 f ≤ (4 / 7 : ℝ) * ‖f‖ ^ 2 := by
    have hL := P0Energy_two_eq_of_L_flip (n := 8) (by omega) f
    have hgap := L10_flip_gap_W_ge_4 (n := 8) (by omega) hf
    rw [hL]
    generalize inner ℝ f (L_flip 8 (by omega) f) = x at hgap ⊢
    generalize ‖f‖ ^ 2 = y at hgap ⊢
    push_cast at hgap ⊢; linarith
  have hv_peel : (partCount μ 2 : ℝ) * (valency 8 μ : ℝ) = 2 * (Nat.choose 8 2 : ℝ) * v' := by
    have hp := valency_peelPart (c := 2) le_rfl μ h2
    have hv2 : valency 2 (singleCyclePart 2 (by omega)) = 2 := by
      rw [show singleCyclePart 2 (by omega) = flipPart 2 le_rfl by
            apply Nat.Partition.ext; simp [singleCyclePart, flipPart],
          valency_flipPart le_rfl]
    rw [hv2] at hp
    have hcast : ((partCount μ 2 * valency 8 μ : ℕ) : ℝ) =
        ((Nat.choose 8 2 * 2 * valency 6 μ' : ℕ) : ℝ) := by exact_mod_cast hp
    push_cast at hcast; linarith
  have hcnt_pos : (0 : ℝ) < (partCount μ 2 : ℝ) := by
    have : 0 < partCount μ 2 := Multiset.count_pos.mpr h2
    exact_mod_cast this
  have hch82 : (Nat.choose 8 2 : ℝ) = 28 := by exact_mod_cast (by decide : Nat.choose 8 2 = 28)
  rw [hch82] at hsum_lo hsum_hi hv_peel
  have hP0_v : v' * P0Energy 8 2 f ≤ v' * ((4 / 7 : ℝ) * ‖f‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hP0_le hv'_nn
  have hnn_f : 0 ≤ v' * ‖f‖ ^ 2 := mul_nonneg hv'_nn (sq_nonneg _)
  rw [abs_le]
  constructor
  · have hstep : -(partCount μ 2 : ℝ) * ((5 / 28 : ℝ) * (valency 8 μ : ℝ) * ‖f‖ ^ 2) ≤
        (partCount μ 2 : ℝ) * inner ℝ f (A_op μ f) := by
      have halg : -(partCount μ 2 : ℝ) * ((5 / 28 : ℝ) * (valency 8 μ : ℝ) * ‖f‖ ^ 2) =
          -(10 : ℝ) * (v' * ‖f‖ ^ 2) := by
        have hmul : (partCount μ 2 : ℝ) * (valency 8 μ : ℝ) * ‖f‖ ^ 2 = 56 * (v' * ‖f‖ ^ 2) := by
          rw [hv_peel]; ring
        linarith only [hmul]
      rw [halg]
      linarith only [hsum_lo, hP0_v, hnn_f]
    exact le_of_mul_le_mul_left (by linarith only [hstep]) hcnt_pos
  · have hstep : (partCount μ 2 : ℝ) * inner ℝ f (A_op μ f) ≤
        (partCount μ 2 : ℝ) * ((5 / 28 : ℝ) * (valency 8 μ : ℝ) * ‖f‖ ^ 2) := by
      have halg : (partCount μ 2 : ℝ) * ((5 / 28 : ℝ) * (valency 8 μ : ℝ) * ‖f‖ ^ 2) =
          (10 : ℝ) * (v' * ‖f‖ ^ 2) := by
        have hmul : (partCount μ 2 : ℝ) * (valency 8 μ : ℝ) * ‖f‖ ^ 2 = 56 * (v' * ‖f‖ ^ 2) := by
          rw [hv_peel]; ring
        linarith only [hmul]
      rw [halg]
      linarith only [hsum_hi, hP0_v, hnn_f]
    exact le_of_mul_le_mul_left hstep hcnt_pos

/-- `c = 3` `L8` bound for `f ∈ W_ge n 4` (`n ≥ 8`):
    if `|⟪v, A_{\hat\mu} v⟫| ≤ B(n - 3) * v_{\hat\mu} * ‖v‖²` on `W_ge (n - 3) 1`, then
    `|⟪f, A_μ f⟫| ≤ (p3 + (1 - p3) / 4) * B(n - 3) * v_μ * ‖f‖²`. -/
lemma L8_c3_bound {n : ℕ} (hn : 8 ≤ n) {μ : Nat.Partition n} (h3 : (3 : ℕ) ∈ μ.parts)
    (hIH : ∀ v : PMVec (n - 3), v ∈ W_ge (n - 3) 1 →
      |inner ℝ v (A_op (peelPart μ h3) v)| ≤ B_val (n - 3) * (valency (n - 3) (peelPart μ h3) : ℝ) * ‖v‖ ^ 2)
    {f : PMVec n} (hf : f ∈ W_ge n 4) :
    let p3 : ℝ := (((n : ℝ) - 3) * ((n : ℝ) - 5)) / (((n : ℝ) - 1) * ((n : ℝ) - 2))
    |inner ℝ f (A_op μ f)| ≤ (p3 + (1 - p3) / 4) * B_val (n - 3) * (valency n μ : ℝ) * ‖f‖ ^ 2 := by
  dsimp only
  have hL8 := L8_subset_avg_bilinear (c := 3) (by omega) μ h3 f f
  set μ' := peelPart μ h3
  set v' : ℝ := (valency (n - 3) μ' : ℝ)
  set v3 : ℝ := (valency 3 (singleCyclePart 3 (by omega)) : ℝ)
  have hv3_eq : v3 = 8 := by dsimp only [v3]; exact_mod_cast valency_singleCycle_three
  have hv'_nn : 0 ≤ v' := Nat.cast_nonneg _
  have hB_nn : 0 ≤ B_val (n - 3) := le_of_lt (B_val_pos (by omega))
  have hslice : ∀ S : { S : Finset (Fin (2 * n)) // S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * 3) },
      |∑ σ₁ : PM 3, ∑ τ₁ : PM 3,
        if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then
          inner ℝ (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁)
            (A_op μ' (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f τ₁))
        else 0| ≤
      v3 * B_val (n - 3) * v' *
        ((3 / 4 : ℝ) * (oddDoubleFact 3 : ℝ) * ‖meanRestrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f‖ ^ 2 +
         (1 / 4 : ℝ) * ∑ σ₁ : PM 3, ‖restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁‖ ^ 2) := by
    intro S
    have hS := (Finset.mem_powersetCard.mp S.prop).2
    let u : PM 3 → PMVec (n - 3) := restrictSplit S.val hS f
    let m : PMVec (n - 3) := meanRestrictSplit S.val hS f
    let g : PM 3 → PMVec (n - 3) := fun σ₁ => u σ₁ - m
    have hu_mem : ∀ σ₁ : PM 3, u σ₁ ∈ W_ge (n - 3) 1 := fun σ₁ =>
      L8_restrictSplit_mem_W_ge S.val hS (by omega) hf σ₁
    have hm_mem : m ∈ W_ge (n - 3) 1 := Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ₁ _ => hu_mem σ₁)
    have hg_mem : ∀ σ₁ : PM 3, g σ₁ ∈ W_ge (n - 3) 1 := fun σ₁ => Submodule.sub_mem _ (hu_mem σ₁) hm_mem
    have hcard3 : (Finset.univ : Finset (PM 3)).card = oddDoubleFact 3 := by
      rw [Finset.card_univ, card_PM]
    have hodf3_pos : (0 : ℝ) < (oddDoubleFact 3 : ℝ) := by exact_mod_cast oddDoubleFact_pos 3
    have hsum_u : ∑ σ₁ : PM 3, u σ₁ = (oddDoubleFact 3 : ℝ) • m := by
      simp only [m, meanRestrictSplit, u, smul_smul]
      rw [mul_inv_cancel₀ (ne_of_gt hodf3_pos), one_smul]
    have hsum_g : ∑ σ₁ : PM 3, g σ₁ = 0 := by
      simp only [g, Finset.sum_sub_distrib, hsum_u, Finset.sum_const, hcard3,
                 ← Nat.cast_smul_eq_nsmul ℝ, sub_self]
    have hpyth : ∑ σ₁ : PM 3, ‖g σ₁‖ ^ 2 + (oddDoubleFact 3 : ℝ) * ‖m‖ ^ 2 = ∑ σ₁ : PM 3, ‖u σ₁‖ ^ 2 := by
      have hstep : ∀ σ₁ : PM 3, ‖u σ₁‖ ^ 2 = ‖g σ₁‖ ^ 2 + 2 * inner ℝ (g σ₁) m + ‖m‖ ^ 2 := fun σ₁ => by
        have heq : u σ₁ = g σ₁ + m := by simp [g]
        rw [heq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_comm m (g σ₁), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum_g, inner_zero_left,
               mul_zero, add_zero, Finset.sum_const, hcard3, nsmul_eq_mul]
    have hdeg3 : ∀ σ₁ : PM 3,
        (Finset.univ.filter (fun τ₁ : PM 3 => pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁)).card =
          valency 3 (singleCyclePart 3 (by omega)) :=
      fun σ₁ => card_filter_pmRel (singleCyclePart 3 (by omega)) σ₁
    have hquad_eq :
        (∑ σ₁ : PM 3, ∑ τ₁ : PM 3,
          if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0) =
        v3 * (oddDoubleFact 3 : ℝ) * inner ℝ m (A_op μ' m) +
        ∑ σ₁ : PM 3, ∑ τ₁ : PM 3,
          if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then inner ℝ (g σ₁) (A_op μ' (g τ₁)) else 0 := by
      have hexp : ∀ σ₁ τ₁ : PM 3,
          inner ℝ (u σ₁) (A_op μ' (u τ₁)) =
            inner ℝ m (A_op μ' m) + inner ℝ m (A_op μ' (g τ₁)) +
            inner ℝ (g σ₁) (A_op μ' m) + inner ℝ (g σ₁) (A_op μ' (g τ₁)) := fun σ₁ τ₁ => by
        have h1 : u σ₁ = g σ₁ + m := by simp [g]
        have h2 : u τ₁ = g τ₁ + m := by simp [g]
        rw [h1, h2, map_add, inner_add_left, inner_add_right, inner_add_right]; ring
      have hite : ∀ σ₁ τ₁ : PM 3,
          (if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0) =
          (if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then inner ℝ m (A_op μ' m) else 0) +
          (if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then inner ℝ m (A_op μ' (g τ₁)) else 0) +
          (if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then inner ℝ (g σ₁) (A_op μ' m) else 0) +
          (if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then inner ℝ (g σ₁) (A_op μ' (g τ₁)) else 0) :=
        fun σ₁ τ₁ => by split_ifs <;> simp [hexp]
      simp_rw [hite, Finset.sum_add_distrib]
      have hmm : (∑ σ₁ : PM 3, ∑ τ₁ : PM 3,
          if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then inner ℝ m (A_op μ' m) else 0) =
          v3 * (oddDoubleFact 3 : ℝ) * inner ℝ m (A_op μ' m) := by
        have hrow : ∀ σ₁ : PM 3, (∑ τ₁ : PM 3,
            if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then inner ℝ m (A_op μ' m) else 0) =
            v3 * inner ℝ m (A_op μ' m) := fun σ₁ => by
          rw [← Finset.sum_filter, Finset.sum_const, hdeg3 σ₁, nsmul_eq_mul]
        simp_rw [hrow, Finset.sum_const, hcard3, nsmul_eq_mul]; ring
      have hgm : (∑ σ₁ : PM 3, ∑ τ₁ : PM 3,
          if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then inner ℝ (g σ₁) (A_op μ' m) else 0) = 0 := by
        have hrow : ∀ σ₁ : PM 3, (∑ τ₁ : PM 3,
            if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then inner ℝ (g σ₁) (A_op μ' m) else 0) =
            v3 * inner ℝ (g σ₁) (A_op μ' m) := fun σ₁ => by
          rw [← Finset.sum_filter, Finset.sum_const, hdeg3 σ₁, nsmul_eq_mul]
        simp_rw [hrow, ← Finset.mul_sum, ← sum_inner, hsum_g, inner_zero_left, mul_zero]
      have hmg : (∑ σ₁ : PM 3, ∑ τ₁ : PM 3,
          if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then inner ℝ m (A_op μ' (g τ₁)) else 0) = 0 := by
        rw [Finset.sum_comm]
        have hrow : ∀ τ₁ : PM 3, (∑ σ₁ : PM 3,
            if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then inner ℝ m (A_op μ' (g τ₁)) else 0) =
            v3 * inner ℝ m (A_op μ' (g τ₁)) := fun τ₁ => by
          have hsym_rel : ∀ σ₁ : PM 3, pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ ↔
              pmRel (singleCyclePart 3 (by omega)) τ₁ σ₁ := fun σ₁ => pmRel_symm _ σ₁ τ₁
          simp_rw [hsym_rel, ← Finset.sum_filter, Finset.sum_const, hdeg3 τ₁, nsmul_eq_mul]
          rfl
        simp_rw [hrow, ← Finset.mul_sum, ← inner_sum, ← map_sum, hsum_g, map_zero, inner_zero_right, mul_zero]
      rw [hmm, hmg, hgm]; ring
    change |∑ σ₁ : PM 3, ∑ τ₁ : PM 3, if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then
        inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0| ≤ _
    rw [hquad_eq]
    have hm_le := hIH m hm_mem
    have hg_le : |∑ σ₁ : PM 3, ∑ τ₁ : PM 3,
        if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then inner ℝ (g σ₁) (A_op μ' (g τ₁)) else 0| ≤
        ((1 / 4 : ℝ) * v3) * (B_val (n - 3) * v') * ∑ σ₁ : PM 3, ‖g σ₁‖ ^ 2 := by
      refine tensor_symm_abs_bound (singleCyclePart 3 (by omega)) μ' (W_ge (n - 3) 1)
        (fun v hv => A_op_mapsTo_W_ge (by omega) μ' hv)
        (by rw [hv3_eq]; norm_num) (mul_nonneg hB_nn hv'_nn)
        (fun w hw => by
          have h5 := L5_singleCycle_abs_Wge1 (m := 3) (by omega) hw
          have h4 : (1 / (2 * (((3 : ℕ) : ℝ) - 1))) = (1 / 4 : ℝ) := by norm_num
          rw [h4] at h5; exact h5)
        hIH g hsum_g hg_mem
    have htri := abs_add_le (v3 * (oddDoubleFact 3 : ℝ) * inner ℝ m (A_op μ' m))
      (∑ σ₁ : PM 3, ∑ τ₁ : PM 3,
        if pmRel (singleCyclePart 3 (by omega)) σ₁ τ₁ then inner ℝ (g σ₁) (A_op μ' (g τ₁)) else 0)
    have hv3_nn : 0 ≤ v3 := Nat.cast_nonneg _
    rw [abs_mul, abs_of_nonneg (mul_nonneg hv3_nn (le_of_lt hodf3_pos))] at htri
    have h1 := mul_le_mul_of_nonneg_left hm_le (mul_nonneg hv3_nn (le_of_lt hodf3_pos))
    have halg : v3 * (oddDoubleFact 3 : ℝ) * (B_val (n - 3) * v' * ‖m‖ ^ 2) +
        (1 / 4 : ℝ) * v3 * (B_val (n - 3) * v') * ∑ σ₁ : PM 3, ‖g σ₁‖ ^ 2 =
        v3 * B_val (n - 3) * v' *
          ((3 / 4 : ℝ) * (oddDoubleFact 3 : ℝ) * ‖m‖ ^ 2 + (1 / 4 : ℝ) * ∑ σ₁ : PM 3, ‖u σ₁‖ ^ 2) := by
      rw [← hpyth]; ring
    linarith only [htri, h1, hg_le, halg]
  have hsum_abs : (partCount μ 3 : ℝ) * |inner ℝ f (A_op μ f)| ≤
      v3 * B_val (n - 3) * v' *
        ((3 / 4 : ℝ) * ((Nat.choose n 3 : ℝ) * P0Energy n 3 f) +
         (1 / 4 : ℝ) * ((Nat.choose n 3 : ℝ) * ‖f‖ ^ 2)) := by
    have hcnt_nn : (0 : ℝ) ≤ (partCount μ 3 : ℝ) := Nat.cast_nonneg _
    rw [← abs_of_nonneg hcnt_nn, ← abs_mul, hL8]
    calc
      |∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * 3)).attach, _|
        ≤ ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * 3)).attach, |_| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * 3)).attach,
            v3 * B_val (n - 3) * v' *
              ((3 / 4 : ℝ) * (oddDoubleFact 3 : ℝ) * ‖meanRestrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f‖ ^ 2 +
               (1 / 4 : ℝ) * ∑ σ₁ : PM 3, ‖restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁‖ ^ 2) :=
          Finset.sum_le_sum fun S _ => hslice S
      _ = v3 * B_val (n - 3) * v' *
            ((3 / 4 : ℝ) * ((Nat.choose n 3 : ℝ) * P0Energy n 3 f) +
             (1 / 4 : ℝ) * ((Nat.choose n 3 : ℝ) * ‖f‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          have hm3 := sum_meanRestrictSplit_norm_sq (n := n) (c := 3) (by omega) f
          have hu3 := norm_sq_restrictSplit_sum (n := n) (c := 3) f
          congr 1; congr 1
          · rw [← hm3, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          · rw [← hu3, Finset.mul_sum]
  have hP0_le : P0Energy n 3 f ≤
      (((n : ℝ) - 3) * ((n : ℝ) - 5)) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) * ‖f‖ ^ 2 := by
    have hL9 := L9_cubic_decay (n := n) (m := 3) (by omega) (by omega) (by omega) hf
    have hnR : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have heq : (((n : ℝ) - ((3 : ℕ) : ℝ)) * ((n : ℝ) - ((3 : ℕ) : ℝ) - 1) * ((n : ℝ) - ((3 : ℕ) : ℝ) - 2)) /
        (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4)) =
        (((n : ℝ) - 3) * ((n : ℝ) - 5)) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      push_cast
      have h4 : (n : ℝ) - 4 ≠ 0 := by linarith
      have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
      field_simp [h1, h2, h4]; ring
    rw [heq] at hL9; exact hL9
  have hv_peel : (partCount μ 3 : ℝ) * (valency n μ : ℝ) = (Nat.choose n 3 : ℝ) * v3 * v' := by
    have hp := valency_peelPart (c := 3) (by omega) μ h3
    have hcast : ((partCount μ 3 * valency n μ : ℕ) : ℝ) =
        ((Nat.choose n 3 * valency 3 (singleCyclePart 3 (by omega)) * valency (n - 3) μ' : ℕ) : ℝ) := by
      exact_mod_cast hp
    push_cast at hcast; linarith
  have hcnt_pos : (0 : ℝ) < (partCount μ 3 : ℝ) := by
    have : 0 < partCount μ 3 := Multiset.count_pos.mpr h3
    exact_mod_cast this
  have hfac_nn : 0 ≤ v3 * B_val (n - 3) * v' := by positivity
  have hch_nn : (0 : ℝ) ≤ (Nat.choose n 3 : ℝ) := Nat.cast_nonneg _
  have hrhs_le : v3 * B_val (n - 3) * v' *
      ((3 / 4 : ℝ) * ((Nat.choose n 3 : ℝ) * P0Energy n 3 f) +
       (1 / 4 : ℝ) * ((Nat.choose n 3 : ℝ) * ‖f‖ ^ 2)) ≤
      (partCount μ 3 : ℝ) *
        ((((((n : ℝ) - 3) * ((n : ℝ) - 5)) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) +
          (1 - (((n : ℝ) - 3) * ((n : ℝ) - 5)) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) / 4) *
          B_val (n - 3) * (valency n μ : ℝ) * ‖f‖ ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP0_le hch_nn)
      (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have h2' := mul_le_mul_of_nonneg_left
      (add_le_add h1 (le_refl ((1 / 4 : ℝ) * ((Nat.choose n 3 : ℝ) * ‖f‖ ^ 2)))) hfac_nn
    have halg : v3 * B_val (n - 3) * v' *
        ((3 / 4 : ℝ) * ((Nat.choose n 3 : ℝ) * ((((n : ℝ) - 3) * ((n : ℝ) - 5)) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) * ‖f‖ ^ 2)) +
         (1 / 4 : ℝ) * ((Nat.choose n 3 : ℝ) * ‖f‖ ^ 2)) =
      ((Nat.choose n 3 : ℝ) * v3 * v') *
        ((((((n : ℝ) - 3) * ((n : ℝ) - 5)) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) +
          (1 - (((n : ℝ) - 3) * ((n : ℝ) - 5)) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) / 4) *
          B_val (n - 3) * ‖f‖ ^ 2)) := by ring
    rw [halg, ← hv_peel] at h2'
    linarith
  exact le_of_mul_le_mul_left (le_trans hsum_abs hrhs_le) hcnt_pos

/-- Per-slice 4-way orthogonal tensor bound for `L8_c_ge_4_bound` (split out for fast compilation). -/
private lemma L8_c_ge_4_slice_bound {n c : ℕ} (hn : 10 ≤ n) (hc4 : 4 ≤ c) (h2c : 2 * c ≤ n - 2)
    {μ : Nat.Partition n} (hc : c ∈ μ.parts)
    (hIH : ∀ v : PMVec (n - c), v ∈ W_ge (n - c) 1 →
      |inner ℝ v (A_op (peelPart μ hc) v)| ≤
        B_val (n - c) * (valency (n - c) (peelPart μ hc) : ℝ) * ‖v‖ ^ 2)
    (f : PMVec n) (S : Finset (Fin (2 * n))) (hS : S.card = 2 * c) :
    let μ' := peelPart μ hc
    let μc := singleCyclePart c (by omega)
    let v' : ℝ := (valency (n - c) μ' : ℝ)
    let vc : ℝ := (valency c μc : ℝ)
    let α : ℝ := 1 / (2 * ((c : ℝ) - 1))
    let Bnc : ℝ := B_val (n - c)
    |∑ σ₁ : PM c, ∑ τ₁ : PM c,
      if pmRel μc σ₁ τ₁ then
        inner ℝ (restrictSplit S hS f σ₁) (A_op μ' (restrictSplit S hS f τ₁))
      else 0| ≤
    vc * v' *
      (((oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ))⁻¹ *
          (T_adj n c f ⟨S, hS⟩) ^ 2 +
       α * ((oddDoubleFact (n - c) : ℝ) * ‖meanRestrictSplitLeft S hS f‖ ^ 2) +
       Bnc * ((1 - α) * ((oddDoubleFact c : ℝ) * ‖meanRestrictSplit S hS f‖ ^ 2) +
         α * ∑ σ₁ : PM c, ‖restrictSplit S hS f σ₁‖ ^ 2)) := by
  dsimp only
  set μ' := peelPart μ hc
  set μc := singleCyclePart c (by omega)
  set v' : ℝ := (valency (n - c) μ' : ℝ)
  set vc : ℝ := (valency c μc : ℝ)
  set α : ℝ := 1 / (2 * ((c : ℝ) - 1))
  set Bnc : ℝ := B_val (n - c)
  have hcR : (4 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc4
  have hα_pos : 0 < α := div_pos one_pos (by linarith)
  have hα_le1 : α ≤ 1 := by dsimp only [α]; rw [div_le_one (by linarith)]; linarith
  have hB_nn : 0 ≤ Bnc := le_of_lt (B_val_pos (by omega))
  have hv'_nn : 0 ≤ v' := Nat.cast_nonneg _
  have hvc_nn : 0 ≤ vc := Nat.cast_nonneg _
  have hodfc_pos : (0 : ℝ) < (oddDoubleFact c : ℝ) := by exact_mod_cast oddDoubleFact_pos c
  have hodfnc_pos : (0 : ℝ) < (oddDoubleFact (n - c) : ℝ) := by exact_mod_cast oddDoubleFact_pos (n - c)
  have hcard_c : (Finset.univ : Finset (PM c)).card = oddDoubleFact c := by rw [Finset.card_univ, card_PM]
  have hcard_nc : (Finset.univ : Finset (PM (n - c))).card = oddDoubleFact (n - c) := by rw [Finset.card_univ, card_PM]
  have hones_nc_sq : ‖onesPM (n - c)‖ ^ 2 = (oddDoubleFact (n - c) : ℝ) := by rw [norm_sq_PMVec]; simp [hcard_nc]
  have hdeg_c : ∀ σ₁ : PM c, (Finset.univ.filter (fun τ₁ : PM c => pmRel μc σ₁ τ₁)).card = valency c μc :=
    fun σ₁ => card_filter_pmRel μc σ₁
  let u : PM c → PMVec (n - c) := restrictSplit S hS f
  let mR : PMVec (n - c) := meanRestrictSplit S hS f
  let mL : PMVec c := meanRestrictSplitLeft S hS f
  let μ0 : ℝ := ((oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ))⁻¹ *
    ∑ σ₁ : PM c, ∑ σ₂ : PM (n - c), u σ₁ σ₂
  let v0 : PMVec (n - c) := mR - μ0 • onesPM (n - c)
  let w0 : PMVec c := mL - μ0 • onesPM c
  let u00 : PM c → PMVec (n - c) := fun _ => μ0 • onesPM (n - c)
  let u0p : PM c → PMVec (n - c) := fun _ => v0
  let up0 : PM c → PMVec (n - c) := fun σ₁ => w0 σ₁ • onesPM (n - c)
  let upp : PM c → PMVec (n - c) := fun σ₁ => u σ₁ - mR - w0 σ₁ • onesPM (n - c)
  have hsum_u : ∑ σ₁ : PM c, u σ₁ = (oddDoubleFact c : ℝ) • mR := by
    simp only [mR, meanRestrictSplit, u, smul_smul]
    rw [mul_inv_cancel₀ (ne_of_gt hodfc_pos), one_smul]
  have hsum_mR : ∑ σ₂ : PM (n - c), mR σ₂ = (oddDoubleFact (n - c) : ℝ) * μ0 := by
    have h1 : ∑ σ₂ : PM (n - c), mR σ₂ =
        (oddDoubleFact c : ℝ)⁻¹ * ∑ σ₁ : PM c, ∑ σ₂ : PM (n - c), u σ₁ σ₂ := by
      simp only [mR, meanRestrictSplit, PiLp.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [PiLp_sum_apply]
      rw [Finset.sum_comm]
    rw [h1]; dsimp only [μ0]
    have hne : (oddDoubleFact (n - c) : ℝ) ≠ 0 := ne_of_gt hodfnc_pos
    have hne1 : (oddDoubleFact c : ℝ) ≠ 0 := ne_of_gt hodfc_pos
    field_simp [hne, hne1]
  have hsum_mL : ∑ σ₁ : PM c, mL σ₁ = (oddDoubleFact c : ℝ) * μ0 := by
    have h1 : ∑ σ₁ : PM c, mL σ₁ =
        (oddDoubleFact (n - c) : ℝ)⁻¹ * ∑ σ₁ : PM c, ∑ σ₂ : PM (n - c), u σ₁ σ₂ := by
      simp only [mL, meanRestrictSplitLeft, WithLp.ofLp_toLp, ← Finset.mul_sum]; rfl
    rw [h1]; dsimp only [μ0]
    have hne : (oddDoubleFact (n - c) : ℝ) ≠ 0 := ne_of_gt hodfnc_pos
    have hne1 : (oddDoubleFact c : ℝ) ≠ 0 := ne_of_gt hodfc_pos
    field_simp [hne, hne1]
  have hv0_mem : v0 ∈ W_ge (n - c) 1 := by
    rw [mem_W_ge_one_iff_sum_eq_zero]
    simp only [v0, PiLp.sub_apply, PiLp.smul_apply, onesPM_apply, smul_eq_mul, mul_one,
               Finset.sum_sub_distrib, hsum_mR, Finset.sum_const, hcard_nc, nsmul_eq_mul, sub_self]
  have hw0_mem : w0 ∈ W_ge c 1 := by
    rw [mem_W_ge_one_iff_sum_eq_zero]
    simp only [w0, PiLp.sub_apply, PiLp.smul_apply, onesPM_apply, smul_eq_mul, mul_one,
               Finset.sum_sub_distrib, hsum_mL, Finset.sum_const, hcard_c, nsmul_eq_mul, sub_self]
  have hsum_w0 : ∑ σ₁ : PM c, w0 σ₁ = 0 := (mem_W_ge_one_iff_sum_eq_zero w0).mp hw0_mem
  have hsum_up0 : ∑ σ₁ : PM c, up0 σ₁ = 0 := by
    simp only [up0, ← Finset.sum_smul, hsum_w0, zero_smul]
  have hsum_upp : ∑ σ₁ : PM c, upp σ₁ = 0 := by
    simp only [upp, Finset.sum_sub_distrib, hsum_u, Finset.sum_const, hcard_c,
               ← Nat.cast_smul_eq_nsmul ℝ, sub_self, ← Finset.sum_smul, hsum_w0, zero_smul]
  have hupp_mem : ∀ σ₁ : PM c, upp σ₁ ∈ W_ge (n - c) 1 := fun σ₁ => by
    rw [mem_W_ge_one_iff_sum_eq_zero]
    have hu_row : ∑ σ₂ : PM (n - c), u σ₁ σ₂ = (oddDoubleFact (n - c) : ℝ) * mL σ₁ := by
      change ∑ σ₂ : PM (n - c), u σ₁ σ₂ =
        (oddDoubleFact (n - c) : ℝ) * ((oddDoubleFact (n - c) : ℝ)⁻¹ * ∑ σ₂ : PM (n - c), u σ₁ σ₂)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hodfnc_pos), one_mul]
    simp only [upp, PiLp.sub_apply, PiLp.smul_apply, onesPM_apply, smul_eq_mul, mul_one,
               Finset.sum_sub_distrib, hu_row, hsum_mR, Finset.sum_const, hcard_nc, nsmul_eq_mul]
    have hw_def : w0 σ₁ = mL σ₁ - μ0 := by simp [w0]
    rw [hw_def]; ring
  have hdecomp : ∀ σ₁ : PM c, u σ₁ = (u00 σ₁ + u0p σ₁) + (up0 σ₁ + upp σ₁) := fun σ₁ => by
    simp only [u00, u0p, up0, upp, v0]; abel
  have horth_1_v0 : inner ℝ (onesPM (n - c)) v0 = 0 := by
    rw [inner_onesPM]; exact (mem_W_ge_one_iff_sum_eq_zero v0).mp hv0_mem
  have horth_1_upp : ∀ σ₁ : PM c, inner ℝ (onesPM (n - c)) (upp σ₁) = 0 := fun σ₁ => by
    rw [inner_onesPM]; exact (mem_W_ge_one_iff_sum_eq_zero (upp σ₁)).mp (hupp_mem σ₁)
  have horth_A1_v0 : inner ℝ (onesPM (n - c)) (A_op μ' v0) = 0 := by
    rw [← A_op_isSymmetric μ', A_op_onesPM, real_inner_smul_left, horth_1_v0, mul_zero]
  have horth_A1_upp : ∀ σ₁ : PM c, inner ℝ (onesPM (n - c)) (A_op μ' (upp σ₁)) = 0 := fun σ₁ => by
    rw [← A_op_isSymmetric μ', A_op_onesPM, real_inner_smul_left, horth_1_upp σ₁, mul_zero]
  have hmR_pyth : ‖mR‖ ^ 2 = μ0 ^ 2 * (oddDoubleFact (n - c) : ℝ) + ‖v0‖ ^ 2 := by
    have hm : mR = μ0 • onesPM (n - c) + v0 := by simp [v0]
    rw [hm, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (onesPM (n - c)) v0, horth_1_v0,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hones_nc_sq]; ring
  have hmL_pyth : ‖mL‖ ^ 2 = μ0 ^ 2 * (oddDoubleFact c : ℝ) + ‖w0‖ ^ 2 := by
    have hm : mL = μ0 • onesPM c + w0 := by simp [w0]
    have horth_c : inner ℝ (onesPM c) w0 = 0 := by rw [inner_onesPM]; exact hsum_w0
    have h1c : ‖onesPM c‖ ^ 2 = (oddDoubleFact c : ℝ) := by rw [norm_sq_PMVec]; simp [hcard_c]
    rw [hm, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (onesPM c) w0, horth_c,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h1c]; ring
  let d : PM c → PMVec (n - c) := fun σ₁ => up0 σ₁ + upp σ₁
  have hsum_d : ∑ σ₁ : PM c, d σ₁ = 0 := by
    dsimp only [d]; rw [Finset.sum_add_distrib, hsum_up0, hsum_upp, add_zero]
  have hu_pyth : ∑ σ₁ : PM c, ‖u σ₁‖ ^ 2 =
      (oddDoubleFact c : ℝ) * ‖mR‖ ^ 2 + (oddDoubleFact (n - c) : ℝ) * ‖w0‖ ^ 2 +
      ∑ σ₁ : PM c, ‖upp σ₁‖ ^ 2 := by
    have hstep : ∀ σ₁ : PM c, ‖u σ₁‖ ^ 2 =
        ‖mR‖ ^ 2 + 2 * inner ℝ mR (d σ₁) +
        (w0 σ₁) ^ 2 * (oddDoubleFact (n - c) : ℝ) + ‖upp σ₁‖ ^ 2 := fun σ₁ => by
      have hu1 : u σ₁ = mR + d σ₁ := by
        have := hdecomp σ₁; simp only [u00, u0p, v0] at this; dsimp only [d]; rw [this]; abel
      have hup0_upp : inner ℝ (up0 σ₁) (upp σ₁) = 0 := by
        simp only [up0, real_inner_smul_left, horth_1_upp σ₁, mul_zero]
      have hup0_sq : ‖up0 σ₁‖ ^ 2 = (w0 σ₁) ^ 2 * (oddDoubleFact (n - c) : ℝ) := by
        simp only [up0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hones_nc_sq]
      have hmid : ‖d σ₁‖ ^ 2 = (w0 σ₁) ^ 2 * (oddDoubleFact (n - c) : ℝ) + ‖upp σ₁‖ ^ 2 := by
        dsimp only [d]
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_comm (up0 σ₁) (upp σ₁), hup0_upp, real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq, hup0_sq]; ring
      rw [hu1, norm_add_sq_real, hmid]; ring
    simp_rw [hstep, Finset.sum_add_distrib]
    have hcross : ∑ σ₁ : PM c, 2 * inner ℝ mR (d σ₁) = 0 := by
      rw [← Finset.mul_sum, ← inner_sum, hsum_d, inner_zero_right, mul_zero]
    have hconst : ∑ _σ₁ : PM c, ‖mR‖ ^ 2 = (oddDoubleFact c : ℝ) * ‖mR‖ ^ 2 := by
      rw [Finset.sum_const, hcard_c, nsmul_eq_mul]
    have hw0_sum : ∑ σ₁ : PM c, (w0 σ₁) ^ 2 * (oddDoubleFact (n - c) : ℝ) =
        (oddDoubleFact (n - c) : ℝ) * ‖w0‖ ^ 2 := by
      rw [← Finset.sum_mul, ← norm_sq_PMVec]; ring
    rw [hcross, hconst, hw0_sum]; ring
  have hu_md : ∀ σ₁ : PM c, u σ₁ = mR + d σ₁ := fun σ₁ => by
    have := hdecomp σ₁; simp only [u00, u0p, v0] at this; dsimp only [d]; rw [this]; abel
  have hsplit1 :
      (∑ σ₁ : PM c, ∑ τ₁ : PM c, if pmRel μc σ₁ τ₁ then inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0) =
      vc * (oddDoubleFact c : ℝ) * inner ℝ mR (A_op μ' mR) +
      (∑ σ₁ : PM c, ∑ τ₁ : PM c, if pmRel μc σ₁ τ₁ then inner ℝ (d σ₁) (A_op μ' (d τ₁)) else 0) := by
    have hite : ∀ σ₁ τ₁ : PM c,
        (if pmRel μc σ₁ τ₁ then inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0) =
        (if pmRel μc σ₁ τ₁ then inner ℝ mR (A_op μ' mR) else 0) +
        (if pmRel μc σ₁ τ₁ then inner ℝ mR (A_op μ' (d τ₁)) else 0) +
        (if pmRel μc σ₁ τ₁ then inner ℝ (d σ₁) (A_op μ' mR) else 0) +
        (if pmRel μc σ₁ τ₁ then inner ℝ (d σ₁) (A_op μ' (d τ₁)) else 0) := fun σ₁ τ₁ => by
      split_ifs
      · rw [hu_md σ₁, hu_md τ₁, map_add, inner_add_left, inner_add_right, inner_add_right]; ring
      · ring
    simp_rw [hite, Finset.sum_add_distrib]
    have h1 : (∑ σ₁ : PM c, ∑ τ₁ : PM c, if pmRel μc σ₁ τ₁ then inner ℝ mR (A_op μ' mR) else 0) =
        vc * (oddDoubleFact c : ℝ) * inner ℝ mR (A_op μ' mR) := by
      have hr : ∀ σ₁ : PM c, (∑ τ₁ : PM c, if pmRel μc σ₁ τ₁ then inner ℝ mR (A_op μ' mR) else 0) =
          vc * inner ℝ mR (A_op μ' mR) := fun σ₁ => by
        rw [← Finset.sum_filter, Finset.sum_const, hdeg_c σ₁, nsmul_eq_mul]
      simp_rw [hr, Finset.sum_const, hcard_c, nsmul_eq_mul]; ring
    have h2 : (∑ σ₁ : PM c, ∑ τ₁ : PM c, if pmRel μc σ₁ τ₁ then inner ℝ (d σ₁) (A_op μ' mR) else 0) = 0 := by
      have hr : ∀ σ₁ : PM c, (∑ τ₁ : PM c, if pmRel μc σ₁ τ₁ then inner ℝ (d σ₁) (A_op μ' mR) else 0) =
          vc * inner ℝ (d σ₁) (A_op μ' mR) := fun σ₁ => by
        rw [← Finset.sum_filter, Finset.sum_const, hdeg_c σ₁, nsmul_eq_mul]
      simp_rw [hr, ← Finset.mul_sum, ← sum_inner, hsum_d, inner_zero_left, mul_zero]
    have h3 : (∑ σ₁ : PM c, ∑ τ₁ : PM c, if pmRel μc σ₁ τ₁ then inner ℝ mR (A_op μ' (d τ₁)) else 0) = 0 := by
      rw [Finset.sum_comm]
      have hr : ∀ τ₁ : PM c, (∑ σ₁ : PM c, if pmRel μc σ₁ τ₁ then inner ℝ mR (A_op μ' (d τ₁)) else 0) =
          vc * inner ℝ mR (A_op μ' (d τ₁)) := fun τ₁ => by
        have hsym : ∀ σ₁ : PM c, pmRel μc σ₁ τ₁ ↔ pmRel μc τ₁ σ₁ := fun σ₁ => pmRel_symm μc σ₁ τ₁
        simp_rw [hsym, ← Finset.sum_filter, Finset.sum_const, hdeg_c τ₁, nsmul_eq_mul]; rfl
      simp_rw [hr, ← Finset.mul_sum, ← inner_sum, ← map_sum, hsum_d, map_zero, inner_zero_right, mul_zero]
    rw [h1, h2, h3]; ring
  have hmR_quad : inner ℝ mR (A_op μ' mR) =
      v' * (oddDoubleFact (n - c) : ℝ) * μ0 ^ 2 + inner ℝ v0 (A_op μ' v0) := by
    have hm : mR = μ0 • onesPM (n - c) + v0 := by simp [v0]
    rw [hm, map_add, map_smul, A_op_onesPM, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, horth_A1_v0,
        real_inner_comm (onesPM (n - c)) v0, horth_1_v0, real_inner_self_eq_norm_sq, hones_nc_sq]; ring
  have hd_quad :
      (∑ σ₁ : PM c, ∑ τ₁ : PM c, if pmRel μc σ₁ τ₁ then inner ℝ (d σ₁) (A_op μ' (d τ₁)) else 0) =
      v' * (oddDoubleFact (n - c) : ℝ) * inner ℝ w0 (A_op μc w0) +
      (∑ σ₁ : PM c, ∑ τ₁ : PM c, if pmRel μc σ₁ τ₁ then inner ℝ (upp σ₁) (A_op μ' (upp τ₁)) else 0) := by
    have hterm : ∀ σ₁ τ₁ : PM c,
        inner ℝ (d σ₁) (A_op μ' (d τ₁)) =
          v' * (oddDoubleFact (n - c) : ℝ) * (w0 σ₁ * w0 τ₁) + inner ℝ (upp σ₁) (A_op μ' (upp τ₁)) :=
      fun σ₁ τ₁ => by
        dsimp only [d, up0]
        rw [map_add, map_smul, A_op_onesPM, inner_add_left, inner_add_right, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
            real_inner_smul_right, real_inner_smul_right, horth_A1_upp τ₁,
            real_inner_comm (onesPM (n - c)) (upp σ₁), horth_1_upp σ₁,
            real_inner_self_eq_norm_sq, hones_nc_sq]; ring
    have hite : ∀ σ₁ τ₁ : PM c,
        (if pmRel μc σ₁ τ₁ then inner ℝ (d σ₁) (A_op μ' (d τ₁)) else 0) =
        (if pmRel μc σ₁ τ₁ then v' * (oddDoubleFact (n - c) : ℝ) * (w0 σ₁ * w0 τ₁) else 0) +
        (if pmRel μc σ₁ τ₁ then inner ℝ (upp σ₁) (A_op μ' (upp τ₁)) else 0) := fun σ₁ τ₁ => by
      split_ifs <;> simp [hterm]
    simp_rw [hite, Finset.sum_add_distrib]
    refine congrArg (· + _) ?_
    rw [inner_PMVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₁ _ => ?_
    rw [A_op_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₁ _ => ?_
    split_ifs <;> ring
  have hquad_dec :
      (∑ σ₁ : PM c, ∑ τ₁ : PM c, if pmRel μc σ₁ τ₁ then inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0) =
      vc * v' * ((oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ) * μ0 ^ 2) +
      vc * (oddDoubleFact c : ℝ) * inner ℝ v0 (A_op μ' v0) +
      v' * (oddDoubleFact (n - c) : ℝ) * inner ℝ w0 (A_op μc w0) +
      (∑ σ₁ : PM c, ∑ τ₁ : PM c, if pmRel μc σ₁ τ₁ then inner ℝ (upp σ₁) (A_op μ' (upp τ₁)) else 0) := by
    rw [hsplit1, hmR_quad, hd_quad]; ring
  change |∑ σ₁ : PM c, ∑ τ₁ : PM c, if pmRel μc σ₁ τ₁ then inner ℝ (u σ₁) (A_op μ' (u τ₁)) else 0| ≤ _
  rw [hquad_dec]
  have h00_eq : (oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ) * μ0 ^ 2 =
      ((oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ))⁻¹ * (T_adj n c f ⟨S, hS⟩) ^ 2 := by
    dsimp only [μ0]
    rw [sum_restrictSplit_eq_T_adj S hS f]
    have hne : (oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ) ≠ 0 :=
      mul_ne_zero (ne_of_gt hodfc_pos) (ne_of_gt hodfnc_pos)
    field_simp [hne]
  have hb00 : |vc * v' * ((oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ) * μ0 ^ 2)| =
      vc * v' * (((oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ))⁻¹ *
        (T_adj n c f ⟨S, hS⟩) ^ 2) := by
    rw [h00_eq, abs_of_nonneg (by positivity)]
  have hb0p : |vc * (oddDoubleFact c : ℝ) * inner ℝ v0 (A_op μ' v0)| ≤
      vc * v' * (Bnc * ((oddDoubleFact c : ℝ) * ‖v0‖ ^ 2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h := mul_le_mul_of_nonneg_left (hIH v0 hv0_mem) (show 0 ≤ vc * (oddDoubleFact c : ℝ) by positivity)
    linarith
  have hbp0 : |v' * (oddDoubleFact (n - c) : ℝ) * inner ℝ w0 (A_op μc w0)| ≤
      vc * v' * (α * ((oddDoubleFact (n - c) : ℝ) * ‖w0‖ ^ 2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h5 := L5_singleCycle_abs_Wge1 (m := c) (by omega) hw0_mem
    have h := mul_le_mul_of_nonneg_left h5 (show 0 ≤ v' * (oddDoubleFact (n - c) : ℝ) by positivity)
    linarith
  have hbpp : |∑ σ₁ : PM c, ∑ τ₁ : PM c,
      if pmRel μc σ₁ τ₁ then inner ℝ (upp σ₁) (A_op μ' (upp τ₁)) else 0| ≤
      vc * v' * (Bnc * (α * ∑ σ₁ : PM c, ‖upp σ₁‖ ^ 2)) := by
    have h := tensor_symm_abs_bound μc μ' (W_ge (n - c) 1)
      (fun v hv => A_op_mapsTo_W_ge (by omega) μ' hv)
      (mul_nonneg (le_of_lt hα_pos) hvc_nn) (mul_nonneg hB_nn hv'_nn)
      (fun w hw => L5_singleCycle_abs_Wge1 (m := c) (by omega) hw)
      hIH upp hsum_upp hupp_mem
    linarith
  have hv0_le : ‖v0‖ ^ 2 ≤ ‖mR‖ ^ 2 := by
    have : 0 ≤ μ0 ^ 2 * (oddDoubleFact (n - c) : ℝ) := by positivity
    linarith [hmR_pyth]
  have hw0_le : ‖w0‖ ^ 2 ≤ ‖mL‖ ^ 2 := by
    have : 0 ≤ μ0 ^ 2 * (oddDoubleFact c : ℝ) := by positivity
    linarith [hmL_pyth]
  have hcomb_le : (oddDoubleFact c : ℝ) * ‖v0‖ ^ 2 + ∑ σ₁ : PM c, ‖upp σ₁‖ ^ 2 ≤
      ∑ σ₁ : PM c, ‖u σ₁‖ ^ 2 := by
    have h1 : (oddDoubleFact c : ℝ) * ‖v0‖ ^ 2 ≤ (oddDoubleFact c : ℝ) * ‖mR‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hv0_le (le_of_lt hodfc_pos)
    have h2 : 0 ≤ (oddDoubleFact (n - c) : ℝ) * ‖w0‖ ^ 2 := by positivity
    linarith [hu_pyth]
  have htri1 := abs_add_le
    (vc * v' * ((oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ) * μ0 ^ 2) +
     vc * (oddDoubleFact c : ℝ) * inner ℝ v0 (A_op μ' v0) +
     v' * (oddDoubleFact (n - c) : ℝ) * inner ℝ w0 (A_op μc w0))
    (∑ σ₁ : PM c, ∑ τ₁ : PM c, if pmRel μc σ₁ τ₁ then inner ℝ (upp σ₁) (A_op μ' (upp τ₁)) else 0)
  have htri2 := abs_add_le
    (vc * v' * ((oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ) * μ0 ^ 2) +
     vc * (oddDoubleFact c : ℝ) * inner ℝ v0 (A_op μ' v0))
    (v' * (oddDoubleFact (n - c) : ℝ) * inner ℝ w0 (A_op μc w0))
  have htri3 := abs_add_le
    (vc * v' * ((oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ) * μ0 ^ 2))
    (vc * (oddDoubleFact c : ℝ) * inner ℝ v0 (A_op μ' v0))
  have hB_comb : Bnc * ((oddDoubleFact c : ℝ) * ‖v0‖ ^ 2) + Bnc * (α * ∑ σ₁ : PM c, ‖upp σ₁‖ ^ 2) ≤
      Bnc * ((1 - α) * ((oddDoubleFact c : ℝ) * ‖mR‖ ^ 2) + α * ∑ σ₁ : PM c, ‖u σ₁‖ ^ 2) := by
    have h1 : (1 - α) * ((oddDoubleFact c : ℝ) * ‖v0‖ ^ 2) ≤ (1 - α) * ((oddDoubleFact c : ℝ) * ‖mR‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv0_le (le_of_lt hodfc_pos)) (by linarith)
    have h2 : α * ((oddDoubleFact c : ℝ) * ‖v0‖ ^ 2 + ∑ σ₁ : PM c, ‖upp σ₁‖ ^ 2) ≤
        α * ∑ σ₁ : PM c, ‖u σ₁‖ ^ 2 := mul_le_mul_of_nonneg_left hcomb_le (le_of_lt hα_pos)
    have hinner_le : (oddDoubleFact c : ℝ) * ‖v0‖ ^ 2 + α * ∑ σ₁ : PM c, ‖upp σ₁‖ ^ 2 ≤
        (1 - α) * ((oddDoubleFact c : ℝ) * ‖mR‖ ^ 2) + α * ∑ σ₁ : PM c, ‖u σ₁‖ ^ 2 := by linarith
    have hm := mul_le_mul_of_nonneg_left hinner_le hB_nn
    linarith
  have hw_mul : α * ((oddDoubleFact (n - c) : ℝ) * ‖w0‖ ^ 2) ≤
      α * ((oddDoubleFact (n - c) : ℝ) * ‖mL‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw0_le (le_of_lt hodfnc_pos)) (le_of_lt hα_pos)
  have hvc_v'_nn : 0 ≤ vc * v' := mul_nonneg hvc_nn hv'_nn
  have hfinal := mul_le_mul_of_nonneg_left (add_le_add hw_mul hB_comb) hvc_v'_nn
  linarith only [htri1, htri2, htri3, hb00, hb0p, hbp0, hbpp, hfinal]

/-- `c ≥ 4` 4-way orthogonal tensor `L8` bound for `f ∈ W_ge n 4` (`n ≥ 10, 4 ≤ c, 2c ≤ n - 2`):
    using `L9_cubic_decay` (for `c` and `n - c`), `L11_q00_bound`, and `L5_singleCycle_abs_Wge1`. -/
lemma L8_c_ge_4_bound {n c : ℕ} (hn : 10 ≤ n) (hc4 : 4 ≤ c) (h2c : 2 * c ≤ n - 2)
    {μ : Nat.Partition n} (hc : c ∈ μ.parts)
    (hIH : ∀ v : PMVec (n - c), v ∈ W_ge (n - c) 1 →
      |inner ℝ v (A_op (peelPart μ hc) v)| ≤
        B_val (n - c) * (valency (n - c) (peelPart μ hc) : ℝ) * ‖v‖ ^ 2)
    {f : PMVec n} (hf : f ∈ W_ge n 4) :
    let pc : ℝ := (((n : ℝ) - (c : ℝ)) * ((n : ℝ) - (c : ℝ) - 1) * ((n : ℝ) - (c : ℝ) - 2)) /
      (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))
    let pnc : ℝ := ((c : ℝ) * ((c : ℝ) - 1) * ((c : ℝ) - 2)) /
      (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))
    |inner ℝ f (A_op μ f)| ≤
      (108 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) +
        pnc / (2 * ((c : ℝ) - 1)) +
        (pc + (1 - pc) / (2 * ((c : ℝ) - 1))) * B_val (n - c)) *
        (valency n μ : ℝ) * ‖f‖ ^ 2 := by
  dsimp only
  have hL8 := L8_subset_avg_bilinear (c := c) (by omega) μ hc f f
  set μ' := peelPart μ hc
  set μc := singleCyclePart c (by omega)
  set v' : ℝ := (valency (n - c) μ' : ℝ)
  set vc : ℝ := (valency c μc : ℝ)
  set α : ℝ := 1 / (2 * ((c : ℝ) - 1))
  set Bnc : ℝ := B_val (n - c)
  have hcR : (4 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc4
  have hα_pos : 0 < α := div_pos one_pos (by linarith)
  have hα_le1 : α ≤ 1 := by dsimp only [α]; rw [div_le_one (by linarith)]; linarith
  have hB_nn : 0 ≤ Bnc := le_of_lt (B_val_pos (by omega))
  have hv'_nn : 0 ≤ v' := Nat.cast_nonneg _
  have hvc_nn : 0 ≤ vc := Nat.cast_nonneg _
  have hodfc_pos : (0 : ℝ) < (oddDoubleFact c : ℝ) := by exact_mod_cast oddDoubleFact_pos c
  have hodfnc_pos : (0 : ℝ) < (oddDoubleFact (n - c) : ℝ) := by exact_mod_cast oddDoubleFact_pos (n - c)
  -- Sum over all `2c`-subsets `S` using `L8_c_ge_4_slice_bound`
  have hsum_Tadj :
      ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).attach,
        (T_adj n c f ⟨S.val, (Finset.mem_powersetCard.mp S.prop).2⟩) ^ 2 =
      ‖T_adj n c f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_bij (fun S _ => (⟨S.val, (Finset.mem_powersetCard.mp S.prop).2⟩ : SubK n (2 * c)))
      (fun _ _ => Finset.mem_univ _)
      (fun S₁ _ S₂ _ h => Subtype.ext (congrArg (fun K : SubK n (2 * c) => K.1) h))
      (fun K _ => ⟨⟨K.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, K.prop⟩⟩,
        Finset.mem_attach _ _, rfl⟩)
      (fun S _ => by simp [sq])
  have hsum_abs : (partCount μ c : ℝ) * |inner ℝ f (A_op μ f)| ≤
      vc * v' *
        (((oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ))⁻¹ * ‖T_adj n c f‖ ^ 2 +
         α * ((Nat.choose n c : ℝ) * P0Energy n (n - c) f) +
         Bnc * ((1 - α) * ((Nat.choose n c : ℝ) * P0Energy n c f) +
           α * ((Nat.choose n c : ℝ) * ‖f‖ ^ 2))) := by
    have hcnt_nn : (0 : ℝ) ≤ (partCount μ c : ℝ) := Nat.cast_nonneg _
    rw [← abs_of_nonneg hcnt_nn, ← abs_mul, hL8]
    calc
      |∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).attach, _|
        ≤ ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).attach, |_| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).attach,
            vc * v' *
              (((oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ))⁻¹ *
                  (T_adj n c f ⟨S.val, (Finset.mem_powersetCard.mp S.prop).2⟩) ^ 2 +
               α * ((oddDoubleFact (n - c) : ℝ) *
                  ‖meanRestrictSplitLeft S.val (Finset.mem_powersetCard.mp S.prop).2 f‖ ^ 2) +
               Bnc * ((1 - α) * ((oddDoubleFact c : ℝ) *
                  ‖meanRestrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f‖ ^ 2) +
                 α * ∑ σ₁ : PM c, ‖restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁‖ ^ 2)) :=
          Finset.sum_le_sum fun S _ =>
            L8_c_ge_4_slice_bound hn hc4 h2c hc hIH f S.val (Finset.mem_powersetCard.mp S.prop).2
      _ = vc * v' *
            (((oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ))⁻¹ * ‖T_adj n c f‖ ^ 2 +
             α * ((Nat.choose n c : ℝ) * P0Energy n (n - c) f) +
             Bnc * ((1 - α) * ((Nat.choose n c : ℝ) * P0Energy n c f) +
               α * ((Nat.choose n c : ℝ) * ‖f‖ ^ 2))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
          refine congrArg (vc * v' * ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
          · rw [← Finset.mul_sum, hsum_Tadj]
          · rw [← Finset.mul_sum, sum_meanRestrictSplitLeft_norm_sq (by omega) (by omega) f]
          · rw [← Finset.mul_sum, Finset.sum_add_distrib]
            refine congrArg (Bnc * ·) (congrArg₂ (· + ·) ?_ ?_)
            · rw [← Finset.mul_sum, sum_meanRestrictSplit_norm_sq (by omega) f]
            · rw [← Finset.mul_sum, norm_sq_restrictSplit_sum f]
  -- Plug in `L11_q00_bound` and `L9_cubic_decay` (for `c` and `n - c`)
  have hq00 : ((oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ))⁻¹ * ‖T_adj n c f‖ ^ 2 ≤
      (Nat.choose n c : ℝ) * (108 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) * ‖f‖ ^ 2 := by
    have hL11 := L11_q00_bound hn hc4 h2c hf
    rw [nine_div_two_choose_four (by omega)] at hL11
    have hmul := mul_le_mul_of_nonneg_left hL11
      (inv_nonneg.mpr (mul_nonneg (le_of_lt hodfc_pos) (le_of_lt hodfnc_pos)))
    have hcan : ((oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ))⁻¹ *
        ((Nat.choose n c : ℝ) * (oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ) *
          (108 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) * ‖f‖ ^ 2) =
        (Nat.choose n c : ℝ) * (108 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) * ‖f‖ ^ 2 := by
      have hne : (oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ) ≠ 0 :=
        mul_ne_zero (ne_of_gt hodfc_pos) (ne_of_gt hodfnc_pos)
      field_simp [hne]
    linarith only [hmul, hcan]
  have hP0_c := L9_cubic_decay (n := n) (m := c) (by omega) (by omega) (by omega) hf
  have hP0_nc : P0Energy n (n - c) f ≤
      ((c : ℝ) * ((c : ℝ) - 1) * ((c : ℝ) - 2)) / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4)) * ‖f‖ ^ 2 := by
    have hL9 := L9_cubic_decay (n := n) (m := n - c) (by omega) (by omega) (by omega) hf
    rw [Nat.cast_sub (by omega : c ≤ n)] at hL9
    have heq : ((n : ℝ) - ((n : ℝ) - (c : ℝ))) = (c : ℝ) := by ring
    rw [heq] at hL9; exact hL9
  have hv_peel : (partCount μ c : ℝ) * (valency n μ : ℝ) = (Nat.choose n c : ℝ) * vc * v' := by
    have hp := valency_peelPart (c := c) (by omega) μ hc
    have hcast : ((partCount μ c * valency n μ : ℕ) : ℝ) =
        ((Nat.choose n c * valency c μc * valency (n - c) μ' : ℕ) : ℝ) := by exact_mod_cast hp
    push_cast at hcast; linarith
  have hcnt_pos : (0 : ℝ) < (partCount μ c : ℝ) := by
    have : 0 < partCount μ c := Multiset.count_pos.mpr hc
    exact_mod_cast this
  have hch_nn : (0 : ℝ) ≤ (Nat.choose n c : ℝ) := Nat.cast_nonneg _
  have hvc_v'_nn : 0 ≤ vc * v' := mul_nonneg hvc_nn hv'_nn
  have hb_inner :
      ((oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ))⁻¹ * ‖T_adj n c f‖ ^ 2 +
      α * ((Nat.choose n c : ℝ) * P0Energy n (n - c) f) +
      Bnc * ((1 - α) * ((Nat.choose n c : ℝ) * P0Energy n c f) + α * ((Nat.choose n c : ℝ) * ‖f‖ ^ 2)) ≤
      (Nat.choose n c : ℝ) *
        (108 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) +
         (((c : ℝ) * ((c : ℝ) - 1) * ((c : ℝ) - 2)) / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))) /
           (2 * ((c : ℝ) - 1)) +
         ((((n : ℝ) - (c : ℝ)) * ((n : ℝ) - (c : ℝ) - 1) * ((n : ℝ) - (c : ℝ) - 2)) /
            (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4)) +
          (1 - (((n : ℝ) - (c : ℝ)) * ((n : ℝ) - (c : ℝ) - 1) * ((n : ℝ) - (c : ℝ) - 2)) /
            (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))) / (2 * ((c : ℝ) - 1))) * Bnc) * ‖f‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP0_nc hch_nn) (le_of_lt hα_pos)
    have h2 := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP0_c hch_nn) (by linarith : 0 ≤ 1 - α))
        (le_refl (α * ((Nat.choose n c : ℝ) * ‖f‖ ^ 2)))) hB_nn
    have halg :
        (Nat.choose n c : ℝ) * (108 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) * ‖f‖ ^ 2 +
        α * ((Nat.choose n c : ℝ) *
          (((c : ℝ) * ((c : ℝ) - 1) * ((c : ℝ) - 2)) / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4)) * ‖f‖ ^ 2)) +
        Bnc * ((1 - α) * ((Nat.choose n c : ℝ) *
          ((((n : ℝ) - (c : ℝ)) * ((n : ℝ) - (c : ℝ) - 1) * ((n : ℝ) - (c : ℝ) - 2)) /
            (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4)) * ‖f‖ ^ 2)) +
          α * ((Nat.choose n c : ℝ) * ‖f‖ ^ 2)) =
        (Nat.choose n c : ℝ) *
          (108 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) +
           (((c : ℝ) * ((c : ℝ) - 1) * ((c : ℝ) - 2)) / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))) /
             (2 * ((c : ℝ) - 1)) +
           ((((n : ℝ) - (c : ℝ)) * ((n : ℝ) - (c : ℝ) - 1) * ((n : ℝ) - (c : ℝ) - 2)) /
              (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4)) +
            (1 - (((n : ℝ) - (c : ℝ)) * ((n : ℝ) - (c : ℝ) - 1) * ((n : ℝ) - (c : ℝ) - 2)) /
              (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))) / (2 * ((c : ℝ) - 1))) * Bnc) * ‖f‖ ^ 2 := by
      dsimp only [α]; ring
    linarith only [hq00, h1, h2, halg]
  have hmul := mul_le_mul_of_nonneg_left hb_inner hvc_v'_nn
  set X : ℝ :=
    108 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) +
     (((c : ℝ) * ((c : ℝ) - 1) * ((c : ℝ) - 2)) / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))) /
       (2 * ((c : ℝ) - 1)) +
     ((((n : ℝ) - (c : ℝ)) * ((n : ℝ) - (c : ℝ) - 1) * ((n : ℝ) - (c : ℝ) - 2)) /
        (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4)) +
      (1 - (((n : ℝ) - (c : ℝ)) * ((n : ℝ) - (c : ℝ) - 1) * ((n : ℝ) - (c : ℝ) - 2)) /
        (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))) / (2 * ((c : ℝ) - 1))) * Bnc
  have hfin : vc * v' * ((Nat.choose n c : ℝ) * X * ‖f‖ ^ 2) =
      (partCount μ c : ℝ) * (X * (valency n μ : ℝ) * ‖f‖ ^ 2) := by
    have hswap : vc * v' * (Nat.choose n c : ℝ) = (partCount μ c : ℝ) * (valency n μ : ℝ) := by
      rw [hv_peel]; ring
    calc
      vc * v' * ((Nat.choose n c : ℝ) * X * ‖f‖ ^ 2)
        = (vc * v' * (Nat.choose n c : ℝ)) * (X * ‖f‖ ^ 2) := by ring
      _ = ((partCount μ c : ℝ) * (valency n μ : ℝ)) * (X * ‖f‖ ^ 2) := by rw [hswap]
      _ = (partCount μ c : ℝ) * (X * (valency n μ : ℝ) * ‖f‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left (le_trans hsum_abs (hmul.trans_eq hfin)) hcnt_pos

/-! ### 4. Strong Induction (`r_1 = 2`), §6 Absolute-Value Theorem, and Headline Conjecture 1.3 -/

/-- Part selector: for `n ≥ 7` and `μ ⊢ n` with `partCount μ 1 = 2`, either
    `μ = pieceA_part2 n` (`[n - 2, 1, 1]`) or `μ` has a part `c` with `2 ≤ c` and `2c ≤ n - 2`. -/
private lemma exists_part_ge_two_le_half {n : ℕ} (hn : 7 ≤ n) {μ : Nat.Partition n}
    (h1 : partCount μ 1 = 2) :
    μ = pieceA_part2 n (by omega) ∨ ∃ c ∈ μ.parts, 2 ≤ c ∧ 2 * c ≤ n - 2 := by
  let Q : Multiset ℕ := μ.parts.filter (fun x => 2 ≤ x)
  have hsplit : μ.parts = Q + Multiset.replicate 2 1 := by
    ext x
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1
      simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, zero_add]
      exact h1
    · by_cases hx2 : 2 ≤ x
      · simp [hx2, Ne.symm hx1]
      · have hx0 : x = 0 := by omega
        subst hx0
        simp only [show ¬ (2 ≤ 0) by omega, ↓reduceIte, zero_add]
        exact Multiset.count_eq_zero.mpr (fun h0 => Nat.ne_of_gt (μ.parts_pos h0) rfl)
  have hQsum : Q.sum = n - 2 := by
    have hs := μ.parts_sum
    rw [hsplit, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
    omega
  by_cases hQcard : Multiset.card Q ≤ 1
  · left
    have hQne : Q ≠ 0 := fun h0 => by rw [h0, Multiset.sum_zero] at hQsum; omega
    have hQeq1 : Multiset.card Q = 1 := by
      have hpos : 0 < Multiset.card Q := Multiset.card_pos.mpr hQne
      omega
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hQeq1
    have ha_val : a = n - 2 := by rw [ha, Multiset.sum_singleton] at hQsum; exact hQsum
    apply Nat.Partition.ext
    rw [hsplit, ha, ha_val]
    ext z
    simp only [pieceA_part2, Multiset.count_add, Multiset.count_cons, Multiset.count_singleton,
               Multiset.count_replicate]
    split_ifs <;> omega
  · right
    have hQge2 : 2 ≤ Multiset.card Q := by omega
    have hne : Q.toFinset.Nonempty := by
      have hpos : 0 < Multiset.card Q := by omega
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
      exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
    let c := Q.toFinset.min' hne
    have hcQ : c ∈ Q := Multiset.mem_toFinset.mp (Finset.min'_mem _ hne)
    have hc_mem : c ∈ μ.parts := (Multiset.mem_filter.mp hcQ).1
    have hc_ge2 : 2 ≤ c := (Multiset.mem_filter.mp hcQ).2
    have hle_all : ∀ x ∈ Q, c ≤ x := fun x hx => Finset.min'_le _ x (Multiset.mem_toFinset.mpr hx)
    have hsum_ge_aux : ∀ (S : Multiset ℕ), (∀ x ∈ S, c ≤ x) → Multiset.card S * c ≤ S.sum := by
      intro S
      induction S using Multiset.induction with
      | empty => intro _; simp
      | cons a s ih =>
        intro hall
        have ha : c ≤ a := hall a (Multiset.mem_cons_self a s)
        have hs : Multiset.card s * c ≤ s.sum := ih (fun x hx => hall x (Multiset.mem_cons_of_mem hx))
        simp only [Multiset.card_cons, Multiset.sum_cons]
        nlinarith
    have hsum_ge : Multiset.card Q * c ≤ Q.sum := hsum_ge_aux Q hle_all
    exact ⟨c, hc_mem, hc_ge2, by nlinarith⟩

/-- Core strong-induction theorem for `r_1(μ) = 2` (`∀ n ≥ 5`):
    `|⟪f, A_μ f⟫| ≤ C_bound n * v_μ * ‖f‖²` for every `f ∈ W_ge n 2`. -/
theorem r1_eq_2_abs_le_C :
    ∀ (n : ℕ), 5 ≤ n → ∀ (μ : Nat.Partition n), partCount μ 1 = 2 →
      ∀ (f : PMVec n), f ∈ W_ge n 2 →
        |inner ℝ f (A_op μ f)| ≤ C_bound n * (valency n μ : ℝ) * ‖f‖ ^ 2 := by
  intro n
  refine Nat.strong_induction_on n fun n ih hn μ h1 f hf => ?_
  by_cases hn5 : n = 5
  · subst hn5
    have hC5 : C_bound 5 = 1 / 4 := by unfold C_bound; norm_num
    rw [hC5]; exact L7_n5_r1_eq_2_C5 μ h1 hf
  · by_cases hn6 : n = 6
    · subst hn6
      have hC6 : C_bound 6 = 1 / 4 := by unfold C_bound; norm_num
      rw [hC6, abs_le]
      have hb := L7_n6_r1_eq_2_asymmetric μ h1 hf
      have hfac : (0 : ℝ) ≤ (valency 6 μ : ℝ) * ‖f‖ ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      have hlo : -(1 / 4 : ℝ) * ((valency 6 μ : ℝ) * ‖f‖ ^ 2) ≤
          -(1 / 6 : ℝ) * ((valency 6 μ : ℝ) * ‖f‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) hfac
      refine ⟨?_, hb.2⟩
      have h1' : -(1 / 4 * (valency 6 μ : ℝ) * ‖f‖ ^ 2) = -(1 / 4 : ℝ) * ((valency 6 μ : ℝ) * ‖f‖ ^ 2) := by ring
      have h2' : -(1 / 6 : ℝ) * (valency 6 μ : ℝ) * ‖f‖ ^ 2 = -(1 / 6 : ℝ) * ((valency 6 μ : ℝ) * ‖f‖ ^ 2) := by ring
      rw [h1']; exact le_trans hlo (h2'.symm ▸ hb.1)
    · have hn7 : 7 ≤ n := by omega
      have hv_nn : (0 : ℝ) ≤ (valency n μ : ℝ) := Nat.cast_nonneg _
      have hW2 : ∀ u : PMVec n, u ∈ W_layer n 2 →
          -(C_bound n * (valency n μ : ℝ)) * ‖u‖ ^ 2 ≤ inner ℝ u (A_op μ u) ∧
          inner ℝ u (A_op μ u) ≤ (C_bound n * (valency n μ : ℝ)) * ‖u‖ ^ 2 := fun u hu => by
        have hb := L7_W2_bounds (by omega) μ hu
        have hC := W2_r1_eq_2_abs_le_C hn7 h1
        have hmin : -C_bound n ≤ min (omegaW2_2 n μ) (omegaW2_11 n μ) :=
          le_min (abs_le.mp hC.1).1 (abs_le.mp hC.2).1
        have hmax : max (omegaW2_2 n μ) (omegaW2_11 n μ) ≤ C_bound n :=
          max_le (abs_le.mp hC.1).2 (abs_le.mp hC.2).2
        have hfac : 0 ≤ (valency n μ : ℝ) * ‖u‖ ^ 2 := mul_nonneg hv_nn (sq_nonneg _)
        constructor
        · have h := mul_le_mul_of_nonneg_right hmin hfac; linarith
        · have h := mul_le_mul_of_nonneg_right hmax hfac; linarith
      have hW3 : ∀ u : PMVec n, u ∈ W_layer n 3 →
          -(C_bound n * (valency n μ : ℝ)) * ‖u‖ ^ 2 ≤ inner ℝ u (A_op μ u) ∧
          inner ℝ u (A_op μ u) ≤ (C_bound n * (valency n μ : ℝ)) * ‖u‖ ^ 2 := fun u hu => by
        have hb := L7_W3_bounds (by omega) μ hu
        have hC := W3_r1_eq_2_abs_le_C hn7 h1
        have hmin : -C_bound n ≤ min (omegaW3_3 n μ) (min (omegaW3_21 n μ) (omegaW3_111 n μ)) :=
          le_min (abs_le.mp hC.1).1 (le_min (abs_le.mp hC.2.1).1 (abs_le.mp hC.2.2).1)
        have hmax : max (omegaW3_3 n μ) (max (omegaW3_21 n μ) (omegaW3_111 n μ)) ≤ C_bound n :=
          max_le (abs_le.mp hC.1).2 (max_le (abs_le.mp hC.2.1).2 (abs_le.mp hC.2.2).2)
        have hfac : 0 ≤ (valency n μ : ℝ) * ‖u‖ ^ 2 := mul_nonneg hv_nn (sq_nonneg _)
        constructor
        · have h := mul_le_mul_of_nonneg_right hmin hfac; linarith
        · have h := mul_le_mul_of_nonneg_right hmax hfac; linarith
      have hW4 : ∀ w : PMVec n, w ∈ W_ge n 4 →
          -(C_bound n * (valency n μ : ℝ)) * ‖w‖ ^ 2 ≤ inner ℝ w (A_op μ w) ∧
          inner ℝ w (A_op μ w) ≤ (C_bound n * (valency n μ : ℝ)) * ‖w‖ ^ 2 := fun w hw => by
        suffices habs : |inner ℝ w (A_op μ w)| ≤ C_bound n * (valency n μ : ℝ) * ‖w‖ ^ 2 by
          rw [abs_le] at habs; exact ⟨by linarith, habs.2⟩
        rcases exists_part_ge_two_le_half hn7 h1 with hμA | ⟨c, hc_mem, hc2, h2c⟩
        · rw [hμA]
          have h5 := L5_pieceA_n_sub_two_abs (n := n) (by omega) (W_ge_anti (by omega) (by omega) hw)
          have hpA := pieceA_bound_le_C hn7
          have hvA_nn : (0 : ℝ) ≤ (valency n (pieceA_part2 n (by omega)) : ℝ) := Nat.cast_nonneg _
          exact le_trans h5 (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpA hvA_nn) (sq_nonneg _))
        · have h1_peel : partCount (peelPart μ hc_mem) 1 = 2 := by
            unfold peelPart partCount
            rw [Multiset.count_erase_of_ne (by omega : (1 : ℕ) ≠ c)]; exact h1
          by_cases hc_eq2 : c = 2
          · subst hc_eq2
            by_cases hn8 : n = 8
            · subst hn8
              have hC8 : C_bound 8 = 5 / 28 := by unfold C_bound; norm_num
              rw [hC8]; exact L8_c2_n8_asym_bound h1 hc_mem hw
            · have hIH2 : ∀ v : PMVec (n - 2), v ∈ W_ge (n - 2) 2 →
                  |inner ℝ v (A_op (peelPart μ hc_mem) v)| ≤
                    C_bound (n - 2) * (valency (n - 2) (peelPart μ hc_mem) : ℝ) * ‖v‖ ^ 2 :=
                fun v hv => ih (n - 2) (by omega) (by omega) (peelPart μ hc_mem) h1_peel v hv
              have hL8 := L8_c2_symm_bound hn7 hc_mem (C_bound_nonneg (by omega)) hIH2 hw
              have hcoeff : ((2 + (1 - 4 * (2 * (n : ℝ) - 7) / ((n : ℝ) * ((n : ℝ) - 1)))) / 3) *
                  C_bound (n - 2) ≤ C_bound n := by
                rcases (show (n = 7 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12) ∨ 13 ≤ n by omega) with hsm | h13
                · exact cert_c2_small hsm
                · rw [C_bound_eq_B_val (by omega), C_bound_eq_B_val (by omega)]
                  exact cert_I1 h13
              exact le_trans hL8 (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcoeff hv_nn) (sq_nonneg _))
          · -- Helper: lift `ih (n - c)` from `W_ge (n - c) 2` to `W_ge (n - c) 1` with envelope `B_val (n - c)`
            have hIH_W1 : ∀ v : PMVec (n - c), v ∈ W_ge (n - c) 1 →
                |inner ℝ v (A_op (peelPart μ hc_mem) v)| ≤
                  B_val (n - c) * (valency (n - c) (peelPart μ hc_mem) : ℝ) * ‖v‖ ^ 2 := fun v hv => by
              have hω : omegaW1 (n - c) (peelPart μ hc_mem) = B_val (n - c) := omegaW1_r1_eq_2 h1_peel
              have hB_pos := B_val_pos (n := n - c) (by omega)
              have hboth := W_ge_one_bounds_of_W_ge_two (n := n - c) (by omega) (peelPart μ hc_mem)
                (-B_val (n - c)) (B_val (n - c)) (by rw [hω]; linarith) (by rw [hω])
                (fun g hg => by
                  have hsub := ih (n - c) (by omega) (by omega) (peelPart μ hc_mem) h1_peel g hg
                  have hCB := C_bound_le_B_val (n := n - c) (by omega)
                  have hv'_nn : (0 : ℝ) ≤ (valency (n - c) (peelPart μ hc_mem) : ℝ) := Nat.cast_nonneg _
                  have hle := le_trans hsub (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hCB hv'_nn) (sq_nonneg _))
                  rw [abs_le] at hle; exact ⟨by linarith, hle.2⟩) hv
              rw [abs_le]; exact ⟨by linarith [hboth.1], hboth.2⟩
            by_cases hc_eq3 : c = 3
            · subst hc_eq3
              have hL8 := L8_c3_bound (by omega) hc_mem hIH_W1 hw
              have hcoeff := cert_c3_le_C (n := n) (by omega)
              exact le_trans hL8 (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcoeff hv_nn) (sq_nonneg _))
            · have hc4 : 4 ≤ c := by omega
              have hL8 := L8_c_ge_4_bound (by omega) hc4 h2c hc_mem hIH_W1 hw
              have hcoeff := cert_c4_le_C (by omega) hc4 h2c
              exact le_trans hL8 (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcoeff hv_nn) (sq_nonneg _))
      have hW34 : ∀ g : PMVec n, g ∈ W_ge n 3 →
          -(C_bound n * (valency n μ : ℝ)) * ‖g‖ ^ 2 ≤ inner ℝ g (A_op μ g) ∧
          inner ℝ g (A_op μ g) ≤ (C_bound n * (valency n μ : ℝ)) * ‖g‖ ^ 2 :=
        fun g hg => W_ge_split_layer_bounds (by omega) μ
          (-(C_bound n * (valency n μ : ℝ))) (C_bound n * (valency n μ : ℝ)) hW3 hW4 hg
      have hW234 := W_ge_split_layer_bounds (by omega) μ
        (-(C_bound n * (valency n μ : ℝ))) (C_bound n * (valency n μ : ℝ)) hW2 hW34 hf
      rw [abs_le]; exact ⟨by linarith [hW234.1], hW234.2⟩

/-- **`Theorem T2` (§6 Absolute-Value Second-Eigenvalue Characterization, GHLM² 2026 §6):**
    For ALL `n ≥ 5`, ALL partitions `μ ⊢ n` with `r_1(μ) ≥ 2`, and every `f ∈ W_ge n 2`,
    `|⟪f, A_μ f⟫| ≤ v_μ * ω^{[n-1, 1]}(μ) * ‖f‖²`. -/
theorem theorem_T2_sec6_abs_value {n : ℕ} (hn : 5 ≤ n) {μ : Nat.Partition n}
    (hr1 : 2 ≤ partCount μ 1) {f : PMVec n} (hf : f ∈ W_ge n 2) :
    |inner ℝ f (A_op μ f)| ≤ (valency n μ : ℝ) * omegaW1 n μ * ‖f‖ ^ 2 := by
  refine L4_reduce_r1_ge_3_to_2 (fun m hm ν h1 g hg => ?_) n hn μ hr1 f hf
  have hC := r1_eq_2_abs_le_C m hm ν h1 g hg
  have hle := C_bound_le_B_val hm
  have hv_nn : (0 : ℝ) ≤ (valency m ν : ℝ) := Nat.cast_nonneg _
  rw [omegaW1_r1_eq_2 h1]
  have hstep := le_trans hC (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle hv_nn) (sq_nonneg _))
  linarith

/-- **`Theorem T2` (Complete Resolution of Conjecture 1.3, GHLM² 2026 §1):**
    For ALL `n ≥ 2`, ALL partitions `μ ⊢ n` satisfying `r_1(μ) ≥ 2` OR
    `(μ = [n - 1, 1] ∧ n ≠ 4)`, and every `f ∈ W_ge n 2`,
    `⟪f, A_μ f⟫ ≤ v_μ * ω^{[n-1, 1]}(μ) * ‖f‖²`
    (with exact attainment on the nonzero `n(2n - 3)`-dimensional eigenspace `W_1^{(n)} = V_{[2n-2,2]}`
    given by `L0_A_op_W1`, `L0_W1_ne_bot`, and `L0_finrank_W1`). -/
theorem theorem_T2_conjecture_1_3 {n : ℕ} (hn : 2 ≤ n) {μ : Nat.Partition n}
    (hμ : 2 ≤ partCount μ 1 ∨ (μ = pieceA_part1 n hn ∧ n ≠ 4))
    {f : PMVec n} (hf : f ∈ W_ge n 2) :
    inner ℝ f (A_op μ f) ≤ (valency n μ : ℝ) * omegaW1 n μ * ‖f‖ ^ 2 := by
  have handle_id : ∀ {m : ℕ} (hm : 2 ≤ m) {g : PMVec m},
      inner ℝ g (A_op (idPart m) g) ≤ (valency m (idPart m) : ℝ) * omegaW1 m (idPart m) * ‖g‖ ^ 2 := by
    intro m hm g
    have hv : (valency m (idPart m) : ℝ) = 1 := by exact_mod_cast valency_idPart m
    have hω : omegaW1 m (idPart m) = 1 := by
      unfold omegaW1
      have hcnt : partCount (idPart m) 1 = m := by unfold partCount idPart; simp
      rw [hcnt]
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h0 : (m : ℝ) ≠ 0 := by linarith
      have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
      field_simp [h0, h1]; ring
    rw [A_op_idPart, real_inner_self_eq_norm_sq, hv, hω]; linarith
  have handle_flip : ∀ {m : ℕ} (hm : 3 ≤ m) {g : PMVec m}, g ∈ W_ge m 2 →
      inner ℝ g (A_op (flipPart m (by omega)) g) ≤
        (valency m (flipPart m (by omega)) : ℝ) * omegaW1 m (flipPart m (by omega)) * ‖g‖ ^ 2 := by
    intro m hm g hg
    have hgap := (L1_flip_gap_Wge1 m (by omega) g).1 (W_ge_anti (by omega) (by omega) hg)
    simp only [L_flip, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
               inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hgap
    have hv : (valency m (flipPart m (by omega)) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      have h := valency_flipPart (n := m) (by omega)
      have hc : ((valency m (flipPart m (by omega)) : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at hc; exact hc
    have hω : (valency m (flipPart m (by omega)) : ℝ) * omegaW1 m (flipPart m (by omega)) =
        (valency m (flipPart m (by omega)) : ℝ) - (2 * (m : ℝ) - 1) := by
      unfold omegaW1
      rw [partCount_flipPart_one (by omega), hv]
      rw [Nat.cast_sub (by omega : 2 ≤ m)]
      have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h0 : (m : ℝ) ≠ 0 := by linarith
      have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
      push_cast; field_simp [h0, h1]; ring
    rw [hω]; linarith
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | hn5
  · -- `n = 2`: `W_ge 2 2 = (W_le 2 1)ᗮ = ⊤ᗮ = ⊥`, so `f = 0`
    have hf0 : f = 0 := by
      have htop : W_le 2 1 = ⊤ := W_le_top (n := 2) (by omega)
      have hmem : f ∈ (⊤ : Submodule ℝ (PMVec 2))ᗮ := by simpa [W_ge, htop] using hf
      rw [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    subst hf0; simp
  · -- `n = 3`: either `μ = idPart 3` (`r_1 = 3`) or `μ = [2, 1] = flipPart 3`
    rcases hμ with hr1 | ⟨rfl, _⟩
    · have hne2 := partCount_one_ne_sub_one (n := 3) (by omega) μ
      have hle3 := partCount_one_le μ
      have hr3 : partCount μ 1 = 3 := by omega
      have hμ_id : μ = idPart 3 := by
        apply Nat.Partition.ext
        have hle : Multiset.replicate 3 1 ≤ μ.parts :=
          Multiset.le_iff_count.mpr fun a => by
            rw [Multiset.count_replicate]
            split_ifs with ha
            · subst ha; exact le_of_eq hr3.symm
            · exact Nat.zero_le _
        obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hle
        have hsum := μ.parts_sum
        rw [hR, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
        have hR0 : R = 0 := by
          by_contra hne
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
          have hxpos : 0 < x := μ.parts_pos (by rw [hR]; exact Multiset.mem_add.mpr (Or.inr hx))
          have hle_s : x ≤ R.sum := Multiset.le_sum_of_mem hx
          omega
        rw [hR, hR0, add_zero]; rfl
      subst hμ_id; exact handle_id (by omega)
    · have hEq : pieceA_part1 3 (by omega) = flipPart 3 (by omega) := by
        apply Nat.Partition.ext; simp [pieceA_part1, flipPart]
      rw [hEq]; exact handle_flip (by omega) hf
  · -- `n = 4`: `n ≠ 4` rules out `[3, 1]`, leaving `μ = idPart 4` (`r_1 = 4`) or `μ = [2, 1, 1] = flipPart 4` (`r_1 = 2`)
    rcases hμ with hr1 | ⟨_, hne4⟩
    · have hne3 := partCount_one_ne_sub_one (n := 4) (by omega) μ
      have hle4 := partCount_one_le μ
      rcases (show partCount μ 1 = 2 ∨ partCount μ 1 = 4 by omega) with hr2 | hr4
      · have hμ_fl : μ = flipPart 4 (by omega) := by
          apply Nat.Partition.ext
          have hle : Multiset.replicate 2 1 ≤ μ.parts :=
            Multiset.le_iff_count.mpr fun a => by
              rw [Multiset.count_replicate]
              split_ifs with ha
              · subst ha; exact le_of_eq hr2.symm
              · exact Nat.zero_le _
          obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hle
          have hsum := μ.parts_sum
          rw [hR, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
          have h1R : 1 ∉ R := fun h1in => by
            have hc := congrArg (Multiset.count 1) hR
            rw [Multiset.count_add, Multiset.count_replicate_self] at hc
            have hpos := Multiset.count_pos.mpr h1in
            change partCount μ 1 = 2 + Multiset.count 1 R at hc; omega
          have hRge2 : ∀ x ∈ R, 2 ≤ x := fun x hx => by
            have hpos := μ.parts_pos (by rw [hR]; exact Multiset.mem_add.mpr (Or.inr hx))
            have hne1 : x ≠ 1 := fun h => h1R (h ▸ hx)
            omega
          have hRne : R ≠ 0 := fun h0 => by rw [h0, Multiset.sum_zero] at hsum; omega
          obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hRne
          have ha2 : 2 ≤ a := hRge2 a ha
          have ha_le : a ≤ R.sum := Multiset.le_sum_of_mem ha
          have ha_eq : a = 2 := by omega
          have hR_eq : R = {2} := by
            obtain ⟨R', hR'⟩ := Multiset.exists_cons_of_mem ha
            rw [hR', ha_eq, Multiset.sum_cons] at hsum
            have hR'0 : R' = 0 := by
              by_contra hne'
              obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne'
              have hb2 : 2 ≤ b := hRge2 b (by rw [hR']; exact Multiset.mem_cons_of_mem hb)
              have hble : b ≤ R'.sum := Multiset.le_sum_of_mem hb
              omega
            rw [hR', ha_eq, hR'0]; rfl
          rw [hR, hR_eq, add_comm]; rfl
        subst hμ_fl; exact handle_flip (by omega) hf
      · have hμ_id : μ = idPart 4 := by
          apply Nat.Partition.ext
          have hle : Multiset.replicate 4 1 ≤ μ.parts :=
            Multiset.le_iff_count.mpr fun a => by
              rw [Multiset.count_replicate]
              split_ifs with ha
              · subst ha; exact le_of_eq hr4.symm
              · exact Nat.zero_le _
          obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hle
          have hsum := μ.parts_sum
          rw [hR, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
          have hR0 : R = 0 := by
            by_contra hne
            obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
            have hxpos : 0 < x := μ.parts_pos (by rw [hR]; exact Multiset.mem_add.mpr (Or.inr hx))
            have hle_s : x ≤ R.sum := Multiset.le_sum_of_mem hx
            omega
          rw [hR, hR0, add_zero]; rfl
        subst hμ_id; exact handle_id (by omega)
    · exact absurd rfl hne4
  · -- `n ≥ 5`: direct from `theorem_T2_sec6_abs_value` (`r_1 ≥ 2`) or `L5_pieceA_n_sub_one_le_omegaW1` (`[n-1, 1]`)
    rcases hμ with hr1 | ⟨rfl, _⟩
    · exact (abs_le.mp (theorem_T2_sec6_abs_value hn5 hr1 hf)).2
    · have h5 := L5_pieceA_n_sub_one_le_omegaW1 hn5 hf
      linarith

end

end PMScheme
