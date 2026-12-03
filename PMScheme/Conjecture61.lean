import PMScheme.Base
import PMScheme.SingleCycle
import PMScheme.Localization
import PMScheme.GarlandAndJohnson

/-!
# Module 5 (`PMScheme.Conjecture61`): Complete Resolution of Conjecture 6.1 (`∀ n ≥ 5`)

Primary source:
- H. Gupta, A. Herman, A. Lacaze-Masmonteil, R. Maleki, K. Meagher,
  *"On the Second Largest Eigenvalue of Certain Graphs in the Perfect Matching Association Scheme"*,
  *Electronic Journal of Combinatorics* **33**(3) (2026), #P3.39 (`DOI: 10.37236/15092`,
  `arXiv:2510.17135v2`), §6 Conjecture 6.1.
- Classical attribution: P. Diaconis & S. Holmes (2002) for the flip-graph spectral gap `2n - 1`;
  I. G. Macdonald (Ch. VII.2) for valencies `v_μ` and `W_1` eigenvalues.

Novel results formalized in this module:
1. `exists_conjPM_pair_of_pmRel`: `S_{2n}`-transitivity on `μ`-adjacent pairs in `PM n`.
2. `L2_preserving_flip_exists`: for every `n ≥ 2` and `μ ≠ idPart n`, every `μ`-edge admits a
   `μ`-preserving flip (`p_{μ,flip}^μ ≥ 1` and `p_{μ,μ}^{flip} ≥ 1`).
3. `L3_laplacian_comparison`: exact 2-step Dirichlet comparison
   `(v_μ / (4 n (n - 1))) * (2n - 1) * ‖f‖² ≤ v_μ ‖f‖² - ⟪f, A_μ f⟫` for all `f ∈ W_ge n 1`.
4. `valency_gt_four_flip`: uniform proof `v_μ > 4 n (n - 1)` for all `n ≥ 6`, `μ ∉ {[1^n], [2,1^{n-2}]}`
   except `(6, [2,2,2])`, and for `n = 5` outside `{[2,2,1], [3,1,1]}`.
5. Zero-enumeration spectral gap proofs for the 3 boundary cases `(6, [2,2,2])`, `(5, [3,1,1])`,
   and `(5, [2,2,1])`.
6. **`theorem_T1_conjecture_6_1`**: complete, strict resolution of Conjecture 6.1 for all `n ≥ 5`
   (sharp: at `n = 4`, `A_{[2,2]}` has `v = 12` and eigenvalue `7`, giving spectral gap `5 < 7`).

Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/

namespace PMScheme

noncomputable section

open Finset BigOperators Equiv.Perm

/-! ### 1. `S_{2n}`-Transitivity on `μ`-Adjacent Pairs, `Lemma L2`, and `Lemma L3` -/

/-- Gluing permutation sending `S` to `T` via `g₁` and `Sᶜ` to `Tᶜ` via `g₂`. -/
private def gluePerm {n c : ℕ} (S T : Finset (Fin (2 * n)))
    (hS : S.card = 2 * c) (hT : T.card = 2 * c)
    (g₁ : Equiv.Perm (Fin (2 * c))) (g₂ : Equiv.Perm (Fin (2 * (n - c)))) :
    Equiv.Perm (Fin (2 * n)) :=
  (Equiv.sumCompl (· ∈ S)).symm.trans
    ((((equivFinOfCard S hS).trans g₁).trans (equivFinOfCard T hT).symm).sumCongr
      (((equivFinComplOfCard S hS).trans g₂).trans (equivFinComplOfCard T hT).symm)) |>.trans
    (Equiv.sumCompl (· ∈ T))

private lemma conjPM_gluePerm_eq {n c : ℕ} (S T : Finset (Fin (2 * n)))
    (hS : S.card = 2 * c) (hT : T.card = 2 * c)
    (g₁ : Equiv.Perm (Fin (2 * c))) (g₂ : Equiv.Perm (Fin (2 * (n - c))))
    (σ : splitPM S) (τ : splitPM T)
    (h1 : conjPM g₁ (splitEquiv S hS σ).1 = (splitEquiv T hT τ).1)
    (h2 : conjPM g₂ (splitEquiv S hS σ).2 = (splitEquiv T hT τ).2) :
    conjPM (gluePerm S T hS hT g₁ g₂) σ.val = τ.val := by
  let g := gluePerm S T hS hT g₁ g₂
  have h1_val : ∀ z : Fin (2 * c),
      g₁ ((splitEquiv S hS σ).1.val (g₁.symm z)) = (splitEquiv T hT τ).1.val z := fun z => by
    have := Equiv.Perm.ext_iff.mp (congrArg Subtype.val h1) z
    simpa [conjPM, FpfInv.congr_val_apply] using this
  have h2_val : ∀ z : Fin (2 * (n - c)),
      g₂ ((splitEquiv S hS σ).2.val (g₂.symm z)) = (splitEquiv T hT τ).2.val z := fun z => by
    have := Equiv.Perm.ext_iff.mp (congrArg Subtype.val h2) z
    simpa [conjPM, FpfInv.congr_val_apply] using this
  apply Subtype.ext; apply Equiv.Perm.ext; intro y
  show g (σ.val.val (g.symm y)) = τ.val.val y
  by_cases hy : y ∈ T
  · have hgy_symm : g.symm y = ((equivFinOfCard S hS).symm (g₁.symm (equivFinOfCard T hT ⟨y, hy⟩))).1 := by
      simp [g, gluePerm, hy]
    set xS : {x : Fin (2 * n) // x ∈ S} := (equivFinOfCard S hS).symm (g₁.symm (equivFinOfCard T hT ⟨y, hy⟩))
    have hσxS : σ.val.val xS.1 ∈ S := σ.prop xS.1 xS.2
    have hg_apply : g (σ.val.val xS.1) =
        ((equivFinOfCard T hT).symm (g₁ (equivFinOfCard S hS ⟨σ.val.val xS.1, hσxS⟩))).1 := by
      simp [g, gluePerm, hσxS]
    rw [hgy_symm, hg_apply]
    have hs1 : (splitEquiv S hS σ).1.val (g₁.symm (equivFinOfCard T hT ⟨y, hy⟩)) =
        equivFinOfCard S hS ⟨σ.val.val xS.1, hσxS⟩ := by
      simp [splitEquiv, FpfInv.congr_val_apply, xS]
    have ht1 : (splitEquiv T hT τ).1.val (equivFinOfCard T hT ⟨y, hy⟩) =
        equivFinOfCard T hT ⟨τ.val.val y, τ.prop y hy⟩ := by
      simp [splitEquiv, FpfInv.congr_val_apply]
    have hstep := h1_val (equivFinOfCard T hT ⟨y, hy⟩)
    rw [hs1, ht1] at hstep
    rw [hstep, Equiv.symm_apply_apply]
  · have hgy_symm : g.symm y = ((equivFinComplOfCard S hS).symm (g₂.symm (equivFinComplOfCard T hT ⟨y, hy⟩))).1 := by
      simp [g, gluePerm, hy]
    set xC : {x : Fin (2 * n) // x ∉ S} := (equivFinComplOfCard S hS).symm (g₂.symm (equivFinComplOfCard T hT ⟨y, hy⟩))
    have hσxC : σ.val.val xC.1 ∉ S := splitPM_apply_not_mem σ xC.2
    have hg_apply : g (σ.val.val xC.1) =
        ((equivFinComplOfCard T hT).symm (g₂ (equivFinComplOfCard S hS ⟨σ.val.val xC.1, hσxC⟩))).1 := by
      simp [g, gluePerm, hσxC]
    rw [hgy_symm, hg_apply]
    have hs2 : (splitEquiv S hS σ).2.val (g₂.symm (equivFinComplOfCard T hT ⟨y, hy⟩)) =
        equivFinComplOfCard S hS ⟨σ.val.val xC.1, hσxC⟩ := by
      simp [splitEquiv, FpfInv.congr_val_apply, xC]
    have ht2 : (splitEquiv T hT τ).2.val (equivFinComplOfCard T hT ⟨y, hy⟩) =
        equivFinComplOfCard T hT ⟨τ.val.val y, splitPM_apply_not_mem τ hy⟩ := by
      simp [splitEquiv, FpfInv.congr_val_apply]
    have hstep := h2_val (equivFinComplOfCard T hT ⟨y, hy⟩)
    rw [hs2, ht2] at hstep
    rw [hstep, Equiv.symm_apply_apply]

/-- Canonical dihedral coordinates `Fin c × Bool ≃ Fin (2 * c)` for any single-cycle pair `(σ₁, σ₂)`. -/
private lemma exists_singleCycle_coords {c : ℕ} (hc : 2 ≤ c) {σ₁ σ₂ : PM c}
    (hrel : pmRel (singleCyclePart c (by omega)) σ₁ σ₂) :
    ∃ φ : Fin c × Bool ≃ Fin (2 * c),
      (∀ j : Fin c, σ₁.val (φ (j, false)) = φ (j, true)) ∧
      (∀ j : Fin c, σ₁.val (φ (j, true)) = φ (j, false)) ∧
      (∀ j : Fin c, σ₂.val (φ (j, false)) = φ (⟨(j.1 + 1) % c, Nat.mod_lt _ (by omega)⟩, true)) ∧
      (∀ j : Fin c, σ₂.val (φ (j, true)) = φ (⟨(j.1 + c - 1) % c, Nat.mod_lt _ (by omega)⟩, false)) := by
  let ρ : Equiv.Perm (Fin (2 * c)) := σ₁.val * σ₂.val
  have hct : ρ.cycleType = {c, c} := by
    simpa [pmRel, doubleGe2_singleCyclePart hc, ρ] using hrel
  have hsupp_univ : ρ.support = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Equiv.Perm.sum_cycleType, hct, Fintype.card_fin]
    change c + c = 2 * c; omega
  let x₀ : Fin (2 * c) := ⟨0, by omega⟩
  have hx₀_supp : x₀ ∈ ρ.support := by rw [hsupp_univ]; exact Finset.mem_univ _
  let γ := ρ.cycleOf x₀
  have hγ_mem : γ ∈ ρ.cycleFactorsFinset :=
    Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx₀_supp
  have hγ_cyc : γ.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hγ_mem).1
  have hγ_card : γ.support.card = c := by
    have hm : γ.support.card ∈ ρ.cycleType := by
      rw [Equiv.Perm.cycleType_def]
      exact Multiset.mem_map.mpr ⟨γ, hγ_mem, rfl⟩
    rw [hct] at hm
    rcases Multiset.mem_cons.mp hm with h | h
    · exact h
    · exact Multiset.mem_singleton.mp h
  have hord : orderOf γ = c := by rw [hγ_cyc.orderOf, hγ_card]
  have hpow_eq : ∀ k : ℕ, (ρ ^ k) x₀ = (γ ^ k) x₀ := fun k =>
    (Equiv.Perm.cycleOf_pow_apply_self ρ x₀ k).symm
  have hpow_c : (ρ ^ c) x₀ = x₀ := by
    have h1 : γ ^ c = 1 := by simpa [hord] using pow_orderOf_eq_one γ
    rw [hpow_eq c, h1, Equiv.Perm.coe_one, id_eq]
  have hpow_mod : ∀ k : ℕ, (ρ ^ k) x₀ = (ρ ^ (k % c)) x₀ := fun k => by
    have hdiv : k = c * (k / c) + k % c := (Nat.div_add_mod k c).symm
    have hmul : ∀ m : ℕ, (ρ ^ (c * m)) x₀ = x₀ := fun m => by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpow_c, ihm]
    conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply]
    rw [show (ρ ^ (c * (k / c))) ((ρ ^ (k % c)) x₀) = (ρ ^ (k % c)) ((ρ ^ (c * (k / c))) x₀) by
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply], hmul]
  have hpow_inj : ∀ j₁ j₂ : Fin c, (ρ ^ j₁.1) x₀ = (ρ ^ j₂.1) x₀ → j₁ = j₂ := by
    have hzero : ∀ k : ℕ, k < c → (ρ ^ k) x₀ = x₀ → k = 0 := fun k hk hfix => by
      have hγfix : (γ ^ k) x₀ = x₀ := by rwa [← hpow_eq]
      have hγ1 : γ ^ k = 1 := by
        apply Equiv.Perm.ext; intro y
        rw [Equiv.Perm.coe_one, id_eq]
        by_cases hy : y ∈ γ.support
        · have hx₀γ : x₀ ∈ γ.support :=
            Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl _ _, hx₀_supp⟩
          obtain ⟨m, rfl⟩ := hγ_cyc.sameCycle (Equiv.Perm.mem_support.mp hx₀γ) (Equiv.Perm.mem_support.mp hy)
          rw [← Equiv.Perm.mul_apply, ← zpow_natCast γ k, ← zpow_add, add_comm, zpow_add,
              Equiv.Perm.mul_apply, zpow_natCast, hγfix]
        · have hfixy : γ y = y := Equiv.Perm.notMem_support.mp hy
          clear hy hγfix hfix hk
          induction k with
          | zero => simp
          | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, ihk, hfixy]
      have hdvd : c ∣ k := by rw [← hord]; exact orderOf_dvd_of_pow_eq_one hγ1
      exact Nat.eq_zero_of_dvd_of_lt hdvd hk
    intro j₁ j₂ heq
    apply Fin.ext
    by_cases hle : j₁.1 ≤ j₂.1
    · have hk : (ρ ^ (j₂.1 - j₁.1)) x₀ = x₀ := by
        have h1 : (ρ ^ j₁.1) ((ρ ^ (j₂.1 - j₁.1)) x₀) = (ρ ^ j₁.1) x₀ := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, heq]
        exact (ρ ^ j₁.1).injective h1
      have h0 := hzero (j₂.1 - j₁.1) (by omega) hk
      omega
    · have hk : (ρ ^ (j₁.1 - j₂.1)) x₀ = x₀ := by
        have h1 : (ρ ^ j₂.1) ((ρ ^ (j₁.1 - j₂.1)) x₀) = (ρ ^ j₂.1) x₀ := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (by omega), ← heq]
        exact (ρ ^ j₂.1).injective h1
      have h0 := hzero (j₁.1 - j₂.1) (by omega) hk
      omega
  have hdih : ∀ k : ℕ, σ₁.val ((ρ ^ k) x₀) = (ρ ^ k)⁻¹ (σ₁.val x₀) := fun k => by
    have hstep : ∀ y, σ₁.val (ρ y) = ρ⁻¹ (σ₁.val y) := fun y => by
      have hinv : ρ⁻¹ = σ₂.val * σ₁.val := by
        simp [ρ, mul_inv_rev, σ₁.inv_eq, σ₂.inv_eq]
      rw [hinv]; simp [ρ, Equiv.Perm.mul_apply, σ₁.apply_apply]
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ', Equiv.Perm.mul_apply, hstep, ihk, ← Equiv.Perm.mul_apply,
          ← mul_inv_rev, ← pow_succ, pow_succ']
  have hdisj : ∀ j₁ j₂ : Fin c, (ρ ^ j₁.1) x₀ ≠ σ₁.val ((ρ ^ j₂.1) x₀) := by
    intro j₁ j₂ heq
    rw [hdih j₂.1] at heq
    have hσx₀ : σ₁.val x₀ = (ρ ^ (j₂.1 + j₁.1)) x₀ := by
      have h1 := congrArg (ρ ^ j₂.1) heq
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, mul_inv_cancel,
          Equiv.Perm.coe_one, id_eq] at h1
      exact h1.symm
    rcases Nat.even_or_odd (j₂.1 + j₁.1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hfix : σ₁.val ((ρ ^ m) x₀) = (ρ ^ m) x₀ := by
        rw [hdih m, hσx₀, hm, pow_add, ← Equiv.Perm.mul_apply, inv_mul_cancel_left]
      exact σ₁.ne_self _ hfix
    · have hfix : σ₂.val ((ρ ^ m) x₀) = (ρ ^ m) x₀ := by
        have hσ2 : σ₂.val = σ₁.val * ρ := by simp [ρ, ← mul_assoc, σ₁.prop.1]
        rw [hσ2, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply ρ, ← pow_succ', hdih (m + 1), hσx₀,
            show j₂.1 + j₁.1 = (m + 1) + m by omega, pow_add ρ (m + 1) m, ← Equiv.Perm.mul_apply,
            inv_mul_cancel_left]
      exact σ₂.ne_self _ hfix
  let f : Fin c × Bool → Fin (2 * c) := fun p =>
    if p.2 then σ₁.val ((ρ ^ p.1.1) x₀) else (ρ ^ p.1.1) x₀
  have hf_inj : Function.Injective f := by
    rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
    cases b₁ <;> cases b₂
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      exact Prod.ext (hpow_inj j₁ j₂ h) rfl
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd h (hdisj j₁ j₂)
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd h.symm (hdisj j₂ j₁)
    · simp only [f, ↓reduceIte] at h
      exact Prod.ext (hpow_inj j₁ j₂ (σ₁.val.injective h)) rfl
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]; ring⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · simp [f]
  · simp [f, σ₁.apply_apply]
  · simp only [Equiv.ofBijective_apply, f, Bool.false_eq_true, ↓reduceIte]
    have hσ2 : σ₂.val = σ₁.val * ρ := by simp [ρ, ← mul_assoc, σ₁.prop.1]
    rw [hσ2, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply ρ, ← pow_succ', hpow_mod (j.1 + 1)]
  · simp only [Equiv.ofBijective_apply, f, Bool.false_eq_true, ↓reduceIte]
    have hinv : σ₂.val (σ₁.val ((ρ ^ j.1) x₀)) = ρ⁻¹ ((ρ ^ j.1) x₀) := by
      have : ρ⁻¹ = σ₂.val * σ₁.val := by simp [ρ, mul_inv_rev, σ₁.inv_eq, σ₂.inv_eq]
      rw [this, Equiv.Perm.mul_apply]
    rw [hinv]
    have hstep : (ρ ^ j.1) x₀ = (ρ ^ (j.1 + c)) x₀ := by
      rw [pow_add, Equiv.Perm.mul_apply, hpow_c]
    conv_lhs =>
      rw [hstep, show j.1 + c = 1 + (j.1 + c - 1) by omega, pow_add, pow_one,
          ← Equiv.Perm.mul_apply, inv_mul_cancel_left, hpow_mod]

private lemma exists_conjPM_pair_singleCycle {c : ℕ} (hc : 2 ≤ c) {σ₁ σ₂ τ₁ τ₂ : PM c}
    (hσ : pmRel (singleCyclePart c (by omega)) σ₁ σ₂)
    (hτ : pmRel (singleCyclePart c (by omega)) τ₁ τ₂) :
    ∃ g : Equiv.Perm (Fin (2 * c)), conjPM g σ₁ = τ₁ ∧ conjPM g σ₂ = τ₂ := by
  obtain ⟨φ, hφ1f, hφ1t, hφ2f, hφ2t⟩ := exists_singleCycle_coords hc hσ
  obtain ⟨ψ, hψ1f, hψ1t, hψ2f, hψ2t⟩ := exists_singleCycle_coords hc hτ
  refine ⟨φ.symm.trans ψ, ?_, ?_⟩
  · apply Subtype.ext; apply Equiv.Perm.ext; intro y
    obtain ⟨⟨j, b⟩, rfl⟩ := ψ.surjective y
    show ψ (φ.symm (σ₁.val (φ (ψ.symm (ψ (j, b)))))) = τ₁.val (ψ (j, b))
    rw [Equiv.symm_apply_apply]
    cases b
    · rw [hφ1f, hψ1f, Equiv.symm_apply_apply]
    · rw [hφ1t, hψ1t, Equiv.symm_apply_apply]
  · apply Subtype.ext; apply Equiv.Perm.ext; intro y
    obtain ⟨⟨j, b⟩, rfl⟩ := ψ.surjective y
    show ψ (φ.symm (σ₂.val (φ (ψ.symm (ψ (j, b)))))) = τ₂.val (ψ (j, b))
    rw [Equiv.symm_apply_apply]
    cases b
    · rw [hφ2f, hψ2f, Equiv.symm_apply_apply]
    · rw [hφ2t, hψ2t, Equiv.symm_apply_apply]

open Classical in
/-- **`S_{2n}`-Transitivity on `μ`-Adjacent Pairs:**
    Any two `μ`-related pairs `(σ₁, σ₂)` and `(τ₁, τ₂)` in `PM n` are conjugate by some `g ∈ S_{2n}`. -/
theorem exists_conjPM_pair_of_pmRel :
    ∀ {n : ℕ} (μ : Nat.Partition n) {σ₁ σ₂ τ₁ τ₂ : PM n},
      pmRel μ σ₁ σ₂ → pmRel μ τ₁ τ₂ →
      ∃ g : Equiv.Perm (Fin (2 * n)), conjPM g σ₁ = τ₁ ∧ conjPM g σ₂ = τ₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro μ σ₁ σ₂ τ₁ τ₂ hσ hτ
    cases n with
    | zero =>
      refine ⟨1, ?_, ?_⟩ <;>
        (apply Subtype.ext; apply Equiv.Perm.ext; intro x; exact Fin.elim0 x)
    | succ m =>
      have hne : μ.parts ≠ 0 := by
        intro h0; have := μ.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
      obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
      have hc_pos : 1 ≤ c := μ.parts_pos hc
      by_cases hc1 : c = 1
      · subst hc1
        have hpos_r1 : 0 < partCount μ 1 := Multiset.count_pos.mpr hc
        have hcardσ := card_shared_edges μ hσ
        have hcardτ := card_shared_edges μ hτ
        obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
          (fun e : PartialMatch (m + 1) 1 => subMatch e.val σ₁.val ∧ subMatch e.val σ₂.val)).card)
        obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
          (fun e : PartialMatch (m + 1) 1 => subMatch e.val τ₁.val ∧ subMatch e.val τ₂.val)).card)
        have he₁σ := (Finset.mem_filter.mp he₁).2
        have he₂τ := (Finset.mem_filter.mp he₂).2
        let S := e₁.val.support
        let T := e₂.val.support
        have hS : S.card = 2 * 1 := e₁.prop.2
        have hT : T.card = 2 * 1 := e₂.prop.2
        have hσ₁S : ∀ x ∈ S, σ₁.val x ∈ S := fun x hx => by
          rw [he₁σ.1 x hx]; exact e₁.apply_mem_support hx
        have hσ₂S : ∀ x ∈ S, σ₂.val x ∈ S := fun x hx => by
          rw [he₁σ.2 x hx]; exact e₁.apply_mem_support hx
        have hτ₁T : ∀ x ∈ T, τ₁.val x ∈ T := fun x hx => by
          rw [he₂τ.1 x hx]; exact e₂.apply_mem_support hx
        have hτ₂T : ∀ x ∈ T, τ₂.val x ∈ T := fun x hx => by
          rw [he₂τ.2 x hx]; exact e₂.apply_mem_support hx
        have hPM1_eq : ∀ α β : PM 1, α = β := fun α β => by
          apply Subtype.ext; apply Equiv.Perm.ext; intro x
          have hα := α.ne_self x; have hβ := β.ne_self x
          have hx : x.1 < 2 := x.2
          have ha : (α.val x).1 < 2 := (α.val x).2
          have hb : (β.val x).1 < 2 := (β.val x).2
          have hα' : (α.val x).1 ≠ x.1 := fun h => hα (Fin.ext h)
          have hβ' : (β.val x).1 ≠ x.1 := fun h => hβ (Fin.ext h)
          exact Fin.ext (by omega)
        have hctσ := cycleType_splitEquiv S hS ⟨σ₁, hσ₁S⟩ ⟨σ₂, hσ₂S⟩
        have hctτ := cycleType_splitEquiv T hT ⟨τ₁, hτ₁T⟩ ⟨τ₂, hτ₂T⟩
        have h1σ : (splitEquiv S hS ⟨σ₁, hσ₁S⟩).1.val * (splitEquiv S hS ⟨σ₂, hσ₂S⟩).1.val = 1 := by
          rw [hPM1_eq (splitEquiv S hS ⟨σ₂, hσ₂S⟩).1 (splitEquiv S hS ⟨σ₁, hσ₁S⟩).1]
          exact (splitEquiv S hS ⟨σ₁, hσ₁S⟩).1.prop.1
        have h1τ : (splitEquiv T hT ⟨τ₁, hτ₁T⟩).1.val * (splitEquiv T hT ⟨τ₂, hτ₂T⟩).1.val = 1 := by
          rw [hPM1_eq (splitEquiv T hT ⟨τ₂, hτ₂T⟩).1 (splitEquiv T hT ⟨τ₁, hτ₁T⟩).1]
          exact (splitEquiv T hT ⟨τ₁, hτ₁T⟩).1.prop.1
        rw [h1σ, Equiv.Perm.cycleType_one, zero_add] at hctσ
        rw [h1τ, Equiv.Perm.cycleType_one, zero_add] at hctτ
        have hrelσ' : pmRel (peelOne μ hc) (splitEquiv S hS ⟨σ₁, hσ₁S⟩).2 (splitEquiv S hS ⟨σ₂, hσ₂S⟩).2 := by
          unfold pmRel; rw [← hctσ, doubleGe2_peelOne μ hc]; exact hσ
        have hrelτ' : pmRel (peelOne μ hc) (splitEquiv T hT ⟨τ₁, hτ₁T⟩).2 (splitEquiv T hT ⟨τ₂, hτ₂T⟩).2 := by
          unfold pmRel; rw [← hctτ, doubleGe2_peelOne μ hc]; exact hτ
        obtain ⟨g₂, hg₂₁, hg₂₂⟩ := ih ((m + 1) - 1) (by omega) (peelOne μ hc) hrelσ' hrelτ'
        refine ⟨gluePerm S T hS hT 1 g₂,
          conjPM_gluePerm_eq S T hS hT 1 g₂ ⟨σ₁, hσ₁S⟩ ⟨τ₁, hτ₁T⟩ (by rw [conjPM_one]; exact hPM1_eq _ _) hg₂₁,
          conjPM_gluePerm_eq S T hS hT 1 g₂ ⟨σ₂, hσ₂S⟩ ⟨τ₂, hτ₂T⟩ (by rw [conjPM_one]; exact hPM1_eq _ _) hg₂₂⟩
      · have hc2 : 2 ≤ c := by omega
        have hpos_rc : 0 < partCount μ c := Multiset.count_pos.mpr hc
        have hcardσ := card_good_subsets_c hc2 μ hσ
        have hcardτ := card_good_subsets_c hc2 μ hτ
        obtain ⟨S, hSmem⟩ := Finset.card_pos.mp (by omega : 0 <
          (((Finset.univ : Finset (Fin (2 * (m + 1)))).powersetCard (2 * c)).filter
            (goodSplitRel c hc2 σ₁ σ₂)).card)
        obtain ⟨T, hTmem⟩ := Finset.card_pos.mp (by omega : 0 <
          (((Finset.univ : Finset (Fin (2 * (m + 1)))).powersetCard (2 * c)).filter
            (goodSplitRel c hc2 τ₁ τ₂)).card)
        obtain ⟨hσ₁S, hσ₂S, hS, hrelS1⟩ := (Finset.mem_filter.mp hSmem).2
        obtain ⟨hτ₁T, hτ₂T, hT, hrelT1⟩ := (Finset.mem_filter.mp hTmem).2
        obtain ⟨g₁, hg₁₁, hg₁₂⟩ := exists_conjPM_pair_singleCycle hc2 hrelS1 hrelT1
        have hctσ := cycleType_splitEquiv S hS ⟨σ₁, hσ₁S⟩ ⟨σ₂, hσ₂S⟩
        have hctτ := cycleType_splitEquiv T hT ⟨τ₁, hτ₁T⟩ ⟨τ₂, hτ₂T⟩
        rw [hσ, doubleGe2_peelPart μ hc hc2] at hctσ
        rw [hτ, doubleGe2_peelPart μ hc hc2] at hctτ
        have h1σ : ((splitEquiv S hS ⟨σ₁, hσ₁S⟩).1.val * (splitEquiv S hS ⟨σ₂, hσ₂S⟩).1.val).cycleType = {c, c} := by
          simpa [pmRel, doubleGe2_singleCyclePart hc2] using hrelS1
        have h1τ : ((splitEquiv T hT ⟨τ₁, hτ₁T⟩).1.val * (splitEquiv T hT ⟨τ₂, hτ₂T⟩).1.val).cycleType = {c, c} := by
          simpa [pmRel, doubleGe2_singleCyclePart hc2] using hrelT1
        rw [h1σ] at hctσ; rw [h1τ] at hctτ
        have hrelσ' : pmRel (peelPart μ hc) (splitEquiv S hS ⟨σ₁, hσ₁S⟩).2 (splitEquiv S hS ⟨σ₂, hσ₂S⟩).2 :=
          (add_left_cancel hctσ).symm
        have hrelτ' : pmRel (peelPart μ hc) (splitEquiv T hT ⟨τ₁, hτ₁T⟩).2 (splitEquiv T hT ⟨τ₂, hτ₂T⟩).2 :=
          (add_left_cancel hctτ).symm
        obtain ⟨g₂, hg₂₁, hg₂₂⟩ := ih ((m + 1) - c) (by omega) (peelPart μ hc) hrelσ' hrelτ'
        refine ⟨gluePerm S T hS hT g₁ g₂,
          conjPM_gluePerm_eq S T hS hT g₁ g₂ ⟨σ₁, hσ₁S⟩ ⟨τ₁, hτ₁T⟩ hg₁₁ hg₂₁,
          conjPM_gluePerm_eq S T hS hT g₁ g₂ ⟨σ₂, hσ₂S⟩ ⟨τ₂, hτ₂T⟩ hg₁₂ hg₂₂⟩

/-- **`Lemma L2` (Existence of a `μ`-Preserving Flip):**
    For all `n ≥ 2`, `μ ≠ idPart n`, and `σ₁ ~_μ σ'`, conjugating `σ₁` by a single edge-swap
    `swap x (σ' x)` (with `σ₁ x ≠ σ' x`) produces `σ₂` with `σ₁ ~_flip σ₂` and `σ₂ ~_μ σ'`. -/
theorem L2_preserving_flip_exists {n : ℕ} (hn : 2 ≤ n) {μ : Nat.Partition n} (hμ : μ ≠ idPart n)
    {σ₁ σ' : PM n} (hrel : pmRel μ σ₁ σ') :
    ∃ σ₂ : PM n, pmRel (flipPart n hn) σ₁ σ₂ ∧ pmRel μ σ₂ σ' := by
  have hne : σ₁ ≠ σ' := by
    intro heq; subst heq
    have hct : doubleGe2 μ = 0 := by
      have := hrel.symm
      rw [σ₁.prop.1, Equiv.Perm.cycleType_one] at this; exact this
    apply hμ; apply Nat.Partition.ext
    have hall1 : ∀ a ∈ μ.parts, a = 1 := fun a ha => by
      by_contra ha1
      have ha2 : 2 ≤ a := by
        have hpos := μ.parts_pos ha; omega
      have hmem : a ∈ doubleGe2 μ := by
        unfold doubleGe2
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_filter.mpr ⟨ha, ha2⟩))
      rw [hct] at hmem; exact Multiset.notMem_zero a hmem
    have hcard : μ.parts.card = n := by
      have h1 := μ.parts_sum
      have h2 : μ.parts = Multiset.replicate μ.parts.card 1 :=
        Multiset.eq_replicate.mpr ⟨rfl, hall1⟩
      rw [h2, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; exact h1
    exact Multiset.eq_replicate.mpr ⟨hcard, hall1⟩
  have hex : ∃ x : Fin (2 * n), σ₁.val x ≠ σ'.val x := by
    by_contra hall; push Not at hall
    exact hne (Subtype.ext (Equiv.Perm.ext hall))
  obtain ⟨x, hx⟩ := hex
  let g : Equiv.Perm (Fin (2 * n)) := Equiv.swap x (σ'.val x)
  let σ₂ : PM n := conjPM g σ₁
  have hg_σ' : conjPM g σ' = σ' := by
    apply Subtype.ext; apply Equiv.Perm.ext; intro y
    show g (σ'.val (g.symm y)) = σ'.val y
    simp only [g, Equiv.symm_swap]
    by_cases hyx : y = x
    · subst hyx; rw [Equiv.swap_apply_left, σ'.apply_apply, Equiv.swap_apply_left]
    · by_cases hyσ : y = σ'.val x
      · subst hyσ; rw [Equiv.swap_apply_right, Equiv.swap_apply_right, σ'.apply_apply]
      · rw [Equiv.swap_apply_of_ne_of_ne hyx hyσ]
        have h1 : σ'.val y ≠ x := fun h => hyσ (by rw [← h, σ'.apply_apply])
        have h2 : σ'.val y ≠ σ'.val x := fun h => hyx (σ'.val.injective h)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hrel2 : pmRel μ σ₂ σ' := by
    rw [← hg_σ']; exact (pmRel_conj μ g σ₁ σ').mpr hrel
  have hflip : pmRel (flipPart n hn) σ₁ σ₂ := by
    rw [pmRel_flip_iff hn]
    have hsupp : (σ₁.val * σ₂.val).support = {x, σ'.val x, σ₁.val x, σ₁.val (σ'.val x)} := by
      have h1 : x ≠ σ'.val x := (σ'.ne_self x).symm
      have h2 : x ≠ σ₁.val x := (σ₁.ne_self x).symm
      have h3 : x ≠ σ₁.val (σ'.val x) := fun h =>
        hx (by have := congrArg σ₁.val h; simpa [σ₁.apply_apply] using this)
      have h4 : σ'.val x ≠ σ₁.val x := hx.symm
      have h5 : σ'.val x ≠ σ₁.val (σ'.val x) := (σ₁.ne_self _).symm
      have h6 : σ₁.val x ≠ σ₁.val (σ'.val x) := fun h => h1 (σ₁.val.injective h)
      ext y
      simp only [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, σ₂, conjPM_val, g, Equiv.Perm.inv_def,
                 Equiv.symm_swap, Finset.mem_insert, Finset.mem_singleton]
      by_cases hy1 : y = x
      · subst hy1; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h3.symm h5.symm, σ₁.apply_apply, h1.symm]
      · by_cases hy2 : y = σ'.val x
        · subst hy2; simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm, σ₁.apply_apply, h1]
        · by_cases hy3 : y = σ₁.val x
          · subst hy3; simp [Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm, σ₁.apply_apply,
                             Equiv.swap_apply_left, h6.symm]
          · by_cases hy4 : y = σ₁.val (σ'.val x)
            · subst hy4; simp [Equiv.swap_apply_of_ne_of_ne h3.symm h5.symm, σ₁.apply_apply,
                               Equiv.swap_apply_right, h6]
            · have hσy1 : σ₁.val y ≠ x := fun h => hy3 (by rw [← h, σ₁.apply_apply])
              have hσy2 : σ₁.val y ≠ σ'.val x := fun h => hy4 (by rw [← h, σ₁.apply_apply])
              simp [hy1, hy2, hy3, hy4, Equiv.swap_apply_of_ne_of_ne hy1 hy2,
                    Equiv.swap_apply_of_ne_of_ne hσy1 hσy2, σ₁.apply_apply]
    have h1 : x ≠ σ'.val x := (σ'.ne_self x).symm
    have h2 : x ≠ σ₁.val x := (σ₁.ne_self x).symm
    have h3 : x ≠ σ₁.val (σ'.val x) := fun h =>
      hx (by have := congrArg σ₁.val h; simpa [σ₁.apply_apply] using this)
    have h4 : σ'.val x ≠ σ₁.val x := hx.symm
    have h5 : σ'.val x ≠ σ₁.val (σ'.val x) := (σ₁.ne_self _).symm
    have h6 : σ₁.val x ≠ σ₁.val (σ'.val x) := fun h => h1 (σ₁.val.injective h)
    rw [hsupp, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h1, h2, h3, h4, h5, h6]
  exact ⟨σ₂, hflip, hrel2⟩

/-- **`Lemma L3` (2-Step Laplacian Comparison):**
    For all `n ≥ 2`, `μ ≠ idPart n`, and `f ∈ W_ge n 1`,
    `(v_μ * (2n - 1)) / (4 * n * (n - 1)) * ‖f‖² ≤ v_μ * ‖f‖² - ⟪f, A_μ f⟫`. -/
theorem L3_laplacian_comparison {n : ℕ} (hn : 2 ≤ n) {μ : Nat.Partition n} (hμ : μ ≠ idPart n)
    {f : PMVec n} (hf : f ∈ W_ge n 1) :
    ((valency n μ : ℝ) * (2 * (n : ℝ) - 1)) / (4 * (n : ℝ) * ((n : ℝ) - 1)) * ‖f‖ ^ 2 ≤
      (valency n μ : ℝ) * ‖f‖ ^ 2 - inner ℝ f (A_op μ f) := by
  let σ₀ := stdPM n
  have hvμ_pos : 0 < valency n μ := valency_pos n μ
  have hvfl_pos : 0 < valency n (flipPart n hn) := valency_pos n (flipPart n hn)
  obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp (by rw [card_filter_pmRel]; exact hvμ_pos :
    0 < (Finset.univ.filter (fun τ : PM n => pmRel μ σ₀ τ)).card)
  have hτ₀_rel : pmRel μ σ₀ τ₀ := (Finset.mem_filter.mp hτ₀).2
  obtain ⟨φ₀, hφ₀⟩ := Finset.card_pos.mp (by rw [card_filter_pmRel]; exact hvfl_pos :
    0 < (Finset.univ.filter (fun τ : PM n => pmRel (flipPart n hn) σ₀ τ)).card)
  have hφ₀_rel : pmRel (flipPart n hn) σ₀ φ₀ := (Finset.mem_filter.mp hφ₀).2
  let p_mu_fl : ℕ := (Finset.univ.filter (fun σ₂ : PM n => pmRel (flipPart n hn) σ₀ σ₂ ∧ pmRel μ σ₂ τ₀)).card
  let p_fl_mu : ℕ := (Finset.univ.filter (fun σ' : PM n => pmRel μ σ₀ σ' ∧ pmRel μ σ' φ₀)).card
  have hp_mu_fl_const : ∀ σ₁ σ' : PM n, pmRel μ σ₁ σ' →
      (Finset.univ.filter (fun σ₂ : PM n => pmRel (flipPart n hn) σ₁ σ₂ ∧ pmRel μ σ₂ σ')).card = p_mu_fl := by
    intro σ₁ σ' hrel
    obtain ⟨g, hg1, hg2⟩ := exists_conjPM_pair_of_pmRel μ hrel hτ₀_rel
    refine Finset.card_bij (fun σ₂ _ => conjPM g σ₂)
      (fun σ₂ hσ₂ => by
        have h := (Finset.mem_filter.mp hσ₂).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [← hg1]; exact (pmRel_conj _ g _ _).mpr h.1
        · rw [← hg2]; exact (pmRel_conj _ g _ _).mpr h.2)
      (fun a _ b _ h => (conjPM g).injective h)
      (fun σ₂ hσ₂ => by
        have h := (Finset.mem_filter.mp hσ₂).2
        refine ⟨(conjPM g).symm σ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Equiv.apply_symm_apply _ _⟩
        · have h1 := (pmRel_conj (flipPart n hn) g⁻¹ σ₀ σ₂).mpr h.1
          have hg1' : conjPM g⁻¹ σ₀ = σ₁ := by rw [← hg1, ← conjPM_mul, inv_mul_cancel, conjPM_one]
          have hinv : conjPM g⁻¹ σ₂ = (conjPM g).symm σ₂ := by
            apply (conjPM g).injective; rw [Equiv.apply_symm_apply, ← conjPM_mul, mul_inv_cancel, conjPM_one]
          rwa [hg1', hinv] at h1
        · have h2 := (pmRel_conj μ g⁻¹ σ₂ τ₀).mpr h.2
          have hg2' : conjPM g⁻¹ τ₀ = σ' := by rw [← hg2, ← conjPM_mul, inv_mul_cancel, conjPM_one]
          have hinv : conjPM g⁻¹ σ₂ = (conjPM g).symm σ₂ := by
            apply (conjPM g).injective; rw [Equiv.apply_symm_apply, ← conjPM_mul, mul_inv_cancel, conjPM_one]
          rwa [hg2', hinv] at h2)
  have hp_fl_mu_const : ∀ σ₁ σ₂ : PM n, pmRel (flipPart n hn) σ₁ σ₂ →
      (Finset.univ.filter (fun σ' : PM n => pmRel μ σ₁ σ' ∧ pmRel μ σ' σ₂)).card = p_fl_mu := by
    intro σ₁ σ₂ hrel
    obtain ⟨g, hg1, hg2⟩ := exists_conjPM_pair_of_pmRel (flipPart n hn) hrel hφ₀_rel
    refine Finset.card_bij (fun σ' _ => conjPM g σ')
      (fun σ' hσ' => by
        have h := (Finset.mem_filter.mp hσ').2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [← hg1]; exact (pmRel_conj _ g _ _).mpr h.1
        · rw [← hg2]; exact (pmRel_conj _ g _ _).mpr h.2)
      (fun a _ b _ h => (conjPM g).injective h)
      (fun σ' hσ' => by
        have h := (Finset.mem_filter.mp hσ').2
        refine ⟨(conjPM g).symm σ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Equiv.apply_symm_apply _ _⟩
        · have h1 := (pmRel_conj μ g⁻¹ σ₀ σ').mpr h.1
          have hg1' : conjPM g⁻¹ σ₀ = σ₁ := by rw [← hg1, ← conjPM_mul, inv_mul_cancel, conjPM_one]
          have hinv : conjPM g⁻¹ σ' = (conjPM g).symm σ' := by
            apply (conjPM g).injective; rw [Equiv.apply_symm_apply, ← conjPM_mul, mul_inv_cancel, conjPM_one]
          rwa [hg1', hinv] at h1
        · have h2 := (pmRel_conj μ g⁻¹ σ' φ₀).mpr h.2
          have hg2' : conjPM g⁻¹ φ₀ = σ₂ := by rw [← hg2, ← conjPM_mul, inv_mul_cancel, conjPM_one]
          have hinv : conjPM g⁻¹ σ' = (conjPM g).symm σ' := by
            apply (conjPM g).injective; rw [Equiv.apply_symm_apply, ← conjPM_mul, mul_inv_cancel, conjPM_one]
          rwa [hg2', hinv] at h2)
  have hp_pos : 0 < p_mu_fl := by
    obtain ⟨σ₂, hfl, hμ2⟩ := L2_preserving_flip_exists hn hμ hτ₀_rel
    exact Finset.card_pos.mpr ⟨σ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfl, hμ2⟩⟩
  have hsym_count : valency n (flipPart n hn) * p_fl_mu = valency n μ * p_mu_fl := by
    have hL : ∑ σ₂ : PM n, ∑ σ' : PM n,
        (if pmRel (flipPart n hn) σ₀ σ₂ ∧ pmRel μ σ₀ σ' ∧ pmRel μ σ' σ₂ then 1 else 0) =
        valency n (flipPart n hn) * p_fl_mu := by
      have h1 : ∀ σ₂ : PM n, (∑ σ' : PM n,
          if pmRel (flipPart n hn) σ₀ σ₂ ∧ pmRel μ σ₀ σ' ∧ pmRel μ σ' σ₂ then 1 else 0) =
          if pmRel (flipPart n hn) σ₀ σ₂ then p_fl_mu else 0 := fun σ₂ => by
        by_cases h : pmRel (flipPart n hn) σ₀ σ₂
        · simp only [h, true_and, ↓reduceIte, ← Finset.card_filter]; exact hp_fl_mu_const σ₀ σ₂ h
        · simp [h]
      simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_filter_pmRel]
    have hR : ∑ σ' : PM n, ∑ σ₂ : PM n,
        (if pmRel (flipPart n hn) σ₀ σ₂ ∧ pmRel μ σ₀ σ' ∧ pmRel μ σ' σ₂ then 1 else 0) =
        valency n μ * p_mu_fl := by
      have h1 : ∀ σ' : PM n, (∑ σ₂ : PM n,
          if pmRel (flipPart n hn) σ₀ σ₂ ∧ pmRel μ σ₀ σ' ∧ pmRel μ σ' σ₂ then 1 else 0) =
          if pmRel μ σ₀ σ' then p_mu_fl else 0 := fun σ' => by
        by_cases h : pmRel μ σ₀ σ'
        · simp only [h, true_and, ↓reduceIte]
          have hrew : (∑ σ₂ : PM n, if pmRel (flipPart n hn) σ₀ σ₂ ∧ pmRel μ σ' σ₂ then 1 else 0) =
              (Finset.univ.filter (fun σ₂ : PM n => pmRel (flipPart n hn) σ₀ σ₂ ∧ pmRel μ σ₂ σ')).card := by
            rw [Finset.card_filter]; refine Finset.sum_congr rfl fun σ₂ _ => ?_
            by_cases h1' : pmRel (flipPart n hn) σ₀ σ₂
            · by_cases h2' : pmRel μ σ₂ σ'
              · simp [h1', h2', (pmRel_symm μ σ₂ σ').mp h2']
              · simp [h1', h2', mt (pmRel_symm μ σ' σ₂).mp h2']
            · simp [h1']
          rw [hrew, hp_mu_fl_const σ₀ σ' h]
        · simp [h]
      simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_filter_pmRel]
    rw [← hL, Finset.sum_comm, hR]
  let Tpred := fun σ₁ σ₂ σ' : PM n => pmRel (flipPart n hn) σ₁ σ₂ ∧ pmRel μ σ₁ σ' ∧ pmRel μ σ' σ₂
  have hineq : ∑ σ₁ : PM n, ∑ σ₂ : PM n, ∑ σ' : PM n, (if Tpred σ₁ σ₂ σ' then (f σ₁ - f σ₂) ^ 2 else 0) ≤
      2 * (∑ σ₁ : PM n, ∑ σ₂ : PM n, ∑ σ' : PM n, (if Tpred σ₁ σ₂ σ' then (f σ₁ - f σ') ^ 2 else 0)) +
      2 * (∑ σ₁ : PM n, ∑ σ₂ : PM n, ∑ σ' : PM n, (if Tpred σ₁ σ₂ σ' then (f σ' - f σ₂) ^ 2 else 0)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ₁ _ => Finset.sum_le_sum fun σ₂ _ => Finset.sum_le_sum fun σ' _ => ?_
    split_ifs
    · nlinarith [sq_nonneg ((f σ₁ - f σ') - (f σ' - f σ₂))]
    · norm_num
  have hLHS : ∑ σ₁ : PM n, ∑ σ₂ : PM n, ∑ σ' : PM n, (if Tpred σ₁ σ₂ σ' then (f σ₁ - f σ₂) ^ 2 else 0) =
      2 * (p_fl_mu : ℝ) * inner ℝ f (L_flip n hn f) := by
    have hinner : ∀ σ₁ σ₂ : PM n, (∑ σ' : PM n, if Tpred σ₁ σ₂ σ' then (f σ₁ - f σ₂) ^ 2 else 0) =
        (p_fl_mu : ℝ) * (if pmRel (flipPart n hn) σ₁ σ₂ then (f σ₁ - f σ₂) ^ 2 else 0) := fun σ₁ σ₂ => by
      by_cases h : pmRel (flipPart n hn) σ₁ σ₂
      · simp only [Tpred, h, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                   hp_fl_mu_const σ₁ σ₂ h]
      · simp [Tpred, h]
    simp_rw [hinner, ← Finset.mul_sum]
    have hL : inner ℝ f (L_flip n hn f) =
        (valency n (flipPart n hn) : ℝ) * ‖f‖ ^ 2 - inner ℝ f (A_op (flipPart n hn) f) := by
      simp only [L_flip, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
                 inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hL, inner_laplacian_eq_dirichlet (flipPart n hn) f]; ring
  have hRHS1 : ∑ σ₁ : PM n, ∑ σ₂ : PM n, ∑ σ' : PM n, (if Tpred σ₁ σ₂ σ' then (f σ₁ - f σ') ^ 2 else 0) =
      2 * (p_mu_fl : ℝ) * ((valency n μ : ℝ) * ‖f‖ ^ 2 - inner ℝ f (A_op μ f)) := by
    have hswap : ∀ σ₁ : PM n, (∑ σ₂ : PM n, ∑ σ' : PM n, if Tpred σ₁ σ₂ σ' then (f σ₁ - f σ') ^ 2 else 0) =
        ∑ σ' : PM n, ∑ σ₂ : PM n, if Tpred σ₁ σ₂ σ' then (f σ₁ - f σ') ^ 2 else 0 := fun _ => Finset.sum_comm
    simp_rw [hswap]
    have hinner : ∀ σ₁ σ' : PM n, (∑ σ₂ : PM n, if Tpred σ₁ σ₂ σ' then (f σ₁ - f σ') ^ 2 else 0) =
        (p_mu_fl : ℝ) * (if pmRel μ σ₁ σ' then (f σ₁ - f σ') ^ 2 else 0) := fun σ₁ σ' => by
      by_cases h : pmRel μ σ₁ σ'
      · have hrew : (∑ σ₂ : PM n, if Tpred σ₁ σ₂ σ' then (f σ₁ - f σ') ^ 2 else 0) =
            (Finset.univ.filter (fun σ₂ : PM n => pmRel (flipPart n hn) σ₁ σ₂ ∧ pmRel μ σ₂ σ')).card •
              ((f σ₁ - f σ') ^ 2) := by
          rw [← Finset.sum_const, Finset.sum_filter]
          refine Finset.sum_congr rfl fun σ₂ _ => ?_
          by_cases h1 : pmRel (flipPart n hn) σ₁ σ₂
          · by_cases h2 : pmRel μ σ₂ σ'
            · simp [Tpred, h, h1, h2, (pmRel_symm μ σ₂ σ').mp h2]
            · simp [Tpred, h, h1, h2, mt (pmRel_symm μ σ' σ₂).mp h2]
          · simp [Tpred, h1]
        rw [hrew, nsmul_eq_mul, hp_mu_fl_const σ₁ σ' h, ite_eq_left_iff.mpr (fun hc => absurd h hc)]
      · simp [Tpred, h]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [inner_laplacian_eq_dirichlet μ f]; ring
  have hRHS2 : ∑ σ₁ : PM n, ∑ σ₂ : PM n, ∑ σ' : PM n, (if Tpred σ₁ σ₂ σ' then (f σ' - f σ₂) ^ 2 else 0) =
      2 * (p_mu_fl : ℝ) * ((valency n μ : ℝ) * ‖f‖ ^ 2 - inner ℝ f (A_op μ f)) := by
    rw [Finset.sum_comm]
    have hrew : ∀ σ₂ σ₁ : PM n, (∑ σ' : PM n, if Tpred σ₁ σ₂ σ' then (f σ' - f σ₂) ^ 2 else 0) =
        ∑ σ' : PM n, if Tpred σ₂ σ₁ σ' then (f σ₂ - f σ') ^ 2 else 0 := fun σ₂ σ₁ =>
      Finset.sum_congr rfl fun σ' _ => by
        have hiff : Tpred σ₁ σ₂ σ' ↔ Tpred σ₂ σ₁ σ' := by
          unfold Tpred
          rw [pmRel_symm (flipPart n hn) σ₁ σ₂, pmRel_symm μ σ₁ σ', pmRel_symm μ σ' σ₂]; tauto
        by_cases hp : Tpred σ₁ σ₂ σ'
        · rw [ite_eq_left_iff.mpr (fun hc => absurd hp hc), ite_eq_left_iff.mpr (fun hc => absurd (hiff.mp hp) hc)]; ring
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hp), ite_eq_right_iff.mpr (fun hc => absurd (hiff.mpr hc) hp)]
    simp_rw [hrew]; exact hRHS1
  rw [hLHS, hRHS1, hRHS2] at hineq
  have hgap := (L1_flip_gap_Wge1 n hn f).1 hf
  have hsymR : (valency n (flipPart n hn) : ℝ) * (p_fl_mu : ℝ) = (valency n μ : ℝ) * (p_mu_fl : ℝ) := by
    exact_mod_cast hsym_count
  have hvflR : (valency n (flipPart n hn) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [valency_flipPart hn]; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hden_pos : (0 : ℝ) < 4 * (n : ℝ) * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hp_posR : (0 : ℝ) < (p_mu_fl : ℝ) := by exact_mod_cast hp_pos
  have hfl_nn : (0 : ℝ) ≤ (p_fl_mu : ℝ) := by positivity
  have hcomb : (p_fl_mu : ℝ) * ((2 * (n : ℝ) - 1) * ‖f‖ ^ 2) ≤
      4 * (p_mu_fl : ℝ) * ((valency n μ : ℝ) * ‖f‖ ^ 2 - inner ℝ f (A_op μ f)) := by
    have h1 := mul_le_mul_of_nonneg_left hgap hfl_nn
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have hscaled : (valency n μ : ℝ) * (2 * (n : ℝ) - 1) * ‖f‖ ^ 2 * (p_mu_fl : ℝ) ≤
      ((valency n μ : ℝ) * ‖f‖ ^ 2 - inner ℝ f (A_op μ f)) * (4 * (n : ℝ) * ((n : ℝ) - 1)) * (p_mu_fl : ℝ) := by
    have h1 : (valency n μ : ℝ) * (2 * (n : ℝ) - 1) * ‖f‖ ^ 2 * (p_mu_fl : ℝ) =
        ((n : ℝ) * ((n : ℝ) - 1)) * ((p_fl_mu : ℝ) * ((2 * (n : ℝ) - 1) * ‖f‖ ^ 2)) := by
      calc (valency n μ : ℝ) * (2 * (n : ℝ) - 1) * ‖f‖ ^ 2 * (p_mu_fl : ℝ)
          = ((valency n μ : ℝ) * (p_mu_fl : ℝ)) * ((2 * (n : ℝ) - 1) * ‖f‖ ^ 2) := by ring
        _ = ((valency n (flipPart n hn) : ℝ) * (p_fl_mu : ℝ)) * ((2 * (n : ℝ) - 1) * ‖f‖ ^ 2) := by rw [← hsymR]
        _ = _ := by rw [hvflR]; ring
    rw [h1]
    have hnn : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hnn
    linarith
  exact le_of_mul_le_mul_right hscaled hp_posR

/-! ### 2. Uniform Valency Lower Bound `v_μ > 4 * n * (n - 1)` -/

/-- Exact single-cycle valency: `valency k [k] = 2^(k - 1) * (k - 1)!` for all `k ≥ 1`. -/
lemma valency_singleCycle_eq : ∀ (k : ℕ) (hk : 1 ≤ k),
    valency k (singleCyclePart k hk) = 2 ^ (k - 1) * (k - 1).factorial := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _
    cases k with
    | zero =>
      have h1 : singleCyclePart 1 (by omega) = idPart 1 := by apply Nat.Partition.ext; rfl
      rw [h1, valency_idPart]; rfl
    | succ k' =>
      have hstep := valency_singleCycle_succ (m := k' + 2) (by omega)
      change valency (k' + 2) (singleCyclePart (k' + 2) (by omega)) =
        2 ^ (k' + 1) * (k' + 1).factorial
      have hih := ih (by omega)
      change valency (k' + 2) (singleCyclePart (k' + 2) (by omega)) =
        2 * (k' + 1) * valency (k' + 1) (singleCyclePart (k' + 1) (by omega)) at hstep
      rw [hstep, hih]
      have hsub2 : k' + 1 - 1 = k' := by omega
      rw [hsub2, pow_succ, Nat.factorial_succ]; ring

/-- Repeated `k`-part peeling lower bound in pure `ℕ`:
    `n! * (2^(k - 1))^r ≤ r! * k^r * (n - r * k)! * v_μ` whenever `partCount μ k = r` (`k ≥ 2`). -/
lemma valency_peel_k_times : ∀ (r n k : ℕ), 2 ≤ k → ∀ (μ : Nat.Partition n),
    partCount μ k = r →
    n.factorial * (2 ^ (k - 1)) ^ r ≤ r.factorial * k ^ r * (n - r * k).factorial * valency n μ := by
  intro r
  induction r with
  | zero =>
    intro n k _ μ _
    simp only [Nat.factorial_zero, pow_zero, zero_mul, Nat.sub_zero, one_mul, mul_one]
    exact Nat.le_mul_of_pos_right _ (valency_pos n μ)
  | succ r ih =>
    intro n k hk2 μ hcnt
    have hk_mem : k ∈ μ.parts := Multiset.count_pos.mp (by rw [← partCount]; omega)
    have hkn : k ≤ n := by
      have := congrArg Multiset.sum (Multiset.cons_erase hk_mem)
      rw [Multiset.sum_cons, μ.parts_sum] at this; omega
    have hpeel := valency_peelPart hk2 μ hk_mem
    rw [hcnt] at hpeel
    have hstep_eq : (r + 1) * k * (n - k).factorial * valency n μ =
        n.factorial * 2 ^ (k - 1) * valency (n - k) (peelPart μ hk_mem) := by
      have hch := Nat.choose_mul_factorial_mul_factorial hkn
      have hsc := valency_singleCycle_eq k (by omega)
      have hkfact : k * (k - 1).factorial = k.factorial := by
        cases k with
        | zero => omega
        | succ k' => exact (Nat.factorial_succ k').symm
      have hpos : 0 < k.factorial := Nat.factorial_pos k
      apply Nat.mul_right_cancel hpos
      calc (r + 1) * k * (n - k).factorial * valency n μ * k.factorial
          = k * ((r + 1) * valency n μ) * (k.factorial * (n - k).factorial) := by ring
        _ = k * (Nat.choose n k * valency k (singleCyclePart k (by omega)) * valency (n - k) (peelPart μ hk_mem)) *
              (k.factorial * (n - k).factorial) := by rw [hpeel]
        _ = (Nat.choose n k * k.factorial * (n - k).factorial) *
              (k * (2 ^ (k - 1) * (k - 1).factorial)) * valency (n - k) (peelPart μ hk_mem) := by
              rw [hsc]; ring
        _ = n.factorial * (2 ^ (k - 1) * (k * (k - 1).factorial)) * valency (n - k) (peelPart μ hk_mem) := by
              rw [hch]; ring
        _ = n.factorial * 2 ^ (k - 1) * valency (n - k) (peelPart μ hk_mem) * k.factorial := by
              rw [hkfact]; ring
    have hcnt' : partCount (peelPart μ hk_mem) k = r := by
      simp [partCount, peelPart, Multiset.count_erase_self, show Multiset.count k μ.parts = r + 1 from hcnt]
    have hih := ih (n - k) k hk2 (peelPart μ hk_mem) hcnt'
    have hsub : n - k - r * k = n - (r + 1) * k := by
      rw [Nat.sub_sub, Nat.add_mul, one_mul, add_comm]
    rw [hsub] at hih
    have hpos_nk : 0 < (n - k).factorial := Nat.factorial_pos (n - k)
    apply Nat.le_of_mul_le_mul_right _ hpos_nk
    calc n.factorial * (2 ^ (k - 1)) ^ (r + 1) * (n - k).factorial
        = n.factorial * 2 ^ (k - 1) * ((n - k).factorial * (2 ^ (k - 1)) ^ r) := by rw [pow_succ]; ring
      _ ≤ n.factorial * 2 ^ (k - 1) * (r.factorial * k ^ r * (n - (r + 1) * k).factorial *
            valency (n - k) (peelPart μ hk_mem)) := Nat.mul_le_mul_left _ hih
      _ = r.factorial * k ^ r * (n - (r + 1) * k).factorial *
            (n.factorial * 2 ^ (k - 1) * valency (n - k) (peelPart μ hk_mem)) := by ring
      _ = r.factorial * k ^ r * (n - (r + 1) * k).factorial *
            ((r + 1) * k * (n - k).factorial * valency n μ) := by rw [← hstep_eq]
      _ = (r + 1).factorial * k ^ (r + 1) * (n - (r + 1) * k).factorial * valency n μ * (n - k).factorial := by
            rw [Nat.factorial_succ, pow_succ]; ring

private lemma four_mul_le_three_mul_two_pow : ∀ k : ℕ, 3 ≤ k → 4 * k ≤ 3 * 2 ^ (k - 1) := by
  intro k hk
  obtain ⟨d, rfl⟩ : ∃ d, k = 3 + d := ⟨k - 3, by omega⟩
  induction d with
  | zero => decide
  | succ d ih =>
    have h1 : 3 + (d + 1) - 1 = (3 + d - 1) + 1 := by omega
    rw [h1, pow_succ]
    have hih := ih (by omega)
    omega

private lemma four_mul_fact_lt_fact_three_sub_two : ∀ r : ℕ, 3 ≤ r → 4 * r.factorial < (3 * r - 2).factorial := by
  intro r hr
  obtain ⟨d, rfl⟩ : ∃ d, r = 3 + d := ⟨r - 3, by omega⟩
  induction d with
  | zero => decide
  | succ d ih =>
    have h1 : 3 * (3 + (d + 1)) - 2 = (3 * (3 + d) - 2) + 3 := by omega
    have h2 : 3 + (d + 1) = (3 + d) + 1 := by omega
    rw [h1, h2, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    have hih := ih (by omega)
    have hge : 3 + d + 1 ≤ 3 * (3 + d) - 2 + 1 := by omega
    have hmul_le : 3 + d + 1 ≤ (3 * (3 + d) - 2 + 2 + 1) * ((3 * (3 + d) - 2 + 1 + 1) * (3 * (3 + d) - 2 + 1)) := by
      have h1 : 1 ≤ (3 * (3 + d) - 2 + 2 + 1) * (3 * (3 + d) - 2 + 1 + 1) :=
        Nat.mul_pos (by omega) (by omega)
      calc 3 + d + 1 ≤ 1 * (3 * (3 + d) - 2 + 1) := by omega
        _ ≤ ((3 * (3 + d) - 2 + 2 + 1) * (3 * (3 + d) - 2 + 1 + 1)) * (3 * (3 + d) - 2 + 1) :=
            Nat.mul_le_mul_right _ h1
        _ = _ := by ring
    calc 4 * ((3 + d + 1) * (3 + d).factorial)
        = (3 + d + 1) * (4 * (3 + d).factorial) := by ring
      _ < (3 + d + 1) * (3 * (3 + d) - 2).factorial := Nat.mul_lt_mul_of_pos_left hih (by omega)
      _ ≤ ((3 * (3 + d) - 2 + 2 + 1) * ((3 * (3 + d) - 2 + 1 + 1) * (3 * (3 + d) - 2 + 1))) *
            (3 * (3 + d) - 2).factorial := Nat.mul_le_mul_right _ hmul_le
      _ = _ := by ring

private lemma four_mul_fact_lt_fact_two_sub_two : ∀ s : ℕ, 4 ≤ s → 4 * s.factorial < (2 * s - 2).factorial := by
  intro s hs
  obtain ⟨d, rfl⟩ : ∃ d, s = 4 + d := ⟨s - 4, by omega⟩
  induction d with
  | zero => decide
  | succ d ih =>
    have h1 : 2 * (4 + (d + 1)) - 2 = (2 * (4 + d) - 2) + 2 := by omega
    have h2 : 4 + (d + 1) = (4 + d) + 1 := by omega
    rw [h1, h2, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    have hih := ih (by omega)
    have hge : 4 + d + 1 ≤ 2 * (4 + d) - 2 + 1 := by omega
    have hmul_le : 4 + d + 1 ≤ (2 * (4 + d) - 2 + 1 + 1) * (2 * (4 + d) - 2 + 1) := by
      have h1' : 1 ≤ 2 * (4 + d) - 2 + 1 + 1 := by omega
      calc 4 + d + 1 ≤ 1 * (2 * (4 + d) - 2 + 1) := by omega
        _ ≤ (2 * (4 + d) - 2 + 1 + 1) * (2 * (4 + d) - 2 + 1) := Nat.mul_le_mul_right _ h1'
    calc 4 * ((4 + d + 1) * (4 + d).factorial)
        = (4 + d + 1) * (4 * (4 + d).factorial) := by ring
      _ < (4 + d + 1) * (2 * (4 + d) - 2).factorial := Nat.mul_lt_mul_of_pos_left hih (by omega)
      _ ≤ ((2 * (4 + d) - 2 + 1 + 1) * (2 * (4 + d) - 2 + 1)) *
            (2 * (4 + d) - 2).factorial := Nat.mul_le_mul_right _ hmul_le
      _ = _ := by ring

private lemma fact_mul_fact_le_fact_add (a b : ℕ) :
    a.factorial * b.factorial ≤ (a + b).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h1
  have hpos : 1 ≤ Nat.choose (a + b) a := Nat.choose_pos (Nat.le_add_right a b)
  calc a.factorial * b.factorial = 1 * (a.factorial * b.factorial) := (one_mul _).symm
    _ ≤ Nat.choose (a + b) a * (a.factorial * b.factorial) := Nat.mul_le_mul_right _ hpos
    _ = (a + b).factorial := by rw [← mul_assoc, h1]

private lemma partCount_mul_le_sum {n : ℕ} (μ : Nat.Partition n) (k : ℕ) :
    partCount μ k * k ≤ n := by
  have hle : Multiset.replicate (partCount μ k) k ≤ μ.parts :=
    Multiset.le_iff_count.mpr fun a => by
      by_cases h : a = k
      · subst h; simp [partCount]
      · simp [Multiset.count_replicate, Ne.symm h]
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
  have hsum := congrArg Multiset.sum ht
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, μ.parts_sum] at hsum
  omega

/-- **Uniform Valency Lower Bound (`v_μ > 4 n (n - 1)`):**
    Holds for ALL `n ≥ 6` and ALL `μ ∉ {idPart n, flipPart n}` except `(n = 6, μ = part_6_222)`. -/
theorem valency_gt_four_flip {n : ℕ} (hn : 6 ≤ n) {μ : Nat.Partition n}
    (hid : μ ≠ idPart n) (hfl : μ ≠ flipPart n (by omega))
    (hnot6 : ¬ (n = 6 ∧ μ.parts = part_6_222.parts)) :
    4 * n * (n - 1) < valency n μ := by
  have hnfact : n.factorial = n * (n - 1) * (n - 2).factorial := by
    have h1 : n = (n - 2) + 2 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, Nat.factorial_succ]
    have h2 : n - 2 + 1 = n - 1 := by omega
    have h3 : n - 1 + 1 = n := by omega
    rw [h2, h3]; ring
  by_cases hge3 : ∃ k ∈ μ.parts, 3 ≤ k
  · obtain ⟨k, hk_mem, hk3⟩ := hge3
    set r := partCount μ k
    have hr1 : 1 ≤ r := Multiset.count_pos.mpr hk_mem
    have hrk : r * k ≤ n := partCount_mul_le_sum μ k
    have hpeel := valency_peel_k_times r n k (by omega) μ rfl
    rw [hnfact] at hpeel
    have h4k : (4 * k) ^ r ≤ (3 * 2 ^ (k - 1)) ^ r :=
      Nat.pow_le_pow_left (four_mul_le_three_mul_two_pow k hk3) r
    rw [mul_pow, mul_pow] at h4k
    have h3rk : 3 * r ≤ r * k := by nlinarith
    have hfact_mono : (n - r * k).factorial ≤ (n - 3 * r).factorial :=
      Nat.factorial_le (by omega)
    have hcore : 4 * r.factorial * 3 ^ r * (n - 3 * r).factorial < (n - 2).factorial * 4 ^ r := by
      by_cases hr_eq1 : r = 1
      · rw [hr_eq1]
        have h1 : (n - 2).factorial = (n - 2) * (n - 3).factorial := by
          have : n - 2 = (n - 3) + 1 := by omega
          conv_lhs => rw [this, Nat.factorial_succ]
          rw [show n - 3 + 1 = n - 2 by omega]
        rw [h1]; simp only [Nat.factorial_one, pow_one, mul_one]
        have hpos : 0 < (n - 3).factorial := Nat.factorial_pos _
        have hn4 : 4 ≤ n - 2 := by omega
        nlinarith
      · by_cases hr_eq2 : r = 2
        · rw [hr_eq2]
          have h1 : (n - 2).factorial = (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6).factorial := by
            have : n - 2 = (n - 6) + 4 := by omega
            conv_lhs => rw [this, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
            have e1 : n - 6 + 1 = n - 5 := by omega
            have e2 : n - 6 + 2 = n - 4 := by omega
            have e3 : n - 6 + 3 = n - 3 := by omega
            have e4 : n - 6 + 4 = n - 2 := by omega
            change (n - 6 + 4) * ((n - 6 + 3) * ((n - 6 + 2) * ((n - 6 + 1) * (n - 6).factorial))) = _
            rw [e1, e2, e3, e4]; ring
          rw [h1]
          have hpos : 0 < (n - 6).factorial := Nat.factorial_pos _
          have hprod : 24 ≤ (n - 2) * (n - 3) * (n - 4) * (n - 5) := by
            have a : 4 ≤ n - 2 := by omega
            have b : 3 ≤ n - 3 := by omega
            have c : 2 ≤ n - 4 := by omega
            have d : 1 ≤ n - 5 := by omega
            nlinarith [Nat.mul_le_mul a b, Nat.mul_le_mul c d]
          have hf2 : Nat.factorial 2 = 2 := rfl
          have hp4 : 4 ^ 2 = 16 := rfl
          have hp3 : 3 ^ 2 = 9 := rfl
          rw [hf2, hp4, hp3]; nlinarith
        · have hr3 : 3 ≤ r := by omega
          have h3r_le : 3 * r ≤ n := by nlinarith
          have hadd : (3 * r - 2) + (n - 3 * r) = n - 2 := by omega
          have hfm := fact_mul_fact_le_fact_add (3 * r - 2) (n - 3 * r)
          rw [hadd] at hfm
          have hlt := four_mul_fact_lt_fact_three_sub_two r hr3
          have h34 : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by omega) r
          have hpos_f : 0 < (n - 3 * r).factorial := Nat.factorial_pos _
          have hpos_3 : 0 < 3 ^ r := by positivity
          calc 4 * r.factorial * 3 ^ r * (n - 3 * r).factorial
              = (4 * r.factorial) * (3 ^ r * (n - 3 * r).factorial) := by ring
            _ < (3 * r - 2).factorial * (3 ^ r * (n - 3 * r).factorial) :=
                Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos hpos_3 hpos_f)
            _ = ((3 * r - 2).factorial * (n - 3 * r).factorial) * 3 ^ r := by ring
            _ ≤ (n - 2).factorial * 4 ^ r := Nat.mul_le_mul hfm h34
    have hpos_nn : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    have hstrict : 4 * n * (n - 1) * (r.factorial * k ^ r * (n - r * k).factorial * 3 ^ r) <
        valency n μ * (r.factorial * k ^ r * (n - r * k).factorial * 3 ^ r) := by
      calc 4 * n * (n - 1) * (r.factorial * k ^ r * (n - r * k).factorial * 3 ^ r)
          = n * (n - 1) * k ^ r * (4 * r.factorial * 3 ^ r * (n - r * k).factorial) := by ring
        _ ≤ n * (n - 1) * k ^ r * (4 * r.factorial * 3 ^ r * (n - 3 * r).factorial) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfact_mono)
        _ < n * (n - 1) * k ^ r * ((n - 2).factorial * 4 ^ r) :=
            Nat.mul_lt_mul_of_pos_left hcore (Nat.mul_pos hpos_nn (Nat.pow_pos (by omega)))
        _ = n * (n - 1) * (n - 2).factorial * (4 ^ r * k ^ r) := by ring
        _ ≤ n * (n - 1) * (n - 2).factorial * (3 ^ r * (2 ^ (k - 1)) ^ r) :=
            Nat.mul_le_mul_left _ h4k
        _ = (n * (n - 1) * (n - 2).factorial * (2 ^ (k - 1)) ^ r) * 3 ^ r := by ring
        _ ≤ (r.factorial * k ^ r * (n - r * k).factorial * valency n μ) * 3 ^ r :=
            Nat.mul_le_mul_right _ hpeel
        _ = valency n μ * (r.factorial * k ^ r * (n - r * k).factorial * 3 ^ r) := by ring
    exact Nat.lt_of_mul_lt_mul_right hstrict
  · push Not at hge3
    set s := partCount μ 2
    have h2s_le : 2 * s ≤ n := by have := partCount_mul_le_sum μ 2; linarith
    have hall12 : ∀ a ∈ μ.parts, a = 1 ∨ a = 2 := fun a ha => by
      have hpos := μ.parts_pos ha
      have hle := hge3 a ha
      omega
    have hparts_eq : μ.parts = Multiset.replicate s 2 + Multiset.replicate (n - 2 * s) 1 := by
      have hr1_eq : partCount μ 1 = n - 2 * s := by
        have hsum := μ.parts_sum
        have hsplit : μ.parts = Multiset.replicate (partCount μ 2) 2 + Multiset.replicate (partCount μ 1) 1 := by
          ext a
          rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
          by_cases h2 : a = 2
          · subst h2; simp [partCount]
          · by_cases h1 : a = 1
            · subst h1; simp [partCount]
            · simp only [Ne.symm h2, Ne.symm h1, ↓reduceIte, add_zero]
              exact Multiset.count_eq_zero.mpr fun ha => by rcases hall12 a ha with rfl | rfl <;> contradiction
        rw [hsplit, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
            smul_eq_mul, smul_eq_mul, mul_one] at hsum
        omega
      ext a
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases h2 : a = 2
      · subst h2; simp [s, partCount]
      · by_cases h1 : a = 1
        · subst h1; simp [← hr1_eq, partCount]
        · simp only [Ne.symm h2, Ne.symm h1, ↓reduceIte, add_zero]
          exact Multiset.count_eq_zero.mpr fun ha => by rcases hall12 a ha with rfl | rfl <;> contradiction
    have hs2 : 2 ≤ s := by
      by_contra hlt; push Not at hlt
      rcases (show s = 0 ∨ s = 1 by omega) with hs0 | hs1
      · apply hid; apply Nat.Partition.ext
        rw [hparts_eq, hs0]; simp [idPart]
      · apply hfl; apply Nat.Partition.ext
        rw [hparts_eq, hs1]; simp [flipPart]
    have hpeel := valency_peel_k_times s n 2 le_rfl μ rfl
    rw [hnfact, show 2 - 1 = 1 by rfl, pow_one, mul_comm s 2] at hpeel
    have hpeel' : n * (n - 1) * (n - 2).factorial ≤ s.factorial * (n - 2 * s).factorial * valency n μ := by
      have hpos2 : 0 < 2 ^ s := by positivity
      apply Nat.le_of_mul_le_mul_right _ hpos2
      calc n * (n - 1) * (n - 2).factorial * 2 ^ s
          ≤ s.factorial * 2 ^ s * (n - 2 * s).factorial * valency n μ := hpeel
        _ = s.factorial * (n - 2 * s).factorial * valency n μ * 2 ^ s := by ring
    have hcore : 4 * s.factorial * (n - 2 * s).factorial < (n - 2).factorial := by
      by_cases hs_eq2 : s = 2
      · rw [hs_eq2]
        have h1 : (n - 2).factorial = (n - 2) * (n - 3) * (n - 4).factorial := by
          have : n - 2 = (n - 4) + 2 := by omega
          conv_lhs => rw [this, Nat.factorial_succ, Nat.factorial_succ]
          have e1 : n - 4 + 1 = n - 3 := by omega
          have e2 : n - 4 + 2 = n - 2 := by omega
          change (n - 4 + 2) * ((n - 4 + 1) * (n - 4).factorial) = _
          rw [e1, e2]; ring
        rw [h1]
        have hf2 : Nat.factorial 2 = 2 := rfl
        have hpos : 0 < (n - 4).factorial := Nat.factorial_pos _
        have hn4 : 4 ≤ n - 2 := by omega
        have hn3 : 3 ≤ n - 3 := by omega
        have hprod : 12 ≤ (n - 2) * (n - 3) := by nlinarith
        rw [hf2, show 2 * 2 = 4 by rfl]; nlinarith
      · by_cases hs_eq3 : s = 3
        · rw [hs_eq3]
          have hn7 : 7 ≤ n := by
            by_contra hlt; have hn6 : n = 6 := by omega
            apply hnot6; refine ⟨hn6, ?_⟩
            rw [hparts_eq, hs_eq3, hn6]; decide
          have h1 : (n - 2).factorial = (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6).factorial := by
            have : n - 2 = (n - 6) + 4 := by omega
            conv_lhs => rw [this, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
            have e1 : n - 6 + 1 = n - 5 := by omega
            have e2 : n - 6 + 2 = n - 4 := by omega
            have e3 : n - 6 + 3 = n - 3 := by omega
            have e4 : n - 6 + 4 = n - 2 := by omega
            change (n - 6 + 4) * ((n - 6 + 3) * ((n - 6 + 2) * ((n - 6 + 1) * (n - 6).factorial))) = _
            rw [e1, e2, e3, e4]; ring
          rw [h1]
          have hf3 : Nat.factorial 3 = 6 := rfl
          have hpos : 0 < (n - 6).factorial := Nat.factorial_pos _
          have hprod : 120 ≤ (n - 2) * (n - 3) * (n - 4) * (n - 5) := by
            have a : 5 ≤ n - 2 := by omega
            have b : 4 ≤ n - 3 := by omega
            have c : 3 ≤ n - 4 := by omega
            have d : 2 ≤ n - 5 := by omega
            nlinarith [Nat.mul_le_mul a b, Nat.mul_le_mul c d]
          rw [hf3]; nlinarith
        · have hs4 : 4 ≤ s := by omega
          have hadd : (2 * s - 2) + (n - 2 * s) = n - 2 := by omega
          have hfm := fact_mul_fact_le_fact_add (2 * s - 2) (n - 2 * s)
          rw [hadd] at hfm
          have hlt := four_mul_fact_lt_fact_two_sub_two s hs4
          exact (Nat.mul_lt_mul_of_pos_right hlt (Nat.factorial_pos _)).trans_le hfm
    have hpos_nn : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    have hstrict : 4 * n * (n - 1) * (s.factorial * (n - 2 * s).factorial) <
        valency n μ * (s.factorial * (n - 2 * s).factorial) := by
      calc 4 * n * (n - 1) * (s.factorial * (n - 2 * s).factorial)
          = n * (n - 1) * (4 * s.factorial * (n - 2 * s).factorial) := by ring
        _ < n * (n - 1) * (n - 2).factorial := Nat.mul_lt_mul_of_pos_left hcore hpos_nn
        _ ≤ s.factorial * (n - 2 * s).factorial * valency n μ := hpeel'
        _ = valency n μ * (s.factorial * (n - 2 * s).factorial) := by ring
    exact Nat.lt_of_mul_lt_mul_right hstrict

/-! ### 3. Left-Mean Splitting Identity, 3 Zero-Enumeration Exceptions, and `Theorem T1` -/

/-- Trivial operator-norm bound: `|⟪f, A_μ f⟫| ≤ v_μ * ‖f‖²` for every `μ` and `f`. -/
lemma abs_inner_A_op_le {n : ℕ} (μ : Nat.Partition n) (f : PMVec n) :
    |inner ℝ f (A_op μ f)| ≤ (valency n μ : ℝ) * ‖f‖ ^ 2 := by
  rw [abs_le]
  constructor
  · have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) * ∑ σ : PM n, ∑ τ : PM n,
        if pmRel μ σ τ then (f σ + f τ) ^ 2 else 0 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    have hexp : (valency n μ : ℝ) * ‖f‖ ^ 2 + inner ℝ f (A_op μ f) =
        (1 / 2 : ℝ) * ∑ σ : PM n, ∑ τ : PM n, if pmRel μ σ τ then (f σ + f τ) ^ 2 else 0 := by
      have hsub := inner_laplacian_eq_dirichlet μ f
      have hdiff : ∑ σ : PM n, ∑ τ : PM n, (if pmRel μ σ τ then (f σ + f τ) ^ 2 else 0) -
          ∑ σ : PM n, ∑ τ : PM n, (if pmRel μ σ τ then (f σ - f τ) ^ 2 else 0) =
          4 * inner ℝ f (A_op μ f) := by
        rw [← Finset.sum_sub_distrib]
        have hstep : ∀ σ : PM n, (∑ τ : PM n, if pmRel μ σ τ then (f σ + f τ) ^ 2 else 0) -
            (∑ τ : PM n, if pmRel μ σ τ then (f σ - f τ) ^ 2 else 0) =
            4 * (f σ * A_op μ f σ) := fun σ => by
          rw [← Finset.sum_sub_distrib, A_op_apply, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
        simp_rw [hstep, ← Finset.mul_sum, inner_PMVec]
      linarith
    linarith
  · have hdir := inner_laplacian_eq_dirichlet μ f
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * ∑ σ : PM n, ∑ τ : PM n,
        if pmRel μ σ τ then (f σ - f τ) ^ 2 else 0 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    linarith

/-- Mean of `restrictSplit S hS f σ₁` over `σ₁ : PM c` (the `W_0^{(c)}`-slice of `f|_S`). -/
def meanRestrictSplit {n c : ℕ} (S : Finset (Fin (2 * n))) (hS : S.card = 2 * c)
    (f : PMVec n) : PMVec (n - c) :=
  ((oddDoubleFact c : ℝ)⁻¹) • ∑ σ₁ : PM c, restrictSplit S hS f σ₁

open Classical in
/-- Top-level map `(S, σ₂) ↦ E ∈ PartialMatch n (n - c)` supported on `Sᶜ` (opaque to `whnf`). -/
private def splitPairToPartial {n c : ℕ} (hcn : c ≤ n)
    (p : { S : Finset (Fin (2 * n)) // S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c) } × PM (n - c)) :
    PartialMatch n (n - c) :=
  let hS : p.1.val.card = 2 * c := (Finset.mem_powersetCard.mp p.1.prop).2
  let τC : FpfInv { x : Fin (2 * n) // x ∉ p.1.val } := p.2.congr (equivFinComplOfCard p.1.val hS).symm
  ⟨Equiv.Perm.ofSubtype τC.val,
   ⟨by rw [← map_mul, τC.prop.1, map_one],
    by
      have hsupp : (Equiv.Perm.ofSubtype τC.val).support = p.1.valᶜ := by
        ext x
        rw [Equiv.Perm.mem_support, Finset.mem_compl]
        by_cases hx : x ∈ p.1.val
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τC.val (not_not.mpr hx)]; simp [hx]
        · rw [Equiv.Perm.ofSubtype_apply_of_mem τC.val hx]
          exact ⟨fun _ => hx, fun _ h => τC.ne_self ⟨x, hx⟩ (Subtype.ext h)⟩
      rw [hsupp, Finset.card_compl, Fintype.card_fin, hS]; omega⟩⟩

open Classical in
private lemma splitPairToPartial_apply_of_mem {n c : ℕ} (hcn : c ≤ n)
    (S : { S : Finset (Fin (2 * n)) // S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c) })
    (σ₂ : PM (n - c)) {x : Fin (2 * n)} (hx : x ∈ S.val) :
    (splitPairToPartial hcn (S, σ₂)).val x = x :=
  Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun y => y ∉ S.val) _ (not_not.mpr hx)

open Classical in
private lemma splitPairToPartial_apply_of_not_mem {n c : ℕ} (hcn : c ≤ n)
    (S : { S : Finset (Fin (2 * n)) // S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c) })
    (σ₂ : PM (n - c)) {x : Fin (2 * n)} (hx : x ∉ S.val) :
    (splitPairToPartial hcn (S, σ₂)).val x =
      ((σ₂.congr (equivFinComplOfCard S.val (Finset.mem_powersetCard.mp S.prop).2).symm).val ⟨x, hx⟩).val :=
  Equiv.Perm.ofSubtype_apply_of_mem (p := fun y => y ∉ S.val) _ hx

open Classical in
private lemma splitPairToPartial_support {n c : ℕ} (hcn : c ≤ n)
    (S : { S : Finset (Fin (2 * n)) // S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c) })
    (σ₂ : PM (n - c)) :
    (splitPairToPartial hcn (S, σ₂)).val.support = S.valᶜ := by
  ext x; rw [Equiv.Perm.mem_support, Finset.mem_compl]
  by_cases hx : x ∈ S.val
  · rw [splitPairToPartial_apply_of_mem hcn S σ₂ hx]; simp [hx]
  · rw [splitPairToPartial_apply_of_not_mem hcn S σ₂ hx]
    have hne := (σ₂.congr (equivFinComplOfCard S.val (Finset.mem_powersetCard.mp S.prop).2).symm).ne_self ⟨x, hx⟩
    exact ⟨fun _ => hx, fun _ h => hne (Subtype.ext h)⟩

open Classical in
/-- Sum of `oddDoubleFact c * ‖meanRestrictSplit S hS f‖²` over all `2c`-subsets `S` equals `C(n, c) * P0Energy n c f`. -/
theorem sum_meanRestrictSplit_norm_sq {n c : ℕ} (hcn : c ≤ n) (f : PMVec n) :
    ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).attach,
      (oddDoubleFact c : ℝ) * ‖meanRestrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f‖ ^ 2 =
      (Nat.choose n c : ℝ) * P0Energy n c f := by
  have hterm : ∀ S : { S : Finset (Fin (2 * n)) // S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c) },
      (oddDoubleFact c : ℝ) * ‖meanRestrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f‖ ^ 2 =
        (oddDoubleFact c : ℝ)⁻¹ * ∑ σ₂ : PM (n - c),
          (N_op n (n - c) f (splitPairToPartial hcn (S, σ₂))) ^ 2 := by
    intro S
    have hS : S.val.card = 2 * c := (Finset.mem_powersetCard.mp S.prop).2
    have hodf_pos : (0 : ℝ) < (oddDoubleFact c : ℝ) := by exact_mod_cast oddDoubleFact_pos c
    unfold meanRestrictSplit
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hodf_pos), mul_pow, norm_sq_PMVec]
    have hcoeff : (oddDoubleFact c : ℝ) * ((oddDoubleFact c : ℝ)⁻¹) ^ 2 = (oddDoubleFact c : ℝ)⁻¹ := by
      field_simp
    rw [← mul_assoc, hcoeff]
    congr 1
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    congr 1
    have hsum_apply : (∑ σ₁ : PM c, restrictSplit S.val hS f σ₁) σ₂ =
        ∑ σ₁ : PM c, f ((splitEquiv S.val hS).symm (σ₁, σ₂)).val := by
      have : ∀ (s : Finset (PM c)), (∑ σ₁ ∈ s, restrictSplit S.val hS f σ₁) σ₂ =
          ∑ σ₁ ∈ s, restrictSplit S.val hS f σ₁ σ₂ := fun s => by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp
      rw [this]; rfl
    rw [hsum_apply, N_op_apply]
    let E := splitPairToPartial hcn (S, σ₂)
    have hE_supp : E.val.support = S.valᶜ := splitPairToPartial_support hcn S σ₂
    refine Finset.sum_bij (fun σ₁ _ => ((splitEquiv S.val hS).symm (σ₁, σ₂)).val)
      (fun σ₁ _ => by
        rw [mem_starPM]; intro x hx
        have hxC : x ∉ S.val := Finset.mem_compl.mp (hE_supp ▸ hx)
        have h1 : ((splitEquiv S.val hS).symm (σ₁, σ₂)).val.val x =
            ((σ₂.congr (equivFinComplOfCard S.val hS).symm).val ⟨x, hxC⟩).val := by
          change (Equiv.Perm.ofSubtype ((σ₁.congr (equivFinOfCard S.val hS).symm).val) *
            Equiv.Perm.ofSubtype ((σ₂.congr (equivFinComplOfCard S.val hS).symm).val)) x = _
          rw [Equiv.Perm.mul_apply,
              Equiv.Perm.ofSubtype_apply_of_mem (p := fun y => y ∉ S.val) _ hxC]
          have hmem : ((σ₂.congr (equivFinComplOfCard S.val hS).symm).val ⟨x, hxC⟩).val ∉ S.val :=
            ((σ₂.congr (equivFinComplOfCard S.val hS).symm).val ⟨x, hxC⟩).prop
          rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun y => y ∈ S.val) _ hmem]
        rw [h1, splitPairToPartial_apply_of_not_mem hcn S σ₂ hxC])
      (fun a _ b _ h => congrArg Prod.fst ((splitEquiv S.val hS).symm.injective (Subtype.ext h)))
      (fun σ hσ => by
        have hsub : subMatch E.val σ.val := mem_starPM.mp hσ
        have hσS : ∀ x ∈ S.val, σ.val x ∈ S.val := fun x hx => by
          by_contra hnot
          have hmem : σ.val x ∈ E.val.support := hE_supp.symm ▸ Finset.mem_compl.mpr hnot
          have heq := hsub (σ.val x) hmem
          rw [σ.apply_apply] at heq
          have hx_supp : x ∈ E.val.support := by
            rw [heq]; exact E.apply_mem_support hmem
          exact Finset.mem_compl.mp (hE_supp ▸ hx_supp) hx
        refine ⟨(splitEquiv S.val hS ⟨σ, hσS⟩).1, Finset.mem_univ _, ?_⟩
        have h2eq : (splitEquiv S.val hS ⟨σ, hσS⟩).2 = σ₂ := by
          apply Subtype.ext; apply Equiv.Perm.ext; intro z
          set y := (equivFinComplOfCard S.val hS).symm z
          have hyE : y.1 ∈ E.val.support := hE_supp.symm ▸ Finset.mem_compl.mpr y.2
          have hσy : σ.val y.1 = E.val y.1 := hsub y.1 hyE
          have hEy : E.val y.1 = ((equivFinComplOfCard S.val hS).symm (σ₂.val z)).1 := by
            rw [splitPairToPartial_apply_of_not_mem hcn S σ₂ y.2]
            simp [FpfInv.congr_val_apply, y]
          have hleft : (splitEquiv S.val hS ⟨σ, hσS⟩).2.val z =
              equivFinComplOfCard S.val hS ⟨σ.val y.1, splitPM_apply_not_mem ⟨σ, hσS⟩ y.2⟩ := by
            simp [splitEquiv, FpfInv.congr_val_apply, y]
          rw [hleft]
          have hsub_eq : (⟨σ.val y.1, splitPM_apply_not_mem ⟨σ, hσS⟩ y.2⟩ : {x // x ∉ S.val}) =
              (equivFinComplOfCard S.val hS).symm (σ₂.val z) := Subtype.ext (hσy.trans hEy)
          rw [hsub_eq, Equiv.apply_symm_apply]
        have hpair : ((splitEquiv S.val hS ⟨σ, hσS⟩).1, σ₂) = splitEquiv S.val hS ⟨σ, hσS⟩ :=
          Prod.ext rfl h2eq.symm
        rw [hpair, Equiv.symm_apply_apply])
      (fun _ _ => rfl)
  simp_rw [hterm, ← Finset.mul_sum]
  have hy_eq : ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).attach,
      ∑ σ₂ : PM (n - c), (N_op n (n - c) f (splitPairToPartial hcn (S, σ₂))) ^ 2 =
      yEnergy n (n - c) f := by
    rw [← Finset.sum_product']
    unfold yEnergy
    refine Finset.sum_bij (fun p _ => splitPairToPartial hcn p)
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ _ p₂ _ heq => by
        have hS12 : p₁.1 = p₂.1 := by
          apply Subtype.ext
          have hc : p₁.1.valᶜ = p₂.1.valᶜ := by
            rw [← splitPairToPartial_support hcn p₁.1 p₁.2, ← splitPairToPartial_support hcn p₂.1 p₂.2, heq]
          simpa using congrArg Compl.compl hc
        rcases p₁ with ⟨S₁, σ₁⟩; rcases p₂ with ⟨S₂, σ₂⟩
        dsimp only at hS12; subst hS12
        refine Prod.ext rfl ?_
        apply Subtype.ext; apply Equiv.Perm.ext; intro z
        set y := (equivFinComplOfCard S₁.val (Finset.mem_powersetCard.mp S₁.prop).2).symm z
        have hv := Equiv.Perm.ext_iff.mp (congrArg Subtype.val heq) y.1
        rw [splitPairToPartial_apply_of_not_mem hcn S₁ σ₁ y.2,
            splitPairToPartial_apply_of_not_mem hcn S₁ σ₂ y.2] at hv
        simp only [FpfInv.congr_val_apply, Equiv.symm_symm] at hv
        have hy_eta : (⟨y.1, y.2⟩ : {x // x ∉ S₁.val}) = y := rfl
        rw [hy_eta] at hv
        simp only [y, Equiv.apply_symm_apply] at hv
        exact (equivFinComplOfCard S₁.val (Finset.mem_powersetCard.mp S₁.prop).2).symm.injective (Subtype.ext hv))
      (fun E _ => by
        let S : Finset (Fin (2 * n)) := E.val.supportᶜ
        have hScard : S.card = 2 * c := by
          rw [Finset.card_compl, Fintype.card_fin, E.prop.2]; omega
        have hSmem : S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c) :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
        have hE_notS : ∀ x : Fin (2 * n), x ∉ S → E.val x ∉ S := fun x hx => by
          have hx_supp : x ∈ E.val.support := by simpa [S] using hx
          have hEx_supp : E.val x ∈ E.val.support := E.apply_mem_support hx_supp
          simpa [S] using hEx_supp
        let τC : FpfInv { x : Fin (2 * n) // x ∉ S } :=
          ⟨{ toFun := fun x => ⟨E.val x.1, hE_notS x.1 x.2⟩
             invFun := fun x => ⟨E.val x.1, hE_notS x.1 x.2⟩
             left_inv := fun x => Subtype.ext (E.apply_apply x.1)
             right_inv := fun x => Subtype.ext (E.apply_apply x.1) },
           ⟨by apply Equiv.Perm.ext; intro x; exact Subtype.ext (E.apply_apply x.1),
            fun x h => by
              have hx_supp : x.1 ∈ E.val.support := by simpa [S] using x.2
              exact Equiv.Perm.mem_support.mp hx_supp (congrArg Subtype.val h)⟩⟩
        let σ₂ : PM (n - c) := τC.congr (equivFinComplOfCard S hScard)
        refine ⟨(⟨S, hSmem⟩, σ₂), Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, ?_⟩
        apply Subtype.ext; apply Equiv.Perm.ext; intro x
        by_cases hx : x ∈ S
        · rw [splitPairToPartial_apply_of_mem hcn ⟨S, hSmem⟩ σ₂ hx]
          have hnot : x ∉ E.val.support := by simpa [S] using hx
          exact (Equiv.Perm.notMem_support.mp hnot).symm
        · rw [splitPairToPartial_apply_of_not_mem hcn ⟨S, hSmem⟩ σ₂ hx]
          simp [σ₂, τC, FpfInv.congr_val_apply])
      (fun _ _ => rfl)
  rw [hy_eq]
  unfold P0Energy
  have hch_pos : (Nat.choose n c : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hcn).ne'
  have hodf_pos : (oddDoubleFact c : ℝ) ≠ 0 := by exact_mod_cast (oddDoubleFact_pos c).ne'
  field_simp

private def part_4_22 : Nat.Partition 4 where
  parts := {2, 2}
  parts_pos := fun h => by simp at h; omega
  parts_sum := by decide

private lemma valency_part_4_22 : valency 4 part_4_22 = 12 := by
  have h2 : (2 : ℕ) ∈ part_4_22.parts := by simp [part_4_22]
  have hpeel := valency_peelPart (c := 2) le_rfl part_4_22 h2
  have hcnt : partCount part_4_22 2 = 2 := by unfold partCount part_4_22; decide
  have hrem : peelPart part_4_22 h2 = singleCyclePart 2 (by omega) := by
    apply Nat.Partition.ext; simp [peelPart, part_4_22, singleCyclePart]
  have hsc2 : valency 2 (singleCyclePart 2 (by omega)) = 2 := by rw [valency_singleCycle_eq]; decide
  have hch : Nat.choose 4 2 = 6 := by decide
  rw [hcnt, hrem, hsc2, hch] at hpeel; omega

lemma valency_part_5_221 : valency 5 part_5_221 = 60 := by
  have h1 : (1 : ℕ) ∈ part_5_221.parts := by simp [part_5_221]
  have hpeel := valency_peelOne (by omega) part_5_221 h1
  have hcnt : partCount part_5_221 1 = 1 := part_5_221_counts.1
  have hrem : peelOne part_5_221 h1 = part_4_22 := by
    apply Nat.Partition.ext; simp [peelOne, part_5_221, part_4_22]
  change partCount part_5_221 1 * valency 5 part_5_221 = 5 * valency 4 (peelOne part_5_221 h1) at hpeel
  rw [hcnt, hrem, valency_part_4_22] at hpeel; omega

lemma valency_pieceA_part2_5 : valency 5 (pieceA_part2 5 (by omega)) = 80 := by
  have h3 : (3 : ℕ) ∈ (pieceA_part2 5 (by omega)).parts := by simp [pieceA_part2]
  have hpeel := valency_peelPart (c := 3) (by omega) (pieceA_part2 5 (by omega)) h3
  have hcnt : partCount (pieceA_part2 5 (by omega)) 3 = 1 := by
    unfold partCount pieceA_part2; simp
  have hrem : peelPart (pieceA_part2 5 (by omega)) h3 = idPart 2 := by
    apply Nat.Partition.ext; simp [peelPart, pieceA_part2, idPart]
  have hsc3 : valency 3 (singleCyclePart 3 (by omega)) = 8 := by rw [valency_singleCycle_eq]; decide
  have hch : Nat.choose 5 3 = 10 := by decide
  change partCount (pieceA_part2 5 (by omega)) 3 * valency 5 (pieceA_part2 5 (by omega)) =
    Nat.choose 5 3 * valency 3 (singleCyclePart 3 (by omega)) * valency 2 (peelPart (pieceA_part2 5 (by omega)) h3) at hpeel
  rw [hcnt, hrem, hsc3, valency_idPart, hch] at hpeel; omega

lemma valency_part_6_222 : valency 6 part_6_222 = 120 := by
  have h2 : (2 : ℕ) ∈ part_6_222.parts := by simp [part_6_222]
  have hpeel := valency_peelPart (c := 2) le_rfl part_6_222 h2
  have hcnt : partCount part_6_222 2 = 3 := part_6_222_counts.2.1
  have hrem : peelPart part_6_222 h2 = part_4_22 := by
    apply Nat.Partition.ext; simp [peelPart, part_6_222, part_4_22]
  have hsc2 : valency 2 (singleCyclePart 2 (by omega)) = 2 := by rw [valency_singleCycle_eq]; decide
  have hch : Nat.choose 6 2 = 15 := by decide
  change partCount part_6_222 2 * valency 6 part_6_222 =
    Nat.choose 6 2 * valency 2 (singleCyclePart 2 (by omega)) * valency 4 (peelPart part_6_222 h2) at hpeel
  rw [hcnt, hrem, hsc2, valency_part_4_22, hch] at hpeel; omega

/-- Uniform `n = 5` valency bound outside `{idPart 5, flipPart 5, part_5_221, pieceA_part2 5}`. -/
private lemma valency_gt_80_n5 {μ : Nat.Partition 5}
    (hid : μ ≠ idPart 5) (hfl : μ ≠ flipPart 5 (by omega))
    (h221 : μ ≠ part_5_221) (h311 : μ ≠ pieceA_part2 5 (by omega)) :
    80 < valency 5 μ := by
  by_cases h5 : 5 ∈ μ.parts
  · have hμ : μ = singleCyclePart 5 (by omega) := by
      apply Nat.Partition.ext
      have h1 := Multiset.cons_erase h5
      have hsum := congrArg Multiset.sum h1
      rw [Multiset.sum_cons, μ.parts_sum] at hsum
      have h0 : μ.parts.erase 5 = 0 := by
        by_contra hne
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpos := μ.parts_pos (Multiset.mem_of_mem_erase ha)
        have hle : a ≤ (μ.parts.erase 5).sum := Multiset.le_sum_of_mem ha
        omega
      rw [← h1, h0]; rfl
    rw [hμ, valency_singleCycle_eq]; decide
  · by_cases h4 : 4 ∈ μ.parts
    · have hcnt : partCount μ 4 = 1 := by
        have hpos : 1 ≤ partCount μ 4 := Multiset.count_pos.mpr h4
        have hle := partCount_mul_le_sum μ 4; omega
      have hpeel := valency_peel_k_times 1 5 4 (by omega) μ hcnt
      have h1 : (5 : ℕ).factorial * (2 ^ (4 - 1)) ^ 1 = 960 := by decide
      have h2 : (1 : ℕ).factorial * 4 ^ 1 * (5 - 1 * 4).factorial = 4 := by decide
      rw [h1, h2] at hpeel; omega
    · by_cases h3 : 3 ∈ μ.parts
      · have hcnt : partCount μ 3 = 1 := by
          have hpos : 1 ≤ partCount μ 3 := Multiset.count_pos.mpr h3
          have hle := partCount_mul_le_sum μ 3; omega
        have hpeel := valency_peelPart (c := 3) (by omega) μ h3
        rw [hcnt, one_mul, show Nat.choose 5 3 = 10 by decide,
            show valency 3 (singleCyclePart 3 (by omega)) = 8 by rw [valency_singleCycle_eq]; decide] at hpeel
        have hrem_parts := (peelPart μ h3).parts_sum
        by_cases h2 : 2 ∈ (peelPart μ h3).parts
        · have hrem : peelPart μ h3 = singleCyclePart 2 (by omega) := by
            apply Nat.Partition.ext
            have h1 := Multiset.cons_erase h2
            have hs := congrArg Multiset.sum h1
            rw [Multiset.sum_cons, hrem_parts] at hs
            have h0 : (peelPart μ h3).parts.erase 2 = 0 := by
              by_contra hne
              obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
              have hpos := (peelPart μ h3).parts_pos (Multiset.mem_of_mem_erase ha)
              have hle : a ≤ ((peelPart μ h3).parts.erase 2).sum := Multiset.le_sum_of_mem ha
              omega
            rw [← h1, h0]; rfl
          rw [hrem, show valency 2 (singleCyclePart 2 (by omega)) = 2 by rw [valency_singleCycle_eq]; decide] at hpeel
          omega
        · exfalso; apply h311; apply Nat.Partition.ext
          have hall1 : ∀ a ∈ (peelPart μ h3).parts, a = 1 := fun a ha => by
            have hpos := (peelPart μ h3).parts_pos ha
            have hle : a ≤ 2 := by have := Multiset.le_sum_of_mem ha; omega
            have hne2 : a ≠ 2 := fun h => h2 (h ▸ ha)
            omega
          have hcard : (peelPart μ h3).parts.card = 2 := by
            have hrep := Multiset.eq_replicate.mpr ⟨rfl, hall1⟩
            have hs := congrArg Multiset.sum hrep
            rw [hrem_parts, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs; exact hs.symm
          have hrem_eq : (peelPart μ h3).parts = Multiset.replicate 2 1 :=
            Multiset.eq_replicate.mpr ⟨hcard, hall1⟩
          have hcons := Multiset.cons_erase h3
          rw [← hcons]; change 3 ::ₘ (peelPart μ h3).parts = (pieceA_part2 5 (by omega)).parts
          rw [hrem_eq]; simp [pieceA_part2]
      · exfalso
        have hall12 : ∀ a ∈ μ.parts, a = 1 ∨ a = 2 := fun a ha => by
          have hpos := μ.parts_pos ha
          have hle : a ≤ 5 := by rw [← μ.parts_sum]; exact Multiset.le_sum_of_mem ha
          have hne3 : a ≠ 3 := fun h => h3 (h ▸ ha)
          have hne4 : a ≠ 4 := fun h => h4 (h ▸ ha)
          have hne5 : a ≠ 5 := fun h => h5 (h ▸ ha)
          omega
        set s := partCount μ 2
        have h2s : 2 * s ≤ 5 := by have := partCount_mul_le_sum μ 2; linarith
        have hparts_eq : μ.parts = Multiset.replicate s 2 + Multiset.replicate (5 - 2 * s) 1 := by
          have hr1_eq : partCount μ 1 = 5 - 2 * s := by
            have hsum := μ.parts_sum
            have hsplit : μ.parts = Multiset.replicate (partCount μ 2) 2 + Multiset.replicate (partCount μ 1) 1 := by
              ext a; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
              by_cases hc2 : a = 2
              · subst hc2; simp [partCount]
              · by_cases hc1 : a = 1
                · subst hc1; simp [partCount]
                · simp only [Ne.symm hc2, Ne.symm hc1, ↓reduceIte, add_zero]
                  exact Multiset.count_eq_zero.mpr fun ha => by rcases hall12 a ha with rfl | rfl <;> contradiction
            rw [hsplit, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
                smul_eq_mul, smul_eq_mul, mul_one] at hsum; omega
          ext a; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
          by_cases hc2 : a = 2
          · subst hc2; simp [s, partCount]
          · by_cases hc1 : a = 1
            · subst hc1; simp [← hr1_eq, partCount]
            · simp only [Ne.symm hc2, Ne.symm hc1, ↓reduceIte, add_zero]
              exact Multiset.count_eq_zero.mpr fun ha => by rcases hall12 a ha with rfl | rfl <;> contradiction
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with hs0 | hs1 | hs2
        · apply hid; apply Nat.Partition.ext; rw [hparts_eq, hs0]; decide
        · apply hfl; apply Nat.Partition.ext; rw [hparts_eq, hs1]; decide
        · apply h221; apply Nat.Partition.ext; rw [hparts_eq, hs2]; decide

/-- Exception 2 (`n = 5, [3, 1, 1]`): upper bound `⟪f, A_{[3,1,1]} f⟫ ≤ (13 / 40) * v * ‖f‖²` on `W_ge 5 1`. -/
private lemma upper_n5_311 {f : PMVec 5} (hf : f ∈ W_ge 5 1) :
    inner ℝ f (A_op (pieceA_part2 5 (by omega)) f) ≤
      (13 / 40 : ℝ) * (valency 5 (pieceA_part2 5 (by omega)) : ℝ) * ‖f‖ ^ 2 := by
  set μ := pieceA_part2 5 (by omega)
  have hv : (valency 5 μ : ℝ) = 80 := by exact_mod_cast valency_pieceA_part2_5
  have hω1 : omegaW1 5 μ = 13 / 40 := by
    unfold omegaW1
    have hcnt : partCount μ 1 = 2 := by unfold partCount μ pieceA_part2; simp
    rw [hcnt]; norm_num
  have hboth := W_ge_split_layer_bounds (n := 5) (r := 1) (by omega) μ
    (-(valency 5 μ : ℝ)) ((13 / 40 : ℝ) * (valency 5 μ : ℝ))
    (fun u hu => by
      rw [L0_A_op_W1 (by omega) μ hu, hω1, inner_smul_right, real_inner_self_eq_norm_sq, hv]
      have hsq : 0 ≤ ‖u‖ ^ 2 := sq_nonneg ‖u‖
      constructor <;> linarith)
    (fun w hw => by
      have h311 := (abs_le.mp (L5_n5_311_bound hw))
      have hsq : 0 ≤ ‖w‖ ^ 2 := sq_nonneg ‖w‖
      rw [hv] at h311 ⊢
      constructor <;> linarith) hf
  exact hboth.2

/-- Exception 3 (`n = 6, [2, 2, 2]`): upper bound `⟪f, A_{[2,2,2]} f⟫ ≤ (7 / 9) * v * ‖f‖²` on `W_ge 6 1`. -/
private lemma upper_n6_222 {f : PMVec 6} (hf : f ∈ W_ge 6 1) :
    inner ℝ f (A_op part_6_222 f) ≤ (7 / 9 : ℝ) * (valency 6 part_6_222 : ℝ) * ‖f‖ ^ 2 := by
  have hv : (valency 6 part_6_222 : ℝ) = 120 := by exact_mod_cast valency_part_6_222
  have hWge3 : ∀ w : PMVec 6, w ∈ W_ge 6 3 →
      inner ℝ w (A_op part_6_222 w) ≤ (7 / 9 : ℝ) * (valency 6 part_6_222 : ℝ) * ‖w‖ ^ 2 := by
    intro w hw
    have h2 : (2 : ℕ) ∈ part_6_222.parts := by simp [part_6_222]
    have hL8 := L8_subset_avg_bilinear (c := 2) le_rfl part_6_222 h2 w w
    have hcnt : (partCount part_6_222 2 : ℝ) = 3 := by exact_mod_cast part_6_222_counts.2.1
    have hrem : peelPart part_6_222 h2 = part_4_22 := by
      apply Nat.Partition.ext; simp [peelPart, part_6_222, part_4_22]
    have hv4 : (valency 4 part_4_22 : ℝ) = 12 := by exact_mod_cast valency_part_4_22
    have hrel2_iff : ∀ σ₁ τ₁ : PM 2, pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ ↔ σ₁ ≠ τ₁ := fun σ₁ τ₁ => by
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
    have hslice_le : ∀ S : { S : Finset (Fin (2 * 6)) // S ∈ (Finset.univ : Finset (Fin (2 * 6))).powersetCard (2 * 2) },
        (∑ σ₁ : PM 2, ∑ τ₁ : PM 2,
          if pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ then
            inner ℝ (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 w σ₁)
              (A_op (peelPart part_6_222 h2) (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 w τ₁))
          else 0) ≤
        (12 : ℝ) * ((oddDoubleFact 2 : ℝ) * ‖meanRestrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 w‖ ^ 2 +
          ∑ σ₁ : PM 2, ‖restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 w σ₁‖ ^ 2) := by
      intro S
      have hS := (Finset.mem_powersetCard.mp S.prop).2
      let u : PM 2 → PMVec 4 := restrictSplit S.val hS w
      let m : PMVec 4 := meanRestrictSplit S.val hS w
      let g : PM 2 → PMVec 4 := fun σ₁ => u σ₁ - m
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
            inner ℝ (u σ₁) (A_op part_4_22 (u τ₁)) else 0) =
          6 * inner ℝ m (A_op part_4_22 m) - ∑ σ₁ : PM 2, inner ℝ (g σ₁) (A_op part_4_22 (g σ₁)) := by
        have h1 : ∀ σ₁ τ₁ : PM 2, (if pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ then
            inner ℝ (u σ₁) (A_op part_4_22 (u τ₁)) else 0) =
            inner ℝ (u σ₁) (A_op part_4_22 (u τ₁)) -
            (if σ₁ = τ₁ then inner ℝ (u σ₁) (A_op part_4_22 (u τ₁)) else 0) := fun σ₁ τ₁ => by
          by_cases h : σ₁ = τ₁
          · subst h
            have hnot : ¬ pmRel (singleCyclePart 2 (by omega)) σ₁ σ₁ := fun hr => (hrel2_iff σ₁ σ₁).mp hr rfl
            simp [hnot]
          · have hyes : pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ := (hrel2_iff σ₁ τ₁).mpr h
            simp [h, hyes]
        simp_rw [h1, Finset.sum_sub_distrib]
        have htot : ∑ σ₁ : PM 2, ∑ τ₁ : PM 2, inner ℝ (u σ₁) (A_op part_4_22 (u τ₁)) =
            9 * inner ℝ m (A_op part_4_22 m) := by
          simp_rw [← inner_sum, ← map_sum, ← sum_inner, hsum_u, map_smul,
                   real_inner_smul_left, real_inner_smul_right]
          ring
        have hdiag : ∑ σ₁ : PM 2, ∑ τ₁ : PM 2, (if σ₁ = τ₁ then inner ℝ (u σ₁) (A_op part_4_22 (u τ₁)) else 0) =
            3 * inner ℝ m (A_op part_4_22 m) + ∑ σ₁ : PM 2, inner ℝ (g σ₁) (A_op part_4_22 (g σ₁)) := by
          have hcollapse : ∀ σ₁ : PM 2, (∑ τ₁ : PM 2, if σ₁ = τ₁ then inner ℝ (u σ₁) (A_op part_4_22 (u τ₁)) else 0) =
              inner ℝ (u σ₁) (A_op part_4_22 (u σ₁)) := fun σ₁ => by
            rw [Finset.sum_eq_single σ₁]
            · simp
            · intro τ₁ _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hcollapse]
          have hexp_d : ∀ σ₁ : PM 2, inner ℝ (u σ₁) (A_op part_4_22 (u σ₁)) =
              inner ℝ m (A_op part_4_22 m) + 2 * inner ℝ (g σ₁) (A_op part_4_22 m) +
              inner ℝ (g σ₁) (A_op part_4_22 (g σ₁)) := fun σ₁ => by
            have heq : u σ₁ = g σ₁ + m := by simp [g]
            have hsym : inner ℝ m (A_op part_4_22 (g σ₁)) = inner ℝ (g σ₁) (A_op part_4_22 m) := by
              rw [real_inner_comm, A_op_isSymmetric part_4_22 (g σ₁) m]
            rw [heq, map_add, inner_add_left, inner_add_right, inner_add_right, hsym]; ring
          simp_rw [hexp_d]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hcard2, nsmul_eq_mul,
              ← Finset.mul_sum, ← sum_inner, hsum_g, inner_zero_left, mul_zero, add_zero]
          push_cast; ring
        rw [htot, hdiag]; ring
      rw [hrem]
      change (∑ σ₁ : PM 2, ∑ τ₁ : PM 2, if pmRel (singleCyclePart 2 (by omega)) σ₁ τ₁ then
          inner ℝ (u σ₁) (A_op part_4_22 (u τ₁)) else 0) ≤ _
      rw [hquad_eq]
      have hm_le := (abs_le.mp (abs_inner_A_op_le part_4_22 m)).2
      rw [hv4] at hm_le
      have hg_ge : -(12 : ℝ) * ∑ σ₁ : PM 2, ‖g σ₁‖ ^ 2 ≤ ∑ σ₁ : PM 2, inner ℝ (g σ₁) (A_op part_4_22 (g σ₁)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun σ₁ _ => ?_
        have hb := (abs_le.mp (abs_inner_A_op_le part_4_22 (g σ₁))).1
        rw [hv4] at hb; linarith
      have hm_eq : (oddDoubleFact 2 : ℝ) * ‖meanRestrictSplit S.val hS w‖ ^ 2 = 3 * ‖m‖ ^ 2 := by
        rw [hodf2]
      rw [hm_eq]
      linarith
    have hsum_le := Finset.sum_le_sum (s := ((Finset.univ : Finset (Fin (2 * 6))).powersetCard (2 * 2)).attach)
      (fun S _ => hslice_le S)
    rw [← hL8, hcnt, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum_le
    rw [sum_meanRestrictSplit_norm_sq (by omega) w, norm_sq_restrictSplit_sum w] at hsum_le
    have hP0_le : P0Energy 6 2 w ≤ (5 / 9 : ℝ) * ‖w‖ ^ 2 := by
      have hL := inner_L_flip_eq_P0Energy_two (n := 6) (by omega) w
      have hgap := L10_flip_gap_W_ge_3_n6 hw
      have h45 : (3 / 2 : ℝ) * ((6 : ℕ) : ℝ) * (((6 : ℕ) : ℝ) - 1) = 45 := by norm_num
      rw [h45] at hL
      linarith
    have hch62 : (Nat.choose 6 2 : ℝ) = 15 := by exact_mod_cast (by decide : Nat.choose 6 2 = 15)
    rw [hch62] at hsum_le
    rw [hv]; linarith
  have hWge2 : ∀ w : PMVec 6, w ∈ W_ge 6 2 →
      -(valency 6 part_6_222 : ℝ) * ‖w‖ ^ 2 ≤ inner ℝ w (A_op part_6_222 w) ∧
      inner ℝ w (A_op part_6_222 w) ≤ (7 / 9 : ℝ) * (valency 6 part_6_222 : ℝ) * ‖w‖ ^ 2 :=
    fun w hw => W_ge_split_layer_bounds (n := 6) (r := 2) (by omega) part_6_222
      (-(valency 6 part_6_222 : ℝ)) ((7 / 9 : ℝ) * (valency 6 part_6_222 : ℝ))
      (fun u hu => by
        have h2 := L7_n6_222_W2 hu
        have hsq : 0 ≤ ‖u‖ ^ 2 := sq_nonneg ‖u‖
        rw [hv] at h2 ⊢; constructor <;> linarith)
      (fun z hz => ⟨by linarith [(abs_le.mp (abs_inner_A_op_le part_6_222 z)).1], hWge3 z hz⟩) hw
  have hWge1 := W_ge_split_layer_bounds (n := 6) (r := 1) (by omega) part_6_222
    (-(valency 6 part_6_222 : ℝ)) ((7 / 9 : ℝ) * (valency 6 part_6_222 : ℝ))
    (fun u hu => by
      have hω : omegaW1 6 part_6_222 = -(1 / 10) := by
        unfold omegaW1; rw [part_6_222_counts.1]; norm_num
      have hsq : 0 ≤ ‖u‖ ^ 2 := sq_nonneg ‖u‖
      rw [L0_A_op_W1 (by omega) part_6_222 hu, hω, inner_smul_right, real_inner_self_eq_norm_sq, hv]
      constructor <;> linarith)
    hWge2 hf
  exact hWge1.2

private lemma T1_from_valency {n : ℕ} (hn : 5 ≤ n) {μ : Nat.Partition n} (hid : μ ≠ idPart n)
    {f : PMVec n} (hf : f ∈ W_ge n 1) (hf0 : f ≠ 0) (hv_gt : 4 * n * (n - 1) < valency n μ) :
    (2 * (n : ℝ) - 1) * ‖f‖ ^ 2 < (valency n μ : ℝ) * ‖f‖ ^ 2 - inner ℝ f (A_op μ f) := by
  have hL3 := L3_laplacian_comparison (by omega) hid hf
  have hpos_f : (0 : ℝ) < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf0)
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hv_gtR : 4 * (n : ℝ) * ((n : ℝ) - 1) < (valency n μ : ℝ) := by
    have hcast : ((4 * n * (n - 1) : ℕ) : ℝ) < (valency n μ : ℝ) := by exact_mod_cast hv_gt
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast; linarith
  have hstrict : (2 * (n : ℝ) - 1) < ((valency n μ : ℝ) * (2 * (n : ℝ) - 1)) / (4 * (n : ℝ) * ((n : ℝ) - 1)) := by
    rw [lt_div_iff₀ (by nlinarith)]; nlinarith
  have hmul := mul_lt_mul_of_pos_right hstrict hpos_f
  linarith only [hL3, hmul]

/-- **`Theorem T1` (Complete Resolution of Conjecture 6.1, GHLM² 2026 §6):**
    For ALL `n ≥ 5`, ALL partitions `μ ⊢ n` with `μ ∉ {idPart n, flipPart n}`, and every
    nonzero `f ∈ W_ge n 1`, the spectral gap of `A_μ` strictly exceeds the flip-graph spectral
    gap `2n - 1`:
    `(2n - 1) * ‖f‖² < v_μ * ‖f‖² - ⟪f, A_μ f⟫`. -/
theorem theorem_T1_conjecture_6_1 {n : ℕ} (hn : 5 ≤ n) {μ : Nat.Partition n}
    (hid : μ ≠ idPart n) (hfl : μ ≠ flipPart n (by omega))
    {f : PMVec n} (hf : f ∈ W_ge n 1) (hf0 : f ≠ 0) :
    (2 * (n : ℝ) - 1) * ‖f‖ ^ 2 < (valency n μ : ℝ) * ‖f‖ ^ 2 - inner ℝ f (A_op μ f) := by
  by_cases h5221 : n = 5 ∧ μ.parts = part_5_221.parts
  · obtain ⟨rfl, hparts⟩ := h5221
    have hμ : μ = part_5_221 := Nat.Partition.ext hparts
    subst hμ
    have hv : (valency 5 part_5_221 : ℝ) = 60 := by exact_mod_cast valency_part_5_221
    have hup := (L7_n5_221_bounds hf).2
    have hy : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf0)
    rw [hv] at hup ⊢
    generalize inner ℝ f (A_op part_5_221 f) = x at hup ⊢
    generalize ‖f‖ ^ 2 = y at hy hup ⊢
    push_cast; linarith
  · by_cases h5311 : n = 5 ∧ μ.parts = (pieceA_part2 5 (by omega)).parts
    · obtain ⟨rfl, hparts⟩ := h5311
      have hμ : μ = pieceA_part2 5 (by omega) := Nat.Partition.ext hparts
      subst hμ
      have hv : (valency 5 (pieceA_part2 5 (by omega)) : ℝ) = 80 := by
        exact_mod_cast valency_pieceA_part2_5
      have hup := upper_n5_311 hf
      have hy : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf0)
      rw [hv] at hup ⊢
      generalize inner ℝ f (A_op (pieceA_part2 5 (by omega)) f) = x at hup ⊢
      generalize ‖f‖ ^ 2 = y at hy hup ⊢
      push_cast; linarith
    · by_cases h6222 : n = 6 ∧ μ.parts = part_6_222.parts
      · obtain ⟨rfl, hparts⟩ := h6222
        have hμ : μ = part_6_222 := Nat.Partition.ext hparts
        subst hμ
        have hv : (valency 6 part_6_222 : ℝ) = 120 := by exact_mod_cast valency_part_6_222
        have hup := upper_n6_222 hf
        have hy : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf0)
        rw [hv] at hup ⊢
        generalize inner ℝ f (A_op part_6_222 f) = x at hup ⊢
        generalize ‖f‖ ^ 2 = y at hy hup ⊢
        push_cast; linarith
      · have hv_gt : 4 * n * (n - 1) < valency n μ := by
          by_cases hn5 : n = 5
          · subst hn5
            exact valency_gt_80_n5 hid hfl
              (fun h => h5221 ⟨rfl, congrArg Nat.Partition.parts h⟩)
              (fun h => h5311 ⟨rfl, congrArg Nat.Partition.parts h⟩)
          · exact valency_gt_four_flip (by omega) hid hfl h6222
        exact T1_from_valency hn hid hf hf0 hv_gt

/-- Companion attainment witness for `Theorem T1`: on `W_1 ≠ ⊥`, `A_flip` attains exact gap `2n - 1`
    and its gap on all of `W_ge n 1` is `≥ 2n - 1` (Diaconis–Holmes 2002 classical companion). -/
theorem theorem_T1_flip_gap_exact {n : ℕ} (hn : 5 ≤ n) :
    (∃ f : PMVec n, f ∈ W_ge n 1 ∧ f ≠ 0 ∧
      (valency n (flipPart n (by omega)) : ℝ) * ‖f‖ ^ 2 -
        inner ℝ f (A_op (flipPart n (by omega)) f) = (2 * (n : ℝ) - 1) * ‖f‖ ^ 2) ∧
    (∀ f : PMVec n, f ∈ W_ge n 1 →
      (2 * (n : ℝ) - 1) * ‖f‖ ^ 2 ≤
        (valency n (flipPart n (by omega)) : ℝ) * ‖f‖ ^ 2 -
          inner ℝ f (A_op (flipPart n (by omega)) f)) := by
  constructor
  · have hne := L0_W1_ne_bot (n := n) (by omega)
    obtain ⟨f, hfW1, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨f, hfW1.2, hf0, ?_⟩
    have hL := L1_flip_gap_W1 (by omega) hfW1
    have hinner := congrArg (inner ℝ f) hL
    simp only [L_flip, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
               inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinner
    exact hinner
  · intro f hf
    have hgap := (L1_flip_gap_Wge1 n (by omega) f).1 hf
    simp only [L_flip, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
               inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hgap
    exact hgap

end

end PMScheme
