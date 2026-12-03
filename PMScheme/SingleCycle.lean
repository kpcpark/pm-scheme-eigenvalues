import PMScheme.Base

/-!
# Module 2 (`PMScheme.SingleCycle`): Single-Cycle Factorization (`L5`) & Alternating Layer (`L6`)

Primary source:
- H. Gupta, A. Herman, A. Lacaze-Masmonteil, R. Maleki, K. Meagher,
  *Electronic Journal of Combinatorics* **33**(3) (2026), #P3.39 (`DOI: 10.37236/15092`,
  `arXiv:2510.17135v2`), Conjecture 1.3 and §6.
- Classical attribution: I. G. Macdonald (*Symmetric Functions and Hall Polynomials*, Ch. VII.2)
  for the alternating-layer character `ω^{[1^n]}(μ) = (-1/2)^{n - ℓ(μ)}`.

This module formalizes:
1. Vertex-0 flip operator `A_flip0` and block-diagonal `(m - 1)`-cycle operator `A_sub0`,
   their commuting factorization `A_{[m]} = A_flip0 ∘ₗ A_sub0 = A_sub0 ∘ₗ A_flip0`,
   and full `W_le r` / `W_le 1` invariance.
2. `Lemma L6`: exact action of `A_μ` on the alternating layer `W_{n-1}^{(n)}`.
3. `Lemma L5`: triangle lower bound, block-triangular upper bound, `m = 4` split,
   inductive single-cycle bounds for all `m ≥ 2`, and Piece A corollaries (`[n - 1, 1]` and
   `[n - 2, 1, 1]`).

Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/

namespace PMScheme

noncomputable section

/-! ### 1. Vertex-0 Flip Operator `A_flip0` and `K_3` Bilinear Decomposition -/

/-- Distinguished vertex `0 : Fin (2 * m)` for `m ≥ 1`. -/
def v0 {m : ℕ} (hm : 1 ≤ m) : Fin (2 * m) := ⟨0, by omega⟩

/-- Vertex-0 flip relation: `σ` and `τ` differ by a single flip involving vertex `0`. -/
def flip0Rel {m : ℕ} (hm : 2 ≤ m) (σ τ : PM m) : Prop :=
  pmRel (flipPart m hm) σ τ ∧ σ.val (v0 (by omega)) ≠ τ.val (v0 (by omega))

instance instDecidableFlip0Rel {m : ℕ} (hm : 2 ≤ m) (σ τ : PM m) :
    Decidable (flip0Rel hm σ τ) := by
  unfold flip0Rel; infer_instance

lemma flip0Rel_symm {m : ℕ} (hm : 2 ≤ m) (σ τ : PM m) :
    flip0Rel hm σ τ ↔ flip0Rel hm τ σ := by
  unfold flip0Rel
  rw [pmRel_symm, ne_comm]

/-- Vertex-0 flip operator `A_flip0`. -/
def A_flip0 (m : ℕ) (hm : 2 ≤ m) : PMVec m →ₗ[ℝ] PMVec m where
  toFun f := WithLp.toLp 2 fun σ => ∑ τ : PM m, if flip0Rel hm σ τ then f τ else 0
  map_add' f g := by
    ext σ; change ∑ τ : PM m, (if flip0Rel hm σ τ then f τ + g τ else 0) =
      (∑ τ : PM m, if flip0Rel hm σ τ then f τ else 0) + ∑ τ : PM m, if flip0Rel hm σ τ then g τ else 0
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
  map_smul' c f := by
    ext σ; change ∑ τ : PM m, (if flip0Rel hm σ τ then c * f τ else 0) =
      c * ∑ τ : PM m, if flip0Rel hm σ τ then f τ else 0
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring

lemma A_flip0_apply {m : ℕ} (hm : 2 ≤ m) (f : PMVec m) (σ : PM m) :
    A_flip0 m hm f σ = ∑ τ : PM m, if flip0Rel hm σ τ then f τ else 0 := rfl

lemma A_flip0_isSymmetric {m : ℕ} (hm : 2 ≤ m) : (A_flip0 m hm).IsSymmetric := by
  intro f g
  rw [inner_PMVec, inner_PMVec]
  simp_rw [A_flip0_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : flip0Rel hm σ τ
  · simp [h, (flip0Rel_symm hm σ τ).mp h]
  · simp [h, mt (flip0Rel_symm hm τ σ).mp h]

/-- Explicit vertex-0 flip of `σ` moving vertex `0`'s partner from `σ 0` to `a`. -/
def flip0Step {m : ℕ} (hm : 1 ≤ m) (σ : PM m) (a : Fin (2 * m)) : PM m :=
  conjPM (Equiv.swap (σ.val (v0 hm)) a) σ

lemma flip0Step_apply_v0 {m : ℕ} (hm : 1 ≤ m) (σ : PM m) {a : Fin (2 * m)}
    (ha0 : a ≠ v0 hm) : (flip0Step hm σ a).val (v0 hm) = a := by
  simp only [flip0Step, conjPM, FpfInv.congr_val_apply]
  have hv_ne : v0 hm ≠ σ.val (v0 hm) := (σ.ne_self (v0 hm)).symm
  have h1 : (Equiv.swap (σ.val (v0 hm)) a).symm (v0 hm) = v0 hm := by
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hv_ne ha0.symm]
  rw [h1, Equiv.swap_apply_left]

lemma flip0Step_apply_other {m : ℕ} (hm : 1 ≤ m) (σ : PM m) {a x : Fin (2 * m)}
    (hx0 : x ≠ v0 hm) (hxu : x ≠ σ.val (v0 hm)) (hxa : x ≠ a) (hxsa : x ≠ σ.val a) :
    (flip0Step hm σ a).val x = σ.val x := by
  simp only [flip0Step, conjPM, FpfInv.congr_val_apply]
  rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hxu hxa]
  have hs1 : σ.val x ≠ σ.val (v0 hm) := fun h => hx0 (σ.val.injective h)
  have hs2 : σ.val x ≠ a := fun h => hxsa (by rw [← h, σ.apply_apply])
  rw [Equiv.swap_apply_of_ne_of_ne hs1 hs2]

lemma flip0Step_apply_u {m : ℕ} (hm : 1 ≤ m) (σ : PM m) {a : Fin (2 * m)}
    (ha0 : a ≠ v0 hm) : (flip0Step hm σ a).val (σ.val (v0 hm)) = σ.val a := by
  simp only [flip0Step, conjPM, FpfInv.congr_val_apply]
  rw [Equiv.symm_swap, Equiv.swap_apply_left]
  have hs1 : σ.val a ≠ σ.val (v0 hm) := fun h => ha0 (σ.val.injective h)
  have hs2 : σ.val a ≠ a := σ.ne_self a
  rw [Equiv.swap_apply_of_ne_of_ne hs1 hs2]

/-- Characterization: `flip0Rel hm σ τ` holds iff `τ = flip0Step σ a` for a unique `a ∉ {0, σ 0}`. -/
lemma flip0Rel_iff_flip0Step {m : ℕ} (hm : 2 ≤ m) (σ τ : PM m) :
    flip0Rel hm σ τ ↔
      (τ.val (v0 (by omega)) ≠ v0 (by omega) ∧
       τ.val (v0 (by omega)) ≠ σ.val (v0 (by omega)) ∧
       τ = flip0Step (by omega) σ (τ.val (v0 (by omega)))) := by
  have hm1 : 1 ≤ m := by omega
  let z := v0 hm1
  let u := σ.val z
  let a := τ.val z
  constructor
  · rintro ⟨hflip, hne⟩
    refine ⟨τ.ne_self z, hne.symm, ?_⟩
    obtain ⟨E, ⟨hEσ, hEτ⟩, _⟩ := existsUnique_subMatch_of_flip hm hflip
    -- Show z, u, a, σ a are the 4 elements outside E.val.support
    have hz_not : z ∉ E.val.support := fun hmE => hne ((hEσ z hmE).trans (hEτ z hmE).symm)
    have hu_not : u ∉ E.val.support := fun hmE => by
      have h1 := hEσ u hmE
      rw [show σ.val u = z from σ.apply_apply z] at h1
      exact hz_not (h1 ▸ E.apply_mem_support hmE)
    have ha_not : a ∉ E.val.support := fun hmE => by
      have h1 := hEτ a hmE
      rw [show τ.val a = z from τ.apply_apply z] at h1
      exact hz_not (h1 ▸ E.apply_mem_support hmE)
    have hsa_not : σ.val a ∉ E.val.support := fun hmE => by
      have h1 := hEσ (σ.val a) hmE
      rw [σ.apply_apply] at h1
      exact ha_not (h1 ▸ E.apply_mem_support hmE)
    have hcard4 : (E.val.supportᶜ : Finset (Fin (2 * m))).card = 4 := by
      rw [Finset.card_compl, Fintype.card_fin, E.prop.2]; omega
    have h4distinct : ({z, u, a, σ.val a} : Finset (Fin (2 * m))).card = 4 := by
      have hzu : z ≠ u := (σ.ne_self z).symm
      have hza : z ≠ a := (τ.ne_self z).symm
      have hzsa : z ≠ σ.val a := fun h => hne (by
        have := congrArg σ.val h; simpa [u, σ.apply_apply] using this)
      have hua : u ≠ a := hne
      have husa : u ≠ σ.val a := fun h => hza (σ.val.injective h)
      have hasa : a ≠ σ.val a := (σ.ne_self a).symm
      rw [Finset.card_insert_of_notMem (by simp [hzu, hza, hzsa]),
          Finset.card_insert_of_notMem (by simp [hua, husa]),
          Finset.card_insert_of_notMem (by simp [hasa]),
          Finset.card_singleton]
    have hcompl_eq : ({z, u, a, σ.val a} : Finset (Fin (2 * m))) = E.val.supportᶜ := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard4, h4distinct])
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_compl]
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hτu : τ.val u = σ.val a := by
      have hmem : τ.val u ∈ ({z, u, a, σ.val a} : Finset (Fin (2 * m))) := by
        rw [hcompl_eq, Finset.mem_compl]
        intro hmE
        have h1 := hEτ (τ.val u) hmE
        rw [τ.apply_apply] at h1
        exact hu_not (h1 ▸ E.apply_mem_support hmE)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3 | h4
      · exact absurd (by have := congrArg τ.val h1; simpa [a, τ.apply_apply] using this) hne
      · exact absurd h2 (τ.ne_self u)
      · exact absurd (by have := congrArg τ.val h3; simpa [a, τ.apply_apply] using this) (σ.ne_self z)
      · exact h4
    apply Subtype.ext; apply Equiv.Perm.ext; intro x
    by_cases hxE : x ∈ E.val.support
    · have hxnot : x ∉ ({z, u, a, σ.val a} : Finset (Fin (2 * m))) := by
        rw [hcompl_eq, Finset.mem_compl]; exact not_not.mpr hxE
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
      rw [flip0Step_apply_other hm1 σ hxnot.1 hxnot.2.1 hxnot.2.2.1 hxnot.2.2.2]
      exact (hEτ x hxE).trans (hEσ x hxE).symm
    · have hx4 : x ∈ ({z, u, a, σ.val a} : Finset (Fin (2 * m))) := by
        rw [hcompl_eq, Finset.mem_compl]; exact hxE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
      rcases hx4 with rfl | rfl | rfl | rfl
      · exact (flip0Step_apply_v0 hm1 σ (τ.ne_self z)).symm
      · rw [hτu, flip0Step_apply_u hm1 σ (τ.ne_self z)]
      · rw [show τ.val a = z from τ.apply_apply z]
        have h1 := congrArg (flip0Step hm1 σ a).val (flip0Step_apply_v0 hm1 σ (τ.ne_self z))
        rw [(flip0Step hm1 σ a).apply_apply] at h1
        exact h1
      · have h1 : τ.val (σ.val a) = u := by
          have := congrArg τ.val hτu; rw [τ.apply_apply] at this; exact this.symm
        have h2 : (flip0Step hm1 σ a).val (σ.val a) = u := by
          have := congrArg (flip0Step hm1 σ a).val (flip0Step_apply_u hm1 σ (τ.ne_self z))
          rw [(flip0Step hm1 σ a).apply_apply] at this; exact this.symm
        exact h1.trans h2.symm
  · rintro ⟨ha0, hau, hτ_eq⟩
    change a ≠ z at ha0
    change a ≠ u at hau
    refine ⟨?_, hau.symm⟩
    rw [pmRel_flip_iff hm, hτ_eq]
    have hsupp : (σ.val * (flip0Step hm1 σ a).val).support = {z, u, a, σ.val a} := by
      ext x
      simp only [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, Finset.mem_insert, Finset.mem_singleton]
      by_cases hx4 : x = z ∨ x = u ∨ x = a ∨ x = σ.val a
      · refine ⟨fun _ => hx4, fun _ => ?_⟩
        rcases hx4 with rfl | rfl | rfl | rfl
        · rw [flip0Step_apply_v0 hm1 σ ha0]
          intro h; apply hau; have := congrArg σ.val h; rw [σ.apply_apply] at this; exact this
        · rw [flip0Step_apply_u hm1 σ ha0, σ.apply_apply]; exact hau
        · have hfa : (flip0Step hm1 σ a).val a = z := by
            have := congrArg (flip0Step hm1 σ a).val (flip0Step_apply_v0 hm1 σ ha0)
            rw [(flip0Step hm1 σ a).apply_apply] at this; exact this.symm
          rw [hfa]; exact hau.symm
        · have hfsa : (flip0Step hm1 σ a).val (σ.val a) = u := by
            have := congrArg (flip0Step hm1 σ a).val (flip0Step_apply_u hm1 σ ha0)
            rw [(flip0Step hm1 σ a).apply_apply] at this; exact this.symm
          rw [hfsa, show σ.val u = z from σ.apply_apply z]
          intro h; apply hau; have := congrArg σ.val h; rw [σ.apply_apply] at this; exact this.symm
      · simp only [not_or] at hx4
        rw [flip0Step_apply_other hm1 σ hx4.1 hx4.2.1 hx4.2.2.1 hx4.2.2.2, σ.apply_apply]
        exact ⟨fun hc => absurd rfl hc, fun h => absurd h (by simp [hx4])⟩
    rw [hsupp]
    have hzu : z ≠ u := (σ.ne_self z).symm
    have hzsa : z ≠ σ.val a := fun h => hau (by
      have := congrArg σ.val h; rw [σ.apply_apply] at this; exact this.symm)
    have husa : u ≠ σ.val a := fun h => ha0 (σ.val.injective h).symm
    have hasa : a ≠ σ.val a := (σ.ne_self a).symm
    rw [Finset.card_insert_of_notMem (by simp [hzu, ha0.symm, hzsa]),
        Finset.card_insert_of_notMem (by simp [hau.symm, husa]),
        Finset.card_insert_of_notMem (by simp [hasa]),
        Finset.card_singleton]

/-- Vertex-0 flip operator rewritten as a sum over the `2(m - 1)` targets `a ∉ {0, σ 0}`. -/
lemma A_flip0_apply_eq_sum_target {m : ℕ} (hm : 2 ≤ m) (f : PMVec m) (σ : PM m) :
    A_flip0 m hm f σ =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * m) => a ≠ v0 (by omega) ∧ a ≠ σ.val (v0 (by omega))),
        f (flip0Step (by omega) σ a) := by
  rw [A_flip0_apply, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun a _ => flip0Step (by omega) σ a) ?_ ?_ ?_ ?_
  · intro a ha
    have ⟨ha0, hau⟩ := (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (flip0Rel_iff_flip0Step hm σ _).mpr ?_⟩
    rw [flip0Step_apply_v0 (by omega) σ ha0]
    exact ⟨ha0, hau, rfl⟩
  · intro a ha b hb heq
    have ha0 := (Finset.mem_filter.mp ha).2.1
    have hb0 := (Finset.mem_filter.mp hb).2.1
    have := congrArg (fun τ : PM m => τ.val (v0 (by omega))) heq
    rwa [flip0Step_apply_v0 (by omega) σ ha0, flip0Step_apply_v0 (by omega) σ hb0] at this
  · intro τ hτ
    obtain ⟨ha0, hau, hτeq⟩ := (flip0Rel_iff_flip0Step hm σ τ).mp (Finset.mem_filter.mp hτ).2
    exact ⟨τ.val (v0 (by omega)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0, hau⟩, hτeq.symm⟩
  · intro _ _; rfl

/-- `A_flip0` is `2(m - 1)`-regular. -/
lemma A_flip0_onesPM {m : ℕ} (hm : 2 ≤ m) :
    A_flip0 m hm (onesPM m) = (2 * ((m : ℝ) - 1)) • onesPM m := by
  ext σ
  rw [A_flip0_apply_eq_sum_target hm, PiLp.smul_apply, smul_eq_mul, onesPM_apply, mul_one]
  simp only [onesPM_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : (Finset.univ.filter (fun a : Fin (2 * m) => a ≠ v0 (by omega) ∧ a ≠ σ.val (v0 (by omega)))) =
      ({v0 (by omega), σ.val (v0 (by omega))} : Finset (Fin (2 * m)))ᶜ := by
    ext a; simp
  rw [hfilt, Finset.card_compl, Finset.card_pair (σ.ne_self (v0 (by omega))).symm, Fintype.card_fin]
  rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- Bilinear `K_3` decomposition of `A_flip0`:
    `∑_{E ∈ M_{m-2}, 0 ∉ E} (∑_{σ ∈ B_E} g σ)(∑_{τ ∈ B_E} f τ) = (m - 1) ⟪g, f⟫ + ⟪g, A_flip0 f⟫`. -/
theorem A_flip0_K3_bilinear {m : ℕ} (hm : 2 ≤ m) (g f : PMVec m) :
    ∑ E ∈ Finset.univ.filter (fun E : PartialMatch m (m - 2) => v0 (by omega) ∉ E.val.support),
      (∑ σ ∈ starPM E, g σ) * (∑ τ ∈ starPM E, f τ) =
      ((m : ℝ) - 1) * inner ℝ g f + inner ℝ g (A_flip0 m hm f) := by
  have hm1 : 1 ≤ m := by omega
  let T0 := Finset.univ.filter (fun E : PartialMatch m (m - 2) => v0 hm1 ∉ E.val.support)
  have hsplit : ∀ E ∈ T0, (∑ σ ∈ starPM E, g σ) * (∑ τ ∈ starPM E, f τ) =
      (∑ σ ∈ starPM E, g σ * f σ) +
      ∑ σ ∈ starPM E, ∑ τ ∈ starPM E, if σ ≠ τ then g σ * f τ else 0 := fun E _ => by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hdiag : ∑ τ ∈ starPM E, (if σ = τ then g σ * f τ else 0) = g σ * f σ := by
      rw [Finset.sum_eq_single σ]
      · simp
      · intro τ _ hne; simp [hne.symm]
      · intro h; exact absurd hσ h
    rw [← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => by by_cases h : σ = τ <;> simp [h]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hdiag_tot : ∑ E ∈ T0, ∑ σ ∈ starPM E, g σ * f σ = ((m : ℝ) - 1) * inner ℝ g f := by
    have hcnt : ∀ σ : PM m, (T0.filter (fun E => subMatch E.val σ.val)).card = m - 1 := by
      intro σ
      let e0 := edgeMatch (v0 hm1) (σ.val (v0 hm1)) (σ.ne_self (v0 hm1)).symm
      let Eσ := (Finset.univ.filter (fun e : PartialMatch m 1 => subMatch e.val σ.val)).erase e0
      have hEσ_card : Eσ.card = m - 1 := by
        have he0_mem : e0 ∈ Finset.univ.filter (fun e : PartialMatch m 1 => subMatch e.val σ.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (subMatch_edgeMatch_iff _ σ).mpr rfl⟩
        simp only [Eσ]
        rw [Finset.card_erase_of_mem he0_mem, card_edges_in_PM σ]
      rw [← hEσ_card]
      symm
      refine Finset.card_bij (fun e he =>
        let S := (e0.val.support ∪ e.val.support)ᶜ
        let ρ := restrictToSet S σ
        have hne : e ≠ e0 := (Finset.mem_erase.mp he).1
        have heσ : subMatch e.val σ.val := (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).2
        have hdisj : Disjoint e0.val.support e.val.support :=
          disjoint_support_edges_of_PM σ ((subMatch_edgeMatch_iff _ σ).mpr rfl) heσ hne.symm
        have hScard : S.card = 2 * (m - 2) := by
          rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, e0.prop.2, e.prop.2, Fintype.card_fin]; omega
        have hSinv : ∀ x ∈ S, σ.val x ∈ S := fun x hx => by
          rw [Finset.mem_compl, Finset.mem_union] at hx ⊢
          rintro (h1 | h2)
          · exact hx (Or.inl (by
              have := ((subMatch_edgeMatch_iff _ σ).mpr rfl) (σ.val x) h1
              rw [σ.apply_apply] at this; exact this ▸ e0.apply_mem_support h1))
          · exact hx (Or.inr (by
              have := heσ (σ.val x) h2; rw [σ.apply_apply] at this; exact this ▸ e.apply_mem_support h2))
        have hρs : ρ.val.support = S := by
          ext x; simp only [Equiv.Perm.mem_support, ρ, restrictToSet_apply]
          by_cases hx : x ∈ S
          · simp only [hx, hSinv x hx, and_self, ↓reduceIte]; exact ⟨fun _ => trivial, fun _ => σ.ne_self x⟩
          · simp only [hx, false_and, ↓reduceIte]; exact ⟨fun hc => hc rfl, False.elim⟩
        (⟨ρ.val, ρ.prop.1, by rw [hρs, hScard]⟩ : PartialMatch m (m - 2))) ?_ ?_ ?_
      · intro e he
        have hne : e ≠ e0 := (Finset.mem_erase.mp he).1
        have heσ : subMatch e.val σ.val := (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).2
        have hSinv : ∀ x ∈ (e0.val.support ∪ e.val.support)ᶜ, σ.val x ∈ (e0.val.support ∪ e.val.support)ᶜ := fun x hx => by
          rw [Finset.mem_compl, Finset.mem_union] at hx ⊢
          rintro (h1 | h2)
          · exact hx (Or.inl (by
              have := ((subMatch_edgeMatch_iff _ σ).mpr rfl) (σ.val x) h1
              rw [σ.apply_apply] at this; exact this ▸ e0.apply_mem_support h1))
          · exact hx (Or.inr (by
              have := heσ (σ.val x) h2; rw [σ.apply_apply] at this; exact this ▸ e.apply_mem_support h2))
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Equiv.Perm.mem_support]; push Not
          have hnot : v0 hm1 ∉ (e0.val.support ∪ e.val.support)ᶜ := by
            rw [Finset.mem_compl, not_not]
            exact Finset.mem_union_left _ (by rw [edgeMatch_val, Equiv.Perm.support_swap (σ.ne_self (v0 hm1)).symm]; simp)
          change (restrictToSet (e0.val.support ∪ e.val.support)ᶜ σ).val (v0 hm1) = v0 hm1
          rw [restrictToSet_apply]; simp only [hnot, false_and, ↓reduceIte]
        · intro x hx
          have hxS : x ∈ (e0.val.support ∪ e.val.support)ᶜ := by
            by_contra hnot
            exact Equiv.Perm.mem_support.mp hx (by
              change (restrictToSet (e0.val.support ∪ e.val.support)ᶜ σ).val x = x
              rw [restrictToSet_apply]; simp only [hnot, false_and, ↓reduceIte])
          change σ.val x = (restrictToSet (e0.val.support ∪ e.val.support)ᶜ σ).val x
          rw [restrictToSet_apply]; simp only [hxS, hSinv x hxS, and_self, ↓reduceIte]
      · intro e1 he1 e2 he2 hEq
        have he1_ne := (Finset.mem_erase.mp he1).1
        have he2_ne := (Finset.mem_erase.mp he2).1
        have he1σ := (Finset.mem_filter.mp (Finset.mem_erase.mp he1).2).2
        have he2σ := (Finset.mem_filter.mp (Finset.mem_erase.mp he2).2).2
        have hsupp_eq : (e0.val.support ∪ e1.val.support)ᶜ = (e0.val.support ∪ e2.val.support)ᶜ := by
          have hs := congrArg (fun E : PartialMatch m (m - 2) => E.val.support) hEq
          have h1 : ∀ e : PartialMatch m 1, subMatch e.val σ.val →
              (restrictToSet (e0.val.support ∪ e.val.support)ᶜ σ).val.support = (e0.val.support ∪ e.val.support)ᶜ := by
            intro e heσ'
            have hSinv' : ∀ x ∈ (e0.val.support ∪ e.val.support)ᶜ, σ.val x ∈ (e0.val.support ∪ e.val.support)ᶜ := fun x hx => by
              rw [Finset.mem_compl, Finset.mem_union] at hx ⊢
              rintro (h1 | h2)
              · exact hx (Or.inl (by
                  have := ((subMatch_edgeMatch_iff _ σ).mpr rfl) (σ.val x) h1
                  rw [σ.apply_apply] at this; exact this ▸ e0.apply_mem_support h1))
              · exact hx (Or.inr (by
                  have := heσ' (σ.val x) h2; rw [σ.apply_apply] at this; exact this ▸ e.apply_mem_support h2))
            ext x; simp only [Equiv.Perm.mem_support, restrictToSet_apply]
            by_cases hx : x ∈ (e0.val.support ∪ e.val.support)ᶜ
            · simp only [hx, hSinv' x hx, and_self, ↓reduceIte]; exact ⟨fun _ => trivial, fun _ => σ.ne_self x⟩
            · simp only [hx, false_and, ↓reduceIte]; exact ⟨fun hc => hc rfl, False.elim⟩
          rwa [h1 e1 he1σ, h1 e2 he2σ] at hs
        have hunion_eq : e0.val.support ∪ e1.val.support = e0.val.support ∪ e2.val.support := by
          simpa using congrArg Compl.compl hsupp_eq
        by_contra hne12
        obtain ⟨u1, v1, huv1, rfl⟩ := e1.eq_edgeMatch_of_one
        have hu1_in : u1 ∈ e0.val.support ∪ e2.val.support :=
          hunion_eq ▸ Finset.mem_union_right _ (by rw [edgeMatch_val, Equiv.Perm.support_swap huv1]; simp)
        rw [Finset.mem_union] at hu1_in
        rcases hu1_in with h0 | h2
        · exact Finset.disjoint_left.mp
            (disjoint_support_edges_of_PM σ ((subMatch_edgeMatch_iff _ σ).mpr rfl) he1σ he1_ne.symm)
            h0 (by rw [edgeMatch_val, Equiv.Perm.support_swap huv1]; simp)
        · exact Finset.disjoint_left.mp
            (disjoint_support_edges_of_PM σ he1σ he2σ hne12)
            (by rw [edgeMatch_val, Equiv.Perm.support_swap huv1]; simp) h2
      · intro E hE
        have hE0 : v0 hm1 ∉ E.val.support := (Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).2
        have hEσ : subMatch E.val σ.val := (Finset.mem_filter.mp hE).2
        have hσ0 : σ.val (v0 hm1) ∉ E.val.support := fun hmE => by
          have := hEσ (σ.val (v0 hm1)) hmE; rw [σ.apply_apply] at this
          exact hE0 (this ▸ E.apply_mem_support hmE)
        have hrem_card : (E.val.supportᶜ \ e0.val.support).card = 2 := by
          have hsub : e0.val.support ⊆ E.val.supportᶜ := fun x hx => by
            rw [edgeMatch_val, Equiv.Perm.support_swap (σ.ne_self (v0 hm1)).symm] at hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [Finset.mem_compl]; rcases hx with rfl | rfl <;> assumption
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_compl, Fintype.card_fin, E.prop.2, e0.prop.2]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (E.val.supportᶜ \ e0.val.support).card)
        let e := edgeMatch x (σ.val x) (σ.ne_self x).symm
        have he_ne : e ≠ e0 := fun heq => by
          have hx0 : x ∈ e0.val.support := heq ▸ (by rw [edgeMatch_val, Equiv.Perm.support_swap (σ.ne_self x).symm]; simp)
          exact (Finset.mem_sdiff.mp hx).2 hx0
        have heσ : subMatch e.val σ.val := (subMatch_edgeMatch_iff _ σ).mpr rfl
        have hdisj : Disjoint e0.val.support e.val.support :=
          disjoint_support_edges_of_PM σ ((subMatch_edgeMatch_iff _ σ).mpr rfl) heσ he_ne.symm
        have he_sub : e.val.support ⊆ E.val.supportᶜ := fun y hy => by
          rw [edgeMatch_val, Equiv.Perm.support_swap (σ.ne_self x).symm] at hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rw [Finset.mem_compl]
          rcases hy with rfl | rfl
          · exact Finset.mem_compl.mp (Finset.mem_sdiff.mp hx).1
          · intro hmE
            have := hEσ (σ.val x) hmE; rw [σ.apply_apply] at this
            exact Finset.mem_compl.mp (Finset.mem_sdiff.mp hx).1 (this ▸ E.apply_mem_support hmE)
        have hunion : (e0.val.support ∪ e.val.support)ᶜ = E.val.support := by
          have hsub : e0.val.support ∪ e.val.support ⊆ E.val.supportᶜ := Finset.union_subset (fun y hy => by
            rw [edgeMatch_val, Equiv.Perm.support_swap (σ.ne_self (v0 hm1)).symm] at hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rw [Finset.mem_compl]; rcases hy with rfl | rfl <;> assumption) he_sub
          have heqC := Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_compl, Fintype.card_fin, E.prop.2, Finset.card_union_of_disjoint hdisj, e0.prop.2, e.prop.2]; omega)
          rw [heqC, compl_compl]
        refine ⟨e, Finset.mem_erase.mpr ⟨he_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heσ⟩⟩, ?_⟩
        apply Subtype.ext; apply Equiv.Perm.ext; intro y
        change (restrictToSet (e0.val.support ∪ e.val.support)ᶜ σ).val y = E.val y
        rw [hunion, restrictToSet_apply]
        by_cases hy : y ∈ E.val.support
        · have hσy : σ.val y ∈ E.val.support := by rw [hEσ y hy]; exact E.apply_mem_support hy
          simp only [hy, hσy, and_self, ↓reduceIte]; exact hEσ y hy
        · simp only [hy, false_and, ↓reduceIte]; exact (Equiv.Perm.notMem_support.mp hy).symm
    simp_rw [starPM, Finset.sum_filter]
    rw [Finset.sum_comm, inner_PMVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt σ, Nat.cast_sub (by omega)]
    push_cast; ring
  have hoff_tot : ∑ E ∈ T0, ∑ σ ∈ starPM E, ∑ τ ∈ starPM E,
      (if σ ≠ τ then g σ * f τ else 0) = inner ℝ g (A_flip0 m hm f) := by
    simp_rw [starPM, Finset.sum_filter]
    have h1 : ∀ E : PartialMatch m (m - 2),
        ∑ σ : PM m, (if subMatch E.val σ.val then ∑ τ : PM m,
          if subMatch E.val τ.val then if σ ≠ τ then g σ * f τ else 0 else 0 else 0) =
        ∑ σ : PM m, ∑ τ : PM m,
          if subMatch E.val σ.val ∧ subMatch E.val τ.val ∧ σ ≠ τ then g σ * f τ else 0 := fun E => by
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases hs : subMatch E.val σ.val
      · simp only [hs, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun τ _ => by by_cases ht : subMatch E.val τ.val <;> simp [ht]
      · simp [hs]
    simp_rw [h1]
    rw [Finset.sum_comm, inner_PMVec]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm, A_flip0_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hrel : flip0Rel hm σ τ
    · simp only [hrel, ↓reduceIte]
      have hne : σ ≠ τ := fun h => hrel.2 (h ▸ rfl)
      obtain ⟨E0, ⟨hE0σ, hE0τ⟩, huniq⟩ := existsUnique_subMatch_of_flip hm hrel.1
      have hE0_T0 : E0 ∈ T0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmE =>
        hrel.2 ((hE0σ _ hmE).trans (hE0τ _ hmE).symm)⟩
      rw [Finset.sum_eq_single E0]
      · simp [hE0σ, hE0τ, hne]
      · intro E _ hEne
        have hnot : ¬ (subMatch E.val σ.val ∧ subMatch E.val τ.val ∧ σ ≠ τ) := fun hc =>
          hEne (huniq E ⟨hc.1, hc.2.1⟩)
        simp [hnot]
      · intro h; exact absurd hE0_T0 h
    · simp only [hrel, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun E hE => ?_
      have hnot : ¬ (subMatch E.val σ.val ∧ subMatch E.val τ.val ∧ σ ≠ τ) := by
        rintro ⟨hEσ, hEτ, hne⟩
        apply hrel
        refine ⟨pmRel_flip_of_mem_starPM hm E hEσ hEτ hne, fun heq0 => hne ?_⟩
        -- If σ 0 = τ 0 and both contain E (0 ∉ E), they agree on 2(m-2)+2 vertices, hence all 2m!
        have h0not : v0 hm1 ∉ E.val.support := (Finset.mem_filter.mp hE).2
        have hσ0not : σ.val (v0 hm1) ∉ E.val.support := fun hmE => by
          have := hEσ _ hmE; rw [σ.apply_apply] at this; exact h0not (this ▸ E.apply_mem_support hmE)
        have hrem : (E.val.supportᶜ \ {v0 hm1, σ.val (v0 hm1)}).card = 2 := by
          have hsub : ({v0 hm1, σ.val (v0 hm1)} : Finset (Fin (2 * m))) ⊆ E.val.supportᶜ := fun y hy => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rw [Finset.mem_compl]; rcases hy with rfl | rfl <;> assumption
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_compl, Fintype.card_fin, E.prop.2,
              Finset.card_pair (σ.ne_self (v0 hm1)).symm]; omega
        obtain ⟨x, y, hxy, hrem_eq⟩ := Finset.card_eq_two.mp hrem
        have hboth_swap : ∀ (ρ : PM m), subMatch E.val ρ.val → ρ.val (v0 hm1) = σ.val (v0 hm1) →
            ρ.val x = y ∧ ρ.val y = x := fun ρ hEρ hρ0 => by
          have hclosed : ∀ z ∈ ({x, y} : Finset (Fin (2 * m))), ρ.val z ∈ ({x, y} : Finset (Fin (2 * m))) := fun z hz => by
            rw [← hrem_eq, Finset.mem_sdiff, Finset.mem_compl] at hz ⊢
            refine ⟨fun hmE => hz.1 (by have := hEρ _ hmE; rw [ρ.apply_apply] at this; exact this ▸ E.apply_mem_support hmE), ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz ⊢
            exact ⟨fun h1 => hz.2.2 (by have := congrArg ρ.val h1; simpa [ρ.apply_apply, hρ0] using this),
                   fun h2 => hz.2.1 (by have := congrArg ρ.val h2; simpa [ρ.apply_apply, hρ0] using this.trans (by rw [← hρ0, ρ.apply_apply]))⟩
          have hx_in := hclosed x (by simp)
          have hy_in := hclosed y (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
          exact ⟨hx_in.resolve_left (ρ.ne_self x), hy_in.resolve_right (ρ.ne_self y)⟩
        have hσxy := hboth_swap σ hEσ rfl
        have hτxy := hboth_swap τ hEτ heq0.symm
        apply Subtype.ext; apply Equiv.Perm.ext; intro z
        by_cases hzE : z ∈ E.val.support
        · exact (hEσ z hzE).trans (hEτ z hzE).symm
        · by_cases hz0 : z = v0 hm1
          · subst hz0; exact heq0
          · by_cases hzu : z = σ.val (v0 hm1)
            · subst hzu; rw [σ.apply_apply, heq0, τ.apply_apply]
            · have hzxy : z ∈ ({x, y} : Finset (Fin (2 * m))) := by
                rw [← hrem_eq, Finset.mem_sdiff, Finset.mem_compl]
                exact ⟨hzE, by simp [hz0, hzu]⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzxy
              rcases hzxy with rfl | rfl
              · exact hσxy.1.trans hτxy.1.symm
              · exact hσxy.2.trans hτxy.2.symm
      simp [hnot]
  rw [hdiag_tot, hoff_tot]

/-- **`Lemma L5` (Triangle Lower Bound on `A_flip0`):** `⟪f, A_flip0 f⟫ ≥ -(m - 1) * ‖f‖²`. -/
theorem A_flip0_lower_bound {m : ℕ} (hm : 2 ≤ m) (f : PMVec m) :
    -((m : ℝ) - 1) * ‖f‖ ^ 2 ≤ inner ℝ f (A_flip0 m hm f) := by
  have hsq : (0 : ℝ) ≤ ∑ E ∈ Finset.univ.filter (fun E : PartialMatch m (m - 2) => v0 (by omega) ∉ E.val.support),
      (∑ σ ∈ starPM E, f σ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbil := A_flip0_K3_bilinear hm f f
  simp_rw [← sq] at hbil
  rw [real_inner_self_eq_norm_sq] at hbil
  linarith

/-- On the alternating layer `W_ge m (m - 1)` (`= W_{m-1}`), `A_flip0 f = -(m - 1) • f` identically. -/
theorem A_flip0_W_top_eq {m : ℕ} (hm : 2 ≤ m) {f : PMVec m} (hf : f ∈ W_ge m (m - 1)) :
    A_flip0 m hm f = -((m : ℝ) - 1) • f := by
  have hN0 : N_op m (m - 2) f = 0 := by
    have hreq : m - 1 = (m - 2) + 1 := by omega
    rw [hreq, mem_W_ge_succ_iff] at hf
    exact hf
  have hzero : ∀ g : PMVec m, inner ℝ g (A_flip0 m hm f + ((m : ℝ) - 1) • f) = 0 := fun g => by
    rw [inner_add_right, inner_smul_right]
    have hbil := A_flip0_K3_bilinear hm g f
    have hsum0 : ∑ E ∈ Finset.univ.filter (fun E : PartialMatch m (m - 2) => v0 (by omega) ∉ E.val.support),
        (∑ σ ∈ starPM E, g σ) * (∑ τ ∈ starPM E, f τ) = 0 := by
      refine Finset.sum_eq_zero fun E _ => ?_
      have hEf : ∑ τ ∈ starPM E, f τ = 0 := by
        simpa [N_op_apply] using congrFun hN0 E
      rw [hEf, mul_zero]
    linarith
  have hself := hzero (A_flip0 m hm f + ((m : ℝ) - 1) • f)
  rw [real_inner_self_eq_norm_sq] at hself
  have hnorm0 : A_flip0 m hm f + ((m : ℝ) - 1) • f = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hself)
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left hnorm0

/-! ### 2. Block-Diagonal `(m - 1)`-Cycle Operator `A_sub0` and Commuting Factorization -/

/-- Relation `sub0Rel`: `σ` and `τ` share the vertex-0 edge and form a single `2(m-1)`-cycle outside it. -/
def sub0Rel {m : ℕ} (hm : 2 ≤ m) (σ τ : PM m) : Prop :=
  σ.val (v0 (by omega)) = τ.val (v0 (by omega)) ∧
    (σ.val * τ.val).cycleType = doubleGe2 (singleCyclePart (m - 1) (by omega))

instance instDecidableSub0Rel {m : ℕ} (hm : 2 ≤ m) (σ τ : PM m) :
    Decidable (sub0Rel hm σ τ) := by
  unfold sub0Rel; infer_instance

lemma sub0Rel_symm {m : ℕ} (hm : 2 ≤ m) (σ τ : PM m) :
    sub0Rel hm σ τ ↔ sub0Rel hm τ σ := by
  unfold sub0Rel
  have hct : (σ.val * τ.val).cycleType = (τ.val * σ.val).cycleType := by
    rw [← Equiv.Perm.cycleType_inv, mul_inv_rev, σ.inv_eq, τ.inv_eq]
  rw [eq_comm (a := σ.val _), hct]

/-- Block-diagonal `(m - 1)`-cycle operator `A_sub0`. -/
def A_sub0 (m : ℕ) (hm : 2 ≤ m) : PMVec m →ₗ[ℝ] PMVec m where
  toFun f := WithLp.toLp 2 fun σ => ∑ τ : PM m, if sub0Rel hm σ τ then f τ else 0
  map_add' f g := by
    ext σ; change ∑ τ : PM m, (if sub0Rel hm σ τ then f τ + g τ else 0) =
      (∑ τ : PM m, if sub0Rel hm σ τ then f τ else 0) + ∑ τ : PM m, if sub0Rel hm σ τ then g τ else 0
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
  map_smul' c f := by
    ext σ; change ∑ τ : PM m, (if sub0Rel hm σ τ then c * f τ else 0) =
      c * ∑ τ : PM m, if sub0Rel hm σ τ then f τ else 0
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring

lemma A_sub0_apply {m : ℕ} (hm : 2 ≤ m) (f : PMVec m) (σ : PM m) :
    A_sub0 m hm f σ = ∑ τ : PM m, if sub0Rel hm σ τ then f τ else 0 := rfl

lemma A_sub0_isSymmetric {m : ℕ} (hm : 2 ≤ m) : (A_sub0 m hm).IsSymmetric := by
  intro f g
  rw [inner_PMVec, inner_PMVec]
  simp_rw [A_sub0_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : sub0Rel hm σ τ
  · simp [h, (sub0Rel_symm hm σ τ).mp h]
  · simp [h, mt (sub0Rel_symm hm τ σ).mp h]

/-- `A_sub0` acts on every vertex-0 star `B_{{0, u}}` identically as `A_{[m-1]}`. -/
lemma restrictStar_A_sub0 {m : ℕ} (hm : 2 ≤ m) {u : Fin (2 * m)} (hu : v0 (by omega) ≠ u)
    (f : PMVec m) :
    restrictStar (by omega) (edgeMatch (v0 (by omega)) u hu) (A_sub0 m hm f) =
      A_op (singleCyclePart (m - 1) (by omega))
        (restrictStar (by omega) (edgeMatch (v0 (by omega)) u hu) f) := by
  have hm1 : 1 ≤ m := by omega
  let e := edgeMatch (v0 hm1) u hu
  let Φ := (starPM_equiv e hm1).symm
  ext σ'
  change A_sub0 m hm f (Φ σ').val = _
  rw [A_sub0_apply, A_op_apply]
  have hσ0 : (Φ σ').val.val (v0 hm1) = u := (subMatch_edgeMatch_iff hu (Φ σ').val).mp (Φ σ').prop
  have hfilt : ∑ τ : PM m, (if sub0Rel hm (Φ σ').val τ then f τ else 0) =
      ∑ τ ∈ starPM e, if sub0Rel hm (Φ σ').val τ then f τ else 0 := by
    rw [starPM, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hsub : subMatch e.val τ.val
    · simp [hsub]
    · simp only [hsub, ↓reduceIte]
      have hnot : ¬ sub0Rel hm (Φ σ').val τ := fun hr =>
        hsub ((subMatch_edgeMatch_iff hu τ).mpr (hr.1.symm.trans hσ0))
      simp [hnot]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun τ' _ => (Φ τ').val)
    (fun τ' _ => mem_starPM.mpr (Φ τ').prop)
    (fun a _ b _ h => Φ.injective (Subtype.ext h))
    (fun τ hτ => ⟨starPM_equiv e hm1 ⟨τ, mem_starPM.mp hτ⟩, Finset.mem_univ _, by simp [Φ]⟩)
    (fun τ' _ => ?_)
  have hτ0 : (Φ τ').val.val (v0 hm1) = u := (subMatch_edgeMatch_iff hu (Φ τ').val).mp (Φ τ').prop
  have hct := cycleType_starPM_equiv hm1 e (Φ σ') (Φ τ')
  have hinv1 : starPM_equiv e hm1 (Φ σ') = σ' := Equiv.apply_symm_apply _ _
  have hinv2 : starPM_equiv e hm1 (Φ τ') = τ' := Equiv.apply_symm_apply _ _
  rw [hinv1, hinv2] at hct
  have hiff : pmRel (singleCyclePart (m - 1) (by omega)) σ' τ' ↔ sub0Rel hm (Φ σ').val (Φ τ').val := by
    unfold pmRel sub0Rel
    rw [hσ0, hτ0, hct]; simp
  by_cases hr : pmRel (singleCyclePart (m - 1) (by omega)) σ' τ'
  · simp only [hr, hiff.mp hr, ↓reduceIte]; rfl
  · simp only [hr, mt hiff.mpr hr, ↓reduceIte]

/-- Vertex-0 star decomposition of `‖f‖²` and `⟪g, A_sub0 f⟫`. -/
lemma norm_sq_eq_sum_v0_star {m : ℕ} (hm : 1 ≤ m) (f : PMVec m) :
    ‖f‖ ^ 2 = ∑ u : { u : Fin (2 * m) // v0 hm ≠ u },
      ‖restrictStar hm (edgeMatch (v0 hm) u.val u.prop) f‖ ^ 2 := by
  have hstep : ∀ u : { u : Fin (2 * m) // v0 hm ≠ u },
      ‖restrictStar hm (edgeMatch (v0 hm) u.val u.prop) f‖ ^ 2 =
        ∑ σ : PM m, if σ.val (v0 hm) = u.val then (f σ) ^ 2 else 0 := fun u => by
    let e := edgeMatch (v0 hm) u.val u.prop
    rw [norm_sq_PMVec, ← Finset.sum_filter]
    refine Finset.sum_bij (fun σ' _ => ((starPM_equiv e hm).symm σ').val)
      (fun σ' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (subMatch_edgeMatch_iff u.prop _).mp ((starPM_equiv e hm).symm σ').prop⟩)
      (fun a _ b _ h => (starPM_equiv e hm).symm.injective (Subtype.ext h))
      (fun σ hσ => ⟨starPM_equiv e hm ⟨σ, (subMatch_edgeMatch_iff u.prop σ).mpr (Finset.mem_filter.mp hσ).2⟩,
        Finset.mem_univ _, by simp [Equiv.symm_apply_apply]⟩)
      (fun _ _ => rfl)
  simp_rw [hstep]
  rw [Finset.sum_comm, norm_sq_PMVec]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single ⟨σ.val (v0 hm), (σ.ne_self (v0 hm)).symm⟩]
  · simp
  · intro u _ hne; have : σ.val (v0 hm) ≠ u.val := fun h => hne (Subtype.ext h.symm); simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma inner_A_sub0_eq_sum_v0_star {m : ℕ} (hm : 2 ≤ m) (g f : PMVec m) :
    inner ℝ g (A_sub0 m hm f) =
      ∑ u : { u : Fin (2 * m) // v0 (by omega) ≠ u },
        inner ℝ (restrictStar (by omega) (edgeMatch (v0 (by omega)) u.val u.prop) g)
          (A_op (singleCyclePart (m - 1) (by omega))
            (restrictStar (by omega) (edgeMatch (v0 (by omega)) u.val u.prop) f)) := by
  have hm1 : 1 ≤ m := by omega
  have hstep : ∀ u : { u : Fin (2 * m) // v0 hm1 ≠ u },
      inner ℝ (restrictStar hm1 (edgeMatch (v0 hm1) u.val u.prop) g)
        (A_op (singleCyclePart (m - 1) (by omega)) (restrictStar hm1 (edgeMatch (v0 hm1) u.val u.prop) f)) =
        ∑ σ : PM m, if σ.val (v0 hm1) = u.val then g σ * A_sub0 m hm f σ else 0 := fun u => by
    rw [← restrictStar_A_sub0 hm u.prop f]
    let e := edgeMatch (v0 hm1) u.val u.prop
    rw [inner_PMVec, ← Finset.sum_filter]
    refine Finset.sum_bij (fun σ' _ => ((starPM_equiv e hm1).symm σ').val)
      (fun σ' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (subMatch_edgeMatch_iff u.prop _).mp ((starPM_equiv e hm1).symm σ').prop⟩)
      (fun a _ b _ h => (starPM_equiv e hm1).symm.injective (Subtype.ext h))
      (fun σ hσ => ⟨starPM_equiv e hm1 ⟨σ, (subMatch_edgeMatch_iff u.prop σ).mpr (Finset.mem_filter.mp hσ).2⟩,
        Finset.mem_univ _, by simp [Equiv.symm_apply_apply]⟩)
      (fun _ _ => rfl)
  simp_rw [hstep]
  rw [Finset.sum_comm, inner_PMVec]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single ⟨σ.val (v0 hm1), (σ.ne_self (v0 hm1)).symm⟩]
  · simp
  · intro u _ hne; have : σ.val (v0 hm1) ≠ u.val := fun h => hne (Subtype.ext h.symm); simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `A_sub0` is `v_{[m-1]}`-regular. -/
lemma A_sub0_onesPM {m : ℕ} (hm : 2 ≤ m) :
    A_sub0 m hm (onesPM m) = (valency (m - 1) (singleCyclePart (m - 1) (by omega)) : ℝ) • onesPM m := by
  have hm1 : 1 ≤ m := by omega
  ext σ
  let u := σ.val (v0 hm1)
  have hu : v0 hm1 ≠ u := (σ.ne_self (v0 hm1)).symm
  let e := edgeMatch (v0 hm1) u hu
  have hσe : subMatch e.val σ.val := (subMatch_edgeMatch_iff hu σ).mpr rfl
  let σ' := starPM_equiv e hm1 ⟨σ, hσe⟩
  have h1 := congrArg (fun v : PMVec (m - 1) => v σ') (restrictStar_A_sub0 hm hu (onesPM m))
  have hlhs : restrictStar hm1 e (A_sub0 m hm (onesPM m)) σ' = A_sub0 m hm (onesPM m) σ := by
    simp [restrictStar, σ', Equiv.symm_apply_apply]
  have hrhs_ones : restrictStar hm1 e (onesPM m) = onesPM (m - 1) := by ext τ'; rfl
  rw [hlhs, hrhs_ones, A_op_apply] at h1
  rw [h1, PiLp.smul_apply, smul_eq_mul, onesPM_apply, mul_one]
  simp only [onesPM_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_pmRel]

/-! ### 3. Cycle-Deletion / Cycle-Insertion Helpers & Commuting Factorization -/

/-- Multiplying a cycle `c` on the left by `swap x (c x)` (`x ∈ c.support`) deletes `x` from the cycle. -/
private lemma swap_mul_isCycle_delete {α : Type*} [Fintype α] [DecidableEq α]
    {c : Equiv.Perm α} (hc : c.IsCycle) {x : α} (hx : x ∈ c.support) :
    (c.support.card = 2 → Equiv.swap x (c x) * c = 1) ∧
    (3 ≤ c.support.card →
      (Equiv.swap x (c x) * c).IsCycle ∧
      (Equiv.swap x (c x) * c).support = c.support.erase x) := by
  let c' := Equiv.swap x (c x) * c
  have hcx_ne : c x ≠ x := Equiv.Perm.mem_support.mp hx
  have hord : orderOf c = c.support.card := hc.orderOf
  have hc_pow_eq : ∀ y ∈ c.support, ∃ r : ℕ, r < orderOf c ∧ (c ^ r) x = y := fun y hy => by
    obtain ⟨k, hk⟩ := hc.sameCycle hcx_ne (Equiv.Perm.mem_support.mp hy)
    have hpos : 0 < orderOf c := orderOf_pos c
    let r : ℕ := (k % (orderOf c : ℤ)).toNat
    have hr_lt : r < orderOf c := by
      have h1 : 0 ≤ k % (orderOf c : ℤ) := Int.emod_nonneg k (by omega)
      have h2 : k % (orderOf c : ℤ) < (orderOf c : ℤ) := Int.emod_lt_of_pos k (by omega)
      omega
    refine ⟨r, hr_lt, ?_⟩
    have hmod : (r : ℤ) = k % (orderOf c : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
    have hpow : c ^ k = c ^ (r : ℤ) := by
      rw [hmod, zpow_mod_orderOf]
    rw [← zpow_natCast, ← hpow, hk]
  have hpow_ne_x : ∀ j : ℕ, 0 < j → j < orderOf c → (c ^ j) x ≠ x := fun j hj0 hjlt hfix => by
    have hpow1 : c ^ j = 1 := by
      apply Equiv.Perm.ext; intro y
      by_cases hy : y ∈ c.support
      · obtain ⟨r, _, rfl⟩ := hc_pow_eq y hy
        calc (c ^ j) ((c ^ r) x) = (c ^ (j + r)) x := by rw [pow_add]; rfl
          _ = (c ^ r) ((c ^ j) x) := by rw [add_comm, pow_add]; rfl
          _ = (c ^ r) x := by rw [hfix]
      · have hyf : c y = y := Equiv.Perm.notMem_support.mp hy
        have : ∀ k : ℕ, (c ^ k) y = y := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hyf]
        exact this j
    have hdvd : orderOf c ∣ j := orderOf_dvd_iff_pow_eq_one.mpr hpow1
    exact Nat.not_lt.mpr (Nat.le_of_dvd hj0 hdvd) hjlt
  constructor
  · intro hcard2
    have hord2 : orderOf c = 2 := by omega
    have hccx : c (c x) = x := by
      have h1 : (c ^ 2) x = x := by rw [← hord2, pow_orderOf_eq_one]; rfl
      simpa [sq, Equiv.Perm.mul_apply] using h1
    have hsupp2 : c.support = {x, c x} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard2, Finset.card_pair hcx_ne.symm])
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hx
      · rw [Equiv.Perm.mem_support]; intro h; exact hcx_ne (c.injective h)
    apply Equiv.Perm.ext; intro y
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    by_cases hy : y ∈ c.support
    · rw [hsupp2, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · rw [Equiv.swap_apply_right]
      · rw [hccx, Equiv.swap_apply_left]
    · have hyf : c y = y := Equiv.Perm.notMem_support.mp hy
      have hne1 : y ≠ x := fun h => hy (h ▸ hx)
      have hne2 : y ≠ c x := fun h => hy (h ▸ (by rw [Equiv.Perm.mem_support]; intro hf; exact hcx_ne (c.injective hf)))
      rw [hyf, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · intro hcard3
    have hord3 : 3 ≤ orderOf c := by omega
    have hc'x : c' x = x := by change (Equiv.swap x (c x)) (c x) = x; exact Equiv.swap_apply_right _ _
    have hccx_ne : c (c x) ≠ x := by
      have := hpow_ne_x 2 (by omega) (by omega); simpa [sq, Equiv.Perm.mul_apply] using this
    have hsupp : c'.support = c.support.erase x := by
      ext y
      simp only [Equiv.Perm.mem_support, Finset.mem_erase]
      by_cases hyx : y = x
      · subst hyx; simp [hc'x]
      · simp only [hyx, ne_eq, not_false_eq_true, true_and]
        by_cases hy : c y = y
        · have hy_ne_cx : y ≠ c x := fun h => hcx_ne (c.injective (by rw [← h, hy]))
          simp [c', Equiv.Perm.mul_apply, hy, Equiv.swap_apply_of_ne_of_ne hyx hy_ne_cx]
        · refine ⟨fun _ => hy, fun _ => ?_⟩
          simp only [c', Equiv.Perm.mul_apply]
          by_cases hcy : c y = x
          · rw [hcy, Equiv.swap_apply_left]
            intro h; exact hccx_ne (by rw [h, hcy])
          · have hcy_ne_cx : c y ≠ c x := fun h => hyx (c.injective h)
            rw [Equiv.swap_apply_of_ne_of_ne hcy hcy_ne_cx]; exact hy
    have hstep_pow : ∀ j : ℕ, j < orderOf c - 1 → (c' ^ j) (c x) = (c ^ (j + 1)) x := fun j => by
      induction j with
      | zero => intro _; simp
      | succ j ihj =>
        intro hj
        rw [pow_succ', Equiv.Perm.mul_apply, ihj (by omega)]
        have hstep : (c ^ (j + 2)) x = c ((c ^ (j + 1)) x) := by rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hstep]
        simp only [c', Equiv.Perm.mul_apply]
        have hne1 : c ((c ^ (j + 1)) x) ≠ x := by rw [← hstep]; exact hpow_ne_x (j + 2) (by omega) (by omega)
        have hne2 : c ((c ^ (j + 1)) x) ≠ c x := fun h =>
          hpow_ne_x (j + 1) (by omega) (by omega) (c.injective h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    refine ⟨⟨c x, ?_, fun y hy => ?_⟩, hsupp⟩
    · rw [← Equiv.Perm.mem_support, hsupp, Finset.mem_erase]
      exact ⟨hcx_ne, by rw [Equiv.Perm.mem_support]; intro h; exact hcx_ne (c.injective h)⟩
    · have hy_er : y ∈ c.support.erase x := hsupp ▸ Equiv.Perm.mem_support.mpr hy
      obtain ⟨hyx, hyc⟩ := Finset.mem_erase.mp hy_er
      obtain ⟨r, hrlt, hry⟩ := hc_pow_eq y hyc
      have hrpos : 1 ≤ r := by
        by_contra h0; have : r = 0 := by omega
        subst this; simp at hry; exact hyx hry.symm
      refine ⟨((r - 1 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, hstep_pow (r - 1) (by omega)]
      have : r - 1 + 1 = r := by omega
      rw [this, hry]

/-- Multiplying a cycle `d` on the left by `swap x y` (`x ∉ d.support`, `y ∈ d.support`) inserts `x`. -/
private lemma swap_mul_isCycle_insert {α : Type*} [Fintype α] [DecidableEq α]
    {d : Equiv.Perm α} (hd : d.IsCycle) {x y : α} (hx : x ∉ d.support) (hy : y ∈ d.support) :
    (Equiv.swap x y * d).IsCycle ∧
    (Equiv.swap x y * d).support = insert x d.support := by
  let c := Equiv.swap x y * d
  have hxy : x ≠ y := fun h => hx (h ▸ hy)
  have hdy_ne : d y ≠ y := Equiv.Perm.mem_support.mp hy
  have hdx : d x = x := Equiv.Perm.notMem_support.mp hx
  have hord : orderOf d = d.support.card := hd.orderOf
  have hd_pow_eq : ∀ z ∈ d.support, ∃ r : ℕ, r < orderOf d ∧ (d ^ r) y = z := fun z hz => by
    obtain ⟨k, hk⟩ := hd.sameCycle hdy_ne (Equiv.Perm.mem_support.mp hz)
    have hpos : 0 < orderOf d := orderOf_pos d
    let r : ℕ := (k % (orderOf d : ℤ)).toNat
    have hr_lt : r < orderOf d := by
      have h1 : 0 ≤ k % (orderOf d : ℤ) := Int.emod_nonneg k (by omega)
      have h2 : k % (orderOf d : ℤ) < (orderOf d : ℤ) := Int.emod_lt_of_pos k (by omega)
      omega
    refine ⟨r, hr_lt, ?_⟩
    have hmod : (r : ℤ) = k % (orderOf d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
    have hpow : d ^ k = d ^ (r : ℤ) := by rw [hmod, zpow_mod_orderOf]
    rw [← zpow_natCast, ← hpow, hk]
  have hpow_ne_y : ∀ j : ℕ, 0 < j → j < orderOf d → (d ^ j) y ≠ y := fun j hj0 hjlt hfix => by
    have hpow1 : d ^ j = 1 := by
      apply Equiv.Perm.ext; intro z
      by_cases hz : z ∈ d.support
      · obtain ⟨r, _, rfl⟩ := hd_pow_eq z hz
        calc (d ^ j) ((d ^ r) y) = (d ^ (j + r)) y := by rw [pow_add]; rfl
          _ = (d ^ r) ((d ^ j) y) := by rw [add_comm, pow_add]; rfl
          _ = (d ^ r) y := by rw [hfix]
      · have hzf : d z = z := Equiv.Perm.notMem_support.mp hz
        have : ∀ k : ℕ, (d ^ k) z = z := fun k => by
          induction k with | zero => rfl | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hzf]
        exact this j
    exact Nat.not_lt.mpr (Nat.le_of_dvd hj0 (orderOf_dvd_iff_pow_eq_one.mpr hpow1)) hjlt
  have hcx : c x = y := by simp [c, Equiv.Perm.mul_apply, hdx]
  have hsupp : c.support = insert x d.support := by
    ext z
    simp only [Equiv.Perm.mem_support, Finset.mem_insert]
    by_cases hzx : z = x
    · subst hzx; simp [hcx, hxy.symm]
    · simp only [hzx, false_or]
      by_cases hz : d z = z
      · have hzy : z ≠ y := fun h => hdy_ne (h ▸ hz)
        simp [c, Equiv.Perm.mul_apply, hz, Equiv.swap_apply_of_ne_of_ne hzx hzy]
      · refine ⟨fun _ => hz, fun _ => ?_⟩
        simp only [c, Equiv.Perm.mul_apply]
        by_cases hdz : d z = y
        · rw [hdz, Equiv.swap_apply_right]; exact Ne.symm hzx
        · have hdz_ne_x : d z ≠ x := fun h => hzx (d.injective (h.trans hdx.symm))
          rw [Equiv.swap_apply_of_ne_of_ne hdz_ne_x hdz]; exact hz
  have hstep_pow : ∀ j : ℕ, j < orderOf d → (c ^ j) y = (d ^ j) y := fun j => by
    induction j with
    | zero => intro _; rfl
    | succ j ihj =>
      intro hj
      rw [pow_succ', Equiv.Perm.mul_apply, ihj (by omega)]
      have hstep : (d ^ (j + 1)) y = d ((d ^ j) y) := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hstep]; simp only [c, Equiv.Perm.mul_apply]
      have hne_y : d ((d ^ j) y) ≠ y := by rw [← hstep]; exact hpow_ne_y (j + 1) (by omega) hj
      have hne_x : d ((d ^ j) y) ≠ x := fun h => hx (by
        rw [← h, Equiv.Perm.mem_support]; intro hf
        have hmem : (d ^ j) y ∈ d.support := by
          have : ∀ k : ℕ, (d ^ k) y ∈ d.support := fun k => by
            induction k with
            | zero => exact hy
            | succ k ihk =>
              rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mem_support]
              intro h0; exact Equiv.Perm.mem_support.mp ihk (d.injective h0)
          exact this j
        exact Equiv.Perm.mem_support.mp hmem (d.injective hf))
      rw [Equiv.swap_apply_of_ne_of_ne hne_x hne_y]
  refine ⟨⟨y, ?_, fun z hz => ?_⟩, hsupp⟩
  · rw [← Equiv.Perm.mem_support, hsupp]; exact Finset.mem_insert_of_mem hy
  · have hzi : z ∈ insert x d.support := hsupp ▸ Equiv.Perm.mem_support.mpr hz
    rw [Finset.mem_insert] at hzi
    rcases hzi with rfl | hzd
    · refine ⟨-1, ?_⟩
      rw [zpow_neg_one]; exact Equiv.symm_apply_eq c |>.mpr hcx.symm
    · obtain ⟨r, hrlt, hrz⟩ := hd_pow_eq z hzd
      exact ⟨(r : ℤ), by rw [zpow_natCast, hstep_pow r hrlt, hrz]⟩

/-- Core algebraic bijection for single-cycle factorization:
    `pmRel [m] σ τ ↔ ∃! ρ, flip0Rel σ ρ ∧ sub0Rel ρ τ` (with `ρ = flip0Step σ (τ 0)`). -/
lemma singleCycle_factor_iff {m : ℕ} (hm : 2 ≤ m) (σ τ : PM m) :
    pmRel (singleCyclePart m (by omega)) σ τ ↔
      (flip0Rel hm σ (flip0Step (by omega) σ (τ.val (v0 (by omega)))) ∧
       sub0Rel hm (flip0Step (by omega) σ (τ.val (v0 (by omega)))) τ) := by
  have hm1 : 1 ≤ m := by omega
  let z := v0 hm1
  let u := σ.val z
  let a := τ.val z
  let ρ := flip0Step hm1 σ a
  have hρ_eq : ρ.val * τ.val = Equiv.swap u a * Equiv.swap z (σ.val a) * (σ.val * τ.val) := by
    have hconj : σ.val * Equiv.swap u a * σ.val = Equiv.swap z (σ.val a) := by
      apply Equiv.Perm.ext; intro x
      have h1 : (σ.val * Equiv.swap u a * σ.val) x = σ.val (Equiv.swap u a (σ.val x)) := by
        simp [Equiv.Perm.mul_apply]
      rw [h1]
      by_cases hxz : x = z
      · subst hxz; simp [u]
      · by_cases hxsa : x = σ.val a
        · subst hxsa; rw [σ.apply_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]; exact σ.apply_apply z
        · have hne1 : σ.val x ≠ u := fun h => hxz (σ.val.injective h)
          have hne2 : σ.val x ≠ a := fun h => hxsa (by rw [← h, σ.apply_apply])
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, σ.apply_apply, Equiv.swap_apply_of_ne_of_ne hxz hxsa]
    have hρv : ρ.val = Equiv.swap u a * σ.val * Equiv.swap u a := by
      apply Equiv.Perm.ext; intro x; simp [ρ, flip0Step, conjPM, FpfInv.congr_val_apply, Equiv.Perm.mul_apply, u, z]
    calc ρ.val * τ.val = Equiv.swap u a * σ.val * (Equiv.swap u a * (σ.val * σ.val)) * τ.val := by
            rw [hρv, σ.prop.1, mul_one]
      _ = Equiv.swap u a * (σ.val * Equiv.swap u a * σ.val) * (σ.val * τ.val) := by group
      _ = Equiv.swap u a * Equiv.swap z (σ.val a) * (σ.val * τ.val) := by rw [hconj]
  constructor
  · intro hrel
    unfold pmRel at hrel
    rw [doubleGe2_singleCyclePart hm] at hrel
    have hcard_f : (σ.val * τ.val).cycleFactorsFinset.card = 2 := by
      have := congrArg Multiset.card hrel
      rw [Equiv.Perm.cycleType_def, Multiset.card_map] at this; simpa using this
    obtain ⟨c1, c2, h12, hfac_eq⟩ := Finset.card_eq_two.mp hcard_f
    have hc_card : ∀ c ∈ (σ.val * τ.val).cycleFactorsFinset, c.support.card = m := fun c hc => by
      have hmem : c.support.card ∈ (σ.val * τ.val).cycleType := by
        rw [Equiv.Perm.cycleType_def, Multiset.mem_map]; exact ⟨c, hc, rfl⟩
      rw [hrel] at hmem; simp at hmem; exact hmem
    have hc1_mem : c1 ∈ (σ.val * τ.val).cycleFactorsFinset := hfac_eq ▸ by simp
    have hc2_mem : c2 ∈ (σ.val * τ.val).cycleFactorsFinset := hfac_eq ▸ by simp
    have hdisj : Equiv.Perm.Disjoint c1 c2 := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint _ hc1_mem hc2_mem h12
    have hprod_π : σ.val * τ.val = c1 * c2 := by
      have hcomm : ((σ.val * τ.val).cycleFactorsFinset : Set (Equiv.Perm (Fin (2 * m)))).Pairwise (Function.onFun Commute id) :=
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint _).imp fun _ _ h => h.commute
      let S2 : Finset (Equiv.Perm (Fin (2 * m))) := {c1, c2}
      have hcomm2 : (S2 : Set (Equiv.Perm (Fin (2 * m)))).Pairwise (Function.onFun Commute id) := by
        simpa only [S2, ← hfac_eq] using hcomm
      have hnc := Equiv.Perm.cycleFactorsFinset_noncommProd (σ.val * τ.val) hcomm
      calc σ.val * τ.val = (σ.val * τ.val).cycleFactorsFinset.noncommProd id hcomm := hnc.symm
        _ = S2.noncommProd id hcomm2 := Finset.noncommProd_congr hfac_eq (fun _ _ => rfl) hcomm
        _ = c1 * c2 := by rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp [h12]), Finset.noncommProd_singleton]; rfl
    have hfull : (σ.val * τ.val).support = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [← Equiv.Perm.sum_cycleType, hrel, Fintype.card_fin]; simp; omega
    have hau : a ≠ u := fun h => by
      have hz_supp : z ∈ (σ.val * τ.val).support := hfull ▸ Finset.mem_univ z
      exact Equiv.Perm.mem_support.mp hz_supp (by
        rw [Equiv.Perm.mul_apply]; change σ.val a = z; rw [h]; exact σ.apply_apply z)
    have ha0 : a ≠ z := τ.ne_self z
    have hflip : flip0Rel hm σ ρ := by
      rw [flip0Rel_iff_flip0Step hm, flip0Step_apply_v0 hm1 σ ha0]
      exact ⟨ha0, hau, rfl⟩
    have hρ0 : ρ.val z = a := flip0Step_apply_v0 hm1 σ ha0
    -- WLOG z ∈ c1.support; then a ∈ c2.support (via cycleFactors_fpf_pair!)
    have hpair1 : σ.val * c1⁻¹ * σ.val = c2 := by
      have hp := cycleFactors_fpf_pair σ τ hc1_mem
      have hmem : σ.val * c1⁻¹ * σ.val ∈ ({c1, c2} : Finset _) := hfac_eq ▸ hp.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hp.2.1
    have hpair2 : σ.val * c2⁻¹ * σ.val = c1 := by
      rw [← hpair1]; simp only [mul_inv_rev, inv_inv, σ.inv_eq]
      calc σ.val * (σ.val * c1 * σ.val) * σ.val = (σ.val * σ.val) * c1 * (σ.val * σ.val) := by group
        _ = c1 := by rw [σ.prop.1, one_mul, mul_one]
    have hz_in_union : z ∈ c1.support ∨ z ∈ c2.support := by
      have : z ∈ (c1 * c2).support := hprod_π ▸ hfull ▸ Finset.mem_univ z
      rwa [hdisj.support_mul, Finset.mem_union] at this
    have hsub_from : ∀ (d1 d2 : Equiv.Perm (Fin (2 * m))),
        d1 ∈ (σ.val * τ.val).cycleFactorsFinset → d2 ∈ (σ.val * τ.val).cycleFactorsFinset →
        Equiv.Perm.Disjoint d1 d2 → σ.val * τ.val = d1 * d2 → σ.val * d1⁻¹ * σ.val = d2 →
        z ∈ d1.support → (ρ.val * τ.val).cycleType = doubleGe2 (singleCyclePart (m - 1) (by omega)) := by
      intro d1 d2 hd1 hd2 hdisjd hπd hpd hzd1
      have hd1_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hd1).1
      have hd2_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hd2).1
      have hd1_eq := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hd1).2
      have hd2_eq := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hd2).2
      have hd1_card : d1.support.card = m := hc_card d1 hd1
      have hd2_card : d2.support.card = m := hc_card d2 hd2
      have hd1z : d1 z = σ.val a := by rw [hd1_eq z hzd1, Equiv.Perm.mul_apply]
      have had2 : a ∈ d2.support := by
        rw [← hpd, Equiv.Perm.mem_support]
        intro hfix
        have h1 : d1⁻¹ (σ.val a) = z := by
          have := congrArg (fun y => d1⁻¹ y) hd1z; simpa [Equiv.Perm.inv_def] using this.symm
        simp only [Equiv.Perm.mul_apply, h1] at hfix
        exact hau hfix.symm
      have hd2a : d2 a = u := by rw [hd2_eq a had2, Equiv.Perm.mul_apply, show τ.val a = z from τ.apply_apply z]
      have hdisj_s := Equiv.Perm.disjoint_iff_disjoint_support.mp hdisjd
      have hsw1_sub : (Equiv.swap z (σ.val a)).support ⊆ d1.support := by
        rw [Equiv.Perm.support_swap (by rw [← hd1z]; exact (Equiv.Perm.mem_support.mp hzd1).symm)]
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hzd1
        · rw [← hd1z, Equiv.Perm.mem_support]; intro h; exact Equiv.Perm.mem_support.mp hzd1 (d1.injective h)
      have hsw2_sub : (Equiv.swap u a).support ⊆ d2.support := by
        rw [Equiv.Perm.support_swap hau.symm]
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · rw [← hd2a, Equiv.Perm.mem_support]; intro h; exact Equiv.Perm.mem_support.mp had2 (d2.injective h)
        · exact had2
      have hsw_d1_disj : Equiv.Perm.Disjoint (Equiv.swap z (σ.val a)) d2 :=
        Equiv.Perm.disjoint_iff_disjoint_support.mpr (Finset.disjoint_of_subset_left hsw1_sub hdisj_s)
      have hsw_d2_disj : Equiv.Perm.Disjoint (Equiv.swap u a) d1 :=
        Equiv.Perm.disjoint_iff_disjoint_support.mpr (Finset.disjoint_of_subset_left hsw2_sub hdisj_s.symm)
      have hsw_sw_disj : Equiv.Perm.Disjoint (Equiv.swap u a) (Equiv.swap z (σ.val a)) :=
        Equiv.Perm.disjoint_iff_disjoint_support.mpr (hdisj_s.symm.mono hsw2_sub hsw1_sub)
      have hρτ_split : ρ.val * τ.val = (Equiv.swap z (d1 z) * d1) * (Equiv.swap a (d2 a) * d2) := by
        rw [hρ_eq, hπd, hd1z, hd2a, Equiv.swap_comm a u]
        calc Equiv.swap u a * Equiv.swap z (σ.val a) * (d1 * d2)
            = Equiv.swap z (σ.val a) * (Equiv.swap u a * d1) * d2 := by
                rw [hsw_sw_disj.commute.eq]; group
          _ = Equiv.swap z (σ.val a) * (d1 * Equiv.swap u a) * d2 := by
                rw [hsw_d2_disj.commute.eq]
          _ = (Equiv.swap z (σ.val a) * d1) * (Equiv.swap u a * d2) := by group
      have hdel1 := swap_mul_isCycle_delete hd1_cyc hzd1
      have hdel2 := swap_mul_isCycle_delete hd2_cyc had2
      by_cases hm2 : m = 2
      · subst hm2
        rw [hρτ_split, hdel1.1 hd1_card, hdel2.1 hd2_card, mul_one, Equiv.Perm.cycleType_one]
        unfold doubleGe2 singleCyclePart
        have hf1 : Multiset.filter (· ≥ 2) ({1} : Multiset ℕ) = 0 := by rw [Multiset.filter_singleton]; simp
        rw [hf1, add_zero]
      · have hm3 : 3 ≤ m := by omega
        obtain ⟨hc1', hs1'⟩ := hdel1.2 (by omega)
        obtain ⟨hc2', hs2'⟩ := hdel2.2 (by omega)
        have hdisj' : Equiv.Perm.Disjoint (Equiv.swap z (d1 z) * d1) (Equiv.swap a (d2 a) * d2) := by
          rw [Equiv.Perm.disjoint_iff_disjoint_support, hs1', hs2']
          exact hdisj_s.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        rw [hρτ_split, hdisj'.cycleType_mul, hc1'.cycleType, hc2'.cycleType, hs1', hs2',
            Finset.card_erase_of_mem hzd1, Finset.card_erase_of_mem had2, hd1_card, hd2_card,
            doubleGe2_singleCyclePart (by omega)]
        rfl
    refine ⟨hflip, hρ0, ?_⟩
    rcases hz_in_union with hz1 | hz2
    · exact hsub_from c1 c2 hc1_mem hc2_mem hdisj hprod_π hpair1 hz1
    · exact hsub_from c2 c1 hc2_mem hc1_mem hdisj.symm (hprod_π.trans hdisj.commute.eq) hpair2 hz2
  · rintro ⟨hflip, hsub⟩
    have ha0 : a ≠ z := τ.ne_self z
    have hρ0 : ρ.val z = a := flip0Step_apply_v0 hm1 σ ha0
    have hau : a ≠ u := by
      have hne : σ.val (v0 hm1) ≠ ρ.val (v0 hm1) := hflip.2
      change u ≠ ρ.val z at hne
      rw [hρ0] at hne; exact hne.symm
    have hρu : ρ.val u = σ.val a := flip0Step_apply_u hm1 σ ha0
    by_cases hm2 : m = 2
    · subst hm2
      have hf1 : Multiset.filter (· ≥ 2) ({1} : Multiset ℕ) = 0 := by rw [Multiset.filter_singleton]; simp
      have hct0 : (ρ.val * τ.val).cycleType = 0 := by
        have h1 := hsub.2; unfold doubleGe2 singleCyclePart at h1
        change (ρ.val * τ.val).cycleType = Multiset.filter (· ≥ 2) ({1} : Multiset ℕ) + Multiset.filter (· ≥ 2) ({1} : Multiset ℕ) at h1
        rw [hf1, add_zero] at h1; exact h1
      have hρτ_eq : ρ = τ := (pmRel_idPart_iff ρ τ).mp (by
        unfold pmRel doubleGe2 idPart
        have hrep : (Multiset.replicate 2 1).filter (· ≥ 2) = 0 := by
          rw [Multiset.filter_eq_nil]; intro x hx; rw [Multiset.mem_replicate] at hx; omega
        rw [hrep, add_zero]; exact hct0)
      have hfl : pmRel (flipPart 2 (by omega)) σ τ := hρτ_eq ▸ hflip.1
      unfold pmRel at hfl ⊢
      rw [doubleGe2_flipPart (by omega)] at hfl
      rw [doubleGe2_singleCyclePart (by omega)]; exact hfl
    · have hm3 : 3 ≤ m := by omega
      have hct_sub : (ρ.val * τ.val).cycleType = {m - 1, m - 1} := by
        simpa [doubleGe2_singleCyclePart (by omega : 2 ≤ m - 1)] using hsub.2
      have hcard_f : (ρ.val * τ.val).cycleFactorsFinset.card = 2 := by
        have := congrArg Multiset.card hct_sub
        rw [Equiv.Perm.cycleType_def, Multiset.card_map] at this; simpa using this
      obtain ⟨d1, d2, h12, hfac_eq⟩ := Finset.card_eq_two.mp hcard_f
      have hd_card : ∀ d ∈ (ρ.val * τ.val).cycleFactorsFinset, d.support.card = m - 1 := fun d hd => by
        have hmem : d.support.card ∈ (ρ.val * τ.val).cycleType := by
          rw [Equiv.Perm.cycleType_def, Multiset.mem_map]; exact ⟨d, hd, rfl⟩
        rw [hct_sub] at hmem; simp at hmem; exact hmem
      have hd1_mem : d1 ∈ (ρ.val * τ.val).cycleFactorsFinset := hfac_eq ▸ by simp
      have hd2_mem : d2 ∈ (ρ.val * τ.val).cycleFactorsFinset := hfac_eq ▸ by simp
      have hdisj : Equiv.Perm.Disjoint d1 d2 := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint _ hd1_mem hd2_mem h12
      have hprod_sub : ρ.val * τ.val = d1 * d2 := by
        have hcomm : ((ρ.val * τ.val).cycleFactorsFinset : Set (Equiv.Perm (Fin (2 * m)))).Pairwise (Function.onFun Commute id) :=
          (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint _).imp fun _ _ h => h.commute
        let S2 : Finset (Equiv.Perm (Fin (2 * m))) := {d1, d2}
        have hcomm2 : (S2 : Set (Equiv.Perm (Fin (2 * m)))).Pairwise (Function.onFun Commute id) := by
          simpa only [S2, ← hfac_eq] using hcomm
        have hnc := Equiv.Perm.cycleFactorsFinset_noncommProd (ρ.val * τ.val) hcomm
        calc ρ.val * τ.val = (ρ.val * τ.val).cycleFactorsFinset.noncommProd id hcomm := hnc.symm
          _ = S2.noncommProd id hcomm2 := Finset.noncommProd_congr hfac_eq (fun _ _ => rfl) hcomm
          _ = d1 * d2 := by rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp [h12]), Finset.noncommProd_singleton]; rfl
      have hz_fix : (ρ.val * τ.val) z = z := by
        rw [Equiv.Perm.mul_apply]; change ρ.val a = z; rw [← hρ0, ρ.apply_apply]
      have ha_fix : (ρ.val * τ.val) a = a := by simp [Equiv.Perm.mul_apply, show τ.val a = z from τ.apply_apply z, hρ0]
      have hsupp_sub : (ρ.val * τ.val).support = ({z, a} : Finset (Fin (2 * m)))ᶜ := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => Equiv.Perm.mem_support.mp hx (h ▸ hz_fix),
                 fun h => Equiv.Perm.mem_support.mp hx (h ▸ ha_fix)⟩
        · rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair ha0.symm, ← Equiv.Perm.sum_cycleType, hct_sub]
          simp; omega
      have hpair1 : ρ.val * d1⁻¹ * ρ.val = d2 := by
        have hp := cycleFactors_fpf_pair ρ τ hd1_mem
        have hmem : ρ.val * d1⁻¹ * ρ.val ∈ ({d1, d2} : Finset _) := hfac_eq ▸ hp.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left hp.2.1
      have hpair2 : ρ.val * d2⁻¹ * ρ.val = d1 := by
        rw [← hpair1]; simp only [mul_inv_rev, inv_inv, ρ.inv_eq]
        calc ρ.val * (ρ.val * d1 * ρ.val) * ρ.val = (ρ.val * ρ.val) * d1 * (ρ.val * ρ.val) := by group
          _ = d1 := by rw [ρ.prop.1, one_mul, mul_one]
      have hsa_ne_z : σ.val a ≠ z := fun h => hau (by have := congrArg σ.val h; rw [σ.apply_apply] at this; exact this)
      have hsa_in : σ.val a ∈ d1.support ∨ σ.val a ∈ d2.support := by
        have : σ.val a ∈ (d1 * d2).support := by
          rw [← hprod_sub, hsupp_sub, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hsa_ne_z, σ.ne_self a⟩
        rwa [hdisj.support_mul, Finset.mem_union] at this
      have hmain_from : ∀ (e1 e2 : Equiv.Perm (Fin (2 * m))),
          e1 ∈ (ρ.val * τ.val).cycleFactorsFinset → e2 ∈ (ρ.val * τ.val).cycleFactorsFinset →
          Equiv.Perm.Disjoint e1 e2 → ρ.val * τ.val = e1 * e2 → ρ.val * e1⁻¹ * ρ.val = e2 →
          σ.val a ∈ e1.support → pmRel (singleCyclePart m (by omega)) σ τ := by
        intro e1 e2 he1 he2 hdisje hsube hpe hsae1
        have he1_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp he1).1
        have he2_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp he2).1
        have he1_card : e1.support.card = m - 1 := hd_card e1 he1
        have he2_card : e2.support.card = m - 1 := hd_card e2 he2
        have hdisj_s := Equiv.Perm.disjoint_iff_disjoint_support.mp hdisje
        have hz_not1 : z ∉ e1.support := fun hm => by
          have : z ∈ (e1 * e2).support := by rw [hdisje.support_mul]; exact Finset.mem_union_left _ hm
          exact Equiv.Perm.mem_support.mp (hsube ▸ this) hz_fix
        have hz_not2 : z ∉ e2.support := fun hm => by
          have : z ∈ (e1 * e2).support := by rw [hdisje.support_mul]; exact Finset.mem_union_right _ hm
          exact Equiv.Perm.mem_support.mp (hsube ▸ this) hz_fix
        have ha_not1 : a ∉ e1.support := fun hm => by
          have : a ∈ (e1 * e2).support := by rw [hdisje.support_mul]; exact Finset.mem_union_left _ hm
          exact Equiv.Perm.mem_support.mp (hsube ▸ this) ha_fix
        have ha_not2 : a ∉ e2.support := fun hm => by
          have : a ∈ (e1 * e2).support := by rw [hdisje.support_mul]; exact Finset.mem_union_right _ hm
          exact Equiv.Perm.mem_support.mp (hsube ▸ this) ha_fix
        have hue2 : u ∈ e2.support := by
          rw [← hpe, Equiv.Perm.mem_support]; intro hfix
          simp only [Equiv.Perm.mul_apply, hρu] at hfix
          have h1 := congrArg ρ.val hfix
          rw [ρ.apply_apply, hρu] at h1
          have h2 := congrArg e1 h1
          change e1 (e1.symm (σ.val a)) = e1 (σ.val a) at h2
          rw [Equiv.apply_symm_apply] at h2
          exact Equiv.Perm.mem_support.mp hsae1 h2.symm
        have hsw1_sub : (Equiv.swap z (σ.val a)).support ⊆ insert z e1.support := by
          rw [Equiv.Perm.support_swap hsa_ne_z.symm]
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          rcases hy with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr hsae1
        have hsw2_sub : (Equiv.swap a u).support ⊆ insert a e2.support := by
          rw [Equiv.Perm.support_swap hau]
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          rcases hy with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr hue2
        have hins_disj : Disjoint (insert z e1.support) (insert a e2.support) := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          rw [Finset.mem_insert] at hy1 hy2
          rcases hy1 with rfl | h1 <;> rcases hy2 with h2 | h2
          · exact ha0 h2.symm
          · exact hz_not2 h2
          · subst h2; exact ha_not1 h1
          · exact Finset.disjoint_left.mp hdisj_s h1 h2
        have hsw2_e1 : Equiv.Perm.Disjoint (Equiv.swap a u) e1 :=
          Equiv.Perm.disjoint_iff_disjoint_support.mpr
            (hins_disj.symm.mono hsw2_sub (Finset.subset_insert _ _))
        have hπ_split : σ.val * τ.val = (Equiv.swap z (σ.val a) * e1) * (Equiv.swap a u * e2) := by
          have hinv_eq : σ.val * τ.val = Equiv.swap z (σ.val a) * Equiv.swap u a * (ρ.val * τ.val) := by
            calc σ.val * τ.val = (Equiv.swap z (σ.val a) * Equiv.swap u a) *
                  (Equiv.swap u a * Equiv.swap z (σ.val a)) * (σ.val * τ.val) := by
                    simp [mul_assoc]
              _ = Equiv.swap z (σ.val a) * Equiv.swap u a * (ρ.val * τ.val) := by rw [hρ_eq]; group
          rw [hinv_eq, hsube, Equiv.swap_comm u a]
          calc Equiv.swap z (σ.val a) * Equiv.swap a u * (e1 * e2)
              = Equiv.swap z (σ.val a) * (Equiv.swap a u * e1) * e2 := by group
            _ = Equiv.swap z (σ.val a) * (e1 * Equiv.swap a u) * e2 := by rw [hsw2_e1.commute.eq]
            _ = (Equiv.swap z (σ.val a) * e1) * (Equiv.swap a u * e2) := by group
        obtain ⟨hc1', hs1'⟩ := swap_mul_isCycle_insert he1_cyc hz_not1 hsae1
        obtain ⟨hc2', hs2'⟩ := swap_mul_isCycle_insert he2_cyc ha_not2 hue2
        have hdisj' : Equiv.Perm.Disjoint (Equiv.swap z (σ.val a) * e1) (Equiv.swap a u * e2) := by
          rw [Equiv.Perm.disjoint_iff_disjoint_support, hs1', hs2']; exact hins_disj
        unfold pmRel
        rw [hπ_split, hdisj'.cycleType_mul, hc1'.cycleType, hc2'.cycleType, hs1', hs2',
            Finset.card_insert_of_notMem hz_not1, Finset.card_insert_of_notMem ha_not2,
            he1_card, he2_card, show m - 1 + 1 = m by omega, doubleGe2_singleCyclePart hm]
        rfl
      rcases hsa_in with h1 | h2
      · exact hmain_from d1 d2 hd1_mem hd2_mem hdisj hprod_sub hpair1 h1
      · exact hmain_from d2 d1 hd2_mem hd1_mem hdisj.symm (hprod_sub.trans hdisj.commute.eq) hpair2 h2

/-- **`Lemma L5` (Exact Single-Cycle Factorization):** `A_{[m]} = A_flip0 ∘ₗ A_sub0`. -/
theorem A_op_singleCycle_eq_comp {m : ℕ} (hm : 2 ≤ m) :
    A_op (singleCyclePart m (by omega)) = (A_flip0 m hm).comp (A_sub0 m hm) := by
  ext f σ
  rw [A_op_apply, LinearMap.comp_apply, A_flip0_apply]
  simp_rw [A_sub0_apply]
  have hpush : ∀ ρ : PM m,
      (if flip0Rel hm σ ρ then ∑ τ : PM m, if sub0Rel hm ρ τ then f τ else 0 else 0) =
      ∑ τ : PM m, if flip0Rel hm σ ρ ∧ sub0Rel hm ρ τ then f τ else 0 := fun ρ => by
    by_cases h : flip0Rel hm σ ρ <;> simp [h]
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  let ρ0 := flip0Step (by omega) σ (τ.val (v0 (by omega)))
  have huniq : ∀ ρ : PM m, (flip0Rel hm σ ρ ∧ sub0Rel hm ρ τ) → ρ = ρ0 := fun ρ ⟨hfl, hsb⟩ => by
    have h1 := ((flip0Rel_iff_flip0Step hm σ ρ).mp hfl).2.2
    rw [hsb.1] at h1; exact h1
  by_cases hrel : pmRel (singleCyclePart m (by omega)) σ τ
  · simp only [hrel, ↓reduceIte]
    have hρ0 : flip0Rel hm σ ρ0 ∧ sub0Rel hm ρ0 τ := (singleCycle_factor_iff hm σ τ).mp hrel
    rw [Finset.sum_eq_single ρ0]
    · simp only [hρ0, and_self, ↓reduceIte]
    · intro ρ _ hne
      have hnot : ¬ (flip0Rel hm σ ρ ∧ sub0Rel hm ρ τ) := fun hc => hne (huniq ρ hc)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hrel, ↓reduceIte]
    symm; refine Finset.sum_eq_zero fun ρ _ => ?_
    have hnot : ¬ (flip0Rel hm σ ρ ∧ sub0Rel hm ρ τ) := fun hc =>
      hrel ((singleCycle_factor_iff hm σ τ).mpr (by
        have heq := huniq ρ hc
        change flip0Rel hm σ ρ0 ∧ sub0Rel hm ρ0 τ
        rwa [← heq]))
    simp [hnot]

/-- **`Lemma L5` (Commutativity):** `A_flip0 ∘ₗ A_sub0 = A_sub0 ∘ₗ A_flip0`. -/
theorem A_flip0_comm_A_sub0 {m : ℕ} (hm : 2 ≤ m) :
    (A_flip0 m hm).comp (A_sub0 m hm) = (A_sub0 m hm).comp (A_flip0 m hm) := by
  ext f
  have hinner : ∀ g : PMVec m,
      inner ℝ g ((A_flip0 m hm) ((A_sub0 m hm) f) - (A_sub0 m hm) ((A_flip0 m hm) f)) = 0 := fun g => by
    rw [inner_sub_right]
    have h1 : inner ℝ g ((A_sub0 m hm) ((A_flip0 m hm) f)) =
        inner ℝ ((A_flip0 m hm) ((A_sub0 m hm) g)) f := by
      rw [← A_sub0_isSymmetric hm, ← A_flip0_isSymmetric hm]
    have h2 : inner ℝ ((A_flip0 m hm) ((A_sub0 m hm) g)) f = inner ℝ g ((A_flip0 m hm) ((A_sub0 m hm) f)) := by
      have hfac := A_op_singleCycle_eq_comp hm
      have hfg : (A_flip0 m hm) ((A_sub0 m hm) g) = A_op (singleCyclePart m (by omega)) g :=
        (LinearMap.congr_fun hfac g).symm
      have hff : (A_flip0 m hm) ((A_sub0 m hm) f) = A_op (singleCyclePart m (by omega)) f :=
        (LinearMap.congr_fun hfac f).symm
      rw [hfg, hff, A_op_isSymmetric]
    linarith
  have hself := hinner ((A_flip0 m hm) ((A_sub0 m hm) f) - (A_sub0 m hm) ((A_flip0 m hm) f))
  rw [real_inner_self_eq_norm_sq] at hself
  have hzero := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hself))
  exact congrArg (fun v : PMVec m => v _) hzero

/-- Exact single-cycle valency recurrence: `v_{[m]} = 2 * (m - 1) * v_{[m - 1]}` (`m ≥ 2`). -/
theorem valency_singleCycle_succ {m : ℕ} (hm : 2 ≤ m) :
    valency m (singleCyclePart m (by omega)) =
      2 * (m - 1) * valency (m - 1) (singleCyclePart (m - 1) (by omega)) := by
  have h1 := LinearMap.congr_fun (A_op_singleCycle_eq_comp hm) (onesPM m)
  rw [LinearMap.comp_apply, A_sub0_onesPM hm, map_smul, A_flip0_onesPM hm, smul_smul] at h1
  have h2 := congrArg (fun v : PMVec m => v (stdPM m)) h1
  have hlhs : A_op (singleCyclePart m (by omega)) (onesPM m) (stdPM m) =
      (valency m (singleCyclePart m (by omega)) : ℝ) := by
    rw [A_op_apply]; simp [onesPM_apply, card_filter_pmRel]
  rw [hlhs, PiLp.smul_apply, smul_eq_mul, onesPM_apply, mul_one] at h2
  have hnat : ((valency m (singleCyclePart m (by omega)) : ℕ) : ℝ) =
      ((2 * (m - 1) * valency (m - 1) (singleCyclePart (m - 1) (by omega)) : ℕ) : ℝ) := by
    rw [h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  exact_mod_cast hnat

/-! ### 4. `Lemma L6`: Exact Action of `A_μ` on the Alternating Layer `W_{n-1}^{(n)}` -/

/-- Single-cycle alternating layer action: `A_{[m]} f = (v_{[m]} * (-1/2)^{m-1}) • f` on `W_{m-1}`. -/
theorem L6_singleCycle : ∀ (m : ℕ) (hm : 1 ≤ m) (f : PMVec m),
    f ∈ W_ge m (m - 1) →
      A_op (singleCyclePart m hm) f =
        ((valency m (singleCyclePart m hm) : ℝ) * (-1 / 2 : ℝ) ^ (m - 1)) • f := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ k ih =>
    intro hm f hf
    by_cases hk : k = 0
    · subst hk
      have h1 : singleCyclePart 1 hm = idPart 1 := by apply Nat.Partition.ext; rfl
      rw [h1, A_op_idPart, valency_idPart]; simp
    · have hm2 : 2 ≤ k + 1 := by omega
      have hk1 : 1 ≤ k := by omega
      have hsub : A_sub0 (k + 1) hm2 f =
          ((valency k (singleCyclePart k hk1) : ℝ) * (-1 / 2 : ℝ) ^ (k - 1)) • f := by
        ext σ
        let u := σ.val (v0 hm)
        have hu : v0 hm ≠ u := (σ.ne_self (v0 hm)).symm
        let e := edgeMatch (v0 hm) u hu
        have hσe : subMatch e.val σ.val := (subMatch_edgeMatch_iff hu σ).mpr rfl
        let σ' := starPM_equiv e hm ⟨σ, hσe⟩
        have hrest : restrictStar hm e (A_sub0 (k + 1) hm2 f) =
            A_op (singleCyclePart k hk1) (restrictStar hm e f) := restrictStar_A_sub0 hm2 hu f
        have hmem : restrictStar hm e f ∈ W_ge k (k - 1) := by
          have hf' : f ∈ W_ge (k + 1) ((k - 1) + 1) := by
            have : (k - 1) + 1 = (k + 1) - 1 := by omega
            rwa [this]
          exact restrictStar_mem_W_ge hm e hf'
        have hih := ih hk1 (restrictStar hm e f) hmem
        rw [hih] at hrest
        have hev := congrArg (fun v : PMVec k => v σ') hrest
        have hl : restrictStar hm e (A_sub0 (k + 1) hm2 f) σ' = A_sub0 (k + 1) hm2 f σ := by
          simp [restrictStar, σ', Equiv.symm_apply_apply]
        have hr : restrictStar hm e f σ' = f σ := by
          simp [restrictStar, σ', Equiv.symm_apply_apply]
        simpa [hl, hr] using hev
      have hfac := LinearMap.congr_fun (A_op_singleCycle_eq_comp hm2) f
      rw [hfac, LinearMap.comp_apply, hsub, map_smul, A_flip0_W_top_eq hm2 hf, smul_smul]
      congr 1
      have hval : (valency (k + 1) (singleCyclePart (k + 1) hm) : ℝ) =
          2 * (k : ℝ) * (valency k (singleCyclePart k hk1) : ℝ) := by
        have hv := valency_singleCycle_succ hm2
        have hcast : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by simp
        have := congrArg (Nat.cast (R := ℝ)) hv
        simpa [Nat.cast_mul] using this
      rw [hval]
      have hexp : (k + 1) - 1 = (k - 1) + 1 := by omega
      rw [hexp, pow_succ]
      push_cast; ring

/-- **`Lemma L6` (Alternating Layer `W_{n-1}^{(n)}`, Macdonald Ch. VII.2):**
    For all `n ≥ 1`, `μ ⊢ n`, and `f ∈ W_ge n (n - 1)` (`= W_{n-1}^{(n)}`),
    `A_μ f = (v_μ * (-1/2)^{n - ℓ(μ)}) • f`. -/
theorem L6_alternating_layer : ∀ (n : ℕ) (μ : Nat.Partition n) (f : PMVec n),
    f ∈ W_ge n (n - 1) →
      A_op μ f = ((valency n μ : ℝ) * (-1 / 2 : ℝ) ^ (n - μ.parts.card)) • f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro μ f hf
    by_cases hn0 : n = 0
    · subst hn0
      have hμ : μ = idPart 0 := eq_idPart_of_partCount_one_eq μ (by
        have hnil : μ.parts = 0 := by
          by_contra hne; obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
          have := μ.parts_pos ha; have := Multiset.le_sum_of_mem ha; rw [μ.parts_sum] at this; omega
        simp [partCount])
      rw [hμ, A_op_idPart, valency_idPart]; simp
    · by_cases h1 : 1 ∈ μ.parts
      · let μ' := peelOne μ h1
        have hcard_eq : n - μ.parts.card = (n - 1) - μ'.parts.card := by
          have hc := congrArg Multiset.card (Multiset.cons_erase h1)
          rw [Multiset.card_cons] at hc
          have hle : μ.parts.card ≤ n := by
            have h1s : μ.parts.card * 1 ≤ μ.parts.sum := by
              simpa [nsmul_eq_mul] using Multiset.card_nsmul_le_sum (s := μ.parts) (a := 1) (fun x hx => μ.parts_pos hx)
            rw [μ.parts_sum] at h1s; omega
          change n - μ.parts.card = (n - 1) - (μ.parts.erase 1).card
          omega
        let lam : ℝ := (valency n μ : ℝ) * (-1 / 2 : ℝ) ^ (n - μ.parts.card)
        have hzero : ∀ g : PMVec n, inner ℝ g (A_op μ f - lam • f) = 0 := fun g => by
          have hn1 : 1 ≤ n := by omega
          rw [inner_sub_right, inner_smul_right]
          have hr1_pos : (0 : ℝ) < (partCount μ 1 : ℝ) := by exact_mod_cast Multiset.count_pos.mpr h1
          have hpeel := L4_one_part_peeling_bilinear hn1 μ h1 g f
          have hval : (partCount μ 1 : ℝ) * (valency n μ : ℝ) = (n : ℝ) * (valency (n - 1) μ' : ℝ) := by
            exact_mod_cast valency_peelOne hn1 μ h1
          have hterm : ∀ e : PartialMatch n 1,
              inner ℝ (restrictStar hn1 e g) (A_op (peelOne μ h1) (restrictStar hn1 e f)) =
                ((valency (n - 1) μ' : ℝ) * (-1 / 2 : ℝ) ^ (n - μ.parts.card)) *
                  inner ℝ (restrictStar hn1 e g) (restrictStar hn1 e f) := fun e => by
            have hmem : restrictStar hn1 e f ∈ W_ge (n - 1) ((n - 1) - 1) := by
              by_cases hn_eq1 : n = 1
              · have h0 : n - 1 - 1 = 0 := by omega
                rw [h0]; trivial
              · have hf' : f ∈ W_ge n (((n - 1) - 1) + 1) := by
                  have : ((n - 1) - 1) + 1 = n - 1 := by omega
                  rwa [this]
                exact restrictStar_mem_W_ge hn1 e hf'
            rw [ih (n - 1) (by omega) μ' (restrictStar hn1 e f) hmem, inner_smul_right, ← hcard_eq]
          have hinner_sum : ∑ e : PartialMatch n 1,
              inner ℝ (restrictStar hn1 e g) (restrictStar hn1 e f) = (n : ℝ) * inner ℝ g f := by
            have hpol : ∀ x y : PMVec n, inner ℝ x y = (1 / 4 : ℝ) * (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) := fun x y => by
              rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
                  inner_add_left, inner_add_right, inner_add_right,
                  inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y x]; ring
            have hpol' : ∀ (e : PartialMatch n 1),
                inner ℝ (restrictStar hn1 e g) (restrictStar hn1 e f) =
                  (1 / 4 : ℝ) * (‖restrictStar hn1 e (g + f)‖ ^ 2 -
                    ‖restrictStar hn1 e (g - f)‖ ^ 2) := fun e => by
              have hadd : restrictStar hn1 e (g + f) = restrictStar hn1 e g + restrictStar hn1 e f := by
                ext σ'; rfl
              have hsub : restrictStar hn1 e (g - f) = restrictStar hn1 e g - restrictStar hn1 e f := by
                ext σ'; rfl
              rw [hadd, hsub, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
                  inner_add_left, inner_add_right, inner_add_right,
                  inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (restrictStar hn1 e f)]; ring
            simp_rw [hpol']
            rw [← Finset.mul_sum, Finset.sum_sub_distrib,
                norm_sq_restrictStar_sum hn1 (g + f), norm_sq_restrictStar_sum hn1 (g - f), hpol g f]
            ring
          simp_rw [hterm] at hpeel
          rw [← Finset.mul_sum, hinner_sum] at hpeel
          have heq : (partCount μ 1 : ℝ) * inner ℝ g (A_op μ f) = (partCount μ 1 : ℝ) * (lam * inner ℝ g f) := by
            rw [hpeel]; simp only [lam]
            calc (valency (n - 1) μ' : ℝ) * (-1 / 2 : ℝ) ^ (n - μ.parts.card) * ((n : ℝ) * inner ℝ g f)
                = ((n : ℝ) * (valency (n - 1) μ' : ℝ)) * ((-1 / 2 : ℝ) ^ (n - μ.parts.card) * inner ℝ g f) := by ring
              _ = ((partCount μ 1 : ℝ) * (valency n μ : ℝ)) * ((-1 / 2 : ℝ) ^ (n - μ.parts.card) * inner ℝ g f) := by rw [← hval]
              _ = (partCount μ 1 : ℝ) * ((valency n μ : ℝ) * (-1 / 2 : ℝ) ^ (n - μ.parts.card) * inner ℝ g f) := by ring
          have := mul_left_cancel₀ (ne_of_gt hr1_pos) heq
          linarith
        have hself := hzero (A_op μ f - lam • f)
        rw [real_inner_self_eq_norm_sq] at hself
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hself))
      · have hne : μ.parts ≠ 0 := by intro h; have := μ.parts_sum; rw [h] at this; simp at this; omega
        obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
        have hc_pos : 0 < c := μ.parts_pos hc
        have hc2 : 2 ≤ c := by have : c ≠ 1 := fun h => h1 (h ▸ hc); omega
        have hcle : c ≤ n := by have := Multiset.le_sum_of_mem hc; rwa [μ.parts_sum] at this
        let μ' := peelPart μ hc
        have hcard_split : n - μ.parts.card = (c - 1) + ((n - c) - μ'.parts.card) := by
          have hc' := congrArg Multiset.card (Multiset.cons_erase hc)
          rw [Multiset.card_cons] at hc'
          have hμ'card : μ'.parts.card = (μ.parts.erase c).card := rfl
          have hle' : μ'.parts.card ≤ n - c := by
            have h1s : μ'.parts.card * 1 ≤ μ'.parts.sum := by
              simpa [nsmul_eq_mul] using Multiset.card_nsmul_le_sum (s := μ'.parts) (a := 1) (fun x hx => μ'.parts_pos hx)
            rw [μ'.parts_sum] at h1s; omega
          omega
        let lam : ℝ := (valency n μ : ℝ) * (-1 / 2 : ℝ) ^ (n - μ.parts.card)
        have hzero : ∀ g : PMVec n, inner ℝ g (A_op μ f - lam • f) = 0 := fun g => by
          rw [inner_sub_right, inner_smul_right]
          have hrc_pos : (0 : ℝ) < (partCount μ c : ℝ) := by exact_mod_cast Multiset.count_pos.mpr hc
          have hbil := L8_subset_avg_bilinear hc2 μ hc g f
          have hval : (partCount μ c : ℝ) * (valency n μ : ℝ) =
              (Nat.choose n c : ℝ) * (valency c (singleCyclePart c (by omega)) : ℝ) * (valency (n - c) μ' : ℝ) := by
            exact_mod_cast valency_peelPart hc2 μ hc
          have hS_term : ∀ S : { S : Finset (Fin (2 * n)) // S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c) },
              (∑ σ₁ : PM c, ∑ τ₁ : PM c,
                if pmRel (singleCyclePart c (by omega)) σ₁ τ₁ then
                  inner ℝ (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 g σ₁)
                    (A_op (peelPart μ hc) (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f τ₁))
                else 0) =
              ((valency c (singleCyclePart c (by omega)) : ℝ) * (valency (n - c) μ' : ℝ) *
                (-1 / 2 : ℝ) ^ (n - μ.parts.card)) *
                ∑ σ₁ : PM c, inner ℝ (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 g σ₁)
                  (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁) := by
            intro S
            have hScard := (Finset.mem_powersetCard.mp S.prop).2
            have hright : ∀ τ₁ : PM c,
                A_op (peelPart μ hc) (restrictSplit S.val hScard f τ₁) =
                  ((valency (n - c) μ' : ℝ) * (-1 / 2 : ℝ) ^ ((n - c) - μ'.parts.card)) •
                    restrictSplit S.val hScard f τ₁ := fun τ₁ => by
              apply ih (n - c) (by omega) μ'
              by_cases hnc : n = c
              · have h0 : n - c - 1 = 0 := by omega
                rw [h0]; trivial
              · have hmem := L8_restrictSplit_mem_W_ge S.val hScard (by omega : c ≤ n - 1) hf τ₁
                have heq : n - 1 - c = (n - c) - 1 := by omega
                rwa [heq] at hmem
            have hstep1 : (∑ σ₁ : PM c, ∑ τ₁ : PM c,
                if pmRel (singleCyclePart c (by omega)) σ₁ τ₁ then
                  inner ℝ (restrictSplit S.val hScard g σ₁) (A_op (peelPart μ hc) (restrictSplit S.val hScard f τ₁))
                else 0) =
                ((valency (n - c) μ' : ℝ) * (-1 / 2 : ℝ) ^ ((n - c) - μ'.parts.card)) *
                  ∑ σ₂ : PM (n - c), inner ℝ (restrictSplitLeft S.val hScard g σ₂)
                    (A_op (singleCyclePart c (by omega)) (restrictSplitLeft S.val hScard f σ₂)) := by
              have ha : ∀ σ₁ τ₁ : PM c,
                  (if pmRel (singleCyclePart c (by omega)) σ₁ τ₁ then
                    inner ℝ (restrictSplit S.val hScard g σ₁) (A_op (peelPart μ hc) (restrictSplit S.val hScard f τ₁)) else 0) =
                  ((valency (n - c) μ' : ℝ) * (-1 / 2 : ℝ) ^ ((n - c) - μ'.parts.card)) *
                    ∑ σ₂ : PM (n - c),
                      if pmRel (singleCyclePart c (by omega)) σ₁ τ₁ then
                        restrictSplitLeft S.val hScard g σ₂ σ₁ * restrictSplitLeft S.val hScard f σ₂ τ₁
                      else 0 := fun σ₁ τ₁ => by
                by_cases hr : pmRel (singleCyclePart c (by omega)) σ₁ τ₁
                · simp only [hr, ↓reduceIte, hright τ₁, inner_smul_right, inner_PMVec]; rfl
                · simp [hr]
              simp_rw [ha, ← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              have hswap2 : ∑ τ₁ : PM c, ∑ σ₁ : PM c, ∑ σ₂ : PM (n - c),
                  (if pmRel (singleCyclePart c (by omega)) σ₁ τ₁ then
                    restrictSplitLeft S.val hScard g σ₂ σ₁ * restrictSplitLeft S.val hScard f σ₂ τ₁ else 0) =
                  ∑ σ₂ : PM (n - c), ∑ σ₁ : PM c, ∑ τ₁ : PM c,
                    if pmRel (singleCyclePart c (by omega)) σ₁ τ₁ then
                      restrictSplitLeft S.val hScard g σ₂ σ₁ * restrictSplitLeft S.val hScard f σ₂ τ₁ else 0 := by
                have h1' : ∀ τ₁ : PM c, ∑ σ₁ : PM c, ∑ σ₂ : PM (n - c),
                    (if pmRel (singleCyclePart c (by omega)) σ₁ τ₁ then
                      restrictSplitLeft S.val hScard g σ₂ σ₁ * restrictSplitLeft S.val hScard f σ₂ τ₁ else 0) =
                    ∑ σ₂ : PM (n - c), ∑ σ₁ : PM c,
                      if pmRel (singleCyclePart c (by omega)) σ₁ τ₁ then
                        restrictSplitLeft S.val hScard g σ₂ σ₁ * restrictSplitLeft S.val hScard f σ₂ τ₁ else 0 :=
                  fun _ => Finset.sum_comm
                simp_rw [h1']
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun σ₂ _ => Finset.sum_comm
              rw [hswap2]
              refine Finset.sum_congr rfl fun σ₂ _ => ?_
              rw [inner_PMVec]
              refine Finset.sum_congr rfl fun σ₁ _ => ?_
              rw [A_op_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun τ₁ _ => by split_ifs <;> ring
            rw [hstep1]
            have hleft : ∀ σ₂ : PM (n - c),
                A_op (singleCyclePart c (by omega)) (restrictSplitLeft S.val hScard f σ₂) =
                  ((valency c (singleCyclePart c (by omega)) : ℝ) * (-1 / 2 : ℝ) ^ (c - 1)) •
                    restrictSplitLeft S.val hScard f σ₂ := fun σ₂ => by
              apply L6_singleCycle c (by omega)
              have hmem := L8_restrictSplitLeft_mem_W_ge S.val hScard (by omega : n - c ≤ n - 1) hf σ₂
              have heq : n - 1 - (n - c) = c - 1 := by omega
              rwa [heq] at hmem
            simp_rw [hleft, inner_smul_right, ← Finset.mul_sum]
            have hinner_eq : ∑ σ₂ : PM (n - c), inner ℝ (restrictSplitLeft S.val hScard g σ₂) (restrictSplitLeft S.val hScard f σ₂) =
                ∑ σ₁ : PM c, inner ℝ (restrictSplit S.val hScard g σ₁) (restrictSplit S.val hScard f σ₁) := by
              simp_rw [inner_PMVec]; exact Finset.sum_comm
            rw [hinner_eq, hcard_split, pow_add]; ring
          simp_rw [hS_term] at hbil
          rw [← Finset.mul_sum] at hbil
          have hinner_tot : ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).attach,
              ∑ σ₁ : PM c, inner ℝ (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 g σ₁)
                (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁) =
              (Nat.choose n c : ℝ) * inner ℝ g f := by
            have hpol : ∀ x y : PMVec n, inner ℝ x y = (1 / 4 : ℝ) * (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) := fun x y => by
              rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
                  inner_add_left, inner_add_right, inner_add_right,
                  inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y x]; ring
            have hpol' : ∀ (S : { S : Finset (Fin (2 * n)) // S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c) }) (σ₁ : PM c),
                inner ℝ (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 g σ₁)
                  (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁) =
                (1 / 4 : ℝ) * (‖restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 (g + f) σ₁‖ ^ 2 -
                  ‖restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 (g - f) σ₁‖ ^ 2) := fun S σ₁ => by
              have hadd : restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 (g + f) σ₁ =
                  restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 g σ₁ +
                  restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁ := by ext σ₂; rfl
              have hsub : restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 (g - f) σ₁ =
                  restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 g σ₁ -
                  restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁ := by ext σ₂; rfl
              rw [hadd, hsub, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
                  inner_add_left, inner_add_right, inner_add_right,
                  inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (restrictSplit _ _ f σ₁)]; ring
            simp_rw [hpol', ← Finset.mul_sum, Finset.sum_sub_distrib, norm_sq_restrictSplit_sum, hpol g f]
            ring
          rw [hinner_tot] at hbil
          have heq : (partCount μ c : ℝ) * inner ℝ g (A_op μ f) = (partCount μ c : ℝ) * (lam * inner ℝ g f) := by
            rw [hbil]; simp only [lam]
            calc (valency c (singleCyclePart c (by omega)) : ℝ) * (valency (n - c) μ' : ℝ) *
                  (-1 / 2 : ℝ) ^ (n - μ.parts.card) * ((Nat.choose n c : ℝ) * inner ℝ g f)
                = ((Nat.choose n c : ℝ) * (valency c (singleCyclePart c (by omega)) : ℝ) * (valency (n - c) μ' : ℝ)) *
                  ((-1 / 2 : ℝ) ^ (n - μ.parts.card) * inner ℝ g f) := by ring
              _ = ((partCount μ c : ℝ) * (valency n μ : ℝ)) * ((-1 / 2 : ℝ) ^ (n - μ.parts.card) * inner ℝ g f) := by rw [← hval]
              _ = (partCount μ c : ℝ) * ((valency n μ : ℝ) * (-1 / 2 : ℝ) ^ (n - μ.parts.card) * inner ℝ g f) := by ring
          have := mul_left_cancel₀ (ne_of_gt hrc_pos) heq
          linarith
        have hself := hzero (A_op μ f - lam • f)
        rw [real_inner_self_eq_norm_sq] at hself
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hself))

/-! ### 5. Exact Action of `A_flip0` & `A_sub0` on `W_le`, Block-Triangular Upper Bound, and `m = 4` Split -/

private lemma indB_eq_zero_of {n r : ℕ} {E : PartialMatch n r} {σ : PM n}
    (h : ¬ subMatch E.val σ.val) : indB E σ = 0 := by rw [indB_apply]; simp [h]

private lemma indB_eq_one_of {n r : ℕ} {E : PartialMatch n r} {σ : PM n}
    (h : subMatch E.val σ.val) : indB E σ = 1 := by rw [indB_apply]; simp [h]

private lemma conjPartial_swap_apply {m r : ℕ} (a b : Fin (2 * m)) (E : PartialMatch m r)
    (y : Fin (2 * m)) :
    (conjPartial (Equiv.swap a b) E).val y = Equiv.swap a b (E.val (Equiv.swap a b y)) := by
  change (Equiv.swap a b * E.val * (Equiv.swap a b)⁻¹) y = _
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

/-- Flip vertex-0 edge `{v0, E v0}` with the edge of `x ∈ E.support \ {v0, E v0}` inside `E`. -/
def inFlipStep {m r : ℕ} (hm : 1 ≤ m) (E : PartialMatch m r) (x : Fin (2 * m)) : PartialMatch m r :=
  conjPartial (Equiv.swap (E.val (v0 hm)) x) E

/-- Remove the vertex-0 edge `{v0, E v0}` from `E : PartialMatch m r` (`v0 ∈ E.support`, `1 ≤ r`). -/
def dropV0Edge {m r : ℕ} (hm : 1 ≤ m) (E : PartialMatch m r) (hv : v0 hm ∈ E.val.support) :
    PartialMatch m (r - 1) :=
  let w := E.val (v0 hm)
  have hne : v0 hm ≠ w := (Equiv.Perm.mem_support.mp hv).symm
  let sw := Equiv.swap (v0 hm) w
  have hsq : (E.val * sw) * (E.val * sw) = 1 := by
    apply Equiv.Perm.ext; intro y
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, sw]
    by_cases hy0 : y = v0 hm
    · subst hy0; rw [Equiv.swap_apply_left, show E.val w = v0 hm from E.apply_apply (v0 hm),
        Equiv.swap_apply_left, show E.val w = v0 hm from E.apply_apply (v0 hm)]
    · by_cases hyw : y = w
      · subst hyw; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hy0 hyw]
        have hEy0 : E.val y ≠ v0 hm := fun h => hyw (by have := congrArg E.val h; rwa [E.apply_apply] at this)
        have hEyw : E.val y ≠ w := fun h => hy0 (E.val.injective h)
        rw [Equiv.swap_apply_of_ne_of_ne hEy0 hEyw, E.apply_apply]
  have hsupp : (E.val * sw).support = E.val.support \ {v0 hm, w} := by
    ext y
    simp only [Equiv.Perm.mem_support, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or, sw]
    by_cases hy0 : y = v0 hm
    · subst hy0; simp [Equiv.Perm.mul_apply, show E.val w = v0 hm from E.apply_apply (v0 hm)]
    · by_cases hyw : y = w
      · subst hyw; simp [Equiv.Perm.mul_apply, w]
      · simp [Equiv.Perm.mul_apply, hy0, hyw, Equiv.swap_apply_of_ne_of_ne hy0 hyw]
  have hsub : ({v0 hm, w} : Finset (Fin (2 * m))) ⊆ E.val.support := fun y hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hv
    · exact E.apply_mem_support hv
  ⟨E.val * sw, hsq, by
    rw [hsupp, Finset.card_sdiff_of_subset hsub, E.prop.2, Finset.card_pair hne]
    have hge2 : 2 ≤ 2 * r := by
      have := Finset.card_le_card hsub; rw [E.prop.2, Finset.card_pair hne] at this; exact this
    omega⟩

lemma dropV0Edge_support {m r : ℕ} (hm : 1 ≤ m) (E : PartialMatch m r) (hv : v0 hm ∈ E.val.support) :
    (dropV0Edge hm E hv).val.support = E.val.support \ {v0 hm, E.val (v0 hm)} := by
  ext y
  rw [Equiv.Perm.mem_support]
  change (E.val * Equiv.swap (v0 hm) (E.val (v0 hm))) y ≠ y ↔ _
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or, Equiv.Perm.mem_support, Equiv.Perm.mul_apply]
  by_cases hy0 : y = v0 hm
  · subst hy0; simp [E.apply_apply]
  · by_cases hyw : y = E.val (v0 hm)
    · subst hyw; simp
    · simp [hy0, hyw, Equiv.swap_apply_of_ne_of_ne hy0 hyw]

lemma dropV0Edge_apply {m r : ℕ} (hm : 1 ≤ m) (E : PartialMatch m r) (hv : v0 hm ∈ E.val.support)
    {y : Fin (2 * m)} (hy : y ∈ E.val.support \ {v0 hm, E.val (v0 hm)}) :
    (dropV0Edge hm E hv).val y = E.val y := by
  have hne := (Finset.mem_sdiff.mp hy).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
  change (E.val * Equiv.swap (v0 hm) (E.val (v0 hm))) y = E.val y
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]

/-- Symmetric `inFlipRel` adjacency on `M_r^{in} = {E : PartialMatch m r | v0 ∈ E.support}`. -/
def inFlipRel {m r : ℕ} (hm : 1 ≤ m) (E F : PartialMatch m r) : Prop :=
  v0 hm ∈ E.val.support ∧
    ∃ x ∈ E.val.support \ {v0 hm, E.val (v0 hm)}, F = inFlipStep hm E x

instance instDecidableInFlipRel {m r : ℕ} (hm : 1 ≤ m) (E F : PartialMatch m r) :
    Decidable (inFlipRel hm E F) := by
  unfold inFlipRel; infer_instance

lemma inFlipStep_apply_v0 {m r : ℕ} (hm : 1 ≤ m) {E : PartialMatch m r}
    (hv : v0 hm ∈ E.val.support) {x : Fin (2 * m)} (hx : x ∈ E.val.support \ {v0 hm, E.val (v0 hm)}) :
    (inFlipStep hm E x).val (v0 hm) = x := by
  have hxne := (Finset.mem_sdiff.mp hx).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxne
  have hvne : v0 hm ≠ E.val (v0 hm) := (Equiv.Perm.mem_support.mp hv).symm
  rw [inFlipStep, conjPartial_swap_apply, Equiv.swap_apply_of_ne_of_ne hvne (Ne.symm hxne.1), Equiv.swap_apply_left]

lemma inFlipStep_support {m r : ℕ} (hm : 1 ≤ m) {E : PartialMatch m r}
    (hv : v0 hm ∈ E.val.support) {x : Fin (2 * m)} (hx : x ∈ E.val.support \ {v0 hm, E.val (v0 hm)}) :
    (inFlipStep hm E x).val.support = E.val.support := by
  have hxE := (Finset.mem_sdiff.mp hx).1
  have hwE : E.val (v0 hm) ∈ E.val.support := E.apply_mem_support hv
  ext y
  rw [Equiv.Perm.mem_support, Equiv.Perm.mem_support, inFlipStep, conjPartial_swap_apply]
  have hsw_mem : ∀ z, Equiv.swap (E.val (v0 hm)) x z ∈ E.val.support ↔ z ∈ E.val.support := fun z => by
    by_cases h1 : z = E.val (v0 hm)
    · subst h1; simp [hwE, hxE]
    · by_cases h2 : z = x
      · subst h2; simp [hwE, hxE]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hiff : (Equiv.swap (E.val (v0 hm)) x) (E.val ((Equiv.swap (E.val (v0 hm)) x) y)) ≠ y ↔
      E.val ((Equiv.swap (E.val (v0 hm)) x) y) ≠ (Equiv.swap (E.val (v0 hm)) x) y := by
    constructor
    · intro h heq; apply h; rw [heq, Equiv.swap_apply_self]
    · intro h heq; apply h
      have := congrArg (Equiv.swap (E.val (v0 hm)) x) heq
      rwa [Equiv.swap_apply_self] at this
  rw [hiff, ← Equiv.Perm.mem_support, hsw_mem, Equiv.Perm.mem_support]

lemma inFlipRel_symm {m r : ℕ} (hm : 1 ≤ m) (E F : PartialMatch m r) :
    inFlipRel hm E F ↔ inFlipRel hm F E := by
  have hfwd : ∀ A B : PartialMatch m r, inFlipRel hm A B → inFlipRel hm B A := by
    rintro A B ⟨hv, x, hx, rfl⟩
    have hsupp := inFlipStep_support hm hv hx
    have hvB : v0 hm ∈ (inFlipStep hm A x).val.support := hsupp ▸ hv
    have hBv0 : (inFlipStep hm A x).val (v0 hm) = x := inFlipStep_apply_v0 hm hv hx
    have hxne := (Finset.mem_sdiff.mp hx).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxne
    have hw_mem : A.val (v0 hm) ∈ (inFlipStep hm A x).val.support \ {v0 hm, (inFlipStep hm A x).val (v0 hm)} := by
      rw [hsupp, hBv0, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨A.apply_mem_support hv, Equiv.Perm.mem_support.mp hv, Ne.symm hxne.2⟩
    refine ⟨hvB, A.val (v0 hm), hw_mem, ?_⟩
    apply Subtype.ext; apply Equiv.Perm.ext; intro y
    rw [inFlipStep, conjPartial_swap_apply, hBv0, inFlipStep, conjPartial_swap_apply, Equiv.swap_comm x]
    simp
  exact ⟨hfwd E F, hfwd F E⟩

/-- Exact formula for `A_flip0 (indB E)` when `v0 ∈ E.support`. -/
theorem A_flip0_indB_in {m r : ℕ} (hm : 2 ≤ m) (E : PartialMatch m r)
    (hv : v0 (by omega) ∈ E.val.support) :
    A_flip0 m hm (indB E) =
      indB (dropV0Edge (by omega) E hv) - indB E +
      ∑ x ∈ E.val.support \ {v0 (by omega), E.val (v0 (by omega))}, indB (inFlipStep (by omega) E x) := by
  have hm1 : 1 ≤ m := by omega
  let z := v0 hm1
  let w := E.val z
  have hzw : z ≠ w := (Equiv.Perm.mem_support.mp hv).symm
  let E' := dropV0Edge hm1 E hv
  let Sx := E.val.support \ {z, w}
  have hE'_supp : E'.val.support = Sx := dropV0Edge_support hm1 E hv
  have hE'_apply : ∀ y ∈ Sx, E'.val y = E.val y := fun y hy => dropV0Edge_apply hm1 E hv hy
  ext σ
  rw [A_flip0_apply_eq_sum_target hm, PiLp.add_apply, PiLp.sub_apply, pmVec_sum_apply]
  change (∑ a ∈ Finset.univ.filter (fun a : Fin (2 * m) => a ≠ z ∧ a ≠ σ.val z),
      indB E (flip0Step hm1 σ a)) =
      indB E' σ - indB E σ + ∑ x ∈ Sx, indB (inFlipStep hm1 E x) σ
  have hlhs_val : (∑ a ∈ Finset.univ.filter (fun a : Fin (2 * m) => a ≠ z ∧ a ≠ σ.val z),
      indB E (flip0Step hm1 σ a)) =
      if σ.val z ≠ w ∧ subMatch E.val (flip0Step hm1 σ w).val then 1 else 0 := by
    by_cases hσw : σ.val z = w
    · have h0 : ∀ a ∈ Finset.univ.filter (fun a : Fin (2 * m) => a ≠ z ∧ a ≠ σ.val z),
          indB E (flip0Step hm1 σ a) = 0 := fun a ha => by
        have ha0 := (Finset.mem_filter.mp ha).2.1
        have haw : a ≠ w := hσw ▸ (Finset.mem_filter.mp ha).2.2
        exact indB_eq_zero_of fun hsub => haw ((flip0Step_apply_v0 hm1 σ ha0).symm.trans (hsub z hv))
      rw [Finset.sum_eq_zero h0]; simp [hσw]
    · have hw_in : w ∈ Finset.univ.filter (fun a : Fin (2 * m) => a ≠ z ∧ a ≠ σ.val z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw.symm, Ne.symm hσw⟩
      rw [Finset.sum_eq_single w]
      · rw [indB_apply]; simp [hσw]
      · intro a ha haw
        have ha0 := (Finset.mem_filter.mp ha).2.1
        exact indB_eq_zero_of fun hsub => haw ((flip0Step_apply_v0 hm1 σ ha0).symm.trans (hsub z hv))
      · intro h; exact absurd hw_in h
  rw [hlhs_val]
  by_cases hσw : σ.val z = w
  · have hE'iff : subMatch E'.val σ.val ↔ subMatch E.val σ.val := by
      constructor
      · intro h y hy
        by_cases hyz : y = z
        · subst hyz; exact hσw
        · by_cases hyw : y = w
          · subst hyw
            have h1 : σ.val w = z := by rw [← hσw, σ.apply_apply]
            have h2 : E.val w = z := E.apply_apply z
            exact h1.trans h2.symm
          · have hyS : y ∈ Sx := Finset.mem_sdiff.mpr ⟨hy, by simp [hyz, hyw]⟩
            rw [← hE'_apply y hyS]; exact h y (hE'_supp.symm ▸ hyS)
      · intro h y hy
        have hyS : y ∈ Sx := hE'_supp ▸ hy
        rw [hE'_apply y hyS]; exact h y (Finset.mem_sdiff.mp hyS).1
    have hsum0 : ∑ x ∈ Sx, indB (inFlipStep hm1 E x) σ = 0 := by
      refine Finset.sum_eq_zero fun x hx => indB_eq_zero_of fun hsub => ?_
      have h1 := hsub z (inFlipStep_support hm1 hv hx ▸ hv)
      rw [inFlipStep_apply_v0 hm1 hv hx, hσw] at h1
      exact (Finset.mem_sdiff.mp hx).2 (by simp [h1])
    rw [hsum0, add_zero]
    simp only [hσw, ne_eq, not_true_eq_false, false_and, ↓reduceIte, indB_apply, hE'iff]
    split_ifs <;> ring
  · have hE0 : indB E σ = 0 := indB_eq_zero_of fun hsub => hσw (hsub z hv)
    by_cases hσS : σ.val z ∈ Sx
    · have hE'0 : indB E' σ = 0 := indB_eq_zero_of fun hsub => by
        have h1 := hsub (σ.val z) (hE'_supp.symm ▸ hσS)
        rw [σ.apply_apply, hE'_apply _ hσS] at h1
        have h2 := congrArg E.val h1; rw [E.apply_apply] at h2
        exact hσw h2.symm
      have hsum_single : ∑ x ∈ Sx, indB (inFlipStep hm1 E x) σ = indB (inFlipStep hm1 E (σ.val z)) σ := by
        rw [Finset.sum_eq_single (σ.val z)]
        · intro x hx hne
          exact indB_eq_zero_of fun hsub => by
            have h1 := hsub z (inFlipStep_support hm1 hv hx ▸ hv)
            rw [inFlipStep_apply_v0 hm1 hv hx] at h1
            exact hne h1.symm
        · intro h; exact absurd hσS h
      rw [hE0, hE'0, hsum_single, sub_self, zero_add, indB_apply]
      have hiff : subMatch E.val (flip0Step hm1 σ w).val ↔ subMatch (inFlipStep hm1 E (σ.val z)).val σ.val := by
        let g := Equiv.swap w (σ.val z)
        have hgg : ∀ t, g (g t) = t := fun t => Equiv.swap_apply_self w (σ.val z) t
        have hfl_app : ∀ t, (flip0Step hm1 σ w).val t = g (σ.val (g t)) := fun t => by
          simp [flip0Step, conjPM, FpfInv.congr_val_apply, g, z, Equiv.swap_comm]
        have hif_app : ∀ t, (inFlipStep hm1 E (σ.val z)).val t = g (E.val (g t)) := fun t =>
          conjPartial_swap_apply w (σ.val z) E t
        constructor
        · intro h y hy
          have hgy : g y ∈ E.val.support := by
            rw [Equiv.Perm.mem_support] at hy ⊢; intro hf; apply hy
            rw [hif_app, hf, hgg]
          have h1 := h (g y) hgy
          rw [hfl_app, hgg] at h1
          have h2 := congrArg g h1
          rw [hgg] at h2; rw [hif_app]; exact h2
        · intro h y hy
          have hgy : g y ∈ (inFlipStep hm1 E (σ.val z)).val.support := by
            rw [Equiv.Perm.mem_support] at hy ⊢; intro hf; apply hy
            rw [hif_app, hgg] at hf
            have := congrArg g hf; rw [hgg, hgg] at this; exact this
          have h1 := h (g y) hgy
          rw [hif_app, hgg] at h1
          have h2 := congrArg g h1
          rw [hgg] at h2; rw [hfl_app]; exact h2
      simp [hσw, hiff]
    · have hsum0 : ∑ x ∈ Sx, indB (inFlipStep hm1 E x) σ = 0 := by
        refine Finset.sum_eq_zero fun x hx => indB_eq_zero_of fun hsub => ?_
        have h1 := hsub z (inFlipStep_support hm1 hv hx ▸ hv)
        rw [inFlipStep_apply_v0 hm1 hv hx] at h1
        exact hσS (h1 ▸ hx)
      rw [hE0, hsum0, sub_zero, add_zero, indB_apply]
      have hσz_notE : σ.val z ∉ E.val.support := fun hmE =>
        hσS (Finset.mem_sdiff.mpr ⟨hmE, by simp [σ.ne_self z, hσw]⟩)
      have hiff : subMatch E.val (flip0Step hm1 σ w).val ↔ subMatch E'.val σ.val := by
        constructor
        · intro h y hy
          have hyS : y ∈ Sx := hE'_supp ▸ hy
          have hyne := (Finset.mem_sdiff.mp hyS).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyne
          have h1 := h y (Finset.mem_sdiff.mp hyS).1
          have hy_ne_u : y ≠ σ.val z := fun heq => hσz_notE (heq ▸ (Finset.mem_sdiff.mp hyS).1)
          have hy_ne_sw : y ≠ σ.val w := fun heq => by
            have hEy : E.val (σ.val w) ∈ E.val.support := E.apply_mem_support (heq ▸ (Finset.mem_sdiff.mp hyS).1)
            have hfsw : (flip0Step hm1 σ w).val (σ.val w) = σ.val z := by
              have := congrArg (flip0Step hm1 σ w).val (flip0Step_apply_u hm1 σ hzw.symm)
              rw [(flip0Step hm1 σ w).apply_apply] at this; exact this.symm
            rw [heq, hfsw] at h1
            exact hσz_notE (h1 ▸ hEy)
          rw [flip0Step_apply_other hm1 σ hyne.1 hy_ne_u hyne.2 hy_ne_sw] at h1
          rwa [hE'_apply y hyS]
        · intro h y hy
          by_cases hyz : y = z
          · subst hyz; exact flip0Step_apply_v0 hm1 σ hzw.symm
          · by_cases hyw : y = w
            · subst hyw
              have h1 := congrArg (flip0Step hm1 σ w).val (flip0Step_apply_v0 hm1 σ hzw.symm)
              rw [(flip0Step hm1 σ w).apply_apply] at h1
              exact h1.symm.trans (E.apply_apply z).symm
            · have hyS : y ∈ Sx := Finset.mem_sdiff.mpr ⟨hy, by simp [hyz, hyw]⟩
              have hy_ne_u : y ≠ σ.val z := fun heq => hσz_notE (heq ▸ hy)
              have hσy : σ.val y = E.val y := by rw [← hE'_apply y hyS]; exact h y (hE'_supp.symm ▸ hyS)
              have hy_ne_sw : y ≠ σ.val w := fun heq => by
                have := congrArg σ.val heq; rw [σ.apply_apply, hσy] at this
                have h2 := congrArg E.val this; rw [E.apply_apply, show E.val w = z from E.apply_apply z] at h2
                exact hyz h2
              rw [flip0Step_apply_other hm1 σ hyz hy_ne_u hyw hy_ne_sw, hσy]
      simp [hσw, hiff]

/-- Flip edge `{x, E x}` of `E` (`v0 ∉ E.support`) into `{v0, x}` via conjugation by `swap v0 (E x)`. -/
def outToInStep {m r : ℕ} (hm : 1 ≤ m) (E : PartialMatch m r) (x : Fin (2 * m)) : PartialMatch m r :=
  conjPartial (Equiv.swap (v0 hm) (E.val x)) E

lemma outToInStep_apply_v0 {m r : ℕ} (hm : 1 ≤ m) {E : PartialMatch m r}
    (hv : v0 hm ∉ E.val.support) {x : Fin (2 * m)} (hx : x ∈ E.val.support) :
    (outToInStep hm E x).val (v0 hm) = x := by
  have hEx_ne_x : E.val x ≠ x := Equiv.Perm.mem_support.mp hx
  have hx_ne_0 : x ≠ v0 hm := fun h => hv (h ▸ hx)
  rw [outToInStep, conjPartial_swap_apply, Equiv.swap_apply_left, E.apply_apply,
      Equiv.swap_apply_of_ne_of_ne hx_ne_0 hEx_ne_x.symm]

lemma outToInStep_v0_mem {m r : ℕ} (hm : 1 ≤ m) {E : PartialMatch m r}
    (hv : v0 hm ∉ E.val.support) {x : Fin (2 * m)} (hx : x ∈ E.val.support) :
    v0 hm ∈ (outToInStep hm E x).val.support := by
  rw [Equiv.Perm.mem_support, outToInStep_apply_v0 hm hv hx]
  exact fun h => hv (h ▸ hx)

/-- Exact formula for `A_flip0 (indB E)` when `v0 ∉ E.support` (`r ≤ m - 1`). -/
theorem A_flip0_indB_out {m r : ℕ} (hm : 2 ≤ m) (hr : r ≤ m - 1) (E : PartialMatch m r)
    (hv : v0 (by omega) ∉ E.val.support) :
    A_flip0 m hm (indB E) =
      (2 * ((m : ℝ) - (r : ℝ) - 1)) • indB E +
      ∑ x ∈ E.val.support, indB (outToInStep (by omega) E x) := by
  have hm1 : 1 ≤ m := by omega
  let z := v0 hm1
  have hvz : z ∉ E.val.support := hv
  ext σ
  rw [A_flip0_apply_eq_sum_target hm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pmVec_sum_apply]
  change (∑ a ∈ Finset.univ.filter (fun a : Fin (2 * m) => a ≠ z ∧ a ≠ σ.val z),
      indB E (flip0Step hm1 σ a)) =
      2 * ((m : ℝ) - (r : ℝ) - 1) * indB E σ + ∑ x ∈ E.val.support, indB (outToInStep hm1 E x) σ
  by_cases hEσ : subMatch E.val σ.val
  · have hsum0 : ∑ x ∈ E.val.support, indB (outToInStep hm1 E x) σ = 0 := by
      refine Finset.sum_eq_zero fun x hx => indB_eq_zero_of fun hsub => ?_
      have h1 := hsub z (outToInStep_v0_mem hm1 hv hx)
      rw [outToInStep_apply_v0 hm1 hv hx] at h1
      have h2 := hEσ x hx
      rw [← h1, σ.apply_apply] at h2
      exact hvz (h2 ▸ E.apply_mem_support (h1.symm ▸ hx))
    have hσz_notE : σ.val z ∉ E.val.support := fun hmE => by
      have := hEσ (σ.val z) hmE; rw [σ.apply_apply] at this; exact hvz (this ▸ E.apply_mem_support hmE)
    have hiff : ∀ a ∈ Finset.univ.filter (fun a : Fin (2 * m) => a ≠ z ∧ a ≠ σ.val z),
        subMatch E.val (flip0Step hm1 σ a).val ↔ a ∉ E.val.support := fun a ha => by
      have ha0 := (Finset.mem_filter.mp ha).2.1
      constructor
      · intro hsub haE
        have h1 := hsub a haE
        have hfa : (flip0Step hm1 σ a).val a = z := by
          have := congrArg (flip0Step hm1 σ a).val (flip0Step_apply_v0 hm1 σ ha0)
          rw [(flip0Step hm1 σ a).apply_apply] at this; exact this.symm
        rw [hfa] at h1
        exact hvz (h1 ▸ E.apply_mem_support haE)
      · intro ha_notE y hy
        have hyz : y ≠ z := fun h => hvz (h ▸ hy)
        have hyu : y ≠ σ.val z := fun h => hσz_notE (h ▸ hy)
        have hya : y ≠ a := fun h => ha_notE (h ▸ hy)
        have hysa : y ≠ σ.val a := fun h => by
          have := congrArg σ.val h; rw [σ.apply_apply, hEσ y hy] at this
          exact ha_notE (this ▸ E.apply_mem_support hy)
        rw [flip0Step_apply_other hm1 σ hyz hyu hya hysa, hEσ y hy]
    have hcnt : (Finset.univ.filter (fun a : Fin (2 * m) => (a ≠ z ∧ a ≠ σ.val z) ∧ a ∉ E.val.support)).card =
        2 * (m - r - 1) := by
      have heq : Finset.univ.filter (fun a : Fin (2 * m) => (a ≠ z ∧ a ≠ σ.val z) ∧ a ∉ E.val.support) =
          (E.val.support ∪ {z, σ.val z})ᶜ := by
        ext a; simp; tauto
      have hdisj : Disjoint E.val.support ({z, σ.val z} : Finset (Fin (2 * m))) := by
        rw [Finset.disjoint_right]; intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      rw [heq, Finset.card_compl, Finset.card_union_of_disjoint hdisj, E.prop.2,
          Finset.card_pair (σ.ne_self z).symm, Fintype.card_fin]; omega
    have hlhs_eq : ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * m) => a ≠ z ∧ a ≠ σ.val z),
        indB E (flip0Step hm1 σ a) = ((2 * (m - r - 1) : ℕ) : ℝ) := by
      have h1 : ∀ a ∈ Finset.univ.filter (fun a : Fin (2 * m) => a ≠ z ∧ a ≠ σ.val z),
          indB E (flip0Step hm1 σ a) = if a ∉ E.val.support then (1 : ℝ) else 0 := fun a ha => by
        rw [indB_apply]; simp [hiff a ha]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.filter_filter, hcnt]
    rw [hlhs_eq, hsum0, add_zero, indB_eq_one_of hEσ, mul_one]
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  · rw [indB_eq_zero_of hEσ, mul_zero, zero_add]
    by_cases hσE : σ.val z ∈ E.val.support
    · let x0 := σ.val z
      let y0 := E.val x0
      have hx0_ne_z : x0 ≠ z := σ.ne_self z
      have hy0_ne_z : y0 ≠ z := fun h => hvz (h ▸ E.apply_mem_support hσE)
      have hy0_ne_x0 : y0 ≠ x0 := Equiv.Perm.mem_support.mp hσE
      have hσy0_ne_z : σ.val y0 ≠ z := fun h => hy0_ne_x0 (by
        have := congrArg σ.val h; rw [σ.apply_apply] at this; exact this)
      have hσy0_ne_x0 : σ.val y0 ≠ x0 := fun h => hy0_ne_z (by
        have := congrArg σ.val h; rw [σ.apply_apply] at this; exact this.trans (σ.apply_apply z))
      have hrhs_single : ∑ x ∈ E.val.support, indB (outToInStep hm1 E x) σ = indB (outToInStep hm1 E x0) σ := by
        rw [Finset.sum_eq_single x0]
        · intro x hx hne
          exact indB_eq_zero_of fun hsub => by
            have h1 := hsub z (outToInStep_v0_mem hm1 hv hx)
            rw [outToInStep_apply_v0 hm1 hv hx] at h1
            exact hne h1.symm
        · intro h; exact absurd hσE h
      have hlhs_single : ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * m) => a ≠ z ∧ a ≠ σ.val z),
          indB E (flip0Step hm1 σ a) = indB E (flip0Step hm1 σ (σ.val y0)) := by
        rw [Finset.sum_eq_single (σ.val y0)]
        · intro a ha hne
          have ha0 := (Finset.mem_filter.mp ha).2.1
          exact indB_eq_zero_of fun hsub => by
            have h1 := hsub x0 hσE
            rw [flip0Step_apply_u hm1 σ ha0] at h1
            exact hne (by have := congrArg σ.val h1; rwa [σ.apply_apply] at this)
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσy0_ne_z, hσy0_ne_x0⟩) h
      rw [hlhs_single, hrhs_single, indB_apply, indB_apply]
      have hiff : subMatch E.val (flip0Step hm1 σ (σ.val y0)).val ↔ subMatch (outToInStep hm1 E x0).val σ.val := by
        have hout_app : ∀ t, (outToInStep hm1 E x0).val t = Equiv.swap z y0 (E.val (Equiv.swap z y0 t)) := fun t =>
          conjPartial_swap_apply z y0 E t
        have hEz : E.val z = z := Equiv.Perm.notMem_support.mp hvz
        constructor
        · intro hsub t ht
          have ht_or : t = z ∨ t = x0 ∨ (t ∈ E.val.support ∧ t ≠ x0 ∧ t ≠ y0) := by
            by_cases htz : t = z; · exact Or.inl htz
            · by_cases htx : t = x0; · exact Or.inr (Or.inl htx)
              · refine Or.inr (Or.inr ⟨?_, htx, ?_⟩)
                · by_contra hnot
                  have hne_y0 : t ≠ y0 := fun hy => by
                    rw [hy] at ht
                    exact Equiv.Perm.mem_support.mp ht (by rw [hout_app, Equiv.swap_apply_right, hEz, Equiv.swap_apply_left])
                  have htfix : E.val t = t := Equiv.Perm.notMem_support.mp hnot
                  exact Equiv.Perm.mem_support.mp ht (by
                    rw [hout_app, Equiv.swap_apply_of_ne_of_ne htz hne_y0, htfix, Equiv.swap_apply_of_ne_of_ne htz hne_y0])
                · intro hty; subst hty
                  exact Equiv.Perm.mem_support.mp ht (by rw [hout_app, Equiv.swap_apply_right, hEz, Equiv.swap_apply_left])
          rcases ht_or with rfl | rfl | ⟨htE, htx, hty⟩
          · rw [outToInStep_apply_v0 hm1 hv hσE]
          · have h1 := congrArg (outToInStep hm1 E x0).val (outToInStep_apply_v0 hm1 hv hσE)
            rw [(outToInStep hm1 E x0).apply_apply] at h1
            rw [← h1]; exact σ.apply_apply z
          · have htz : t ≠ z := fun h => hvz (h ▸ htE)
            have ht_ne_sy0 : t ≠ σ.val y0 := fun h => by
              have h1 := hsub t htE
              have hfa : (flip0Step hm1 σ (σ.val y0)).val (σ.val y0) = z := by
                have := congrArg (flip0Step hm1 σ (σ.val y0)).val (flip0Step_apply_v0 hm1 σ hσy0_ne_z)
                rw [(flip0Step hm1 σ (σ.val y0)).apply_apply] at this; exact this.symm
              rw [h, hfa] at h1; exact hvz (h1 ▸ E.apply_mem_support (h ▸ htE))
            have h1 := hsub t htE
            rw [flip0Step_apply_other hm1 σ htz htx ht_ne_sy0 (by rwa [σ.apply_apply])] at h1
            have hEt_ne_z : E.val t ≠ z := fun h => hvz (h ▸ E.apply_mem_support htE)
            have hEt_ne_y0 : E.val t ≠ y0 := fun h => htx (E.val.injective h)
            rw [h1, hout_app, Equiv.swap_apply_of_ne_of_ne htz hty, Equiv.swap_apply_of_ne_of_ne hEt_ne_z hEt_ne_y0]
        · intro hsub t ht
          by_cases htx : t = x0
          · subst htx; rw [flip0Step_apply_u hm1 σ hσy0_ne_z, σ.apply_apply]
          · by_cases hty : t = y0
            · subst hty
              have h1 := congrArg (flip0Step hm1 σ (σ.val y0)).val (flip0Step_apply_u hm1 σ hσy0_ne_z)
              rw [(flip0Step hm1 σ (σ.val y0)).apply_apply, σ.apply_apply] at h1
              exact h1.symm.trans (E.apply_apply x0).symm
            · have htz : t ≠ z := fun h => hvz (h ▸ ht)
              have hEt_ne_z : E.val t ≠ z := fun h => hvz (h ▸ E.apply_mem_support ht)
              have hEt_ne_y0 : E.val t ≠ y0 := fun h => htx (E.val.injective h)
              have ht_mem : t ∈ (outToInStep hm1 E x0).val.support := by
                rw [Equiv.Perm.mem_support, hout_app, Equiv.swap_apply_of_ne_of_ne htz hty,
                    Equiv.swap_apply_of_ne_of_ne hEt_ne_z hEt_ne_y0]
                exact Equiv.Perm.mem_support.mp ht
              have hσt : σ.val t = E.val t := by
                have h1 := hsub t ht_mem
                rwa [hout_app, Equiv.swap_apply_of_ne_of_ne htz hty,
                     Equiv.swap_apply_of_ne_of_ne hEt_ne_z hEt_ne_y0] at h1
              have ht_ne_sy0 : t ≠ σ.val y0 := fun h => by
                have := congrArg σ.val h; rw [σ.apply_apply, hσt] at this
                exact hEt_ne_y0 this
              rw [flip0Step_apply_other hm1 σ htz htx ht_ne_sy0 (by rwa [σ.apply_apply]), hσt]
      simp [hiff]
    · have hrhs0 : ∑ x ∈ E.val.support, indB (outToInStep hm1 E x) σ = 0 := by
        refine Finset.sum_eq_zero fun x hx => indB_eq_zero_of fun hsub => ?_
        have h1 := hsub z (outToInStep_v0_mem hm1 hv hx)
        rw [outToInStep_apply_v0 hm1 hv hx] at h1
        exact hσE (h1 ▸ hx)
      have hlhs0 : ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * m) => a ≠ z ∧ a ≠ σ.val z),
          indB E (flip0Step hm1 σ a) = 0 := by
        refine Finset.sum_eq_zero fun a ha => indB_eq_zero_of fun hsub => ?_
        have ha0 := (Finset.mem_filter.mp ha).2.1
        apply hσE
        have hex : ∃ y ∈ E.val.support, σ.val y ≠ E.val y := by
          by_contra hall; push Not at hall; exact hEσ hall
        obtain ⟨y, hyE, hyne⟩ := hex
        have hy_fl := hsub y hyE
        have hyz : y ≠ z := fun h => hvz (h ▸ hyE)
        have hyu : y ≠ σ.val z := fun h => hσE (h ▸ hyE)
        have hya_or : y = a ∨ y = σ.val a := by
          by_contra hnot; push Not at hnot
          rw [flip0Step_apply_other hm1 σ hyz hyu hnot.1 hnot.2] at hy_fl
          exact hyne hy_fl
        rcases hya_or with rfl | rfl
        · have hfa : (flip0Step hm1 σ y).val y = z := by
            have := congrArg (flip0Step hm1 σ y).val (flip0Step_apply_v0 hm1 σ ha0)
            rw [(flip0Step hm1 σ y).apply_apply] at this; exact this.symm
          rw [hfa] at hy_fl; exact absurd (hy_fl ▸ E.apply_mem_support hyE) hvz
        · have hfsa : (flip0Step hm1 σ a).val (σ.val a) = σ.val z := by
            have := congrArg (flip0Step hm1 σ a).val (flip0Step_apply_u hm1 σ ha0)
            rw [(flip0Step hm1 σ a).apply_apply] at this; exact this.symm
          rw [hfsa] at hy_fl; exact hy_fl ▸ E.apply_mem_support hyE
      rw [hlhs0, hrhs0]

/-- `A_flip0` preserves `W_le m r` for all `r ≤ m`. -/
theorem A_flip0_mapsTo_W_le {m r : ℕ} (hm : 2 ≤ m) (hr : r ≤ m) {f : PMVec m}
    (hf : f ∈ W_le m r) : A_flip0 m hm f ∈ W_le m r := by
  by_cases hrm : r = m
  · subst r
    have htop : W_le m m = ⊤ := eq_top_iff.mpr fun v _ =>
      W_le_mono (by omega : m - 1 ≤ m) (by omega) (by rw [W_le_top (by omega)]; trivial)
    rw [htop]; trivial
  · have hr1 : r ≤ m - 1 := by omega
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨E, rfl⟩
      by_cases hv : v0 (by omega) ∈ E.val.support
      · rw [A_flip0_indB_in hm E hv]
        refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ (Submodule.subset_span ⟨E, rfl⟩))
          (Submodule.sum_mem _ fun x _ => Submodule.subset_span ⟨inFlipStep (by omega) E x, rfl⟩)
        exact W_le_mono (by omega : r - 1 ≤ r) hr (Submodule.subset_span ⟨dropV0Edge (by omega) E hv, rfl⟩)
      · rw [A_flip0_indB_out hm hr1 E hv]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨E, rfl⟩))
          (Submodule.sum_mem _ fun x _ => Submodule.subset_span ⟨outToInStep (by omega) E x, rfl⟩)
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem A_flip0_mapsTo_W_ge {m r : ℕ} (hm : 2 ≤ m) (hr : r ≤ m + 1) {f : PMVec m}
    (hf : f ∈ W_ge m r) : A_flip0 m hm f ∈ W_ge m r := by
  cases r with
  | zero => trivial
  | succ r =>
    change A_flip0 m hm f ∈ (W_le m r)ᗮ
    rw [Submodule.mem_orthogonal]; intro v hv
    rw [← A_flip0_isSymmetric hm v f]
    exact hf (A_flip0 m hm v) (A_flip0_mapsTo_W_le hm (by omega) hv)

theorem A_flip0_mapsTo_W_layer {m r : ℕ} (hm : 2 ≤ m) (hr : r ≤ m) {f : PMVec m}
    (hf : f ∈ W_layer m r) : A_flip0 m hm f ∈ W_layer m r :=
  ⟨A_flip0_mapsTo_W_le hm hr hf.1, A_flip0_mapsTo_W_ge hm (by omega) hf.2⟩

/-- Block-triangular eigenvalue upper bound on `W_layer m r` (`1 ≤ r ≤ m - 1`) and `K_3` lower bound at `r = 2`. -/
theorem A_flip0_W_layer_eig_bounds {m r : ℕ} (hm : 2 ≤ m) (hr1 : 1 ≤ r) (hr : r ≤ m - 1)
    {lam : ℝ} {f : PMVec m} (hf : f ∈ W_layer m r) (hf0 : f ≠ 0) (heig : A_flip0 m hm f = lam • f) :
    lam ≤ max (2 * (r : ℝ) - 3) (2 * ((m : ℝ) - (r : ℝ) - 1)) ∧
    (r = 2 → -(2 : ℝ) ≤ lam) := by
  have hm1 : 1 ≤ m := by omega
  let g := N_op m r f
  have hg_ne0 : g ≠ 0 := by
    intro h0
    have horth : f ∈ W_ge m (r + 1) := (mem_W_ge_succ_iff (r := r)).mpr h0
    have hself : inner ℝ f f = 0 := horth f hf.1
    rw [real_inner_self_eq_norm_sq] at hself
    exact hf0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hself))
  have hN_prev : N_op m (r - 1) f = 0 := by
    have hreq : r = (r - 1) + 1 := by omega
    exact (mem_W_ge_succ_iff (r := r - 1)).mp (hreq ▸ hf.2)
  have hN_apply : ∀ (E : PartialMatch m r), g E = inner ℝ (indB E) f := fun E => by
    change N_op m r f E = inner ℝ (indB E) f
    rw [N_op_apply, inner_indB]
  have hN_in : ∀ (E : PartialMatch m r) (hv : v0 hm1 ∈ E.val.support),
      lam * g E = -g E + ∑ x ∈ E.val.support \ {v0 hm1, E.val (v0 hm1)}, g (inFlipStep hm1 E x) := fun E hv => by
    have h1 : lam * g E = inner ℝ (A_flip0 m hm (indB E)) f := by
      rw [hN_apply E, A_flip0_isSymmetric hm, heig, inner_smul_right]
    rw [h1, A_flip0_indB_in hm E hv, inner_add_left, inner_sub_left, sum_inner]
    have hdrop0 : inner ℝ (indB (dropV0Edge hm1 E hv)) f = 0 := by
      rw [inner_indB]; simpa [N_op_apply] using congrFun hN_prev (dropV0Edge hm1 E hv)
    simp_rw [← hN_apply]
    rw [hdrop0, zero_sub]
  have hN_out : ∀ (E : PartialMatch m r) (hv : v0 hm1 ∉ E.val.support),
      lam * g E = (2 * ((m : ℝ) - (r : ℝ) - 1)) * g E + ∑ x ∈ E.val.support, g (outToInStep hm1 E x) := fun E hv => by
    have h1 : lam * g E = inner ℝ (A_flip0 m hm (indB E)) f := by
      rw [hN_apply E, A_flip0_isSymmetric hm, heig, inner_smul_right]
    rw [h1, A_flip0_indB_out hm hr E hv, inner_add_left, inner_smul_left, sum_inner]
    simp_rw [← hN_apply]
    simp
  let Min := Finset.univ.filter (fun E : PartialMatch m r => v0 hm1 ∈ E.val.support)
  by_cases hin0 : ∀ E ∈ Min, g E = 0
  · -- Case 2: g vanishes on M_r^{in}, so some E ∈ M_r^{out} has g E ≠ 0 and lam = 2(m - r - 1)!
    have hex : ∃ E : PartialMatch m r, v0 hm1 ∉ E.val.support ∧ g E ≠ 0 := by
      by_contra hall; push Not at hall
      apply hg_ne0; ext E
      by_cases hv : v0 hm1 ∈ E.val.support
      · exact hin0 E (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      · exact hall E hv
    obtain ⟨E, hv, hgE⟩ := hex
    have hEq := hN_out E hv
    have hsum0 : ∑ x ∈ E.val.support, g (outToInStep hm1 E x) = 0 :=
      Finset.sum_eq_zero fun x hx =>
        hin0 _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, outToInStep_v0_mem hm1 hv hx⟩)
    rw [hsum0, add_zero] at hEq
    have hlam : lam = 2 * ((m : ℝ) - (r : ℝ) - 1) := mul_right_cancel₀ hgE hEq
    refine ⟨by rw [hlam]; exact le_max_right _ _, fun hr2 => ?_⟩
    rw [hlam, hr2]
    have hmr : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
    push_cast; linarith
  · -- Case 1: g is nonzero on M_r^{in}; use 2(r-1)-regular Dirichlet form (+ K_3 at r = 2)
    push Not at hin0
    obtain ⟨E0, hE0M, hgE0⟩ := hin0
    have hnorm_pos : (0 : ℝ) < ∑ E ∈ Min, (g E) ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨E0, hE0M, sq_pos_of_ne_zero hgE0⟩
    -- Rewrite ∑_{E ∈ Min} g E * (∑_{x ∈ Sx} g (inFlipStep E x)) as ∑_{E ∈ Min} ∑_{F ∈ Min} if inFlipRel E F then g E * g F
    have hstep_in : ∀ E ∈ Min,
        ∑ x ∈ E.val.support \ {v0 hm1, E.val (v0 hm1)}, g (inFlipStep hm1 E x) =
        ∑ F ∈ Min, if inFlipRel hm1 E F then g F else 0 := fun E hE => by
      have hv : v0 hm1 ∈ E.val.support := (Finset.mem_filter.mp hE).2
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun x _ => inFlipStep hm1 E x) ?_ ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, inFlipStep_support hm1 hv hx ▸ hv⟩,
          hv, x, hx, rfl⟩
      · intro x1 hx1 x2 hx2 heq
        have := congrArg (fun F : PartialMatch m r => F.val (v0 hm1)) heq
        rwa [inFlipStep_apply_v0 hm1 hv hx1, inFlipStep_apply_v0 hm1 hv hx2] at this
      · intro F hF
        obtain ⟨_, x, hx, rfl⟩ := (Finset.mem_filter.mp hF).2
        exact ⟨x, hx, rfl⟩
      · intro _ _; rfl
    have hdeg_in : ∀ E ∈ Min, (Min.filter (fun F => inFlipRel hm1 E F)).card = 2 * (r - 1) := fun E hE => by
      have hv : v0 hm1 ∈ E.val.support := (Finset.mem_filter.mp hE).2
      have hsub : ({v0 hm1, E.val (v0 hm1)} : Finset (Fin (2 * m))) ⊆ E.val.support := fun y hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hv
        · exact E.apply_mem_support hv
      have hsc : (E.val.support \ {v0 hm1, E.val (v0 hm1)}).card = 2 * (r - 1) := by
        rw [Finset.card_sdiff_of_subset hsub, E.prop.2, Finset.card_pair (Equiv.Perm.mem_support.mp hv).symm]; omega
      rw [← hsc]; symm
      refine Finset.card_bij (fun x _ => inFlipStep hm1 E x)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, inFlipStep_support hm1 hv hx ▸ hv⟩,
          hv, x, hx, rfl⟩)
        (fun x1 hx1 x2 hx2 heq => by
          have := congrArg (fun F : PartialMatch m r => F.val (v0 hm1)) heq
          rwa [inFlipStep_apply_v0 hm1 hv hx1, inFlipStep_apply_v0 hm1 hv hx2] at this)
        (fun F hF => by obtain ⟨_, x, hx, rfl⟩ := (Finset.mem_filter.mp hF).2; exact ⟨x, hx, rfl⟩)
    have hquad_in : lam * ∑ E ∈ Min, (g E) ^ 2 =
        -(∑ E ∈ Min, (g E) ^ 2) + ∑ E ∈ Min, ∑ F ∈ Min, if inFlipRel hm1 E F then g E * g F else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun E hE => ?_
      have hv := (Finset.mem_filter.mp hE).2
      have hEq := hN_in E hv
      rw [hstep_in E hE] at hEq
      have hmul : lam * (g E) ^ 2 = g E * (lam * g E) := by ring
      rw [hmul, hEq, mul_add, Finset.mul_sum]
      have h2 : g E * (-g E) = -(g E) ^ 2 := by ring
      rw [h2]; congr 1
      refine Finset.sum_congr rfl fun F _ => by split_ifs <;> ring
    have hdir_nonneg : (0 : ℝ) ≤ ∑ E ∈ Min, ∑ F ∈ Min, if inFlipRel hm1 E F then (g E - g F) ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl
    have hdir_eq : ∑ E ∈ Min, ∑ F ∈ Min, (if inFlipRel hm1 E F then (g E - g F) ^ 2 else 0) =
        2 * (2 * ((r : ℝ) - 1)) * (∑ E ∈ Min, (g E) ^ 2) -
        2 * (∑ E ∈ Min, ∑ F ∈ Min, if inFlipRel hm1 E F then g E * g F else 0) := by
      have hstep : ∀ E F : PartialMatch m r, (if inFlipRel hm1 E F then (g E - g F) ^ 2 else 0) =
          (if inFlipRel hm1 E F then (g E) ^ 2 else 0) + (if inFlipRel hm1 E F then (g F) ^ 2 else 0) -
          2 * (if inFlipRel hm1 E F then g E * g F else 0) := fun E F => by split_ifs <;> ring
      simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ E ∈ Min, ∑ F ∈ Min, (if inFlipRel hm1 E F then (g E) ^ 2 else 0) =
          (2 * ((r : ℝ) - 1)) * ∑ E ∈ Min, (g E) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun E hE => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hdeg_in E hE, Nat.cast_mul, Nat.cast_sub hr1]
        push_cast; ring
      have h2 : ∑ E ∈ Min, ∑ F ∈ Min, (if inFlipRel hm1 E F then (g F) ^ 2 else 0) =
          (2 * ((r : ℝ) - 1)) * ∑ E ∈ Min, (g E) ^ 2 := by
        rw [Finset.sum_comm]
        have hsym : ∀ F E : PartialMatch m r, (if inFlipRel hm1 E F then (g F) ^ 2 else 0) =
            if inFlipRel hm1 F E then (g F) ^ 2 else 0 := fun F E => by
          by_cases h : inFlipRel hm1 E F
          · simp [h, (inFlipRel_symm hm1 E F).mp h]
          · simp [h, mt (inFlipRel_symm hm1 F E).mp h]
        simp_rw [hsym]; exact h1
      rw [h1, h2]; ring
    have hlam_up : lam ≤ 2 * (r : ℝ) - 3 := by
      have hmul : lam * ∑ E ∈ Min, (g E) ^ 2 ≤ (2 * (r : ℝ) - 3) * ∑ E ∈ Min, (g E) ^ 2 := by linarith
      exact le_of_mul_le_mul_right hmul hnorm_pos
    refine ⟨le_trans hlam_up (le_max_left _ _), fun hr2 => ?_⟩
    -- K_3 lower bound at r = 2: sum over 4-subsets S containing v0 of (∑_{E.support = S} g E)^2 ≥ 0!
    subst hr2
    have hrel_iff2 : ∀ E ∈ Min, ∀ F ∈ Min, inFlipRel hm1 E F ↔ E.val.support = F.val.support ∧ E ≠ F := by
      intro E hE F hF
      have hvE := (Finset.mem_filter.mp hE).2
      have hvF := (Finset.mem_filter.mp hF).2
      constructor
      · rintro ⟨_, x, hx, rfl⟩
        refine ⟨(inFlipStep_support hm1 hvE hx).symm, fun heq => ?_⟩
        have h1 := congrArg (fun P : PartialMatch m 2 => P.val (v0 hm1)) heq
        rw [inFlipStep_apply_v0 hm1 hvE hx] at h1
        exact (Finset.mem_sdiff.mp hx).2 (by simp [h1])
      · rintro ⟨hsupp, hne⟩
        have hFv0_mem : F.val (v0 hm1) ∈ E.val.support \ {v0 hm1, E.val (v0 hm1)} := by
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨hsupp ▸ F.apply_mem_support hvF, Equiv.Perm.mem_support.mp hvF, fun heq0 => hne ?_⟩
          -- E and F have same 4-element support and agree on {v0, E v0}, hence agree on the other 2 vertices!
          have hrem : (E.val.support \ {v0 hm1, E.val (v0 hm1)}).card = 2 := by
            have hsub : ({v0 hm1, E.val (v0 hm1)} : Finset (Fin (2 * m))) ⊆ E.val.support := fun y hy => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl
              · exact hvE
              · exact E.apply_mem_support hvE
            rw [Finset.card_sdiff_of_subset hsub, E.prop.2, Finset.card_pair (Equiv.Perm.mem_support.mp hvE).symm]
          obtain ⟨a, b, hab, hrem_eq⟩ := Finset.card_eq_two.mp hrem
          have hpair : ∀ P : PartialMatch m 2, P.val.support = E.val.support → P.val (v0 hm1) = E.val (v0 hm1) →
              P.val a = b ∧ P.val b = a := fun P hPs hP0 => by
            have hcl : ∀ t ∈ ({a, b} : Finset (Fin (2 * m))), P.val t ∈ ({a, b} : Finset (Fin (2 * m))) := fun t ht => by
              rw [← hrem_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ht ⊢
              refine ⟨hPs ▸ P.apply_mem_support (hPs.symm ▸ ht.1), ?_, ?_⟩
              · intro h1; exact ht.2.2 (by have := congrArg P.val h1; rw [P.apply_apply, hP0] at this; exact this)
              · intro h2; exact ht.2.1 (by have := congrArg P.val h2; rw [P.apply_apply, ← hP0, P.apply_apply] at this; exact this)
            have haP := hcl a (by simp)
            have hbP := hcl b (by simp)
            have ha_in : a ∈ E.val.support \ {v0 hm1, E.val (v0 hm1)} := by rw [hrem_eq]; simp
            have hb_in : b ∈ E.val.support \ {v0 hm1, E.val (v0 hm1)} := by rw [hrem_eq]; simp
            have ha_mem : a ∈ P.val.support := hPs.symm ▸ (Finset.mem_sdiff.mp ha_in).1
            have hb_mem : b ∈ P.val.support := hPs.symm ▸ (Finset.mem_sdiff.mp hb_in).1
            simp only [Finset.mem_insert, Finset.mem_singleton] at haP hbP
            exact ⟨haP.resolve_left (Equiv.Perm.mem_support.mp ha_mem),
                   hbP.resolve_right (Equiv.Perm.mem_support.mp hb_mem)⟩
          have hEab := hpair E rfl rfl
          have hFab := hpair F hsupp.symm heq0
          apply Subtype.ext; apply Equiv.Perm.ext; intro y
          by_cases hy : y ∈ E.val.support
          · by_cases hy0 : y = v0 hm1
            · subst hy0; exact heq0.symm
            · by_cases hyw : y = E.val (v0 hm1)
              · subst hyw; rw [E.apply_apply, ← heq0, F.apply_apply]
              · have hyab : y ∈ ({a, b} : Finset (Fin (2 * m))) := hrem_eq ▸ Finset.mem_sdiff.mpr ⟨hy, by simp [hy0, hyw]⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hyab
                rcases hyab with rfl | rfl
                · exact hEab.1.trans hFab.1.symm
                · exact hEab.2.trans hFab.2.symm
          · rw [Equiv.Perm.notMem_support.mp hy, Equiv.Perm.notMem_support.mp (hsupp ▸ hy)]
        refine ⟨hvE, F.val (v0 hm1), hFv0_mem, ?_⟩
        -- Both F and inFlipStep E (F v0) have the same 4-element support and send v0 to F v0!
        let G := inFlipStep hm1 E (F.val (v0 hm1))
        have hGs : G.val.support = E.val.support := inFlipStep_support hm1 hvE hFv0_mem
        have hGv0 : G.val (v0 hm1) = F.val (v0 hm1) := inFlipStep_apply_v0 hm1 hvE hFv0_mem
        have hrem : (E.val.support \ {v0 hm1, F.val (v0 hm1)}).card = 2 := by
          have hsub : ({v0 hm1, F.val (v0 hm1)} : Finset (Fin (2 * m))) ⊆ E.val.support := fun y hy => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hvE
            · exact hsupp ▸ F.apply_mem_support hvF
          rw [Finset.card_sdiff_of_subset hsub, E.prop.2, Finset.card_pair (Equiv.Perm.mem_support.mp hvF).symm]
        obtain ⟨a, b, hab, hrem_eq⟩ := Finset.card_eq_two.mp hrem
        have hpair : ∀ P : PartialMatch m 2, P.val.support = E.val.support → P.val (v0 hm1) = F.val (v0 hm1) →
            P.val a = b ∧ P.val b = a := fun P hPs hP0 => by
          have hcl : ∀ t ∈ ({a, b} : Finset (Fin (2 * m))), P.val t ∈ ({a, b} : Finset (Fin (2 * m))) := fun t ht => by
            rw [← hrem_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ht ⊢
            refine ⟨hPs ▸ P.apply_mem_support (hPs.symm ▸ ht.1), ?_, ?_⟩
            · intro h1; exact ht.2.2 (by have := congrArg P.val h1; rw [P.apply_apply, hP0] at this; exact this)
            · intro h2; exact ht.2.1 (by have := congrArg P.val h2; rw [P.apply_apply, ← hP0, P.apply_apply] at this; exact this)
          have haP := hcl a (by simp)
          have hbP := hcl b (by simp)
          have ha_in : a ∈ E.val.support \ {v0 hm1, F.val (v0 hm1)} := by rw [hrem_eq]; simp
          have hb_in : b ∈ E.val.support \ {v0 hm1, F.val (v0 hm1)} := by rw [hrem_eq]; simp
          have ha_mem : a ∈ P.val.support := hPs.symm ▸ (Finset.mem_sdiff.mp ha_in).1
          have hb_mem : b ∈ P.val.support := hPs.symm ▸ (Finset.mem_sdiff.mp hb_in).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at haP hbP
          exact ⟨haP.resolve_left (Equiv.Perm.mem_support.mp ha_mem),
                 hbP.resolve_right (Equiv.Perm.mem_support.mp hb_mem)⟩
        have hFab := hpair F hsupp.symm rfl
        have hGab := hpair G hGs hGv0
        apply Subtype.ext; apply Equiv.Perm.ext; intro y
        by_cases hy : y ∈ E.val.support
        · by_cases hy0 : y = v0 hm1
          · subst hy0; exact hGv0.symm
          · by_cases hyw : y = F.val (v0 hm1)
            · subst hyw
              have hG2 := congrArg G.val hGv0
              rw [G.apply_apply] at hG2
              rw [F.apply_apply, ← hG2]
            · have hyab : y ∈ ({a, b} : Finset (Fin (2 * m))) := hrem_eq ▸ Finset.mem_sdiff.mpr ⟨hy, by simp [hy0, hyw]⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hyab
              rcases hyab with rfl | rfl
              · exact hFab.1.trans hGab.1.symm
              · exact hFab.2.trans hGab.2.symm
        · rw [Equiv.Perm.notMem_support.mp (hsupp ▸ hy), Equiv.Perm.notMem_support.mp (hGs.symm ▸ hy)]
    let S4 := ((Finset.univ : Finset (Fin (2 * m))).powersetCard 4).filter (fun S => v0 hm1 ∈ S)
    have hsq0 : (0 : ℝ) ≤ ∑ S ∈ S4, (∑ E ∈ Min.filter (fun E => E.val.support = S), g E) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : ∑ S ∈ S4, (∑ E ∈ Min.filter (fun E => E.val.support = S), g E) ^ 2 =
        (∑ E ∈ Min, (g E) ^ 2) + ∑ E ∈ Min, ∑ F ∈ Min, if inFlipRel hm1 E F then g E * g F else 0 := by
      have hsq : ∀ S ∈ S4, (∑ E ∈ Min.filter (fun E => E.val.support = S), g E) ^ 2 =
          (∑ E ∈ Min.filter (fun E => E.val.support = S), (g E) ^ 2) +
          ∑ E ∈ Min.filter (fun E => E.val.support = S),
            ∑ F ∈ Min.filter (fun F => F.val.support = S), if E ≠ F then g E * g F else 0 := fun S _ => by
        rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun E hE => ?_
        have hd : ∑ F ∈ Min.filter (fun F => F.val.support = S), (if E = F then g E * g F else 0) = (g E) ^ 2 := by
          rw [Finset.sum_eq_single E]
          · simp [sq]
          · intro F _ hne; simp [hne.symm]
          · intro h; exact absurd hE h
        rw [← hd, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun F _ => by by_cases h : E = F <;> simp [h]
      rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib]
      have hdiag : ∑ S ∈ S4, ∑ E ∈ Min.filter (fun E => E.val.support = S), (g E) ^ 2 = ∑ E ∈ Min, (g E) ^ 2 := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun E hE => ?_
        have hES : E.val.support ∈ S4 := Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, E.prop.2⟩, (Finset.mem_filter.mp hE).2⟩
        rw [Finset.sum_eq_single E.val.support]
        · simp
        · intro S _ hne; simp [hne.symm]
        · intro h; exact absurd hES h
      have hoff : ∑ S ∈ S4, ∑ E ∈ Min.filter (fun E => E.val.support = S),
          ∑ F ∈ Min.filter (fun F => F.val.support = S), (if E ≠ F then g E * g F else 0) =
          ∑ E ∈ Min, ∑ F ∈ Min, if inFlipRel hm1 E F then g E * g F else 0 := by
        simp_rw [Finset.sum_filter]
        have h1 : ∀ S ∈ S4, ∑ E ∈ Min, (if E.val.support = S then
            ∑ F ∈ Min, (if F.val.support = S then if E ≠ F then g E * g F else 0 else 0) else 0) =
            ∑ E ∈ Min, ∑ F ∈ Min, if E.val.support = S ∧ F.val.support = S ∧ E ≠ F then g E * g F else 0 := fun S _ => by
          refine Finset.sum_congr rfl fun E _ => ?_
          by_cases hE : E.val.support = S
          · simp only [hE, true_and, ↓reduceIte]
            refine Finset.sum_congr rfl fun F _ => by by_cases hF : F.val.support = S <;> simp [hF]
          · simp [hE]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun E hE => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun F hF => ?_
        by_cases hcond : E.val.support = F.val.support ∧ E ≠ F
        · have hrel := (hrel_iff2 E hE F hF).mpr hcond
          simp only [hrel, ↓reduceIte]
          have hES : E.val.support ∈ S4 := Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, E.prop.2⟩, (Finset.mem_filter.mp hE).2⟩
          rw [Finset.sum_eq_single E.val.support]
          · simp [hcond.1.symm, hcond.2]
          · intro S _ hne; simp [hne.symm]
          · intro h; exact absurd hES h
        · have hnrel : ¬ inFlipRel hm1 E F := fun h => hcond ((hrel_iff2 E hE F hF).mp h)
          simp only [hnrel, ↓reduceIte]
          refine Finset.sum_eq_zero fun S _ => ?_
          have hnot : ¬ (E.val.support = S ∧ F.val.support = S ∧ E ≠ F) := fun ⟨h1, h2, h3⟩ =>
            hcond ⟨h1.trans h2.symm, h3⟩
          simp [hnot]
      rw [hdiag, hoff]
    have hmul : -(2 : ℝ) * ∑ E ∈ Min, (g E) ^ 2 ≤ lam * ∑ E ∈ Min, (g E) ^ 2 := by linarith
    exact le_of_mul_le_mul_right hmul hnorm_pos

/-- **`Lemma L5` (Block-Triangular Upper Bound on `A_flip0|_{W_ge m 2}`):**
    For `m ≥ 3` and `f ∈ W_ge m 2`, `⟪f, A_flip0 f⟫ ≤ (2m - 6) * ‖f‖²`.
    At `m = 4` on `W_layer 4 2`, `-2 * ‖f‖² ≤ ⟪f, A_flip0 f⟫ ≤ 2 * ‖f‖²`. -/
theorem A_flip0_W_layer_4_2_bounds {f : PMVec 4} (hf : f ∈ W_layer 4 2) :
    -(2 : ℝ) * ‖f‖ ^ 2 ≤ inner ℝ f (A_flip0 4 (by omega) f) ∧
    inner ℝ f (A_flip0 4 (by omega) f) ≤ (2 : ℝ) * ‖f‖ ^ 2 := by
  have hinv : ∀ u ∈ W_layer 4 2, A_flip0 4 (by omega) u ∈ W_layer 4 2 :=
    fun _ hu => A_flip0_mapsTo_W_layer (by omega) (by omega) hu
  let T := (A_flip0 4 (by omega)).restrict hinv
  have hTsym : T.IsSymmetric := isSymmetric_restrict (A_flip0_isSymmetric (by omega)) hinv
  have hbnd := isSymmetric_rayleigh_bounds_of_eigenvectors hTsym (a := -(2 : ℝ)) (b := (2 : ℝ))
    (fun μ v hv0 heig => by
      have hv0' : v.val ≠ 0 := fun h => hv0 (Subtype.ext h)
      have heig' : A_flip0 4 (by omega) v.val = μ • v.val := by
        simpa [T, LinearMap.restrict_apply] using congrArg Subtype.val heig
      have h := A_flip0_W_layer_eig_bounds (m := 4) (r := 2) (by omega) (by omega) (by omega) v.prop hv0' heig'
      have hmax : max (2 * (2 : ℝ) - 3) (2 * ((4 : ℝ) - (2 : ℝ) - 1)) = 2 := by norm_num
      exact ⟨h.2 rfl, hmax ▸ h.1⟩)
    ⟨f, hf⟩
  have h1 : inner ℝ (⟨f, hf⟩ : W_layer 4 2) (T ⟨f, hf⟩) = inner ℝ f (A_flip0 4 (by omega) f) := rfl
  have h2 : ‖(⟨f, hf⟩ : W_layer 4 2)‖ = ‖f‖ := rfl
  rwa [h1, h2] at hbnd

theorem A_flip0_W_ge_two_upper_bound {m : ℕ} (hm : 3 ≤ m) {f : PMVec m} (hf : f ∈ W_ge m 2) :
    inner ℝ f (A_flip0 m (by omega) f) ≤ (2 * (m : ℝ) - 6) * ‖f‖ ^ 2 := by
  have hlayer : ∀ (r : ℕ), 2 ≤ r → r ≤ m - 1 → ∀ g ∈ W_layer m r,
      inner ℝ g (A_flip0 m (by omega) g) ≤ (2 * (m : ℝ) - 6) * ‖g‖ ^ 2 := by
    intro r hr2 hrm g hg
    by_cases htop : r = m - 1
    · subst htop
      rw [A_flip0_W_top_eq (by omega) hg.2, inner_smul_right, real_inner_self_eq_norm_sq]
      have hmr : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith [sq_nonneg ‖g‖]
    · have hinv : ∀ u ∈ W_layer m r, A_flip0 m (by omega) u ∈ W_layer m r :=
        fun _ hu => A_flip0_mapsTo_W_layer (by omega) (by omega) hu
      let T := (A_flip0 m (by omega)).restrict hinv
      have hTsym : T.IsSymmetric := isSymmetric_restrict (A_flip0_isSymmetric (by omega)) hinv
      have hbnd := isSymmetric_rayleigh_bounds_of_eigenvectors hTsym
        (a := -((m : ℝ) - 1)) (b := 2 * (m : ℝ) - 6)
        (fun μ v hv0 heig => by
          have hv0' : v.val ≠ 0 := fun h => hv0 (Subtype.ext h)
          have heig' : A_flip0 m (by omega) v.val = μ • v.val := congrArg Subtype.val heig
          have hup := (A_flip0_W_layer_eig_bounds (m := m) (r := r) (by omega) (by omega) hrm v.prop hv0' heig').1
          have hlo : -((m : ℝ) - 1) ≤ μ := by
            have hlb := A_flip0_lower_bound (by omega : 2 ≤ m) v.val
            rw [heig', inner_smul_right, real_inner_self_eq_norm_sq] at hlb
            exact le_of_mul_le_mul_right hlb (sq_pos_of_pos (norm_pos_iff.mpr hv0'))
          have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          have hrm2 : (r : ℝ) ≤ (m : ℝ) - 2 := by
            have : r ≤ m - 2 := by omega
            have hR : (r : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast this
            rw [Nat.cast_sub (by omega)] at hR; push_cast at hR; exact hR
          have hmax_le : max (2 * (r : ℝ) - 3) (2 * ((m : ℝ) - (r : ℝ) - 1)) ≤ 2 * (m : ℝ) - 6 := by
            refine max_le (by linarith) (by linarith)
          exact ⟨hlo, le_trans hup hmax_le⟩)
        ⟨g, hg⟩
      exact hbnd.2
  -- Descend from r = m - 1 down to r = 2 via W_ge m r = W_layer m r ⊕ W_ge m (r + 1)
  have hdesc : ∀ (d : ℕ) (r : ℕ), 2 ≤ r → r + d = m - 1 → ∀ g ∈ W_ge m r,
      inner ℝ g (A_flip0 m (by omega) g) ≤ (2 * (m : ℝ) - 6) * ‖g‖ ^ 2 := by
    intro d
    induction d with
    | zero =>
      intro r hr2 hrd g hg
      have hreq : r = m - 1 := by omega
      subst hreq
      have hgW : g ∈ W_layer m (m - 1) := ⟨by rw [W_le_top (by omega)]; trivial, hg⟩
      exact hlayer (m - 1) hr2 le_rfl g hgW
    | succ d ihd =>
      intro r hr2 hrd g hg
      obtain ⟨g1, hg1_le, g2, hg2_ge, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W_le m r) g
      have hg2_ge' : g2 ∈ W_ge m (r + 1) := hg2_ge
      have hg1_layer : g1 ∈ W_layer m r := by
        refine ⟨hg1_le, ?_⟩
        have hg2_r : g2 ∈ W_ge m r := W_ge_anti (by omega) (by omega) hg2_ge'
        have : g1 = (g1 + g2) - g2 := by abel
        rw [this]; exact Submodule.sub_mem _ hg hg2_r
      have horth12 : inner ℝ g1 g2 = 0 := hg2_ge g1 hg1_le
      have horth21 : inner ℝ g2 g1 = 0 := by rw [real_inner_comm]; exact horth12
      have hAg2_mem : A_flip0 m (by omega) g2 ∈ W_ge m (r + 1) := A_flip0_mapsTo_W_ge (by omega) (by omega) hg2_ge'
      have hcross1 : inner ℝ g1 (A_flip0 m (by omega) g2) = 0 := hAg2_mem g1 hg1_le
      have hcross2 : inner ℝ g2 (A_flip0 m (by omega) g1) = 0 := by
        rw [real_inner_comm, A_flip0_isSymmetric]; exact hcross1
      have hnorm_add : ‖g1 + g2‖ ^ 2 = ‖g1‖ ^ 2 + ‖g2‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            inner_add_left, inner_add_right, inner_add_right, horth12, horth21]; ring
      have hquad_add : inner ℝ (g1 + g2) (A_flip0 m (by omega) (g1 + g2)) =
          inner ℝ g1 (A_flip0 m (by omega) g1) + inner ℝ g2 (A_flip0 m (by omega) g2) := by
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, hcross1, hcross2]; ring
      have h1 := hlayer r hr2 (by omega) g1 hg1_layer
      have h2 := ihd (r + 1) (by omega) (by omega) g2 hg2_ge'
      rw [hnorm_add, hquad_add]; linarith
  exact hdesc (m - 3) 2 le_rfl (by omega) f hf

/-- Full `W_le 1`-invariance (hence `W_ge 2`-invariance) of `A_sub0`. -/
theorem A_sub0_mapsTo_W_le_one {m : ℕ} (hm : 2 ≤ m) {f : PMVec m} (hf : f ∈ W_le m 1) :
    A_sub0 m hm f ∈ W_le m 1 := by
  have hm1 : 1 ≤ m := by omega
  let z := v0 hm1
  by_cases hm2 : m = 2
  · subst hm2
    have htop : W_le 2 1 = ⊤ := W_le_top (by omega)
    rw [htop]; trivial
  · have hm3 : 3 ≤ m := by omega
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨e, rfl⟩
      obtain ⟨a, b, hab, rfl⟩ := e.eq_edgeMatch_of_one
      by_cases haz : a = z
      · subst haz
        have hEq : A_sub0 m hm (indB (edgeMatch z b hab)) =
            (valency (m - 1) (singleCyclePart (m - 1) (by omega)) : ℝ) • indB (edgeMatch z b hab) := by
          ext σ
          rw [PiLp.smul_apply, smul_eq_mul, indB_apply]
          by_cases hσb : σ.val z = b
          · have hsub : subMatch (edgeMatch z b hab).val σ.val := (subMatch_edgeMatch_iff hab σ).mpr hσb
            simp only [hsub, ↓reduceIte, mul_one]
            let σ' := starPM_equiv (edgeMatch z b hab) hm1 ⟨σ, hsub⟩
            have hrest := congrArg (fun v : PMVec (m - 1) => v σ') (restrictStar_A_sub0 hm hab (indB (edgeMatch z b hab)))
            have hl : restrictStar hm1 (edgeMatch z b hab) (A_sub0 m hm (indB (edgeMatch z b hab))) σ' =
                A_sub0 m hm (indB (edgeMatch z b hab)) σ := by
              change A_sub0 m hm (indB (edgeMatch z b hab)) ((starPM_equiv _ hm1).symm (starPM_equiv _ hm1 ⟨σ, hsub⟩)).val = _
              rw [Equiv.symm_apply_apply]
            have hones : restrictStar hm1 (edgeMatch z b hab) (indB (edgeMatch z b hab)) = onesPM (m - 1) := by
              ext τ'; exact indB_eq_one_of ((starPM_equiv _ hm1).symm τ').prop
            rw [hl, hones, A_op_apply] at hrest
            rw [hrest]; simp [onesPM_apply, card_filter_pmRel]
          · have hnsub : ¬ subMatch (edgeMatch z b hab).val σ.val := fun h => hσb ((subMatch_edgeMatch_iff hab σ).mp h)
            simp only [hnsub, ↓reduceIte, mul_zero, A_sub0_apply]
            refine Finset.sum_eq_zero fun τ _ => ?_
            by_cases hr : sub0Rel hm σ τ
            · simp only [hr, ↓reduceIte]
              exact indB_eq_zero_of fun hτ => hσb (hr.1.trans ((subMatch_edgeMatch_iff hab τ).mp hτ))
            · simp [hr]
        rw [hEq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨edgeMatch z b hab, rfl⟩)
      · by_cases hbz : b = z
        · subst hbz
          rw [edgeMatch_comm a z hab]
          have hEq : A_sub0 m hm (indB (edgeMatch z a hab.symm)) =
              (valency (m - 1) (singleCyclePart (m - 1) (by omega)) : ℝ) • indB (edgeMatch z a hab.symm) := by
            ext σ
            rw [PiLp.smul_apply, smul_eq_mul, indB_apply]
            by_cases hσa : σ.val z = a
            · have hsub : subMatch (edgeMatch z a hab.symm).val σ.val := (subMatch_edgeMatch_iff hab.symm σ).mpr hσa
              simp only [hsub, ↓reduceIte, mul_one]
              let σ' := starPM_equiv (edgeMatch z a hab.symm) hm1 ⟨σ, hsub⟩
              have hrest := congrArg (fun v : PMVec (m - 1) => v σ') (restrictStar_A_sub0 hm hab.symm (indB (edgeMatch z a hab.symm)))
              have hl : restrictStar hm1 (edgeMatch z a hab.symm) (A_sub0 m hm (indB (edgeMatch z a hab.symm))) σ' =
                  A_sub0 m hm (indB (edgeMatch z a hab.symm)) σ := by
                change A_sub0 m hm (indB (edgeMatch z a hab.symm)) ((starPM_equiv _ hm1).symm (starPM_equiv _ hm1 ⟨σ, hsub⟩)).val = _
                rw [Equiv.symm_apply_apply]
              have hones : restrictStar hm1 (edgeMatch z a hab.symm) (indB (edgeMatch z a hab.symm)) = onesPM (m - 1) := by
                ext τ'; exact indB_eq_one_of ((starPM_equiv _ hm1).symm τ').prop
              rw [hl, hones, A_op_apply] at hrest
              rw [hrest]; simp [onesPM_apply, card_filter_pmRel]
            · have hnsub : ¬ subMatch (edgeMatch z a hab.symm).val σ.val := fun h => hσa ((subMatch_edgeMatch_iff hab.symm σ).mp h)
              simp only [hnsub, ↓reduceIte, mul_zero, A_sub0_apply]
              refine Finset.sum_eq_zero fun τ _ => ?_
              by_cases hr : sub0Rel hm σ τ
              · simp only [hr, ↓reduceIte]
                exact indB_eq_zero_of fun hτ => hσa (hr.1.trans ((subMatch_edgeMatch_iff hab.symm τ).mp hτ))
              · simp [hr]
          rw [hEq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨edgeMatch z a hab.symm, rfl⟩)
        · -- Both a ≠ z and b ≠ z: A_sub0 (indB {a, b}) = c • (onesPM - indB {a, b} - indB {z, a} - indB {z, b})
          let c : ℝ := (valency (m - 1) (singleCyclePart (m - 1) (by omega)) : ℝ) / (2 * ((m : ℝ) - 2))
          have hza : z ≠ a := Ne.symm haz
          have hzb : z ≠ b := Ne.symm hbz
          have hEq : A_sub0 m hm (indB (edgeMatch a b hab)) =
              c • (onesPM m - indB (edgeMatch a b hab) - indB (edgeMatch z a hza) - indB (edgeMatch z b hzb)) := by
            ext σ
            rw [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, onesPM_apply]
            by_cases hσa : σ.val z = a
            · have h1 : indB (edgeMatch z a hza) σ = 1 := indB_eq_one_of ((subMatch_edgeMatch_iff hza σ).mpr hσa)
              have h2 : indB (edgeMatch z b hzb) σ = 0 := indB_eq_zero_of fun h =>
                hab (hσa.symm.trans ((subMatch_edgeMatch_iff hzb σ).mp h))
              have h3 : indB (edgeMatch a b hab) σ = 0 := indB_eq_zero_of fun h => by
                have h4 := (subMatch_edgeMatch_iff hab σ).mp h
                rw [← hσa, σ.apply_apply] at h4; exact hzb h4
              rw [h1, h2, h3, show (1 : ℝ) - 0 - 1 - 0 = 0 by ring, mul_zero, A_sub0_apply]
              refine Finset.sum_eq_zero fun τ _ => ?_
              by_cases hr : sub0Rel hm σ τ
              · simp only [hr, ↓reduceIte]
                exact indB_eq_zero_of fun hτ => by
                  have hτa : τ.val a = z := by
                    have := congrArg τ.val (hr.1.symm.trans hσa); simpa [τ.apply_apply] using this.symm
                  exact hzb (hτa.symm.trans ((subMatch_edgeMatch_iff hab τ).mp hτ))
              · simp [hr]
            · by_cases hσb : σ.val z = b
              · have h1 : indB (edgeMatch z b hzb) σ = 1 := indB_eq_one_of ((subMatch_edgeMatch_iff hzb σ).mpr hσb)
                have h2 : indB (edgeMatch z a hza) σ = 0 := indB_eq_zero_of fun h =>
                  hab.symm (hσb.symm.trans ((subMatch_edgeMatch_iff hza σ).mp h))
                have h3 : indB (edgeMatch a b hab) σ = 0 := indB_eq_zero_of fun h => by
                  have h4 := (subMatch_edgeMatch_iff hab σ).mp h
                  have h5 := congrArg σ.val h4; rw [σ.apply_apply, ← hσb, σ.apply_apply] at h5; exact hza h5.symm
                rw [h1, h2, h3, show (1 : ℝ) - 0 - 0 - 1 = 0 by ring, mul_zero, A_sub0_apply]
                refine Finset.sum_eq_zero fun τ _ => ?_
                by_cases hr : sub0Rel hm σ τ
                · simp only [hr, ↓reduceIte]
                  exact indB_eq_zero_of fun hτ => by
                    have hτb : τ.val b = z := by
                      have := congrArg τ.val (hr.1.symm.trans hσb); simpa [τ.apply_apply] using this.symm
                    have hτa := (subMatch_edgeMatch_iff hab τ).mp hτ
                    have := congrArg τ.val hτa; rw [τ.apply_apply, hτb] at this; exact hza this.symm
                · simp [hr]
              · -- σ z = u ∉ {z, a, b}: apply L0_A_op_indB on B_{{z, u}} ≃ PM (m - 1)!
                let u := σ.val z
                have hu : z ≠ u := (σ.ne_self z).symm
                let ez := edgeMatch z u hu
                have hσez : subMatch ez.val σ.val := (subMatch_edgeMatch_iff hu σ).mpr rfl
                have ha_not : a ∉ ez.val.support := by
                  rw [edgeMatch_val, Equiv.Perm.support_swap hu]; simp [haz, u, Ne.symm hσa]
                have hb_not : b ∉ ez.val.support := by
                  rw [edgeMatch_val, Equiv.Perm.support_swap hu]; simp [hbz, u, Ne.symm hσb]
                let cEq := complEquivFin ez hm1
                let a' := cEq ⟨a, ha_not⟩
                let b' := cEq ⟨b, hb_not⟩
                have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val (cEq.injective h))
                let e' := edgeMatch a' b' hab'
                have hrest_ind : restrictStar hm1 ez (indB (edgeMatch a b hab)) = indB e' := by
                  ext τ'
                  change indB (edgeMatch a b hab) ((starPM_equiv ez hm1).symm τ').val = indB e' τ'
                  rw [indB_apply, indB_apply]
                  have hiff : subMatch (edgeMatch a b hab).val ((starPM_equiv ez hm1).symm τ').val.val ↔
                      subMatch e'.val τ'.val := by
                    rw [subMatch_edgeMatch_iff hab, subMatch_edgeMatch_iff hab']
                    have hval : ((starPM_equiv ez hm1).symm τ').val.val a = (cEq.symm (τ'.val a')).val := by
                      have hez_fix : ez.val a = a := Equiv.Perm.notMem_support.mp ha_not
                      simp [starPM_equiv, starPM_equiv_fpfInv, FpfInv.congr, cEq, a', hez_fix]
                    rw [hval]
                    constructor
                    · intro h
                      have hsub : cEq.symm (τ'.val a') = ⟨b, hb_not⟩ := Subtype.ext h
                      simpa [b'] using congrArg cEq hsub
                    · intro h; rw [h]; simp [b']
                  exact if_congr hiff rfl rfl
                let σ' := starPM_equiv ez hm1 ⟨σ, hσez⟩
                have hrest := congrArg (fun v : PMVec (m - 1) => v σ') (restrictStar_A_sub0 hm hu (indB (edgeMatch a b hab)))
                have hl : restrictStar hm1 ez (A_sub0 m hm (indB (edgeMatch a b hab))) σ' =
                    A_sub0 m hm (indB (edgeMatch a b hab)) σ := by
                  change A_sub0 m hm (indB (edgeMatch a b hab)) ((starPM_equiv ez hm1).symm (starPM_equiv ez hm1 ⟨σ, hσez⟩)).val = _
                  rw [Equiv.symm_apply_apply]
                rw [hl, hrest_ind] at hrest
                have hL0 := L0_A_op_indB (by omega : 2 ≤ m - 1) (singleCyclePart (m - 1) (by omega)) e'
                have hr1_0 : partCount (singleCyclePart (m - 1) (by omega)) 1 = 0 := by
                  unfold partCount singleCyclePart
                  rw [Multiset.count_singleton]; simp [show 1 ≠ m - 1 by omega]
                rw [hL0] at hrest
                rw [hrest, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, onesPM_apply, mul_one]
                have h1 : indB (edgeMatch z a hza) σ = 0 := indB_eq_zero_of fun h =>
                  hσa ((subMatch_edgeMatch_iff hza σ).mp h)
                have h2 : indB (edgeMatch z b hzb) σ = 0 := indB_eq_zero_of fun h =>
                  hσb ((subMatch_edgeMatch_iff hzb σ).mp h)
                have h3 : indB e' σ' = indB (edgeMatch a b hab) σ := by
                  have htmp := congrArg (fun v : PMVec (m - 1) => v σ') hrest_ind
                  have h4 : restrictStar hm1 ez (indB (edgeMatch a b hab)) σ' = indB (edgeMatch a b hab) σ := by
                    change indB (edgeMatch a b hab) ((starPM_equiv ez hm1).symm (starPM_equiv ez hm1 ⟨σ, hσez⟩)).val = _
                    rw [Equiv.symm_apply_apply]
                  exact htmp.symm.trans h4
                rw [h1, h2, h3, omegaW1, hr1_0]
                simp only [c, Nat.cast_zero, mul_zero, zero_sub, sub_zero, Nat.cast_sub hm1, Nat.cast_one]
                have hmr : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
                have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
                have hm2_ne : (m : ℝ) - 2 ≠ 0 := by linarith
                have hsub2 : (m : ℝ) - 1 - 1 = (m : ℝ) - 2 := by ring
                rw [hsub2]; field_simp [hm1_ne, hm2_ne]; ring
          rw [hEq]
          refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_)
          · exact W_le_mono (by omega : 0 ≤ 1) (by omega) (by rw [W_le_zero_eq_span_ones]; exact Submodule.subset_span (Set.mem_singleton _))
          · exact Submodule.subset_span ⟨edgeMatch a b hab, rfl⟩
          · exact Submodule.subset_span ⟨edgeMatch z a hza, rfl⟩
          · exact Submodule.subset_span ⟨edgeMatch z b hzb, rfl⟩
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem A_sub0_mapsTo_W_ge_two {m : ℕ} (hm : 2 ≤ m) {f : PMVec m} (hf : f ∈ W_ge m 2) :
    A_sub0 m hm f ∈ W_ge m 2 := by
  change A_sub0 m hm f ∈ (W_le m 1)ᗮ
  rw [Submodule.mem_orthogonal]; intro v hv
  rw [← A_sub0_isSymmetric hm v f]
  exact hf (A_sub0 m hm v) (A_sub0_mapsTo_W_le_one hm hv)

/-- At `m = 4`, `A_sub0` preserves `W_layer 4 2` (orthogonal complement of `W_ge 4 3` inside `W_ge 4 2`). -/
theorem A_sub0_mapsTo_W_layer_4_2 {f : PMVec 4} (hf : f ∈ W_layer 4 2) :
    A_sub0 4 (by omega) f ∈ W_layer 4 2 := by
  refine ⟨?_, A_sub0_mapsTo_W_ge_two (by omega) hf.2⟩
  -- Since W_le 4 2 = (W_ge 4 3)ᗮ, check A_sub0 f ⊥ W_ge 4 3!
  have hbot : A_sub0 4 (by omega) f ∈ ((W_le 4 2)ᗮ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro g hg
    rw [← A_sub0_isSymmetric (by omega) g f]
    have hg3 : g ∈ W_ge 4 3 := hg
    -- On W_ge 4 3, A_sub0 acts as scalar v_{[3]} * (-1/2)^2 on every vertex-0 star!
    have hAg3 : A_sub0 4 (by omega) g = ((valency 3 (singleCyclePart 3 (by omega)) : ℝ) * (-1 / 2 : ℝ) ^ 2) • g := by
      ext σ
      let u := σ.val (v0 (by omega))
      have hu : v0 (by omega) ≠ u := (σ.ne_self (v0 (by omega))).symm
      let e := edgeMatch (v0 (by omega)) u hu
      have hσe : subMatch e.val σ.val := (subMatch_edgeMatch_iff hu σ).mpr rfl
      let σ' := starPM_equiv e (by omega) ⟨σ, hσe⟩
      have hrest : restrictStar (by omega) e (A_sub0 4 (by omega) g) =
          A_op (singleCyclePart 3 (by omega)) (restrictStar (by omega) e g) := restrictStar_A_sub0 (by omega) hu g
      have hmem : restrictStar (by omega) e g ∈ W_ge 3 2 := restrictStar_mem_W_ge (by omega) e hg3
      rw [L6_singleCycle 3 (by omega) _ hmem] at hrest
      have hev := congrArg (fun v : PMVec 3 => v σ') hrest
      have hl : restrictStar (by omega) e (A_sub0 4 (by omega) g) σ' = A_sub0 4 (by omega) g σ := by
        simp [restrictStar, σ', Equiv.symm_apply_apply]
      have hr : restrictStar (by omega) e g σ' = g σ := by
        simp [restrictStar, σ', Equiv.symm_apply_apply]
      simpa [hl, hr] using hev
    rw [hAg3, inner_smul_left, real_inner_comm]
    have horth : inner ℝ f g = 0 := hg f hf.1
    rw [horth]; simp
  rwa [Submodule.orthogonal_orthogonal] at hbot

/-! ### Section 6. `Lemma L5` Single-Cycle Spectral Bounds & Piece A Corollaries -/

/-- Lift `[a, b]` normalized Rayleigh bounds for `A_{[m-1]}` on `W_ge (m - 1) 1` to `A_sub0 m`
    on `W_ge m 2` via the vertex-0 star decomposition. -/
theorem A_sub0_W_ge_two_bounds {m : ℕ} (hm : 3 ≤ m) (a b : ℝ)
    (hsub : ∀ g : PMVec (m - 1), g ∈ W_ge (m - 1) 1 →
      a * (valency (m - 1) (singleCyclePart (m - 1) (by omega)) : ℝ) * ‖g‖ ^ 2 ≤
        inner ℝ g (A_op (singleCyclePart (m - 1) (by omega)) g) ∧
      inner ℝ g (A_op (singleCyclePart (m - 1) (by omega)) g) ≤
        b * (valency (m - 1) (singleCyclePart (m - 1) (by omega)) : ℝ) * ‖g‖ ^ 2)
    {f : PMVec m} (hf : f ∈ W_ge m 2) :
    a * (valency (m - 1) (singleCyclePart (m - 1) (by omega)) : ℝ) * ‖f‖ ^ 2 ≤
      inner ℝ f (A_sub0 m (by omega) f) ∧
    inner ℝ f (A_sub0 m (by omega) f) ≤
      b * (valency (m - 1) (singleCyclePart (m - 1) (by omega)) : ℝ) * ‖f‖ ^ 2 := by
  rw [inner_A_sub0_eq_sum_v0_star (by omega) f, norm_sq_eq_sum_v0_star (by omega) f,
      Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun u _ =>
      (hsub _ (restrictStar_mem_W_ge (by omega) (edgeMatch (v0 (by omega)) u.val u.prop) hf)).1
  · exact Finset.sum_le_sum fun u _ =>
      (hsub _ (restrictStar_mem_W_ge (by omega) (edgeMatch (v0 (by omega)) u.val u.prop) hf)).2

/-- Exact normalized upper envelope `U(m)` for `A_{[m]}` on `W_ge m 1`:
    `U(2) = -1/2`, `U(3) = 1/4`, `U(4) = 1/12`, `U(m) = 1 / (4(m - 2))` for `m ≥ 5`. -/
def singleCycleUpper (m : ℕ) : ℝ :=
  if m = 2 then -(1 / 2)
  else if m = 3 then 1 / 4
  else if m = 4 then 1 / 12
  else 1 / (4 * ((m : ℝ) - 2))

lemma omegaW1_singleCycle {m : ℕ} (hm : 2 ≤ m) :
    omegaW1 m (singleCyclePart m (by omega)) = -(1 / (2 * ((m : ℝ) - 1))) := by
  have hr1 : partCount (singleCyclePart m (by omega)) 1 = 0 := by
    unfold partCount singleCyclePart
    rw [Multiset.count_singleton]; simp [show 1 ≠ m by omega]
  rw [omegaW1, hr1]
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
  push_cast; field_simp [hm_ne, hm1_ne]; ring

lemma singleCycleUpper_le_half_inv {m : ℕ} (hm : 2 ≤ m) :
    singleCycleUpper m ≤ 1 / (2 * ((m : ℝ) - 1)) := by
  unfold singleCycleUpper
  split_ifs with h2 h3 h4
  · subst h2; norm_num
  · subst h3; norm_num
  · subst h4; norm_num
  · have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 5 ≤ m by omega)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

lemma neg_half_inv_le_singleCycleUpper {m : ℕ} (hm : 2 ≤ m) :
    -(1 / (2 * ((m : ℝ) - 1))) ≤ singleCycleUpper m := by
  unfold singleCycleUpper
  split_ifs with h2 h3 h4
  · subst h2; norm_num
  · subst h3; norm_num
  · subst h4; norm_num
  · have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 5 ≤ m by omega)
    have h1 : (0 : ℝ) < 1 / (2 * ((m : ℝ) - 1)) := div_pos one_pos (by linarith)
    have h2 : (0 : ℝ) < 1 / (4 * ((m : ℝ) - 2)) := div_pos one_pos (by linarith)
    linarith

/-- Submodule wrapper around `isSymmetric_comm_prod_bounds` avoiding concrete `restrict` unfolding. -/
private theorem isSymmetric_comm_prod_bounds_on {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Submodule ℝ E) {T S : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hTK : ∀ u ∈ K, T u ∈ K) (hSK : ∀ u ∈ K, S u ∈ K) (hcomm : T ∘ₗ S = S ∘ₗ T)
    {a b c d : ℝ}
    (hTbnd : ∀ v ∈ K, a * ‖v‖ ^ 2 ≤ inner ℝ v (T v) ∧ inner ℝ v (T v) ≤ b * ‖v‖ ^ 2)
    (hSbnd : ∀ v ∈ K, c * ‖v‖ ^ 2 ≤ inner ℝ v (S v) ∧ inner ℝ v (S v) ≤ d * ‖v‖ ^ 2)
    {f : E} (hf : f ∈ K) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) * ‖f‖ ^ 2 ≤ inner ℝ f (T (S f)) ∧
    inner ℝ f (T (S f)) ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) * ‖f‖ ^ 2 := by
  let TK := T.restrict hTK
  let SK := S.restrict hSK
  have hTKsym : TK.IsSymmetric := isSymmetric_restrict hT hTK
  have hKcomm : TK ∘ₗ SK = SK ∘ₗ TK := by
    apply LinearMap.ext; intro u; apply Subtype.ext
    exact LinearMap.congr_fun hcomm u.val
  exact isSymmetric_comm_prod_bounds hTKsym hKcomm (fun v => hTbnd v.val v.prop)
    (fun v => hSbnd v.val v.prop) ⟨f, hf⟩

/-- Base `m = 4` helper on `W_ge 4 2`, extracted to avoid concrete `PM 4` unification blowup
    inside the strong induction of `L5_singleCycle_bounds`. -/
private theorem L5_base_4_W_ge_two
    (h3 : ∀ g : PMVec 3, g ∈ W_ge 3 1 →
      -(1 / 4 : ℝ) * (valency 3 (singleCyclePart 3 (by omega)) : ℝ) * ‖g‖ ^ 2 ≤
        inner ℝ g (A_op (singleCyclePart 3 (by omega)) g) ∧
      inner ℝ g (A_op (singleCyclePart 3 (by omega)) g) ≤
        (1 / 4 : ℝ) * (valency 3 (singleCyclePart 3 (by omega)) : ℝ) * ‖g‖ ^ 2)
    {g : PMVec 4} (hg : g ∈ W_ge 4 2) :
    -(1 / 6 : ℝ) * (valency 4 (singleCyclePart 4 (by omega)) : ℝ) * ‖g‖ ^ 2 ≤
      inner ℝ g (A_op (singleCyclePart 4 (by omega)) g) ∧
    inner ℝ g (A_op (singleCyclePart 4 (by omega)) g) ≤
      (1 / 12 : ℝ) * (valency 4 (singleCyclePart 4 (by omega)) : ℝ) * ‖g‖ ^ 2 := by
  have hval4 : (valency 4 (singleCyclePart 4 (by omega)) : ℝ) =
      6 * (valency 3 (singleCyclePart 3 (by omega)) : ℝ) := by
    have hv : valency 4 (singleCyclePart 4 (by omega)) =
        6 * valency 3 (singleCyclePart 3 (by omega)) :=
      valency_singleCycle_succ (m := 4) (by omega)
    exact_mod_cast hv
  have hv3_nn : (0 : ℝ) ≤ (valency 3 (singleCyclePart 3 (by omega)) : ℝ) := Nat.cast_nonneg _
  have hv4_nn : (0 : ℝ) ≤ (valency 4 (singleCyclePart 4 (by omega)) : ℝ) := Nat.cast_nonneg _
  obtain ⟨g2, hg2_le, g3, hg3_ge, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W_le 4 2) g
  have hg3_ge3 : g3 ∈ W_ge 4 3 := hg3_ge
  have hg2_layer : g2 ∈ W_layer 4 2 := by
    refine ⟨hg2_le, ?_⟩
    have hg3_ge2 : g3 ∈ W_ge 4 2 := W_ge_anti (by omega) (by omega) hg3_ge3
    have : g2 = (g2 + g3) - g3 := by abel
    rw [this]; exact Submodule.sub_mem _ hg hg3_ge2
  have horth23 : inner ℝ g2 g3 = 0 := hg3_ge g2 hg2_le
  have horth32 : inner ℝ g3 g2 = 0 := by rw [real_inner_comm]; exact horth23
  have hAg3_eq : A_op (singleCyclePart 4 (by omega)) g3 =
      ((valency 4 (singleCyclePart 4 (by omega)) : ℝ) * (-1 / 2 : ℝ) ^ (4 - 1)) • g3 :=
    L6_singleCycle 4 (by omega) g3 hg3_ge3
  have hcross1 : inner ℝ g2 (A_op (singleCyclePart 4 (by omega)) g3) = 0 := by
    rw [hAg3_eq, inner_smul_right, horth23, mul_zero]
  have hcross2 : inner ℝ g3 (A_op (singleCyclePart 4 (by omega)) g2) = 0 := by
    rw [real_inner_comm, A_op_isSymmetric]; exact hcross1
  have hnorm_add : ‖g2 + g3‖ ^ 2 = ‖g2‖ ^ 2 + ‖g3‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_add_left, inner_add_right, inner_add_right, horth23, horth32]; ring
  have hquad_add : inner ℝ (g2 + g3) (A_op (singleCyclePart 4 (by omega)) (g2 + g3)) =
      inner ℝ g2 (A_op (singleCyclePart 4 (by omega)) g2) +
      inner ℝ g3 (A_op (singleCyclePart 4 (by omega)) g3) := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hcross1, hcross2]; ring
  have hg2_bnd : -(1 / 6 : ℝ) * (valency 4 (singleCyclePart 4 (by omega)) : ℝ) * ‖g2‖ ^ 2 ≤
        inner ℝ g2 (A_op (singleCyclePart 4 (by omega)) g2) ∧
      inner ℝ g2 (A_op (singleCyclePart 4 (by omega)) g2) ≤
        (1 / 12 : ℝ) * (valency 4 (singleCyclePart 4 (by omega)) : ℝ) * ‖g2‖ ^ 2 := by
    let c3 : ℝ := -(1 / 4) * (valency 3 (singleCyclePart 3 (by omega)) : ℝ)
    let d3 : ℝ := (1 / 4) * (valency 3 (singleCyclePart 3 (by omega)) : ℝ)
    have hprod := isSymmetric_comm_prod_bounds_on (W_layer 4 2)
      (A_flip0_isSymmetric (by omega))
      (fun _ hu => A_flip0_mapsTo_W_layer (by omega) (by omega) hu)
      (fun _ hu => A_sub0_mapsTo_W_layer_4_2 hu)
      (A_flip0_comm_A_sub0 (m := 4) (by omega))
      (fun _ hv => A_flip0_W_layer_4_2_bounds hv)
      (fun _ hv => A_sub0_W_ge_two_bounds (m := 4) (by omega) (-(1 / 4)) (1 / 4) h3 hv.2)
      hg2_layer
    rw [← LinearMap.comp_apply, ← A_op_singleCycle_eq_comp (m := 4) (by omega)] at hprod
    have hmin_ge : -(1 / 6 : ℝ) * (valency 4 (singleCyclePart 4 (by omega)) : ℝ) ≤
        min (min (-(2 : ℝ) * c3) (-(2 : ℝ) * d3)) (min ((2 : ℝ) * c3) ((2 : ℝ) * d3)) := by
      rw [hval4]; simp only [c3, d3]
      refine le_min (le_min (by nlinarith) (by nlinarith)) (le_min (by nlinarith) (by nlinarith))
    have hmax_le : max (max (-(2 : ℝ) * c3) (-(2 : ℝ) * d3)) (max ((2 : ℝ) * c3) ((2 : ℝ) * d3)) ≤
        (1 / 12 : ℝ) * (valency 4 (singleCyclePart 4 (by omega)) : ℝ) := by
      rw [hval4]; simp only [c3, d3]
      refine max_le (max_le (by nlinarith) (by nlinarith)) (max_le (by nlinarith) (by nlinarith))
    exact ⟨le_trans (mul_le_mul_of_nonneg_right hmin_ge (sq_nonneg _)) hprod.1,
           le_trans hprod.2 (mul_le_mul_of_nonneg_right hmax_le (sq_nonneg _))⟩
  have hg3_bnd : -(1 / 6 : ℝ) * (valency 4 (singleCyclePart 4 (by omega)) : ℝ) * ‖g3‖ ^ 2 ≤
        inner ℝ g3 (A_op (singleCyclePart 4 (by omega)) g3) ∧
      inner ℝ g3 (A_op (singleCyclePart 4 (by omega)) g3) ≤
        (1 / 12 : ℝ) * (valency 4 (singleCyclePart 4 (by omega)) : ℝ) * ‖g3‖ ^ 2 := by
    rw [hAg3_eq, inner_smul_right, real_inner_self_eq_norm_sq]
    have hpow : (-1 / 2 : ℝ) ^ (4 - 1) = -(1 / 8) := by norm_num
    rw [hpow]
    have h1 : -(1 / 6 : ℝ) * (valency 4 (singleCyclePart 4 (by omega)) : ℝ) ≤
        (valency 4 (singleCyclePart 4 (by omega)) : ℝ) * -(1 / 8) := by nlinarith
    have h2 : (valency 4 (singleCyclePart 4 (by omega)) : ℝ) * -(1 / 8) ≤
        (1 / 12 : ℝ) * (valency 4 (singleCyclePart 4 (by omega)) : ℝ) := by nlinarith
    exact ⟨mul_le_mul_of_nonneg_right h1 (sq_nonneg _), mul_le_mul_of_nonneg_right h2 (sq_nonneg _)⟩
  rw [hnorm_add, hquad_add]
  exact ⟨by linarith [hg2_bnd.1, hg3_bnd.1], by linarith [hg2_bnd.2, hg3_bnd.2]⟩

/-- **`Lemma L5` (Main Asymmetric Single-Cycle Theorem, all `m ≥ 2`):**
    For every `m ≥ 2` and `f ∈ W_ge m 1`:
      `-(1 / (2(m - 1))) * v_{[m]} * ‖f‖² ≤ ⟪f, A_{[m]} f⟫ ≤ singleCycleUpper m * v_{[m]} * ‖f‖²`.
    Proved by strong induction on `m` using the commuting factorization `A_{[m]} = A_flip0 ∘ A_sub0`
    and the `m = 4` split `W_ge 4 2 = W_layer 4 2 ⊕ W_ge 4 3`. -/
theorem L5_singleCycle_bounds : ∀ (m : ℕ) (hm : 2 ≤ m) (f : PMVec m), f ∈ W_ge m 1 →
    -(1 / (2 * ((m : ℝ) - 1))) * (valency m (singleCyclePart m (by omega)) : ℝ) * ‖f‖ ^ 2 ≤
      inner ℝ f (A_op (singleCyclePart m (by omega)) f) ∧
    inner ℝ f (A_op (singleCyclePart m (by omega)) f) ≤
      singleCycleUpper m * (valency m (singleCyclePart m (by omega)) : ℝ) * ‖f‖ ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm f hf
    by_cases hm2 : m = 2
    · subst hm2
      have htop : f ∈ W_ge 2 (2 - 1) := hf
      rw [L6_singleCycle 2 (by omega) f htop, inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [singleCycleUpper, ↓reduceIte]
      have hpow : (-1 / 2 : ℝ) ^ (2 - 1) = -(1 / 2) := by norm_num
      rw [hpow]; constructor <;> linarith
    · by_cases hm3 : m = 3
      · subst hm3
        refine W_ge_one_bounds_of_W_ge_two (by omega) (singleCyclePart 3 (by omega))
          (-(1 / (2 * ((3 : ℝ) - 1)))) (singleCycleUpper 3)
          (by rw [omegaW1_singleCycle (by omega)]; norm_num)
          (by rw [omegaW1_singleCycle (by omega)]; exact neg_half_inv_le_singleCycleUpper (by omega))
          (fun g hg => ?_) hf
        have htop : g ∈ W_ge 3 (3 - 1) := hg
        rw [L6_singleCycle 3 (by omega) g htop, inner_smul_right, real_inner_self_eq_norm_sq]
        have hpow : (-1 / 2 : ℝ) ^ (3 - 1) = 1 / 4 := by norm_num
        have hU3 : singleCycleUpper 3 = 1 / 4 := by unfold singleCycleUpper; norm_num
        have hv0 : (0 : ℝ) ≤ (valency 3 (singleCyclePart 3 (by omega)) : ℝ) := Nat.cast_nonneg _
        rw [hpow, hU3]
        have h1 : -(1 / (2 * ((3 : ℝ) - 1))) * (valency 3 (singleCyclePart 3 (by omega)) : ℝ) ≤
            (valency 3 (singleCyclePart 3 (by omega)) : ℝ) * (1 / 4) := by nlinarith
        have h2 : (valency 3 (singleCyclePart 3 (by omega)) : ℝ) * (1 / 4) ≤
            (1 / 4 : ℝ) * (valency 3 (singleCyclePart 3 (by omega)) : ℝ) := by linarith
        exact ⟨mul_le_mul_of_nonneg_right h1 (sq_nonneg _), mul_le_mul_of_nonneg_right h2 (sq_nonneg _)⟩
      · by_cases hm4 : m = 4
        · subst hm4
          have hU4 : singleCycleUpper 4 = 1 / 12 := by unfold singleCycleUpper; norm_num
          have hlo4 : -(1 / (2 * ((4 : ℝ) - 1))) = -(1 / 6) := by norm_num
          refine W_ge_one_bounds_of_W_ge_two (by omega) (singleCyclePart 4 (by omega))
            (-(1 / (2 * ((4 : ℝ) - 1)))) (singleCycleUpper 4)
            (by rw [omegaW1_singleCycle (by omega)]; norm_num)
            (by rw [omegaW1_singleCycle (by omega)]; exact neg_half_inv_le_singleCycleUpper (by omega))
            (fun g hg => by
              rw [hU4, hlo4]
              refine L5_base_4_W_ge_two (fun u hu => ?_) hg
              have h3 := ih 3 (by omega) (by omega) u hu
              have hU3 : singleCycleUpper 3 = 1 / 4 := by unfold singleCycleUpper; norm_num
              have hlo3 : -(1 / (2 * (((3 : ℕ) : ℝ) - 1))) = -(1 / 4) := by norm_num
              rwa [hU3, hlo3] at h3) hf
        · -- Inductive step m ≥ 5: commuting product A_flip0 ∘ A_sub0 on W_ge m 2!
          have hm5 : 5 ≤ m := by omega
          refine W_ge_one_bounds_of_W_ge_two hm (singleCyclePart m (by omega))
            (-(1 / (2 * ((m : ℝ) - 1)))) (singleCycleUpper m)
            (by rw [omegaW1_singleCycle hm])
            (by rw [omegaW1_singleCycle hm]; exact neg_half_inv_le_singleCycleUpper hm)
            (fun g hg => ?_) hf
          let aF : ℝ := -((m : ℝ) - 1)
          let bF : ℝ := 2 * (m : ℝ) - 6
          let vprev : ℝ := (valency (m - 1) (singleCyclePart (m - 1) (by omega)) : ℝ)
          let cS : ℝ := -(1 / (2 * (((m - 1 : ℕ) : ℝ) - 1))) * vprev
          let dS : ℝ := singleCycleUpper (m - 1) * vprev
          have hprod := isSymmetric_comm_prod_bounds_on (W_ge m 2)
            (T := A_flip0 m hm) (S := A_sub0 m hm)
            (A_flip0_isSymmetric hm)
            (fun _ hu => A_flip0_mapsTo_W_ge hm (by omega) hu)
            (fun _ hu => A_sub0_mapsTo_W_ge_two hm hu)
            (A_flip0_comm_A_sub0 (m := m) hm)
            (a := aF) (b := bF) (c := cS) (d := dS)
            (fun v hv => ⟨A_flip0_lower_bound hm v,
                          A_flip0_W_ge_two_upper_bound (by omega : 3 ≤ m) hv⟩)
            (fun v hv => A_sub0_W_ge_two_bounds (m := m) (by omega)
              (-(1 / (2 * (((m - 1 : ℕ) : ℝ) - 1)))) (singleCycleUpper (m - 1))
              (ih (m - 1) (by omega) (by omega)) hv)
            hg
          rw [← LinearMap.comp_apply, ← A_op_singleCycle_eq_comp (m := m) (by omega)] at hprod
          have hval_m : (valency m (singleCyclePart m (by omega)) : ℝ) = (2 * ((m : ℝ) - 1)) * vprev := by
            have hv := valency_singleCycle_succ (m := m) (by omega)
            have hvR : (valency m (singleCyclePart m (by omega)) : ℝ) =
                ((2 * (m - 1) : ℕ) : ℝ) * vprev := by
              dsimp only [vprev]; exact_mod_cast hv
            rw [hvR, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
          have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
          have hm_sub1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hUm : singleCycleUpper m = 1 / (4 * ((m : ℝ) - 2)) := by
            unfold singleCycleUpper
            simp only [show m ≠ 2 by omega, show m ≠ 3 by omega, show m ≠ 4 by omega, ↓reduceIte]
          have hUprev_le : singleCycleUpper (m - 1) ≤ 1 / (4 * ((m : ℝ) - 3)) := by
            unfold singleCycleUpper
            by_cases hm5' : m = 5
            · subst hm5'; norm_num
            · simp only [show m - 1 ≠ 2 by omega, show m - 1 ≠ 3 by omega, show m - 1 ≠ 4 by omega, ↓reduceIte]
              rw [hm_sub1]
              have : (m : ℝ) - 1 - 2 = (m : ℝ) - 3 := by ring
              rw [this]
          have hUprev_nn : (0 : ℝ) ≤ singleCycleUpper (m - 1) := by
            unfold singleCycleUpper
            by_cases hm5' : m = 5
            · subst hm5'; norm_num
            · simp only [show m - 1 ≠ 2 by omega, show m - 1 ≠ 3 by omega, show m - 1 ≠ 4 by omega, ↓reduceIte]
              rw [hm_sub1]
              exact div_nonneg zero_le_one (by linarith)
          have hvprev_nn : (0 : ℝ) ≤ vprev := Nat.cast_nonneg _
          have hcS_eq : cS = -(1 / (2 * ((m : ℝ) - 2))) * vprev := by
            simp only [cS, hm_sub1]; ring_nf
          have h1 : (2 * ((m : ℝ) - 1)) * (-(1 / (2 * ((m : ℝ) - 1)))) = -1 := by
            field_simp [show (m : ℝ) - 1 ≠ 0 by linarith]
          have h2 : (2 * ((m : ℝ) - 1)) * (1 / (4 * ((m : ℝ) - 2))) = ((m : ℝ) - 1) / (2 * ((m : ℝ) - 2)) := by
            field_simp [show (m : ℝ) - 2 ≠ 0 by linarith]; ring
          -- Check all 4 products {aF*cS, aF*dS, bF*cS, bF*dS} lie in [-vprev, ((m-1)/(2(m-2)))*vprev]
          have hlo_bnd : -(1 / (2 * ((m : ℝ) - 1))) * (valency m (singleCyclePart m (by omega)) : ℝ) ≤
              min (min (aF * cS) (aF * dS)) (min (bF * cS) (bF * dS)) := by
            rw [hval_m]
            have hlhs : -(1 / (2 * ((m : ℝ) - 1))) * (2 * ((m : ℝ) - 1) * vprev) = -vprev := by
              have : -(1 / (2 * ((m : ℝ) - 1))) * (2 * ((m : ℝ) - 1)) = -1 := by
                field_simp [show (m : ℝ) - 1 ≠ 0 by linarith]
              nlinarith
            rw [hlhs, hcS_eq]
            refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
            · -- -vprev ≤ aF * cS = ((m - 1) / (2(m - 2))) * vprev ≥ 0
              have hpos : (0 : ℝ) ≤ aF * (-(1 / (2 * ((m : ℝ) - 2))) * vprev) := by
                have hfac : aF * -(1 / (2 * ((m : ℝ) - 2))) = ((m : ℝ) - 1) / (2 * ((m : ℝ) - 2)) := by
                  simp only [aF]; ring
                rw [← mul_assoc, hfac]
                exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hvprev_nn
              linarith
            · -- -vprev ≤ aF * dS = -(m - 1) * U(m - 1) * vprev (since (m-1)/(4(m-3)) ≤ 1 for m ≥ 5)
              have hfac : (m : ℝ) - 1 ≤ 4 * ((m : ℝ) - 3) := by linarith
              have hle1 : ((m : ℝ) - 1) * singleCycleUpper (m - 1) ≤ 1 := by
                calc ((m : ℝ) - 1) * singleCycleUpper (m - 1)
                    ≤ ((m : ℝ) - 1) * (1 / (4 * ((m : ℝ) - 3))) :=
                      mul_le_mul_of_nonneg_left hUprev_le (by linarith)
                  _ = ((m : ℝ) - 1) / (4 * ((m : ℝ) - 3)) := by ring
                  _ ≤ 1 := (div_le_one (by linarith)).mpr hfac
              have : aF * dS = -(((m : ℝ) - 1) * singleCycleUpper (m - 1)) * vprev := by simp only [aF, dS]; ring
              rw [this]; nlinarith
            · -- -vprev ≤ bF * cS = -((m - 3) / (m - 2)) * vprev
              have hle1 : (2 * (m : ℝ) - 6) / (2 * ((m : ℝ) - 2)) ≤ 1 :=
                (div_le_one (by linarith)).mpr (by linarith)
              have : bF * (-(1 / (2 * ((m : ℝ) - 2))) * vprev) =
                  -((2 * (m : ℝ) - 6) / (2 * ((m : ℝ) - 2))) * vprev := by simp only [bF]; ring
              rw [this]; nlinarith
            · -- -vprev ≤ bF * dS ≥ 0
              have hpos : (0 : ℝ) ≤ bF * dS := by
                simp only [bF, dS]; exact mul_nonneg (by linarith) (mul_nonneg hUprev_nn hvprev_nn)
              linarith
          have hup_bnd : max (max (aF * cS) (aF * dS)) (max (bF * cS) (bF * dS)) ≤
              singleCycleUpper m * (valency m (singleCyclePart m (by omega)) : ℝ) := by
            rw [hval_m, hUm]
            have hrhs : 1 / (4 * ((m : ℝ) - 2)) * (2 * ((m : ℝ) - 1) * vprev) =
                (((m : ℝ) - 1) / (2 * ((m : ℝ) - 2))) * vprev := by
              field_simp [show (m : ℝ) - 2 ≠ 0 by linarith]; ring
            rw [hrhs, hcS_eq]
            refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
            · -- aF * cS = ((m - 1) / (2(m - 2))) * vprev (EXACT!)
              have : aF * (-(1 / (2 * ((m : ℝ) - 2))) * vprev) =
                  (((m : ℝ) - 1) / (2 * ((m : ℝ) - 2))) * vprev := by simp only [aF]; ring
              rw [this]
            · -- aF * dS ≤ 0 ≤ RHS
              have hneg : aF * dS ≤ 0 := by
                simp only [aF, dS]
                exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hUprev_nn hvprev_nn)
              have hpos : (0 : ℝ) ≤ (((m : ℝ) - 1) / (2 * ((m : ℝ) - 2))) * vprev :=
                mul_nonneg (div_nonneg (by linarith) (by linarith)) hvprev_nn
              linarith
            · -- bF * cS ≤ 0 ≤ RHS
              have hneg : bF * (-(1 / (2 * ((m : ℝ) - 2))) * vprev) ≤ 0 := by
                simp only [bF]
                exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
                  (mul_nonpos_of_nonpos_of_nonneg (by have : (0 : ℝ) < 1 / (2 * ((m : ℝ) - 2)) := div_pos one_pos (by linarith); linarith) hvprev_nn)
              have hpos : (0 : ℝ) ≤ (((m : ℝ) - 1) / (2 * ((m : ℝ) - 2))) * vprev :=
                mul_nonneg (div_nonneg (by linarith) (by linarith)) hvprev_nn
              linarith
            · -- bF * dS ≤ (1/2) * vprev ≤ ((m - 1) / (2(m - 2))) * vprev
              have h1 : bF * singleCycleUpper (m - 1) ≤ 1 / 2 := by
                calc bF * singleCycleUpper (m - 1)
                    ≤ bF * (1 / (4 * ((m : ℝ) - 3))) := mul_le_mul_of_nonneg_left hUprev_le (by simp only [bF]; linarith)
                  _ = 1 / 2 := by simp only [bF]; field_simp [show (m : ℝ) - 3 ≠ 0 by linarith]; ring
              have h2 : (1 / 2 : ℝ) ≤ ((m : ℝ) - 1) / (2 * ((m : ℝ) - 2)) := by
                rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
              have : bF * dS = (bF * singleCycleUpper (m - 1)) * vprev := by simp only [dS]; ring
              rw [this]; exact mul_le_mul_of_nonneg_right (le_trans h1 h2) hvprev_nn
          exact ⟨le_trans (mul_le_mul_of_nonneg_right hlo_bnd (sq_nonneg _)) hprod.1,
                 le_trans hprod.2 (mul_le_mul_of_nonneg_right hup_bnd (sq_nonneg _))⟩

/-- Symmetric absolute-value corollary of `Lemma L5`: for all `m ≥ 2` and `f ∈ W_ge m 1`,
    `|⟪f, A_{[m]} f⟫| ≤ (1 / (2(m - 1))) * v_{[m]} * ‖f‖²`. -/
theorem L5_singleCycle_abs_Wge1 {m : ℕ} (hm : 2 ≤ m) {f : PMVec m} (hf : f ∈ W_ge m 1) :
    |inner ℝ f (A_op (singleCyclePart m (by omega)) f)| ≤
      (1 / (2 * ((m : ℝ) - 1))) * (valency m (singleCyclePart m (by omega)) : ℝ) * ‖f‖ ^ 2 := by
  have hb := L5_singleCycle_bounds m hm f hf
  have hU := singleCycleUpper_le_half_inv hm
  have hv_nn : (0 : ℝ) ≤ (valency m (singleCyclePart m (by omega)) : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  exact ⟨by linarith [hb.1],
         le_trans hb.2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU hv_nn) (sq_nonneg _))⟩

/-- Piece A partition `[n - 1, 1]` of `n` (`n ≥ 2`). -/
def pieceA_part1 (n : ℕ) (hn : 2 ≤ n) : Nat.Partition n where
  parts := (n - 1) ::ₘ {1}
  parts_pos := fun h => by
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at h; omega
  parts_sum := by simp; omega

/-- Piece A partition `[n - 2, 1, 1]` of `n` (`n ≥ 3`). -/
def pieceA_part2 (n : ℕ) (hn : 3 ≤ n) : Nat.Partition n where
  parts := (n - 2) ::ₘ 1 ::ₘ {1}
  parts_pos := fun h => by
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at h; omega
  parts_sum := by simp; omega

lemma one_mem_pieceA_part1 {n : ℕ} (hn : 2 ≤ n) : 1 ∈ (pieceA_part1 n hn).parts := by
  simp [pieceA_part1]

lemma one_mem_pieceA_part2 {n : ℕ} (hn : 3 ≤ n) : 1 ∈ (pieceA_part2 n hn).parts := by
  simp [pieceA_part2]

lemma peelOne_pieceA_part1 {n : ℕ} (hn : 2 ≤ n) :
    peelOne (pieceA_part1 n hn) (one_mem_pieceA_part1 hn) = singleCyclePart (n - 1) (by omega) := by
  apply Nat.Partition.ext
  change ((n - 1) ::ₘ 1 ::ₘ (0 : Multiset ℕ)).erase 1 = {n - 1}
  rw [Multiset.cons_swap, Multiset.erase_cons_head]
  rfl

lemma peelOne_pieceA_part2 {n : ℕ} (hn : 3 ≤ n) :
    peelOne (pieceA_part2 n hn) (one_mem_pieceA_part2 hn) = pieceA_part1 (n - 1) (by omega) := by
  apply Nat.Partition.ext
  change ((n - 2) ::ₘ 1 ::ₘ ({1} : Multiset ℕ)).erase 1 = (n - 1 - 1) ::ₘ {1}
  rw [Multiset.cons_swap, Multiset.erase_cons_head, show n - 1 - 1 = n - 2 by omega]

lemma omegaW1_pieceA_part1 {n : ℕ} (hn : 3 ≤ n) :
    omegaW1 n (pieceA_part1 n (by omega)) = 1 / (2 * (n : ℝ)) := by
  have hr1 : partCount (pieceA_part1 n (by omega)) 1 = 1 := by
    unfold partCount pieceA_part1
    simp [show 1 ≠ n - 1 by omega]
  rw [omegaW1, hr1]
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast; field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]; ring

/-- **`Lemma L5` Piece A (`[n - 1, 1]`):**
    For `n ≥ 3` and `f ∈ W_ge n 2`:
      `-(1 / (2(n - 2))) * v * ‖f‖² ≤ ⟪f, A_{[n-1, 1]} f⟫ ≤ singleCycleUpper (n - 1) * v * ‖f‖²`.
    Moreover, for `n ≥ 5`, `singleCycleUpper (n - 1) ≤ omegaW1 n [n - 1, 1] = 1 / (2n)`. -/
theorem L5_pieceA_n_sub_one {n : ℕ} (hn : 3 ≤ n) {f : PMVec n} (hf : f ∈ W_ge n 2) :
    -(1 / (2 * ((n : ℝ) - 2))) * (valency n (pieceA_part1 n (by omega)) : ℝ) * ‖f‖ ^ 2 ≤
      inner ℝ f (A_op (pieceA_part1 n (by omega)) f) ∧
    inner ℝ f (A_op (pieceA_part1 n (by omega)) f) ≤
      singleCycleUpper (n - 1) * (valency n (pieceA_part1 n (by omega)) : ℝ) * ‖f‖ ^ 2 := by
  have h := L4_peel_step_bounds (k := 1) (by omega : 1 ≤ n) (pieceA_part1 n (by omega))
    (one_mem_pieceA_part1 (by omega))
    (-(1 / (2 * ((n : ℝ) - 2)))) (singleCycleUpper (n - 1))
    (fun g hg => by
      rw [peelOne_pieceA_part1 (by omega)]
      have hsub := L5_singleCycle_bounds (n - 1) (by omega) g hg
      have hn1 : ((n - 1 : ℕ) : ℝ) - 1 = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rwa [hn1] at hsub)
    hf
  exact h

theorem L5_pieceA_n_sub_one_le_omegaW1 {n : ℕ} (hn : 5 ≤ n) {f : PMVec n} (hf : f ∈ W_ge n 2) :
    inner ℝ f (A_op (pieceA_part1 n (by omega)) f) ≤
      omegaW1 n (pieceA_part1 n (by omega)) * (valency n (pieceA_part1 n (by omega)) : ℝ) * ‖f‖ ^ 2 := by
  have h := (L5_pieceA_n_sub_one (by omega) hf).2
  have hle : singleCycleUpper (n - 1) ≤ omegaW1 n (pieceA_part1 n (by omega)) := by
    rw [omegaW1_pieceA_part1 (by omega)]
    unfold singleCycleUpper
    by_cases hn5 : n = 5
    · subst hn5; norm_num
    · simp only [show n - 1 ≠ 2 by omega, show n - 1 ≠ 3 by omega, show n - 1 ≠ 4 by omega, ↓reduceIte]
      have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 6 ≤ n by omega)
      have hsub : ((n - 1 : ℕ) : ℝ) - 2 = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hv_nn : (0 : ℝ) ≤ (valency n (pieceA_part1 n (by omega)) : ℝ) := Nat.cast_nonneg _
  exact le_trans h (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hv_nn) (sq_nonneg _))

/-- **`Lemma L5` Piece A (`[n - 2, 1, 1]`):**
    For all `n ≥ 5` and `f ∈ W_ge n 2`, `|⟪f, A_{[n-2, 1, 1]} f⟫| ≤ (1 / (2(n - 3))) * v * ‖f‖²`. -/
theorem L5_pieceA_n_sub_two_abs {n : ℕ} (hn : 5 ≤ n) {f : PMVec n} (hf : f ∈ W_ge n 2) :
    |inner ℝ f (A_op (pieceA_part2 n (by omega)) f)| ≤
      (1 / (2 * ((n : ℝ) - 3))) * (valency n (pieceA_part2 n (by omega)) : ℝ) * ‖f‖ ^ 2 := by
  have hstep1 : ∀ g : PMVec (n - 1), g ∈ W_ge (n - 1) 1 →
      -(1 / (2 * ((n : ℝ) - 3))) * (valency (n - 1) (pieceA_part1 (n - 1) (by omega)) : ℝ) * ‖g‖ ^ 2 ≤
        inner ℝ g (A_op (pieceA_part1 (n - 1) (by omega)) g) ∧
      inner ℝ g (A_op (pieceA_part1 (n - 1) (by omega)) g) ≤
        (1 / (2 * ((n : ℝ) - 3))) * (valency (n - 1) (pieceA_part1 (n - 1) (by omega)) : ℝ) * ‖g‖ ^ 2 := fun g hg => by
    have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hω : omegaW1 (n - 1) (pieceA_part1 (n - 1) (by omega)) = 1 / (2 * ((n : ℝ) - 1)) := by
      rw [omegaW1_pieceA_part1 (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
    refine W_ge_one_bounds_of_W_ge_two (by omega) (pieceA_part1 (n - 1) (by omega))
      (-(1 / (2 * ((n : ℝ) - 3)))) (1 / (2 * ((n : ℝ) - 3)))
      (by rw [hω]; have h1 : (0 : ℝ) < 1 / (2 * ((n : ℝ) - 3)) := div_pos one_pos (by linarith)
          have h2 : (0 : ℝ) < 1 / (2 * ((n : ℝ) - 1)) := div_pos one_pos (by linarith); linarith)
      (by rw [hω, div_le_div_iff₀ (by linarith) (by linarith)]; linarith)
      (fun u hu => ?_) hg
    have h2 := L5_pieceA_n_sub_one (n := n - 1) (by omega) hu
    have hsub1 : ((n - 1 : ℕ) : ℝ) - 2 = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub1] at h2
    have hU_le : singleCycleUpper (n - 1 - 1) ≤ 1 / (2 * ((n : ℝ) - 3)) := by
      have hU := singleCycleUpper_le_half_inv (m := n - 2) (by omega)
      have heq : n - 1 - 1 = n - 2 := by omega
      have hsub2 : ((n - 2 : ℕ) : ℝ) - 1 = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [heq]; rwa [hsub2] at hU
    have hv_nn : (0 : ℝ) ≤ (valency (n - 1) (pieceA_part1 (n - 1) (by omega)) : ℝ) := Nat.cast_nonneg _
    exact ⟨h2.1, le_trans h2.2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU_le hv_nn) (sq_nonneg _))⟩
  have hpeel := L4_peel_step_bounds (k := 1) (by omega : 1 ≤ n) (pieceA_part2 n (by omega))
    (one_mem_pieceA_part2 (by omega))
    (-(1 / (2 * ((n : ℝ) - 3)))) (1 / (2 * ((n : ℝ) - 3)))
    (fun g hg => by rw [peelOne_pieceA_part2 (by omega)]; exact hstep1 g hg) hf
  rw [abs_le]; exact ⟨by linarith [hpeel.1], hpeel.2⟩

/-- Explicit `n = 5, [3, 1, 1]` corollary: `|⟪f, A_{[3,1,1]} f⟫| ≤ (1/4) * v * ‖f‖²` on `W_ge 5 2`. -/
theorem L5_n5_311_bound {f : PMVec 5} (hf : f ∈ W_ge 5 2) :
    |inner ℝ f (A_op (pieceA_part2 5 (by omega)) f)| ≤
      (1 / 4 : ℝ) * (valency 5 (pieceA_part2 5 (by omega)) : ℝ) * ‖f‖ ^ 2 := by
  have h := L5_pieceA_n_sub_two_abs (n := 5) (by omega) hf
  have hc : (1 / (2 * (((5 : ℕ) : ℝ) - 3))) = (1 / 4 : ℝ) := by norm_num
  rwa [hc] at h

/-- Explicit asymmetric `n = 6, [4, 1, 1]` corollary: `-(1/6) * v * ‖f‖² ≤ ⟪f, A_{[4,1,1]} f⟫ ≤ (1/10) * v * ‖f‖²`
    on `W_ge 6 2` (sharper upper bound `1/10 ≤ 1/4` from `omegaW1 5 [4, 1] = 1/10` and `U(4) = 1/12`). -/
theorem L5_n6_411_bounds {f : PMVec 6} (hf : f ∈ W_ge 6 2) :
    -(1 / 6 : ℝ) * (valency 6 (pieceA_part2 6 (by omega)) : ℝ) * ‖f‖ ^ 2 ≤
      inner ℝ f (A_op (pieceA_part2 6 (by omega)) f) ∧
    inner ℝ f (A_op (pieceA_part2 6 (by omega)) f) ≤
      (1 / 10 : ℝ) * (valency 6 (pieceA_part2 6 (by omega)) : ℝ) * ‖f‖ ^ 2 := by
  have h5 : ∀ g : PMVec 5, g ∈ W_ge 5 1 →
      -(1 / 6 : ℝ) * (valency 5 (pieceA_part1 5 (by omega)) : ℝ) * ‖g‖ ^ 2 ≤
        inner ℝ g (A_op (pieceA_part1 5 (by omega)) g) ∧
      inner ℝ g (A_op (pieceA_part1 5 (by omega)) g) ≤
        (1 / 10 : ℝ) * (valency 5 (pieceA_part1 5 (by omega)) : ℝ) * ‖g‖ ^ 2 := fun g hg => by
    have hω : omegaW1 5 (pieceA_part1 5 (by omega)) = 1 / 10 := by
      rw [omegaW1_pieceA_part1 (by omega)]; norm_num
    refine W_ge_one_bounds_of_W_ge_two (by omega) (pieceA_part1 5 (by omega))
      (-(1 / 6)) (1 / 10) (by rw [hω]; norm_num) (by rw [hω])
      (fun u hu => ?_) hg
    have h := L5_pieceA_n_sub_one (n := 5) (by omega) hu
    have hU4 : singleCycleUpper (5 - 1) = 1 / 12 := by unfold singleCycleUpper; norm_num
    have hlo5 : -(1 / (2 * (((5 : ℕ) : ℝ) - 2))) = -(1 / 6) := by norm_num
    have hv_nn : (0 : ℝ) ≤ (valency 5 (pieceA_part1 5 (by omega)) : ℝ) := Nat.cast_nonneg _
    rw [hU4, hlo5] at h
    exact ⟨h.1, le_trans h.2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (1 / 12 : ℝ) ≤ 1 / 10) hv_nn) (sq_nonneg _))⟩
  exact L4_peel_step_bounds (k := 1) (by omega : 1 ≤ 6) (pieceA_part2 6 (by omega))
    (one_mem_pieceA_part2 (by omega)) (-(1 / 6)) (1 / 10)
    (fun g hg => by rw [peelOne_pieceA_part2 (by omega)]; exact h5 g hg) hf

end

end PMScheme
