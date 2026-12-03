import PMScheme.Base
import PMScheme.SingleCycle

/-!
# Module 4 (`PMScheme.GarlandAndJohnson`): Garland Decay, `W_{≥4}` Flip Gap & Johnson Harmonics

Primary source:
- H. Gupta, A. Herman, A. Lacaze-Masmonteil, R. Maleki, K. Meagher,
  *"On the Second Largest Eigenvalue of Certain Graphs in the Perfect Matching Association Scheme"*,
  *Electronic Journal of Combinatorics* **33**(3) (2026), #P3.39 (`DOI: 10.37236/15092`,
  `arXiv:2510.17135v2`), Conjectures 1.3 & 6.1 and §6.

This module proves:
- **`Lemma L9`:** Division-free Garland commutator & cubic decay `P_0^{(m)}(f)` on `W_{≥4}^{(n)}`
  (`∀ n ≥ 6`) and top-window `P_0^{(2)}(f) ≤ 2(n+6)/(9(n-1))` on `W_{≥n-3}^{(n)}` (`∀ n ≥ 5`).
- **`Lemma L10`:** Exact `W_r` flip intertwining (`λ_min(L_flip|_{W_r}) ≥ r(2n - 2r + 1)`),
  uniform flip spectral gap `λ_min(L_flip|_{W_{≥4}}) ≥ 4(2n - 7)` (`∀ n ≥ 7`), and
  `λ_min(L_flip|_{W_{≥3}^{(6)}}) ≥ 20`.
- **`Lemma L11`:** Johnson harmonic decomposition of `V_{2c}`, orthogonality of `T U_{2r→2c}(H_{2r})`,
  Pascal identity `S(A, r)`, exact closed form `q(n, c, r)`, and all-`n` analytic bound
  `q_{00}(f) ≤ 9 / (2 * choose n 4)` for all `n ≥ 10, 4 ≤ c ≤ (n - 2) / 2, f ∈ W_{≥4}^{(n)}`.

Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/

namespace PMScheme

noncomputable section

open Finset BigOperators Equiv.Perm

/-! ### 1. Partial-Matching Edge Operations and Combinatorial Identities for `Lemma L9` -/

/-- Drop the edge `{x, E x}` from a partial matching `E : PartialMatch n k` when `x ∈ E.val.support`. -/
def dropEdge {n k : ℕ} (E : PartialMatch n k) {x : Fin (2 * n)} (hx : x ∈ E.val.support) :
    PartialMatch n (k - 1) :=
  ⟨E.val * Equiv.swap x (E.val x), by
    have hne : x ≠ E.val x := (Equiv.Perm.mem_support.mp hx).symm
    have hcomm : Commute E.val (Equiv.swap x (E.val x)) := by
      rw [Commute, SemiconjBy]; ext y; simp only [Equiv.Perm.mul_apply]
      by_cases hy1 : y = x
      · subst hy1; simp [Equiv.swap_apply_left, Equiv.swap_apply_right, E.apply_apply]
      · by_cases hy2 : y = E.val x
        · subst hy2; simp [Equiv.swap_apply_right, Equiv.swap_apply_left, E.apply_apply]
        · have hEy1 : E.val y ≠ x := fun h => hy2 (by rw [← h, E.apply_apply])
          have hEy2 : E.val y ≠ E.val x := fun h => hy1 (E.val.injective h)
          simp [Equiv.swap_apply_of_ne_of_ne hy1 hy2, Equiv.swap_apply_of_ne_of_ne hEy1 hEy2]
    have hsq : (E.val * Equiv.swap x (E.val x)) * (E.val * Equiv.swap x (E.val x)) = 1 := by
      calc (E.val * Equiv.swap x (E.val x)) * (E.val * Equiv.swap x (E.val x))
          = E.val * (Equiv.swap x (E.val x) * E.val) * Equiv.swap x (E.val x) := by group
        _ = E.val * (E.val * Equiv.swap x (E.val x)) * Equiv.swap x (E.val x) := by rw [hcomm.symm.eq]
        _ = (E.val * E.val) * (Equiv.swap x (E.val x) * Equiv.swap x (E.val x)) := by group
        _ = 1 := by rw [E.prop.1, Equiv.swap_mul_self, mul_one]
    have hsupp : (E.val * Equiv.swap x (E.val x)).support = E.val.support \ {x, E.val x} := by
      ext y
      simp only [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, Finset.mem_sdiff,
                 Finset.mem_insert, Finset.mem_singleton, not_or]
      by_cases hy1 : y = x
      · subst hy1; simp [Equiv.swap_apply_left, E.apply_apply]
      · by_cases hy2 : y = E.val x
        · subst hy2; simp [Equiv.swap_apply_right, E.apply_apply]
        · simp [Equiv.swap_apply_of_ne_of_ne hy1 hy2, hy1, hy2]
    refine ⟨hsq, ?_⟩
    have hsub : ({x, E.val x} : Finset (Fin (2 * n))) ⊆ E.val.support := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hx
      · exact E.apply_mem_support hx
    have hpos : 2 ≤ E.val.support.card := by
      calc 2 = ({x, E.val x} : Finset (Fin (2 * n))).card := (Finset.card_pair hne).symm
        _ ≤ E.val.support.card := Finset.card_le_card hsub
    rw [hsupp, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hne, E.prop.2]; omega⟩

lemma dropEdge_support {n k : ℕ} (E : PartialMatch n k) {x : Fin (2 * n)} (hx : x ∈ E.val.support) :
    (dropEdge E hx).val.support = E.val.support \ {x, E.val x} := by
  ext y
  simp only [dropEdge, Equiv.Perm.mem_support, Equiv.Perm.mul_apply, Finset.mem_sdiff,
             Finset.mem_insert, Finset.mem_singleton, not_or]
  by_cases hy1 : y = x
  · subst hy1; simp [Equiv.swap_apply_left, E.apply_apply]
  · by_cases hy2 : y = E.val x
    · subst hy2; simp [Equiv.swap_apply_right, E.apply_apply]
    · simp [Equiv.swap_apply_of_ne_of_ne hy1 hy2, hy1, hy2]

lemma dropEdge_subMatch {n k : ℕ} (E : PartialMatch n k) {x : Fin (2 * n)} (hx : x ∈ E.val.support) :
    subMatch (dropEdge E hx).val E.val := by
  intro y hy
  rw [dropEdge_support, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  simp [dropEdge, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hy.2.1 hy.2.2]

lemma subMatch_support_subset {n : ℕ} {ρ₁ ρ₂ : Equiv.Perm (Fin (2 * n))}
    (h : subMatch ρ₁ ρ₂) : ρ₁.support ⊆ ρ₂.support := by
  intro x hx
  rw [Equiv.Perm.mem_support] at hx ⊢
  rwa [h x (Equiv.Perm.mem_support.mpr hx)]

lemma eq_of_subMatch_of_card_eq {n r : ℕ} {E₁ E₂ : PartialMatch n r}
    (h : subMatch E₁.val E₂.val) : E₁ = E₂ := by
  have hsupp : E₁.val.support = E₂.val.support :=
    Finset.eq_of_subset_of_card_le (subMatch_support_subset h) (by rw [E₁.prop.2, E₂.prop.2])
  apply Subtype.ext; apply Equiv.Perm.ext; intro x
  by_cases hx : x ∈ E₁.val.support
  · exact (h x hx).symm
  · have hx2 : x ∉ E₂.val.support := by rwa [← hsupp]
    rw [Equiv.Perm.notMem_support.mp hx, Equiv.Perm.notMem_support.mp hx2]

lemma eq_dropEdge_of_subMatch {n k : ℕ} {Em : PartialMatch n (k - 1)} {E : PartialMatch n k}
    (hsub : subMatch Em.val E.val) {x : Fin (2 * n)}
    (hx : x ∈ E.val.support) (hxnot : x ∉ Em.val.support) :
    Em = dropEdge E hx := by
  have hExnot : E.val x ∉ Em.val.support := by
    intro hmem
    have h1 := Em.apply_mem_support hmem
    have h2 := hsub (E.val x) hmem
    rw [E.apply_apply] at h2; exact hxnot (h2 ▸ h1)
  have hsub2 : subMatch Em.val (dropEdge E hx).val := by
    intro y hy
    have hy1 : y ≠ x := fun h => hxnot (h ▸ hy)
    have hy2 : y ≠ E.val x := fun h => hExnot (h ▸ hy)
    have hval : (dropEdge E hx).val y = E.val y := by
      simp [dropEdge, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hy1 hy2]
    rw [hval, hsub y hy]
  exact eq_of_subMatch_of_card_eq hsub2

lemma subMatch_extendMatch_partial_iff {n r s : ℕ} (E : PartialMatch n r)
    {u v : Fin (2 * n)} (hu : u ∉ E.val.support) (hv : v ∉ E.val.support) (huv : u ≠ v)
    (F : PartialMatch n s) :
    subMatch (extendMatch E hu hv huv).val F.val ↔ subMatch E.val F.val ∧ F.val u = v := by
  have hdisj : Disjoint E.val (Equiv.swap u v) := by
    rw [Equiv.Perm.disjoint_iff_disjoint_support, Equiv.Perm.support_swap huv, Finset.disjoint_right]
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsupp : (extendMatch E hu hv huv).val.support = E.val.support ∪ {u, v} := by
    change (E.val * Equiv.swap u v).support = _
    rw [hdisj.support_mul, Equiv.Perm.support_swap huv]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, ?_⟩
    · have hx' : x ∈ (extendMatch E hu hv huv).val.support := by rw [hsupp]; exact Finset.mem_union_left _ hx
      have hx_ne : x ≠ u ∧ x ≠ v := ⟨fun h1 => hu (h1 ▸ hx), fun h1 => hv (h1 ▸ hx)⟩
      simpa [extendMatch, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx_ne.1 hx_ne.2] using h x hx'
    · have hu' : u ∈ (extendMatch E hu hv huv).val.support := by rw [hsupp]; simp
      have hEv : E.val v = v := Equiv.Perm.notMem_support.mp hv
      simpa [extendMatch, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hEv] using h u hu'
  · rintro ⟨hE, hFu⟩ x hx
    rw [hsupp, Finset.mem_union] at hx
    rcases hx with hxE | hxuv
    · have hx_ne : x ≠ u ∧ x ≠ v := ⟨fun h1 => hu (h1 ▸ hxE), fun h1 => hv (h1 ▸ hxE)⟩
      simpa [extendMatch, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx_ne.1 hx_ne.2] using hE x hxE
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxuv
      rcases hxuv with hx1 | hx2
      · subst x
        have hEv : E.val v = v := Equiv.Perm.notMem_support.mp hv
        simpa [extendMatch, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hEv] using hFu
      · subst x
        have hEu : E.val u = u := Equiv.Perm.notMem_support.mp hu
        have hFv : F.val v = u := by rw [← hFu, F.apply_apply]
        simpa [extendMatch, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hEu] using hFv

lemma extendMatch_support {n r : ℕ} (E : PartialMatch n r) {u v : Fin (2 * n)}
    (hu : u ∉ E.val.support) (hv : v ∉ E.val.support) (huv : u ≠ v) :
    (extendMatch E hu hv huv).val.support = E.val.support ∪ {u, v} := by
  have hdisj : Disjoint E.val (Equiv.swap u v) := by
    rw [Equiv.Perm.disjoint_iff_disjoint_support, Equiv.Perm.support_swap huv, Finset.disjoint_right]
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  change (E.val * Equiv.swap u v).support = _
  rw [hdisj.support_mul, Equiv.Perm.support_swap huv]

lemma card_subMatch_down {n k : ℕ} (hk : 1 ≤ k) (E : PartialMatch n k) :
    (Finset.univ.filter (fun Em : PartialMatch n (k - 1) => subMatch Em.val E.val)).card = k := by
  let S := Finset.univ.filter (fun Em : PartialMatch n (k - 1) => subMatch Em.val E.val)
  change S.card = k
  have hfib : E.val.support.card = ∑ Em ∈ S, (E.val.support.filter (fun x => x ∉ Em.val.support)).card := by
    have h1 : ∀ x ∈ E.val.support, (S.filter (fun Em => x ∉ Em.val.support)).card = 1 := by
      intro x hx
      have hsing : S.filter (fun Em => x ∉ Em.val.support) = {dropEdge E hx} := by
        ext Em
        simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, hxnot⟩; exact eq_dropEdge_of_subMatch hsub hx hxnot
        · rintro rfl; exact ⟨dropEdge_subMatch E hx, by rw [dropEdge_support]; simp⟩
      rw [hsing, Finset.card_singleton]
    calc E.val.support.card
        = ∑ x ∈ E.val.support, (S.filter (fun Em => x ∉ Em.val.support)).card := by
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ Em ∈ S, (E.val.support.filter (fun x => x ∉ Em.val.support)).card := by
            simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  have htwo : ∀ Em ∈ S, (E.val.support.filter (fun x => x ∉ Em.val.support)).card = 2 := by
    intro Em hEm
    have hsub : Em.val.support ⊆ E.val.support := subMatch_support_subset (Finset.mem_filter.mp hEm).2
    have hfilt : E.val.support.filter (fun x => x ∉ Em.val.support) = E.val.support \ Em.val.support := by
      ext x; simp [Finset.mem_sdiff]
    rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, E.prop.2, Em.prop.2]; omega
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, E.prop.2] at hfib; omega

lemma card_subMatch_up {n k : ℕ} (hk : k ≤ n) (E : PartialMatch n k) :
    (Finset.univ.filter (fun E' : PartialMatch n (k + 1) => subMatch E.val E'.val)).card =
      (n - k) * (2 * (n - k) - 1) := by
  let S := Finset.univ.filter (fun E' : PartialMatch n (k + 1) => subMatch E.val E'.val)
  change S.card = (n - k) * (2 * (n - k) - 1)
  let C := (Finset.univ : Finset (Fin (2 * n))).filter (fun x => x ∉ E.val.support)
  let P := (C ×ˢ C).filter (fun p => p.1 ≠ p.2)
  have hC : C.card = 2 * (n - k) := by
    have : C = E.val.supportᶜ := by ext x; simp [C]
    rw [this, Finset.card_compl, Fintype.card_fin, E.prop.2]; omega
  have hP : P.card = 2 * (n - k) * (2 * (n - k) - 1) := by
    have hdiag : ((C ×ˢ C).filter (fun p => p.1 = p.2)).card = C.card := by
      refine Finset.card_bij (fun p _ => p.1)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        (fun a ha b hb h => Prod.ext h ((Finset.mem_filter.mp ha).2.symm.trans (h.trans (Finset.mem_filter.mp hb).2)))
        (fun x hx => ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩)
    have hsplit := Finset.card_filter_add_card_filter_not (s := C ×ˢ C) (p := fun p : Fin (2 * n) × Fin (2 * n) => p.1 = p.2)
    have hPe : (C ×ˢ C).filter (fun p => ¬ p.1 = p.2) = P := rfl
    rw [hPe, hdiag, Finset.card_product, hC] at hsplit
    have hmul : 2 * (n - k) * (2 * (n - k) - 1) + 2 * (n - k) = 2 * (n - k) * (2 * (n - k)) := by
      cases h : 2 * (n - k) with
      | zero => simp
      | succ d => simp only [Nat.add_sub_cancel]; ring
    omega
  have hfib : P.card = ∑ E' ∈ S, (P.filter (fun p => E'.val p.1 = p.2)).card := by
    have h1 : ∀ p ∈ P, (S.filter (fun E' => E'.val p.1 = p.2)).card = 1 := by
      intro ⟨u, v⟩ hp
      have hp1 := Finset.mem_filter.mp hp
      have hu : u ∉ E.val.support := (Finset.mem_filter.mp (Finset.mem_product.mp hp1.1).1).2
      have hv : v ∉ E.val.support := (Finset.mem_filter.mp (Finset.mem_product.mp hp1.1).2).2
      have huv : u ≠ v := hp1.2
      have hsing : S.filter (fun E' => E'.val u = v) = {extendMatch E hu hv huv} := by
        ext E'
        simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, hE'u⟩
          exact (eq_of_subMatch_of_card_eq ((subMatch_extendMatch_partial_iff E hu hv huv E').mpr ⟨hsub, hE'u⟩)).symm
        · rintro rfl; exact (subMatch_extendMatch_partial_iff E hu hv huv _).mp (subMatch_refl _)
      rw [hsing, Finset.card_singleton]
    calc P.card
        = ∑ p ∈ P, (S.filter (fun E' => E'.val p.1 = p.2)).card := by
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ E' ∈ S, (P.filter (fun p => E'.val p.1 = p.2)).card := by
            simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  have htwo : ∀ E' ∈ S, (P.filter (fun p => E'.val p.1 = p.2)).card = 2 := by
    intro E' hE'
    have hsub : subMatch E.val E'.val := (Finset.mem_filter.mp hE').2
    have hdiff_card : (E'.val.support \ E.val.support).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subMatch_support_subset hsub), E'.prop.2, E.prop.2]; omega
    obtain ⟨u, v, huv, hdiff⟩ := Finset.card_eq_two.mp hdiff_card
    have huD : u ∈ E'.val.support \ E.val.support := hdiff ▸ by simp
    have hvD : v ∈ E'.val.support \ E.val.support := hdiff ▸ by simp
    have hE'u_mem : E'.val u ∈ E'.val.support \ E.val.support := by
      rw [Finset.mem_sdiff] at huD ⊢
      refine ⟨E'.apply_mem_support huD.1, fun hmem => ?_⟩
      have h2 := hsub (E'.val u) hmem; rw [E'.apply_apply] at h2
      exact huD.2 (h2 ▸ E.apply_mem_support hmem)
    have hE'u : E'.val u = v := by
      rw [hdiff, Finset.mem_insert, Finset.mem_singleton] at hE'u_mem
      rcases hE'u_mem with heq | heq
      · exact absurd heq (Equiv.Perm.mem_support.mp (Finset.mem_sdiff.mp huD).1)
      · exact heq
    have hE'v : E'.val v = u := by rw [← hE'u, E'.apply_apply]
    have hfilt : P.filter (fun p => E'.val p.1 = p.2) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, P, Finset.mem_product, C, Finset.mem_univ, true_and,
                 Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hE'ab⟩
        have haS : a ∈ E'.val.support := Equiv.Perm.mem_support.mpr (by rw [hE'ab]; exact hab.symm)
        have haD : a ∈ ({u, v} : Finset (Fin (2 * n))) := hdiff ▸ Finset.mem_sdiff.mpr ⟨haS, ha⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at haD
        rcases haD with rfl | rfl
        · exact Or.inl ⟨rfl, by rw [← hE'ab, hE'u]⟩
        · exact Or.inr ⟨rfl, by rw [← hE'ab, hE'v]⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨(Finset.mem_sdiff.mp huD).2, (Finset.mem_sdiff.mp hvD).2⟩, huv⟩, hE'u⟩
        · exact ⟨⟨⟨(Finset.mem_sdiff.mp hvD).2, (Finset.mem_sdiff.mp huD).2⟩, huv.symm⟩, hE'v⟩
    rw [hfilt, Finset.card_pair (fun h => huv (congrArg Prod.fst h))]
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, hP] at hfib
  rw [mul_assoc] at hfib; omega

lemma card_subMatch_ext_in_PM {n k : ℕ} (hk : k ≤ n) (E : PartialMatch n k) (σ : PM n)
    (hEσ : subMatch E.val σ.val) :
    (Finset.univ.filter (fun E' : PartialMatch n (k + 1) =>
      subMatch E.val E'.val ∧ subMatch E'.val σ.val)).card = n - k := by
  let S := Finset.univ.filter (fun E' : PartialMatch n (k + 1) =>
    subMatch E.val E'.val ∧ subMatch E'.val σ.val)
  change S.card = n - k
  let C := (Finset.univ : Finset (Fin (2 * n))).filter (fun x => x ∉ E.val.support)
  have hC : C.card = 2 * (n - k) := by
    have : C = E.val.supportᶜ := by ext x; simp [C]
    rw [this, Finset.card_compl, Fintype.card_fin, E.prop.2]; omega
  have hfib : C.card = ∑ E' ∈ S, (C.filter (fun x => x ∈ E'.val.support)).card := by
    have h1 : ∀ x ∈ C, (S.filter (fun E' => x ∈ E'.val.support)).card = 1 := by
      intro x hx
      have hxnot : x ∉ E.val.support := (Finset.mem_filter.mp hx).2
      have hσxnot : σ.val x ∉ E.val.support := by
        intro hmem; have h2 := hEσ (σ.val x) hmem; rw [σ.apply_apply] at h2
        exact hxnot (h2 ▸ E.apply_mem_support hmem)
      let E0 := extendMatch E hxnot hσxnot (σ.ne_self x).symm
      have hE0_subE : subMatch E.val E0.val :=
        ((subMatch_extendMatch_partial_iff E hxnot hσxnot (σ.ne_self x).symm E0).mp (subMatch_refl E0.val)).1
      have hE0_subσ : subMatch E0.val σ.val :=
        (subMatch_extendMatch_iff E hxnot hσxnot (σ.ne_self x).symm σ).mpr ⟨hEσ, rfl⟩
      have hx_E0 : x ∈ E0.val.support := by
        dsimp only [E0]; rw [extendMatch_support]; simp
      have hsing : S.filter (fun E' => x ∈ E'.val.support) = {E0} := by
        ext E'
        simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hEE', hE'σ⟩, hxE'⟩
          have hE'x : E'.val x = σ.val x := (hE'σ x hxE').symm
          exact (eq_of_subMatch_of_card_eq
            ((subMatch_extendMatch_partial_iff E hxnot hσxnot (σ.ne_self x).symm E').mpr ⟨hEE', hE'x⟩)).symm
        · rintro rfl; exact ⟨⟨hE0_subE, hE0_subσ⟩, hx_E0⟩
      rw [hsing, Finset.card_singleton]
    calc C.card
        = ∑ x ∈ C, (S.filter (fun E' => x ∈ E'.val.support)).card := by
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ E' ∈ S, (C.filter (fun x => x ∈ E'.val.support)).card := by
            simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  have htwo : ∀ E' ∈ S, (C.filter (fun x => x ∈ E'.val.support)).card = 2 := by
    intro E' hE'
    have hsub : E.val.support ⊆ E'.val.support := subMatch_support_subset (Finset.mem_filter.mp hE').2.1
    have hfilt : C.filter (fun x => x ∈ E'.val.support) = E'.val.support \ E.val.support := by
      ext x; simp [C, Finset.mem_sdiff, and_comm]
    rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, E'.prop.2, E.prop.2]; omega
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, hC] at hfib; omega

/-- Common-edge vertex set of two partial matchings `E₁, E₂`. -/
def commonEdges {n k : ℕ} (E₁ E₂ : PartialMatch n k) : Finset (Fin (2 * n)) :=
  E₁.val.support.filter (fun x => E₂.val x = E₁.val x)

lemma commonEdges_card_even {n k : ℕ} (E₁ E₂ : PartialMatch n k) :
    Even (commonEdges E₁ E₂).card := by
  let S := commonEdges E₁ E₂
  change Even S.card
  have hinv : ∀ x ∈ S, E₁.val x ∈ S := fun x hx => by
    have hx' := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨E₁.apply_mem_support hx'.1, ?_⟩
    calc E₂.val (E₁.val x) = E₂.val (E₂.val x) := by rw [hx'.2]
      _ = x := E₂.apply_apply x
      _ = E₁.val (E₁.val x) := (E₁.apply_apply x).symm
  let Eset := S.image (fun x => ({x, E₁.val x} : Finset (Fin (2 * n))))
  have hfib : S.card = ∑ e ∈ Eset, (S.filter (fun x => ({x, E₁.val x} : Finset (Fin (2 * n))) = e)).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun x => ({x, E₁.val x} : Finset (Fin (2 * n))))
          (fun x hx => Finset.mem_image_of_mem _ hx)]
  have htwo : ∀ e ∈ Eset, (S.filter (fun x => ({x, E₁.val x} : Finset (Fin (2 * n))) = e)).card = 2 := by
    intro e he
    obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp he
    have hu1 : u ∈ E₁.val.support := (Finset.mem_filter.mp huS).1
    have hne : u ≠ E₁.val u := (Equiv.Perm.mem_support.mp hu1).symm
    have hfilt : S.filter (fun x => ({x, E₁.val x} : Finset (Fin (2 * n))) = {u, E₁.val u}) = {u, E₁.val u} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hpair⟩
        have : x ∈ ({u, E₁.val u} : Finset (Fin (2 * n))) := hpair ▸ by simp
        simpa using this
      · rintro (rfl | rfl)
        · exact ⟨huS, rfl⟩
        · exact ⟨hinv u huS, by rw [E₁.apply_apply, Finset.pair_comm]⟩
    rw [hfilt, Finset.card_pair hne]
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul] at hfib
  exact ⟨Eset.card, by rw [hfib]; ring⟩

/-- Exact entry-wise Garland commutator identity on `PartialMatch n k × PartialMatch n k` (`1 ≤ k ≤ n - 1`). -/
theorem garland_entry_identity {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    (E₁ E₂ : PartialMatch n k) :
    (Finset.univ.filter (fun E' : PartialMatch n (k + 1) =>
      subMatch E₁.val E'.val ∧ subMatch E₂.val E'.val)).card +
    (Finset.univ.filter (fun p : PartialMatch n (k - 1) × Fin (2 * n) =>
      p.2 ∉ p.1.val.support ∧ subMatch p.1.val E₁.val ∧ subMatch p.1.val E₂.val ∧
      p.2 ∈ E₁.val.support ∧ p.2 ∈ E₂.val.support)).card =
    (Finset.univ.filter (fun Em : PartialMatch n (k - 1) =>
      subMatch Em.val E₁.val ∧ subMatch Em.val E₂.val)).card +
    (if E₁ = E₂ then (n - k) * (2 * (n - k) - 1) + k else 0) := by
  let Up := Finset.univ.filter (fun E' : PartialMatch n (k + 1) =>
    subMatch E₁.val E'.val ∧ subMatch E₂.val E'.val)
  let Lk := Finset.univ.filter (fun p : PartialMatch n (k - 1) × Fin (2 * n) =>
    p.2 ∉ p.1.val.support ∧ subMatch p.1.val E₁.val ∧ subMatch p.1.val E₂.val ∧
    p.2 ∈ E₁.val.support ∧ p.2 ∈ E₂.val.support)
  let Dn := Finset.univ.filter (fun Em : PartialMatch n (k - 1) =>
    subMatch Em.val E₁.val ∧ subMatch Em.val E₂.val)
  change Up.card + Lk.card = Dn.card + (if E₁ = E₂ then (n - k) * (2 * (n - k) - 1) + k else 0)
  by_cases heq : E₁ = E₂
  · subst heq
    have hUp : Up.card = (n - k) * (2 * (n - k) - 1) := by
      have : Up = Finset.univ.filter (fun E' : PartialMatch n (k + 1) => subMatch E₁.val E'.val) := by
        ext E'; simp [Up]
      rw [this]; exact card_subMatch_up (by omega) E₁
    have hDn : Dn.card = k := by
      have : Dn = Finset.univ.filter (fun Em : PartialMatch n (k - 1) => subMatch Em.val E₁.val) := by
        ext Em; simp [Dn]
      rw [this]; exact card_subMatch_down hk1 E₁
    have hLk : Lk.card = 2 * k := by
      have hfib : Lk.card = ∑ Em ∈ Dn, (E₁.val.support \ Em.val.support).card := by
        have h1 : Lk.card = ∑ Em ∈ Dn, (Lk.filter (fun p => p.1 = Em)).card := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := Prod.fst)]
          intro p hp; have hp' := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2.1, hp'.2.2.1⟩
        rw [h1]; refine Finset.sum_congr rfl fun Em hEm => ?_
        have hEm_sub := (Finset.mem_filter.mp hEm).2
        refine Finset.card_bij (fun p _ => p.2)
          (fun p hp => by
            have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            rw [(Finset.mem_filter.mp hp).2] at hp1
            exact Finset.mem_sdiff.mpr ⟨hp1.2.2.2.1, hp1.1⟩)
          (fun a ha b hb h => Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h)
          (fun x hx => ⟨(Em, x), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2, hEm_sub.1, hEm_sub.2,
             (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).1⟩, rfl⟩, rfl⟩)
      have htwo : ∀ Em ∈ Dn, (E₁.val.support \ Em.val.support).card = 2 := fun Em hEm => by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subMatch_support_subset (Finset.mem_filter.mp hEm).2.1), E₁.prop.2, Em.prop.2]; omega
      rw [hfib, Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, hDn]; omega
    simp only [↓reduceIte, hUp, hDn, hLk]; omega
  · simp only [heq, ↓reduceIte, add_zero]
    have hCE_lt : (commonEdges E₁ E₂).card < 2 * k := by
      have hle : (commonEdges E₁ E₂).card ≤ 2 * k := by
        rw [← E₁.prop.2]; exact Finset.card_le_card (Finset.filter_subset _ _)
      by_contra hge
      have hce_eq : commonEdges E₁ E₂ = E₁.val.support :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [E₁.prop.2]; omega)
      apply heq; apply eq_of_subMatch_of_card_eq
      intro x hx; rw [← hce_eq] at hx; exact (Finset.mem_filter.mp hx).2
    obtain ⟨c, hc⟩ := commonEdges_card_even E₁ E₂
    by_cases hDn_ne : Dn.Nonempty
    · obtain ⟨E0, hE0⟩ := hDn_ne
      have hE0_sub := (Finset.mem_filter.mp hE0).2
      have hE0_ce : E0.val.support ⊆ commonEdges E₁ E₂ := fun x hx =>
        Finset.mem_filter.mpr ⟨subMatch_support_subset hE0_sub.1 hx,
          (hE0_sub.2 x hx).trans (hE0_sub.1 x hx).symm⟩
      have hce_ge : 2 * (k - 1) ≤ (commonEdges E₁ E₂).card := by
        rw [← E0.prop.2]; exact Finset.card_le_card hE0_ce
      have hce_eq : (commonEdges E₁ E₂).card = 2 * (k - 1) := by omega
      have hE0_supp : E0.val.support = commonEdges E₁ E₂ :=
        Finset.eq_of_subset_of_card_le hE0_ce (by rw [E0.prop.2, hce_eq])
      have hDn_sing : Dn = {E0} := by
        ext Em; simp only [Finset.mem_singleton]
        constructor
        · intro hEm
          have hEm_sub := (Finset.mem_filter.mp hEm).2
          have hsub_ce : Em.val.support ⊆ E0.val.support := by
            rw [hE0_supp]
            exact fun x hx => Finset.mem_filter.mpr ⟨subMatch_support_subset hEm_sub.1 hx,
              (hEm_sub.2 x hx).trans (hEm_sub.1 x hx).symm⟩
          exact eq_of_subMatch_of_card_eq (fun x hx => by rw [← hE0_sub.1 x (hsub_ce hx), hEm_sub.1 x hx])
        · rintro rfl; exact hE0
      have hDn_card : Dn.card = 1 := by rw [hDn_sing, Finset.card_singleton]
      let S₁ := E₁.val.support \ E0.val.support
      let S₂ := E₂.val.support \ E0.val.support
      have hS1_card : S₁.card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subMatch_support_subset hE0_sub.1), E₁.prop.2, E0.prop.2]; omega
      have hS2_card : S₂.card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subMatch_support_subset hE0_sub.2), E₂.prop.2, E0.prop.2]; omega
      obtain ⟨u₁, v₁, huv₁, hS1⟩ := Finset.card_eq_two.mp hS1_card
      obtain ⟨u₂, v₂, huv₂, hS2⟩ := Finset.card_eq_two.mp hS2_card
      have hu₁_S1 : u₁ ∈ S₁ := hS1 ▸ by simp
      have hv₁_S1 : v₁ ∈ S₁ := hS1 ▸ by simp
      have hu₂_S2 : u₂ ∈ S₂ := hS2 ▸ by simp
      have hv₂_S2 : v₂ ∈ S₂ := hS2 ▸ by simp
      have hE1_u1 : E₁.val u₁ = v₁ := by
        have hmem : E₁.val u₁ ∈ S₁ := Finset.mem_sdiff.mpr ⟨E₁.apply_mem_support (Finset.mem_sdiff.mp hu₁_S1).1,
          fun h => (Finset.mem_sdiff.mp hu₁_S1).2 (by
            have := hE0_sub.1 (E₁.val u₁) h; rw [E₁.apply_apply] at this; exact this ▸ E0.apply_mem_support h)⟩
        rw [hS1, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact absurd h (Equiv.Perm.mem_support.mp (Finset.mem_sdiff.mp hu₁_S1).1)
        · exact h
      have hE2_u2 : E₂.val u₂ = v₂ := by
        have hmem : E₂.val u₂ ∈ S₂ := Finset.mem_sdiff.mpr ⟨E₂.apply_mem_support (Finset.mem_sdiff.mp hu₂_S2).1,
          fun h => (Finset.mem_sdiff.mp hu₂_S2).2 (by
            have := hE0_sub.2 (E₂.val u₂) h; rw [E₂.apply_apply] at this; exact this ▸ E0.apply_mem_support h)⟩
        rw [hS2, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact absurd h (Equiv.Perm.mem_support.mp (Finset.mem_sdiff.mp hu₂_S2).1)
        · exact h
      have hLk_eq : Lk.card = (S₁ ∩ S₂).card := by
        refine Finset.card_bij (fun p _ => p.2)
          (fun p hp => by
            have hp' := (Finset.mem_filter.mp hp).2
            have hpE : p.1 = E0 := Finset.mem_singleton.mp (hDn_sing ▸ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hp'.2.1, hp'.2.2.1⟩)
            rw [hpE] at hp'
            exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hp'.2.2.2.1, hp'.1⟩,
              Finset.mem_sdiff.mpr ⟨hp'.2.2.2.2, hp'.1⟩⟩)
          (fun a ha b hb h => by
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
            have haE : a.1 = E0 := Finset.mem_singleton.mp (hDn_sing ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.2.1, ha'.2.2.1⟩)
            have hbE : b.1 = E0 := Finset.mem_singleton.mp (hDn_sing ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'.2.1, hb'.2.2.1⟩)
            exact Prod.ext (haE.trans hbE.symm) h)
          (fun x hx => ⟨(E0, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2, hE0_sub.1, hE0_sub.2,
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1,
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).1⟩, rfl⟩)
      have hS1_ne_S2 : S₁ ≠ S₂ := by
        intro hS
        have hu1_S2 : u₁ ∈ S₂ := hS ▸ hu₁_S1
        have hE2_u1 : E₂.val u₁ = v₁ := by
          have hmem : E₂.val u₁ ∈ S₂ := Finset.mem_sdiff.mpr ⟨E₂.apply_mem_support (Finset.mem_sdiff.mp hu1_S2).1,
            fun h => (Finset.mem_sdiff.mp hu1_S2).2 (by
              have := hE0_sub.2 (E₂.val u₁) h; rw [E₂.apply_apply] at this; exact this ▸ E0.apply_mem_support h)⟩
          rw [← hS, hS1, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact absurd h (Equiv.Perm.mem_support.mp (Finset.mem_sdiff.mp hu1_S2).1)
          · exact h
        have hu1_ce : u₁ ∈ commonEdges E₁ E₂ :=
          Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu₁_S1).1, hE2_u1.trans hE1_u1.symm⟩
        rw [← hE0_supp] at hu1_ce; exact (Finset.mem_sdiff.mp hu₁_S1).2 hu1_ce
      by_cases hdisj : Disjoint S₁ S₂
      · have hinter : (S₁ ∩ S₂).card = 0 := by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]; simp
        have hu2_not1 : u₂ ∉ E₁.val.support := fun h =>
          Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_sdiff.mp hu₂_S2).2⟩) hu₂_S2
        have hv2_not1 : v₂ ∉ E₁.val.support := fun h =>
          Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_sdiff.mp hv₂_S2).2⟩) hv₂_S2
        let E'0 := extendMatch E₁ hu2_not1 hv2_not1 huv₂
        have hE'0_sub1 : subMatch E₁.val E'0.val :=
          ((subMatch_extendMatch_partial_iff E₁ hu2_not1 hv2_not1 huv₂ E'0).mp (subMatch_refl E'0.val)).1
        have hE'0_u2 : E'0.val u₂ = v₂ :=
          ((subMatch_extendMatch_partial_iff E₁ hu2_not1 hv2_not1 huv₂ E'0).mp (subMatch_refl E'0.val)).2
        have hE'0_sub2 : subMatch E₂.val E'0.val := by
          intro x hx
          by_cases hx0 : x ∈ E0.val.support
          · rw [hE'0_sub1 x (subMatch_support_subset hE0_sub.1 hx0), hE0_sub.1 x hx0, hE0_sub.2 x hx0]
          · have hxS2 : x ∈ ({u₂, v₂} : Finset (Fin (2 * n))) := hS2 ▸ Finset.mem_sdiff.mpr ⟨hx, hx0⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxS2
            rcases hxS2 with hx1 | hx2
            · subst x; rw [hE'0_u2, hE2_u2]
            · subst x
              have hE'0_v2 : E'0.val v₂ = u₂ := by rw [← hE'0_u2, E'0.apply_apply]
              have hE2_v2 : E₂.val v₂ = u₂ := by rw [← hE2_u2, E₂.apply_apply]
              rw [hE'0_v2, hE2_v2]
        have hUp_sing : Up = {E'0} := by
          ext E'; simp only [Finset.mem_filter, Up, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩
            have hE'u2 : E'.val u₂ = v₂ := by rw [h2 u₂ (Finset.mem_sdiff.mp hu₂_S2).1, hE2_u2]
            exact (eq_of_subMatch_of_card_eq
              ((subMatch_extendMatch_partial_iff E₁ hu2_not1 hv2_not1 huv₂ E').mpr ⟨h1, hE'u2⟩)).symm
          · rintro rfl; exact ⟨hE'0_sub1, hE'0_sub2⟩
        rw [hUp_sing, Finset.card_singleton, hLk_eq, hinter, hDn_card]
      · rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨w, hw1, hw2⟩ := hdisj
        have hinter_pos : 1 ≤ (S₁ ∩ S₂).card := Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw1, hw2⟩⟩
        have hinter_lt : (S₁ ∩ S₂).card < 2 := by
          have hle : (S₁ ∩ S₂).card ≤ S₁.card := Finset.card_le_card Finset.inter_subset_left
          by_contra hge
          have heq1 : S₁ ∩ S₂ = S₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have heq2 : S₁ ∩ S₂ = S₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact hS1_ne_S2 (heq1.symm.trans heq2)
        have hinter_one : (S₁ ∩ S₂).card = 1 := by omega
        have hUp_empty : Up = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro E' hE'
          have h1 := (Finset.mem_filter.mp hE').2.1; have h2 := (Finset.mem_filter.mp hE').2.2
          have hw_ce : w ∈ commonEdges E₁ E₂ := Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp hw1).1, (h2 w (Finset.mem_sdiff.mp hw2).1).symm.trans (h1 w (Finset.mem_sdiff.mp hw1).1)⟩
          rw [← hE0_supp] at hw_ce; exact (Finset.mem_sdiff.mp hw1).2 hw_ce
        rw [hUp_empty, Finset.card_empty, hLk_eq, hinter_one, hDn_card]
    · rw [Finset.not_nonempty_iff_eq_empty] at hDn_ne
      have hDn_card : Dn.card = 0 := by rw [hDn_ne, Finset.card_empty]
      have hLk_empty : Lk = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        have hpDn : p.1 ∈ Dn := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2.1, hp'.2.2.1⟩
        rw [hDn_ne] at hpDn; exact Finset.notMem_empty _ hpDn
      have hUp_empty : Up = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro E' hE'
        have h1 := (Finset.mem_filter.mp hE').2.1; have h2 := (Finset.mem_filter.mp hE').2.2
        have hinter_ce : E₁.val.support ∩ E₂.val.support ⊆ commonEdges E₁ E₂ := fun x hx => by
          rw [Finset.mem_inter] at hx
          exact Finset.mem_filter.mpr ⟨hx.1, (h2 x hx.2).symm.trans (h1 x hx.1)⟩
        have hcard_u : (E₁.val.support ∪ E₂.val.support).card ≤ 2 * (k + 1) := by
          rw [← E'.prop.2]
          exact Finset.card_le_card (Finset.union_subset (subMatch_support_subset h1) (subMatch_support_subset h2))
        have hinc := Finset.card_union_add_card_inter E₁.val.support E₂.val.support
        rw [E₁.prop.2, E₂.prop.2] at hinc
        have hce_ge : 2 * (k - 1) ≤ (commonEdges E₁ E₂).card := by
          have := Finset.card_le_card hinter_ce; omega
        have hce_eq : (commonEdges E₁ E₂).card = 2 * (k - 1) := by omega
        have hdiff_ne : (E₁.val.support \ commonEdges E₁ E₂).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hem
          have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem)
          rw [E₁.prop.2, hce_eq] at this; omega
        obtain ⟨x, hx⟩ := hdiff_ne
        have hx1 : x ∈ E₁.val.support := (Finset.mem_sdiff.mp hx).1
        have hx_not_ce : x ∉ commonEdges E₁ E₂ := (Finset.mem_sdiff.mp hx).2
        let E0 := dropEdge E₁ hx1
        have hE0_sub1 : subMatch E0.val E₁.val := dropEdge_subMatch E₁ hx1
        have hE0_sub_ce : E0.val.support ⊆ commonEdges E₁ E₂ := by
          have hsub_sdiff : commonEdges E₁ E₂ ⊆ E0.val.support := by
            intro y hy
            rw [dropEdge_support, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨(Finset.mem_filter.mp hy).1, fun h => hx_not_ce (h ▸ hy), fun h => ?_⟩
            have hE1x_eq := (Finset.mem_filter.mp (h ▸ hy : E₁.val x ∈ commonEdges E₁ E₂)).2
            have hx_eq : E₂.val x = E₁.val x := by
              have := congrArg E₂.val hE1x_eq; rw [E₂.apply_apply, E₁.apply_apply] at this; exact this.symm
            exact hx_not_ce (Finset.mem_filter.mpr ⟨hx1, hx_eq⟩)
          rw [Finset.eq_of_subset_of_card_le hsub_sdiff (by rw [E0.prop.2, hce_eq])]
        have hE0_sub2 : subMatch E0.val E₂.val := fun y hy => by
          rw [(Finset.mem_filter.mp (hE0_sub_ce hy)).2, hE0_sub1 y hy]
        have hE0_Dn : E0 ∈ Dn := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE0_sub1, hE0_sub2⟩
        rw [hDn_ne] at hE0_Dn; exact Finset.notMem_empty _ hE0_Dn
      rw [hUp_empty, hLk_empty, Finset.card_empty, Finset.card_empty, hDn_card]

/-! ### 2. `Lemma L9`: Division-Free Garland Induction & Cubic Decay -/

/-- `y_k(f) := ‖N_k f‖² = ∑_{E ∈ M_k} ((N_k f)(E))²`. -/
def yEnergy (n k : ℕ) (f : PMVec n) : ℝ :=
  ∑ E : PartialMatch n k, (N_op n k f E) ^ 2

lemma yEnergy_nonneg (n k : ℕ) (f : PMVec n) : 0 ≤ yEnergy n k f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Unnormalized constant-slice energy `P_0^{(m)}(f) := y_{n-m}(f) / (C(n, m) * (2m-1)!!)`.
    Satisfies `P_0^{(1)}(f) = ‖f‖²` and `P_0^{(m)}(f) / ‖f‖² = p_0^{(m)}(f)` without division by `‖f‖²`. -/
def P0Energy (n m : ℕ) (f : PMVec n) : ℝ :=
  yEnergy n (n - m) f / ((Nat.choose n m : ℝ) * (oddDoubleFact m : ℝ))

lemma P0Energy_nonneg (n m : ℕ) (f : PMVec n) : 0 ≤ P0Energy n m f :=
  div_nonneg (yEnergy_nonneg n (n - m) f) (by positivity)

/-- Down-operator `D_{k+1} : (M_{k+1} → ℝ) → (M_k → ℝ)` summing over extensions `E ⊂ E'`. -/
def D_down (n k : ℕ) (g : PartialMatch n (k + 1) → ℝ) (E : PartialMatch n k) : ℝ :=
  ∑ E' : PartialMatch n (k + 1), if subMatch E.val E'.val then g E' else 0

/-- Up-operator `D_{k+1}^T : (M_k → ℝ) → (M_{k+1} → ℝ)` summing over submatchings `E ⊂ E'`. -/
def D_up (n k : ℕ) (u : PartialMatch n k → ℝ) (E' : PartialMatch n (k + 1)) : ℝ :=
  ∑ E : PartialMatch n k, if subMatch E.val E'.val then u E else 0

/-- Link operator `L_k` indexed by `(Em, v)` with `v ∉ Em.support`, summing `u E` over `E ⊃ Em, v ∈ E.support`. -/
def L_link (n k : ℕ) (u : PartialMatch n k → ℝ) (p : PartialMatch n (k - 1) × Fin (2 * n)) : ℝ :=
  if p.2 ∉ p.1.val.support then
    ∑ E : PartialMatch n k, if subMatch p.1.val E.val ∧ p.2 ∈ E.val.support then u E else 0
  else 0

lemma D_down_N_op {n k : ℕ} (hk : k ≤ n) (f : PMVec n) (E : PartialMatch n k) :
    D_down n k (N_op n (k + 1) f) E = ((n - k : ℕ) : ℝ) * N_op n k f E := by
  unfold D_down
  simp_rw [N_op_apply, starPM, Finset.sum_filter]
  have h1 : ∀ E' : PartialMatch n (k + 1),
      (if subMatch E.val E'.val then ∑ σ : PM n, if subMatch E'.val σ.val then f σ else 0 else 0) =
      ∑ σ : PM n, if subMatch E.val E'.val ∧ subMatch E'.val σ.val then f σ else 0 := fun E' => by
    by_cases h : subMatch E.val E'.val <;> simp [h]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hEσ : subMatch E.val σ.val
  · simp only [hEσ, ↓reduceIte]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_subMatch_ext_in_PM hk E σ hEσ]
  · simp only [hEσ, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun E' _ => ?_
    have hnot : ¬ (subMatch E.val E'.val ∧ subMatch E'.val σ.val) := fun h => hEσ (subMatch_trans h.1 h.2)
    simp only [hnot, ↓reduceIte]

lemma L_link_N_op_sq_sum {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (f : PMVec n) :
    ∑ p : PartialMatch n (k - 1) × Fin (2 * n), (L_link n k (N_op n k f) p) ^ 2 =
      2 * ((n - k + 1 : ℕ) : ℝ) * yEnergy n (k - 1) f := by
  have hval : ∀ (Em : PartialMatch n (k - 1)) (v : Fin (2 * n)),
      v ∉ Em.val.support →
      L_link n k (N_op n k f) (Em, v) = N_op n (k - 1) f Em := by
    intro Em v hv
    simp only [L_link, hv, not_false_eq_true, ↓reduceIte, N_op_apply, starPM, Finset.sum_filter]
    have h1 : ∀ E : PartialMatch n k,
        (if subMatch Em.val E.val ∧ v ∈ E.val.support then ∑ σ : PM n, if subMatch E.val σ.val then f σ else 0 else 0) =
        ∑ σ : PM n, if subMatch Em.val E.val ∧ v ∈ E.val.support ∧ subMatch E.val σ.val then f σ else 0 := fun E => by
      by_cases h : subMatch Em.val E.val ∧ v ∈ E.val.support
      · simp only [h, true_and, ↓reduceIte]
      · simp only [h, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun σ _ => ?_
        have hnot : ¬ (subMatch Em.val E.val ∧ v ∈ E.val.support ∧ subMatch E.val σ.val) := fun hc => h ⟨hc.1, hc.2.1⟩
        simp only [hnot, ↓reduceIte]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hEσ : subMatch Em.val σ.val
    · simp only [hEσ, ↓reduceIte]
      have hσv_not : σ.val v ∉ Em.val.support := by
        intro hmem; have h2 := hEσ (σ.val v) hmem; rw [σ.apply_apply] at h2
        exact hv (h2 ▸ Em.apply_mem_support hmem)
      let E0_raw := extendMatch Em hv hσv_not (σ.ne_self v).symm
      let E0 : PartialMatch n k := ⟨E0_raw.val, E0_raw.prop.1, by rw [E0_raw.prop.2]; omega⟩
      have hE0_sub1 : subMatch Em.val E0.val :=
        ((subMatch_extendMatch_partial_iff Em hv hσv_not (σ.ne_self v).symm E0_raw).mp (subMatch_refl E0_raw.val)).1
      have hE0_v : v ∈ E0.val.support := by
        change v ∈ E0_raw.val.support; dsimp only [E0_raw]; rw [extendMatch_support]; simp
      have hE0_subσ : subMatch E0.val σ.val :=
        (subMatch_extendMatch_iff Em hv hσv_not (σ.ne_self v).symm σ).mpr ⟨hEσ, rfl⟩
      rw [Finset.sum_eq_single E0]
      · simp only [hE0_sub1, hE0_v, hE0_subσ, and_self, ↓reduceIte]
      · intro E _ hEne
        have hnot : ¬ (subMatch Em.val E.val ∧ v ∈ E.val.support ∧ subMatch E.val σ.val) := by
          rintro ⟨h1, hvE, h2⟩
          apply hEne
          have hEv : E.val v = σ.val v := (h2 v hvE).symm
          have hsub0 : subMatch E0.val E.val :=
            (subMatch_extendMatch_partial_iff Em hv hσv_not (σ.ne_self v).symm E).mpr ⟨h1, hEv⟩
          exact (eq_of_subMatch_of_card_eq hsub0).symm
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hEσ, ↓reduceIte]
      refine Finset.sum_eq_zero fun E _ => ?_
      have hnot : ¬ (subMatch Em.val E.val ∧ v ∈ E.val.support ∧ subMatch E.val σ.val) := fun h =>
        hEσ (subMatch_trans h.1 h.2.2)
      simp only [hnot, ↓reduceIte]
  rw [Fintype.sum_prod_type]
  unfold yEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Em _ => ?_
  have hstep : ∀ v : Fin (2 * n), (L_link n k (N_op n k f) (Em, v)) ^ 2 =
      if v ∉ Em.val.support then (N_op n (k - 1) f Em) ^ 2 else 0 := fun v => by
    by_cases hv : v ∉ Em.val.support
    · rw [ite_eq_left_iff.mpr (fun h => absurd hv h), hval Em v hv]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
      unfold L_link; dsimp only; rw [ite_eq_right_iff.mpr (fun h => absurd h hv), zero_pow (by norm_num)]
  simp_rw [hstep, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun v : Fin (2 * n) => v ∉ Em.val.support)).card = 2 * (n - k + 1) := by
    have : Finset.univ.filter (fun v : Fin (2 * n) => v ∉ Em.val.support) = Em.val.supportᶜ := by ext v; simp
    rw [this, Finset.card_compl, Fintype.card_fin, Em.prop.2]; omega
  rw [hcard]; push_cast; ring

/-- Quadratic-form Garland commutator identity. -/
theorem garland_commutator_quad {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    (u : PartialMatch n k → ℝ) :
    (∑ E' : PartialMatch n (k + 1), (D_up n k u E') ^ 2) +
    (∑ p : PartialMatch n (k - 1) × Fin (2 * n), (L_link n k u p) ^ 2) =
    (∑ Em : PartialMatch n (k - 1), (∑ E : PartialMatch n k, if subMatch Em.val E.val then u E else 0) ^ 2) +
    ((((n - k) * (2 * (n - k) - 1) + k : ℕ) : ℝ)) * (∑ E : PartialMatch n k, (u E) ^ 2) := by
  have expand_up : ∑ E' : PartialMatch n (k + 1), (D_up n k u E') ^ 2 =
      ∑ E₁ : PartialMatch n k, ∑ E₂ : PartialMatch n k, u E₁ * u E₂ *
        ((Finset.univ.filter (fun E' : PartialMatch n (k + 1) =>
          subMatch E₁.val E'.val ∧ subMatch E₂.val E'.val)).card : ℝ) := by
    have h1 : ∀ E' : PartialMatch n (k + 1), (D_up n k u E') ^ 2 =
        ∑ E₁ : PartialMatch n k, ∑ E₂ : PartialMatch n k,
          if subMatch E₁.val E'.val ∧ subMatch E₂.val E'.val then u E₁ * u E₂ else 0 := fun E' => by
      rw [sq, D_up, Finset.sum_mul]
      refine Finset.sum_congr rfl fun E₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun E₂ _ => by
        by_cases h1 : subMatch E₁.val E'.val <;> by_cases h2 : subMatch E₂.val E'.val <;> simp [h1, h2]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have expand_lk : ∑ p : PartialMatch n (k - 1) × Fin (2 * n), (L_link n k u p) ^ 2 =
      ∑ E₁ : PartialMatch n k, ∑ E₂ : PartialMatch n k, u E₁ * u E₂ *
        ((Finset.univ.filter (fun p : PartialMatch n (k - 1) × Fin (2 * n) =>
          p.2 ∉ p.1.val.support ∧ subMatch p.1.val E₁.val ∧ subMatch p.1.val E₂.val ∧
          p.2 ∈ E₁.val.support ∧ p.2 ∈ E₂.val.support)).card : ℝ) := by
    have h1 : ∀ p : PartialMatch n (k - 1) × Fin (2 * n), (L_link n k u p) ^ 2 =
        ∑ E₁ : PartialMatch n k, ∑ E₂ : PartialMatch n k,
          if p.2 ∉ p.1.val.support ∧ subMatch p.1.val E₁.val ∧ subMatch p.1.val E₂.val ∧
             p.2 ∈ E₁.val.support ∧ p.2 ∈ E₂.val.support then u E₁ * u E₂ else 0 := fun p => by
      by_cases hp : p.2 ∉ p.1.val.support
      · unfold L_link
        rw [ite_eq_left_iff.mpr (fun h => absurd hp h), sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun E₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun E₂ _ => ?_
        by_cases h1 : subMatch p.1.val E₁.val ∧ p.2 ∈ E₁.val.support
        · by_cases h2 : subMatch p.1.val E₂.val ∧ p.2 ∈ E₂.val.support
          · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
                ite_eq_left_iff.mpr (fun h => absurd h2 h),
                ite_eq_left_iff.mpr (fun h => absurd ⟨hp, h1.1, h2.1, h1.2, h2.2⟩ h)]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero,
                ite_eq_right_iff.mpr (fun h => absurd ⟨h.2.2.1, h.2.2.2.2⟩ h2)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul,
              ite_eq_right_iff.mpr (fun h => absurd ⟨h.2.1, h.2.2.2.1⟩ h1)]
      · unfold L_link
        rw [ite_eq_right_iff.mpr (fun h => absurd h hp), zero_pow (by norm_num)]
        symm
        refine Finset.sum_eq_zero fun E₁ _ => Finset.sum_eq_zero fun E₂ _ => ?_
        split_ifs with hc
        · exact absurd hc.1 hp
        · rfl
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have expand_dn : ∑ Em : PartialMatch n (k - 1),
      (∑ E : PartialMatch n k, if subMatch Em.val E.val then u E else 0) ^ 2 =
      ∑ E₁ : PartialMatch n k, ∑ E₂ : PartialMatch n k, u E₁ * u E₂ *
        ((Finset.univ.filter (fun Em : PartialMatch n (k - 1) =>
          subMatch Em.val E₁.val ∧ subMatch Em.val E₂.val)).card : ℝ) := by
    have h1 : ∀ Em : PartialMatch n (k - 1),
        (∑ E : PartialMatch n k, if subMatch Em.val E.val then u E else 0) ^ 2 =
        ∑ E₁ : PartialMatch n k, ∑ E₂ : PartialMatch n k,
          if subMatch Em.val E₁.val ∧ subMatch Em.val E₂.val then u E₁ * u E₂ else 0 := fun Em => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun E₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun E₂ _ => by
        by_cases h1 : subMatch Em.val E₁.val <;> by_cases h2 : subMatch Em.val E₂.val <;> simp [h1, h2]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have expand_diag : ((((n - k) * (2 * (n - k) - 1) + k : ℕ) : ℝ)) * (∑ E : PartialMatch n k, (u E) ^ 2) =
      ∑ E₁ : PartialMatch n k, ∑ E₂ : PartialMatch n k, u E₁ * u E₂ *
        ((if E₁ = E₂ then (n - k) * (2 * (n - k) - 1) + k else 0 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E₁ _ => ?_
    rw [Finset.sum_eq_single E₁]
    · simp [sq]; ring
    · intro E₂ _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [expand_up, expand_lk, expand_dn, expand_diag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E₁ _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E₂ _ => ?_
  rw [← mul_add, ← mul_add]; congr 1
  exact_mod_cast garland_entry_identity hk1 hkn E₁ E₂

/-- Closed-form Garland recurrence constant `R_{n, r}(k) = (n - k) * (k - (r - 1)) * (2*(n - k) - 1 + r/(n - r))`. -/
def R_garland (n r k : ℕ) : ℝ :=
  ((n - k : ℕ) : ℝ) * (((k : ℝ) - ((r : ℝ) - 1))) *
    (2 * ((n - k : ℕ) : ℝ) - 1 + (r : ℝ) / ((n : ℝ) - (r : ℝ)))

lemma R_garland_nonneg {n r k : ℕ} (hr1 : 1 ≤ r) (hrn : r + 1 ≤ n) (hkr : r - 1 ≤ k) (hkn : k + 1 ≤ n) :
    0 ≤ R_garland n r k := by
  unfold R_garland
  have h1 : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (k : ℝ) - ((r : ℝ) - 1) := by
    have hrR : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    have hle : ((r - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkr
    linarith
  have h3 : (0 : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) - 1 + (r : ℝ) / ((n : ℝ) - (r : ℝ)) := by
    have hnk : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - k by omega)
    have hnr : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by
      have : (r : ℝ) < (n : ℝ) := by exact_mod_cast (show r < n by omega)
      linarith
    have hdiv : (0 : ℝ) ≤ (r : ℝ) / ((n : ℝ) - (r : ℝ)) := div_nonneg (Nat.cast_nonneg _) hnr.le
    linarith
  exact mul_nonneg (mul_nonneg h1 h2) h3

lemma R_garland_rec {n r k : ℕ} (hr1 : 1 ≤ r) (hrn : r + 1 ≤ n) (hkr : r ≤ k) (hkn : k + 1 ≤ n) :
    (((n - k : ℕ) : ℝ) - 1) / (((n - k : ℕ) : ℝ) + 1) * R_garland n r (k - 1) +
      ((n - k : ℕ) : ℝ) * (2 * ((n - k : ℕ) : ℝ) - 1) + (k : ℝ) = R_garland n r k := by
  unfold R_garland
  have hnk_sub : ((n - (k - 1) : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by
    have : n - (k - 1) = n - k + 1 := by omega
    rw [this]; push_cast; ring
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by rw [Nat.cast_sub (by omega : k ≤ n)]
  rw [hnk_sub, hk_sub, hnk_cast]
  have hnr : (n : ℝ) - (r : ℝ) ≠ 0 := by
    have : (r : ℝ) < (n : ℝ) := by exact_mod_cast (show r < n by omega)
    linarith
  have hm1 : (n : ℝ) - (k : ℝ) + 1 ≠ 0 := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast (show k < n by omega)
    linarith
  field_simp; ring

/-- **`Lemma L9` (Division-Free Garland Induction):**
    For `1 ≤ r`, `r + 1 ≤ n`, `f ∈ W_ge n r`, and `r - 1 ≤ k ≤ n - 1`:
    `(n - k)² * y_k(f) ≤ R_{n, r}(k) * y_{k + 1}(f)`. -/
theorem L9_garland_step {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r + 1 ≤ n)
    {f : PMVec n} (hf : f ∈ W_ge n r) :
    ∀ k : ℕ, r - 1 ≤ k → k + 1 ≤ n →
      (((n - k : ℕ) : ℝ) ^ 2) * yEnergy n k f ≤ R_garland n r k * yEnergy n (k + 1) f := by
  intro k hkr hkn
  obtain ⟨d, rfl⟩ : ∃ d, k = r - 1 + d := ⟨k - (r - 1), by omega⟩
  induction d with
  | zero =>
    simp only [add_zero]
    have hN0 : N_op n (r - 1) f = 0 := by
      have hf' : f ∈ W_ge n ((r - 1) + 1) := by rwa [Nat.sub_add_cancel hr1]
      exact mem_W_ge_succ_iff.mp hf'
    have hy0 : yEnergy n (r - 1) f = 0 := by
      unfold yEnergy
      exact Finset.sum_eq_zero fun E _ => by rw [hN0]; simp
    rw [hy0, mul_zero]
    exact mul_nonneg (R_garland_nonneg hr1 hrn (le_refl _) hkn) (yEnergy_nonneg n _ f)
  | succ d ih =>
    set j := r - 1 + (d + 1) with hj_def
    have hj_eq : j - 1 = r - 1 + d := by omega
    have hj1 : 1 ≤ j := by omega
    have hjr : r ≤ j := by omega
    have hih : (((n - (j - 1) : ℕ) : ℝ) ^ 2) * yEnergy n (j - 1) f ≤
        R_garland n r (j - 1) * yEnergy n j f := by
      have h := ih (by omega) (by omega)
      rwa [← hj_eq, show j - 1 + 1 = j by omega] at h
    have hcs_inner : ((n - j : ℕ) : ℝ) * yEnergy n j f =
        ∑ E' : PartialMatch n (j + 1), D_up n j (N_op n j f) E' * N_op n (j + 1) f E' := by
      unfold yEnergy; rw [Finset.mul_sum]
      have h1 : ∀ E : PartialMatch n j, ((n - j : ℕ) : ℝ) * (N_op n j f E) ^ 2 =
          N_op n j f E * D_down n j (N_op n (j + 1) f) E := fun E => by
        rw [D_down_N_op (by omega) f E]; ring
      simp_rw [h1, D_down, Finset.mul_sum]
      have h2 : ∀ E : PartialMatch n j,
          (∑ E' : PartialMatch n (j + 1), N_op n j f E * if subMatch E.val E'.val then N_op n (j + 1) f E' else 0) =
          ∑ E' : PartialMatch n (j + 1), (if subMatch E.val E'.val then N_op n j f E else 0) * N_op n (j + 1) f E' := fun E =>
        Finset.sum_congr rfl fun E' _ => by split_ifs <;> ring
      simp_rw [h2]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun E' _ => by rw [D_up, Finset.sum_mul]
    have hcs : (((n - j : ℕ) : ℝ) * yEnergy n j f) ^ 2 ≤
        (∑ E' : PartialMatch n (j + 1), (D_up n j (N_op n j f) E') ^ 2) * yEnergy n (j + 1) f := by
      rw [hcs_inner]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (D_up n j (N_op n j f)) (N_op n (j + 1) f)
    have hcomm := garland_commutator_quad hj1 hkn (N_op n j f)
    have hLnorm := L_link_N_op_sq_sum hj1 (by omega) f
    have hDnorm : ∑ Em : PartialMatch n (j - 1),
        (∑ E : PartialMatch n j, if subMatch Em.val E.val then N_op n j f E else 0) ^ 2 =
        (((n - (j - 1) : ℕ) : ℝ) ^ 2) * yEnergy n (j - 1) f := by
      have harg : ∀ Em : PartialMatch n (j - 1),
          (∑ E : PartialMatch n j, if subMatch Em.val E.val then N_op n j f E else 0) =
          ((n - (j - 1) : ℕ) : ℝ) * N_op n (j - 1) f Em := fun Em => by
        have hstep := D_down_N_op (n := n) (k := j - 1) (by omega) f Em
        rw [← hstep]; unfold D_down
        refine Finset.sum_bij (fun E _ => ⟨E.val, E.prop.1, by rw [E.prop.2]; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Subtype.ext (congrArg Subtype.val h))
          (fun E _ => ⟨⟨E.val, E.prop.1, by rw [E.prop.2]; omega⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun E _ => by
            split_ifs with hs
            · simp only [N_op_apply]; congr 1
            · rfl)
      simp_rw [harg, mul_pow, ← Finset.mul_sum]; rfl
    have hUp_eq : ∑ E' : PartialMatch n (j + 1), (D_up n j (N_op n j f) E') ^ 2 =
        ((((n - j : ℕ) : ℝ) - 1) / (((n - j : ℕ) : ℝ) + 1)) * ((((n - (j - 1) : ℕ) : ℝ) ^ 2) * yEnergy n (j - 1) f) +
        (((n - j : ℕ) : ℝ) * (2 * ((n - j : ℕ) : ℝ) - 1) + (j : ℝ)) * yEnergy n j f := by
      have hm_sub : ((n - (j - 1) : ℕ) : ℝ) = ((n - j : ℕ) : ℝ) + 1 := by
        have : n - (j - 1) = n - j + 1 := by omega
        rw [this]; push_cast; ring
      have hm_pos : ((n - j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have hcast_coeff : ((((n - j) * (2 * (n - j) - 1) + j : ℕ) : ℝ)) =
          ((n - j : ℕ) : ℝ) * (2 * ((n - j : ℕ) : ℝ) - 1) + (j : ℝ) := by
        have h1 : 1 ≤ 2 * (n - j) := by omega
        push_cast [Nat.cast_sub h1]; ring
      have h2m : ((n - j + 1 : ℕ) : ℝ) = ((n - j : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hDnorm, hLnorm, hcast_coeff, h2m] at hcomm
      have hgoal : ∑ E' : PartialMatch n (j + 1), (D_up n j (N_op n j f) E') ^ 2 =
          (((n - (j - 1) : ℕ) : ℝ) ^ 2 - 2 * (((n - j : ℕ) : ℝ) + 1)) * yEnergy n (j - 1) f +
          (((n - j : ℕ) : ℝ) * (2 * ((n - j : ℕ) : ℝ) - 1) + (j : ℝ)) * yEnergy n j f := by
        unfold yEnergy at hcomm ⊢; linarith
      rw [hgoal, hm_sub]; field_simp; ring
    have hUp_le : ∑ E' : PartialMatch n (j + 1), (D_up n j (N_op n j f) E') ^ 2 ≤
        R_garland n r j * yEnergy n j f := by
      rw [hUp_eq]
      have hfrac_nn : (0 : ℝ) ≤ (((n - j : ℕ) : ℝ) - 1) / (((n - j : ℕ) : ℝ) + 1) := by
        apply div_nonneg
        · have : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - j by omega)
          linarith
        · positivity
      have hstep1 := mul_le_mul_of_nonneg_left hih hfrac_nn
      have hrec := R_garland_rec hr1 hrn hjr hkn
      have hmul_rec : R_garland n r j * yEnergy n j f =
          ((((n - j : ℕ) : ℝ) - 1) / (((n - j : ℕ) : ℝ) + 1) * R_garland n r (j - 1)) * yEnergy n j f +
          (((n - j : ℕ) : ℝ) * (2 * ((n - j : ℕ) : ℝ) - 1) + (j : ℝ)) * yEnergy n j f := by
        rw [← hrec]; ring
      linarith
    by_cases hy0 : yEnergy n j f = 0
    · rw [hy0, mul_zero]
      exact mul_nonneg (R_garland_nonneg hr1 hrn (by omega) hkn) (yEnergy_nonneg n _ f)
    · have hy_pos : 0 < yEnergy n j f := lt_of_le_of_ne (yEnergy_nonneg n j f) (Ne.symm hy0)
      have hchain : (((n - j : ℕ) : ℝ) ^ 2 * yEnergy n j f) * yEnergy n j f ≤
          (R_garland n r j * yEnergy n (j + 1) f) * yEnergy n j f := by
        calc (((n - j : ℕ) : ℝ) ^ 2 * yEnergy n j f) * yEnergy n j f
            = (((n - j : ℕ) : ℝ) * yEnergy n j f) ^ 2 := by ring
          _ ≤ (∑ E' : PartialMatch n (j + 1), (D_up n j (N_op n j f) E') ^ 2) * yEnergy n (j + 1) f := hcs
          _ ≤ (R_garland n r j * yEnergy n j f) * yEnergy n (j + 1) f :=
              mul_le_mul_of_nonneg_right hUp_le (yEnergy_nonneg n _ f)
          _ = (R_garland n r j * yEnergy n (j + 1) f) * yEnergy n j f := by ring
      exact le_of_mul_le_mul_right hchain hy_pos

lemma yEnergy_n_sub_one {n : ℕ} (hn : 1 ≤ n) (f : PMVec n) :
    yEnergy n (n - 1) f = (n : ℝ) * ‖f‖ ^ 2 := by
  unfold yEnergy
  have hterm : ∀ E : PartialMatch n (n - 1), (N_op n (n - 1) f E) ^ 2 = ∑ σ ∈ starPM E, (f σ) ^ 2 := by
    intro E
    have hcard : (starPM E).card = 1 := by
      rw [card_starPM E (by omega), show n - (n - 1) = 1 by omega]; rfl
    obtain ⟨σ, hsing⟩ := Finset.card_eq_one.mp hcard
    rw [N_op_apply, hsing, Finset.sum_singleton, Finset.sum_singleton]
  simp_rw [hterm, starPM, Finset.sum_filter]
  rw [Finset.sum_comm, norm_sq_PMVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  let σP : PartialMatch n n := ⟨σ.val, σ.prop.1, by rw [σ.support_eq_univ, Finset.card_univ, Fintype.card_fin]⟩
  exact_mod_cast card_subMatch_down hn σP

lemma P0Energy_one {n : ℕ} (hn : 1 ≤ n) (f : PMVec n) :
    P0Energy n 1 f = ‖f‖ ^ 2 := by
  unfold P0Energy
  rw [yEnergy_n_sub_one hn f, Nat.choose_one_right]
  have h1 : oddDoubleFact 1 = 1 := rfl
  rw [h1]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast; field_simp

/-- Single-step normalized Garland decay on `P0Energy`. -/
theorem L9_P0_step {n r m : ℕ} (hr1 : 1 ≤ r) (hm2 : 2 ≤ m) (hmr : m ≤ n - r)
    {f : PMVec n} (hf : f ∈ W_ge n r) :
    P0Energy n m f ≤
      (((n : ℝ) - (r : ℝ) + 1 - (m : ℝ)) / ((n : ℝ) - (m : ℝ) + 1)) *
        (1 + (r : ℝ) / (((n : ℝ) - (r : ℝ)) * (2 * (m : ℝ) - 1))) *
        P0Energy n (m - 1) f := by
  have hrn : r + 1 ≤ n := by omega
  have hstep := L9_garland_step hr1 hrn hf (n - m) (by omega) (by omega)
  have hnm : n - (n - m) = m := by omega
  have hnm1 : n - m + 1 = n - (m - 1) := by omega
  rw [hnm, hnm1] at hstep
  have hch : Nat.choose n m * m = Nat.choose n (m - 1) * (n - (m - 1)) := by
    have := Nat.choose_succ_right_eq n (m - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at this
  have hchR : (Nat.choose n m : ℝ) * (m : ℝ) = (Nat.choose n (m - 1) : ℝ) * ((n : ℝ) - (m : ℝ) + 1) := by
    have hsub : ((n - (m - 1) : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : m - 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
    have hch' : (Nat.choose n m : ℝ) * (m : ℝ) = (Nat.choose n (m - 1) : ℝ) * ((n - (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast hch
    rwa [hsub] at hch'
  have hodf : oddDoubleFact m = (2 * m - 1) * oddDoubleFact (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), oddDoubleFact]
    have : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
    rw [this]
  have hodfR : (oddDoubleFact m : ℝ) = (2 * (m : ℝ) - 1) * (oddDoubleFact (m - 1) : ℝ) := by
    have h1 : 1 ≤ 2 * m := by omega
    have h := congrArg (Nat.cast (R := ℝ)) hodf
    push_cast [Nat.cast_sub h1] at h; exact h
  have hden_pos : (0 : ℝ) < (m : ℝ) ^ 2 * (Nat.choose n m : ℝ) * (oddDoubleFact m : ℝ) := by
    have h1 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h2 : (0 : ℝ) < (Nat.choose n m : ℝ) := by exact_mod_cast Nat.choose_pos (show m ≤ n by omega)
    have h3 : (0 : ℝ) < (oddDoubleFact m : ℝ) := by exact_mod_cast oddDoubleFact_pos m
    positivity
  have hdiv := div_le_div_of_nonneg_right hstep hden_pos.le
  have hlhs : ((m : ℝ) ^ 2 * yEnergy n (n - m) f) / ((m : ℝ) ^ 2 * (Nat.choose n m : ℝ) * (oddDoubleFact m : ℝ)) =
      P0Energy n m f := by
    unfold P0Energy
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    field_simp
  have hrhs : (R_garland n r (n - m) * yEnergy n (n - (m - 1)) f) /
      ((m : ℝ) ^ 2 * (Nat.choose n m : ℝ) * (oddDoubleFact m : ℝ)) =
      (((n : ℝ) - (r : ℝ) + 1 - (m : ℝ)) / ((n : ℝ) - (m : ℝ) + 1)) *
        (1 + (r : ℝ) / (((n : ℝ) - (r : ℝ)) * (2 * (m : ℝ) - 1))) *
        P0Energy n (m - 1) f := by
    unfold P0Energy R_garland
    rw [hnm]
    have hsub_nm : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by rw [Nat.cast_sub (by omega : m ≤ n)]
    rw [hsub_nm]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hnr0 : (n : ℝ) - (r : ℝ) ≠ 0 := by
      have : (r : ℝ) < (n : ℝ) := by exact_mod_cast (show r < n by omega)
      linarith
    have h2m1 : 2 * (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hnm1_0 : (n : ℝ) - (m : ℝ) + 1 ≠ 0 := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
      linarith
    have hch10 : (Nat.choose n (m - 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show m - 1 ≤ n by omega)).ne'
    have hod10 : (oddDoubleFact (m - 1) : ℝ) ≠ 0 := by exact_mod_cast (oddDoubleFact_pos (m - 1)).ne'
    have hden_eq : (m : ℝ) ^ 2 * (Nat.choose n m : ℝ) * (oddDoubleFact m : ℝ) =
        (m : ℝ) * ((n : ℝ) - (m : ℝ) + 1) * (2 * (m : ℝ) - 1) *
        ((Nat.choose n (m - 1) : ℝ) * (oddDoubleFact (m - 1) : ℝ)) := by
      calc (m : ℝ) ^ 2 * (Nat.choose n m : ℝ) * (oddDoubleFact m : ℝ)
          = (m : ℝ) * ((Nat.choose n m : ℝ) * (m : ℝ)) * (oddDoubleFact m : ℝ) := by ring
        _ = (m : ℝ) * ((Nat.choose n (m - 1) : ℝ) * ((n : ℝ) - (m : ℝ) + 1)) *
            ((2 * (m : ℝ) - 1) * (oddDoubleFact (m - 1) : ℝ)) := by rw [hchR, hodfR]
        _ = _ := by ring
    rw [hden_eq, one_add_div (mul_ne_zero hnr0 h2m1)]
    have hLHS_num : 2 * (m : ℝ) - 1 + (r : ℝ) / ((n : ℝ) - (r : ℝ)) =
        ((2 * (m : ℝ) - 1) * ((n : ℝ) - (r : ℝ)) + (r : ℝ)) / ((n : ℝ) - (r : ℝ)) := by
      rw [add_div, mul_div_cancel_right₀ _ hnr0]
    rw [hLHS_num]
    have hd1 : (m : ℝ) * ((n : ℝ) - (m : ℝ) + 1) * (2 * (m : ℝ) - 1) *
        ((Nat.choose n (m - 1) : ℝ) * (oddDoubleFact (m - 1) : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hm0 hnm1_0) h2m1) (mul_ne_zero hch10 hod10)
    field_simp
    ring
  rwa [hlhs, hrhs] at hdiv

/-- **`Lemma L9` (Top-Window Corollary for `L10`):**
    For `n ≥ 5` and `f ∈ W_ge n (n - 3)`, `P_0^{(2)}(f) ≤ 2(n + 6) / (9(n - 1)) * ‖f‖²`. -/
theorem L9_P0_two_top {n : ℕ} (hn : 5 ≤ n) {f : PMVec n} (hf : f ∈ W_ge n (n - 3)) :
    P0Energy n 2 f ≤ (2 * ((n : ℝ) + 6)) / (9 * ((n : ℝ) - 1)) * ‖f‖ ^ 2 := by
  have hstep := L9_P0_step (n := n) (r := n - 3) (m := 2) (by omega) (by omega) (by omega) hf
  rw [show (2 - 1 : ℕ) = 1 by rfl, P0Energy_one (by omega)] at hstep
  have hr_cast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
  rw [hr_cast] at hstep
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have heq : (((n : ℝ) - ((n : ℝ) - 3) + 1 - (2 : ℕ)) / ((n : ℝ) - (2 : ℕ) + 1)) *
      (1 + ((n : ℝ) - 3) / (((n : ℝ) - ((n : ℝ) - 3)) * (2 * (2 : ℕ) - 1))) =
      (2 * ((n : ℝ) + 6)) / (9 * ((n : ℝ) - 1)) := by
    push_cast
    have hsub : (n : ℝ) - 2 + 1 = (n : ℝ) - 1 := by ring
    have hsub3 : (n : ℝ) - ((n : ℝ) - 3) = 3 := by ring
    rw [hsub, hsub3]; field_simp; ring
  rwa [heq] at hstep

/-- Auxiliary cubic-decay ratio `P(n, m)` for `L9` (`2 ≤ m ≤ n - 4`). -/
def P_garland_ratio (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => ((n : ℝ) - 5) * (3 * (n : ℝ) - 8) / (3 * ((n : ℝ) - 3) * ((n : ℝ) - 4))
  | j + 1 => P_garland_ratio n j *
      (((n : ℝ) - ((j : ℝ) + 1) - 3) / ((n : ℝ) - ((j : ℝ) + 1) - 2) *
        (1 + 4 / (((n : ℝ) - 4) * (2 * ((j : ℝ) + 1) - 1))))

lemma P_garland_ratio_bounds {n m : ℕ} (hn : 6 ≤ n) (hm2 : 2 ≤ m) (hmn : m ≤ n - 4) :
    0 ≤ P_garland_ratio n m ∧ P_garland_ratio n m < 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = 2 + d := ⟨m - 2, by omega⟩
  induction d with
  | zero =>
    simp only [add_zero, P_garland_ratio]
    have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    constructor
    · apply div_nonneg <;> nlinarith
    · rw [div_lt_one (by nlinarith)]; nlinarith
  | succ d ih =>
    have hle : 2 + d ≤ n - 4 := by omega
    obtain ⟨h0, h1⟩ := ih (by omega) hle
    have hstep_eq : P_garland_ratio n (2 + (d + 1)) = P_garland_ratio n (2 + d) *
        (((n : ℝ) - ((2 + d : ℕ) : ℝ) - 4) / ((n : ℝ) - ((2 + d : ℕ) : ℝ) - 3) *
          (1 + 4 / (((n : ℝ) - 4) * (2 * ((2 + d : ℕ) : ℝ) + 1)))) := by
      have hshow : 2 + (d + 1) = (2 + d) + 1 := by omega
      rw [hshow]
      cases hd : 2 + d with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ l => simp only [P_garland_ratio]; congr 1; push_cast; ring
    rw [hstep_eq]
    have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdR : ((2 + d : ℕ) : ℝ) ≤ (n : ℝ) - 5 := by
      have hcast : ((2 + d : ℕ) : ℝ) + 5 ≤ (n : ℝ) := by exact_mod_cast (show 2 + d + 5 ≤ n by omega)
      linarith
    have hd2 : (2 : ℝ) ≤ ((2 + d : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 + d by omega)
    have hfac_nn : 0 ≤ ((n : ℝ) - ((2 + d : ℕ) : ℝ) - 4) / ((n : ℝ) - ((2 + d : ℕ) : ℝ) - 3) *
        (1 + 4 / (((n : ℝ) - 4) * (2 * ((2 + d : ℕ) : ℝ) + 1))) := by
      apply mul_nonneg
      · apply div_nonneg <;> linarith
      · have : 0 ≤ 4 / (((n : ℝ) - 4) * (2 * ((2 + d : ℕ) : ℝ) + 1)) := by
          apply div_nonneg <;> nlinarith
        linarith
    have hfac_lt : ((n : ℝ) - ((2 + d : ℕ) : ℝ) - 4) / ((n : ℝ) - ((2 + d : ℕ) : ℝ) - 3) *
        (1 + 4 / (((n : ℝ) - 4) * (2 * ((2 + d : ℕ) : ℝ) + 1))) < 1 := by
      have hd1 : (0 : ℝ) < (n : ℝ) - ((2 + d : ℕ) : ℝ) - 3 := by linarith
      have hdn4 : (0 : ℝ) < (n : ℝ) - 4 := by linarith
      have hd2d : (0 : ℝ) < 2 * ((2 + d : ℕ) : ℝ) + 1 := by linarith
      have hrew : ((n : ℝ) - ((2 + d : ℕ) : ℝ) - 4) / ((n : ℝ) - ((2 + d : ℕ) : ℝ) - 3) *
          (1 + 4 / (((n : ℝ) - 4) * (2 * ((2 + d : ℕ) : ℝ) + 1))) =
          (((n : ℝ) - ((2 + d : ℕ) : ℝ) - 4) * (((n : ℝ) - 4) * (2 * ((2 + d : ℕ) : ℝ) + 1) + 4)) /
          (((n : ℝ) - ((2 + d : ℕ) : ℝ) - 3) * (((n : ℝ) - 4) * (2 * ((2 + d : ℕ) : ℝ) + 1))) := by
        field_simp
      rw [hrew, div_lt_one (mul_pos hd1 (mul_pos hdn4 hd2d))]
      nlinarith
    exact ⟨mul_nonneg h0 hfac_nn,
      calc P_garland_ratio n (2 + d) * _ ≤ P_garland_ratio n (2 + d) * 1 :=
             mul_le_mul_of_nonneg_left hfac_lt.le h0
        _ < 1 := by linarith⟩

/-- **`Lemma L9` (All-`n` Cubic Garland Decay on `W_{≥4}^{(n)}`):**
    For all `n ≥ 6`, `2 ≤ m ≤ n - 4`, and `f ∈ W_ge n 4`:
    `P_0^{(m)}(f) ≤ ((n - m)(n - m - 1)(n - m - 2)) / ((n - 1)(n - 2)(n - 4)) * ‖f‖²`. -/
theorem L9_cubic_decay {n m : ℕ} (hn : 6 ≤ n) (hm2 : 2 ≤ m) (hmn : m ≤ n - 4)
    {f : PMVec n} (hf : f ∈ W_ge n 4) :
    P0Energy n m f ≤
      (((n : ℝ) - (m : ℝ)) * ((n : ℝ) - (m : ℝ) - 1) * ((n : ℝ) - (m : ℝ) - 2)) /
      (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4)) * ‖f‖ ^ 2 := by
  have htight : ∀ k : ℕ, 2 ≤ k → k ≤ n - 4 →
      P0Energy n k f ≤
        ((((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) * ((n : ℝ) - (k : ℝ) - 2)) /
        (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))) * P_garland_ratio n k * ‖f‖ ^ 2 := by
    intro k hk2 hkn
    obtain ⟨d, rfl⟩ : ∃ d, k = 2 + d := ⟨k - 2, by omega⟩
    induction d with
    | zero =>
      simp only [add_zero]
      have hstep := L9_P0_step (n := n) (r := 4) (m := 2) (by omega) (by omega) (by omega) hf
      rw [show (2 - 1 : ℕ) = 1 by rfl, P0Energy_one (by omega)] at hstep
      have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
      have h3 : (n : ℝ) - 3 ≠ 0 := by linarith
      have h4 : (n : ℝ) - 4 ≠ 0 := by linarith
      have heq : (((n : ℝ) - (4 : ℕ) + 1 - (2 : ℕ)) / ((n : ℝ) - (2 : ℕ) + 1)) *
          (1 + (4 : ℕ) / (((n : ℝ) - (4 : ℕ)) * (2 * (2 : ℕ) - 1))) =
          ((((n : ℝ) - (2 : ℕ)) * ((n : ℝ) - (2 : ℕ) - 1) * ((n : ℝ) - (2 : ℕ) - 2)) /
          (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))) * P_garland_ratio n 2 := by
        simp only [P_garland_ratio]; push_cast
        have hsub : (n : ℝ) - 2 + 1 = (n : ℝ) - 1 := by ring
        rw [hsub]; field_simp; ring
      rwa [heq] at hstep
    | succ d ih =>
      have hih := ih (by omega) (by omega)
      have hstep := L9_P0_step (n := n) (r := 4) (m := 2 + (d + 1)) (by omega) (by omega) (by omega) hf
      rw [show 2 + (d + 1) - 1 = 2 + d by omega] at hstep
      have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hdR : (2 : ℝ) + (d : ℝ) ≤ (n : ℝ) - 5 := by
        have hcast : ((2 + d : ℕ) : ℝ) + 5 ≤ (n : ℝ) := by exact_mod_cast (show 2 + d + 5 ≤ n by omega)
        push_cast at hcast; linarith
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hcoeff_nn : (0 : ℝ) ≤ (((n : ℝ) - (4 : ℕ) + 1 - ((2 + (d + 1) : ℕ) : ℝ)) /
          ((n : ℝ) - ((2 + (d + 1) : ℕ) : ℝ) + 1)) *
          (1 + (4 : ℕ) / (((n : ℝ) - (4 : ℕ)) * (2 * ((2 + (d + 1) : ℕ) : ℝ) - 1))) := by
        push_cast
        apply mul_nonneg
        · apply div_nonneg <;> linarith
        · have : 0 ≤ (4 : ℝ) / (((n : ℝ) - 4) * (2 * (2 + ((d : ℝ) + 1)) - 1)) := by
            apply div_nonneg
            · norm_num
            · exact mul_nonneg (by linarith) (by linarith)
          linarith
      have hcomb := hstep.trans (mul_le_mul_of_nonneg_left hih hcoeff_nn)
      have hP_step : P_garland_ratio n (2 + (d + 1)) = P_garland_ratio n (2 + d) *
          (((n : ℝ) - ((2 + d : ℕ) : ℝ) - 4) / ((n : ℝ) - ((2 + d : ℕ) : ℝ) - 3) *
            (1 + 4 / (((n : ℝ) - 4) * (2 * ((2 + d : ℕ) : ℝ) + 1)))) := by
        have hshow : 2 + (d + 1) = (2 + d) + 1 := by omega
        rw [hshow]
        cases hd : 2 + d with
        | zero => omega
        | succ k =>
          cases k with
          | zero => omega
          | succ l => simp only [P_garland_ratio]; congr 1; push_cast; ring
      have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
      have h4 : (n : ℝ) - 4 ≠ 0 := by linarith
      have h5 : (n : ℝ) - (2 + (d : ℝ)) ≠ 0 := by linarith
      have h6 : (n : ℝ) - (2 + (d : ℝ)) - 3 ≠ 0 := by linarith
      have h7 : 2 * (2 + (d : ℝ)) + 1 ≠ 0 := by linarith
      have heq : ((((n : ℝ) - (4 : ℕ) + 1 - ((2 + (d + 1) : ℕ) : ℝ)) / ((n : ℝ) - ((2 + (d + 1) : ℕ) : ℝ) + 1)) *
          (1 + (4 : ℕ) / (((n : ℝ) - (4 : ℕ)) * (2 * ((2 + (d + 1) : ℕ) : ℝ) - 1)))) *
          (((((n : ℝ) - ((2 + d : ℕ) : ℝ)) * ((n : ℝ) - ((2 + d : ℕ) : ℝ) - 1) * ((n : ℝ) - ((2 + d : ℕ) : ℝ) - 2)) /
          (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))) * P_garland_ratio n (2 + d) * ‖f‖ ^ 2) =
          ((((n : ℝ) - ((2 + (d + 1) : ℕ) : ℝ)) * ((n : ℝ) - ((2 + (d + 1) : ℕ) : ℝ) - 1) * ((n : ℝ) - ((2 + (d + 1) : ℕ) : ℝ) - 2)) /
          (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))) * P_garland_ratio n (2 + (d + 1)) * ‖f‖ ^ 2 := by
        rw [hP_step]; push_cast
        have h2d1 : 2 * (2 + ((d : ℝ) + 1)) - 1 = 2 * (2 + (d : ℝ)) + 1 := by ring
        have hnd1 : (n : ℝ) - (2 + ((d : ℝ) + 1)) + 1 = (n : ℝ) - (2 + (d : ℝ)) := by ring
        rw [h2d1, hnd1]; field_simp; ring
      rwa [heq] at hcomb
  have h1 := htight m hm2 hmn
  have hP := (P_garland_ratio_bounds hn hm2 hmn).2
  have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmR : (m : ℝ) ≤ (n : ℝ) - 4 := by
    have : (m : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast (show m + 4 ≤ n by omega)
    linarith
  have hT_nn : 0 ≤ (((n : ℝ) - (m : ℝ)) * ((n : ℝ) - (m : ℝ) - 1) * ((n : ℝ) - (m : ℝ) - 2)) /
      (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4)) := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hle : ((((n : ℝ) - (m : ℝ)) * ((n : ℝ) - (m : ℝ) - 1) * ((n : ℝ) - (m : ℝ) - 2)) /
      (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))) * P_garland_ratio n m * ‖f‖ ^ 2 ≤
      ((((n : ℝ) - (m : ℝ)) * ((n : ℝ) - (m : ℝ) - 1) * ((n : ℝ) - (m : ℝ) - 2)) /
      (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4))) * ‖f‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hP.le hT_nn
    nlinarith [sq_nonneg ‖f‖]
  exact h1.trans hle

/-- `P_0^{(m)}(f) = 0` for `f ∈ W_ge n r` whenever `n - r + 1 ≤ m ≤ n`. -/
lemma L9_P0_eq_zero {n r m : ℕ} (_hr1 : 1 ≤ r) (hrn : r ≤ n) (hm : n - r + 1 ≤ m) (hmn : m ≤ n)
    {f : PMVec n} (hf : f ∈ W_ge n r) :
    P0Energy n m f = 0 := by
  have hf' : f ∈ W_ge n (n - m + 1) := W_ge_anti (by omega) (by omega) hf
  have hN0 : N_op n (n - m) f = 0 := mem_W_ge_succ_iff.mp hf'
  unfold P0Energy yEnergy
  refine div_eq_zero_iff.mpr (Or.inl ?_)
  exact Finset.sum_eq_zero fun E _ => by rw [hN0]; simp

/-! ### 3. `Lemma L10`: Exact `W_r` Flip Intertwining & `W_{≥4}` Flip Spectral Gap -/

/-- Exact `K_3` identity linking `y_{n-2}(f)` and `A_flip`:
    `y_{n-2}(f) = (v_flip / 2) * ‖f‖² + ⟪f, A_flip f⟫`. -/
theorem yEnergy_n_sub_two_eq {n : ℕ} (hn : 2 ≤ n) (f : PMVec n) :
    yEnergy n (n - 2) f =
      ((valency n (flipPart n hn) : ℝ) / 2) * ‖f‖ ^ 2 + inner ℝ f (A_op (flipPart n hn) f) := by
  unfold yEnergy
  simp_rw [N_op_apply]
  have hsq : ∀ E : PartialMatch n (n - 2), (∑ σ ∈ starPM E, f σ) ^ 2 =
      (∑ σ ∈ starPM E, (f σ) ^ 2) +
      ∑ σ ∈ starPM E, ∑ τ ∈ starPM E, if σ ≠ τ then f σ * f τ else 0 := fun E => by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hdiag : ∑ τ ∈ starPM E, (if σ = τ then f σ * f τ else 0) = (f σ) ^ 2 := by
      rw [Finset.sum_eq_single σ]
      · simp [sq]
      · intro τ _ hne; simp [hne.symm]
      · intro h; exact absurd hσ h
    rw [← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => by by_cases h : σ = τ <;> simp [h]
  simp_rw [hsq, Finset.sum_add_distrib]
  have hdiag_tot : ∑ E : PartialMatch n (n - 2), ∑ σ ∈ starPM E, (f σ) ^ 2 =
      ((valency n (flipPart n hn) : ℝ) / 2) * ‖f‖ ^ 2 := by
    simp_rw [starPM, Finset.sum_filter]
    rw [Finset.sum_comm, norm_sq_PMVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, valency_flipPart hn]
    have h2R : (2 : ℝ) * ((Finset.univ.filter (fun E : PartialMatch n (n - 2) => subMatch E.val σ.val)).card : ℝ) =
        ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast card_partialMatch_n_sub_two_in_PM hn σ
    have hdiv : ((Finset.univ.filter (fun E : PartialMatch n (n - 2) => subMatch E.val σ.val)).card : ℝ) =
        ((n * (n - 1) : ℕ) : ℝ) / 2 := by linarith
    rw [hdiv]
  have hoff_tot : ∑ E : PartialMatch n (n - 2), ∑ σ ∈ starPM E, ∑ τ ∈ starPM E,
      (if σ ≠ τ then f σ * f τ else 0) = inner ℝ f (A_op (flipPart n hn) f) := by
    simp_rw [starPM, Finset.sum_filter]
    have h1 : ∀ E : PartialMatch n (n - 2),
        ∑ σ : PM n, (if subMatch E.val σ.val then ∑ τ : PM n,
          if subMatch E.val τ.val then if σ ≠ τ then f σ * f τ else 0 else 0 else 0) =
        ∑ σ : PM n, ∑ τ : PM n,
          if subMatch E.val σ.val ∧ subMatch E.val τ.val ∧ σ ≠ τ then f σ * f τ else 0 := fun E => by
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases hs : subMatch E.val σ.val
      · simp only [hs, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun τ _ => by by_cases ht : subMatch E.val τ.val <;> simp [ht]
      · simp [hs]
    simp_rw [h1]; rw [Finset.sum_comm, inner_PMVec]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm, A_op_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hrel : pmRel (flipPart n hn) σ τ
    · simp only [hrel, ↓reduceIte]
      have hne : σ ≠ τ := by
        rintro rfl; have h4 := (pmRel_flip_iff hn σ σ).mp hrel; rw [σ.prop.1] at h4; simp at h4
      obtain ⟨E0, ⟨hE0σ, hE0τ⟩, huniq⟩ := existsUnique_subMatch_of_flip hn hrel
      rw [Finset.sum_eq_single E0]
      · simp [hE0σ, hE0τ, hne]
      · intro E _ hEne
        have hnot : ¬ (subMatch E.val σ.val ∧ subMatch E.val τ.val ∧ σ ≠ τ) := fun hc =>
          hEne (huniq E ⟨hc.1, hc.2.1⟩)
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hrel, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun E _ => ?_
      have hnot : ¬ (subMatch E.val σ.val ∧ subMatch E.val τ.val ∧ σ ≠ τ) := fun hc =>
        hrel (pmRel_flip_of_mem_starPM hn E hc.1 hc.2.1 hc.2.2)
      simp only [hnot, ↓reduceIte]
  rw [hdiag_tot, hoff_tot]

/-- Exact link between `P0Energy n 2 f` and the flip-graph Laplacian `L_flip`:
    `⟪f, L_flip f⟫ = (3 / 2) * n * (n - 1) * (‖f‖² - P0Energy n 2 f)`. -/
theorem inner_L_flip_eq_P0Energy_two {n : ℕ} (hn : 2 ≤ n) (f : PMVec n) :
    inner ℝ f (L_flip n hn f) =
      (3 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * (‖f‖ ^ 2 - P0Energy n 2 f) := by
  have hch : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have h2 : 2 * Nat.choose n 2 = n * (n - 1) := by
      have := Nat.choose_two_right n
      rw [this, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have h2R : (2 : ℝ) * (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) h2
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this; exact this
    linarith
  have hv : (valency n (flipPart n hn) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [valency_flipPart hn]; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hodf : (oddDoubleFact 2 : ℝ) = 3 := by norm_num [oddDoubleFact]
  have hy := yEnergy_n_sub_two_eq hn f
  have hL : inner ℝ f (L_flip n hn f) =
      (valency n (flipPart n hn) : ℝ) * ‖f‖ ^ 2 - inner ℝ f (A_op (flipPart n hn) f) := by
    simp only [L_flip, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
               inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  unfold P0Energy
  rw [hL, hv]
  have hP : yEnergy n (n - 2) f / ((Nat.choose n 2 : ℝ) * (oddDoubleFact 2 : ℝ)) =
      (((n : ℝ) * ((n : ℝ) - 1) / 2) * ‖f‖ ^ 2 + inner ℝ f (A_op (flipPart n hn) f)) /
      ((3 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) := by
    rw [hy, hv, hch, hodf]; ring
  rw [hP]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp; ring

/-- Equivalent form expressing `P0Energy n 2 f` from `⟪f, L_flip f⟫`. -/
theorem P0Energy_two_eq_of_L_flip {n : ℕ} (hn : 2 ≤ n) (f : PMVec n) :
    P0Energy n 2 f = ‖f‖ ^ 2 - (2 / (3 * (n : ℝ) * ((n : ℝ) - 1))) * inner ℝ f (L_flip n hn f) := by
  have h := inner_L_flip_eq_P0Energy_two hn f
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [h]; field_simp; ring

/-- **`Lemma L10` (Top Window `W_{≥n-3}^{(n)}`):**
    For `n ≥ 5` and `f ∈ W_ge n (n - 3)`, `⟪f, L_flip f⟫ ≥ (7/6) * n * (n - 3) * ‖f‖²`. -/
theorem L10_flip_gap_W_ge_top {n : ℕ} (hn : 5 ≤ n) {f : PMVec n} (hf : f ∈ W_ge n (n - 3)) :
    (7 / 6 : ℝ) * (n : ℝ) * ((n : ℝ) - 3) * ‖f‖ ^ 2 ≤ inner ℝ f (L_flip n (by omega) f) := by
  rw [inner_L_flip_eq_P0Energy_two (by omega) f]
  have hp0 := L9_P0_two_top hn hf
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcoeff_nn : (0 : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hsub : ‖f‖ ^ 2 - (2 * ((n : ℝ) + 6)) / (9 * ((n : ℝ) - 1)) * ‖f‖ ^ 2 ≤ ‖f‖ ^ 2 - P0Energy n 2 f := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsub hcoeff_nn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have heq : (3 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) *
      (‖f‖ ^ 2 - (2 * ((n : ℝ) + 6)) / (9 * ((n : ℝ) - 1)) * ‖f‖ ^ 2) =
      (7 / 6 : ℝ) * (n : ℝ) * ((n : ℝ) - 3) * ‖f‖ ^ 2 := by
    field_simp; ring
  rwa [heq] at hmul

/-- Flip adjacency on `PartialMatch n r`: same vertex support and symmetric-difference support size `4`. -/
def partialFlipRel {n r : ℕ} (E E' : PartialMatch n r) : Prop :=
  E'.val.support = E.val.support ∧ (E.val * E'.val).support.card = 4

instance {n r : ℕ} (E E' : PartialMatch n r) : Decidable (partialFlipRel E E') := by
  unfold partialFlipRel; infer_instance

private def restrictToSupportPM {n r : ℕ} (E E' : PartialMatch n r)
    (eS : { x : Fin (2 * n) // x ∈ E.val.support } ≃ Fin (2 * r))
    (hsupp : E'.val.support = E.val.support) : PM r :=
  FpfInv.congr eS ⟨{
    toFun := fun ⟨x, hx⟩ => ⟨E'.val x, hsupp ▸ E'.apply_mem_support (hsupp.symm ▸ hx)⟩
    invFun := fun ⟨x, hx⟩ => ⟨E'.val x, hsupp ▸ E'.apply_mem_support (hsupp.symm ▸ hx)⟩
    left_inv := fun ⟨x, _⟩ => Subtype.ext (E'.apply_apply x)
    right_inv := fun ⟨x, _⟩ => Subtype.ext (E'.apply_apply x) },
    ⟨by ext ⟨x, _⟩; simp [Equiv.Perm.mul_apply, E'.apply_apply],
     fun ⟨x, hx⟩ h => Equiv.Perm.mem_support.mp (hsupp.symm ▸ hx) (congrArg Subtype.val h)⟩⟩

private def extendFromSupportPM {n r : ℕ} (E : PartialMatch n r)
    (eS : { x : Fin (2 * n) // x ∈ E.val.support } ≃ Fin (2 * r))
    (σ : PM r) : { E' : PartialMatch n r // E'.val.support = E.val.support } :=
  let τ := FpfInv.congr eS.symm σ
  let ρ : Equiv.Perm (Fin (2 * n)) :=
    { toFun := fun x => if hx : x ∈ E.val.support then (τ.val ⟨x, hx⟩).val else x
      invFun := fun x => if hx : x ∈ E.val.support then (τ.val ⟨x, hx⟩).val else x
      left_inv := fun x => by
        by_cases hx : x ∈ E.val.support
        · simp only [hx, (τ.val ⟨x, hx⟩).prop, ↓reduceDIte]
          have h := congrArg Subtype.val (τ.apply_apply ⟨x, hx⟩)
          simpa only [Subtype.coe_eta] using h
        · simp only [hx, ↓reduceDIte]
      right_inv := fun x => by
        by_cases hx : x ∈ E.val.support
        · simp only [hx, (τ.val ⟨x, hx⟩).prop, ↓reduceDIte]
          have h := congrArg Subtype.val (τ.apply_apply ⟨x, hx⟩)
          simpa only [Subtype.coe_eta] using h
        · simp only [hx, ↓reduceDIte] }
  have hρ_supp : ρ.support = E.val.support := by
    ext x
    rw [Equiv.Perm.mem_support]
    change (if hx : x ∈ E.val.support then (τ.val ⟨x, hx⟩).val else x) ≠ x ↔ x ∈ E.val.support
    by_cases hx : x ∈ E.val.support
    · simp only [hx, ↓reduceDIte, iff_true]
      exact fun h => τ.ne_self ⟨x, hx⟩ (Subtype.ext h)
    · simp only [hx, ↓reduceDIte, iff_false, not_not]
  ⟨⟨ρ,
    ⟨by apply Equiv.Perm.ext; intro x; exact ρ.left_inv x,
     by rw [hρ_supp, E.prop.2]⟩⟩,
   hρ_supp⟩

lemma card_partialFlipRel {n r : ℕ} (E : PartialMatch n r) :
    (Finset.univ.filter (fun E' : PartialMatch n r => partialFlipRel E E')).card = r * (r - 1) := by
  by_cases hr2 : 2 ≤ r
  · let eS : { x : Fin (2 * n) // x ∈ E.val.support } ≃ Fin (2 * r) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, E.prop.2])
    have hrestrict_apply : ∀ (E' : PartialMatch n r) (hsupp : E'.val.support = E.val.support) (y : Fin (2 * r)),
        (restrictToSupportPM E E' eS hsupp).val y =
          eS ⟨E'.val (eS.symm y).val,
              (Finset.ext_iff.mp hsupp _).mp (E'.apply_mem_support ((Finset.ext_iff.mp hsupp _).mpr (eS.symm y).prop))⟩ := by
      intro E' hsupp y
      simp only [restrictToSupportPM, FpfInv.congr, Equiv.coe_fn_mk, Equiv.permCongr_apply]
    have hextend_apply : ∀ (σ : PM r) (x : Fin (2 * n)) (hx : x ∈ E.val.support),
        (extendFromSupportPM E eS σ).1.val x = (eS.symm (σ.val (eS ⟨x, hx⟩))).val := by
      intro σ x hx
      change (if hx' : x ∈ E.val.support then ((FpfInv.congr eS.symm σ).val ⟨x, hx'⟩).val else x) = _
      simp only [hx, ↓reduceDIte, FpfInv.congr, Equiv.coe_fn_mk, Equiv.permCongr_apply, Equiv.symm_symm]
    have hleft : ∀ (E' : PartialMatch n r) (hsupp : E'.val.support = E.val.support),
        (extendFromSupportPM E eS (restrictToSupportPM E E' eS hsupp)).1 = E' := by
      intro E' hsupp
      apply Subtype.ext; apply Equiv.Perm.ext; intro x
      by_cases hx : x ∈ E.val.support
      · rw [hextend_apply _ x hx, hrestrict_apply, Equiv.symm_apply_apply]
        simp only [Equiv.symm_apply_apply]
      · have hx1 : x ∉ (extendFromSupportPM E eS (restrictToSupportPM E E' eS hsupp)).1.val.support := by
          rw [(extendFromSupportPM E eS _).2]; exact hx
        have hx2 : x ∉ E'.val.support := hsupp.symm ▸ hx
        rw [Equiv.Perm.notMem_support.mp hx1, Equiv.Perm.notMem_support.mp hx2]
    have hright : ∀ σ : PM r,
        restrictToSupportPM E (extendFromSupportPM E eS σ).1 eS (extendFromSupportPM E eS σ).2 = σ := by
      intro σ
      apply Subtype.ext; apply Equiv.Perm.ext; intro y
      rw [hrestrict_apply]
      have hmem : (eS.symm y).val ∈ E.val.support := (eS.symm y).prop
      have hval : (⟨(extendFromSupportPM E eS σ).1.val (eS.symm y).val,
          (Finset.ext_iff.mp (extendFromSupportPM E eS σ).2 _).mp
            ((extendFromSupportPM E eS σ).1.apply_mem_support
              ((Finset.ext_iff.mp (extendFromSupportPM E eS σ).2 _).mpr hmem))⟩ : { x // x ∈ E.val.support }) =
          eS.symm (σ.val y) := by
        apply Subtype.ext; dsimp only
        rw [hextend_apply σ (eS.symm y).val hmem]
        simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
      rw [hval, Equiv.apply_symm_apply]
    have hcard_supp : ∀ (E' : PartialMatch n r) (hsupp : E'.val.support = E.val.support),
        ((restrictToSupportPM E E eS rfl).val * (restrictToSupportPM E E' eS hsupp).val).support.card =
          (E.val * E'.val).support.card := by
      intro E' hsupp
      have happly : ∀ y : Fin (2 * r),
          ((restrictToSupportPM E E eS rfl).val * (restrictToSupportPM E E' eS hsupp).val) y =
            eS ⟨E.val (E'.val (eS.symm y).val),
                E.apply_mem_support ((Finset.ext_iff.mp hsupp _).mp
                  (E'.apply_mem_support ((Finset.ext_iff.mp hsupp _).mpr (eS.symm y).prop)))⟩ := by
        intro y
        rw [Equiv.Perm.mul_apply, hrestrict_apply E' hsupp y, hrestrict_apply E rfl]
        simp only [Equiv.symm_apply_apply]
      refine Finset.card_bij (fun y _ => (eS.symm y).val)
        (fun y hy => by
          rw [Equiv.Perm.mem_support] at hy ⊢
          intro heq; apply hy; rw [happly y]
          have h2 : E.val (E'.val (eS.symm y).val) = (eS.symm y).val := heq
          calc eS ⟨E.val (E'.val (eS.symm y).val), _⟩ = eS (eS.symm y) := congrArg eS (Subtype.ext h2)
            _ = y := Equiv.apply_symm_apply eS y)
        (fun a _ b _ h => eS.symm.injective (Subtype.ext h))
        (fun x hx => by
          have hxE : x ∈ E.val.support := by
            by_contra hnot
            have hnot' : x ∉ E'.val.support := hsupp.symm ▸ hnot
            rw [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, Equiv.Perm.notMem_support.mp hnot',
                Equiv.Perm.notMem_support.mp hnot] at hx
            exact hx rfl
          refine ⟨eS ⟨x, hxE⟩, ?_, by simp⟩
          rw [Equiv.Perm.mem_support] at hx ⊢
          rw [happly]; intro heq; apply hx
          have h1 := congrArg (fun z => (eS.symm z).val) heq
          simpa [Equiv.symm_apply_apply, Equiv.Perm.mul_apply] using h1)
    have hbij : (Finset.univ.filter (fun E' : PartialMatch n r => partialFlipRel E E')).card =
        (Finset.univ.filter (fun τ : PM r => pmRel (flipPart r hr2) (restrictToSupportPM E E eS rfl) τ)).card := by
      refine Finset.card_bij (fun E' hE' => restrictToSupportPM E E' eS (Finset.mem_filter.mp hE').2.1)
        (fun E' hE' => by
          have h := (Finset.mem_filter.mp hE').2
          rw [Finset.mem_filter, pmRel_flip_iff hr2, hcard_supp E' h.1]
          exact ⟨Finset.mem_univ _, h.2⟩)
        (fun a ha b hb h => by
          have ha1 := (Finset.mem_filter.mp ha).2.1
          have hb1 := (Finset.mem_filter.mp hb).2.1
          rw [← hleft a ha1, ← hleft b hb1, h])
        (fun τ hτ => by
          let p := extendFromSupportPM E eS τ
          refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, ?_⟩, hright τ⟩
          have h4 := (pmRel_flip_iff hr2 _ _).mp (Finset.mem_filter.mp hτ).2
          rwa [← hright τ, hcard_supp p.1 p.2] at h4)
    rw [hbij, card_filter_pmRel, valency_flipPart hr2]
  · have hmul0 : r * (r - 1) = 0 := by cases r with | zero => simp | succ k => cases k with | zero => simp | succ _ => omega
    rw [hmul0, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro E' hE'
    have h := (Finset.mem_filter.mp hE').2
    have hsub : (E.val * E'.val).support ⊆ E.val.support := fun x hx => by
      by_contra hnot
      have hnot' : x ∉ E'.val.support := h.1.symm ▸ hnot
      rw [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, Equiv.Perm.notMem_support.mp hnot',
          Equiv.Perm.notMem_support.mp hnot] at hx
      exact hx rfl
    have hle := Finset.card_le_card hsub
    rw [h.2, E.prop.2] at hle; omega

/-- Exact action of `A_flip` on a star indicator `indB E` (`1 ≤ r ≤ n - 1`, `2 ≤ n`). -/
theorem L10_flip_indB {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (_hrn : r ≤ n - 1) (E : PartialMatch n r) :
    A_op (flipPart n hn) (indB E) =
      ((((n - r) * (n - r - 1) : ℕ) : ℝ) - (r : ℝ)) • indB E +
      (∑ E' ∈ Finset.univ.filter (fun E' : PartialMatch n r => partialFlipRel E E'), indB E') +
      ∑ Em ∈ Finset.univ.filter (fun Em : PartialMatch n (r - 1) => subMatch Em.val E.val), indB Em := by
  ext τ
  rw [A_op_apply]
  have hLHS : (∑ σ : PM n, if pmRel (flipPart n hn) τ σ then indB E σ else 0) =
      ((Finset.univ.filter (fun σ : PM n => subMatch E.val σ.val ∧ pmRel (flipPart n hn) σ τ)).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [indB_apply]
    by_cases h1 : subMatch E.val σ.val
    · by_cases h2 : pmRel (flipPart n hn) σ τ
      · have h2' : pmRel (flipPart n hn) τ σ := (pmRel_symm _ σ τ).mp h2
        simp only [h1, h2, h2', and_self, ↓reduceIte]
      · have h2' : ¬ pmRel (flipPart n hn) τ σ := fun h => h2 ((pmRel_symm _ τ σ).mp h)
        simp only [h2, h2', and_false, ↓reduceIte]
    · by_cases h2 : pmRel (flipPart n hn) τ σ <;> simp only [h1, h2, false_and, ↓reduceIte]
  rw [hLHS]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pmVec_sum_apply]
  let bad := E.val.support.filter (fun x => τ.val x ≠ E.val x)
  have hbad_inv : ∀ x ∈ bad, E.val x ∈ bad := fun x hx => by
    have hx' := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨E.apply_mem_support hx'.1, fun heq => hx'.2 ?_⟩
    have := congrArg τ.val heq; rw [τ.apply_apply, E.apply_apply] at this; exact this.symm
  have hbad_sub_supp : ∀ σ : PM n, subMatch E.val σ.val → bad ⊆ (τ.val * σ.val).support := fun σ hσ x hx => by
    have hx' := Finset.mem_filter.mp hx
    rw [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, hσ x hx'.1]
    intro heq; apply hx'.2
    have := congrArg τ.val heq; rw [τ.apply_apply] at this; exact this.symm
  have hsupp_comm : ∀ σ : PM n, (σ.val * τ.val).support.card = (τ.val * σ.val).support.card := fun σ => by
    have hinv : (σ.val * τ.val)⁻¹ = τ.val * σ.val := by
      rw [mul_inv_rev, σ.inv_eq, τ.inv_eq]
    rw [← hinv, Equiv.Perm.support_inv]
  have hbad_even : Even bad.card := by
    let Eset := bad.image (fun x => ({x, E.val x} : Finset (Fin (2 * n))))
    have hfib : bad.card = ∑ e ∈ Eset, (bad.filter (fun x => ({x, E.val x} : Finset (Fin (2 * n))) = e)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun x => ({x, E.val x} : Finset (Fin (2 * n))))
        (fun x hx => Finset.mem_image_of_mem _ hx)
    have htwo : ∀ e ∈ Eset, (bad.filter (fun x => ({x, E.val x} : Finset (Fin (2 * n))) = e)).card = 2 := by
      intro e he
      obtain ⟨u, huB, rfl⟩ := Finset.mem_image.mp he
      have hne : u ≠ E.val u := (Equiv.Perm.mem_support.mp (Finset.mem_filter.mp huB).1).symm
      have hfilt : bad.filter (fun x => ({x, E.val x} : Finset (Fin (2 * n))) = {u, E.val u}) = {u, E.val u} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hpair⟩
          have hmem : x ∈ ({u, E.val u} : Finset (Fin (2 * n))) := hpair ▸ Finset.mem_insert_self x _
          exact Finset.mem_insert.mp hmem |>.imp id Finset.mem_singleton.mp
        · rintro (rfl | rfl)
          · exact ⟨huB, rfl⟩
          · exact ⟨hbad_inv u huB, by rw [E.apply_apply, Finset.pair_comm]⟩
      rw [hfilt, Finset.card_pair hne]
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul] at hfib
    exact ⟨Eset.card, by omega⟩
  obtain ⟨b, hb⟩ := hbad_even
  have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ 3 ≤ b := by omega
  rcases hb_cases with rfl | rfl | rfl | hb3
  · -- Case b = 0: τ ∈ starPM E
    have hbad_empty : bad = ∅ := Finset.card_eq_zero.mp (by omega)
    have hEτ : subMatch E.val τ.val := fun x hx => by
      by_contra hne
      have : x ∈ bad := Finset.mem_filter.mpr ⟨hx, hne⟩
      rw [hbad_empty] at this; exact Finset.notMem_empty _ this
    have h_indE : indB E τ = 1 := by simp [indB_apply, hEτ]
    have h_sumE' : ∑ E' ∈ Finset.univ.filter (fun E' : PartialMatch n r => partialFlipRel E E'), indB E' τ = 0 := by
      refine Finset.sum_eq_zero fun E' hE' => ?_
      have hrel := (Finset.mem_filter.mp hE').2
      have hnot : ¬ subMatch E'.val τ.val := fun hE'τ => by
        have hEq : E' = E := eq_of_subMatch_of_card_eq (fun x hx =>
          (hEτ x (hrel.1 ▸ hx)).symm.trans (hE'τ x hx))
        rw [hEq] at hrel; unfold partialFlipRel at hrel; rw [E.prop.1] at hrel; simp at hrel
      simp [indB_apply, hnot]
    have h_sumEm : ∑ Em ∈ Finset.univ.filter (fun Em : PartialMatch n (r - 1) => subMatch Em.val E.val), indB Em τ = (r : ℝ) := by
      have h1 : ∀ Em ∈ Finset.univ.filter (fun Em : PartialMatch n (r - 1) => subMatch Em.val E.val), indB Em τ = 1 := fun Em hEm => by
        simp [indB_apply, subMatch_trans (Finset.mem_filter.mp hEm).2 hEτ]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, card_subMatch_down hr1 E]
    have h_card : (Finset.univ.filter (fun σ : PM n => subMatch E.val σ.val ∧ pmRel (flipPart n hn) σ τ)).card =
        (n - r) * (n - r - 1) := by
      by_cases hnr2 : 2 ≤ n - r
      · have hbij : (Finset.univ.filter (fun σ : PM n => subMatch E.val σ.val ∧ pmRel (flipPart n hn) σ τ)).card =
            (Finset.univ.filter (fun σ' : PM (n - r) => pmRel (flipPart (n - r) hnr2) (starPM_equiv E (by omega) ⟨τ, hEτ⟩) σ')).card := by
          refine Finset.card_bij (fun σ hσ => starPM_equiv E (by omega) ⟨σ, (Finset.mem_filter.mp hσ).2.1⟩)
            (fun σ hσ => by
              have h := (Finset.mem_filter.mp hσ).2
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, (pmRel_symm _ _ _).mpr ?_⟩
              unfold pmRel at h ⊢
              rw [doubleGe2_flipPart hnr2, cycleType_starPM_equiv (by omega) E ⟨σ, h.1⟩ ⟨τ, hEτ⟩]
              simpa [doubleGe2_flipPart hn] using h.2)
            (fun a ha b hb h => by
              have := (starPM_equiv E (by omega)).injective h
              exact congrArg Subtype.val this)
            (fun σ' hσ' => by
              let p := (starPM_equiv E (by omega)).symm σ'
              refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, ?_⟩, by simp [p]⟩
              have h := (pmRel_symm _ _ _).mp (Finset.mem_filter.mp hσ').2
              unfold pmRel at h ⊢
              rw [doubleGe2_flipPart hn, ← cycleType_starPM_equiv (by omega) E p ⟨τ, hEτ⟩]
              simpa [p, doubleGe2_flipPart hnr2] using h)
        rw [hbij, card_filter_pmRel, valency_flipPart hnr2]
      · have hmul0 : (n - r) * (n - r - 1) = 0 := by
          cases h : n - r with
          | zero => simp
          | succ k => cases k with | zero => simp | succ _ => omega
        rw [hmul0, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro σ hσ
        have h := (Finset.mem_filter.mp hσ).2
        have h4 := (pmRel_flip_iff hn σ τ).mp h.2
        have hsub : (σ.val * τ.val).support ⊆ E.val.supportᶜ := fun x hx => by
          rw [Finset.mem_compl]; intro hxE
          rw [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, hEτ x hxE,
              h.1 (E.val x) (E.apply_mem_support hxE), E.apply_apply] at hx
          exact hx rfl
        have hle := Finset.card_le_card hsub
        rw [h4, Finset.card_compl, Fintype.card_fin, E.prop.2] at hle; omega
    rw [h_card, h_indE, h_sumE', h_sumEm]; ring
  · -- Case b = 1: bad has 2 vertices (1 edge {u, v} of E)
    have hbad_card : bad.card = 2 := by omega
    obtain ⟨u, v, huv, hbad_eq⟩ := Finset.card_eq_two.mp hbad_card
    have huB : u ∈ bad := hbad_eq ▸ by simp
    have hvB : v ∈ bad := hbad_eq ▸ by simp
    have huE : u ∈ E.val.support := (Finset.mem_filter.mp huB).1
    have hEu : E.val u = v := by
      have hmem := hbad_inv u huB
      rw [hbad_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact absurd h (Equiv.Perm.mem_support.mp huE)
      · exact h
    have hEv : E.val v = u := by rw [← hEu, E.apply_apply]
    have hτu_ne_v : τ.val u ≠ v := by rw [← hEu]; exact (Finset.mem_filter.mp huB).2
    let Em0 := dropEdge E huE
    have hEm0_sub : subMatch Em0.val E.val := dropEdge_subMatch E huE
    have hEm0_τ : subMatch Em0.val τ.val := fun x hx => by
      have hx' : x ∈ E.val.support \ {u, v} := by rwa [dropEdge_support, hEu] at hx
      have hxNotB : x ∉ bad := by rw [hbad_eq]; exact (Finset.mem_sdiff.mp hx').2
      have hτx : τ.val x = E.val x := by
        by_contra hne; exact hxNotB (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx').1, hne⟩)
      rw [hτx, hEm0_sub x hx]
    have hτu_notE : τ.val u ∉ E.val.support := by
      intro hmem
      by_cases h1 : τ.val u = u
      · exact τ.ne_self u h1
      · by_cases h2 : τ.val u = v
        · exact hτu_ne_v h2
        · have hmem0 : τ.val u ∈ Em0.val.support := by
            rw [dropEdge_support, hEu, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hmem, h1, h2⟩
          have h3 := hEm0_τ (τ.val u) hmem0; rw [τ.apply_apply] at h3
          have huEm : u ∈ Em0.val.support := h3 ▸ Em0.apply_mem_support hmem0
          rw [dropEdge_support, Finset.mem_sdiff] at huEm; exact huEm.2 (by simp)
    have hτv_notE : τ.val v ∉ E.val.support := by
      intro hmem
      by_cases h1 : τ.val v = v
      · exact τ.ne_self v h1
      · by_cases h2 : τ.val v = u
        · exact hτu_ne_v (by rw [← h2, τ.apply_apply])
        · have hmem0 : τ.val v ∈ Em0.val.support := by
            rw [dropEdge_support, hEu, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hmem, h2, h1⟩
          have h3 := hEm0_τ (τ.val v) hmem0; rw [τ.apply_apply] at h3
          have hvEm : v ∈ Em0.val.support := h3 ▸ Em0.apply_mem_support hmem0
          rw [dropEdge_support, hEu, Finset.mem_sdiff] at hvEm; exact hvEm.2 (by simp)
    have hvE : v ∈ E.val.support := hEu ▸ E.apply_mem_support huE
    have h_indE : indB E τ = 0 := by
      have hnot : ¬ subMatch E.val τ.val := fun h => hτu_ne_v ((h u huE).trans hEu)
      simp [indB_apply, hnot]
    have h_sumE' : ∑ E' ∈ Finset.univ.filter (fun E' : PartialMatch n r => partialFlipRel E E'), indB E' τ = 0 := by
      refine Finset.sum_eq_zero fun E' hE' => ?_
      have hrel := (Finset.mem_filter.mp hE').2
      have hnot : ¬ subMatch E'.val τ.val := fun hE'τ => by
        have huE' : u ∈ E'.val.support := hrel.1.symm ▸ huE
        have hτuE' : τ.val u ∈ E'.val.support := hE'τ u huE' ▸ E'.apply_mem_support huE'
        exact hτu_notE (hrel.1 ▸ hτuE')
      simp [indB_apply, hnot]
    have h_sumEm : ∑ Em ∈ Finset.univ.filter (fun Em : PartialMatch n (r - 1) => subMatch Em.val E.val), indB Em τ = 1 := by
      rw [Finset.sum_eq_single Em0]
      · simp [indB_apply, hEm0_τ]
      · intro Em hEm hne
        have hEm_sub := (Finset.mem_filter.mp hEm).2
        have hnot : ¬ subMatch Em.val τ.val := fun hEmτ => by
          by_cases huEm : u ∈ Em.val.support
          · exact hτu_ne_v (by rw [hEmτ u huEm, ← hEm_sub u huEm, hEu])
          · exact hne (eq_dropEdge_of_subMatch hEm_sub huE huEm)
        simp [indB_apply, hnot]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ Em0, hEm0_sub⟩) hnot
    -- Unique σ0 = conjPM (swap v (τ u)) τ
    let σ0 := conjPM (Equiv.swap v (τ.val u)) τ
    have hne_u_τu : u ≠ τ.val u := (τ.ne_self u).symm
    have hne_v_τu : v ≠ τ.val u := hτu_ne_v.symm
    have hne_τu_τv : τ.val u ≠ τ.val v := fun h => huv (τ.val.injective h)
    have hne_u_τv : u ≠ τ.val v := fun h => hτu_ne_v (by rw [h, τ.apply_apply])
    have hne_v_τv : v ≠ τ.val v := (τ.ne_self v).symm
    have hσ0_u : σ0.val u = v := by
      simp [σ0, conjPM_val, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huv hne_u_τu, Equiv.swap_apply_right]
    have hσ0_v : σ0.val v = u := by rw [← hσ0_u, σ0.apply_apply]
    have hσ0_τu : σ0.val (τ.val u) = τ.val v := by
      simp [σ0, conjPM_val, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hne_v_τv.symm hne_τu_τv.symm]
    have hσ0_τv : σ0.val (τ.val v) = τ.val u := by rw [← hσ0_τu, σ0.apply_apply]
    have hσ0_other : ∀ x, x ∉ ({u, v, τ.val u, τ.val v} : Finset (Fin (2 * n))) → σ0.val x = τ.val x := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have hτx1 : τ.val x ≠ v := fun h => hx.2.2.2 (by rw [← h, τ.apply_apply])
      have hτx2 : τ.val x ≠ τ.val u := fun h => hx.1 (τ.val.injective h)
      simp [σ0, conjPM_val, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.2.2.1,
            Equiv.swap_apply_of_ne_of_ne hτx1 hτx2]
    have hσ0_subE : subMatch E.val σ0.val := fun x hx => by
      by_cases hx1 : x = u
      · subst hx1; rw [hσ0_u, hEu]
      · by_cases hx2 : x = v
        · subst hx2; rw [hσ0_v, hEv]
        · have hx0 : x ∈ Em0.val.support := by
            rw [dropEdge_support, hEu, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hx, hx1, hx2⟩
          have hxnot4 : x ∉ ({u, v, τ.val u, τ.val v} : Finset (Fin (2 * n))) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hx1, hx2, fun h => hτu_notE (h ▸ hx), fun h => hτv_notE (h ▸ hx)⟩
          rw [hσ0_other x hxnot4, hEm0_τ x hx0, ← hEm0_sub x hx0]
    have hσ0_flip : pmRel (flipPart n hn) σ0 τ := by
      rw [pmRel_flip_iff hn]
      have hsupp : (σ0.val * τ.val).support = {u, v, τ.val u, τ.val v} := by
        ext x; simp only [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, Finset.mem_insert, Finset.mem_singleton]
        by_cases hx1 : x = u
        · subst hx1; simp [hσ0_τu, hne_u_τv.symm]
        · by_cases hx2 : x = v
          · subst hx2; simp [hσ0_τv, hne_v_τu.symm]
          · by_cases hx3 : x = τ.val u
            · subst hx3; simp [τ.apply_apply, hσ0_u, hne_v_τu]
            · by_cases hx4 : x = τ.val v
              · subst hx4; simp [τ.apply_apply, hσ0_v, hne_u_τv]
              · have hτxnot : τ.val x ∉ ({u, v, τ.val u, τ.val v} : Finset (Fin (2 * n))) := by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h => hx3 (by rw [← h, τ.apply_apply]), fun h => hx4 (by rw [← h, τ.apply_apply]),
                         fun h => hx1 (τ.val.injective h), fun h => hx2 (τ.val.injective h)⟩
                simp [hx1, hx2, hx3, hx4, hσ0_other (τ.val x) hτxnot, τ.apply_apply]
      rw [hsupp, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hne_τu_τv]
      · simp [hne_v_τu, hne_v_τv]
      · simp [huv, hne_u_τu, hne_u_τv]
    have h_card : (Finset.univ.filter (fun σ : PM n => subMatch E.val σ.val ∧ pmRel (flipPart n hn) σ τ)).card = 1 := by
      have hsing : Finset.univ.filter (fun σ : PM n => subMatch E.val σ.val ∧ pmRel (flipPart n hn) σ τ) = {σ0} := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hσE, hflip⟩
          have h4 := (pmRel_flip_iff hn σ τ).mp hflip
          rw [hsupp_comm σ] at h4
          have hsub4 : ({u, v, τ.val u, τ.val v} : Finset (Fin (2 * n))) ⊆ (τ.val * σ.val).support := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact hbad_sub_supp σ hσE huB
            · exact hbad_sub_supp σ hσE hvB
            · rw [Equiv.Perm.mem_support, Equiv.Perm.mul_apply]
              intro heq; have hsu : σ.val (τ.val u) = u := by
                have := congrArg τ.val heq; rwa [τ.apply_apply, τ.apply_apply] at this
              have := congrArg σ.val hsu; rw [σ.apply_apply, hσE u huE, hEu] at this; exact hne_v_τu this.symm
            · rw [Equiv.Perm.mem_support, Equiv.Perm.mul_apply]
              intro heq; have hsv : σ.val (τ.val v) = v := by
                have := congrArg τ.val heq; rwa [τ.apply_apply, τ.apply_apply] at this
              have := congrArg σ.val hsv; rw [σ.apply_apply, hσE v hvE, hEv] at this; exact hne_u_τv this.symm
          have hcard4 : ({u, v, τ.val u, τ.val v} : Finset (Fin (2 * n))).card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hne_τu_τv]
            · simp [hne_v_τu, hne_v_τv]
            · simp [huv, hne_u_τu, hne_u_τv]
          have hsupp_eq : (τ.val * σ.val).support = {u, v, τ.val u, τ.val v} :=
            (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm
          apply Subtype.ext; apply Equiv.Perm.ext; intro x
          by_cases hx4 : x ∈ ({u, v, τ.val u, τ.val v} : Finset (Fin (2 * n)))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
            rcases hx4 with hx1 | hx2 | hx3 | hx4'
            · subst x; rw [hσE u huE, hEu, hσ0_u]
            · subst x; rw [hσE v hvE, hEv, hσ0_v]
            · subst x
              have hmem : σ.val (τ.val u) ∈ ({u, v, τ.val u, τ.val v} : Finset (Fin (2 * n))) := by
                by_contra hnot
                have hnotS : σ.val (τ.val u) ∉ (τ.val * σ.val).support := by rwa [hsupp_eq]
                have hfix := Equiv.Perm.notMem_support.mp hnotS
                simp only [Equiv.Perm.mul_apply, σ.apply_apply] at hfix
                exact hnot (by rw [← hfix]; simp)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h | h | h | h
              · have := congrArg σ.val h; rw [σ.apply_apply, hσE u huE, hEu] at this; exact absurd this hne_v_τu.symm
              · have := congrArg σ.val h; rw [σ.apply_apply, hσE v hvE, hEv] at this; exact absurd this hne_u_τu.symm
              · exact absurd h (σ.ne_self (τ.val u))
              · rw [h, hσ0_τu]
            · subst x
              have hmem : σ.val (τ.val v) ∈ ({u, v, τ.val u, τ.val v} : Finset (Fin (2 * n))) := by
                by_contra hnot
                have hnotS : σ.val (τ.val v) ∉ (τ.val * σ.val).support := by rwa [hsupp_eq]
                have hfix := Equiv.Perm.notMem_support.mp hnotS
                simp only [Equiv.Perm.mul_apply, σ.apply_apply] at hfix
                exact hnot (by rw [← hfix]; simp)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h | h | h | h
              · have := congrArg σ.val h; rw [σ.apply_apply, hσE u huE, hEu] at this; exact absurd this hne_v_τv.symm
              · have := congrArg σ.val h; rw [σ.apply_apply, hσE v hvE, hEv] at this; exact absurd this hne_u_τv.symm
              · rw [h, hσ0_τv]
              · exact absurd h (σ.ne_self (τ.val v))
          · have hnotS : x ∉ (τ.val * σ.val).support := by rwa [hsupp_eq]
            have hfix := Equiv.Perm.notMem_support.mp hnotS
            simp only [Equiv.Perm.mul_apply] at hfix
            have hσx : σ.val x = τ.val x := by have := congrArg τ.val hfix; rwa [τ.apply_apply] at this
            rw [hσx, hσ0_other x hx4]
        · rintro rfl; exact ⟨hσ0_subE, hσ0_flip⟩
      rw [hsing, Finset.card_singleton]
    rw [h_card, h_indE, h_sumE', h_sumEm]; ring
  · -- Case b = 2: bad has 4 vertices (2 edges of E)
    have hbad_card : bad.card = 4 := by omega
    have h_indE : indB E τ = 0 := by
      have hne : bad.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      simp [indB_apply, show ¬ subMatch E.val τ.val from fun h => (Finset.mem_filter.mp hx).2 (h x (Finset.mem_filter.mp hx).1)]
    have h_sumEm : ∑ Em ∈ Finset.univ.filter (fun Em : PartialMatch n (r - 1) => subMatch Em.val E.val), indB Em τ = 0 := by
      refine Finset.sum_eq_zero fun Em hEm => ?_
      have hEm_sub := (Finset.mem_filter.mp hEm).2
      have hnot : ¬ subMatch Em.val τ.val := fun hEmτ => by
        have hdisj : Disjoint bad Em.val.support := Finset.disjoint_left.mpr fun x hxB hxEm =>
          (Finset.mem_filter.mp hxB).2 ((hEmτ x hxEm).trans (hEm_sub x hxEm).symm)
        have hle := Finset.card_le_card (Finset.union_subset
          (Finset.filter_subset (fun x => τ.val x ≠ E.val x) E.val.support) (subMatch_support_subset hEm_sub))
        have hle2 : bad.card + Em.val.support.card ≤ E.val.support.card := by
          rwa [Finset.card_union_of_disjoint hdisj] at hle
        rw [hbad_card, Em.prop.2, E.prop.2] at hle2; omega
      simp [indB_apply, hnot]
    by_cases hpres : ∀ x ∈ bad, τ.val x ∈ bad
    · -- Subcase 2a: τ preserves bad (hence E.support) -> unique E'0 ~ E and unique σ0 ∈ starPM E
      have hpresE : ∀ x ∈ E.val.support, τ.val x ∈ E.val.support := fun x hx => by
        by_cases hxB : x ∈ bad
        · exact (Finset.mem_filter.mp (hpres x hxB)).1
        · have hτx : τ.val x = E.val x := by by_contra hne; exact hxB (Finset.mem_filter.mpr ⟨hx, hne⟩)
          rw [hτx]; exact E.apply_mem_support hx
      let ρE' : Equiv.Perm (Fin (2 * n)) :=
        { toFun := fun x => if x ∈ E.val.support then τ.val x else x
          invFun := fun x => if x ∈ E.val.support then τ.val x else x
          left_inv := fun x => by
            dsimp only
            by_cases hx : x ∈ E.val.support
            · rw [ite_eq_left_iff.mpr (fun h => absurd hx h),
                  ite_eq_left_iff.mpr (fun h => absurd (hpresE x hx) h), τ.apply_apply]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hx),
                  ite_eq_right_iff.mpr (fun h => absurd h hx)]
          right_inv := fun x => by
            dsimp only
            by_cases hx : x ∈ E.val.support
            · rw [ite_eq_left_iff.mpr (fun h => absurd hx h),
                  ite_eq_left_iff.mpr (fun h => absurd (hpresE x hx) h), τ.apply_apply]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hx),
                  ite_eq_right_iff.mpr (fun h => absurd h hx)] }
      have hρE'_supp : ρE'.support = E.val.support := by
        ext x; rw [Equiv.Perm.mem_support]
        change (if x ∈ E.val.support then τ.val x else x) ≠ x ↔ x ∈ E.val.support
        by_cases hx : x ∈ E.val.support
        · rw [ite_eq_left_iff.mpr (fun h => absurd hx h)]; exact ⟨fun _ => hx, fun _ => τ.ne_self x⟩
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]; exact ⟨fun h => absurd rfl h, fun h => absurd h hx⟩
      let E'0 : PartialMatch n r :=
        ⟨ρE',
         ⟨by apply Equiv.Perm.ext; intro x; exact ρE'.left_inv x,
          by rw [hρE'_supp, E.prop.2]⟩⟩
      have hE'0_supp : E'0.val.support = E.val.support := hρE'_supp
      have hE'0_τ : subMatch E'0.val τ.val := fun x hx => by
        have hxE : x ∈ E.val.support := hE'0_supp ▸ hx
        change τ.val x = if x ∈ E.val.support then τ.val x else x
        rw [ite_eq_left_iff.mpr (fun h => absurd hxE h)]
      have hE'0_rel : partialFlipRel E E'0 := by
        refine ⟨hE'0_supp, ?_⟩
        have hsupp : (E.val * E'0.val).support = bad := by
          ext x
          rw [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, Finset.mem_filter]
          by_cases hx : x ∈ E.val.support
          · have hE'0x : E'0.val x = τ.val x := by
              change (if x ∈ E.val.support then τ.val x else x) = τ.val x
              rw [ite_eq_left_iff.mpr (fun h => absurd hx h)]
            rw [hE'0x]; constructor
            · intro hne; refine ⟨hx, fun heq => hne (by rw [heq, E.apply_apply])⟩
            · rintro ⟨_, hne⟩ heq; apply hne
              have := congrArg E.val heq; rw [E.apply_apply] at this; exact this
          · have hE'0x : E'0.val x = x := by
              change (if x ∈ E.val.support then τ.val x else x) = x
              rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]
            rw [hE'0x, Equiv.Perm.notMem_support.mp hx]
            exact ⟨fun h => absurd rfl h, fun h => absurd h.1 hx⟩
        rw [hsupp, hbad_card]
      have h_sumE' : ∑ E' ∈ Finset.univ.filter (fun E' : PartialMatch n r => partialFlipRel E E'), indB E' τ = 1 := by
        rw [Finset.sum_eq_single E'0]
        · simp [indB_apply, hE'0_τ]
        · intro E' hE' hne
          have hrel := (Finset.mem_filter.mp hE').2
          have hnot : ¬ subMatch E'.val τ.val := fun hE'τ => by
            apply hne; apply eq_of_subMatch_of_card_eq; intro x hx
            exact (hE'0_τ x (hE'0_supp.symm ▸ hrel.1 ▸ hx)).symm.trans (hE'τ x hx)
          simp [indB_apply, hnot]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ E'0, hE'0_rel⟩) hnot
      -- Unique σ0 overriding τ by E on E.support
      have hpresCompl : ∀ x, x ∉ E.val.support → τ.val x ∉ E.val.support := fun x hx hmem =>
        hx (by rw [← τ.apply_apply x]; exact hpresE (τ.val x) hmem)
      let ρσ : Equiv.Perm (Fin (2 * n)) :=
        { toFun := fun x => if x ∈ E.val.support then E.val x else τ.val x
          invFun := fun x => if x ∈ E.val.support then E.val x else τ.val x
          left_inv := fun x => by
            dsimp only
            by_cases hx : x ∈ E.val.support
            · rw [ite_eq_left_iff.mpr (fun h => absurd hx h),
                  ite_eq_left_iff.mpr (fun h => absurd (E.apply_mem_support hx) h), E.apply_apply]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hx),
                  ite_eq_right_iff.mpr (fun h => absurd h (hpresCompl x hx)), τ.apply_apply]
          right_inv := fun x => by
            dsimp only
            by_cases hx : x ∈ E.val.support
            · rw [ite_eq_left_iff.mpr (fun h => absurd hx h),
                  ite_eq_left_iff.mpr (fun h => absurd (E.apply_mem_support hx) h), E.apply_apply]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hx),
                  ite_eq_right_iff.mpr (fun h => absurd h (hpresCompl x hx)), τ.apply_apply] }
      let σ0 : PM n :=
        ⟨ρσ,
         ⟨by apply Equiv.Perm.ext; intro x; exact ρσ.left_inv x,
          fun x => by
            change (if x ∈ E.val.support then E.val x else τ.val x) ≠ x
            by_cases hx : x ∈ E.val.support
            · rw [ite_eq_left_iff.mpr (fun h => absurd hx h)]; exact Equiv.Perm.mem_support.mp hx
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]; exact τ.ne_self x⟩⟩
      have hσ0_subE : subMatch E.val σ0.val := fun x hx => by
        change (if x ∈ E.val.support then E.val x else τ.val x) = E.val x
        rw [ite_eq_left_iff.mpr (fun h => absurd hx h)]
      have hσ0_flip : pmRel (flipPart n hn) σ0 τ := by
        rw [pmRel_flip_iff hn, hsupp_comm σ0]
        have hsupp : (τ.val * σ0.val).support = bad := by
          ext x
          rw [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, Finset.mem_filter]
          by_cases hx : x ∈ E.val.support
          · have hσ0x : σ0.val x = E.val x := hσ0_subE x hx
            rw [hσ0x]; constructor
            · intro hne; refine ⟨hx, fun heq => hne (by rw [← heq, τ.apply_apply])⟩
            · rintro ⟨_, hne⟩ heq; apply hne
              have := congrArg τ.val heq; rw [τ.apply_apply] at this; exact this.symm
          · have hσ0x : σ0.val x = τ.val x := by
              change (if x ∈ E.val.support then E.val x else τ.val x) = τ.val x
              rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]
            rw [hσ0x, τ.apply_apply]
            exact ⟨fun h => absurd rfl h, fun h => absurd h.1 hx⟩
        rw [hsupp, hbad_card]
      have h_card : (Finset.univ.filter (fun σ : PM n => subMatch E.val σ.val ∧ pmRel (flipPart n hn) σ τ)).card = 1 := by
        have hsing : Finset.univ.filter (fun σ : PM n => subMatch E.val σ.val ∧ pmRel (flipPart n hn) σ τ) = {σ0} := by
          ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hσE, hflip⟩
            have h4 := (pmRel_flip_iff hn σ τ).mp hflip
            rw [hsupp_comm σ] at h4
            have hsupp_eq : (τ.val * σ.val).support = bad :=
              (Finset.eq_of_subset_of_card_le (hbad_sub_supp σ hσE) (by omega)).symm
            apply Subtype.ext; apply Equiv.Perm.ext; intro x
            by_cases hx : x ∈ E.val.support
            · rw [hσE x hx, hσ0_subE x hx]
            · have hxnotB : x ∉ bad := fun hb' => hx (Finset.mem_filter.mp hb').1
              have hnotS : x ∉ (τ.val * σ.val).support := by rwa [hsupp_eq]
              have hfix := Equiv.Perm.notMem_support.mp hnotS
              simp only [Equiv.Perm.mul_apply] at hfix
              have hσx : σ.val x = τ.val x := by have := congrArg τ.val hfix; rwa [τ.apply_apply] at this
              rw [hσx]
              change τ.val x = if x ∈ E.val.support then E.val x else τ.val x
              rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]
          · rintro rfl; exact ⟨hσ0_subE, hσ0_flip⟩
        rw [hsing, Finset.card_singleton]
      rw [h_card, h_indE, h_sumE', h_sumEm]; ring
    · -- Subcase 2b: ∃ x ∈ bad with τ x ∉ bad -> 0 on both sides
      push Not at hpres
      obtain ⟨x0, hx0B, hτx0_notB⟩ := hpres
      have hx0E : x0 ∈ E.val.support := (Finset.mem_filter.mp hx0B).1
      have hτx0_notE : τ.val x0 ∉ E.val.support := fun hmem => by
        have hτ2 : τ.val (τ.val x0) = E.val (τ.val x0) := by
          by_contra hne; exact hτx0_notB (Finset.mem_filter.mpr ⟨hmem, hne⟩)
        rw [τ.apply_apply] at hτ2
        have hE2 := congrArg E.val hτ2
        rw [E.apply_apply] at hE2
        exact (Finset.mem_filter.mp hx0B).2 hE2.symm
      have h_sumE' : ∑ E' ∈ Finset.univ.filter (fun E' : PartialMatch n r => partialFlipRel E E'), indB E' τ = 0 := by
        refine Finset.sum_eq_zero fun E' hE' => ?_
        have hrel := (Finset.mem_filter.mp hE').2
        have hnot : ¬ subMatch E'.val τ.val := fun hE'τ => by
          have hx0E' : x0 ∈ E'.val.support := hrel.1.symm ▸ hx0E
          exact hτx0_notE (hrel.1 ▸ (hE'τ x0 hx0E' ▸ E'.apply_mem_support hx0E'))
        simp [indB_apply, hnot]
      have h_card : (Finset.univ.filter (fun σ : PM n => subMatch E.val σ.val ∧ pmRel (flipPart n hn) σ τ)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro σ hσ; have h := (Finset.mem_filter.mp hσ).2
        have h4 := (pmRel_flip_iff hn σ τ).mp h.2; rw [hsupp_comm σ] at h4
        have hτx0_supp : τ.val x0 ∈ (τ.val * σ.val).support := by
          rw [Equiv.Perm.mem_support, Equiv.Perm.mul_apply]; intro heq
          have hσy : σ.val (τ.val x0) = x0 := by
            have := congrArg τ.val heq; rwa [τ.apply_apply, τ.apply_apply] at this
          have := congrArg σ.val hσy; rw [σ.apply_apply, h.1 x0 hx0E] at this
          exact hτx0_notE (this ▸ E.apply_mem_support hx0E)
        have hsub : insert (τ.val x0) bad ⊆ (τ.val * σ.val).support :=
          Finset.insert_subset_iff.mpr ⟨hτx0_supp, hbad_sub_supp σ h.1⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hτx0_notB, hbad_card, h4] at hle; omega
      rw [h_card, h_indE, h_sumE', h_sumEm]; ring
  · -- Case b ≥ 3: bad.card ≥ 6 -> 0 on both sides
    have hbad_ge6 : 6 ≤ bad.card := by omega
    have h_indE : indB E τ = 0 := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < bad.card by omega)
      simp [indB_apply, show ¬ subMatch E.val τ.val from fun h => (Finset.mem_filter.mp hx).2 (h x (Finset.mem_filter.mp hx).1)]
    have h_sumE' : ∑ E' ∈ Finset.univ.filter (fun E' : PartialMatch n r => partialFlipRel E E'), indB E' τ = 0 := by
      refine Finset.sum_eq_zero fun E' hE' => ?_
      have hrel := (Finset.mem_filter.mp hE').2
      have hnot : ¬ subMatch E'.val τ.val := fun hE'τ => by
        have hsub : bad ⊆ (E.val * E'.val).support := fun x hx => by
          have hx' := Finset.mem_filter.mp hx
          have hxE' : x ∈ E'.val.support := hrel.1.symm ▸ hx'.1
          rw [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, ← hE'τ x hxE']
          intro heq; apply hx'.2; have := congrArg E.val heq; rwa [E.apply_apply] at this
        have hle := Finset.card_le_card hsub; rw [hrel.2] at hle; omega
      simp [indB_apply, hnot]
    have h_sumEm : ∑ Em ∈ Finset.univ.filter (fun Em : PartialMatch n (r - 1) => subMatch Em.val E.val), indB Em τ = 0 := by
      refine Finset.sum_eq_zero fun Em hEm => ?_
      have hEm_sub := (Finset.mem_filter.mp hEm).2
      have hnot : ¬ subMatch Em.val τ.val := fun hEmτ => by
        have hdisj : Disjoint bad Em.val.support := Finset.disjoint_left.mpr fun x hxB hxEm =>
          (Finset.mem_filter.mp hxB).2 ((hEmτ x hxEm).trans (hEm_sub x hxEm).symm)
        have hle := Finset.card_le_card (Finset.union_subset
          (Finset.filter_subset (fun x => τ.val x ≠ E.val x) E.val.support) (subMatch_support_subset hEm_sub))
        have hle2 : bad.card + Em.val.support.card ≤ E.val.support.card := by
          rwa [Finset.card_union_of_disjoint hdisj] at hle
        rw [Em.prop.2, E.prop.2] at hle2; omega
      simp [indB_apply, hnot]
    have h_card : (Finset.univ.filter (fun σ : PM n => subMatch E.val σ.val ∧ pmRel (flipPart n hn) σ τ)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro σ hσ; have h := (Finset.mem_filter.mp hσ).2
      have h4 := (pmRel_flip_iff hn σ τ).mp h.2; rw [hsupp_comm σ] at h4
      have hle := Finset.card_le_card (hbad_sub_supp σ h.1); rw [h4] at hle; omega
    rw [h_card, h_indE, h_sumE', h_sumEm]; ring

/-- Exact `W_r` flip eigenvalue bound (`1 ≤ r ≤ n - 1`):
    every eigenvalue `λ` of `A_flip` on `W_r^{(n)}` satisfies `λ ≤ (n-r)(n-r-1) - r + r(r-1)`. -/
theorem L10_flip_W_layer_eig_upper {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1)
    {lam : ℝ} {f : PMVec n} (hf : f ∈ W_layer n r) (hf0 : f ≠ 0)
    (heig : A_op (flipPart n hn) f = lam • f) :
    lam ≤ (((n - r) * (n - r - 1) : ℕ) : ℝ) - (r : ℝ) + ((r * (r - 1) : ℕ) : ℝ) := by
  have hN_ne : N_op n r f ≠ 0 := by
    intro h0
    have hge : f ∈ W_ge n (r + 1) := mem_W_ge_succ_iff.mpr h0
    have hperp : inner ℝ f f = 0 := hge f hf.1
    rw [real_inner_self_eq_norm_sq] at hperp
    exact hf0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hperp))
  obtain ⟨E_ex, hE_ex⟩ : ∃ E : PartialMatch n r, N_op n r f E ≠ 0 := by
    by_contra hall; push Not at hall; apply hN_ne; ext E; exact hall E
  obtain ⟨E0, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (PartialMatch n r))
    (fun E => |N_op n r f E|) ⟨E_ex, Finset.mem_univ _⟩
  have hM_pos : 0 < |N_op n r f E0| := lt_of_lt_of_le (abs_pos.mpr hE_ex) (hmax E_ex (Finset.mem_univ _))
  have hinter : lam * N_op n r f E0 =
      ((((n - r) * (n - r - 1) : ℕ) : ℝ) - (r : ℝ)) * N_op n r f E0 +
      ∑ E' ∈ Finset.univ.filter (fun E' : PartialMatch n r => partialFlipRel E0 E'), N_op n r f E' := by
    have hN0 : N_op n (r - 1) f = 0 := by
      have hf' : f ∈ W_ge n ((r - 1) + 1) := by have := hf.2; rwa [Nat.sub_add_cancel hr1]
      exact mem_W_ge_succ_iff.mp hf'
    have hL : inner ℝ (indB E0) (A_op (flipPart n hn) f) = lam * N_op n r f E0 := by
      rw [heig, inner_smul_right, N_op_apply, inner_indB]
    have hR : inner ℝ (indB E0) (A_op (flipPart n hn) f) =
        inner ℝ (A_op (flipPart n hn) (indB E0)) f :=
      ((A_op_isSymmetric (flipPart n hn)) (indB E0) f).symm
    rw [hL] at hR
    rw [hR, L10_flip_indB hn hr1 hrn E0]
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, sum_inner]
    have hzero : ∑ Em ∈ Finset.univ.filter (fun Em : PartialMatch n (r - 1) => subMatch Em.val E0.val),
        inner ℝ (indB Em) f = 0 :=
      Finset.sum_eq_zero fun Em _ => by
        rw [inner_indB, ← N_op_apply, hN0]; rfl
    rw [hzero, add_zero, inner_indB, ← N_op_apply]
    congr 1
    exact Finset.sum_congr rfl fun E' _ => by rw [inner_indB, ← N_op_apply]
  -- Multiply by sign of N_op n r f E0
  have hsum_le : |∑ E' ∈ Finset.univ.filter (fun E' : PartialMatch n r => partialFlipRel E0 E'), N_op n r f E'| ≤
      ((r * (r - 1) : ℕ) : ℝ) * |N_op n r f E0| := by
    calc |∑ E' ∈ Finset.univ.filter (fun E' : PartialMatch n r => partialFlipRel E0 E'), N_op n r f E'|
        ≤ ∑ E' ∈ Finset.univ.filter (fun E' : PartialMatch n r => partialFlipRel E0 E'), |N_op n r f E'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _E' ∈ Finset.univ.filter (fun E' : PartialMatch n r => partialFlipRel E0 E'), |N_op n r f E0| :=
          Finset.sum_le_sum fun E' _ => hmax E' (Finset.mem_univ _)
      _ = ((r * (r - 1) : ℕ) : ℝ) * |N_op n r f E0| := by
          rw [Finset.sum_const, nsmul_eq_mul, card_partialFlipRel E0]
  rcases lt_or_gt_of_ne (abs_pos.mp hM_pos) with hneg | hpos
  · have habs : |N_op n r f E0| = -N_op n r f E0 := abs_of_neg hneg
    have hsum_ge : -(((r * (r - 1) : ℕ) : ℝ) * (-N_op n r f E0)) ≤
        ∑ E' ∈ Finset.univ.filter (fun E' : PartialMatch n r => partialFlipRel E0 E'), N_op n r f E' := by
      rw [← habs]; exact (abs_le.mp hsum_le).1
    have hmul : lam * (-N_op n r f E0) ≤
        ((((n - r) * (n - r - 1) : ℕ) : ℝ) - (r : ℝ) + ((r * (r - 1) : ℕ) : ℝ)) * (-N_op n r f E0) := by
      nlinarith
    exact le_of_mul_le_mul_right hmul (by linarith)
  · have habs : |N_op n r f E0| = N_op n r f E0 := abs_of_pos hpos
    have hsum_ub : ∑ E' ∈ Finset.univ.filter (fun E' : PartialMatch n r => partialFlipRel E0 E'), N_op n r f E' ≤
        ((r * (r - 1) : ℕ) : ℝ) * N_op n r f E0 := by
      rw [← habs]; exact (abs_le.mp hsum_le).2
    have hmul : lam * N_op n r f E0 ≤
        ((((n - r) * (n - r - 1) : ℕ) : ℝ) - (r : ℝ) + ((r * (r - 1) : ℕ) : ℝ)) * N_op n r f E0 := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hpos

/-- **`Lemma L10` (Layer Flip Spectral Gap):**
    For `2 ≤ n`, `1 ≤ r ≤ n - 1`, and `f ∈ W_layer n r`,
    `r * (2n - 2r + 1) * ‖f‖² ≤ ⟪f, L_flip f⟫`. -/
theorem L10_flip_W_layer_gap {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1)
    {f : PMVec n} (hf : f ∈ W_layer n r) :
    (r : ℝ) * (2 * (n : ℝ) - 2 * (r : ℝ) + 1) * ‖f‖ ^ 2 ≤ inner ℝ f (L_flip n hn f) := by
  have hinv : ∀ u ∈ W_layer n r, A_op (flipPart n hn) u ∈ W_layer n r :=
    fun _ hu => A_op_mapsTo_W_layer (by omega) (flipPart n hn) hu
  let T := (A_op (flipPart n hn)).restrict hinv
  have hTsym : T.IsSymmetric := isSymmetric_restrict (A_op_isSymmetric (flipPart n hn)) hinv
  have hbnd := isSymmetric_rayleigh_bounds_of_eigenvectors hTsym
    (a := -(1 / 2 : ℝ) * (valency n (flipPart n hn) : ℝ))
    (b := (((n - r) * (n - r - 1) : ℕ) : ℝ) - (r : ℝ) + ((r * (r - 1) : ℕ) : ℝ))
    (fun μ v hv0 heig => by
      have hv0' : v.val ≠ 0 := fun h => hv0 (Subtype.ext h)
      have heig' : A_op (flipPart n hn) v.val = μ • v.val := congrArg Subtype.val heig
      have hup := L10_flip_W_layer_eig_upper hn hr1 hrn v.prop hv0' heig'
      have hlo : -(1 / 2 : ℝ) * (valency n (flipPart n hn) : ℝ) ≤ μ := by
        have hlb := A_flip_K3_lower_bound hn v.val
        rw [heig', inner_smul_right, real_inner_self_eq_norm_sq] at hlb
        exact le_of_mul_le_mul_right hlb (sq_pos_of_pos (norm_pos_iff.mpr hv0'))
      exact ⟨hlo, hup⟩)
    ⟨f, hf⟩
  have hA : inner ℝ f (A_op (flipPart n hn) f) ≤
      ((((n - r) * (n - r - 1) : ℕ) : ℝ) - (r : ℝ) + ((r * (r - 1) : ℕ) : ℝ)) * ‖f‖ ^ 2 := hbnd.2
  have hL : inner ℝ f (L_flip n hn f) =
      (valency n (flipPart n hn) : ℝ) * ‖f‖ ^ 2 - inner ℝ f (A_op (flipPart n hn) f) := by
    simp only [L_flip, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
               inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hv : (valency n (flipPart n hn) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [valency_flipPart hn]; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hsub_id : (n : ℝ) * ((n : ℝ) - 1) -
      ((((n - r) * (n - r - 1) : ℕ) : ℝ) - (r : ℝ) + ((r * (r - 1) : ℕ) : ℝ)) =
      (r : ℝ) * (2 * (n : ℝ) - 2 * (r : ℝ) + 1) := by
    have h1 : 1 ≤ n - r := by omega
    have h2 : r ≤ n := by omega
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub hr1]; ring
  rw [hL, hv]; nlinarith

/-- Helper: splitting `W_ge n r = W_layer n r ⊕ W_ge n (r + 1)` for a lower bound on `L_flip`. -/
lemma W_ge_split_L_flip_lower {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n) (a : ℝ)
    (hlayer : ∀ u ∈ W_layer n r, a * ‖u‖ ^ 2 ≤ inner ℝ u (L_flip n hn u))
    (htail : ∀ w ∈ W_ge n (r + 1), a * ‖w‖ ^ 2 ≤ inner ℝ w (L_flip n hn w))
    {f : PMVec n} (hf : f ∈ W_ge n r) :
    a * ‖f‖ ^ 2 ≤ inner ℝ f (L_flip n hn f) := by
  have hsplit := Submodule.mem_sup.mp (by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := W_le n r)]; trivial : f ∈ W_le n r ⊔ (W_le n r)ᗮ)
  obtain ⟨u, hu_le, w, hw_ge, hsum⟩ := hsplit
  have hw_ge' : w ∈ W_ge n (r + 1) := hw_ge
  have hu_ge : u ∈ W_ge n r := by
    have hfw : w ∈ W_ge n r := W_ge_anti (by omega) (by omega) hw_ge'
    have hu_eq : u = f - w := by rw [← hsum]; abel
    rw [hu_eq]; exact Submodule.sub_mem _ hf hfw
  have hu_layer : u ∈ W_layer n r := ⟨hu_le, hu_ge⟩
  have hL_sym : (L_flip n hn).IsSymmetric := by
    intro x y
    simp only [L_flip, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
               inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [A_op_isSymmetric (flipPart n hn) x y]
  have hLw_perp : inner ℝ u (L_flip n hn w) = 0 := by
    have hLu : L_flip n hn u ∈ W_le n r := by
      simp only [L_flip, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hu_le) (A_op_mapsTo_W_le hr (flipPart n hn) hu_le)
    rw [← hL_sym u w]; exact hw_ge (L_flip n hn u) hLu
  have huw_perp : inner ℝ u w = 0 := hw_ge u hu_le
  have hwu_perp : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw_perp
  have hLw_u_perp : inner ℝ w (L_flip n hn u) = 0 := by rw [real_inner_comm, hL_sym u w]; exact hLw_perp
  have hnorm : ‖f‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [← hsum, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        huw_perp, hwu_perp, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hquad : inner ℝ f (L_flip n hn f) = inner ℝ u (L_flip n hn u) + inner ℝ w (L_flip n hn w) := by
    rw [← hsum, map_add, inner_add_left, inner_add_right, inner_add_right,
        hLw_perp, hLw_u_perp]
    ring
  rw [hnorm, hquad]; linarith [hlayer u hu_layer, htail w hw_ge]

/-- **`Lemma L10` (Uniform `W_{≥4}` Flip Spectral Gap, `∀ n ≥ 7`):**
    For all `n ≥ 7` and `f ∈ W_ge n 4`, `4 * (2n - 7) * ‖f‖² ≤ ⟪f, L_flip f⟫`. -/
theorem L10_flip_gap_W_ge_4 {n : ℕ} (hn : 7 ≤ n) {f : PMVec n} (hf : f ∈ W_ge n 4) :
    4 * (2 * (n : ℝ) - 7) * ‖f‖ ^ 2 ≤ inner ℝ f (L_flip n (by omega) f) := by
  have hdesc : ∀ k : ℕ, 4 ≤ k → k ≤ n - 3 → ∀ g ∈ W_ge n k,
      4 * (2 * (n : ℝ) - 7) * ‖g‖ ^ 2 ≤ inner ℝ g (L_flip n (by omega) g) := by
    intro k hk4 hkn
    obtain ⟨d, rfl⟩ : ∃ d, k = (n - 3) - d := ⟨(n - 3) - k, by omega⟩
    induction d with
    | zero =>
      simp only [Nat.sub_zero]
      intro g hg
      have htop := L10_flip_gap_W_ge_top (by omega) hg
      have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hcmp : 4 * (2 * (n : ℝ) - 7) ≤ (7 / 6 : ℝ) * (n : ℝ) * ((n : ℝ) - 3) := by nlinarith
      nlinarith [sq_nonneg ‖g‖]
    | succ d ih =>
      intro g hg
      have hle : (n - 3) - (d + 1) ≤ n - 4 := by omega
      have hge4 : 4 ≤ (n - 3) - (d + 1) := hk4
      have hnext : (n - 3) - (d + 1) + 1 = (n - 3) - d := by omega
      refine W_ge_split_L_flip_lower (by omega) (by omega) (4 * (2 * (n : ℝ) - 7))
        (fun u hu => ?_)
        (fun w hw => ih (by omega) (by omega) w (hnext ▸ hw)) hg
      have hlay := L10_flip_W_layer_gap (by omega) (by omega) (by omega) hu
      set r := (n - 3) - (d + 1)
      have hr4R : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hge4
      have hrnR : (r : ℝ) ≤ (n : ℝ) - 4 := by
        have : r + 4 ≤ n := by omega
        have hc : (r : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have hcmp : 4 * (2 * (n : ℝ) - 7) ≤ (r : ℝ) * (2 * (n : ℝ) - 2 * (r : ℝ) + 1) := by nlinarith
      nlinarith [sq_nonneg ‖u‖]
  exact hdesc 4 (le_refl 4) (by omega) f hf

/-- **`Lemma L10` (`n = 6` `W_{≥3}` Flip Spectral Gap):**
    For all `f ∈ W_ge 6 3`, `20 * ‖f‖² ≤ ⟪f, L_flip f⟫`. -/
theorem L10_flip_gap_W_ge_3_n6 {f : PMVec 6} (hf : f ∈ W_ge 6 3) :
    20 * ‖f‖ ^ 2 ≤ inner ℝ f (L_flip 6 (by omega) f) := by
  refine W_ge_split_L_flip_lower (by omega) (by omega) 20 ?_ ?_ hf
  · intro u hu
    have h := L10_flip_W_layer_gap (n := 6) (r := 3) (by omega) (by omega) (by omega) hu
    norm_num at h; nlinarith [sq_nonneg ‖u‖]
  · intro w hw
    refine W_ge_split_L_flip_lower (by omega) (by omega) 20 ?_ ?_ hw
    · intro u hu
      have h := L10_flip_W_layer_gap (n := 6) (r := 4) (by omega) (by omega) (by omega) hu
      norm_num at h; exact h
    · intro z hz
      have hA := L6_alternating_layer 6 (flipPart 6 (by omega)) z hz
      have hv : valency 6 (flipPart 6 (by omega)) = 30 := by rw [valency_flipPart]
      have hpc : (flipPart 6 (by omega)).parts.card = 5 := by
        change (2 ::ₘ Multiset.replicate (6 - 2) 1).card = 5; simp
      rw [hv, hpc] at hA
      have hL : inner ℝ z (L_flip 6 (by omega) z) =
          (30 : ℝ) * ‖z‖ ^ 2 - inner ℝ z (A_op (flipPart 6 (by omega)) z) := by
        simp only [L_flip, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
                   inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        rw [hv]; simp only [Nat.cast_ofNat]
      have hcoeff : ((30 : ℕ) : ℝ) * (-1 / 2 : ℝ) ^ (6 - 5) = -(15 : ℝ) := by norm_num
      have hsq : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
      rw [hL, hA, hcoeff, inner_smul_right, real_inner_self_eq_norm_sq]
      linarith

/-! ### 4. `Lemma L11` (Part 1): Johnson Harmonics, Orthogonality, and Up-Operator Norms -/

/-- `k`-element subsets of `Fin (2 * n)`. -/
abbrev SubK (n k : ℕ) := { X : Finset (Fin (2 * n)) // X.card = k }

/-- Real Euclidean space indexed by `k`-element subsets of `Fin (2 * n)`. -/
abbrev JVec (n k : ℕ) := EuclideanSpace ℝ (SubK n k)

lemma inner_JVec {n k : ℕ} (f g : JVec n k) :
    inner ℝ f g = ∑ X : SubK n k, f X * g X := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun _ _ => by simp [mul_comm]

lemma norm_sq_JVec {n k : ℕ} (f : JVec n k) :
    ‖f‖ ^ 2 = ∑ X : SubK n k, (f X) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_JVec]; refine Finset.sum_congr rfl fun _ _ => by ring

/-- Johnson down-operator `D_k : JVec n (k + 1) →ₗ[ℝ] JVec n k`. -/
def jDown (n k : ℕ) : JVec n (k + 1) →ₗ[ℝ] JVec n k where
  toFun h := WithLp.toLp 2 fun Y => ∑ X : SubK n (k + 1), if Y.1 ⊆ X.1 then h X else 0
  map_add' f g := by ext Y; simp [Finset.sum_add_distrib, ite_add_zero]
  map_smul' c f := by ext Y; simp [Finset.mul_sum, mul_ite]

/-- Johnson up-operator `U_{k → s} : JVec n k →ₗ[ℝ] JVec n s`. -/
def jUp (n k s : ℕ) : JVec n k →ₗ[ℝ] JVec n s where
  toFun h := WithLp.toLp 2 fun S => ∑ X : SubK n k, if X.1 ⊆ S.1 then h X else 0
  map_add' f g := by ext S; simp [Finset.sum_add_distrib, ite_add_zero]
  map_smul' c f := by ext S; simp [Finset.mul_sum, mul_ite]

/-- Johnson harmonic subspace `H_k = ker D_k` (`H_0 = ⊤`). -/
def jHarm (n : ℕ) : (k : ℕ) → Submodule ℝ (JVec n k)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (jDown n k)

lemma inner_jDown_eq_jUp {n k : ℕ} (v : JVec n (k + 1)) (w : JVec n k) :
    inner ℝ (jDown n k v) w = inner ℝ v (jUp n k (k + 1) w) := by
  simp only [inner_JVec, jDown, jUp, LinearMap.coe_mk, AddHom.coe_mk]
  change ∑ Y : SubK n k, (∑ X : SubK n (k + 1), if Y.1 ⊆ X.1 then v X else 0) * w Y =
         ∑ X : SubK n (k + 1), v X * ∑ Y : SubK n k, if Y.1 ⊆ X.1 then w Y else 0
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => by split_ifs <;> ring

lemma jUp_self {n : ℕ} (v : JVec n 0) : jUp n 0 0 v = v := by
  ext S
  change (∑ X : SubK n 0, if X.1 ⊆ S.1 then v X else 0) = v S
  have huniq : ∀ X : SubK n 0, X = S := fun X => Subtype.ext (by
    rw [Finset.card_eq_zero.mp X.2, Finset.card_eq_zero.mp S.2])
  rw [Finset.sum_eq_single S]
  · simp
  · intro X _ hne; exact absurd (huniq X) hne
  · intro h; exact absurd (Finset.mem_univ S) h

lemma card_superset_subK {n s : ℕ} (U : Finset (Fin (2 * n))) :
    (Finset.univ.filter (fun S : SubK n s => U ⊆ S.1)).card =
      if U.card ≤ s then Nat.choose (2 * n - U.card) (s - U.card) else 0 := by
  by_cases hle : U.card ≤ s
  · rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
    have hbij : (Finset.univ.filter (fun S : SubK n s => U ⊆ S.1)).card =
        ((Uᶜ : Finset (Fin (2 * n))).powersetCard (s - U.card)).card := by
      refine Finset.card_bij (fun S _ => S.1 \ U)
        (fun S hS => by
          have hsub : U ⊆ S.1 := (Finset.mem_filter.mp hS).2
          rw [Finset.mem_powersetCard]
          refine ⟨fun x hx => by rw [Finset.mem_compl]; exact (Finset.mem_sdiff.mp hx).2, ?_⟩
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, S.2])
        (fun a ha b hb h => by
          apply Subtype.ext
          have haU : U ⊆ a.1 := (Finset.mem_filter.mp ha).2
          have hbU : U ⊆ b.1 := (Finset.mem_filter.mp hb).2
          calc a.1 = (a.1 \ U) ∪ U := (Finset.sdiff_union_of_subset haU).symm
            _ = (b.1 \ U) ∪ U := by rw [h]
            _ = b.1 := Finset.sdiff_union_of_subset hbU)
        (fun T hT => by
          rw [Finset.mem_powersetCard] at hT
          have hdisj : Disjoint T U := Finset.disjoint_left.mpr fun x hxT hxU =>
            (Finset.mem_compl.mp (hT.1 hxT)) hxU
          have hcard : (T ∪ U).card = s := by
            rw [Finset.card_union_of_disjoint hdisj, hT.2]; omega
          refine ⟨⟨T ∪ U, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩, ?_⟩
          exact Finset.union_sdiff_cancel_right hdisj)
    rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hle), Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS
    have := Finset.card_le_card (Finset.mem_filter.mp hS).2
    rw [S.2] at this; omega

lemma jUp_comp_step {n k s : ℕ} (_hks : k ≤ s) (h : JVec n k) :
    jUp n s (s + 1) (jUp n k s h) = ((s + 1 - k : ℕ) : ℝ) • jUp n k (s + 1) h := by
  ext S
  change (∑ T : SubK n s, if T.1 ⊆ S.1 then ∑ X : SubK n k, if X.1 ⊆ T.1 then h X else 0 else 0) =
         ((s + 1 - k : ℕ) : ℝ) * ∑ X : SubK n k, if X.1 ⊆ S.1 then h X else 0
  have h1 : ∀ T : SubK n s,
      (if T.1 ⊆ S.1 then ∑ X : SubK n k, if X.1 ⊆ T.1 then h X else 0 else 0) =
      ∑ X : SubK n k, if X.1 ⊆ T.1 ∧ T.1 ⊆ S.1 then h X else 0 := fun T => by
    by_cases hT : T.1 ⊆ S.1
    · simp only [hT, and_true, ↓reduceIte]
    · simp only [hT, and_false, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases hXS : X.1 ⊆ S.1
  · simp only [hXS, ↓reduceIte]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hbij : (Finset.univ.filter (fun T : SubK n s => X.1 ⊆ T.1 ∧ T.1 ⊆ S.1)).card = (S.1 \ X.1).card := by
      refine Finset.card_bij (fun T hT => ?_)
        (fun T hT => ?_) (fun a ha b hb h => ?_) (fun x hx => ?_)
      · -- Map T to the unique element of S \ T
        have hsub : T.1 ⊆ S.1 := (Finset.mem_filter.mp hT).2.2
        have hcard1 : (S.1 \ T.1).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, S.2, T.2]; omega
        exact (Finset.card_eq_one.mp hcard1).choose
      · have hsub : T.1 ⊆ S.1 := (Finset.mem_filter.mp hT).2.2
        have hXsub : X.1 ⊆ T.1 := (Finset.mem_filter.mp hT).2.1
        have hcard1 : (S.1 \ T.1).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, S.2, T.2]; omega
        set z := (Finset.card_eq_one.mp hcard1).choose
        have hsing : S.1 \ T.1 = {z} := (Finset.card_eq_one.mp hcard1).choose_spec
        have hmem : z ∈ S.1 \ T.1 := hsing ▸ Finset.mem_singleton_self z
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hmem).1, fun hxX => (Finset.mem_sdiff.mp hmem).2 (hXsub hxX)⟩
      · have haS : a.1 ⊆ S.1 := (Finset.mem_filter.mp ha).2.2
        have hbS : b.1 ⊆ S.1 := (Finset.mem_filter.mp hb).2.2
        have ha1 : (S.1 \ a.1).card = 1 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr haS, S.2, a.2]; omega
        have hb1 : (S.1 \ b.1).card = 1 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hbS, S.2, b.2]; omega
        have hsdiff : S.1 \ a.1 = S.1 \ b.1 := by
          rw [(Finset.card_eq_one.mp ha1).choose_spec, (Finset.card_eq_one.mp hb1).choose_spec, h]
        apply Subtype.ext
        calc a.1 = S.1 \ (S.1 \ a.1) := (Finset.sdiff_sdiff_eq_self haS).symm
          _ = S.1 \ (S.1 \ b.1) := by rw [hsdiff]
          _ = b.1 := Finset.sdiff_sdiff_eq_self hbS
      · have hxS : x ∈ S.1 := (Finset.mem_sdiff.mp hx).1
        have hxX : x ∉ X.1 := (Finset.mem_sdiff.mp hx).2
        have hcardT : (S.1.erase x).card = s := by rw [Finset.card_erase_of_mem hxS, S.2]; omega
        refine ⟨⟨S.1.erase x, hcardT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun y hy => Finset.mem_erase.mpr ⟨fun h => hxX (h ▸ hy), hXS hy⟩, Finset.erase_subset x S.1⟩, ?_⟩
        have hcard1 : (S.1 \ S.1.erase x).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.erase_subset x S.1), S.2, hcardT]; omega
        set z := (Finset.card_eq_one.mp hcard1).choose
        have hsing : S.1 \ S.1.erase x = {z} := (Finset.card_eq_one.mp hcard1).choose_spec
        have hmem : z ∈ S.1 \ S.1.erase x := hsing ▸ Finset.mem_singleton_self z
        have hnot_er := (Finset.mem_sdiff.mp hmem).2
        by_contra hne
        exact hnot_er (Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hmem).1⟩)
    rw [hbij, Finset.card_sdiff, Finset.inter_eq_left.mpr hXS, S.2, X.2]
  · simp only [hXS, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun T _ => ?_
    have hnot : ¬ (X.1 ⊆ T.1 ∧ T.1 ⊆ S.1) := fun hc => hXS (hc.1.trans hc.2)
    simp only [hnot, ↓reduceIte]

/-- Johnson harmonic spanning decomposition of `JVec n s`:
    every `v : JVec n s` is a sum `∑ k : Fin (s + 1), jUp n k s (h k)` with `h k ∈ jHarm n k`. -/
theorem jVec_harmonic_decomp (n : ℕ) :
    ∀ (s : ℕ) (v : JVec n s),
      ∃ h : ∀ k : Fin (s + 1), JVec n k.1,
        (∀ k : Fin (s + 1), h k ∈ jHarm n k.1) ∧
        v = ∑ k : Fin (s + 1), jUp n k.1 s (h k) := by
  intro s
  induction s with
  | zero =>
    intro v
    refine ⟨fun k => (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp k.2)).symm ▸ v, fun k => ?_, ?_⟩
    · rcases k with ⟨kv, hkv⟩
      have h0 : kv = 0 := by omega
      subst h0; trivial
    · rw [Fin.sum_univ_one]; exact (jUp_self v).symm
  | succ s ih =>
    intro v
    have horth : (LinearMap.range (jUp n s (s + 1)))ᗮ = LinearMap.ker (jDown n s) := by
      ext x
      simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker, forall_exists_index,
                 forall_apply_eq_imp_iff]
      constructor
      · intro h
        have h0 : inner ℝ (jDown n s x) (jDown n s x) = 0 := by
          rw [inner_jDown_eq_jUp, real_inner_comm]; exact h (jDown n s x)
        rw [real_inner_self_eq_norm_sq] at h0
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      · intro h w
        rw [real_inner_comm, ← inner_jDown_eq_jUp, h, inner_zero_left]
    have hmem : v ∈ LinearMap.range (jUp n s (s + 1)) ⊔ (LinearMap.range (jUp n s (s + 1)))ᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    obtain ⟨v_up, hv_up, v_h, hv_h, hsum⟩ := Submodule.mem_sup.mp hmem
    rw [horth] at hv_h
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv_up
    obtain ⟨h0, hh0, hw⟩ := ih w
    let h : ∀ k : Fin (s + 2), JVec n k.1 := fun k =>
      if hk : k.1 ≤ s then
        (((s + 1 - k.1 : ℕ) : ℝ) • h0 ⟨k.1, by omega⟩)
      else
        (show s + 1 = k.1 by omega) ▸ v_h
    refine ⟨h, fun k => ?_, ?_⟩
    · dsimp only [h]
      by_cases hk : k.1 ≤ s
      · simp only [hk, ↓reduceDIte]
        exact Submodule.smul_mem _ _ (hh0 ⟨k.1, by omega⟩)
      · simp only [hk, ↓reduceDIte]
        rcases k with ⟨kv, hkv⟩
        dsimp only at hk ⊢
        have hEq : s + 1 = kv := by omega
        subst hEq; exact hv_h
    · rw [Fin.sum_univ_castSucc]
      have hlast : jUp n (Fin.last (s + 1)).1 (s + 1) (h (Fin.last (s + 1))) = v_h := by
        have hnot : ¬ (s + 1 ≤ s) := by omega
        have hval : h (Fin.last (s + 1)) = v_h := by
          dsimp only [h, Fin.last]; simp only [hnot, ↓reduceDIte]
        rw [hval]
        ext S; change (∑ X : SubK n (s + 1), if X.1 ⊆ S.1 then v_h X else 0) = v_h S
        rw [Finset.sum_eq_single S]
        · simp
        · intro X _ hne
          have hnotS : ¬ (X.1 ⊆ S.1) := fun hsub => hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [X.2, S.2])))
          simp only [hnotS, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ S) h
      have hinit : ∑ k : Fin (s + 1), jUp n k.castSucc.1 (s + 1) (h k.castSucc) = jUp n s (s + 1) w := by
        rw [hw, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : k.castSucc.1 ≤ s := Nat.le_of_lt_succ k.2
        have hval : h k.castSucc = ((s + 1 - k.1 : ℕ) : ℝ) • h0 k := by
          dsimp only [h]; simp only [hk, ↓reduceDIte]; rfl
        rw [hval, map_smul]
        change ((s + 1 - k.1 : ℕ) : ℝ) • jUp n k.1 (s + 1) (h0 k) =
          jUp n s (s + 1) (jUp n k.1 s (h0 k))
        exact (jUp_comp_step (Nat.le_of_lt_succ k.2) (h0 k)).symm
      rw [hinit, hlast, hsum]

/-- Intersection-size slice sum `F_inter h A t = ∑_{|X ∩ A| = t} h(X)`. -/
def F_inter {n m : ℕ} (h : JVec n m) (A : Finset (Fin (2 * n))) (t : ℕ) : ℝ :=
  ∑ X : SubK n m, if (X.1 ∩ A).card = t then h X else 0

/-- 3-line Johnson harmonic intersection recurrence:
    `(k + 1 - t) * F_inter h A t + (t + 1) * F_inter h A (t + 1) = 0` for `h ∈ jHarm n (k + 1)`. -/
lemma jHarm_inter_rec {n k : ℕ} {h : JVec n (k + 1)} (hh : h ∈ jHarm n (k + 1))
    (A : Finset (Fin (2 * n))) (t : ℕ) :
    ((k + 1 - t : ℕ) : ℝ) * F_inter h A t + ((t + 1 : ℕ) : ℝ) * F_inter h A (t + 1) = 0 := by
  have hD0 : ∀ Y : SubK n k, (∑ X : SubK n (k + 1), if Y.1 ⊆ X.1 then h X else 0) = 0 := fun Y => by
    have hker : jDown n k h = 0 := LinearMap.mem_ker.mp hh
    have := congrArg (fun v : JVec n k => v Y) hker
    simpa [jDown] using this
  have hsum0 : (∑ Y : SubK n k, if (Y.1 ∩ A).card = t then
      (∑ X : SubK n (k + 1), if Y.1 ⊆ X.1 then h X else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun Y _ => by rw [hD0 Y]; simp
  have hswap : (∑ Y : SubK n k, if (Y.1 ∩ A).card = t then
      (∑ X : SubK n (k + 1), if Y.1 ⊆ X.1 then h X else 0) else 0) =
      ∑ X : SubK n (k + 1), h X *
        ((Finset.univ.filter (fun Y : SubK n k => Y.1 ⊆ X.1 ∧ (Y.1 ∩ A).card = t)).card : ℝ) := by
    have h1 : ∀ Y : SubK n k,
        (if (Y.1 ∩ A).card = t then ∑ X : SubK n (k + 1), if Y.1 ⊆ X.1 then h X else 0 else 0) =
        ∑ X : SubK n (k + 1), if Y.1 ⊆ X.1 ∧ (Y.1 ∩ A).card = t then h X else 0 := fun Y => by
      by_cases hY : (Y.1 ∩ A).card = t
      · simp only [hY, and_true, ↓reduceIte]
      · simp only [hY, and_false, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcnt : ∀ X : SubK n (k + 1),
      (Finset.univ.filter (fun Y : SubK n k => Y.1 ⊆ X.1 ∧ (Y.1 ∩ A).card = t)).card =
      (if (X.1 ∩ A).card = t then k + 1 - t else 0) +
      (if (X.1 ∩ A).card = t + 1 then t + 1 else 0) := by
    intro X
    have hbij : (Finset.univ.filter (fun Y : SubK n k => Y.1 ⊆ X.1 ∧ (Y.1 ∩ A).card = t)).card =
        (X.1.filter (fun x => ((X.1.erase x) ∩ A).card = t)).card := by
      refine Finset.card_bij (fun Y hY => (Finset.card_eq_one.mp (by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hY).2.1, X.2, Y.2]; omega)).choose)
        (fun Y hY => by
          have hsub : Y.1 ⊆ X.1 := (Finset.mem_filter.mp hY).2.1
          have hcard1 : (X.1 \ Y.1).card = 1 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, X.2, Y.2]; omega
          set x := (Finset.card_eq_one.mp hcard1).choose
          have hsing : X.1 \ Y.1 = {x} := (Finset.card_eq_one.mp hcard1).choose_spec
          have hxX : x ∈ X.1 := (Finset.mem_sdiff.mp (hsing ▸ Finset.mem_singleton_self x)).1
          have hYeq : X.1.erase x = Y.1 := by
            calc X.1.erase x = X.1 \ {x} := (Finset.sdiff_singleton_eq_erase x X.1).symm
              _ = X.1 \ (X.1 \ Y.1) := by rw [hsing]
              _ = Y.1 := Finset.sdiff_sdiff_eq_self hsub
          exact Finset.mem_filter.mpr ⟨hxX, by rw [hYeq]; exact (Finset.mem_filter.mp hY).2.2⟩)
        (fun a ha b hb h => by
          have haS : a.1 ⊆ X.1 := (Finset.mem_filter.mp ha).2.1
          have hbS : b.1 ⊆ X.1 := (Finset.mem_filter.mp hb).2.1
          have ha1 : (X.1 \ a.1).card = 1 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr haS, X.2, a.2]; omega
          have hb1 : (X.1 \ b.1).card = 1 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hbS, X.2, b.2]; omega
          have hsdiff : X.1 \ a.1 = X.1 \ b.1 := by
            rw [(Finset.card_eq_one.mp ha1).choose_spec, (Finset.card_eq_one.mp hb1).choose_spec, h]
          apply Subtype.ext
          calc a.1 = X.1 \ (X.1 \ a.1) := (Finset.sdiff_sdiff_eq_self haS).symm
            _ = X.1 \ (X.1 \ b.1) := by rw [hsdiff]
            _ = b.1 := Finset.sdiff_sdiff_eq_self hbS)
        (fun x hx => by
          have hxX : x ∈ X.1 := (Finset.mem_filter.mp hx).1
          have hcardY : (X.1.erase x).card = k := by rw [Finset.card_erase_of_mem hxX, X.2]; omega
          refine ⟨⟨X.1.erase x, hcardY⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_subset x X.1,
            (Finset.mem_filter.mp hx).2⟩, ?_⟩
          have hcard1 : (X.1 \ X.1.erase x).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.erase_subset x X.1), X.2, hcardY]; omega
          set z := (Finset.card_eq_one.mp hcard1).choose
          have hsing : X.1 \ X.1.erase x = {z} := (Finset.card_eq_one.mp hcard1).choose_spec
          have hmem : z ∈ X.1 \ X.1.erase x := hsing ▸ Finset.mem_singleton_self z
          by_contra hne
          exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hmem).1⟩))
    rw [hbij]
    have herase : ∀ x ∈ X.1, ((X.1.erase x) ∩ A).card =
        if x ∈ A then (X.1 ∩ A).card - 1 else (X.1 ∩ A).card := fun x hx => by
      by_cases hxA : x ∈ A
      · simp only [hxA, ↓reduceIte]
        have heq : (X.1.erase x) ∩ A = (X.1 ∩ A).erase x := by ext y; simp
        rw [heq, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hx, hxA⟩)]
      · simp only [hxA, ↓reduceIte]
        have heq : (X.1.erase x) ∩ A = X.1 ∩ A := by
          ext y; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hyX⟩, hyA⟩ => ⟨hyX, hyA⟩, fun ⟨hyX, hyA⟩ => ⟨⟨fun h => hxA (h ▸ hyA), hyX⟩, hyA⟩⟩
        rw [heq]
    by_cases ht0 : (X.1 ∩ A).card = t
    · have ht1 : (X.1 ∩ A).card ≠ t + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h => absurd ht0 h), ite_eq_right_iff.mpr (fun h => absurd h ht1), add_zero]
      have hfilt : X.1.filter (fun x => ((X.1.erase x) ∩ A).card = t) = X.1 \ A := by
        ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hxX, hct⟩
          refine ⟨hxX, fun hxA => ?_⟩
          rw [herase x hxX, ite_eq_left_iff.mpr (fun h => absurd hxA h), ht0] at hct
          have hpos : 1 ≤ (X.1 ∩ A).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxX, hxA⟩⟩
          omega
        · rintro ⟨hxX, hxA⟩; exact ⟨hxX, by rw [herase x hxX, ite_eq_right_iff.mpr (fun h => absurd h hxA), ht0]⟩
      rw [hfilt, Finset.card_sdiff, Finset.inter_comm, ht0, X.2]
    · by_cases ht1 : (X.1 ∩ A).card = t + 1
      · rw [ite_eq_right_iff.mpr (fun h => absurd h ht0), ite_eq_left_iff.mpr (fun h => absurd ht1 h), zero_add]
        have hfilt : X.1.filter (fun x => ((X.1.erase x) ∩ A).card = t) = X.1 ∩ A := by
          ext x; simp only [Finset.mem_filter, Finset.mem_inter]
          constructor
          · rintro ⟨hxX, hct⟩
            refine ⟨hxX, ?_⟩
            by_contra hxA; rw [herase x hxX, ite_eq_right_iff.mpr (fun h => absurd h hxA), ht1] at hct; omega
          · rintro ⟨hxX, hxA⟩; exact ⟨hxX, by rw [herase x hxX, ite_eq_left_iff.mpr (fun h => absurd hxA h), ht1]; omega⟩
        rw [hfilt, ht1]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h ht0), ite_eq_right_iff.mpr (fun h => absurd h ht1), add_zero]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; have hx1 := Finset.mem_filter.mp hx
        rw [herase x hx1.1] at hx1
        by_cases hxA : x ∈ A
        · rw [ite_eq_left_iff.mpr (fun h => absurd hxA h)] at hx1
          have hpos : 1 ≤ (X.1 ∩ A).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx1.1, hxA⟩⟩
          omega
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hxA)] at hx1; exact ht0 hx1.2
  rw [hswap] at hsum0
  simp_rw [hcnt] at hsum0
  have hsplit : ∑ X : SubK n (k + 1), h X *
      (((if (X.1 ∩ A).card = t then k + 1 - t else 0) + (if (X.1 ∩ A).card = t + 1 then t + 1 else 0) : ℕ) : ℝ) =
      ((k + 1 - t : ℕ) : ℝ) * F_inter h A t + ((t + 1 : ℕ) : ℝ) * F_inter h A (t + 1) := by
    unfold F_inter
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    push_cast
    by_cases h1 : (X.1 ∩ A).card = t <;> by_cases h2 : (X.1 ∩ A).card = t + 1 <;>
      simp [h1, h2] <;> ring
  linarith

/-- Johnson intersection vanishing: for `h ∈ jHarm n m` and `|A| < m`, `F_inter h A t = 0` for all `t`. -/
lemma jHarm_inter_eq_zero_of_lt {n m : ℕ} {h : JVec n m} (hh : h ∈ jHarm n m)
    {A : Finset (Fin (2 * n))} (hA : A.card < m) :
    ∀ t : ℕ, F_inter h A t = 0 := by
  cases m with
  | zero => omega
  | succ k =>
    intro t
    by_cases ht : A.card < t
    · unfold F_inter; refine Finset.sum_eq_zero fun X _ => ?_
      have hle : (X.1 ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
      have hne : (X.1 ∩ A).card ≠ t := by omega
      simp only [hne, ↓reduceIte]
    · obtain ⟨d, rfl⟩ : ∃ d, t = A.card - d := ⟨A.card - t, by omega⟩
      induction d with
      | zero =>
        simp only [Nat.sub_zero]
        have hrec := jHarm_inter_rec hh A A.card
        have hnext : F_inter h A (A.card + 1) = 0 := by
          unfold F_inter; refine Finset.sum_eq_zero fun X _ => ?_
          have hle : (X.1 ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
          have hne : (X.1 ∩ A).card ≠ A.card + 1 := by omega
          simp only [hne, ↓reduceIte]
        rw [hnext, mul_zero, add_zero] at hrec
        have hpos : ((k + 1 - A.card : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show k + 1 - A.card ≠ 0 by omega)
        exact (mul_eq_zero.mp hrec).resolve_left hpos
      | succ d ih =>
        by_cases hd : A.card ≤ d
        · have heq : A.card - (d + 1) = A.card - d := by omega
          rw [heq]; exact ih (by omega)
        · have hrec := jHarm_inter_rec hh A (A.card - (d + 1))
          have hsucc : A.card - (d + 1) + 1 = A.card - d := by omega
          rw [hsucc, ih (by omega), mul_zero, add_zero] at hrec
          have hpos : ((k + 1 - (A.card - (d + 1)) : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (show k + 1 - (A.card - (d + 1)) ≠ 0 by omega)
          exact (mul_eq_zero.mp hrec).resolve_left hpos

/-- Johnson harmonic distance-`d` eigenvalue formula: for `h ∈ jHarm n m`, `A : SubK n m`, `t ≤ m`,
    `F_inter h A.1 t = (-1)^(m - t) * C(m, t) * h A`. -/
lemma jHarm_inter_eq_binom {n m : ℕ} {h : JVec n m} (hh : h ∈ jHarm n m)
    (A : SubK n m) :
    ∀ t : ℕ, t ≤ m → F_inter h A.1 t = (-1 : ℝ) ^ (m - t) * (Nat.choose m t : ℝ) * h A := by
  intro t ht
  obtain ⟨d, rfl⟩ : ∃ d, t = m - d := ⟨m - t, by omega⟩
  induction d with
  | zero =>
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    unfold F_inter
    rw [Finset.sum_eq_single A]
    · simp [A.2]
    · intro X _ hne
      have hne_c : (X.1 ∩ A.1).card ≠ m := fun heq => hne (Subtype.ext (by
        have h1 : X.1 ∩ A.1 = X.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [X.2, heq])
        have h2 : X.1 ∩ A.1 = A.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [A.2, heq])
        exact h1.symm.trans h2))
      simp only [hne_c, ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_univ A) hnot
  | succ d ih =>
    by_cases hdm : m ≤ d
    · have : m - (d + 1) = m - d := by omega
      rw [this]; exact ih (by omega)
    · cases m with
      | zero => omega
      | succ k =>
        have hrec := jHarm_inter_rec hh A.1 (k + 1 - (d + 1))
        have hsucc : k + 1 - (d + 1) + 1 = k + 1 - d := by omega
        rw [hsucc, ih (by omega)] at hrec
        have hsub1 : k + 1 - (k + 1 - (d + 1)) = d + 1 := by omega
        have hsub2 : k + 1 - (k + 1 - d) = d := by omega
        rw [hsub1, hsub2] at hrec
        have hch : Nat.choose (k + 1) (k + 1 - d) * (k + 1 - d) =
            Nat.choose (k + 1) (k + 1 - (d + 1)) * (d + 1) := by
          have := Nat.choose_succ_right_eq (k + 1) (k + 1 - (d + 1))
          rw [hsucc, show k + 1 - (k + 1 - (d + 1)) = d + 1 by omega] at this
          exact this
        have hchR : (Nat.choose (k + 1) (k + 1 - d) : ℝ) * ((k + 1 - d : ℕ) : ℝ) =
            (Nat.choose (k + 1) (k + 1 - (d + 1)) : ℝ) * ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hch
        have hpos : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmul : ((d + 1 : ℕ) : ℝ) * F_inter h A.1 (k + 1 - (d + 1)) =
            ((d + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (d + 1) * (Nat.choose (k + 1) (k + 1 - (d + 1)) : ℝ) * h A) := by
          have hpow : (-1 : ℝ) ^ (d + 1) = -((-1 : ℝ) ^ d) := by rw [pow_succ]; ring
          rw [hpow]
          have h1 : ((k + 1 - d : ℕ) : ℝ) * ((-1 : ℝ) ^ d * (Nat.choose (k + 1) (k + 1 - d) : ℝ) * h A) =
              ((d + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ d * (Nat.choose (k + 1) (k + 1 - (d + 1)) : ℝ) * h A) := by
            calc ((k + 1 - d : ℕ) : ℝ) * ((-1 : ℝ) ^ d * (Nat.choose (k + 1) (k + 1 - d) : ℝ) * h A)
                = (-1 : ℝ) ^ d * ((Nat.choose (k + 1) (k + 1 - d) : ℝ) * ((k + 1 - d : ℕ) : ℝ)) * h A := by ring
              _ = (-1 : ℝ) ^ d * ((Nat.choose (k + 1) (k + 1 - (d + 1)) : ℝ) * ((d + 1 : ℕ) : ℝ)) * h A := by rw [hchR]
              _ = _ := by ring
          linarith
        rw [hsub1]; exact mul_left_cancel₀ hpos hmul

/-- Alternating binomial cancellation identity:
    `∑_{u=0}^r (-1)^u C(r, u) [u ≤ B] C(A - u, B - u) = C(A - r, B)` for all `r ≤ A`. -/
lemma alt_choose_sum : ∀ (r A B : ℕ), r ≤ A →
    ∑ u ∈ Finset.range (r + 1), (-1 : ℝ) ^ u * (Nat.choose r u : ℝ) *
      (if u ≤ B then (Nat.choose (A - u) (B - u) : ℝ) else 0) =
    (Nat.choose (A - r) B : ℝ) := by
  intro r
  induction r with
  | zero => intro A B _; simp
  | succ r ih =>
    intro A B hrA
    cases B with
    | zero =>
      rw [Finset.sum_eq_single 0]
      · simp
      · intro u _ hu0; simp [hu0]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    | succ B =>
      rw [Finset.sum_range_succ']
      have hterm : ∀ u ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ (u + 1) * (Nat.choose (r + 1) (u + 1) : ℝ) *
            (if u + 1 ≤ B + 1 then (Nat.choose (A - (u + 1)) (B + 1 - (u + 1)) : ℝ) else 0) =
          (-1 : ℝ) ^ (u + 1) * (Nat.choose r (u + 1) : ℝ) *
            (if u + 1 ≤ B + 1 then (Nat.choose (A - (u + 1)) (B + 1 - (u + 1)) : ℝ) else 0) -
          (-1 : ℝ) ^ u * (Nat.choose r u : ℝ) *
            (if u ≤ B then (Nat.choose ((A - 1) - u) (B - u) : ℝ) else 0) := fun u _ => by
        rw [Nat.choose_succ_succ r u, pow_succ]
        have hsub1 : A - (u + 1) = (A - 1) - u := by omega
        have hsub2 : B + 1 - (u + 1) = B - u := by omega
        by_cases h : u ≤ B
        · have h' : u + 1 ≤ B + 1 := by omega
          rw [ite_eq_left_iff.mpr (fun hc => absurd h' hc), ite_eq_left_iff.mpr (fun hc => absurd h hc),
              hsub1, hsub2]
          push_cast; ring
        · have h' : ¬ (u + 1 ≤ B + 1) := by omega
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc h'), ite_eq_right_iff.mpr (fun hc => absurd hc h)]
          push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hfirst : (∑ u ∈ Finset.range (r + 1), (-1 : ℝ) ^ (u + 1) * (Nat.choose r (u + 1) : ℝ) *
            (if u + 1 ≤ B + 1 then (Nat.choose (A - (u + 1)) (B + 1 - (u + 1)) : ℝ) else 0)) +
          (-1 : ℝ) ^ 0 * (Nat.choose (r + 1) 0 : ℝ) *
            (if 0 ≤ B + 1 then (Nat.choose (A - 0) (B + 1 - 0) : ℝ) else 0) =
          (Nat.choose (A - r) (B + 1) : ℝ) := by
        have hrec1 := ih A (B + 1) (by omega)
        rw [Finset.sum_range_succ'] at hrec1
        have hlast : (-1 : ℝ) ^ (r + 1) * (Nat.choose r (r + 1) : ℝ) *
            (if r + 1 ≤ B + 1 then (Nat.choose (A - (r + 1)) (B + 1 - (r + 1)) : ℝ) else 0) = 0 := by
          rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        rw [Finset.sum_range_succ, hlast, add_zero]
        simpa using hrec1
      have hsecond := ih (A - 1) B (by omega)
      have hpas : Nat.choose (A - r) (B + 1) = Nat.choose (A - (r + 1)) (B + 1) + Nat.choose (A - 1 - r) B := by
        have h1 : A - r = (A - (r + 1)) + 1 := by omega
        have h2 : A - 1 - r = A - (r + 1) := by omega
        rw [h1, h2, Nat.choose_succ_succ]; ring
      have hpasR : (Nat.choose (A - r) (B + 1) : ℝ) =
          (Nat.choose (A - (r + 1)) (B + 1) : ℝ) + (Nat.choose (A - 1 - r) B : ℝ) := by exact_mod_cast hpas
      linarith

/-- Pairwise orthogonality of Johnson up-images `jUp n k₁ s (H_{k₁}) ⊥ jUp n k₂ s (H_{k₂})` for `k₁ < k₂`. -/
lemma jUp_harmonic_orthog {n s k₁ k₂ : ℕ} (hlt : k₁ < k₂)
    {h₁ : JVec n k₁} {h₂ : JVec n k₂} (hh₂ : h₂ ∈ jHarm n k₂) :
    inner ℝ (jUp n k₁ s h₁) (jUp n k₂ s h₂) = 0 := by
  rw [inner_JVec]
  change ∑ S : SubK n s, (∑ X₁ : SubK n k₁, if X₁.1 ⊆ S.1 then h₁ X₁ else 0) *
      (∑ X₂ : SubK n k₂, if X₂.1 ⊆ S.1 then h₂ X₂ else 0) = 0
  have h1 : ∀ S : SubK n s,
      (∑ X₁ : SubK n k₁, if X₁.1 ⊆ S.1 then h₁ X₁ else 0) *
      (∑ X₂ : SubK n k₂, if X₂.1 ⊆ S.1 then h₂ X₂ else 0) =
      ∑ X₁ : SubK n k₁, ∑ X₂ : SubK n k₂, if X₁.1 ∪ X₂.1 ⊆ S.1 then h₁ X₁ * h₂ X₂ else 0 := fun S => by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun X₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun X₂ _ => ?_
    by_cases h1 : X₁.1 ⊆ S.1 <;> by_cases h2 : X₂.1 ⊆ S.1 <;> simp [h1, h2, Finset.union_subset_iff]
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun X₁ _ => ?_
  rw [Finset.sum_comm]
  have h2 : ∑ X₂ : SubK n k₂, ∑ S : SubK n s, (if X₁.1 ∪ X₂.1 ⊆ S.1 then h₁ X₁ * h₂ X₂ else 0) =
      h₁ X₁ * ∑ t ∈ Finset.range (k₁ + 1),
        (if k₁ + k₂ - t ≤ s then (Nat.choose (2 * n - (k₁ + k₂ - t)) (s - (k₁ + k₂ - t)) : ℝ) else 0) *
        F_inter h₂ X₁.1 t := by
    have hinner : ∀ X₂ : SubK n k₂,
        (∑ S : SubK n s, if X₁.1 ∪ X₂.1 ⊆ S.1 then h₁ X₁ * h₂ X₂ else 0) =
        h₁ X₁ * (h₂ X₂ * (if k₁ + k₂ - (X₂.1 ∩ X₁.1).card ≤ s then
          (Nat.choose (2 * n - (k₁ + k₂ - (X₂.1 ∩ X₁.1).card)) (s - (k₁ + k₂ - (X₂.1 ∩ X₁.1).card)) : ℝ) else 0)) := fun X₂ => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_superset_subK]
      have hu : (X₁.1 ∪ X₂.1).card = k₁ + k₂ - (X₂.1 ∩ X₁.1).card := by
        have hinc := Finset.card_union_add_card_inter X₁.1 X₂.1
        rw [X₁.2, X₂.2, Finset.inter_comm] at hinc; omega
      rw [hu]; split_ifs <;> ring
    simp_rw [hinner, ← Finset.mul_sum]; congr 1
    unfold F_inter
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X₂ _ => ?_
    have hle : (X₂.1 ∩ X₁.1).card ≤ k₁ :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq X₁.2
    rw [Finset.sum_eq_single (X₂.1 ∩ X₁.1).card]
    · simp [mul_comm]
    · intro t _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [h2]
  have hzero : ∑ t ∈ Finset.range (k₁ + 1),
      (if k₁ + k₂ - t ≤ s then (Nat.choose (2 * n - (k₁ + k₂ - t)) (s - (k₁ + k₂ - t)) : ℝ) else 0) *
      F_inter h₂ X₁.1 t = 0 :=
    Finset.sum_eq_zero fun t _ => by rw [jHarm_inter_eq_zero_of_lt hh₂ (by rw [X₁.2]; omega) t, mul_zero]
  rw [hzero, mul_zero]

/-- Exact squared norm of `jUp n k s h` for `h ∈ jHarm n k` (`k ≤ s`, `2 * k ≤ 2 * n`):
    `‖jUp n k s h‖² = C(2n - 2k, s - k) * ‖h‖²`. -/
lemma norm_sq_jUp_harmonic {n k s : ℕ} (hks : k ≤ s) (hkn : k ≤ n)
    {h : JVec n k} (hh : h ∈ jHarm n k) :
    ‖jUp n k s h‖ ^ 2 = (Nat.choose (2 * n - 2 * k) (s - k) : ℝ) * ‖h‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_JVec, norm_sq_JVec, Finset.mul_sum]
  change ∑ S : SubK n s, (∑ X₁ : SubK n k, if X₁.1 ⊆ S.1 then h X₁ else 0) *
      (∑ X₂ : SubK n k, if X₂.1 ⊆ S.1 then h X₂ else 0) =
      ∑ X₁ : SubK n k, (Nat.choose (2 * n - 2 * k) (s - k) : ℝ) * (h X₁) ^ 2
  have h1 : ∀ S : SubK n s,
      (∑ X₁ : SubK n k, if X₁.1 ⊆ S.1 then h X₁ else 0) *
      (∑ X₂ : SubK n k, if X₂.1 ⊆ S.1 then h X₂ else 0) =
      ∑ X₁ : SubK n k, ∑ X₂ : SubK n k, if X₁.1 ∪ X₂.1 ⊆ S.1 then h X₁ * h X₂ else 0 := fun S => by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun X₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun X₂ _ => ?_
    by_cases h1 : X₁.1 ⊆ S.1 <;> by_cases h2 : X₂.1 ⊆ S.1 <;> simp [h1, h2, Finset.union_subset_iff]
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X₁ _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ X₂ : SubK n k,
      (∑ S : SubK n s, if X₁.1 ∪ X₂.1 ⊆ S.1 then h X₁ * h X₂ else 0) =
      h X₁ * (h X₂ * (if 2 * k - (X₂.1 ∩ X₁.1).card ≤ s then
        (Nat.choose (2 * n - (2 * k - (X₂.1 ∩ X₁.1).card)) (s - (2 * k - (X₂.1 ∩ X₁.1).card)) : ℝ) else 0)) := fun X₂ => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_superset_subK]
    have hu : (X₁.1 ∪ X₂.1).card = 2 * k - (X₂.1 ∩ X₁.1).card := by
      have hinc := Finset.card_union_add_card_inter X₁.1 X₂.1
      rw [X₁.2, X₂.2, Finset.inter_comm] at hinc; omega
    rw [hu]; split_ifs <;> ring
  simp_rw [hinner, ← Finset.mul_sum]
  have hgroup : ∑ X₂ : SubK n k, h X₂ * (if 2 * k - (X₂.1 ∩ X₁.1).card ≤ s then
        (Nat.choose (2 * n - (2 * k - (X₂.1 ∩ X₁.1).card)) (s - (2 * k - (X₂.1 ∩ X₁.1).card)) : ℝ) else 0) =
      ∑ u ∈ Finset.range (k + 1),
        (if u ≤ s - k then (Nat.choose ((2 * n - k) - u) ((s - k) - u) : ℝ) else 0) *
        F_inter h X₁.1 (k - u) := by
    unfold F_inter; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X₂ _ => ?_
    have hle : (X₂.1 ∩ X₁.1).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq X₁.2
    rw [Finset.sum_eq_single (k - (X₂.1 ∩ X₁.1).card)]
    · have h1 : k - (k - (X₂.1 ∩ X₁.1).card) = (X₂.1 ∩ X₁.1).card := by omega
      have h2 : 2 * k - (X₂.1 ∩ X₁.1).card = k + (k - (X₂.1 ∩ X₁.1).card) := by omega
      have hiff : (k + (k - (X₂.1 ∩ X₁.1).card) ≤ s) ↔ (k - (X₂.1 ∩ X₁.1).card ≤ s - k) := by omega
      have hsub1 : 2 * n - (k + (k - (X₂.1 ∩ X₁.1).card)) = (2 * n - k) - (k - (X₂.1 ∩ X₁.1).card) := by omega
      have hsub2 : s - (k + (k - (X₂.1 ∩ X₁.1).card)) = (s - k) - (k - (X₂.1 ∩ X₁.1).card) := by omega
      simp only [h1, h2, hiff, hsub1, hsub2, ↓reduceIte]; ring
    · intro u hu hne
      have hlt : u ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hne' : (X₂.1 ∩ X₁.1).card ≠ k - u := by omega
      simp only [hne', ↓reduceIte, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hgroup]
  have hF : ∀ u ∈ Finset.range (k + 1),
      (if u ≤ s - k then (Nat.choose ((2 * n - k) - u) ((s - k) - u) : ℝ) else 0) *
      F_inter h X₁.1 (k - u) =
      ((-1 : ℝ) ^ u * (Nat.choose k u : ℝ) *
        (if u ≤ s - k then (Nat.choose ((2 * n - k) - u) ((s - k) - u) : ℝ) else 0)) * h X₁ := fun u hu => by
    have huk : u ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [jHarm_inter_eq_binom hh X₁ (k - u) (by omega), show k - (k - u) = u by omega, Nat.choose_symm huk]
    ring
  rw [Finset.sum_congr rfl hF, ← Finset.sum_mul, alt_choose_sum k (2 * n - k) (s - k) (by omega),
      show 2 * n - k - k = 2 * n - 2 * k by omega]
  ring

/-! ### 5. `Lemma L11` (Part 2): Incidence Operator `T_inc`, Pascal Identity, and All-`n` `q_{00}` Bound -/

/-- `σ` preserves subset `S` (`σ(S) = S`, i.e., `σ` splits cleanly across `S` and `Sᶜ`). -/
def preservesSet {n : ℕ} (σ : PM n) (S : Finset (Fin (2 * n))) : Prop :=
  ∀ x ∈ S, σ.val x ∈ S

instance {n : ℕ} (σ : PM n) (S : Finset (Fin (2 * n))) : Decidable (preservesSet σ S) := by
  unfold preservesSet; infer_instance

/-- Incidence operator `T : JVec n (2 * c) →ₗ[ℝ] PMVec n`: `(T v) σ = ∑_{σ(S)=S} v S`. -/
def T_inc (n c : ℕ) : JVec n (2 * c) →ₗ[ℝ] PMVec n where
  toFun v := WithLp.toLp 2 fun σ => ∑ S : SubK n (2 * c), if preservesSet σ S.1 then v S else 0
  map_add' f g := by ext σ; simp [Finset.sum_add_distrib, ite_add_zero]
  map_smul' a f := by ext σ; simp [Finset.mul_sum, mul_ite]

/-- Adjoint incidence operator `T^T : PMVec n →ₗ[ℝ] JVec n (2 * c)`: `(T^T f) S = ∑_{σ(S)=S} f σ`. -/
def T_adj (n c : ℕ) : PMVec n →ₗ[ℝ] JVec n (2 * c) where
  toFun f := WithLp.toLp 2 fun S => ∑ σ : PM n, if preservesSet σ S.1 then f σ else 0
  map_add' f g := by ext S; simp [Finset.sum_add_distrib, ite_add_zero]
  map_smul' a f := by ext S; simp [Finset.mul_sum, mul_ite]

lemma inner_T_inc_eq_T_adj {n c : ℕ} (v : JVec n (2 * c)) (f : PMVec n) :
    inner ℝ (T_inc n c v) f = inner ℝ v (T_adj n c f) := by
  rw [inner_PMVec, inner_JVec]
  change ∑ σ : PM n, (∑ S : SubK n (2 * c), if preservesSet σ S.1 then v S else 0) * f σ =
         ∑ S : SubK n (2 * c), v S * ∑ σ : PM n, if preservesSet σ S.1 then f σ else 0
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring

/-- Every `T_inc n r h` lies in `W_le n r` (`r ≤ n`). -/
lemma T_inc_mem_W_le {n r : ℕ} (_hr : r ≤ n) (h : JVec n (2 * r)) :
    T_inc n r h ∈ W_le n r := by
  have hsum : T_inc n r h = ∑ X : SubK n (2 * r), h X •
      ∑ E ∈ Finset.univ.filter (fun E : PartialMatch n r => E.val.support = X.1), indB E := by
    ext σ
    simp only [pmVec_sum_apply, PiLp.smul_apply, smul_eq_mul]
    change (∑ X : SubK n (2 * r), if preservesSet σ X.1 then h X else 0) = _
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases hpres : preservesSet σ X.1
    · rw [ite_eq_left_iff.mpr (fun hc => absurd hpres hc)]
      let ρ0 : Equiv.Perm (Fin (2 * n)) :=
        { toFun := fun x => if x ∈ X.1 then σ.val x else x
          invFun := fun x => if x ∈ X.1 then σ.val x else x
          left_inv := fun x => by
            dsimp only; by_cases hx : x ∈ X.1
            · rw [ite_eq_left_iff.mpr (fun hc => absurd hx hc),
                  ite_eq_left_iff.mpr (fun hc => absurd (hpres x hx) hc), σ.apply_apply]
            · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hx),
                  ite_eq_right_iff.mpr (fun hc => absurd hc hx)]
          right_inv := fun x => by
            dsimp only; by_cases hx : x ∈ X.1
            · rw [ite_eq_left_iff.mpr (fun hc => absurd hx hc),
                  ite_eq_left_iff.mpr (fun hc => absurd (hpres x hx) hc), σ.apply_apply]
            · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hx),
                  ite_eq_right_iff.mpr (fun hc => absurd hc hx)] }
      have hρ0_supp : ρ0.support = X.1 := by
        ext x; rw [Equiv.Perm.mem_support]
        change (if x ∈ X.1 then σ.val x else x) ≠ x ↔ x ∈ X.1
        by_cases hx : x ∈ X.1
        · rw [ite_eq_left_iff.mpr (fun hc => absurd hx hc)]; exact ⟨fun _ => hx, fun _ => σ.ne_self x⟩
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hx)]; exact ⟨fun h => absurd rfl h, fun h => absurd h hx⟩
      let E0 : PartialMatch n r := ⟨ρ0, ⟨by apply Equiv.Perm.ext; intro x; exact ρ0.left_inv x, by rw [hρ0_supp, X.2]⟩⟩
      have hE0_sub : subMatch E0.val σ.val := fun x hx => by
        have hxX : x ∈ X.1 := hρ0_supp ▸ hx
        change σ.val x = if x ∈ X.1 then σ.val x else x
        rw [ite_eq_left_iff.mpr (fun hc => absurd hxX hc)]
      have hsing : ∑ E ∈ Finset.univ.filter (fun E : PartialMatch n r => E.val.support = X.1), indB E σ = 1 := by
        rw [Finset.sum_eq_single E0]
        · simp [indB_apply, hE0_sub]
        · intro E hE hne
          have hsupp := (Finset.mem_filter.mp hE).2
          have hnot : ¬ subMatch E.val σ.val := fun hEσ => hne (eq_of_subMatch_of_card_eq fun x hx =>
            (hE0_sub x (hρ0_supp.symm ▸ hsupp ▸ hx)).symm.trans (hEσ x hx))
          simp [indB_apply, hnot]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ E0, hρ0_supp⟩) hnot
      rw [hsing, mul_one]
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hpres)]
      have h0 : ∑ E ∈ Finset.univ.filter (fun E : PartialMatch n r => E.val.support = X.1), indB E σ = 0 := by
        refine Finset.sum_eq_zero fun E hE => ?_
        have hsupp := (Finset.mem_filter.mp hE).2
        have hnot : ¬ subMatch E.val σ.val := fun hEσ => hpres fun x hx => by
          have hxE : x ∈ E.val.support := hsupp.symm ▸ hx
          rw [hEσ x hxE]; exact hsupp ▸ E.apply_mem_support hxE
        simp [indB_apply, hnot]
      rw [h0, mul_zero]
  rw [hsum]
  refine Submodule.sum_mem _ fun X _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun E _ => ?_)
  exact Submodule.subset_span ⟨E, rfl⟩

/-- Number of `σ`-edges completely contained in `X` (`pairCount σ X`). -/
def pairCount {n : ℕ} (σ : PM n) (X : Finset (Fin (2 * n))) : ℕ :=
  (X.filter (fun x => σ.val x ∈ X)).card / 2

lemma card_filter_sigma_even {n : ℕ} (σ : PM n) (X : Finset (Fin (2 * n))) :
    Even (X.filter (fun x => σ.val x ∈ X)).card := by
  let S := X.filter (fun x => σ.val x ∈ X)
  have hinv : ∀ x ∈ S, σ.val x ∈ S := fun x hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, by rw [σ.apply_apply]; exact (Finset.mem_filter.mp hx).1⟩
  let Eset := S.image (fun x => ({x, σ.val x} : Finset (Fin (2 * n))))
  have hfib : S.card = ∑ e ∈ Eset, (S.filter (fun x => ({x, σ.val x} : Finset (Fin (2 * n))) = e)).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun x => ({x, σ.val x} : Finset (Fin (2 * n))))
      (fun x hx => Finset.mem_image_of_mem _ hx)
  have htwo : ∀ e ∈ Eset, (S.filter (fun x => ({x, σ.val x} : Finset (Fin (2 * n))) = e)).card = 2 := by
    intro e he; obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp he
    have hfilt : S.filter (fun x => ({x, σ.val x} : Finset (Fin (2 * n))) = {u, σ.val u}) = {u, σ.val u} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hp⟩
        exact Finset.mem_insert.mp (hp ▸ Finset.mem_insert_self x _) |>.imp id Finset.mem_singleton.mp
      · rintro (rfl | rfl)
        · exact ⟨huS, rfl⟩
        · exact ⟨hinv u huS, by rw [σ.apply_apply, Finset.pair_comm]⟩
    rw [hfilt, Finset.card_pair (σ.ne_self u).symm]
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul] at hfib
  exact ⟨Eset.card, by rw [hfib]; ring⟩

lemma two_mul_pairCount {n : ℕ} (σ : PM n) (X : Finset (Fin (2 * n))) :
    2 * pairCount σ X = (X.filter (fun x => σ.val x ∈ X)).card := by
  obtain ⟨j, hj⟩ := card_filter_sigma_even σ X
  unfold pairCount; omega

/-- Count of `σ`-invariant `2c`-subsets containing `X`: `C(n - (|X| - j), c - (|X| - j))`. -/
lemma card_preserves_superset {n c : ℕ} (σ : PM n) (X : Finset (Fin (2 * n))) :
    (Finset.univ.filter (fun S : SubK n (2 * c) => preservesSet σ S.1 ∧ X ⊆ S.1)).card =
      if X.card - pairCount σ X ≤ c then
        Nat.choose (n - (X.card - pairCount σ X)) (c - (X.card - pairCount σ X))
      else 0 := by
  let edgeOf : Fin (2 * n) → Finset (Fin (2 * n)) := fun x => {x, σ.val x}
  let allEdges : Finset (Finset (Fin (2 * n))) := Finset.univ.image edgeOf
  have hedge_card : ∀ x : Fin (2 * n), (edgeOf x).card = 2 := fun x => Finset.card_pair (σ.ne_self x).symm
  have hedge_mem : ∀ x y : Fin (2 * n), y ∈ edgeOf x ↔ y = x ∨ y = σ.val x := fun x y => by
    simp [edgeOf]
  have hedge_eq : ∀ x y : Fin (2 * n), edgeOf x = edgeOf y ↔ x = y ∨ x = σ.val y := fun x y => by
    constructor
    · intro h; have hx : x ∈ edgeOf y := h ▸ by simp [edgeOf]
      exact (hedge_mem y x).mp hx
    · rintro (rfl | rfl)
      · rfl
      · ext z; simp [edgeOf, σ.apply_apply, or_comm]
  have hall_card : allEdges.card = n := by
    have hfib : (Finset.univ : Finset (Fin (2 * n))).card =
        ∑ e ∈ allEdges, (Finset.univ.filter (fun x => edgeOf x = e)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))
    have htwo : ∀ e ∈ allEdges, (Finset.univ.filter (fun x => edgeOf x = e)).card = 2 := by
      intro e he; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
      have hfilt : Finset.univ.filter (fun x => edgeOf x = edgeOf u) = {u, σ.val u} := by
        ext x; simp [hedge_eq]
      rw [hfilt, Finset.card_pair (σ.ne_self u).symm]
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at hfib
    omega
  let EX : Finset (Finset (Fin (2 * n))) := X.image edgeOf
  have hEX_sub : EX ⊆ allEdges := Finset.image_subset_image (Finset.subset_univ X)
  have hEX_card : EX.card = X.card - pairCount σ X := by
    let Xin := X.filter (fun x => σ.val x ∈ X)
    let Xout := X.filter (fun x => σ.val x ∉ X)
    have hEX_in_card : (Xin.image edgeOf).card = pairCount σ X := by
      have hfib : Xin.card = ∑ e ∈ Xin.image edgeOf, (Xin.filter (fun x => edgeOf x = e)).card :=
        Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
      have htwo : ∀ e ∈ Xin.image edgeOf, (Xin.filter (fun x => edgeOf x = e)).card = 2 := by
        intro e he; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
        have hσu : σ.val u ∈ Xin := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, by rw [σ.apply_apply]; exact (Finset.mem_filter.mp hu).1⟩
        have hfilt : Xin.filter (fun x => edgeOf x = edgeOf u) = {u, σ.val u} := by
          ext x; simp only [Finset.mem_filter, hedge_eq, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => by rcases h with rfl | rfl <;> simp [hu, hσu]⟩
        rw [hfilt, Finset.card_pair (σ.ne_self u).symm]
      rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul] at hfib
      have h2j := two_mul_pairCount σ X
      change 2 * pairCount σ X = Xin.card at h2j; omega
    have hEX_out_card : (Xout.image edgeOf).card = Xout.card := by
      rw [Finset.card_image_of_injOn]
      intro a ha b hb hab
      rcases (hedge_eq a b).mp hab with h | h
      · exact h
      · exfalso; have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
        exact ha'.2 (by rw [h, σ.apply_apply]; exact hb'.1)
    have hdisj_img : Disjoint (Xin.image edgeOf) (Xout.image edgeOf) := by
      rw [Finset.disjoint_left]; intro e he1 he2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp he2
      have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
      rcases (hedge_eq b a).mp hab with rfl | rfl
      · exact hb'.2 ha'.2
      · rw [σ.apply_apply] at hb'; exact hb'.2 ha'.1
    have hunion_img : EX = Xin.image edgeOf ∪ Xout.image edgeOf := by
      show X.image edgeOf = Xin.image edgeOf ∪ Xout.image edgeOf
      rw [← Finset.image_union]; congr 1
      ext x; simp only [Xin, Xout, Finset.mem_union, Finset.mem_filter]
      by_cases h : σ.val x ∈ X <;> simp [h]
    have hcard_split : Xin.card + Xout.card = X.card := Finset.card_filter_add_card_filter_not _
    have h2j := two_mul_pairCount σ X
    change 2 * pairCount σ X = Xin.card at h2j
    rw [hunion_img, Finset.card_union_of_disjoint hdisj_img, hEX_in_card, hEX_out_card]; omega
  -- Bijection between {S : SubK n (2*c) | preservesSet σ S ∧ X ⊆ S} and {E_S ⊆ allEdges | E_S.card = c ∧ EX ⊆ E_S}
  have hbij : (Finset.univ.filter (fun S : SubK n (2 * c) => preservesSet σ S.1 ∧ X ⊆ S.1)).card =
      ((allEdges.powersetCard c).filter (fun ES => EX ⊆ ES)).card := by
    refine Finset.card_bij (fun S _ => S.1.image edgeOf)
      (fun S hS => by
        have hpres := (Finset.mem_filter.mp hS).2.1
        have hXsub := (Finset.mem_filter.mp hS).2.2
        have hScard : (S.1.image edgeOf).card = c := by
          have hfib : S.1.card = ∑ e ∈ S.1.image edgeOf, (S.1.filter (fun x => edgeOf x = e)).card :=
            Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
          have htwo : ∀ e ∈ S.1.image edgeOf, (S.1.filter (fun x => edgeOf x = e)).card = 2 := by
            intro e he; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
            have hfilt : S.1.filter (fun x => edgeOf x = edgeOf u) = {u, σ.val u} := by
              ext x; simp only [Finset.mem_filter, hedge_eq, Finset.mem_insert, Finset.mem_singleton]
              refine ⟨fun h => h.2, fun h => ?_⟩
              rcases h with hx | hx
              · rw [hx]; exact ⟨hu, Or.inl rfl⟩
              · rw [hx]; exact ⟨hpres u hu, Or.inr rfl⟩
            rw [hfilt, Finset.card_pair (σ.ne_self u).symm]
          rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, S.2] at hfib; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.image_subset_image (Finset.subset_univ _), hScard⟩, Finset.image_subset_image hXsub⟩)
      (fun a ha b hb h => by
        apply Subtype.ext; ext x
        have haP := (Finset.mem_filter.mp ha).2.1; have hbP := (Finset.mem_filter.mp hb).2.1
        have hmem_img : ∀ (S : Finset (Fin (2 * n))), preservesSet σ S → (x ∈ S ↔ edgeOf x ∈ S.image edgeOf) := fun S hP => by
          constructor
          · exact Finset.mem_image_of_mem _
          · intro hm; obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
            rcases (hedge_eq y x).mp hyx with rfl | h'
            · exact hy
            · rw [← σ.apply_apply x, ← h']; exact hP y hy
        rw [hmem_img a.1 haP, hmem_img b.1 hbP, h])
      (fun ES hES => by
        have hES1 := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hES).1
        have hEX_ES := (Finset.mem_filter.mp hES).2
        let S0 := ES.biUnion id
        have hdisj : Set.PairwiseDisjoint (ES : Set (Finset (Fin (2 * n)))) id := by
          intro e1 he1 e2 he2 hne
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hES1.1 he1)
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (hES1.1 he2)
          change Disjoint (edgeOf a) (edgeOf b)
          rw [Finset.disjoint_left]; intro z hz1 hz2
          rcases (hedge_mem a z).mp hz1 with hza | hza <;> rcases (hedge_mem b z).mp hz2 with hzb | hzb
          · exact hne (by rw [← hza, hzb])
          · exact hne ((hedge_eq a b).mpr (Or.inr (by rw [← hza, hzb])))
          · exact hne ((hedge_eq a b).mpr (Or.inr (by rw [← hzb, hza, σ.apply_apply])))
          · exact hne (by rw [σ.val.injective (hza.symm.trans hzb)])
        have hS0_card : S0.card = 2 * c := by
          rw [Finset.card_biUnion hdisj]
          have h2 : ∀ e ∈ ES, (id e).card = 2 := fun e he => by
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hES1.1 he); exact hedge_card a
          rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hES1.2]; ring
        have hS0_pres : preservesSet σ S0 := fun x hx => by
          obtain ⟨e, heES, hxe⟩ := Finset.mem_biUnion.mp hx
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hES1.1 heES)
          refine Finset.mem_biUnion.mpr ⟨edgeOf a, heES, ?_⟩
          rcases (hedge_mem a x).mp hxe with rfl | rfl <;> simp [edgeOf, σ.apply_apply]
        have hX_S0 : X ⊆ S0 := fun x hx =>
          Finset.mem_biUnion.mpr ⟨edgeOf x, hEX_ES (Finset.mem_image_of_mem _ hx), by simp [edgeOf]⟩
        refine ⟨⟨S0, hS0_card⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0_pres, hX_S0⟩, ?_⟩
        ext e; simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hxS0, rfl⟩
          obtain ⟨e', he'ES, hxe'⟩ := Finset.mem_biUnion.mp hxS0
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hES1.1 he'ES)
          have heq : edgeOf x = edgeOf a := (hedge_eq x a).mpr ((hedge_mem a x).mp hxe')
          rwa [heq]
        · intro heES
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hES1.1 heES)
          exact ⟨a, Finset.mem_biUnion.mpr ⟨edgeOf a, heES, by simp [edgeOf]⟩, rfl⟩)
  rw [hbij]
  by_cases hle : X.card - pairCount σ X ≤ c
  · rw [ite_eq_left_iff.mpr (fun hc => absurd hle hc)]
    have hbij2 : ((allEdges.powersetCard c).filter (fun ES => EX ⊆ ES)).card =
        ((allEdges \ EX).powersetCard (c - EX.card)).card := by
      refine Finset.card_bij (fun ES _ => ES \ EX)
        (fun ES hES => by
          have h1 := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hES).1
          have h2 := (Finset.mem_filter.mp hES).2
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.sdiff_subset_sdiff h1.1 (Finset.Subset.refl _),
                 by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h2, h1.2]⟩)
        (fun a ha b hb h => by
          have ha2 := (Finset.mem_filter.mp ha).2; have hb2 := (Finset.mem_filter.mp hb).2
          calc a = (a \ EX) ∪ EX := (Finset.sdiff_union_of_subset ha2).symm
            _ = (b \ EX) ∪ EX := by rw [h]
            _ = b := Finset.sdiff_union_of_subset hb2)
        (fun T hT => by
          rw [Finset.mem_powersetCard] at hT
          have hdisj : Disjoint T EX := Finset.disjoint_left.mpr fun e heT heEX => (Finset.mem_sdiff.mp (hT.1 heT)).2 heEX
          refine ⟨T ∪ EX, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.union_subset (hT.1.trans Finset.sdiff_subset) hEX_sub,
             by rw [Finset.card_union_of_disjoint hdisj, hT.2, hEX_card]; omega⟩, Finset.subset_union_right⟩,
            Finset.union_sdiff_cancel_right hdisj⟩)
    rw [hbij2, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hEX_sub, hall_card, hEX_card]
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hle), Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ES hES
    have h1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hES).1).2
    have h2 := Finset.card_le_card (Finset.mem_filter.mp hES).2
    rw [h1, hEX_card] at h2; omega

/-- Pair-count slice sum `G_pairs σ h t = ∑_{pairCount σ X = t} h(X)`. -/
def G_pairs {n m : ℕ} (σ : PM n) (h : JVec n m) (t : ℕ) : ℝ :=
  ∑ X : SubK n m, if pairCount σ X.1 = t then h X else 0

/-- 3-line recurrence on `G_pairs` from `h ∈ jHarm n (k + 1)`:
    `(k + 1 - 2t) * G_t + 2(t + 1) * G_{t+1} = 0`. -/
lemma jHarm_pairs_rec {n k : ℕ} (σ : PM n) {h : JVec n (k + 1)} (hh : h ∈ jHarm n (k + 1)) (t : ℕ) :
    ((k + 1 - 2 * t : ℕ) : ℝ) * G_pairs σ h t + 2 * ((t + 1 : ℕ) : ℝ) * G_pairs σ h (t + 1) = 0 := by
  have hD0 : ∀ Y : SubK n k, (∑ X : SubK n (k + 1), if Y.1 ⊆ X.1 then h X else 0) = 0 := fun Y => by
    have hker : jDown n k h = 0 := LinearMap.mem_ker.mp hh
    have := congrArg (fun v : JVec n k => v Y) hker
    simpa [jDown] using this
  have hsum0 : (∑ Y : SubK n k, if pairCount σ Y.1 = t then
      (∑ X : SubK n (k + 1), if Y.1 ⊆ X.1 then h X else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun Y _ => by rw [hD0 Y]; simp
  have hswap : (∑ Y : SubK n k, if pairCount σ Y.1 = t then
      (∑ X : SubK n (k + 1), if Y.1 ⊆ X.1 then h X else 0) else 0) =
      ∑ X : SubK n (k + 1), h X *
        ((Finset.univ.filter (fun Y : SubK n k => Y.1 ⊆ X.1 ∧ pairCount σ Y.1 = t)).card : ℝ) := by
    have h1 : ∀ Y : SubK n k,
        (if pairCount σ Y.1 = t then ∑ X : SubK n (k + 1), if Y.1 ⊆ X.1 then h X else 0 else 0) =
        ∑ X : SubK n (k + 1), if Y.1 ⊆ X.1 ∧ pairCount σ Y.1 = t then h X else 0 := fun Y => by
      by_cases hY : pairCount σ Y.1 = t
      · simp only [hY, and_true, ↓reduceIte]
      · simp only [hY, and_false, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcnt : ∀ X : SubK n (k + 1),
      (Finset.univ.filter (fun Y : SubK n k => Y.1 ⊆ X.1 ∧ pairCount σ Y.1 = t)).card =
      (if pairCount σ X.1 = t then k + 1 - 2 * t else 0) +
      (if pairCount σ X.1 = t + 1 then 2 * (t + 1) else 0) := by
    intro X
    have hbij : (Finset.univ.filter (fun Y : SubK n k => Y.1 ⊆ X.1 ∧ pairCount σ Y.1 = t)).card =
        (X.1.filter (fun x => pairCount σ (X.1.erase x) = t)).card := by
      refine Finset.card_bij (fun Y hY => (Finset.card_eq_one.mp (by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hY).2.1, X.2, Y.2]; omega)).choose)
        (fun Y hY => by
          have hsub : Y.1 ⊆ X.1 := (Finset.mem_filter.mp hY).2.1
          have hcard1 : (X.1 \ Y.1).card = 1 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, X.2, Y.2]; omega
          set x := (Finset.card_eq_one.mp hcard1).choose
          have hsing : X.1 \ Y.1 = {x} := (Finset.card_eq_one.mp hcard1).choose_spec
          have hxX : x ∈ X.1 := (Finset.mem_sdiff.mp (hsing ▸ Finset.mem_singleton_self x)).1
          have hYeq : X.1.erase x = Y.1 := by
            calc X.1.erase x = X.1 \ {x} := (Finset.sdiff_singleton_eq_erase x X.1).symm
              _ = X.1 \ (X.1 \ Y.1) := by rw [hsing]
              _ = Y.1 := Finset.sdiff_sdiff_eq_self hsub
          exact Finset.mem_filter.mpr ⟨hxX, by rw [hYeq]; exact (Finset.mem_filter.mp hY).2.2⟩)
        (fun a ha b hb h => by
          have haS : a.1 ⊆ X.1 := (Finset.mem_filter.mp ha).2.1
          have hbS : b.1 ⊆ X.1 := (Finset.mem_filter.mp hb).2.1
          have ha1 : (X.1 \ a.1).card = 1 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr haS, X.2, a.2]; omega
          have hb1 : (X.1 \ b.1).card = 1 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hbS, X.2, b.2]; omega
          have hsdiff : X.1 \ a.1 = X.1 \ b.1 := by
            rw [(Finset.card_eq_one.mp ha1).choose_spec, (Finset.card_eq_one.mp hb1).choose_spec, h]
          apply Subtype.ext
          calc a.1 = X.1 \ (X.1 \ a.1) := (Finset.sdiff_sdiff_eq_self haS).symm
            _ = X.1 \ (X.1 \ b.1) := by rw [hsdiff]
            _ = b.1 := Finset.sdiff_sdiff_eq_self hbS)
        (fun x hx => by
          have hxX : x ∈ X.1 := (Finset.mem_filter.mp hx).1
          have hcardY : (X.1.erase x).card = k := by rw [Finset.card_erase_of_mem hxX, X.2]; omega
          refine ⟨⟨X.1.erase x, hcardY⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_subset x X.1,
            (Finset.mem_filter.mp hx).2⟩, ?_⟩
          have hcard1 : (X.1 \ X.1.erase x).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.erase_subset x X.1), X.2, hcardY]; omega
          set z := (Finset.card_eq_one.mp hcard1).choose
          have hsing : X.1 \ X.1.erase x = {z} := (Finset.card_eq_one.mp hcard1).choose_spec
          have hmem : z ∈ X.1 \ X.1.erase x := hsing ▸ Finset.mem_singleton_self z
          by_contra hne
          exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hmem).1⟩))
    rw [hbij]
    have herase : ∀ x ∈ X.1, pairCount σ (X.1.erase x) =
        if σ.val x ∈ X.1 then pairCount σ X.1 - 1 else pairCount σ X.1 := fun x hx => by
      have h2X := two_mul_pairCount σ X.1
      have h2Y := two_mul_pairCount σ (X.1.erase x)
      by_cases hσx : σ.val x ∈ X.1
      · rw [ite_eq_left_iff.mpr (fun hc => absurd hσx hc)]
        have heq : (X.1.erase x).filter (fun y => σ.val y ∈ X.1.erase x) =
            (X.1.filter (fun y => σ.val y ∈ X.1)) \ {x, σ.val x} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨⟨hyx, hyX⟩, ⟨hσyx, hσyX⟩⟩
            exact ⟨⟨hyX, hσyX⟩, hyx, fun h => hσyx (by rw [h, σ.apply_apply])⟩
          · rintro ⟨⟨hyX, hσyX⟩, hyx, hyσx⟩
            exact ⟨⟨hyx, hyX⟩, ⟨fun h => hyσx (by rw [← h, σ.apply_apply]), hσyX⟩⟩
        have hsub : ({x, σ.val x} : Finset (Fin (2 * n))) ⊆ X.1.filter (fun y => σ.val y ∈ X.1) := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hx, hσx⟩
          · exact Finset.mem_filter.mpr ⟨hσx, by rw [σ.apply_apply]; exact hx⟩
        have hcard : ((X.1.erase x).filter (fun y => σ.val y ∈ X.1.erase x)).card =
            (X.1.filter (fun y => σ.val y ∈ X.1)).card - 2 := by
          rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair (σ.ne_self x).symm]
        have hge2 : 2 ≤ (X.1.filter (fun y => σ.val y ∈ X.1)).card := by
          calc 2 = ({x, σ.val x} : Finset (Fin (2 * n))).card := (Finset.card_pair (σ.ne_self x).symm).symm
            _ ≤ _ := Finset.card_le_card hsub
        omega
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hσx)]
        have heq : (X.1.erase x).filter (fun y => σ.val y ∈ X.1.erase x) = X.1.filter (fun y => σ.val y ∈ X.1) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hyX⟩, ⟨_, hσyX⟩⟩; exact ⟨hyX, hσyX⟩
          · rintro ⟨hyX, hσyX⟩
            refine ⟨⟨fun h => hσx (h ▸ hσyX), hyX⟩, ⟨fun h => hσx (by rw [← h, σ.apply_apply]; exact hyX), hσyX⟩⟩
        rw [heq] at h2Y; omega
    have h2X := two_mul_pairCount σ X.1
    by_cases ht0 : pairCount σ X.1 = t
    · have ht1 : pairCount σ X.1 ≠ t + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun hc => absurd ht0 hc), ite_eq_right_iff.mpr (fun hc => absurd hc ht1), add_zero]
      have hfilt : X.1.filter (fun x => pairCount σ (X.1.erase x) = t) = X.1.filter (fun x => σ.val x ∉ X.1) := by
        ext x; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxX, hct⟩; refine ⟨hxX, fun hσx => ?_⟩
          rw [herase x hxX, ite_eq_left_iff.mpr (fun hc => absurd hσx hc), ht0] at hct
          have hpos : 1 ≤ pairCount σ X.1 := by
            have hge2 : 2 ≤ (X.1.filter (fun y => σ.val y ∈ X.1)).card := by
              have hsub : ({x, σ.val x} : Finset _) ⊆ X.1.filter (fun y => σ.val y ∈ X.1) := by
                intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl <;> exact Finset.mem_filter.mpr (by simp [hxX, hσx, σ.apply_apply])
              calc 2 = ({x, σ.val x} : Finset _).card := (Finset.card_pair (σ.ne_self x).symm).symm
                _ ≤ _ := Finset.card_le_card hsub
            omega
          omega
        · rintro ⟨hxX, hσx⟩; exact ⟨hxX, by rw [herase x hxX, ite_eq_right_iff.mpr (fun hc => absurd hc hσx), ht0]⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := X.1) (p := fun x => σ.val x ∈ X.1)
      rw [hfilt]; rw [X.2] at hsplit; omega
    · by_cases ht1 : pairCount σ X.1 = t + 1
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc ht0), ite_eq_left_iff.mpr (fun hc => absurd ht1 hc), zero_add]
        have hfilt : X.1.filter (fun x => pairCount σ (X.1.erase x) = t) = X.1.filter (fun x => σ.val x ∈ X.1) := by
          ext x; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hxX, hct⟩; refine ⟨hxX, ?_⟩
            by_contra hσx; rw [herase x hxX, ite_eq_right_iff.mpr (fun hc => absurd hc hσx), ht1] at hct; omega
          · rintro ⟨hxX, hσx⟩; exact ⟨hxX, by rw [herase x hxX, ite_eq_left_iff.mpr (fun hc => absurd hσx hc), ht1]; omega⟩
        rw [hfilt]; omega
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc ht0), ite_eq_right_iff.mpr (fun hc => absurd hc ht1), add_zero]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; have hx1 := Finset.mem_filter.mp hx
        rw [herase x hx1.1] at hx1
        by_cases hσx : σ.val x ∈ X.1
        · rw [ite_eq_left_iff.mpr (fun hc => absurd hσx hc)] at hx1
          have hpos : 1 ≤ pairCount σ X.1 := by
            have hge2 : 2 ≤ (X.1.filter (fun y => σ.val y ∈ X.1)).card := by
              have hsub : ({x, σ.val x} : Finset _) ⊆ X.1.filter (fun y => σ.val y ∈ X.1) := by
                intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl <;> exact Finset.mem_filter.mpr (by simp [hx1.1, hσx, σ.apply_apply])
              calc 2 = ({x, σ.val x} : Finset _).card := (Finset.card_pair (σ.ne_self x).symm).symm
                _ ≤ _ := Finset.card_le_card hsub
            omega
          omega
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hσx)] at hx1; exact ht0 hx1.2
  rw [hswap] at hsum0; simp_rw [hcnt] at hsum0
  have hsplit : ∑ X : SubK n (k + 1), h X *
      (((if pairCount σ X.1 = t then k + 1 - 2 * t else 0) + (if pairCount σ X.1 = t + 1 then 2 * (t + 1) else 0) : ℕ) : ℝ) =
      ((k + 1 - 2 * t : ℕ) : ℝ) * G_pairs σ h t + 2 * ((t + 1 : ℕ) : ℝ) * G_pairs σ h (t + 1) := by
    unfold G_pairs
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    push_cast
    by_cases h1 : pairCount σ X.1 = t <;> by_cases h2 : pairCount σ X.1 = t + 1 <;>
      simp [h1, h2] <;> ring
  linarith

/-- `T_inc n c (jUp n m (2 * c) h) = 0` for odd `m` and `h ∈ jHarm n m`. -/
lemma T_inc_jUp_odd_eq_zero {n c m : ℕ} (hodd : Odd m) {h : JVec n m} (hh : h ∈ jHarm n m) :
    T_inc n c (jUp n m (2 * c) h) = 0 := by
  obtain ⟨r, rfl⟩ := hodd
  have hG0 : ∀ (σ : PM n) (t : ℕ), G_pairs σ h t = 0 := by
    intro σ t
    by_cases ht : r < t
    · unfold G_pairs; refine Finset.sum_eq_zero fun X _ => ?_
      have h2 := two_mul_pairCount σ X.1
      have hle : (X.1.filter (fun x => σ.val x ∈ X.1)).card ≤ 2 * r + 1 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq X.2
      have hne : pairCount σ X.1 ≠ t := by omega
      simp only [hne, ↓reduceIte]
    · obtain ⟨d, rfl⟩ : ∃ d, t = r - d := ⟨r - t, by omega⟩
      induction d with
      | zero =>
        simp only [Nat.sub_zero]
        have hrec := jHarm_pairs_rec σ hh r
        have hnext : G_pairs σ h (r + 1) = 0 := by
          unfold G_pairs; refine Finset.sum_eq_zero fun X _ => ?_
          have h2 := two_mul_pairCount σ X.1
          have hle : (X.1.filter (fun x => σ.val x ∈ X.1)).card ≤ 2 * r + 1 :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq X.2
          have hne : pairCount σ X.1 ≠ r + 1 := by omega
          simp only [hne, ↓reduceIte]
        rw [hnext, mul_zero, add_zero] at hrec
        have hpos : ((2 * r + 1 - 2 * r : ℕ) : ℝ) ≠ 0 := by norm_num
        exact (mul_eq_zero.mp hrec).resolve_left hpos
      | succ d ih =>
        by_cases hdr : r ≤ d
        · rw [show r - (d + 1) = r - d by omega]; exact ih (by omega)
        · have hrec := jHarm_pairs_rec σ hh (r - (d + 1))
          rw [show r - (d + 1) + 1 = r - d by omega, ih (by omega), mul_zero, add_zero] at hrec
          have hpos : ((2 * r + 1 - 2 * (r - (d + 1)) : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (show 2 * r + 1 - 2 * (r - (d + 1)) ≠ 0 by omega)
          exact (mul_eq_zero.mp hrec).resolve_left hpos
  ext σ
  change (∑ S : SubK n (2 * c), if preservesSet σ S.1 then
      (∑ X : SubK n (2 * r + 1), if X.1 ⊆ S.1 then h X else 0) else 0) = 0
  have h1 : ∀ S : SubK n (2 * c),
      (if preservesSet σ S.1 then ∑ X : SubK n (2 * r + 1), if X.1 ⊆ S.1 then h X else 0 else 0) =
      ∑ X : SubK n (2 * r + 1), if preservesSet σ S.1 ∧ X.1 ⊆ S.1 then h X else 0 := fun S => by
    by_cases hS : preservesSet σ S.1 <;> simp [hS]
  simp_rw [h1]; rw [Finset.sum_comm]
  have h2 : ∀ X : SubK n (2 * r + 1),
      (∑ S : SubK n (2 * c), if preservesSet σ S.1 ∧ X.1 ⊆ S.1 then h X else 0) =
      h X * (if (2 * r + 1) - pairCount σ X.1 ≤ c then
        (Nat.choose (n - ((2 * r + 1) - pairCount σ X.1)) (c - ((2 * r + 1) - pairCount σ X.1)) : ℝ) else 0) := fun X => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_preserves_superset σ X.1, X.2]
    split_ifs <;> ring
  simp_rw [h2]
  have hgroup : (∑ X : SubK n (2 * r + 1), h X * (if (2 * r + 1) - pairCount σ X.1 ≤ c then
        (Nat.choose (n - ((2 * r + 1) - pairCount σ X.1)) (c - ((2 * r + 1) - pairCount σ X.1)) : ℝ) else 0)) =
      ∑ t ∈ Finset.range (r + 1),
        (if (2 * r + 1) - t ≤ c then (Nat.choose (n - ((2 * r + 1) - t)) (c - ((2 * r + 1) - t)) : ℝ) else 0) *
        G_pairs σ h t := by
    unfold G_pairs; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    have hle : pairCount σ X.1 ≤ r := by
      have h2' := two_mul_pairCount σ X.1
      have hle' : (X.1.filter (fun x => σ.val x ∈ X.1)).card ≤ 2 * r + 1 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq X.2
      omega
    rw [Finset.sum_eq_single (pairCount σ X.1)]
    · simp [mul_comm]
    · intro t _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hgroup]
  exact Finset.sum_eq_zero fun t _ => by rw [hG0 σ t, mul_zero]

/-- `T_inc n c (jUp n (2 * r) (2 * c) h) = C(n - 2r, c - r) • T_inc n r h` for `r ≤ c ≤ n` and `h ∈ jHarm n (2 * r)`. -/
lemma T_inc_jUp_even {n c r : ℕ} (hrc : r ≤ c) (h2rn : 2 * r ≤ n) {h : JVec n (2 * r)} (hh : h ∈ jHarm n (2 * r)) :
    T_inc n c (jUp n (2 * r) (2 * c) h) = (Nat.choose (n - 2 * r) (c - r) : ℝ) • T_inc n r h := by
  have hG_form : ∀ (σ : PM n) (t : ℕ), t ≤ r →
      G_pairs σ h t = (-1 : ℝ) ^ (r - t) * (Nat.choose r t : ℝ) * G_pairs σ h r := by
    intro σ t ht
    obtain ⟨d, rfl⟩ : ∃ d, t = r - d := ⟨r - t, by omega⟩
    induction d with
    | zero => simp
    | succ d ih =>
      by_cases hdr : r ≤ d
      · rw [show r - (d + 1) = r - d by omega]; exact ih (by omega)
      · cases r with
        | zero => omega
        | succ r' =>
          have hhh : h ∈ jHarm n ((2 * r' + 1) + 1) := hh
          have hrec := jHarm_pairs_rec σ hhh (r' + 1 - (d + 1))
          have hsucc : r' + 1 - (d + 1) + 1 = r' + 1 - d := by omega
          rw [hsucc, ih (by omega)] at hrec
          have hsub1 : r' + 1 - (r' + 1 - (d + 1)) = d + 1 := by omega
          have hsub2 : r' + 1 - (r' + 1 - d) = d := by omega
          have h2sub : 2 * r' + 1 + 1 - 2 * (r' + 1 - (d + 1)) = 2 * (d + 1) := by omega
          rw [hsub2, h2sub] at hrec
          have hch : Nat.choose (r' + 1) (r' + 1 - d) * (r' + 1 - d) =
              Nat.choose (r' + 1) (r' + 1 - (d + 1)) * (d + 1) := by
            have := Nat.choose_succ_right_eq (r' + 1) (r' + 1 - (d + 1))
            rw [hsucc, show r' + 1 - (r' + 1 - (d + 1)) = d + 1 by omega] at this
            exact this
          have hchR : (Nat.choose (r' + 1) (r' + 1 - d) : ℝ) * ((r' + 1 - d : ℕ) : ℝ) =
              (Nat.choose (r' + 1) (r' + 1 - (d + 1)) : ℝ) * ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hch
          have hpos : (2 * ((d + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
          have hmul : (2 * ((d + 1 : ℕ) : ℝ)) * G_pairs σ h (r' + 1 - (d + 1)) =
              (2 * ((d + 1 : ℕ) : ℝ)) * ((-1 : ℝ) ^ (d + 1) * (Nat.choose (r' + 1) (r' + 1 - (d + 1)) : ℝ) * G_pairs σ h (r' + 1)) := by
            have hpow : (-1 : ℝ) ^ (d + 1) = -((-1 : ℝ) ^ d) := by rw [pow_succ]; ring
            have h2cast : ((2 * (d + 1) : ℕ) : ℝ) = 2 * ((d + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [h2cast] at hrec
            have h1 : 2 * ((r' + 1 - d : ℕ) : ℝ) * ((-1 : ℝ) ^ d * (Nat.choose (r' + 1) (r' + 1 - d) : ℝ) * G_pairs σ h (r' + 1)) =
                2 * ((d + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ d * (Nat.choose (r' + 1) (r' + 1 - (d + 1)) : ℝ) * G_pairs σ h (r' + 1)) := by
              calc 2 * ((r' + 1 - d : ℕ) : ℝ) * ((-1 : ℝ) ^ d * (Nat.choose (r' + 1) (r' + 1 - d) : ℝ) * G_pairs σ h (r' + 1))
                  = 2 * (-1 : ℝ) ^ d * ((Nat.choose (r' + 1) (r' + 1 - d) : ℝ) * ((r' + 1 - d : ℕ) : ℝ)) * G_pairs σ h (r' + 1) := by ring
                _ = 2 * (-1 : ℝ) ^ d * ((Nat.choose (r' + 1) (r' + 1 - (d + 1)) : ℝ) * ((d + 1 : ℕ) : ℝ)) * G_pairs σ h (r' + 1) := by rw [hchR]
                _ = _ := by ring
            rw [hpow]; linarith
          rw [hsub1]; exact mul_left_cancel₀ hpos hmul
  ext σ
  simp only [PiLp.smul_apply, smul_eq_mul]
  change (∑ S : SubK n (2 * c), if preservesSet σ S.1 then
      (∑ X : SubK n (2 * r), if X.1 ⊆ S.1 then h X else 0) else 0) =
      (Nat.choose (n - 2 * r) (c - r) : ℝ) * ∑ X : SubK n (2 * r), if preservesSet σ X.1 then h X else 0
  have h1 : ∀ S : SubK n (2 * c),
      (if preservesSet σ S.1 then ∑ X : SubK n (2 * r), if X.1 ⊆ S.1 then h X else 0 else 0) =
      ∑ X : SubK n (2 * r), if preservesSet σ S.1 ∧ X.1 ⊆ S.1 then h X else 0 := fun S => by
    by_cases hS : preservesSet σ S.1 <;> simp [hS]
  simp_rw [h1]; rw [Finset.sum_comm]
  have h2 : ∀ X : SubK n (2 * r),
      (∑ S : SubK n (2 * c), if preservesSet σ S.1 ∧ X.1 ⊆ S.1 then h X else 0) =
      h X * (if 2 * r - pairCount σ X.1 ≤ c then
        (Nat.choose (n - (2 * r - pairCount σ X.1)) (c - (2 * r - pairCount σ X.1)) : ℝ) else 0) := fun X => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_preserves_superset σ X.1, X.2]
    split_ifs <;> ring
  simp_rw [h2]
  have hgroup : (∑ X : SubK n (2 * r), h X * (if 2 * r - pairCount σ X.1 ≤ c then
        (Nat.choose (n - (2 * r - pairCount σ X.1)) (c - (2 * r - pairCount σ X.1)) : ℝ) else 0)) =
      ∑ u ∈ Finset.range (r + 1),
        (if u ≤ c - r then (Nat.choose ((n - r) - u) ((c - r) - u) : ℝ) else 0) *
        G_pairs σ h (r - u) := by
    unfold G_pairs; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    have hle : pairCount σ X.1 ≤ r := by
      have h2' := two_mul_pairCount σ X.1
      have hle' : (X.1.filter (fun x => σ.val x ∈ X.1)).card ≤ 2 * r :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq X.2
      omega
    rw [Finset.sum_eq_single (r - pairCount σ X.1)]
    · have h1' : r - (r - pairCount σ X.1) = pairCount σ X.1 := by omega
      have h2' : 2 * r - pairCount σ X.1 = r + (r - pairCount σ X.1) := by omega
      have hiff : (r + (r - pairCount σ X.1) ≤ c) ↔ (r - pairCount σ X.1 ≤ c - r) := by omega
      have hsub1 : n - (r + (r - pairCount σ X.1)) = (n - r) - (r - pairCount σ X.1) := by omega
      have hsub2 : c - (r + (r - pairCount σ X.1)) = (c - r) - (r - pairCount σ X.1) := by omega
      simp only [h1', h2', hiff, hsub1, hsub2, ↓reduceIte]; ring
    · intro u hu hne
      have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hne' : pairCount σ X.1 ≠ r - u := by omega
      simp only [hne', ↓reduceIte, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hgroup]
  have hG_top : G_pairs σ h r = ∑ X : SubK n (2 * r), if preservesSet σ X.1 then h X else 0 := by
    unfold G_pairs; refine Finset.sum_congr rfl fun X _ => ?_
    have hiff : pairCount σ X.1 = r ↔ preservesSet σ X.1 := by
      have h2' := two_mul_pairCount σ X.1
      constructor
      · intro hrp x hx
        have heq : X.1.filter (fun y => σ.val y ∈ X.1) = X.1 :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [X.2]; omega)
        have hx' : x ∈ X.1.filter (fun y => σ.val y ∈ X.1) := heq.symm ▸ hx
        exact (Finset.mem_filter.mp hx').2
      · intro hpres
        have heq : X.1.filter (fun y => σ.val y ∈ X.1) = X.1 :=
          Finset.filter_true_of_mem fun y hy => hpres y hy
        rw [heq, X.2] at h2'; omega
    by_cases hp : preservesSet σ X.1
    · rw [ite_eq_left_iff.mpr (fun hc => absurd (hiff.mpr hp) hc), ite_eq_left_iff.mpr (fun hc => absurd hp hc)]
    · rw [ite_eq_right_iff.mpr (fun hc => absurd (hiff.mp hc) hp), ite_eq_right_iff.mpr (fun hc => absurd hc hp)]
  have hF : ∀ u ∈ Finset.range (r + 1),
      (if u ≤ c - r then (Nat.choose ((n - r) - u) ((c - r) - u) : ℝ) else 0) * G_pairs σ h (r - u) =
      ((-1 : ℝ) ^ u * (Nat.choose r u : ℝ) *
        (if u ≤ c - r then (Nat.choose ((n - r) - u) ((c - r) - u) : ℝ) else 0)) * G_pairs σ h r := fun u hu => by
    have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [hG_form σ (r - u) (by omega), show r - (r - u) = u by omega, Nat.choose_symm hur]; ring
  rw [Finset.sum_congr rfl hF, ← Finset.sum_mul, alt_choose_sum r (n - r) (c - r) (by omega),
      show n - r - r = n - 2 * r by omega, hG_top]

/-! ### 6. `Lemma L11` (Part 3): Intersections, Pascal Double-Factorial, and `L11_q00_bound` -/

/-- Generic cardinality of `FpfInv α` when `|α| = 2m`: equals `oddDoubleFact m`. -/
lemma card_fpfInv_of_card_even {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hcard : Fintype.card α = 2 * m) :
    Fintype.card (FpfInv α) = oddDoubleFact m := by
  rw [Fintype.card_congr (FpfInv.congr (Fintype.equivFinOfCardEq hcard)), card_PM]

/-- Generic cardinality of `FpfInv α` when `|α|` is odd: equals `0`. -/
lemma card_fpfInv_of_card_odd {α : Type*} [Fintype α] [DecidableEq α]
    (hodd : Odd (Fintype.card α)) :
    Fintype.card (FpfInv α) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun τ => ?_⟩
  let Eset : Finset (Finset α) := Finset.univ.image (fun x => ({x, τ.val x} : Finset α))
  have hfib : (Finset.univ : Finset α).card =
      ∑ e ∈ Eset, (Finset.univ.filter (fun x : α => ({x, τ.val x} : Finset α) = e)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have htwo : ∀ e ∈ Eset, (Finset.univ.filter (fun x : α => ({x, τ.val x} : Finset α) = e)).card = 2 := by
    intro e he; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
    have hfilt : Finset.univ.filter (fun x : α => ({x, τ.val x} : Finset α) = {u, τ.val u}) = {u, τ.val u} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        exact (Finset.mem_insert.mp (hp ▸ Finset.mem_insert_self x _)).imp id Finset.mem_singleton.mp
      · rintro (rfl | rfl)
        · rfl
        · rw [τ.apply_apply, Finset.pair_comm]
    rw [hfilt, Finset.card_pair (τ.ne_self u).symm]
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, Finset.card_univ] at hfib
  obtain ⟨k, hk⟩ := hodd; omega

/-- Top-level 2-piece gluing equivalence for `FpfInv α` preserving a subset `A : Finset α`. -/
private def fpfInvSplitEquiv {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) :
    { σ : FpfInv α // ∀ x ∈ A, σ.val x ∈ A } ≃ FpfInv A × FpfInv (Aᶜ : Finset α) where
  toFun s :=
    have hAc : ∀ x ∈ (Aᶜ : Finset α), s.1.val x ∈ (Aᶜ : Finset α) := fun x hx => by
      rw [Finset.mem_compl] at hx ⊢
      intro hmem; exact hx (by rw [← s.1.apply_apply x]; exact s.2 _ hmem)
    (⟨⟨fun x => ⟨s.1.val x.1, s.2 x.1 x.2⟩,
       fun x => ⟨s.1.val x.1, s.2 x.1 x.2⟩,
       fun x => Subtype.ext (s.1.apply_apply x.1),
       fun x => Subtype.ext (s.1.apply_apply x.1)⟩,
      ⟨by apply Equiv.Perm.ext; intro x; exact Subtype.ext (s.1.apply_apply x.1),
       fun x h => s.1.ne_self x.1 (congrArg Subtype.val h)⟩⟩,
     ⟨⟨fun x => ⟨s.1.val x.1, hAc x.1 x.2⟩,
       fun x => ⟨s.1.val x.1, hAc x.1 x.2⟩,
       fun x => Subtype.ext (s.1.apply_apply x.1),
       fun x => Subtype.ext (s.1.apply_apply x.1)⟩,
      ⟨by apply Equiv.Perm.ext; intro x; exact Subtype.ext (s.1.apply_apply x.1),
       fun x h => s.1.ne_self x.1 (congrArg Subtype.val h)⟩⟩)
  invFun p :=
    let g : α → α := fun x =>
      if hx : x ∈ A then (p.1.val ⟨x, hx⟩).1 else (p.2.val ⟨x, Finset.mem_compl.mpr hx⟩).1
    have hg_inv : ∀ x, g (g x) = x := fun x => by
      dsimp only [g]
      by_cases hx : x ∈ A
      · simp only [hx, ↓reduceDIte]
        have h1 : (p.1.val ⟨x, hx⟩).1 ∈ A := (p.1.val ⟨x, hx⟩).2
        simp only [h1, ↓reduceDIte]
        exact congrArg Subtype.val (p.1.apply_apply ⟨x, hx⟩)
      · simp only [hx, ↓reduceDIte]
        have h2 : (p.2.val ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ A :=
          Finset.mem_compl.mp (p.2.val ⟨x, Finset.mem_compl.mpr hx⟩).2
        simp only [h2, ↓reduceDIte]
        exact congrArg Subtype.val (p.2.apply_apply ⟨x, Finset.mem_compl.mpr hx⟩)
    ⟨⟨⟨g, g, hg_inv, hg_inv⟩,
      ⟨by apply Equiv.Perm.ext; intro x; exact hg_inv x,
       fun x h => by
         dsimp only [Equiv.coe_fn_mk, g] at h
         by_cases hx : x ∈ A
         · simp only [hx, ↓reduceDIte] at h
           exact p.1.ne_self ⟨x, hx⟩ (Subtype.ext h)
         · simp only [hx, ↓reduceDIte] at h
           exact p.2.ne_self ⟨x, Finset.mem_compl.mpr hx⟩ (Subtype.ext h)⟩⟩,
     fun x hx => by
       show g x ∈ A
       dsimp only [g]; simp only [hx, ↓reduceDIte]; exact (p.1.val ⟨x, hx⟩).2⟩
  left_inv s := by
    apply Subtype.ext; apply Subtype.ext; apply Equiv.Perm.ext; intro x
    show (if hx : x ∈ A then s.1.val x else s.1.val x) = s.1.val x
    split_ifs <;> rfl
  right_inv p := by
    ext x
    · show (if hx : x.1 ∈ A then (p.1.val ⟨x.1, hx⟩).1 else _) = (p.1.val x).1
      simp only [x.2, ↓reduceDIte]
    · show (if hx : x.1 ∈ A then _ else (p.2.val ⟨x.1, Finset.mem_compl.mpr hx⟩).1) = (p.2.val x).1
      have hnot : x.1 ∉ A := Finset.mem_compl.mp x.2
      simp only [hnot, ↓reduceDIte]

/-- Number of perfect matchings preserving both `X₁` (`|X₁|=2k₁`) and `X₂` (`|X₂|=2k₂`). -/
lemma card_preserves_inter {n k₁ k₂ : ℕ} (X₁ : SubK n (2 * k₁)) (X₂ : SubK n (2 * k₂)) :
    (Finset.univ.filter (fun σ : PM n => preservesSet σ X₁.1 ∧ preservesSet σ X₂.1)).card =
      if Even (X₁.1 ∩ X₂.1).card then
        let t := (X₁.1 ∩ X₂.1).card / 2
        oddDoubleFact t * oddDoubleFact (k₁ - t) * oddDoubleFact (k₂ - t) *
          oddDoubleFact (n + t - k₁ - k₂)
      else 0 := by
  let A₁ : Finset X₁.1 := Finset.univ.filter (fun x : X₁.1 => x.1 ∈ X₂.1)
  let A₂ : Finset (X₁.1ᶜ : Finset (Fin (2 * n))) := Finset.univ.filter (fun x => x.1 ∈ X₂.1)
  have hcard_eq : (Finset.univ.filter (fun σ : PM n => preservesSet σ X₁.1 ∧ preservesSet σ X₂.1)).card =
      Fintype.card (FpfInv A₁) * Fintype.card (FpfInv (A₁ᶜ : Finset X₁.1)) *
      Fintype.card (FpfInv A₂) * Fintype.card (FpfInv (A₂ᶜ : Finset (X₁.1ᶜ : Finset (Fin (2 * n))))) := by
    rw [← Fintype.card_subtype]
    let e1 : { σ : PM n // preservesSet σ X₁.1 ∧ preservesSet σ X₂.1 } ≃
        { p : FpfInv X₁.1 × FpfInv (X₁.1ᶜ : Finset (Fin (2 * n))) //
            (∀ x ∈ A₁, p.1.val x ∈ A₁) ∧ (∀ x ∈ A₂, p.2.val x ∈ A₂) } :=
      { toFun := fun ⟨σ, h1, h2⟩ =>
          ⟨fpfInvSplitEquiv X₁.1 ⟨σ, h1⟩,
           ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 x.1 (Finset.mem_filter.mp hx).2⟩,
            fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 x.1 (Finset.mem_filter.mp hx).2⟩⟩⟩
        invFun := fun ⟨p, hp1, hp2⟩ =>
          let s := (fpfInvSplitEquiv X₁.1).symm p
          ⟨s.1, s.2, fun x hx => by
            by_cases hx1 : x ∈ X₁.1
            · have hmem : (⟨x, hx1⟩ : X₁.1) ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
              have hres := (Finset.mem_filter.mp (hp1 _ hmem)).2
              have hval : s.1.val x = (p.1.val ⟨x, hx1⟩).1 := by
                show (if h : x ∈ X₁.1 then (p.1.val ⟨x, h⟩).1 else _) = _
                simp only [hx1, ↓reduceDIte]
              rwa [hval]
            · have hmem : (⟨x, Finset.mem_compl.mpr hx1⟩ : (X₁.1ᶜ : Finset _)) ∈ A₂ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
              have hres := (Finset.mem_filter.mp (hp2 _ hmem)).2
              have hval : s.1.val x = (p.2.val ⟨x, Finset.mem_compl.mpr hx1⟩).1 := by
                show (if h : x ∈ X₁.1 then _ else (p.2.val ⟨x, Finset.mem_compl.mpr h⟩).1) = _
                simp only [hx1, ↓reduceDIte]
              rwa [hval]⟩
        left_inv := fun ⟨σ, h1, h2⟩ => by
          apply Subtype.ext
          show ((fpfInvSplitEquiv X₁.1).symm ((fpfInvSplitEquiv X₁.1) ⟨σ, h1⟩)).1 = σ
          exact congrArg Subtype.val ((fpfInvSplitEquiv X₁.1).left_inv ⟨σ, h1⟩)
        right_inv := fun ⟨p, hp1, hp2⟩ => by
          apply Subtype.ext
          exact (fpfInvSplitEquiv X₁.1).right_inv p }
    let e2 : { p : FpfInv X₁.1 × FpfInv (X₁.1ᶜ : Finset (Fin (2 * n))) //
            (∀ x ∈ A₁, p.1.val x ∈ A₁) ∧ (∀ x ∈ A₂, p.2.val x ∈ A₂) } ≃
        { τ₁ : FpfInv X₁.1 // ∀ x ∈ A₁, τ₁.val x ∈ A₁ } ×
        { τ₂ : FpfInv (X₁.1ᶜ : Finset (Fin (2 * n))) // ∀ x ∈ A₂, τ₂.val x ∈ A₂ } :=
      { toFun := fun ⟨p, h1, h2⟩ => (⟨p.1, h1⟩, ⟨p.2, h2⟩)
        invFun := fun ⟨a, b⟩ => ⟨(a.1, b.1), a.2, b.2⟩
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr (e1.trans e2), Fintype.card_prod,
        Fintype.card_congr (fpfInvSplitEquiv A₁), Fintype.card_congr (fpfInvSplitEquiv A₂),
        Fintype.card_prod, Fintype.card_prod]
    ring
  have hA1_card : Fintype.card A₁ = (X₁.1 ∩ X₂.1).card := by
    rw [Fintype.card_coe]
    refine Finset.card_bij (fun x _ => x.1)
      (fun x hx => Finset.mem_inter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (Finset.mem_inter.mp hy).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hy).2⟩, rfl⟩)
  have hA2_card : Fintype.card A₂ = (X₂.1 \ X₁.1).card := by
    rw [Fintype.card_coe]
    refine Finset.card_bij (fun x _ => x.1)
      (fun x hx => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).2, Finset.mem_compl.mp x.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, Finset.mem_compl.mpr (Finset.mem_sdiff.mp hy).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hy).1⟩, rfl⟩)
  have hA1c_card : Fintype.card (A₁ᶜ : Finset X₁.1) = 2 * k₁ - (X₁.1 ∩ X₂.1).card := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_coe, X₁.2, ← Fintype.card_coe A₁, hA1_card]
  have hX2sdiff : (X₂.1 \ X₁.1).card = 2 * k₂ - (X₁.1 ∩ X₂.1).card := by
    rw [Finset.card_sdiff, Finset.inter_comm, X₂.2]
  have hA2c_card : Fintype.card (A₂ᶜ : Finset (X₁.1ᶜ : Finset (Fin (2 * n)))) =
      2 * n - 2 * k₁ - (2 * k₂ - (X₁.1 ∩ X₂.1).card) := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
        X₁.2, ← Fintype.card_coe A₂, hA2_card, hX2sdiff]
  have hinter_le1 : (X₁.1 ∩ X₂.1).card ≤ 2 * k₁ :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq X₁.2
  have hinter_le2 : (X₁.1 ∩ X₂.1).card ≤ 2 * k₂ :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq X₂.2
  have hunion_le : 2 * k₁ + 2 * k₂ - (X₁.1 ∩ X₂.1).card ≤ 2 * n := by
    have h1 := Finset.card_union_add_card_inter X₁.1 X₂.1
    have h2 : (X₁.1 ∪ X₂.1).card ≤ 2 * n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * n))
    rw [X₁.2, X₂.2] at h1; omega
  rw [hcard_eq]
  by_cases heven : Even (X₁.1 ∩ X₂.1).card
  · rw [ite_eq_left_iff.mpr (fun hc => absurd heven hc)]
    obtain ⟨t, ht⟩ := heven
    have ht_div : (X₁.1 ∩ X₂.1).card / 2 = t := by omega
    rw [ht_div]
    rw [card_fpfInv_of_card_even (m := t) (by omega),
        card_fpfInv_of_card_even (m := k₁ - t) (by omega),
        card_fpfInv_of_card_even (m := k₂ - t) (by rw [hA2_card, hX2sdiff]; omega),
        card_fpfInv_of_card_even (m := n + t - k₁ - k₂) (by rw [hA2c_card]; omega)]
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc heven)]
    have hodd : Odd (Fintype.card A₁) := by rw [hA1_card]; exact Nat.not_even_iff_odd.mp heven
    rw [card_fpfInv_of_card_odd hodd]; simp

/-- Pairwise orthogonality of `T_inc n r₁ h₁` and `T_inc n r₂ h₂` for `r₁ < r₂` and `h₂ ∈ jHarm n (2r₂)`. -/
lemma T_inc_orthog {n r₁ r₂ : ℕ} (hlt : r₁ < r₂)
    {h₁ : JVec n (2 * r₁)} {h₂ : JVec n (2 * r₂)} (hh₂ : h₂ ∈ jHarm n (2 * r₂)) :
    inner ℝ (T_inc n r₁ h₁) (T_inc n r₂ h₂) = 0 := by
  rw [inner_PMVec]
  change ∑ σ : PM n, (∑ X₁ : SubK n (2 * r₁), if preservesSet σ X₁.1 then h₁ X₁ else 0) *
      (∑ X₂ : SubK n (2 * r₂), if preservesSet σ X₂.1 then h₂ X₂ else 0) = 0
  have h1 : ∀ σ : PM n,
      (∑ X₁ : SubK n (2 * r₁), if preservesSet σ X₁.1 then h₁ X₁ else 0) *
      (∑ X₂ : SubK n (2 * r₂), if preservesSet σ X₂.1 then h₂ X₂ else 0) =
      ∑ X₁ : SubK n (2 * r₁), ∑ X₂ : SubK n (2 * r₂),
        if preservesSet σ X₁.1 ∧ preservesSet σ X₂.1 then h₁ X₁ * h₂ X₂ else 0 := fun σ => by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun X₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun X₂ _ => ?_
    by_cases hp1 : preservesSet σ X₁.1 <;> by_cases hp2 : preservesSet σ X₂.1 <;> simp [hp1, hp2]
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun X₁ _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ X₂ : SubK n (2 * r₂),
      (∑ σ : PM n, if preservesSet σ X₁.1 ∧ preservesSet σ X₂.1 then h₁ X₁ * h₂ X₂ else 0) =
      h₁ X₁ * ((if Even (X₁.1 ∩ X₂.1).card then
          let t := (X₁.1 ∩ X₂.1).card / 2
          (oddDoubleFact t * oddDoubleFact (r₁ - t) * oddDoubleFact (r₂ - t) *
            oddDoubleFact (n + t - r₁ - r₂) : ℝ)
        else 0) * h₂ X₂) := fun X₂ => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_preserves_inter X₁ X₂]
    split_ifs <;> push_cast <;> ring
  simp_rw [hinner, ← Finset.mul_sum]
  suffices hzero : (∑ X₂ : SubK n (2 * r₂),
      (if Even (X₁.1 ∩ X₂.1).card then
        let t := (X₁.1 ∩ X₂.1).card / 2
        (oddDoubleFact t * oddDoubleFact (r₁ - t) * oddDoubleFact (r₂ - t) *
          oddDoubleFact (n + t - r₁ - r₂) : ℝ)
      else 0) * h₂ X₂) = 0 by rw [hzero, mul_zero]
  have hgroup : (∑ X₂ : SubK n (2 * r₂),
      (if Even (X₁.1 ∩ X₂.1).card then
        let t := (X₁.1 ∩ X₂.1).card / 2
        (oddDoubleFact t * oddDoubleFact (r₁ - t) * oddDoubleFact (r₂ - t) *
          oddDoubleFact (n + t - r₁ - r₂) : ℝ)
      else 0) * h₂ X₂) =
      ∑ j ∈ Finset.range (2 * r₁ + 1),
        (if Even j then
          (oddDoubleFact (j / 2) * oddDoubleFact (r₁ - j / 2) * oddDoubleFact (r₂ - j / 2) *
            oddDoubleFact (n + j / 2 - r₁ - r₂) : ℝ)
        else 0) * F_inter h₂ X₁.1 j := by
    unfold F_inter; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X₂ _ => ?_
    have hle : (X₂.1 ∩ X₁.1).card ≤ 2 * r₁ :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq X₁.2
    rw [Finset.sum_eq_single (X₂.1 ∩ X₁.1).card]
    · simp only [Finset.inter_comm X₁.1 X₂.1, ↓reduceIte]
    · intro j _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hgroup]
  exact Finset.sum_eq_zero fun j _ => by
    rw [jHarm_inter_eq_zero_of_lt hh₂ (by rw [X₁.2]; omega), mul_zero]

/-- Double factorial identity: `(2r)! = 2^r * r! * oddDoubleFact r`. -/
lemma two_mul_factorial_eq (r : ℕ) :
    (2 * r).factorial = 2 ^ r * r.factorial * oddDoubleFact r := by
  induction r with
  | zero => decide
  | succ r ih =>
    have h1 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ, ih, pow_succ, Nat.factorial_succ]
    change (2 * r + 1 + 1) * ((2 * r + 1) * (2 ^ r * r.factorial * oddDoubleFact r)) =
      2 ^ r * 2 * ((r + 1) * r.factorial) * ((2 * r + 1) * oddDoubleFact r)
    ring

/-- Cancellation of odd double factorials in `C(2r, 2t)`:
    `odf(t) * odf(r - t) * C(2r, 2t) = odf(r) * C(r, t)`. -/
lemma oddDoubleFact_mul_choose_two (r t : ℕ) (ht : t ≤ r) :
    oddDoubleFact t * oddDoubleFact (r - t) * Nat.choose (2 * r) (2 * t) =
      oddDoubleFact r * Nat.choose r t := by
  have hpos : 0 < 2 ^ r * t.factorial * (r - t).factorial := by positivity
  apply Nat.mul_right_cancel hpos
  have h2pow : 2 ^ t * 2 ^ (r - t) = 2 ^ r := by rw [← pow_add, Nat.add_sub_of_le ht]
  have hsub : 2 * r - 2 * t = 2 * (r - t) := by omega
  have hc1 := Nat.choose_mul_factorial_mul_factorial (show 2 * t ≤ 2 * r by omega)
  have hc2 := Nat.choose_mul_factorial_mul_factorial ht
  rw [hsub] at hc1
  calc oddDoubleFact t * oddDoubleFact (r - t) * Nat.choose (2 * r) (2 * t) *
        (2 ^ r * t.factorial * (r - t).factorial)
      = Nat.choose (2 * r) (2 * t) * (2 ^ t * t.factorial * oddDoubleFact t) *
        (2 ^ (r - t) * (r - t).factorial * oddDoubleFact (r - t)) := by
          rw [← h2pow]; ring
    _ = Nat.choose (2 * r) (2 * t) * (2 * t).factorial * (2 * (r - t)).factorial := by
          rw [← two_mul_factorial_eq t, ← two_mul_factorial_eq (r - t)]
    _ = (2 * r).factorial := hc1
    _ = 2 ^ r * r.factorial * oddDoubleFact r := two_mul_factorial_eq r
    _ = 2 ^ r * (Nat.choose r t * t.factorial * (r - t).factorial) * oddDoubleFact r := by rw [hc2]
    _ = oddDoubleFact r * Nat.choose r t * (2 ^ r * t.factorial * (r - t).factorial) := by ring

/-- Pascal odd-double-factorial identity (division-free in `ℕ`):
    `(∑_{u=0}^r C(r, u) * odf(u) * odf(A - u)) * (A - r)! = 2^r * A! * odf(A - r)` for `r ≤ A`. -/
lemma pascal_oddDoubleFact : ∀ (r A : ℕ), r ≤ A →
    (∑ u ∈ Finset.range (r + 1), Nat.choose r u * oddDoubleFact u * oddDoubleFact (A - u)) *
      (A - r).factorial =
    2 ^ r * A.factorial * oddDoubleFact (A - r) := by
  intro r
  induction r with
  | zero => intro A _; simp [oddDoubleFact, mul_comm]
  | succ r ih =>
    intro A hrA
    have hrec : (∑ u ∈ Finset.range (r + 2), Nat.choose (r + 1) u * oddDoubleFact u * oddDoubleFact (A - u)) =
        2 * A * (∑ u ∈ Finset.range (r + 1), Nat.choose r u * oddDoubleFact u * oddDoubleFact (A - 1 - u)) := by
      rw [Finset.sum_range_succ']
      have hterm : ∀ u ∈ Finset.range (r + 1),
          Nat.choose (r + 1) (u + 1) * oddDoubleFact (u + 1) * oddDoubleFact (A - (u + 1)) =
          Nat.choose r (u + 1) * oddDoubleFact (u + 1) * oddDoubleFact (A - (u + 1)) +
          Nat.choose r u * oddDoubleFact (u + 1) * oddDoubleFact (A - 1 - u) := fun u _ => by
        rw [Nat.choose_succ_succ r u, show A - (u + 1) = A - 1 - u by omega]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hfirst : (∑ u ∈ Finset.range (r + 1),
            Nat.choose r (u + 1) * oddDoubleFact (u + 1) * oddDoubleFact (A - (u + 1))) +
          Nat.choose (r + 1) 0 * oddDoubleFact 0 * oddDoubleFact (A - 0) =
          ∑ u ∈ Finset.range (r + 1), Nat.choose r u * oddDoubleFact u * oddDoubleFact (A - u) := by
        have hshift := Finset.sum_range_succ'
          (fun u => Nat.choose r u * oddDoubleFact u * oddDoubleFact (A - u)) (r + 1)
        have hlast : Nat.choose r (r + 1) * oddDoubleFact (r + 1) * oddDoubleFact (A - (r + 1)) = 0 := by
          rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        rw [Finset.sum_range_succ, hlast, add_zero] at hshift
        simp only [Nat.choose_zero_right, Nat.sub_zero] at hshift ⊢
        linarith
      have hcomb : (∑ u ∈ Finset.range (r + 1), Nat.choose r u * oddDoubleFact u * oddDoubleFact (A - u)) +
          (∑ u ∈ Finset.range (r + 1), Nat.choose r u * oddDoubleFact (u + 1) * oddDoubleFact (A - 1 - u)) =
          2 * A * (∑ u ∈ Finset.range (r + 1), Nat.choose r u * oddDoubleFact u * oddDoubleFact (A - 1 - u)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        have hAu : A - u = (A - 1 - u) + 1 := by omega
        rw [hAu]
        change Nat.choose r u * oddDoubleFact u * ((2 * (A - 1 - u) + 1) * oddDoubleFact (A - 1 - u)) +
          Nat.choose r u * ((2 * u + 1) * oddDoubleFact u) * oddDoubleFact (A - 1 - u) =
          2 * A * (Nat.choose r u * oddDoubleFact u * oddDoubleFact (A - 1 - u))
        have hsum2 : (2 * (A - 1 - u) + 1) + (2 * u + 1) = 2 * A := by omega
        calc Nat.choose r u * oddDoubleFact u * ((2 * (A - 1 - u) + 1) * oddDoubleFact (A - 1 - u)) +
              Nat.choose r u * ((2 * u + 1) * oddDoubleFact u) * oddDoubleFact (A - 1 - u)
            = ((2 * (A - 1 - u) + 1) + (2 * u + 1)) *
                (Nat.choose r u * oddDoubleFact u * oddDoubleFact (A - 1 - u)) := by ring
          _ = 2 * A * (Nat.choose r u * oddDoubleFact u * oddDoubleFact (A - 1 - u)) := by rw [hsum2]
      linarith
    rw [hrec, mul_assoc]
    have hsub : A - (r + 1) = (A - 1) - r := by omega
    rw [hsub, ih (A - 1) (by omega)]
    have hAfact : A * (A - 1).factorial = A.factorial := by
      cases A with
      | zero => omega
      | succ A' => exact Nat.factorial_succ A' |>.symm
    calc 2 * A * (2 ^ r * (A - 1).factorial * oddDoubleFact (A - 1 - r))
        = 2 ^ (r + 1) * (A * (A - 1).factorial) * oddDoubleFact (A - 1 - r) := by rw [pow_succ]; ring
      _ = 2 ^ (r + 1) * A.factorial * oddDoubleFact (A - 1 - r) := by rw [hAfact]

/-- Exact squared norm of `T_inc n r h` for `h ∈ jHarm n (2 * r)` (`2 * r ≤ n`), division-free:
    `r! * (n - 2r)! * ‖T_inc n r h‖² = (2r)! * (n - r)! * odf(n - 2r) * ‖h‖²`. -/
lemma norm_sq_T_inc_harmonic {n r : ℕ} (h2rn : 2 * r ≤ n)
    {h : JVec n (2 * r)} (hh : h ∈ jHarm n (2 * r)) :
    (r.factorial : ℝ) * ((n - 2 * r).factorial : ℝ) * ‖T_inc n r h‖ ^ 2 =
      ((2 * r).factorial : ℝ) * ((n - r).factorial : ℝ) * (oddDoubleFact (n - 2 * r) : ℝ) * ‖h‖ ^ 2 := by
  have hnorm : ‖T_inc n r h‖ ^ 2 =
      ((oddDoubleFact r * ∑ u ∈ Finset.range (r + 1),
          Nat.choose r u * oddDoubleFact u * oddDoubleFact ((n - r) - u) : ℕ) : ℝ) * ‖h‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_PMVec, norm_sq_JVec, Finset.mul_sum]
    change ∑ σ : PM n, (∑ X₁ : SubK n (2 * r), if preservesSet σ X₁.1 then h X₁ else 0) *
        (∑ X₂ : SubK n (2 * r), if preservesSet σ X₂.1 then h X₂ else 0) =
        ∑ X₁ : SubK n (2 * r), ((oddDoubleFact r * ∑ u ∈ Finset.range (r + 1),
          Nat.choose r u * oddDoubleFact u * oddDoubleFact ((n - r) - u) : ℕ) : ℝ) * (h X₁) ^ 2
    have h1 : ∀ σ : PM n,
        (∑ X₁ : SubK n (2 * r), if preservesSet σ X₁.1 then h X₁ else 0) *
        (∑ X₂ : SubK n (2 * r), if preservesSet σ X₂.1 then h X₂ else 0) =
        ∑ X₁ : SubK n (2 * r), ∑ X₂ : SubK n (2 * r),
          if preservesSet σ X₁.1 ∧ preservesSet σ X₂.1 then h X₁ * h X₂ else 0 := fun σ => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun X₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun X₂ _ => ?_
      by_cases hp1 : preservesSet σ X₁.1 <;> by_cases hp2 : preservesSet σ X₂.1 <;> simp [hp1, hp2]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X₁ _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ X₂ : SubK n (2 * r),
        (∑ σ : PM n, if preservesSet σ X₁.1 ∧ preservesSet σ X₂.1 then h X₁ * h X₂ else 0) =
        h X₁ * ((if Even (X₁.1 ∩ X₂.1).card then
            let t := (X₁.1 ∩ X₂.1).card / 2
            (oddDoubleFact t * oddDoubleFact (r - t) * oddDoubleFact (r - t) *
              oddDoubleFact (n + t - r - r) : ℝ)
          else 0) * h X₂) := fun X₂ => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_preserves_inter X₁ X₂]
      split_ifs <;> push_cast <;> ring
    simp_rw [hinner, ← Finset.mul_sum]
    have hgroup : (∑ X₂ : SubK n (2 * r),
        (if Even (X₁.1 ∩ X₂.1).card then
          let t := (X₁.1 ∩ X₂.1).card / 2
          (oddDoubleFact t * oddDoubleFact (r - t) * oddDoubleFact (r - t) *
            oddDoubleFact (n + t - r - r) : ℝ)
        else 0) * h X₂) =
        ∑ t ∈ Finset.range (r + 1),
          (oddDoubleFact t * oddDoubleFact (r - t) * oddDoubleFact (r - t) *
            oddDoubleFact (n + t - r - r) : ℝ) * F_inter h X₁.1 (2 * t) := by
      unfold F_inter; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun X₂ _ => ?_
      have hle : (X₂.1 ∩ X₁.1).card ≤ 2 * r :=
        (Finset.card_le_card Finset.inter_subset_right).trans_eq X₁.2
      rw [Finset.inter_comm X₁.1 X₂.1]
      by_cases hev : Even (X₂.1 ∩ X₁.1).card
      · obtain ⟨t0, ht0⟩ := hev
        have hdiv : (X₂.1 ∩ X₁.1).card / 2 = t0 := by omega
        have heq2 : (X₂.1 ∩ X₁.1).card = 2 * t0 := by omega
        rw [ite_eq_left_iff.mpr (fun hc => absurd ⟨t0, ht0⟩ hc), hdiv]
        rw [Finset.sum_eq_single t0]
        · simp [heq2]
        · intro t _ hne; have : (X₂.1 ∩ X₁.1).card ≠ 2 * t := by omega
          simp [this]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hev), zero_mul]
        symm; refine Finset.sum_eq_zero fun t _ => ?_
        have hne : (X₂.1 ∩ X₁.1).card ≠ 2 * t := fun h => hev ⟨t, by omega⟩
        simp [hne]
    rw [hgroup]
    have hF : ∀ t ∈ Finset.range (r + 1),
        (oddDoubleFact t * oddDoubleFact (r - t) * oddDoubleFact (r - t) *
          oddDoubleFact (n + t - r - r) : ℝ) * F_inter h X₁.1 (2 * t) =
        ((oddDoubleFact r * (Nat.choose r (r - t) * oddDoubleFact (r - t) *
          oddDoubleFact ((n - r) - (r - t))) : ℕ) : ℝ) * h X₁ := fun t ht => by
      have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [jHarm_inter_eq_binom hh X₁ (2 * t) (by omega)]
      have hsign : (-1 : ℝ) ^ (2 * r - 2 * t) = 1 := by
        rw [show 2 * r - 2 * t = 2 * (r - t) by omega, pow_mul]; norm_num
      rw [hsign, one_mul]
      have hnat : oddDoubleFact t * oddDoubleFact (r - t) * oddDoubleFact (r - t) *
          oddDoubleFact (n + t - r - r) * Nat.choose (2 * r) (2 * t) =
          oddDoubleFact r * (Nat.choose r (r - t) * oddDoubleFact (r - t) *
            oddDoubleFact ((n - r) - (r - t))) := by
        have h1 := oddDoubleFact_mul_choose_two r t htr
        have h2 : Nat.choose r t = Nat.choose r (r - t) := (Nat.choose_symm htr).symm
        have h3 : n + t - r - r = (n - r) - (r - t) := by omega
        rw [h3, ← h2]
        calc oddDoubleFact t * oddDoubleFact (r - t) * oddDoubleFact (r - t) *
              oddDoubleFact (n - r - (r - t)) * Nat.choose (2 * r) (2 * t)
            = (oddDoubleFact t * oddDoubleFact (r - t) * Nat.choose (2 * r) (2 * t)) *
              oddDoubleFact (r - t) * oddDoubleFact (n - r - (r - t)) := by ring
          _ = (oddDoubleFact r * Nat.choose r t) *
              oddDoubleFact (r - t) * oddDoubleFact (n - r - (r - t)) := by rw [h1]
          _ = _ := by ring
      have hnatR : ((oddDoubleFact t * oddDoubleFact (r - t) * oddDoubleFact (r - t) *
          oddDoubleFact (n + t - r - r) * Nat.choose (2 * r) (2 * t) : ℕ) : ℝ) =
          ((oddDoubleFact r * (Nat.choose r (r - t) * oddDoubleFact (r - t) *
            oddDoubleFact ((n - r) - (r - t))) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hnatR ⊢
      calc (oddDoubleFact t : ℝ) * (oddDoubleFact (r - t) : ℝ) * (oddDoubleFact (r - t) : ℝ) *
            (oddDoubleFact (n + t - r - r) : ℝ) * ((Nat.choose (2 * r) (2 * t) : ℝ) * h X₁)
          = ((oddDoubleFact t : ℝ) * (oddDoubleFact (r - t) : ℝ) * (oddDoubleFact (r - t) : ℝ) *
            (oddDoubleFact (n + t - r - r) : ℝ) * (Nat.choose (2 * r) (2 * t) : ℝ)) * h X₁ := by ring
        _ = _ := by rw [hnatR]
    rw [Finset.sum_congr rfl hF, ← Finset.sum_mul]
    have hrev : ∑ t ∈ Finset.range (r + 1),
        ((oddDoubleFact r * (Nat.choose r (r - t) * oddDoubleFact (r - t) *
          oddDoubleFact ((n - r) - (r - t))) : ℕ) : ℝ) =
        ((oddDoubleFact r * ∑ u ∈ Finset.range (r + 1),
          Nat.choose r u * oddDoubleFact u * oddDoubleFact ((n - r) - u) : ℕ) : ℝ) := by
      push_cast; rw [Finset.mul_sum]
      exact Finset.sum_range_reflect
        (fun u => (oddDoubleFact r : ℝ) * ((Nat.choose r u : ℝ) * (oddDoubleFact u : ℝ) *
          (oddDoubleFact ((n - r) - u) : ℝ))) (r + 1) |>.trans (by
            refine Finset.sum_congr rfl fun t _ => ?_; simp)
    rw [hrev]; ring
  rw [hnorm]
  have hpas := pascal_oddDoubleFact r (n - r) (by omega)
  have hsub : n - r - r = n - 2 * r := by omega
  rw [hsub] at hpas
  have hnat : r.factorial * (n - 2 * r).factorial *
      (oddDoubleFact r * ∑ u ∈ Finset.range (r + 1),
        Nat.choose r u * oddDoubleFact u * oddDoubleFact ((n - r) - u)) =
      (2 * r).factorial * (n - r).factorial * oddDoubleFact (n - 2 * r) := by
    calc r.factorial * (n - 2 * r).factorial *
          (oddDoubleFact r * ∑ u ∈ Finset.range (r + 1),
            Nat.choose r u * oddDoubleFact u * oddDoubleFact ((n - r) - u))
        = r.factorial * oddDoubleFact r *
          ((∑ u ∈ Finset.range (r + 1),
            Nat.choose r u * oddDoubleFact u * oddDoubleFact ((n - r) - u)) *
            (n - 2 * r).factorial) := by ring
      _ = r.factorial * oddDoubleFact r * (2 ^ r * (n - r).factorial * oddDoubleFact (n - 2 * r)) := by
          rw [hpas]
      _ = (2 ^ r * r.factorial * oddDoubleFact r) * (n - r).factorial * oddDoubleFact (n - 2 * r) := by ring
      _ = (2 * r).factorial * (n - r).factorial * oddDoubleFact (n - 2 * r) := by
          rw [← two_mul_factorial_eq r]
  have hnatR : ((r.factorial : ℝ) * ((n - 2 * r).factorial : ℝ)) *
      ((oddDoubleFact r * ∑ u ∈ Finset.range (r + 1),
        Nat.choose r u * oddDoubleFact u * oddDoubleFact ((n - r) - u) : ℕ) : ℝ) =
      ((2 * r).factorial : ℝ) * ((n - r).factorial : ℝ) * (oddDoubleFact (n - 2 * r) : ℝ) := by
    exact_mod_cast hnat
  calc (r.factorial : ℝ) * ((n - 2 * r).factorial : ℝ) *
        (((oddDoubleFact r * ∑ u ∈ Finset.range (r + 1),
          Nat.choose r u * oddDoubleFact u * oddDoubleFact ((n - r) - u) : ℕ) : ℝ) * ‖h‖ ^ 2)
      = ((r.factorial : ℝ) * ((n - 2 * r).factorial : ℝ) *
          ((oddDoubleFact r * ∑ u ∈ Finset.range (r + 1),
            Nat.choose r u * oddDoubleFact u * oddDoubleFact ((n - r) - u) : ℕ) : ℝ)) * ‖h‖ ^ 2 := by ring
    _ = _ := by rw [hnatR]

/-- Auxiliary ratio product `∏_{j=0}^{r-1} 2(m - j) / (2(m - j) - 1)`. -/
def prodTwoDivOdd (m r : ℕ) : ℝ :=
  ∏ j ∈ Finset.range r, (2 * ((m - j : ℕ) : ℝ)) / (2 * ((m - j : ℕ) : ℝ) - 1)

lemma prodTwoDivOdd_nonneg (m r : ℕ) (hrm : r ≤ m) : 0 ≤ prodTwoDivOdd m r := by
  unfold prodTwoDivOdd
  refine Finset.prod_nonneg fun j hj => ?_
  have hjr : j < r := Finset.mem_range.mp hj
  have hmj : (1 : ℝ) ≤ ((m - j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - j by omega)
  exact div_nonneg (by linarith) (by linarith)

lemma prodTwoDivOdd_factorial_eq (m : ℕ) : ∀ r ≤ m,
    prodTwoDivOdd m r * ((m - r).factorial : ℝ) * (oddDoubleFact m : ℝ) =
      (2 : ℝ) ^ r * (m.factorial : ℝ) * (oddDoubleFact (m - r) : ℝ) := by
  intro r
  induction r with
  | zero => intro _; simp [prodTwoDivOdd]
  | succ r ih =>
    intro hrm
    unfold prodTwoDivOdd
    rw [Finset.prod_range_succ]
    change prodTwoDivOdd m r * ((2 * ((m - r : ℕ) : ℝ)) / (2 * ((m - r : ℕ) : ℝ) - 1)) *
      ((m - (r + 1)).factorial : ℝ) * (oddDoubleFact m : ℝ) = _
    have hmr_eq : m - r = (m - (r + 1)) + 1 := by omega
    have hfact : ((m - r).factorial : ℝ) = ((m - r : ℕ) : ℝ) * ((m - (r + 1)).factorial : ℝ) := by
      have : (m - r).factorial = (m - r) * (m - (r + 1)).factorial := by
        rw [hmr_eq, Nat.factorial_succ]
      exact_mod_cast this
    have hodf : (oddDoubleFact (m - r) : ℝ) = (2 * ((m - r : ℕ) : ℝ) - 1) * (oddDoubleFact (m - (r + 1)) : ℝ) := by
      have hnat : oddDoubleFact (m - r) = (2 * (m - (r + 1)) + 1) * oddDoubleFact (m - (r + 1)) := by
        rw [hmr_eq]; rfl
      have hcast : ((2 * (m - (r + 1)) + 1 : ℕ) : ℝ) = 2 * ((m - r : ℕ) : ℝ) - 1 := by
        rw [hmr_eq]; push_cast; ring
      have hcastR : (oddDoubleFact (m - r) : ℝ) =
          ((2 * (m - (r + 1)) + 1 : ℕ) : ℝ) * (oddDoubleFact (m - (r + 1)) : ℝ) := by
        exact_mod_cast hnat
      rw [hcastR, hcast]
    have hden : 2 * ((m - r : ℕ) : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ ((m - r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - r by omega)
      linarith
    have hih := ih (by omega)
    calc prodTwoDivOdd m r * (2 * ((m - r : ℕ) : ℝ) / (2 * ((m - r : ℕ) : ℝ) - 1)) *
          ((m - (r + 1)).factorial : ℝ) * (oddDoubleFact m : ℝ)
        = (2 / (2 * ((m - r : ℕ) : ℝ) - 1)) *
          (prodTwoDivOdd m r * (((m - r : ℕ) : ℝ) * ((m - (r + 1)).factorial : ℝ)) *
            (oddDoubleFact m : ℝ)) := by ring
      _ = (2 / (2 * ((m - r : ℕ) : ℝ) - 1)) *
          ((2 : ℝ) ^ r * (m.factorial : ℝ) * (oddDoubleFact (m - r) : ℝ)) := by rw [← hfact, hih]
      _ = (2 / (2 * ((m - r : ℕ) : ℝ) - 1)) *
          ((2 : ℝ) ^ r * (m.factorial : ℝ) * ((2 * ((m - r : ℕ) : ℝ) - 1) *
            (oddDoubleFact (m - (r + 1)) : ℝ))) := by rw [hodf]
      _ = (2 : ℝ) ^ (r + 1) * (m.factorial : ℝ) * (oddDoubleFact (m - (r + 1)) : ℝ) := by
          rw [pow_succ]; field_simp

lemma prodTwoDivOdd_anti : ∀ {r m₁ m₂ : ℕ}, r ≤ m₁ → m₁ ≤ m₂ →
    prodTwoDivOdd m₂ r ≤ prodTwoDivOdd m₁ r := by
  intro r
  induction r with
  | zero => intro _ _ _ _; simp [prodTwoDivOdd]
  | succ r ih =>
    intro m₁ m₂ hrm₁ hm
    unfold prodTwoDivOdd
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 : (1 : ℝ) ≤ ((m₁ - r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m₁ - r by omega)
    have h2 : (1 : ℝ) ≤ ((m₂ - r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m₂ - r by omega)
    have hle : ((m₁ - r : ℕ) : ℝ) ≤ ((m₂ - r : ℕ) : ℝ) := by exact_mod_cast (show m₁ - r ≤ m₂ - r by omega)
    have hfac : (2 * ((m₂ - r : ℕ) : ℝ)) / (2 * ((m₂ - r : ℕ) : ℝ) - 1) ≤
        (2 * ((m₁ - r : ℕ) : ℝ)) / (2 * ((m₁ - r : ℕ) : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact mul_le_mul (ih (by omega) hm) hfac (div_nonneg (by linarith) (by linarith))
      (prodTwoDivOdd_nonneg m₁ r (by omega))

lemma prodTwoDivOdd_self (r : ℕ) :
    prodTwoDivOdd r r = (4 : ℝ) ^ r * ((r.factorial : ℝ) ^ 2) / ((2 * r).factorial : ℝ) := by
  have h1 := prodTwoDivOdd_factorial_eq r r le_rfl
  rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one] at h1
  change prodTwoDivOdd r r * (oddDoubleFact r : ℝ) = (2 : ℝ) ^ r * (r.factorial : ℝ) * 1 at h1
  have h2 : ((2 * r).factorial : ℝ) = (2 : ℝ) ^ r * (r.factorial : ℝ) * (oddDoubleFact r : ℝ) := by
    exact_mod_cast two_mul_factorial_eq r
  have hodf_pos : (oddDoubleFact r : ℝ) ≠ 0 := by exact_mod_cast (oddDoubleFact_pos r).ne'
  have hfact_pos : ((2 * r).factorial : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by rw [← mul_pow]; norm_num
  rw [eq_div_iff hfact_pos, h2, h4]
  calc prodTwoDivOdd r r * ((2 : ℝ) ^ r * (r.factorial : ℝ) * (oddDoubleFact r : ℝ))
      = (prodTwoDivOdd r r * (oddDoubleFact r : ℝ)) * ((2 : ℝ) ^ r * (r.factorial : ℝ)) := by ring
    _ = ((2 : ℝ) ^ r * (r.factorial : ℝ) * 1) * ((2 : ℝ) ^ r * (r.factorial : ℝ)) := by rw [h1]
    _ = _ := by ring

lemma prodTwoDivOdd_add_two_le {r : ℕ} (hr : 3 ≤ r) :
    prodTwoDivOdd (r + 2) r ≤ (1 / 2 : ℝ) * prodTwoDivOdd r r := by
  have h1 := prodTwoDivOdd_factorial_eq (r + 2) r (by omega)
  have hsub : r + 2 - r = 2 := by omega
  rw [hsub] at h1
  have hfact2 : (2 : ℕ).factorial = 2 := rfl
  have hodf2 : oddDoubleFact 2 = 3 := rfl
  have hfact_r2 : ((r + 2).factorial : ℝ) = ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
    have : (r + 2).factorial = (r + 2) * (r + 1) * r.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    exact_mod_cast this
  have hodf_r2 : (oddDoubleFact (r + 2) : ℝ) =
      (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 1) * (oddDoubleFact r : ℝ) := by
    have hnat : oddDoubleFact (r + 2) = (2 * (r + 1) + 1) * ((2 * r + 1) * oddDoubleFact r) := rfl
    have hcast : ((oddDoubleFact (r + 2) : ℕ) : ℝ) =
        (((2 * (r + 1) + 1) * ((2 * r + 1) * oddDoubleFact r) : ℕ) : ℝ) := by rw [hnat]
    push_cast at hcast; linarith
  have hself := prodTwoDivOdd_factorial_eq r r le_rfl
  rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one] at hself
  change prodTwoDivOdd r r * (oddDoubleFact r : ℝ) = (2 : ℝ) ^ r * (r.factorial : ℝ) * 1 at hself
  rw [hfact2, hodf2, hfact_r2, hodf_r2] at h1
  have hpos_den : 0 < 2 * (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 1) * (oddDoubleFact r : ℝ) := by
    have : (0 : ℝ) < (oddDoubleFact r : ℝ) := by exact_mod_cast oddDoubleFact_pos r
    positivity
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpoly : 3 * ((r : ℝ) + 2) * ((r : ℝ) + 1) ≤ (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 1) := by
    nlinarith
  have hnonneg : 0 ≤ prodTwoDivOdd r r := prodTwoDivOdd_nonneg r r le_rfl
  have hodf_pos : (0 : ℝ) < (oddDoubleFact r : ℝ) := by exact_mod_cast oddDoubleFact_pos r
  have hLHS : prodTwoDivOdd (r + 2) r * (2 * (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 1) * (oddDoubleFact r : ℝ)) =
      (3 * ((r : ℝ) + 2) * ((r : ℝ) + 1)) * (prodTwoDivOdd r r * (oddDoubleFact r : ℝ)) := by
    push_cast at h1 ⊢
    calc prodTwoDivOdd (r + 2) r * (2 * (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 1) * (oddDoubleFact r : ℝ))
        = prodTwoDivOdd (r + 2) r * 2 * ((2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 1) * (oddDoubleFact r : ℝ)) := by ring
      _ = (2 : ℝ) ^ r * (((r : ℝ) + 2) * ((r : ℝ) + 1) * (r.factorial : ℝ)) * 3 := by linarith
      _ = (3 * ((r : ℝ) + 2) * ((r : ℝ) + 1)) * ((2 : ℝ) ^ r * (r.factorial : ℝ) * 1) := by ring
      _ = _ := by rw [← hself]
  have hRHS : ((1 / 2 : ℝ) * prodTwoDivOdd r r) *
      (2 * (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 1) * (oddDoubleFact r : ℝ)) =
      ((2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 1)) * (prodTwoDivOdd r r * (oddDoubleFact r : ℝ)) := by ring
  nlinarith [mul_nonneg hnonneg hodf_pos.le]

/-- Exact Johnson-ratio bound for `4 ≤ r ≤ c ≤ (n - 2) / 2` (`n ≥ 10`):
    `‖T_inc n c (jUp n (2r) (2c) h)‖² ≤ C(n, c) odf(c) odf(n - c) * (9 / (2 C(n, 4))) * ‖jUp n (2r) (2c) h‖²`. -/
lemma norm_sq_T_inc_jUp_le {n c r : ℕ} (hn : 10 ≤ n) (hr4 : 4 ≤ r) (hrc : r ≤ c) (h2c : 2 * c ≤ n - 2)
    {h : JVec n (2 * r)} (hh : h ∈ jHarm n (2 * r)) :
    ‖T_inc n c (jUp n (2 * r) (2 * c) h)‖ ^ 2 ≤
      (Nat.choose n c : ℝ) * (oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ) *
        (9 / (2 * (Nat.choose n 4 : ℝ))) * ‖jUp n (2 * r) (2 * c) h‖ ^ 2 := by
  have h2rn : 2 * r ≤ n := by omega
  -- Step 1: exact formula for ‖T_inc n c (jUp n (2r) (2c) h)‖² / (C(n,c) odf(c) odf(n-c) ‖jUp‖²)
  have hexact : ‖T_inc n c (jUp n (2 * r) (2 * c) h)‖ ^ 2 =
      (Nat.choose n c : ℝ) * (oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ) *
        (((Nat.choose (2 * r) r : ℝ) / ((Nat.choose n r : ℝ) * (4 : ℝ) ^ r)) *
          prodTwoDivOdd c r * prodTwoDivOdd (n - c) r) * ‖jUp n (2 * r) (2 * c) h‖ ^ 2 := by
    rw [T_inc_jUp_even hrc h2rn hh, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        norm_sq_jUp_harmonic (by omega) (by omega) hh]
    have hT := norm_sq_T_inc_harmonic h2rn hh
    have hpc := prodTwoDivOdd_factorial_eq c r hrc
    have hpnc := prodTwoDivOdd_factorial_eq (n - c) r (by omega)
    have hch_2 := oddDoubleFact_mul_choose_two (n - 2 * r) (c - r) (by omega)
    have hsub1 : n - 2 * r - (c - r) = n - c - r := by omega
    have hsub2 : 2 * (n - 2 * r) = 2 * n - 4 * r := by omega
    have hsub3 : 2 * (c - r) = 2 * c - 2 * r := by omega
    rw [hsub1, hsub2, hsub3] at hch_2
    have hch_2R : (oddDoubleFact (c - r) : ℝ) * (oddDoubleFact (n - c - r) : ℝ) *
        (Nat.choose (2 * n - 4 * r) (2 * c - 2 * r) : ℝ) =
        (oddDoubleFact (n - 2 * r) : ℝ) * (Nat.choose (n - 2 * r) (c - r) : ℝ) := by
      exact_mod_cast hch_2
    have hch_ncR : (Nat.choose n c : ℝ) * (c.factorial : ℝ) * ((n - c).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show c ≤ n by omega)
    have hch_nrR : (Nat.choose n r : ℝ) * (r.factorial : ℝ) * ((n - r).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show r ≤ n by omega)
    have hch_2rR : (Nat.choose (2 * r) r : ℝ) * (r.factorial : ℝ) * (r.factorial : ℝ) = ((2 * r).factorial : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
      rw [show 2 * r - r = r by omega] at this
      exact_mod_cast this
    have hch_subR : (Nat.choose (n - 2 * r) (c - r) : ℝ) * ((c - r).factorial : ℝ) * ((n - c - r).factorial : ℝ) =
        ((n - 2 * r).factorial : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (show c - r ≤ n - 2 * r by omega)
      rw [show n - 2 * r - (c - r) = n - c - r by omega] at this
      exact_mod_cast this
    have hpos_r : (r.factorial : ℝ) ≠ 0 := by positivity
    have hpos_n2r : ((n - 2 * r).factorial : ℝ) ≠ 0 := by positivity
    have hpos_cr : ((c - r).factorial : ℝ) ≠ 0 := by positivity
    have hpos_ncr : ((n - c - r).factorial : ℝ) ≠ 0 := by positivity
    have hpos_nr : (Nat.choose n r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show r ≤ n by omega)).ne'
    have hpos_4r : (4 : ℝ) ^ r ≠ 0 := by positivity
    have hpos_odf_c : (oddDoubleFact c : ℝ) ≠ 0 := by exact_mod_cast (oddDoubleFact_pos c).ne'
    have hpos_odf_nc : (oddDoubleFact (n - c) : ℝ) ≠ 0 := by exact_mod_cast (oddDoubleFact_pos (n - c)).ne'
    have h4 : (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by rw [← mul_pow]; norm_num
    -- Clear all denominators by multiplying both sides by D > 0
    have hD_pos : (0 : ℝ) < (r.factorial : ℝ) * ((n - 2 * r).factorial : ℝ) *
        ((c - r).factorial : ℝ) * ((n - c - r).factorial : ℝ) *
        (Nat.choose n r : ℝ) * (4 : ℝ) ^ r := by
      have h1 : (0 : ℝ) < (Nat.choose n r : ℝ) := by exact_mod_cast Nat.choose_pos (show r ≤ n by omega)
      positivity
    apply mul_right_cancel₀ hD_pos.ne'
    have hT_eq : ‖T_inc n r h‖ ^ 2 * ((r.factorial : ℝ) * ((n - 2 * r).factorial : ℝ)) =
        ((2 * r).factorial : ℝ) * ((n - r).factorial : ℝ) * (oddDoubleFact (n - 2 * r) : ℝ) * ‖h‖ ^ 2 := by
      linarith
    have hsub_4r : 2 * (2 * r) = 4 * r := by ring
    rw [show 2 * n - 2 * (2 * r) = 2 * n - 4 * r by omega, show 2 * c - 2 * r = 2 * c - 2 * r from rfl]
    calc (Nat.choose (n - 2 * r) (c - r) : ℝ) ^ 2 * ‖T_inc n r h‖ ^ 2 *
          ((r.factorial : ℝ) * ((n - 2 * r).factorial : ℝ) * ((c - r).factorial : ℝ) *
            ((n - c - r).factorial : ℝ) * (Nat.choose n r : ℝ) * (4 : ℝ) ^ r)
        = (Nat.choose (n - 2 * r) (c - r) : ℝ) ^ 2 *
          (‖T_inc n r h‖ ^ 2 * ((r.factorial : ℝ) * ((n - 2 * r).factorial : ℝ))) *
          ((c - r).factorial : ℝ) * ((n - c - r).factorial : ℝ) * (Nat.choose n r : ℝ) * (4 : ℝ) ^ r := by ring
      _ = (Nat.choose (n - 2 * r) (c - r) : ℝ) ^ 2 *
          (((2 * r).factorial : ℝ) * ((n - r).factorial : ℝ) * (oddDoubleFact (n - 2 * r) : ℝ) * ‖h‖ ^ 2) *
          ((c - r).factorial : ℝ) * ((n - c - r).factorial : ℝ) * (Nat.choose n r : ℝ) * (4 : ℝ) ^ r := by rw [hT_eq]
      _ = ((Nat.choose (n - 2 * r) (c - r) : ℝ) * ((c - r).factorial : ℝ) * ((n - c - r).factorial : ℝ)) *
          ((oddDoubleFact (n - 2 * r) : ℝ) * (Nat.choose (n - 2 * r) (c - r) : ℝ)) *
          ((2 * r).factorial : ℝ) * ((n - r).factorial : ℝ) * (Nat.choose n r : ℝ) * (4 : ℝ) ^ r * ‖h‖ ^ 2 := by ring
      _ = ((n - 2 * r).factorial : ℝ) *
          ((oddDoubleFact (c - r) : ℝ) * (oddDoubleFact (n - c - r) : ℝ) *
            (Nat.choose (2 * n - 4 * r) (2 * c - 2 * r) : ℝ)) *
          ((Nat.choose (2 * r) r : ℝ) * (r.factorial : ℝ) * (r.factorial : ℝ)) *
          ((n - r).factorial : ℝ) * (Nat.choose n r : ℝ) * (4 : ℝ) ^ r * ‖h‖ ^ 2 := by
            rw [hch_subR, ← hch_2R, ← hch_2rR]
      _ = ((n - 2 * r).factorial : ℝ) * (r.factorial : ℝ) * (Nat.choose (2 * r) r : ℝ) *
          ((Nat.choose n r : ℝ) * (r.factorial : ℝ) * ((n - r).factorial : ℝ)) *
          (oddDoubleFact (c - r) : ℝ) * (oddDoubleFact (n - c - r) : ℝ) *
          (Nat.choose (2 * n - 4 * r) (2 * c - 2 * r) : ℝ) * (4 : ℝ) ^ r * ‖h‖ ^ 2 := by ring
      _ = ((n - 2 * r).factorial : ℝ) * (r.factorial : ℝ) * (Nat.choose (2 * r) r : ℝ) *
          ((Nat.choose n c : ℝ) * (c.factorial : ℝ) * ((n - c).factorial : ℝ)) *
          (oddDoubleFact (c - r) : ℝ) * (oddDoubleFact (n - c - r) : ℝ) *
          (Nat.choose (2 * n - 4 * r) (2 * c - 2 * r) : ℝ) * ((2 : ℝ) ^ r * (2 : ℝ) ^ r) * ‖h‖ ^ 2 := by
            rw [hch_nrR, ← hch_ncR, h4]
      _ = ((n - 2 * r).factorial : ℝ) * (r.factorial : ℝ) * (Nat.choose (2 * r) r : ℝ) * (Nat.choose n c : ℝ) *
          ((2 : ℝ) ^ r * (c.factorial : ℝ) * (oddDoubleFact (c - r) : ℝ)) *
          ((2 : ℝ) ^ r * ((n - c).factorial : ℝ) * (oddDoubleFact (n - c - r) : ℝ)) *
          ((Nat.choose (2 * n - 4 * r) (2 * c - 2 * r) : ℝ) * ‖h‖ ^ 2) := by ring
      _ = ((n - 2 * r).factorial : ℝ) * (r.factorial : ℝ) * (Nat.choose (2 * r) r : ℝ) * (Nat.choose n c : ℝ) *
          (prodTwoDivOdd c r * ((c - r).factorial : ℝ) * (oddDoubleFact c : ℝ)) *
          (prodTwoDivOdd (n - c) r * ((n - c - r).factorial : ℝ) * (oddDoubleFact (n - c) : ℝ)) *
          ((Nat.choose (2 * n - 4 * r) (2 * c - 2 * r) : ℝ) * ‖h‖ ^ 2) := by
            rw [← hpc, ← hpnc]
      _ = (Nat.choose n c : ℝ) * (oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ) *
          (((Nat.choose (2 * r) r : ℝ) / ((Nat.choose n r : ℝ) * (4 : ℝ) ^ r)) *
            prodTwoDivOdd c r * prodTwoDivOdd (n - c) r) *
          ((Nat.choose (2 * n - 4 * r) (2 * c - 2 * r) : ℝ) * ‖h‖ ^ 2) *
          ((r.factorial : ℝ) * ((n - 2 * r).factorial : ℝ) * ((c - r).factorial : ℝ) *
            ((n - c - r).factorial : ℝ) * (Nat.choose n r : ℝ) * (4 : ℝ) ^ r) := by
            field_simp
  -- Step 2: Analytic bound q(n, c, r) ≤ 9 / (2 * C(n, 4))
  have hq_le : ((Nat.choose (2 * r) r : ℝ) / ((Nat.choose n r : ℝ) * (4 : ℝ) ^ r)) *
      prodTwoDivOdd c r * prodTwoDivOdd (n - c) r ≤ 9 / (2 * (Nat.choose n 4 : ℝ)) := by
    have hpc_le : prodTwoDivOdd c r ≤ prodTwoDivOdd r r := prodTwoDivOdd_anti le_rfl hrc
    have hpnc_le : prodTwoDivOdd (n - c) r ≤ (1 / 2 : ℝ) * prodTwoDivOdd r r :=
      (prodTwoDivOdd_anti (by omega) (by omega)).trans (prodTwoDivOdd_add_two_le (by omega))
    have hpc_nn : 0 ≤ prodTwoDivOdd c r := prodTwoDivOdd_nonneg c r hrc
    have hpnc_nn : 0 ≤ prodTwoDivOdd (n - c) r := prodTwoDivOdd_nonneg (n - c) r (by omega)
    have hpr_nn : 0 ≤ prodTwoDivOdd r r := prodTwoDivOdd_nonneg r r le_rfl
    have hfac_nn : 0 ≤ (Nat.choose (2 * r) r : ℝ) / ((Nat.choose n r : ℝ) * (4 : ℝ) ^ r) := by positivity
    have hstep1 : ((Nat.choose (2 * r) r : ℝ) / ((Nat.choose n r : ℝ) * (4 : ℝ) ^ r)) *
        prodTwoDivOdd c r * prodTwoDivOdd (n - c) r ≤
        (4 : ℝ) ^ r / (2 * (Nat.choose (2 * r) r : ℝ) * (Nat.choose n r : ℝ)) := by
      have hprod_le : prodTwoDivOdd c r * prodTwoDivOdd (n - c) r ≤
          prodTwoDivOdd r r * ((1 / 2 : ℝ) * prodTwoDivOdd r r) :=
        mul_le_mul hpc_le hpnc_le hpnc_nn hpr_nn
      calc ((Nat.choose (2 * r) r : ℝ) / ((Nat.choose n r : ℝ) * (4 : ℝ) ^ r)) *
            prodTwoDivOdd c r * prodTwoDivOdd (n - c) r
          = ((Nat.choose (2 * r) r : ℝ) / ((Nat.choose n r : ℝ) * (4 : ℝ) ^ r)) *
            (prodTwoDivOdd c r * prodTwoDivOdd (n - c) r) := by ring
        _ ≤ ((Nat.choose (2 * r) r : ℝ) / ((Nat.choose n r : ℝ) * (4 : ℝ) ^ r)) *
            (prodTwoDivOdd r r * ((1 / 2 : ℝ) * prodTwoDivOdd r r)) :=
              mul_le_mul_of_nonneg_left hprod_le hfac_nn
        _ = (4 : ℝ) ^ r / (2 * (Nat.choose (2 * r) r : ℝ) * (Nat.choose n r : ℝ)) := by
            rw [prodTwoDivOdd_self r]
            have hch_2rR : ((2 * r).factorial : ℝ) = (Nat.choose (2 * r) r : ℝ) * ((r.factorial : ℝ) ^ 2) := by
              have := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
              rw [show 2 * r - r = r by omega] at this
              have hcast : ((Nat.choose (2 * r) r : ℝ) * (r.factorial : ℝ) * (r.factorial : ℝ)) =
                  ((2 * r).factorial : ℝ) := by exact_mod_cast this
              linarith
            have hpos_2r : (Nat.choose (2 * r) r : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.choose_pos (show r ≤ 2 * r by omega)).ne'
            have hpos_nr : (Nat.choose n r : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.choose_pos (show r ≤ n by omega)).ne'
            have hpos_rf : (r.factorial : ℝ) ≠ 0 := by positivity
            have hpos_4r : (4 : ℝ) ^ r ≠ 0 := by positivity
            rw [hch_2rR]; field_simp
    -- Central binomial lower bound: 4^r ≤ (2r + 1) * C(2r, r)
    have h4_le : (4 : ℝ) ^ r ≤ (2 * (r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ) := by
      have hnat : 4 ^ r ≤ (2 * r + 1) * Nat.choose (2 * r) r := by
        have hsum : 4 ^ r = ∑ k ∈ Finset.range (2 * r + 1), Nat.choose (2 * r) k := by
          rw [Nat.sum_range_choose (2 * r), pow_mul]; norm_num
        rw [hsum]
        calc ∑ k ∈ Finset.range (2 * r + 1), Nat.choose (2 * r) k
            ≤ ∑ _k ∈ Finset.range (2 * r + 1), Nat.choose (2 * r) r := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hm := Nat.choose_le_middle k (2 * r)
              rwa [show 2 * r / 2 = r by omega] at hm
          _ = (2 * r + 1) * Nat.choose (2 * r) r := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact_mod_cast hnat
    have hstep2 : (4 : ℝ) ^ r / (2 * (Nat.choose (2 * r) r : ℝ) * (Nat.choose n r : ℝ)) ≤
        (2 * (r : ℝ) + 1) / (2 * (Nat.choose n r : ℝ)) := by
      have hpos_2r : (0 : ℝ) < (Nat.choose (2 * r) r : ℝ) := by
        exact_mod_cast Nat.choose_pos (show r ≤ 2 * r by omega)
      have hpos_nr : (0 : ℝ) < (Nat.choose n r : ℝ) := by
        exact_mod_cast Nat.choose_pos (show r ≤ n by omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    -- Decreasing sequence a_r = (2r + 1) / (2 * C(n, r)) on 4 ≤ r ≤ (n - 2)/2
    have hstep3 : ∀ (r' : ℕ), 4 ≤ r' → 2 * r' ≤ n - 2 →
        (2 * (r' : ℝ) + 1) / (2 * (Nat.choose n r' : ℝ)) ≤ 9 / (2 * (Nat.choose n 4 : ℝ)) := by
      intro r' hr4' h2r'
      obtain ⟨d, rfl⟩ : ∃ d, r' = 4 + d := ⟨r' - 4, by omega⟩
      clear hr4'
      induction d with
      | zero => norm_num
      | succ d ih =>
        have hstep_dec : (2 * ((4 + (d + 1) : ℕ) : ℝ) + 1) / (2 * (Nat.choose n (4 + (d + 1)) : ℝ)) ≤
            (2 * ((4 + d : ℕ) : ℝ) + 1) / (2 * (Nat.choose n (4 + d) : ℝ)) := by
          set m := 4 + d
          have hpos1 : (0 : ℝ) < (Nat.choose n (m + 1) : ℝ) := by
            exact_mod_cast Nat.choose_pos (show m + 1 ≤ n by omega)
          have hpos0 : (0 : ℝ) < (Nat.choose n m : ℝ) := by
            exact_mod_cast Nat.choose_pos (show m ≤ n by omega)
          have hch_rel : (Nat.choose n (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
              (Nat.choose n m : ℝ) * ((n - m : ℕ) : ℝ) := by
            exact_mod_cast Nat.choose_succ_right_eq n m
          rw [show 4 + (d + 1) = m + 1 by omega]
          rw [div_le_div_iff₀ (mul_pos two_pos hpos1) (mul_pos two_pos hpos0)]
          have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hnm : ((m + 4 : ℕ) : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast (show m + 4 ≤ n - m by omega)
          have hpoly : (2 * ((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) ≤
              (2 * (m : ℝ) + 1) * ((n - m : ℕ) : ℝ) := by
            push_cast at hnm ⊢; nlinarith
          have hmul : (2 * ((m + 1 : ℕ) : ℝ) + 1) * (2 * (Nat.choose n m : ℝ)) * ((m + 1 : ℕ) : ℝ) ≤
              (2 * (m : ℝ) + 1) * (2 * (Nat.choose n (m + 1) : ℝ)) * ((m + 1 : ℕ) : ℝ) := by
            calc (2 * ((m + 1 : ℕ) : ℝ) + 1) * (2 * (Nat.choose n m : ℝ)) * ((m + 1 : ℕ) : ℝ)
                = 2 * (Nat.choose n m : ℝ) * ((2 * ((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ)) := by ring
              _ ≤ 2 * (Nat.choose n m : ℝ) * ((2 * (m : ℝ) + 1) * ((n - m : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hpoly (by positivity)
              _ = 2 * (2 * (m : ℝ) + 1) * ((Nat.choose n m : ℝ) * ((n - m : ℕ) : ℝ)) := by ring
              _ = 2 * (2 * (m : ℝ) + 1) * ((Nat.choose n (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by rw [← hch_rel]
              _ = _ := by ring
          exact le_of_mul_le_mul_right hmul hm_pos
        exact hstep_dec.trans (ih (by omega))
    exact (hstep1.trans hstep2).trans (hstep3 r hr4 (by omega))
  rw [hexact]
  have hpref : 0 ≤ (Nat.choose n c : ℝ) * (oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ) := by positivity
  have hnorm_nn : 0 ≤ ‖jUp n (2 * r) (2 * c) h‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hq_le hpref, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le hpref) hnorm_nn]

/-- Helper for dependent-type rewriting of `k = 2 * r` inside `jUp` sums. -/
private lemma T_inc_jUp_even_aux {n c m r : ℕ} (hm : m = 2 * r) (hrc : r ≤ c) (h2rn : 2 * r ≤ n)
    {h : JVec n m} (hh : h ∈ jHarm n m) :
    ∃ h' : JVec n (2 * r), h' ∈ jHarm n (2 * r) ∧
      T_inc n c (jUp n m (2 * c) h) = (Nat.choose (n - 2 * r) (c - r) : ℝ) • T_inc n r h' ∧
      ‖jUp n m (2 * c) h‖ = ‖jUp n (2 * r) (2 * c) h'‖ := by
  subst hm; exact ⟨h, hh, T_inc_jUp_even hrc h2rn hh, rfl⟩

/-- Squared norm of a finite sum of pairwise orthogonal vectors equals the sum of squared norms. -/
private lemma norm_sq_sum_of_orthog {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℝ (v i) (v j) = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq (v i)
  · intro j hj hji; exact horth i hi j hj hji.symm
  · intro hni; exact absurd hi hni

/-- **`Lemma L11` (All-`n` Johnson Harmonics `q_{00}` Bound):**
    For all `n ≥ 10`, `4 ≤ c`, `2c ≤ n - 2`, and `f ∈ W_ge n 4`,
    `‖T_adj n c f‖² ≤ C(n, c) * (2c - 1)!! * (2(n - c) - 1)!! * (9 / (2 * C(n, 4))) * ‖f‖²`. -/
theorem L11_q00_bound {n c : ℕ} (hn : 10 ≤ n) (_hc4 : 4 ≤ c) (h2c : 2 * c ≤ n - 2)
    {f : PMVec n} (hf : f ∈ W_ge n 4) :
    ‖T_adj n c f‖ ^ 2 ≤
      (Nat.choose n c : ℝ) * (oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ) *
        (9 / (2 * (Nat.choose n 4 : ℝ))) * ‖f‖ ^ 2 := by
  set u : JVec n (2 * c) := T_adj n c f
  set M : ℝ := (Nat.choose n c : ℝ) * (oddDoubleFact c : ℝ) * (oddDoubleFact (n - c) : ℝ) *
    (9 / (2 * (Nat.choose n 4 : ℝ)))
  have hM_nn : 0 ≤ M := by positivity
  obtain ⟨h, hh, hu_eq⟩ := jVec_harmonic_decomp n (2 * c) u
  let S_hi : Finset (Fin (2 * c + 1)) := Finset.univ.filter (fun k => Even k.1 ∧ 8 ≤ k.1)
  let S_lo : Finset (Fin (2 * c + 1)) := Finset.univ.filter (fun k => ¬ (Even k.1 ∧ 8 ≤ k.1))
  let v_hi : JVec n (2 * c) := ∑ k ∈ S_hi, jUp n k.1 (2 * c) (h k)
  let v_lo : JVec n (2 * c) := ∑ k ∈ S_lo, jUp n k.1 (2 * c) (h k)
  have hu_split : u = v_hi + v_lo := by
    rw [hu_eq]; exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  -- 1. Orthogonality of u = ∑ jUp n k (2c) (h k)
  have hu_norm : ‖u‖ ^ 2 = ∑ k : Fin (2 * c + 1), ‖jUp n k.1 (2 * c) (h k)‖ ^ 2 := by
    rw [hu_eq]
    refine norm_sq_sum_of_orthog Finset.univ _ fun i _ j _ hij => ?_
    by_cases hlt : i.1 < j.1
    · exact jUp_harmonic_orthog hlt (hh j)
    · have hgt : j.1 < i.1 := by
        have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        omega
      rw [real_inner_comm]
      exact jUp_harmonic_orthog hgt (hh i)
  -- 2. Low / odd components annihilate f ∈ W_ge n 4 under T_inc
  have hlo_zero : inner ℝ (T_inc n c v_lo) f = 0 := by
    dsimp only [v_lo]; rw [map_sum, sum_inner]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_cond : ¬ (Even k.1 ∧ 8 ≤ k.1) := (Finset.mem_filter.mp hk).2
    by_cases hev : Even k.1
    · obtain ⟨r, hr⟩ := hev
      have hk8 : k.1 < 8 := by by_contra hge; exact hk_cond ⟨⟨r, hr⟩, by omega⟩
      have hr_eq : k.1 = 2 * r := by omega
      have hr3 : r ≤ 3 := by omega
      obtain ⟨h', _, hT, _⟩ := T_inc_jUp_even_aux (c := c) hr_eq (by omega) (by omega) (hh k)
      rw [hT, inner_smul_left]
      have hmem : T_inc n r h' ∈ W_le n 3 := W_le_mono hr3 (by omega) (T_inc_mem_W_le (by omega) h')
      have horth : inner ℝ (T_inc n r h') f = 0 :=
        (Submodule.mem_orthogonal (W_le n 3) f).mp hf _ hmem
      rw [horth, mul_zero]
    · have hodd : Odd k.1 := Nat.not_even_iff_odd.mp hev
      rw [T_inc_jUp_odd_eq_zero hodd (hh k), inner_zero_left]
  -- 3. Pairwise orthogonality and upper bound for ‖T_inc n c v_hi‖²
  have hhi_norm : ‖T_inc n c v_hi‖ ^ 2 ≤ M * ‖u‖ ^ 2 := by
    have horth_hi : ‖T_inc n c v_hi‖ ^ 2 = ∑ k ∈ S_hi, ‖T_inc n c (jUp n k.1 (2 * c) (h k))‖ ^ 2 := by
      dsimp only [v_hi]; rw [map_sum]
      refine norm_sq_sum_of_orthog S_hi _ fun i hi j hj hij => ?_
      have hi_ev := (Finset.mem_filter.mp hi).2.1
      have hj_ev := (Finset.mem_filter.mp hj).2.1
      obtain ⟨r₁, hr₁⟩ := hi_ev; obtain ⟨r₂, hr₂⟩ := hj_ev
      obtain ⟨h₁', hh₁', hT₁, _⟩ := T_inc_jUp_even_aux (c := c) (show i.1 = 2 * r₁ by omega) (by omega) (by omega) (hh i)
      obtain ⟨h₂', hh₂', hT₂, _⟩ := T_inc_jUp_even_aux (c := c) (show j.1 = 2 * r₂ by omega) (by omega) (by omega) (hh j)
      rw [hT₁, hT₂, inner_smul_left, inner_smul_right]
      by_cases hlt : r₁ < r₂
      · rw [T_inc_orthog hlt hh₂', mul_zero, mul_zero]
      · have hgt : r₂ < r₁ := by
          have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          omega
        rw [real_inner_comm, T_inc_orthog hgt hh₁', mul_zero, mul_zero]
    rw [horth_hi]
    have hterm_le : ∀ k ∈ S_hi,
        ‖T_inc n c (jUp n k.1 (2 * c) (h k))‖ ^ 2 ≤ M * ‖jUp n k.1 (2 * c) (h k)‖ ^ 2 := fun k hk => by
      have hk_ev := (Finset.mem_filter.mp hk).2.1
      have hk_8 := (Finset.mem_filter.mp hk).2.2
      obtain ⟨r, hr⟩ := hk_ev
      obtain ⟨h', hh', hT, hnj⟩ := T_inc_jUp_even_aux (c := c) (show k.1 = 2 * r by omega) (by omega) (by omega) (hh k)
      rw [hT, hnj, ← T_inc_jUp_even (by omega) (by omega) hh']
      exact norm_sq_T_inc_jUp_le hn (by omega) (by omega) h2c hh'
    calc ∑ k ∈ S_hi, ‖T_inc n c (jUp n k.1 (2 * c) (h k))‖ ^ 2
        ≤ ∑ k ∈ S_hi, M * ‖jUp n k.1 (2 * c) (h k)‖ ^ 2 := Finset.sum_le_sum hterm_le
      _ = M * ∑ k ∈ S_hi, ‖jUp n k.1 (2 * c) (h k)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ M * ∑ k : Fin (2 * c + 1), ‖jUp n k.1 (2 * c) (h k)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)) hM_nn
      _ = M * ‖u‖ ^ 2 := by rw [hu_norm]
  -- 4. Cauchy-Schwarz cancellation: (‖u‖²)² = ⟨T v_hi, f⟩² ≤ ‖T v_hi‖² ‖f‖² ≤ M ‖u‖² ‖f‖²
  have hinner_eq : ‖u‖ ^ 2 = inner ℝ (T_inc n c v_hi) f := by
    calc ‖u‖ ^ 2 = inner ℝ u (T_adj n c f) := (real_inner_self_eq_norm_sq u).symm
      _ = inner ℝ (T_inc n c u) f := (inner_T_inc_eq_T_adj u f).symm
      _ = inner ℝ (T_inc n c v_hi) f + inner ℝ (T_inc n c v_lo) f := by
          rw [hu_split, map_add, inner_add_left]
      _ = inner ℝ (T_inc n c v_hi) f := by rw [hlo_zero, add_zero]
  have hcs : (‖u‖ ^ 2) ^ 2 ≤ ‖T_inc n c v_hi‖ ^ 2 * ‖f‖ ^ 2 := by
    rw [hinner_eq]
    have h1 := abs_real_inner_le_norm (T_inc n c v_hi) f
    have h2 : (inner ℝ (T_inc n c v_hi) f) ^ 2 = |inner ℝ (T_inc n c v_hi) f| ^ 2 := (sq_abs _).symm
    rw [h2]
    nlinarith [abs_nonneg (inner ℝ (T_inc n c v_hi) f), norm_nonneg (T_inc n c v_hi), norm_nonneg f]
  have hsq : (‖u‖ ^ 2) ^ 2 ≤ M * ‖u‖ ^ 2 * ‖f‖ ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_right hhi_norm (sq_nonneg _))
  by_cases hu0 : ‖u‖ ^ 2 = 0
  · rw [hu0]; exact mul_nonneg hM_nn (sq_nonneg _)
  · have hpos : 0 < ‖u‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hu0)
    nlinarith

end

end PMScheme
