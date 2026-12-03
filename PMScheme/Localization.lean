/-
  PMScheme/Localization.lean

  Module 3 of 6 (Acyclic DAG: PMScheme.Base -> PMScheme.SingleCycle -> PMScheme.Localization)
  Target: arXiv:2510.17135v2 / EJC 33(3) #P3.39 (2026), Perfect Matching Association Scheme A_{2n}.

  Contents:
  1. Universal `W_r` Mobius localization (`L7_master_localization`) via submatching inclusion-exclusion
     on `MatchOn S` (`|S| = 2r`), with pole-free `cExact μ E F := 0` on empty fibers.
  2. Exact fiber cardinality `card_fiberPM` (all `n, r, k`, incl. `0` at `n = 5, r = 3, k = 0`)
     and exact cycle-length vertex counts (`2 r_1`, `4 r_2`, `6 r_3`) from `pmRel μ τ σ`.
  3. Exact `W_2^{(n)}` localization (`n >= 4`, closed forms `omegaW2_2`, `omegaW2_11`, `L7_W2_bounds`).
  4. Exact `W_3^{(n)}` localization (`n >= 6`, `L7_W3_bounds`) and pole-free `n = 5` localization
     (`L7_W3_n5_bounds`, annihilating the `[3]` component via `1_{M_S} = 1_{M_{S^c}} ∈ W_le 5 2`).
  5. Zero-enumeration `n = 5, 6` summary theorems (`L7_n5_221_bounds`, `L7_n5_r1_eq_2_C5`,
     `L7_n6_222_W2`, `L7_n6_r1_eq_2_asymmetric`) consumed directly by Modules 5 & 6.

  Classical Attribution:
  - Macdonald (Ch. VII.2) / Lindzey: classical `W_1`, `W_{n-1}` formulas imported from PMScheme.Base / PMScheme.SingleCycle.
  - All `W_2, W_3` Mobius localization identities and zero-enumeration `n = 5, 6` bounds are proved
    self-containedly on `PM n` with 0 `sorry`, 0 custom axioms, and 0 `native_decide`.
-/

import PMScheme.Base
import PMScheme.SingleCycle

open scoped BigOperators RealInnerProductSpace

namespace PMScheme

noncomputable section

/-! ### Section 1. Universal `W_r` Mobius Localization (`L7_master_localization`) -/

/-- Canonical set of lower endpoints of the edges of an involution `ρ` on `Fin (2 * n)`. -/
def edgeSet {n : ℕ} (ρ : Equiv.Perm (Fin (2 * n))) : Finset (Fin (2 * n)) :=
  ρ.support.filter (fun x => x < ρ x)

lemma card_edgeSet {n : ℕ} {ρ : Equiv.Perm (Fin (2 * n))} (hρ : ρ * ρ = 1) :
    2 * (edgeSet ρ).card = ρ.support.card := by
  have hρ2 : ∀ x, ρ (ρ x) = x := fun x => by
    have := Equiv.Perm.ext_iff.mp hρ x; simpa [Equiv.Perm.mul_apply] using this
  have hlt_gt : (ρ.support.filter (fun x => x < ρ x)).card =
      (ρ.support.filter (fun x => ρ x < x)).card := by
    refine Finset.card_bij (fun x _ => ρ x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Equiv.Perm.mem_support] at hx ⊢
      exact ⟨by rw [hρ2]; exact hx.1.symm, by rw [hρ2]; exact hx.2⟩
    · intro x₁ _ x₂ _ h; exact ρ.injective h
    · intro y hy
      rw [Finset.mem_filter, Equiv.Perm.mem_support] at hy
      refine ⟨ρ y, ?_, hρ2 y⟩
      rw [Finset.mem_filter, Equiv.Perm.mem_support, hρ2]
      exact ⟨hy.1.symm, hy.2⟩
  have hpart : ρ.support = ρ.support.filter (fun x => x < ρ x) ∪ ρ.support.filter (fun x => ρ x < x) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Equiv.Perm.mem_support]
    constructor
    · intro hx; rcases lt_or_gt_of_ne hx.symm with h | h <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩]
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint (ρ.support.filter (fun x => x < ρ x)) (ρ.support.filter (fun x => ρ x < x)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hpart, Finset.card_union_of_disjoint hdisj, hlt_gt]
  change 2 * (ρ.support.filter (fun x => x < ρ x)).card = _
  omega

lemma edgeSet_card_eq_div_two {n : ℕ} {ρ : Equiv.Perm (Fin (2 * n))} (hρ : ρ * ρ = 1) :
    (edgeSet ρ).card = ρ.support.card / 2 := by
  have h := card_edgeSet hρ; omega

/-- Restrict an involution `ρ` to the edges whose lower endpoint lies in `A ⊆ edgeSet ρ`. -/
def restrictEdges {n : ℕ} (ρ : Equiv.Perm (Fin (2 * n))) (hρ : ρ * ρ = 1)
    (A : Finset (Fin (2 * n))) : Equiv.Perm (Fin (2 * n)) :=
  { toFun := fun x => if x ∈ A ∨ ρ x ∈ A then ρ x else x
    invFun := fun x => if x ∈ A ∨ ρ x ∈ A then ρ x else x
    left_inv := fun x => by
      have hρ2 : ∀ y, ρ (ρ y) = y := fun y => by
        have := Equiv.Perm.ext_iff.mp hρ y; simpa [Equiv.Perm.mul_apply] using this
      by_cases h : x ∈ A ∨ ρ x ∈ A
      · simp only [h, ↓reduceIte, hρ2]
        have h' : ρ x ∈ A ∨ x ∈ A := h.symm
        simp [h']
      · simp [h]
    right_inv := fun x => by
      have hρ2 : ∀ y, ρ (ρ y) = y := fun y => by
        have := Equiv.Perm.ext_iff.mp hρ y; simpa [Equiv.Perm.mul_apply] using this
      by_cases h : x ∈ A ∨ ρ x ∈ A
      · simp only [h, ↓reduceIte, hρ2]
        have h' : ρ x ∈ A ∨ x ∈ A := h.symm
        simp [h']
      · simp [h] }

lemma restrictEdges_involution {n : ℕ} {ρ : Equiv.Perm (Fin (2 * n))} (hρ : ρ * ρ = 1)
    (A : Finset (Fin (2 * n))) : restrictEdges ρ hρ A * restrictEdges ρ hρ A = 1 := by
  have hρ2 : ∀ y, ρ (ρ y) = y := fun y => by
    have := Equiv.Perm.ext_iff.mp hρ y; simpa [Equiv.Perm.mul_apply] using this
  apply Equiv.Perm.ext; intro x
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, restrictEdges, Equiv.coe_fn_mk]
  by_cases h : x ∈ A ∨ ρ x ∈ A
  · simp only [h, ↓reduceIte, hρ2]
    have h' : ρ x ∈ A ∨ x ∈ A := h.symm
    simp [h']
  · simp [h]

lemma restrictEdges_subMatch {n : ℕ} {ρ : Equiv.Perm (Fin (2 * n))} (hρ : ρ * ρ = 1)
    (A : Finset (Fin (2 * n))) : subMatch (restrictEdges ρ hρ A) ρ := by
  intro x hx
  rw [Equiv.Perm.mem_support] at hx
  change (if x ∈ A ∨ ρ x ∈ A then ρ x else x) ≠ x at hx
  change ρ x = if x ∈ A ∨ ρ x ∈ A then ρ x else x
  by_cases h : x ∈ A ∨ ρ x ∈ A
  · simp [h]
  · simp [h] at hx

lemma edgeSet_restrictEdges {n : ℕ} {ρ : Equiv.Perm (Fin (2 * n))} (hρ : ρ * ρ = 1)
    {A : Finset (Fin (2 * n))} (hA : A ⊆ edgeSet ρ) :
    edgeSet (restrictEdges ρ hρ A) = A := by
  have hρ2 : ∀ y, ρ (ρ y) = y := fun y => by
    have := Equiv.Perm.ext_iff.mp hρ y; simpa [Equiv.Perm.mul_apply] using this
  ext x
  rw [edgeSet, Finset.mem_filter, Equiv.Perm.mem_support]
  change ((if x ∈ A ∨ ρ x ∈ A then ρ x else x) ≠ x ∧ x < if x ∈ A ∨ ρ x ∈ A then ρ x else x) ↔ x ∈ A
  constructor
  · rintro ⟨hne, hlt⟩
    by_cases h : x ∈ A ∨ ρ x ∈ A
    · simp only [h, ↓reduceIte] at hlt
      rcases h with hx | hρx
      · exact hx
      · have hmem := Finset.mem_filter.mp (hA hρx)
        rw [hρ2] at hmem
        exact absurd hmem.2 (not_lt.mpr (le_of_lt hlt))
    · simp [h] at hne
  · intro hx
    have hmem := Finset.mem_filter.mp (hA hx)
    simp only [hx, true_or, ↓reduceIte]
    exact ⟨Equiv.Perm.mem_support.mp hmem.1, hmem.2⟩

lemma restrictEdges_edgeSet_eq {n : ℕ} {ρ₁ ρ₂ : Equiv.Perm (Fin (2 * n))}
    (h1 : ρ₁ * ρ₁ = 1) (h2 : ρ₂ * ρ₂ = 1) (hsub : subMatch ρ₁ ρ₂) :
    restrictEdges ρ₂ h2 (edgeSet ρ₁) = ρ₁ := by
  have h1_2 : ∀ y, ρ₁ (ρ₁ y) = y := fun y => by
    have := Equiv.Perm.ext_iff.mp h1 y; simpa [Equiv.Perm.mul_apply] using this
  apply Equiv.Perm.ext; intro x
  change (if x ∈ edgeSet ρ₁ ∨ ρ₂ x ∈ edgeSet ρ₁ then ρ₂ x else x) = ρ₁ x
  by_cases hx : ρ₁ x ≠ x
  · have hρ2x : ρ₂ x = ρ₁ x := hsub x (Equiv.Perm.mem_support.mpr hx)
    have hcond : x ∈ edgeSet ρ₁ ∨ ρ₂ x ∈ edgeSet ρ₁ := by
      rw [hρ2x]
      rcases lt_or_gt_of_ne hx.symm with hlt | hgt
      · exact Or.inl (Finset.mem_filter.mpr ⟨Equiv.Perm.mem_support.mpr hx, hlt⟩)
      · exact Or.inr (Finset.mem_filter.mpr
          ⟨Equiv.Perm.mem_support.mpr (by rw [h1_2]; exact hx.symm), by rw [h1_2]; exact hgt⟩)
    rw [ite_eq_left_iff.mpr fun h => absurd hcond h, hρ2x]
  · push Not at hx
    have hnot : ¬ (x ∈ edgeSet ρ₁ ∨ ρ₂ x ∈ edgeSet ρ₁) := by
      rintro (hm | hm)
      · exact Equiv.Perm.mem_support.mp (Finset.mem_filter.mp hm).1 hx
      · have hsup := (Finset.mem_filter.mp hm).1
        have h1' : ρ₂ (ρ₂ x) = ρ₁ (ρ₂ x) := hsub (ρ₂ x) hsup
        have h2_2 : ρ₂ (ρ₂ x) = x := by
          have := Equiv.Perm.ext_iff.mp h2 x; simpa [Equiv.Perm.mul_apply] using this
        rw [h2_2] at h1'
        have h3 := congrArg ρ₁ h1'; rw [h1_2, hx] at h3
        exact Equiv.Perm.mem_support.mp hsup (h1'.symm.trans h3)
    simp only [hnot, ↓reduceIte, hx]

lemma edgeSet_subset_of_subMatch {n : ℕ} {ρ₁ ρ₂ : Equiv.Perm (Fin (2 * n))}
    (hsub : subMatch ρ₁ ρ₂) : edgeSet ρ₁ ⊆ edgeSet ρ₂ := by
  intro x hx
  simp only [edgeSet, Finset.mem_filter, Equiv.Perm.mem_support] at hx ⊢
  have h := hsub x (Equiv.Perm.mem_support.mpr hx.1)
  rw [h]; exact hx

lemma subMatch_iff_edgeSet_subset {n : ℕ} {ρ₁ ρ₂ : Equiv.Perm (Fin (2 * n))}
    (h1 : ρ₁ * ρ₁ = 1) (h2 : ρ₂ * ρ₂ = 1) (h13 : subMatch ρ₁ ρ₂)
    {ρ' : Equiv.Perm (Fin (2 * n))} (h' : ρ' * ρ' = 1) (h'2 : subMatch ρ' ρ₂) :
    subMatch ρ₁ ρ' ↔ edgeSet ρ₁ ⊆ edgeSet ρ' := by
  constructor
  · exact edgeSet_subset_of_subMatch
  · intro hsub_e x hx
    have hx' : ρ₂ x = ρ₁ x := h13 x hx
    have h1_2 : ρ₁ (ρ₁ x) = x := by
      have := Equiv.Perm.ext_iff.mp h1 x; simpa [Equiv.Perm.mul_apply] using this
    have h'_2 : ∀ y, ρ' (ρ' y) = y := fun y => by
      have := Equiv.Perm.ext_iff.mp h' y; simpa [Equiv.Perm.mul_apply] using this
    have hne : ρ₁ x ≠ x := Equiv.Perm.mem_support.mp hx
    rcases lt_or_gt_of_ne hne.symm with hlt | hgt
    · have hmem : x ∈ edgeSet ρ' := hsub_e (Finset.mem_filter.mpr ⟨hx, hlt⟩)
      have hsup : x ∈ ρ'.support := (Finset.mem_filter.mp hmem).1
      exact (h'2 x hsup).symm.trans hx'
    · have hmem1 : ρ₁ x ∈ edgeSet ρ₁ := Finset.mem_filter.mpr
        ⟨Equiv.Perm.mem_support.mpr (by rw [h1_2]; exact hne.symm), by rw [h1_2]; exact hgt⟩
      have hmem' : ρ₁ x ∈ edgeSet ρ' := hsub_e hmem1
      have hsup' : ρ₁ x ∈ ρ'.support := (Finset.mem_filter.mp hmem').1
      have hval := h'2 (ρ₁ x) hsup'
      have h2_2 : ρ₂ (ρ₁ x) = x := by
        rw [← hx']; have := Equiv.Perm.ext_iff.mp h2 x; simpa [Equiv.Perm.mul_apply] using this
      rw [h2_2] at hval
      have := congrArg ρ' hval; rw [h'_2] at this; exact this

/-- Full `r`-matchings supported on a `2r`-element vertex set `S`. -/
def fullMatchOn (n r : ℕ) (S : Finset (Fin (2 * n))) : Finset (PartialMatch n r) :=
  Finset.univ.filter (fun G : PartialMatch n r => G.val.support = S)

/-- Pole-free exact-intersection coefficient `c_μ(E, F)`: equals `A_μ(1_{B_E})(σ)` for any `σ`
    with `restrictToSet E.support σ = F`, and `0` when no such `σ` exists (e.g. `n = 5, r = 3, F = ∅`). -/
def cExact {n r : ℕ} (μ : Nat.Partition n) (E : PartialMatch n r)
    (F : MatchOn E.val.support) : ℝ :=
  if h : ∃ σ : PM n, restrictToSet E.val.support σ = F then A_op μ (indB E) h.choose else 0

lemma cExact_eq_of_restrictToSet {n r : ℕ} (μ : Nat.Partition n) (E : PartialMatch n r)
    {F : MatchOn E.val.support} {σ : PM n} (hσ : restrictToSet E.val.support σ = F) :
    cExact μ E F = A_op μ (indB E) σ := by
  unfold cExact
  have hex : ∃ σ' : PM n, restrictToSet E.val.support σ' = F := ⟨σ, hσ⟩
  simp only [hex, ↓reduceDIte]
  exact A_op_indB_eq_of_restrictToSet_eq μ E (hex.choose_spec.trans hσ.symm)

theorem A_op_indB_eq_sum_indExact {n r : ℕ} (μ : Nat.Partition n) (E : PartialMatch n r) :
    A_op μ (indB E) = ∑ F : MatchOn E.val.support, cExact μ E F • indExact E.val.support F := by
  ext σ
  rw [pmVec_sum_apply, Finset.sum_eq_single (restrictToSet E.val.support σ)]
  · rw [PiLp.smul_apply, smul_eq_mul, cExact_eq_of_restrictToSet μ E rfl]
    have h1 : indExact E.val.support (restrictToSet E.val.support σ) σ = 1 := by
      change (if restrictToSet E.val.support σ = restrictToSet E.val.support σ then (1 : ℝ) else 0) = 1
      simp
    rw [h1, mul_one]
  · intro F _ hne
    rw [PiLp.smul_apply, smul_eq_mul]
    have h0 : indExact E.val.support F σ = 0 := by
      change (if restrictToSet E.val.support σ = F then (1 : ℝ) else 0) = 0
      exact ite_eq_right_iff.mpr fun h => absurd h.symm hne
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (U : Finset α) (hU : U.Nonempty) :
    ∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) = 0 := by
  obtain ⟨a, ha⟩ := hU
  let U' := U.erase a
  have hcard : U.card = U'.card + 1 := (Finset.card_erase_add_one ha).symm
  have hpart : U.powerset = U'.powerset ∪ U'.powerset.image (insert a) := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hT
      by_cases haT : a ∈ T
      · refine Or.inr ⟨T.erase a, fun x hx => ?_, Finset.insert_erase haT⟩
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hT (Finset.mem_of_mem_erase hx)⟩
      · exact Or.inl fun x hx => Finset.mem_erase.mpr ⟨fun h => haT (h ▸ hx), hT hx⟩
    · rintro (hT | ⟨T', hT', rfl⟩)
      · exact Finset.Subset.trans hT (Finset.erase_subset a U)
      · exact Finset.insert_subset ha (Finset.Subset.trans hT' (Finset.erase_subset a U))
  have hdisj : Disjoint U'.powerset (U'.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]; intro T h1 h2
    obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp h2
    have := Finset.mem_powerset.mp h1 (Finset.mem_insert_self a T')
    exact (Finset.mem_erase.mp this).1 rfl
  have hinj : Set.InjOn (insert a) (U'.powerset : Set (Finset α)) := fun T₁ h1 T₂ h2 heq => by
    have h1a : a ∉ T₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp h1 h)).1 rfl
    have h2a : a ∉ T₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp h2 h)).1 rfl
    have := congrArg (fun S => S.erase a) heq
    rwa [Finset.erase_insert h1a, Finset.erase_insert h2a] at this
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hTa : a ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
  have hTle : T.card ≤ U'.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
  rw [Finset.card_insert_of_notMem hTa, hcard, show U'.card + 1 - (T.card + 1) = U'.card - T.card by omega,
      show U'.card + 1 - T.card = (U'.card - T.card) + 1 by omega, pow_succ]
  ring

/-- Exact Mobius inversion of `inner ℝ (indExact S F) f` for `f ∈ W_ge n r` (`|S| = 2r`). -/
theorem inner_indExact_W_ge {n r : ℕ} (hr : r ≤ n) {S : Finset (Fin (2 * n))} (hS : S.card = 2 * r)
    {f : PMVec n} (hf : f ∈ W_ge n r) (F : MatchOn S) :
    inner ℝ (indExact S F) f =
      (-1 : ℝ) ^ (r - F.val.support.card / 2) *
        ∑ G ∈ fullMatchOn n r S, if subMatch F.val G.val then N_op n r f G else 0 := by
  suffices ∀ d : ℕ, ∀ F : MatchOn S, r - F.val.support.card / 2 = d →
      inner ℝ (indExact S F) f =
        (-1 : ℝ) ^ d * ∑ G ∈ fullMatchOn n r S, if subMatch F.val G.val then N_op n r f G else 0 from
    this (r - F.val.support.card / 2) F rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro F hd
    obtain ⟨k, hk⟩ := even_card_support_of_involution F.prop.1
    have hFcard : F.val.support.card = 2 * k := by omega
    have hk_le : k ≤ r := by have := Finset.card_le_card F.prop.2; omega
    by_cases hd0 : d = 0
    · subst hd0
      have hkr : k = r := by omega
      have hsupp : F.val.support = S := Finset.eq_of_subset_of_card_le F.prop.2 (by omega)
      let G0 : PartialMatch n r := ⟨F.val, F.prop.1, by omega⟩
      have hG0_in : G0 ∈ fullMatchOn n r S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp⟩
      have hEx_eq : indExact S F = indB G0 := by
        ext σ
        change (if restrictToSet S σ = F then (1 : ℝ) else 0) = if subMatch G0.val σ.val then 1 else 0
        have hiff : restrictToSet S σ = F ↔ subMatch G0.val σ.val := by
          constructor
          · intro h; rw [subMatch_restrictToSet_iff F σ, h]; exact subMatch_refl F.val
          · intro h
            have hsub := (subMatch_restrictToSet_iff F σ).mp h
            apply Subtype.ext; apply Equiv.Perm.ext; intro x
            by_cases hx : x ∈ S
            · have hxF : x ∈ F.val.support := by rwa [hsupp]
              exact hsub x hxF
            · have hx1 : x ∉ (restrictToSet S σ).val.support := fun hm => hx ((restrictToSet S σ).prop.2 hm)
              have hx2 : x ∉ F.val.support := fun hm => hx (F.prop.2 hm)
              rw [Equiv.Perm.notMem_support.mp hx1, Equiv.Perm.notMem_support.mp hx2]
        exact if_congr hiff rfl rfl
      rw [hEx_eq, pow_zero, one_mul, Finset.sum_eq_single G0]
      · simp only [show subMatch F.val G0.val from subMatch_refl F.val, ↓reduceIte]
        rw [N_op_apply, inner_indB]
      · intro G hG hne
        have hnot : ¬ subMatch F.val G.val := fun hsub => hne (by
          apply Subtype.ext; apply Equiv.Perm.ext; intro x
          by_cases hx : x ∈ S
          · have hxF : x ∈ F.val.support := by rwa [hsupp]
            exact hsub x hxF
          · have hxG : x ∉ G.val.support := by rw [(Finset.mem_filter.mp hG).2]; exact hx
            have hx0 : x ∉ G0.val.support := by change x ∉ F.val.support; rw [hsupp]; exact hx
            rw [Equiv.Perm.notMem_support.mp hxG, Equiv.Perm.notMem_support.mp hx0])
        simp [hnot]
      · intro h; exact absurd hG0_in h
    · have hk_lt : k < r := by omega
      let EF : PartialMatch n k := ⟨F.val, F.prop.1, hFcard⟩
      let strictlyAbove := Finset.univ.filter (fun F' : MatchOn S => subMatch F.val F'.val ∧ F' ≠ F)
      have hsum : indB EF = indExact S F + ∑ F' ∈ strictlyAbove, indExact S F' := by
        ext σ
        rw [PiLp.add_apply, pmVec_sum_apply, indB_apply, show indExact S F σ =
            if restrictToSet S σ = F then 1 else 0 from rfl]
        have hsub_iff : subMatch EF.val σ.val ↔ subMatch F.val (restrictToSet S σ).val :=
          subMatch_restrictToSet_iff F σ
        by_cases hsub : subMatch EF.val σ.val
        · rw [ite_eq_left_iff.mpr fun h => absurd hsub h]
          by_cases heq : restrictToSet S σ = F
          · rw [ite_eq_left_iff.mpr fun h => absurd heq h]
            have h0 : ∑ F' ∈ strictlyAbove, indExact S F' σ = 0 :=
              Finset.sum_eq_zero fun F' hF' => by
                change (if restrictToSet S σ = F' then (1 : ℝ) else 0) = 0
                rw [heq]; exact ite_eq_right_iff.mpr fun h => absurd h.symm (Finset.mem_filter.mp hF').2.2
            rw [h0, add_zero]
          · rw [ite_eq_right_iff.mpr fun h => absurd h heq, zero_add]
            have hmem : restrictToSet S σ ∈ strictlyAbove :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hsub_iff.mp hsub, heq⟩⟩
            rw [Finset.sum_eq_single (restrictToSet S σ)]
            · change (1 : ℝ) = if restrictToSet S σ = restrictToSet S σ then 1 else 0; simp
            · intro F' _ hne
              change (if restrictToSet S σ = F' then (1 : ℝ) else 0) = 0
              exact ite_eq_right_iff.mpr fun h => absurd h.symm hne
            · intro h; exact absurd hmem h
        · rw [ite_eq_right_iff.mpr fun h => absurd h hsub]
          have hnot_sub : ¬ subMatch F.val (restrictToSet S σ).val := mt hsub_iff.mpr hsub
          have hneF : restrictToSet S σ ≠ F := fun h => hnot_sub (h ▸ subMatch_refl F.val)
          rw [ite_eq_right_iff.mpr fun h => absurd h hneF, zero_add]
          symm
          refine Finset.sum_eq_zero fun F' hF' => ?_
          have hne : restrictToSet S σ ≠ F' := fun h => hnot_sub (h ▸ (Finset.mem_filter.mp hF').2.1)
          change (if restrictToSet S σ = F' then (1 : ℝ) else 0) = 0
          exact ite_eq_right_iff.mpr fun h => absurd h hne
      have hEF0 : inner ℝ (indB EF) f = 0 := by
        have hmem_le : indB EF ∈ W_le n (r - 1) := W_le_mono (by omega : k ≤ r - 1) (by omega)
          (Submodule.subset_span ⟨EF, rfl⟩)
        have hreq : r = (r - 1) + 1 := by omega
        have hf' : f ∈ (W_le n (r - 1))ᗮ := hreq ▸ hf
        exact hf' (indB EF) hmem_le
      have hneg : inner ℝ (indExact S F) f = -(∑ F' ∈ strictlyAbove, inner ℝ (indExact S F') f) := by
        have h1 := congrArg (fun v => inner ℝ v f) hsum
        rw [hEF0, inner_add_left, sum_inner] at h1; linarith
      rw [hneg]
      have hih_sum : ∑ F' ∈ strictlyAbove, inner ℝ (indExact S F') f =
          ∑ F' ∈ strictlyAbove,
            (-1 : ℝ) ^ (r - F'.val.support.card / 2) *
              ∑ G ∈ fullMatchOn n r S, if subMatch F'.val G.val then N_op n r f G else 0 := by
        refine Finset.sum_congr rfl fun F' hF' => ?_
        obtain ⟨hsub, hne⟩ := (Finset.mem_filter.mp hF').2
        have hssub : F.val.support ⊂ F'.val.support := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => by rw [Equiv.Perm.mem_support, hsub x hx]; exact Equiv.Perm.mem_support.mp hx,
            fun heq => hne ?_⟩
          apply Subtype.ext; apply Equiv.Perm.ext; intro x
          by_cases hx : x ∈ F.val.support
          · exact hsub x hx
          · rw [Equiv.Perm.notMem_support.mp hx, Equiv.Perm.notMem_support.mp (heq ▸ hx)]
        obtain ⟨k', hk'⟩ := even_card_support_of_involution F'.prop.1
        have hlt_card : F.val.support.card < F'.val.support.card := Finset.card_lt_card hssub
        exact ih (r - F'.val.support.card / 2) (by omega) F' rfl
      rw [hih_sum]
      have hswap : ∑ F' ∈ strictlyAbove,
            (-1 : ℝ) ^ (r - F'.val.support.card / 2) *
              ∑ G ∈ fullMatchOn n r S, (if subMatch F'.val G.val then N_op n r f G else 0) =
          ∑ G ∈ fullMatchOn n r S,
            (∑ F' ∈ strictlyAbove,
              if subMatch F'.val G.val then (-1 : ℝ) ^ (r - F'.val.support.card / 2) else 0) *
              N_op n r f G := by
        simp_rw [Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun G _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun F' _ => by split_ifs <;> ring
      rw [hswap, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun G hG => ?_
      by_cases hFG : subMatch F.val G.val
      · simp only [hFG, ↓reduceIte]
        let U := edgeSet G.val \ edgeSet F.val
        have hesub : edgeSet F.val ⊆ edgeSet G.val := edgeSet_subset_of_subMatch hFG
        have hUcard : U.card = d := by
          rw [Finset.card_sdiff_of_subset hesub, edgeSet_card_eq_div_two G.prop.1,
              edgeSet_card_eq_div_two F.prop.1, G.prop.2]; omega
        have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
        have hbij : ∑ F' ∈ strictlyAbove, (if subMatch F'.val G.val then (-1 : ℝ) ^ (r - F'.val.support.card / 2) else 0) =
            ∑ T ∈ U.powerset.filter (fun T => T.Nonempty), (-1 : ℝ) ^ (U.card - T.card) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun F' _ => edgeSet F'.val \ edgeSet F.val) ?_ ?_ ?_ ?_
          · intro F' hF'
            have h1 := (Finset.mem_filter.mp hF').1
            have hF'G : subMatch F'.val G.val := (Finset.mem_filter.mp hF').2
            obtain ⟨hFF', hne⟩ := (Finset.mem_filter.mp h1).2
            have he1 : edgeSet F.val ⊆ edgeSet F'.val := edgeSet_subset_of_subMatch hFF'
            have he2 : edgeSet F'.val ⊆ edgeSet G.val := edgeSet_subset_of_subMatch hF'G
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff he2 le_rfl), ?_⟩
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            have heq_e : edgeSet F'.val = edgeSet F.val := Finset.Subset.antisymm hemp he1
            apply hne; apply Subtype.ext
            rw [← restrictEdges_edgeSet_eq F'.prop.1 G.prop.1 hF'G,
                ← restrictEdges_edgeSet_eq F.prop.1 G.prop.1 hFG, heq_e]
          · intro F1 h1 F2 h2 heq
            have h1G : subMatch F1.val G.val := (Finset.mem_filter.mp h1).2
            have h2G : subMatch F2.val G.val := (Finset.mem_filter.mp h2).2
            have hF1 : edgeSet F.val ⊆ edgeSet F1.val :=
              edgeSet_subset_of_subMatch (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
            have hF2 : edgeSet F.val ⊆ edgeSet F2.val :=
              edgeSet_subset_of_subMatch (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
            have heq_e : edgeSet F1.val = edgeSet F2.val := by
              rw [← Finset.union_sdiff_of_subset hF1, ← Finset.union_sdiff_of_subset hF2, heq]
            apply Subtype.ext
            rw [← restrictEdges_edgeSet_eq F1.prop.1 G.prop.1 h1G,
                ← restrictEdges_edgeSet_eq F2.prop.1 G.prop.1 h2G, heq_e]
          · intro T hT
            have hTU : T ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
            have hTne : T.Nonempty := (Finset.mem_filter.mp hT).2
            let A := edgeSet F.val ∪ T
            have hAG : A ⊆ edgeSet G.val := Finset.union_subset hesub (Finset.Subset.trans hTU Finset.sdiff_subset)
            have hsupp_sub : (restrictEdges G.val G.prop.1 A).support ⊆ S := by
              rw [← (Finset.mem_filter.mp hG).2]
              intro x hx
              rw [Equiv.Perm.mem_support] at hx ⊢
              rw [restrictEdges_subMatch G.prop.1 A x (Equiv.Perm.mem_support.mpr hx)]; exact hx
            let F' : MatchOn S := ⟨restrictEdges G.val G.prop.1 A, restrictEdges_involution G.prop.1 A, hsupp_sub⟩
            have hF'e : edgeSet F'.val = A := edgeSet_restrictEdges G.prop.1 hAG
            have hF'G : subMatch F'.val G.val := restrictEdges_subMatch G.prop.1 A
            have hFF' : subMatch F.val F'.val :=
              (subMatch_iff_edgeSet_subset F.prop.1 G.prop.1 hFG F'.prop.1 hF'G).mpr
                (by rw [hF'e]; exact Finset.subset_union_left)
            have hdisj_FT : Disjoint (edgeSet F.val) T :=
              Disjoint.mono_right hTU disjoint_sdiff_self_right
            have hne : F' ≠ F := fun heq => by
              have h1 := congrArg (fun M : MatchOn S => edgeSet M.val) heq
              rw [hF'e] at h1
              obtain ⟨x, hxT⟩ := hTne
              have hxF : x ∈ edgeSet F.val := h1 ▸ Finset.mem_union_right _ hxT
              exact Finset.disjoint_left.mp hdisj_FT hxF hxT
            refine ⟨F', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFF', hne⟩, hF'G⟩, ?_⟩
            rw [hF'e, Finset.union_sdiff_cancel_left hdisj_FT]
          · intro F' hF'
            have hFF' : subMatch F.val F'.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hF').1).2.1
            have he1 : edgeSet F.val ⊆ edgeSet F'.val := edgeSet_subset_of_subMatch hFF'
            have hcF' : (edgeSet F'.val).card = F'.val.support.card / 2 := edgeSet_card_eq_div_two F'.prop.1
            have hcF : (edgeSet F.val).card = k := by rw [edgeSet_card_eq_div_two F.prop.1]; omega
            rw [Finset.card_sdiff_of_subset he1, hUcard, hcF', hcF]
            have hle : k ≤ F'.val.support.card / 2 := by have := Finset.card_le_card he1; omega
            have hle2 : F'.val.support.card / 2 ≤ r := by have := Finset.card_le_card F'.prop.2; omega
            congr 1; omega
        have hpow_tot := sum_powerset_neg_one_pow U hUne
        have hsplit : ∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) =
            (-1 : ℝ) ^ U.card + ∑ T ∈ U.powerset.filter (fun T => T.Nonempty), (-1 : ℝ) ^ (U.card - T.card) := by
          conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset U)]
          simp only [Finset.card_empty, Nat.sub_zero]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext T; simp only [Finset.mem_erase, Finset.mem_filter, Finset.nonempty_iff_ne_empty]; tauto
        have hcoeff : ∑ F' ∈ strictlyAbove,
            (if subMatch F'.val G.val then (-1 : ℝ) ^ (r - F'.val.support.card / 2) else 0) =
            -((-1 : ℝ) ^ d) := by
          rw [hbij, ← hUcard]; linarith
        rw [hcoeff]; ring
      · simp only [hFG, ↓reduceIte, mul_zero]
        have hzero : ∑ F' ∈ strictlyAbove,
            (if subMatch F'.val G.val then (-1 : ℝ) ^ (r - F'.val.support.card / 2) else 0) = 0 :=
          Finset.sum_eq_zero fun F' hF' => by
            have hFF' := (Finset.mem_filter.mp hF').2.1
            have hnot : ¬ subMatch F'.val G.val := fun hF'G => hFG (fun x hx => by
              have hx' : x ∈ F'.val.support := by
                rw [Equiv.Perm.mem_support, hFF' x hx]; exact Equiv.Perm.mem_support.mp hx
              exact (hF'G x hx').trans (hFF' x hx))
            simp [hnot]
        rw [hzero, zero_mul, neg_zero]

/-- **`Lemma L7` (Universal Master `W_r`-Localization):**
    For every `r ≤ n`, `μ : Nat.Partition n`, `f ∈ W_ge n r`, and `E : PartialMatch n r`,
    `(N_r (A_μ f)) E` depends only on `(N_r f) G` for `G ∈ fullMatchOn n r E.support`,
    via exact Mobius inversion of `cExact μ E F`. -/
theorem L7_master_localization {n r : ℕ} (hr : r ≤ n) (μ : Nat.Partition n)
    {f : PMVec n} (hf : f ∈ W_ge n r) (E : PartialMatch n r) :
    N_op n r (A_op μ f) E =
      ∑ G ∈ fullMatchOn n r E.val.support,
        (∑ F : MatchOn E.val.support,
          if subMatch F.val G.val then
            (-1 : ℝ) ^ (r - F.val.support.card / 2) * cExact μ E F
          else 0) * N_op n r f G := by
  have h1 : N_op n r (A_op μ f) E = inner ℝ (A_op μ (indB E)) f := by
    rw [N_op_apply, ← inner_indB, A_op_isSymmetric]
  rw [h1, A_op_indB_eq_sum_indExact μ E, sum_inner]
  have h2 : ∑ F : MatchOn E.val.support, inner ℝ (cExact μ E F • indExact E.val.support F) f =
      ∑ F : MatchOn E.val.support,
        ∑ G ∈ fullMatchOn n r E.val.support,
          (if subMatch F.val G.val then (-1 : ℝ) ^ (r - F.val.support.card / 2) * cExact μ E F else 0) *
            N_op n r f G := by
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real, inner_indExact_W_ge hr E.prop.2 hf F,
        ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun G _ => by split_ifs <;> ring
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun G _ => by rw [Finset.sum_mul]

/-! ### Section 2. Double Counting for `cExact` -/

/-- Exact fiber of matchings `σ : PM n` whose restriction to `S` is `F`. -/
def fiberPM {n : ℕ} (S : Finset (Fin (2 * n))) (F : MatchOn S) : Finset (PM n) :=
  Finset.univ.filter (fun σ : PM n => restrictToSet S σ = F)

/-- Relative fiber of `μ`-neighbors `σ` of `τ` whose restriction to `S` is `F`. -/
def relFiber {n : ℕ} (μ : Nat.Partition n) (τ : PM n) (S : Finset (Fin (2 * n)))
    (F : MatchOn S) : Finset (PM n) :=
  Finset.univ.filter (fun σ : PM n => pmRel μ τ σ ∧ restrictToSet S σ = F)

/-- Double-counting identity: `|fiberPM S F| * cExact μ E F = (2(n-r)-1)!! * |relFiber μ τ₀ S F|`
    for any fixed `τ₀ ∈ starPM E`. -/
theorem card_fiberPM_mul_cExact {n r : ℕ} (hr : r ≤ n) (μ : Nat.Partition n)
    (E : PartialMatch n r) (F : MatchOn E.val.support)
    {τ₀ : PM n} (hτ₀ : subMatch E.val τ₀.val) :
    ((fiberPM E.val.support F).card : ℝ) * cExact μ E F =
      (oddDoubleFact (n - r) : ℝ) * ((relFiber μ τ₀ E.val.support F).card : ℝ) := by
  let S := E.val.support
  have hlhs : ((fiberPM S F).card : ℝ) * cExact μ E F =
      ∑ σ ∈ fiberPM S F, A_op μ (indB E) σ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun σ hσ => cExact_eq_of_restrictToSet μ E (Finset.mem_filter.mp hσ).2
  have hsum_swap : ∑ σ ∈ fiberPM S F, A_op μ (indB E) σ =
      ∑ τ ∈ starPM E, ((relFiber μ τ S F).card : ℝ) := by
    have hstep : ∀ σ ∈ fiberPM S F, A_op μ (indB E) σ =
        ∑ τ ∈ starPM E, if pmRel μ τ σ then (1 : ℝ) else 0 := fun σ _ => by
      rw [A_op_apply]
      have h1 : ∀ τ : PM n, (if pmRel μ σ τ then indB E τ else 0) =
          if subMatch E.val τ.val then (if pmRel μ τ σ then (1 : ℝ) else 0) else 0 := fun τ => by
        rw [indB_apply]
        by_cases hrel : pmRel μ σ τ
        · simp [hrel, (pmRel_symm μ σ τ).mp hrel]
        · simp [hrel, mt (pmRel_symm μ τ σ).mp hrel]
      simp_rw [h1]; rw [← Finset.sum_filter]; rfl
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext σ
    simp only [fiberPM, relFiber, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hconst : ∀ τ ∈ starPM E, (relFiber μ τ S F).card = (relFiber μ τ₀ S F).card := fun τ hτ => by
    have hsubτ : subMatch E.val τ.val := (Finset.mem_filter.mp hτ).2
    have hmatch : ∀ x ∈ S, (τ.val x ∈ S ↔ τ₀.val x ∈ S) ∧ (τ.val x ∈ S → τ.val x = τ₀.val x) := fun x hx => by
      have h1 : τ.val x = E.val x := hsubτ x hx
      have h2 : τ₀.val x = E.val x := hτ₀ x hx
      rw [h1, h2]; exact ⟨Iff.rfl, fun _ => rfl⟩
    obtain ⟨g, hfix, hg⟩ := exists_fix_set_conjPM S hmatch
    have hginv_g : ∀ t, g⁻¹ (g t) = t := fun t => by
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    have hg_ginv : ∀ t, g (g⁻¹ t) = t := fun t => by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    refine Finset.card_bij (fun σ _ => conjPM g σ) ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨hrel, hres⟩ := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [← hg, pmRel_conj]; exact hrel
      · rw [← hres, restrictToSet_eq_iff]; intro x hx
        have hgx : g x = x := hfix x hx
        have hg_inv_x : g⁻¹ x = x := by conv_lhs => rw [← hgx]; exact hginv_g x
        have hval : (conjPM g σ).val x = g (σ.val x) := by
          rw [conjPM_val, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg_inv_x]
        rw [hval]
        refine ⟨⟨fun h => ?_, fun h => by rw [hfix _ h]; exact h⟩, fun h => ?_⟩
        · by_contra hnot
          have hg_mem := hfix (g (σ.val x)) h
          exact hnot ((g.injective hg_mem) ▸ h)
        · have hmem : σ.val x ∈ S := by
            by_contra hnot
            have hg_mem := hfix (g (σ.val x)) h
            exact hnot ((g.injective hg_mem) ▸ h)
          exact hfix _ hmem
    · intro σ₁ _ σ₂ _ h; exact (conjPM g).injective h
    · intro σ' hσ'
      obtain ⟨hrel, hres⟩ := (Finset.mem_filter.mp hσ').2
      refine ⟨conjPM g⁻¹ σ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
              by rw [← conjPM_mul, mul_inv_cancel, conjPM_one]⟩
      · have h1 := (pmRel_conj μ g⁻¹ τ₀ σ').mpr hrel
        have h2 : conjPM g⁻¹ τ₀ = τ := by rw [← hg, ← conjPM_mul, inv_mul_cancel, conjPM_one]
        rwa [h2] at h1
      · rw [← hres, restrictToSet_eq_iff]; intro x hx
        have hgx : g x = x := hfix x hx
        have hval : (conjPM g⁻¹ σ').val x = g⁻¹ (σ'.val x) := by
          rw [conjPM_val, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, inv_inv, hgx]
        rw [hval]
        refine ⟨⟨fun h => ?_, fun h => by
          have h1 : g⁻¹ (σ'.val x) = σ'.val x := by conv_lhs => rw [← hfix _ h]; exact hginv_g _
          rwa [h1]⟩, fun h => ?_⟩
        · have h1 := hfix _ h; rw [hg_ginv] at h1; exact h1 ▸ h
        · have h1 := hfix _ h; rw [hg_ginv] at h1; exact h1.symm
  rw [hlhs, hsum_swap, Finset.sum_congr rfl fun τ hτ => by rw [hconst τ hτ],
      Finset.sum_const, nsmul_eq_mul, card_starPM E hr]

/-- Universal exact cardinality of `fiberPM S F` by induction on `u = (S \ F.support).card`. -/
theorem card_fiberPM_general : ∀ (u n : ℕ) (S : Finset (Fin (2 * n))) (F : MatchOn S),
    (S \ F.val.support).card = u →
    (fiberPM S F).card =
      if u ≤ 2 * n - S.card then
        (∏ i ∈ Finset.range u, (2 * n - S.card - i)) * oddDoubleFact (n - F.val.support.card / 2 - u)
      else 0 := by
  intro u
  induction u with
  | zero =>
    intro n S F hu
    have hsupp : F.val.support = S := by
      have hemp := Finset.card_eq_zero.mp hu
      rw [Finset.sdiff_eq_empty_iff_subset] at hemp
      exact Finset.Subset.antisymm F.prop.2 hemp
    obtain ⟨k, hk⟩ := even_card_support_of_involution F.prop.1
    have hFcard : F.val.support.card = 2 * k := by omega
    have hk_le : k ≤ n := by
      have : F.val.support.card ≤ Fintype.card (Fin (2 * n)) := Finset.card_le_univ _
      rw [Fintype.card_fin] at this; omega
    let E : PartialMatch n k := ⟨F.val, F.prop.1, hFcard⟩
    have hfib_eq : fiberPM S F = starPM E := by
      ext σ; simp only [fiberPM, starPM, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; rw [subMatch_restrictToSet_iff F σ, h]; exact subMatch_refl F.val
      · intro h
        have hsub := (subMatch_restrictToSet_iff F σ).mp h
        apply Subtype.ext; apply Equiv.Perm.ext; intro x
        by_cases hx : x ∈ S
        · have hxF : x ∈ F.val.support := by rwa [hsupp]
          exact hsub x hxF
        · rw [Equiv.Perm.notMem_support.mp (fun hm => hx ((restrictToSet S σ).prop.2 hm)),
              Equiv.Perm.notMem_support.mp (fun hm => hx (F.prop.2 hm))]
    simp only [Nat.zero_le, ↓reduceIte, Finset.prod_range_zero, one_mul, Nat.sub_zero]
    rw [hfib_eq, card_starPM E hk_le]; congr 1; omega
  | succ u ih =>
    intro n S F hu
    have hUne : (S \ F.val.support).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxU⟩ := hUne
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hxU).1
    have hxF : x ∉ F.val.support := (Finset.mem_sdiff.mp hxU).2
    let Sc := Finset.univ \ S
    have hSc_card : Sc.card = 2 * n - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hpart : (fiberPM S F).card =
        ∑ y ∈ Sc, ((fiberPM S F).filter (fun σ => σ.val x = y)).card := by
      refine Finset.card_eq_sum_card_fiberwise fun σ hσ => ?_
      rw [Finset.mem_coe] at hσ ⊢
      have hres := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hyS => ?_⟩
      have hval : (restrictToSet S σ).val x = σ.val x := by
        rw [restrictToSet_apply]; simp [hxS, hyS]
      rw [hres] at hval
      exact σ.ne_self x (hval.symm.trans (Equiv.Perm.notMem_support.mp hxF))
    by_cases hle : u + 1 ≤ 2 * n - S.card
    · have hn1 : 1 ≤ n := by omega
      have hconst : ∀ y ∈ Sc, ((fiberPM S F).filter (fun σ => σ.val x = y)).card =
          (∏ i ∈ Finset.range u, (2 * n - S.card - 1 - i)) *
            oddDoubleFact (n - F.val.support.card / 2 - (u + 1)) := fun y hy => by
        have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
        have hxy : x ≠ y := fun h => hyS (h ▸ hxS)
        let exy := edgeMatch x y hxy
        let cEq := complEquivFin exy hn1
        have hsupp_exy : exy.val.support = {x, y} := by rw [edgeMatch_val, Equiv.Perm.support_swap hxy]
        have hS'_sub : ∀ z ∈ S.erase x, z ∉ exy.val.support := fun z hz => by
          rw [hsupp_exy]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(Finset.mem_erase.mp hz).1, fun h => hyS (h ▸ (Finset.mem_erase.mp hz).2)⟩
        let S' : Finset (Fin (2 * (n - 1))) :=
          (S.erase x).attach.map ⟨fun z => cEq ⟨z.val, hS'_sub z.val z.prop⟩, fun a b h => by
            apply Subtype.ext
            exact congrArg (fun p : { w // w ∉ exy.val.support } => p.val) (cEq.injective h)⟩
        have hS'_card : S'.card = S.card - 1 := by
          rw [Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem hxS]
        have hF_fix : ∀ z ∈ exy.val.support, F.val z = z := fun z hz => by
          rw [hsupp_exy] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Equiv.Perm.notMem_support.mp hxF
          · exact Equiv.Perm.notMem_support.mp (fun h => hyS (F.prop.2 h))
        have hF_pres : ∀ z : { z // z ∉ exy.val.support }, F.val z.val ∉ exy.val.support := fun z hm => by
          have := hF_fix (F.val z.val) hm
          have h2 : F.val (F.val z.val) = z.val := by
            have := Equiv.Perm.ext_iff.mp F.prop.1 z.val; simpa [Equiv.Perm.mul_apply] using this
          rw [h2] at this; exact z.prop (this ▸ hm)
        let F_sub : Equiv.Perm { z // z ∉ exy.val.support } :=
          { toFun := fun z => ⟨F.val z.val, hF_pres z⟩
            invFun := fun z => ⟨F.val z.val, hF_pres z⟩
            left_inv := fun z => Subtype.ext (by
              have := Equiv.Perm.ext_iff.mp F.prop.1 z.val; simpa [Equiv.Perm.mul_apply] using this)
            right_inv := fun z => Subtype.ext (by
              have := Equiv.Perm.ext_iff.mp F.prop.1 z.val; simpa [Equiv.Perm.mul_apply] using this) }
        let F'_perm : Equiv.Perm (Fin (2 * (n - 1))) := cEq.permCongr F_sub
        have hF'_inv : F'_perm * F'_perm = 1 := by
          apply Equiv.Perm.ext; intro t
          simp only [F'_perm, F_sub, Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.Perm.one_apply,
            Equiv.coe_fn_mk]
          have h2 : F.val (F.val (cEq.symm t).val) = (cEq.symm t).val := by
            have := Equiv.Perm.ext_iff.mp F.prop.1 (cEq.symm t).val; simpa [Equiv.Perm.mul_apply] using this
          simp [h2]
        have hF'_supp_sub : F'_perm.support ⊆ S' := fun t ht => by
          rw [Equiv.Perm.mem_support] at ht
          have hne : F.val (cEq.symm t).val ≠ (cEq.symm t).val := fun heq => ht (by
            simp [F'_perm, F_sub, heq])
          have hmemF : (cEq.symm t).val ∈ F.val.support := Equiv.Perm.mem_support.mpr hne
          have hmemS : (cEq.symm t).val ∈ S.erase x :=
            Finset.mem_erase.mpr ⟨fun h => hxF (h ▸ hmemF), F.prop.2 hmemF⟩
          refine Finset.mem_map.mpr ⟨⟨(cEq.symm t).val, hmemS⟩, Finset.mem_attach _ _, ?_⟩
          exact cEq.apply_symm_apply t
        let F' : MatchOn S' := ⟨F'_perm, hF'_inv, hF'_supp_sub⟩
        have hF'_card : F'.val.support.card = F.val.support.card := by
          refine Finset.card_bij (fun t _ => (cEq.symm t).val) ?_ ?_ ?_
          · intro t ht
            rw [Equiv.Perm.mem_support] at ht ⊢
            exact fun heq => ht (by simp [F', F'_perm, F_sub, heq])
          · intro t1 _ t2 _ h; exact cEq.symm.injective (Subtype.ext h)
          · intro z hz
            have hz_not : z ∉ exy.val.support := fun hm =>
              Equiv.Perm.mem_support.mp hz (hF_fix z hm)
            refine ⟨cEq ⟨z, hz_not⟩, ?_, by simp⟩
            rw [Equiv.Perm.mem_support]; intro heq
            have h1 := congrArg (fun a => (cEq.symm a).val) heq
            simp [F', F'_perm, F_sub] at h1
            exact Equiv.Perm.mem_support.mp hz h1
        have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hxS⟩
        have hU'_card : (S' \ F'.val.support).card = u := by
          rw [Finset.card_sdiff_of_subset F'.prop.2, hS'_card, hF'_card]
          have h1 := Finset.card_sdiff_of_subset F.prop.2
          omega
        have hmemS'_iff : ∀ (t : Fin (2 * (n - 1))), t ∈ S' ↔ (cEq.symm t).val ∈ S := fun t => by
          simp only [S', Finset.mem_map, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨⟨a, ha⟩, heq⟩
            change cEq ⟨a, _⟩ = t at heq
            have ha' : (cEq.symm t).val = a := by rw [← heq]; simp
            exact ha' ▸ (Finset.mem_erase.mp ha).2
          · intro htS
            have hne : (cEq.symm t).val ≠ x := fun h => (cEq.symm t).prop (by rw [h, hsupp_exy]; simp)
            refine ⟨⟨(cEq.symm t).val, Finset.mem_erase.mpr ⟨hne, htS⟩⟩, ?_⟩
            exact cEq.apply_symm_apply t
        have hlift_apply : ∀ (σ' : PM (n - 1)) (t : Fin (2 * (n - 1))),
            ((starPM_equiv exy hn1).symm σ').val.val (cEq.symm t).val = (cEq.symm (σ'.val t)).val := fun σ' t => by
          have hfix : exy.val (cEq.symm t).val = (cEq.symm t).val := Equiv.Perm.notMem_support.mp (cEq.symm t).prop
          simp [starPM_equiv, starPM_equiv_fpfInv, FpfInv.congr, cEq, hfix]
        have hcard_eq : ((fiberPM S F).filter (fun σ => σ.val x = y)).card = (fiberPM S' F').card := by
          refine Finset.card_bij
            (fun σ hσ => starPM_equiv exy hn1 ⟨σ, (subMatch_edgeMatch_iff hxy σ).mpr (Finset.mem_filter.mp hσ).2⟩)
            ?_ ?_ ?_
          · intro σ hσ
            have hres := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
            have hσx := (Finset.mem_filter.mp hσ).2
            let σ' := starPM_equiv exy hn1 ⟨σ, (subMatch_edgeMatch_iff hxy σ).mpr hσx⟩
            have hσ_eq : ((starPM_equiv exy hn1).symm σ').val = σ :=
              congrArg Subtype.val ((starPM_equiv exy hn1).symm_apply_apply _)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            apply Subtype.ext; apply Equiv.Perm.ext; intro t
            change (if t ∈ S' ∧ σ'.val t ∈ S' then σ'.val t else t) = F'.val t
            have hσt : σ.val (cEq.symm t).val = (cEq.symm (σ'.val t)).val := by
              rw [← hσ_eq]; exact hlift_apply σ' t
            have hFt : F'.val t = cEq ⟨F.val (cEq.symm t).val, hF_pres (cEq.symm t)⟩ := by
              simp [F', F'_perm, F_sub]
            have hz_eq := congrArg (fun M : MatchOn S => M.val (cEq.symm t).val) hres
            rw [restrictToSet_apply] at hz_eq
            simp only [hmemS'_iff, ← hσt, hFt]
            by_cases hcond : (cEq.symm t).val ∈ S ∧ σ.val (cEq.symm t).val ∈ S
            · simp only [hcond, and_self, ↓reduceIte] at hz_eq ⊢
              apply cEq.symm.injective; apply Subtype.ext
              rw [Equiv.symm_apply_apply, ← hσt, hz_eq]
            · simp only [hcond, ↓reduceIte] at hz_eq ⊢
              apply cEq.symm.injective; apply Subtype.ext
              rw [Equiv.symm_apply_apply]; exact hz_eq
          · intro σ₁ _ σ₂ _ h
            exact congrArg Subtype.val ((starPM_equiv exy hn1).injective h)
          · intro σ' hσ'
            have hres' := (Finset.mem_filter.mp hσ').2
            let σ := ((starPM_equiv exy hn1).symm σ').val
            have hsub_σ : subMatch exy.val σ.val := ((starPM_equiv exy hn1).symm σ').prop
            have hσx : σ.val x = y := (subMatch_edgeMatch_iff hxy σ).mp hsub_σ
            have hσ_res : restrictToSet S σ = F := by
              apply Subtype.ext; apply Equiv.Perm.ext; intro z
              rw [restrictToSet_apply]
              by_cases hzx : z = x
              · subst hzx; simp [hxS, hyS, hσx, Equiv.Perm.notMem_support.mp hxF]
              · by_cases hzy : z = y
                · subst hzy; simp [hyS, Equiv.Perm.notMem_support.mp (fun h => hyS (F.prop.2 h))]
                · have hz_not : z ∉ exy.val.support := by rw [hsupp_exy]; simp [hzx, hzy]
                  let t := cEq ⟨z, hz_not⟩
                  have ht_eq : (cEq.symm t).val = z := by simp [t]
                  have hσz : σ.val z = (cEq.symm (σ'.val t)).val := by
                    rw [← ht_eq]; exact hlift_apply σ' t
                  have hres_t := congrArg (fun M : MatchOn S' => M.val t) hres'
                  rw [restrictToSet_apply] at hres_t
                  simp only [hmemS'_iff, ht_eq, ← hσz] at hres_t
                  have hF't : F'.val t = cEq ⟨F.val z, hF_pres ⟨z, hz_not⟩⟩ := by
                    simp [F', F'_perm, F_sub, t]
                  rw [hF't] at hres_t
                  have hres_val := congrArg (fun a => (cEq.symm a).val) hres_t
                  simp only [Equiv.symm_apply_apply] at hres_val
                  by_cases hcond : z ∈ S ∧ σ.val z ∈ S
                  · simp only [hcond, and_self, ↓reduceIte] at hres_val ⊢
                    rw [← hσz] at hres_val; exact hres_val
                  · simp only [hcond, ↓reduceIte] at hres_val ⊢
                    rw [ht_eq] at hres_val; exact hres_val
            refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_res⟩, hσx⟩, ?_⟩
            exact (starPM_equiv exy hn1).apply_symm_apply σ'
        rw [hcard_eq, ih (n - 1) S' F' hU'_card]
        have hle' : u ≤ 2 * (n - 1) - S'.card := by omega
        rw [ite_eq_left_iff.mpr fun h => absurd hle' h, hS'_card, hF'_card]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => by omega
        · congr 1; omega
      rw [hpart, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hSc_card,
          ite_eq_left_iff.mpr fun h => absurd hle h, Finset.prod_range_succ']
      have h1 : ∀ i ∈ Finset.range u, 2 * n - S.card - 1 - i = 2 * n - S.card - (i + 1) := fun i _ => by omega
      rw [Finset.prod_congr rfl h1, Nat.sub_zero]; ring
    · rw [ite_eq_right_iff.mpr fun h => absurd h hle]
      by_contra hne
      obtain ⟨σ, hσ⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      have hres := (Finset.mem_filter.mp hσ).2
      have hmaps : ∀ z ∈ S \ F.val.support, σ.val z ∈ Sc := fun z hz => by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hσzS => ?_⟩
        have hzS := (Finset.mem_sdiff.mp hz).1
        have hzF := (Finset.mem_sdiff.mp hz).2
        have hv : (restrictToSet S σ).val z = σ.val z := by rw [restrictToSet_apply]; simp [hzS, hσzS]
        rw [hres] at hv
        exact σ.ne_self z (hv.symm.trans (Equiv.Perm.notMem_support.mp hzF))
      have hle_card : (S \ F.val.support).card ≤ Sc.card :=
        Finset.card_le_card_of_injOn σ.val (fun z hz => hmaps z hz) (fun a _ b _ h => σ.val.injective h)
      omega

/-- Concrete fiber cardinality ratios `(fiberPM S F).card` for `|S| = 2 * r`, `k = |F|/2`:
    - `k = r`: `(2(n-r)-1)!!`
    - `k = r - 1` (`r ≥ 1, n ≥ r + 1`): `(2n - 2r) * (2(n-r)-1)!!`
    - `k = r - 2` (`r ≥ 2, n ≥ r + 2`): `(2n - 2r)(2n - 2r - 2) * (2(n-r)-1)!!`
    - `k = r - 3` (`r ≥ 3, n ≥ r + 3`): `(2n - 2r)(2n - 2r - 2)(2n - 2r - 4) * (2(n-r)-1)!!`
    - `n = 5, r = 3, k = 0`: `0` (hence `cExact μ E ∅ = 0` pole-free!). -/
lemma card_fiberPM_d0 {n r : ℕ} (_hr : r ≤ n) {S : Finset (Fin (2 * n))} (hS : S.card = 2 * r)
    (F : MatchOn S) (hF : F.val.support.card = 2 * r) :
    (fiberPM S F).card = oddDoubleFact (n - r) := by
  have hu : (S \ F.val.support).card = 0 := by rw [Finset.card_sdiff_of_subset F.prop.2, hS, hF]; omega
  rw [card_fiberPM_general 0 n S F hu]; simp [hF]

lemma card_fiberPM_d1 {n r : ℕ} (hr1 : 1 ≤ r) (hn : r + 1 ≤ n) {S : Finset (Fin (2 * n))}
    (hS : S.card = 2 * r) (F : MatchOn S) (hF : F.val.support.card = 2 * (r - 1)) :
    (fiberPM S F).card = (2 * n - 2 * r) * oddDoubleFact (n - r) := by
  have hu : (S \ F.val.support).card = 2 := by rw [Finset.card_sdiff_of_subset F.prop.2, hS, hF]; omega
  rw [card_fiberPM_general 2 n S F hu, hS, hF]
  have hle : 2 ≤ 2 * n - 2 * r := by omega
  simp only [hle, ↓reduceIte, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero]
  have hsub : n - 2 * (r - 1) / 2 - 2 = (n - r) - 1 := by omega
  have hstep : oddDoubleFact (n - r) = (2 * (n - r - 1) + 1) * oddDoubleFact (n - r - 1) := by
    conv_lhs => rw [show n - r = (n - r - 1) + 1 by omega, oddDoubleFact]
  rw [hsub, hstep, show 2 * n - 2 * r - 1 = 2 * (n - r - 1) + 1 by omega]; ring

lemma card_fiberPM_d2 {n r : ℕ} (hr2 : 2 ≤ r) (hn : r + 2 ≤ n) {S : Finset (Fin (2 * n))}
    (hS : S.card = 2 * r) (F : MatchOn S) (hF : F.val.support.card = 2 * (r - 2)) :
    (fiberPM S F).card = (2 * n - 2 * r) * (2 * n - 2 * r - 2) * oddDoubleFact (n - r) := by
  have hu : (S \ F.val.support).card = 4 := by rw [Finset.card_sdiff_of_subset F.prop.2, hS, hF]; omega
  rw [card_fiberPM_general 4 n S F hu, hS, hF]
  have hle : 4 ≤ 2 * n - 2 * r := by omega
  simp only [hle, ↓reduceIte, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero]
  have hsub : n - 2 * (r - 2) / 2 - 4 = n - r - 2 := by omega
  have hstep : oddDoubleFact (n - r) =
      (2 * (n - r - 1) + 1) * ((2 * (n - r - 2) + 1) * oddDoubleFact (n - r - 2)) := by
    conv_lhs => rw [show n - r = (n - r - 1) + 1 by omega, oddDoubleFact]
    congr 1
    conv_lhs => rw [show n - r - 1 = (n - r - 2) + 1 by omega, oddDoubleFact]
  rw [hsub, hstep, show 2 * n - 2 * r - 1 = 2 * (n - r - 1) + 1 by omega,
      show 2 * n - 2 * r - 3 = 2 * (n - r - 2) + 1 by omega]; ring

lemma card_fiberPM_d3 {n r : ℕ} (hr3 : 3 ≤ r) (hn : r + 3 ≤ n) {S : Finset (Fin (2 * n))}
    (hS : S.card = 2 * r) (F : MatchOn S) (hF : F.val.support.card = 2 * (r - 3)) :
    (fiberPM S F).card =
      (2 * n - 2 * r) * (2 * n - 2 * r - 2) * (2 * n - 2 * r - 4) * oddDoubleFact (n - r) := by
  have hu : (S \ F.val.support).card = 6 := by rw [Finset.card_sdiff_of_subset F.prop.2, hS, hF]; omega
  rw [card_fiberPM_general 6 n S F hu, hS, hF]
  have hle : 6 ≤ 2 * n - 2 * r := by omega
  simp only [hle, ↓reduceIte, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero]
  have hsub : n - 2 * (r - 3) / 2 - 6 = n - r - 3 := by omega
  have hstep : oddDoubleFact (n - r) =
      (2 * (n - r - 1) + 1) * ((2 * (n - r - 2) + 1) * ((2 * (n - r - 3) + 1) * oddDoubleFact (n - r - 3))) := by
    conv_lhs => rw [show n - r = (n - r - 1) + 1 by omega, oddDoubleFact]
    congr 1
    conv_lhs => rw [show n - r - 1 = (n - r - 2) + 1 by omega, oddDoubleFact]
    congr 1
    conv_lhs => rw [show n - r - 2 = (n - r - 3) + 1 by omega, oddDoubleFact]
  rw [hsub, hstep, show 2 * n - 2 * r - 1 = 2 * (n - r - 1) + 1 by omega,
      show 2 * n - 2 * r - 3 = 2 * (n - r - 2) + 1 by omega,
      show 2 * n - 2 * r - 5 = 2 * (n - r - 3) + 1 by omega]; ring

lemma cExact_n5_r3_empty_eq_zero (μ : Nat.Partition 5) (E : PartialMatch 5 3)
    (F : MatchOn E.val.support) (hF : F.val.support.card = 0) :
    cExact μ E F = 0 := by
  have hu : (E.val.support \ F.val.support).card = 6 := by
    rw [Finset.card_sdiff_of_subset F.prop.2, E.prop.2, hF]
  have h0 : (fiberPM E.val.support F).card = 0 := by
    rw [card_fiberPM_general 6 5 E.val.support F hu, E.prop.2]; simp
  unfold cExact
  have hno : ¬ ∃ σ : PM 5, restrictToSet E.val.support σ = F := fun ⟨σ, hσ⟩ => by
    have hmem : σ ∈ fiberPM E.val.support F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩
    exact absurd (Finset.card_pos.mpr ⟨σ, hmem⟩) (by omega)
  simp [hno]

/-! #### Exact Cycle-Length Vertex Counts for `pmRel μ τ σ` -/

lemma card_fix_pmRel {n : ℕ} (μ : Nat.Partition n) {τ σ : PM n} (h : pmRel μ τ σ) :
    (Finset.univ.filter (fun x : Fin (2 * n) => (τ.val * σ.val) x = x)).card = 2 * partCount μ 1 := by
  have hcomp : Finset.univ.filter (fun x : Fin (2 * n) => (τ.val * σ.val) x = x) =
      (τ.val * σ.val).supportᶜ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Equiv.Perm.mem_support, not_not]
  rw [hcomp, Finset.card_compl, Fintype.card_fin, ← Equiv.Perm.sum_cycleType, h, doubleGe2, Multiset.sum_add]
  have hs := sum_filter_ge_two_add_partCount_one μ
  omega

lemma card_cycle_len_pmRel {n c : ℕ} (hc : 2 ≤ c) (μ : Nat.Partition n) {τ σ : PM n} (h : pmRel μ τ σ) :
    (Finset.univ.filter (fun x : Fin (2 * n) =>
      ∃ d ∈ (τ.val * σ.val).cycleFactorsFinset, x ∈ d.support ∧ d.support.card = c)).card =
    2 * c * partCount μ c := by
  let π := τ.val * σ.val
  let Cc := π.cycleFactorsFinset.filter (fun d => d.support.card = c)
  have hCc_card : Cc.card = 2 * partCount μ c := by
    have hct : π.cycleType.count c = 2 * partCount μ c := by
      rw [h, doubleGe2, Multiset.count_add, Multiset.count_filter_of_pos hc]; unfold partCount; omega
    rw [← hct, Equiv.Perm.cycleType_def]
    have h1 : (π.cycleFactorsFinset.val.map (Finset.card ∘ Equiv.Perm.support)).count c =
        (Multiset.filter (fun d : Equiv.Perm (Fin (2 * n)) => d.support.card = c) π.cycleFactorsFinset.val).card := by
      rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
      congr 1; apply Multiset.filter_congr; intro d _; simp [eq_comm]
    exact h1.symm
  have hdisj : (Cc : Set (Equiv.Perm (Fin (2 * n)))).PairwiseDisjoint Equiv.Perm.support :=
    fun d1 h1 d2 h2 hne =>
      Equiv.Perm.disjoint_iff_disjoint_support.mp
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π
          (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne)
  have heq : Finset.univ.filter (fun x : Fin (2 * n) =>
        ∃ d ∈ π.cycleFactorsFinset, x ∈ d.support ∧ d.support.card = c) =
      Cc.biUnion Equiv.Perm.support := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Cc]; tauto
  rw [heq, Finset.card_biUnion hdisj]
  have hsum : ∑ d ∈ Cc, d.support.card = ∑ _d ∈ Cc, c :=
    Finset.sum_congr rfl fun d hd => (Finset.mem_filter.mp hd).2
  rw [hsum, Finset.sum_const, smul_eq_mul, hCc_card]; ring

lemma card_twoCycle_pmRel {n : ℕ} (μ : Nat.Partition n) {τ σ : PM n} (h : pmRel μ τ σ) :
    (Finset.univ.filter (fun x : Fin (2 * n) =>
      (τ.val * σ.val) x ≠ x ∧ (τ.val * σ.val) ((τ.val * σ.val) x) = x)).card =
    4 * partCount μ 2 := by
  let π := τ.val * σ.val
  have heq : Finset.univ.filter (fun x : Fin (2 * n) => π x ≠ x ∧ π (π x) = x) =
      Finset.univ.filter (fun x : Fin (2 * n) =>
        ∃ d ∈ π.cycleFactorsFinset, x ∈ d.support ∧ d.support.card = 2) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      let d := Equiv.swap x (π x)
      have hsupp : d.support = {x, π x} := Equiv.Perm.support_swap h1.symm
      refine ⟨d, Equiv.Perm.mem_cycleFactorsFinset_iff.mpr ⟨Equiv.Perm.isCycle_swap h1.symm, fun y hy => ?_⟩,
        by rw [hsupp]; simp, by rw [hsupp, Finset.card_pair h1.symm]⟩
      rw [hsupp] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hyx | hypx
      · rw [hyx]; exact Equiv.swap_apply_left x (π x)
      · rw [hypx, Equiv.swap_apply_right, h2]
    · rintro ⟨d, hd, hxd, hcard⟩
      have hd_iff := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hd
      have hdx : d x = π x := hd_iff.2 x hxd
      have hdx_mem : d x ∈ d.support := d.apply_mem_support.mpr hxd
      have hd2x : d (d x) = π (π x) := by rw [hdx]; exact hd_iff.2 (π x) (hdx ▸ hdx_mem)
      refine ⟨hdx ▸ Equiv.Perm.mem_support.mp hxd, ?_⟩
      obtain ⟨a, b, hab, hsupp⟩ := Finset.card_eq_two.mp hcard
      have hmem1 : x ∈ ({a, b} : Finset (Fin (2 * n))) := hsupp ▸ hxd
      have hmem2 : d x ∈ ({a, b} : Finset (Fin (2 * n))) := hsupp ▸ hdx_mem
      have hmem3 : d (d x) ∈ ({a, b} : Finset (Fin (2 * n))) := hsupp ▸ d.apply_mem_support.mpr hdx_mem
      have hne1 : d x ≠ x := Equiv.Perm.mem_support.mp hxd
      have hne2 : d (d x) ≠ d x := Equiv.Perm.mem_support.mp hdx_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2 hmem3
      rcases hmem1 with rfl | rfl <;> rcases hmem2 with h2 | h2 <;> rcases hmem3 with h3 | h3
      · exact absurd h2 hne1
      · exact absurd h2 hne1
      · rw [← hd2x]; exact h3
      · exact absurd (h3.trans h2.symm) hne2
      · exact absurd (h3.trans h2.symm) hne2
      · rw [← hd2x]; exact h3
      · exact absurd h2 hne1
      · exact absurd h2 hne1
  change (Finset.univ.filter (fun x : Fin (2 * n) => π x ≠ x ∧ π (π x) = x)).card = _
  rw [heq]
  have := card_cycle_len_pmRel (c := 2) (by omega) μ h; omega

lemma card_threeCycle_pmRel {n : ℕ} (μ : Nat.Partition n) {τ σ : PM n} (h : pmRel μ τ σ) :
    (Finset.univ.filter (fun x : Fin (2 * n) =>
      (τ.val * σ.val) x ≠ x ∧ (τ.val * σ.val) ((τ.val * σ.val) x) ≠ x ∧
      (τ.val * σ.val) ((τ.val * σ.val) ((τ.val * σ.val) x)) = x)).card =
    6 * partCount μ 3 := by
  let π := τ.val * σ.val
  have heq : Finset.univ.filter (fun x : Fin (2 * n) => π x ≠ x ∧ π (π x) ≠ x ∧ π (π (π x)) = x) =
      Finset.univ.filter (fun x : Fin (2 * n) =>
        ∃ d ∈ π.cycleFactorsFinset, x ∈ d.support ∧ d.support.card = 3) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h12 : π (π x) ≠ π x := fun heq => h1 (π.injective heq)
      let d : Equiv.Perm (Fin (2 * n)) := Equiv.swap x (π (π x)) * Equiv.swap x (π x)
      have hdx : d x = π x := by
        simp [d, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h12.symm]
      have hdpx : d (π x) = π (π x) := by
        simp [d, Equiv.Perm.mul_apply]
      have hdp2x : d (π (π x)) = x := by
        simp [d, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h12]
      have hsupp : d.support = {x, π x, π (π x)} := by
        ext y
        simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hy
          by_contra hnot; push Not at hnot
          apply hy
          simp [d, Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2.1,
                Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2.2]
        · rintro (rfl | rfl | rfl)
          · rw [hdx]; exact h1
          · rw [hdpx]; exact h12
          · rw [hdp2x]; exact h2.symm
      have hcard3 : d.support.card = 3 := by
        rw [hsupp, Finset.card_insert_of_notMem (by simp [h1.symm, h2.symm]),
            Finset.card_pair h12.symm]
      have hcyc : d.IsCycle := by
        refine ⟨x, by rw [hdx]; exact h1, fun y hy => ?_⟩
        have hyS : y ∈ ({x, π x, π (π x)} : Finset (Fin (2 * n))) := hsupp ▸ Equiv.Perm.mem_support.mpr hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
        rcases hyS with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, by simpa using hdx⟩
        · exact ⟨2, by simpa [pow_two, Equiv.Perm.mul_apply, hdx] using hdpx⟩
      refine ⟨d, Equiv.Perm.mem_cycleFactorsFinset_iff.mpr ⟨hcyc, fun y hy => ?_⟩,
        by rw [hsupp]; simp, hcard3⟩
      rw [hsupp] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hdx
      · exact hdpx
      · exact hdp2x.trans h3.symm
    · rintro ⟨d, hd, hxd, hcard⟩
      have hd_iff := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hd
      have hdx : d x = π x := hd_iff.2 x hxd
      have hdx_mem : d x ∈ d.support := d.apply_mem_support.mpr hxd
      have hd2x : d (d x) = π (π x) := by rw [hdx]; exact hd_iff.2 (π x) (hdx ▸ hdx_mem)
      have hd2x_mem : d (d x) ∈ d.support := d.apply_mem_support.mpr hdx_mem
      have hd3x : d (d (d x)) = π (π (π x)) := by rw [hd2x]; exact hd_iff.2 (π (π x)) (hd2x ▸ hd2x_mem)
      have hne1 : d x ≠ x := Equiv.Perm.mem_support.mp hxd
      have hne2 : d (d x) ≠ x := by
        intro heq
        have hsub : d.support ⊆ {x, d x} := fun y hy => by
          obtain ⟨k, hk⟩ := hd_iff.1.sameCycle (Equiv.Perm.mem_support.mp hxd) (Equiv.Perm.mem_support.mp hy)
          have hpow : ∀ m : ℤ, (d ^ m) x = x ∨ (d ^ m) x = d x := fun m => by
            have hinv : (d⁻¹ : Equiv.Perm (Fin (2 * n))) x = d x := by
              have := congrArg (fun t => (d⁻¹ : Equiv.Perm (Fin (2 * n))) t) heq
              simpa using this.symm
            have hinv2 : (d⁻¹ : Equiv.Perm (Fin (2 * n))) (d x) = x := by simp
            induction m using Int.induction_on with
            | zero => exact Or.inl rfl
            | succ k ih =>
              rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
              rcases ih with h | h <;> [exact Or.inr (congrArg d h); exact Or.inl ((congrArg d h).trans heq)]
            | pred k ih =>
              rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
              rcases ih with h | h
              · exact Or.inr ((congrArg (fun t => (d⁻¹ : Equiv.Perm (Fin (2 * n))) t) h).trans hinv)
              · exact Or.inl ((congrArg (fun t => (d⁻¹ : Equiv.Perm (Fin (2 * n))) t) h).trans hinv2)
          rw [← hk]
          rcases hpow k with h | h <;> simp [h]
        have hle := Finset.card_le_card hsub
        have hle2 := Finset.card_le_two (a := x) (b := d x)
        omega
      have hne12 : d (d x) ≠ d x := Equiv.Perm.mem_support.mp hdx_mem
      have hsupp : ({x, d x, d (d x)} : Finset (Fin (2 * n))) = d.support := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> assumption
        · rw [hcard, Finset.card_insert_of_notMem (by simp [hne1.symm, hne2.symm]), Finset.card_pair hne12.symm]
      have hd3_mem : d (d (d x)) ∈ ({x, d x, d (d x)} : Finset (Fin (2 * n))) :=
        hsupp.symm ▸ d.apply_mem_support.mpr hd2x_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd3_mem
      have hd3_eq : d (d (d x)) = x := by
        rcases hd3_mem with h1 | h2 | h3
        · exact h1
        · exact absurd (d.injective h2) hne2
        · exact absurd h3 (Equiv.Perm.mem_support.mp hd2x_mem)
      exact ⟨hdx ▸ hne1, hd2x ▸ hne2, hd3x ▸ hd3_eq⟩
  change (Finset.univ.filter (fun x : Fin (2 * n) => π x ≠ x ∧ π (π x) ≠ x ∧ π (π (π x)) = x)).card = _
  rw [heq]
  have := card_cycle_len_pmRel (c := 3) (by omega) μ h; omega

/-! ### Section 3. Universal Orbit Conjugation & Exact `W_2^{(n)}` Localization (`n ≥ 4`) -/

/-- Extend a bijection `φ : S₁ ≃ S₂` between two finite subsets of `Fin m` to a permutation of `Fin m`. -/
def extendFinsetEquiv {m : ℕ} {S₁ S₂ : Finset (Fin m)} (φ : S₁ ≃ S₂) : Equiv.Perm (Fin m) :=
  let hcard : Fintype.card { x : Fin m // x ∉ S₁ } = Fintype.card { x : Fin m // x ∉ S₂ } := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr φ]
  let ψ : { x : Fin m // x ∉ S₁ } ≃ { x : Fin m // x ∉ S₂ } := Fintype.equivOfCardEq hcard
  { toFun := fun x => if hx : x ∈ S₁ then (φ ⟨x, hx⟩).val else (ψ ⟨x, hx⟩).val
    invFun := fun y => if hy : y ∈ S₂ then (φ.symm ⟨y, hy⟩).val else (ψ.symm ⟨y, hy⟩).val
    left_inv := fun x => by
      by_cases hx : x ∈ S₁
      · simp only [hx, ↓reduceDIte, (φ ⟨x, hx⟩).prop, Subtype.coe_eta, Equiv.symm_apply_apply]
      · simp only [hx, ↓reduceDIte, (ψ ⟨x, hx⟩).prop, Subtype.coe_eta, Equiv.symm_apply_apply]
    right_inv := fun y => by
      by_cases hy : y ∈ S₂
      · simp only [hy, ↓reduceDIte, (φ.symm ⟨y, hy⟩).prop, Subtype.coe_eta, Equiv.apply_symm_apply]
      · simp only [hy, ↓reduceDIte, (ψ.symm ⟨y, hy⟩).prop, Subtype.coe_eta, Equiv.apply_symm_apply] }

lemma extendFinsetEquiv_apply_mem {m : ℕ} {S₁ S₂ : Finset (Fin m)} (φ : S₁ ≃ S₂)
    {x : Fin m} (hx : x ∈ S₁) : extendFinsetEquiv φ x = (φ ⟨x, hx⟩).val := by
  simp [extendFinsetEquiv, hx]

lemma finset_four_swap12 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {b, a, c, d} := by
  ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma finset_four_swap34 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {a, b, d, c} := by
  ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma finset_four_swap23 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {a, c, b, d} := by
  ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma finset_four_swap1234 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {c, d, a, b} := by
  ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Construct a permutation of `Fin m` sending a `k`-tuple of distinct elements `u` to `v`. -/
lemma exists_perm_map_fin {m k : ℕ} (u v : Fin k → Fin m)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    ∃ g : Equiv.Perm (Fin m), ∀ i : Fin k, g (u i) = v i := by
  let S₁ : Finset (Fin m) := Finset.univ.image u
  let S₂ : Finset (Fin m) := Finset.univ.image v
  let e₁ : Fin k ≃ S₁ := Equiv.ofBijective (fun i => ⟨u i, Finset.mem_image_of_mem u (Finset.mem_univ i)⟩)
    ⟨fun i j h => hu (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy; exact ⟨i, Subtype.ext hi⟩⟩
  let e₂ : Fin k ≃ S₂ := Equiv.ofBijective (fun i => ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩)
    ⟨fun i j h => hv (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy; exact ⟨i, Subtype.ext hi⟩⟩
  refine ⟨extendFinsetEquiv (e₁.symm.trans e₂), fun i => ?_⟩
  have hui : u i ∈ S₁ := Finset.mem_image_of_mem u (Finset.mem_univ i)
  rw [extendFinsetEquiv_apply_mem _ hui]
  have he1 : e₁.symm ⟨u i, hui⟩ = i := by
    apply e₁.injective; rw [e₁.apply_symm_apply]; rfl
  rw [Equiv.trans_apply, he1]; rfl

/-- Conjugation invariance of `relFiber` cardinality under any `g : Equiv.Perm (Fin (2 * n))`. -/
lemma card_relFiber_conj {n : ℕ} (μ : Nat.Partition n) (g : Equiv.Perm (Fin (2 * n)))
    (τ : PM n) {S S' : Finset (Fin (2 * n))} (F : MatchOn S) (F' : MatchOn S')
    (hS : ∀ x, g x ∈ S' ↔ x ∈ S)
    (hF : ∀ x, F'.val (g x) = g (F.val x)) :
    (relFiber μ τ S F).card = (relFiber μ (conjPM g τ) S' F').card := by
  have hginv_g : ∀ t, g⁻¹ (g t) = t := fun t => by
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  have hg_ginv : ∀ t, g (g⁻¹ t) = t := fun t => by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hSinv : ∀ y, g⁻¹ y ∈ S ↔ y ∈ S' := fun y => by
    have := hS (g⁻¹ y); rw [hg_ginv] at this; exact this.symm
  refine Finset.card_bij (fun σ _ => conjPM g σ) ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨hrel, hres⟩ := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (pmRel_conj μ g τ σ).mpr hrel, ?_⟩
    apply Subtype.ext; apply Equiv.Perm.ext; intro y
    let x := g⁻¹ y
    have hgx : g x = y := hg_ginv y
    rw [← hgx, restrictToSet_apply, hF x]
    have hval : (conjPM g σ).val (g x) = g (σ.val x) := by
      rw [conjPM_val, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hginv_g]
    rw [hval]
    have hx_res := congrArg (fun M : MatchOn S => M.val x) hres
    rw [restrictToSet_apply] at hx_res
    simp only [hS]
    by_cases hc : x ∈ S ∧ σ.val x ∈ S
    · simp only [hc, and_self, ↓reduceIte] at hx_res ⊢; exact congrArg g hx_res
    · simp only [hc, ↓reduceIte] at hx_res ⊢; exact congrArg g hx_res
  · intro σ₁ _ σ₂ _ h; exact (conjPM g).injective h
  · intro σ' hσ'
    obtain ⟨hrel, hres⟩ := (Finset.mem_filter.mp hσ').2
    refine ⟨conjPM g⁻¹ σ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
            by rw [← conjPM_mul, mul_inv_cancel, conjPM_one]⟩
    · have h1 := (pmRel_conj μ g⁻¹ (conjPM g τ) σ').mpr hrel
      rwa [← conjPM_mul, inv_mul_cancel, conjPM_one] at h1
    · apply Subtype.ext; apply Equiv.Perm.ext; intro x
      rw [restrictToSet_apply]
      have hval : (conjPM g⁻¹ σ').val x = g⁻¹ (σ'.val (g x)) := by
        rw [conjPM_val, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, inv_inv]
      rw [hval]
      have hy_res := congrArg (fun M : MatchOn S' => M.val (g x)) hres
      rw [restrictToSet_apply, hF x] at hy_res
      simp only [hSinv]
      by_cases hc : g x ∈ S' ∧ σ'.val (g x) ∈ S'
      · have hc' : x ∈ S ∧ σ'.val (g x) ∈ S' := ⟨(hS x).mp hc.1, hc.2⟩
        simp only [hc, and_self, ↓reduceIte] at hy_res
        simp only [hc', and_self, ↓reduceIte]
        rw [hy_res, hginv_g]
      · have hc' : ¬ (x ∈ S ∧ σ'.val (g x) ∈ S') := fun ⟨h1, h2⟩ => hc ⟨(hS x).mpr h1, h2⟩
        simp only [hc, ↓reduceIte] at hy_res
        simp only [hc', ↓reduceIte]
        have := congrArg (fun t => (g⁻¹ : Equiv.Perm (Fin (2 * n))) t) hy_res
        rwa [hginv_g, hginv_g] at this

/-- If `E₁, E₂ ⊆ τ₀` and `g` maps `(E₁, F₁)` to `(E₂, F₂)`, then `relFiber μ τ₀` has equal size. -/
theorem card_relFiber_eq_of_perm_pair {n r : ℕ} (μ : Nat.Partition n) (τ₀ : PM n)
    {E₁ E₂ : PartialMatch n r} (h1 : subMatch E₁.val τ₀.val) (h2 : subMatch E₂.val τ₀.val)
    {F₁ : MatchOn E₁.val.support} {F₂ : MatchOn E₂.val.support}
    (g : Equiv.Perm (Fin (2 * n)))
    (hE : ∀ x, E₂.val (g x) = g (E₁.val x))
    (hF : ∀ x, F₂.val (g x) = g (F₁.val x)) :
    (relFiber μ τ₀ E₁.val.support F₁).card = (relFiber μ τ₀ E₂.val.support F₂).card := by
  have hS : ∀ x, g x ∈ E₂.val.support ↔ x ∈ E₁.val.support := fun x => by
    rw [Equiv.Perm.mem_support, Equiv.Perm.mem_support, hE x]
    exact ⟨fun h heq => h (congrArg g heq), fun h heq => h (g.injective heq)⟩
  have hstep1 := card_relFiber_conj μ g τ₀ F₁ F₂ hS hF
  have hsub_g : subMatch E₂.val (conjPM g τ₀).val := fun y hy => by
    let x := g⁻¹ y
    have hgx : g x = y := by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    have hx : x ∈ E₁.val.support := (hS x).mp (hgx.symm ▸ hy)
    rw [← hgx, conjPM_val, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        show g⁻¹ (g x) = x by rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply],
        h1 x hx, hE x]
  have hmatch : ∀ x ∈ E₂.val.support,
      ((conjPM g τ₀).val x ∈ E₂.val.support ↔ τ₀.val x ∈ E₂.val.support) ∧
      ((conjPM g τ₀).val x ∈ E₂.val.support → (conjPM g τ₀).val x = τ₀.val x) := fun x hx => by
    rw [hsub_g x hx, h2 x hx]; exact ⟨Iff.rfl, fun _ => rfl⟩
  obtain ⟨h, hfix, hτ⟩ := exists_fix_set_conjPM E₂.val.support hmatch
  have hSh : ∀ x, h x ∈ E₂.val.support ↔ x ∈ E₂.val.support := fun x =>
    ⟨fun hm => by by_contra hn; exact hn (h.injective (hfix _ hm) ▸ hm),
     fun hm => by rw [hfix x hm]; exact hm⟩
  have hFh : ∀ x, F₂.val (h x) = h (F₂.val x) := fun x => by
    by_cases hx : x ∈ E₂.val.support
    · have hFx : F₂.val x ∈ E₂.val.support := by
        by_cases hm : x ∈ F₂.val.support
        · apply F₂.prop.2; rw [Equiv.Perm.mem_support]
          have h2' : F₂.val (F₂.val x) = x := by
            have := Equiv.Perm.ext_iff.mp F₂.prop.1 x; simpa [Equiv.Perm.mul_apply] using this
          rw [h2']; exact (Equiv.Perm.mem_support.mp hm).symm
        · rw [Equiv.Perm.notMem_support.mp hm]; exact hx
      rw [hfix x hx, hfix _ hFx]
    · have hnx : x ∉ F₂.val.support := fun hm => hx (F₂.prop.2 hm)
      have hnhx : h x ∉ F₂.val.support := fun hm => hx ((hSh x).mp (F₂.prop.2 hm))
      rw [Equiv.Perm.notMem_support.mp hnx, Equiv.Perm.notMem_support.mp hnhx]
  have hstep2 := card_relFiber_conj μ h (conjPM g τ₀) F₂ F₂ hSh hFh
  rw [hτ] at hstep2
  exact hstep1.trans hstep2

/-- Every `E : PartialMatch n 2` admits a 4-tuple of distinct vertices `(a, b, c, d)` with
    `E.val = Equiv.swap a b * Equiv.swap c d`. -/
lemma PartialMatch.exists_four_of_two {n : ℕ} (E : PartialMatch n 2) :
    ∃ a b c d : Fin (2 * n),
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      E.val.support = {a, b, c, d} ∧ E.val = Equiv.swap a b * Equiv.swap c d := by
  have he_card : (edgeSet E.val).card = 2 := by
    rw [edgeSet_card_eq_div_two E.prop.1, E.prop.2]
  obtain ⟨a, c, hac, he_eq⟩ := Finset.card_eq_two.mp he_card
  let b := E.val a
  let d := E.val c
  have ha_mem : a ∈ edgeSet E.val := he_eq ▸ by simp
  have hc_mem : c ∈ edgeSet E.val := he_eq ▸ by simp
  have hab : a ≠ b := (Equiv.Perm.mem_support.mp (Finset.mem_filter.mp ha_mem).1).symm
  have hcd : c ≠ d := (Equiv.Perm.mem_support.mp (Finset.mem_filter.mp hc_mem).1).symm
  have ha_lt : a < b := (Finset.mem_filter.mp ha_mem).2
  have hc_lt : c < d := (Finset.mem_filter.mp hc_mem).2
  have had : a ≠ d := fun h => by
    have hbc : b = c := by have := congrArg E.val h; rwa [E.apply_apply] at this
    exact lt_asymm (hbc ▸ ha_lt) (h ▸ hc_lt)
  have hbc : b ≠ c := fun h => had (by have := congrArg E.val h; rwa [E.apply_apply] at this)
  have hbd : b ≠ d := fun h => hac (E.val.injective h)
  have hsupp : E.val.support = {a, b, c, d} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      have hne : E.val x ≠ x := Equiv.Perm.mem_support.mp hx
      rcases lt_or_gt_of_ne hne.symm with hlt | hgt
      · have hx_in : x ∈ ({a, c} : Finset (Fin (2 * n))) :=
          he_eq ▸ Finset.mem_filter.mpr ⟨hx, hlt⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in ⊢
        rcases hx_in with rfl | rfl <;> simp
      · have hEx_in : E.val x ∈ ({a, c} : Finset (Fin (2 * n))) :=
          he_eq ▸ Finset.mem_filter.mpr ⟨E.apply_mem_support hx, by rw [E.apply_apply]; exact hgt⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hEx_in ⊢
        rcases hEx_in with h1 | h2
        · have := congrArg E.val h1; rw [E.apply_apply] at this; simp [this, b]
        · have := congrArg E.val h2; rw [E.apply_apply] at this; simp [this, d]
    · rw [E.prop.2, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hsupp, ?_⟩
  apply Equiv.Perm.ext; intro x
  rw [Equiv.Perm.mul_apply]
  by_cases h1 : x = a
  · subst h1; rw [Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left]
  · by_cases h2 : x = b
    · subst h2; rw [Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_right]; exact E.apply_apply a
    · by_cases h3 : x = c
      · subst h3; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
      · by_cases h4 : x = d
        · subst h4; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]; exact E.apply_apply c
        · rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]
          exact Equiv.Perm.notMem_support.mp (by rw [hsupp]; simp [h1, h2, h3, h4])

/-- Orbit type of `F : MatchOn E.val.support` relative to `E : PartialMatch n 2`:
    `0 = id (F = E)`, `1 = flip (|F|=2, F≠E)`, `2 = half-id (|F|=1, F⊆E)`,
    `3 = cross (|F|=1, F⊄E)`, `4 = empty (F = 1)`. -/
def orbitType2 {n : ℕ} (E : PartialMatch n 2) (F : MatchOn E.val.support) : Fin 5 :=
  if F.val.support.card = 4 then
    if F.val = E.val then 0 else 1
  else if F.val.support.card = 2 then
    if subMatch F.val E.val then 2 else 3
  else 4

/-- Explicit normal-form 4-tuple for each of the 5 orbits of `MatchOn E.val.support` (`r = 2`). -/
lemma orbitType2_normal_form {n : ℕ} (E : PartialMatch n 2) (F : MatchOn E.val.support) :
    ∃ a b c d : Fin (2 * n),
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      E.val.support = {a, b, c, d} ∧ E.val = Equiv.swap a b * Equiv.swap c d ∧
      ((orbitType2 E F = 0 ∧ F.val = Equiv.swap a b * Equiv.swap c d) ∨
       (orbitType2 E F = 1 ∧ F.val = Equiv.swap a c * Equiv.swap b d) ∨
       (orbitType2 E F = 2 ∧ F.val = Equiv.swap a b) ∨
       (orbitType2 E F = 3 ∧ F.val = Equiv.swap a c) ∨
       (orbitType2 E F = 4 ∧ F.val = 1)) := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hsupp, hE⟩ := E.exists_four_of_two
  obtain ⟨k, hk⟩ := even_card_support_of_involution F.prop.1
  have hle4 : F.val.support.card ≤ 4 := by
    have := Finset.card_le_card F.prop.2; rwa [E.prop.2] at this
  have hF2 : ∀ x, F.val (F.val x) = x := fun x => by
    have := Equiv.Perm.ext_iff.mp F.prop.1 x; simpa [Equiv.Perm.mul_apply] using this
  have hk_cases : F.val.support.card = 4 ∨ F.val.support.card = 2 ∨ F.val.support.card = 0 := by omega
  rcases hk_cases with h4 | h2 | h0
  · have hFs : F.val.support = {a, b, c, d} :=
      Finset.eq_of_subset_of_card_le (hsupp ▸ F.prop.2) (by rw [h4, ← hsupp, E.prop.2])
    have haF : a ∈ F.val.support := by rw [hFs]; simp
    have hFa_mem : F.val a ∈ ({a, b, c, d} : Finset (Fin (2 * n))) := by
      rw [← hFs, Equiv.Perm.mem_support, hF2]; exact (Equiv.Perm.mem_support.mp haF).symm
    have hFa_ne : F.val a ≠ a := Equiv.Perm.mem_support.mp haF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hFa_mem
    have hdet : ∀ (x1 x2 x3 x4 : Fin (2 * n)),
        x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 →
        F.val.support = {x1, x2, x3, x4} → F.val x1 = x2 →
        F.val = Equiv.swap x1 x2 * Equiv.swap x3 x4 := fun x1 x2 x3 x4 h12 h13 h14 h23 h24 h34 hFs' hFx1 => by
      have hFx2 : F.val x2 = x1 := by rw [← hFx1, hF2]
      have hx3F : x3 ∈ F.val.support := by rw [hFs']; simp
      have hFx3_mem : F.val x3 ∈ ({x1, x2, x3, x4} : Finset (Fin (2 * n))) := by
        rw [← hFs', Equiv.Perm.mem_support, hF2]; exact (Equiv.Perm.mem_support.mp hx3F).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hFx3_mem
      have hFx3 : F.val x3 = x4 := by
        rcases hFx3_mem with h | h | h | h
        · exact absurd (F.val.injective (h.trans hFx2.symm)) h23.symm
        · exact absurd (F.val.injective (h.trans hFx1.symm)) h13.symm
        · exact absurd h (Equiv.Perm.mem_support.mp hx3F)
        · exact h
      have hFx4 : F.val x4 = x3 := by rw [← hFx3, hF2]
      apply Equiv.Perm.ext; intro y; rw [Equiv.Perm.mul_apply]
      by_cases hy1 : y = x1
      · subst hy1; rw [Equiv.swap_apply_of_ne_of_ne h13 h14, Equiv.swap_apply_left]; exact hFx1
      · by_cases hy2 : y = x2
        · subst hy2; rw [Equiv.swap_apply_of_ne_of_ne h23 h24, Equiv.swap_apply_right]; exact hFx2
        · by_cases hy3 : y = x3
          · subst hy3; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm]; exact hFx3
          · by_cases hy4 : y = x4
            · subst hy4; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]; exact hFx4
            · rw [Equiv.swap_apply_of_ne_of_ne hy3 hy4, Equiv.swap_apply_of_ne_of_ne hy1 hy2]
              exact Equiv.Perm.notMem_support.mp (by rw [hFs']; simp [hy1, hy2, hy3, hy4])
    rcases hFa_mem with h | h | h | h
    · exact absurd h hFa_ne
    · have hFeq : F.val = Equiv.swap a b * Equiv.swap c d := hdet a b c d hab hac had hbc hbd hcd hFs h
      refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hsupp, hE, Or.inl ⟨?_, hFeq⟩⟩
      simp [orbitType2, hFeq.trans hE.symm, E.prop.2]
    · have hFeq : F.val = Equiv.swap a c * Equiv.swap b d :=
        hdet a c b d hac hab had hbc.symm hcd hbd (hFs.trans (finset_four_swap23 a b c d)) h
      have hneE : F.val ≠ E.val := fun heq => by
        have := Equiv.Perm.ext_iff.mp heq a
        rw [hFeq, hE, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hab had, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left] at this
        exact hbc this.symm
      refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hsupp, hE, Or.inr (Or.inl ⟨?_, hFeq⟩)⟩
      simp [orbitType2, h4, hneE]
    · have hFeq : F.val = Equiv.swap a d * Equiv.swap b c :=
        hdet a d b c had hab hac hbd.symm hcd.symm hbc
          ((hFs.trans (finset_four_swap34 a b c d)).trans (finset_four_swap23 a b d c)) h
      have hneE : F.val ≠ E.val := fun heq => by
        have := Equiv.Perm.ext_iff.mp heq a
        rw [hFeq, hE, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left] at this
        exact hbd this.symm
      refine ⟨a, b, d, c, hab, had, hac, hbd, hbc, hcd.symm,
        hsupp.trans (finset_four_swap34 a b c d), by rw [hE, Equiv.swap_comm c d],
        Or.inr (Or.inl ⟨by simp [orbitType2, h4, hneE], hFeq⟩)⟩
  · -- |F.support| = 2: single edge {u, v} ⊆ {a, b, c, d}!
    let eF : PartialMatch n 1 := ⟨F.val, F.prop.1, h2⟩
    obtain ⟨u, v, huv, heF⟩ := eF.eq_edgeMatch_of_one
    have hFv : F.val = Equiv.swap u v := by simpa [eF, edgeMatch_val] using congrArg Subtype.val heF
    have huS : u ∈ ({a, b, c, d} : Finset (Fin (2 * n))) :=
      hsupp ▸ F.prop.2 (by rw [hFv, Equiv.Perm.support_swap huv]; simp)
    have hvS : v ∈ ({a, b, c, d} : Finset (Fin (2 * n))) :=
      hsupp ▸ F.prop.2 (by rw [hFv, Equiv.Perm.support_swap huv]; simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at huS hvS
    have hEa : E.val a = b := by rw [hE, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left]
    have hEb : E.val b = a := by rw [← hEa, E.apply_apply]
    have hEc : E.val c = d := by rw [hE, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
    have hEd : E.val d = c := by rw [← hEc, E.apply_apply]
    have hsub_iff : subMatch F.val E.val ↔ E.val u = v := by
      rw [hFv]; constructor
      · intro h; exact (h u (by rw [Equiv.Perm.support_swap huv]; simp)).trans (Equiv.swap_apply_left u v)
      · intro h y hy
        rw [Equiv.Perm.support_swap huv] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · rw [Equiv.swap_apply_left]; exact h
        · rw [Equiv.swap_apply_right]; rw [← h, E.apply_apply]
    have hcommE : Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
      apply Equiv.Perm.ext; intro y
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      by_cases h1 : y = a; · subst h1; simp [Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hbc hbd]
      · by_cases h2 : y = b; · subst h2; simp [Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_of_ne_of_ne hac had]
        · by_cases h3 : y = c; · subst h3; simp [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
          · by_cases h4 : y = d; · subst h4; simp [Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
            · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
    by_cases hsub : subMatch F.val E.val
    · have hEu : E.val u = v := hsub_iff.mp hsub
      have hot : orbitType2 E F = 2 := by simp [orbitType2, h2, hsub]
      have hsupp_cd : E.val.support = {c, d, a, b} := hsupp.trans (finset_four_swap1234 a b c d)
      rcases huS with hu | hu | hu | hu
      · have hv : v = b := hEu.symm.trans (hu ▸ hEa)
        exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hsupp, hE, Or.inr (Or.inr (Or.inl ⟨hot, by rw [hFv, hu, hv]⟩))⟩
      · have hv : v = a := hEu.symm.trans (hu ▸ hEb)
        exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hsupp, hE,
          Or.inr (Or.inr (Or.inl ⟨hot, by rw [hFv, hu, hv, Equiv.swap_comm]⟩))⟩
      · have hv : v = d := hEu.symm.trans (hu ▸ hEc)
        exact ⟨c, d, a, b, hcd, hac.symm, hbc.symm, had.symm, hbd.symm, hab,
          hsupp_cd, by rw [hE, hcommE], Or.inr (Or.inr (Or.inl ⟨hot, by rw [hFv, hu, hv]⟩))⟩
      · have hv : v = c := hEu.symm.trans (hu ▸ hEd)
        exact ⟨c, d, a, b, hcd, hac.symm, hbc.symm, had.symm, hbd.symm, hab,
          hsupp_cd, by rw [hE, hcommE], Or.inr (Or.inr (Or.inl ⟨hot, by rw [hFv, hu, hv, Equiv.swap_comm]⟩))⟩
    · have hneE : E.val u ≠ v := mt hsub_iff.mpr hsub
      have hot : orbitType2 E F = 3 := by simp [orbitType2, h2, hsub]
      have hcross : ∀ (x y : Fin (2 * n)), (x = a ∨ x = b) → (y = c ∨ y = d) →
          ∃ (x1 x2 y1 y2 : Fin (2 * n)),
            x1 ≠ x2 ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2 ∧ y1 ≠ y2 ∧
            E.val.support = {x1, x2, y1, y2} ∧ E.val = Equiv.swap x1 x2 * Equiv.swap y1 y2 ∧
            x1 = x ∧ y1 = y := fun x y hx hy => by
        rcases hx with hxa | hxb <;> rcases hy with hyc | hyd
        · exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hsupp, hE, hxa.symm, hyc.symm⟩
        · exact ⟨a, b, d, c, hab, had, hac, hbd, hbc, hcd.symm,
            hsupp.trans (finset_four_swap34 a b c d), by rw [hE, Equiv.swap_comm c d], hxa.symm, hyd.symm⟩
        · exact ⟨b, a, c, d, hab.symm, hbc, hbd, hac, had, hcd,
            hsupp.trans (finset_four_swap12 a b c d), by rw [hE, Equiv.swap_comm a b], hxb.symm, hyc.symm⟩
        · exact ⟨b, a, d, c, hab.symm, hbd, hbc, had, hac, hcd.symm,
            (hsupp.trans (finset_four_swap12 a b c d)).trans (finset_four_swap34 b a c d),
            by rw [hE, Equiv.swap_comm a b, Equiv.swap_comm c d], hxb.symm, hyd.symm⟩
      have hor : ((u = a ∨ u = b) ∧ (v = c ∨ v = d)) ∨ ((v = a ∨ v = b) ∧ (u = c ∨ u = d)) := by
        rcases huS with hu | hu | hu | hu <;> rcases hvS with hv | hv | hv | hv
        · exact absurd (hu.trans hv.symm) huv
        · exact absurd (hu ▸ hv ▸ hEa) hneE
        · exact Or.inl ⟨Or.inl hu, Or.inl hv⟩
        · exact Or.inl ⟨Or.inl hu, Or.inr hv⟩
        · exact absurd (hu ▸ hv ▸ hEb) hneE
        · exact absurd (hu.trans hv.symm) huv
        · exact Or.inl ⟨Or.inr hu, Or.inl hv⟩
        · exact Or.inl ⟨Or.inr hu, Or.inr hv⟩
        · exact Or.inr ⟨Or.inl hv, Or.inl hu⟩
        · exact Or.inr ⟨Or.inr hv, Or.inl hu⟩
        · exact absurd (hu.trans hv.symm) huv
        · exact absurd (hu ▸ hv ▸ hEc) hneE
        · exact Or.inr ⟨Or.inl hv, Or.inr hu⟩
        · exact Or.inr ⟨Or.inr hv, Or.inr hu⟩
        · exact absurd (hu ▸ hv ▸ hEd) hneE
        · exact absurd (hu.trans hv.symm) huv
      rcases hor with ⟨hu', hv'⟩ | ⟨hv', hu'⟩
      · obtain ⟨x1, x2, y1, y2, h1, h2', h3', h4', h5', h6', hs', hE', hx1, hy1⟩ := hcross u v hu' hv'
        exact ⟨x1, x2, y1, y2, h1, h2', h3', h4', h5', h6', hs', hE',
          Or.inr (Or.inr (Or.inr (Or.inl ⟨hot, by rw [hFv, hx1, hy1]⟩)))⟩
      · obtain ⟨x1, x2, y1, y2, h1, h2', h3', h4', h5', h6', hs', hE', hx1, hy1⟩ := hcross v u hv' hu'
        exact ⟨x1, x2, y1, y2, h1, h2', h3', h4', h5', h6', hs', hE',
          Or.inr (Or.inr (Or.inr (Or.inl ⟨hot, by rw [hFv, Equiv.swap_comm, hx1, hy1]⟩)))⟩
  · have hF1 : F.val = 1 := Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp h0)
    refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hsupp, hE, Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, hF1⟩)))⟩
    simp [orbitType2, h0]

/-- All `(E, F)` pairs (`E ⊆ τ₀`) with the same `orbitType2` have identical `relFiber` cardinality! -/
theorem card_relFiber_eq_of_orbitType2 {n : ℕ} (μ : Nat.Partition n) (τ₀ : PM n)
    {E₁ E₂ : PartialMatch n 2} (h1 : subMatch E₁.val τ₀.val) (h2 : subMatch E₂.val τ₀.val)
    {F₁ : MatchOn E₁.val.support} {F₂ : MatchOn E₂.val.support}
    (ht : orbitType2 E₁ F₁ = orbitType2 E₂ F₂) :
    (relFiber μ τ₀ E₁.val.support F₁).card = (relFiber μ τ₀ E₂.val.support F₂).card := by
  obtain ⟨a1, b1, c1, d1, h1ab, h1ac, h1ad, h1bc, h1bd, h1cd, h1s, h1E, h1F⟩ := orbitType2_normal_form E₁ F₁
  obtain ⟨a2, b2, c2, d2, h2ab, h2ac, h2ad, h2bc, h2bd, h2cd, h2s, h2E, h2F⟩ := orbitType2_normal_form E₂ F₂
  let u : Fin 4 → Fin (2 * n) := ![a1, b1, c1, d1]
  let v : Fin 4 → Fin (2 * n) := ![a2, b2, c2, d2]
  have hu : Function.Injective u := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢ <;>
      first | exact absurd hij h1ab | exact absurd hij h1ac | exact absurd hij h1ad |
              exact absurd hij h1bc | exact absurd hij h1bd | exact absurd hij h1cd |
              exact absurd hij.symm h1ab | exact absurd hij.symm h1ac | exact absurd hij.symm h1ad |
              exact absurd hij.symm h1bc | exact absurd hij.symm h1bd | exact absurd hij.symm h1cd
  have hv : Function.Injective v := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;>
      first | exact absurd hij h2ab | exact absurd hij h2ac | exact absurd hij h2ad |
              exact absurd hij h2bc | exact absurd hij h2bd | exact absurd hij h2cd |
              exact absurd hij.symm h2ab | exact absurd hij.symm h2ac | exact absurd hij.symm h2ad |
              exact absurd hij.symm h2bc | exact absurd hij.symm h2bd | exact absurd hij.symm h2cd
  obtain ⟨g, hg⟩ := exists_perm_map_fin u v hu hv
  have hga : g a1 = a2 := hg 0
  have hgb : g b1 = b2 := hg 1
  have hgc : g c1 = c2 := hg 2
  have hgd : g d1 = d2 := hg 3
  have hsw : ∀ (x y : Fin (2 * n)) (t : Fin (2 * n)),
      Equiv.swap (g x) (g y) (g t) = g (Equiv.swap x y t) := fun x y t => by
    by_cases h1 : t = x
    · subst h1; simp
    · by_cases h2 : t = y
      · subst h2; simp
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
            Equiv.swap_apply_of_ne_of_ne (fun h => h1 (g.injective h)) (fun h => h2 (g.injective h))]
  have hE_map : ∀ x, E₂.val (g x) = g (E₁.val x) := fun x => by
    rw [h1E, h2E, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hga, ← hgb, ← hgc, ← hgd, hsw, hsw]
  have hF_map : ∀ x, F₂.val (g x) = g (F₁.val x) := fun x => by
    rcases h1F with ⟨ht1, hF1⟩ | ⟨ht1, hF1⟩ | ⟨ht1, hF1⟩ | ⟨ht1, hF1⟩ | ⟨ht1, hF1⟩ <;>
    rcases h2F with ⟨ht2, hF2⟩ | ⟨ht2, hF2⟩ | ⟨ht2, hF2⟩ | ⟨ht2, hF2⟩ | ⟨ht2, hF2⟩ <;>
    first
    | (rw [ht1, ht2] at ht; exact absurd ht (by decide))
    | (rw [hF1, hF2]; simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, ← hga, ← hgb, ← hgc, ← hgd, hsw])
  exact card_relFiber_eq_of_perm_pair μ τ₀ h1 h2 g hE_map hF_map

/-- Orbit sizes `m(t)` of `MatchOn E.val.support` for `E : PartialMatch n 2`: `1, 2, 2, 4, 1`. -/
lemma card_orbitType2 {n : ℕ} (E : PartialMatch n 2) :
    (Finset.univ.filter (fun F : MatchOn E.val.support => orbitType2 E F = 0)).card = 1 ∧
    (Finset.univ.filter (fun F : MatchOn E.val.support => orbitType2 E F = 1)).card = 2 ∧
    (Finset.univ.filter (fun F : MatchOn E.val.support => orbitType2 E F = 2)).card = 2 ∧
    (Finset.univ.filter (fun F : MatchOn E.val.support => orbitType2 E F = 3)).card = 4 ∧
    (Finset.univ.filter (fun F : MatchOn E.val.support => orbitType2 E F = 4)).card = 1 := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hsupp, hE⟩ := E.exists_four_of_two
  let mkM : (ρ : Equiv.Perm (Fin (2 * n))) → ρ * ρ = 1 → ρ.support ⊆ E.val.support → MatchOn E.val.support :=
    fun ρ h1 h2 => ⟨ρ, h1, h2⟩
  have hsw_inv : ∀ x y : Fin (2 * n), Equiv.swap x y * Equiv.swap x y = 1 := fun x y => by
    apply Equiv.Perm.ext; intro t; simp
  have hpair_inv : ∀ x1 x2 x3 x4 : Fin (2 * n), x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 →
      (Equiv.swap x1 x2 * Equiv.swap x3 x4) * (Equiv.swap x1 x2 * Equiv.swap x3 x4) = 1 := fun x1 x2 x3 x4 h13 h14 h23 h24 => by
    have hdisj : Equiv.Perm.Disjoint (Equiv.swap x1 x2) (Equiv.swap x3 x4) := by
      rw [Equiv.Perm.disjoint_iff_disjoint_support]
      refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
      have h1 : t = x1 ∨ t = x2 := by
        by_contra hn; push Not at hn
        exact Equiv.Perm.mem_support.mp ht1 (Equiv.swap_apply_of_ne_of_ne hn.1 hn.2)
      have h2 : t = x3 ∨ t = x4 := by
        by_contra hn; push Not at hn
        exact Equiv.Perm.mem_support.mp ht2 (Equiv.swap_apply_of_ne_of_ne hn.1 hn.2)
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> contradiction
    calc (Equiv.swap x1 x2 * Equiv.swap x3 x4) * (Equiv.swap x1 x2 * Equiv.swap x3 x4)
        = (Equiv.swap x1 x2 * Equiv.swap x1 x2) * (Equiv.swap x3 x4 * Equiv.swap x3 x4) := by
          rw [mul_assoc, ← mul_assoc (Equiv.swap x3 x4), hdisj.commute.eq.symm, mul_assoc, ← mul_assoc]
      _ = 1 := by rw [hsw_inv, hsw_inv, mul_one]
  have hsw_sub : ∀ x y : Fin (2 * n), x ∈ E.val.support → y ∈ E.val.support →
      (Equiv.swap x y).support ⊆ E.val.support := fun x y hx hy t ht => by
    have : t = x ∨ t = y := by
      by_contra hn; push Not at hn
      exact Equiv.Perm.mem_support.mp ht (Equiv.swap_apply_of_ne_of_ne hn.1 hn.2)
    rcases this with rfl | rfl <;> assumption
  have hmul_sub : ∀ ρ₁ ρ₂ : Equiv.Perm (Fin (2 * n)),
      ρ₁.support ⊆ E.val.support → ρ₂.support ⊆ E.val.support →
      (ρ₁ * ρ₂).support ⊆ E.val.support := fun ρ₁ ρ₂ h1 h2 =>
    Finset.Subset.trans (Equiv.Perm.support_mul_le ρ₁ ρ₂) (Finset.union_subset h1 h2)
  have haS : a ∈ E.val.support := by rw [hsupp]; simp
  have hbS : b ∈ E.val.support := by rw [hsupp]; simp
  have hcS : c ∈ E.val.support := by rw [hsupp]; simp
  have hdS : d ∈ E.val.support := by rw [hsupp]; simp
  let m_id : MatchOn E.val.support := mkM E.val E.prop.1 (Finset.Subset.refl _)
  let m_fl1 : MatchOn E.val.support := mkM (Equiv.swap a c * Equiv.swap b d)
    (hpair_inv a c b d hab had hbc.symm hcd) (hmul_sub _ _ (hsw_sub a c haS hcS) (hsw_sub b d hbS hdS))
  let m_fl2 : MatchOn E.val.support := mkM (Equiv.swap a d * Equiv.swap b c)
    (hpair_inv a d b c hab hac hbd.symm hcd.symm) (hmul_sub _ _ (hsw_sub a d haS hdS) (hsw_sub b c hbS hcS))
  let m_01a : MatchOn E.val.support := mkM (Equiv.swap a b) (hsw_inv a b) (hsw_sub a b haS hbS)
  let m_01b : MatchOn E.val.support := mkM (Equiv.swap c d) (hsw_inv c d) (hsw_sub c d hcS hdS)
  let m_02ac : MatchOn E.val.support := mkM (Equiv.swap a c) (hsw_inv a c) (hsw_sub a c haS hcS)
  let m_02ad : MatchOn E.val.support := mkM (Equiv.swap a d) (hsw_inv a d) (hsw_sub a d haS hdS)
  let m_02bc : MatchOn E.val.support := mkM (Equiv.swap b c) (hsw_inv b c) (hsw_sub b c hbS hcS)
  let m_02bd : MatchOn E.val.support := mkM (Equiv.swap b d) (hsw_inv b d) (hsw_sub b d hbS hdS)
  let m_em : MatchOn E.val.support := mkM 1 (by simp) (by simp)
  -- Characterize each of the 5 sets explicitly via orbitType2_normal_form!
  have h0 : Finset.univ.filter (fun F : MatchOn E.val.support => orbitType2 E F = 0) = {m_id} := by
    ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      unfold orbitType2 at h
      split_ifs at h with h1 h2 h3 h4
      · exact Subtype.ext h2
      all_goals exact absurd h (by decide)
    · rintro rfl; simp [orbitType2, m_id, mkM, E.prop.2]
  have h4 : Finset.univ.filter (fun F : MatchOn E.val.support => orbitType2 E F = 4) = {m_em} := by
    ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := even_card_support_of_involution F.prop.1
      have hle := Finset.card_le_card F.prop.2; rw [E.prop.2] at hle
      unfold orbitType2 at h
      split_ifs at h with h1 h2 h3 h4
      all_goals try exact absurd h (by decide)
      have hc0 : F.val.support.card = 0 := by omega
      exact Subtype.ext (Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp hc0))
    · rintro rfl; simp [orbitType2, m_em, mkM]
  have h1 : Finset.univ.filter (fun F : MatchOn E.val.support => orbitType2 E F = 1) = {m_fl1, m_fl2} := by
    ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hF4 : F.val.support.card = 4 := by
        by_contra hne; simp only [orbitType2, hne, ↓reduceIte] at h; split_ifs at h <;> exact absurd h (by decide)
      have hFne : F.val ≠ E.val := fun heq => by
        simp [orbitType2, heq, E.prop.2] at h
      have hFs : F.val.support = {a, b, c, d} :=
        Finset.eq_of_subset_of_card_le (hsupp ▸ F.prop.2) (by rw [hF4, ← hsupp, E.prop.2])
      have hF2 : ∀ x, F.val (F.val x) = x := fun x => by
        have := Equiv.Perm.ext_iff.mp F.prop.1 x; simpa [Equiv.Perm.mul_apply] using this
      have haF : a ∈ F.val.support := by rw [hFs]; simp
      have hFa_mem : F.val a ∈ ({a, b, c, d} : Finset (Fin (2 * n))) := by
        rw [← hFs, Equiv.Perm.mem_support, hF2]; exact (Equiv.Perm.mem_support.mp haF).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hFa_mem
      have hdet : ∀ (x2 x3 x4 : Fin (2 * n)),
          a ≠ x2 → a ≠ x3 → a ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 →
          F.val.support = {a, x2, x3, x4} → F.val a = x2 →
          F.val = Equiv.swap a x2 * Equiv.swap x3 x4 := fun x2 x3 x4 h12 h13 h14 h23 h24 h34 hFs' hFa => by
        have hFx2 : F.val x2 = a := by rw [← hFa, hF2]
        have hx3F : x3 ∈ F.val.support := by rw [hFs']; simp
        have hFx3_mem : F.val x3 ∈ ({a, x2, x3, x4} : Finset (Fin (2 * n))) := by
          rw [← hFs', Equiv.Perm.mem_support, hF2]; exact (Equiv.Perm.mem_support.mp hx3F).symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hFx3_mem
        have hFx3 : F.val x3 = x4 := by
          rcases hFx3_mem with h | h | h | h
          · exact absurd (F.val.injective (h.trans hFx2.symm)) h23.symm
          · exact absurd (F.val.injective (h.trans hFa.symm)) h13.symm
          · exact absurd h (Equiv.Perm.mem_support.mp hx3F)
          · exact h
        have hFx4 : F.val x4 = x3 := by rw [← hFx3, hF2]
        apply Equiv.Perm.ext; intro y; rw [Equiv.Perm.mul_apply]
        by_cases hy1 : y = a
        · subst hy1; rw [Equiv.swap_apply_of_ne_of_ne h13 h14, Equiv.swap_apply_left]; exact hFa
        · by_cases hy2 : y = x2
          · subst hy2; rw [Equiv.swap_apply_of_ne_of_ne h23 h24, Equiv.swap_apply_right]; exact hFx2
          · by_cases hy3 : y = x3
            · subst hy3; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm]; exact hFx3
            · by_cases hy4 : y = x4
              · subst hy4; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]; exact hFx4
              · rw [Equiv.swap_apply_of_ne_of_ne hy3 hy4, Equiv.swap_apply_of_ne_of_ne hy1 hy2]
                exact Equiv.Perm.notMem_support.mp (by rw [hFs']; simp [hy1, hy2, hy3, hy4])
      rcases hFa_mem with h | h | h | h
      · exact absurd h (Equiv.Perm.mem_support.mp haF)
      · exact absurd ((hdet b c d hab hac had hbc hbd hcd hFs h).trans hE.symm) hFne
      · exact Or.inl (Subtype.ext (hdet c b d hac hab had hbc.symm hcd hbd (by rw [hFs]; ext y; simp; tauto) h))
      · exact Or.inr (Subtype.ext (hdet d b c had hab hac hbd.symm hcd.symm hbc (by rw [hFs]; ext y; simp; tauto) h))
    · rintro (rfl | rfl)
      · have hs : m_fl1.val.support = {a, b, c, d} := by
          ext y; simp only [m_fl1, mkM, Equiv.Perm.mem_support, Equiv.Perm.mul_apply,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases hya : y = a; · subst hya; simp [Equiv.swap_apply_of_ne_of_ne hab had, hac.symm]
          · by_cases hyb : y = b; · subst hyb; simp [Equiv.swap_apply_of_ne_of_ne had.symm hcd.symm, hbd.symm]
            · by_cases hyc : y = c; · subst hyc; simp [Equiv.swap_apply_of_ne_of_ne hbc.symm hcd, hac]
              · by_cases hyd : y = d; · subst hyd; simp [Equiv.swap_apply_of_ne_of_ne hab.symm hbc, hbd]
                · simp [hya, hyb, hyc, hyd, Equiv.swap_apply_of_ne_of_ne hyb hyd, Equiv.swap_apply_of_ne_of_ne hya hyc]
        have hc : m_fl1.val.support.card = 4 := by rw [hs, ← hsupp, E.prop.2]
        have hne : m_fl1.val ≠ E.val := fun heq => by
          have := Equiv.Perm.ext_iff.mp heq a
          simp [m_fl1, mkM, hE, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab had,
                Equiv.swap_apply_of_ne_of_ne hac had] at this
          exact hbc this.symm
        simp [orbitType2, hc, hne]
      · have hs : m_fl2.val.support = {a, b, c, d} := by
          ext y; simp only [m_fl2, mkM, Equiv.Perm.mem_support, Equiv.Perm.mul_apply,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases hya : y = a; · subst hya; simp [Equiv.swap_apply_of_ne_of_ne hab hac, had.symm]
          · by_cases hyb : y = b; · subst hyb; simp [Equiv.swap_apply_of_ne_of_ne hac.symm hcd, hbc.symm]
            · by_cases hyc : y = c; · subst hyc; simp [Equiv.swap_apply_of_ne_of_ne hab.symm hbd, hbc]
              · by_cases hyd : y = d; · subst hyd; simp [Equiv.swap_apply_of_ne_of_ne hbd.symm hcd.symm, had]
                · simp [hya, hyb, hyc, hyd, Equiv.swap_apply_of_ne_of_ne hyb hyc, Equiv.swap_apply_of_ne_of_ne hya hyd]
        have hc : m_fl2.val.support.card = 4 := by rw [hs, ← hsupp, E.prop.2]
        have hne : m_fl2.val ≠ E.val := fun heq => by
          have := Equiv.Perm.ext_iff.mp heq a
          simp [m_fl2, mkM, hE, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac,
                Equiv.swap_apply_of_ne_of_ne hac had] at this
          exact hbd this.symm
        simp [orbitType2, hc, hne]
  have h2 : Finset.univ.filter (fun F : MatchOn E.val.support => orbitType2 E F = 2) = {m_01a, m_01b} := by
    ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hF2 : F.val.support.card = 2 := by
        by_contra hne; simp only [orbitType2, hne, ↓reduceIte] at h; split_ifs at h <;> exact absurd h (by decide)
      have hsub : subMatch F.val E.val := by
        by_contra hns; simp [orbitType2, hF2, hns] at h
      let eF : PartialMatch n 1 := ⟨F.val, F.prop.1, hF2⟩
      obtain ⟨u, v, huv, heF⟩ := eF.eq_edgeMatch_of_one
      have hFv : F.val = Equiv.swap u v := by simpa [eF, edgeMatch_val] using congrArg Subtype.val heF
      have huS : u ∈ ({a, b, c, d} : Finset (Fin (2 * n))) :=
        hsupp ▸ F.prop.2 (by rw [hFv, Equiv.Perm.support_swap huv]; simp)
      have hEu : E.val u = v :=
        (hsub u (by rw [hFv, Equiv.Perm.support_swap huv]; simp)).trans (by rw [hFv, Equiv.swap_apply_left])
      have hEa : E.val a = b := by rw [hE, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left]
      have hEb : E.val b = a := by rw [← hEa, E.apply_apply]
      have hEc : E.val c = d := by rw [hE, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
      have hEd : E.val d = c := by rw [← hEc, E.apply_apply]
      simp only [Finset.mem_insert, Finset.mem_singleton] at huS
      rcases huS with hu | hu | hu | hu
      · have hv : v = b := hEu.symm.trans (hu ▸ hEa); exact Or.inl (Subtype.ext (by rw [hFv, hu, hv]))
      · have hv : v = a := hEu.symm.trans (hu ▸ hEb); exact Or.inl (Subtype.ext (by rw [hFv, hu, hv, Equiv.swap_comm]))
      · have hv : v = d := hEu.symm.trans (hu ▸ hEc); exact Or.inr (Subtype.ext (by rw [hFv, hu, hv]))
      · have hv : v = c := hEu.symm.trans (hu ▸ hEd); exact Or.inr (Subtype.ext (by rw [hFv, hu, hv, Equiv.swap_comm]))
    · rintro (rfl | rfl)
      · have hc : m_01a.val.support.card = 2 := by
          change (Equiv.swap a b).support.card = 2; rw [Equiv.Perm.support_swap hab, Finset.card_pair hab]
        have hsub : subMatch m_01a.val E.val := fun y hy => by
          change y ∈ (Equiv.swap a b).support at hy
          rw [Equiv.Perm.support_swap hab] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · simp [m_01a, mkM, hE, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac had]
          · simp [m_01a, mkM, hE, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hbc hbd]
        simp [orbitType2, hc, hsub]
      · have hc : m_01b.val.support.card = 2 := by
          change (Equiv.swap c d).support.card = 2; rw [Equiv.Perm.support_swap hcd, Finset.card_pair hcd]
        have hsub : subMatch m_01b.val E.val := fun y hy => by
          change y ∈ (Equiv.swap c d).support at hy
          rw [Equiv.Perm.support_swap hcd] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · simp [m_01b, mkM, hE, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
          · simp [m_01b, mkM, hE, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
        simp [orbitType2, hc, hsub]
  have h3 : Finset.univ.filter (fun F : MatchOn E.val.support => orbitType2 E F = 3) =
      {m_02ac, m_02ad, m_02bc, m_02bd} := by
    ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hF2 : F.val.support.card = 2 := by
        by_contra hne; simp only [orbitType2, hne, ↓reduceIte] at h; split_ifs at h <;> exact absurd h (by decide)
      have hnsub : ¬ subMatch F.val E.val := fun hs => by
        simp [orbitType2, hF2, hs] at h
      let eF : PartialMatch n 1 := ⟨F.val, F.prop.1, hF2⟩
      obtain ⟨u, v, huv, heF⟩ := eF.eq_edgeMatch_of_one
      have hFv : F.val = Equiv.swap u v := by simpa [eF, edgeMatch_val] using congrArg Subtype.val heF
      have huS : u ∈ ({a, b, c, d} : Finset (Fin (2 * n))) :=
        hsupp ▸ F.prop.2 (by rw [hFv, Equiv.Perm.support_swap huv]; simp)
      have hvS : v ∈ ({a, b, c, d} : Finset (Fin (2 * n))) :=
        hsupp ▸ F.prop.2 (by rw [hFv, Equiv.Perm.support_swap huv]; simp)
      have hne_E : E.val u ≠ v := fun heq => hnsub (fun y hy => by
        rw [hFv, Equiv.Perm.support_swap huv] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · rw [hFv, Equiv.swap_apply_left]; exact heq
        · rw [hFv, Equiv.swap_apply_right, ← heq, E.apply_apply])
      have hEa : E.val a = b := by rw [hE, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left]
      have hEb : E.val b = a := by rw [← hEa, E.apply_apply]
      have hEc : E.val c = d := by rw [hE, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
      have hEd : E.val d = c := by rw [← hEc, E.apply_apply]
      simp only [Finset.mem_insert, Finset.mem_singleton] at huS hvS
      rcases huS with hu | hu | hu | hu <;> rcases hvS with hv | hv | hv | hv
      · exact absurd (hu.trans hv.symm) huv
      · exact absurd (hu ▸ hv ▸ hEa) hne_E
      · exact Or.inl (Subtype.ext (by rw [hFv, hu, hv]))
      · exact Or.inr (Or.inl (Subtype.ext (by rw [hFv, hu, hv])))
      · exact absurd (hu ▸ hv ▸ hEb) hne_E
      · exact absurd (hu.trans hv.symm) huv
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext (by rw [hFv, hu, hv]))))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext (by rw [hFv, hu, hv]))))
      · exact Or.inl (Subtype.ext (by rw [hFv, hu, hv, Equiv.swap_comm]))
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext (by rw [hFv, hu, hv, Equiv.swap_comm]))))
      · exact absurd (hu.trans hv.symm) huv
      · exact absurd (hu ▸ hv ▸ hEc) hne_E
      · exact Or.inr (Or.inl (Subtype.ext (by rw [hFv, hu, hv, Equiv.swap_comm])))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext (by rw [hFv, hu, hv, Equiv.swap_comm]))))
      · exact absurd (hu ▸ hv ▸ hEd) hne_E
      · exact absurd (hu.trans hv.symm) huv
    · have hEa : E.val a = b := by rw [hE, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left]
      have hEb : E.val b = a := by rw [← hEa, E.apply_apply]
      have hmk3 : ∀ (x y : Fin (2 * n)) (hxy : x ≠ y) (hxS : x ∈ E.val.support) (hyS : y ∈ E.val.support),
          E.val x ≠ y → orbitType2 E (mkM (Equiv.swap x y) (hsw_inv x y) (hsw_sub x y hxS hyS)) = 3 :=
        fun x y hxy _ _ hne => by
          have hc : (Equiv.swap x y).support.card = 2 := by rw [Equiv.Perm.support_swap hxy, Finset.card_pair hxy]
          have hns : ¬ subMatch (Equiv.swap x y) E.val := fun hs =>
            hne ((hs x (by rw [Equiv.Perm.support_swap hxy]; simp)).trans (Equiv.swap_apply_left x y))
          simp [orbitType2, mkM, hc, hns]
      rintro (rfl | rfl | rfl | rfl)
      · exact hmk3 a c hac haS hcS (by rw [hEa]; exact hbc)
      · exact hmk3 a d had haS hdS (by rw [hEa]; exact hbd)
      · exact hmk3 b c hbc hbS hcS (by rw [hEb]; exact hac)
      · exact hmk3 b d hbd hbS hdS (by rw [hEb]; exact had)
  have hne_fl : m_fl1 ≠ m_fl2 := fun heq => by
    have := Equiv.Perm.ext_iff.mp (congrArg Subtype.val heq) a
    simp [m_fl1, m_fl2, mkM, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab had,
          Equiv.swap_apply_of_ne_of_ne hab hac] at this
    exact hcd this
  have hne_01 : m_01a ≠ m_01b := fun heq => by
    have := Equiv.Perm.ext_iff.mp (congrArg Subtype.val heq) a
    simp [m_01a, m_01b, mkM, Equiv.swap_apply_of_ne_of_ne hac had] at this
    exact hab.symm this
  have hne_ac_ad : m_02ac ≠ m_02ad := fun heq => by
    have := Equiv.Perm.ext_iff.mp (congrArg Subtype.val heq) a; simp [m_02ac, m_02ad, mkM] at this; exact hcd this
  have hne_ac_bc : m_02ac ≠ m_02bc := fun heq => by
    have := Equiv.Perm.ext_iff.mp (congrArg Subtype.val heq) a
    simp [m_02ac, m_02bc, mkM, Equiv.swap_apply_of_ne_of_ne hab hac] at this; exact hac.symm this
  have hne_ac_bd : m_02ac ≠ m_02bd := fun heq => by
    have := Equiv.Perm.ext_iff.mp (congrArg Subtype.val heq) a
    simp [m_02ac, m_02bd, mkM, Equiv.swap_apply_of_ne_of_ne hab had] at this; exact hac.symm this
  have hne_ad_bc : m_02ad ≠ m_02bc := fun heq => by
    have := Equiv.Perm.ext_iff.mp (congrArg Subtype.val heq) a
    simp [m_02ad, m_02bc, mkM, Equiv.swap_apply_of_ne_of_ne hab hac] at this; exact had.symm this
  have hne_ad_bd : m_02ad ≠ m_02bd := fun heq => by
    have := Equiv.Perm.ext_iff.mp (congrArg Subtype.val heq) a
    simp [m_02ad, m_02bd, mkM, Equiv.swap_apply_of_ne_of_ne hab had] at this; exact had.symm this
  have hne_bc_bd : m_02bc ≠ m_02bd := fun heq => by
    have := Equiv.Perm.ext_iff.mp (congrArg Subtype.val heq) b; simp [m_02bc, m_02bd, mkM] at this; exact hcd this
  refine ⟨by rw [h0, Finset.card_singleton],
          by rw [h1, Finset.card_pair hne_fl],
          by rw [h2, Finset.card_pair hne_01],
          by rw [h3, Finset.card_insert_of_notMem (by simp [hne_ac_ad, hne_ac_bc, hne_ac_bd]),
                 Finset.card_insert_of_notMem (by simp [hne_ad_bc, hne_ad_bd]),
                 Finset.card_pair hne_bc_bd],
          by rw [h4, Finset.card_singleton]⟩

/-- Number of `r`-edge submatchings of any `τ : PM n` equals `n.choose r`. -/
lemma card_subMatch_PM {n r : ℕ} (τ : PM n) :
    (Finset.univ.filter (fun E : PartialMatch n r => subMatch E.val τ.val)).card = Nat.choose n r := by
  have hτ_supp : τ.val.support = Finset.univ := by
    ext x; simp [Equiv.Perm.mem_support, τ.ne_self x]
  have heτ_card : (edgeSet τ.val).card = n := by
    have h := card_edgeSet τ.prop.1
    rw [hτ_supp, Finset.card_univ, Fintype.card_fin] at h; omega
  conv_rhs => rw [← heτ_card, ← Finset.card_powersetCard r (edgeSet τ.val)]
  refine Finset.card_bij (fun E _ => edgeSet E.val) ?_ ?_ ?_
  · intro E hE
    have hsub := (Finset.mem_filter.mp hE).2
    refine Finset.mem_powersetCard.mpr ⟨edgeSet_subset_of_subMatch hsub, ?_⟩
    rw [edgeSet_card_eq_div_two E.prop.1, E.prop.2]; omega
  · intro E1 h1 E2 h2 heq
    apply Subtype.ext
    rw [← restrictEdges_edgeSet_eq E1.prop.1 τ.prop.1 (Finset.mem_filter.mp h1).2,
        ← restrictEdges_edgeSet_eq E2.prop.1 τ.prop.1 (Finset.mem_filter.mp h2).2, heq]
  · intro A hA
    obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
    let ρ := restrictEdges τ.val τ.prop.1 A
    have hρ_inv : ρ * ρ = 1 := restrictEdges_involution τ.prop.1 A
    have hρ_e : edgeSet ρ = A := edgeSet_restrictEdges τ.prop.1 hAsub
    have hρ_card : ρ.support.card = 2 * r := by
      rw [← card_edgeSet hρ_inv, hρ_e, hAcard]
    refine ⟨⟨ρ, hρ_inv, hρ_card⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, restrictEdges_subMatch τ.prop.1 A⟩, hρ_e⟩

/-- Exact `r = 2` probabilities `P_id, P_fl, P_01, P_02, P_em` and normalized eigenvalues
    `omegaW2_2, omegaW2_11` on `W_2^{(n)}` (`n ≥ 4`). -/
def P2_id (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  (partCount μ 1 : ℝ) * ((partCount μ 1 : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))

def P2_fl (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  (partCount μ 2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))

def P2_01 (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  (partCount μ 1 : ℝ) * ((n : ℝ) - (partCount μ 1 : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))

def P2_02 (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  ((n : ℝ) - (partCount μ 1 : ℝ) - 2 * (partCount μ 2 : ℝ)) / (2 * (n : ℝ) * ((n : ℝ) - 1))

def P2_em (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  1 - P2_id n μ - 2 * P2_fl n μ - 2 * P2_01 n μ - 4 * P2_02 n μ

def ct2_id (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  P2_id n μ - 2 * P2_01 n μ / (2 * (n : ℝ) - 4) +
    P2_em n μ / ((2 * (n : ℝ) - 4) * (2 * (n : ℝ) - 6))

def ct2_fl (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  P2_fl n μ - 2 * P2_02 n μ / (2 * (n : ℝ) - 4) +
    P2_em n μ / ((2 * (n : ℝ) - 4) * (2 * (n : ℝ) - 6))

/-- Exact normalized eigenvalues on `W_2^{(n)}`: `ω^{[n-2, 2]}(μ)` and `ω^{[n-2, 1, 1]}(μ)`. -/
def omegaW2_2 (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  ct2_id n μ + 2 * ct2_fl n μ

def omegaW2_11 (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  ct2_id n μ - ct2_fl n μ

/-- Closed-form verification of the `W_2^{(n)}` normalized eigenvalue `ω^{[n-2, 2]}(μ)`. -/
lemma omegaW2_2_eq {n : ℕ} (hn : 4 ≤ n) (μ : Nat.Partition n) :
    omegaW2_2 n μ =
      ((2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * ((partCount μ 1 : ℝ) * ((partCount μ 1 : ℝ) - 1) + 2 * (partCount μ 2 : ℝ))
       - 2 * ((n : ℝ) - 2) * (2 * (n : ℝ) - 3) * (partCount μ 1 : ℝ) - (n : ℝ) * ((n : ℝ) - 3)) /
      (4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold omegaW2_2 ct2_id ct2_fl P2_em P2_id P2_fl P2_01 P2_02
  have h24 : 2 * (n : ℝ) - 4 = 2 * ((n : ℝ) - 2) := by ring
  have h26 : 2 * (n : ℝ) - 6 = 2 * ((n : ℝ) - 3) := by ring
  rw [h24, h26]
  field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith,
              show (n : ℝ) - 2 ≠ 0 by linarith, show (n : ℝ) - 3 ≠ 0 by linarith]
  ring

lemma omegaW2_11_eq {n : ℕ} (hn : 4 ≤ n) (μ : Nat.Partition n) :
    omegaW2_11 n μ =
      ((n : ℝ) - (2 * (n : ℝ) - 1) * (partCount μ 1 : ℝ) +
       (2 * (n : ℝ) - 2) * ((partCount μ 1 : ℝ) * ((partCount μ 1 : ℝ) - 1) - (partCount μ 2 : ℝ))) /
      (2 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold omegaW2_11 ct2_id ct2_fl P2_em P2_id P2_fl P2_01 P2_02
  have h24 : 2 * (n : ℝ) - 4 = 2 * ((n : ℝ) - 2) := by ring
  have h26 : 2 * (n : ℝ) - 6 = 2 * ((n : ℝ) - 3) := by ring
  rw [h24, h26]
  field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith,
              show (n : ℝ) - 2 ≠ 0 by linarith, show (n : ℝ) - 3 ≠ 0 by linarith]
  ring

/-- Universal exact evaluation of `(relFiber μ τ₀ E.val.support F).card` for `r = 2` (`n ≥ 2`). -/
theorem card_relFiber_r2 {n : ℕ} (hn : 2 ≤ n) (μ : Nat.Partition n) (E : PartialMatch n 2)
    {τ₀ : PM n} (hτ₀ : subMatch E.val τ₀.val) (F : MatchOn E.val.support) :
    ((relFiber μ τ₀ E.val.support F).card : ℝ) =
      (valency n μ : ℝ) *
        (match orbitType2 E F with
         | 0 => P2_id n μ
         | 1 => P2_fl n μ
         | 2 => P2_01 n μ
         | 3 => P2_02 n μ
         | 4 => P2_em n μ) := by
  let SubM2 := Finset.univ.filter (fun E' : PartialMatch n 2 => subMatch E'.val τ₀.val)
  have hSubM2_card : SubM2.card = Nat.choose n 2 := card_subMatch_PM τ₀
  have hchoose_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  have hchoose_eq : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    rw [Nat.cast_div hdiv (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  let nbrs := Finset.univ.filter (fun σ : PM n => pmRel μ τ₀ σ)
  have hnbrs_card : nbrs.card = valency n μ := card_filter_pmRel μ τ₀
  -- Helper: for any σ ∈ nbrs, relate `orbitType2 E' (restrictToSet E'.support σ)` to `π = τ₀ * σ`!
  have hσ_counts : ∀ σ ∈ nbrs,
      (SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = 0)).card = Nat.choose (partCount μ 1) 2 ∧
      (SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = 1)).card = partCount μ 2 ∧
      (SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = 2)).card = partCount μ 1 * (n - partCount μ 1) ∧
      (SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = 3)).card = n - partCount μ 1 - 2 * partCount μ 2 := by
    intro σ hσ
    have hrel : pmRel μ τ₀ σ := (Finset.mem_filter.mp hσ).2
    let π := τ₀.val * σ.val
    have hfix_iff : ∀ x, π x = x ↔ σ.val x = τ₀.val x := fun x => by
      change τ₀.val (σ.val x) = x ↔ σ.val x = τ₀.val x
      constructor
      · intro h; have := congrArg τ₀.val h; rwa [τ₀.apply_apply] at this
      · intro h; rw [h, τ₀.apply_apply]
    let FixE : Finset (Fin (2 * n)) := (edgeSet τ₀.val).filter (fun x => π x = x)
    have hFixE_card : FixE.card = partCount μ 1 := by
      have h2 := card_fix_pmRel μ hrel
      have hpart : (Finset.univ.filter (fun x : Fin (2 * n) => π x = x)).card =
          FixE.card + ((τ₀.val.support.filter (fun x => τ₀.val x < x)).filter (fun x => π x = x)).card := by
        have hun : Finset.univ.filter (fun x : Fin (2 * n) => π x = x) =
            FixE ∪ (τ₀.val.support.filter (fun x => τ₀.val x < x)).filter (fun x => π x = x) := by
          ext x; simp only [FixE, edgeSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.Perm.mem_support, τ₀.ne_self x, ne_eq, not_false_eq_true]
          rcases lt_or_gt_of_ne (τ₀.ne_self x).symm with hlt | hgt
          · simp [hlt, not_lt.mpr (le_of_lt hlt)]
          · simp [hgt, not_lt.mpr (le_of_lt hgt)]
        have hdisj : Disjoint FixE ((τ₀.val.support.filter (fun x => τ₀.val x < x)).filter (fun x => π x = x)) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
            (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        rw [hun, Finset.card_union_of_disjoint hdisj]
      have hsym : ((τ₀.val.support.filter (fun x => τ₀.val x < x)).filter (fun x => π x = x)).card = FixE.card := by
        refine Finset.card_bij (fun x _ => τ₀.val x) ?_ ?_ ?_
        · intro x hx
          have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          have hfx := (hfix_iff x).mp (Finset.mem_filter.mp hx).2
          have hfx' : π (τ₀.val x) = τ₀.val x := (hfix_iff (τ₀.val x)).mpr (by rw [τ₀.apply_apply, ← hfx, σ.apply_apply])
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Equiv.Perm.mem_support.mpr (τ₀.ne_self _), by rw [τ₀.apply_apply]; exact hlt⟩, hfx'⟩
        · intro x1 _ x2 _ h; exact τ₀.val.injective h
        · intro y hy
          have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
          have hfy := (hfix_iff y).mp (Finset.mem_filter.mp hy).2
          have hfy' : π (τ₀.val y) = τ₀.val y := (hfix_iff (τ₀.val y)).mpr (by rw [τ₀.apply_apply, ← hfy, σ.apply_apply])
          exact ⟨τ₀.val y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Equiv.Perm.mem_support.mpr (τ₀.ne_self _), by rw [τ₀.apply_apply]; exact hlt⟩, hfy'⟩, τ₀.apply_apply y⟩
      change (Finset.univ.filter (fun x : Fin (2 * n) => π x = x)).card = 2 * partCount μ 1 at h2
      omega
    have heτ_card : (edgeSet τ₀.val).card = n := by
      have h := card_edgeSet τ₀.prop.1
      have hsupp : τ₀.val.support = Finset.univ := by ext x; simp [Equiv.Perm.mem_support, τ₀.ne_self x]
      rw [hsupp, Finset.card_univ, Fintype.card_fin] at h; omega
    -- Count 0: orbitType2 = 0 ↔ both edges in FixE!
    have hc0 : (SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = 0)).card =
        Nat.choose (partCount μ 1) 2 := by
      rw [← hFixE_card, ← Finset.card_powersetCard 2 FixE]
      refine Finset.card_bij (fun E' _ => edgeSet E'.val) ?_ ?_ ?_
      · intro E' hE'
        have hsub : subMatch E'.val τ₀.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hE').1).2
        have hot : orbitType2 E' (restrictToSet E'.val.support σ) = 0 := (Finset.mem_filter.mp hE').2
        have hFeq : (restrictToSet E'.val.support σ).val = E'.val := by
          unfold orbitType2 at hot; split_ifs at hot with h1 h2
          · exact h2
          all_goals exact absurd hot (by decide)
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, by rw [edgeSet_card_eq_div_two E'.prop.1, E'.prop.2]⟩
        have hxE : x ∈ E'.val.support := (Finset.mem_filter.mp hx).1
        have hres_x := Equiv.Perm.ext_iff.mp hFeq x
        rw [restrictToSet_apply] at hres_x
        have hσx_eq : σ.val x = E'.val x := by
          by_cases hc : x ∈ E'.val.support ∧ σ.val x ∈ E'.val.support
          · simpa [hc] using hres_x
          · simp only [hc, ↓reduceIte] at hres_x; exact absurd hres_x.symm (Equiv.Perm.mem_support.mp hxE)
        exact Finset.mem_filter.mpr ⟨edgeSet_subset_of_subMatch hsub hx, (hfix_iff x).mpr (hσx_eq.trans (hsub x hxE).symm)⟩
      · intro E1 h1 E2 h2 heq
        apply Subtype.ext
        rw [← restrictEdges_edgeSet_eq E1.prop.1 τ₀.prop.1 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2,
            ← restrictEdges_edgeSet_eq E2.prop.1 τ₀.prop.1 (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2, heq]
      · intro A hA
        obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
        have hAτ : A ⊆ edgeSet τ₀.val := Finset.Subset.trans hAsub (Finset.filter_subset _ _)
        let ρ := restrictEdges τ₀.val τ₀.prop.1 A
        have hρ_inv : ρ * ρ = 1 := restrictEdges_involution τ₀.prop.1 A
        have hρ_e : edgeSet ρ = A := edgeSet_restrictEdges τ₀.prop.1 hAτ
        let E' : PartialMatch n 2 := ⟨ρ, hρ_inv, by rw [← card_edgeSet hρ_inv, hρ_e, hAcard]⟩
        have hsubE' : subMatch E'.val τ₀.val := restrictEdges_subMatch τ₀.prop.1 A
        have hFeq : (restrictToSet E'.val.support σ).val = E'.val := by
          apply Equiv.Perm.ext; intro x; rw [restrictToSet_apply]
          by_cases hx : x ∈ E'.val.support
          · have hσx : σ.val x = E'.val x := by
              have hxA : x ∈ A ∨ τ₀.val x ∈ A := by
                have hne := Equiv.Perm.mem_support.mp hx
                change (if x ∈ A ∨ τ₀.val x ∈ A then τ₀.val x else x) ≠ x at hne
                by_contra hn; simp [hn] at hne
              have hfx : π x = x := by
                rcases hxA with h1 | h2
                · exact (Finset.mem_filter.mp (hAsub h1)).2
                · have h := (hfix_iff (τ₀.val x)).mp (Finset.mem_filter.mp (hAsub h2)).2
                  exact (hfix_iff x).mpr (by have := congrArg σ.val h; rw [σ.apply_apply, τ₀.apply_apply] at this; exact this.symm)
              exact ((hfix_iff x).mp hfx).trans (hsubE' x hx)
            have hEx_mem : E'.val x ∈ E'.val.support := E'.apply_mem_support hx
            simp [hx, hσx, hEx_mem]
          · simp [hx, Equiv.Perm.notMem_support.mp hx]
        refine ⟨E', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsubE'⟩, ?_⟩, hρ_e⟩
        simp [orbitType2, hFeq, E'.prop.2]
    -- Count 1: orbitType2 = 1 ↔ 4-cycle of τ₀ ∪ σ (4 vertices per E')!
    have hc1 : (SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = 1)).card =
        partCount μ 2 := by
      let V2 := Finset.univ.filter (fun x : Fin (2 * n) => π x ≠ x ∧ π (π x) = x)
      have hV2_card : V2.card = 4 * partCount μ 2 := card_twoCycle_pmRel μ hrel
      -- Map x ∈ V2 to the unique E' ∈ SubM2 containing edges {x, τ₀ x} and {σ x, τ₀ (σ x)}!
      have hmk_fl : ∀ x ∈ V2, ∃ E' ∈ SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = 1),
          E'.val.support = {x, τ₀.val x, σ.val x, τ₀.val (σ.val x)} := fun x hx => by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
        have hσx_ne_τx : σ.val x ≠ τ₀.val x := fun heq => h1 ((hfix_iff x).mpr heq)
        have hσx_ne_x : σ.val x ≠ x := σ.ne_self x
        have hτx_ne_x : τ₀.val x ≠ x := τ₀.ne_self x
        have hπx_ne_τx : τ₀.val (σ.val x) ≠ τ₀.val x := fun h => hσx_ne_x (τ₀.val.injective h)
        have hπx_ne_σx : τ₀.val (σ.val x) ≠ σ.val x := τ₀.ne_self _
        have hσ_τx : σ.val (τ₀.val x) = τ₀.val (σ.val x) := by
          have := congrArg σ.val h2
          change σ.val (τ₀.val (σ.val (τ₀.val (σ.val x)))) = σ.val x at this
          have h3 := congrArg τ₀.val (show σ.val (τ₀.val (σ.val x)) = τ₀.val x by
            have := congrArg τ₀.val h2; simpa [π, Equiv.Perm.mul_apply, τ₀.apply_apply] using this)
          have h4 := congrArg σ.val (show σ.val (τ₀.val (σ.val x)) = τ₀.val x by
            have := congrArg τ₀.val h2; simpa [π, Equiv.Perm.mul_apply, τ₀.apply_apply] using this)
          rw [σ.apply_apply] at h4; exact h4.symm
        let A : Finset (Fin (2 * n)) := {min x (τ₀.val x), min (σ.val x) (τ₀.val (σ.val x))}
        have hmin_mem : ∀ y, min y (τ₀.val y) ∈ edgeSet τ₀.val := fun y => by
          rcases lt_or_gt_of_ne (τ₀.ne_self y).symm with hlt | hgt
          · rw [min_eq_left (le_of_lt hlt)]; exact Finset.mem_filter.mpr ⟨Equiv.Perm.mem_support.mpr (τ₀.ne_self y), hlt⟩
          · rw [min_eq_right (le_of_lt hgt)]
            exact Finset.mem_filter.mpr ⟨Equiv.Perm.mem_support.mpr (τ₀.ne_self _), by rw [τ₀.apply_apply]; exact hgt⟩
        have hmin_ne : min x (τ₀.val x) ≠ min (σ.val x) (τ₀.val (σ.val x)) := fun heq => by
          have hmem : min x (τ₀.val x) = x ∨ min x (τ₀.val x) = τ₀.val x := min_choice x (τ₀.val x)
          have hmem2 : min (σ.val x) (τ₀.val (σ.val x)) = σ.val x ∨ min (σ.val x) (τ₀.val (σ.val x)) = τ₀.val (σ.val x) :=
            min_choice (σ.val x) (τ₀.val (σ.val x))
          rcases hmem with hA | hA <;> rcases hmem2 with hB | hB
          · exact hσx_ne_x (hB.symm.trans (heq.symm.trans hA))
          · exact h1 (hB.symm.trans (heq.symm.trans hA))
          · exact hσx_ne_τx (hB.symm.trans (heq.symm.trans hA))
          · exact hπx_ne_τx (hB.symm.trans (heq.symm.trans hA))
        have hAsub : A ⊆ edgeSet τ₀.val := fun z hz => by
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact hmin_mem _
        let ρ := restrictEdges τ₀.val τ₀.prop.1 A
        have hρ_inv : ρ * ρ = 1 := restrictEdges_involution τ₀.prop.1 A
        have hρ_e : edgeSet ρ = A := edgeSet_restrictEdges τ₀.prop.1 hAsub
        let E' : PartialMatch n 2 := ⟨ρ, hρ_inv, by rw [← card_edgeSet hρ_inv, hρ_e, Finset.card_pair hmin_ne]⟩
        have hsubE' : subMatch E'.val τ₀.val := restrictEdges_subMatch τ₀.prop.1 A
        have hsuppE' : E'.val.support = {x, τ₀.val x, σ.val x, τ₀.val (σ.val x)} := by
          have hcard4 : ({x, τ₀.val x, σ.val x, τ₀.val (σ.val x)} : Finset (Fin (2 * n))).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hτx_ne_x.symm, hσx_ne_x.symm, show x ≠ τ₀.val (σ.val x) from h1.symm]),
                Finset.card_insert_of_notMem (by simp [hσx_ne_τx.symm, hπx_ne_τx.symm]),
                Finset.card_pair hπx_ne_σx.symm]
          refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [E'.prop.2, hcard4])
          have hcond : z ∈ A ∨ τ₀.val z ∈ A := by
            have hne := Equiv.Perm.mem_support.mp hz
            change (if z ∈ A ∨ τ₀.val z ∈ A then τ₀.val z else z) ≠ z at hne
            by_contra hn; simp [hn] at hne
          have hpair : ∀ y w, w = min y (τ₀.val y) → w = y ∨ w = τ₀.val y := fun y w hw => hw ▸ min_choice y (τ₀.val y)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hcond with hzA | hτzA
          · simp only [A, Finset.mem_insert, Finset.mem_singleton] at hzA
            rcases hzA with hz1 | hz2
            · rcases hpair x z hz1 with rfl | rfl <;> simp
            · rcases hpair (σ.val x) z hz2 with rfl | rfl <;> simp
          · simp only [A, Finset.mem_insert, Finset.mem_singleton] at hτzA
            rcases hτzA with hz1 | hz2
            · rcases hpair x (τ₀.val z) hz1 with h | h
              · have := congrArg τ₀.val h; rw [τ₀.apply_apply] at this; simp [this]
              · have := τ₀.val.injective h; simp [this]
            · rcases hpair (σ.val x) (τ₀.val z) hz2 with h | h
              · have := congrArg τ₀.val h; rw [τ₀.apply_apply] at this; simp [this]
              · have := τ₀.val.injective h; simp [this]
        have hres4 : (restrictToSet E'.val.support σ).val.support.card = 4 := by
          have hsub : E'.val.support ⊆ (restrictToSet E'.val.support σ).val.support := fun z hz => by
            rw [Equiv.Perm.mem_support, restrictToSet_apply]
            have hσzS : σ.val z ∈ E'.val.support := by
              rw [hsuppE'] at hz ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
              rcases hz with rfl | rfl | rfl | rfl
              · simp
              · rw [hσ_τx]; simp
              · rw [σ.apply_apply]; simp
              · rw [← hσ_τx, σ.apply_apply]; simp
            simp [hz, hσzS, σ.ne_self z]
          have heq := Finset.eq_of_subset_of_card_le hsub (Finset.card_le_card (restrictToSet E'.val.support σ).prop.2)
          rw [← heq, E'.prop.2]
        have hres_ne : (restrictToSet E'.val.support σ).val ≠ E'.val := fun heq => by
          have h1' := Equiv.Perm.ext_iff.mp heq x
          have hxS : x ∈ E'.val.support := by rw [hsuppE']; simp
          have hσxS : σ.val x ∈ E'.val.support := by rw [hsuppE']; simp
          rw [restrictToSet_apply] at h1'
          simp only [hxS, hσxS, and_self, ↓reduceIte] at h1'
          rw [← hsubE' x hxS] at h1'
          exact hσx_ne_τx h1'
        refine ⟨E', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsubE'⟩, ?_⟩, hsuppE'⟩
        simp [orbitType2, hres4, hres_ne]
      -- Double count pairs (x, E') with x ∈ V2, E' ∈ SubM2_1, x ∈ E'.support:
      -- Each x ∈ V2 lies in a unique E' ∈ SubM2_1; each E' ∈ SubM2_1 has all 4 vertices in V2!
      let Sub1 := SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = 1)
      have hSub1_V2 : ∀ E' ∈ Sub1, E'.val.support ⊆ V2 := fun E' hE' z hz => by
        have hsubE' : subMatch E'.val τ₀.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hE').1).2
        have hot : orbitType2 E' (restrictToSet E'.val.support σ) = 1 := (Finset.mem_filter.mp hE').2
        have hF4 : (restrictToSet E'.val.support σ).val.support.card = 4 := by
          by_contra hne; simp only [orbitType2, hne, ↓reduceIte] at hot; split_ifs at hot <;> exact absurd hot (by decide)
        have hFne : (restrictToSet E'.val.support σ).val ≠ E'.val := fun heq => by
          simp [orbitType2, heq, E'.prop.2] at hot
        have hFs : (restrictToSet E'.val.support σ).val.support = E'.val.support :=
          Finset.eq_of_subset_of_card_le (restrictToSet E'.val.support σ).prop.2 (by rw [hF4, E'.prop.2])
        -- Every w ∈ E'.support has σ w ∈ E'.support and σ w ≠ τ₀ w (if σ w = τ₀ w on 4-set, σ = E' on all 4!)
        have hσ_in : ∀ w ∈ E'.val.support, σ.val w ∈ E'.val.support := fun w hw => by
          have hwF : w ∈ (restrictToSet E'.val.support σ).val.support := by rwa [hFs]
          by_contra hn
          have h1 := Equiv.Perm.mem_support.mp hwF
          rw [restrictToSet_apply] at h1; simp [hw, hn] at h1
        have hσ_ne : ∀ w ∈ E'.val.support, σ.val w ≠ τ₀.val w := fun w hw heq => by
          apply hFne; apply Equiv.Perm.ext; intro y
          rw [restrictToSet_apply]
          by_cases hy : y ∈ E'.val.support
          · simp only [hy, hσ_in y hy, and_self, ↓reduceIte]
            by_cases hyw : y = w
            · subst hyw; exact heq.trans (hsubE' y hy)
            · by_cases hyEw : y = E'.val w
              · subst hyEw
                have h1 : σ.val (E'.val w) = w := by rw [← hsubE' w hw, ← heq, σ.apply_apply]
                exact h1.trans (E'.apply_apply w).symm
              · -- Remaining 2 vertices of E'.support must be matched to each other by BOTH σ and E'!
                have h2card : (E'.val.support \ {w, E'.val w}).card = 2 := by
                  have hs : ({w, E'.val w} : Finset (Fin (2 * n))) ⊆ E'.val.support := fun a ha => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                    rcases ha with rfl | rfl; exact hw; exact E'.apply_mem_support hw
                  rw [Finset.card_sdiff_of_subset hs, E'.prop.2, Finset.card_pair (Equiv.Perm.mem_support.mp hw).symm]
                obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp h2card
                have hy_pq : y ∈ ({p, q} : Finset (Fin (2 * n))) :=
                  hpq_eq ▸ Finset.mem_sdiff.mpr ⟨hy, by simp [hyw, hyEw]⟩
                have hEy_pq : E'.val y ∈ ({p, q} : Finset (Fin (2 * n))) := by
                  rw [← hpq_eq, Finset.mem_sdiff]; refine ⟨E'.apply_mem_support hy, ?_⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h => hyEw (by have := congrArg E'.val h; rwa [E'.apply_apply] at this),
                         fun h => hyw (E'.val.injective h)⟩
                have hσy_pq : σ.val y ∈ ({p, q} : Finset (Fin (2 * n))) := by
                  rw [← hpq_eq, Finset.mem_sdiff]; refine ⟨hσ_in y hy, ?_⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h => hyEw (by have := congrArg σ.val h; rw [σ.apply_apply, heq, hsubE' w hw] at this; exact this),
                         fun h => hyw (by have := congrArg σ.val h; rw [σ.apply_apply, ← hsubE' w hw, ← heq, σ.apply_apply] at this; exact this)⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy_pq hEy_pq hσy_pq
                rcases hy_pq with rfl | rfl
                · rw [hσy_pq.resolve_left (σ.ne_self _), hEy_pq.resolve_left (Equiv.Perm.mem_support.mp hy)]
                · rw [hσy_pq.resolve_right (σ.ne_self _), hEy_pq.resolve_right (Equiv.Perm.mem_support.mp hy)]
          · simp [hy, Equiv.Perm.notMem_support.mp hy]
        have hπ_in : ∀ w ∈ E'.val.support, π w ∈ E'.val.support := fun w hw => by
          have hσw := hσ_in w hw
          change τ₀.val (σ.val w) ∈ E'.val.support
          rw [hsubE' (σ.val w) hσw]; exact E'.apply_mem_support hσw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hσ_ne z hz ((hfix_iff z).mp h), ?_⟩
        -- The 4 elements z, τ₀ z, σ z, τ₀ (σ z) are distinct and exhaust E'.support!
        have hπz_ne_z : π z ≠ z := fun h => hσ_ne z hz ((hfix_iff z).mp h)
        have hσz_mem := hσ_in z hz
        have hτz_mem : τ₀.val z ∈ E'.val.support := by rw [hsubE' z hz]; exact E'.apply_mem_support hz
        have hπz_mem := hπ_in z hz
        have h4eq : E'.val.support = {z, τ₀.val z, σ.val z, π z} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl <;> assumption
          · rw [E'.prop.2,
                Finset.card_insert_of_notMem (by simp [τ₀.ne_self z |>.symm, σ.ne_self z |>.symm, hπz_ne_z.symm]),
                Finset.card_insert_of_notMem (by simp [(hσ_ne z hz).symm, show τ₀.val z ≠ π z from fun h => σ.ne_self z (τ₀.val.injective h).symm]),
                Finset.card_pair (show σ.val z ≠ π z from (τ₀.ne_self _).symm)]
        have hσπz_mem : σ.val (π z) ∈ ({z, τ₀.val z, σ.val z, π z} : Finset (Fin (2 * n))) := h4eq ▸ hσ_in (π z) hπz_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσπz_mem
        have hσπz_eq : σ.val (π z) = τ₀.val z := by
          rcases hσπz_mem with h | h | h | h
          · exact absurd (by have := congrArg σ.val h; rw [σ.apply_apply] at this; exact this) (τ₀.ne_self _)
          · exact h
          · exact absurd (σ.val.injective h) hπz_ne_z
          · exact absurd h (σ.ne_self _)
        change τ₀.val (σ.val (π z)) = z
        rw [hσπz_eq, τ₀.apply_apply]
      have h4_eq : V2.card = 4 * Sub1.card := by
        have hsum_l : (∑ E' ∈ Sub1, E'.val.support.card) = 4 * Sub1.card := by
          rw [Finset.sum_congr rfl fun E' _ => E'.prop.2, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [← hsum_l]
        have hdisj : (Sub1 : Set (PartialMatch n 2)).PairwiseDisjoint (fun E' => E'.val.support) := by
          intro E1 h1 E2 h2 hne
          rw [Finset.mem_coe] at h1 h2
          change Disjoint E1.val.support E2.val.support
          rw [Finset.disjoint_left]; intro z hz1 hz2
          -- Since E1, E2 ⊆ τ₀ and both have 4-cycle support containing z, their supports both equal {z, τ₀ z, σ z, π z}!
          have h1s := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have h2s := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          have hzV := hSub1_V2 E1 h1 hz1
          obtain ⟨E0, hE0, hE0s⟩ := hmk_fl z hzV
          have hsupp_eq : ∀ E' ∈ Sub1, z ∈ E'.val.support → E'.val.support = {z, τ₀.val z, σ.val z, π z} := fun E' hE' hz' => by
            have hE's := (Finset.mem_filter.mp (Finset.mem_filter.mp hE').1).2
            have hot' := (Finset.mem_filter.mp hE').2
            have hF4' : (restrictToSet E'.val.support σ).val.support.card = 4 := by
              by_contra hn; simp only [orbitType2, hn, ↓reduceIte] at hot'; split_ifs at hot' <;> exact absurd hot' (by decide)
            have hFs' : (restrictToSet E'.val.support σ).val.support = E'.val.support :=
              Finset.eq_of_subset_of_card_le (restrictToSet E'.val.support σ).prop.2 (by rw [hF4', E'.prop.2])
            have hσz' : σ.val z ∈ E'.val.support := by
              by_contra hn; have h := Equiv.Perm.mem_support.mp (hFs'.symm ▸ hz'); rw [restrictToSet_apply] at h; simp [hz', hn] at h
            have hτz' : τ₀.val z ∈ E'.val.support := by rw [hE's z hz']; exact E'.apply_mem_support hz'
            have hπz' : π z ∈ E'.val.support := by change τ₀.val (σ.val z) ∈ E'.val.support; rw [hE's _ hσz']; exact E'.apply_mem_support hσz'
            have hz12 := (Finset.mem_filter.mp hzV).2
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption
            · rw [E'.prop.2,
                  Finset.card_insert_of_notMem (by simp [(τ₀.ne_self z).symm, (σ.ne_self z).symm, hz12.1.symm]),
                  Finset.card_insert_of_notMem (by simp [show τ₀.val z ≠ σ.val z from fun h => hz12.1 ((hfix_iff z).mpr h.symm),
                    show τ₀.val z ≠ π z from fun h => σ.ne_self z (τ₀.val.injective h).symm]),
                  Finset.card_pair (show σ.val z ≠ π z from (τ₀.ne_self _).symm)]
          have hs12 : E1.val.support = E2.val.support := (hsupp_eq E1 h1 hz1).trans (hsupp_eq E2 h2 hz2).symm
          apply hne; apply Subtype.ext; apply Equiv.Perm.ext; intro w
          by_cases hw : w ∈ E1.val.support
          · rw [← h1s w hw, ← h2s w (hs12 ▸ hw)]
          · rw [Equiv.Perm.notMem_support.mp hw, Equiv.Perm.notMem_support.mp (hs12 ▸ hw)]
        rw [← Finset.card_biUnion hdisj]
        congr 1; ext z
        simp only [Finset.mem_biUnion]
        constructor
        · intro hz; obtain ⟨E', hE', hE's⟩ := hmk_fl z hz; exact ⟨E', hE', by rw [hE's]; simp⟩
        · rintro ⟨E', hE', hz⟩; exact hSub1_V2 E' hE' hz
      change Sub1.card = partCount μ 2
      omega
    -- Count 2: orbitType2 = 2 ↔ one edge in FixE and one edge in (edgeSet τ₀) \ FixE!
    have hc2 : (SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = 2)).card =
        partCount μ 1 * (n - partCount μ 1) := by
      let NonFixE := edgeSet τ₀.val \ FixE
      have hNonFix_card : NonFixE.card = n - partCount μ 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), heτ_card, hFixE_card]
      rw [← hNonFix_card, ← hFixE_card, ← Finset.card_product]
      symm
      have hmk2 : ∀ p ∈ FixE ×ˢ NonFixE,
          ({p.1, p.2} : Finset (Fin (2 * n))) ⊆ edgeSet τ₀.val ∧ p.1 ≠ p.2 := fun p hp => by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        refine ⟨fun z hz => ?_, fun heq => (Finset.mem_sdiff.mp h2).2 (heq ▸ h1)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_sdiff.mp h2).1
      let toE : (p : Fin (2 * n) × Fin (2 * n)) → p ∈ FixE ×ˢ NonFixE → PartialMatch n 2 := fun p hp =>
        let A : Finset (Fin (2 * n)) := {p.1, p.2}
        let ρ := restrictEdges τ₀.val τ₀.prop.1 A
        ⟨ρ, restrictEdges_involution τ₀.prop.1 A, by
          rw [← card_edgeSet (restrictEdges_involution τ₀.prop.1 A),
              edgeSet_restrictEdges τ₀.prop.1 (hmk2 p hp).1, Finset.card_pair (hmk2 p hp).2]⟩
      refine Finset.card_bij toE ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        have hp1_fix : σ.val p.1 = τ₀.val p.1 := (hfix_iff p.1).mp (Finset.mem_filter.mp hp1).2
        have hp2_nfix : σ.val p.2 ≠ τ₀.val p.2 := fun h =>
          (Finset.mem_sdiff.mp hp2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp2).1, (hfix_iff p.2).mpr h⟩)
        have hsubE : subMatch (toE p hp).val τ₀.val := restrictEdges_subMatch τ₀.prop.1 {p.1, p.2}
        have hne12 : p.1 ≠ p.2 := (hmk2 p hp).2
        have hp1_lt : p.1 < τ₀.val p.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
        have hp2_lt : p.2 < τ₀.val p.2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp2).1).2
        have h1_ne_τ2 : p.1 ≠ τ₀.val p.2 := fun h => by
          have h2 : τ₀.val p.1 = p.2 := by have := congrArg τ₀.val h; rwa [τ₀.apply_apply] at this
          exact lt_asymm (h2 ▸ hp1_lt) (h ▸ hp2_lt)
        have hτ1_ne_2 : τ₀.val p.1 ≠ p.2 := fun h =>
          h1_ne_τ2 (by have := congrArg τ₀.val h; rwa [τ₀.apply_apply] at this)
        have hτ1_ne_τ2 : τ₀.val p.1 ≠ τ₀.val p.2 := fun h => hne12 (τ₀.val.injective h)
        have hsuppE : (toE p hp).val.support = {p.1, τ₀.val p.1, p.2, τ₀.val p.2} := by
          have hc4 : ({p.1, τ₀.val p.1, p.2, τ₀.val p.2} : Finset (Fin (2 * n))).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [(τ₀.ne_self p.1).symm, hne12, h1_ne_τ2]),
                Finset.card_insert_of_notMem (by simp [hτ1_ne_2, hτ1_ne_τ2]),
                Finset.card_pair (τ₀.ne_self p.2).symm]
          refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [(toE p hp).prop.2, hc4])
          have hcond : z ∈ ({p.1, p.2} : Finset _) ∨ τ₀.val z ∈ ({p.1, p.2} : Finset _) := by
            have hne := Equiv.Perm.mem_support.mp hz
            change (if z ∈ ({p.1, p.2} : Finset _) ∨ τ₀.val z ∈ ({p.1, p.2} : Finset _) then τ₀.val z else z) ≠ z at hne
            by_contra hn; simp only [hn, ↓reduceIte] at hne; exact hne rfl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcond ⊢
          rcases hcond with (rfl | rfl) | (h | h)
          · simp
          · simp
          · have := congrArg τ₀.val h; rw [τ₀.apply_apply] at this; simp [this]
          · have := congrArg τ₀.val h; rw [τ₀.apply_apply] at this; simp [this]
        have hσ_τp1 : σ.val (τ₀.val p.1) = p.1 := by rw [← hp1_fix, σ.apply_apply]
        have hσp2_notS : σ.val p.2 ∉ (toE p hp).val.support := by
          rw [hsuppE]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hτ1_ne_2 (by have := congrArg σ.val h; rw [σ.apply_apply, hp1_fix] at this; exact this.symm),
                 fun h => hne12 (by have := congrArg σ.val h; rw [σ.apply_apply, hσ_τp1] at this; exact this.symm),
                 σ.ne_self p.2, hp2_nfix⟩
        have hστp2_notS : σ.val (τ₀.val p.2) ∉ (toE p hp).val.support := by
          rw [hsuppE]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hτ1_ne_τ2 (by have := congrArg σ.val h; rw [σ.apply_apply, hp1_fix] at this; exact this.symm),
                 fun h => h1_ne_τ2 (by have := congrArg σ.val h; rw [σ.apply_apply, hσ_τp1] at this; exact this.symm),
                 fun h => hp2_nfix ((show τ₀.val p.2 = σ.val p.2 by have := congrArg σ.val h; rwa [σ.apply_apply] at this).symm),
                 σ.ne_self _⟩
        have hres_eq : (restrictToSet (toE p hp).val.support σ).val = Equiv.swap p.1 (τ₀.val p.1) := by
          apply Equiv.Perm.ext; intro z; rw [restrictToSet_apply]
          by_cases h1 : z = p.1
          · subst h1; have hm1 : p.1 ∈ (toE p hp).val.support := by rw [hsuppE]; simp
            have hm2 : σ.val p.1 ∈ (toE p hp).val.support := by rw [hp1_fix, hsuppE]; simp
            simp only [hm1, hm2, and_self, ↓reduceIte, Equiv.swap_apply_left]; exact hp1_fix
          · by_cases h2 : z = τ₀.val p.1
            · subst h2; have hm1 : τ₀.val p.1 ∈ (toE p hp).val.support := by rw [hsuppE]; simp
              have hm2 : σ.val (τ₀.val p.1) ∈ (toE p hp).val.support := by rw [hσ_τp1, hsuppE]; simp
              simp only [hm1, hm2, and_self, ↓reduceIte, Equiv.swap_apply_right]; exact hσ_τp1
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              by_cases h3 : z = p.2
              · subst h3; simp [hσp2_notS]
              · by_cases h4 : z = τ₀.val p.2
                · subst h4; simp [hστp2_notS]
                · have hznot : z ∉ (toE p hp).val.support := by rw [hsuppE]; simp [h1, h2, h3, h4]
                  simp [hznot]
        have hF2 : (restrictToSet (toE p hp).val.support σ).val.support.card = 2 := by
          rw [hres_eq, Equiv.Perm.support_swap (τ₀.ne_self p.1).symm, Finset.card_pair (τ₀.ne_self p.1).symm]
        have hFsub : subMatch (restrictToSet (toE p hp).val.support σ).val (toE p hp).val := by
          rw [hres_eq]; intro z hz
          rw [Equiv.Perm.support_swap (τ₀.ne_self p.1).symm] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · rw [Equiv.swap_apply_left, ← hsubE p.1 (by rw [hsuppE]; simp)]
          · rw [Equiv.swap_apply_right, ← hsubE (τ₀.val p.1) (by rw [hsuppE]; simp), τ₀.apply_apply]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsubE⟩, ?_⟩
        simp [orbitType2, hF2, hFsub]
      · intro p1 hp1 p2 hp2 heq
        have he_eq : edgeSet (toE p1 hp1).val = edgeSet (toE p2 hp2).val :=
          congrArg (fun E' : PartialMatch n 2 => edgeSet E'.val) heq
        rw [show edgeSet (toE p1 hp1).val = {p1.1, p1.2} from edgeSet_restrictEdges τ₀.prop.1 (hmk2 p1 hp1).1,
            show edgeSet (toE p2 hp2).val = {p2.1, p2.2} from edgeSet_restrictEdges τ₀.prop.1 (hmk2 p2 hp2).1] at he_eq
        have h1_in : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin (2 * n))) := he_eq ▸ by simp
        have h2_in : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin (2 * n))) := he_eq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1_in h2_in
        have hf1 : p1.1 = p2.1 := h1_in.resolve_right fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_product.mp hp2).2).2 (h ▸ (Finset.mem_product.mp hp1).1)
        have hf2 : p1.2 = p2.2 := h2_in.resolve_left fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_product.mp hp1).2).2 (h ▸ (Finset.mem_product.mp hp2).1)
        exact Prod.ext hf1 hf2
      · intro E' hE'
        have hsubE' : subMatch E'.val τ₀.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hE').1).2
        have hot : orbitType2 E' (restrictToSet E'.val.support σ) = 2 := (Finset.mem_filter.mp hE').2
        have hF2 : (restrictToSet E'.val.support σ).val.support.card = 2 := by
          by_contra hn; simp only [orbitType2, hn, ↓reduceIte] at hot; split_ifs at hot <;> exact absurd hot (by decide)
        have hFsub : subMatch (restrictToSet E'.val.support σ).val E'.val := by
          by_contra hn; simp [orbitType2, hF2, hn] at hot
        have he_card : (edgeSet E'.val).card = 2 := by rw [edgeSet_card_eq_div_two E'.prop.1, E'.prop.2]
        obtain ⟨u, v, huv, he_eq⟩ := Finset.card_eq_two.mp he_card
        have hu_mem : u ∈ edgeSet τ₀.val := edgeSet_subset_of_subMatch hsubE' (he_eq ▸ by simp)
        have hv_mem : v ∈ edgeSet τ₀.val := edgeSet_subset_of_subMatch hsubE' (he_eq ▸ by simp)
        have hfix_or : (u ∈ FixE ∧ v ∈ NonFixE) ∨ (v ∈ FixE ∧ u ∈ NonFixE) := by
          have hu_fix_iff : u ∈ FixE ↔ u ∈ (restrictToSet E'.val.support σ).val.support := by
            constructor
            · intro huf
              have hσu : σ.val u = τ₀.val u := (hfix_iff u).mp (Finset.mem_filter.mp huf).2
              have huS : u ∈ E'.val.support := (Finset.mem_filter.mp (he_eq ▸ by simp : u ∈ edgeSet E'.val)).1
              have hσuS : σ.val u ∈ E'.val.support := by rw [hσu, hsubE' u huS]; exact E'.apply_mem_support huS
              rw [Equiv.Perm.mem_support, restrictToSet_apply]; simp [huS, hσuS, σ.ne_self u]
            · intro huf
              have huS : u ∈ E'.val.support := (Finset.mem_filter.mp (he_eq ▸ by simp : u ∈ edgeSet E'.val)).1
              have hval := hFsub u huf
              rw [restrictToSet_apply] at hval
              have hσuS : σ.val u ∈ E'.val.support := by
                by_contra hn; simp [huS, hn] at hval; exact Equiv.Perm.mem_support.mp huS hval
              simp only [huS, hσuS, and_self, ↓reduceIte] at hval
              exact Finset.mem_filter.mpr ⟨hu_mem, (hfix_iff u).mpr (hval.symm.trans (hsubE' u huS).symm)⟩
          have hv_fix_iff : v ∈ FixE ↔ v ∈ (restrictToSet E'.val.support σ).val.support := by
            constructor
            · intro hvf
              have hσv : σ.val v = τ₀.val v := (hfix_iff v).mp (Finset.mem_filter.mp hvf).2
              have hvS : v ∈ E'.val.support := (Finset.mem_filter.mp (he_eq ▸ by simp : v ∈ edgeSet E'.val)).1
              have hσvS : σ.val v ∈ E'.val.support := by rw [hσv, hsubE' v hvS]; exact E'.apply_mem_support hvS
              rw [Equiv.Perm.mem_support, restrictToSet_apply]; simp [hvS, hσvS, σ.ne_self v]
            · intro hvf
              have hvS : v ∈ E'.val.support := (Finset.mem_filter.mp (he_eq ▸ by simp : v ∈ edgeSet E'.val)).1
              have hval := hFsub v hvf
              rw [restrictToSet_apply] at hval
              have hσvS : σ.val v ∈ E'.val.support := by
                by_contra hn; simp [hvS, hn] at hval; exact Equiv.Perm.mem_support.mp hvS hval
              simp only [hvS, hσvS, and_self, ↓reduceIte] at hval
              exact Finset.mem_filter.mpr ⟨hv_mem, (hfix_iff v).mpr (hval.symm.trans (hsubE' v hvS).symm)⟩
          have heF_card : (edgeSet (restrictToSet E'.val.support σ).val).card = 1 := by
            rw [edgeSet_card_eq_div_two (restrictToSet E'.val.support σ).prop.1, hF2]
          have heF_sub : edgeSet (restrictToSet E'.val.support σ).val ⊆ {u, v} :=
            he_eq ▸ edgeSet_subset_of_subMatch hFsub
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp heF_card
          have hw_uv : w ∈ ({u, v} : Finset (Fin (2 * n))) := heF_sub (hw_eq ▸ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_uv
          rcases hw_uv with rfl | rfl
          · refine Or.inl ⟨hu_fix_iff.mpr (Finset.mem_filter.mp (hw_eq ▸ by simp : w ∈ edgeSet _)).1,
              Finset.mem_sdiff.mpr ⟨hv_mem, fun hvf => huv ?_⟩⟩
            have hv_in : v ∈ edgeSet (restrictToSet E'.val.support σ).val := by
              have hvs := hv_fix_iff.mp hvf
              have hvlt := (Finset.mem_filter.mp hv_mem).2
              have hval := hFsub v hvs
              have hvS : v ∈ E'.val.support := (Finset.mem_filter.mp (he_eq ▸ by simp : v ∈ edgeSet E'.val)).1
              exact Finset.mem_filter.mpr ⟨hvs, by rw [← hval, ← hsubE' v hvS]; exact hvlt⟩
            rw [hw_eq, Finset.mem_singleton] at hv_in; exact hv_in.symm
          · refine Or.inr ⟨hv_fix_iff.mpr (Finset.mem_filter.mp (hw_eq ▸ by simp : w ∈ edgeSet _)).1,
              Finset.mem_sdiff.mpr ⟨hu_mem, fun huf => huv ?_⟩⟩
            have hu_in : u ∈ edgeSet (restrictToSet E'.val.support σ).val := by
              have hus := hu_fix_iff.mp huf
              have hult := (Finset.mem_filter.mp hu_mem).2
              have hval := hFsub u hus
              have huS : u ∈ E'.val.support := (Finset.mem_filter.mp (he_eq ▸ by simp : u ∈ edgeSet E'.val)).1
              exact Finset.mem_filter.mpr ⟨hus, by rw [← hval, ← hsubE' u huS]; exact hult⟩
            rw [hw_eq, Finset.mem_singleton] at hu_in; exact hu_in
        rcases hfix_or with ⟨hu1, hv2⟩ | ⟨hv1, hu2⟩
        · refine ⟨(u, v), Finset.mem_product.mpr ⟨hu1, hv2⟩, ?_⟩
          apply Subtype.ext; dsimp only [toE]
          rw [← he_eq, restrictEdges_edgeSet_eq E'.prop.1 τ₀.prop.1 hsubE']
        · refine ⟨(v, u), Finset.mem_product.mpr ⟨hv1, hu2⟩, ?_⟩
          apply Subtype.ext; dsimp only [toE]
          rw [Finset.pair_comm v u, ← he_eq, restrictEdges_edgeSet_eq E'.prop.1 τ₀.prop.1 hsubE']
    -- Count 3: orbitType2 = 3 ↔ 2 edges of τ₀ linked by a single σ-edge {x, σ x} with x ∈ V3 (`π x ≠ x ∧ π (π x) ≠ x`)!
    have hc3 : (SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = 3)).card =
        n - partCount μ 1 - 2 * partCount μ 2 := by
      let V1 := Finset.univ.filter (fun x : Fin (2 * n) => π x = x)
      let V2 := Finset.univ.filter (fun x : Fin (2 * n) => π x ≠ x ∧ π (π x) = x)
      let V3 := Finset.univ.filter (fun x : Fin (2 * n) => π x ≠ x ∧ π (π x) ≠ x)
      have hV1 : V1.card = 2 * partCount μ 1 := card_fix_pmRel μ hrel
      have hV2 : V2.card = 4 * partCount μ 2 := card_twoCycle_pmRel μ hrel
      have hV3 : V3.card = 2 * (n - partCount μ 1 - 2 * partCount μ 2) := by
        have hun : Finset.univ = V1 ∪ (V2 ∪ V3) := by
          ext x; simp only [V1, V2, V3, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          by_cases h1 : π x = x
          · exact Or.inl h1
          · by_cases h2 : π (π x) = x
            · exact Or.inr (Or.inl ⟨h1, h2⟩)
            · exact Or.inr (Or.inr ⟨h1, h2⟩)
        have hd1 : Disjoint V1 (V2 ∪ V3) := by
          rw [Finset.disjoint_left]; intro x hx1 hx23
          have h1 := (Finset.mem_filter.mp hx1).2
          rw [Finset.mem_union] at hx23
          rcases hx23 with h2 | h3
          · exact (Finset.mem_filter.mp h2).2.1 h1
          · exact (Finset.mem_filter.mp h3).2.1 h1
        have hd2 : Disjoint V2 V3 := by
          rw [Finset.disjoint_left]; intro x hx2 hx3
          exact (Finset.mem_filter.mp hx3).2.2 (Finset.mem_filter.mp hx2).2.2
        have htot : 2 * n = V1.card + (V2.card + V3.card) := by
          conv_lhs => rw [← Fintype.card_fin (2 * n), ← Finset.card_univ, hun,
            Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
        omega
      let Sub3 := SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = 3)
      -- Each x ∈ V3 maps to the unique E' ∈ Sub3 with support {x, τ₀ x, σ x, τ₀ (σ x)} (2 preimages: x and σ x)!
      have hmk3 : ∀ x ∈ V3, ∃ E' ∈ Sub3,
          E'.val.support = {x, τ₀.val x, σ.val x, τ₀.val (σ.val x)} ∧
          (restrictToSet E'.val.support σ).val = Equiv.swap x (σ.val x) := fun x hx => by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
        have hσx_ne_τx : σ.val x ≠ τ₀.val x := fun heq => h1 ((hfix_iff x).mpr heq)
        have hπx_ne_τx : τ₀.val (σ.val x) ≠ τ₀.val x := fun h => (σ.ne_self x) (τ₀.val.injective h)
        let A : Finset (Fin (2 * n)) := {min x (τ₀.val x), min (σ.val x) (τ₀.val (σ.val x))}
        have hmin_mem : ∀ y, min y (τ₀.val y) ∈ edgeSet τ₀.val := fun y => by
          rcases lt_or_gt_of_ne (τ₀.ne_self y).symm with hlt | hgt
          · rw [min_eq_left (le_of_lt hlt)]; exact Finset.mem_filter.mpr ⟨Equiv.Perm.mem_support.mpr (τ₀.ne_self y), hlt⟩
          · rw [min_eq_right (le_of_lt hgt)]
            exact Finset.mem_filter.mpr ⟨Equiv.Perm.mem_support.mpr (τ₀.ne_self _), by rw [τ₀.apply_apply]; exact hgt⟩
        have hmin_ne : min x (τ₀.val x) ≠ min (σ.val x) (τ₀.val (σ.val x)) := fun heq => by
          rcases min_choice x (τ₀.val x) with hA | hA <;>
          rcases min_choice (σ.val x) (τ₀.val (σ.val x)) with hB | hB
          · exact (σ.ne_self x) (hB.symm.trans (heq.symm.trans hA))
          · exact h1 (hB.symm.trans (heq.symm.trans hA))
          · exact hσx_ne_τx (hB.symm.trans (heq.symm.trans hA))
          · exact hπx_ne_τx (hB.symm.trans (heq.symm.trans hA))
        have hAsub : A ⊆ edgeSet τ₀.val := fun z hz => by
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact hmin_mem _
        let ρ := restrictEdges τ₀.val τ₀.prop.1 A
        have hρ_inv : ρ * ρ = 1 := restrictEdges_involution τ₀.prop.1 A
        have hρ_e : edgeSet ρ = A := edgeSet_restrictEdges τ₀.prop.1 hAsub
        let E' : PartialMatch n 2 := ⟨ρ, hρ_inv, by rw [← card_edgeSet hρ_inv, hρ_e, Finset.card_pair hmin_ne]⟩
        have hsubE' : subMatch E'.val τ₀.val := restrictEdges_subMatch τ₀.prop.1 A
        have hsuppE' : E'.val.support = {x, τ₀.val x, σ.val x, τ₀.val (σ.val x)} := by
          have hc4 : ({x, τ₀.val x, σ.val x, τ₀.val (σ.val x)} : Finset (Fin (2 * n))).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [(τ₀.ne_self x).symm, (σ.ne_self x).symm, show x ≠ τ₀.val (σ.val x) from h1.symm]),
                Finset.card_insert_of_notMem (by simp [hσx_ne_τx.symm, hπx_ne_τx.symm]),
                Finset.card_pair (τ₀.ne_self _).symm]
          refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [E'.prop.2, hc4])
          have hcond : z ∈ A ∨ τ₀.val z ∈ A := by
            have hne := Equiv.Perm.mem_support.mp hz
            change (if z ∈ A ∨ τ₀.val z ∈ A then τ₀.val z else z) ≠ z at hne
            by_contra hn; simp [hn] at hne
          have hpair : ∀ y w, w = min y (τ₀.val y) → w = y ∨ w = τ₀.val y := fun y w hw => hw ▸ min_choice y (τ₀.val y)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hcond with hzA | hτzA
          · simp only [A, Finset.mem_insert, Finset.mem_singleton] at hzA
            rcases hzA with hz1 | hz2
            · rcases hpair x z hz1 with rfl | rfl <;> simp
            · rcases hpair (σ.val x) z hz2 with rfl | rfl <;> simp
          · simp only [A, Finset.mem_insert, Finset.mem_singleton] at hτzA
            rcases hτzA with hz1 | hz2
            · rcases hpair x (τ₀.val z) hz1 with h | h
              · have := congrArg τ₀.val h; rw [τ₀.apply_apply] at this; simp [this]
              · have := τ₀.val.injective h; simp [this]
            · rcases hpair (σ.val x) (τ₀.val z) hz2 with h | h
              · have := congrArg τ₀.val h; rw [τ₀.apply_apply] at this; simp [this]
              · have := τ₀.val.injective h; simp [this]
        have hστx_not : σ.val (τ₀.val x) ∉ E'.val.support := by
          rw [hsuppE']; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => hσx_ne_τx (by have := congrArg σ.val h; rw [σ.apply_apply] at this; exact this.symm),
                  σ.ne_self _,
                  fun h => (τ₀.ne_self x) (σ.val.injective h),
                  fun h => h2 ?_⟩
          change τ₀.val (σ.val (τ₀.val (σ.val x))) = x
          have := congrArg σ.val h; rw [σ.apply_apply] at this; rw [← this, τ₀.apply_apply]
        have hσπx_not : σ.val (τ₀.val (σ.val x)) ∉ E'.val.support := by
          rw [hsuppE']; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => (τ₀.ne_self (σ.val x)) (by have := congrArg σ.val h; rwa [σ.apply_apply] at this),
                  fun h => h2 (by change τ₀.val (σ.val (τ₀.val (σ.val x))) = x; rw [h, τ₀.apply_apply]),
                  fun h => h1 (by change τ₀.val (σ.val x) = x; have := congrArg σ.val h; rw [σ.apply_apply, σ.apply_apply] at this; exact this),
                  σ.ne_self _⟩
        have hres_eq : (restrictToSet E'.val.support σ).val = Equiv.swap x (σ.val x) := by
          apply Equiv.Perm.ext; intro z; rw [restrictToSet_apply]
          by_cases hz1 : z = x
          · subst hz1; simp [hsuppE']
          · by_cases hz2 : z = σ.val x
            · subst hz2; simp [hsuppE', σ.apply_apply]
            · rw [Equiv.swap_apply_of_ne_of_ne hz1 hz2]
              by_cases hz3 : z = τ₀.val x
              · subst hz3; simp [hστx_not]
              · by_cases hz4 : z = τ₀.val (σ.val x)
                · subst hz4; simp [hσπx_not]
                · have hzn : z ∉ E'.val.support := by rw [hsuppE']; simp [hz1, hz2, hz3, hz4]
                  simp [hzn]
        have hF2 : (restrictToSet E'.val.support σ).val.support.card = 2 := by
          rw [hres_eq, Equiv.Perm.support_swap (σ.ne_self x).symm, Finset.card_pair (σ.ne_self x).symm]
        have hFnsub : ¬ subMatch (restrictToSet E'.val.support σ).val E'.val := fun hs => by
          have h := hs x (by rw [hres_eq, Equiv.Perm.support_swap (σ.ne_self x).symm]; simp)
          rw [hres_eq, Equiv.swap_apply_left, ← hsubE' x (by rw [hsuppE']; simp)] at h
          exact hσx_ne_τx h.symm
        refine ⟨E', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsubE'⟩, ?_⟩, hsuppE', hres_eq⟩
        simp [orbitType2, hF2, hFnsub]
      -- Double count pairs (x, E') ∈ V3 × Sub3 with x ∈ (restrictToSet E'.support σ).support:
      -- Each x ∈ V3 gives a unique E' ∈ Sub3; each E' ∈ Sub3 has |(restrictToSet E'.support σ).support| = 2, both in V3!
      have h2_eq : V3.card = 2 * Sub3.card := by
        have hSub3_in : ∀ E' ∈ Sub3, (restrictToSet E'.val.support σ).val.support ⊆ V3 ∧
            (restrictToSet E'.val.support σ).val.support.card = 2 := fun E' hE' => by
          have hsubE' : subMatch E'.val τ₀.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hE').1).2
          have hot : orbitType2 E' (restrictToSet E'.val.support σ) = 3 := (Finset.mem_filter.mp hE').2
          have hF2 : (restrictToSet E'.val.support σ).val.support.card = 2 := by
            by_contra hn; simp only [orbitType2, hn, ↓reduceIte] at hot; split_ifs at hot <;> exact absurd hot (by decide)
          have hFnsub : ¬ subMatch (restrictToSet E'.val.support σ).val E'.val := fun hs => by
            simp [orbitType2, hF2, hs] at hot
          refine ⟨fun z hz => ?_, hF2⟩
          have hzS : z ∈ E'.val.support := (restrictToSet E'.val.support σ).prop.2 hz
          have hσzS : σ.val z ∈ E'.val.support := by
            by_contra hn; have h := Equiv.Perm.mem_support.mp hz; rw [restrictToSet_apply] at h; simp [hzS, hn] at h
          have hσz_ne_τz : σ.val z ≠ τ₀.val z := fun heq => by
            apply hFnsub; intro w hw
            have hsw : (restrictToSet E'.val.support σ).val.support = {z, σ.val z} := by
              refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hF2, Finset.card_pair (σ.ne_self z).symm])).symm
              intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl
              · exact hz
              · rw [Equiv.Perm.mem_support, restrictToSet_apply]; simp [hσzS, hzS, σ.apply_apply, (σ.ne_self z).symm]
            rw [hsw] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with hwa | hwb
            · rw [hwa, restrictToSet_apply]; simp only [hzS, hσzS, and_self, ↓reduceIte]
              exact (hsubE' z hzS).symm.trans heq.symm
            · rw [hwb, restrictToSet_apply]; simp only [hσzS, hzS, σ.apply_apply, and_self, ↓reduceIte]
              exact (hsubE' (σ.val z) hσzS).symm.trans (by rw [heq, τ₀.apply_apply])
          have hπ2 : π (π z) ≠ z := fun heq => by
            have hστz : σ.val (τ₀.val z) = τ₀.val (σ.val z) := by
              have h1 : τ₀.val (τ₀.val (σ.val (τ₀.val (σ.val z)))) = τ₀.val z := congrArg τ₀.val heq
              rw [τ₀.apply_apply] at h1
              have h2 := congrArg σ.val h1; rw [σ.apply_apply] at h2; exact h2.symm
            have hτzS : τ₀.val z ∈ E'.val.support := by rw [hsubE' z hzS]; exact E'.apply_mem_support hzS
            have hπzS : τ₀.val (σ.val z) ∈ E'.val.support := by rw [hsubE' _ hσzS]; exact E'.apply_mem_support hσzS
            have hτz_inF : τ₀.val z ∈ (restrictToSet E'.val.support σ).val.support := by
              rw [Equiv.Perm.mem_support, restrictToSet_apply]; simp [hτzS, hστz, hπzS, σ.ne_self _]
            have hsw : (restrictToSet E'.val.support σ).val.support = {z, σ.val z} := by
              refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hF2, Finset.card_pair (σ.ne_self z).symm])).symm
              intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl
              · exact hz
              · rw [Equiv.Perm.mem_support, restrictToSet_apply]; simp [hσzS, hzS, σ.apply_apply, (σ.ne_self z).symm]
            rw [hsw] at hτz_inF; simp only [Finset.mem_insert, Finset.mem_singleton] at hτz_inF
            rcases hτz_inF with h | h
            · exact τ₀.ne_self z h
            · exact hσz_ne_τz h.symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hσz_ne_τz ((hfix_iff z).mp h), hπ2⟩
        have hdisj : (Sub3 : Set (PartialMatch n 2)).PairwiseDisjoint
            (fun E' => (restrictToSet E'.val.support σ).val.support) := by
          intro E1 h1 E2 h2 hne
          rw [Finset.mem_coe] at h1 h2
          change Disjoint (restrictToSet E1.val.support σ).val.support (restrictToSet E2.val.support σ).val.support
          rw [Finset.disjoint_left]; intro z hz1 hz2
          have hzV3 := (hSub3_in E1 h1).1 hz1
          have hsupp_det : ∀ E' ∈ Sub3, z ∈ (restrictToSet E'.val.support σ).val.support →
              E'.val.support = {z, τ₀.val z, σ.val z, τ₀.val (σ.val z)} := fun E' hE' hz' => by
            have hE's := (Finset.mem_filter.mp (Finset.mem_filter.mp hE').1).2
            have hzS : z ∈ E'.val.support := (restrictToSet E'.val.support σ).prop.2 hz'
            have hσzS : σ.val z ∈ E'.val.support := by
              by_contra hn; have h := Equiv.Perm.mem_support.mp hz'; rw [restrictToSet_apply] at h; simp [hzS, hn] at h
            have hτzS : τ₀.val z ∈ E'.val.support := by rw [hE's z hzS]; exact E'.apply_mem_support hzS
            have hπzS : τ₀.val (σ.val z) ∈ E'.val.support := by rw [hE's _ hσzS]; exact E'.apply_mem_support hσzS
            have hz12 := (Finset.mem_filter.mp hzV3).2
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption
            · rw [E'.prop.2,
                  Finset.card_insert_of_notMem (by simp [(τ₀.ne_self z).symm, (σ.ne_self z).symm, show z ≠ τ₀.val (σ.val z) from hz12.1.symm]),
                  Finset.card_insert_of_notMem (by simp [show τ₀.val z ≠ σ.val z from fun h => hz12.1 ((hfix_iff z).mpr h.symm),
                    show τ₀.val z ≠ τ₀.val (σ.val z) from fun h => σ.ne_self z (τ₀.val.injective h).symm]),
                  Finset.card_pair (show σ.val z ≠ τ₀.val (σ.val z) from (τ₀.ne_self _).symm)]
          have hs12 := (hsupp_det E1 h1 hz1).trans (hsupp_det E2 h2 hz2).symm
          have h1s := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have h2s := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          apply hne; apply Subtype.ext; apply Equiv.Perm.ext; intro w
          by_cases hw : w ∈ E1.val.support
          · rw [← h1s w hw, ← h2s w (hs12 ▸ hw)]
          · rw [Equiv.Perm.notMem_support.mp hw, Equiv.Perm.notMem_support.mp (hs12 ▸ hw)]
        have hsum_2 : (∑ E' ∈ Sub3, (restrictToSet E'.val.support σ).val.support.card) = 2 * Sub3.card := by
          rw [Finset.sum_congr rfl fun E' hE' => (hSub3_in E' hE').2, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [← hsum_2, ← Finset.card_biUnion hdisj]
        congr 1; ext z; simp only [Finset.mem_biUnion]
        constructor
        · intro hz; obtain ⟨E', hE', _, hres⟩ := hmk3 z hz
          exact ⟨E', hE', by rw [hres, Equiv.Perm.support_swap (σ.ne_self z).symm]; simp⟩
        · rintro ⟨E', hE', hz⟩; exact (hSub3_in E' hE').1 hz
      change Sub3.card = n - partCount μ 1 - 2 * partCount μ 2
      omega
    exact ⟨hc0, hc1, hc2, hc3⟩
  -- Deduce exact formula for each of the 5 orbit types!
  have h1_4 : ∀ (t : Fin 5), t ≠ 4 → ∀ (F' : MatchOn E.val.support), orbitType2 E F' = t →
      ((relFiber μ τ₀ E.val.support F').card : ℝ) =
        (valency n μ : ℝ) *
          (match t with
           | 0 => P2_id n μ | 1 => P2_fl n μ | 2 => P2_01 n μ | 3 => P2_02 n μ | 4 => P2_em n μ) := by
    intro t ht4 F' hFt
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnn1 : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    have hsub_dc : ∀ (m : ℕ),
        (∀ E' : PartialMatch n 2, (Finset.univ.filter (fun F'' : MatchOn E'.val.support => orbitType2 E' F'' = t)).card = m) →
        ((Nat.choose n 2 : ℕ) : ℝ) * (m : ℝ) * ((relFiber μ τ₀ E.val.support F').card : ℝ) =
          ∑ σ ∈ nbrs, ((SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = t)).card : ℝ) := by
      -- Reuse same double count for F'!
      intro m hm
      have hnat : Nat.choose n 2 * m * (relFiber μ τ₀ E.val.support F').card =
          ∑ σ ∈ nbrs, (SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = t)).card := by
        have hlhs : ∑ E' ∈ SubM2, ∑ F'' ∈ Finset.univ.filter (fun F'' : MatchOn E'.val.support => orbitType2 E' F'' = t),
              (relFiber μ τ₀ E'.val.support F'').card =
            Nat.choose n 2 * m * (relFiber μ τ₀ E.val.support F').card := by
          have hinner : ∀ E' ∈ SubM2,
              ∑ F'' ∈ Finset.univ.filter (fun F'' : MatchOn E'.val.support => orbitType2 E' F'' = t),
                (relFiber μ τ₀ E'.val.support F'').card =
              m * (relFiber μ τ₀ E.val.support F').card := fun E' hE' => by
            have hcongr : ∀ F'' ∈ Finset.univ.filter (fun F'' : MatchOn E'.val.support => orbitType2 E' F'' = t),
                (relFiber μ τ₀ E'.val.support F'').card = (relFiber μ τ₀ E.val.support F').card := fun F'' hF'' =>
              card_relFiber_eq_of_orbitType2 μ τ₀ (Finset.mem_filter.mp hE').2 hτ₀ ((Finset.mem_filter.mp hF'').2.trans hFt.symm)
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hm E']
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hSubM2_card, mul_assoc]
        rw [← hlhs]
        have hswap : ∀ E' ∈ SubM2,
            ∑ F'' ∈ Finset.univ.filter (fun F'' : MatchOn E'.val.support => orbitType2 E' F'' = t),
              (relFiber μ τ₀ E'.val.support F'').card =
            (nbrs.filter (fun σ => orbitType2 E' (restrictToSet E'.val.support σ) = t)).card := fun E' _ => by
          symm
          refine (Finset.card_eq_sum_card_fiberwise (f := fun σ => restrictToSet E'.val.support σ) (fun σ hσ => by
            rw [Finset.mem_coe] at hσ ⊢
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩)).trans
            (Finset.sum_congr rfl fun F'' hF'' => ?_)
          congr 1; ext σ
          simp only [nbrs, relFiber, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.symm ▸ (Finset.mem_filter.mp hF'').2⟩, h2⟩
        rw [Finset.sum_congr rfl hswap]; simp_rw [Finset.card_filter]; exact Finset.sum_comm
      exact_mod_cast hnat
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by fin_cases t <;> simp
    rcases ht_cases with rfl | rfl | rfl | rfl | rfl
    · have hEq := hsub_dc 1 (fun E' => (card_orbitType2 E').1)
      have hrhs : ∑ σ ∈ nbrs, ((SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = 0)).card : ℝ) =
          (valency n μ : ℝ) * ((Nat.choose (partCount μ 1) 2 : ℕ) : ℝ) := by
        rw [Finset.sum_congr rfl fun σ hσ => by rw [(hσ_counts σ hσ).1], Finset.sum_const, nsmul_eq_mul, hnbrs_card]
      rw [hrhs, hchoose_eq] at hEq
      have hch1 : ((Nat.choose (partCount μ 1) 2 : ℕ) : ℝ) = (partCount μ 1 : ℝ) * ((partCount μ 1 : ℝ) - 1) / 2 := by
        cases h : partCount μ 1 with
        | zero => simp
        | succ k =>
          rw [Nat.choose_two_right]
          have hdiv : 2 ∣ (k + 1) * (k + 1 - 1) := Nat.even_mul_pred_self (k + 1) |>.two_dvd
          rw [Nat.cast_div hdiv (by norm_num), Nat.cast_mul, Nat.add_sub_cancel]; push_cast; ring
      rw [hch1] at hEq; unfold P2_id; simp only [Nat.cast_one, mul_one] at hEq
      apply mul_left_cancel₀ (show ((n : ℝ) * ((n : ℝ) - 1) / 2) ≠ 0 by linarith [hchoose_pos])
      rw [hEq]; field_simp [hn0, hn1]
    · have hEq := hsub_dc 2 (fun E' => (card_orbitType2 E').2.1)
      have hrhs : ∑ σ ∈ nbrs, ((SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = 1)).card : ℝ) =
          (valency n μ : ℝ) * (partCount μ 2 : ℝ) := by
        rw [Finset.sum_congr rfl fun σ hσ => by rw [(hσ_counts σ hσ).2.1], Finset.sum_const, nsmul_eq_mul, hnbrs_card]
      rw [hrhs, hchoose_eq] at hEq; unfold P2_fl
      apply mul_left_cancel₀ hnn1
      have : ((n : ℝ) * ((n : ℝ) - 1) / 2 * (2 : ℕ)) = (n : ℝ) * ((n : ℝ) - 1) := by push_cast; ring
      rw [this] at hEq; rw [hEq]; field_simp [hn0, hn1]
    · have hEq := hsub_dc 2 (fun E' => (card_orbitType2 E').2.2.1)
      have hrhs : ∑ σ ∈ nbrs, ((SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = 2)).card : ℝ) =
          (valency n μ : ℝ) * ((partCount μ 1 * (n - partCount μ 1) : ℕ) : ℝ) := by
        rw [Finset.sum_congr rfl fun σ hσ => by rw [(hσ_counts σ hσ).2.2.1], Finset.sum_const, nsmul_eq_mul, hnbrs_card]
      rw [hrhs, hchoose_eq, Nat.cast_mul, Nat.cast_sub (partCount_one_le μ)] at hEq; unfold P2_01
      apply mul_left_cancel₀ hnn1
      have : ((n : ℝ) * ((n : ℝ) - 1) / 2 * (2 : ℕ)) = (n : ℝ) * ((n : ℝ) - 1) := by push_cast; ring
      rw [this] at hEq; rw [hEq]; field_simp [hn0, hn1]
    · have hEq := hsub_dc 4 (fun E' => (card_orbitType2 E').2.2.2.1)
      have hrhs : ∑ σ ∈ nbrs, ((SubM2.filter (fun E' => orbitType2 E' (restrictToSet E'.val.support σ) = 3)).card : ℝ) =
          (valency n μ : ℝ) * ((n - partCount μ 1 - 2 * partCount μ 2 : ℕ) : ℝ) := by
        rw [Finset.sum_congr rfl fun σ hσ => by rw [(hσ_counts σ hσ).2.2.2], Finset.sum_const, nsmul_eq_mul, hnbrs_card]
      have hle_12 : partCount μ 1 + 2 * partCount μ 2 ≤ n := by
        have hsum1 := congrArg Multiset.sum (Multiset.filter_add_not (fun x => x = 1 ∨ x = 2) μ.parts)
        rw [Multiset.sum_add, μ.parts_sum] at hsum1
        have hsum12 : (μ.parts.filter (fun x => x = 1 ∨ x = 2)).sum = partCount μ 1 + 2 * partCount μ 2 := by
          have h12 := congrArg Multiset.sum (Multiset.filter_add_not (· = 1) (μ.parts.filter (fun x => x = 1 ∨ x = 2)))
          rw [Multiset.sum_add, Multiset.filter_filter, Multiset.filter_filter] at h12
          have hf1 : μ.parts.filter (fun a => a = 1 ∧ (a = 1 ∨ a = 2)) = μ.parts.filter (· = 1) :=
            Multiset.filter_congr fun x _ => by tauto
          have hf2 : μ.parts.filter (fun a => ¬a = 1 ∧ (a = 1 ∨ a = 2)) = μ.parts.filter (· = 2) :=
            Multiset.filter_congr fun x _ => by omega
          rw [hf1, hf2, Multiset.filter_eq', Multiset.filter_eq', Multiset.sum_replicate, Multiset.sum_replicate,
              smul_eq_mul, smul_eq_mul] at h12
          unfold partCount; omega
        omega
      rw [hrhs, hchoose_eq, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul] at hEq
      unfold P2_02; push_cast at hEq ⊢
      apply mul_left_cancel₀ (show 2 * (n : ℝ) * ((n : ℝ) - 1) ≠ 0 by linarith [hchoose_pos])
      have : ((n : ℝ) * ((n : ℝ) - 1) / 2 * 4) = 2 * (n : ℝ) * ((n : ℝ) - 1) := by ring
      rw [this] at hEq; rw [hEq]; field_simp [hn0, hn1]
    · exact absurd rfl ht4
  -- Final case: if orbitType2 E F ≠ 4 use h1_4; if = 4 use partition of unity on MatchOn E.val.support!
  by_cases h4 : orbitType2 E F = 4
  · rw [h4]
    have htot : ∑ F' : MatchOn E.val.support, ((relFiber μ τ₀ E.val.support F').card : ℝ) = (valency n μ : ℝ) := by
      have hnat : ∑ F' : MatchOn E.val.support, (relFiber μ τ₀ E.val.support F').card = nbrs.card := by
        symm
        refine (Finset.card_eq_sum_card_fiberwise (f := fun σ => restrictToSet E.val.support σ)
            (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))).trans
          (Finset.sum_congr rfl fun F' _ => by
            congr 1; ext σ; simp [nbrs, relFiber])
      rw [← Nat.cast_sum, hnat, hnbrs_card]
    have hgroup : ∑ F' : MatchOn E.val.support, ((relFiber μ τ₀ E.val.support F').card : ℝ) =
        ∑ t : Fin 5, ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType2 E F' = t),
          ((relFiber μ τ₀ E.val.support F').card : ℝ) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hgroup, Fin.sum_univ_five] at htot
    have h0 : ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType2 E F' = 0),
        ((relFiber μ τ₀ E.val.support F').card : ℝ) = (valency n μ : ℝ) * P2_id n μ := by
      rw [Finset.sum_congr rfl fun F' hF' => h1_4 0 (by decide) F' (Finset.mem_filter.mp hF').2,
          Finset.sum_const, nsmul_eq_mul, (card_orbitType2 E).1]; simp
    have h1 : ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType2 E F' = 1),
        ((relFiber μ τ₀ E.val.support F').card : ℝ) = 2 * ((valency n μ : ℝ) * P2_fl n μ) := by
      rw [Finset.sum_congr rfl fun F' hF' => h1_4 1 (by decide) F' (Finset.mem_filter.mp hF').2,
          Finset.sum_const, nsmul_eq_mul, (card_orbitType2 E).2.1]; push_cast; ring
    have h2 : ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType2 E F' = 2),
        ((relFiber μ τ₀ E.val.support F').card : ℝ) = 2 * ((valency n μ : ℝ) * P2_01 n μ) := by
      rw [Finset.sum_congr rfl fun F' hF' => h1_4 2 (by decide) F' (Finset.mem_filter.mp hF').2,
          Finset.sum_const, nsmul_eq_mul, (card_orbitType2 E).2.2.1]; push_cast; ring
    have h3 : ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType2 E F' = 3),
        ((relFiber μ τ₀ E.val.support F').card : ℝ) = 4 * ((valency n μ : ℝ) * P2_02 n μ) := by
      rw [Finset.sum_congr rfl fun F' hF' => h1_4 3 (by decide) F' (Finset.mem_filter.mp hF').2,
          Finset.sum_const, nsmul_eq_mul, (card_orbitType2 E).2.2.2.1]; push_cast; ring
    have h4sum : ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType2 E F' = 4),
        ((relFiber μ τ₀ E.val.support F').card : ℝ) = ((relFiber μ τ₀ E.val.support F).card : ℝ) := by
      have hsingle : Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType2 E F' = 4) = {F} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩, fun F' hF' => ?_⟩
        have hF'4 := (Finset.mem_filter.mp hF').2
        have hcard1 := (card_orbitType2 E).2.2.2.2
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
        have h1' : F ∈ ({x} : Finset _) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩
        have h2' : F' ∈ ({x} : Finset _) := hx ▸ hF'
        rw [Finset.mem_singleton] at h1' h2'; exact h2'.trans h1'.symm
      rw [hsingle, Finset.sum_singleton]
    rw [h0, h1, h2, h3, h4sum] at htot
    unfold P2_em; linarith
  · exact h1_4 (orbitType2 E F) h4 F rfl

/-- Exact evaluation of `cExact μ E F` for `r = 2` (`n ≥ 4`). -/
theorem cExact_r2 {n : ℕ} (hn : 4 ≤ n) (μ : Nat.Partition n) (E : PartialMatch n 2)
    (F : MatchOn E.val.support) :
    cExact μ E F =
      (valency n μ : ℝ) *
        (match orbitType2 E F with
         | 0 => P2_id n μ
         | 1 => P2_fl n μ
         | 2 => P2_01 n μ / (2 * (n : ℝ) - 4)
         | 3 => P2_02 n μ / (2 * (n : ℝ) - 4)
         | 4 => P2_em n μ / ((2 * (n : ℝ) - 4) * (2 * (n : ℝ) - 6))) := by
  have hstar_pos : 0 < (starPM E).card := by rw [card_starPM E (by omega)]; exact oddDoubleFact_pos _
  obtain ⟨τ₀, hτ₀_mem⟩ := Finset.card_pos.mp hstar_pos
  have hτ₀ : subMatch E.val τ₀.val := (Finset.mem_filter.mp hτ₀_mem).2
  have hdc := card_fiberPM_mul_cExact (by omega : 2 ≤ n) μ E F hτ₀
  have hrel := card_relFiber_r2 (by omega : 2 ≤ n) μ E hτ₀ F
  have hodd_pos : (0 : ℝ) < (oddDoubleFact (n - 2) : ℝ) := by exact_mod_cast oddDoubleFact_pos (n - 2)
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n4 : (0 : ℝ) < 2 * (n : ℝ) - 4 := by linarith
  have h2n6 : (0 : ℝ) < 2 * (n : ℝ) - 6 := by linarith
  have hot_cases : orbitType2 E F = 0 ∨ orbitType2 E F = 1 ∨ orbitType2 E F = 2 ∨
      orbitType2 E F = 3 ∨ orbitType2 E F = 4 := by
    generalize orbitType2 E F = t; fin_cases t <;> simp
  rcases hot_cases with h | h | h | h | h
  · have hF4 : F.val.support.card = 4 := by
      by_contra hne; simp only [orbitType2, hne, ↓reduceIte] at h; split_ifs at h <;> exact absurd h (by decide)
    have hfib := card_fiberPM_d0 (r := 2) (by omega) E.prop.2 F hF4
    rw [hfib, hrel, h] at hdc; rw [h]
    exact mul_left_cancel₀ (ne_of_gt hodd_pos) hdc
  · have hF4 : F.val.support.card = 4 := by
      by_contra hne; simp only [orbitType2, hne, ↓reduceIte] at h; split_ifs at h <;> exact absurd h (by decide)
    have hfib := card_fiberPM_d0 (r := 2) (by omega) E.prop.2 F hF4
    rw [hfib, hrel, h] at hdc; rw [h]
    exact mul_left_cancel₀ (ne_of_gt hodd_pos) hdc
  · have hF2 : F.val.support.card = 2 := by
      by_contra hne; simp only [orbitType2, hne, ↓reduceIte] at h; split_ifs at h <;> exact absurd h (by decide)
    have hfib := card_fiberPM_d1 (r := 2) (by omega) (by omega) E.prop.2 F hF2
    rw [hfib, hrel, h, Nat.cast_mul, Nat.cast_sub (by omega)] at hdc; push_cast at hdc; rw [h]
    apply mul_left_cancel₀ (show (2 * (n : ℝ) - 4) * (oddDoubleFact (n - 2) : ℝ) ≠ 0 by positivity)
    rw [hdc]; field_simp [ne_of_gt h2n4]
  · have hF2 : F.val.support.card = 2 := by
      by_contra hne; simp only [orbitType2, hne, ↓reduceIte] at h; split_ifs at h <;> exact absurd h (by decide)
    have hfib := card_fiberPM_d1 (r := 2) (by omega) (by omega) E.prop.2 F hF2
    rw [hfib, hrel, h, Nat.cast_mul, Nat.cast_sub (by omega)] at hdc; push_cast at hdc; rw [h]
    apply mul_left_cancel₀ (show (2 * (n : ℝ) - 4) * (oddDoubleFact (n - 2) : ℝ) ≠ 0 by positivity)
    rw [hdc]; field_simp [ne_of_gt h2n4]
  · have hF0 : F.val.support.card = 0 := by
      obtain ⟨k, hk⟩ := even_card_support_of_involution F.prop.1
      have hle := Finset.card_le_card F.prop.2; rw [E.prop.2] at hle
      by_contra hne
      have h24 : F.val.support.card = 2 ∨ F.val.support.card = 4 := by omega
      rcases h24 with h2 | h4
      · simp only [orbitType2, h2, ↓reduceIte] at h
        split_ifs at h <;> exact absurd h (by decide)
      · simp only [orbitType2, h4, ↓reduceIte] at h
        split_ifs at h <;> exact absurd h (by decide)
    have hfib := card_fiberPM_d2 (r := 2) (by omega) (by omega) E.prop.2 F hF0
    rw [hfib, hrel, h, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 2 ≤ 2 * n - 2 * 2),
        Nat.cast_sub (by omega : 2 * 2 ≤ 2 * n)] at hdc
    push_cast at hdc; rw [h]
    apply mul_left_cancel₀ (show (2 * (n : ℝ) - 4) * (2 * (n : ℝ) - 6) * (oddDoubleFact (n - 2) : ℝ) ≠ 0 by positivity)
    rw [show (2 * (n : ℝ) - 4 - 2) = 2 * (n : ℝ) - 6 by ring] at hdc
    rw [hdc]; field_simp [ne_of_gt h2n4, ne_of_gt h2n6]

/-- Every eigenvalue of `A_op μ` on `W_layer n 2` (`n ≥ 4`) equals either
    `v_μ * omegaW2_2 n μ` or `v_μ * omegaW2_11 n μ`. -/
theorem L7_W2_eig_eq {n : ℕ} (hn : 4 ≤ n) (μ : Nat.Partition n)
    {lam : ℝ} {f : PMVec n} (hf : f ∈ W_layer n 2) (hf0 : f ≠ 0) (heig : A_op μ f = lam • f) :
    lam = (valency n μ : ℝ) * omegaW2_2 n μ ∨ lam = (valency n μ : ℝ) * omegaW2_11 n μ := by
  let g := N_op n 2 f
  have hg_ne0 : g ≠ 0 := by
    intro h0
    have horth : f ∈ W_ge n 3 := (mem_W_ge_succ_iff (r := 2)).mpr h0
    have hself : inner ℝ f f = 0 := horth f hf.1
    rw [real_inner_self_eq_norm_sq] at hself
    exact hf0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hself))
  have hex : ∃ E₀ : PartialMatch n 2, g E₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hg_ne0 (funext hall)
  obtain ⟨E₀, hgE₀⟩ := hex
  let S := E₀.val.support
  have hloc : ∀ E ∈ fullMatchOn n 2 S,
      lam * g E = (valency n μ : ℝ) * ct2_id n μ * g E +
        (valency n μ : ℝ) * ct2_fl n μ * (∑ G ∈ fullMatchOn n 2 S, if G ≠ E then g G else 0) := by
    intro E hE
    have hES : E.val.support = S := (Finset.mem_filter.mp hE).2
    have h1 : lam * g E = N_op n 2 (A_op μ f) E := by
      change lam * N_op n 2 f E = N_op n 2 (A_op μ f) E
      rw [heig, map_smul]; rfl
    rw [h1, L7_master_localization (by omega : 2 ≤ n) μ hf.2 E]
    have hfull_eq : fullMatchOn n 2 E.val.support = fullMatchOn n 2 S := by rw [hES]
    rw [hfull_eq]
    -- Evaluate the inner Mobius sum for each G ∈ fullMatchOn n 2 S:
    have hcoeff : ∀ G ∈ fullMatchOn n 2 S,
        (∑ F : MatchOn E.val.support,
          if subMatch F.val G.val then (-1 : ℝ) ^ (2 - F.val.support.card / 2) * cExact μ E F else 0) =
        if G = E then (valency n μ : ℝ) * ct2_id n μ else (valency n μ : ℝ) * ct2_fl n μ := by
      intro G hG
      have hGS : G.val.support = E.val.support := (Finset.mem_filter.mp hG).2.trans hES.symm
      obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hGs, hGeq⟩ := G.exists_four_of_two
      have haS : a ∈ E.val.support := hGS ▸ hGs ▸ by simp
      have hbS : b ∈ E.val.support := hGS ▸ hGs ▸ by simp
      have hcS : c ∈ E.val.support := hGS ▸ hGs ▸ by simp
      have hdS : d ∈ E.val.support := hGS ▸ hGs ▸ by simp
      have hsw_inv : ∀ x y : Fin (2 * n), Equiv.swap x y * Equiv.swap x y = 1 := fun x y => by
        apply Equiv.Perm.ext; intro t; simp
      have hsw_sub : ∀ x y : Fin (2 * n), x ∈ E.val.support → y ∈ E.val.support →
          (Equiv.swap x y).support ⊆ E.val.support := fun x y hx hy t ht => by
        have : t = x ∨ t = y := by
          by_contra hnot; push Not at hnot
          exact Equiv.Perm.mem_support.mp ht (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
        rcases this with rfl | rfl <;> assumption
      let F_full : MatchOn E.val.support := ⟨G.val, G.prop.1, hGS.subset⟩
      let F_ab : MatchOn E.val.support := ⟨Equiv.swap a b, hsw_inv a b, hsw_sub a b haS hbS⟩
      let F_cd : MatchOn E.val.support := ⟨Equiv.swap c d, hsw_inv c d, hsw_sub c d hcS hdS⟩
      let F_em : MatchOn E.val.support := ⟨1, by simp, by simp⟩
      have hsub_set : Finset.univ.filter (fun F : MatchOn E.val.support => subMatch F.val G.val) =
          {F_full, F_ab, F_cd, F_em} := by
        ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hsub
          have heG_card : (edgeSet G.val).card = 2 := by rw [edgeSet_card_eq_div_two G.prop.1, G.prop.2]
          have hsub_e := edgeSet_subset_of_subMatch hsub
          have hcard_le : (edgeSet F.val).card ≤ 2 := by have := Finset.card_le_card hsub_e; omega
          have hFcard : F.val.support.card = 2 * (edgeSet F.val).card := (card_edgeSet F.prop.1).symm
          have hc_cases : (edgeSet F.val).card = 2 ∨ (edgeSet F.val).card = 1 ∨ (edgeSet F.val).card = 0 := by omega
          rcases hc_cases with hc2 | hc1 | hc0
          · left; apply Subtype.ext
            have heq_e := Finset.eq_of_subset_of_card_le hsub_e (by omega)
            rw [← restrictEdges_edgeSet_eq F.prop.1 G.prop.1 hsub, heq_e,
                restrictEdges_edgeSet_eq G.prop.1 G.prop.1 (subMatch_refl G.val)]
          · right
            let eF : PartialMatch n 1 := ⟨F.val, F.prop.1, by omega⟩
            obtain ⟨u, v, huv, heF⟩ := eF.eq_edgeMatch_of_one
            have hFv : F.val = Equiv.swap u v := by simpa [eF, edgeMatch_val] using congrArg Subtype.val heF
            have huG : u ∈ ({a, b, c, d} : Finset (Fin (2 * n))) :=
              hGs ▸ (by rw [hGS]; exact F.prop.2 (by rw [hFv, Equiv.Perm.support_swap huv]; simp))
            have hGu : G.val u = v := (hsub u (by rw [hFv, Equiv.Perm.support_swap huv]; simp)).trans (by rw [hFv, Equiv.swap_apply_left])
            have hGa : G.val a = b := by rw [hGeq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left]
            have hGb : G.val b = a := by rw [← hGa, G.apply_apply]
            have hGc : G.val c = d := by rw [hGeq, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
            have hGd : G.val d = c := by rw [← hGc, G.apply_apply]
            simp only [Finset.mem_insert, Finset.mem_singleton] at huG
            rcases huG with hu | hu | hu | hu
            · have hv : v = b := hGu.symm.trans (hu ▸ hGa); exact Or.inl (Subtype.ext (by rw [hFv, hu, hv]))
            · have hv : v = a := hGu.symm.trans (hu ▸ hGb); exact Or.inl (Subtype.ext (by rw [hFv, hu, hv, Equiv.swap_comm]))
            · have hv : v = d := hGu.symm.trans (hu ▸ hGc); exact Or.inr (Or.inl (Subtype.ext (by rw [hFv, hu, hv])))
            · have hv : v = c := hGu.symm.trans (hu ▸ hGd); exact Or.inr (Or.inl (Subtype.ext (by rw [hFv, hu, hv, Equiv.swap_comm])))
          · right; right; right; apply Subtype.ext
            exact Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp (by omega))
        · rintro (rfl | rfl | rfl | rfl)
          · exact subMatch_refl G.val
          · intro y hy; change y ∈ (Equiv.swap a b).support at hy
            rw [Equiv.Perm.support_swap hab] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · simp [F_ab, hGeq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac had]
            · simp [F_ab, hGeq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hbc hbd]
          · intro y hy; change y ∈ (Equiv.swap c d).support at hy
            rw [Equiv.Perm.support_swap hcd] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · simp [F_cd, hGeq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
            · simp [F_cd, hGeq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
          · intro y hy; simp [F_em] at hy
      have hc_full : F_full.val.support.card = 4 := G.prop.2
      have hc_ab : F_ab.val.support.card = 2 := by
        change (Equiv.swap a b).support.card = 2; rw [Equiv.Perm.support_swap hab, Finset.card_pair hab]
      have hc_cd : F_cd.val.support.card = 2 := by
        change (Equiv.swap c d).support.card = 2; rw [Equiv.Perm.support_swap hcd, Finset.card_pair hcd]
      have hc_em : F_em.val.support.card = 0 := by simp [F_em]
      have hne1 : F_full ≠ F_ab := fun h => by have := congrArg (fun M : MatchOn E.val.support => M.val.support.card) h; omega
      have hne2 : F_full ≠ F_cd := fun h => by have := congrArg (fun M : MatchOn E.val.support => M.val.support.card) h; omega
      have hne3 : F_full ≠ F_em := fun h => by have := congrArg (fun M : MatchOn E.val.support => M.val.support.card) h; omega
      have hne4 : F_ab ≠ F_cd := fun h => by
        have := Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) a
        simp [F_ab, F_cd, Equiv.swap_apply_of_ne_of_ne hac had] at this; exact hab.symm this
      have hne5 : F_ab ≠ F_em := fun h => by have := congrArg (fun M : MatchOn E.val.support => M.val.support.card) h; omega
      have hne6 : F_cd ≠ F_em := fun h => by have := congrArg (fun M : MatchOn E.val.support => M.val.support.card) h; omega
      rw [← Finset.sum_filter, hsub_set,
          Finset.sum_insert (by simp [hne1, hne2, hne3]),
          Finset.sum_insert (by simp [hne4, hne5]),
          Finset.sum_insert (by simp [hne6]), Finset.sum_singleton,
          hc_full, hc_ab, hc_cd, hc_em]
      have htot_em : orbitType2 E F_em = 4 := by simp [orbitType2, hc_em]
      by_cases hGE : G = E
      · subst hGE
        have hot_full : orbitType2 G F_full = 0 := by simp [orbitType2, hc_full, F_full]
        have hot_ab : orbitType2 G F_ab = 2 := by
          have hmem : F_ab ∈ Finset.univ.filter (fun F : MatchOn G.val.support => subMatch F.val G.val) := by
            rw [hsub_set]; simp
          have hs : subMatch F_ab.val G.val := (Finset.mem_filter.mp hmem).2
          simp [orbitType2, hc_ab, hs]
        have hot_cd : orbitType2 G F_cd = 2 := by
          have hmem : F_cd ∈ Finset.univ.filter (fun F : MatchOn G.val.support => subMatch F.val G.val) := by
            rw [hsub_set]; simp
          have hs : subMatch F_cd.val G.val := (Finset.mem_filter.mp hmem).2
          simp [orbitType2, hc_cd, hs]
        rw [cExact_r2 hn μ G F_full, cExact_r2 hn μ G F_ab, cExact_r2 hn μ G F_cd, cExact_r2 hn μ G F_em,
            hot_full, hot_ab, hot_cd, htot_em]
        simp only [↓reduceIte]; unfold ct2_id; ring
      · have hGneE : G.val ≠ E.val := fun h => hGE (Subtype.ext h)
        have hot_full : orbitType2 E F_full = 1 := by simp [orbitType2, hc_full, F_full, hGneE]
        -- Since G ≠ E have same 4-element support, they share NO edges!
        have hno_share : ∀ (x y : Fin (2 * n)), x ≠ y → G.val x = y → E.val x ≠ y := fun x y hxy hGx hEx => by
          apply hGneE; apply Equiv.Perm.ext; intro z
          by_cases hz : z ∈ G.val.support
          · by_cases hzx : z = x; · subst hzx; exact hGx.trans hEx.symm
            · by_cases hzy : z = y
              · have h1 : G.val z = x := by rw [hzy, ← hGx, G.apply_apply]
                have h2 : E.val z = x := by rw [hzy, ← hEx, E.apply_apply]
                exact h1.trans h2.symm
              · have hrem : (G.val.support \ {x, y}).card = 2 := by
                  have hxG : x ∈ G.val.support := Equiv.Perm.mem_support.mpr (hGx.symm ▸ hxy.symm)
                  have hs : ({x, y} : Finset (Fin (2 * n))) ⊆ G.val.support := fun t ht => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                    rcases ht with rfl | rfl; exact hxG; rw [← hGx]; exact G.apply_mem_support hxG
                  rw [Finset.card_sdiff_of_subset hs, G.prop.2, Finset.card_pair hxy]
                obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hrem
                have hzpq : z ∈ ({p, q} : Finset (Fin (2 * n))) := hpq_eq ▸ Finset.mem_sdiff.mpr ⟨hz, by simp [hzx, hzy]⟩
                have hGz_pq : G.val z ∈ ({p, q} : Finset (Fin (2 * n))) := by
                  rw [← hpq_eq, Finset.mem_sdiff]; refine ⟨G.apply_mem_support hz, ?_⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h => hzy (by have := congrArg G.val h; rw [G.apply_apply, hGx] at this; exact this),
                         fun h => hzx (G.val.injective (h.trans hGx.symm))⟩
                have hEz_pq : E.val z ∈ ({p, q} : Finset (Fin (2 * n))) := by
                  rw [← hpq_eq, Finset.mem_sdiff]; refine ⟨hGS.symm ▸ E.apply_mem_support (hGS ▸ hz), ?_⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h => hzy (by have := congrArg E.val h; rw [E.apply_apply, hEx] at this; exact this),
                         fun h => hzx (E.val.injective (h.trans hEx.symm))⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hzpq hGz_pq hEz_pq
                rcases hzpq with rfl | rfl
                · rw [hGz_pq.resolve_left (Equiv.Perm.mem_support.mp hz),
                      hEz_pq.resolve_left (Equiv.Perm.mem_support.mp (hGS ▸ hz))]
                · rw [hGz_pq.resolve_right (Equiv.Perm.mem_support.mp hz),
                      hEz_pq.resolve_right (Equiv.Perm.mem_support.mp (hGS ▸ hz))]
          · rw [Equiv.Perm.notMem_support.mp hz, Equiv.Perm.notMem_support.mp (hGS ▸ hz)]
        have hot_ab : orbitType2 E F_ab = 3 := by
          have hns : ¬ subMatch F_ab.val E.val := fun hs => by
            have hEx := (hs a (by change a ∈ (Equiv.swap a b).support; rw [Equiv.Perm.support_swap hab]; simp)).trans
              (Equiv.swap_apply_left a b)
            have hGx : G.val a = b := by rw [hGeq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left]
            exact hno_share a b hab hGx hEx
          simp [orbitType2, hc_ab, hns]
        have hot_cd : orbitType2 E F_cd = 3 := by
          have hns : ¬ subMatch F_cd.val E.val := fun hs => by
            have hEx := (hs c (by change c ∈ (Equiv.swap c d).support; rw [Equiv.Perm.support_swap hcd]; simp)).trans
              (Equiv.swap_apply_left c d)
            have hGx : G.val c = d := by rw [hGeq, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
            exact hno_share c d hcd hGx hEx
          simp [orbitType2, hc_cd, hns]
        rw [cExact_r2 hn μ E F_full, cExact_r2 hn μ E F_ab, cExact_r2 hn μ E F_cd, cExact_r2 hn μ E F_em,
            hot_full, hot_ab, hot_cd, htot_em]
        simp only [hGE, ↓reduceIte]; unfold ct2_fl; ring
    rw [Finset.sum_congr rfl fun G hG => by rw [hcoeff G hG]]
    have hsplit : ∑ G ∈ fullMatchOn n 2 S,
        (if G = E then (valency n μ : ℝ) * ct2_id n μ else (valency n μ : ℝ) * ct2_fl n μ) * g G =
        (valency n μ : ℝ) * ct2_id n μ * g E +
          (valency n μ : ℝ) * ct2_fl n μ * (∑ G ∈ fullMatchOn n 2 S, if G ≠ E then g G else 0) := by
      rw [← Finset.add_sum_erase _ _ hE]; simp only [↓reduceIte]
      congr 1
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hE]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun G hG => ?_
      have hne : G ≠ E := (Finset.mem_erase.mp hG).1
      simp [hne]
    exact hsplit
  let s : ℝ := ∑ G ∈ fullMatchOn n 2 S, g G
  have hloc' : ∀ E ∈ fullMatchOn n 2 S,
      lam * g E = (valency n μ : ℝ) * omegaW2_11 n μ * g E + (valency n μ : ℝ) * ct2_fl n μ * s := fun E hE => by
    have h := hloc E hE
    have hsum_ne : (∑ G ∈ fullMatchOn n 2 S, if G ≠ E then g G else 0) = s - g E := by
      have h1 : s = g E + ∑ G ∈ (fullMatchOn n 2 S).erase E, g G := (Finset.add_sum_erase _ _ hE).symm
      have h2 : (∑ G ∈ fullMatchOn n 2 S, if G ≠ E then g G else 0) = ∑ G ∈ (fullMatchOn n 2 S).erase E, g G := by
        rw [← Finset.add_sum_erase _ _ hE]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun G hG => by simp only [(Finset.mem_erase.mp hG).1, not_false_eq_true, ↓reduceIte]
      linarith
    rw [hsum_ne] at h; unfold omegaW2_11; linarith
  by_cases hs : s = 0
  · right
    have hE0_in : E₀ ∈ fullMatchOn n 2 S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have h := hloc' E₀ hE0_in
    rw [hs, mul_zero, add_zero] at h
    exact mul_right_cancel₀ hgE₀ h
  · left
    -- Sum hloc' over all 3 elements of fullMatchOn n 2 S!
    have hcard3 : (fullMatchOn n 2 S).card = 3 := by
      have h1 : (fullMatchOn n 2 S).card =
          (Finset.univ.filter (fun F : MatchOn S => F.val.support.card = 4)).card := by
        refine Finset.card_bij (fun G hG => ⟨G.val, G.prop.1, (Finset.mem_filter.mp hG).2.subset⟩) ?_ ?_ ?_
        · intro G _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.prop.2⟩
        · intro G1 _ G2 _ h; exact Subtype.ext (congrArg (fun M : MatchOn S => M.val) h)
        · intro F hF
          have hF4 := (Finset.mem_filter.mp hF).2
          have hFs : F.val.support = S := Finset.eq_of_subset_of_card_le F.prop.2 (by rw [hF4, E₀.prop.2])
          exact ⟨⟨F.val, F.prop.1, hF4⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFs⟩, rfl⟩
      have hpart : Finset.univ.filter (fun F : MatchOn S => F.val.support.card = 4) =
          Finset.univ.filter (fun F : MatchOn S => orbitType2 E₀ F = 0) ∪
          Finset.univ.filter (fun F : MatchOn S => orbitType2 E₀ F = 1) := by
        ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro h4; by_cases heq : F.val = E₀.val
          · left; simp [orbitType2, heq, E₀.prop.2]
          · right; simp [orbitType2, h4, heq]
        · rintro (h0 | h1)
          · by_contra hn; simp only [orbitType2, hn, ↓reduceIte] at h0; split_ifs at h0 <;> exact absurd h0 (by decide)
          · by_contra hn; simp only [orbitType2, hn, ↓reduceIte] at h1; split_ifs at h1 <;> exact absurd h1 (by decide)
      have hdisj : Disjoint (Finset.univ.filter (fun F : MatchOn S => orbitType2 E₀ F = 0))
          (Finset.univ.filter (fun F : MatchOn S => orbitType2 E₀ F = 1)) := by
        rw [Finset.disjoint_left]; intro F h0 h1
        have := (Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2
        exact absurd this (by decide)
      rw [h1, hpart, Finset.card_union_of_disjoint hdisj, (card_orbitType2 E₀).1, (card_orbitType2 E₀).2.1]
    have hsum := Finset.sum_congr (s₁ := fullMatchOn n 2 S) (s₂ := fullMatchOn n 2 S) rfl hloc'
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard3] at hsum
    change lam * s = (valency n μ : ℝ) * omegaW2_11 n μ * s + (3 : ℕ) * ((valency n μ : ℝ) * ct2_fl n μ * s) at hsum
    have hsum' : lam * s = ((valency n μ : ℝ) * omegaW2_2 n μ) * s := by
      unfold omegaW2_11 at hsum; unfold omegaW2_2; push_cast at hsum; linarith
    exact mul_right_cancel₀ hs hsum'

/-- **`Lemma L7` (Exact `W_2^{(n)}` Bounds, all `n ≥ 4`):**
    For every `n ≥ 4`, `μ : Nat.Partition n`, and `f ∈ W_layer n 2`, the normalized Rayleigh quotient
    of `A_op μ` lies in `[min (omegaW2_2 n μ) (omegaW2_11 n μ), max (omegaW2_2 n μ) (omegaW2_11 n μ)]`. -/
theorem L7_W2_bounds {n : ℕ} (hn : 4 ≤ n) (μ : Nat.Partition n) {f : PMVec n} (hf : f ∈ W_layer n 2) :
    min (omegaW2_2 n μ) (omegaW2_11 n μ) * (valency n μ : ℝ) * ‖f‖ ^ 2 ≤ inner ℝ f (A_op μ f) ∧
    inner ℝ f (A_op μ f) ≤ max (omegaW2_2 n μ) (omegaW2_11 n μ) * (valency n μ : ℝ) * ‖f‖ ^ 2 := by
  have hinv : ∀ u ∈ W_layer n 2, A_op μ u ∈ W_layer n 2 :=
    fun _ hu => A_op_mapsTo_W_layer (by omega) μ hu
  let T := (A_op μ).restrict hinv
  have hTsym : T.IsSymmetric := isSymmetric_restrict (A_op_isSymmetric μ) hinv
  have hv_nn : (0 : ℝ) ≤ (valency n μ : ℝ) := Nat.cast_nonneg _
  have hbnd := isSymmetric_rayleigh_bounds_of_eigenvectors hTsym
    (a := min (omegaW2_2 n μ) (omegaW2_11 n μ) * (valency n μ : ℝ))
    (b := max (omegaW2_2 n μ) (omegaW2_11 n μ) * (valency n μ : ℝ))
    (fun lam v hv0 heig => by
      have hv0' : v.val ≠ 0 := fun h => hv0 (Subtype.ext h)
      have heig' : A_op μ v.val = lam • v.val := congrArg Subtype.val heig
      rcases L7_W2_eig_eq hn μ v.prop hv0' heig' with rfl | rfl
      · exact ⟨by rw [mul_comm (valency n μ : ℝ)]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hv_nn,
               by rw [mul_comm (valency n μ : ℝ)]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hv_nn⟩
      · exact ⟨by rw [mul_comm (valency n μ : ℝ)]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hv_nn,
               by rw [mul_comm (valency n μ : ℝ)]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hv_nn⟩)
    ⟨f, hf⟩
  exact hbnd

/-! ### Section 4: Exact `W_3^{(n)}` Localization (`n ≥ 6`) & Pole-Free `n = 5` Localization

We transfer `MatchOn E.val.support` (`|E.val.support| = 6`) along an explicit `E`-preserving
labeling `ι : Fin 6 → Fin (2 * n)` onto the 76-element set of involutions on `Fin 6`, using
the 48-element stabilizer `Aut(std3)` (`B_3`) to obtain `card_relFiber_eq_of_orbitType3`,
exact orbit counts, marginal `T1a`/`T1b` counts, and Möbius sums cleanly without case explosion. -/

/-- Exact `r = 3` orbit probabilities on the 6-vertex support of a 3-edge partial matching. -/
def P3a (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  (partCount μ 1 : ℝ) * ((partCount μ 1 : ℝ) - 1) * ((partCount μ 1 : ℝ) - 2) /
    ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))

def P3b (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  (partCount μ 1 : ℝ) * (partCount μ 2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))

def P3c (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  3 * (partCount μ 3 : ℝ) / (4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))

def P2a (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  (partCount μ 1 : ℝ) * ((partCount μ 1 : ℝ) - 1) * ((n : ℝ) - (partCount μ 1 : ℝ)) /
    ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))

def P2b (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  (partCount μ 2 : ℝ) * ((n : ℝ) - 2 - (partCount μ 1 : ℝ)) /
    ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))

def P2c (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  (partCount μ 1 : ℝ) * ((n : ℝ) - (partCount μ 1 : ℝ) - 2 * (partCount μ 2 : ℝ)) /
    (2 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))

def P2d (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  ((n : ℝ) - (partCount μ 1 : ℝ) - 2 * (partCount μ 2 : ℝ) - 3 * (partCount μ 3 : ℝ)) /
    (4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))

def P1a (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  (partCount μ 1 : ℝ) / (n : ℝ) - P3a n μ - 2 * P3b n μ - 2 * P2a n μ - 4 * P2c n μ

def P1b (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  ((n : ℝ) - (partCount μ 1 : ℝ)) / (2 * (n : ℝ) * ((n : ℝ) - 1)) -
    P3b n μ - 2 * P3c n μ - P2b n μ - P2c n μ - 4 * P2d n μ

def P0 (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  1 - P3a n μ - 6 * P3b n μ - 8 * P3c n μ - 3 * P2a n μ - 6 * P2b n μ -
    12 * P2c n μ - 24 * P2d n μ - 3 * P1a n μ - 12 * P1b n μ

/-- Pole-free `r = 3` Möbius coefficients (defined for all `n ≥ 5`, omitting `- P0 / d3`). -/
def c3_111_0 (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  P3a n μ - 3 * P2a n μ / (2 * (n : ℝ) - 6) +
    3 * P1a n μ / ((2 * (n : ℝ) - 6) * (2 * (n : ℝ) - 8))

def c3_21_0 (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  P3b n μ - (P2b n μ + 2 * P2c n μ) / (2 * (n : ℝ) - 6) +
    (P1a n μ + 2 * P1b n μ) / ((2 * (n : ℝ) - 6) * (2 * (n : ℝ) - 8))

def c3_3_0 (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  P3c n μ - 3 * P2d n μ / (2 * (n : ℝ) - 6) +
    3 * P1b n μ / ((2 * (n : ℝ) - 6) * (2 * (n : ℝ) - 8))

/-- Empty-fiber correction term `P0 / ((2n-6)(2n-8)(2n-10))` (used only for `n ≥ 6`). -/
def c3_em (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  P0 n μ / ((2 * (n : ℝ) - 6) * (2 * (n : ℝ) - 8) * (2 * (n : ℝ) - 10))

/-- Exact normalized `W_3^{(n)}` eigenvalues: `ω^{[n-3, 3]}` (`n ≥ 6`), `ω^{[n-3, 2, 1]}` (`n ≥ 5`),
    and `ω^{[n-3, 1, 1, 1]}` (`n ≥ 5`, both pole-free at `n = 5` because `c3_em` cancels identically). -/
def omegaW3_3 (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  (c3_111_0 n μ - c3_em n μ) + 6 * (c3_21_0 n μ - c3_em n μ) + 8 * (c3_3_0 n μ - c3_em n μ)

def omegaW3_21 (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  c3_111_0 n μ + c3_21_0 n μ - 2 * c3_3_0 n μ

def omegaW3_111 (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  c3_111_0 n μ - 3 * c3_21_0 n μ + 2 * c3_3_0 n μ

/-- Concrete 6-tuple representation of maps `Fin 6 → Fin 6` for fast kernel-decidable `r = 3` orbit algebra. -/
abbrev Tuple6 := Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6

def applyT6 (t : Tuple6) : Fin 6 → Fin 6
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | 3 => t.2.2.2.1
  | 4 => t.2.2.2.2.1
  | 5 => t.2.2.2.2.2

def mkT6 (f : Fin 6 → Fin 6) : Tuple6 := (f 0, f 1, f 2, f 3, f 4, f 5)

lemma applyT6_mkT6 (f : Fin 6 → Fin 6) (i : Fin 6) : applyT6 (mkT6 f) i = f i := by
  fin_cases i <;> rfl

lemma mkT6_applyT6 (t : Tuple6) : mkT6 (applyT6 t) = t := by
  rcases t with ⟨a0, a1, a2, a3, a4, a5⟩; rfl

def swapF6 (i j x : Fin 6) : Fin 6 := if x = i then j else if x = j then i else x

lemma swapF6_eq_swap (i j x : Fin 6) : swapF6 i j x = Equiv.swap i j x := by
  unfold swapF6
  by_cases h1 : x = i
  · subst h1; simp
  · by_cases h2 : x = j
    · subst h2; simp [h1]
    · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

def std3F6 : Fin 6 → Fin 6 := fun x => swapF6 0 1 (swapF6 2 3 (swapF6 4 5 x))

def allFin6 : List (Fin 6) := [0, 1, 2, 3, 4, 5]

def pairs6 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

def disjP6 (p q : Fin 6 × Fin 6) : Bool :=
  p.1 != q.1 && p.1 != q.2 && p.2 != q.1 && p.2 != q.2

def inv6List : List Tuple6 :=
  [mkT6 id] ++
  pairs6.map (fun p => mkT6 (swapF6 p.1 p.2)) ++
  (pairs6.flatMap fun p =>
    (pairs6.filter fun q => decide (p.1 < q.1) && disjP6 p q).map fun q =>
      mkT6 (fun x => swapF6 p.1 p.2 (swapF6 q.1 q.2 x))) ++
  (pairs6.flatMap fun p =>
    (pairs6.filter fun q => decide (p.1 < q.1) && disjP6 p q).flatMap fun q =>
      (pairs6.filter fun r => decide (q.1 < r.1) && disjP6 p r && disjP6 q r).map fun r =>
        mkT6 (fun x => swapF6 p.1 p.2 (swapF6 q.1 q.2 (swapF6 r.1 r.2 x))))

def inv6Finset : Finset Tuple6 := inv6List.toFinset

/-- Orbit type of a `Tuple6` involution relative to `std3F6` (`0..9` = `T3a..T0`). -/
def ot3T6 (t : Tuple6) : Fin 10 :=
  let f := applyT6 t
  let k := (allFin6.countP fun x => f x != x) / 2
  let s := (allFin6.countP fun x => f x == std3F6 x) / 2
  let q := (allFin6.countP fun x => f x != x && f x != std3F6 x && f (std3F6 (f x)) == std3F6 x) / 4
  if k = 3 then (if s = 3 then 0 else if s = 1 then 1 else 2)
  else if k = 2 then (if s = 2 then 3 else if q = 1 then 4 else if s = 1 then 5 else 6)
  else if k = 1 then (if s = 1 then 7 else 8)
  else 9

/-- Canonical representative of each of the 10 `r = 3` orbit types on `Fin 6`. -/
def canonT6 : Fin 10 → Tuple6
  | 0 => mkT6 std3F6
  | 1 => mkT6 (fun x => swapF6 0 1 (swapF6 2 4 (swapF6 3 5 x)))
  | 2 => mkT6 (fun x => swapF6 1 2 (swapF6 3 4 (swapF6 5 0 x)))
  | 3 => mkT6 (fun x => swapF6 0 1 (swapF6 2 3 x))
  | 4 => mkT6 (fun x => swapF6 0 2 (swapF6 1 3 x))
  | 5 => mkT6 (fun x => swapF6 0 1 (swapF6 2 4 x))
  | 6 => mkT6 (fun x => swapF6 1 2 (swapF6 3 4 x))
  | 7 => mkT6 (swapF6 0 1)
  | 8 => mkT6 (swapF6 1 2)
  | 9 => mkT6 id

/-- The 48-element stabilizer `Aut(std3) ≅ B_3` represented as `Tuple6` bijections on `Fin 6`. -/
def autStd3List : List Tuple6 :=
  let blockPerms : List (Fin 3 × Fin 3 × Fin 3) :=
    [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
  let flips : List (Bool × Bool × Bool) :=
    [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
     (true,false,false),(true,false,true),(true,true,false),(true,true,true)]
  let pairOf (b : Fin 3) (fl : Bool) : Fin 6 × Fin 6 :=
    match b, fl with
    | 0, false => (0, 1) | 0, true => (1, 0)
    | 1, false => (2, 3) | 1, true => (3, 2)
    | 2, false => (4, 5) | 2, true => (5, 4)
  blockPerms.flatMap fun (b0, b1, b2) =>
    flips.map fun (f0, f1, f2) =>
      let (a0, a1) := pairOf b0 f0
      let (a2, a3) := pairOf b1 f1
      let (a4, a5) := pairOf b2 f2
      (a0, a1, a2, a3, a4, a5)

def invAutT6 (π : Tuple6) : Tuple6 :=
  mkT6 fun y => (allFin6.find? fun x => applyT6 π x == y).getD 0

def conjT6 (π t : Tuple6) : Tuple6 :=
  let πi := invAutT6 π
  mkT6 fun x => applyT6 π (applyT6 t (applyT6 πi x))

def subT6 (t g : Tuple6) : Bool :=
  allFin6.all fun x => applyT6 t x == x || applyT6 g x == applyT6 t x

-- Kernel-decidable finite facts on the 76 involutions and 48 automorphisms on `Fin 6` (0 native_decide):
lemma inv6List_nodup : inv6List.Nodup := by decide
lemma inv6List_length : inv6List.length = 76 := by decide

lemma inv6_isInv : ∀ t ∈ inv6List, ∀ x : Fin 6, applyT6 t (applyT6 t x) = x := by decide

lemma autStd3_props : ∀ π ∈ autStd3List,
    (∀ x : Fin 6, applyT6 (invAutT6 π) (applyT6 π x) = x) ∧
    (∀ x : Fin 6, applyT6 π (applyT6 (invAutT6 π) x) = x) ∧
    (∀ x : Fin 6, applyT6 π (std3F6 x) = std3F6 (applyT6 π x)) := by decide

lemma exists_autStd3_to_canon : ∀ t ∈ inv6List,
    ∃ π ∈ autStd3List, conjT6 π t = canonT6 (ot3T6 t) := by decide

lemma card_inv6_ot3 :
    (inv6List.countP fun t => ot3T6 t == 0) = 1 ∧
    (inv6List.countP fun t => ot3T6 t == 1) = 6 ∧
    (inv6List.countP fun t => ot3T6 t == 2) = 8 ∧
    (inv6List.countP fun t => ot3T6 t == 3) = 3 ∧
    (inv6List.countP fun t => ot3T6 t == 4) = 6 ∧
    (inv6List.countP fun t => ot3T6 t == 5) = 12 ∧
    (inv6List.countP fun t => ot3T6 t == 6) = 24 ∧
    (inv6List.countP fun t => ot3T6 t == 7) = 3 ∧
    (inv6List.countP fun t => ot3T6 t == 8) = 12 ∧
    (inv6List.countP fun t => ot3T6 t == 9) = 1 := by decide

lemma card_inv6_edge01_ot3 :
    (inv6List.countP fun t => t.1 == 1 && (ot3T6 t == 0)) = 1 ∧
    (inv6List.countP fun t => t.1 == 1 && (ot3T6 t == 1)) = 2 ∧
    (inv6List.countP fun t => t.1 == 1 && (ot3T6 t == 2)) = 0 ∧
    (inv6List.countP fun t => t.1 == 1 && (ot3T6 t == 3)) = 2 ∧
    (inv6List.countP fun t => t.1 == 1 && (ot3T6 t == 4)) = 0 ∧
    (inv6List.countP fun t => t.1 == 1 && (ot3T6 t == 5)) = 4 ∧
    (inv6List.countP fun t => t.1 == 1 && (ot3T6 t == 6)) = 0 ∧
    (inv6List.countP fun t => t.1 == 1 && (ot3T6 t == 7)) = 1 ∧
    (inv6List.countP fun t => t.1 == 1 && (ot3T6 t == 8)) = 0 ∧
    (inv6List.countP fun t => t.1 == 1 && (ot3T6 t == 9)) = 0 := by decide

lemma card_inv6_edge12_ot3 :
    (inv6List.countP fun t => t.2.1 == 2 && (ot3T6 t == 0)) = 0 ∧
    (inv6List.countP fun t => t.2.1 == 2 && (ot3T6 t == 1)) = 1 ∧
    (inv6List.countP fun t => t.2.1 == 2 && (ot3T6 t == 2)) = 2 ∧
    (inv6List.countP fun t => t.2.1 == 2 && (ot3T6 t == 3)) = 0 ∧
    (inv6List.countP fun t => t.2.1 == 2 && (ot3T6 t == 4)) = 1 ∧
    (inv6List.countP fun t => t.2.1 == 2 && (ot3T6 t == 5)) = 1 ∧
    (inv6List.countP fun t => t.2.1 == 2 && (ot3T6 t == 6)) = 4 ∧
    (inv6List.countP fun t => t.2.1 == 2 && (ot3T6 t == 7)) = 0 ∧
    (inv6List.countP fun t => t.2.1 == 2 && (ot3T6 t == 8)) = 1 ∧
    (inv6List.countP fun t => t.2.1 == 2 && (ot3T6 t == 9)) = 0 := by decide

lemma inv6_sub_counts_canon0 :
    (inv6List.countP fun t => subT6 t (canonT6 0) && (ot3T6 t == 0)) = 1 ∧
    (inv6List.countP fun t => subT6 t (canonT6 0) && (ot3T6 t == 1)) = 0 ∧
    (inv6List.countP fun t => subT6 t (canonT6 0) && (ot3T6 t == 2)) = 0 ∧
    (inv6List.countP fun t => subT6 t (canonT6 0) && (ot3T6 t == 3)) = 3 ∧
    (inv6List.countP fun t => subT6 t (canonT6 0) && (ot3T6 t == 4)) = 0 ∧
    (inv6List.countP fun t => subT6 t (canonT6 0) && (ot3T6 t == 5)) = 0 ∧
    (inv6List.countP fun t => subT6 t (canonT6 0) && (ot3T6 t == 6)) = 0 ∧
    (inv6List.countP fun t => subT6 t (canonT6 0) && (ot3T6 t == 7)) = 3 ∧
    (inv6List.countP fun t => subT6 t (canonT6 0) && (ot3T6 t == 8)) = 0 ∧
    (inv6List.countP fun t => subT6 t (canonT6 0) && (ot3T6 t == 9)) = 1 := by decide

lemma inv6_sub_counts_canon1 :
    (inv6List.countP fun t => subT6 t (canonT6 1) && (ot3T6 t == 0)) = 0 ∧
    (inv6List.countP fun t => subT6 t (canonT6 1) && (ot3T6 t == 1)) = 1 ∧
    (inv6List.countP fun t => subT6 t (canonT6 1) && (ot3T6 t == 2)) = 0 ∧
    (inv6List.countP fun t => subT6 t (canonT6 1) && (ot3T6 t == 3)) = 0 ∧
    (inv6List.countP fun t => subT6 t (canonT6 1) && (ot3T6 t == 4)) = 1 ∧
    (inv6List.countP fun t => subT6 t (canonT6 1) && (ot3T6 t == 5)) = 2 ∧
    (inv6List.countP fun t => subT6 t (canonT6 1) && (ot3T6 t == 6)) = 0 ∧
    (inv6List.countP fun t => subT6 t (canonT6 1) && (ot3T6 t == 7)) = 1 ∧
    (inv6List.countP fun t => subT6 t (canonT6 1) && (ot3T6 t == 8)) = 2 ∧
    (inv6List.countP fun t => subT6 t (canonT6 1) && (ot3T6 t == 9)) = 1 := by decide

lemma inv6_sub_counts_canon2 :
    (inv6List.countP fun t => subT6 t (canonT6 2) && (ot3T6 t == 0)) = 0 ∧
    (inv6List.countP fun t => subT6 t (canonT6 2) && (ot3T6 t == 1)) = 0 ∧
    (inv6List.countP fun t => subT6 t (canonT6 2) && (ot3T6 t == 2)) = 1 ∧
    (inv6List.countP fun t => subT6 t (canonT6 2) && (ot3T6 t == 3)) = 0 ∧
    (inv6List.countP fun t => subT6 t (canonT6 2) && (ot3T6 t == 4)) = 0 ∧
    (inv6List.countP fun t => subT6 t (canonT6 2) && (ot3T6 t == 5)) = 0 ∧
    (inv6List.countP fun t => subT6 t (canonT6 2) && (ot3T6 t == 6)) = 3 ∧
    (inv6List.countP fun t => subT6 t (canonT6 2) && (ot3T6 t == 7)) = 0 ∧
    (inv6List.countP fun t => subT6 t (canonT6 2) && (ot3T6 t == 8)) = 3 ∧
    (inv6List.countP fun t => subT6 t (canonT6 2) && (ot3T6 t == 9)) = 1 := by decide

/-- Every involution `ρ : Equiv.Perm (Fin 6)` (`ρ * ρ = 1`) has `mkT6 ρ ∈ inv6List`. -/
lemma mkT6_mem_inv6List {ρ : Equiv.Perm (Fin (2 * 3))} (hρ : ρ * ρ = 1) :
    mkT6 (fun x => ρ x) ∈ inv6List := by
  have hinv : ∀ x, ρ (ρ x) = x := fun x => by
    have := Equiv.Perm.ext_iff.mp hρ x; simpa [Equiv.Perm.mul_apply] using this
  have hmem_pairs : ∀ i j : Fin 6, i < j → (i, j) ∈ pairs6 := by decide
  have he_le : (edgeSet ρ).card ≤ 3 := by
    have h1 := card_edgeSet hρ
    have h2 : ρ.support.card ≤ 6 := (Finset.card_le_univ _).trans (by simp)
    omega
  have hcases : (edgeSet ρ).card = 0 ∨ (edgeSet ρ).card = 1 ∨ (edgeSet ρ).card = 2 ∨ (edgeSet ρ).card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · have hρ1 : ρ = 1 := by
      have hs : ρ.support.card = 0 := by have := card_edgeSet hρ; omega
      exact Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp hs)
    rw [hρ1]; unfold inv6List
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have ha_in : a ∈ edgeSet ρ := ha ▸ Finset.mem_singleton_self a
    have ha_lt : a < ρ a := (Finset.mem_filter.mp ha_in).2
    have hρ_eq : ∀ x : Fin 6, ρ x = swapF6 a (ρ a) x := fun x => by
      rw [swapF6_eq_swap]
      by_cases hx1 : x = a; · subst hx1; simp
      · by_cases hx2 : x = ρ a; · subst hx2; simp [hinv a]
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
          by_contra hne
          have hxm : x ∈ ρ.support := Equiv.Perm.mem_support.mpr hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : ρ x ∈ edgeSet ρ := Finset.mem_filter.mpr ⟨Equiv.Perm.mem_support.mpr (by rw [hinv]; exact Ne.symm hne), by rw [hinv]; exact hlt⟩
            rw [ha, Finset.mem_singleton] at this
            exact hx2 (by have := congrArg ρ this; rwa [hinv] at this)
          · have : x ∈ edgeSet ρ := Finset.mem_filter.mpr ⟨hxm, hgt⟩
            rw [ha, Finset.mem_singleton] at this; exact hx1 this
    have ht_eq : mkT6 (fun x => ρ x) = mkT6 (swapF6 a (ρ a)) := congrArg mkT6 (funext hρ_eq)
    rw [ht_eq]; unfold inv6List
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(a, ρ a), hmem_pairs a (ρ a) ha_lt, rfl⟩)))
  · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp h2
    -- Order a < b
    suffices ∀ u v : Fin 6, u < v → edgeSet ρ = {u, v} → mkT6 (fun x => ρ x) ∈ inv6List by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact this a b hlt hab_eq
      · exact this b a hgt (hab_eq.trans (Finset.pair_comm a b))
    intro u v huv huv_eq
    have hu_lt : u < ρ u := (Finset.mem_filter.mp (huv_eq ▸ by simp : u ∈ edgeSet ρ)).2
    have hv_lt : v < ρ v := (Finset.mem_filter.mp (huv_eq ▸ by simp : v ∈ edgeSet ρ)).2
    have huv_ne : u ≠ v := ne_of_lt huv
    have hu_ne_ρv : u ≠ ρ v := fun h => by
      have := congrArg ρ h; rw [hinv] at this; exact lt_asymm (this ▸ hu_lt) (h ▸ hv_lt)
    have hρu_ne_v : ρ u ≠ v := fun h => hu_ne_ρv (by have := congrArg ρ h; rwa [hinv] at this)
    have hρu_ne_ρv : ρ u ≠ ρ v := fun h => huv_ne (ρ.injective h)
    have hρ_eq : ∀ x : Fin 6, ρ x = swapF6 u (ρ u) (swapF6 v (ρ v) x) := fun x => by
      rw [swapF6_eq_swap, swapF6_eq_swap]
      by_cases hx1 : x = u; · subst hx1; rw [Equiv.swap_apply_of_ne_of_ne huv_ne hu_ne_ρv, Equiv.swap_apply_left]
      · by_cases hx2 : x = ρ u; · subst hx2; rw [Equiv.swap_apply_of_ne_of_ne hρu_ne_v hρu_ne_ρv, Equiv.swap_apply_right, hinv]
        · by_cases hx3 : x = v; · subst hx3; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu_ne_ρv.symm hρu_ne_ρv.symm]
          · by_cases hx4 : x = ρ v; · subst hx4; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne huv_ne.symm hρu_ne_v.symm, hinv]
            · rw [Equiv.swap_apply_of_ne_of_ne hx3 hx4, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
              by_contra hne
              have hxm : x ∈ ρ.support := Equiv.Perm.mem_support.mpr hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : ρ x ∈ edgeSet ρ := Finset.mem_filter.mpr ⟨Equiv.Perm.mem_support.mpr (by rw [hinv]; exact Ne.symm hne), by rw [hinv]; exact hlt⟩
                rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with h | h
                · exact hx2 (by have := congrArg ρ h; rwa [hinv] at this)
                · exact hx4 (by have := congrArg ρ h; rwa [hinv] at this)
              · have : x ∈ edgeSet ρ := Finset.mem_filter.mpr ⟨hxm, hgt⟩
                rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with h | h; exact hx1 h; exact hx3 h
    have ht_eq : mkT6 (fun x => ρ x) = mkT6 (fun x => swapF6 u (ρ u) (swapF6 v (ρ v) x)) :=
      congrArg mkT6 (funext hρ_eq)
    rw [ht_eq]; unfold inv6List
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(u, ρ u), hmem_pairs u (ρ u) hu_lt, ?_⟩))
    refine List.mem_map.mpr ⟨(v, ρ v), List.mem_filter.mpr ⟨hmem_pairs v (ρ v) hv_lt, ?_⟩, rfl⟩
    simp [disjP6, huv, huv_ne, hu_ne_ρv, hρu_ne_v, hρu_ne_ρv]
  · obtain ⟨a, b, c, hab, hac, hbc, habc_eq⟩ := Finset.card_eq_three.mp h3
    suffices ∀ u v w : Fin 6, u < v → v < w → edgeSet ρ = {u, v, w} → mkT6 (fun x => ρ x) ∈ inv6List by
      have hsort : ∃ u v w, u < v ∧ v < w ∧ ({a, b, c} : Finset (Fin 6)) = {u, v, w} := by
        rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;> rcases lt_or_gt_of_ne hbc with h3' | h3'
        · exact ⟨a, b, c, h1, h3', rfl⟩
        · exact ⟨a, c, b, h2, h3', by ext x; simp; tauto⟩
        · exact absurd (lt_trans h1 h3') (not_lt.mpr (le_of_lt h2))
        · exact ⟨c, a, b, h2, h1, by ext x; simp; tauto⟩
        · exact ⟨b, a, c, h1, h2, by ext x; simp; tauto⟩
        · exact absurd (lt_trans h3' h1) (not_lt.mpr (le_of_lt h2))
        · exact ⟨b, c, a, h3', h2, by ext x; simp; tauto⟩
        · exact ⟨c, b, a, h3', h1, by ext x; simp; tauto⟩
      obtain ⟨u, v, w, huv, hvw, hset⟩ := hsort
      exact this u v w huv hvw (habc_eq.trans hset)
    intro u v w huv hvw hset
    have hu_lt : u < ρ u := (Finset.mem_filter.mp (hset ▸ by simp : u ∈ edgeSet ρ)).2
    have hv_lt : v < ρ v := (Finset.mem_filter.mp (hset ▸ by simp : v ∈ edgeSet ρ)).2
    have hw_lt : w < ρ w := (Finset.mem_filter.mp (hset ▸ by simp : w ∈ edgeSet ρ)).2
    have hpair_disj : ∀ p q : Fin 6, p < q → p < ρ p → q < ρ q →
        p ≠ q ∧ p ≠ ρ q ∧ ρ p ≠ q ∧ ρ p ≠ ρ q := fun p q hpq hp hq => by
      have h1 : p ≠ q := ne_of_lt hpq
      have h2 : p ≠ ρ q := fun h => by have := congrArg ρ h; rw [hinv] at this; exact lt_asymm (this ▸ hp) (h ▸ hq)
      have h3' : ρ p ≠ q := fun h => h2 (by have := congrArg ρ h; rwa [hinv] at this)
      have h4 : ρ p ≠ ρ q := fun h => h1 (ρ.injective h)
      exact ⟨h1, h2, h3', h4⟩
    obtain ⟨huv_ne, hu_ρv, hρu_v, hρu_ρv⟩ := hpair_disj u v huv hu_lt hv_lt
    obtain ⟨huw_ne, hu_ρw, hρu_w, hρu_ρw⟩ := hpair_disj u w (lt_trans huv hvw) hu_lt hw_lt
    obtain ⟨hvw_ne, hv_ρw, hρv_w, hρv_ρw⟩ := hpair_disj v w hvw hv_lt hw_lt
    have hρ_eq : ∀ x : Fin 6, ρ x = swapF6 u (ρ u) (swapF6 v (ρ v) (swapF6 w (ρ w) x)) := fun x => by
      rw [swapF6_eq_swap, swapF6_eq_swap, swapF6_eq_swap]
      by_cases hx1 : x = u; · subst hx1; rw [Equiv.swap_apply_of_ne_of_ne huw_ne hu_ρw, Equiv.swap_apply_of_ne_of_ne huv_ne hu_ρv, Equiv.swap_apply_left]
      · by_cases hx2 : x = ρ u; · subst hx2; rw [Equiv.swap_apply_of_ne_of_ne hρu_w hρu_ρw, Equiv.swap_apply_of_ne_of_ne hρu_v hρu_ρv, Equiv.swap_apply_right, hinv]
        · by_cases hx3 : x = v; · subst hx3; rw [Equiv.swap_apply_of_ne_of_ne hvw_ne hv_ρw, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu_ρv.symm hρu_ρv.symm]
          · by_cases hx4 : x = ρ v; · subst hx4; rw [Equiv.swap_apply_of_ne_of_ne hρv_w hρv_ρw, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne huv_ne.symm hρu_v.symm, hinv]
            · by_cases hx5 : x = w; · subst hx5; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv_ρw.symm hρv_ρw.symm, Equiv.swap_apply_of_ne_of_ne hu_ρw.symm hρu_ρw.symm]
              · by_cases hx6 : x = ρ w; · subst hx6; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hvw_ne.symm hρv_w.symm, Equiv.swap_apply_of_ne_of_ne huw_ne.symm hρu_w.symm, hinv]
                · rw [Equiv.swap_apply_of_ne_of_ne hx5 hx6, Equiv.swap_apply_of_ne_of_ne hx3 hx4, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
                  by_contra hne
                  have hxm : x ∈ ρ.support := Equiv.Perm.mem_support.mpr hne
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · have : ρ x ∈ edgeSet ρ := Finset.mem_filter.mpr ⟨Equiv.Perm.mem_support.mpr (by rw [hinv]; exact Ne.symm hne), by rw [hinv]; exact hlt⟩
                    rw [hset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with h | h | h
                    · exact hx2 (by have := congrArg ρ h; rwa [hinv] at this)
                    · exact hx4 (by have := congrArg ρ h; rwa [hinv] at this)
                    · exact hx6 (by have := congrArg ρ h; rwa [hinv] at this)
                  · have : x ∈ edgeSet ρ := Finset.mem_filter.mpr ⟨hxm, hgt⟩
                    rw [hset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with h | h | h; exact hx1 h; exact hx3 h; exact hx5 h
    have ht_eq : mkT6 (fun x => ρ x) = mkT6 (fun x => swapF6 u (ρ u) (swapF6 v (ρ v) (swapF6 w (ρ w) x))) :=
      congrArg mkT6 (funext hρ_eq)
    rw [ht_eq]; unfold inv6List
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(u, ρ u), hmem_pairs u (ρ u) hu_lt, ?_⟩)
    refine List.mem_flatMap.mpr ⟨(v, ρ v), List.mem_filter.mpr ⟨hmem_pairs v (ρ v) hv_lt, ?_⟩, ?_⟩
    · simp [disjP6, huv, huv_ne, hu_ρv, hρu_v, hρu_ρv]
    · refine List.mem_map.mpr ⟨(w, ρ w), List.mem_filter.mpr ⟨hmem_pairs w (ρ w) hw_lt, ?_⟩, rfl⟩
      simp [disjP6, hvw, huw_ne, hu_ρw, hρu_w, hρu_ρw, hvw_ne, hv_ρw, hρv_w, hρv_ρw]

/-- Canonical `r = 3` orbit type `orbitType3 E F : Fin 10` (`0..9` = `T3a, T3b, T3c, T2a, T2b, T2c, T2d, T1a, T1b, T0`). -/
def orbitType3 {n : ℕ} (E : PartialMatch n 3) (F : MatchOn E.val.support) : Fin 10 :=
  let k := F.val.support.card / 2
  let s := (E.val.support.filter (fun x => F.val x = E.val x)).card / 2
  let q := (E.val.support.filter (fun x => F.val x ≠ x ∧ F.val x ≠ E.val x ∧ F.val (E.val (F.val x)) = E.val x)).card / 4
  if k = 3 then (if s = 3 then 0 else if s = 1 then 1 else 2)
  else if k = 2 then (if s = 2 then 3 else if q = 1 then 4 else if s = 1 then 5 else 6)
  else if k = 1 then (if s = 1 then 7 else 8)
  else 9

/-- Every `E : PartialMatch n 3` admits an injective labeling `ι : Fin 6 → Fin (2 * n)` with
    `image ι = E.val.support` intertwining `std3F6` with `E.val`. -/
lemma PartialMatch.exists_six_of_three {n : ℕ} (E : PartialMatch n 3) :
    ∃ ι : Fin 6 → Fin (2 * n), Function.Injective ι ∧
      Finset.univ.image ι = E.val.support ∧
      ∀ i : Fin 6, E.val (ι i) = ι (std3F6 i) := by
  have he : (edgeSet E.val).card = 3 := by rw [edgeSet_card_eq_div_two E.prop.1, E.prop.2]
  obtain ⟨a, c, e, hac, hae, hce, heq⟩ := Finset.card_eq_three.mp he
  let b := E.val a; let d := E.val c; let f := E.val e
  have ha_lt : a < b := (Finset.mem_filter.mp (heq ▸ by simp : a ∈ edgeSet E.val)).2
  have hc_lt : c < d := (Finset.mem_filter.mp (heq ▸ by simp : c ∈ edgeSet E.val)).2
  have he_lt : e < f := (Finset.mem_filter.mp (heq ▸ by simp : e ∈ edgeSet E.val)).2
  have ha_mem : a ∈ E.val.support := (Finset.mem_filter.mp (heq ▸ by simp : a ∈ edgeSet E.val)).1
  have hc_mem : c ∈ E.val.support := (Finset.mem_filter.mp (heq ▸ by simp : c ∈ edgeSet E.val)).1
  have he_mem : e ∈ E.val.support := (Finset.mem_filter.mp (heq ▸ by simp : e ∈ edgeSet E.val)).1
  have hpair : ∀ p q, p ≠ q → p < E.val p → q < E.val q →
      p ≠ E.val p ∧ p ≠ E.val q ∧ E.val p ≠ q ∧ E.val p ≠ E.val q := fun p q hpq hp hq =>
    ⟨ne_of_lt hp,
     fun h => by have := congrArg E.val h; rw [E.apply_apply] at this; exact lt_asymm (this ▸ hp) (h ▸ hq),
     fun h => by have := congrArg E.val h; rw [E.apply_apply] at this; exact lt_asymm (this ▸ hq) (h ▸ hp),
     fun h => hpq (E.val.injective h)⟩
  obtain ⟨hab, had, hbc, hbd⟩ := hpair a c hac ha_lt hc_lt
  obtain ⟨_, haf, hbe, hbf⟩ := hpair a e hae ha_lt he_lt
  obtain ⟨hcd, hcf, hde, hdf⟩ := hpair c e hce hc_lt he_lt
  have hef : e ≠ f := ne_of_lt he_lt
  let ι : Fin 6 → Fin (2 * n)
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f
  have hinj : Function.Injective ι := by
    intro i j hij
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> dsimp [ι] at hij <;>
      first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  have himg : Finset.univ.image ι = E.val.support := by
    have hsub : Finset.univ.image ι ⊆ E.val.support := by
      intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      fin_cases i <;> dsimp [ι, b, d, f]
      · exact ha_mem
      · exact E.apply_mem_support ha_mem
      · exact hc_mem
      · exact E.apply_mem_support hc_mem
      · exact he_mem
      · exact E.apply_mem_support he_mem
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, E.prop.2]
  refine ⟨ι, hinj, himg, fun i => ?_⟩
  fin_cases i <;> simp [ι, b, d, f, std3F6, swapF6, E.apply_apply]

/-- Equivalence `Fin 6 ≃ E.val.support` induced by an injective labeling `ι`. -/
noncomputable def labelEquiv6 {n : ℕ} {S : Finset (Fin (2 * n))} (ι : Fin 6 → Fin (2 * n))
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S) : Fin 6 ≃ S :=
  Equiv.ofBijective (fun i => ⟨ι i, himg ▸ Finset.mem_image_of_mem ι (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (himg.symm ▸ hy); exact ⟨i, Subtype.ext hi⟩⟩

/-- Pull back any `F : MatchOn E.val.support` along `ι` to an involution in `Equiv.Perm (Fin 6)`. -/
noncomputable def pullMatch6 {n : ℕ} {S : Finset (Fin (2 * n))} (ι : Fin 6 → Fin (2 * n))
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S)
    (F : MatchOn S) : Equiv.Perm (Fin 6) :=
  let e := labelEquiv6 ι hinj himg
  let hFinv : ∀ y, F.val (F.val y) = y := fun y => by
    have := Equiv.Perm.ext_iff.mp F.prop.1 y; simpa [Equiv.Perm.mul_apply] using this
  let fS : Equiv.Perm S :=
    { toFun := fun ⟨y, hy⟩ => ⟨F.val y, by
        by_cases h : y ∈ F.val.support
        · exact F.prop.2 (Equiv.Perm.mem_support.mpr (by rw [hFinv]; exact (Equiv.Perm.mem_support.mp h).symm))
        · rw [Equiv.Perm.notMem_support.mp h]; exact hy⟩
      invFun := fun ⟨y, hy⟩ => ⟨F.val y, by
        by_cases h : y ∈ F.val.support
        · exact F.prop.2 (Equiv.Perm.mem_support.mpr (by rw [hFinv]; exact (Equiv.Perm.mem_support.mp h).symm))
        · rw [Equiv.Perm.notMem_support.mp h]; exact hy⟩
      left_inv := fun ⟨y, _⟩ => Subtype.ext (hFinv y)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (hFinv y) }
  (e.trans fS).trans e.symm

lemma pullMatch6_apply {n : ℕ} {S : Finset (Fin (2 * n))} {ι : Fin 6 → Fin (2 * n)}
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S)
    (F : MatchOn S) (i : Fin 6) :
    ι (pullMatch6 ι hinj himg F i) = F.val (ι i) := by
  unfold pullMatch6
  set e := labelEquiv6 ι hinj himg
  have he_symm : ∀ y : S, ι (e.symm y) = y.val := fun y =>
    congrArg Subtype.val (e.apply_symm_apply y)
  simp only [Equiv.trans_apply]
  exact he_symm _

lemma pullMatch6_inv {n : ℕ} {S : Finset (Fin (2 * n))} {ι : Fin 6 → Fin (2 * n)}
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S)
    (F : MatchOn S) :
    pullMatch6 ι hinj himg F * pullMatch6 ι hinj himg F = 1 := by
  have hFinv : ∀ y, F.val (F.val y) = y := fun y => by
    have := Equiv.Perm.ext_iff.mp F.prop.1 y; simpa [Equiv.Perm.mul_apply] using this
  apply Equiv.Perm.ext; intro i
  apply hinj
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      pullMatch6_apply hinj himg F, pullMatch6_apply hinj himg F, hFinv]

/-- Push a `Tuple6` in `inv6List` forward along `ι` to a `MatchOn S`. -/
noncomputable def pushMatch6 {n : ℕ} {S : Finset (Fin (2 * n))} (ι : Fin 6 → Fin (2 * n))
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S)
    (t : Tuple6) (ht : t ∈ inv6List) : MatchOn S :=
  let e := labelEquiv6 ι hinj himg
  let τ : Equiv.Perm (Fin 6) :=
    { toFun := applyT6 t
      invFun := applyT6 t
      left_inv := inv6_isInv t ht
      right_inv := inv6_isInv t ht }
  let gS : Equiv.Perm S := (e.symm.trans τ).trans e
  let ρ : Equiv.Perm (Fin (2 * n)) :=
    { toFun := fun x => if hx : x ∈ S then (gS ⟨x, hx⟩).val else x
      invFun := fun x => if hx : x ∈ S then (gS ⟨x, hx⟩).val else x
      left_inv := fun x => by
        by_cases hx : x ∈ S
        · simp only [hx, ↓reduceDIte, (gS ⟨x, hx⟩).prop]
          have hg2 : gS (gS ⟨x, hx⟩) = ⟨x, hx⟩ := by
            simp only [gS, Equiv.trans_apply, Equiv.symm_apply_apply, τ, Equiv.coe_fn_mk,
              inv6_isInv t ht, Equiv.apply_symm_apply]
          exact congrArg Subtype.val hg2
        · simp [hx]
      right_inv := fun x => by
        by_cases hx : x ∈ S
        · simp only [hx, ↓reduceDIte, (gS ⟨x, hx⟩).prop]
          have hg2 : gS (gS ⟨x, hx⟩) = ⟨x, hx⟩ := by
            simp only [gS, Equiv.trans_apply, Equiv.symm_apply_apply, τ, Equiv.coe_fn_mk,
              inv6_isInv t ht, Equiv.apply_symm_apply]
          exact congrArg Subtype.val hg2
        · simp [hx] }
  ⟨ρ, by
    apply Equiv.Perm.ext; intro x
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    exact ρ.left_inv x, by
    intro x hx
    by_contra hnot
    exact Equiv.Perm.mem_support.mp hx (by simp [ρ, hnot])⟩

lemma pushMatch6_apply {n : ℕ} {S : Finset (Fin (2 * n))} {ι : Fin 6 → Fin (2 * n)}
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S)
    (t : Tuple6) (ht : t ∈ inv6List) (i : Fin 6) :
    (pushMatch6 ι hinj himg t ht).val (ι i) = ι (applyT6 t i) := by
  have hiS : ι i ∈ S := himg ▸ Finset.mem_image_of_mem ι (Finset.mem_univ i)
  unfold pushMatch6
  simp only [Equiv.coe_fn_mk, hiS, ↓reduceDIte, Equiv.trans_apply]
  have h1 : (labelEquiv6 ι hinj himg).symm ⟨ι i, hiS⟩ = i :=
    (labelEquiv6 ι hinj himg).symm_apply_apply i
  rw [h1]; rfl

noncomputable def pullT6 {n : ℕ} {S : Finset (Fin (2 * n))} (ι : Fin 6 → Fin (2 * n))
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S)
    (F : MatchOn S) : Tuple6 :=
  mkT6 (fun i => pullMatch6 ι hinj himg F i)

lemma pullT6_mem_inv6List {n : ℕ} {S : Finset (Fin (2 * n))} {ι : Fin 6 → Fin (2 * n)}
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S) (F : MatchOn S) :
    pullT6 ι hinj himg F ∈ inv6List :=
  mkT6_mem_inv6List (pullMatch6_inv hinj himg F)

lemma pullT6_pushMatch6 {n : ℕ} {S : Finset (Fin (2 * n))} {ι : Fin 6 → Fin (2 * n)}
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S)
    (t : Tuple6) (ht : t ∈ inv6List) :
    pullT6 ι hinj himg (pushMatch6 ι hinj himg t ht) = t := by
  conv_rhs => rw [← mkT6_applyT6 t]
  unfold pullT6 mkT6
  have h : ∀ i : Fin 6, pullMatch6 ι hinj himg (pushMatch6 ι hinj himg t ht) i = applyT6 t i := fun i =>
    hinj ((pullMatch6_apply hinj himg _ i).trans (pushMatch6_apply hinj himg t ht i))
  simp [h]

lemma pushMatch6_pullT6 {n : ℕ} {S : Finset (Fin (2 * n))} {ι : Fin 6 → Fin (2 * n)}
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S) (F : MatchOn S) :
    pushMatch6 ι hinj himg (pullT6 ι hinj himg F) (pullT6_mem_inv6List hinj himg F) = F := by
  apply Subtype.ext; apply Equiv.Perm.ext; intro x
  by_cases hx : x ∈ S
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hx)
    rw [pushMatch6_apply, pullT6, applyT6_mkT6, pullMatch6_apply hinj himg F]
  · have h1 : x ∉ (pushMatch6 ι hinj himg (pullT6 ι hinj himg F) (pullT6_mem_inv6List hinj himg F)).val.support :=
      fun h => hx ((pushMatch6 ι hinj himg _ _).prop.2 h)
    have h2 : x ∉ F.val.support := fun h => hx (F.prop.2 h)
    rw [Equiv.Perm.notMem_support.mp h1, Equiv.Perm.notMem_support.mp h2]

lemma ot3T6_pullT6 {n : ℕ} {E : PartialMatch n 3} {ι : Fin 6 → Fin (2 * n)}
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = E.val.support)
    (hE : ∀ i : Fin 6, E.val (ι i) = ι (std3F6 i)) (F : MatchOn E.val.support) :
    ot3T6 (pullT6 ι hinj himg F) = orbitType3 E F := by
  have hcount : ∀ (P : Fin (2 * n) → Prop) [DecidablePred P] (p : Fin 6 → Bool),
      (∀ i : Fin 6, p i = true ↔ P (ι i)) →
      allFin6.countP p = (E.val.support.filter P).card := by
    intro P _ p hp
    have hlist : allFin6.Nodup := by decide
    rw [List.countP_eq_length_filter]
    have hnd : (allFin6.filter p).Nodup := hlist.filter p
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun i _ => ι i) ?_ (fun _ _ _ _ h => hinj h) ?_
    · intro i hi
      rw [List.mem_toFinset, List.mem_filter] at hi
      exact Finset.mem_filter.mpr ⟨himg ▸ Finset.mem_image_of_mem ι (Finset.mem_univ i), (hp i).mp hi.2⟩
    · intro x hx
      obtain ⟨hxS, hPx⟩ := Finset.mem_filter.mp hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hxS)
      exact ⟨i, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨by fin_cases i <;> decide, (hp i).mpr hPx⟩), rfl⟩
  have hf_eq : ∀ i, applyT6 (pullT6 ι hinj himg F) i = pullMatch6 ι hinj himg F i := fun i => by
    unfold pullT6; exact applyT6_mkT6 _ i
  have hk : (allFin6.countP fun x => applyT6 (pullT6 ι hinj himg F) x != x) = F.val.support.card := by
    have h1 := hcount (fun y => F.val y ≠ y) (fun x => applyT6 (pullT6 ι hinj himg F) x != x) (fun i => by
      rw [hf_eq, bne_iff_ne, ← pullMatch6_apply hinj himg F i]; exact hinj.ne_iff.symm)
    rw [h1]; congr 1; ext y; simp only [Finset.mem_filter, Equiv.Perm.mem_support]
    exact ⟨fun h => h.2, fun h => ⟨Equiv.Perm.mem_support.mp (F.prop.2 (Equiv.Perm.mem_support.mpr h)), h⟩⟩
  have hs : (allFin6.countP fun x => applyT6 (pullT6 ι hinj himg F) x == std3F6 x) =
      (E.val.support.filter (fun y => F.val y = E.val y)).card := by
    exact hcount (fun y => F.val y = E.val y) _ (fun i => by
      rw [hf_eq, beq_iff_eq, hE i, ← pullMatch6_apply hinj himg F i]; exact hinj.eq_iff.symm)
  have hq : (allFin6.countP fun x => applyT6 (pullT6 ι hinj himg F) x != x &&
      applyT6 (pullT6 ι hinj himg F) x != std3F6 x &&
      applyT6 (pullT6 ι hinj himg F) (std3F6 (applyT6 (pullT6 ι hinj himg F) x)) == std3F6 x) =
      (E.val.support.filter (fun y => F.val y ≠ y ∧ F.val y ≠ E.val y ∧ F.val (E.val (F.val y)) = E.val y)).card := by
    refine hcount _ _ (fun i => ?_)
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, hf_eq]
    rw [hE i, ← pullMatch6_apply hinj himg F i, hE, ← pullMatch6_apply hinj himg F]
    simp only [hinj.ne_iff, hinj.eq_iff, and_assoc]
  unfold ot3T6 orbitType3
  simp only [hk, hs, hq]

/-- Cardinalities of all 10 `r = 3` orbit classes on `MatchOn E.val.support` (`1,6,8,3,6,12,24,3,12,1`). -/
lemma card_orbitType3 {n : ℕ} (E : PartialMatch n 3) :
    (Finset.univ.filter (fun F : MatchOn E.val.support => orbitType3 E F = 0)).card = 1 ∧
    (Finset.univ.filter (fun F : MatchOn E.val.support => orbitType3 E F = 1)).card = 6 ∧
    (Finset.univ.filter (fun F : MatchOn E.val.support => orbitType3 E F = 2)).card = 8 ∧
    (Finset.univ.filter (fun F : MatchOn E.val.support => orbitType3 E F = 3)).card = 3 ∧
    (Finset.univ.filter (fun F : MatchOn E.val.support => orbitType3 E F = 4)).card = 6 ∧
    (Finset.univ.filter (fun F : MatchOn E.val.support => orbitType3 E F = 5)).card = 12 ∧
    (Finset.univ.filter (fun F : MatchOn E.val.support => orbitType3 E F = 6)).card = 24 ∧
    (Finset.univ.filter (fun F : MatchOn E.val.support => orbitType3 E F = 7)).card = 3 ∧
    (Finset.univ.filter (fun F : MatchOn E.val.support => orbitType3 E F = 8)).card = 12 ∧
    (Finset.univ.filter (fun F : MatchOn E.val.support => orbitType3 E F = 9)).card = 1 := by
  obtain ⟨ι, hinj, himg, hE⟩ := E.exists_six_of_three
  have hbij : ∀ k : Fin 10,
      (Finset.univ.filter (fun F : MatchOn E.val.support => orbitType3 E F = k)).card =
      inv6List.countP (fun t => ot3T6 t == k) := fun k => by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (inv6List_nodup.filter _)]
    refine Finset.card_bij (fun F _ => pullT6 ι hinj himg F) ?_ ?_ ?_
    · intro F hF
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨pullT6_mem_inv6List hinj himg F, beq_iff_eq.mpr ((ot3T6_pullT6 hinj himg hE F).trans (Finset.mem_filter.mp hF).2)⟩
    · intro F1 _ F2 _ heq
      have := congrArg (fun t => if ht : t ∈ inv6List then pushMatch6 ι hinj himg t ht else F1) heq
      simp only [pullT6_mem_inv6List, ↓reduceDIte, pushMatch6_pullT6] at this; exact this
    · intro t ht
      rw [List.mem_toFinset, List.mem_filter] at ht
      refine ⟨pushMatch6 ι hinj himg t ht.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, pullT6_pushMatch6 hinj himg t ht.1⟩
      rw [← ot3T6_pullT6 hinj himg hE, pullT6_pushMatch6]; exact beq_iff_eq.mp ht.2
  simp_rw [hbij]
  exact card_inv6_ot3

/-- **`orbitType3` invariance of `|relFiber|`:** any two pairs `(E₁, F₁)` and `(E₂, F₂)` with
    `E₁, E₂ ⊆ τ₀` and `orbitType3 E₁ F₁ = orbitType3 E₂ F₂` have identical relative fiber sizes. -/
lemma card_relFiber_eq_of_orbitType3 {n : ℕ} (μ : Nat.Partition n) (τ₀ : PM n)
    {E₁ E₂ : PartialMatch n 3} (h₁ : subMatch E₁.val τ₀.val) (h₂ : subMatch E₂.val τ₀.val)
    {F₁ : MatchOn E₁.val.support} {F₂ : MatchOn E₂.val.support}
    (hot : orbitType3 E₁ F₁ = orbitType3 E₂ F₂) :
    (relFiber μ τ₀ E₁.val.support F₁).card = (relFiber μ τ₀ E₂.val.support F₂).card := by
  obtain ⟨ι₁, hinj₁, himg₁, hE₁⟩ := E₁.exists_six_of_three
  obtain ⟨ι₂, hinj₂, himg₂, hE₂⟩ := E₂.exists_six_of_three
  let t₁ := pullT6 ι₁ hinj₁ himg₁ F₁
  let t₂ := pullT6 ι₂ hinj₂ himg₂ F₂
  have ht₁ : t₁ ∈ inv6List := pullT6_mem_inv6List hinj₁ himg₁ F₁
  have ht₂ : t₂ ∈ inv6List := pullT6_mem_inv6List hinj₂ himg₂ F₂
  obtain ⟨π₁, hπ₁, hc₁⟩ := exists_autStd3_to_canon t₁ ht₁
  obtain ⟨π₂, hπ₂, hc₂⟩ := exists_autStd3_to_canon t₂ ht₂
  have hot12 : ot3T6 t₁ = ot3T6 t₂ :=
    (ot3T6_pullT6 hinj₁ himg₁ hE₁ F₁).trans (hot.trans (ot3T6_pullT6 hinj₂ himg₂ hE₂ F₂).symm)
  have hconj : conjT6 π₁ t₁ = conjT6 π₂ t₂ := hc₁.trans (hot12 ▸ hc₂.symm)
  obtain ⟨hπ₁_lr, hπ₁_rl, hπ₁_std⟩ := autStd3_props π₁ hπ₁
  obtain ⟨hπ₂_lr, hπ₂_rl, hπ₂_std⟩ := autStd3_props π₂ hπ₂
  -- Define φ : Fin 6 → Fin 6 as π₂⁻¹ ∘ π₁ (a bijection commuting with std3F6 and conjugating t₁ to t₂!)
  let φ : Fin 6 → Fin 6 := fun i => applyT6 (invAutT6 π₂) (applyT6 π₁ i)
  have hφ_inj : Function.Injective φ := fun a b hab => by
    have h1 := congrArg (applyT6 π₂) hab; dsimp [φ] at h1; rw [hπ₂_rl, hπ₂_rl] at h1
    have h2 := congrArg (applyT6 (invAutT6 π₁)) h1; rwa [hπ₁_lr, hπ₁_lr] at h2
  have hφ_std : ∀ i, φ (std3F6 i) = std3F6 (φ i) := fun i => by
    dsimp [φ]; rw [hπ₁_std]
    have h2 : ∀ y, applyT6 (invAutT6 π₂) (std3F6 y) = std3F6 (applyT6 (invAutT6 π₂) y) := fun y => by
      have := congrArg (applyT6 (invAutT6 π₂)) (hπ₂_std (applyT6 (invAutT6 π₂) y))
      rw [hπ₂_rl, hπ₂_lr] at this; exact this.symm
    exact h2 _
  have hφ_t : ∀ i, φ (applyT6 t₁ i) = applyT6 t₂ (φ i) := fun i => by
    have hc := congrArg (fun u => applyT6 u (applyT6 π₁ i)) hconj
    unfold conjT6 at hc
    rw [applyT6_mkT6, applyT6_mkT6, hπ₁_lr] at hc
    have := congrArg (applyT6 (invAutT6 π₂)) hc
    rw [hπ₂_lr] at this; exact this
  obtain ⟨g, hg⟩ := exists_perm_map_fin ι₁ (fun i => ι₂ (φ i)) hinj₁ (hinj₂.comp hφ_inj)
  have hgS_iff : ∀ x, g x ∈ E₂.val.support ↔ x ∈ E₁.val.support := fun x => by
    rw [← himg₁, ← himg₂]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      let i := applyT6 (invAutT6 π₁) (applyT6 π₂ j)
      have hφi : φ i = j := by dsimp [φ, i]; rw [hπ₁_rl, hπ₂_lr]
      exact ⟨i, g.injective ((hg i).trans (by rw [hφi, hj]))⟩
    · rintro ⟨i, rfl⟩; exact ⟨φ i, (hg i).symm⟩
  have hgE : ∀ x, E₂.val (g x) = g (E₁.val x) := fun x => by
    by_cases hx : x ∈ E₁.val.support
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (himg₁.symm ▸ hx)
      rw [hg i, hE₂, hE₁, hg, hφ_std]
    · have hgx : g x ∉ E₂.val.support := fun h => hx ((hgS_iff x).mp h)
      rw [Equiv.Perm.notMem_support.mp hx, Equiv.Perm.notMem_support.mp hgx]
  have hgF : ∀ x, F₂.val (g x) = g (F₁.val x) := fun x => by
    by_cases hx : x ∈ E₁.val.support
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (himg₁.symm ▸ hx)
      have hF1 : F₁.val (ι₁ i) = ι₁ (applyT6 t₁ i) := by
        dsimp [t₁]; rw [pullT6, applyT6_mkT6, pullMatch6_apply hinj₁ himg₁ F₁]
      have hF2 : F₂.val (ι₂ (φ i)) = ι₂ (applyT6 t₂ (φ i)) := by
        dsimp [t₂]; rw [pullT6, applyT6_mkT6, pullMatch6_apply hinj₂ himg₂ F₂]
      rw [hg i, hF2, hF1, hg, hφ_t]
    · have hnot1 : x ∉ F₁.val.support := fun h => hx (F₁.prop.2 h)
      have hnot2 : g x ∉ F₂.val.support := fun h => hx ((hgS_iff x).mp (F₂.prop.2 h))
      rw [Equiv.Perm.notMem_support.mp hnot1, Equiv.Perm.notMem_support.mp hnot2]
  exact card_relFiber_eq_of_perm_pair μ τ₀ h₁ h₂ g hgE hgF

/-- Partition sum bound `r_1 + 2 r_2 + 3 r_3 ≤ n`. -/
lemma partCount_sum_123_le {n : ℕ} (μ : Nat.Partition n) :
    partCount μ 1 + 2 * partCount μ 2 + 3 * partCount μ 3 ≤ n := by
  have hsum := congrArg Multiset.sum (Multiset.filter_add_not (fun x => x = 1 ∨ x = 2 ∨ x = 3) μ.parts)
  rw [Multiset.sum_add, μ.parts_sum] at hsum
  have h123 : (μ.parts.filter (fun x => x = 1 ∨ x = 2 ∨ x = 3)).sum =
      partCount μ 1 + 2 * partCount μ 2 + 3 * partCount μ 3 := by
    have h1 := congrArg Multiset.sum (Multiset.filter_add_not (· = 1) (μ.parts.filter (fun x => x = 1 ∨ x = 2 ∨ x = 3)))
    rw [Multiset.sum_add, Multiset.filter_filter, Multiset.filter_filter] at h1
    have hf1 : μ.parts.filter (fun a => a = 1 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) = μ.parts.filter (· = 1) :=
      Multiset.filter_congr fun x _ => by omega
    have hf23 : μ.parts.filter (fun a => ¬a = 1 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) = μ.parts.filter (fun x => x = 2 ∨ x = 3) :=
      Multiset.filter_congr fun x _ => by omega
    rw [hf1, hf23] at h1
    have h2 := congrArg Multiset.sum (Multiset.filter_add_not (· = 2) (μ.parts.filter (fun x => x = 2 ∨ x = 3)))
    rw [Multiset.sum_add, Multiset.filter_filter, Multiset.filter_filter] at h2
    have hf2 : μ.parts.filter (fun a => a = 2 ∧ (a = 2 ∨ a = 3)) = μ.parts.filter (· = 2) :=
      Multiset.filter_congr fun x _ => by omega
    have hf3 : μ.parts.filter (fun a => ¬a = 2 ∧ (a = 2 ∨ a = 3)) = μ.parts.filter (· = 3) :=
      Multiset.filter_congr fun x _ => by omega
    rw [hf2, hf3, Multiset.filter_eq', Multiset.filter_eq', Multiset.sum_replicate, Multiset.sum_replicate,
        smul_eq_mul, smul_eq_mul] at h2
    rw [Multiset.filter_eq', Multiset.sum_replicate, smul_eq_mul] at h1
    unfold partCount; omega
  omega

/-- Canonical edge representative `min x (τ₀ x) ∈ edgeSet τ₀` for any vertex `x` and `τ₀ : PM n`. -/
def eOfPM {n : ℕ} (τ₀ : PM n) (x : Fin (2 * n)) : Fin (2 * n) := min x (τ₀.val x)

lemma eOfPM_mem {n : ℕ} (τ₀ : PM n) (x : Fin (2 * n)) : eOfPM τ₀ x ∈ edgeSet τ₀.val := by
  unfold eOfPM
  rcases lt_or_gt_of_ne (τ₀.ne_self x).symm with hlt | hgt
  · rw [min_eq_left (le_of_lt hlt)]; exact Finset.mem_filter.mpr ⟨Equiv.Perm.mem_support.mpr (τ₀.ne_self x), hlt⟩
  · rw [min_eq_right (le_of_lt hgt)]
    exact Finset.mem_filter.mpr ⟨Equiv.Perm.mem_support.mpr (τ₀.ne_self _), by rw [τ₀.apply_apply]; exact hgt⟩

lemma eOfPM_apply {n : ℕ} (τ₀ : PM n) (x : Fin (2 * n)) : eOfPM τ₀ (τ₀.val x) = eOfPM τ₀ x := by
  unfold eOfPM; rw [τ₀.apply_apply, min_comm]

lemma eOfPM_self {n : ℕ} (τ₀ : PM n) {a : Fin (2 * n)} (ha : a ∈ edgeSet τ₀.val) : eOfPM τ₀ a = a := by
  unfold eOfPM; exact min_eq_left (le_of_lt (Finset.mem_filter.mp ha).2)

lemma eOfPM_eq_iff {n : ℕ} (τ₀ : PM n) (x y : Fin (2 * n)) :
    eOfPM τ₀ x = eOfPM τ₀ y ↔ y = x ∨ y = τ₀.val x := by
  unfold eOfPM
  constructor
  · intro h
    rcases min_choice x (τ₀.val x) with h1 | h1 <;> rcases min_choice y (τ₀.val y) with h2 | h2
    · left; exact h2.symm.trans (h.symm.trans h1)
    · right; have := congrArg τ₀.val (h2.symm.trans (h.symm.trans h1)); rwa [τ₀.apply_apply] at this
    · right; exact h2.symm.trans (h.symm.trans h1)
    · left; exact τ₀.val.injective (h2.symm.trans (h.symm.trans h1))
  · rintro (rfl | rfl); rfl; rw [τ₀.apply_apply, min_comm]

lemma mem_support_restrictEdges_iff {n : ℕ} (τ₀ : PM n) {A : Finset (Fin (2 * n))}
    (hA : A ⊆ edgeSet τ₀.val) (z : Fin (2 * n)) :
    z ∈ (restrictEdges τ₀.val τ₀.prop.1 A).support ↔ eOfPM τ₀ z ∈ A := by
  rw [Equiv.Perm.mem_support]; change (if z ∈ A ∨ τ₀.val z ∈ A then τ₀.val z else z) ≠ z ↔ eOfPM τ₀ z ∈ A
  constructor
  · intro hne
    have hcond : z ∈ A ∨ τ₀.val z ∈ A := by by_contra hn; simp only [hn, ↓reduceIte] at hne; exact hne rfl
    rcases hcond with h | h
    · rwa [eOfPM_self τ₀ (hA h)]
    · rw [← eOfPM_apply τ₀ z, eOfPM_self τ₀ (hA h)]; exact h
  · intro hzA
    have hcond : z ∈ A ∨ τ₀.val z ∈ A := by
      unfold eOfPM at hzA
      rcases min_choice z (τ₀.val z) with h | h
      · left; exact h ▸ hzA
      · right; exact h ▸ hzA
    simp only [hcond, ↓reduceIte]; exact τ₀.ne_self z

lemma card_edgeSet_PM {n : ℕ} (τ₀ : PM n) : (edgeSet τ₀.val).card = n := by
  have h := card_edgeSet τ₀.prop.1
  have hs : τ₀.val.support = Finset.univ := by ext x; simp [Equiv.Perm.mem_support, τ₀.ne_self x]
  rw [hs, Finset.card_univ, Fintype.card_fin] at h; omega

lemma card_filter_eOfPM {n : ℕ} (τ₀ : PM n) {B : Finset (Fin (2 * n))} (hB : B ⊆ edgeSet τ₀.val) :
    (Finset.univ.filter (fun z => eOfPM τ₀ z ∈ B)).card = 2 * B.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := eOfPM τ₀) (s := Finset.univ.filter (fun z => eOfPM τ₀ z ∈ B))
      (t := B) (fun z hz => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2)]
  have h2f : ∀ a ∈ B, ((Finset.univ.filter (fun z => eOfPM τ₀ z ∈ B)).filter (fun z => eOfPM τ₀ z = a)).card = 2 := fun a ha => by
    have ha_e := hB ha
    have hset : (Finset.univ.filter (fun z => eOfPM τ₀ z ∈ B)).filter (fun z => eOfPM τ₀ z = a) = {a, τ₀.val a} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hza⟩
        have h' : eOfPM τ₀ a = eOfPM τ₀ z := (eOfPM_self τ₀ ha_e).trans hza.symm
        exact (eOfPM_eq_iff τ₀ a z).mp h'
      · rintro (rfl | rfl)
        · exact ⟨by rwa [eOfPM_self τ₀ ha_e], eOfPM_self τ₀ ha_e⟩
        · exact ⟨by rw [eOfPM_apply, eOfPM_self τ₀ ha_e]; exact ha, by rw [eOfPM_apply, eOfPM_self τ₀ ha_e]⟩
    rw [hset, Finset.card_pair (τ₀.ne_self a).symm]
  rw [Finset.sum_congr rfl h2f, Finset.sum_const, smul_eq_mul, mul_comm]

-- Basic cycle-product identities for `π = τ₀ * σ`:
lemma pmProd_fix_iff {n : ℕ} (τ₀ σ : PM n) (x : Fin (2 * n)) :
    (τ₀.val * σ.val) x = x ↔ σ.val x = τ₀.val x := by
  change τ₀.val (σ.val x) = x ↔ σ.val x = τ₀.val x
  exact ⟨fun h => by have := congrArg τ₀.val h; rwa [τ₀.apply_apply] at this, fun h => by rw [h, τ₀.apply_apply]⟩

lemma pmProd_fix_τ {n : ℕ} (τ₀ σ : PM n) {x : Fin (2 * n)} (h : (τ₀.val * σ.val) x = x) :
    (τ₀.val * σ.val) (τ₀.val x) = τ₀.val x :=
  (pmProd_fix_iff τ₀ σ _).mpr (by rw [τ₀.apply_apply, ← (pmProd_fix_iff τ₀ σ x).mp h, σ.apply_apply])

lemma pmProd_two_iff {n : ℕ} (τ₀ σ : PM n) (x : Fin (2 * n)) :
    (τ₀.val * σ.val) ((τ₀.val * σ.val) x) = x ↔ σ.val (τ₀.val x) = τ₀.val (σ.val x) := by
  constructor
  · intro h
    have h1 : τ₀.val (τ₀.val (σ.val (τ₀.val (σ.val x)))) = τ₀.val x := congrArg τ₀.val h
    rw [τ₀.apply_apply] at h1
    have h2 := congrArg σ.val h1; rw [σ.apply_apply] at h2; exact h2.symm
  · intro h; change τ₀.val (σ.val (τ₀.val (σ.val x))) = x
    rw [← h, σ.apply_apply, τ₀.apply_apply]

lemma pmProd_two_τ {n : ℕ} (τ₀ σ : PM n) {x : Fin (2 * n)}
    (h : (τ₀.val * σ.val) ((τ₀.val * σ.val) x) = x) :
    (τ₀.val * σ.val) ((τ₀.val * σ.val) (τ₀.val x)) = τ₀.val x := by
  rw [pmProd_two_iff, τ₀.apply_apply, (pmProd_two_iff τ₀ σ x).mp h, τ₀.apply_apply]

lemma pmProd_three_iff {n : ℕ} (τ₀ σ : PM n) (x : Fin (2 * n)) :
    (τ₀.val * σ.val) ((τ₀.val * σ.val) ((τ₀.val * σ.val) x)) = x ↔
      σ.val ((τ₀.val * σ.val) x) = τ₀.val (σ.val (τ₀.val x)) := by
  constructor
  · intro h
    have h1 : τ₀.val (τ₀.val (σ.val (τ₀.val (σ.val (τ₀.val (σ.val x)))))) = τ₀.val x := congrArg τ₀.val h
    rw [τ₀.apply_apply] at h1
    have h2 := congrArg σ.val h1; rw [σ.apply_apply] at h2
    have h3 := congrArg τ₀.val h2; rw [τ₀.apply_apply] at h3; exact h3
  · intro h; change τ₀.val (σ.val (τ₀.val (σ.val ((τ₀.val * σ.val) x)))) = x
    rw [h, τ₀.apply_apply, σ.apply_apply, τ₀.apply_apply]

-- Edge/vertex subsets for `τ₀, σ : PM n`:
def fixEdgeSet {n : ℕ} (τ₀ σ : PM n) : Finset (Fin (2 * n)) :=
  (edgeSet τ₀.val).filter (fun x => (τ₀.val * σ.val) x = x)

def nonFixEdgeSet {n : ℕ} (τ₀ σ : PM n) : Finset (Fin (2 * n)) :=
  edgeSet τ₀.val \ fixEdgeSet τ₀ σ

def pmV2 {n : ℕ} (τ₀ σ : PM n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun x => (τ₀.val * σ.val) x ≠ x ∧ (τ₀.val * σ.val) ((τ₀.val * σ.val) x) = x)

def pmV3c {n : ℕ} (τ₀ σ : PM n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun x => (τ₀.val * σ.val) x ≠ x ∧ (τ₀.val * σ.val) ((τ₀.val * σ.val) x) ≠ x ∧
    (τ₀.val * σ.val) ((τ₀.val * σ.val) ((τ₀.val * σ.val) x)) = x)

def pmVge4 {n : ℕ} (τ₀ σ : PM n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun x => (τ₀.val * σ.val) x ≠ x ∧ (τ₀.val * σ.val) ((τ₀.val * σ.val) x) ≠ x ∧
    (τ₀.val * σ.val) ((τ₀.val * σ.val) ((τ₀.val * σ.val) x)) ≠ x)

def c4Pairs {n : ℕ} (τ₀ σ : PM n) : Finset (Finset (Fin (2 * n))) :=
  (pmV2 τ₀ σ).image (fun x => {eOfPM τ₀ x, eOfPM τ₀ (σ.val x)})

def linkPairs {n : ℕ} (τ₀ σ : PM n) : Finset (Finset (Fin (2 * n))) :=
  (pmV3c τ₀ σ ∪ pmVge4 τ₀ σ).image (fun x => {eOfPM τ₀ x, eOfPM τ₀ (σ.val x)})

lemma eOfPM_mem_fixEdgeSet_iff {n : ℕ} (τ₀ σ : PM n) (x : Fin (2 * n)) :
    eOfPM τ₀ x ∈ fixEdgeSet τ₀ σ ↔ (τ₀.val * σ.val) x = x := by
  simp only [fixEdgeSet, Finset.mem_filter, eOfPM_mem τ₀ x, true_and]
  unfold eOfPM
  rcases min_choice x (τ₀.val x) with h | h
  · rw [h]
  · rw [h]; exact ⟨fun h1 => by have := pmProd_fix_τ τ₀ σ h1; rwa [τ₀.apply_apply] at this, pmProd_fix_τ τ₀ σ⟩

lemma eOfPM_σ_of_fix {n : ℕ} (τ₀ σ : PM n) {x : Fin (2 * n)} (hx : eOfPM τ₀ x ∈ fixEdgeSet τ₀ σ) :
    eOfPM τ₀ (σ.val x) = eOfPM τ₀ x := by
  rw [(pmProd_fix_iff τ₀ σ x).mp ((eOfPM_mem_fixEdgeSet_iff τ₀ σ x).mp hx), eOfPM_apply]

lemma card_fixEdgeSet {n : ℕ} (μ : Nat.Partition n) {τ₀ σ : PM n} (hrel : pmRel μ τ₀ σ) :
    (fixEdgeSet τ₀ σ).card = partCount μ 1 := by
  have hV1 : (Finset.univ.filter (fun z : Fin (2 * n) => (τ₀.val * σ.val) z = z)).card = 2 * partCount μ 1 :=
    card_fix_pmRel μ hrel
  have hset : Finset.univ.filter (fun z : Fin (2 * n) => (τ₀.val * σ.val) z = z) =
      Finset.univ.filter (fun z => eOfPM τ₀ z ∈ fixEdgeSet τ₀ σ) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, eOfPM_mem_fixEdgeSet_iff]
  rw [hset, card_filter_eOfPM τ₀ (show fixEdgeSet τ₀ σ ⊆ edgeSet τ₀.val from Finset.filter_subset _ _)] at hV1; omega

lemma card_nonFixEdgeSet {n : ℕ} (μ : Nat.Partition n) {τ₀ σ : PM n} (hrel : pmRel μ τ₀ σ) :
    (nonFixEdgeSet τ₀ σ).card = n - partCount μ 1 := by
  unfold nonFixEdgeSet
  rw [Finset.card_sdiff_of_subset (show fixEdgeSet τ₀ σ ⊆ edgeSet τ₀.val from Finset.filter_subset _ _),
      card_edgeSet_PM, card_fixEdgeSet μ hrel]

lemma card_pmVge4 {n : ℕ} (μ : Nat.Partition n) {τ₀ σ : PM n} (hrel : pmRel μ τ₀ σ) :
    (pmVge4 τ₀ σ).card = 2 * (n - partCount μ 1 - 2 * partCount μ 2 - 3 * partCount μ 3) := by
  let V1 := Finset.univ.filter (fun x : Fin (2 * n) => (τ₀.val * σ.val) x = x)
  have hV1 : V1.card = 2 * partCount μ 1 := card_fix_pmRel μ hrel
  have hV2 : (pmV2 τ₀ σ).card = 4 * partCount μ 2 := card_twoCycle_pmRel μ hrel
  have hV3c : (pmV3c τ₀ σ).card = 6 * partCount μ 3 := card_threeCycle_pmRel μ hrel
  have hun : Finset.univ = V1 ∪ (pmV2 τ₀ σ ∪ (pmV3c τ₀ σ ∪ pmVge4 τ₀ σ)) := by
    ext x; simp only [V1, pmV2, pmV3c, pmVge4, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    by_cases h1 : (τ₀.val * σ.val) x = x; · exact Or.inl h1
    · by_cases h2 : (τ₀.val * σ.val) ((τ₀.val * σ.val) x) = x; · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · by_cases h3 : (τ₀.val * σ.val) ((τ₀.val * σ.val) ((τ₀.val * σ.val) x)) = x
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
  have hd1 : Disjoint V1 (pmV2 τ₀ σ ∪ (pmV3c τ₀ σ ∪ pmVge4 τ₀ σ)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2; simp only [Finset.mem_union, pmV2, pmV3c, pmVge4, Finset.mem_filter] at hx2
    rcases hx2 with h | h | h; exact h.2.1 h1; exact h.2.1 h1; exact h.2.1 h1
  have hd2 : Disjoint (pmV2 τ₀ σ) (pmV3c τ₀ σ ∪ pmVge4 τ₀ σ) := by
    rw [Finset.disjoint_left]; intro x hx2 hx3
    have h2 := (Finset.mem_filter.mp hx2).2.2; simp only [Finset.mem_union, pmV3c, pmVge4, Finset.mem_filter] at hx3
    rcases hx3 with h | h; exact h.2.2.1 h2; exact h.2.2.1 h2
  have hd3 : Disjoint (pmV3c τ₀ σ) (pmVge4 τ₀ σ) := by
    rw [Finset.disjoint_left]; intro x hx3 hx4
    exact (Finset.mem_filter.mp hx4).2.2.2 (Finset.mem_filter.mp hx3).2.2.2
  have htot : 2 * n = V1.card + ((pmV2 τ₀ σ).card + ((pmV3c τ₀ σ).card + (pmVge4 τ₀ σ).card)) := by
    conv_lhs => rw [← Fintype.card_fin (2 * n), ← Finset.card_univ, hun,
      Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd3]
  have hle := partCount_sum_123_le μ; omega

lemma c4Pairs_props {n : ℕ} (τ₀ σ : PM n) {P : Finset (Fin (2 * n))} (hP : P ∈ c4Pairs τ₀ σ) :
    P ⊆ nonFixEdgeSet τ₀ σ ∧ P.card = 2 ∧
      ∀ z, eOfPM τ₀ z ∈ P → z ∈ pmV2 τ₀ σ ∧ eOfPM τ₀ (σ.val z) ∈ P := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
  have hne : eOfPM τ₀ x ≠ eOfPM τ₀ (σ.val x) := fun heq => by
    rcases (eOfPM_eq_iff τ₀ x (σ.val x)).mp heq with h | h
    · exact σ.ne_self x h
    · exact h1 ((pmProd_fix_iff τ₀ σ x).mpr h)
  have hσ_mem : σ.val x ∈ pmV2 τ₀ σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun hp => h1 (by have hst := (pmProd_fix_iff τ₀ σ _).mp hp; rw [σ.apply_apply] at hst
                     have hst2 := congrArg τ₀.val hst; rw [τ₀.apply_apply] at hst2
                     exact (pmProd_fix_iff τ₀ σ x).mpr hst2.symm),
    by rw [pmProd_two_iff, σ.apply_apply, ← (pmProd_two_iff τ₀ σ x).mp h2, σ.apply_apply]⟩
  have hsubNF : ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset (Fin (2 * n))) ⊆ nonFixEdgeSet τ₀ σ := fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨eOfPM_mem τ₀ x, fun hf => h1 ((eOfPM_mem_fixEdgeSet_iff τ₀ σ x).mp hf)⟩
    · exact Finset.mem_sdiff.mpr ⟨eOfPM_mem τ₀ _, fun hf => (Finset.mem_filter.mp hσ_mem).2.1 ((eOfPM_mem_fixEdgeSet_iff τ₀ σ _).mp hf)⟩
  refine ⟨hsubNF, Finset.card_pair hne, fun z hz => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with hz | hz
  · rcases (eOfPM_eq_iff τ₀ x z).mp hz.symm with rfl | rfl
    · exact ⟨hx, by simp⟩
    · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hp => h1 (by have := pmProd_fix_τ τ₀ σ hp; rwa [τ₀.apply_apply] at this), pmProd_two_τ τ₀ σ h2⟩,
        by rw [(pmProd_two_iff τ₀ σ x).mp h2, eOfPM_apply]; simp⟩
  · rcases (eOfPM_eq_iff τ₀ (σ.val x) z).mp hz.symm with rfl | rfl
    · exact ⟨hσ_mem, by rw [σ.apply_apply]; simp⟩
    · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hp => (Finset.mem_filter.mp hσ_mem).2.1 (by have := pmProd_fix_τ τ₀ σ hp; rwa [τ₀.apply_apply] at this),
        pmProd_two_τ τ₀ σ (Finset.mem_filter.mp hσ_mem).2.2⟩,
        by have := congrArg τ₀.val h2; simp only [Equiv.Perm.mul_apply, τ₀.apply_apply] at this
           rw [this, eOfPM_apply]; simp⟩

lemma card_c4Pairs {n : ℕ} (μ : Nat.Partition n) {τ₀ σ : PM n} (hrel : pmRel μ τ₀ σ) :
    (c4Pairs τ₀ σ).card = partCount μ 2 := by
  have hV2 : (pmV2 τ₀ σ).card = 4 * partCount μ 2 := card_twoCycle_pmRel μ hrel
  have h4 : (pmV2 τ₀ σ).card = 4 * (c4Pairs τ₀ σ).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset (Fin (2 * n))))
        (s := pmV2 τ₀ σ) (t := c4Pairs τ₀ σ)
        (fun x hx => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx)))]
    have h4f : ∀ P ∈ c4Pairs τ₀ σ, ((pmV2 τ₀ σ).filter (fun x => ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset _) = P)).card = 4 := fun P hP => by
      obtain ⟨hsub, hP2, hPin⟩ := c4Pairs_props τ₀ σ hP
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hP2
      have ha_mem := (Finset.mem_sdiff.mp (hsub (show a ∈ ({a, b} : Finset _) by simp))).1
      have hb_mem := (Finset.mem_sdiff.mp (hsub (show b ∈ ({a, b} : Finset _) by simp))).1
      have ha_ne_τb : a ≠ τ₀.val b := fun h => by
        have := (eOfPM_eq_iff τ₀ a b).mpr (Or.inr (by have := congrArg τ₀.val h; rw [τ₀.apply_apply] at this; exact this.symm))
        rw [eOfPM_self τ₀ ha_mem, eOfPM_self τ₀ hb_mem] at this; exact hab this
      have hτa_ne_b : τ₀.val a ≠ b := fun h => ha_ne_τb (by have := congrArg τ₀.val h; rwa [τ₀.apply_apply] at this)
      have hτa_ne_τb : τ₀.val a ≠ τ₀.val b := fun h => hab (τ₀.val.injective h)
      have hset : (pmV2 τ₀ σ).filter (fun x => ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset _) = {a, b}) = {a, τ₀.val a, b, τ₀.val b} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, heq⟩
          have hxP : eOfPM τ₀ x ∈ ({a, b} : Finset _) := heq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
          rcases hxP with h | h
          · rcases (eOfPM_eq_iff τ₀ a x).mp (by rw [eOfPM_self τ₀ ha_mem]; exact h.symm) with rfl | rfl <;> simp
          · rcases (eOfPM_eq_iff τ₀ b x).mp (by rw [eOfPM_self τ₀ hb_mem]; exact h.symm) with rfl | rfl <;> simp
        · intro hx
          have hxP : eOfPM τ₀ x ∈ ({a, b} : Finset _) := by
            rcases hx with rfl | rfl | rfl | rfl <;> simp [eOfPM_apply, eOfPM_self τ₀ ha_mem, eOfPM_self τ₀ hb_mem]
          obtain ⟨hxV, hσP⟩ := hPin x hxP
          refine ⟨hxV, Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl; exact hxP; exact hσP
          · rw [Finset.card_pair hab, Finset.card_pair]
            intro h; rcases (eOfPM_eq_iff τ₀ x (σ.val x)).mp h with h' | h'
            · exact σ.ne_self x h'
            · exact (Finset.mem_filter.mp hxV).2.1 ((pmProd_fix_iff τ₀ σ x).mpr h')
      rw [hset,
          Finset.card_insert_of_notMem (by simp [(τ₀.ne_self a).symm, hab, ha_ne_τb]),
          Finset.card_insert_of_notMem (by simp [hτa_ne_b, hτa_ne_τb]),
          Finset.card_pair (τ₀.ne_self b).symm]
    rw [Finset.sum_congr rfl h4f, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

lemma linkPairs_props {n : ℕ} (τ₀ σ : PM n) {P : Finset (Fin (2 * n))} (hP : P ∈ linkPairs τ₀ σ) :
    P ⊆ nonFixEdgeSet τ₀ σ ∧ P.card = 2 ∧
      (Finset.univ.filter (fun z => eOfPM τ₀ z ∈ P ∧ eOfPM τ₀ (σ.val z) ∈ P)).card = 2 ∧
      ((pmV2 τ₀ σ).filter (fun z => eOfPM τ₀ z ∈ P ∧ eOfPM τ₀ (σ.val z) ∈ P)) = ∅ := by
  have hVge3_iff : ∀ x, x ∈ pmV3c τ₀ σ ∪ pmVge4 τ₀ σ ↔
      (τ₀.val * σ.val) x ≠ x ∧ (τ₀.val * σ.val) ((τ₀.val * σ.val) x) ≠ x := fun x => by
    simp only [pmV3c, pmVge4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨h1, h2⟩ := (hVge3_iff x).mp hx
  have hne : eOfPM τ₀ x ≠ eOfPM τ₀ (σ.val x) := fun heq => by
    rcases (eOfPM_eq_iff τ₀ x (σ.val x)).mp heq with h | h
    · exact σ.ne_self x h
    · exact h1 ((pmProd_fix_iff τ₀ σ x).mpr h)
  have hσ_v : σ.val x ∈ pmV3c τ₀ σ ∪ pmVge4 τ₀ σ := (hVge3_iff _).mpr
    ⟨fun hp => h1 (by have h := (pmProd_fix_iff τ₀ σ _).mp hp; rw [σ.apply_apply] at h
                      have h' := congrArg τ₀.val h; rw [τ₀.apply_apply] at h'
                      exact (pmProd_fix_iff τ₀ σ x).mpr h'.symm),
     fun hp => h2 (by rw [pmProd_two_iff] at hp ⊢; rw [σ.apply_apply] at hp
                      have := congrArg σ.val hp; rw [σ.apply_apply] at this; exact this.symm)⟩
  have hsubNF : ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset _) ⊆ nonFixEdgeSet τ₀ σ := fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨eOfPM_mem τ₀ x, fun hf => h1 ((eOfPM_mem_fixEdgeSet_iff τ₀ σ x).mp hf)⟩
    · exact Finset.mem_sdiff.mpr ⟨eOfPM_mem τ₀ _, fun hf => ((hVge3_iff _).mp hσ_v).1 ((eOfPM_mem_fixEdgeSet_iff τ₀ σ _).mp hf)⟩
  have hact : Finset.univ.filter (fun z => eOfPM τ₀ z ∈ ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset _) ∧
      eOfPM τ₀ (σ.val z) ∈ ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset _)) = {x, σ.val x} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, hσz⟩
      rcases hz with h | h
      · rcases (eOfPM_eq_iff τ₀ x z).mp h.symm with rfl | rfl
        · left; rfl
        · exfalso; rcases hσz with h' | h'
          · rcases (eOfPM_eq_iff τ₀ x (σ.val (τ₀.val x))).mp h'.symm with he | he
            · exact h1 ((pmProd_fix_iff τ₀ σ x).mpr (by have := congrArg σ.val he; rw [σ.apply_apply] at this; exact this.symm))
            · exact σ.ne_self _ he
          · rcases (eOfPM_eq_iff τ₀ (σ.val x) (σ.val (τ₀.val x))).mp h'.symm with he | he
            · exact τ₀.ne_self x (σ.val.injective he)
            · exact h2 ((pmProd_two_iff τ₀ σ x).mpr he)
      · rcases (eOfPM_eq_iff τ₀ (σ.val x) z).mp h.symm with rfl | rfl
        · right; rfl
        · exfalso; rcases hσz with h' | h'
          · rcases (eOfPM_eq_iff τ₀ x (σ.val (τ₀.val (σ.val x)))).mp h'.symm with he | he
            · exact τ₀.ne_self (σ.val x) (by have := congrArg σ.val he; rwa [σ.apply_apply] at this)
            · exact h2 (by change τ₀.val (σ.val (τ₀.val (σ.val x))) = x; rw [he, τ₀.apply_apply])
          · rcases (eOfPM_eq_iff τ₀ (σ.val x) (σ.val (τ₀.val (σ.val x)))).mp h'.symm with he | he
            · exact h1 (by change τ₀.val (σ.val x) = x; exact σ.val.injective he)
            · exact σ.ne_self _ he
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Or.inr rfl⟩
      · rw [σ.apply_apply]; exact ⟨Or.inr rfl, Or.inl rfl⟩
  have hv2_em : (pmV2 τ₀ σ).filter (fun z => eOfPM τ₀ z ∈ ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset _) ∧
      eOfPM τ₀ (σ.val z) ∈ ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset _)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
    have hzin : z ∈ ({x, σ.val x} : Finset _) := hact ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
    have hz2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzin
    rcases hzin with rfl | rfl; exact h2 hz2; exact ((hVge3_iff _).mp hσ_v).2 hz2
  exact ⟨hsubNF, Finset.card_pair hne, by rw [hact, Finset.card_pair (σ.ne_self x).symm], hv2_em⟩

lemma card_linkPairs {n : ℕ} (μ : Nat.Partition n) {τ₀ σ : PM n} (hrel : pmRel μ τ₀ σ) :
    (linkPairs τ₀ σ).card = n - partCount μ 1 - 2 * partCount μ 2 := by
  let Vge3 := pmV3c τ₀ σ ∪ pmVge4 τ₀ σ
  have hVge3_card : Vge3.card = 2 * (n - partCount μ 1 - 2 * partCount μ 2) := by
    have hd : Disjoint (pmV3c τ₀ σ) (pmVge4 τ₀ σ) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2.2
    have hV3c : (pmV3c τ₀ σ).card = 6 * partCount μ 3 := card_threeCycle_pmRel μ hrel
    rw [Finset.card_union_of_disjoint hd, hV3c, card_pmVge4 μ hrel]
    have hle := partCount_sum_123_le μ; omega
  have hVge3_iff : ∀ x, x ∈ Vge3 ↔ (τ₀.val * σ.val) x ≠ x ∧ (τ₀.val * σ.val) ((τ₀.val * σ.val) x) ≠ x := fun x => by
    simp only [Vge3, pmV3c, pmVge4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have h2 : Vge3.card = 2 * (linkPairs τ₀ σ).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset (Fin (2 * n))))
        (s := Vge3) (t := linkPairs τ₀ σ)
        (fun x hx => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx)))]
    have h2f : ∀ P ∈ linkPairs τ₀ σ, (Vge3.filter (fun x => ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset _) = P)).card = 2 := fun P hP => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨_, _, hact2, _⟩ := linkPairs_props τ₀ σ hP
      have h12 := (hVge3_iff x).mp hx
      have hσx_v : σ.val x ∈ Vge3 := (hVge3_iff _).mpr
        ⟨fun hp => h12.1 (by have h := (pmProd_fix_iff τ₀ σ _).mp hp; rw [σ.apply_apply] at h
                             have h' := congrArg τ₀.val h; rw [τ₀.apply_apply] at h'
                             exact (pmProd_fix_iff τ₀ σ x).mpr h'.symm),
         fun hp => h12.2 (by rw [pmProd_two_iff] at hp ⊢; rw [σ.apply_apply] at hp
                             have := congrArg σ.val hp; rw [σ.apply_apply] at this; exact this.symm)⟩
      have hset : Vge3.filter (fun z => ({eOfPM τ₀ z, eOfPM τ₀ (σ.val z)} : Finset _) = {eOfPM τ₀ x, eOfPM τ₀ (σ.val x)}) = {x, σ.val x} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, heq⟩
          have hza : eOfPM τ₀ z ∈ ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset _) := heq ▸ by simp
          have hσa : eOfPM τ₀ (σ.val z) ∈ ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset _) := heq ▸ by simp
          have h2s : (Finset.univ.filter (fun w => eOfPM τ₀ w ∈ ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset _) ∧
              eOfPM τ₀ (σ.val w) ∈ ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset _))) = {x, σ.val x} := by
            refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hact2, Finset.card_pair (σ.ne_self x).symm])).symm
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by rw [σ.apply_apply]; simp⟩
          have hz_in : z ∈ Finset.univ.filter (fun w => eOfPM τ₀ w ∈ ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset _) ∧
              eOfPM τ₀ (σ.val w) ∈ ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset _)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, hza, hσa⟩
          rw [h2s] at hz_in
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hz_in
        · rintro (rfl | rfl)
          · exact ⟨hx, rfl⟩
          · exact ⟨hσx_v, by rw [σ.apply_apply, Finset.pair_comm]⟩
      rw [hset, Finset.card_pair (σ.ne_self x).symm]
    rw [Finset.sum_congr rfl h2f, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Construct the 3-edge submatching of `τ₀` determined by `A ∈ (edgeSet τ₀.val).powersetCard 3`. -/
noncomputable def mkE3 {n : ℕ} (τ₀ : PM n) (A : Finset (Fin (2 * n)))
    (hA : A ∈ (edgeSet τ₀.val).powersetCard 3) : PartialMatch n 3 :=
  ⟨restrictEdges τ₀.val τ₀.prop.1 A, restrictEdges_involution τ₀.prop.1 A, by
    rw [← card_edgeSet (restrictEdges_involution τ₀.prop.1 A),
        edgeSet_restrictEdges τ₀.prop.1 (Finset.mem_powersetCard.mp hA).1, (Finset.mem_powersetCard.mp hA).2]⟩

noncomputable def ot3OfA {n : ℕ} (τ₀ σ : PM n) (A : {A // A ∈ (edgeSet τ₀.val).powersetCard 3}) : Fin 10 :=
  let E' := mkE3 τ₀ A.1 A.2
  orbitType3 E' (restrictToSet E'.val.support σ)

lemma card_subM3_eq_powersetCard {n : ℕ} (τ₀ σ : PM n) (t : Fin 10) :
    ((Finset.univ.filter (fun E' : PartialMatch n 3 => subMatch E'.val τ₀.val)).filter
      (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = t)).card =
    (((edgeSet τ₀.val).powersetCard 3).attach.filter (fun A => ot3OfA τ₀ σ A = t)).card := by
  refine Finset.card_bij (fun E' hE' => ⟨edgeSet E'.val, Finset.mem_powersetCard.mpr
    ⟨edgeSet_subset_of_subMatch (Finset.mem_filter.mp (Finset.mem_filter.mp hE').1).2,
     by rw [edgeSet_card_eq_div_two E'.prop.1, E'.prop.2]⟩⟩) ?_ ?_ ?_
  · intro E' hE'
    have hsub := (Finset.mem_filter.mp (Finset.mem_filter.mp hE').1).2
    have hot := (Finset.mem_filter.mp hE').2
    refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
    unfold ot3OfA
    have hmk_eq : mkE3 τ₀ (edgeSet E'.val) (Finset.mem_powersetCard.mpr
        ⟨edgeSet_subset_of_subMatch hsub, by rw [edgeSet_card_eq_div_two E'.prop.1, E'.prop.2]⟩) = E' :=
      Subtype.ext (restrictEdges_edgeSet_eq E'.prop.1 τ₀.prop.1 hsub)
    dsimp only; rwa [hmk_eq]
  · intro E1 h1 E2 h2 heq
    have h1s := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have h2s := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    have heq' : edgeSet E1.val = edgeSet E2.val := congrArg Subtype.val heq
    apply Subtype.ext
    rw [← restrictEdges_edgeSet_eq E1.prop.1 τ₀.prop.1 h1s,
        ← restrictEdges_edgeSet_eq E2.prop.1 τ₀.prop.1 h2s, heq']
  · intro A hA
    refine ⟨mkE3 τ₀ A.1 A.2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      restrictEdges_subMatch τ₀.prop.1 A.1⟩, (Finset.mem_filter.mp hA).2⟩, Subtype.ext ?_⟩
    exact edgeSet_restrictEdges τ₀.prop.1 (Finset.mem_powersetCard.mp A.2).1

/-- Explicit `(k, s, q)` set formulas for `mkE3 τ₀ A hA`. -/
lemma hksq_mkE3 {n : ℕ} (τ₀ σ : PM n) {A : Finset (Fin (2 * n))}
    (hA : A ∈ (edgeSet τ₀.val).powersetCard 3) :
    let E' := mkE3 τ₀ A hA
    let F' := restrictToSet E'.val.support σ
    F'.val.support = Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A ∧ eOfPM τ₀ (σ.val z) ∈ A) ∧
    E'.val.support.filter (fun z => F'.val z = E'.val z) = Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A ∩ fixEdgeSet τ₀ σ) ∧
    E'.val.support.filter (fun z => F'.val z ≠ z ∧ F'.val z ≠ E'.val z ∧ F'.val (E'.val (F'.val z)) = E'.val z) =
      (pmV2 τ₀ σ).filter (fun z => eOfPM τ₀ z ∈ A ∧ eOfPM τ₀ (σ.val z) ∈ A) := by
  intro E' F'
  have hAsub : A ⊆ edgeSet τ₀.val := (Finset.mem_powersetCard.mp hA).1
  have hEsub : subMatch E'.val τ₀.val := restrictEdges_subMatch τ₀.prop.1 A
  have hEsupp : ∀ z, z ∈ E'.val.support ↔ eOfPM τ₀ z ∈ A := mem_support_restrictEdges_iff τ₀ hAsub
  have hFsupp : F'.val.support = Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A ∧ eOfPM τ₀ (σ.val z) ∈ A) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_support,
      F', restrictToSet_apply, hEsupp]
    by_cases hc : eOfPM τ₀ z ∈ A ∧ eOfPM τ₀ (σ.val z) ∈ A
    · simp [hc, σ.ne_self z]
    · simp [hc]
  have hSset : E'.val.support.filter (fun z => F'.val z = E'.val z) =
      Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A ∩ fixEdgeSet τ₀ σ) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, hEsupp]
    constructor
    · rintro ⟨hzA, hFE⟩
      rw [← hEsub z ((hEsupp z).mpr hzA)] at hFE
      have hσz : eOfPM τ₀ (σ.val z) ∈ A := by
        by_contra hn
        have h1 : F'.val z = z := by simp [F', restrictToSet_apply, hEsupp, hn]
        exact τ₀.ne_self z (h1.symm.trans hFE).symm
      have hσeq : σ.val z = τ₀.val z := by
        have : F'.val z = σ.val z := by simp [F', restrictToSet_apply, hEsupp, hzA, hσz]
        exact this.symm.trans hFE
      exact ⟨hzA, (eOfPM_mem_fixEdgeSet_iff τ₀ σ z).mpr ((pmProd_fix_iff τ₀ σ z).mpr hσeq)⟩
    · rintro ⟨hzA, hzF⟩
      have hσeq := (pmProd_fix_iff τ₀ σ z).mp ((eOfPM_mem_fixEdgeSet_iff τ₀ σ z).mp hzF)
      have hσA : eOfPM τ₀ (σ.val z) ∈ A := by rw [hσeq, eOfPM_apply]; exact hzA
      refine ⟨hzA, ?_⟩
      rw [← hEsub z ((hEsupp z).mpr hzA)]
      simp only [F', restrictToSet_apply, hEsupp, hzA, hσA, and_self, ↓reduceIte]
      exact hσeq
  have hQset : E'.val.support.filter (fun z => F'.val z ≠ z ∧ F'.val z ≠ E'.val z ∧ F'.val (E'.val (F'.val z)) = E'.val z) =
      (pmV2 τ₀ σ).filter (fun z => eOfPM τ₀ z ∈ A ∧ eOfPM τ₀ (σ.val z) ∈ A) := by
    ext z; simp only [pmV2, Finset.mem_filter, Finset.mem_univ, true_and, hEsupp]
    constructor
    · rintro ⟨hzA, h1, h2, h3⟩
      have hσA : eOfPM τ₀ (σ.val z) ∈ A := by
        by_contra hn; exact h1 (by simp [F', restrictToSet_apply, hEsupp, hn])
      have hFz : F'.val z = σ.val z := by simp [F', restrictToSet_apply, hEsupp, hzA, hσA]
      have hEz : E'.val z = τ₀.val z := (hEsub z ((hEsupp z).mpr hzA)).symm
      have hEFz : E'.val (F'.val z) = τ₀.val (σ.val z) := by
        rw [hFz]; exact (hEsub _ ((hEsupp _).mpr hσA)).symm
      have hne1 : (τ₀.val * σ.val) z ≠ z := fun hp => h2 (hFz.trans (((pmProd_fix_iff τ₀ σ z).mp hp).trans hEz.symm))
      rw [hEFz, hEz] at h3
      have hστA : eOfPM τ₀ (σ.val (τ₀.val (σ.val z))) ∈ A := by
        by_contra hn
        have hfx : F'.val (τ₀.val (σ.val z)) = τ₀.val (σ.val z) := by
          simp [F', restrictToSet_apply, hEsupp, hn]
        exact σ.ne_self z (τ₀.val.injective (hfx.symm.trans h3))
      have hFπ : F'.val (τ₀.val (σ.val z)) = σ.val (τ₀.val (σ.val z)) := by
        simp [F', restrictToSet_apply, hEsupp, eOfPM_apply, hσA, hστA]
      rw [hFπ] at h3
      have hπ2' : (τ₀.val * σ.val) ((τ₀.val * σ.val) z) = z := by
        change τ₀.val (σ.val (τ₀.val (σ.val z))) = z; rw [h3, τ₀.apply_apply]
      exact ⟨⟨hne1, hπ2'⟩, hzA, hσA⟩
    · rintro ⟨⟨hne1, hπ2⟩, hzA, hσA⟩
      have hFz : F'.val z = σ.val z := by simp [F', restrictToSet_apply, hEsupp, hzA, hσA]
      have hEz : E'.val z = τ₀.val z := (hEsub z ((hEsupp z).mpr hzA)).symm
      have hEFz : E'.val (F'.val z) = τ₀.val (σ.val z) := by
        rw [hFz]; exact (hEsub _ ((hEsupp _).mpr hσA)).symm
      have hστ : σ.val (τ₀.val (σ.val z)) = τ₀.val z := by
        have := congrArg τ₀.val hπ2; simpa [Equiv.Perm.mul_apply, τ₀.apply_apply] using this
      have hFπ : F'.val (τ₀.val (σ.val z)) = τ₀.val z := by
        simp [F', restrictToSet_apply, hEsupp, eOfPM_apply, hσA, hστ, hzA]
      refine ⟨hzA, hFz ▸ σ.ne_self z, ?_, by rw [hEFz, hEz, hFπ]⟩
      rw [hFz, hEz]; exact fun h => hne1 ((pmProd_fix_iff τ₀ σ z).mpr h)
  exact ⟨hFsupp, hSset, hQset⟩

/-- Count 0 (`T3a`): `A ⊆ fixEdgeSet τ₀ σ`, card `choose r_1 3`. -/
lemma card_subM3_0 {n : ℕ} (μ : Nat.Partition n) {τ₀ σ : PM n} (hrel : pmRel μ τ₀ σ) :
    ((Finset.univ.filter (fun E' : PartialMatch n 3 => subMatch E'.val τ₀.val)).filter
      (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = 0)).card = Nat.choose (partCount μ 1) 3 := by
  rw [card_subM3_eq_powersetCard, ← card_fixEdgeSet μ hrel, ← Finset.card_powersetCard 3 (fixEdgeSet τ₀ σ)]
  refine Finset.card_bij (fun A _ => A.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro A hA
    have hot := (Finset.mem_filter.mp hA).2
    obtain ⟨_, hFs, _⟩ := hksq_mkE3 τ₀ σ A.2
    have hs3 : (A.1 ∩ fixEdgeSet τ₀ σ).card = 3 := by
      have hs' : ((mkE3 τ₀ A.1 A.2).val.support.filter
          (fun z => (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).val z = (mkE3 τ₀ A.1 A.2).val z)).card =
          2 * (A.1 ∩ fixEdgeSet τ₀ σ).card := by
        rw [hFs, card_filter_eOfPM τ₀ (Finset.inter_subset_left.trans (Finset.mem_powersetCard.mp A.2).1)]
      unfold ot3OfA orbitType3 at hot; dsimp only at hot; rw [hs'] at hot
      split_ifs at hot <;> omega
    have hsub : A.1 ⊆ fixEdgeSet τ₀ σ := by
      have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [(Finset.mem_powersetCard.mp A.2).2, hs3])
      exact heq ▸ Finset.inter_subset_right
    exact Finset.mem_powersetCard.mpr ⟨hsub, (Finset.mem_powersetCard.mp A.2).2⟩
  · intro A hA
    obtain ⟨hAF, hA3⟩ := Finset.mem_powersetCard.mp hA
    have hA_in : A ∈ (edgeSet τ₀.val).powersetCard 3 := Finset.mem_powersetCard.mpr ⟨hAF.trans (Finset.filter_subset _ _), hA3⟩
    refine ⟨⟨A, hA_in⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
    obtain ⟨hFk, hFs, _⟩ := hksq_mkE3 τ₀ σ hA_in
    have hinter : A ∩ fixEdgeSet τ₀ σ = A := Finset.inter_eq_left.mpr hAF
    have hF6 : (restrictToSet (mkE3 τ₀ A hA_in).val.support σ).val.support.card = 6 := by
      rw [hFk]
      have hsub : Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A ∧ eOfPM τ₀ (σ.val z) ∈ A) =
          Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A ∩ fixEdgeSet τ₀ σ) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinter]
        exact ⟨fun h => h.1, fun hz => ⟨hz, by rw [eOfPM_σ_of_fix τ₀ σ (hAF hz)]; exact hz⟩⟩
      rw [hsub, card_filter_eOfPM τ₀ (Finset.inter_subset_left.trans (hAF.trans (Finset.filter_subset _ _))), hinter, hA3]
    have hS6 : ((mkE3 τ₀ A hA_in).val.support.filter
        (fun z => (restrictToSet (mkE3 τ₀ A hA_in).val.support σ).val z = (mkE3 τ₀ A hA_in).val z)).card = 6 := by
      rw [hFs, card_filter_eOfPM τ₀ (Finset.inter_subset_left.trans (hAF.trans (Finset.filter_subset _ _))), hinter, hA3]
    simp [ot3OfA, orbitType3, hF6, hS6]

/-- Count 1 (`T3b`): `A = insert a P` with `a ∈ fixEdgeSet` and `P ∈ c4Pairs`, card `r_1 * r_2`. -/
lemma card_subM3_1 {n : ℕ} (μ : Nat.Partition n) {τ₀ σ : PM n} (hrel : pmRel μ τ₀ σ) :
    ((Finset.univ.filter (fun E' : PartialMatch n 3 => subMatch E'.val τ₀.val)).filter
      (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = 1)).card = partCount μ 1 * partCount μ 2 := by
  rw [card_subM3_eq_powersetCard, ← card_fixEdgeSet μ hrel, ← card_c4Pairs μ hrel, ← Finset.card_product]
  symm
  have hmk : ∀ p ∈ fixEdgeSet τ₀ σ ×ˢ c4Pairs τ₀ σ,
      insert p.1 p.2 ∈ (edgeSet τ₀.val).powersetCard 3 := fun p hp => by
    obtain ⟨ha, hP⟩ := Finset.mem_product.mp hp
    obtain ⟨hsub, hP2, _⟩ := c4Pairs_props τ₀ σ hP
    have hnot : p.1 ∉ p.2 := fun h => (Finset.mem_sdiff.mp (hsub h)).2 ha
    refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨(Finset.mem_filter.mp ha).1,
      hsub.trans Finset.sdiff_subset⟩, by rw [Finset.card_insert_of_notMem hnot, hP2]⟩
  refine Finset.card_bij (fun p hp => ⟨insert p.1 p.2, hmk p hp⟩) ?_ ?_ ?_
  · intro p hp
    obtain ⟨ha, hP⟩ := Finset.mem_product.mp hp
    obtain ⟨hsub, hP2, hPin⟩ := c4Pairs_props τ₀ σ hP
    have hnot : p.1 ∉ p.2 := fun h => (Finset.mem_sdiff.mp (hsub h)).2 ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
    obtain ⟨hFk, hFs, _⟩ := hksq_mkE3 τ₀ σ (hmk p hp)
    have hinter : insert p.1 p.2 ∩ fixEdgeSet τ₀ σ = {p.1} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right fun h => (Finset.mem_sdiff.mp (hsub h)).2 h2,
             fun h => ⟨Or.inl h, h ▸ ha⟩⟩
    have hF6 : (restrictToSet (mkE3 τ₀ (insert p.1 p.2) (hmk p hp)).val.support σ).val.support.card = 6 := by
      rw [hFk]
      have hall : Finset.univ.filter (fun z => eOfPM τ₀ z ∈ insert p.1 p.2 ∧ eOfPM τ₀ (σ.val z) ∈ insert p.1 p.2) =
          Finset.univ.filter (fun z => eOfPM τ₀ z ∈ insert p.1 p.2) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => h.1, fun hz => ⟨hz, ?_⟩⟩
        rcases Finset.mem_insert.mp hz with h1 | h2
        · rw [eOfPM_σ_of_fix τ₀ σ (h1 ▸ ha), h1]; exact Finset.mem_insert_self p.1 p.2
        · exact Finset.mem_insert_of_mem (hPin z h2).2
      rw [hall, card_filter_eOfPM τ₀ (Finset.mem_powersetCard.mp (hmk p hp)).1,
          (Finset.mem_powersetCard.mp (hmk p hp)).2]
    have hS2 : ((mkE3 τ₀ (insert p.1 p.2) (hmk p hp)).val.support.filter
        (fun z => (restrictToSet (mkE3 τ₀ (insert p.1 p.2) (hmk p hp)).val.support σ).val z =
          (mkE3 τ₀ (insert p.1 p.2) (hmk p hp)).val z)).card = 2 := by
      rw [hFs, hinter, card_filter_eOfPM τ₀ (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp ha).1),
          Finset.card_singleton]
    simp [ot3OfA, orbitType3, hF6, hS2]
  · intro p1 hp1 p2 hp2 heq
    have hset : insert p1.1 p1.2 = insert p2.1 p2.2 := congrArg Subtype.val heq
    obtain ⟨ha1, hP1⟩ := Finset.mem_product.mp hp1
    obtain ⟨ha2, hP2⟩ := Finset.mem_product.mp hp2
    have h1eq : insert p1.1 p1.2 ∩ fixEdgeSet τ₀ σ = {p1.1} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right fun h => (Finset.mem_sdiff.mp ((c4Pairs_props τ₀ σ hP1).1 h)).2 h2,
             fun h => ⟨Or.inl h, h ▸ ha1⟩⟩
    have h2eq : insert p2.1 p2.2 ∩ fixEdgeSet τ₀ σ = {p2.1} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right fun h => (Finset.mem_sdiff.mp ((c4Pairs_props τ₀ σ hP2).1 h)).2 h2,
             fun h => ⟨Or.inl h, h ▸ ha2⟩⟩
    have hp12 : p1.1 = p2.1 := Finset.singleton_injective (h1eq.symm.trans (by rw [hset, h2eq]))
    have hnot1 : p1.1 ∉ p1.2 := fun h => (Finset.mem_sdiff.mp ((c4Pairs_props τ₀ σ hP1).1 h)).2 ha1
    have hnot2 : p2.1 ∉ p2.2 := fun h => (Finset.mem_sdiff.mp ((c4Pairs_props τ₀ σ hP2).1 h)).2 ha2
    have hP12 : p1.2 = p2.2 := by
      have := congrArg (fun S => S.erase p1.1) hset
      rw [Finset.erase_insert hnot1, hp12, Finset.erase_insert hnot2] at this; exact this
    exact Prod.ext hp12 hP12
  · intro A hA
    have hot := (Finset.mem_filter.mp hA).2
    obtain ⟨hFk, hFs, _⟩ := hksq_mkE3 τ₀ σ A.2
    have hAsub := (Finset.mem_powersetCard.mp A.2).1
    have hA3 := (Finset.mem_powersetCard.mp A.2).2
    have hks : (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).val.support.card = 6 ∧ (A.1 ∩ fixEdgeSet τ₀ σ).card = 1 := by
      have hs' : ((mkE3 τ₀ A.1 A.2).val.support.filter
          (fun z => (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).val z = (mkE3 τ₀ A.1 A.2).val z)).card =
          2 * (A.1 ∩ fixEdgeSet τ₀ σ).card := by
        rw [hFs, card_filter_eOfPM τ₀ (Finset.inter_subset_left.trans hAsub)]
      have hF_le : (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).val.support.card ≤ 6 := by
        have := Finset.card_le_card (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).prop.2
        rwa [(mkE3 τ₀ A.1 A.2).prop.2] at this
      have hFeven := even_card_support_of_involution (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).prop.1
      unfold ot3OfA orbitType3 at hot; dsimp only at hot; rw [hs'] at hot
      split_ifs at hot <;> (obtain ⟨m, hm⟩ := hFeven; omega)
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hks.2
    have ha_inA : a ∈ A.1 := (Finset.mem_inter.mp (ha_eq ▸ Finset.mem_singleton_self a)).1
    have ha_fix : a ∈ fixEdgeSet τ₀ σ := (Finset.mem_inter.mp (ha_eq ▸ Finset.mem_singleton_self a)).2
    let P := A.1.erase a
    have hP2 : P.card = 2 := by rw [Finset.card_erase_of_mem ha_inA, hA3]
    obtain ⟨b, c, hbc, hPeq⟩ := Finset.card_eq_two.mp hP2
    have hb_inP : b ∈ P := by rw [hPeq]; simp
    have hc_inP : c ∈ P := by rw [hPeq]; simp
    have hb_inA : b ∈ A.1 := Finset.mem_of_mem_erase hb_inP
    have hc_inA : c ∈ A.1 := Finset.mem_of_mem_erase hc_inP
    have hb_nfix : b ∉ fixEdgeSet τ₀ σ := fun hf => by
      have h1 : b ∈ ({a} : Finset _) := ha_eq ▸ Finset.mem_inter.mpr ⟨hb_inA, hf⟩
      have hba : b = a := Finset.mem_singleton.mp h1
      rw [hba] at hb_inP; exact Finset.notMem_erase a A.1 hb_inP
    have hc_nfix : c ∉ fixEdgeSet τ₀ σ := fun hf => by
      have h1 : c ∈ ({a} : Finset _) := ha_eq ▸ Finset.mem_inter.mpr ⟨hc_inA, hf⟩
      have hca : c = a := Finset.mem_singleton.mp h1
      rw [hca] at hc_inP; exact Finset.notMem_erase a A.1 hc_inP
    -- Every z with eOfPM τ₀ z ∈ A.1 satisfies eOfPM τ₀ (σ z) ∈ A.1 (since |F.support| = 6 = |E.support|!)
    have hall : ∀ z, eOfPM τ₀ z ∈ A.1 → eOfPM τ₀ (σ.val z) ∈ A.1 := by
      have hF_eq : Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1) =
          Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A.1) := by
        refine Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩) ?_
        rw [← hFk, hks.1, card_filter_eOfPM τ₀ hAsub, hA3]
      intro z hz
      have hzin : z ∈ Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1) := by
        rw [hF_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
      exact (Finset.mem_filter.mp hzin).2.2
    -- For b and τ₀ b, σ sends them into {c, τ₀ c} (cannot hit a since σ fixes {a, τ₀ a}, cannot hit {b, τ₀ b} since b ∉ FixE)!
    have hσ_bc : ∀ z, eOfPM τ₀ z = b → eOfPM τ₀ (σ.val z) = c := fun z hz => by
      have h1 := hall z (hz ▸ hb_inA)
      have h2 : eOfPM τ₀ (σ.val z) ≠ a := fun h => by
        have hfix' : eOfPM τ₀ (σ.val z) ∈ fixEdgeSet τ₀ σ := h.symm ▸ ha_fix
        have := eOfPM_σ_of_fix τ₀ σ hfix'; rw [σ.apply_apply, hz] at this
        exact hb_nfix (this.symm ▸ hfix')
      have h3 : eOfPM τ₀ (σ.val z) ≠ b := fun h => by
        rcases (eOfPM_eq_iff τ₀ z (σ.val z)).mp (hz.trans h.symm) with he | he
        · exact σ.ne_self z he
        · exact hb_nfix (hz ▸ (eOfPM_mem_fixEdgeSet_iff τ₀ σ z).mpr ((pmProd_fix_iff τ₀ σ z).mpr he))
      have h4 : eOfPM τ₀ (σ.val z) ∈ P := Finset.mem_erase.mpr ⟨h2, h1⟩
      rw [hPeq, Finset.mem_insert, Finset.mem_singleton] at h4
      exact h4.resolve_left h3
    have hb_v2 : b ∈ pmV2 τ₀ σ := by
      have hb_e := hAsub hb_inA
      have hne1 : (τ₀.val * σ.val) b ≠ b := fun h => hb_nfix ((eOfPM_self τ₀ hb_e) ▸ (eOfPM_mem_fixEdgeSet_iff τ₀ σ b).mpr h)
      have hσb_c := hσ_bc b (eOfPM_self τ₀ hb_e)
      have hστb_c := hσ_bc (τ₀.val b) ((eOfPM_apply τ₀ b).trans (eOfPM_self τ₀ hb_e))
      have hπ2 : σ.val (τ₀.val b) = τ₀.val (σ.val b) := by
        rcases (eOfPM_eq_iff τ₀ (σ.val b) (σ.val (τ₀.val b))).mp (hσb_c.trans hστb_c.symm) with h | h
        · exact absurd (σ.val.injective h) (τ₀.ne_self b)
        · exact h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1, (pmProd_two_iff τ₀ σ b).mpr hπ2⟩
    have hP_c4 : P ∈ c4Pairs τ₀ σ := by
      have hP_eq_img : ({eOfPM τ₀ b, eOfPM τ₀ (σ.val b)} : Finset _) = P := by
        rw [hPeq, eOfPM_self τ₀ (hAsub hb_inA), hσ_bc b (eOfPM_self τ₀ (hAsub hb_inA))]
      exact hP_eq_img ▸ Finset.mem_image_of_mem _ hb_v2
    refine ⟨(a, P), Finset.mem_product.mpr ⟨ha_fix, hP_c4⟩, Subtype.ext ?_⟩
    exact Finset.insert_erase ha_inA

/-- Count 3 (`T2a`): `A = insert b B` with `B ∈ fixEdgeSet.powersetCard 2` and `b ∈ nonFixEdgeSet`,
    card `choose r_1 2 * (n - r_1)`. -/
lemma card_subM3_3 {n : ℕ} (μ : Nat.Partition n) {τ₀ σ : PM n} (hrel : pmRel μ τ₀ σ) :
    ((Finset.univ.filter (fun E' : PartialMatch n 3 => subMatch E'.val τ₀.val)).filter
      (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = 3)).card =
      Nat.choose (partCount μ 1) 2 * (n - partCount μ 1) := by
  rw [card_subM3_eq_powersetCard, ← card_nonFixEdgeSet μ hrel, ← card_fixEdgeSet μ hrel,
      ← Finset.card_powersetCard 2 (fixEdgeSet τ₀ σ), ← Finset.card_product]
  symm
  have hmk : ∀ p ∈ (fixEdgeSet τ₀ σ).powersetCard 2 ×ˢ nonFixEdgeSet τ₀ σ,
      insert p.2 p.1 ∈ (edgeSet τ₀.val).powersetCard 3 := fun p hp => by
    obtain ⟨hB, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨hBsub, hB2⟩ := Finset.mem_powersetCard.mp hB
    have hnot : p.2 ∉ p.1 := fun h => (Finset.mem_sdiff.mp hb).2 (hBsub h)
    refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hb).1,
      hBsub.trans (Finset.filter_subset _ _)⟩, by rw [Finset.card_insert_of_notMem hnot, hB2]⟩
  refine Finset.card_bij (fun p hp => ⟨insert p.2 p.1, hmk p hp⟩) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hB, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨hBsub, hB2⟩ := Finset.mem_powersetCard.mp hB
    have hb_e := (Finset.mem_sdiff.mp hb).1; have hb_nf := (Finset.mem_sdiff.mp hb).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
    obtain ⟨hFk, hFs, _⟩ := hksq_mkE3 τ₀ σ (hmk p hp)
    have hinter : insert p.2 p.1 ∩ fixEdgeSet τ₀ σ = p.1 := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left fun h => hb_nf (h ▸ h2), fun h => ⟨Or.inr h, hBsub h⟩⟩
    have hF4 : (restrictToSet (mkE3 τ₀ (insert p.2 p.1) (hmk p hp)).val.support σ).val.support.card = 4 := by
      rw [hFk]
      have hset : Finset.univ.filter (fun z => eOfPM τ₀ z ∈ insert p.2 p.1 ∧ eOfPM τ₀ (σ.val z) ∈ insert p.2 p.1) =
          Finset.univ.filter (fun z => eOfPM τ₀ z ∈ p.1) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2 | h2⟩
          · exfalso; rcases (eOfPM_eq_iff τ₀ z (σ.val z)).mp (h1.trans h2.symm) with h | h
            · exact σ.ne_self z h
            · exact hb_nf (h1 ▸ (eOfPM_mem_fixEdgeSet_iff τ₀ σ z).mpr ((pmProd_fix_iff τ₀ σ z).mpr h))
          · exfalso; have := eOfPM_σ_of_fix τ₀ σ (hBsub h2); rw [σ.apply_apply, h1] at this
            exact hb_nf (this.symm ▸ hBsub h2)
          · exact h1
          · exact h1
        · intro hz; exact ⟨Or.inr hz, Or.inr (by rw [eOfPM_σ_of_fix τ₀ σ (hBsub hz)]; exact hz)⟩
      rw [hset, card_filter_eOfPM τ₀ (hBsub.trans (Finset.filter_subset _ _)), hB2]
    have hS4 : ((mkE3 τ₀ (insert p.2 p.1) (hmk p hp)).val.support.filter
        (fun z => (restrictToSet (mkE3 τ₀ (insert p.2 p.1) (hmk p hp)).val.support σ).val z =
          (mkE3 τ₀ (insert p.2 p.1) (hmk p hp)).val z)).card = 4 := by
      rw [hFs, hinter, card_filter_eOfPM τ₀ (hBsub.trans (Finset.filter_subset _ _)), hB2]
    simp [ot3OfA, orbitType3, hF4, hS4]
  · intro p1 hp1 p2 hp2 heq
    have hset : insert p1.2 p1.1 = insert p2.2 p2.1 := congrArg Subtype.val heq
    obtain ⟨hB1, hb1⟩ := Finset.mem_product.mp hp1; obtain ⟨hB2, hb2⟩ := Finset.mem_product.mp hp2
    have hi1 : insert p1.2 p1.1 ∩ fixEdgeSet τ₀ σ = p1.1 := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left fun h => (Finset.mem_sdiff.mp hb1).2 (h ▸ h2),
             fun h => ⟨Or.inr h, (Finset.mem_powersetCard.mp hB1).1 h⟩⟩
    have hi2 : insert p2.2 p2.1 ∩ fixEdgeSet τ₀ σ = p2.1 := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left fun h => (Finset.mem_sdiff.mp hb2).2 (h ▸ h2),
             fun h => ⟨Or.inr h, (Finset.mem_powersetCard.mp hB2).1 h⟩⟩
    have h1eq : p1.1 = p2.1 := hi1.symm.trans (by rw [hset, hi2])
    have hn1 : p1.2 ∉ p1.1 := fun h => (Finset.mem_sdiff.mp hb1).2 ((Finset.mem_powersetCard.mp hB1).1 h)
    have hn2 : p2.2 ∉ p2.1 := fun h => (Finset.mem_sdiff.mp hb2).2 ((Finset.mem_powersetCard.mp hB2).1 h)
    have h2eq : p1.2 = p2.2 := by
      have := congrArg (fun S => S \ p1.1) hset
      rw [Finset.insert_sdiff_cancel hn1, h1eq, Finset.insert_sdiff_cancel hn2] at this
      exact Finset.singleton_injective this
    exact Prod.ext h1eq h2eq
  · intro A hA
    have hot := (Finset.mem_filter.mp hA).2
    obtain ⟨_, hFs, _⟩ := hksq_mkE3 τ₀ σ A.2
    have hAsub := (Finset.mem_powersetCard.mp A.2).1
    have hA3 := (Finset.mem_powersetCard.mp A.2).2
    have hs2 : (A.1 ∩ fixEdgeSet τ₀ σ).card = 2 := by
      have hs' : ((mkE3 τ₀ A.1 A.2).val.support.filter
          (fun z => (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).val z = (mkE3 τ₀ A.1 A.2).val z)).card =
          2 * (A.1 ∩ fixEdgeSet τ₀ σ).card := by
        rw [hFs, card_filter_eOfPM τ₀ (Finset.inter_subset_left.trans hAsub)]
      unfold ot3OfA orbitType3 at hot; dsimp only at hot; rw [hs'] at hot
      split_ifs at hot <;> omega
    let B := A.1 ∩ fixEdgeSet τ₀ σ
    have hrem1 : (A.1 \ B).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hA3, hs2]
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hrem1
    have hb_mem := hb_eq ▸ Finset.mem_singleton_self b
    have hb_inA := (Finset.mem_sdiff.mp hb_mem).1
    have hb_nf : b ∈ nonFixEdgeSet τ₀ σ := Finset.mem_sdiff.mpr ⟨hAsub hb_inA, fun hf => (Finset.mem_sdiff.mp hb_mem).2 (Finset.mem_inter.mpr ⟨hb_inA, hf⟩)⟩
    refine ⟨(B, b), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hs2⟩, hb_nf⟩, Subtype.ext ?_⟩
    ext x; simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | hx); exact hb_inA; exact (Finset.mem_inter.mp hx).1
    · intro hx; by_cases h : x ∈ B; exact Or.inr h
      have : x ∈ ({b} : Finset _) := hb_eq ▸ Finset.mem_sdiff.mpr ⟨hx, h⟩
      exact Or.inl (Finset.mem_singleton.mp this)

/-- Count 4 (`T2b`): `A = insert b P` with `P ∈ c4Pairs` and `b ∈ nonFixEdgeSet \ P`,
    card `r_2 * (n - 2 - r_1)`. -/
lemma card_subM3_4 {n : ℕ} (μ : Nat.Partition n) {τ₀ σ : PM n} (hrel : pmRel μ τ₀ σ) :
    ((Finset.univ.filter (fun E' : PartialMatch n 3 => subMatch E'.val τ₀.val)).filter
      (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = 4)).card =
      partCount μ 2 * (n - 2 - partCount μ 1) := by
  let Sig := (c4Pairs τ₀ σ).sigma (fun P => nonFixEdgeSet τ₀ σ \ P)
  have hSig : Sig.card = partCount μ 2 * (n - 2 - partCount μ 1) := by
    rw [Finset.card_sigma]
    have hinner : ∀ P ∈ c4Pairs τ₀ σ, (nonFixEdgeSet τ₀ σ \ P).card = n - 2 - partCount μ 1 := fun P hP => by
      obtain ⟨hsub, hP2, _⟩ := c4Pairs_props τ₀ σ hP
      rw [Finset.card_sdiff_of_subset hsub, card_nonFixEdgeSet μ hrel, hP2]; omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, card_c4Pairs μ hrel]
  rw [card_subM3_eq_powersetCard, ← hSig]; symm
  have hmk : ∀ p ∈ Sig, insert p.2 p.1 ∈ (edgeSet τ₀.val).powersetCard 3 := fun p hp => by
    obtain ⟨hP, hb⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hsub, hP2, _⟩ := c4Pairs_props τ₀ σ hP
    obtain ⟨hb_nf, hb_not⟩ := Finset.mem_sdiff.mp hb
    refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hb_nf).1,
      hsub.trans Finset.sdiff_subset⟩, by rw [Finset.card_insert_of_notMem hb_not, hP2]⟩
  refine Finset.card_bij (fun p hp => ⟨insert p.2 p.1, hmk p hp⟩) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hP, hb⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hsub, hP2, hPin⟩ := c4Pairs_props τ₀ σ hP
    obtain ⟨hb_nf, hb_not⟩ := Finset.mem_sdiff.mp hb
    have hbnf := (Finset.mem_sdiff.mp hb_nf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
    obtain ⟨hFk, hFs, hFq⟩ := hksq_mkE3 τ₀ σ (hmk p hp)
    have hact : Finset.univ.filter (fun z => eOfPM τ₀ z ∈ insert p.2 p.1 ∧ eOfPM τ₀ (σ.val z) ∈ insert p.2 p.1) =
        Finset.univ.filter (fun z => eOfPM τ₀ z ∈ p.1) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exfalso; rcases (eOfPM_eq_iff τ₀ z (σ.val z)).mp (h1.trans h2.symm) with h | h
          · exact σ.ne_self z h
          · exact hbnf (h1 ▸ (eOfPM_mem_fixEdgeSet_iff τ₀ σ z).mpr ((pmProd_fix_iff τ₀ σ z).mpr h))
        · exfalso; have := (hPin (σ.val z) h2).2; rw [σ.apply_apply, h1] at this; exact hb_not this
        · exact h1
        · exact h1
      · intro hz; exact ⟨Or.inr hz, Or.inr (hPin z hz).2⟩
    have hF4 : (restrictToSet (mkE3 τ₀ (insert p.2 p.1) (hmk p hp)).val.support σ).val.support.card = 4 := by
      rw [hFk, hact, card_filter_eOfPM τ₀ (hsub.trans Finset.sdiff_subset), hP2]
    have hS0 : ((mkE3 τ₀ (insert p.2 p.1) (hmk p hp)).val.support.filter
        (fun z => (restrictToSet (mkE3 τ₀ (insert p.2 p.1) (hmk p hp)).val.support σ).val z =
          (mkE3 τ₀ (insert p.2 p.1) (hmk p hp)).val z)).card = 0 := by
      rw [hFs, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp (Finset.mem_filter.mp hz).2
      rcases Finset.mem_insert.mp h1 with h | h
      · exact hbnf (h ▸ h2)
      · exact (Finset.mem_sdiff.mp (hsub h)).2 h2
    have hQ4 : ((mkE3 τ₀ (insert p.2 p.1) (hmk p hp)).val.support.filter
        (fun z => (restrictToSet (mkE3 τ₀ (insert p.2 p.1) (hmk p hp)).val.support σ).val z ≠ z ∧
          (restrictToSet (mkE3 τ₀ (insert p.2 p.1) (hmk p hp)).val.support σ).val z ≠ (mkE3 τ₀ (insert p.2 p.1) (hmk p hp)).val z ∧
          (restrictToSet (mkE3 τ₀ (insert p.2 p.1) (hmk p hp)).val.support σ).val
            ((mkE3 τ₀ (insert p.2 p.1) (hmk p hp)).val ((restrictToSet (mkE3 τ₀ (insert p.2 p.1) (hmk p hp)).val.support σ).val z)) =
            (mkE3 τ₀ (insert p.2 p.1) (hmk p hp)).val z)).card = 4 := by
      rw [hFq]
      have hqv : (pmV2 τ₀ σ).filter (fun z => eOfPM τ₀ z ∈ insert p.2 p.1 ∧ eOfPM τ₀ (σ.val z) ∈ insert p.2 p.1) =
          Finset.univ.filter (fun z => eOfPM τ₀ z ∈ p.1) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          have hz1 : z ∈ Finset.univ.filter (fun z => eOfPM τ₀ z ∈ p.1) :=
            hact ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, h.2⟩
          exact (Finset.mem_filter.mp hz1).2
        · intro hz; exact ⟨(hPin z hz).1, Finset.mem_insert_of_mem hz, Finset.mem_insert_of_mem (hPin z hz).2⟩
      rw [hqv, card_filter_eOfPM τ₀ (hsub.trans Finset.sdiff_subset), hP2]
    simp [ot3OfA, orbitType3, hF4, hS0, hQ4]
  · intro p1 hp1 p2 hp2 heq
    have hset : insert p1.2 p1.1 = insert p2.2 p2.1 := congrArg Subtype.val heq
    obtain ⟨hP1, hb1⟩ := Finset.mem_sigma.mp hp1; obtain ⟨hP2, hb2⟩ := Finset.mem_sigma.mp hp2
    have h1_act : Finset.univ.filter (fun z => eOfPM τ₀ z ∈ insert p1.2 p1.1 ∧ eOfPM τ₀ (σ.val z) ∈ insert p1.2 p1.1) =
        Finset.univ.filter (fun z => eOfPM τ₀ z ∈ p1.1) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exfalso; rcases (eOfPM_eq_iff τ₀ z (σ.val z)).mp (h1.trans h2.symm) with h | h
          · exact σ.ne_self z h
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb1).1).2 (h1 ▸ (eOfPM_mem_fixEdgeSet_iff τ₀ σ z).mpr ((pmProd_fix_iff τ₀ σ z).mpr h))
        · exfalso; have := ((c4Pairs_props τ₀ σ hP1).2.2 (σ.val z) h2).2; rw [σ.apply_apply, h1] at this; exact (Finset.mem_sdiff.mp hb1).2 this
        · exact h1
        · exact h1
      · intro hz; exact ⟨Or.inr hz, Or.inr ((c4Pairs_props τ₀ σ hP1).2.2 z hz).2⟩
    have h2_act : Finset.univ.filter (fun z => eOfPM τ₀ z ∈ insert p2.2 p2.1 ∧ eOfPM τ₀ (σ.val z) ∈ insert p2.2 p2.1) =
        Finset.univ.filter (fun z => eOfPM τ₀ z ∈ p2.1) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exfalso; rcases (eOfPM_eq_iff τ₀ z (σ.val z)).mp (h1.trans h2.symm) with h | h
          · exact σ.ne_self z h
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb2).1).2 (h1 ▸ (eOfPM_mem_fixEdgeSet_iff τ₀ σ z).mpr ((pmProd_fix_iff τ₀ σ z).mpr h))
        · exfalso; have := ((c4Pairs_props τ₀ σ hP2).2.2 (σ.val z) h2).2; rw [σ.apply_apply, h1] at this; exact (Finset.mem_sdiff.mp hb2).2 this
        · exact h1
        · exact h1
      · intro hz; exact ⟨Or.inr hz, Or.inr ((c4Pairs_props τ₀ σ hP2).2.2 z hz).2⟩
    have hP12 : p1.1 = p2.1 := by
      have heq' : Finset.univ.filter (fun z => eOfPM τ₀ z ∈ p1.1) = Finset.univ.filter (fun z => eOfPM τ₀ z ∈ p2.1) :=
        h1_act.symm.trans (by rw [hset, h2_act])
      ext a
      have hmem : ∀ P ∈ c4Pairs τ₀ σ, a ∈ P ↔ ∃ z ∈ Finset.univ.filter (fun z => eOfPM τ₀ z ∈ P), eOfPM τ₀ z = a := fun P hP =>
        ⟨fun h => ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [eOfPM_self τ₀ (Finset.sdiff_subset ((c4Pairs_props τ₀ σ hP).1 h))]⟩,
                   eOfPM_self τ₀ (Finset.sdiff_subset ((c4Pairs_props τ₀ σ hP).1 h))⟩,
         fun ⟨z, hz, hza⟩ => hza ▸ (Finset.mem_filter.mp hz).2⟩
      rw [hmem p1.1 hP1, hmem p2.1 hP2, heq']
    have hb12 : p1.2 = p2.2 := by
      have := congrArg (fun S => S \ p1.1) hset
      rw [Finset.insert_sdiff_cancel (Finset.mem_sdiff.mp hb1).2, hP12,
          Finset.insert_sdiff_cancel (Finset.mem_sdiff.mp hb2).2] at this
      exact Finset.singleton_injective this
    exact Sigma.ext hP12 (heq_of_eq hb12)
  · intro A hA
    have hot := (Finset.mem_filter.mp hA).2
    obtain ⟨hFk, hFs, hFq⟩ := hksq_mkE3 τ₀ σ A.2
    have hAsub := (Finset.mem_powersetCard.mp A.2).1
    have hA3 := (Finset.mem_powersetCard.mp A.2).2
    have hkq : (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).val.support.card = 4 ∧
        ((pmV2 τ₀ σ).filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1)).card ≥ 4 := by
      have hFeven := even_card_support_of_involution (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).prop.1
      unfold ot3OfA orbitType3 at hot; dsimp only at hot; rw [hFq] at hot
      split_ifs at hot <;> (obtain ⟨m, hm⟩ := hFeven; omega)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < ((pmV2 τ₀ σ).filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1)).card)
    obtain ⟨hxV2, hxA, hσxA⟩ := Finset.mem_filter.mp hx
    let P : Finset (Fin (2 * n)) := {eOfPM τ₀ x, eOfPM τ₀ (σ.val x)}
    have hP_c4 : P ∈ c4Pairs τ₀ σ := Finset.mem_image_of_mem _ hxV2
    have hPsubA : P ⊆ A.1 := Finset.insert_subset_iff.mpr ⟨hxA, Finset.singleton_subset_iff.mpr hσxA⟩
    obtain ⟨hPnf, hP2, hPin⟩ := c4Pairs_props τ₀ σ hP_c4
    have hrem1 : (A.1 \ P).card = 1 := by rw [Finset.card_sdiff_of_subset hPsubA, hA3, hP2]
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hrem1
    have hb_inA : b ∈ A.1 := (Finset.mem_sdiff.mp (hb_eq ▸ Finset.mem_singleton_self b)).1
    have hb_notP : b ∉ P := (Finset.mem_sdiff.mp (hb_eq ▸ Finset.mem_singleton_self b)).2
    -- b ∉ fixEdgeSet because otherwise |F.support| would be ≥ 4 + 2 = 6!
    have hb_nf : b ∈ nonFixEdgeSet τ₀ σ := by
      refine Finset.mem_sdiff.mpr ⟨hAsub hb_inA, fun hbfix => ?_⟩
      have hsub6 : Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A.1) ⊆
          Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1) := fun z hz => by
        have hzA := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzA, ?_⟩
        by_cases hzP : eOfPM τ₀ z ∈ P
        · exact hPsubA (hPin z hzP).2
        · have hzb : eOfPM τ₀ z = b := Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_sdiff.mpr ⟨hzA, hzP⟩)
          rw [eOfPM_σ_of_fix τ₀ σ (hzb ▸ hbfix)]; exact hzA
      have h6 := Finset.card_le_card hsub6
      rw [card_filter_eOfPM τ₀ hAsub, hA3, ← hFk, hkq.1] at h6; omega
    refine ⟨⟨P, b⟩, Finset.mem_sigma.mpr ⟨hP_c4, Finset.mem_sdiff.mpr ⟨hb_nf, hb_notP⟩⟩, Subtype.ext ?_⟩
    ext y; simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | hy); exact hb_inA; exact hPsubA hy
    · intro hy; by_cases h : y ∈ P; exact Or.inr h
      exact Or.inl (Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_sdiff.mpr ⟨hy, h⟩))

/-- Count 5 (`T2c`): `A = insert a P` with `a ∈ fixEdgeSet` and `P ∈ linkPairs`,
    card `r_1 * (n - r_1 - 2 r_2)`. -/
lemma card_subM3_5 {n : ℕ} (μ : Nat.Partition n) {τ₀ σ : PM n} (hrel : pmRel μ τ₀ σ) :
    ((Finset.univ.filter (fun E' : PartialMatch n 3 => subMatch E'.val τ₀.val)).filter
      (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = 5)).card =
      partCount μ 1 * (n - partCount μ 1 - 2 * partCount μ 2) := by
  rw [card_subM3_eq_powersetCard, ← card_linkPairs μ hrel, ← card_fixEdgeSet μ hrel, ← Finset.card_product]
  symm
  have hmk : ∀ p ∈ fixEdgeSet τ₀ σ ×ˢ linkPairs τ₀ σ,
      insert p.1 p.2 ∈ (edgeSet τ₀.val).powersetCard 3 := fun p hp => by
    obtain ⟨ha, hP⟩ := Finset.mem_product.mp hp
    obtain ⟨hsub, hP2, _, _⟩ := linkPairs_props τ₀ σ hP
    have hnot : p.1 ∉ p.2 := fun h => (Finset.mem_sdiff.mp (hsub h)).2 ha
    refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨(Finset.mem_filter.mp ha).1,
      hsub.trans Finset.sdiff_subset⟩, by rw [Finset.card_insert_of_notMem hnot, hP2]⟩
  refine Finset.card_bij (fun p hp => ⟨insert p.1 p.2, hmk p hp⟩) ?_ ?_ ?_
  · intro p hp
    obtain ⟨ha, hP⟩ := Finset.mem_product.mp hp
    obtain ⟨hsub, hP2, hact2, hv2em⟩ := linkPairs_props τ₀ σ hP
    have ha_e := (Finset.mem_filter.mp ha).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
    obtain ⟨hFk, hFs, hFq⟩ := hksq_mkE3 τ₀ σ (hmk p hp)
    have hinter : insert p.1 p.2 ∩ fixEdgeSet τ₀ σ = {p.1} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right fun h => (Finset.mem_sdiff.mp (hsub h)).2 h2,
             fun h => ⟨Or.inl h, h ▸ ha⟩⟩
    have hsplit : Finset.univ.filter (fun z => eOfPM τ₀ z ∈ insert p.1 p.2 ∧ eOfPM τ₀ (σ.val z) ∈ insert p.1 p.2) =
        Finset.univ.filter (fun z => eOfPM τ₀ z ∈ ({p.1} : Finset _)) ∪
        Finset.univ.filter (fun z => eOfPM τ₀ z ∈ p.2 ∧ eOfPM τ₀ (σ.val z) ∈ p.2) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact Or.inl h1
        · exfalso; have := eOfPM_σ_of_fix τ₀ σ (h1 ▸ ha); rw [h1] at this
          exact (Finset.mem_sdiff.mp (hsub (this ▸ h2))).2 ha
        · exfalso; have := eOfPM_σ_of_fix τ₀ σ (h2 ▸ ha); rw [σ.apply_apply, h2] at this
          exact (Finset.mem_sdiff.mp (hsub (this ▸ h1))).2 ha
        · exact Or.inr ⟨h1, h2⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · exact ⟨Or.inl h1, Or.inl (by rw [eOfPM_σ_of_fix τ₀ σ (h1 ▸ ha), h1])⟩
        · exact ⟨Or.inr h1, Or.inr h2⟩
    have hdisj : Disjoint (Finset.univ.filter (fun z => eOfPM τ₀ z ∈ ({p.1} : Finset _)))
        (Finset.univ.filter (fun z => eOfPM τ₀ z ∈ p.2 ∧ eOfPM τ₀ (σ.val z) ∈ p.2)) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have hz1 : eOfPM τ₀ z = p.1 := Finset.mem_singleton.mp (Finset.mem_filter.mp h1).2
      exact (Finset.mem_sdiff.mp (hsub (hz1 ▸ (Finset.mem_filter.mp h2).2.1))).2 ha
    have hF4 : (restrictToSet (mkE3 τ₀ (insert p.1 p.2) (hmk p hp)).val.support σ).val.support.card = 4 := by
      rw [hFk, hsplit, Finset.card_union_of_disjoint hdisj,
          card_filter_eOfPM τ₀ (Finset.singleton_subset_iff.mpr ha_e), Finset.card_singleton, hact2]
    have hS2 : ((mkE3 τ₀ (insert p.1 p.2) (hmk p hp)).val.support.filter
        (fun z => (restrictToSet (mkE3 τ₀ (insert p.1 p.2) (hmk p hp)).val.support σ).val z =
          (mkE3 τ₀ (insert p.1 p.2) (hmk p hp)).val z)).card = 2 := by
      rw [hFs, hinter, card_filter_eOfPM τ₀ (Finset.singleton_subset_iff.mpr ha_e), Finset.card_singleton]
    have hQ0 : ((mkE3 τ₀ (insert p.1 p.2) (hmk p hp)).val.support.filter
        (fun z => (restrictToSet (mkE3 τ₀ (insert p.1 p.2) (hmk p hp)).val.support σ).val z ≠ z ∧
          (restrictToSet (mkE3 τ₀ (insert p.1 p.2) (hmk p hp)).val.support σ).val z ≠ (mkE3 τ₀ (insert p.1 p.2) (hmk p hp)).val z ∧
          (restrictToSet (mkE3 τ₀ (insert p.1 p.2) (hmk p hp)).val.support σ).val
            ((mkE3 τ₀ (insert p.1 p.2) (hmk p hp)).val ((restrictToSet (mkE3 τ₀ (insert p.1 p.2) (hmk p hp)).val.support σ).val z)) =
            (mkE3 τ₀ (insert p.1 p.2) (hmk p hp)).val z)).card = 0 := by
      rw [hFq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
      obtain ⟨hzV2, hz1, hz2⟩ := Finset.mem_filter.mp hz
      have hzin : z ∈ Finset.univ.filter (fun z => eOfPM τ₀ z ∈ ({p.1} : Finset _)) ∪
          Finset.univ.filter (fun z => eOfPM τ₀ z ∈ p.2 ∧ eOfPM τ₀ (σ.val z) ∈ p.2) :=
        hsplit ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz1, hz2⟩
      rcases Finset.mem_union.mp hzin with h1 | h2
      · have := Finset.mem_singleton.mp (Finset.mem_filter.mp h1).2
        exact (Finset.mem_filter.mp hzV2).2.1 ((eOfPM_mem_fixEdgeSet_iff τ₀ σ z).mp (this ▸ ha))
      · have : z ∈ (pmV2 τ₀ σ).filter (fun z => eOfPM τ₀ z ∈ p.2 ∧ eOfPM τ₀ (σ.val z) ∈ p.2) :=
          Finset.mem_filter.mpr ⟨hzV2, (Finset.mem_filter.mp h2).2⟩
        rw [hv2em] at this; exact Finset.notMem_empty z this
    simp [ot3OfA, orbitType3, hF4, hS2, hQ0]
  · intro p1 hp1 p2 hp2 heq
    have hset : insert p1.1 p1.2 = insert p2.1 p2.2 := congrArg Subtype.val heq
    obtain ⟨ha1, hP1⟩ := Finset.mem_product.mp hp1; obtain ⟨ha2, hP2⟩ := Finset.mem_product.mp hp2
    have h1eq : insert p1.1 p1.2 ∩ fixEdgeSet τ₀ σ = {p1.1} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right fun h => (Finset.mem_sdiff.mp ((linkPairs_props τ₀ σ hP1).1 h)).2 h2,
             fun h => ⟨Or.inl h, h ▸ ha1⟩⟩
    have h2eq : insert p2.1 p2.2 ∩ fixEdgeSet τ₀ σ = {p2.1} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right fun h => (Finset.mem_sdiff.mp ((linkPairs_props τ₀ σ hP2).1 h)).2 h2,
             fun h => ⟨Or.inl h, h ▸ ha2⟩⟩
    have hp12 : p1.1 = p2.1 := Finset.singleton_injective (h1eq.symm.trans (by rw [hset, h2eq]))
    have hnot1 : p1.1 ∉ p1.2 := fun h => (Finset.mem_sdiff.mp ((linkPairs_props τ₀ σ hP1).1 h)).2 ha1
    have hnot2 : p2.1 ∉ p2.2 := fun h => (Finset.mem_sdiff.mp ((linkPairs_props τ₀ σ hP2).1 h)).2 ha2
    have hP12 : p1.2 = p2.2 := by
      have := congrArg (fun S => S.erase p1.1) hset
      rw [Finset.erase_insert hnot1, hp12, Finset.erase_insert hnot2] at this; exact this
    exact Prod.ext hp12 hP12
  · intro A hA
    have hot := (Finset.mem_filter.mp hA).2
    obtain ⟨hFk, hFs, hFq⟩ := hksq_mkE3 τ₀ σ A.2
    have hAsub := (Finset.mem_powersetCard.mp A.2).1
    have hA3 := (Finset.mem_powersetCard.mp A.2).2
    have hksq : (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).val.support.card = 4 ∧
        (A.1 ∩ fixEdgeSet τ₀ σ).card = 1 ∧
        ((pmV2 τ₀ σ).filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1)).card < 4 := by
      have hs' : ((mkE3 τ₀ A.1 A.2).val.support.filter
          (fun z => (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).val z = (mkE3 τ₀ A.1 A.2).val z)).card =
          2 * (A.1 ∩ fixEdgeSet τ₀ σ).card := by
        rw [hFs, card_filter_eOfPM τ₀ (Finset.inter_subset_left.trans hAsub)]
      have hFeven := even_card_support_of_involution (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).prop.1
      have hq_le : ((pmV2 τ₀ σ).filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1)).card ≤
          (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).val.support.card := by
        rw [hFk]; exact Finset.card_le_card (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
      unfold ot3OfA orbitType3 at hot; dsimp only at hot; rw [hs', hFq] at hot
      split_ifs at hot <;> (obtain ⟨m, hm⟩ := hFeven; omega)
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hksq.2.1
    have ha_inA : a ∈ A.1 := (Finset.mem_inter.mp (ha_eq ▸ Finset.mem_singleton_self a)).1
    have ha_fix : a ∈ fixEdgeSet τ₀ σ := (Finset.mem_inter.mp (ha_eq ▸ Finset.mem_singleton_self a)).2
    let P := A.1.erase a
    have hP2 : P.card = 2 := by rw [Finset.card_erase_of_mem ha_inA, hA3]
    -- Since |F.support| = 4 and {a, τ₀ a} accounts for 2 vertices, there is x with eOfPM τ₀ x ∈ P and eOfPM τ₀ (σ x) ∈ P!
    have hex : ∃ x : Fin (2 * n), eOfPM τ₀ x ∈ P ∧ eOfPM τ₀ (σ.val x) ∈ P := by
      have hcard_a : (Finset.univ.filter (fun z => eOfPM τ₀ z ∈ ({a} : Finset _))).card = 2 := by
        rw [card_filter_eOfPM τ₀ (Finset.singleton_subset_iff.mpr (hAsub ha_inA)), Finset.card_singleton]
      have hdiff_pos : 0 < ((Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1)) \
          Finset.univ.filter (fun z => eOfPM τ₀ z ∈ ({a} : Finset _))).card := by
        have hsub' : Finset.univ.filter (fun z => eOfPM τ₀ z ∈ ({a} : Finset _)) ⊆
            Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1) := fun z hz => by
          have hza := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hza ▸ ha_inA, by rw [eOfPM_σ_of_fix τ₀ σ (hza ▸ ha_fix), hza]; exact ha_inA⟩
        rw [Finset.card_sdiff_of_subset hsub', ← hFk, hksq.1, hcard_a]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hdiff_pos
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hxA, hσxA⟩ := (Finset.mem_filter.mp hx1).2
      have hne_a : eOfPM τ₀ x ≠ a := fun h => hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mpr h⟩)
      have hσne_a : eOfPM τ₀ (σ.val x) ≠ a := fun h => by
        have hfix' : eOfPM τ₀ (σ.val x) ∈ fixEdgeSet τ₀ σ := h.symm ▸ ha_fix
        have := eOfPM_σ_of_fix τ₀ σ hfix'; rw [σ.apply_apply, h] at this; exact hne_a this
      exact ⟨x, Finset.mem_erase.mpr ⟨hne_a, hxA⟩, Finset.mem_erase.mpr ⟨hσne_a, hσxA⟩⟩
    obtain ⟨x, hxP, hσxP⟩ := hex
    have hx_nfix : eOfPM τ₀ x ∉ fixEdgeSet τ₀ σ := fun hf => by
      have h1 : eOfPM τ₀ x ∈ ({a} : Finset _) := ha_eq ▸ Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hxP, hf⟩
      exact (Finset.mem_erase.mp hxP).1 (Finset.mem_singleton.mp h1)
    have hne1 : (τ₀.val * σ.val) x ≠ x := fun h => hx_nfix ((eOfPM_mem_fixEdgeSet_iff τ₀ σ x).mpr h)
    have hne_ex : eOfPM τ₀ x ≠ eOfPM τ₀ (σ.val x) := fun heq => by
      rcases (eOfPM_eq_iff τ₀ x (σ.val x)).mp heq with h | h
      · exact σ.ne_self x h
      · exact hne1 ((pmProd_fix_iff τ₀ σ x).mpr h)
    have hPeq : ({eOfPM τ₀ x, eOfPM τ₀ (σ.val x)} : Finset _) = P :=
      Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hxP, Finset.singleton_subset_iff.mpr hσxP⟩)
        (by rw [hP2, Finset.card_pair hne_ex])
    have hne2 : (τ₀.val * σ.val) ((τ₀.val * σ.val) x) ≠ x := fun h2 => by
      have hxV2 : x ∈ pmV2 τ₀ σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1, h2⟩
      have hP_c4 : P ∈ c4Pairs τ₀ σ := hPeq ▸ Finset.mem_image_of_mem _ hxV2
      obtain ⟨hsubP, _, hPin⟩ := c4Pairs_props τ₀ σ hP_c4
      have h4sub : Finset.univ.filter (fun z => eOfPM τ₀ z ∈ P) ⊆
          (pmV2 τ₀ σ).filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1) := fun z hz => by
        have hzP := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨(hPin z hzP).1, Finset.mem_of_mem_erase hzP, Finset.mem_of_mem_erase (hPin z hzP).2⟩
      have h4 := Finset.card_le_card h4sub
      rw [card_filter_eOfPM τ₀ (hsubP.trans Finset.sdiff_subset), hP2] at h4; omega
    have hx_vge3 : x ∈ pmV3c τ₀ σ ∪ pmVge4 τ₀ σ := by
      simp only [pmV3c, pmVge4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hP_link : P ∈ linkPairs τ₀ σ := hPeq ▸ Finset.mem_image_of_mem _ hx_vge3
    refine ⟨(a, P), Finset.mem_product.mpr ⟨ha_fix, hP_link⟩, Subtype.ext ?_⟩
    exact Finset.insert_erase ha_inA

/-- Shared 3-edge triple `tripleOf τ₀ σ x = {eOf x, eOf (σ x), eOf (σ (τ₀ x))}` for `x ∈ pmV3c ∪ pmVge4`. -/
def tripleOf {n : ℕ} (τ₀ σ : PM n) (x : Fin (2 * n)) : Finset (Fin (2 * n)) :=
  {eOfPM τ₀ x, eOfPM τ₀ (σ.val x), eOfPM τ₀ (σ.val (τ₀.val x))}

lemma tripleOf_mem_powersetCard {n : ℕ} (τ₀ σ : PM n) {x : Fin (2 * n)}
    (h1 : (τ₀.val * σ.val) x ≠ x) (h2 : (τ₀.val * σ.val) ((τ₀.val * σ.val) x) ≠ x) :
    tripleOf τ₀ σ x ∈ (edgeSet τ₀.val).powersetCard 3 := by
  have hne1 : eOfPM τ₀ x ≠ eOfPM τ₀ (σ.val x) := fun h => by
    rcases (eOfPM_eq_iff τ₀ x (σ.val x)).mp h with he | he
    · exact σ.ne_self x he
    · exact h1 ((pmProd_fix_iff τ₀ σ x).mpr he)
  have hne2 : eOfPM τ₀ x ≠ eOfPM τ₀ (σ.val (τ₀.val x)) := fun h => by
    rcases (eOfPM_eq_iff τ₀ x (σ.val (τ₀.val x))).mp h with he | he
    · exact h1 ((pmProd_fix_iff τ₀ σ x).mpr (by have := congrArg σ.val he; rw [σ.apply_apply] at this; exact this.symm))
    · exact σ.ne_self _ he
  have hne3 : eOfPM τ₀ (σ.val x) ≠ eOfPM τ₀ (σ.val (τ₀.val x)) := fun h => by
    rcases (eOfPM_eq_iff τ₀ (σ.val x) (σ.val (τ₀.val x))).mp h with he | he
    · exact τ₀.ne_self x (σ.val.injective he)
    · exact h2 ((pmProd_two_iff τ₀ σ x).mpr he)
  refine Finset.mem_powersetCard.mpr ⟨fun a ha => ?_, ?_⟩
  · simp only [tripleOf, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> exact eOfPM_mem τ₀ _
  · unfold tripleOf
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]

lemma tripleOf_disjoint_fix {n : ℕ} (τ₀ σ : PM n) {x : Fin (2 * n)}
    (h1 : (τ₀.val * σ.val) x ≠ x) (_h2 : (τ₀.val * σ.val) ((τ₀.val * σ.val) x) ≠ x) :
    tripleOf τ₀ σ x ∩ fixEdgeSet τ₀ σ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
  obtain ⟨hT, hF⟩ := Finset.mem_inter.mp ha
  simp only [tripleOf, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl
  · exact h1 ((eOfPM_mem_fixEdgeSet_iff τ₀ σ x).mp hF)
  · have hp := (pmProd_fix_iff τ₀ σ _).mp ((eOfPM_mem_fixEdgeSet_iff τ₀ σ _).mp hF)
    rw [σ.apply_apply] at hp
    have := congrArg τ₀.val hp; rw [τ₀.apply_apply] at this
    exact h1 ((pmProd_fix_iff τ₀ σ x).mpr this.symm)
  · have hp := (pmProd_fix_iff τ₀ σ _).mp ((eOfPM_mem_fixEdgeSet_iff τ₀ σ _).mp hF)
    rw [σ.apply_apply] at hp
    have h' := congrArg σ.val (τ₀.val.injective hp); rw [σ.apply_apply] at h'
    exact h1 ((pmProd_fix_iff τ₀ σ x).mpr h')

/-- Count 2 (`T3c`): 6-cycles in `τ₀ ∪ σ`, card `r_3`. -/
lemma card_subM3_2 {n : ℕ} (μ : Nat.Partition n) {τ₀ σ : PM n} (hrel : pmRel μ τ₀ σ) :
    ((Finset.univ.filter (fun E' : PartialMatch n 3 => subMatch E'.val τ₀.val)).filter
      (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = 2)).card = partCount μ 3 := by
  rw [card_subM3_eq_powersetCard]
  let Sub2 := ((edgeSet τ₀.val).powersetCard 3).attach.filter (fun A => ot3OfA τ₀ σ A = 2)
  have hV3c : (pmV3c τ₀ σ).card = 6 * partCount μ 3 := card_threeCycle_pmRel μ hrel
  have h6 : (pmV3c τ₀ σ).card = 6 * Sub2.card := by
    have hmap : ∀ x ∈ pmV3c τ₀ σ,
        ∃ hT : tripleOf τ₀ σ x ∈ (edgeSet τ₀.val).powersetCard 3,
          (⟨tripleOf τ₀ σ x, hT⟩ : {A // A ∈ (edgeSet τ₀.val).powersetCard 3}) ∈ Sub2 := fun x hx => by
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hx).2
      have hT := tripleOf_mem_powersetCard τ₀ σ h1 h2
      refine ⟨hT, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩⟩
      obtain ⟨hFk, hFs, _⟩ := hksq_mkE3 τ₀ σ hT
      have hdisj := tripleOf_disjoint_fix τ₀ σ h1 h2
      have hS0 : ((mkE3 τ₀ (tripleOf τ₀ σ x) hT).val.support.filter
          (fun z => (restrictToSet (mkE3 τ₀ (tripleOf τ₀ σ x) hT).val.support σ).val z =
            (mkE3 τ₀ (tripleOf τ₀ σ x) hT).val z)).card = 0 := by
        rw [hFs, hdisj]; simp
      have hσ_in : ∀ z, eOfPM τ₀ z ∈ tripleOf τ₀ σ x → eOfPM τ₀ (σ.val z) ∈ tripleOf τ₀ σ x := fun z hz => by
        simp only [tripleOf, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with h | h | h
        · rcases (eOfPM_eq_iff τ₀ x z).mp h.symm with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rcases (eOfPM_eq_iff τ₀ (σ.val x) z).mp h.symm with rfl | rfl
          · rw [σ.apply_apply]; exact Or.inl rfl
          · have hπ3 := (pmProd_three_iff τ₀ σ x).mp h3
            change σ.val (τ₀.val (σ.val x)) = τ₀.val (σ.val (τ₀.val x)) at hπ3
            rw [hπ3, eOfPM_apply]; exact Or.inr (Or.inr rfl)
        · rcases (eOfPM_eq_iff τ₀ (σ.val (τ₀.val x)) z).mp h.symm with rfl | rfl
          · rw [σ.apply_apply, eOfPM_apply]; exact Or.inl rfl
          · have hπ3 := (pmProd_three_iff τ₀ σ x).mp h3
            change σ.val (τ₀.val (σ.val x)) = τ₀.val (σ.val (τ₀.val x)) at hπ3
            have hinv3 : σ.val (τ₀.val (σ.val (τ₀.val x))) = τ₀.val (σ.val x) := by
              rw [← hπ3, σ.apply_apply]
            rw [hinv3, eOfPM_apply]; exact Or.inr (Or.inl rfl)
      have hF6 : (restrictToSet (mkE3 τ₀ (tripleOf τ₀ σ x) hT).val.support σ).val.support.card = 6 := by
        rw [hFk]
        have hall : Finset.univ.filter (fun z => eOfPM τ₀ z ∈ tripleOf τ₀ σ x ∧ eOfPM τ₀ (σ.val z) ∈ tripleOf τ₀ σ x) =
            Finset.univ.filter (fun z => eOfPM τ₀ z ∈ tripleOf τ₀ σ x) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.1, fun hz => ⟨hz, hσ_in z hz⟩⟩
        rw [hall, card_filter_eOfPM τ₀ (Finset.mem_powersetCard.mp hT).1, (Finset.mem_powersetCard.mp hT).2]
      simp [ot3OfA, orbitType3, hF6, hS0]
    let toSub2 : Fin (2 * n) → Finset (Fin (2 * n)) := tripleOf τ₀ σ
    have hbij_im : ∀ A ∈ Sub2,
        Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A.1) ⊆ pmV3c τ₀ σ ∧
        ∀ z, eOfPM τ₀ z ∈ A.1 → tripleOf τ₀ σ z = A.1 := fun A hA => by
      have hot := (Finset.mem_filter.mp hA).2
      obtain ⟨hFk, hFs, _⟩ := hksq_mkE3 τ₀ σ A.2
      have hAsub := (Finset.mem_powersetCard.mp A.2).1
      have hA3 := (Finset.mem_powersetCard.mp A.2).2
      have hks : (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).val.support.card = 6 ∧
          (A.1 ∩ fixEdgeSet τ₀ σ).card ≠ 3 ∧ (A.1 ∩ fixEdgeSet τ₀ σ).card ≠ 1 := by
        have hs' : ((mkE3 τ₀ A.1 A.2).val.support.filter
            (fun z => (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).val z = (mkE3 τ₀ A.1 A.2).val z)).card =
            2 * (A.1 ∩ fixEdgeSet τ₀ σ).card := by
          rw [hFs, card_filter_eOfPM τ₀ (Finset.inter_subset_left.trans hAsub)]
        have hF_le : (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).val.support.card ≤ 6 := by
          have := Finset.card_le_card (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).prop.2
          rwa [(mkE3 τ₀ A.1 A.2).prop.2] at this
        have hFeven := even_card_support_of_involution (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).prop.1
        unfold ot3OfA orbitType3 at hot; dsimp only at hot; rw [hs'] at hot
        split_ifs at hot <;> (obtain ⟨m, hm⟩ := hFeven; omega)
      have hall : ∀ z, eOfPM τ₀ z ∈ A.1 → eOfPM τ₀ (σ.val z) ∈ A.1 := by
        have hF_eq : Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1) =
            Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A.1) := by
          refine Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩) ?_
          rw [← hFk, hks.1, card_filter_eOfPM τ₀ hAsub, hA3]
        intro z hz
        have hzin : z ∈ Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1) := by
          rw [hF_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
        exact (Finset.mem_filter.mp hzin).2.2
      have hdisj : A.1 ∩ fixEdgeSet τ₀ σ = ∅ := by
        have hs_le : (A.1 ∩ fixEdgeSet τ₀ σ).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans (by rw [hA3])
        have hne2 : (A.1 ∩ fixEdgeSet τ₀ σ).card ≠ 2 := fun hs2 => by
          have hrem1 : (A.1 \ (A.1 ∩ fixEdgeSet τ₀ σ)).card = 1 := by
            rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hA3, hs2]
          obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hrem1
          have hb_mem := hb_eq ▸ Finset.mem_singleton_self b
          have hb_inA := (Finset.mem_sdiff.mp hb_mem).1
          have hb_nfix : b ∉ fixEdgeSet τ₀ σ := fun hf => (Finset.mem_sdiff.mp hb_mem).2 (Finset.mem_inter.mpr ⟨hb_inA, hf⟩)
          have hbe : eOfPM τ₀ b = b := eOfPM_self τ₀ (hAsub hb_inA)
          have hσb_inA := hall b (hbe.symm ▸ hb_inA)
          have hσb_nf : eOfPM τ₀ (σ.val b) ∉ A.1 ∩ fixEdgeSet τ₀ σ := fun h => by
            have := eOfPM_σ_of_fix τ₀ σ (Finset.mem_inter.mp h).2; rw [σ.apply_apply, hbe] at this
            exact hb_nfix (this.symm ▸ (Finset.mem_inter.mp h).2)
          have hσb_b : eOfPM τ₀ (σ.val b) = b := Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_sdiff.mpr ⟨hσb_inA, hσb_nf⟩)
          rcases (eOfPM_eq_iff τ₀ b (σ.val b)).mp (hbe.trans hσb_b.symm) with h | h
          · exact σ.ne_self b h
          · exact hb_nfix (hbe ▸ (eOfPM_mem_fixEdgeSet_iff τ₀ σ b).mpr ((pmProd_fix_iff τ₀ σ b).mpr h))
        exact Finset.card_eq_zero.mp (by omega)
      have h12 : ∀ z, eOfPM τ₀ z ∈ A.1 → (τ₀.val * σ.val) z ≠ z ∧ (τ₀.val * σ.val) ((τ₀.val * σ.val) z) ≠ z := fun z hz => by
        have h1 : (τ₀.val * σ.val) z ≠ z := fun hp =>
          Finset.notMem_empty (eOfPM τ₀ z) (hdisj ▸ Finset.mem_inter.mpr ⟨hz, (eOfPM_mem_fixEdgeSet_iff τ₀ σ z).mpr hp⟩)
        refine ⟨h1, fun h2 => ?_⟩
        -- If z ∈ pmV2 then P = {eOf z, eOf (σ z)} ⊆ A.1 is a c4Pair, forcing the 3rd edge b ∈ A.1 \ P to be fixed!
        let P : Finset (Fin (2 * n)) := {eOfPM τ₀ z, eOfPM τ₀ (σ.val z)}
        have hP_c4 : P ∈ c4Pairs τ₀ σ := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
        have hPsub : P ⊆ A.1 := Finset.insert_subset_iff.mpr ⟨hz, Finset.singleton_subset_iff.mpr (hall z hz)⟩
        obtain ⟨_, hP2, hPin⟩ := c4Pairs_props τ₀ σ hP_c4
        have hrem : (A.1 \ P).card = 1 := by rw [Finset.card_sdiff_of_subset hPsub, hA3, hP2]
        obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hrem
        have hb_inA : b ∈ A.1 := (Finset.mem_sdiff.mp (hb_eq ▸ Finset.mem_singleton_self b)).1
        have hb_notP : b ∉ P := (Finset.mem_sdiff.mp (hb_eq ▸ Finset.mem_singleton_self b)).2
        have hbe : eOfPM τ₀ b = b := eOfPM_self τ₀ (hAsub hb_inA)
        have hσb_inA := hall b (hbe.symm ▸ hb_inA)
        have hσb_notP : eOfPM τ₀ (σ.val b) ∉ P := fun h => by
          have := (hPin (σ.val b) h).2; rw [σ.apply_apply, hbe] at this; exact hb_notP this
        have hσb_b : eOfPM τ₀ (σ.val b) = b := Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_sdiff.mpr ⟨hσb_inA, hσb_notP⟩)
        rcases (eOfPM_eq_iff τ₀ b (σ.val b)).mp (hbe.trans hσb_b.symm) with h | h
        · exact σ.ne_self b h
        · exact Finset.notMem_empty b (hdisj ▸ Finset.mem_inter.mpr ⟨hb_inA, hbe ▸ (eOfPM_mem_fixEdgeSet_iff τ₀ σ b).mpr ((pmProd_fix_iff τ₀ σ b).mpr h)⟩)
      have hTeq : ∀ z, eOfPM τ₀ z ∈ A.1 → tripleOf τ₀ σ z = A.1 := fun z hz => by
        obtain ⟨h1, h2⟩ := h12 z hz
        have hT := tripleOf_mem_powersetCard τ₀ σ h1 h2
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [hA3, (Finset.mem_powersetCard.mp hT).2])
        intro a ha; simp only [tripleOf, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact hz
        · exact hall z hz
        · exact hall (τ₀.val z) (by rw [eOfPM_apply]; exact hz)
      refine ⟨fun z hz => ?_, hTeq⟩
      have hzA := (Finset.mem_filter.mp hz).2
      obtain ⟨h1, h2⟩ := h12 z hzA
      have hT := hTeq z hzA
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, (pmProd_three_iff τ₀ σ z).mpr ?_⟩
      have hπz_inA : eOfPM τ₀ ((τ₀.val * σ.val) z) ∈ A.1 := by
        change eOfPM τ₀ (τ₀.val (σ.val z)) ∈ A.1; rw [eOfPM_apply]; exact hall z hzA
      have hσπz_inT : eOfPM τ₀ (σ.val ((τ₀.val * σ.val) z)) ∈ tripleOf τ₀ σ z := hT ▸ hall _ hπz_inA
      simp only [tripleOf, Finset.mem_insert, Finset.mem_singleton] at hσπz_inT
      rcases hσπz_inT with he | he | he
      · rcases (eOfPM_eq_iff τ₀ z _).mp he.symm with h | h
        · exfalso; have := congrArg σ.val h; rw [σ.apply_apply] at this; exact τ₀.ne_self (σ.val z) this
        · exfalso; exact h2 (by change τ₀.val (σ.val ((τ₀.val * σ.val) z)) = z; rw [h, τ₀.apply_apply])
      · rcases (eOfPM_eq_iff τ₀ (σ.val z) _).mp he.symm with h | h
        · exfalso; exact h1 (σ.val.injective h)
        · exfalso; exact σ.ne_self _ h
      · rcases (eOfPM_eq_iff τ₀ (σ.val (τ₀.val z)) _).mp he.symm with h | h
        · exfalso; have := σ.val.injective h
          change τ₀.val (σ.val z) = τ₀.val z at this
          exact σ.ne_self z (τ₀.val.injective this)
        · exact h
    let Sub2Img := Sub2.image Subtype.val
    have hSub2Img_card : Sub2Img.card = Sub2.card := Finset.card_image_of_injective _ Subtype.val_injective
    rw [← hSub2Img_card, Finset.card_eq_sum_card_fiberwise (f := tripleOf τ₀ σ) (s := pmV3c τ₀ σ) (t := Sub2Img) (fun x hx => by
      obtain ⟨hT, hmem⟩ := hmap x (Finset.mem_coe.mp hx)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨tripleOf τ₀ σ x, hT⟩, hmem, rfl⟩))]
    have h6f : ∀ B ∈ Sub2Img, ((pmV3c τ₀ σ).filter (fun x => tripleOf τ₀ σ x = B)).card = 6 := fun B hB => by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨hsubV3, hTeq⟩ := hbij_im A hA
      have hset : (pmV3c τ₀ σ).filter (fun x => tripleOf τ₀ σ x = A.1) = Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A.1) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, heq⟩ => heq ▸ Finset.mem_insert_self _ _,
               fun hz => ⟨hsubV3 (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩), hTeq z hz⟩⟩
      rw [hset, card_filter_eOfPM τ₀ (Finset.mem_powersetCard.mp A.2).1, (Finset.mem_powersetCard.mp A.2).2]
    rw [Finset.sum_congr rfl h6f, Finset.sum_const, smul_eq_mul, mul_comm]
  change Sub2.card = partCount μ 3
  omega

/-- Active vertices in `tripleOf τ₀ σ x` for `x ∈ pmVge4 τ₀ σ`. -/
lemma act_tripleOf_eq {n : ℕ} (τ₀ σ : PM n) {x : Fin (2 * n)} (hx : x ∈ pmVge4 τ₀ σ) :
    Finset.univ.filter (fun z => eOfPM τ₀ z ∈ tripleOf τ₀ σ x ∧ eOfPM τ₀ (σ.val z) ∈ tripleOf τ₀ σ x) =
      {x, τ₀.val x, σ.val x, σ.val (τ₀.val x)} := by
  obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hx).2
  ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, hσz⟩
    simp only [tripleOf, Finset.mem_insert, Finset.mem_singleton] at hz hσz
    rcases hz with h | h | h
    · rcases (eOfPM_eq_iff τ₀ x z).mp h.symm with rfl | rfl <;> simp
    · rcases (eOfPM_eq_iff τ₀ (σ.val x) z).mp h.symm with rfl | rfl
      · simp
      · exfalso; rcases hσz with h' | h' | h'
        · rcases (eOfPM_eq_iff τ₀ x _).mp h'.symm with he | he
          · have := congrArg σ.val he; rw [σ.apply_apply] at this; exact τ₀.ne_self (σ.val x) this
          · exact h2 (by change τ₀.val (σ.val (τ₀.val (σ.val x))) = x; rw [he, τ₀.apply_apply])
        · rcases (eOfPM_eq_iff τ₀ (σ.val x) _).mp h'.symm with he | he
          · exact h1 (by change τ₀.val (σ.val x) = x; exact σ.val.injective he)
          · exact σ.ne_self _ he
        · rcases (eOfPM_eq_iff τ₀ (σ.val (τ₀.val x)) _).mp h'.symm with he | he
          · exact σ.ne_self x (τ₀.val.injective (σ.val.injective he))
          · exact h3 ((pmProd_three_iff τ₀ σ x).mpr he)
    · rcases (eOfPM_eq_iff τ₀ (σ.val (τ₀.val x)) z).mp h.symm with rfl | rfl
      · simp
      · exfalso; rcases hσz with h' | h' | h'
        · rcases (eOfPM_eq_iff τ₀ x _).mp h'.symm with he | he
          · have h' := congrArg σ.val he; rw [σ.apply_apply] at h'
            have h'' := congrArg τ₀.val h'; rw [τ₀.apply_apply] at h''
            exact h2 ((pmProd_two_iff τ₀ σ x).mpr h'')
          · have := congrArg σ.val he; rw [σ.apply_apply] at this; exact τ₀.ne_self _ this
        · rcases (eOfPM_eq_iff τ₀ (σ.val x) _).mp h'.symm with he | he
          · have h' := congrArg τ₀.val (σ.val.injective he); rw [τ₀.apply_apply] at h'
            exact σ.ne_self (τ₀.val x) h'
          · exact h3 ((pmProd_three_iff τ₀ σ x).mpr (by have := congrArg σ.val he; rw [σ.apply_apply] at this; exact this.symm))
        · rcases (eOfPM_eq_iff τ₀ (σ.val (τ₀.val x)) _).mp h'.symm with he | he
          · have h' := τ₀.val.injective (σ.val.injective he)
            exact h1 ((pmProd_fix_iff τ₀ σ x).mpr (by have := congrArg σ.val h'; rw [σ.apply_apply] at this; exact this.symm))
          · exact σ.ne_self _ he
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by simp [tripleOf], by simp [tripleOf]⟩
    · exact ⟨by simp [tripleOf, eOfPM_apply], by simp [tripleOf]⟩
    · exact ⟨by simp [tripleOf], by simp [tripleOf, σ.apply_apply]⟩
    · exact ⟨by simp [tripleOf], by simp [tripleOf, σ.apply_apply, eOfPM_apply]⟩

/-- Count 6 (`T2d`): 2-paths across 3 edges of `τ₀`, card `n - r_1 - 2 r_2 - 3 r_3`. -/
lemma card_subM3_6 {n : ℕ} (μ : Nat.Partition n) {τ₀ σ : PM n} (hrel : pmRel μ τ₀ σ) :
    ((Finset.univ.filter (fun E' : PartialMatch n 3 => subMatch E'.val τ₀.val)).filter
      (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = 6)).card =
      n - partCount μ 1 - 2 * partCount μ 2 - 3 * partCount μ 3 := by
  rw [card_subM3_eq_powersetCard]
  let Sub6 := ((edgeSet τ₀.val).powersetCard 3).attach.filter (fun A => ot3OfA τ₀ σ A = 6)
  have hVge4 := card_pmVge4 μ hrel
  have h2 : (pmVge4 τ₀ σ).card = 2 * Sub6.card := by
    have hmap : ∀ x ∈ pmVge4 τ₀ σ,
        ∃ hT : tripleOf τ₀ σ x ∈ (edgeSet τ₀.val).powersetCard 3,
          (⟨tripleOf τ₀ σ x, hT⟩ : {A // A ∈ (edgeSet τ₀.val).powersetCard 3}) ∈ Sub6 := fun x hx => by
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hx).2
      have hT := tripleOf_mem_powersetCard τ₀ σ h1 h2
      refine ⟨hT, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩⟩
      obtain ⟨hFk, hFs, hFq⟩ := hksq_mkE3 τ₀ σ hT
      have hdisj := tripleOf_disjoint_fix τ₀ σ h1 h2
      have hS0 : ((mkE3 τ₀ (tripleOf τ₀ σ x) hT).val.support.filter
          (fun z => (restrictToSet (mkE3 τ₀ (tripleOf τ₀ σ x) hT).val.support σ).val z =
            (mkE3 τ₀ (tripleOf τ₀ σ x) hT).val z)).card = 0 := by
        rw [hFs, hdisj]; simp
      have hact := act_tripleOf_eq τ₀ σ hx
      have h4card : ({x, τ₀.val x, σ.val x, σ.val (τ₀.val x)} : Finset (Fin (2 * n))).card = 4 := by
        have hne1 : x ≠ σ.val (τ₀.val x) := fun h => h1 ((pmProd_fix_iff τ₀ σ x).mpr (by have := congrArg σ.val h; rwa [σ.apply_apply] at this))
        have hne2 : τ₀.val x ≠ σ.val x := fun h => h1 ((pmProd_fix_iff τ₀ σ x).mpr h.symm)
        have hne3 : σ.val x ≠ σ.val (τ₀.val x) := fun h => τ₀.ne_self x (σ.val.injective h).symm
        rw [Finset.card_insert_of_notMem (by simp [(τ₀.ne_self x).symm, (σ.ne_self x).symm, hne1]),
            Finset.card_insert_of_notMem (by simp [hne2, (σ.ne_self _).symm]),
            Finset.card_pair hne3]
      have hF4 : (restrictToSet (mkE3 τ₀ (tripleOf τ₀ σ x) hT).val.support σ).val.support.card = 4 := by
        rw [hFk, hact, h4card]
      have hQ0 : ((mkE3 τ₀ (tripleOf τ₀ σ x) hT).val.support.filter
          (fun z => (restrictToSet (mkE3 τ₀ (tripleOf τ₀ σ x) hT).val.support σ).val z ≠ z ∧
            (restrictToSet (mkE3 τ₀ (tripleOf τ₀ σ x) hT).val.support σ).val z ≠ (mkE3 τ₀ (tripleOf τ₀ σ x) hT).val z ∧
            (restrictToSet (mkE3 τ₀ (tripleOf τ₀ σ x) hT).val.support σ).val
              ((mkE3 τ₀ (tripleOf τ₀ σ x) hT).val ((restrictToSet (mkE3 τ₀ (tripleOf τ₀ σ x) hT).val.support σ).val z)) =
              (mkE3 τ₀ (tripleOf τ₀ σ x) hT).val z)).card = 0 := by
        rw [hFq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
        obtain ⟨hzV2, hz1, hz2⟩ := Finset.mem_filter.mp hz
        have hzin : z ∈ ({x, τ₀.val x, σ.val x, σ.val (τ₀.val x)} : Finset _) :=
          hact ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz1, hz2⟩
        have hz_2 := (Finset.mem_filter.mp hzV2).2.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzin
        rcases hzin with rfl | rfl | rfl | rfl
        · exact h2 hz_2
        · exact h2 (by have := pmProd_two_τ τ₀ σ hz_2; rwa [τ₀.apply_apply] at this)
        · exact h2 (by rw [pmProd_two_iff] at hz_2 ⊢; rw [σ.apply_apply] at hz_2
                       have := congrArg σ.val hz_2; rw [σ.apply_apply] at this; exact this.symm)
        · exact h2 (by
            have h' : σ.val (τ₀.val (σ.val (τ₀.val x))) = x := by
              have := (pmProd_two_iff τ₀ σ (σ.val (τ₀.val x))).mp hz_2
              rwa [σ.apply_apply, τ₀.apply_apply] at this
            have h'' : (τ₀.val * σ.val) ((τ₀.val * σ.val) (τ₀.val x)) = τ₀.val x := by
              change τ₀.val (σ.val (τ₀.val (σ.val (τ₀.val x)))) = τ₀.val x; rw [h']
            have h''' := pmProd_two_τ τ₀ σ h''; rwa [τ₀.apply_apply] at h''')
      simp [ot3OfA, orbitType3, hF4, hS0, hQ0]
    let Sub6Img := Sub6.image Subtype.val
    have hSub6Img_card : Sub6Img.card = Sub6.card := Finset.card_image_of_injective _ Subtype.val_injective
    rw [← hSub6Img_card, Finset.card_eq_sum_card_fiberwise (f := tripleOf τ₀ σ) (s := pmVge4 τ₀ σ) (t := Sub6Img) (fun x hx => by
      obtain ⟨hT, hmem⟩ := hmap x (Finset.mem_coe.mp hx)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨tripleOf τ₀ σ x, hT⟩, hmem, rfl⟩))]
    have h2f : ∀ B ∈ Sub6Img, ((pmVge4 τ₀ σ).filter (fun x => tripleOf τ₀ σ x = B)).card = 2 := fun B hB => by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      have hot := (Finset.mem_filter.mp hA).2
      obtain ⟨hFk, hFs, hFq⟩ := hksq_mkE3 τ₀ σ A.2
      have hAsub := (Finset.mem_powersetCard.mp A.2).1
      have hA3 := (Finset.mem_powersetCard.mp A.2).2
      have hksq : (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).val.support.card = 4 ∧
          (A.1 ∩ fixEdgeSet τ₀ σ).card = 0 ∧
          ((pmV2 τ₀ σ).filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1)).card < 4 := by
        have hs' : ((mkE3 τ₀ A.1 A.2).val.support.filter
            (fun z => (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).val z = (mkE3 τ₀ A.1 A.2).val z)).card =
            2 * (A.1 ∩ fixEdgeSet τ₀ σ).card := by
          rw [hFs, card_filter_eOfPM τ₀ (Finset.inter_subset_left.trans hAsub)]
        have hs_le : 2 * (A.1 ∩ fixEdgeSet τ₀ σ).card ≤
            (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).val.support.card := by
          rw [← hs', hFs, hFk]
          refine Finset.card_le_card fun z hz => ?_
          obtain ⟨hzA, hzF⟩ := Finset.mem_inter.mp (Finset.mem_filter.mp hz).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzA, by rw [eOfPM_σ_of_fix τ₀ σ hzF]; exact hzA⟩
        have hq_le : ((pmV2 τ₀ σ).filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1)).card ≤
            (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).val.support.card := by
          rw [hFk]; exact Finset.card_le_card (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        have hFeven := even_card_support_of_involution (restrictToSet (mkE3 τ₀ A.1 A.2).val.support σ).prop.1
        unfold ot3OfA orbitType3 at hot; dsimp only at hot; rw [hs', hFq] at hot
        split_ifs at hot <;> (obtain ⟨m, hm⟩ := hFeven; omega)
      -- Pigeonhole: 4 vertices of Act map via eOfPM τ₀ into A.1 (card 3), so some a ∈ A.1 has BOTH a, τ₀ a in Act!
      let Act := Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1)
      have hAct4 : Act.card = 4 := by
        change (Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1)).card = 4
        rw [← hFk, hksq.1]
      have hex_mid : ∃ a ∈ A.1, a ∈ Act ∧ τ₀.val a ∈ Act := by
        by_contra hnone; push Not at hnone
        have hle1 : ∀ a ∈ A.1, (Act.filter (fun z => eOfPM τ₀ z = a)).card ≤ 1 := fun a ha => by
          have ha_e := hAsub ha
          have hsub2 : Act.filter (fun z => eOfPM τ₀ z = a) ⊆ {a, τ₀.val a} := fun z hz => by
            have hza := (Finset.mem_filter.mp hz).2
            have := (eOfPM_eq_iff τ₀ a z).mp ((eOfPM_self τ₀ ha_e).trans hza.symm)
            simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
          by_cases ha1 : a ∈ Act
          · have ha2 : τ₀.val a ∉ Act := hnone a ha ha1
            have : Act.filter (fun z => eOfPM τ₀ z = a) ⊆ {a} := fun z hz => by
              have h2 := hsub2 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
              exact h2.resolve_right (fun h => ha2 (h ▸ (Finset.mem_filter.mp hz).1))
            exact (Finset.card_le_card this).trans (by simp)
          · have : Act.filter (fun z => eOfPM τ₀ z = a) ⊆ {τ₀.val a} := fun z hz => by
              have h2 := hsub2 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
              exact h2.resolve_left (fun h => ha1 (h ▸ (Finset.mem_filter.mp hz).1))
            exact (Finset.card_le_card this).trans (by simp)
        have hsum := Finset.card_eq_sum_card_fiberwise (f := eOfPM τ₀) (s := Act) (t := A.1)
          (fun z hz => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2.1)
        have hle3 : Act.card ≤ A.1.card := by
          rw [hsum]; calc ∑ b ∈ A.1, (Act.filter (fun z => eOfPM τ₀ z = b)).card
              ≤ ∑ _b ∈ A.1, 1 := Finset.sum_le_sum hle1
            _ = A.1.card := by simp
        omega
      obtain ⟨a, haA, haAct, hτaAct⟩ := hex_mid
      have hdisj : A.1 ∩ fixEdgeSet τ₀ σ = ∅ := Finset.card_eq_zero.mp hksq.2.1
      have ha_e : eOfPM τ₀ a = a := eOfPM_self τ₀ (hAsub haA)
      have ha1 : (τ₀.val * σ.val) a ≠ a := fun hp =>
        Finset.notMem_empty a (hdisj ▸ Finset.mem_inter.mpr ⟨haA, ha_e ▸ (eOfPM_mem_fixEdgeSet_iff τ₀ σ a).mpr hp⟩)
      have ha2 : (τ₀.val * σ.val) ((τ₀.val * σ.val) a) ≠ a := fun hp => by
        let P : Finset (Fin (2 * n)) := {eOfPM τ₀ a, eOfPM τ₀ (σ.val a)}
        have hP_c4 : P ∈ c4Pairs τ₀ σ := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, hp⟩)
        have hPsub : P ⊆ A.1 := Finset.insert_subset_iff.mpr ⟨(Finset.mem_filter.mp haAct).2.1,
          Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp haAct).2.2⟩
        obtain ⟨hsubP, hP2, hPin⟩ := c4Pairs_props τ₀ σ hP_c4
        have h4sub : Finset.univ.filter (fun z => eOfPM τ₀ z ∈ P) ⊆
            (pmV2 τ₀ σ).filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1) := fun z hz => by
          have hzP := (Finset.mem_filter.mp hz).2
          exact Finset.mem_filter.mpr ⟨(hPin z hzP).1, hPsub hzP, hPsub (hPin z hzP).2⟩
        have h4 := Finset.card_le_card h4sub
        rw [card_filter_eOfPM τ₀ (hsubP.trans Finset.sdiff_subset), hP2] at h4; omega
      have hTa : tripleOf τ₀ σ a = A.1 := by
        have hT := tripleOf_mem_powersetCard τ₀ σ ha1 ha2
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [hA3, (Finset.mem_powersetCard.mp hT).2])
        intro b hb; simp only [tripleOf, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · exact (Finset.mem_filter.mp haAct).2.1
        · exact (Finset.mem_filter.mp haAct).2.2
        · exact (Finset.mem_filter.mp hτaAct).2.2
      have ha3 : (τ₀.val * σ.val) ((τ₀.val * σ.val) ((τ₀.val * σ.val) a)) ≠ a := fun hp => by
        -- If a ∈ pmV3c then tripleOf a = A.1 would have ot3OfA = 2, contradicting hot = 6!
        have hπ3 := (pmProd_three_iff τ₀ σ a).mp hp
        change σ.val (τ₀.val (σ.val a)) = τ₀.val (σ.val (τ₀.val a)) at hπ3
        have hπa_in : τ₀.val (σ.val a) ∈ Act := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [eOfPM_apply]; exact (Finset.mem_filter.mp haAct).2.2
          · rw [hπ3, eOfPM_apply]; exact (Finset.mem_filter.mp hτaAct).2.2
        have h5sub : ({a, τ₀.val a, σ.val a, σ.val (τ₀.val a), τ₀.val (σ.val a)} : Finset _) ⊆ Act := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact haAct
          · exact hτaAct
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp haAct).2.2, by rw [σ.apply_apply]; exact (Finset.mem_filter.mp haAct).2.1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτaAct).2.2, by rw [σ.apply_apply]; exact (Finset.mem_filter.mp hτaAct).2.1⟩
          · exact hπa_in
        have h5card : ({a, τ₀.val a, σ.val a, σ.val (τ₀.val a), τ₀.val (σ.val a)} : Finset _).card = 5 := by
          have hne1 : a ≠ σ.val (τ₀.val a) := fun h => ha1 ((pmProd_fix_iff τ₀ σ a).mpr (by have := congrArg σ.val h; rwa [σ.apply_apply] at this))
          have hne2 : τ₀.val a ≠ σ.val a := fun h => ha1 ((pmProd_fix_iff τ₀ σ a).mpr h.symm)
          have hne3 : σ.val a ≠ σ.val (τ₀.val a) := fun h => τ₀.ne_self a (σ.val.injective h).symm
          have hne4 : σ.val (τ₀.val a) ≠ τ₀.val (σ.val a) := fun h => ha2 ((pmProd_two_iff τ₀ σ a).mpr h)
          have hne5 : τ₀.val a ≠ τ₀.val (σ.val a) := fun h => σ.ne_self a (τ₀.val.injective h).symm
          rw [Finset.card_insert_of_notMem (by simp [(τ₀.ne_self a).symm, (σ.ne_self a).symm, hne1, show a ≠ τ₀.val (σ.val a) from ha1.symm]),
              Finset.card_insert_of_notMem (by simp [hne2, (σ.ne_self _).symm, hne5]),
              Finset.card_insert_of_notMem (by simp [hne3, (τ₀.ne_self _).symm]),
              Finset.card_pair hne4]
        have := Finset.card_le_card h5sub; omega
      have ha_vge4 : a ∈ pmVge4 τ₀ σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, ha2, ha3⟩
      have hτa_vge4 : τ₀.val a ∈ pmVge4 τ₀ σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => ha1 (by have := pmProd_fix_τ τ₀ σ h; rwa [τ₀.apply_apply] at this),
        fun h => ha2 (by have := pmProd_two_τ τ₀ σ h; rwa [τ₀.apply_apply] at this),
        fun h => ha3 ((pmProd_three_iff τ₀ σ a).mpr (by
          have h' := (pmProd_three_iff τ₀ σ (τ₀.val a)).mp h
          rw [τ₀.apply_apply] at h'
          change σ.val (τ₀.val (σ.val (τ₀.val a))) = τ₀.val (σ.val a) at h'
          have h'' := congrArg σ.val h'; rw [σ.apply_apply] at h''; exact h''.symm))⟩
      have hset : (pmVge4 τ₀ σ).filter (fun x => tripleOf τ₀ σ x = A.1) = {a, τ₀.val a} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxV, hTx⟩
          have hxAct := act_tripleOf_eq τ₀ σ hxV
          rw [hTx] at hxAct
          have hxa : x ∈ Act := by
            change x ∈ Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1)
            rw [hxAct]; simp
          have hτxa : τ₀.val x ∈ Act := by
            change τ₀.val x ∈ Finset.univ.filter (fun z => eOfPM τ₀ z ∈ A.1 ∧ eOfPM τ₀ (σ.val z) ∈ A.1)
            rw [hxAct]; simp
          have hAct_a := act_tripleOf_eq τ₀ σ ha_vge4; rw [hTa] at hAct_a
          have hxin : x ∈ ({a, τ₀.val a, σ.val a, σ.val (τ₀.val a)} : Finset _) := by rw [← hAct_a]; exact hxa
          have hτxin : τ₀.val x ∈ ({a, τ₀.val a, σ.val a, σ.val (τ₀.val a)} : Finset _) := by rw [← hAct_a]; exact hτxa
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxin hτxin
          rcases hxin with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; rcases hτxin with h | h | h | h
            · exact ha1 h
            · exact σ.ne_self a (τ₀.val.injective h)
            · exact τ₀.ne_self _ h
            · exact ha2 ((pmProd_two_iff τ₀ σ a).mpr h.symm)
          · exfalso; rcases hτxin with h | h | h | h
            · have := congrArg τ₀.val h; rw [τ₀.apply_apply] at this; exact σ.ne_self _ this
            · have h' := τ₀.val.injective h
              exact ha1 ((pmProd_fix_iff τ₀ σ a).mpr (by have := congrArg σ.val h'; rw [σ.apply_apply] at this; exact this.symm))
            · exact ha2 ((pmProd_two_iff τ₀ σ a).mpr (by have := congrArg τ₀.val h; rwa [τ₀.apply_apply] at this))
            · exact τ₀.ne_self _ h
        · rintro (rfl | rfl)
          · exact ⟨ha_vge4, hTa⟩
          · refine ⟨hτa_vge4, ?_⟩
            unfold tripleOf; rw [eOfPM_apply, τ₀.apply_apply, ← hTa]
            unfold tripleOf; rw [Finset.pair_comm]
      rw [hset, Finset.card_pair (τ₀.ne_self a).symm]
    rw [Finset.sum_congr rfl h2f, Finset.sum_const, smul_eq_mul, mul_comm]
  change Sub6.card = n - partCount μ 1 - 2 * partCount μ 2 - 3 * partCount μ 3
  omega

/-- Real cast identity `(Nat.choose k 3 : ℝ) = k * (k - 1) * (k - 2) / 6` for all `k : ℕ`. -/
lemma choose_three_cast_real (k : ℕ) :
    (Nat.choose k 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 := by
  match k with
  | 0 => norm_num
  | 1 => simp [Nat.choose]
  | 2 => simp [Nat.choose]
  | m + 3 =>
    have hnat : (m + 1) * ((m + 2) * (m + 3)) = 6 * Nat.choose (m + 3) 3 := by
      have h := Nat.descFactorial_eq_factorial_mul_choose (m + 3) 3
      simpa [Nat.descFactorial_succ, Nat.factorial] using h
    have hR : (((m + 1 : ℕ) : ℝ)) * ((((m + 2 : ℕ) : ℝ)) * (((m + 3 : ℕ) : ℝ))) = 6 * (Nat.choose (m + 3) 3 : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR ⊢; linarith

lemma choose_two_cast_real (k : ℕ) :
    (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  match k with
  | 0 => norm_num
  | 1 => simp [Nat.choose]
  | m + 2 =>
    have hnat : (m + 1) * (m + 2) = 2 * Nat.choose (m + 2) 2 := by
      have h := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 2
      simpa [Nat.descFactorial_succ, Nat.factorial] using h
    have hR : (((m + 1 : ℕ) : ℝ)) * (((m + 2 : ℕ) : ℝ)) = 2 * (Nat.choose (m + 2) 2 : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR ⊢; linarith

lemma sum_fin10 (f : Fin 10 → ℝ) :
    (∑ k : Fin 10, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have huniv : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

/-- Universal exact evaluation of `(relFiber μ τ₀ E.val.support F).card` for `r = 3` (`n ≥ 3`). -/
theorem card_relFiber_r3 {n : ℕ} (hn : 3 ≤ n) (μ : Nat.Partition n) (E : PartialMatch n 3)
    {τ₀ : PM n} (hτ₀ : subMatch E.val τ₀.val) (F : MatchOn E.val.support) :
    ((relFiber μ τ₀ E.val.support F).card : ℝ) =
      (valency n μ : ℝ) *
        (match orbitType3 E F with
         | 0 => P3a n μ | 1 => P3b n μ | 2 => P3c n μ | 3 => P2a n μ | 4 => P2b n μ
         | 5 => P2c n μ | 6 => P2d n μ | 7 => P1a n μ | 8 => P1b n μ | 9 => P0 n μ) := by
  let SubM3 := Finset.univ.filter (fun E' : PartialMatch n 3 => subMatch E'.val τ₀.val)
  have hSubM3_card : SubM3.card = Nat.choose n 3 := card_subMatch_PM τ₀
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hch3_ne : (Nat.choose n 3 : ℝ) ≠ 0 := by rw [choose_three_cast_real]; positivity
  let nbrs := Finset.univ.filter (fun σ : PM n => pmRel μ τ₀ σ)
  have hnbrs_card : nbrs.card = valency n μ := card_filter_pmRel μ τ₀
  -- Double-counting helper for any orbit type `t : Fin 10` and `F' : MatchOn E.val.support`:
  have hdc : ∀ (t : Fin 10) (m : ℕ) (F' : MatchOn E.val.support), orbitType3 E F' = t →
      (∀ E' : PartialMatch n 3, (Finset.univ.filter (fun F'' : MatchOn E'.val.support => orbitType3 E' F'' = t)).card = m) →
      ((Nat.choose n 3 : ℕ) : ℝ) * (m : ℝ) * ((relFiber μ τ₀ E.val.support F').card : ℝ) =
        ∑ σ ∈ nbrs, ((SubM3.filter (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = t)).card : ℝ) := by
    intro t m F' hFt hm
    have hnat : Nat.choose n 3 * m * (relFiber μ τ₀ E.val.support F').card =
        ∑ σ ∈ nbrs, (SubM3.filter (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = t)).card := by
      have hlhs : ∑ E' ∈ SubM3, ∑ F'' ∈ Finset.univ.filter (fun F'' : MatchOn E'.val.support => orbitType3 E' F'' = t),
            (relFiber μ τ₀ E'.val.support F'').card =
          Nat.choose n 3 * m * (relFiber μ τ₀ E.val.support F').card := by
        have hinner : ∀ E' ∈ SubM3,
            ∑ F'' ∈ Finset.univ.filter (fun F'' : MatchOn E'.val.support => orbitType3 E' F'' = t),
              (relFiber μ τ₀ E'.val.support F'').card =
            m * (relFiber μ τ₀ E.val.support F').card := fun E' hE' => by
          have hcongr : ∀ F'' ∈ Finset.univ.filter (fun F'' : MatchOn E'.val.support => orbitType3 E' F'' = t),
              (relFiber μ τ₀ E'.val.support F'').card = (relFiber μ τ₀ E.val.support F').card := fun F'' hF'' =>
            card_relFiber_eq_of_orbitType3 μ τ₀ (Finset.mem_filter.mp hE').2 hτ₀ ((Finset.mem_filter.mp hF'').2.trans hFt.symm)
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hm E']
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hSubM3_card, mul_assoc]
      rw [← hlhs]
      have hswap : ∀ E' ∈ SubM3,
          ∑ F'' ∈ Finset.univ.filter (fun F'' : MatchOn E'.val.support => orbitType3 E' F'' = t),
            (relFiber μ τ₀ E'.val.support F'').card =
          (nbrs.filter (fun σ => orbitType3 E' (restrictToSet E'.val.support σ) = t)).card := fun E' _ => by
        symm
        refine (Finset.card_eq_sum_card_fiberwise (f := fun σ => restrictToSet E'.val.support σ) (fun σ hσ => by
          rw [Finset.mem_coe] at hσ ⊢
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩)).trans
          (Finset.sum_congr rfl fun F'' hF'' => ?_)
        congr 1; ext σ
        simp only [nbrs, relFiber, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.symm ▸ (Finset.mem_filter.mp hF'').2⟩, h2⟩⟩
      rw [Finset.sum_congr rfl hswap]; simp_rw [Finset.card_filter]; exact Finset.sum_comm
    exact_mod_cast hnat
  -- Types 0..6 via `card_subM3_0..6`:
  have h0 : ∀ F' : MatchOn E.val.support, orbitType3 E F' = 0 →
      ((relFiber μ τ₀ E.val.support F').card : ℝ) = (valency n μ : ℝ) * P3a n μ := fun F' hF' => by
    have hEq := hdc 0 1 F' hF' (fun E' => (card_orbitType3 E').1)
    have hrhs : ∑ σ ∈ nbrs, ((SubM3.filter (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = 0)).card : ℝ) =
        (valency n μ : ℝ) * (Nat.choose (partCount μ 1) 3 : ℝ) := by
      rw [Finset.sum_congr rfl fun σ hσ => by rw [card_subM3_0 μ (Finset.mem_filter.mp hσ).2],
          Finset.sum_const, nsmul_eq_mul, hnbrs_card]
    rw [hrhs, choose_three_cast_real n, choose_three_cast_real (partCount μ 1)] at hEq
    unfold P3a; simp only [Nat.cast_one, mul_one] at hEq
    apply mul_left_cancel₀ (show (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 ≠ 0 by positivity)
    rw [hEq]; field_simp [hn0, hn1, hn2]
  have h1 : ∀ F' : MatchOn E.val.support, orbitType3 E F' = 1 →
      ((relFiber μ τ₀ E.val.support F').card : ℝ) = (valency n μ : ℝ) * P3b n μ := fun F' hF' => by
    have hEq := hdc 1 6 F' hF' (fun E' => (card_orbitType3 E').2.1)
    have hrhs : ∑ σ ∈ nbrs, ((SubM3.filter (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = 1)).card : ℝ) =
        (valency n μ : ℝ) * ((partCount μ 1 : ℝ) * (partCount μ 2 : ℝ)) := by
      rw [Finset.sum_congr rfl fun σ hσ => by rw [card_subM3_1 μ (Finset.mem_filter.mp hσ).2, Nat.cast_mul],
          Finset.sum_const, nsmul_eq_mul, hnbrs_card]
    rw [hrhs, choose_three_cast_real n] at hEq; unfold P3b; push_cast at hEq ⊢
    apply mul_left_cancel₀ (show (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≠ 0 by positivity)
    have h6 : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by ring
    rw [h6] at hEq; rw [hEq]; field_simp [hn0, hn1, hn2]
  have h2 : ∀ F' : MatchOn E.val.support, orbitType3 E F' = 2 →
      ((relFiber μ τ₀ E.val.support F').card : ℝ) = (valency n μ : ℝ) * P3c n μ := fun F' hF' => by
    have hEq := hdc 2 8 F' hF' (fun E' => (card_orbitType3 E').2.2.1)
    have hrhs : ∑ σ ∈ nbrs, ((SubM3.filter (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = 2)).card : ℝ) =
        (valency n μ : ℝ) * (partCount μ 3 : ℝ) := by
      rw [Finset.sum_congr rfl fun σ hσ => by rw [card_subM3_2 μ (Finset.mem_filter.mp hσ).2],
          Finset.sum_const, nsmul_eq_mul, hnbrs_card]
    rw [hrhs, choose_three_cast_real n] at hEq; unfold P3c; push_cast at hEq ⊢
    apply mul_left_cancel₀ (show 4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 3 ≠ 0 by positivity)
    have h8 : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 * 8 = 4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 3 := by ring
    rw [h8] at hEq; rw [hEq]; field_simp [hn0, hn1, hn2]
  have h3 : ∀ F' : MatchOn E.val.support, orbitType3 E F' = 3 →
      ((relFiber μ τ₀ E.val.support F').card : ℝ) = (valency n μ : ℝ) * P2a n μ := fun F' hF' => by
    have hEq := hdc 3 3 F' hF' (fun E' => (card_orbitType3 E').2.2.2.1)
    have hrhs : ∑ σ ∈ nbrs, ((SubM3.filter (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = 3)).card : ℝ) =
        (valency n μ : ℝ) * ((Nat.choose (partCount μ 1) 2 : ℝ) * ((n : ℝ) - (partCount μ 1 : ℝ))) := by
      rw [Finset.sum_congr rfl fun σ hσ => by
            rw [card_subM3_3 μ (Finset.mem_filter.mp hσ).2, Nat.cast_mul, Nat.cast_sub (partCount_one_le μ)],
          Finset.sum_const, nsmul_eq_mul, hnbrs_card]
    rw [hrhs, choose_three_cast_real n, choose_two_cast_real (partCount μ 1)] at hEq; unfold P2a; push_cast at hEq ⊢
    apply mul_left_cancel₀ (show (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 ≠ 0 by positivity)
    have h3' : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 * 3 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by ring
    rw [h3'] at hEq; rw [hEq]; field_simp [hn0, hn1, hn2]
  have h4 : ∀ F' : MatchOn E.val.support, orbitType3 E F' = 4 →
      ((relFiber μ τ₀ E.val.support F').card : ℝ) = (valency n μ : ℝ) * P2b n μ := fun F' hF' => by
    have hEq := hdc 4 6 F' hF' (fun E' => (card_orbitType3 E').2.2.2.2.1)
    have hrhs : ∑ σ ∈ nbrs, ((SubM3.filter (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = 4)).card : ℝ) =
        (valency n μ : ℝ) * ((partCount μ 2 : ℝ) * ((n : ℝ) - 2 - (partCount μ 1 : ℝ))) := by
      have hcast : ((partCount μ 2 * (n - 2 - partCount μ 1) : ℕ) : ℝ) =
          (partCount μ 2 : ℝ) * ((n : ℝ) - 2 - (partCount μ 1 : ℝ)) := by
        by_cases hr2 : partCount μ 2 = 0
        · simp [hr2]
        · have hle := partCount_sum_123_le μ
          rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [Finset.sum_congr rfl fun σ hσ => by rw [card_subM3_4 μ (Finset.mem_filter.mp hσ).2, hcast],
          Finset.sum_const, nsmul_eq_mul, hnbrs_card]
    rw [hrhs, choose_three_cast_real n] at hEq; unfold P2b; push_cast at hEq ⊢
    apply mul_left_cancel₀ (show (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≠ 0 by positivity)
    have h6 : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by ring
    rw [h6] at hEq; rw [hEq]; field_simp [hn0, hn1, hn2]
  have h5 : ∀ F' : MatchOn E.val.support, orbitType3 E F' = 5 →
      ((relFiber μ τ₀ E.val.support F').card : ℝ) = (valency n μ : ℝ) * P2c n μ := fun F' hF' => by
    have hEq := hdc 5 12 F' hF' (fun E' => (card_orbitType3 E').2.2.2.2.2.1)
    have hle := partCount_sum_123_le μ
    have hrhs : ∑ σ ∈ nbrs, ((SubM3.filter (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = 5)).card : ℝ) =
        (valency n μ : ℝ) * ((partCount μ 1 : ℝ) * ((n : ℝ) - (partCount μ 1 : ℝ) - 2 * (partCount μ 2 : ℝ))) := by
      rw [Finset.sum_congr rfl fun σ hσ => by
            rw [card_subM3_5 μ (Finset.mem_filter.mp hσ).2, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul],
          Finset.sum_const, nsmul_eq_mul, hnbrs_card]; push_cast; ring
    rw [hrhs, choose_three_cast_real n] at hEq; unfold P2c; push_cast at hEq ⊢
    apply mul_left_cancel₀ (show 2 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≠ 0 by positivity)
    have h12 : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 * 12 = 2 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by ring
    rw [h12] at hEq; rw [hEq]; field_simp [hn0, hn1, hn2]
  have h6 : ∀ F' : MatchOn E.val.support, orbitType3 E F' = 6 →
      ((relFiber μ τ₀ E.val.support F').card : ℝ) = (valency n μ : ℝ) * P2d n μ := fun F' hF' => by
    have hEq := hdc 6 24 F' hF' (fun E' => (card_orbitType3 E').2.2.2.2.2.2.1)
    have hle := partCount_sum_123_le μ
    have hrhs : ∑ σ ∈ nbrs, ((SubM3.filter (fun E' => orbitType3 E' (restrictToSet E'.val.support σ) = 6)).card : ℝ) =
        (valency n μ : ℝ) * ((n : ℝ) - (partCount μ 1 : ℝ) - 2 * (partCount μ 2 : ℝ) - 3 * (partCount μ 3 : ℝ)) := by
      rw [Finset.sum_congr rfl fun σ hσ => by
            rw [card_subM3_6 μ (Finset.mem_filter.mp hσ).2, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul],
          Finset.sum_const, nsmul_eq_mul, hnbrs_card]; push_cast; ring
    rw [hrhs, choose_three_cast_real n] at hEq; unfold P2d; push_cast at hEq ⊢
    apply mul_left_cancel₀ (show 4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≠ 0 by positivity)
    have h24 : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 * 24 = 4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by ring
    rw [h24] at hEq; rw [hEq]; field_simp [hn0, hn1, hn2]
  -- Marginal edge helper for types 7 (`T1a`) and 8 (`T1b`) using `L0_A_op_indB`:
  obtain ⟨ι, hinj, himg, hEι⟩ := E.exists_six_of_three
  have hmarg : ∀ (i j : Fin 6) (hij : i ≠ j),
      let e := edgeMatch (ι i) (ι j) (hinj.ne hij)
      (A_op μ (indB e) τ₀ : ℝ) =
        ∑ k : Fin 10, ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => F'.val (ι i) = ι j ∧ orbitType3 E F' = k),
          ((relFiber μ τ₀ E.val.support F').card : ℝ) := by
    intro i j hij e
    have hAe : A_op μ (indB e) τ₀ = ((nbrs.filter (fun σ => σ.val (ι i) = ι j)).card : ℝ) := by
      rw [A_op_apply]
      have hs : ∑ σ : PM n, (if pmRel μ τ₀ σ then indB e σ else 0) =
          ∑ σ : PM n, if pmRel μ τ₀ σ ∧ σ.val (ι i) = ι j then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [indB_apply]
        have hiff : subMatch e.val σ.val ↔ σ.val (ι i) = ι j := by
          constructor
          · intro hsub
            have hm : ι i ∈ e.val.support := by rw [edgeMatch_val, Equiv.Perm.support_swap (hinj.ne hij)]; simp
            exact (hsub (ι i) hm).trans (by rw [edgeMatch_val, Equiv.swap_apply_left])
          · intro heq x hx
            rw [edgeMatch_val, Equiv.Perm.support_swap (hinj.ne hij)] at hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · rw [edgeMatch_val, Equiv.swap_apply_left]; exact heq
            · rw [edgeMatch_val, Equiv.swap_apply_right, ← heq, σ.apply_apply]
        by_cases h1 : pmRel μ τ₀ σ <;> by_cases h2 : σ.val (ι i) = ι j <;> simp [h1, h2, hiff]
      rw [hs, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext σ; simp [nbrs]
    have hfib : (nbrs.filter (fun σ => σ.val (ι i) = ι j)).card =
        ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => F'.val (ι i) = ι j),
          (relFiber μ τ₀ E.val.support F').card := by
      have hiS : ι i ∈ E.val.support := himg ▸ Finset.mem_image_of_mem ι (Finset.mem_univ i)
      have hjS : ι j ∈ E.val.support := himg ▸ Finset.mem_image_of_mem ι (Finset.mem_univ j)
      refine (Finset.card_eq_sum_card_fiberwise (f := fun σ => restrictToSet E.val.support σ) (fun σ hσ => by
        rw [Finset.mem_coe] at hσ ⊢
        have hσeq := (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [restrictToSet_apply]; simp [hiS, hσeq, hjS])).trans (Finset.sum_congr rfl fun F' hF' => ?_)
      congr 1; ext σ
      simp only [nbrs, relFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have hF'eq := (Finset.mem_filter.mp hF').2
        have hreq := Equiv.Perm.ext_iff.mp (congrArg Subtype.val h2) (ι i)
        rw [restrictToSet_apply] at hreq
        have hσeq : σ.val (ι i) = ι j := by
          by_cases hc : ι i ∈ E.val.support ∧ σ.val (ι i) ∈ E.val.support
          · simp only [hc] at hreq; exact hreq.trans hF'eq
          · simp only [hc, ↓reduceIte] at hreq; exact absurd (hreq.trans hF'eq) (hinj.ne hij)
        exact ⟨⟨h1, hσeq⟩, h2⟩
    rw [hAe, hfib, Nat.cast_sum]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := orbitType3 E) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr (by ext F'; simp [and_comm]) fun _ _ => rfl
  have hbij_cond : ∀ (p : Tuple6 → Bool) (P : MatchOn E.val.support → Prop) [DecidablePred P],
      (∀ F' : MatchOn E.val.support, P F' ↔ p (pullT6 ι hinj himg F') = true) →
      ∀ k : Fin 10, (Finset.univ.filter (fun F' : MatchOn E.val.support => P F' ∧ orbitType3 E F' = k)).card =
        inv6List.countP (fun t => p t && (ot3T6 t == k)) := fun p P _ hP k => by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (inv6List_nodup.filter _)]
    refine Finset.card_bij (fun F' _ => pullT6 ι hinj himg F') ?_ ?_ ?_
    · intro F' hF'
      obtain ⟨hPF, hot⟩ := (Finset.mem_filter.mp hF').2
      rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
      exact ⟨pullT6_mem_inv6List hinj himg F', (hP F').mp hPF, (ot3T6_pullT6 hinj himg hEι F').trans hot⟩
    · intro F1 _ F2 _ heq
      have := congrArg (fun t => if ht : t ∈ inv6List then pushMatch6 ι hinj himg t ht else F1) heq
      simp only [pullT6_mem_inv6List, ↓reduceDIte, pushMatch6_pullT6] at this; exact this
    · intro t ht
      rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at ht
      refine ⟨pushMatch6 ι hinj himg t ht.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, pullT6_pushMatch6 hinj himg t ht.1⟩
      · rw [hP, pullT6_pushMatch6]; exact ht.2.1
      · rw [← ot3T6_pullT6 hinj himg hEι, pullT6_pushMatch6]; exact ht.2.2
  -- Type 7 (`T1a`): marginal on shared edge (ι 0, ι 1)
  have h7 : ∀ F' : MatchOn E.val.support, orbitType3 E F' = 7 →
      ((relFiber μ τ₀ E.val.support F').card : ℝ) = (valency n μ : ℝ) * P1a n μ := fun F' hF' => by
    have hm := hmarg 0 1 (by decide)
    let e0 := edgeMatch (ι 0) (ι 1) (hinj.ne (by decide))
    have he0_sub : subMatch e0.val τ₀.val := fun x hx => by
      rw [edgeMatch_val, Equiv.Perm.support_swap (hinj.ne (by decide))] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [hτ₀ (ι 0) (himg ▸ Finset.mem_image_of_mem ι (Finset.mem_univ 0)), hEι 0, edgeMatch_val, Equiv.swap_apply_left]; rfl
      · rw [hτ₀ (ι 1) (himg ▸ Finset.mem_image_of_mem ι (Finset.mem_univ 1)), hEι 1, edgeMatch_val, Equiv.swap_apply_right]; rfl
    have hlhs : A_op μ (indB e0) τ₀ = (valency n μ : ℝ) * ((partCount μ 1 : ℝ) / (n : ℝ)) := by
      rw [L0_A_op_indB (by omega : 2 ≤ n) μ e0]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, indB_apply, he0_sub, ↓reduceIte, onesPM_apply, mul_one]
      unfold omegaW1; field_simp [hn0, hn1]; ring
    have hcnt : ∀ k : Fin 10,
        (Finset.univ.filter (fun G : MatchOn E.val.support => G.val (ι 0) = ι 1 ∧ orbitType3 E G = k)).card =
          inv6List.countP (fun t => t.1 == 1 && (ot3T6 t == k)) :=
      hbij_cond (fun t => t.1 == 1) (fun G => G.val (ι 0) = ι 1) (fun G => by
        rw [beq_iff_eq]; unfold pullT6 mkT6
        have := pullMatch6_apply hinj himg G 0
        exact ⟨fun h => hinj (this.trans h), fun h => this.symm.trans (congrArg ι h)⟩)
    dsimp only at hm; rw [hlhs] at hm
    have hsum10 : ∀ k : Fin 10, k ≠ 7 → k ≠ 8 → k ≠ 9 →
        ∑ G ∈ Finset.univ.filter (fun G : MatchOn E.val.support => G.val (ι 0) = ι 1 ∧ orbitType3 E G = k),
          ((relFiber μ τ₀ E.val.support G).card : ℝ) =
        ((inv6List.countP (fun t => t.1 == 1 && (ot3T6 t == k)) : ℕ) : ℝ) *
          ((valency n μ : ℝ) * match k with
            | 0 => P3a n μ | 1 => P3b n μ | 2 => P3c n μ | 3 => P2a n μ | 4 => P2b n μ
            | 5 => P2c n μ | 6 => P2d n μ | _ => 0) := fun k hk7 hk8 hk9 => by
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
        fin_cases k <;> simp at hk7 hk8 hk9 ⊢
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Finset.sum_congr rfl fun G hG => h0 G (Finset.mem_filter.mp hG).2.2, Finset.sum_const, nsmul_eq_mul, hcnt 0]; rfl
      · rw [Finset.sum_congr rfl fun G hG => h1 G (Finset.mem_filter.mp hG).2.2, Finset.sum_const, nsmul_eq_mul, hcnt 1]; rfl
      · rw [Finset.sum_congr rfl fun G hG => h2 G (Finset.mem_filter.mp hG).2.2, Finset.sum_const, nsmul_eq_mul, hcnt 2]; rfl
      · rw [Finset.sum_congr rfl fun G hG => h3 G (Finset.mem_filter.mp hG).2.2, Finset.sum_const, nsmul_eq_mul, hcnt 3]; rfl
      · rw [Finset.sum_congr rfl fun G hG => h4 G (Finset.mem_filter.mp hG).2.2, Finset.sum_const, nsmul_eq_mul, hcnt 4]; rfl
      · rw [Finset.sum_congr rfl fun G hG => h5 G (Finset.mem_filter.mp hG).2.2, Finset.sum_const, nsmul_eq_mul, hcnt 5]; rfl
      · rw [Finset.sum_congr rfl fun G hG => h6 G (Finset.mem_filter.mp hG).2.2, Finset.sum_const, nsmul_eq_mul, hcnt 6]; rfl
    have hsum7 : ∑ G ∈ Finset.univ.filter (fun G : MatchOn E.val.support => G.val (ι 0) = ι 1 ∧ orbitType3 E G = 7),
        ((relFiber μ τ₀ E.val.support G).card : ℝ) = ((relFiber μ τ₀ E.val.support F').card : ℝ) := by
      rw [Finset.sum_congr rfl fun G hG => congrArg (Nat.cast (R := ℝ))
            (card_relFiber_eq_of_orbitType3 μ τ₀ hτ₀ hτ₀ ((Finset.mem_filter.mp hG).2.2.trans hF'.symm)),
          Finset.sum_const, nsmul_eq_mul, hcnt 7, card_inv6_edge01_ot3.2.2.2.2.2.2.2.1]; simp
    have hsum8 : ∑ G ∈ Finset.univ.filter (fun G : MatchOn E.val.support => G.val (ι 0) = ι 1 ∧ orbitType3 E G = 8),
        ((relFiber μ τ₀ E.val.support G).card : ℝ) = 0 := by
      have hem := Finset.card_eq_zero.mp ((hcnt 8).trans card_inv6_edge01_ot3.2.2.2.2.2.2.2.2.1)
      rw [hem]; simp
    have hsum9 : ∑ G ∈ Finset.univ.filter (fun G : MatchOn E.val.support => G.val (ι 0) = ι 1 ∧ orbitType3 E G = 9),
        ((relFiber μ τ₀ E.val.support G).card : ℝ) = 0 := by
      have hem := Finset.card_eq_zero.mp ((hcnt 9).trans card_inv6_edge01_ot3.2.2.2.2.2.2.2.2.2)
      rw [hem]; simp
    rw [sum_fin10, hsum10 0 (by decide) (by decide) (by decide), hsum10 1 (by decide) (by decide) (by decide),
        hsum10 2 (by decide) (by decide) (by decide), hsum10 3 (by decide) (by decide) (by decide),
        hsum10 4 (by decide) (by decide) (by decide), hsum10 5 (by decide) (by decide) (by decide),
        hsum10 6 (by decide) (by decide) (by decide), hsum7, hsum8, hsum9,
        card_inv6_edge01_ot3.1, card_inv6_edge01_ot3.2.1, card_inv6_edge01_ot3.2.2.1,
        card_inv6_edge01_ot3.2.2.2.1, card_inv6_edge01_ot3.2.2.2.2.1,
        card_inv6_edge01_ot3.2.2.2.2.2.1, card_inv6_edge01_ot3.2.2.2.2.2.2.1] at hm
    unfold P1a; push_cast at hm; linarith
  -- Type 8 (`T1b`): marginal on cross edge (ι 1, ι 2)
  have h8 : ∀ F' : MatchOn E.val.support, orbitType3 E F' = 8 →
      ((relFiber μ τ₀ E.val.support F').card : ℝ) = (valency n μ : ℝ) * P1b n μ := fun F' hF' => by
    have hm := hmarg 1 2 (by decide)
    let f0 := edgeMatch (ι 1) (ι 2) (hinj.ne (by decide))
    have hf0_nsub : ¬ subMatch f0.val τ₀.val := fun hs => by
      have hm1 : ι 1 ∈ f0.val.support := by rw [edgeMatch_val, Equiv.Perm.support_swap (hinj.ne (by decide))]; simp
      have h1' := (hs (ι 1) hm1).trans (by rw [edgeMatch_val, Equiv.swap_apply_left])
      have h2' : τ₀.val (ι 1) = ι 0 := (hτ₀ (ι 1) (himg ▸ Finset.mem_image_of_mem ι (Finset.mem_univ 1))).trans (hEι 1)
      exact hinj.ne (by decide : (0 : Fin 6) ≠ 2) (h2'.symm.trans h1')
    have hlhs : A_op μ (indB f0) τ₀ = (valency n μ : ℝ) * (((n : ℝ) - (partCount μ 1 : ℝ)) / (2 * (n : ℝ) * ((n : ℝ) - 1))) := by
      rw [L0_A_op_indB (by omega : 2 ≤ n) μ f0]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, indB_apply, hf0_nsub, ↓reduceIte, onesPM_apply, mul_zero, zero_add, mul_one]
      ring
    have hcnt : ∀ k : Fin 10,
        (Finset.univ.filter (fun G : MatchOn E.val.support => G.val (ι 1) = ι 2 ∧ orbitType3 E G = k)).card =
          inv6List.countP (fun t => t.2.1 == 2 && (ot3T6 t == k)) :=
      hbij_cond (fun t => t.2.1 == 2) (fun G => G.val (ι 1) = ι 2) (fun G => by
        rw [beq_iff_eq]; unfold pullT6 mkT6
        have := pullMatch6_apply hinj himg G 1
        exact ⟨fun h => hinj (this.trans h), fun h => this.symm.trans (congrArg ι h)⟩)
    dsimp only at hm; rw [hlhs] at hm
    have hsum10 : ∀ k : Fin 10, k ≠ 7 → k ≠ 8 → k ≠ 9 →
        ∑ G ∈ Finset.univ.filter (fun G : MatchOn E.val.support => G.val (ι 1) = ι 2 ∧ orbitType3 E G = k),
          ((relFiber μ τ₀ E.val.support G).card : ℝ) =
        ((inv6List.countP (fun t => t.2.1 == 2 && (ot3T6 t == k)) : ℕ) : ℝ) *
          ((valency n μ : ℝ) * match k with
            | 0 => P3a n μ | 1 => P3b n μ | 2 => P3c n μ | 3 => P2a n μ | 4 => P2b n μ
            | 5 => P2c n μ | 6 => P2d n μ | _ => 0) := fun k hk7 hk8 hk9 => by
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
        fin_cases k <;> simp at hk7 hk8 hk9 ⊢
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Finset.sum_congr rfl fun G hG => h0 G (Finset.mem_filter.mp hG).2.2, Finset.sum_const, nsmul_eq_mul, hcnt 0]; rfl
      · rw [Finset.sum_congr rfl fun G hG => h1 G (Finset.mem_filter.mp hG).2.2, Finset.sum_const, nsmul_eq_mul, hcnt 1]; rfl
      · rw [Finset.sum_congr rfl fun G hG => h2 G (Finset.mem_filter.mp hG).2.2, Finset.sum_const, nsmul_eq_mul, hcnt 2]; rfl
      · rw [Finset.sum_congr rfl fun G hG => h3 G (Finset.mem_filter.mp hG).2.2, Finset.sum_const, nsmul_eq_mul, hcnt 3]; rfl
      · rw [Finset.sum_congr rfl fun G hG => h4 G (Finset.mem_filter.mp hG).2.2, Finset.sum_const, nsmul_eq_mul, hcnt 4]; rfl
      · rw [Finset.sum_congr rfl fun G hG => h5 G (Finset.mem_filter.mp hG).2.2, Finset.sum_const, nsmul_eq_mul, hcnt 5]; rfl
      · rw [Finset.sum_congr rfl fun G hG => h6 G (Finset.mem_filter.mp hG).2.2, Finset.sum_const, nsmul_eq_mul, hcnt 6]; rfl
    have hsum7 : ∑ G ∈ Finset.univ.filter (fun G : MatchOn E.val.support => G.val (ι 1) = ι 2 ∧ orbitType3 E G = 7),
        ((relFiber μ τ₀ E.val.support G).card : ℝ) = 0 := by
      have hem := Finset.card_eq_zero.mp ((hcnt 7).trans card_inv6_edge12_ot3.2.2.2.2.2.2.2.1)
      rw [hem]; simp
    have hsum8 : ∑ G ∈ Finset.univ.filter (fun G : MatchOn E.val.support => G.val (ι 1) = ι 2 ∧ orbitType3 E G = 8),
        ((relFiber μ τ₀ E.val.support G).card : ℝ) = ((relFiber μ τ₀ E.val.support F').card : ℝ) := by
      rw [Finset.sum_congr rfl fun G hG => congrArg (Nat.cast (R := ℝ))
            (card_relFiber_eq_of_orbitType3 μ τ₀ hτ₀ hτ₀ ((Finset.mem_filter.mp hG).2.2.trans hF'.symm)),
          Finset.sum_const, nsmul_eq_mul, hcnt 8, card_inv6_edge12_ot3.2.2.2.2.2.2.2.2.1]; simp
    have hsum9 : ∑ G ∈ Finset.univ.filter (fun G : MatchOn E.val.support => G.val (ι 1) = ι 2 ∧ orbitType3 E G = 9),
        ((relFiber μ τ₀ E.val.support G).card : ℝ) = 0 := by
      have hem := Finset.card_eq_zero.mp ((hcnt 9).trans card_inv6_edge12_ot3.2.2.2.2.2.2.2.2.2)
      rw [hem]; simp
    rw [sum_fin10, hsum10 0 (by decide) (by decide) (by decide), hsum10 1 (by decide) (by decide) (by decide),
        hsum10 2 (by decide) (by decide) (by decide), hsum10 3 (by decide) (by decide) (by decide),
        hsum10 4 (by decide) (by decide) (by decide), hsum10 5 (by decide) (by decide) (by decide),
        hsum10 6 (by decide) (by decide) (by decide), hsum7, hsum8, hsum9,
        card_inv6_edge12_ot3.1, card_inv6_edge12_ot3.2.1, card_inv6_edge12_ot3.2.2.1,
        card_inv6_edge12_ot3.2.2.2.1, card_inv6_edge12_ot3.2.2.2.2.1,
        card_inv6_edge12_ot3.2.2.2.2.2.1, card_inv6_edge12_ot3.2.2.2.2.2.2.1] at hm
    unfold P1b; push_cast at hm; linarith
  -- Type 9 (`T0`): partition of unity on `MatchOn E.val.support`
  have h9 : orbitType3 E F = 9 → ((relFiber μ τ₀ E.val.support F).card : ℝ) = (valency n μ : ℝ) * P0 n μ := fun hF9 => by
    have htot : ∑ F' : MatchOn E.val.support, ((relFiber μ τ₀ E.val.support F').card : ℝ) = (valency n μ : ℝ) := by
      have hnat : ∑ F' : MatchOn E.val.support, (relFiber μ τ₀ E.val.support F').card = nbrs.card := by
        symm
        refine (Finset.card_eq_sum_card_fiberwise (f := fun σ => restrictToSet E.val.support σ)
            (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))).trans
          (Finset.sum_congr rfl fun F' _ => by congr 1; ext σ; simp [nbrs, relFiber])
      rw [← Nat.cast_sum, hnat, hnbrs_card]
    have hgroup : ∑ F' : MatchOn E.val.support, ((relFiber μ τ₀ E.val.support F').card : ℝ) =
        ∑ t : Fin 10, ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType3 E F' = t),
          ((relFiber μ τ₀ E.val.support F').card : ℝ) := by
      symm; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hgroup, sum_fin10] at htot
    have hcards := card_orbitType3 E
    have hs0 : ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType3 E F' = 0), ((relFiber μ τ₀ E.val.support F').card : ℝ) = (valency n μ : ℝ) * P3a n μ := by
      rw [Finset.sum_congr rfl fun G hG => h0 G (Finset.mem_filter.mp hG).2, Finset.sum_const, nsmul_eq_mul, hcards.1]; simp
    have hs1 : ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType3 E F' = 1), ((relFiber μ τ₀ E.val.support F').card : ℝ) = 6 * ((valency n μ : ℝ) * P3b n μ) := by
      rw [Finset.sum_congr rfl fun G hG => h1 G (Finset.mem_filter.mp hG).2, Finset.sum_const, nsmul_eq_mul, hcards.2.1]; push_cast; ring
    have hs2 : ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType3 E F' = 2), ((relFiber μ τ₀ E.val.support F').card : ℝ) = 8 * ((valency n μ : ℝ) * P3c n μ) := by
      rw [Finset.sum_congr rfl fun G hG => h2 G (Finset.mem_filter.mp hG).2, Finset.sum_const, nsmul_eq_mul, hcards.2.2.1]; push_cast; ring
    have hs3 : ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType3 E F' = 3), ((relFiber μ τ₀ E.val.support F').card : ℝ) = 3 * ((valency n μ : ℝ) * P2a n μ) := by
      rw [Finset.sum_congr rfl fun G hG => h3 G (Finset.mem_filter.mp hG).2, Finset.sum_const, nsmul_eq_mul, hcards.2.2.2.1]; push_cast; ring
    have hs4 : ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType3 E F' = 4), ((relFiber μ τ₀ E.val.support F').card : ℝ) = 6 * ((valency n μ : ℝ) * P2b n μ) := by
      rw [Finset.sum_congr rfl fun G hG => h4 G (Finset.mem_filter.mp hG).2, Finset.sum_const, nsmul_eq_mul, hcards.2.2.2.2.1]; push_cast; ring
    have hs5 : ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType3 E F' = 5), ((relFiber μ τ₀ E.val.support F').card : ℝ) = 12 * ((valency n μ : ℝ) * P2c n μ) := by
      rw [Finset.sum_congr rfl fun G hG => h5 G (Finset.mem_filter.mp hG).2, Finset.sum_const, nsmul_eq_mul, hcards.2.2.2.2.2.1]; push_cast; ring
    have hs6 : ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType3 E F' = 6), ((relFiber μ τ₀ E.val.support F').card : ℝ) = 24 * ((valency n μ : ℝ) * P2d n μ) := by
      rw [Finset.sum_congr rfl fun G hG => h6 G (Finset.mem_filter.mp hG).2, Finset.sum_const, nsmul_eq_mul, hcards.2.2.2.2.2.2.1]; push_cast; ring
    have hs7 : ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType3 E F' = 7), ((relFiber μ τ₀ E.val.support F').card : ℝ) = 3 * ((valency n μ : ℝ) * P1a n μ) := by
      rw [Finset.sum_congr rfl fun G hG => h7 G (Finset.mem_filter.mp hG).2, Finset.sum_const, nsmul_eq_mul, hcards.2.2.2.2.2.2.2.1]; push_cast; ring
    have hs8 : ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType3 E F' = 8), ((relFiber μ τ₀ E.val.support F').card : ℝ) = 12 * ((valency n μ : ℝ) * P1b n μ) := by
      rw [Finset.sum_congr rfl fun G hG => h8 G (Finset.mem_filter.mp hG).2, Finset.sum_const, nsmul_eq_mul, hcards.2.2.2.2.2.2.2.2.1]; push_cast; ring
    have hs9 : ∑ F' ∈ Finset.univ.filter (fun F' : MatchOn E.val.support => orbitType3 E F' = 9), ((relFiber μ τ₀ E.val.support F').card : ℝ) = ((relFiber μ τ₀ E.val.support F).card : ℝ) := by
      rw [Finset.sum_congr rfl fun G hG => congrArg (Nat.cast (R := ℝ))
            (card_relFiber_eq_of_orbitType3 μ τ₀ hτ₀ hτ₀ ((Finset.mem_filter.mp hG).2.trans hF9.symm)),
          Finset.sum_const, nsmul_eq_mul, hcards.2.2.2.2.2.2.2.2.2]; simp
    rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9] at htot
    unfold P0; linarith
  have hcases : orbitType3 E F = 0 ∨ orbitType3 E F = 1 ∨ orbitType3 E F = 2 ∨ orbitType3 E F = 3 ∨
      orbitType3 E F = 4 ∨ orbitType3 E F = 5 ∨ orbitType3 E F = 6 ∨ orbitType3 E F = 7 ∨
      orbitType3 E F = 8 ∨ orbitType3 E F = 9 := by
    generalize orbitType3 E F = t; fin_cases t <;> simp
  rcases hcases with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  · rw [hc]; exact h0 F hc
  · rw [hc]; exact h1 F hc
  · rw [hc]; exact h2 F hc
  · rw [hc]; exact h3 F hc
  · rw [hc]; exact h4 F hc
  · rw [hc]; exact h5 F hc
  · rw [hc]; exact h6 F hc
  · rw [hc]; exact h7 F hc
  · rw [hc]; exact h8 F hc
  · rw [hc]; exact h9 hc

/-- Exact evaluation of `cExact μ E F` for `r = 3` and `n ≥ 5` (for `n = 5` and `orbitType3 = 9`,
    gives `0` via `cExact_n5_r3_empty_eq_zero`; for `n ≥ 6` and `orbitType3 = 9`, gives `v_μ * c3_em n μ`). -/
theorem cExact_r3 {n : ℕ} (hn : 5 ≤ n) (μ : Nat.Partition n) (E : PartialMatch n 3)
    (F : MatchOn E.val.support) :
    cExact μ E F =
      (valency n μ : ℝ) *
        (match orbitType3 E F with
         | 0 => P3a n μ
         | 1 => P3b n μ
         | 2 => P3c n μ
         | 3 => P2a n μ / (2 * (n : ℝ) - 6)
         | 4 => P2b n μ / (2 * (n : ℝ) - 6)
         | 5 => P2c n μ / (2 * (n : ℝ) - 6)
         | 6 => P2d n μ / (2 * (n : ℝ) - 6)
         | 7 => P1a n μ / ((2 * (n : ℝ) - 6) * (2 * (n : ℝ) - 8))
         | 8 => P1b n μ / ((2 * (n : ℝ) - 6) * (2 * (n : ℝ) - 8))
         | 9 => if n = 5 then 0 else c3_em n μ) := by
  have hstar_pos : 0 < (starPM E).card := by rw [card_starPM E (by omega)]; exact oddDoubleFact_pos _
  obtain ⟨τ₀, hτ₀_mem⟩ := Finset.card_pos.mp hstar_pos
  have hτ₀ : subMatch E.val τ₀.val := (Finset.mem_filter.mp hτ₀_mem).2
  have hdc := card_fiberPM_mul_cExact (by omega : 3 ≤ n) μ E F hτ₀
  have hrel := card_relFiber_r3 (by omega : 3 ≤ n) μ E hτ₀ F
  have hodd_pos : (0 : ℝ) < (oddDoubleFact (n - 3) : ℝ) := by exact_mod_cast oddDoubleFact_pos (n - 3)
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n6 : (0 : ℝ) < 2 * (n : ℝ) - 6 := by linarith
  have h2n8 : (0 : ℝ) < 2 * (n : ℝ) - 8 := by linarith
  have hF_le : F.val.support.card ≤ 6 := (Finset.card_le_card F.prop.2).trans (by rw [E.prop.2])
  obtain ⟨m, hm⟩ := even_card_support_of_involution F.prop.1
  have hcases : orbitType3 E F = 0 ∨ orbitType3 E F = 1 ∨ orbitType3 E F = 2 ∨ orbitType3 E F = 3 ∨
      orbitType3 E F = 4 ∨ orbitType3 E F = 5 ∨ orbitType3 E F = 6 ∨ orbitType3 E F = 7 ∨
      orbitType3 E F = 8 ∨ orbitType3 E F = 9 := by
    generalize orbitType3 E F = t; fin_cases t <;> simp
  rcases hcases with h | h | h | h | h | h | h | h | h | h
  · have hF6 : F.val.support.card = 6 := by unfold orbitType3 at h; dsimp only at h; split_ifs at h <;> omega
    have hfib := card_fiberPM_d0 (r := 3) (by omega) E.prop.2 F hF6
    rw [hfib, hrel, h] at hdc; rw [h]; exact mul_left_cancel₀ (ne_of_gt hodd_pos) hdc
  · have hF6 : F.val.support.card = 6 := by unfold orbitType3 at h; dsimp only at h; split_ifs at h <;> omega
    have hfib := card_fiberPM_d0 (r := 3) (by omega) E.prop.2 F hF6
    rw [hfib, hrel, h] at hdc; rw [h]; exact mul_left_cancel₀ (ne_of_gt hodd_pos) hdc
  · have hF6 : F.val.support.card = 6 := by unfold orbitType3 at h; dsimp only at h; split_ifs at h <;> omega
    have hfib := card_fiberPM_d0 (r := 3) (by omega) E.prop.2 F hF6
    rw [hfib, hrel, h] at hdc; rw [h]; exact mul_left_cancel₀ (ne_of_gt hodd_pos) hdc
  · have hF4 : F.val.support.card = 4 := by unfold orbitType3 at h; dsimp only at h; split_ifs at h <;> omega
    have hfib := card_fiberPM_d1 (r := 3) (by omega) (by omega) E.prop.2 F hF4
    rw [hfib, hrel, h, Nat.cast_mul, Nat.cast_sub (by omega)] at hdc; push_cast at hdc; rw [h]
    apply mul_left_cancel₀ (show (2 * (n : ℝ) - 6) * (oddDoubleFact (n - 3) : ℝ) ≠ 0 by positivity)
    rw [hdc]; field_simp [ne_of_gt h2n6]
  · have hF4 : F.val.support.card = 4 := by unfold orbitType3 at h; dsimp only at h; split_ifs at h <;> omega
    have hfib := card_fiberPM_d1 (r := 3) (by omega) (by omega) E.prop.2 F hF4
    rw [hfib, hrel, h, Nat.cast_mul, Nat.cast_sub (by omega)] at hdc; push_cast at hdc; rw [h]
    apply mul_left_cancel₀ (show (2 * (n : ℝ) - 6) * (oddDoubleFact (n - 3) : ℝ) ≠ 0 by positivity)
    rw [hdc]; field_simp [ne_of_gt h2n6]
  · have hF4 : F.val.support.card = 4 := by unfold orbitType3 at h; dsimp only at h; split_ifs at h <;> omega
    have hfib := card_fiberPM_d1 (r := 3) (by omega) (by omega) E.prop.2 F hF4
    rw [hfib, hrel, h, Nat.cast_mul, Nat.cast_sub (by omega)] at hdc; push_cast at hdc; rw [h]
    apply mul_left_cancel₀ (show (2 * (n : ℝ) - 6) * (oddDoubleFact (n - 3) : ℝ) ≠ 0 by positivity)
    rw [hdc]; field_simp [ne_of_gt h2n6]
  · have hF4 : F.val.support.card = 4 := by unfold orbitType3 at h; dsimp only at h; split_ifs at h <;> omega
    have hfib := card_fiberPM_d1 (r := 3) (by omega) (by omega) E.prop.2 F hF4
    rw [hfib, hrel, h, Nat.cast_mul, Nat.cast_sub (by omega)] at hdc; push_cast at hdc; rw [h]
    apply mul_left_cancel₀ (show (2 * (n : ℝ) - 6) * (oddDoubleFact (n - 3) : ℝ) ≠ 0 by positivity)
    rw [hdc]; field_simp [ne_of_gt h2n6]
  · have hF2 : F.val.support.card = 2 := by unfold orbitType3 at h; dsimp only at h; split_ifs at h <;> omega
    have hfib := card_fiberPM_d2 (r := 3) (by omega) (by omega) E.prop.2 F hF2
    rw [hfib, hrel, h, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ 2 * n - 2 * 3),
        Nat.cast_sub (by omega : 2 * 3 ≤ 2 * n)] at hdc; push_cast at hdc; rw [h]
    apply mul_left_cancel₀ (show (2 * (n : ℝ) - 6) * (2 * (n : ℝ) - 8) * (oddDoubleFact (n - 3) : ℝ) ≠ 0 by positivity)
    rw [show 2 * (n : ℝ) - 6 - 2 = 2 * (n : ℝ) - 8 by ring] at hdc
    rw [hdc]; field_simp [ne_of_gt h2n6, ne_of_gt h2n8]
  · have hF2 : F.val.support.card = 2 := by unfold orbitType3 at h; dsimp only at h; split_ifs at h <;> omega
    have hfib := card_fiberPM_d2 (r := 3) (by omega) (by omega) E.prop.2 F hF2
    rw [hfib, hrel, h, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ 2 * n - 2 * 3),
        Nat.cast_sub (by omega : 2 * 3 ≤ 2 * n)] at hdc; push_cast at hdc; rw [h]
    apply mul_left_cancel₀ (show (2 * (n : ℝ) - 6) * (2 * (n : ℝ) - 8) * (oddDoubleFact (n - 3) : ℝ) ≠ 0 by positivity)
    rw [show 2 * (n : ℝ) - 6 - 2 = 2 * (n : ℝ) - 8 by ring] at hdc
    rw [hdc]; field_simp [ne_of_gt h2n6, ne_of_gt h2n8]
  · have hF0 : F.val.support.card = 0 := by unfold orbitType3 at h; dsimp only at h; split_ifs at h <;> omega
    rw [h]
    by_cases hn5 : n = 5
    · subst hn5; simp only [↓reduceIte, mul_zero]
      exact cExact_n5_r3_empty_eq_zero μ E F hF0
    · simp only [hn5, ↓reduceIte]
      have hn6 : 6 ≤ n := by omega
      have h6R : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
      have h2n10 : (0 : ℝ) < 2 * (n : ℝ) - 10 := by linarith
      have hfib := card_fiberPM_d3 (r := 3) (by omega) (by omega) E.prop.2 F hF0
      rw [hfib, hrel, h, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub (by omega : 4 ≤ 2 * n - 2 * 3),
          Nat.cast_sub (by omega : 2 ≤ 2 * n - 2 * 3),
          Nat.cast_sub (by omega : 2 * 3 ≤ 2 * n)] at hdc; push_cast at hdc
      unfold c3_em
      apply mul_left_cancel₀ (show (2 * (n : ℝ) - 6) * (2 * (n : ℝ) - 8) * (2 * (n : ℝ) - 10) * (oddDoubleFact (n - 3) : ℝ) ≠ 0 by positivity)
      rw [show 2 * (n : ℝ) - 6 - 2 = 2 * (n : ℝ) - 8 by ring,
          show 2 * (n : ℝ) - 6 - 4 = 2 * (n : ℝ) - 10 by ring] at hdc
      rw [hdc]; field_simp [ne_of_gt h2n6, ne_of_gt h2n8, ne_of_gt h2n10]

/-! #### Section 4C-2. `W_3^{(n)}` Eigenvalues & Bounds (`n ≥ 6` and Pole-Free `n = 5`) -/

lemma card_div_two_of_orbitType3 {n : ℕ} (E : PartialMatch n 3) (F : MatchOn E.val.support) :
    F.val.support.card / 2 =
      match orbitType3 E F with
      | 0 => 3 | 1 => 3 | 2 => 3
      | 3 => 2 | 4 => 2 | 5 => 2 | 6 => 2
      | 7 => 1 | 8 => 1 | 9 => 0 := by
  have hle : F.val.support.card ≤ 6 := (Finset.card_le_card F.prop.2).trans (by rw [E.prop.2])
  unfold orbitType3; dsimp only; split_ifs <;> dsimp only <;> omega

/-- Exact evaluation of the `r = 3` Mobius localization sum for `n ≥ 5` and any `G ∈ fullMatchOn n 3 E.support`. -/
lemma L7_r3_mobius_coeff {n : ℕ} (hn : 5 ≤ n) (μ : Nat.Partition n)
    {E G : PartialMatch n 3} (hEG : G.val.support = E.val.support) :
    (∑ F : MatchOn E.val.support,
      if subMatch F.val G.val then
        (-1 : ℝ) ^ (3 - F.val.support.card / 2) * cExact μ E F
      else 0) =
    (valency n μ : ℝ) *
      (let cem : ℝ := if n = 5 then 0 else c3_em n μ
       let tG := orbitType3 E ⟨G.val, G.prop.1, hEG.subset⟩
       if tG = 0 then c3_111_0 n μ - cem
       else if tG = 1 then c3_21_0 n μ - cem
       else c3_3_0 n μ - cem) := by
  obtain ⟨ι, hinj, himg, hEι⟩ := E.exists_six_of_three
  let FG : MatchOn E.val.support := ⟨G.val, G.prop.1, hEG.subset⟩
  let tG := pullT6 ι hinj himg FG
  have htG_mem : tG ∈ inv6List := pullT6_mem_inv6List hinj himg FG
  have hot_tG : ot3T6 tG = orbitType3 E FG := ot3T6_pullT6 hinj himg hEι FG
  obtain ⟨π, hπ_mem, hπ_conj⟩ := exists_autStd3_to_canon tG htG_mem
  obtain ⟨hπ_li, hπ_ri, hπ_std⟩ := autStd3_props π hπ_mem
  let ι' : Fin 6 → Fin (2 * n) := fun i => ι (applyT6 (invAutT6 π) i)
  have hinj' : Function.Injective ι' := fun i j h => by
    have h1 := hinj h
    have h2 := congrArg (applyT6 π) h1
    rwa [hπ_ri, hπ_ri] at h2
  have himg' : Finset.univ.image ι' = E.val.support := by
    rw [← himg]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, ι']
    exact ⟨fun ⟨i, hi⟩ => ⟨applyT6 (invAutT6 π) i, hi⟩,
           fun ⟨j, hj⟩ => ⟨applyT6 π j, by rw [hπ_li, hj]⟩⟩
  have hEι' : ∀ i : Fin 6, E.val (ι' i) = ι' (std3F6 i) := fun i => by
    change E.val (ι (applyT6 (invAutT6 π) i)) = ι (applyT6 (invAutT6 π) (std3F6 i))
    rw [hEι]
    apply congrArg ι
    have h1 := congrArg (applyT6 (invAutT6 π)) (hπ_std (applyT6 (invAutT6 π) i))
    rw [hπ_li, hπ_ri] at h1
    exact h1
  have hpull'_FG : pullT6 ι' hinj' himg' FG = canonT6 (orbitType3 E FG) := by
    rw [← hot_tG, ← hπ_conj]
    unfold pullT6 conjT6
    congr 1; funext i
    apply hinj'
    rw [pullMatch6_apply hinj' himg' FG i]
    change FG.val (ι (applyT6 (invAutT6 π) i)) =
      ι (applyT6 (invAutT6 π) (applyT6 π (applyT6 tG (applyT6 (invAutT6 π) i))))
    rw [hπ_li]
    have htG_eq : applyT6 tG (applyT6 (invAutT6 π) i) = pullMatch6 ι hinj himg FG (applyT6 (invAutT6 π) i) :=
      applyT6_mkT6 _ _
    rw [htG_eq, pullMatch6_apply hinj himg FG]
  have hall6 : ∀ i : Fin 6, i ∈ allFin6 := by decide
  have hsub_iff : ∀ F : MatchOn E.val.support,
      subMatch F.val G.val ↔ subT6 (pullT6 ι' hinj' himg' F) (canonT6 (orbitType3 E FG)) = true := fun F => by
    rw [← hpull'_FG]; unfold subT6
    rw [List.all_eq_true]
    constructor
    · intro hsub i _
      simp only [Bool.or_eq_true, beq_iff_eq, pullT6, applyT6_mkT6]
      by_cases hfix : F.val (ι' i) = ι' i
      · left; exact hinj' ((pullMatch6_apply hinj' himg' F i).trans hfix)
      · right
        have hmem : ι' i ∈ F.val.support := Equiv.Perm.mem_support.mpr hfix
        exact hinj' ((pullMatch6_apply hinj' himg' FG i).trans ((hsub (ι' i) hmem).trans (pullMatch6_apply hinj' himg' F i).symm))
    · intro hall x hx
      have hxS : x ∈ E.val.support := F.prop.2 hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (himg'.symm ▸ hxS)
      have hi := hall i (hall6 i)
      simp only [Bool.or_eq_true, beq_iff_eq, pullT6, applyT6_mkT6] at hi
      rcases hi with h1 | h2
      · exact absurd ((pullMatch6_apply hinj' himg' F i).symm.trans (congrArg ι' h1)) (Equiv.Perm.mem_support.mp hx)
      · exact (pullMatch6_apply hinj' himg' FG i).symm.trans ((congrArg ι' h2).trans (pullMatch6_apply hinj' himg' F i))
  have hcnt : ∀ k : Fin 10,
      (Finset.univ.filter (fun F : MatchOn E.val.support => subMatch F.val G.val ∧ orbitType3 E F = k)).card =
        inv6List.countP (fun t => subT6 t (canonT6 (orbitType3 E FG)) && (ot3T6 t == k)) := fun k => by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (inv6List_nodup.filter _)]
    refine Finset.card_bij (fun F _ => pullT6 ι' hinj' himg' F) ?_ ?_ ?_
    · intro F hF
      obtain ⟨hs, hot⟩ := (Finset.mem_filter.mp hF).2
      rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
      exact ⟨pullT6_mem_inv6List hinj' himg' F, (hsub_iff F).mp hs, (ot3T6_pullT6 hinj' himg' hEι' F).trans hot⟩
    · intro F1 _ F2 _ heq
      have := congrArg (fun t => if ht : t ∈ inv6List then pushMatch6 ι' hinj' himg' t ht else F1) heq
      simp only [pullT6_mem_inv6List, ↓reduceDIte, pushMatch6_pullT6] at this; exact this
    · intro t ht
      rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at ht
      refine ⟨pushMatch6 ι' hinj' himg' t ht.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, pullT6_pushMatch6 hinj' himg' t ht.1⟩
      · rw [hsub_iff, pullT6_pushMatch6]; exact ht.2.1
      · rw [← ot3T6_pullT6 hinj' himg' hEι', pullT6_pushMatch6]; exact ht.2.2
  -- Rewrite the LHS sum by grouping over k : Fin 10:
  let term : Fin 10 → ℝ := fun k =>
    (valency n μ : ℝ) *
      match k with
      | 0 => P3a n μ | 1 => P3b n μ | 2 => P3c n μ
      | 3 => -(P2a n μ / (2 * (n : ℝ) - 6))
      | 4 => -(P2b n μ / (2 * (n : ℝ) - 6))
      | 5 => -(P2c n μ / (2 * (n : ℝ) - 6))
      | 6 => -(P2d n μ / (2 * (n : ℝ) - 6))
      | 7 => P1a n μ / ((2 * (n : ℝ) - 6) * (2 * (n : ℝ) - 8))
      | 8 => P1b n μ / ((2 * (n : ℝ) - 6) * (2 * (n : ℝ) - 8))
      | 9 => -(if n = 5 then 0 else c3_em n μ)
  have hterm : ∀ F : MatchOn E.val.support,
      (-1 : ℝ) ^ (3 - F.val.support.card / 2) * cExact μ E F = term (orbitType3 E F) := fun F => by
    rw [card_div_two_of_orbitType3 E F, cExact_r3 hn μ E F]
    generalize orbitType3 E F = k
    fin_cases k <;> simp only [term] <;> ring
  have hgroup : (∑ F : MatchOn E.val.support,
      if subMatch F.val G.val then (-1 : ℝ) ^ (3 - F.val.support.card / 2) * cExact μ E F else 0) =
      ∑ k : Fin 10, ((inv6List.countP (fun t => subT6 t (canonT6 (orbitType3 E FG)) && (ot3T6 t == k)) : ℕ) : ℝ) * term k := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to (g := orbitType3 E) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt : (Finset.univ.filter (fun F : MatchOn E.val.support => subMatch F.val G.val)).filter
          (fun F => orbitType3 E F = k) =
        Finset.univ.filter (fun F : MatchOn E.val.support => subMatch F.val G.val ∧ orbitType3 E F = k) := by
      ext F; simp
    rw [hfilt, Finset.sum_congr rfl fun F hF => (hterm F).trans (congrArg term (Finset.mem_filter.mp hF).2.2),
        Finset.sum_const, nsmul_eq_mul, hcnt k]
  rw [hgroup, sum_fin10]
  have htG_cases : orbitType3 E FG = 0 ∨ orbitType3 E FG = 1 ∨ orbitType3 E FG = 2 := by
    unfold orbitType3; dsimp only
    have h6 : FG.val.support.card / 2 = 3 := by rw [G.prop.2]
    rw [h6]; simp only [↓reduceIte]
    generalize (E.val.support.filter (fun x => FG.val x = E.val x)).card / 2 = s
    by_cases hs3 : s = 3
    · simp [hs3]
    · by_cases hs1 : s = 1 <;> simp [hs3, hs1]
  dsimp only
  rcases htG_cases with ht | ht | ht
  · rw [ht]; simp only [↓reduceIte, term,
      inv6_sub_counts_canon0.1, inv6_sub_counts_canon0.2.1, inv6_sub_counts_canon0.2.2.1,
      inv6_sub_counts_canon0.2.2.2.1, inv6_sub_counts_canon0.2.2.2.2.1,
      inv6_sub_counts_canon0.2.2.2.2.2.1, inv6_sub_counts_canon0.2.2.2.2.2.2.1,
      inv6_sub_counts_canon0.2.2.2.2.2.2.2.1, inv6_sub_counts_canon0.2.2.2.2.2.2.2.2.1,
      inv6_sub_counts_canon0.2.2.2.2.2.2.2.2.2]
    unfold c3_111_0; push_cast; ring
  · rw [ht]; simp only [show (1 : Fin 10) ≠ 0 by decide, ↓reduceIte, term,
      inv6_sub_counts_canon1.1, inv6_sub_counts_canon1.2.1, inv6_sub_counts_canon1.2.2.1,
      inv6_sub_counts_canon1.2.2.2.1, inv6_sub_counts_canon1.2.2.2.2.1,
      inv6_sub_counts_canon1.2.2.2.2.2.1, inv6_sub_counts_canon1.2.2.2.2.2.2.1,
      inv6_sub_counts_canon1.2.2.2.2.2.2.2.1, inv6_sub_counts_canon1.2.2.2.2.2.2.2.2.1,
      inv6_sub_counts_canon1.2.2.2.2.2.2.2.2.2]
    unfold c3_21_0; push_cast; ring
  · rw [ht]; simp only [show (2 : Fin 10) ≠ 0 by decide, show (2 : Fin 10) ≠ 1 by decide, ↓reduceIte, term,
      inv6_sub_counts_canon2.1, inv6_sub_counts_canon2.2.1, inv6_sub_counts_canon2.2.2.1,
      inv6_sub_counts_canon2.2.2.2.1, inv6_sub_counts_canon2.2.2.2.2.1,
      inv6_sub_counts_canon2.2.2.2.2.2.1, inv6_sub_counts_canon2.2.2.2.2.2.2.1,
      inv6_sub_counts_canon2.2.2.2.2.2.2.2.1, inv6_sub_counts_canon2.2.2.2.2.2.2.2.2.1,
      inv6_sub_counts_canon2.2.2.2.2.2.2.2.2.2]
    unfold c3_3_0; push_cast; ring

/-- Push a perfect matching `α : PM 3` forward along a 6-vertex labeling `ι` to a `PartialMatch n 3`
    supported on `S = image ι`. -/
def pushPM3 {n : ℕ} {S : Finset (Fin (2 * n))} (ι : Fin 6 → Fin (2 * n))
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S) (α : PM 3) : PartialMatch n 3 :=
  let M := pushMatch6 ι hinj himg (mkT6 (fun x => α.val x)) (mkT6_mem_inv6List α.prop.1)
  have hsupp : M.val.support = S := Finset.Subset.antisymm M.prop.2 fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hx)
    rw [Equiv.Perm.mem_support, pushMatch6_apply, applyT6_mkT6]
    exact hinj.ne (α.ne_self i)
  have hcard : M.val.support.card = 2 * 3 := by
    rw [hsupp, ← himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  ⟨M.val, M.prop.1, hcard⟩

lemma pushPM3_support {n : ℕ} {S : Finset (Fin (2 * n))} {ι : Fin 6 → Fin (2 * n)}
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S) (α : PM 3) :
    (pushPM3 ι hinj himg α).val.support = S := by
  refine Finset.Subset.antisymm (pushMatch6 ι hinj himg (mkT6 (fun x => α.val x)) (mkT6_mem_inv6List α.prop.1)).prop.2 fun x hx => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hx)
  rw [Equiv.Perm.mem_support]
  change (pushMatch6 ι hinj himg (mkT6 (fun x => α.val x)) (mkT6_mem_inv6List α.prop.1)).val (ι i) ≠ ι i
  rw [pushMatch6_apply, applyT6_mkT6]; exact hinj.ne (α.ne_self i)

lemma pushPM3_apply {n : ℕ} {S : Finset (Fin (2 * n))} {ι : Fin 6 → Fin (2 * n)}
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S) (α : PM 3) (i : Fin 6) :
    (pushPM3 ι hinj himg α).val (ι i) = ι (α.val i) := by
  change (pushMatch6 ι hinj himg (mkT6 (fun x => α.val x)) (mkT6_mem_inv6List α.prop.1)).val (ι i) = ι (α.val i)
  rw [pushMatch6_apply, applyT6_mkT6]

lemma pushPM3_injective {n : ℕ} {S : Finset (Fin (2 * n))} {ι : Fin 6 → Fin (2 * n)}
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S) :
    Function.Injective (pushPM3 ι hinj himg) := fun α1 α2 h => by
  apply Subtype.ext; apply Equiv.Perm.ext; intro i
  apply hinj
  rw [← pushPM3_apply hinj himg α1 i, ← pushPM3_apply hinj himg α2 i, h]

/-- Pull a `G ∈ fullMatchOn n 3 S` back along `ι` to `PM 3`. -/
def pullPM3 {n : ℕ} {S : Finset (Fin (2 * n))} (ι : Fin 6 → Fin (2 * n))
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S)
    (G : PartialMatch n 3) (hGS : G.val.support = S) : PM 3 :=
  let FG : MatchOn S := ⟨G.val, G.prop.1, hGS.subset⟩
  ⟨pullMatch6 ι hinj himg FG, pullMatch6_inv hinj himg FG, fun i h => by
    have hiS : ι i ∈ G.val.support := hGS.symm ▸ himg ▸ Finset.mem_image_of_mem ι (Finset.mem_univ i)
    exact Equiv.Perm.mem_support.mp hiS ((pullMatch6_apply hinj himg FG i).symm.trans (congrArg ι h))⟩

lemma pushPM3_pullPM3 {n : ℕ} {S : Finset (Fin (2 * n))} {ι : Fin 6 → Fin (2 * n)}
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S)
    (G : PartialMatch n 3) (hGS : G.val.support = S) :
    pushPM3 ι hinj himg (pullPM3 ι hinj himg G hGS) = G := by
  apply Subtype.ext; apply Equiv.Perm.ext; intro x
  by_cases hx : x ∈ S
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hx)
    rw [pushPM3_apply]; exact pullMatch6_apply hinj himg ⟨G.val, G.prop.1, hGS.subset⟩ i
  · have h1 : x ∉ (pushPM3 ι hinj himg (pullPM3 ι hinj himg G hGS)).val.support := by
      rwa [pushPM3_support]
    have h2 : x ∉ G.val.support := by rwa [hGS]
    rw [Equiv.Perm.notMem_support.mp h1, Equiv.Perm.notMem_support.mp h2]

lemma pullPM3_pushPM3 {n : ℕ} {S : Finset (Fin (2 * n))} {ι : Fin 6 → Fin (2 * n)}
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S) (α : PM 3) :
    pullPM3 ι hinj himg (pushPM3 ι hinj himg α) (pushPM3_support hinj himg α) = α := by
  apply Subtype.ext; apply Equiv.Perm.ext; intro i
  apply hinj
  exact (pullMatch6_apply hinj himg _ i).trans (pushPM3_apply hinj himg α i)

lemma pmRel_singleCycle3_iff (α β : PM 3) :
    pmRel (singleCyclePart 3 (by omega)) α β ↔ (α.val * β.val).support.card = 6 := by
  unfold pmRel; rw [doubleGe2_singleCyclePart (by omega : 2 ≤ 3)]
  constructor
  · intro h; rw [← Equiv.Perm.sum_cycleType, h]; decide
  · intro hcard
    have hsum : (α.val * β.val).cycleType.sum = 6 := by rw [Equiv.Perm.sum_cycleType, hcard]
    have hge2 : ∀ x ∈ (α.val * β.val).cycleType, 2 ≤ x := fun _ hx => Equiv.Perm.two_le_of_mem_cycleType hx
    have hev : Even (α.val * β.val).cycleType.card := by
      rw [Equiv.Perm.cycleType_def, Multiset.card_map]; exact even_card_cycleFactors α β
    have h2c : 2 * (α.val * β.val).cycleType.card ≤ 6 := by
      have := Multiset.card_nsmul_le_sum (s := (α.val * β.val).cycleType) (a := 2) hge2
      rw [smul_eq_mul, mul_comm, hsum] at this; exact this
    have hc_pos : 0 < (α.val * β.val).cycleType.card := by
      by_contra h0; push Not at h0
      have := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
      rw [this, Multiset.sum_zero] at hsum; omega
    obtain ⟨m, hm⟩ := hev
    have hcard2 : (α.val * β.val).cycleFactorsFinset.card = 2 := by
      have hct_card : (α.val * β.val).cycleType.card = (α.val * β.val).cycleFactorsFinset.card := by
        rw [Equiv.Perm.cycleType_def, Multiset.card_map]; rfl
      rw [hct_card] at h2c hc_pos hm; omega
    obtain ⟨c₁, c₂, hc12, hcf⟩ := Finset.card_eq_two.mp hcard2
    have hct : (α.val * β.val).cycleType = {c₁.support.card, c₂.support.card} := by
      rw [Equiv.Perm.cycleType_def, hcf]
      have hnd : ({c₁, c₂} : Finset (Equiv.Perm (Fin 6))).val = c₁ ::ₘ {c₂} := by
        rw [Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hc12)]; rfl
      rw [hnd]; simp
    have hs12 : c₁.support.card + c₂.support.card = 6 := by rw [hct] at hsum; simpa using hsum
    have hge1 : 2 ≤ c₁.support.card := hge2 _ (by rw [hct]; simp)
    have hge2' : 2 ≤ c₂.support.card := hge2 _ (by rw [hct]; simp)
    -- Exclude a 2-cycle paired with a 4-cycle:
    have hno2 : ∀ c c' : Equiv.Perm (Fin 6), c ≠ c' →
        (α.val * β.val).cycleFactorsFinset = {c, c'} → c.support.card ≠ 2 := fun c c' hne heq hc2 => by
      have hcmem : c ∈ (α.val * β.val).cycleFactorsFinset := heq ▸ by simp
      have hc'mem : c' ∈ (α.val * β.val).cycleFactorsFinset := heq ▸ by simp
      obtain ⟨hc_cyc, hc_eq⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcmem
      obtain ⟨hc'_cyc, hc'_eq⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc'mem
      obtain ⟨x, y, hxy, hcsupp⟩ := Finset.card_eq_two.mp hc2
      have hx_in : x ∈ c.support := hcsupp ▸ by simp
      have hy_in : y ∈ c.support := hcsupp ▸ by simp
      have hcx : c x = y := by
        have hmem : c x ∈ c.support := Equiv.Perm.apply_mem_support.mpr hx_in
        rw [hcsupp, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left (Equiv.Perm.mem_support.mp hx_in)
      have hcy : c y = x := by
        have hmem : c y ∈ c.support := Equiv.Perm.apply_mem_support.mpr hy_in
        rw [hcsupp, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_right (Equiv.Perm.mem_support.mp hy_in)
      have hπx : (α.val * β.val) x = y := (hc_eq x hx_in).symm.trans hcx
      have hπy : (α.val * β.val) y = x := (hc_eq y hy_in).symm.trans hcy
      let z := α.val x; let w := α.val y
      have hβy : β.val y = z := by
        have h := congrArg α.val hπy; simp only [Equiv.Perm.mul_apply, α.apply_apply] at h; exact h
      have hβx : β.val x = w := by
        have h := congrArg α.val hπx; simp only [Equiv.Perm.mul_apply, α.apply_apply] at h; exact h
      have hπz : (α.val * β.val) z = w := by
        simp only [Equiv.Perm.mul_apply, ← hβy, β.apply_apply]; rfl
      have hπw : (α.val * β.val) w = z := by
        simp only [Equiv.Perm.mul_apply, ← hβx, β.apply_apply]; rfl
      have hzw : z ≠ w := fun h => hxy (α.val.injective h)
      have hzx : z ≠ x := α.ne_self x
      have hzy : z ≠ y := fun h => β.ne_self y (hβy.trans h)
      have hz_supp : z ∈ (α.val * β.val).support := Equiv.Perm.mem_support.mpr (hπz.symm ▸ hzw.symm)
      have hz_nc : z ∉ c.support := by rw [hcsupp]; simp [hzx, hzy]
      have hsum' : c.support.card + c'.support.card = 6 := by
        have hct' : (α.val * β.val).cycleType = {c.support.card, c'.support.card} := by
          rw [Equiv.Perm.cycleType_def, heq]
          have hnd : ({c, c'} : Finset (Equiv.Perm (Fin 6))).val = c ::ₘ {c'} := by
            rw [Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hne)]; rfl
          rw [hnd]; simp
        rw [hct'] at hsum; simpa using hsum
      have hz_in' : z ∈ c'.support := by
        have hsub_u : c.support ∪ c'.support ⊆ (α.val * β.val).support :=
          Finset.union_subset
            (fun u hu => Equiv.Perm.mem_support.mpr (by rw [← hc_eq u hu]; exact Equiv.Perm.mem_support.mp hu))
            (fun u hu => Equiv.Perm.mem_support.mpr (by rw [← hc'_eq u hu]; exact Equiv.Perm.mem_support.mp hu))
        have hdisj_cc' : Disjoint c.support c'.support :=
          (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint (α.val * β.val) hcmem hc'mem hne).disjoint_support
        have hsup_eq : c.support ∪ c'.support = (α.val * β.val).support :=
          Finset.eq_of_subset_of_card_le hsub_u (by rw [Finset.card_union_of_disjoint hdisj_cc', hsum', hcard])
        rw [← hsup_eq, Finset.mem_union] at hz_supp
        exact hz_supp.resolve_left hz_nc
      have hc'z : c' z = w := (hc'_eq z hz_in').trans hπz
      have hw_in' : w ∈ c'.support := hc'z ▸ Equiv.Perm.apply_mem_support.mpr hz_in'
      have hc'w : c' w = z := (hc'_eq w hw_in').trans hπw
      have hpow : ∀ k : ℕ, (c' ^ k) z = z ∨ (c' ^ k) z = w := fun k => by
        induction k with
        | zero => left; rfl
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h | h
          · right; rw [h, hc'z]
          · left; rw [h, hc'w]
      have hsub' : c'.support ⊆ ({z, w} : Finset (Fin 6)) := fun u hu => by
        obtain ⟨k, hk⟩ := (hc'_cyc.sameCycle (Equiv.Perm.mem_support.mp hz_in') (Equiv.Perm.mem_support.mp hu)).exists_nat_pow_eq
        rw [← hk]; rcases hpow k with h | h <;> simp [h]
      have hle2 : c'.support.card ≤ 2 := (Finset.card_le_card hsub').trans (by rw [Finset.card_pair hzw])
      omega
    have hne1 : c₁.support.card ≠ 2 := hno2 c₁ c₂ hc12 hcf
    have hne2 : c₂.support.card ≠ 2 := hno2 c₂ c₁ hc12.symm (hcf.trans (Finset.pair_comm c₁ c₂))
    have hc1_3 : c₁.support.card = 3 := by omega
    have hc2_3 : c₂.support.card = 3 := by omega
    rw [hct, hc1_3, hc2_3]

lemma orbitType3_pushPM3 {n : ℕ} {S : Finset (Fin (2 * n))} {ι : Fin 6 → Fin (2 * n)}
    (hinj : Function.Injective ι) (himg : Finset.univ.image ι = S) (α β : PM 3) :
    let E := pushPM3 ι hinj himg α
    let G := pushPM3 ι hinj himg β
    let FG : MatchOn E.val.support := ⟨G.val, G.prop.1, (pushPM3_support hinj himg β).trans (pushPM3_support hinj himg α).symm |>.subset⟩
    (orbitType3 E FG = 0 ↔ pmRel (idPart 3) α β) ∧
    (orbitType3 E FG = 1 ↔ pmRel (flipPart 3 (by omega)) α β) ∧
    (orbitType3 E FG = 2 ↔ pmRel (singleCyclePart 3 (by omega)) α β) := by
  dsimp only
  set E := pushPM3 ι hinj himg α
  set G := pushPM3 ι hinj himg β
  set FG : MatchOn E.val.support := ⟨G.val, G.prop.1, ((pushPM3_support hinj himg β).trans (pushPM3_support hinj himg α).symm).subset⟩
  have hFG_card : FG.val.support.card = 6 := G.prop.2
  have hs_eq : (E.val.support.filter (fun y => FG.val y = E.val y)).card =
      (Finset.univ.filter (fun x : Fin 6 => β.val x = α.val x)).card := by
    symm
    refine Finset.card_bij (fun x _ => ι x) ?_ (fun _ _ _ _ h => hinj h) ?_
    · intro x hx
      have hEq := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨(pushPM3_support hinj himg α).symm ▸ himg ▸ Finset.mem_image_of_mem ι (Finset.mem_univ x), ?_⟩
      change G.val (ι x) = E.val (ι x)
      rw [pushPM3_apply, pushPM3_apply, hEq]
    · intro y hy
      obtain ⟨hyE, hyeq⟩ := Finset.mem_filter.mp hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ (pushPM3_support hinj himg α ▸ hyE))
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj ?_⟩, rfl⟩
      rw [← pushPM3_apply hinj himg β, ← pushPM3_apply hinj himg α]; exact hyeq
  have hfix_supp : (Finset.univ.filter (fun x : Fin 6 => β.val x = α.val x)).card + (α.val * β.val).support.card = 6 := by
    have hcomp : (α.val * β.val).support = Finset.univ.filter (fun x : Fin 6 => β.val x ≠ α.val x) := by
      ext x; simp only [Equiv.Perm.mem_support, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
      constructor
      · intro h heq; exact h (by rw [heq, α.apply_apply])
      · intro h heq; exact h (by have := congrArg α.val heq; rwa [α.apply_apply] at this)
    have hunion : Finset.univ.filter (fun x : Fin 6 => β.val x = α.val x) ∪
        Finset.univ.filter (fun x : Fin 6 => β.val x ≠ α.val x) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact em _
    have hdisj : Disjoint (Finset.univ.filter (fun x : Fin 6 => β.val x = α.val x))
        (Finset.univ.filter (fun x : Fin 6 => β.val x ≠ α.val x)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hcomp, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hfix_even : Even (Finset.univ.filter (fun x : Fin 6 => β.val x = α.val x)).card := by
    let Fset := Finset.univ.filter (fun x : Fin 6 => β.val x = α.val x)
    have hlt_gt : (Fset.filter (fun x => x < α.val x)).card = (Fset.filter (fun x => α.val x < x)).card := by
      refine Finset.card_bij (fun x _ => α.val x) ?_ (fun _ _ _ _ h => α.val.injective h) ?_
      · intro x hx
        obtain ⟨hxF, hlt⟩ := Finset.mem_filter.mp hx
        have hba : β.val x = α.val x := (Finset.mem_filter.mp hxF).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by rw [α.apply_apply]; exact hlt⟩
        rw [← hba, β.apply_apply]; rw [hba, α.apply_apply]
      · intro y hy
        obtain ⟨hyF, hgt⟩ := Finset.mem_filter.mp hy
        have hba : β.val y = α.val y := (Finset.mem_filter.mp hyF).2
        refine ⟨α.val y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by rw [α.apply_apply]; exact hgt⟩, α.apply_apply y⟩
        rw [← hba, β.apply_apply]; rw [hba, α.apply_apply]
    have hpart : Fset = Fset.filter (fun x => x < α.val x) ∪ Fset.filter (fun x => α.val x < x) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hx => (lt_or_gt_of_ne (α.ne_self x).symm).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩),
             fun h => h.elim And.left And.left⟩
    have hdisj : Disjoint (Fset.filter (fun x => x < α.val x)) (Fset.filter (fun x => α.val x < x)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    refine ⟨(Fset.filter (fun x => x < α.val x)).card, ?_⟩
    change Fset.card = _
    conv_lhs => rw [hpart]
    rw [Finset.card_union_of_disjoint hdisj, hlt_gt]
  have hsupp_ne2 : (α.val * β.val).support.card ≠ 2 := fun h2 => by
    have hsum : (α.val * β.val).cycleType.sum = 2 := by rw [Equiv.Perm.sum_cycleType, h2]
    have hge2 : ∀ x ∈ (α.val * β.val).cycleType, 2 ≤ x := fun _ hx => Equiv.Perm.two_le_of_mem_cycleType hx
    have h2c : 2 * (α.val * β.val).cycleType.card ≤ 2 := by
      have := Multiset.card_nsmul_le_sum (s := (α.val * β.val).cycleType) (a := 2) hge2
      rw [smul_eq_mul, mul_comm, hsum] at this; exact this
    have hc_pos : 0 < (α.val * β.val).cycleType.card := by
      by_contra h0; push Not at h0
      have := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
      rw [this, Multiset.sum_zero] at hsum; omega
    obtain ⟨m, hm⟩ : Even (α.val * β.val).cycleType.card := by
      rw [Equiv.Perm.cycleType_def, Multiset.card_map]; exact even_card_cycleFactors α β
    omega
  obtain ⟨k, hk⟩ := hfix_even
  have hot_val : orbitType3 E FG = if k = 3 then 0 else if k = 1 then 1 else 2 := by
    unfold orbitType3; dsimp only; rw [hFG_card, hs_eq, hk]
    have h6 : 6 / 2 = 3 := rfl
    have h2k : (k + k) / 2 = k := by omega
    rw [h6, h2k]; simp only [↓reduceIte]
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 3 := by omega
  rw [hot_val, pmRel_idPart_iff, pmRel_flip_iff (by omega), pmRel_singleCycle3_iff]
  have hαβ_eq : α = β ↔ (α.val * β.val).support.card = 0 := by
    rw [Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff]
    constructor
    · rintro rfl; exact α.prop.1
    · intro h; apply Subtype.ext; apply Equiv.Perm.ext; intro x
      have hx := Equiv.Perm.ext_iff.mp h x
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at hx
      have := congrArg α.val hx; rw [α.apply_apply] at this; exact this.symm
  rw [hαβ_eq]
  rcases hk_cases with rfl | rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · simp only [show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
        show (2 : Fin 10) ≠ 0 by decide, false_iff]; omega
    · simp only [show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
        show (2 : Fin 10) ≠ 1 by decide, false_iff]; omega
    · simp only [show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, true_iff]; omega
  · refine ⟨?_, ?_, ?_⟩
    · simp only [show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, show (1 : Fin 10) ≠ 0 by decide, false_iff]; omega
    · simp only [show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, true_iff]; omega
    · simp only [show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, show (1 : Fin 10) ≠ 2 by decide, false_iff]; omega
  · refine ⟨?_, ?_, ?_⟩
    · simp only [↓reduceIte, true_iff]; omega
    · simp only [↓reduceIte, show (0 : Fin 10) ≠ 1 by decide, false_iff]; omega
    · simp only [↓reduceIte, show (0 : Fin 10) ≠ 2 by decide, false_iff]; omega

lemma valency_singleCycle_three : valency 3 (singleCyclePart 3 (by omega)) = 8 := by
  have h1 : singleCyclePart 1 (by omega) = idPart 1 := by apply Nat.Partition.ext; rfl
  have hv1 : valency 1 (singleCyclePart 1 (by omega)) = 1 := by rw [h1, valency_idPart]
  have hv2 : valency 2 (singleCyclePart 2 (by omega)) = 2 * 1 * valency 1 (singleCyclePart 1 (by omega)) :=
    valency_singleCycle_succ (m := 2) (by omega)
  have hv3 : valency 3 (singleCyclePart 3 (by omega)) = 2 * 2 * valency 2 (singleCyclePart 2 (by omega)) :=
    valency_singleCycle_succ (m := 3) (by omega)
  rw [hv1] at hv2; rw [hv2] at hv3; exact hv3

/-- Exact 3-layer spectral classification on `PMVec 3` for linear combinations
    `c0 • I + c1 • A_{[2,1]} + c2 • A_{[3]}`. -/
lemma T3_eig_cases (c0 c1 c2 lam : ℝ) {v : PMVec 3} (hv0 : v ≠ 0)
    (heig : ∀ α : PM 3,
      lam * v α = c0 * v α + c1 * (A_op (flipPart 3 (by omega)) v) α +
        c2 * (A_op (singleCyclePart 3 (by omega)) v) α) :
    (inner ℝ (onesPM 3) v ≠ 0 ∧ lam = c0 + 6 * c1 + 8 * c2) ∨
    lam = c0 + c1 - 2 * c2 ∨
    lam = c0 - 3 * c1 + 2 * c2 := by
  let T : PMVec 3 →ₗ[ℝ] PMVec 3 :=
    c0 • LinearMap.id + c1 • A_op (flipPart 3 (by omega)) + c2 • A_op (singleCyclePart 3 (by omega))
  have hTv : T v = lam • v := by
    ext α; simp only [T, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact (heig α).symm
  have hA_ones : ∀ μ : Nat.Partition 3, A_op μ (onesPM 3) = (valency 3 μ : ℝ) • onesPM 3 := fun μ => by
    ext α; rw [A_op_apply, PiLp.smul_apply, smul_eq_mul, onesPM_apply, mul_one]
    simp [onesPM_apply, card_filter_pmRel]
  have hT_W0 : ∀ u ∈ W_le 3 0, T u = (c0 + 6 * c1 + 8 * c2) • u := fun u hu => by
    rw [W_le_zero_eq_span_ones, Submodule.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu
    rw [map_smul]
    have h1 : T (onesPM 3) = (c0 + 6 * c1 + 8 * c2) • onesPM 3 := by
      simp only [T, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        hA_ones, valency_flipPart (n := 3) (by omega), valency_singleCycle_three, smul_smul]
      ext α; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesPM_apply]; push_cast; ring
    rw [h1, smul_comm]
  have hT_W1 : ∀ u ∈ W_layer 3 1, T u = (c0 + c1 - 2 * c2) • u := fun u hu => by
    have hfl := L0_A_op_W1 (n := 3) (by omega) (flipPart 3 (by omega)) hu
    have hsc := L0_A_op_W1 (n := 3) (by omega) (singleCyclePart 3 (by omega)) hu
    have hp_fl : partCount (flipPart 3 (by omega)) 1 = 1 := partCount_flipPart_one (n := 3) (by omega)
    have hp_sc : partCount (singleCyclePart 3 (by omega)) 1 = 0 := by
      unfold partCount singleCyclePart; decide
    have hfl_val : (valency 3 (flipPart 3 (by omega)) : ℝ) * omegaW1 3 (flipPart 3 (by omega)) = 1 := by
      rw [valency_flipPart (n := 3) (by omega)]; unfold omegaW1; rw [hp_fl]; norm_num
    have hsc_val : (valency 3 (singleCyclePart 3 (by omega)) : ℝ) * omegaW1 3 (singleCyclePart 3 (by omega)) = -2 := by
      rw [valency_singleCycle_three]; unfold omegaW1; rw [hp_sc]; norm_num
    rw [hfl_val] at hfl; rw [hsc_val] at hsc
    simp only [T, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hfl, hsc, smul_smul]
    ext α; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hT_W2 : ∀ u ∈ W_ge 3 2, T u = (c0 - 3 * c1 + 2 * c2) • u := fun u hu => by
    have hfl := L6_alternating_layer 3 (flipPart 3 (by omega)) u hu
    have hsc := L6_alternating_layer 3 (singleCyclePart 3 (by omega)) u hu
    have hc_fl : (flipPart 3 (by omega)).parts.card = 2 := by unfold flipPart; decide
    have hc_sc : (singleCyclePart 3 (by omega)).parts.card = 1 := by unfold singleCyclePart; decide
    have hfl_val : (valency 3 (flipPart 3 (by omega)) : ℝ) * (-1 / 2 : ℝ) ^ (3 - (flipPart 3 (by omega)).parts.card) = -3 := by
      rw [valency_flipPart (n := 3) (by omega), hc_fl]; norm_num
    have hsc_val : (valency 3 (singleCyclePart 3 (by omega)) : ℝ) * (-1 / 2 : ℝ) ^ (3 - (singleCyclePart 3 (by omega)).parts.card) = 2 := by
      rw [valency_singleCycle_three, hc_sc]; norm_num
    rw [hfl_val] at hfl; rw [hsc_val] at hsc
    simp only [T, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hfl, hsc, smul_smul]
    ext α; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  -- Orthogonal decomposition v = v0 + (v1 + v2) with v0 ∈ W_le 3 0, v1 ∈ W_layer 3 1, v2 ∈ W_ge 3 2:
  obtain ⟨v0, hv0_mem, vge1, hvge1_mem, hv_eq1⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W_le 3 0) v
  obtain ⟨v1, hv1_le, v2, hv2_ge, hv_eq2⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W_le 3 1) vge1
  have hv2_ge1 : v2 ∈ W_ge 3 1 := W_ge_anti (n := 3) (r := 1) (s := 2) (by omega) (by omega) hv2_ge
  have hv1_ge1 : v1 ∈ W_ge 3 1 := by
    have hsub : v1 = vge1 - v2 := eq_sub_of_add_eq hv_eq2.symm
    rw [hsub]; exact Submodule.sub_mem _ hvge1_mem hv2_ge1
  have hv1_mem : v1 ∈ W_layer 3 1 := ⟨hv1_le, hv1_ge1⟩
  have h01 : inner ℝ v0 v1 = 0 := hv1_ge1 v0 hv0_mem
  have h02 : inner ℝ v0 v2 = 0 := hv2_ge1 v0 hv0_mem
  have h12 : inner ℝ v1 v2 = 0 := hv2_ge v1 hv1_le
  have hTv_exp : (c0 + 6 * c1 + 8 * c2) • v0 + (c0 + c1 - 2 * c2) • v1 + (c0 - 3 * c1 + 2 * c2) • v2 =
      lam • (v0 + v1 + v2) := by
    have hv_full : v = v0 + (v1 + v2) := hv_eq1.trans (by rw [hv_eq2])
    calc (c0 + 6 * c1 + 8 * c2) • v0 + (c0 + c1 - 2 * c2) • v1 + (c0 - 3 * c1 + 2 * c2) • v2
        = T v0 + (T v1 + T v2) := by rw [hT_W0 v0 hv0_mem, hT_W1 v1 hv1_mem, hT_W2 v2 hv2_ge, add_assoc]
      _ = T v := by rw [← map_add, ← map_add, ← hv_full]
      _ = lam • v := hTv
      _ = lam • (v0 + v1 + v2) := by rw [hv_full, add_assoc]
  by_cases h0 : v0 ≠ 0
  · left
    have hnorm0 : (0 : ℝ) < ‖v0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
    have hlam : lam = c0 + 6 * c1 + 8 * c2 := by
      have hi := congrArg (inner ℝ v0) hTv_exp
      simp only [inner_add_right, inner_smul_right, h01, h02, mul_zero, add_zero, real_inner_self_eq_norm_sq] at hi
      nlinarith
    have hone_ne : inner ℝ (onesPM 3) v ≠ 0 := by
      have hone_mem : onesPM 3 ∈ W_le 3 0 := by
        rw [W_le_zero_eq_span_ones]; exact Submodule.subset_span (Set.mem_singleton _)
      have h1 : inner ℝ (onesPM 3) v = inner ℝ (onesPM 3) v0 := by
        rw [hv_eq1, inner_add_right, hvge1_mem (onesPM 3) hone_mem, add_zero]
      rw [h1]
      rw [W_le_zero_eq_span_ones, Submodule.mem_span_singleton] at hv0_mem
      obtain ⟨a, ha⟩ := hv0_mem
      have ha0 : a ≠ 0 := fun h => h0 (by rw [← ha, h, zero_smul])
      have hone0 : onesPM 3 ≠ 0 := fun h => by
        have := congrArg (fun f : PMVec 3 => f (stdPM 3)) h
        simp [onesPM_apply] at this
      rw [← ha, inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_ne_zero ha0 (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hone0)))
    exact ⟨hone_ne, hlam⟩
  · push Not at h0
    by_cases h1 : v1 ≠ 0
    · right; left
      have hnorm1 : (0 : ℝ) < ‖v1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
      have hi := congrArg (inner ℝ v1) hTv_exp
      have h10 : inner ℝ v1 v0 = 0 := by rw [real_inner_comm, h01]
      simp only [inner_add_right, inner_smul_right, h10, h12, mul_zero, zero_add, add_zero, real_inner_self_eq_norm_sq] at hi
      nlinarith
    · push Not at h1
      right; right
      have h2 : v2 ≠ 0 := fun h => hv0 (by rw [hv_eq1, hv_eq2, h0, h1, h, add_zero, add_zero])
      have hnorm2 : (0 : ℝ) < ‖v2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h2)
      have hi := congrArg (inner ℝ v2) hTv_exp
      have h20 : inner ℝ v2 v0 = 0 := by rw [real_inner_comm, h02]
      have h21 : inner ℝ v2 v1 = 0 := by rw [real_inner_comm, h12]
      simp only [inner_add_right, inner_smul_right, h20, h21, mul_zero, zero_add, real_inner_self_eq_norm_sq] at hi
      nlinarith

/-- Core `W_3^{(n)}` localization reduction (`n ≥ 5`): given an eigenvector `f ∈ W_layer n 3`,
    produces a nonzero localized vector `v : PMVec 3` satisfying the `T3` eigenvalue equation
    and satisfying `inner (onesPM 3) v = ∑ G ∈ fullMatchOn n 3 S, N_op n 3 f G`. -/
lemma L7_W3_localize_vec {n : ℕ} (hn : 5 ≤ n) (μ : Nat.Partition n)
    {lam : ℝ} {f : PMVec n} (hf : f ∈ W_layer n 3) (hf0 : f ≠ 0) (heig : A_op μ f = lam • f) :
    ∃ (S : Finset (Fin (2 * n))) (_ : S.card = 6) (v : PMVec 3),
      v ≠ 0 ∧
      inner ℝ (onesPM 3) v = ∑ G ∈ fullMatchOn n 3 S, N_op n 3 f G ∧
      let cem : ℝ := if n = 5 then 0 else c3_em n μ
      ∀ α : PM 3,
        lam * v α =
          ((valency n μ : ℝ) * (c3_111_0 n μ - cem)) * v α +
          ((valency n μ : ℝ) * (c3_21_0 n μ - cem)) * (A_op (flipPart 3 (by omega)) v) α +
          ((valency n μ : ℝ) * (c3_3_0 n μ - cem)) * (A_op (singleCyclePart 3 (by omega)) v) α := by
  let g := N_op n 3 f
  have hg_ne0 : g ≠ 0 := by
    intro h0
    have horth : f ∈ W_ge n 4 := (mem_W_ge_succ_iff (r := 3)).mpr h0
    have hself : inner ℝ f f = 0 := horth f hf.1
    rw [real_inner_self_eq_norm_sq] at hself
    exact hf0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hself))
  obtain ⟨E₀, hgE₀⟩ : ∃ E₀ : PartialMatch n 3, g E₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hg_ne0 (funext hall)
  let S := E₀.val.support
  obtain ⟨ι, hinj, himg, _⟩ := E₀.exists_six_of_three
  let v : PMVec 3 := WithLp.toLp 2 (fun α : PM 3 => g (pushPM3 ι hinj himg α))
  have hv0 : v ≠ 0 := by
    intro hvz
    have hα0 := congrArg (fun u : PMVec 3 => u (pullPM3 ι hinj himg E₀ rfl)) hvz
    change g (pushPM3 ι hinj himg (pullPM3 ι hinj himg E₀ rfl)) = 0 at hα0
    rw [pushPM3_pullPM3] at hα0; exact hgE₀ hα0
  have hsum_v : inner ℝ (onesPM 3) v = ∑ G ∈ fullMatchOn n 3 S, g G := by
    rw [inner_onesPM]
    refine Finset.sum_bij (fun α _ => pushPM3 ι hinj himg α) ?_ ?_ ?_ ?_
    · intro α _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pushPM3_support hinj himg α⟩
    · intro α1 _ α2 _ h; exact pushPM3_injective hinj himg h
    · intro G hG
      have hGS : G.val.support = S := (Finset.mem_filter.mp hG).2
      exact ⟨pullPM3 ι hinj himg G hGS, Finset.mem_univ _, pushPM3_pullPM3 hinj himg G hGS⟩
    · intro α _; rfl
  refine ⟨S, E₀.prop.2, v, hv0, hsum_v, ?_⟩
  dsimp only; intro α
  let E := pushPM3 ι hinj himg α
  have hES : E.val.support = S := pushPM3_support hinj himg α
  have h1 : lam * v α = N_op n 3 (A_op μ f) E := by
    change lam * N_op n 3 f E = N_op n 3 (A_op μ f) E
    rw [heig, map_smul]; rfl
  rw [h1, L7_master_localization (by omega : 3 ≤ n) μ hf.2 E]
  have hsum_G : (∑ G ∈ fullMatchOn n 3 E.val.support,
      (∑ F : MatchOn E.val.support,
        if subMatch F.val G.val then (-1 : ℝ) ^ (3 - F.val.support.card / 2) * cExact μ E F else 0) * N_op n 3 f G) =
      ∑ β : PM 3,
        (valency n μ : ℝ) *
          (let cem : ℝ := if n = 5 then 0 else c3_em n μ
           if pmRel (idPart 3) α β then c3_111_0 n μ - cem
           else if pmRel (flipPart 3 (by omega)) α β then c3_21_0 n μ - cem
           else c3_3_0 n μ - cem) * v β := by
    symm
    refine Finset.sum_bij (fun β _ => pushPM3 ι hinj himg β) ?_ ?_ ?_ ?_
    · intro β _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (pushPM3_support hinj himg β).trans hES.symm⟩
    · intro β1 _ β2 _ h; exact pushPM3_injective hinj himg h
    · intro G hG
      have hGS : G.val.support = S := (Finset.mem_filter.mp hG).2.trans hES
      exact ⟨pullPM3 ι hinj himg G hGS, Finset.mem_univ _, pushPM3_pullPM3 hinj himg G hGS⟩
    · intro β _
      have hEG : (pushPM3 ι hinj himg β).val.support = E.val.support :=
        (pushPM3_support hinj himg β).trans hES.symm
      rw [L7_r3_mobius_coeff hn μ hEG]
      have hot := orbitType3_pushPM3 hinj himg α β
      dsimp only at hot ⊢
      congr 1; congr 1
      refine ite_congr (propext hot.1.symm) (fun _ => rfl) (fun _ => ite_congr (propext hot.2.1.symm) (fun _ => rfl) (fun _ => rfl))
  rw [hsum_G]
  let cem : ℝ := if n = 5 then 0 else c3_em n μ
  have hpart : ∀ β : PM 3,
      (valency n μ : ℝ) *
        (if pmRel (idPart 3) α β then c3_111_0 n μ - cem
         else if pmRel (flipPart 3 (by omega)) α β then c3_21_0 n μ - cem
         else c3_3_0 n μ - cem) * v β =
      ((valency n μ : ℝ) * (c3_111_0 n μ - cem)) * (if pmRel (idPart 3) α β then v β else 0) +
      ((valency n μ : ℝ) * (c3_21_0 n μ - cem)) * (if pmRel (flipPart 3 (by omega)) α β then v β else 0) +
      ((valency n μ : ℝ) * (c3_3_0 n μ - cem)) * (if pmRel (singleCyclePart 3 (by omega)) α β then v β else 0) := fun β => by
    have hot := orbitType3_pushPM3 hinj himg α β
    dsimp only at hot
    let FGβ : MatchOn E.val.support := ⟨(pushPM3 ι hinj himg β).val, (pushPM3 ι hinj himg β).prop.1,
      ((pushPM3_support hinj himg β).trans (pushPM3_support hinj himg α).symm).subset⟩
    have hcases : orbitType3 E FGβ = 0 ∨ orbitType3 E FGβ = 1 ∨ orbitType3 E FGβ = 2 := by
      unfold orbitType3; dsimp only
      have h6 : FGβ.val.support.card / 2 = 3 := by
        change (pushPM3 ι hinj himg β).val.support.card / 2 = 3
        rw [(pushPM3 ι hinj himg β).prop.2]
      rw [h6]; simp only [↓reduceIte]
      generalize (E.val.support.filter (fun x => FGβ.val x = E.val x)).card / 2 = s
      by_cases hs3 : s = 3
      · simp [hs3]
      · by_cases hs1 : s = 1 <;> simp [hs3, hs1]
    rcases hcases with h | h | h
    · have h0 : pmRel (idPart 3) α β := hot.1.mp h
      have h1 : ¬ pmRel (flipPart 3 (by omega)) α β := fun h' => absurd (h.symm.trans (hot.2.1.mpr h')) (by decide)
      have h2 : ¬ pmRel (singleCyclePart 3 (by omega)) α β := fun h' => absurd (h.symm.trans (hot.2.2.mpr h')) (by decide)
      simp only [h0, h1, h2, ↓reduceIte, mul_zero, add_zero]
    · have h0 : ¬ pmRel (idPart 3) α β := fun h' => absurd (h.symm.trans (hot.1.mpr h')) (by decide)
      have h1 : pmRel (flipPart 3 (by omega)) α β := hot.2.1.mp h
      have h2 : ¬ pmRel (singleCyclePart 3 (by omega)) α β := fun h' => absurd (h.symm.trans (hot.2.2.mpr h')) (by decide)
      simp only [h0, h1, h2, ↓reduceIte, mul_zero, zero_add, add_zero]
    · have h0 : ¬ pmRel (idPart 3) α β := fun h' => absurd (h.symm.trans (hot.1.mpr h')) (by decide)
      have h1 : ¬ pmRel (flipPart 3 (by omega)) α β := fun h' => absurd (h.symm.trans (hot.2.1.mpr h')) (by decide)
      have h2 : pmRel (singleCyclePart 3 (by omega)) α β := hot.2.2.mp h
      simp only [h0, h1, h2, ↓reduceIte, mul_zero, zero_add]
  have hsum_rw : (∑ β : PM 3,
      (valency n μ : ℝ) *
        (let cem' : ℝ := if n = 5 then 0 else c3_em n μ
         if pmRel (idPart 3) α β then c3_111_0 n μ - cem'
         else if pmRel (flipPart 3 (by omega)) α β then c3_21_0 n μ - cem'
         else c3_3_0 n μ - cem') * v β) =
      ((valency n μ : ℝ) * (c3_111_0 n μ - cem)) * (∑ β : PM 3, if pmRel (idPart 3) α β then v β else 0) +
      ((valency n μ : ℝ) * (c3_21_0 n μ - cem)) * (∑ β : PM 3, if pmRel (flipPart 3 (by omega)) α β then v β else 0) +
      ((valency n μ : ℝ) * (c3_3_0 n μ - cem)) * (∑ β : PM 3, if pmRel (singleCyclePart 3 (by omega)) α β then v β else 0) := by
    rw [Finset.sum_congr rfl fun β _ => hpart β, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum_rw]
  have hid : (∑ β : PM 3, if pmRel (idPart 3) α β then v β else 0) = v α := by
    have : (∑ β : PM 3, if pmRel (idPart 3) α β then v β else 0) = ∑ β : PM 3, if α = β then v β else 0 :=
      Finset.sum_congr rfl fun β _ => by simp only [pmRel_idPart_iff]
    rw [this]; simp
  rw [hid, ← A_op_apply, ← A_op_apply]

/-- Generic Rayleigh-quotient wrapper for `A_op μ` restricted to `W_layer n r`,
    avoiding `isDefEq` unfolding of `A_op` on concrete small `n` (such as `n = 5`). -/
lemma rayleigh_bounds_of_W_layer_eigs {n r : ℕ} (hr : r ≤ n) (μ : Nat.Partition n) (a b : ℝ)
    (heig : ∀ lam (f : PMVec n), f ∈ W_layer n r → f ≠ 0 → A_op μ f = lam • f → a ≤ lam ∧ lam ≤ b)
    {f : PMVec n} (hf : f ∈ W_layer n r) :
    a * ‖f‖ ^ 2 ≤ inner ℝ f (A_op μ f) ∧ inner ℝ f (A_op μ f) ≤ b * ‖f‖ ^ 2 := by
  have hinv : ∀ u ∈ W_layer n r, A_op μ u ∈ W_layer n r := fun _ hu => A_op_mapsTo_W_layer hr μ hu
  let T := (A_op μ).restrict hinv
  have hTsym : T.IsSymmetric := isSymmetric_restrict (A_op_isSymmetric μ) hinv
  exact isSymmetric_rayleigh_bounds_of_eigenvectors hTsym (a := a) (b := b)
    (fun lam v hv0 hTeig =>
      heig lam v.val v.prop (fun h => hv0 (Subtype.ext h)) (congrArg Subtype.val hTeig))
    ⟨f, hf⟩

/-- Every eigenvalue of `A_op μ` on `W_layer n 3` (`n ≥ 6`) equals one of
    `v_μ * omegaW3_3 n μ`, `v_μ * omegaW3_21 n μ`, or `v_μ * omegaW3_111 n μ`. -/
theorem L7_W3_eig_eq {n : ℕ} (hn : 6 ≤ n) (μ : Nat.Partition n)
    {lam : ℝ} {f : PMVec n} (hf : f ∈ W_layer n 3) (hf0 : f ≠ 0) (heig : A_op μ f = lam • f) :
    lam = (valency n μ : ℝ) * omegaW3_3 n μ ∨
    lam = (valency n μ : ℝ) * omegaW3_21 n μ ∨
    lam = (valency n μ : ℝ) * omegaW3_111 n μ := by
  obtain ⟨S, _, v, hv0, _, hT3⟩ := L7_W3_localize_vec (by omega) μ hf hf0 heig
  dsimp only at hT3
  have hn5 : n ≠ 5 := by omega
  simp only [hn5, ↓reduceIte] at hT3
  rcases T3_eig_cases _ _ _ lam hv0 hT3 with ⟨_, h⟩ | h | h
  · left; rw [h]; unfold omegaW3_3; ring
  · right; left; rw [h]; unfold omegaW3_21; ring
  · right; right; rw [h]; unfold omegaW3_111; ring

/-- **`Lemma L7` (Exact `W_3^{(n)}` Bounds, all `n ≥ 6`):**
    For every `n ≥ 6`, `μ : Nat.Partition n`, and `f ∈ W_layer n 3`, the normalized Rayleigh quotient
    of `A_op μ` lies in `[min (omegaW3_3) (min (omegaW3_21) (omegaW3_111)), max ...]`. -/
theorem L7_W3_bounds {n : ℕ} (hn : 6 ≤ n) (μ : Nat.Partition n) {f : PMVec n} (hf : f ∈ W_layer n 3) :
    min (omegaW3_3 n μ) (min (omegaW3_21 n μ) (omegaW3_111 n μ)) * (valency n μ : ℝ) * ‖f‖ ^ 2 ≤ inner ℝ f (A_op μ f) ∧
    inner ℝ f (A_op μ f) ≤ max (omegaW3_3 n μ) (max (omegaW3_21 n μ) (omegaW3_111 n μ)) * (valency n μ : ℝ) * ‖f‖ ^ 2 := by
  have hv_nn : (0 : ℝ) ≤ (valency n μ : ℝ) := Nat.cast_nonneg _
  exact rayleigh_bounds_of_W_layer_eigs (by omega) μ _ _
    (fun lam u hu hu0 heig => by
      rcases L7_W3_eig_eq hn μ hu hu0 heig with rfl | rfl | rfl
      · exact ⟨by rw [mul_comm (valency n μ : ℝ)]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hv_nn,
               by rw [mul_comm (valency n μ : ℝ)]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hv_nn⟩
      · exact ⟨by rw [mul_comm (valency n μ : ℝ)]; exact mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) hv_nn,
               by rw [mul_comm (valency n μ : ℝ)]; exact mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hv_nn⟩
      · exact ⟨by rw [mul_comm (valency n μ : ℝ)]; exact mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) hv_nn,
               by rw [mul_comm (valency n μ : ℝ)]; exact mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hv_nn⟩)
    hf

/-- Pole-free `n = 5` complement identity: for any 6-subset `S ⊆ Fin 10`, the sum of `indB G`
    over all 15 perfect matchings `G` on `S` equals the sum of `indB H` over all 3 perfect matchings
    `H` on `Sᶜ` (`|Sᶜ| = 4`), hence belongs to `W_le 5 2`. -/
lemma sum_indB_fullMatchOn_5_3_eq_5_2 (S : Finset (Fin (2 * 5))) (hS : S.card = 6) :
    (∑ G ∈ fullMatchOn 5 3 S, indB G) = ∑ H ∈ fullMatchOn 5 2 Sᶜ, indB H := by
  have hSc : Sᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have hsum_app : ∀ {ι : Type} (s : Finset ι) (f : ι → PMVec 5) (τ : PM 5),
      (∑ i ∈ s, f i) τ = ∑ i ∈ s, f i τ := fun {ι} s f τ => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  ext τ
  rw [hsum_app (fullMatchOn 5 3 S) indB τ, hsum_app (fullMatchOn 5 2 Sᶜ) indB τ]
  simp only [indB_apply]
  have hsum_card : ∀ (r : ℕ) (U : Finset (Fin (2 * 5))), U.card = 2 * r →
      (∑ M ∈ fullMatchOn 5 r U, if subMatch M.val τ.val then (1 : ℝ) else 0) =
        if ∀ x ∈ U, τ.val x ∈ U then (1 : ℝ) else 0 := fun r U hU => by
    by_cases hcl : ∀ x ∈ U, τ.val x ∈ U
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcl)]
      let R := restrictToSet U τ
      have hRsupp : R.val.support = U := Finset.Subset.antisymm R.prop.2 fun x hx => by
        rw [Equiv.Perm.mem_support, restrictToSet_apply]; simp only [hx, hcl x hx, and_self, ↓reduceIte]
        exact τ.ne_self x
      let M₀ : PartialMatch 5 r := ⟨R.val, R.prop.1, by rw [hRsupp, hU]⟩
      have hM₀_in : M₀ ∈ fullMatchOn 5 r U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRsupp⟩
      have hM₀_sub : subMatch M₀.val τ.val := fun x hx => by
        have hxU : x ∈ U := hRsupp ▸ hx
        change τ.val x = (restrictToSet U τ).val x
        rw [restrictToSet_apply]; simp [hxU, hcl x hxU]
      rw [← Finset.add_sum_erase _ _ hM₀_in, ite_eq_left_of_eq_true _ _ (eq_true hM₀_sub)]
      have hzero : ∑ M ∈ (fullMatchOn 5 r U).erase M₀, (if subMatch M.val τ.val then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun M hM => by
          obtain ⟨hne, hMin⟩ := Finset.mem_erase.mp hM
          have hMU : M.val.support = U := (Finset.mem_filter.mp hMin).2
          have hns : ¬ subMatch M.val τ.val := fun hs => hne (by
            apply Subtype.ext; apply Equiv.Perm.ext; intro x
            by_cases hx : x ∈ U
            · rw [← hs x (hMU.symm ▸ hx), ← hM₀_sub x (hRsupp.symm ▸ hx)]
            · rw [Equiv.Perm.notMem_support.mp (hMU.symm ▸ hx), Equiv.Perm.notMem_support.mp (hRsupp.symm ▸ hx)])
          simp [hns]
      rw [hzero, add_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcl)]
      push Not at hcl; obtain ⟨x, hxU, hτx⟩ := hcl
      exact Finset.sum_eq_zero fun M hM => by
        have hMU : M.val.support = U := (Finset.mem_filter.mp hM).2
        have hns : ¬ subMatch M.val τ.val := fun hs => by
          have hMx : M.val x ∈ M.val.support := M.apply_mem_support (hMU.symm ▸ hxU)
          rw [hMU, ← hs x (hMU.symm ▸ hxU)] at hMx
          exact hτx hMx
        simp [hns]
  rw [hsum_card 3 S hS, hsum_card 2 Sᶜ hSc]
  have hiff : (∀ x ∈ S, τ.val x ∈ S) ↔ (∀ x ∈ Sᶜ, τ.val x ∈ Sᶜ) := by
    constructor
    · intro h x hx; rw [Finset.mem_compl] at hx ⊢
      intro hτ; exact hx (by have := h (τ.val x) hτ; rwa [τ.apply_apply] at this)
    · intro h x hx; by_contra hτ
      have h1 := h (τ.val x) (Finset.mem_compl.mpr hτ)
      rw [Finset.mem_compl, τ.apply_apply] at h1; exact h1 hx
  simp only [hiff]

/-- Pole-free `n = 5` `W_layer 5 3` eigenvalue classification: `[2, 3]` does not exist at `n = 5`,
    so `inner (onesPM 3) v = 0` annihilates the `[3]` component and leaves `{omegaW3_21, omegaW3_111}`. -/
theorem L7_W3_n5_eig_eq (μ : Nat.Partition 5)
    {lam : ℝ} {f : PMVec 5} (hf : f ∈ W_layer 5 3) (hf0 : f ≠ 0) (heig : A_op μ f = lam • f) :
    lam = (valency 5 μ : ℝ) * omegaW3_21 5 μ ∨
    lam = (valency 5 μ : ℝ) * omegaW3_111 5 μ := by
  obtain ⟨S, hS, v, hv0, hsum_v, hT3⟩ := L7_W3_localize_vec (le_refl 5) μ hf hf0 heig
  dsimp only at hT3; simp only [↓reduceIte, sub_zero] at hT3
  have hone0 : inner ℝ (onesPM 3) v = 0 := by
    rw [hsum_v]
    have hsum_in : (∑ G ∈ fullMatchOn 5 3 S, indB G) ∈ W_le 5 2 := by
      rw [sum_indB_fullMatchOn_5_3_eq_5_2 S hS]
      exact Submodule.sum_mem _ fun H _ => Submodule.subset_span ⟨H, rfl⟩
    have hrewrite : (∑ G ∈ fullMatchOn 5 3 S, N_op 5 3 f G) = inner ℝ (∑ G ∈ fullMatchOn 5 3 S, indB G) f := by
      rw [sum_inner]; refine Finset.sum_congr rfl fun G _ => ?_; rw [N_op_apply, inner_indB]
    rw [hrewrite]
    exact hf.2 _ hsum_in
  rcases T3_eig_cases _ _ _ lam hv0 hT3 with ⟨hne, _⟩ | h | h
  · exact absurd hone0 hne
  · left; rw [h]; unfold omegaW3_21; ring
  · right; rw [h]; unfold omegaW3_111; ring

/-- **`Lemma L7` (Pole-Free `n = 5`, `W_3^{(5)}` Bounds):**
    For every `μ : Nat.Partition 5` and `f ∈ W_layer 5 3`, the normalized Rayleigh quotient of `A_op μ`
    lies in `[min (omegaW3_21 5 μ) (omegaW3_111 5 μ), max (omegaW3_21 5 μ) (omegaW3_111 5 μ)]`. -/
theorem L7_W3_n5_bounds (μ : Nat.Partition 5) {f : PMVec 5} (hf : f ∈ W_layer 5 3) :
    min (omegaW3_21 5 μ) (omegaW3_111 5 μ) * (valency 5 μ : ℝ) * ‖f‖ ^ 2 ≤ inner ℝ f (A_op μ f) ∧
    inner ℝ f (A_op μ f) ≤ max (omegaW3_21 5 μ) (omegaW3_111 5 μ) * (valency 5 μ : ℝ) * ‖f‖ ^ 2 := by
  have hv_nn : (0 : ℝ) ≤ (valency 5 μ : ℝ) := Nat.cast_nonneg _
  exact rayleigh_bounds_of_W_layer_eigs (by omega) μ _ _
    (fun lam u hu hu0 heig => by
      rcases L7_W3_n5_eig_eq μ hu hu0 heig with rfl | rfl
      · exact ⟨by rw [mul_comm (valency 5 μ : ℝ)]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hv_nn,
               by rw [mul_comm (valency 5 μ : ℝ)]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hv_nn⟩
      · exact ⟨by rw [mul_comm (valency 5 μ : ℝ)]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hv_nn,
               by rw [mul_comm (valency 5 μ : ℝ)]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hv_nn⟩)
    hf

/-! ### Section 5. Zero-Enumeration `n = 5, 6` Summary Theorems -/

/-- Orthogonal splitting of two-sided Rayleigh bounds across `W_ge n r = W_layer n r ⊕ W_ge n (r + 1)`. -/
lemma W_ge_split_layer_bounds {n r : ℕ} (hr : r ≤ n) (μ : Nat.Partition n) (a b : ℝ)
    (hlayer : ∀ u : PMVec n, u ∈ W_layer n r →
      a * ‖u‖ ^ 2 ≤ inner ℝ u (A_op μ u) ∧ inner ℝ u (A_op μ u) ≤ b * ‖u‖ ^ 2)
    (htail : ∀ w : PMVec n, w ∈ W_ge n (r + 1) →
      a * ‖w‖ ^ 2 ≤ inner ℝ w (A_op μ w) ∧ inner ℝ w (A_op μ w) ≤ b * ‖w‖ ^ 2)
    {f : PMVec n} (hf : f ∈ W_ge n r) :
    a * ‖f‖ ^ 2 ≤ inner ℝ f (A_op μ f) ∧ inner ℝ f (A_op μ f) ≤ b * ‖f‖ ^ 2 := by
  obtain ⟨u, hu_le, w, hw_ge, hf_eq⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W_le n r) f
  have hw_ger : w ∈ W_ge n r := W_ge_anti (n := n) (r := r) (s := r + 1) (by omega) (by omega) hw_ge
  have hu_ger : u ∈ W_ge n r := by
    have hsub : u = f - w := eq_sub_of_add_eq hf_eq.symm
    rw [hsub]; exact Submodule.sub_mem _ hf hw_ger
  have hu_lay : u ∈ W_layer n r := ⟨hu_le, hu_ger⟩
  have hAu_le : A_op μ u ∈ W_le n r := A_op_mapsTo_W_le hr μ hu_le
  have huw : inner ℝ u w = 0 := hw_ge u hu_le
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm, huw]
  have hAuw : inner ℝ (A_op μ u) w = 0 := hw_ge (A_op μ u) hAu_le
  have hwAu : inner ℝ w (A_op μ u) = 0 := by rw [real_inner_comm, hAuw]
  have huAw : inner ℝ u (A_op μ w) = 0 := by rw [← A_op_isSymmetric μ u w, hAuw]
  have hnorm : ‖f‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [hf_eq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        huw, hwu, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
  have hquad : inner ℝ f (A_op μ f) = inner ℝ u (A_op μ u) + inner ℝ w (A_op μ w) := by
    rw [hf_eq, map_add, inner_add_left, inner_add_right, inner_add_right,
        huAw, hwAu]; ring
  have hl := hlayer u hu_lay
  have ht := htail w hw_ge
  rw [hnorm, hquad]; constructor <;> nlinarith

/-- Concrete partitions `[2, 2, 1] ⊢ 5`, `[2, 2, 2] ⊢ 6`, and `[2, 2, 1, 1] ⊢ 6`. -/
def part_5_221 : Nat.Partition 5 where
  parts := 2 ::ₘ 2 ::ₘ {1}
  parts_pos := fun h => by simp at h; omega
  parts_sum := by decide

def part_6_222 : Nat.Partition 6 where
  parts := 2 ::ₘ 2 ::ₘ {2}
  parts_pos := fun h => by simp at h; omega
  parts_sum := by decide

def part_6_2211 : Nat.Partition 6 where
  parts := 2 ::ₘ 2 ::ₘ 1 ::ₘ {1}
  parts_pos := fun h => by simp at h; omega
  parts_sum := by decide

lemma part_5_221_counts :
    partCount part_5_221 1 = 1 ∧ partCount part_5_221 2 = 2 ∧ partCount part_5_221 3 = 0 ∧
    part_5_221.parts.card = 3 := by
  unfold partCount part_5_221; decide

lemma part_6_222_counts :
    partCount part_6_222 1 = 0 ∧ partCount part_6_222 2 = 3 ∧ partCount part_6_222 3 = 0 ∧
    part_6_222.parts.card = 3 := by
  unfold partCount part_6_222; decide

lemma part_6_2211_counts :
    partCount part_6_2211 1 = 2 ∧ partCount part_6_2211 2 = 2 ∧ partCount part_6_2211 3 = 0 ∧
    part_6_2211.parts.card = 4 := by
  unfold partCount part_6_2211; decide

lemma one_mem_part_6_2211 : 1 ∈ part_6_2211.parts := by
  unfold part_6_2211; decide

lemma peelOne_part_6_2211 : peelOne part_6_2211 one_mem_part_6_2211 = part_5_221 := by
  apply Nat.Partition.ext
  change (2 ::ₘ 2 ::ₘ 1 ::ₘ ({1} : Multiset ℕ)).erase 1 = 2 ::ₘ 2 ::ₘ {1}
  decide

-- Exact normalized eigenvalue evaluations (isolated from concrete `PM 5/6` types):
lemma omega_part_5_221_vals :
    omegaW1 5 part_5_221 = 1 / 10 ∧
    omegaW2_2 5 part_5_221 = 11 / 60 ∧
    omegaW2_11 5 part_5_221 = -(1 / 6) ∧
    omegaW3_21 5 part_5_221 = 1 / 12 ∧
    omegaW3_111 5 part_5_221 = -(1 / 20) := by
  obtain ⟨h1, h2, h3, _⟩ := part_5_221_counts
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [omegaW1, h1]; norm_num
  · simp only [omegaW2_2, ct2_id, ct2_fl, P2_em, P2_id, P2_fl, P2_01, P2_02, h1, h2]; norm_num
  · simp only [omegaW2_11, ct2_id, ct2_fl, P2_em, P2_id, P2_fl, P2_01, P2_02, h1, h2]; norm_num
  · simp only [omegaW3_21, c3_111_0, c3_21_0, c3_3_0, P1a, P1b, P2a, P2b, P2c, P2d, P3a, P3b, P3c, h1, h2, h3]; norm_num
  · simp only [omegaW3_111, c3_111_0, c3_21_0, c3_3_0, P1a, P1b, P2a, P2b, P2c, P2d, P3a, P3b, P3c, h1, h2, h3]; norm_num

lemma omega_part_6_222_vals :
    omegaW1 6 part_6_222 = -(1 / 10) ∧
    omegaW2_2 6 part_6_222 = 1 / 4 ∧
    omegaW2_11 6 part_6_222 = -(1 / 10) := by
  obtain ⟨h1, h2, _, _⟩ := part_6_222_counts
  refine ⟨?_, ?_, ?_⟩
  · simp only [omegaW1, h1]; norm_num
  · simp only [omegaW2_2, ct2_id, ct2_fl, P2_em, P2_id, P2_fl, P2_01, P2_02, h1, h2]; norm_num
  · simp only [omegaW2_11, ct2_id, ct2_fl, P2_em, P2_id, P2_fl, P2_01, P2_02, h1, h2]; norm_num

lemma omega_part_6_2211_vals :
    omegaW2_2 6 part_6_2211 = 3 / 20 ∧
    omegaW2_11 6 part_6_2211 = -(1 / 15) ∧
    omegaW3_3 6 part_6_2211 = 11 / 60 ∧
    omegaW3_21 6 part_6_2211 = 1 / 60 ∧
    omegaW3_111 6 part_6_2211 = -(7 / 60) := by
  obtain ⟨h1, h2, h3, _⟩ := part_6_2211_counts
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [omegaW2_2, ct2_id, ct2_fl, P2_em, P2_id, P2_fl, P2_01, P2_02, h1, h2]; norm_num
  · simp only [omegaW2_11, ct2_id, ct2_fl, P2_em, P2_id, P2_fl, P2_01, P2_02, h1, h2]; norm_num
  · simp only [omegaW3_3, c3_111_0, c3_21_0, c3_3_0, c3_em, P0, P1a, P1b, P2a, P2b, P2c, P2d, P3a, P3b, P3c, h1, h2, h3]; norm_num
  · simp only [omegaW3_21, c3_111_0, c3_21_0, c3_3_0, P1a, P1b, P2a, P2b, P2c, P2d, P3a, P3b, P3c, h1, h2, h3]; norm_num
  · simp only [omegaW3_111, c3_111_0, c3_21_0, c3_3_0, P1a, P1b, P2a, P2b, P2c, P2d, P3a, P3b, P3c, h1, h2, h3]; norm_num

/-- Classification of `r_1 = 2` partitions at `n = 5`: unique partition `[3, 1, 1]`. -/
lemma partition5_r1_eq_2 (μ : Nat.Partition 5) (h1 : partCount μ 1 = 2) :
    μ = pieceA_part2 5 (by omega) := by
  let rest := μ.parts.filter (· ≠ 1)
  have hsplit : μ.parts = Multiset.replicate 2 1 + rest := by
    have h := (Multiset.filter_add_not (· = 1) μ.parts).symm
    rw [Multiset.filter_eq'] at h
    exact h.trans (by rw [show μ.parts.count 1 = 2 from h1])
  have hsum : rest.sum = 3 := by
    have hs := congrArg Multiset.sum hsplit
    rw [μ.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs; omega
  have hge2 : ∀ x ∈ rest, 2 ≤ x := fun x hx => by
    obtain ⟨hmem, hne⟩ := Multiset.mem_filter.mp hx
    have hpos := μ.parts_pos hmem; omega
  have h2c : 2 * rest.card ≤ 3 := by
    have := Multiset.card_nsmul_le_sum (s := rest) (a := 2) hge2
    rw [smul_eq_mul, mul_comm, hsum] at this; exact this
  have hpos : 0 < rest.card := by
    by_contra h0; push Not at h0
    rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0), Multiset.sum_zero] at hsum; omega
  have hc1 : rest.card = 1 := by omega
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
  have ha3 : a = 3 := by rw [ha, Multiset.sum_singleton] at hsum; exact hsum
  apply Nat.Partition.ext
  rw [hsplit, ha, ha3]
  change Multiset.replicate 2 1 + {3} = (5 - 2) ::ₘ 1 ::ₘ {1}
  decide

/-- Classification of `r_1 = 2` partitions at `n = 6`: `[4, 1, 1]` or `[2, 2, 1, 1]`. -/
lemma partition6_r1_eq_2 (μ : Nat.Partition 6) (h1 : partCount μ 1 = 2) :
    μ = pieceA_part2 6 (by omega) ∨ μ = part_6_2211 := by
  let rest := μ.parts.filter (· ≠ 1)
  have hsplit : μ.parts = Multiset.replicate 2 1 + rest := by
    have h := (Multiset.filter_add_not (· = 1) μ.parts).symm
    rw [Multiset.filter_eq'] at h
    exact h.trans (by rw [show μ.parts.count 1 = 2 from h1])
  have hsum : rest.sum = 4 := by
    have hs := congrArg Multiset.sum hsplit
    rw [μ.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs; omega
  have hge2 : ∀ x ∈ rest, 2 ≤ x := fun x hx => by
    obtain ⟨hmem, hne⟩ := Multiset.mem_filter.mp hx
    have hpos := μ.parts_pos hmem; omega
  have h2c : 2 * rest.card ≤ 4 := by
    have := Multiset.card_nsmul_le_sum (s := rest) (a := 2) hge2
    rw [smul_eq_mul, mul_comm, hsum] at this; exact this
  have hpos : 0 < rest.card := by
    by_contra h0; push Not at h0
    rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0), Multiset.sum_zero] at hsum; omega
  have hc12 : rest.card = 1 ∨ rest.card = 2 := by omega
  rcases hc12 with hc1 | hc2
  · left
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
    have ha4 : a = 4 := by rw [ha, Multiset.sum_singleton] at hsum; exact hsum
    apply Nat.Partition.ext
    rw [hsplit, ha, ha4]
    change Multiset.replicate 2 1 + {4} = (6 - 2) ::ₘ 1 ::ₘ {1}
    decide
  · right
    obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc2
    have ha2 : 2 ≤ a := hge2 a (hab ▸ by simp)
    have hb2 : 2 ≤ b := hge2 b (hab ▸ by simp)
    have hs : a + b = 4 := by rw [hab] at hsum; simpa using hsum
    have ha_eq : a = 2 := by omega
    have hb_eq : b = 2 := by omega
    apply Nat.Partition.ext
    rw [hsplit, hab, ha_eq, hb_eq]
    change Multiset.replicate 2 1 + {2, 2} = 2 ::ₘ 2 ::ₘ 1 ::ₘ {1}
    decide

/-- Zero-enumeration `W_ge 5 3` bounds for `(5, [2, 2, 1])`: normalized Rayleigh quotient in `[-1/20, 1/4]`. -/
theorem L7_n5_221_Wge3 {f : PMVec 5} (hf : f ∈ W_ge 5 3) :
    -(1 / 20 : ℝ) * (valency 5 part_5_221 : ℝ) * ‖f‖ ^ 2 ≤ inner ℝ f (A_op part_5_221 f) ∧
    inner ℝ f (A_op part_5_221 f) ≤ (1 / 4 : ℝ) * (valency 5 part_5_221 : ℝ) * ‖f‖ ^ 2 := by
  have hv_nn : (0 : ℝ) ≤ (valency 5 part_5_221 : ℝ) := Nat.cast_nonneg _
  refine W_ge_split_layer_bounds (n := 5) (r := 3) (by omega) part_5_221
    (-(1 / 20 : ℝ) * (valency 5 part_5_221 : ℝ)) ((1 / 4 : ℝ) * (valency 5 part_5_221 : ℝ)) ?_ ?_ hf
  · intro u hu
    have hb := L7_W3_n5_bounds part_5_221 hu
    have hmin : min (omegaW3_21 5 part_5_221) (omegaW3_111 5 part_5_221) = -(1 / 20) := by
      rw [omega_part_5_221_vals.2.2.2.1, omega_part_5_221_vals.2.2.2.2]; norm_num
    have hmax : max (omegaW3_21 5 part_5_221) (omegaW3_111 5 part_5_221) = 1 / 12 := by
      rw [omega_part_5_221_vals.2.2.2.1, omega_part_5_221_vals.2.2.2.2]; norm_num
    rw [hmin, hmax] at hb
    exact ⟨hb.1, le_trans hb.2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (1 / 12 : ℝ) ≤ 1 / 4) hv_nn) (sq_nonneg _))⟩
  · intro w hw
    have heig := L6_alternating_layer 5 part_5_221 w hw
    have hpow : (-1 / 2 : ℝ) ^ (5 - part_5_221.parts.card) = 1 / 4 := by
      rw [part_5_221_counts.2.2.2]; norm_num
    rw [hpow] at heig
    have hq : inner ℝ w (A_op part_5_221 w) = (1 / 4 : ℝ) * (valency 5 part_5_221 : ℝ) * ‖w‖ ^ 2 := by
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    rw [hq]
    exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : -(1 / 20 : ℝ) ≤ 1 / 4) hv_nn) (sq_nonneg _),
           le_refl _⟩

/-- Zero-enumeration `W_ge 5 1` bounds for `(5, [2, 2, 1])`: normalized Rayleigh quotient in `[-1/6, 1/4]`
    (gives exact `λ_2 = 15, λ_gap = 45 > 9` for Conjecture 6.1). -/
theorem L7_n5_221_bounds {f : PMVec 5} (hf : f ∈ W_ge 5 1) :
    -(1 / 6 : ℝ) * (valency 5 part_5_221 : ℝ) * ‖f‖ ^ 2 ≤ inner ℝ f (A_op part_5_221 f) ∧
    inner ℝ f (A_op part_5_221 f) ≤ (1 / 4 : ℝ) * (valency 5 part_5_221 : ℝ) * ‖f‖ ^ 2 := by
  have hv_nn : (0 : ℝ) ≤ (valency 5 part_5_221 : ℝ) := Nat.cast_nonneg _
  refine W_ge_one_bounds_of_W_ge_two (by omega) part_5_221 (-(1 / 6)) (1 / 4)
    (by rw [omega_part_5_221_vals.1]; norm_num) (by rw [omega_part_5_221_vals.1]; norm_num)
    (fun g hg => ?_) hf
  refine W_ge_split_layer_bounds (n := 5) (r := 2) (by omega) part_5_221
    (-(1 / 6 : ℝ) * (valency 5 part_5_221 : ℝ)) ((1 / 4 : ℝ) * (valency 5 part_5_221 : ℝ)) ?_ ?_ hg
  · intro u hu
    have hb := L7_W2_bounds (by omega : 4 ≤ 5) part_5_221 hu
    have hmin : min (omegaW2_2 5 part_5_221) (omegaW2_11 5 part_5_221) = -(1 / 6) := by
      rw [omega_part_5_221_vals.2.1, omega_part_5_221_vals.2.2.1]; norm_num
    have hmax : max (omegaW2_2 5 part_5_221) (omegaW2_11 5 part_5_221) = 11 / 60 := by
      rw [omega_part_5_221_vals.2.1, omega_part_5_221_vals.2.2.1]; norm_num
    rw [hmin, hmax] at hb
    exact ⟨hb.1, le_trans hb.2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (11 / 60 : ℝ) ≤ 1 / 4) hv_nn) (sq_nonneg _))⟩
  · intro w hw
    have hb := L7_n5_221_Wge3 hw
    exact ⟨le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : -(1 / 6 : ℝ) ≤ -(1 / 20)) hv_nn) (sq_nonneg _)) hb.1, hb.2⟩

/-- Zero-enumeration `n = 5`, `r_1 = 2` base case `C(5) = 1/4` on `W_ge 5 2`. -/
theorem L7_n5_r1_eq_2_C5 (μ : Nat.Partition 5) (h1 : partCount μ 1 = 2)
    {f : PMVec 5} (hf : f ∈ W_ge 5 2) :
    |inner ℝ f (A_op μ f)| ≤ (1 / 4 : ℝ) * (valency 5 μ : ℝ) * ‖f‖ ^ 2 := by
  rw [partition5_r1_eq_2 μ h1]
  exact L5_n5_311_bound hf

/-- Zero-enumeration `W_2^{(6)}` bounds for `(6, [2, 2, 2])`: normalized Rayleigh quotient in `[-1/10, 1/4]`. -/
theorem L7_n6_222_W2 {f : PMVec 6} (hf : f ∈ W_layer 6 2) :
    -(1 / 10 : ℝ) * (valency 6 part_6_222 : ℝ) * ‖f‖ ^ 2 ≤ inner ℝ f (A_op part_6_222 f) ∧
    inner ℝ f (A_op part_6_222 f) ≤ (1 / 4 : ℝ) * (valency 6 part_6_222 : ℝ) * ‖f‖ ^ 2 := by
  have hb := L7_W2_bounds (by omega : 4 ≤ 6) part_6_222 hf
  have hmin : min (omegaW2_2 6 part_6_222) (omegaW2_11 6 part_6_222) = -(1 / 10) := by
    rw [omega_part_6_222_vals.2.1, omega_part_6_222_vals.2.2]; norm_num
  have hmax : max (omegaW2_2 6 part_6_222) (omegaW2_11 6 part_6_222) = 1 / 4 := by
    rw [omega_part_6_222_vals.2.1, omega_part_6_222_vals.2.2]; norm_num
  rwa [hmin, hmax] at hb

/-- Zero-enumeration asymmetric `n = 6`, `r_1 = 2` base case on `W_ge 6 2`:
    for EVERY `μ ⊢ 6` with `partCount μ 1 = 2` (`[4, 1, 1]` and `[2, 2, 1, 1]`),
    the normalized Rayleigh quotient on `W_ge 6 2` lies in `[-1/6, 1/4]`. -/
theorem L7_n6_r1_eq_2_asymmetric (μ : Nat.Partition 6) (h1 : partCount μ 1 = 2)
    {f : PMVec 6} (hf : f ∈ W_ge 6 2) :
    -(1 / 6 : ℝ) * (valency 6 μ : ℝ) * ‖f‖ ^ 2 ≤ inner ℝ f (A_op μ f) ∧
    inner ℝ f (A_op μ f) ≤ (1 / 4 : ℝ) * (valency 6 μ : ℝ) * ‖f‖ ^ 2 := by
  rcases partition6_r1_eq_2 μ h1 with hμ | hμ
  · rw [hμ]
    have hb := L5_n6_411_bounds hf
    have hv_nn : (0 : ℝ) ≤ (valency 6 (pieceA_part2 6 (by omega)) : ℝ) := Nat.cast_nonneg _
    exact ⟨hb.1, le_trans hb.2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (1 / 10 : ℝ) ≤ 1 / 4) hv_nn) (sq_nonneg _))⟩
  · rw [hμ]
    have hv_nn : (0 : ℝ) ≤ (valency 6 part_6_2211 : ℝ) := Nat.cast_nonneg _
    refine W_ge_split_layer_bounds (n := 6) (r := 2) (by omega) part_6_2211
      (-(1 / 6 : ℝ) * (valency 6 part_6_2211 : ℝ)) ((1 / 4 : ℝ) * (valency 6 part_6_2211 : ℝ)) ?_ ?_ hf
    · intro u hu
      have hb := L7_W2_bounds (by omega : 4 ≤ 6) part_6_2211 hu
      have hmin : min (omegaW2_2 6 part_6_2211) (omegaW2_11 6 part_6_2211) = -(1 / 15) := by
        rw [omega_part_6_2211_vals.1, omega_part_6_2211_vals.2.1]; norm_num
      have hmax : max (omegaW2_2 6 part_6_2211) (omegaW2_11 6 part_6_2211) = 3 / 20 := by
        rw [omega_part_6_2211_vals.1, omega_part_6_2211_vals.2.1]; norm_num
      rw [hmin, hmax] at hb
      exact ⟨le_trans (mul_le_mul_of_nonneg_right
               (mul_le_mul_of_nonneg_right (by norm_num : -(1 / 6 : ℝ) ≤ -(1 / 15)) hv_nn) (sq_nonneg _)) hb.1,
             le_trans hb.2 (mul_le_mul_of_nonneg_right
               (mul_le_mul_of_nonneg_right (by norm_num : (3 / 20 : ℝ) ≤ 1 / 4) hv_nn) (sq_nonneg _))⟩
    · intro g hg
      refine W_ge_split_layer_bounds (n := 6) (r := 3) (by omega) part_6_2211
        (-(1 / 6 : ℝ) * (valency 6 part_6_2211 : ℝ)) ((1 / 4 : ℝ) * (valency 6 part_6_2211 : ℝ)) ?_ ?_ hg
      · intro u hu
        have hb := L7_W3_bounds (by omega : 6 ≤ 6) part_6_2211 hu
        have hmin : min (omegaW3_3 6 part_6_2211) (min (omegaW3_21 6 part_6_2211) (omegaW3_111 6 part_6_2211)) = -(7 / 60) := by
          rw [omega_part_6_2211_vals.2.2.1, omega_part_6_2211_vals.2.2.2.1, omega_part_6_2211_vals.2.2.2.2]; norm_num
        have hmax : max (omegaW3_3 6 part_6_2211) (max (omegaW3_21 6 part_6_2211) (omegaW3_111 6 part_6_2211)) = 11 / 60 := by
          rw [omega_part_6_2211_vals.2.2.1, omega_part_6_2211_vals.2.2.2.1, omega_part_6_2211_vals.2.2.2.2]; norm_num
        rw [hmin, hmax] at hb
        exact ⟨le_trans (mul_le_mul_of_nonneg_right
                 (mul_le_mul_of_nonneg_right (by norm_num : -(1 / 6 : ℝ) ≤ -(7 / 60)) hv_nn) (sq_nonneg _)) hb.1,
               le_trans hb.2 (mul_le_mul_of_nonneg_right
                 (mul_le_mul_of_nonneg_right (by norm_num : (11 / 60 : ℝ) ≤ 1 / 4) hv_nn) (sq_nonneg _))⟩
      · intro w hw
        have hb := L4_peel_step_bounds (k := 3) (by omega : 1 ≤ 6) part_6_2211 one_mem_part_6_2211
          (-(1 / 20)) (1 / 4) (fun v hv => by rw [peelOne_part_6_2211]; exact L7_n5_221_Wge3 hv) hw
        exact ⟨le_trans (mul_le_mul_of_nonneg_right
                 (mul_le_mul_of_nonneg_right (by norm_num : -(1 / 6 : ℝ) ≤ -(1 / 20)) hv_nn) (sq_nonneg _)) hb.1,
               hb.2⟩

end

end PMScheme
