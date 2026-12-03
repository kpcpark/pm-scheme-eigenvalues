import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic

/-!
# Module 1 (`PMScheme.Base`): Perfect Matching Association Scheme Foundations

Primary source:
- H. Gupta, A. Herman, A. Lacaze-Masmonteil, R. Maleki, K. Meagher,
  *"On the Second Largest Eigenvalue of Certain Graphs in the Perfect Matching Association Scheme"*,
  *Electronic Journal of Combinatorics* **33**(3) (2026), #P3.39 (`DOI: 10.37236/15092`,
  `arXiv:2510.17135v2`), Def. 1.2, Lemmas 2.1–2.2, Conjecture 1.3, Conjecture 6.1, and §6.
- Classical attribution: I. G. Macdonald (*Symmetric Functions and Hall Polynomials*, Ch. VII.2)
  for valencies `v_μ` and `W_1` eigenvalue `φ_μ^{[n-1,1]}`; P. Diaconis & S. Holmes (2002)
  for the flip-graph spectral gap `2n - 1`.

This module builds the foundational representation of the perfect matching association scheme
`𝒜_{2n}` on fixed-point-free involutions `PM n := {σ : Equiv.Perm (Fin (2 * n)) // σ * σ = 1 ∧ ∀ x, σ x ≠ x}`,
partial `r`-edge matchings `PartialMatch n r`, star filtration `W_le / W_ge / W_layer`,
adjacency operators `A_op`, and proves Lemmas `L0`, `L1`, `L4`, and `L8`.

External representation-theory bridge: `permAction_indB`, `A_op_comm_permAction`, `ker T ≅ Z`
(`dim Z = 2n - 1`), `L0_W1_ne_bot`, and `L0_finrank_W1` (`dim W_1 = n(2n - 3)`) together with
the classical symmetric-group decomposition `M^{[2n-2,2]} ≅ V_{[2n]} ⊕ V_{[2n-1,1]} ⊕ V_{[2n-2,2]}`
force `W_1^{(n)} ≅ V_{[2n-2,2]}` (`IsSimpleModule` is not separately formalized inside Lean).

Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/

namespace PMScheme

noncomputable section

open Finset BigOperators Equiv.Perm

/-! ### 1. Fixed-Point-Free Involutions, Partial Matchings, and Conjugation Action -/

/-- Fixed-point-free involutions on a type `α`. -/
abbrev FpfInv (α : Type*) :=
  { σ : Equiv.Perm α // σ * σ = 1 ∧ ∀ x : α, σ x ≠ x }

/-- Perfect matchings of `K_{2n}` modeled as fixed-point-free involutions in `Equiv.Perm (Fin (2 * n))`. -/
abbrev PM (n : ℕ) := FpfInv (Fin (2 * n))

/-- `r`-edge partial matchings of `K_{2n}` modeled as involutions in `Equiv.Perm (Fin (2 * n))`
    whose support has cardinality `2 * r`. -/
abbrev PartialMatch (n r : ℕ) :=
  { ρ : Equiv.Perm (Fin (2 * n)) // ρ * ρ = 1 ∧ ρ.support.card = 2 * r }

/-- Odd double factorial: `oddDoubleFact 0 = 1`, `oddDoubleFact (n + 1) = (2n + 1) * oddDoubleFact n`.
    Equals `(2n - 1)!! = |PM n|` for all `n`. -/
def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 1) * oddDoubleFact n

lemma oddDoubleFact_pos (n : ℕ) : 0 < oddDoubleFact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

lemma oddDoubleFact_eq_doubleFactorial {n : ℕ} (hn : 1 ≤ n) :
    oddDoubleFact n = Nat.doubleFactorial (2 * n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1 + 1) - 1 = (2 * (k + 1) - 1) + 2 := by omega
    rw [h1, Nat.doubleFactorial_add_two]
    change (2 * (k + 1) + 1) * oddDoubleFact (k + 1) = _
    rw [ih (by omega)]
    have h2 : 2 * (k + 1) + 1 = 2 * (k + 1) - 1 + 2 := by omega
    rw [h2]

namespace FpfInv

variable {α β : Type*}

@[simp] lemma apply_apply (σ : FpfInv α) (x : α) : σ.val (σ.val x) = x := by
  have h := Equiv.Perm.ext_iff.mp σ.prop.1 x
  simpa [Equiv.Perm.mul_apply] using h

@[simp] lemma inv_eq (σ : FpfInv α) : σ.val⁻¹ = σ.val :=
  inv_eq_of_mul_eq_one_right σ.prop.1

lemma ne_self (σ : FpfInv α) (x : α) : σ.val x ≠ x :=
  σ.prop.2 x

lemma support_eq_univ [Fintype α] [DecidableEq α] (σ : FpfInv α) :
    σ.val.support = Finset.univ := by
  ext x
  simp [Equiv.Perm.mem_support, σ.ne_self x]

/-- Transport a fixed-point-free involution along an equivalence `e : α ≃ β`. -/
def congr (e : α ≃ β) : FpfInv α ≃ FpfInv β where
  toFun σ :=
    ⟨e.permCongr σ.val, by
      constructor
      · ext y
        simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply, σ.apply_apply]
      · intro y h
        have h' : σ.val (e.symm y) = e.symm y := by
          apply e.injective
          simpa [Equiv.permCongr_apply] using h
        exact σ.prop.2 (e.symm y) h'⟩
  invFun τ :=
    ⟨e.symm.permCongr τ.val, by
      constructor
      · ext x
        simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply, τ.apply_apply]
      · intro x h
        have h' : τ.val (e x) = e x := by
          apply e.symm.injective
          simpa [Equiv.permCongr_apply] using h
        exact τ.prop.2 (e x) h'⟩
  left_inv σ := by ext x; simp [Equiv.permCongr_apply]
  right_inv τ := by ext y; simp [Equiv.permCongr_apply]

@[simp] lemma congr_val_apply (e : α ≃ β) (σ : FpfInv α) (y : β) :
    (congr e σ).val y = e (σ.val (e.symm y)) := rfl

end FpfInv

/-- `S_{2n}` conjugation action on `PM n`. -/
def conjPM {n : ℕ} (g : Equiv.Perm (Fin (2 * n))) : Equiv.Perm (PM n) :=
  FpfInv.congr g

@[simp] lemma conjPM_val {n : ℕ} (g : Equiv.Perm (Fin (2 * n))) (σ : PM n) :
    (conjPM g σ).val = g * σ.val * g⁻¹ := by
  ext x
  simp [conjPM, FpfInv.congr_val_apply, Equiv.Perm.mul_apply]

@[simp] lemma conjPM_one {n : ℕ} (σ : PM n) : conjPM 1 σ = σ := by
  ext x; simp [conjPM_val]

lemma conjPM_mul {n : ℕ} (g h : Equiv.Perm (Fin (2 * n))) (σ : PM n) :
    conjPM (g * h) σ = conjPM g (conjPM h σ) := by
  ext x; simp [conjPM_val, mul_assoc]

/-- Inclusion of partial matchings (or a partial matching inside a perfect matching). -/
def subMatch {n : ℕ} (ρ₁ ρ₂ : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∀ x ∈ ρ₁.support, ρ₂ x = ρ₁ x

instance {n : ℕ} (ρ₁ ρ₂ : Equiv.Perm (Fin (2 * n))) : Decidable (subMatch ρ₁ ρ₂) := by
  unfold subMatch; infer_instance

lemma subMatch_refl {n : ℕ} (ρ : Equiv.Perm (Fin (2 * n))) : subMatch ρ ρ :=
  fun _ _ => rfl

lemma subMatch_trans {n : ℕ} {ρ₁ ρ₂ ρ₃ : Equiv.Perm (Fin (2 * n))}
    (h12 : subMatch ρ₁ ρ₂) (h23 : subMatch ρ₂ ρ₃) : subMatch ρ₁ ρ₃ := by
  intro x hx
  have hx2 : x ∈ ρ₂.support := by
    rw [Equiv.Perm.mem_support, h12 x hx]
    exact Equiv.Perm.mem_support.mp hx
  rw [h23 x hx2, h12 x hx]

lemma subMatch_conj {n : ℕ} (g ρ₁ ρ₂ : Equiv.Perm (Fin (2 * n))) :
    subMatch (g * ρ₁ * g⁻¹) (g * ρ₂ * g⁻¹) ↔ subMatch ρ₁ ρ₂ := by
  constructor
  · intro h x hx
    have hgx : g x ∈ (g * ρ₁ * g⁻¹).support := by
      rw [Equiv.Perm.mem_support] at hx ⊢
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      intro heq; exact hx (g.injective heq)
    have h1 := h (g x) hgx
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
    exact g.injective h1
  · intro h y hy
    rw [Equiv.Perm.mem_support] at hy
    have hgy : g⁻¹ y ∈ ρ₁.support := by
      rw [Equiv.Perm.mem_support]
      intro heq
      apply hy
      change g (ρ₁ (g⁻¹ y)) = y
      rw [heq]
      exact Equiv.apply_symm_apply g y
    simp only [Equiv.Perm.mul_apply]
    exact congrArg g (h (g⁻¹ y) hgy)

/-- Conjugation action of `S_{2n}` on `PartialMatch n r`. -/
def conjPartial {n r : ℕ} (g : Equiv.Perm (Fin (2 * n))) : Equiv.Perm (PartialMatch n r) where
  toFun E :=
    ⟨g * E.val * g⁻¹, by
      constructor
      · calc
          (g * E.val * g⁻¹) * (g * E.val * g⁻¹)
              = g * (E.val * (g⁻¹ * g) * E.val) * g⁻¹ := by group
          _ = g * (E.val * E.val) * g⁻¹ := by simp
          _ = 1 := by rw [E.prop.1]; simp
      · rw [← Equiv.Perm.sum_cycleType, Equiv.Perm.cycleType_conj, Equiv.Perm.sum_cycleType,
            E.prop.2]⟩
  invFun E :=
    ⟨g⁻¹ * E.val * g, by
      constructor
      · calc
          (g⁻¹ * E.val * g) * (g⁻¹ * E.val * g)
              = g⁻¹ * (E.val * (g * g⁻¹) * E.val) * g := by group
          _ = g⁻¹ * (E.val * E.val) * g := by simp
          _ = 1 := by rw [E.prop.1]; simp
      · have h1 : g⁻¹ * E.val * g = g⁻¹ * E.val * (g⁻¹)⁻¹ := by simp
        rw [h1, ← Equiv.Perm.sum_cycleType, Equiv.Perm.cycleType_conj, Equiv.Perm.sum_cycleType,
            E.prop.2]⟩
  left_inv E := by ext x; simp [Equiv.Perm.mul_apply]
  right_inv E := by ext x; simp [Equiv.Perm.mul_apply]

@[simp] lemma conjPartial_val {n r : ℕ} (g : Equiv.Perm (Fin (2 * n))) (E : PartialMatch n r) :
    (conjPartial g E).val = g * E.val * g⁻¹ := rfl

lemma PartialMatch.apply_apply {n r : ℕ} (E : PartialMatch n r) (x : Fin (2 * n)) :
    E.val (E.val x) = x := by
  have h := Equiv.Perm.ext_iff.mp E.prop.1 x
  simpa [Equiv.Perm.mul_apply] using h

lemma PartialMatch.inv_eq {n r : ℕ} (E : PartialMatch n r) : E.val⁻¹ = E.val :=
  inv_eq_of_mul_eq_one_right E.prop.1

lemma PartialMatch.apply_mem_support {n r : ℕ} (E : PartialMatch n r) {x : Fin (2 * n)}
    (hx : x ∈ E.val.support) : E.val x ∈ E.val.support := by
  rw [Equiv.Perm.mem_support] at hx ⊢
  rw [E.apply_apply]
  exact hx.symm

/-- Construct a 1-edge partial matching from two distinct vertices `u ≠ v`. -/
def edgeMatch {n : ℕ} (u v : Fin (2 * n)) (h : u ≠ v) : PartialMatch n 1 :=
  ⟨Equiv.swap u v, by
    constructor
    · ext x; simp
    · rw [Equiv.Perm.support_swap h]; simp [Finset.card_pair h]⟩

@[simp] lemma edgeMatch_val {n : ℕ} (u v : Fin (2 * n)) (h : u ≠ v) :
    (edgeMatch u v h).val = Equiv.swap u v := rfl

lemma edgeMatch_comm {n : ℕ} (u v : Fin (2 * n)) (h : u ≠ v) :
    edgeMatch u v h = edgeMatch v u h.symm := by
  ext x; simp [Equiv.swap_comm]

lemma subMatch_edgeMatch_iff {n : ℕ} {u v : Fin (2 * n)} (h : u ≠ v) (σ : PM n) :
    subMatch (edgeMatch u v h).val σ.val ↔ σ.val u = v := by
  unfold subMatch
  rw [edgeMatch_val, Equiv.Perm.support_swap h]
  constructor
  · intro hs; simpa [Equiv.swap_apply_left] using hs u (by simp)
  · intro hσ x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simpa [Equiv.swap_apply_left] using hσ
    · rw [Equiv.swap_apply_right, ← hσ, σ.apply_apply]

lemma PartialMatch.eq_edgeMatch_of_one {n : ℕ} (E : PartialMatch n 1) :
    ∃ (u v : Fin (2 * n)) (h : u ≠ v), E = edgeMatch u v h := by
  have hcard : E.val.support.card = 2 := by simpa using E.prop.2
  obtain ⟨u, hu⟩ : E.val.support.Nonempty := Finset.card_pos.mp (by omega)
  have huv : u ≠ E.val u := (Equiv.Perm.mem_support.mp hu).symm
  have hv : E.val u ∈ E.val.support := E.apply_mem_support hu
  have hsub : ({u, E.val u} : Finset (Fin (2 * n))) ⊆ E.val.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have heq_supp : ({u, E.val u} : Finset (Fin (2 * n))) = E.val.support :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, hcard])
  refine ⟨u, E.val u, huv, ?_⟩
  ext x
  by_cases hx : x ∈ E.val.support
  · rw [← heq_supp] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [edgeMatch_val]
    · simp [edgeMatch_val, E.apply_apply]
  · have hx' : x ∉ ({u, E.val u} : Finset (Fin (2 * n))) := by rwa [heq_supp]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
    rw [Equiv.Perm.notMem_support.mp hx, edgeMatch_val, Equiv.swap_apply_of_ne_of_ne hx'.1 hx'.2]

/-- The unique `0`-edge partial matching (`1`). -/
def emptyMatch (n : ℕ) : PartialMatch n 0 := ⟨1, by simp⟩

instance (n : ℕ) : Unique (PartialMatch n 0) where
  default := emptyMatch n
  uniq E := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    have h0 : E.val.support = ∅ := Finset.card_eq_zero.mp (by simpa using E.prop.2)
    have hx : x ∉ E.val.support := by rw [h0]; simp
    exact Equiv.Perm.notMem_support.mp hx

/-- Star `B_E = {σ ∈ PM n | E ⊆ σ}`. -/
def starPM {n r : ℕ} (E : PartialMatch n r) : Finset (PM n) :=
  Finset.univ.filter (fun σ : PM n => subMatch E.val σ.val)

lemma mem_starPM {n r : ℕ} {E : PartialMatch n r} {σ : PM n} :
    σ ∈ starPM E ↔ subMatch E.val σ.val := by
  simp [starPM]

/-- Equivalence between `FpfInv` on the complement of `E.support` and `{σ : PM n // E ⊆ σ}`. -/
def starPM_equiv_fpfInv {n r : ℕ} (E : PartialMatch n r) :
    { σ : PM n // subMatch E.val σ.val } ≃ FpfInv { x : Fin (2 * n) // x ∉ E.val.support } where
  toFun := fun ⟨σ, hσ⟩ =>
    ⟨{ toFun := fun ⟨x, hx⟩ =>
        ⟨σ.val x, fun hmem => by
          have h1 : E.val (σ.val x) ∈ E.val.support := E.apply_mem_support hmem
          have h2 : σ.val (σ.val x) = E.val (σ.val x) := hσ (σ.val x) hmem
          rw [σ.apply_apply] at h2; exact hx (h2 ▸ h1)⟩
       invFun := fun ⟨x, hx⟩ =>
        ⟨σ.val x, fun hmem => by
          have h1 : E.val (σ.val x) ∈ E.val.support := E.apply_mem_support hmem
          have h2 : σ.val (σ.val x) = E.val (σ.val x) := hσ (σ.val x) hmem
          rw [σ.apply_apply] at h2; exact hx (h2 ▸ h1)⟩
       left_inv := fun ⟨x, _⟩ => Subtype.ext (σ.apply_apply x)
       right_inv := fun ⟨x, _⟩ => Subtype.ext (σ.apply_apply x) },
      ⟨by ext ⟨x, _⟩; simp [Equiv.Perm.mul_apply, σ.apply_apply],
       fun ⟨x, _⟩ h => σ.ne_self x (congrArg Subtype.val h)⟩⟩
  invFun τ :=
    ⟨⟨{ toFun := fun x => if hx : x ∈ E.val.support then E.val x else (τ.val ⟨x, hx⟩).val
        invFun := fun x => if hx : x ∈ E.val.support then E.val x else (τ.val ⟨x, hx⟩).val
        left_inv := fun x => by
          by_cases hx : x ∈ E.val.support
          · simp [hx, E.apply_mem_support hx, E.apply_apply]
          · simp only [hx, ↓reduceDIte, (τ.val ⟨x, hx⟩).prop]
            exact congrArg Subtype.val (τ.apply_apply ⟨x, hx⟩)
        right_inv := fun x => by
          by_cases hx : x ∈ E.val.support
          · simp [hx, E.apply_mem_support hx, E.apply_apply]
          · simp only [hx, ↓reduceDIte, (τ.val ⟨x, hx⟩).prop]
            exact congrArg Subtype.val (τ.apply_apply ⟨x, hx⟩) },
      ⟨by
        apply Equiv.Perm.ext
        intro x
        simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
        by_cases hx : x ∈ E.val.support
        · simp only [hx, E.apply_mem_support hx, ↓reduceDIte, E.apply_apply]
        · simp only [hx, (τ.val ⟨x, hx⟩).prop, ↓reduceDIte]
          exact congrArg Subtype.val (τ.apply_apply ⟨x, hx⟩),
       fun x h => by
        simp only [Equiv.coe_fn_mk] at h
        by_cases hx : x ∈ E.val.support
        · simp only [hx, ↓reduceDIte] at h; exact Equiv.Perm.mem_support.mp hx h
        · simp only [hx, ↓reduceDIte] at h; exact τ.ne_self ⟨x, hx⟩ (Subtype.ext h)⟩⟩,
     fun x hx => by
      change (if hx' : x ∈ E.val.support then E.val x else (τ.val ⟨x, hx'⟩).val) = E.val x
      simp only [hx, ↓reduceDIte]⟩
  left_inv := fun ⟨σ, hσ⟩ => by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    change (if hx : x ∈ E.val.support then E.val x else σ.val x) = σ.val x
    by_cases hx : x ∈ E.val.support
    · simp only [hx, ↓reduceDIte, hσ x hx]
    · simp only [hx, ↓reduceDIte]
  right_inv τ := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro ⟨x, hx⟩
    apply Subtype.ext
    change (if hx' : x ∈ E.val.support then E.val x else (τ.val ⟨x, hx'⟩).val) = (τ.val ⟨x, hx⟩).val
    simp only [hx, ↓reduceDIte]

/-- Canonical equivalence between `{x : Fin (2 * n) // x ∉ E.support}` and `Fin (2 * (n - r))`. -/
def complEquivFin {n r : ℕ} (E : PartialMatch n r) (hr : r ≤ n) :
    { x : Fin (2 * n) // x ∉ E.val.support } ≃ Fin (2 * (n - r)) :=
  Fintype.equivFinOfCardEq <| by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, E.prop.2]
    omega

/-- Bijection between the star `{σ : PM n // E ⊆ σ}` and `PM (n - r)` for `r ≤ n`. -/
def starPM_equiv {n r : ℕ} (E : PartialMatch n r) (hr : r ≤ n) :
    { σ : PM n // subMatch E.val σ.val } ≃ PM (n - r) :=
  (starPM_equiv_fpfInv E).trans (FpfInv.congr (complEquivFin E hr))

/-- Cardinality of `PM n` equals `(2n - 1)!! = oddDoubleFact n`. -/
theorem card_PM (n : ℕ) : Fintype.card (PM n) = oddDoubleFact n := by
  induction n with
  | zero =>
    rw [oddDoubleFact, Fintype.card_eq_one_iff]
    exact ⟨⟨1, ⟨by simp, fun x => Fin.elim0 x⟩⟩, fun σ => by ext x; exact Fin.elim0 x⟩
  | succ n ih =>
    let z : Fin (2 * (n + 1)) := ⟨0, by omega⟩
    let Φ : PM (n + 1) ≃ Σ u : { x : Fin (2 * (n + 1)) // x ≠ z },
        { σ : PM (n + 1) // subMatch (edgeMatch z u.1 u.2.symm).val σ.val } :=
      { toFun := fun σ => ⟨⟨σ.val z, σ.ne_self z⟩, ⟨σ, (subMatch_edgeMatch_iff _ σ).mpr rfl⟩⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨u, hu⟩, ⟨σ, hσ⟩⟩ => by
          have hsu : σ.val z = u := (subMatch_edgeMatch_iff hu.symm σ).mp hσ
          subst hsu; rfl }
    rw [Fintype.card_congr Φ, Fintype.card_sigma]
    have hterm : ∀ u : { x : Fin (2 * (n + 1)) // x ≠ z },
        Fintype.card { σ : PM (n + 1) // subMatch (edgeMatch z u.1 u.2.symm).val σ.val } =
          oddDoubleFact n := fun u => by
      rw [Fintype.card_congr (starPM_equiv (edgeMatch z u.1 u.2.symm) (by omega))]
      simpa using ih
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hcard_u : Fintype.card { x : Fin (2 * (n + 1)) // x ≠ z } = 2 * n + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp; omega
    rw [hcard_u, oddDoubleFact]

theorem card_starPM {n r : ℕ} (E : PartialMatch n r) (hr : r ≤ n) :
    (starPM E).card = oddDoubleFact (n - r) := by
  have h1 : (starPM E).card = Fintype.card { σ : PM n // subMatch E.val σ.val } := by
    rw [starPM, Fintype.card_subtype]
  rw [h1, Fintype.card_congr (starPM_equiv E hr), card_PM]

lemma card_PM_pos (n : ℕ) : 0 < Fintype.card (PM n) := by
  rw [card_PM]; exact oddDoubleFact_pos n

/-- Canonical perfect matching pairing `2k ↔ 2k + 1`. -/
def stdPM (n : ℕ) : PM n :=
  ⟨{ toFun := fun i => ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by split_ifs <;> omega⟩
     invFun := fun i => ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by split_ifs <;> omega⟩
     left_inv := fun i => by apply Fin.ext; dsimp; split_ifs <;> omega
     right_inv := fun i => by apply Fin.ext; dsimp; split_ifs <;> omega },
   ⟨by
      apply Equiv.Perm.ext
      intro i
      apply Fin.ext
      simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
      split_ifs <;> omega,
    fun i h => by have hv := congrArg Fin.val h; dsimp at hv; split_ifs at hv <;> omega⟩⟩

/-! ### 2. Association Scheme Relations, Adjacency Operators, and Star Filtration -/

/-- Doubled `≥ 2` part multiset of a partition `μ ⊢ n`, matching `(σ₁ * σ₂).cycleType`. -/
def doubleGe2 {n : ℕ} (μ : Nat.Partition n) : Multiset ℕ :=
  μ.parts.filter (· ≥ 2) + μ.parts.filter (· ≥ 2)

/-- Association scheme relation `M₁ ~_μ M₂` on `PM n`: `(σ₁ * σ₂).cycleType = doubleGe2 μ`. -/
def pmRel {n : ℕ} (μ : Nat.Partition n) (σ₁ σ₂ : PM n) : Prop :=
  (σ₁.val * σ₂.val).cycleType = doubleGe2 μ

instance {n : ℕ} (μ : Nat.Partition n) (σ₁ σ₂ : PM n) : Decidable (pmRel μ σ₁ σ₂) := by
  unfold pmRel; infer_instance

lemma pmRel_symm {n : ℕ} (μ : Nat.Partition n) (σ₁ σ₂ : PM n) :
    pmRel μ σ₁ σ₂ ↔ pmRel μ σ₂ σ₁ := by
  unfold pmRel
  have hinv : σ₂.val * σ₁.val = (σ₁.val * σ₂.val)⁻¹ := by
    rw [mul_inv_rev, σ₁.inv_eq, σ₂.inv_eq]
  rw [hinv, Equiv.Perm.cycleType_inv]

lemma pmRel_conj {n : ℕ} (μ : Nat.Partition n) (g : Equiv.Perm (Fin (2 * n))) (σ₁ σ₂ : PM n) :
    pmRel μ (conjPM g σ₁) (conjPM g σ₂) ↔ pmRel μ σ₁ σ₂ := by
  unfold pmRel
  have hmul : (conjPM g σ₁).val * (conjPM g σ₂).val = g * (σ₁.val * σ₂.val) * g⁻¹ := by
    simp only [conjPM_val]; group
  rw [hmul, Equiv.Perm.cycleType_conj]

/-- Number of parts of size `k` in `μ`. -/
def partCount {n : ℕ} (μ : Nat.Partition n) (k : ℕ) : ℕ :=
  μ.parts.count k

/-- Valency `v_μ` of `A_μ` in the perfect matching association scheme `𝒜_{2n}`. -/
def valency (n : ℕ) (μ : Nat.Partition n) : ℕ :=
  (Finset.univ.filter (fun τ : PM n => pmRel μ (stdPM n) τ)).card

/-- The real Hilbert space `ℝ^{PM n}` equipped with the standard inner product `∑ σ, f σ * g σ`. -/
abbrev PMVec (n : ℕ) := EuclideanSpace ℝ (PM n)

lemma inner_PMVec {n : ℕ} (f g : PMVec n) :
    inner ℝ f g = ∑ σ : PM n, f σ * g σ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun σ _ => by simp [mul_comm]

lemma norm_sq_PMVec {n : ℕ} (f : PMVec n) :
    ‖f‖ ^ 2 = ∑ σ : PM n, (f σ) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_PMVec]
  refine Finset.sum_congr rfl fun σ _ => by ring

/-- Adjacency linear operator `A_μ : PMVec n →ₗ[ℝ] PMVec n`. -/
def A_op {n : ℕ} (μ : Nat.Partition n) : PMVec n →ₗ[ℝ] PMVec n where
  toFun f := WithLp.toLp 2 fun σ => ∑ τ : PM n, if pmRel μ σ τ then f τ else 0
  map_add' f g := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
  map_smul' c f := by
    ext σ
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring

@[simp] lemma A_op_apply {n : ℕ} (μ : Nat.Partition n) (f : PMVec n) (σ : PM n) :
    A_op μ f σ = ∑ τ : PM n, if pmRel μ σ τ then f τ else 0 := rfl

lemma A_op_isSymmetric {n : ℕ} (μ : Nat.Partition n) : (A_op μ).IsSymmetric := by
  intro f g
  rw [inner_PMVec, inner_PMVec]
  simp_rw [A_op_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : pmRel μ σ τ
  · have h' : pmRel μ τ σ := (pmRel_symm μ σ τ).mp h
    simp [h, h']
  · have h' : ¬ pmRel μ τ σ := fun hc => h ((pmRel_symm μ τ σ).mp hc)
    simp [h, h']

/-- All-ones vector `1 ∈ PMVec n`. -/
def onesPM (n : ℕ) : PMVec n := WithLp.toLp 2 fun _ => (1 : ℝ)

@[simp] lemma onesPM_apply {n : ℕ} (σ : PM n) : onesPM n σ = 1 := rfl

/-- Indicator vector `1_{B_E} ∈ PMVec n` of the star of a partial matching `E : PartialMatch n r`. -/
def indB {n r : ℕ} (E : PartialMatch n r) : PMVec n :=
  WithLp.toLp 2 fun σ => if subMatch E.val σ.val then (1 : ℝ) else 0

@[simp] lemma indB_apply {n r : ℕ} (E : PartialMatch n r) (σ : PM n) :
    indB E σ = if subMatch E.val σ.val then 1 else 0 := rfl

lemma inner_indB {n r : ℕ} (E : PartialMatch n r) (f : PMVec n) :
    inner ℝ (indB E) f = ∑ σ ∈ starPM E, f σ := by
  rw [inner_PMVec, starPM, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => by simp only [indB_apply]; split_ifs <;> ring

lemma inner_onesPM {n : ℕ} (f : PMVec n) :
    inner ℝ (onesPM n) f = ∑ σ : PM n, f σ := by
  rw [inner_PMVec]
  refine Finset.sum_congr rfl fun σ _ => by simp

/-- Down-operator `N_r : PMVec n →ₗ[ℝ] (PartialMatch n r → ℝ)` given by `(N_r f)(E) = ∑_{σ ∈ B_E} f(σ)`. -/
def N_op (n r : ℕ) : PMVec n →ₗ[ℝ] (PartialMatch n r → ℝ) where
  toFun f E := ∑ σ ∈ starPM E, f σ
  map_add' f g := by ext E; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext E; simp [Finset.mul_sum]

@[simp] lemma N_op_apply {n r : ℕ} (f : PMVec n) (E : PartialMatch n r) :
    N_op n r f E = ∑ σ ∈ starPM E, f σ := rfl

/-- Star filtration subspace `W_{\le r}^{(n)} = span {1_{B_E} | E ∈ M_r}`. -/
def W_le (n r : ℕ) : Submodule ℝ (PMVec n) :=
  Submodule.span ℝ (Set.range (fun E : PartialMatch n r => indB E))

/-- Tail subspace `W_{\ge r}^{(n)}`: `⊤` for `r = 0`, and `(W_{\le r-1}^{(n)})ᗮ` for `r ≥ 1`. -/
def W_ge (n : ℕ) : ℕ → Submodule ℝ (PMVec n)
  | 0 => ⊤
  | r + 1 => (W_le n r)ᗮ

/-- Orthogonal layer `W_r^{(n)} = W_{\le r}^{(n)} ⊓ W_{\ge r}^{(n)}`. -/
def W_layer (n r : ℕ) : Submodule ℝ (PMVec n) :=
  W_le n r ⊓ W_ge n r

lemma mem_W_ge_succ_iff {n r : ℕ} {f : PMVec n} :
    f ∈ W_ge n (r + 1) ↔ N_op n r f = 0 := by
  change f ∈ (W_le n r)ᗮ ↔ _
  rw [W_le, Submodule.mem_orthogonal]
  constructor
  · intro h; ext E
    have hE := h (indB E) (Submodule.subset_span ⟨E, rfl⟩)
    rwa [inner_indB] at hE
  · intro h v hv
    refine Submodule.span_induction (p := fun x _ => inner ℝ x f = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨E, rfl⟩; rw [inner_indB]; exact congrFun h E
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]

lemma W_le_zero_eq_span_ones (n : ℕ) :
    W_le n 0 = Submodule.span ℝ ({onesPM n} : Set (PMVec n)) := by
  unfold W_le; congr 1; ext v
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨E, rfl⟩
    rw [Unique.eq_default E]
    ext σ
    change (if subMatch (emptyMatch n).val σ.val then (1 : ℝ) else 0) = 1
    simp [emptyMatch, subMatch]
  · rintro rfl
    refine ⟨emptyMatch n, ?_⟩
    ext σ
    change (if subMatch (emptyMatch n).val σ.val then (1 : ℝ) else 0) = 1
    simp [emptyMatch, subMatch]

/-- `S_{2n}` unitary action on `PMVec n`. -/
def permAction {n : ℕ} (g : Equiv.Perm (Fin (2 * n))) : PMVec n →ₗ[ℝ] PMVec n where
  toFun f := WithLp.toLp 2 fun σ => f (conjPM g⁻¹ σ)
  map_add' _ _ := by ext σ; simp
  map_smul' _ _ := by ext σ; simp

lemma permAction_indB {n r : ℕ} (g : Equiv.Perm (Fin (2 * n))) (E : PartialMatch n r) :
    permAction g (indB E) = indB (conjPartial g E) := by
  ext σ
  change (if subMatch E.val (conjPM g⁻¹ σ).val then (1 : ℝ) else 0) =
    if subMatch (conjPartial g E).val σ.val then 1 else 0
  have hiff : subMatch E.val (conjPM g⁻¹ σ).val ↔ subMatch (conjPartial g E).val σ.val := by
    rw [conjPM_val, conjPartial_val, ← subMatch_conj g E.val (g⁻¹ * σ.val * (g⁻¹)⁻¹)]
    have h1 : g * (g⁻¹ * σ.val * (g⁻¹)⁻¹) * g⁻¹ = σ.val := by group
    rw [h1]
  by_cases h : subMatch E.val (conjPM g⁻¹ σ).val
  · simp only [h, hiff.mp h, ↓reduceIte]
  · simp only [h, mt hiff.mpr h, ↓reduceIte]

lemma A_op_comm_permAction {n : ℕ} (μ : Nat.Partition n) (g : Equiv.Perm (Fin (2 * n))) (f : PMVec n) :
    A_op μ (permAction g f) = permAction g (A_op μ f) := by
  ext σ
  simp only [A_op_apply, permAction, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  refine Fintype.sum_equiv (conjPM g⁻¹) _ _ fun τ => ?_
  have hrel : pmRel μ σ τ ↔ pmRel μ (conjPM g⁻¹ σ) (conjPM g⁻¹ τ) :=
    (pmRel_conj μ g⁻¹ σ τ).symm
  simp [hrel]

/-! ### 3. Transitivity of `S_{2n}`, Counting Identities, and Filtration Structure -/

/-- Helper to apply a finite sum of `PMVec n` vectors pointwise. -/
lemma pmVec_sum_apply {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → PMVec n) (σ : PM n) :
    (∑ i ∈ s, f i) σ = ∑ i ∈ s, f i σ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

/-- Coordinate basis vector `δ_σ ∈ PMVec n`. -/
def singlePM {n : ℕ} (σ : PM n) : PMVec n :=
  WithLp.toLp 2 fun τ => if τ = σ then (1 : ℝ) else 0

@[simp] lemma singlePM_apply {n : ℕ} (σ τ : PM n) :
    singlePM σ τ = if τ = σ then 1 else 0 := rfl

/-- Glue two equivalences on complementary finsets `S₁ ⊆ α` and `S₂ ⊆ β` into `α ≃ β`. -/
def glueEquiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S₁ : Finset α} {S₂ : Finset β}
    (eIn : { x : α // x ∈ S₁ } ≃ { y : β // y ∈ S₂ })
    (eOut : { x : α // x ∉ S₁ } ≃ { y : β // y ∉ S₂ }) : α ≃ β where
  toFun x := if hx : x ∈ S₁ then (eIn ⟨x, hx⟩).val else (eOut ⟨x, hx⟩).val
  invFun y := if hy : y ∈ S₂ then (eIn.symm ⟨y, hy⟩).val else (eOut.symm ⟨y, hy⟩).val
  left_inv x := by
    by_cases hx : x ∈ S₁
    · simp only [hx, (eIn ⟨x, hx⟩).prop, ↓reduceDIte]; simp
    · simp only [hx, (eOut ⟨x, hx⟩).prop, ↓reduceDIte]; simp
  right_inv y := by
    by_cases hy : y ∈ S₂
    · simp only [hy, (eIn.symm ⟨y, hy⟩).prop, ↓reduceDIte]; simp
    · simp only [hy, (eOut.symm ⟨y, hy⟩).prop, ↓reduceDIte]; simp

lemma glueEquiv_mem {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S₁ : Finset α} {S₂ : Finset β}
    (eIn : { x : α // x ∈ S₁ } ≃ { y : β // y ∈ S₂ })
    (eOut : { x : α // x ∉ S₁ } ≃ { y : β // y ∉ S₂ })
    {x : α} (hx : x ∈ S₁) : glueEquiv eIn eOut x = (eIn ⟨x, hx⟩).val := by
  change (if hx' : x ∈ S₁ then (eIn ⟨x, hx'⟩).val else _) = _; simp only [hx, ↓reduceDIte]

lemma glueEquiv_notMem {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S₁ : Finset α} {S₂ : Finset β}
    (eIn : { x : α // x ∈ S₁ } ≃ { y : β // y ∈ S₂ })
    (eOut : { x : α // x ∉ S₁ } ≃ { y : β // y ∉ S₂ })
    {x : α} (hx : x ∉ S₁) : glueEquiv eIn eOut x = (eOut ⟨x, hx⟩).val := by
  change (if hx' : x ∈ S₁ then _ else (eOut ⟨x, hx'⟩).val) = _; simp only [hx, ↓reduceDIte]

lemma glueEquiv_symm_mem {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S₁ : Finset α} {S₂ : Finset β}
    (eIn : { x : α // x ∈ S₁ } ≃ { y : β // y ∈ S₂ })
    (eOut : { x : α // x ∉ S₁ } ≃ { y : β // y ∉ S₂ })
    {y : β} (hy : y ∈ S₂) : (glueEquiv eIn eOut).symm y = (eIn.symm ⟨y, hy⟩).val := by
  change (if hy' : y ∈ S₂ then (eIn.symm ⟨y, hy'⟩).val else _) = _; simp only [hy, ↓reduceDIte]

lemma glueEquiv_symm_notMem {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S₁ : Finset α} {S₂ : Finset β}
    (eIn : { x : α // x ∈ S₁ } ≃ { y : β // y ∈ S₂ })
    (eOut : { x : α // x ∉ S₁ } ≃ { y : β // y ∉ S₂ })
    {y : β} (hy : y ∉ S₂) : (glueEquiv eIn eOut).symm y = (eOut.symm ⟨y, hy⟩).val := by
  change (if hy' : y ∈ S₂ then _ else (eOut.symm ⟨y, hy'⟩).val) = _; simp only [hy, ↓reduceDIte]

/-- Any two fixed-point-free involutions on finite types (`Type`) of equal cardinality are conjugate. -/
theorem exists_equiv_fpfInv {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hcard : Fintype.card α = Fintype.card β) (σ : FpfInv α) (τ : FpfInv β) :
    ∃ e : α ≃ β, FpfInv.congr e σ = τ := by
  suffices ∀ m : ℕ, ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β],
      Fintype.card α = m → Fintype.card β = m → ∀ (σ : FpfInv α) (τ : FpfInv β),
      ∃ e : α ≃ β, FpfInv.congr e σ = τ from this (Fintype.card α) rfl hcard.symm σ τ
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro α β _ _ _ _ hα hβ σ τ
    by_cases hm : m = 0
    · subst hm
      have : IsEmpty α := Fintype.card_eq_zero_iff.mp hα
      have : IsEmpty β := Fintype.card_eq_zero_iff.mp hβ
      refine ⟨Equiv.equivOfIsEmpty α β, ?_⟩
      apply Subtype.ext; apply Equiv.Perm.ext; intro y; exact IsEmpty.elim ‹IsEmpty β› y
    · obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.mp (by rw [hα]; omega)
      obtain ⟨b⟩ : Nonempty β := Fintype.card_pos_iff.mp (by rw [hβ]; omega)
      let Sα : Finset α := {a, σ.val a}
      let Sβ : Finset β := {b, τ.val b}
      have ha_ne : a ≠ σ.val a := (σ.ne_self a).symm
      have hb_ne : b ≠ τ.val b := (τ.ne_self b).symm
      have hSα : Sα.card = 2 := Finset.card_pair ha_ne
      have hSβ : Sβ.card = 2 := Finset.card_pair hb_ne
      have hm2 : 2 ≤ m := by rw [← hα, ← hSα]; exact Finset.card_le_univ Sα
      have hα' : Fintype.card { x : α // x ∉ Sα } = m - 2 := by
        rw [Fintype.card_subtype_compl, hα, Fintype.card_coe, hSα]
      have hβ' : Fintype.card { y : β // y ∉ Sβ } = m - 2 := by
        rw [Fintype.card_subtype_compl, hβ, Fintype.card_coe, hSβ]
      have hσ_mem : ∀ x : α, x ∉ Sα → σ.val x ∉ Sα := fun x hx hmem => by
        simp only [Sα, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h1
        · exact hx (by simp [Sα, ← h1, σ.apply_apply])
        · exact hx (by simp [Sα, σ.val.injective h1])
      have hτ_mem : ∀ y : β, y ∉ Sβ → τ.val y ∉ Sβ := fun y hy hmem => by
        simp only [Sβ, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h1
        · exact hy (by simp [Sβ, ← h1, τ.apply_apply])
        · exact hy (by simp [Sβ, τ.val.injective h1])
      let σ' : FpfInv { x : α // x ∉ Sα } :=
        ⟨{ toFun := fun ⟨x, hx⟩ => ⟨σ.val x, hσ_mem x hx⟩
           invFun := fun ⟨x, hx⟩ => ⟨σ.val x, hσ_mem x hx⟩
           left_inv := fun ⟨x, _⟩ => Subtype.ext (σ.apply_apply x)
           right_inv := fun ⟨x, _⟩ => Subtype.ext (σ.apply_apply x) },
         ⟨by apply Equiv.Perm.ext; intro ⟨x, _⟩; apply Subtype.ext; exact σ.apply_apply x,
          fun ⟨x, _⟩ h => σ.ne_self x (congrArg Subtype.val h)⟩⟩
      let τ' : FpfInv { y : β // y ∉ Sβ } :=
        ⟨{ toFun := fun ⟨y, hy⟩ => ⟨τ.val y, hτ_mem y hy⟩
           invFun := fun ⟨y, hy⟩ => ⟨τ.val y, hτ_mem y hy⟩
           left_inv := fun ⟨y, _⟩ => Subtype.ext (τ.apply_apply y)
           right_inv := fun ⟨y, _⟩ => Subtype.ext (τ.apply_apply y) },
         ⟨by apply Equiv.Perm.ext; intro ⟨y, _⟩; apply Subtype.ext; exact τ.apply_apply y,
          fun ⟨y, _⟩ h => τ.ne_self y (congrArg Subtype.val h)⟩⟩
      obtain ⟨eOut, heOut⟩ := ih (m - 2) (by omega) hα' hβ' σ' τ'
      let eIn : { x : α // x ∈ Sα } ≃ { y : β // y ∈ Sβ } :=
        { toFun := fun ⟨x, _⟩ => if x = a then ⟨b, by simp [Sβ]⟩ else ⟨τ.val b, by simp [Sβ]⟩
          invFun := fun ⟨y, _⟩ => if y = b then ⟨a, by simp [Sα]⟩ else ⟨σ.val a, by simp [Sα]⟩
          left_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext
            simp only [Sα, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · simp
            · simp [ha_ne.symm, hb_ne.symm]
          right_inv := fun ⟨y, hy⟩ => by
            apply Subtype.ext
            simp only [Sβ, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · simp
            · simp [hb_ne.symm, ha_ne.symm] }
      refine ⟨glueEquiv eIn eOut, ?_⟩
      apply Subtype.ext; apply Equiv.Perm.ext; intro y
      rw [FpfInv.congr_val_apply]
      by_cases hy : y ∈ Sβ
      · rw [glueEquiv_symm_mem eIn eOut hy]
        have hy' := hy
        simp only [Sβ, Finset.mem_insert, Finset.mem_singleton] at hy'
        rcases hy' with hy1 | hy2
        · subst y
          have ha2 : σ.val a ∈ Sα := by simp [Sα]
          have hsym : (eIn.symm ⟨b, hy⟩).val = a := by simp [eIn]
          rw [hsym, glueEquiv_mem eIn eOut ha2]; simp [eIn, ha_ne.symm]
        · subst y
          have ha1 : a ∈ Sα := by simp [Sα]
          have hsym : (eIn.symm ⟨τ.val b, hy⟩).val = σ.val a := by simp [eIn, hb_ne.symm]
          rw [hsym, σ.apply_apply, glueEquiv_mem eIn eOut ha1, τ.apply_apply]; simp [eIn]
      · rw [glueEquiv_symm_notMem eIn eOut hy]
        have hσx : σ.val (eOut.symm ⟨y, hy⟩).val ∉ Sα := hσ_mem _ (eOut.symm ⟨y, hy⟩).prop
        rw [glueEquiv_notMem eIn eOut hσx]
        have heq := congrArg (fun f : FpfInv { y : β // y ∉ Sβ } => (f.val ⟨y, hy⟩).val) heOut
        simpa [FpfInv.congr_val_apply, σ', τ'] using heq

/-- `S_{2n}` acts transitively on `PM n`. -/
theorem exists_conjPM_eq {n : ℕ} (σ τ : PM n) :
    ∃ g : Equiv.Perm (Fin (2 * n)), conjPM g σ = τ :=
  exists_equiv_fpfInv rfl σ τ

lemma card_filter_pmRel {n : ℕ} (μ : Nat.Partition n) (σ : PM n) :
    (Finset.univ.filter (fun τ : PM n => pmRel μ σ τ)).card = valency n μ := by
  obtain ⟨g, rfl⟩ := exists_conjPM_eq (stdPM n) σ
  unfold valency
  refine Finset.card_bij (fun τ _ => conjPM g⁻¹ τ) ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    have h := (pmRel_conj μ g⁻¹ (conjPM g (stdPM n)) τ).mpr hτ
    simpa [← conjPM_mul] using h
  · intro τ₁ _ τ₂ _ h
    simpa [← conjPM_mul] using congrArg (conjPM g) h
  · intro τ hτ
    refine ⟨conjPM g τ, ?_, by simp [← conjPM_mul]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact (pmRel_conj μ g (stdPM n) τ).mpr hτ

/-- Master pointwise-fixing stabilizer transitivity: if two matchings `σ₁, σ₂ : PM n` have the exact
    same internal edges on a vertex set `S`, then some `g ∈ S_{2n}` fixes `S` pointwise and maps `σ₁` to `σ₂`. -/
theorem exists_fix_set_conjPM {n : ℕ} (S : Finset (Fin (2 * n))) {σ₁ σ₂ : PM n}
    (hmatch : ∀ x ∈ S, (σ₁.val x ∈ S ↔ σ₂.val x ∈ S) ∧ (σ₁.val x ∈ S → σ₁.val x = σ₂.val x)) :
    ∃ g : Equiv.Perm (Fin (2 * n)), (∀ x ∈ S, g x = x) ∧ conjPM g σ₁ = σ₂ := by
  let B : Finset (Fin (2 * n)) := S.filter (fun x => σ₁.val x ∉ S)
  let T₁ : Finset (Fin (2 * n)) := S ∪ B.image σ₁.val
  let T₂ : Finset (Fin (2 * n)) := S ∪ B.image σ₂.val
  have hB_iff : ∀ x ∈ S, x ∈ B ↔ σ₂.val x ∉ S := fun x hx => by
    simp only [B, Finset.mem_filter, hx, true_and, (hmatch x hx).1]
  have hdisj1 : Disjoint S (B.image σ₁.val) := by
    rw [Finset.disjoint_right]
    intro y hy hyS
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hb).2 hyS
  have hdisj2 : Disjoint S (B.image σ₂.val) := by
    rw [Finset.disjoint_right]
    intro y hy hyS
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact ((hB_iff b (Finset.mem_filter.mp hb).1).mp hb) hyS
  have hT_card : T₁.card = T₂.card := by
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
        Finset.card_image_of_injective _ σ₁.val.injective,
        Finset.card_image_of_injective _ σ₂.val.injective]
  have hT1_inv : ∀ x, x ∈ T₁ ↔ σ₁.val x ∈ T₁ := by
    have hdir : ∀ x, x ∈ T₁ → σ₁.val x ∈ T₁ := by
      intro x hx
      rw [Finset.mem_union] at hx ⊢
      rcases hx with hxS | hxB
      · by_cases h : σ₁.val x ∈ S
        · exact Or.inl h
        · exact Or.inr (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, h⟩, rfl⟩)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxB
        rw [σ₁.apply_apply]; exact Or.inl (Finset.mem_filter.mp hb).1
    intro x
    exact ⟨hdir x, fun h => by simpa [σ₁.apply_apply] using hdir (σ₁.val x) h⟩
  have hT2_inv : ∀ y, y ∈ T₂ ↔ σ₂.val y ∈ T₂ := by
    have hdir : ∀ y, y ∈ T₂ → σ₂.val y ∈ T₂ := by
      intro y hy
      rw [Finset.mem_union] at hy ⊢
      rcases hy with hyS | hyB
      · by_cases h : σ₂.val y ∈ S
        · exact Or.inl h
        · exact Or.inr (Finset.mem_image.mpr ⟨y, (hB_iff y hyS).mpr h, rfl⟩)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hyB
        rw [σ₂.apply_apply]; exact Or.inl (Finset.mem_filter.mp hb).1
    intro y
    exact ⟨hdir y, fun h => by simpa [σ₂.apply_apply] using hdir (σ₂.val y) h⟩
  have hT1_notS : ∀ x, x ∈ T₁ → x ∉ S → σ₁.val x ∈ B := fun x hx hxS => by
    rcases Finset.mem_union.mp hx with h | h
    · exact absurd h hxS
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h; rwa [σ₁.apply_apply]
  have hT2_notS : ∀ y, y ∈ T₂ → y ∉ S → σ₂.val y ∈ B := fun y hy hyS => by
    rcases Finset.mem_union.mp hy with h | h
    · exact absurd h hyS
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h; rwa [σ₂.apply_apply]
  let eIn : { x : Fin (2 * n) // x ∈ T₁ } ≃ { y : Fin (2 * n) // y ∈ T₂ } :=
    { toFun := fun ⟨x, hx⟩ =>
        if hxS : x ∈ S then ⟨x, Finset.mem_union_left _ hxS⟩
        else ⟨σ₂.val (σ₁.val x), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hT1_notS x hx hxS))⟩
      invFun := fun ⟨y, hy⟩ =>
        if hyS : y ∈ S then ⟨y, Finset.mem_union_left _ hyS⟩
        else ⟨σ₁.val (σ₂.val y), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hT2_notS y hy hyS))⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        by_cases hxS : x ∈ S
        · simp only [hxS, ↓reduceDIte]
        · have hnotS : σ₂.val (σ₁.val x) ∉ S :=
            (hB_iff _ (Finset.mem_filter.mp (hT1_notS x hx hxS)).1).mp (hT1_notS x hx hxS)
          simp only [hxS, hnotS, ↓reduceDIte, σ₂.apply_apply, σ₁.apply_apply]
      right_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        by_cases hyS : y ∈ S
        · simp only [hyS, ↓reduceDIte]
        · have hnotS : σ₁.val (σ₂.val y) ∉ S :=
            (Finset.mem_filter.mp (hT2_notS y hy hyS)).2
          simp only [hyS, hnotS, ↓reduceDIte, σ₁.apply_apply, σ₂.apply_apply] }
  let σ₁' : FpfInv { x : Fin (2 * n) // x ∉ T₁ } :=
    ⟨{ toFun := fun ⟨x, hx⟩ => ⟨σ₁.val x, mt (hT1_inv x).mpr hx⟩
       invFun := fun ⟨x, hx⟩ => ⟨σ₁.val x, mt (hT1_inv x).mpr hx⟩
       left_inv := fun ⟨x, _⟩ => Subtype.ext (σ₁.apply_apply x)
       right_inv := fun ⟨x, _⟩ => Subtype.ext (σ₁.apply_apply x) },
     ⟨by apply Equiv.Perm.ext; intro ⟨x, _⟩; apply Subtype.ext; exact σ₁.apply_apply x,
      fun ⟨x, _⟩ h => σ₁.ne_self x (congrArg Subtype.val h)⟩⟩
  let σ₂' : FpfInv { y : Fin (2 * n) // y ∉ T₂ } :=
    ⟨{ toFun := fun ⟨y, hy⟩ => ⟨σ₂.val y, mt (hT2_inv y).mpr hy⟩
       invFun := fun ⟨y, hy⟩ => ⟨σ₂.val y, mt (hT2_inv y).mpr hy⟩
       left_inv := fun ⟨y, _⟩ => Subtype.ext (σ₂.apply_apply y)
       right_inv := fun ⟨y, _⟩ => Subtype.ext (σ₂.apply_apply y) },
     ⟨by apply Equiv.Perm.ext; intro ⟨y, _⟩; apply Subtype.ext; exact σ₂.apply_apply y,
      fun ⟨y, _⟩ h => σ₂.ne_self y (congrArg Subtype.val h)⟩⟩
  have hcard_out : Fintype.card { x : Fin (2 * n) // x ∉ T₁ } =
      Fintype.card { y : Fin (2 * n) // y ∉ T₂ } := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hT_card]
  obtain ⟨eOut, heOut⟩ := exists_equiv_fpfInv hcard_out σ₁' σ₂'
  let g : Equiv.Perm (Fin (2 * n)) := glueEquiv eIn eOut
  refine ⟨g, fun x hx => ?_, ?_⟩
  · rw [glueEquiv_mem eIn eOut (Finset.mem_union_left _ hx)]
    dsimp only [eIn, Equiv.coe_fn_mk]; simp only [hx, ↓reduceDIte]
  · apply Subtype.ext; apply Equiv.Perm.ext; intro y
    rw [conjPM_val, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change g (σ₁.val (g.symm y)) = σ₂.val y
    by_cases hy : y ∈ T₂
    · rw [glueEquiv_symm_mem eIn eOut hy]
      have hxT1 : σ₁.val (eIn.symm ⟨y, hy⟩).val ∈ T₁ := (hT1_inv _).mp (eIn.symm ⟨y, hy⟩).prop
      rw [glueEquiv_mem eIn eOut hxT1]
      by_cases hyS : y ∈ S
      · have hsym : (eIn.symm ⟨y, hy⟩).val = y := by
          dsimp only [eIn, Equiv.coe_fn_symm_mk]; simp only [hyS, ↓reduceDIte]
        have hσ1yT1 : σ₁.val y ∈ T₁ := (hT1_inv y).mp (Finset.mem_union_left _ hyS)
        have hsub_eq : (⟨σ₁.val (eIn.symm ⟨y, hy⟩).val, hxT1⟩ : { x // x ∈ T₁ }) = ⟨σ₁.val y, hσ1yT1⟩ :=
          Subtype.ext (congrArg σ₁.val hsym)
        rw [hsub_eq]
        dsimp only [eIn, Equiv.coe_fn_mk]
        by_cases hσ1S : σ₁.val y ∈ S
        · simp only [hσ1S, ↓reduceDIte]; exact (hmatch y hyS).2 hσ1S
        · simp only [hσ1S, ↓reduceDIte, σ₁.apply_apply]
      · have hsym : (eIn.symm ⟨y, hy⟩).val = σ₁.val (σ₂.val y) := by
          dsimp only [eIn, Equiv.coe_fn_symm_mk]; simp only [hyS, ↓reduceDIte]
        have hσ2S : σ₂.val y ∈ S := (Finset.mem_filter.mp (hT2_notS y hy hyS)).1
        have hsub_eq : (⟨σ₁.val (eIn.symm ⟨y, hy⟩).val, hxT1⟩ : { x // x ∈ T₁ }) =
            ⟨σ₂.val y, Finset.mem_union_left _ hσ2S⟩ := by
          apply Subtype.ext; dsimp only; rw [hsym, σ₁.apply_apply]
        rw [hsub_eq]
        dsimp only [eIn, Equiv.coe_fn_mk]
        simp only [hσ2S, ↓reduceDIte]
    · rw [glueEquiv_symm_notMem eIn eOut hy]
      have hσx : σ₁.val (eOut.symm ⟨y, hy⟩).val ∉ T₁ := mt (hT1_inv _).mpr (eOut.symm ⟨y, hy⟩).prop
      rw [glueEquiv_notMem eIn eOut hσx]
      have heq := congrArg (fun f : FpfInv { y : Fin (2 * n) // y ∉ T₂ } => (f.val ⟨y, hy⟩).val) heOut
      simpa [FpfInv.congr_val_apply, σ₁', σ₂'] using heq

/-- If `g` fixes `E.support` pointwise, then `conjPartial g E = E`. -/
lemma conjPartial_eq_self_of_fix {n r : ℕ} {g : Equiv.Perm (Fin (2 * n))} {E : PartialMatch n r}
    (hfix : ∀ x ∈ E.val.support, g x = x) : conjPartial g E = E := by
  apply Subtype.ext; apply Equiv.Perm.ext; intro y
  rw [conjPartial_val, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_cases hy : y ∈ E.val.support
  · have hgy : g⁻¹ y = y := by
      have := congrArg (fun z => g⁻¹ z) (hfix y hy)
      simpa [Equiv.Perm.inv_def] using this.symm
    rw [hgy, hfix (E.val y) (E.apply_mem_support hy)]
  · have hgy_not : g⁻¹ y ∉ E.val.support := fun hmem => by
      have h1 : g (g.symm y) = g.symm y := hfix (g⁻¹ y) hmem
      rw [Equiv.apply_symm_apply] at h1
      exact hy (h1 ▸ hmem)
    rw [Equiv.Perm.notMem_support.mp hgy_not, Equiv.Perm.notMem_support.mp hy]
    exact Equiv.apply_symm_apply g y

/-- `S_{2n}` acts transitively on `PartialMatch n 1`. -/
theorem exists_conjPartial_one_eq {n : ℕ} (e₁ e₂ : PartialMatch n 1) :
    ∃ g : Equiv.Perm (Fin (2 * n)), conjPartial g e₁ = e₂ := by
  obtain ⟨u₁, v₁, h₁, rfl⟩ := e₁.eq_edgeMatch_of_one
  obtain ⟨u₂, v₂, h₂, rfl⟩ := e₂.eq_edgeMatch_of_one
  let S₁ : Finset (Fin (2 * n)) := {u₁, v₁}
  let S₂ : Finset (Fin (2 * n)) := {u₂, v₂}
  have hc : Fintype.card { x : Fin (2 * n) // x ∉ S₁ } =
      Fintype.card { x : Fin (2 * n) // x ∉ S₂ } := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
        Finset.card_pair h₁, Finset.card_pair h₂]
  obtain ⟨eOut⟩ := Fintype.card_eq.mp hc
  let eIn : { x : Fin (2 * n) // x ∈ S₁ } ≃ { y : Fin (2 * n) // y ∈ S₂ } :=
    { toFun := fun ⟨x, _⟩ => if x = u₁ then ⟨u₂, by simp [S₂]⟩ else ⟨v₂, by simp [S₂]⟩
      invFun := fun ⟨y, _⟩ => if y = u₂ then ⟨u₁, by simp [S₁]⟩ else ⟨v₁, by simp [S₁]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [h₁.symm, h₂.symm]
      right_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext; simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> simp [h₁.symm, h₂.symm] }
  let g : Equiv.Perm (Fin (2 * n)) := glueEquiv eIn eOut
  refine ⟨g, ?_⟩
  apply Subtype.ext; apply Equiv.Perm.ext; intro y
  rw [conjPartial_val, edgeMatch_val, edgeMatch_val, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  change g (Equiv.swap u₁ v₁ (g.symm y)) = Equiv.swap u₂ v₂ y
  by_cases hy : y ∈ S₂
  · rw [glueEquiv_symm_mem eIn eOut hy]
    have hy' := hy
    simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hy'
    rcases hy' with hy1 | hy2
    · subst y
      have hv1 : v₁ ∈ S₁ := by simp [S₁]
      have hsym : (eIn.symm ⟨u₂, hy⟩).val = u₁ := by simp [eIn]
      rw [hsym, Equiv.swap_apply_left, Equiv.swap_apply_left, glueEquiv_mem eIn eOut hv1]
      simp [eIn, h₁.symm]
    · subst y
      have hu1 : u₁ ∈ S₁ := by simp [S₁]
      have hsym : (eIn.symm ⟨v₂, hy⟩).val = v₁ := by simp [eIn, h₂.symm]
      rw [hsym, Equiv.swap_apply_right, Equiv.swap_apply_right, glueEquiv_mem eIn eOut hu1]
      simp [eIn]
  · rw [glueEquiv_symm_notMem eIn eOut hy]
    have hxProp := (eOut.symm ⟨y, hy⟩).prop
    have hx := hxProp
    simp only [S₁, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hy0 := hy
    simp only [S₂, Finset.mem_insert, Finset.mem_singleton, not_or] at hy0
    rw [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2, Equiv.swap_apply_of_ne_of_ne hy0.1 hy0.2,
        glueEquiv_notMem eIn eOut hxProp]
    simp

/-- Stabilizer of an edge `e` acts transitively on `B_e`. -/
theorem exists_stab_edge_conjPM_in {n : ℕ} (e : PartialMatch n 1) {σ τ : PM n}
    (hσ : subMatch e.val σ.val) (hτ : subMatch e.val τ.val) :
    ∃ g : Equiv.Perm (Fin (2 * n)), conjPartial g e = e ∧ conjPM g σ = τ := by
  obtain ⟨g, hfix, hg⟩ := exists_fix_set_conjPM e.val.support (σ₁ := σ) (σ₂ := τ) fun x hx => by
    rw [hσ x hx, hτ x hx]
    exact ⟨Iff.rfl, fun _ => rfl⟩
  exact ⟨g, conjPartial_eq_self_of_fix hfix, hg⟩

/-- Stabilizer of an edge `e` acts transitively on `PM n \ B_e`. -/
theorem exists_stab_edge_conjPM_out {n : ℕ} (e : PartialMatch n 1) {σ τ : PM n}
    (hσ : ¬ subMatch e.val σ.val) (hτ : ¬ subMatch e.val τ.val) :
    ∃ g : Equiv.Perm (Fin (2 * n)), conjPartial g e = e ∧ conjPM g σ = τ := by
  obtain ⟨u, v, huv, rfl⟩ := e.eq_edgeMatch_of_one
  have hσu : σ.val u ≠ v := fun h => hσ ((subMatch_edgeMatch_iff huv σ).mpr h)
  have hτu : τ.val u ≠ v := fun h => hτ ((subMatch_edgeMatch_iff huv τ).mpr h)
  have hσv : σ.val v ≠ u := fun h => hσu (by rw [← h, σ.apply_apply])
  have hτv : τ.val v ≠ u := fun h => hτu (by rw [← h, τ.apply_apply])
  obtain ⟨g, hfix, hg⟩ := exists_fix_set_conjPM (edgeMatch u v huv).val.support (σ₁ := σ) (σ₂ := τ)
    fun x hx => by
      rw [edgeMatch_val, Equiv.Perm.support_swap huv] at hx ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with hx1 | hx2
      · subst x
        have h1 : ¬ (σ.val u = u ∨ σ.val u = v) := not_or.mpr ⟨σ.ne_self u, hσu⟩
        have h2 : ¬ (τ.val u = u ∨ τ.val u = v) := not_or.mpr ⟨τ.ne_self u, hτu⟩
        exact ⟨iff_of_false h1 h2, fun h => absurd h h1⟩
      · subst x
        have h1 : ¬ (σ.val v = u ∨ σ.val v = v) := not_or.mpr ⟨hσv, σ.ne_self v⟩
        have h2 : ¬ (τ.val v = u ∨ τ.val v = v) := not_or.mpr ⟨hτv, τ.ne_self v⟩
        exact ⟨iff_of_false h1 h2, fun h => absurd h h1⟩
  exact ⟨g, conjPartial_eq_self_of_fix hfix, hg⟩

/-- Number of edges of `K_{2n}` is `n * (2 * n - 1)`. -/
theorem card_PartialMatch_one (n : ℕ) :
    Fintype.card (PartialMatch n 1) = n * (2 * n - 1) := by
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty (PartialMatch 0 1) := ⟨fun E => by
      have := Finset.card_le_univ E.val.support
      rw [E.prop.2, Fintype.card_fin] at this; omega⟩
    simp
  · let u0 : Fin (2 * n) := ⟨0, by omega⟩
    let u1 : Fin (2 * n) := ⟨1, by omega⟩
    have h01 : u0 ≠ u1 := by intro h; have := congrArg Fin.val h; dsimp [u0, u1] at this; omega
    let dflt : PartialMatch n 1 := edgeMatch u0 u1 h01
    let S := Finset.univ.filter (fun p : Fin (2 * n) × Fin (2 * n) => p.1 ≠ p.2)
    have hS : S.card = 2 * n * (2 * n - 1) := by
      let diag : Finset (Fin (2 * n) × Fin (2 * n)) := Finset.univ.image (fun x => (x, x))
      have hSeq : S = Finset.univ \ diag := by
        ext ⟨a, b⟩; simp [S, diag, eq_comm]
      have hdiag : diag.card = 2 * n := by
        rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h),
            Finset.card_univ, Fintype.card_fin]
      rw [hSeq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, hdiag]
      have hge : 2 * n ≤ 2 * n * (2 * n) := Nat.le_mul_of_pos_right _ (by omega)
      zify [hge, show 1 ≤ 2 * n by omega]; ring
    let f : Fin (2 * n) × Fin (2 * n) → PartialMatch n 1 :=
      fun p => if h : p.1 ≠ p.2 then edgeMatch p.1 p.2 h else dflt
    have h2 : S.card = ∑ e : PartialMatch n 1, 2 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun e _ => ?_
      obtain ⟨u, v, huv, rfl⟩ := e.eq_edgeMatch_of_one
      have hset : S.filter (fun p => f p = edgeMatch u v huv) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hab, heq⟩
          have heq' : edgeMatch a b hab = edgeMatch u v huv := by
            change (if h : a ≠ b then edgeMatch a b h else dflt) = edgeMatch u v huv at heq
            split_ifs at heq
            exact heq
          have hsupp : ({a, b} : Finset (Fin (2 * n))) = {u, v} := by
            have := congrArg (fun E : PartialMatch n 1 => E.val.support) heq'
            simpa [edgeMatch_val, Equiv.Perm.support_swap hab, Equiv.Perm.support_swap huv] using this
          have ha : a ∈ ({u, v} : Finset (Fin (2 * n))) := hsupp ▸ by simp
          have hb : b ∈ ({u, v} : Finset (Fin (2 * n))) := hsupp ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hab
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · subst a; subst b
            refine ⟨huv, ?_⟩
            change (if h : u ≠ v then edgeMatch u v h else dflt) = edgeMatch u v huv
            split_ifs; rfl
          · subst a; subst b
            refine ⟨huv.symm, ?_⟩
            change (if h : v ≠ u then edgeMatch v u h else dflt) = edgeMatch u v huv
            split_ifs with h'
            · exact edgeMatch_comm v u h'
            · exact absurd huv.symm h'
      rw [hset, Finset.card_pair (by intro h; exact huv (congrArg Prod.fst h))]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hS] at h2
    have hmul : 2 * (n * (2 * n - 1)) = Fintype.card (PartialMatch n 1) * 2 := by
      rw [← h2]; ring
    omega

/-- Every `σ : PM n` contains exactly `n` edges. -/
theorem card_edges_in_PM {n : ℕ} (σ : PM n) :
    (Finset.univ.filter (fun e : PartialMatch n 1 => subMatch e.val σ.val)).card = n := by
  let Eset := Finset.univ.filter (fun e : PartialMatch n 1 => subMatch e.val σ.val)
  have hfib : (Finset.univ : Finset (Fin (2 * n))).card =
      ∑ e ∈ Eset, (Finset.univ.filter (fun x : Fin (2 * n) =>
        edgeMatch x (σ.val x) (σ.ne_self x).symm = e)).card := by
    refine Finset.card_eq_sum_card_fiberwise fun x _ => ?_
    rw [Finset.mem_coe]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (subMatch_edgeMatch_iff _ σ).mpr rfl⟩
  have htwo : ∀ e ∈ Eset, (Finset.univ.filter (fun x : Fin (2 * n) =>
      edgeMatch x (σ.val x) (σ.ne_self x).symm = e)).card = 2 := by
    intro e he
    simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨u, v, huv, rfl⟩ := e.eq_edgeMatch_of_one
    have hσu : σ.val u = v := (subMatch_edgeMatch_iff huv σ).mp he
    have hset : Finset.univ.filter (fun x : Fin (2 * n) =>
        edgeMatch x (σ.val x) (σ.ne_self x).symm = edgeMatch u v huv) = {u, v} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have hsupp : ({x, σ.val x} : Finset (Fin (2 * n))) = {u, v} := by
          have := congrArg (fun E : PartialMatch n 1 => E.val.support) hx
          simpa [edgeMatch_val, Equiv.Perm.support_swap (σ.ne_self x).symm,
                 Equiv.Perm.support_swap huv] using this
        have hxmem : x ∈ ({u, v} : Finset (Fin (2 * n))) := hsupp ▸ by simp
        simpa using hxmem
      · rintro (rfl | rfl)
        · apply Subtype.ext; simp [edgeMatch_val, hσu]
        · apply Subtype.ext; simp [edgeMatch_val, ← hσu, σ.apply_apply, Equiv.swap_comm]
    rw [hset, Finset.card_pair huv]
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      Fintype.card_fin] at hfib
  change Eset.card = n
  omega

lemma sum_filter_ge_two_add_partCount_one {n : ℕ} (μ : Nat.Partition n) :
    (μ.parts.filter (· ≥ 2)).sum + partCount μ 1 = n := by
  have h1 : μ.parts = μ.parts.filter (· ≥ 2) + μ.parts.filter (fun k => ¬ k ≥ 2) :=
    (Multiset.filter_add_not (· ≥ 2) μ.parts).symm
  have h2 : μ.parts.filter (fun k => ¬ k ≥ 2) = Multiset.replicate (partCount μ 1) 1 := by
    rw [partCount, ← Multiset.filter_eq']
    refine Multiset.filter_congr fun k hk => ?_
    have hkpos : 0 < k := μ.parts_pos hk
    omega
  have hsum := congrArg Multiset.sum h1
  rw [μ.parts_sum, Multiset.sum_add, h2, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
  exact hsum.symm

/-- If `pmRel μ σ τ`, then `σ` and `τ` share exactly `r_1(μ) = partCount μ 1` edges. -/
theorem card_shared_edges {n : ℕ} (μ : Nat.Partition n) {σ τ : PM n} (h : pmRel μ σ τ) :
    (Finset.univ.filter (fun e : PartialMatch n 1 =>
      subMatch e.val σ.val ∧ subMatch e.val τ.val)).card = partCount μ 1 := by
  let Eset := Finset.univ.filter (fun e : PartialMatch n 1 =>
    subMatch e.val σ.val ∧ subMatch e.val τ.val)
  let Fset := Finset.univ.filter (fun x : Fin (2 * n) => (σ.val * τ.val) x = x)
  have hFcard : Fset.card = 2 * partCount μ 1 := by
    have hcomp : Fset = (σ.val * τ.val).supportᶜ := by
      ext x
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Equiv.Perm.mem_support, not_not]
    rw [hcomp, Finset.card_compl, Fintype.card_fin, ← Equiv.Perm.sum_cycleType, h,
        doubleGe2, Multiset.sum_add]
    have hs := sum_filter_ge_two_add_partCount_one μ
    omega
  have hfib : Fset.card = ∑ e ∈ Eset, (Fset.filter (fun x : Fin (2 * n) =>
      edgeMatch x (σ.val x) (σ.ne_self x).symm = e)).card := by
    refine Finset.card_eq_sum_card_fiberwise fun x hx => ?_
    rw [Finset.mem_coe] at hx ⊢
    have hx' : σ.val (τ.val x) = x := (Finset.mem_filter.mp hx).2
    have hστ : τ.val x = σ.val x := by
      have := congrArg σ.val hx'; rwa [σ.apply_apply] at this
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨(subMatch_edgeMatch_iff _ σ).mpr rfl, (subMatch_edgeMatch_iff _ τ).mpr hστ⟩⟩
  have htwo : ∀ e ∈ Eset, (Fset.filter (fun x : Fin (2 * n) =>
      edgeMatch x (σ.val x) (σ.ne_self x).symm = e)).card = 2 := by
    intro e he
    simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨u, v, huv, rfl⟩ := e.eq_edgeMatch_of_one
    have hσu : σ.val u = v := (subMatch_edgeMatch_iff huv σ).mp he.1
    have hτu : τ.val u = v := (subMatch_edgeMatch_iff huv τ).mp he.2
    have huF : u ∈ Fset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change σ.val (τ.val u) = u; rw [hτu, ← hσu, σ.apply_apply]⟩
    have hvF : v ∈ Fset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hτv : τ.val v = u := by rw [← hτu, τ.apply_apply]
      change σ.val (τ.val v) = v; rw [hτv, hσu]⟩
    have hset : Fset.filter (fun x : Fin (2 * n) =>
        edgeMatch x (σ.val x) (σ.ne_self x).symm = edgeMatch u v huv) = {u, v} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨_, hx⟩
        have hsupp : ({x, σ.val x} : Finset (Fin (2 * n))) = {u, v} := by
          have := congrArg (fun E : PartialMatch n 1 => E.val.support) hx
          simpa [edgeMatch_val, Equiv.Perm.support_swap (σ.ne_self x).symm,
                 Equiv.Perm.support_swap huv] using this
        have hxmem : x ∈ ({u, v} : Finset (Fin (2 * n))) := hsupp ▸ by simp
        simpa using hxmem
      · rintro (rfl | rfl)
        · exact ⟨huF, by apply Subtype.ext; simp [edgeMatch_val, hσu]⟩
        · exact ⟨hvF, by apply Subtype.ext; simp [edgeMatch_val, ← hσu, σ.apply_apply, Equiv.swap_comm]⟩
    rw [hset, Finset.card_pair huv]
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, hFcard] at hfib
  change Eset.card = partCount μ 1
  omega

/-- Extending a partial matching `E : PartialMatch n r` by an edge `{u, v}` disjoint from `E.support`. -/
def extendMatch {n r : ℕ} (E : PartialMatch n r) {u v : Fin (2 * n)}
    (hu : u ∉ E.val.support) (hv : v ∉ E.val.support) (huv : u ≠ v) : PartialMatch n (r + 1) :=
  ⟨E.val * Equiv.swap u v, by
    have hdisj : Disjoint E.val (Equiv.swap u v) := by
      rw [Equiv.Perm.disjoint_iff_disjoint_support, Equiv.Perm.support_swap huv]
      rw [Finset.disjoint_right]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    constructor
    · rw [mul_assoc, ← mul_assoc (Equiv.swap u v), hdisj.commute.symm.eq, mul_assoc,
          Equiv.swap_mul_self, mul_one, E.prop.1]
    · rw [hdisj.card_support_mul, E.prop.2, Equiv.Perm.support_swap huv, Finset.card_pair huv]
      omega⟩

lemma subMatch_extendMatch_iff {n r : ℕ} (E : PartialMatch n r) {u v : Fin (2 * n)}
    (hu : u ∉ E.val.support) (hv : v ∉ E.val.support) (huv : u ≠ v) (σ : PM n) :
    subMatch (extendMatch E hu hv huv).val σ.val ↔ subMatch E.val σ.val ∧ σ.val u = v := by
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
  · rintro ⟨hE, hσu⟩ x hx
    rw [hsupp, Finset.mem_union] at hx
    rcases hx with hxE | hxuv
    · have hx_ne : x ≠ u ∧ x ≠ v := ⟨fun h1 => hu (h1 ▸ hxE), fun h1 => hv (h1 ▸ hxE)⟩
      simpa [extendMatch, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx_ne.1 hx_ne.2] using hE x hxE
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxuv
      rcases hxuv with hx1 | hx2
      · subst x
        have hEv : E.val v = v := Equiv.Perm.notMem_support.mp hv
        simpa [extendMatch, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hEv] using hσu
      · subst x
        have hEu : E.val u = u := Equiv.Perm.notMem_support.mp hu
        have hσv : σ.val v = u := by rw [← hσu, σ.apply_apply]
        simpa [extendMatch, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hEu] using hσv

/-- Monotonicity of the star filtration: `W_{\le r}^{(n)} \le W_{\le r+1}^{(n)}` for `r + 1 ≤ n`. -/
theorem W_le_step {n r : ℕ} (hr : r + 1 ≤ n) : W_le n r ≤ W_le n (r + 1) := by
  rw [W_le, Submodule.span_le]
  rintro _ ⟨E, rfl⟩
  have hcompl_ne : (E.val.supportᶜ : Finset (Fin (2 * n))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hc := congrArg Finset.card h
    rw [Finset.card_compl, Fintype.card_fin, E.prop.2, Finset.card_empty] at hc
    omega
  obtain ⟨u, hu⟩ := hcompl_ne
  rw [Finset.mem_compl] at hu
  let targets := (Finset.univ : Finset (Fin (2 * n))).filter (fun v => v ∉ E.val.support ∧ u ≠ v)
  have hsum : indB E = ∑ v ∈ targets.attach,
      indB (extendMatch E hu (Finset.mem_filter.mp v.prop).2.1 (Finset.mem_filter.mp v.prop).2.2) := by
    ext σ
    rw [pmVec_sum_apply]
    by_cases hE : subMatch E.val σ.val
    · have hσu_not : σ.val u ∉ E.val.support := by
        intro hmem
        have h1 := E.apply_mem_support hmem
        have h2 := hE (σ.val u) hmem
        rw [σ.apply_apply] at h2
        exact hu (h2 ▸ h1)
      have hσu_mem : σ.val u ∈ targets :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hσu_not, (σ.ne_self u).symm⟩⟩
      rw [indB_apply, ite_eq_left_iff.mpr (fun h => absurd hE h)]
      rw [Finset.sum_eq_single ⟨σ.val u, hσu_mem⟩]
      · simp [subMatch_extendMatch_iff, hE]
      · intro v _ hv
        have hv_ne : σ.val u ≠ v.val := fun heq => hv (Subtype.ext heq.symm)
        simp [subMatch_extendMatch_iff, hv_ne]
      · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
    · rw [indB_apply, ite_eq_right_iff.mpr (fun h => absurd h hE)]
      symm
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [subMatch_extendMatch_iff, hE]
  change indB E ∈ W_le n (r + 1)
  rw [hsum]
  exact Submodule.sum_mem _ fun v _ => Submodule.subset_span ⟨_, rfl⟩

theorem W_le_mono {n r s : ℕ} (hrs : r ≤ s) (hsn : s ≤ n) : W_le n r ≤ W_le n s := by
  induction hrs with
  | refl => exact le_rfl
  | @step m hm ih => exact (ih (by omega)).trans (W_le_step hsn)

theorem W_ge_anti {n r s : ℕ} (hrs : r ≤ s) (hsn : s ≤ n + 1) : W_ge n s ≤ W_ge n r := by
  cases r with
  | zero => exact le_top
  | succ r =>
    cases s with
    | zero => omega
    | succ s =>
      exact Submodule.orthogonal_le (W_le_mono (by omega) (by omega))

/-- `W_{\le n-1}^{(n)} = ⊤` for `n ≥ 1`, because an `(n-1)`-matching uniquely determines the `n`-th edge. -/
theorem W_le_top {n : ℕ} (hn : 1 ≤ n) : W_le n (n - 1) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hf : f = ∑ σ : PM n, f σ • singlePM σ := by
    ext τ
    rw [pmVec_sum_apply]
    rw [Finset.sum_eq_single τ]
    · simp
    · intro σ _ hσ; simp [hσ.symm]
    · intro h; exact absurd (Finset.mem_univ τ) h
  rw [hf]
  refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ?_
  let z : Fin (2 * n) := ⟨0, by omega⟩
  let E : PartialMatch n (n - 1) :=
    ⟨σ.val * Equiv.swap z (σ.val z), by
      have hz_ne : z ≠ σ.val z := (σ.ne_self z).symm
      constructor
      · apply Equiv.Perm.ext; intro x
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
        by_cases h1 : x = z
        · subst h1; simp [Equiv.swap_apply_left]
        · by_cases h2 : x = σ.val z
          · subst h2; simp [Equiv.swap_apply_right]
          · have h3 : σ.val x ≠ z := fun h => h2 (by rw [← h, σ.apply_apply])
            have h4 : σ.val x ≠ σ.val z := fun h => h1 (σ.val.injective h)
            simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
      · have hsupp : (σ.val * Equiv.swap z (σ.val z)).support = ({z, σ.val z} : Finset (Fin (2 * n)))ᶜ := by
          ext x
          simp only [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, Finset.mem_compl,
            Finset.mem_insert, Finset.mem_singleton, not_or]
          by_cases h1 : x = z
          · subst h1; simp
          · by_cases h2 : x = σ.val z
            · subst h2; simp
            · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, σ.ne_self x, h1, h2]
        rw [hsupp, Finset.card_compl, Fintype.card_fin, Finset.card_pair hz_ne]; omega⟩
  have hsingle : singlePM σ = indB E := by
    have hEσ : subMatch E.val σ.val := by
      intro x hx
      have hx' : x ≠ z ∧ x ≠ σ.val z := by
        constructor <;> intro h <;> subst h
        · exact Equiv.Perm.mem_support.mp hx (by simp [E, Equiv.Perm.mul_apply])
        · exact Equiv.Perm.mem_support.mp hx (by simp [E, Equiv.Perm.mul_apply])
      simp [E, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx'.1 hx'.2]
    have hcard1 : (starPM E).card = 1 := by
      rw [card_starPM E (by omega)]; have : n - (n - 1) = 1 := by omega
      rw [this]; rfl
    obtain ⟨τ0, hτ0⟩ := Finset.card_eq_one.mp hcard1
    have hσ_eq : σ = τ0 := Finset.mem_singleton.mp (hτ0 ▸ mem_starPM.mpr hEσ)
    ext τ
    rw [singlePM_apply, indB_apply]
    have hiff : τ = σ ↔ subMatch E.val τ.val := by
      rw [← mem_starPM, hτ0, Finset.mem_singleton, hσ_eq]
    by_cases h : τ = σ
    · subst τ
      simp only [hEσ, ↓reduceIte]
    · simp only [h, mt hiff.mpr h, ↓reduceIte]
  rw [hsingle]
  exact Submodule.subset_span ⟨E, rfl⟩

/-! ### 4. Lemma `L0`: Canonical `W_1` Eigenspace, `S_{2n}`-Invariance, and `dim W_1 = n(2n - 3)` -/

/-- Normalized `W_1` eigenvalue `ω^{[n-1, 1]}(μ) = ((2n - 1) r_1(μ) - n) / (2n(n - 1))`. -/
def omegaW1 (n : ℕ) (μ : Nat.Partition n) : ℝ :=
  ((2 * (n : ℝ) - 1) * (partCount μ 1 : ℝ) - (n : ℝ)) / (2 * (n : ℝ) * ((n : ℝ) - 1))

/-- **`Lemma L0` (Action on star indicators `1_{B_e}`):**
    For every `n ≥ 2`, `μ ⊢ n`, and edge `e ∈ M_1`:
    `A_μ 1_{B_e} = (v_μ * ω^{[n-1,1]}(μ)) • 1_{B_e} + ((n - r_1(μ)) / (2n(n-1)) * v_μ) • 1`. -/
theorem L0_A_op_indB {n : ℕ} (hn : 2 ≤ n) (μ : Nat.Partition n) (e : PartialMatch n 1) :
    A_op μ (indB e) =
      ((valency n μ : ℝ) * omegaW1 n μ) • indB e +
      (((n : ℝ) - (partCount μ 1 : ℝ)) / (2 * (n : ℝ) * ((n : ℝ) - 1)) * (valency n μ : ℝ)) • onesPM n := by
  let c (σ : PM n) : ℕ := (Finset.univ.filter (fun τ : PM n => pmRel μ σ τ ∧ subMatch e.val τ.val)).card
  have hc_eval : ∀ σ : PM n, A_op μ (indB e) σ = (c σ : ℝ) := by
    intro σ
    rw [A_op_apply]
    have hsum : ∑ τ : PM n, (if pmRel μ σ τ then indB e τ else 0) =
        ∑ τ : PM n, if pmRel μ σ τ ∧ subMatch e.val τ.val then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [indB_apply]
      by_cases h1 : pmRel μ σ τ <;> by_cases h2 : subMatch e.val τ.val <;> simp [h1, h2]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc_const_in : ∀ σ₁ σ₂ : PM n, subMatch e.val σ₁.val → subMatch e.val σ₂.val → c σ₁ = c σ₂ := by
    intro σ₁ σ₂ h1 h2
    obtain ⟨g, hge, hgσ⟩ := exists_stab_edge_conjPM_in e h1 h2
    refine Finset.card_bij (fun τ _ => conjPM g τ) ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      refine ⟨by rw [← hgσ, pmRel_conj]; exact hτ.1, ?_⟩
      rw [← hge, conjPartial_val, conjPM_val, subMatch_conj]; exact hτ.2
    · intro τ₁ _ τ₂ _ h; exact (conjPM g).injective h
    · intro τ hτ
      refine ⟨conjPM g⁻¹ τ, ?_, by simp [← conjPM_mul]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      refine ⟨by
        have h' := (pmRel_conj μ g⁻¹ σ₂ τ).mpr hτ.1
        rw [← hgσ, ← conjPM_mul, inv_mul_cancel, conjPM_one] at h'; exact h', ?_⟩
      have hge' : conjPartial g⁻¹ e = e := by
        have := congrArg (conjPartial g⁻¹) hge
        apply Subtype.ext; apply Equiv.Perm.ext; intro x
        simpa [conjPartial_val, mul_assoc] using congrArg (fun E : PartialMatch n 1 => E.val x) this.symm
      rw [← hge', conjPartial_val, conjPM_val, subMatch_conj]; exact hτ.2
  have hc_const_out : ∀ σ₁ σ₂ : PM n, ¬ subMatch e.val σ₁.val → ¬ subMatch e.val σ₂.val → c σ₁ = c σ₂ := by
    intro σ₁ σ₂ h1 h2
    obtain ⟨g, hge, hgσ⟩ := exists_stab_edge_conjPM_out e h1 h2
    refine Finset.card_bij (fun τ _ => conjPM g τ) ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      refine ⟨by rw [← hgσ, pmRel_conj]; exact hτ.1, ?_⟩
      rw [← hge, conjPartial_val, conjPM_val, subMatch_conj]; exact hτ.2
    · intro τ₁ _ τ₂ _ h; exact (conjPM g).injective h
    · intro τ hτ
      refine ⟨conjPM g⁻¹ τ, ?_, by simp [← conjPM_mul]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      refine ⟨by
        have h' := (pmRel_conj μ g⁻¹ σ₂ τ).mpr hτ.1
        rw [← hgσ, ← conjPM_mul, inv_mul_cancel, conjPM_one] at h'; exact h', ?_⟩
      have hge' : conjPartial g⁻¹ e = e := by
        have := congrArg (conjPartial g⁻¹) hge
        apply Subtype.ext; apply Equiv.Perm.ext; intro x
        simpa [conjPartial_val, mul_assoc] using congrArg (fun E : PartialMatch n 1 => E.val x) this.symm
      rw [← hge', conjPartial_val, conjPM_val, subMatch_conj]; exact hτ.2
  -- Witness σ_in ∈ starPM e and σ_out ∉ starPM e
  have hstar_pos : 0 < (starPM e).card := by rw [card_starPM e (by omega)]; exact oddDoubleFact_pos _
  obtain ⟨σ_in, hσ_in⟩ := Finset.card_pos.mp hstar_pos
  rw [mem_starPM] at hσ_in
  have hPM_eq : Fintype.card (PM n) = (2 * n - 1) * (starPM e).card := by
    rw [card_PM, card_starPM e (by omega)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have h2 : k + 1 - 1 = k := by omega
    rw [h1, h2, oddDoubleFact]
  have hout_pos : 0 < (starPM e)ᶜ.card := by
    rw [Finset.card_compl, hPM_eq]
    have h2 : 2 * (starPM e).card ≤ (2 * n - 1) * (starPM e).card :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨σ_out, hσ_out⟩ := Finset.card_pos.mp hout_pos
  rw [Finset.mem_compl, mem_starPM] at hσ_out
  let a₁ : ℕ := c σ_in
  let a₀ : ℕ := c σ_out
  -- Equation 1: n * a₁ = r_1(μ) * valency n μ via double counting (e', σ, τ)
  have h_eq1 : n * a₁ = partCount μ 1 * valency n μ := by
    have hsame_e : ∀ e' : PartialMatch n 1,
        ∑ σ ∈ starPM e', (Finset.univ.filter (fun τ : PM n => pmRel μ σ τ ∧ subMatch e'.val τ.val)).card =
          (starPM e).card * a₁ := by
      intro e'
      obtain ⟨g, rfl⟩ := exists_conjPartial_one_eq e e'
      have hbij : ∑ σ ∈ starPM (conjPartial g e),
            (Finset.univ.filter (fun τ : PM n => pmRel μ σ τ ∧ subMatch (conjPartial g e).val τ.val)).card =
          ∑ σ ∈ starPM e, c σ := by
        refine Finset.sum_bij (fun σ _ => conjPM g⁻¹ σ) ?_ ?_ ?_ ?_
        · intro σ hσ
          rw [mem_starPM] at hσ ⊢
          rw [conjPM_val, ← subMatch_conj g e.val (g⁻¹ * σ.val * (g⁻¹)⁻¹)]
          have h1 : g * (g⁻¹ * σ.val * (g⁻¹)⁻¹) * g⁻¹ = σ.val := by group
          rw [h1]; exact hσ
        · intro σ₁ _ σ₂ _ h; exact (conjPM g⁻¹).injective h
        · intro σ hσ
          refine ⟨conjPM g σ, ?_, by simp [← conjPM_mul]⟩
          rw [mem_starPM] at hσ ⊢
          rw [conjPartial_val, conjPM_val, subMatch_conj]; exact hσ
        · intro σ _
          refine Finset.card_bij (fun τ _ => conjPM g⁻¹ τ) ?_ ?_ ?_
          · intro τ hτ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
            refine ⟨(pmRel_conj μ g⁻¹ σ τ).mpr hτ.1, ?_⟩
            rw [conjPM_val, ← subMatch_conj g e.val (g⁻¹ * τ.val * (g⁻¹)⁻¹)]
            have h1 : g * (g⁻¹ * τ.val * (g⁻¹)⁻¹) * g⁻¹ = τ.val := by group
            rw [h1]; exact hτ.2
          · intro τ₁ _ τ₂ _ h; exact (conjPM g⁻¹).injective h
          · intro τ hτ
            refine ⟨conjPM g τ, ?_, by simp [← conjPM_mul]⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
            refine ⟨by
              have := (pmRel_conj μ g (conjPM g⁻¹ σ) τ).mpr hτ.1
              simpa [← conjPM_mul] using this, ?_⟩
            rw [conjPartial_val, conjPM_val, subMatch_conj]; exact hτ.2
      rw [hbij]
      rw [Finset.sum_congr rfl fun σ hσ => hc_const_in σ σ_in (mem_starPM.mp hσ) hσ_in,
          Finset.sum_const, smul_eq_mul]
    have hlhs : ∑ e' : PartialMatch n 1, ∑ σ ∈ starPM e',
          (Finset.univ.filter (fun τ : PM n => pmRel μ σ τ ∧ subMatch e'.val τ.val)).card =
        Fintype.card (PM n) * (n * a₁) := by
      simp_rw [hsame_e, Finset.sum_const, Finset.card_univ, smul_eq_mul,
               card_PartialMatch_one, hPM_eq]
      ring
    have hrhs : ∑ e' : PartialMatch n 1, ∑ σ ∈ starPM e',
          (Finset.univ.filter (fun τ : PM n => pmRel μ σ τ ∧ subMatch e'.val τ.val)).card =
        Fintype.card (PM n) * (partCount μ 1 * valency n μ) := by
      have h1 : ∑ e' : PartialMatch n 1, ∑ σ ∈ starPM e',
            (Finset.univ.filter (fun τ : PM n => pmRel μ σ τ ∧ subMatch e'.val τ.val)).card =
          ∑ σ : PM n, ∑ τ : PM n, if pmRel μ σ τ then
            (Finset.univ.filter (fun e' : PartialMatch n 1 =>
              subMatch e'.val σ.val ∧ subMatch e'.val τ.val)).card else 0 := by
        simp_rw [starPM, Finset.sum_filter, Finset.card_filter]
        calc
          ∑ e' : PartialMatch n 1, ∑ σ : PM n, (if subMatch e'.val σ.val then
              ∑ τ : PM n, if pmRel μ σ τ ∧ subMatch e'.val τ.val then 1 else 0 else 0)
            = ∑ e' : PartialMatch n 1, ∑ σ : PM n, ∑ τ : PM n,
                if pmRel μ σ τ ∧ subMatch e'.val σ.val ∧ subMatch e'.val τ.val then 1 else 0 := by
              refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun σ _ => ?_
              by_cases h : subMatch e'.val σ.val
              · simp [h]
              · simp [h]
          _ = ∑ σ : PM n, ∑ τ : PM n, ∑ e' : PartialMatch n 1,
                if pmRel μ σ τ ∧ subMatch e'.val σ.val ∧ subMatch e'.val τ.val then 1 else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
              by_cases h : pmRel μ σ τ
              · simp [h]
              · simp [h]
      rw [h1]
      have h2 : ∀ σ : PM n, ∑ τ : PM n, (if pmRel μ σ τ then
            (Finset.univ.filter (fun e' : PartialMatch n 1 =>
              subMatch e'.val σ.val ∧ subMatch e'.val τ.val)).card else 0) =
          partCount μ 1 * valency n μ := by
        intro σ
        rw [← Finset.sum_filter]
        rw [Finset.sum_congr rfl fun τ hτ => card_shared_edges μ (Finset.mem_filter.mp hτ).2]
        rw [Finset.sum_const, smul_eq_mul, card_filter_pmRel, mul_comm]
      simp_rw [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hpos : 0 < Fintype.card (PM n) := card_PM_pos n
    exact Nat.eq_of_mul_eq_mul_left hpos (hlhs.symm.trans hrhs)
  -- Equation 2: a₁ + (2n - 2) * a₀ = valency n μ via summing c σ over all σ : PM n
  have h_eq2 : a₁ + (2 * n - 2) * a₀ = valency n μ := by
    have hsum1 : ∑ σ : PM n, c σ = (starPM e).card * (a₁ + (2 * n - 2) * a₀) := by
      rw [← Finset.sum_add_sum_compl (starPM e)]
      rw [Finset.sum_congr rfl fun σ hσ => hc_const_in σ σ_in (mem_starPM.mp hσ) hσ_in]
      rw [Finset.sum_congr rfl fun σ hσ => hc_const_out σ σ_out (by
        rw [Finset.mem_compl, mem_starPM] at hσ; exact hσ) hσ_out]
      rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, Finset.card_compl, hPM_eq]
      have hsub : (2 * n - 1) * (starPM e).card - (starPM e).card = (2 * n - 2) * (starPM e).card := by
        have : 2 * n - 1 = (2 * n - 2) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
      rw [hsub]; ring
    have hsum2 : ∑ σ : PM n, c σ = (starPM e).card * valency n μ := by
      simp_rw [c, Finset.card_filter]
      rw [Finset.sum_comm]
      have h3 : ∀ τ : PM n, ∑ σ : PM n, (if pmRel μ σ τ ∧ subMatch e.val τ.val then 1 else 0) =
          if subMatch e.val τ.val then valency n μ else 0 := by
        intro τ
        by_cases hτ : subMatch e.val τ.val
        · simp only [hτ, and_true, ↓reduceIte]
          rw [← Finset.card_filter]
          have hsym : Finset.univ.filter (fun σ : PM n => pmRel μ σ τ) =
              Finset.univ.filter (fun σ : PM n => pmRel μ τ σ) := by
            ext σ; simp [pmRel_symm]
          rw [hsym, card_filter_pmRel]
        · simp [hτ]
      simp_rw [h3, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rfl
    exact Nat.eq_of_mul_eq_mul_left hstar_pos (hsum1.symm.trans hsum2)
  -- Convert exact natural equations to real formulas
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have ha1_real : (a₁ : ℝ) = (partCount μ 1 : ℝ) / (n : ℝ) * (valency n μ : ℝ) := by
    have h1 : (n : ℝ) * (a₁ : ℝ) = (partCount μ 1 : ℝ) * (valency n μ : ℝ) := by exact_mod_cast h_eq1
    field_simp [hn0]; linarith
  have ha0_real : (a₀ : ℝ) = ((n : ℝ) - (partCount μ 1 : ℝ)) / (2 * (n : ℝ) * ((n : ℝ) - 1)) * (valency n μ : ℝ) := by
    have h2 : (a₁ : ℝ) + (2 * (n : ℝ) - 2) * (a₀ : ℝ) = (valency n μ : ℝ) := by
      have hcast : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h2' : (a₁ : ℝ) + ((2 * n - 2 : ℕ) : ℝ) * (a₀ : ℝ) = (valency n μ : ℝ) := by exact_mod_cast h_eq2
      rw [hcast] at h2'
      exact h2'
    rw [ha1_real] at h2
    field_simp [hn0, hn1] at h2 ⊢
    nlinarith
  ext σ
  rw [hc_eval σ, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, indB_apply, onesPM_apply,
      smul_eq_mul, smul_eq_mul]
  by_cases hσ : subMatch e.val σ.val
  · rw [hc_const_in σ σ_in hσ hσ_in]
    change (a₁ : ℝ) = _
    simp only [hσ, ↓reduceIte, mul_one]
    rw [ha1_real, omegaW1]
    field_simp [hn0, hn1]
    ring
  · rw [hc_const_out σ σ_out hσ hσ_out]
    change (a₀ : ℝ) = _
    simp only [hσ, ↓reduceIte, mul_zero, zero_add, mul_one]
    exact ha0_real

/-- **`Lemma L0` (Scalar action on `W_1`):** `A_μ` acts on `W_layer n 1` as `v_μ * ω^{[n-1, 1]}(μ)`. -/
theorem L0_A_op_W1 {n : ℕ} (hn : 2 ≤ n) (μ : Nat.Partition n) {f : PMVec n}
    (hf : f ∈ W_layer n 1) :
    A_op μ f = ((valency n μ : ℝ) * omegaW1 n μ) • f := by
  have hf_le : f ∈ W_le n 1 := hf.1
  have hf_orth : f ∈ (W_le n 0)ᗮ := hf.2
  have hf_ones : inner ℝ (onesPM n) f = 0 :=
    hf_orth (onesPM n) (by rw [W_le_zero_eq_span_ones]; exact Submodule.subset_span rfl)
  have hmaps : A_op μ f ∈ W_le n 1 := by
    refine Submodule.span_induction (p := fun x _ => A_op μ x ∈ W_le n 1) ?_ ?_ ?_ ?_ hf_le
    · rintro _ ⟨e, rfl⟩
      rw [L0_A_op_indB hn μ e]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)) ?_
      exact Submodule.smul_mem _ _ (W_le_step (r := 0) (by omega)
        (by rw [W_le_zero_eq_span_ones]; exact Submodule.subset_span rfl))
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
  let diff := A_op μ f - ((valency n μ : ℝ) * omegaW1 n μ) • f
  have hdiff_mem : diff ∈ W_le n 1 := Submodule.sub_mem _ hmaps (Submodule.smul_mem _ _ hf_le)
  have hdiff_orth : diff ∈ (W_le n 1)ᗮ := by
    rw [W_le, Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction (p := fun x _ => inner ℝ x diff = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨e, rfl⟩
      simp only [diff, inner_sub_right, inner_smul_right]
      rw [← A_op_isSymmetric μ (indB e) f, L0_A_op_indB hn μ e,
          inner_add_left, inner_smul_left, inner_smul_left, hf_ones]
      simp
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
  have hzero : diff = 0 := by
    have h0 := hdiff_orth diff hdiff_mem
    exact inner_self_eq_zero.mp h0
  exact sub_eq_zero.mp hzero

/-- **`Lemma L0` (Non-triviality of `W_1`):** `W_layer n 1 ≠ ⊥` for all `n ≥ 2`. -/
theorem L0_W1_ne_bot {n : ℕ} (hn : 2 ≤ n) : W_layer n 1 ≠ ⊥ := by
  let v0 : Fin (2 * n) := ⟨0, by omega⟩
  let v1 : Fin (2 * n) := ⟨1, by omega⟩
  let v2 : Fin (2 * n) := ⟨2, by omega⟩
  have h01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
  have h02 : v0 ≠ v2 := by intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
  let e1 := edgeMatch v0 v1 h01
  let e2 := edgeMatch v0 v2 h02
  let w : PMVec n := indB e1 - indB e2
  have hw_mem : w ∈ W_layer n 1 := by
    refine ⟨Submodule.sub_mem _ (Submodule.subset_span ⟨e1, rfl⟩) (Submodule.subset_span ⟨e2, rfl⟩), ?_⟩
    change w ∈ (W_le n 0)ᗮ
    rw [W_le_zero_eq_span_ones, Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [inner_sub_right, inner_onesPM, inner_onesPM]
    have hsum : ∀ e : PartialMatch n 1, ∑ σ : PM n, indB e σ = ((starPM e).card : ℝ) := fun e => by
      simp_rw [indB_apply]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    rw [hsum e1, hsum e2, card_starPM e1 (by omega), card_starPM e2 (by omega), sub_self]
  have hw_ne : w ≠ 0 := by
    have hstar : 0 < (starPM e1).card := by rw [card_starPM e1 (by omega)]; exact oddDoubleFact_pos _
    obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hstar
    rw [mem_starPM] at hσ
    have hσ1 : σ.val v0 = v1 := (subMatch_edgeMatch_iff h01 σ).mp hσ
    have hσ2 : ¬ subMatch e2.val σ.val := by
      rw [subMatch_edgeMatch_iff h02 σ, hσ1]
      intro h; have := congrArg Fin.val h; dsimp [v1, v2] at this; omega
    intro h0
    have hev := congrArg (fun f : PMVec n => f σ) h0
    simp only [w, PiLp.sub_apply, indB_apply, PiLp.zero_apply, hσ, hσ2, ↓reduceIte, sub_zero] at hev
    norm_num at hev
  intro hbot
  rw [hbot, Submodule.mem_bot] at hw_mem
  exact hw_ne hw_mem

/-- **`Lemma L0` (Exact dimension of `W_1`):** `Module.finrank ℝ (W_layer n 1) = n * (2 * n - 3)`
    for all `n ≥ 2`. -/
theorem L0_finrank_W1 {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℝ (W_layer n 1) = n * (2 * n - 3) := by
  let T : (PartialMatch n 1 → ℝ) →ₗ[ℝ] PMVec n :=
    { toFun := fun c => ∑ e : PartialMatch n 1, c e • indB e
      map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hrange : LinearMap.range T = W_le n 1 := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
    · rw [W_le, Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      refine ⟨Pi.single (M := fun _ => ℝ) e (1 : ℝ), ?_⟩
      change ∑ e' : PartialMatch n 1, Pi.single (M := fun _ => ℝ) e (1 : ℝ) e' • indB e' = indB e
      rw [Finset.sum_eq_single e]
      · simp
      · intro e' _ he'; simp [Pi.single_eq_of_ne he']
      · intro h; exact absurd (Finset.mem_univ e) h
  let sumLin : (Fin (2 * n) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ψ => ∑ v : Fin (2 * n), ψ v
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun _ _ => by simp [Finset.mul_sum] }
  let Z : Submodule ℝ (Fin (2 * n) → ℝ) := LinearMap.ker sumLin
  have hZ_dim : Module.finrank ℝ Z = 2 * n - 1 := by
    have hsurj : LinearMap.range sumLin = ⊤ := by
      rw [eq_top_iff]; intro r _
      let z0 : Fin (2 * n) := ⟨0, by omega⟩
      refine ⟨Pi.single (M := fun _ => ℝ) z0 r, ?_⟩
      change ∑ v : Fin (2 * n), Pi.single (M := fun _ => ℝ) z0 r v = r
      rw [Finset.sum_eq_single z0]
      · simp
      · intro v _ hv; simp [Pi.single_eq_of_ne hv]
      · intro h; exact absurd (Finset.mem_univ z0) h
    have hrn := LinearMap.finrank_range_add_finrank_ker sumLin
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun ℝ] at hrn
    change Module.finrank ℝ (LinearMap.ker sumLin) = 2 * n - 1
    omega
  have hpair_eval : ∀ (ψ : Fin (2 * n) → ℝ) (u v : Fin (2 * n)) (h : u ≠ v),
      ∑ x ∈ (edgeMatch u v h).val.support, ψ x = ψ u + ψ v := fun ψ u v h => by
    rw [edgeMatch_val, Equiv.Perm.support_swap h, Finset.sum_pair h]
  have hker_mem : ∀ ψ : Z, (fun e : PartialMatch n 1 => ∑ x ∈ e.val.support, ψ.val x) ∈ LinearMap.ker T := by
    intro ψ
    rw [LinearMap.mem_ker]
    ext σ
    change (∑ e : PartialMatch n 1, (∑ x ∈ e.val.support, ψ.val x) • indB e) σ = 0
    rw [pmVec_sum_apply]
    simp_rw [PiLp.smul_apply, smul_eq_mul, indB_apply, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hsum_eq : ∑ e ∈ Finset.univ.filter (fun e : PartialMatch n 1 => subMatch e.val σ.val),
        ∑ x ∈ e.val.support, ψ.val x = ∑ x : Fin (2 * n), ψ.val x := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨edgeMatch x (σ.val x) (σ.ne_self x).symm, (subMatch_edgeMatch_iff _ σ).mpr rfl, ?_⟩
        rw [edgeMatch_val, Equiv.Perm.support_swap (σ.ne_self x).symm]; simp
      · intro e₁ he₁ e₂ he₂ hne
        rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
        replace he₁ := he₁.2; replace he₂ := he₂.2
        change Disjoint e₁.val.support e₂.val.support
        rw [Finset.disjoint_left]; intro x hx1 hx2; apply hne
        obtain ⟨u₁, v₁, h₁, rfl⟩ := e₁.eq_edgeMatch_of_one
        obtain ⟨u₂, v₂, h₂, rfl⟩ := e₂.eq_edgeMatch_of_one
        rw [edgeMatch_val, Equiv.Perm.support_swap h₁] at hx1
        rw [edgeMatch_val, Equiv.Perm.support_swap h₂] at hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        have hσ1 : σ.val u₁ = v₁ := (subMatch_edgeMatch_iff h₁ σ).mp he₁
        have hσ2 : σ.val u₂ = v₂ := (subMatch_edgeMatch_iff h₂ σ).mp he₂
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · subst h; have hv : v₁ = v₂ := by rw [← hσ1, ← hσ2]
          subst hv; rfl
        · subst h; have hv : v₁ = u₂ := by rw [← hσ1, ← hσ2, σ.apply_apply]
          subst hv; exact edgeMatch_comm _ _ _
        · subst h; have hv : u₁ = v₂ := by rw [← hσ2, ← hσ1, σ.apply_apply]
          subst hv; exact edgeMatch_comm _ _ _
        · subst h
          have hv : u₁ = u₂ := by
            have := congrArg σ.val (hσ1.trans hσ2.symm)
            simpa [σ.apply_apply] using this
          subst hv; rfl
    rw [hsum_eq]
    exact LinearMap.mem_ker.mp ψ.prop
  let Φ : Z →ₗ[ℝ] LinearMap.ker T :=
    { toFun := fun ψ => ⟨fun e => ∑ x ∈ e.val.support, ψ.val x, hker_mem ψ⟩
      map_add' := fun ψ₁ ψ₂ => by
        apply Subtype.ext; ext e
        change ∑ x ∈ e.val.support, (ψ₁.val x + ψ₂.val x) =
          (∑ x ∈ e.val.support, ψ₁.val x) + ∑ x ∈ e.val.support, ψ₂.val x
        exact Finset.sum_add_distrib
      map_smul' := fun r ψ => by
        apply Subtype.ext; ext e
        change ∑ x ∈ e.val.support, r * ψ.val x = r * ∑ x ∈ e.val.support, ψ.val x
        rw [Finset.mul_sum] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro ψ hψ
    have hsum0 : ∀ u v : Fin (2 * n), u ≠ v → ψ.val u + ψ.val v = 0 := by
      intro u v huv
      have h := congrFun (congrArg Subtype.val hψ) (edgeMatch u v huv)
      change ∑ x ∈ (edgeMatch u v huv).val.support, ψ.val x = 0 at h
      rwa [hpair_eval] at h
    apply Subtype.ext; ext a
    let i0 : Fin (2 * n) := ⟨0, by omega⟩
    let i1 : Fin (2 * n) := ⟨1, by omega⟩
    let i2 : Fin (2 * n) := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
    have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
    have h3 : ∃ b c : Fin (2 * n), a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      by_cases h0 : a = i0
      · exact ⟨i1, i2, h0 ▸ h01, h0 ▸ h02, h12⟩
      · by_cases h1 : a = i1
        · exact ⟨i0, i2, h1 ▸ h01.symm, h1 ▸ h12, h02⟩
        · exact ⟨i0, i1, h0, h1, h01⟩
    obtain ⟨b, c, hab, hac, hbc⟩ := h3
    have h1 := hsum0 a b hab; have h2 := hsum0 a c hac; have h3' := hsum0 b c hbc
    change ψ.val a = 0
    linarith
  -- Surjectivity via star averaging: C = 0 and (2n-2) c{u,v} = d(u) + d(v)
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨c, hc⟩
    rw [LinearMap.mem_ker] at hc
    have hT0 : ∀ σ : PM n, ∑ e : PartialMatch n 1, (if subMatch e.val σ.val then c e else 0) = 0 := by
      intro σ
      have h := congrArg (fun f : PMVec n => f σ) hc
      change (∑ e : PartialMatch n 1, c e • indB e) σ = 0 at h
      rw [pmVec_sum_apply] at h
      simpa [indB_apply, mul_ite] using h
    have hC0 : ∑ e : PartialMatch n 1, c e = 0 := by
      have htot : ∑ σ : PM n, ∑ e : PartialMatch n 1, (if subMatch e.val σ.val then c e else 0) = 0 :=
        Finset.sum_eq_zero fun σ _ => hT0 σ
      rw [Finset.sum_comm] at htot
      have hterm : ∀ e : PartialMatch n 1,
          ∑ σ : PM n, (if subMatch e.val σ.val then c e else 0) = (oddDoubleFact (n - 1) : ℝ) * c e := by
        intro e
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        change ((starPM e).card : ℝ) * c e = _
        rw [card_starPM e (by omega)]
      simp_rw [hterm, ← Finset.mul_sum] at htot
      have hpos : (oddDoubleFact (n - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (oddDoubleFact_pos _))
      exact (mul_eq_zero.mp htot).resolve_left hpos
    let d : Fin (2 * n) → ℝ := fun x =>
      ∑ e : PartialMatch n 1, if x ∈ e.val.support then c e else 0
    have hd_sum : ∑ x : Fin (2 * n), d x = 0 := by
      simp_rw [d]
      rw [Finset.sum_comm]
      have h2 : ∀ e : PartialMatch n 1,
          ∑ x : Fin (2 * n), (if x ∈ e.val.support then c e else 0) = 2 * c e := fun e => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hf : Finset.univ.filter (fun x : Fin (2 * n) => x ∈ e.val.support) = e.val.support := by
          ext x; simp
        rw [hf, e.prop.2]; push_cast; ring
      simp_rw [h2, ← Finset.mul_sum, hC0, mul_zero]
    have hstar_id : ∀ (u v : Fin (2 * n)) (huv : u ≠ v),
        (2 * (n : ℝ) - 2) * c (edgeMatch u v huv) = d u + d v := by
      intro u v huv
      let e0 := edgeMatch u v huv
      have hsum_star : ∑ σ ∈ starPM e0, ∑ e : PartialMatch n 1, (if subMatch e.val σ.val then c e else 0) = 0 :=
        Finset.sum_eq_zero fun σ _ => hT0 σ
      rw [Finset.sum_comm] at hsum_star
      have hterm : ∀ e : PartialMatch n 1,
          ∑ σ ∈ starPM e0, (if subMatch e.val σ.val then c e else 0) =
            if e = e0 then (oddDoubleFact (n - 1) : ℝ) * c e
            else if Disjoint e.val.support e0.val.support then (oddDoubleFact (n - 2) : ℝ) * c e
            else 0 := by
        intro e
        by_cases he : e = e0
        · subst he
          simp only [↓reduceIte]
          rw [Finset.sum_congr rfl fun σ hσ => ite_eq_left_iff.mpr fun h => absurd (mem_starPM.mp hσ) h]
          rw [Finset.sum_const, nsmul_eq_mul, card_starPM e0 (by omega)]
        · simp only [he, ↓reduceIte]
          by_cases hdisj : Disjoint e.val.support e0.val.support
          · simp only [hdisj, ↓reduceIte]
            obtain ⟨a, b, hab, rfl⟩ := e.eq_edgeMatch_of_one
            have ha_not : a ∉ e0.val.support :=
              Finset.disjoint_left.mp hdisj (by rw [edgeMatch_val, Equiv.Perm.support_swap hab]; simp)
            have hb_not : b ∉ e0.val.support :=
              Finset.disjoint_left.mp hdisj (by rw [edgeMatch_val, Equiv.Perm.support_swap hab]; simp)
            let E2 : PartialMatch n 2 := extendMatch e0 ha_not hb_not hab
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hfilt : (starPM e0).filter (fun σ => subMatch (edgeMatch a b hab).val σ.val) = starPM E2 := by
              ext σ
              simp only [Finset.mem_filter, mem_starPM, E2, subMatch_extendMatch_iff,
                subMatch_edgeMatch_iff]
            rw [hfilt, card_starPM E2 (by omega)]
          · simp only [hdisj, ↓reduceIte]
            refine Finset.sum_eq_zero fun σ hσ => ?_
            have hnot : ¬ subMatch e.val σ.val := by
              intro hsub
              rw [Finset.not_disjoint_iff] at hdisj
              obtain ⟨x, hx1, hx2⟩ := hdisj
              have hσ1 : σ.val x = e.val x := hsub x hx1
              have hσ2 : σ.val x = e0.val x := (mem_starPM.mp hσ) x hx2
              apply he
              obtain ⟨a, b, hab, rfl⟩ := e.eq_edgeMatch_of_one
              rw [edgeMatch_val, Equiv.Perm.support_swap hab] at hx1
              rw [show e0.val.support = {u, v} by rw [edgeMatch_val, Equiv.Perm.support_swap huv]] at hx2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
              have heq_ex : (edgeMatch a b hab).val x = e0.val x := hσ1.symm.trans hσ2
              rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> subst h
              · simp [e0, edgeMatch_val] at heq_ex; subst heq_ex; rfl
              · simp [e0, edgeMatch_val] at heq_ex; subst heq_ex; exact edgeMatch_comm _ _ _
              · simp [e0, edgeMatch_val] at heq_ex; subst heq_ex; exact edgeMatch_comm _ _ _
              · simp [e0, edgeMatch_val] at heq_ex; subst heq_ex; rfl
            simp [hnot]
      simp_rw [hterm] at hsum_star
      have hodd : oddDoubleFact (n - 1) = (2 * n - 3) * oddDoubleFact (n - 2) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        have h1 : k + 2 - 1 = k + 1 := by omega
        have h2 : k + 2 - 2 = k := by omega
        have h3 : 2 * (k + 2) - 3 = 2 * k + 1 := by omega
        rw [h1, h2, h3, oddDoubleFact]
      have hdisj_sum : ∑ e : PartialMatch n 1,
          (if Disjoint e.val.support e0.val.support then c e else 0) = c e0 - d u - d v := by
        have hpart : ∀ e : PartialMatch n 1,
            (if Disjoint e.val.support e0.val.support then c e else 0) +
            (if u ∈ e.val.support then c e else 0) +
            (if v ∈ e.val.support then c e else 0) =
            c e + if e = e0 then c e else 0 := by
          intro e
          have he0_supp : e0.val.support = {u, v} := by rw [edgeMatch_val, Equiv.Perm.support_swap huv]
          have hdisj_iff : Disjoint e.val.support e0.val.support ↔ u ∉ e.val.support ∧ v ∉ e.val.support := by
            rw [he0_supp, Finset.disjoint_right]
            constructor
            · intro h; exact ⟨h (by simp), h (by simp)⟩
            · rintro ⟨hu, hv⟩ x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
          have heq_iff : e = e0 ↔ u ∈ e.val.support ∧ v ∈ e.val.support := by
            constructor
            · rintro rfl; rw [he0_supp]; simp
            · rintro ⟨hu, hv⟩
              obtain ⟨a, b, hab, rfl⟩ := e.eq_edgeMatch_of_one
              rw [edgeMatch_val, Equiv.Perm.support_swap hab] at hu hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
              rcases hu with rfl | rfl <;> rcases hv with h | h
              · exact absurd h huv.symm
              · subst h; rfl
              · subst h; exact edgeMatch_comm _ _ _
              · exact absurd h huv.symm
          by_cases hu : u ∈ e.val.support <;> by_cases hv : v ∈ e.val.support
          · have h1 : ¬ Disjoint e.val.support e0.val.support := by rw [hdisj_iff]; tauto
            have h2 : e = e0 := heq_iff.mpr ⟨hu, hv⟩
            simp only [hu, hv, h1, ↓reduceIte, zero_add]
            simp only [h2, ↓reduceIte]
          · have h1 : ¬ Disjoint e.val.support e0.val.support := by rw [hdisj_iff]; tauto
            have h2 : e ≠ e0 := fun h => hv (heq_iff.mp h).2
            simp only [hu, hv, h1, h2, ↓reduceIte, zero_add, add_zero]
          · have h1 : ¬ Disjoint e.val.support e0.val.support := by rw [hdisj_iff]; tauto
            have h2 : e ≠ e0 := fun h => hu (heq_iff.mp h).1
            simp only [hu, hv, h1, h2, ↓reduceIte, zero_add, add_zero]
          · have h1 : Disjoint e.val.support e0.val.support := hdisj_iff.mpr ⟨hu, hv⟩
            have h2 : e ≠ e0 := fun h => hu (heq_iff.mp h).1
            simp only [hu, hv, h1, h2, ↓reduceIte, add_zero]
        have htot_sum := Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) => hpart e
        simp only [Finset.sum_add_distrib, hC0, zero_add] at htot_sum
        have he0_single : ∑ e : PartialMatch n 1, (if e = e0 then c e else 0) = c e0 := by
          rw [Finset.sum_eq_single e0]
          · simp
          · intro e _ he; simp [he]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [he0_single] at htot_sum
        change (∑ e : PartialMatch n 1, if Disjoint e.val.support e0.val.support then c e else 0) +
          d u + d v = c e0 at htot_sum
        linarith
      have hfactor : ∀ e : PartialMatch n 1,
          (if e = e0 then (oddDoubleFact (n - 1) : ℝ) * c e
           else if Disjoint e.val.support e0.val.support then (oddDoubleFact (n - 2) : ℝ) * c e
           else 0) =
          (oddDoubleFact (n - 2) : ℝ) *
            ((if e = e0 then (2 * (n : ℝ) - 3) * c e else 0) +
             (if Disjoint e.val.support e0.val.support then c e else 0)) := by
        intro e
        have hcast : ((2 * n - 3 : ℕ) : ℝ) = 2 * (n : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hoddR : (oddDoubleFact (n - 1) : ℝ) = (2 * (n : ℝ) - 3) * (oddDoubleFact (n - 2) : ℝ) := by
          rw [hodd, Nat.cast_mul, hcast]
        by_cases he : e = e0
        · subst he
          have hnd : ¬ Disjoint e0.val.support e0.val.support := by
            rw [Finset.not_disjoint_iff]
            exact ⟨u, by rw [edgeMatch_val, Equiv.Perm.support_swap huv]; simp,
                      by rw [edgeMatch_val, Equiv.Perm.support_swap huv]; simp⟩
          simp only [↓reduceIte, hnd, add_zero, hoddR]; ring
        · by_cases hd : Disjoint e.val.support e0.val.support <;> simp [he, hd]
      simp_rw [hfactor, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum_star
      have he0_s : ∑ e : PartialMatch n 1, (if e = e0 then (2 * (n : ℝ) - 3) * c e else 0) =
          (2 * (n : ℝ) - 3) * c e0 := by
        rw [Finset.sum_eq_single e0]
        · simp
        · intro e _ he; simp [he]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [he0_s, hdisj_sum] at hsum_star
      have hpos2 : (oddDoubleFact (n - 2) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (oddDoubleFact_pos _))
      have hzero := (mul_eq_zero.mp hsum_star).resolve_left hpos2
      linarith
    let ψ : Fin (2 * n) → ℝ := fun x => d x / (2 * (n : ℝ) - 2)
    have hden : (2 * (n : ℝ) - 2) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hψ_ker : ψ ∈ Z := by
      rw [LinearMap.mem_ker]
      change ∑ x : Fin (2 * n), d x / (2 * (n : ℝ) - 2) = 0
      rw [← Finset.sum_div, hd_sum, zero_div]
    refine ⟨⟨ψ, hψ_ker⟩, ?_⟩
    apply Subtype.ext; ext e
    obtain ⟨u, v, huv, rfl⟩ := e.eq_edgeMatch_of_one
    change ∑ x ∈ (edgeMatch u v huv).val.support, ψ x = c (edgeMatch u v huv)
    rw [hpair_eval]
    have hs := hstar_id u v huv
    dsimp only [ψ]
    rw [← add_div, ← hs, mul_div_cancel_left₀ _ hden]
  have hker_dim : Module.finrank ℝ (LinearMap.ker T) = 2 * n - 1 := by
    have heq := LinearEquiv.finrank_eq (LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩)
    rw [← heq, hZ_dim]
  have hWle1_dim : Module.finrank ℝ (W_le n 1) = (n - 1) * (2 * n - 1) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [hrange, hker_dim, Module.finrank_pi, card_PartialMatch_one] at hrn
    have hmul : n * (2 * n - 1) = (n - 1) * (2 * n - 1) + (2 * n - 1) := by
      zify [show 1 ≤ n by omega, show 1 ≤ 2 * n by omega]; ring
    omega
  have hW0_le : W_le n 0 ≤ W_le n 1 := W_le_step (r := 0) (by omega)
  have hsup : W_le n 0 ⊔ W_layer n 1 = W_le n 1 := by
    apply le_antisymm
    · exact sup_le hW0_le inf_le_left
    · intro x hx
      rw [Submodule.mem_sup]
      have h11 : inner ℝ (onesPM n) (onesPM n) ≠ 0 := by
        rw [inner_onesPM]
        have : ∑ _σ : PM n, onesPM n _σ = (Fintype.card (PM n) : ℝ) := by simp
        rw [this]
        exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_PM_pos n))
      let α : ℝ := inner ℝ (onesPM n) x / inner ℝ (onesPM n) (onesPM n)
      refine ⟨α • onesPM n, ?_, x - α • onesPM n, ⟨?_, ?_⟩, by abel⟩
      · rw [W_le_zero_eq_span_ones]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · exact Submodule.sub_mem _ hx (hW0_le (by rw [W_le_zero_eq_span_ones]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      · change x - α • onesPM n ∈ (W_le n 0)ᗮ
        rw [W_le_zero_eq_span_ones, Submodule.mem_orthogonal_singleton_iff_inner_right]
        rw [inner_sub_right, inner_smul_right]
        dsimp only [α]
        field_simp [h11]
        ring
  have hinf : W_le n 0 ⊓ W_layer n 1 = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx0, _, hx_orth⟩
    exact inner_self_eq_zero.mp (hx_orth x hx0)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (W_le n 0) (W_layer n 1)
  rw [hsup, hinf, finrank_bot, add_zero, hWle1_dim] at hadd
  have hW0_dim : Module.finrank ℝ (W_le n 0) = 1 := by
    rw [W_le_zero_eq_span_ones, finrank_span_singleton]
    intro h0
    have := congrArg (fun f : PMVec n => f (stdPM n)) h0
    simp at this
  rw [hW0_dim] at hadd
  have hcalc : (n - 1) * (2 * n - 1) = 1 + n * (2 * n - 3) := by
    zify [show 1 ≤ n by omega, show 1 ≤ 2 * n by omega, show 3 ≤ 2 * n by omega]
    ring
  omega

/-! ### 5. Cycle-Factor Pairing, General `W_le`/`W_ge`/`W_layer` Invariance, and `MatchOn` Localization -/

/-- Partial matchings supported inside a vertex set `S ⊆ Fin (2 * n)`. -/
abbrev MatchOn {n : ℕ} (S : Finset (Fin (2 * n))) :=
  { ρ : Equiv.Perm (Fin (2 * n)) // ρ * ρ = 1 ∧ ρ.support ⊆ S }

/-- Extract the internal edges of `σ : PM n` whose endpoints both lie in `S`. -/
def restrictToSet {n : ℕ} (S : Finset (Fin (2 * n))) (σ : PM n) : MatchOn S :=
  ⟨{ toFun := fun x => if x ∈ S ∧ σ.val x ∈ S then σ.val x else x
     invFun := fun x => if x ∈ S ∧ σ.val x ∈ S then σ.val x else x
     left_inv := fun x => by
       by_cases h : x ∈ S ∧ σ.val x ∈ S
       · simp [h, σ.apply_apply]
       · simp [h]
     right_inv := fun x => by
       by_cases h : x ∈ S ∧ σ.val x ∈ S
       · simp [h, σ.apply_apply]
       · simp [h] },
   ⟨by
      apply Equiv.Perm.ext; intro x
      simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
      by_cases h : x ∈ S ∧ σ.val x ∈ S
      · simp [h, σ.apply_apply]
      · simp [h],
    by
      intro x hx
      rw [Equiv.Perm.mem_support] at hx
      change (if x ∈ S ∧ σ.val x ∈ S then σ.val x else x) ≠ x at hx
      by_cases h : x ∈ S ∧ σ.val x ∈ S
      · exact h.1
      · exact absurd (ite_eq_right_iff.mpr fun hc => absurd hc h) hx⟩⟩

lemma restrictToSet_apply {n : ℕ} (S : Finset (Fin (2 * n))) (σ : PM n) (x : Fin (2 * n)) :
    (restrictToSet S σ).val x = if x ∈ S ∧ σ.val x ∈ S then σ.val x else x := rfl

lemma restrictToSet_eq_iff {n : ℕ} {S : Finset (Fin (2 * n))} {σ₁ σ₂ : PM n} :
    restrictToSet S σ₁ = restrictToSet S σ₂ ↔
      ∀ x ∈ S, (σ₁.val x ∈ S ↔ σ₂.val x ∈ S) ∧ (σ₁.val x ∈ S → σ₁.val x = σ₂.val x) := by
  constructor
  · intro heq x hx
    have hx_eq : (restrictToSet S σ₁).val x = (restrictToSet S σ₂).val x :=
      congrArg (fun M : MatchOn S => M.val x) heq
    rw [restrictToSet_apply, restrictToSet_apply] at hx_eq
    by_cases h1 : σ₁.val x ∈ S <;> by_cases h2 : σ₂.val x ∈ S
    · simp only [hx, h1, h2, and_self, ↓reduceIte] at hx_eq
      exact ⟨iff_of_true h1 h2, fun _ => hx_eq⟩
    · simp only [hx, h1, h2, and_self, and_false, ↓reduceIte] at hx_eq
      exact absurd hx_eq (σ₁.ne_self x)
    · simp only [hx, h1, h2, and_self, and_false, ↓reduceIte] at hx_eq
      exact absurd hx_eq.symm (σ₂.ne_self x)
    · exact ⟨iff_of_false h1 h2, fun h => absurd h h1⟩
  · intro h
    apply Subtype.ext; apply Equiv.Perm.ext; intro x
    rw [restrictToSet_apply, restrictToSet_apply]
    by_cases hx : x ∈ S
    · obtain ⟨hiff, heq⟩ := h x hx
      by_cases h1 : σ₁.val x ∈ S
      · have h2 := hiff.mp h1
        simp only [hx, h1, h2, and_self, ↓reduceIte]; exact heq h1
      · have h2 := mt hiff.mpr h1
        simp only [hx, h1, h2, and_false, ↓reduceIte]
    · simp only [hx, false_and, ↓reduceIte]

lemma subMatch_restrictToSet_iff {n : ℕ} {S : Finset (Fin (2 * n))} (F : MatchOn S) (σ : PM n) :
    subMatch F.val σ.val ↔ subMatch F.val (restrictToSet S σ).val := by
  constructor
  · intro h x hx
    have hxS : x ∈ S := F.prop.2 hx
    have hFx_supp : F.val x ∈ F.val.support := by
      rw [Equiv.Perm.mem_support] at hx ⊢
      have hff : F.val (F.val x) = x := by
        have := Equiv.Perm.ext_iff.mp F.prop.1 x; simpa [Equiv.Perm.mul_apply] using this
      rw [hff]; exact hx.symm
    have hσxS : σ.val x ∈ S := by rw [h x hx]; exact F.prop.2 hFx_supp
    rw [restrictToSet_apply, ite_eq_left_iff.mpr (fun hc => absurd ⟨hxS, hσxS⟩ hc), h x hx]
  · intro h x hx
    have hxS : x ∈ S := F.prop.2 hx
    have h1 := h x hx
    rw [restrictToSet_apply] at h1
    by_cases hσxS : σ.val x ∈ S
    · simpa only [hxS, hσxS, and_self, ↓reduceIte] using h1
    · simp only [hxS, hσxS, and_false, ↓reduceIte] at h1
      exact absurd h1.symm (Equiv.Perm.mem_support.mp hx)

/-- Any involution in `Equiv.Perm (Fin m)` has even support cardinality. -/
lemma even_card_support_of_involution {m : ℕ} {ρ : Equiv.Perm (Fin m)} (hρ : ρ * ρ = 1) :
    Even ρ.support.card := by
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
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    exact lt_asymm a b
  rw [hpart, Finset.card_union_of_disjoint hdisj, hlt_gt]
  exact ⟨_, rfl⟩

/-- Exact intersection indicator `1_{σ ∩ E(S) = F} ∈ PMVec n`. -/
def indExact {n : ℕ} (S : Finset (Fin (2 * n))) (F : MatchOn S) : PMVec n :=
  WithLp.toLp 2 fun σ => if restrictToSet S σ = F then (1 : ℝ) else 0

/-- For `|S| = 2 * r ≤ 2 * n`, every exact-intersection indicator `indExact S F` lies in `W_le n r`. -/
theorem indExact_mem_W_le {n r : ℕ} (hr : r ≤ n) {S : Finset (Fin (2 * n))} (hS : S.card = 2 * r)
    (F : MatchOn S) : indExact S F ∈ W_le n r := by
  suffices ∀ d : ℕ, ∀ F : MatchOn S, S.card - F.val.support.card = d → indExact S F ∈ W_le n r from
    this (S.card - F.val.support.card) F rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro F hd
    obtain ⟨k, hk⟩ := even_card_support_of_involution F.prop.1
    have hFcard : F.val.support.card = 2 * k := by omega
    have hk_le : k ≤ r := by
      have hle := Finset.card_le_card F.prop.2
      omega
    let EF : PartialMatch n k := ⟨F.val, F.prop.1, hFcard⟩
    have hEF_mem : indB EF ∈ W_le n r := W_le_mono hk_le hr (Submodule.subset_span ⟨EF, rfl⟩)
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
          have h0 : ∑ F' ∈ strictlyAbove, indExact S F' σ = 0 := by
            refine Finset.sum_eq_zero fun F' hF' => ?_
            have hne : F' ≠ F := (Finset.mem_filter.mp hF').2.2
            change (if restrictToSet S σ = F' then (1 : ℝ) else 0) = 0
            rw [heq]; exact ite_eq_right_iff.mpr fun h => absurd h.symm hne
          rw [h0, add_zero]
        · rw [ite_eq_right_iff.mpr fun h => absurd h heq, zero_add]
          have hmem : restrictToSet S σ ∈ strictlyAbove :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hsub_iff.mp hsub, heq⟩⟩
          rw [Finset.sum_eq_single (restrictToSet S σ)]
          · change (1 : ℝ) = if restrictToSet S σ = restrictToSet S σ then 1 else 0; simp
          · intro F' _ hne
            change (if restrictToSet S σ = F' then (1 : ℝ) else 0) = 0
            exact ite_eq_right_iff.mpr fun h => absurd h.symm hne
          · intro hnot; exact absurd hmem hnot
      · rw [ite_eq_right_iff.mpr fun h => absurd h hsub]
        have hnot_sub : ¬ subMatch F.val (restrictToSet S σ).val := mt hsub_iff.mpr hsub
        have hneF : restrictToSet S σ ≠ F := fun h => hnot_sub (h ▸ subMatch_refl F.val)
        rw [ite_eq_right_iff.mpr fun h => absurd h hneF, zero_add]
        symm
        refine Finset.sum_eq_zero fun F' hF' => ?_
        have hF'_sub : subMatch F.val F'.val := (Finset.mem_filter.mp hF').2.1
        have hne : restrictToSet S σ ≠ F' := fun h => hnot_sub (h ▸ hF'_sub)
        change (if restrictToSet S σ = F' then (1 : ℝ) else 0) = 0
        exact ite_eq_right_iff.mpr fun h => absurd h hne
    have hrest_mem : ∑ F' ∈ strictlyAbove, indExact S F' ∈ W_le n r := by
      refine Submodule.sum_mem _ fun F' hF' => ?_
      obtain ⟨hsub, hne⟩ := (Finset.mem_filter.mp hF').2
      have hssub : F.val.support ⊂ F'.val.support := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq_supp => hne ?_⟩
        · rw [Equiv.Perm.mem_support, hsub x hx]; exact Equiv.Perm.mem_support.mp hx
        · apply Subtype.ext; apply Equiv.Perm.ext; intro x
          by_cases hx : x ∈ F.val.support
          · exact hsub x hx
          · have hx' : x ∉ F'.val.support := heq_supp ▸ hx
            rw [Equiv.Perm.notMem_support.mp hx, Equiv.Perm.notMem_support.mp hx']
      have hlt : F.val.support.card < F'.val.support.card := Finset.card_lt_card hssub
      have hle' : F'.val.support.card ≤ S.card := Finset.card_le_card F'.prop.2
      exact ih (S.card - F'.val.support.card) (by omega) F' rfl
    have heq_sub : indExact S F = indB EF - ∑ F' ∈ strictlyAbove, indExact S F' := by
      rw [hsum]; abel
    rw [heq_sub]
    exact Submodule.sub_mem _ hEF_mem hrest_mem

/-- Value of `A_μ (indB E)` at `σ` depends only on `restrictToSet E.support σ`. -/
lemma A_op_indB_eq_of_restrictToSet_eq {n r : ℕ} (μ : Nat.Partition n) (E : PartialMatch n r)
    {σ₁ σ₂ : PM n} (h : restrictToSet E.val.support σ₁ = restrictToSet E.val.support σ₂) :
    A_op μ (indB E) σ₁ = A_op μ (indB E) σ₂ := by
  obtain ⟨g, hfix, hg⟩ := exists_fix_set_conjPM E.val.support (restrictToSet_eq_iff.mp h)
  have hE : conjPartial g E = E := conjPartial_eq_self_of_fix hfix
  simp only [A_op_apply, indB_apply]
  refine Fintype.sum_equiv (conjPM g) _ _ fun τ => ?_
  have hrel : pmRel μ σ₁ τ ↔ pmRel μ σ₂ (conjPM g τ) := by
    rw [← hg, pmRel_conj]
  have hsub : subMatch E.val τ.val ↔ subMatch E.val (conjPM g τ).val := by
    conv_rhs => rw [← hE]
    rw [conjPartial_val, conjPM_val, subMatch_conj]
  by_cases h1 : pmRel μ σ₁ τ
  · by_cases h2 : subMatch E.val τ.val
    · simp only [h1, h2, hrel.mp h1, hsub.mp h2, ↓reduceIte]
    · simp only [h1, h2, hrel.mp h1, mt hsub.mpr h2, ↓reduceIte]
  · simp only [h1, mt hrel.mpr h1, ↓reduceIte]

/-- `A_μ` preserves `W_le n r` for all `r ≤ n`. -/
theorem A_op_mapsTo_W_le {n r : ℕ} (hr : r ≤ n) (μ : Nat.Partition n) {f : PMVec n}
    (hf : f ∈ W_le n r) : A_op μ f ∈ W_le n r := by
  refine Submodule.span_induction (p := fun x _ => A_op μ x ∈ W_le n r) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨E, rfl⟩
    let S := E.val.support
    let coeff : MatchOn S → ℝ := fun F =>
      if h : ∃ σ : PM n, restrictToSet S σ = F then A_op μ (indB E) h.choose else 0
    have hexp : A_op μ (indB E) = ∑ F : MatchOn S, coeff F • indExact S F := by
      ext σ
      rw [pmVec_sum_apply]
      rw [Finset.sum_eq_single (restrictToSet S σ)]
      · rw [PiLp.smul_apply, smul_eq_mul]
        have h1 : indExact S (restrictToSet S σ) σ = 1 := by
          change (if restrictToSet S σ = restrictToSet S σ then (1 : ℝ) else 0) = 1; simp
        rw [h1, mul_one]
        have hex : ∃ σ' : PM n, restrictToSet S σ' = restrictToSet S σ := ⟨σ, rfl⟩
        change A_op μ (indB E) σ = if h : ∃ σ' : PM n, restrictToSet S σ' = restrictToSet S σ
          then A_op μ (indB E) h.choose else 0
        simp only [hex, ↓reduceDIte]
        exact A_op_indB_eq_of_restrictToSet_eq μ E hex.choose_spec.symm
      · intro F _ hne
        rw [PiLp.smul_apply, smul_eq_mul]
        have h0 : indExact S F σ = 0 := by
          change (if restrictToSet S σ = F then (1 : ℝ) else 0) = 0
          exact ite_eq_right_iff.mpr fun h => absurd h.symm hne
        rw [h0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hexp]
    exact Submodule.sum_mem _ fun F _ => Submodule.smul_mem _ _ (indExact_mem_W_le hr E.prop.2 F)
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- `A_μ` preserves `W_ge n r` for all `r ≤ n + 1`. -/
theorem A_op_mapsTo_W_ge {n r : ℕ} (hr : r ≤ n + 1) (μ : Nat.Partition n) {f : PMVec n}
    (hf : f ∈ W_ge n r) : A_op μ f ∈ W_ge n r := by
  cases r with
  | zero => trivial
  | succ r =>
    change A_op μ f ∈ (W_le n r)ᗮ
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [← A_op_isSymmetric μ v f]
    exact hf (A_op μ v) (A_op_mapsTo_W_le (by omega) μ hv)

/-- `A_μ` preserves `W_layer n r` for all `r ≤ n`. -/
theorem A_op_mapsTo_W_layer {n r : ℕ} (hr : r ≤ n) (μ : Nat.Partition n) {f : PMVec n}
    (hf : f ∈ W_layer n r) : A_op μ f ∈ W_layer n r :=
  ⟨A_op_mapsTo_W_le hr μ hf.1, A_op_mapsTo_W_ge (by omega) μ hf.2⟩

/-- Pairing involution `c ↦ σ * c⁻¹ * σ` on the cycle factors of `σ * τ` is fixed-point-free. -/
theorem cycleFactors_fpf_pair {n : ℕ} (σ τ : PM n) {c : Equiv.Perm (Fin (2 * n))}
    (hc : c ∈ (σ.val * τ.val).cycleFactorsFinset) :
    σ.val * c⁻¹ * σ.val ∈ (σ.val * τ.val).cycleFactorsFinset ∧
    σ.val * c⁻¹ * σ.val ≠ c ∧
    (σ.val * c⁻¹ * σ.val).support.card = c.support.card := by
  let π := σ.val * τ.val
  have hconj_π : σ.val * π * σ.val = π⁻¹ := by
    simp only [π]; rw [mul_inv_rev, σ.inv_eq, τ.inv_eq]
    calc σ.val * (σ.val * τ.val) * σ.val = (σ.val * σ.val) * τ.val * σ.val := by group
      _ = τ.val * σ.val := by rw [σ.prop.1, one_mul]
  have hconj_πinv : σ.val * π⁻¹ * σ.val = π := by
    rw [← hconj_π]
    calc σ.val * (σ.val * π * σ.val) * σ.val = (σ.val * σ.val) * π * (σ.val * σ.val) := by group
      _ = π := by rw [σ.prop.1, one_mul, mul_one]
  rw [Equiv.Perm.mem_cycleFactorsFinset_iff] at hc
  obtain ⟨hc_cyc, hc_eq⟩ := hc
  have hmem : σ.val * c⁻¹ * σ.val ∈ π.cycleFactorsFinset := by
    rw [Equiv.Perm.mem_cycleFactorsFinset_iff]
    refine ⟨by
      have h1 : σ.val * c⁻¹ * σ.val = σ.val * c⁻¹ * σ.val⁻¹ := by rw [σ.inv_eq]
      rw [h1]; exact hc_cyc.inv.conj, fun a ha => ?_⟩
    have hσa : σ.val a ∈ c.support := by
      rw [Equiv.Perm.mem_support] at ha ⊢
      intro hfix
      apply ha
      have hinv : c⁻¹ (σ.val a) = σ.val a := by
        have := congrArg (fun z => c⁻¹ z) hfix
        simpa [Equiv.Perm.inv_def] using this.symm
      simp [Equiv.Perm.mul_apply, hinv, σ.apply_apply]
    have hc_inv_eq : c⁻¹ (σ.val a) = π⁻¹ (σ.val a) := by
      let b := c⁻¹ (σ.val a)
      have hb_app : c b = σ.val a := Equiv.apply_symm_apply c (σ.val a)
      have hb : b ∈ c.support := by
        rw [Equiv.Perm.mem_support] at hσa ⊢
        intro hfb
        apply hσa
        have hba : b = σ.val a := by rw [← hfb, hb_app]
        rw [← hba, hfb]
      have hπb : π b = σ.val a := by rw [← hc_eq b hb]; exact hb_app
      have := congrArg (fun z => π⁻¹ z) hπb
      simpa [b, Equiv.Perm.inv_def] using this
    calc (σ.val * c⁻¹ * σ.val) a = σ.val (c⁻¹ (σ.val a)) := by simp [Equiv.Perm.mul_apply]
      _ = σ.val (π⁻¹ (σ.val a)) := by rw [hc_inv_eq]
      _ = (σ.val * π⁻¹ * σ.val) a := by simp [Equiv.Perm.mul_apply]
      _ = π a := by rw [hconj_πinv]
  have hcard : (σ.val * c⁻¹ * σ.val).support.card = c.support.card := by
    have h1 : σ.val * c⁻¹ * σ.val = σ.val * c⁻¹ * σ.val⁻¹ := by rw [σ.inv_eq]
    rw [h1, ← Equiv.Perm.sum_cycleType, Equiv.Perm.cycleType_conj, Equiv.Perm.cycleType_inv,
        Equiv.Perm.sum_cycleType]
  have hne : σ.val * c⁻¹ * σ.val ≠ c := by
    intro heq
    obtain ⟨x, hx⟩ := hc_cyc.nonempty_support
    have hσx_mem : σ.val x ∈ c.support := by
      rw [← heq, Equiv.Perm.mem_support]
      intro hfix
      have h1 : (σ.val * c⁻¹ * σ.val) (σ.val x) = σ.val (c⁻¹ x) := by
        simp [Equiv.Perm.mul_apply, σ.apply_apply]
      rw [h1] at hfix
      have h2 := σ.val.injective hfix
      have h3 := congrArg c h2
      change c (c.symm x) = c x at h3
      rw [Equiv.apply_symm_apply] at h3
      exact Equiv.Perm.mem_support.mp hx h3.symm
    have hsame : c.SameCycle x (σ.val x) :=
      hc_cyc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hσx_mem)
    obtain ⟨k, hk⟩ := hsame
    have hc_inv_agree : ∀ y ∈ c.support, c⁻¹ y = π⁻¹ y ∧ c⁻¹ y ∈ c.support := by
      intro y hy
      have hy_supp : c⁻¹ y ∈ c.support := by
        rw [Equiv.Perm.mem_support] at hy ⊢
        intro hfix
        apply hy
        have hcy : c (c⁻¹ y) = y := Equiv.apply_symm_apply c y
        have : c⁻¹ y = y := by rw [← hfix, hcy]
        rw [← this, hfix]
      have hπ : π (c⁻¹ y) = y := by rw [← hc_eq _ hy_supp]; exact Equiv.apply_symm_apply c y
      have hinv := congrArg (fun z => π⁻¹ z) hπ
      refine ⟨by simpa [Equiv.Perm.inv_def] using hinv, hy_supp⟩
    -- c^m agrees with π^m on c.support for all m : ℤ
    have hpow_nat : ∀ m : ℕ, ∀ y ∈ c.support, (c ^ m) y = (π ^ m) y ∧ (c ^ m) y ∈ c.support := by
      intro m
      induction m with
      | zero => intro y hy; simp [hy]
      | succ m ihm =>
        intro y hy
        obtain ⟨heqm, hmemm⟩ := ihm y hy
        have hstep : (c ^ (m + 1)) y = c ((c ^ m) y) := by rw [pow_succ', Equiv.Perm.mul_apply]
        have hstepπ : (π ^ (m + 1)) y = π ((π ^ m) y) := by rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hstep, hstepπ, ← heqm, hc_eq _ hmemm]
        refine ⟨rfl, ?_⟩
        rw [← hc_eq _ hmemm]
        rw [Equiv.Perm.mem_support] at hmemm ⊢
        intro hfc; exact hmemm (c.injective hfc)
    have hpow_inv_nat : ∀ m : ℕ, ∀ y ∈ c.support, (c⁻¹ ^ m) y = (π⁻¹ ^ m) y ∧ (c⁻¹ ^ m) y ∈ c.support := by
      intro m
      induction m with
      | zero => intro y hy; simp [hy]
      | succ m ihm =>
        intro y hy
        obtain ⟨heqm, hmemm⟩ := ihm y hy
        have hstep : (c⁻¹ ^ (m + 1)) y = c⁻¹ ((c⁻¹ ^ m) y) := by rw [pow_succ', Equiv.Perm.mul_apply]
        have hstepπ : (π⁻¹ ^ (m + 1)) y = π⁻¹ ((π⁻¹ ^ m) y) := by rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hstep, hstepπ, ← heqm]
        exact hc_inv_agree _ hmemm
    have hπk : (π ^ k) x = σ.val x := by
      cases k with
      | ofNat m =>
        simpa only [Int.ofNat_eq_natCast, zpow_natCast] using (hpow_nat m x hx).1.symm.trans (by simpa using hk)
      | negSucc m =>
        have h1 : (c ^ Int.negSucc m) x = (c⁻¹ ^ (m + 1)) x := by rw [zpow_negSucc, inv_pow]
        have h2 : (π ^ Int.negSucc m) x = (π⁻¹ ^ (m + 1)) x := by rw [zpow_negSucc, inv_pow]
        rw [h2, ← (hpow_inv_nat (m + 1) x hx).1, ← h1]; exact hk
    have hσ_π : σ.val * π = π⁻¹ * σ.val := by
      calc σ.val * π = σ.val * π * (σ.val * σ.val) := by rw [σ.prop.1, mul_one]
        _ = (σ.val * π * σ.val) * σ.val := by group
        _ = π⁻¹ * σ.val := by rw [hconj_π]
    have hσ_πinv : σ.val * π⁻¹ = π * σ.val := by
      calc σ.val * π⁻¹ = σ.val * π⁻¹ * (σ.val * σ.val) := by rw [σ.prop.1, mul_one]
        _ = (σ.val * π⁻¹ * σ.val) * σ.val := by group
        _ = π * σ.val := by rw [hconj_πinv]
    have hσ_pow_nat : ∀ n0 : ℕ, σ.val * π ^ n0 = (π ^ n0)⁻¹ * σ.val := by
      intro n0
      induction n0 with
      | zero => simp
      | succ n0 ihn =>
        calc σ.val * π ^ (n0 + 1) = (σ.val * π) * π ^ n0 := by rw [pow_succ']; group
          _ = π⁻¹ * (σ.val * π ^ n0) := by rw [hσ_π, mul_assoc]
          _ = π⁻¹ * ((π ^ n0)⁻¹ * σ.val) := by rw [ihn]
          _ = (π⁻¹ * (π ^ n0)⁻¹) * σ.val := by rw [mul_assoc]
          _ = (π ^ n0 * π)⁻¹ * σ.val := by rw [← mul_inv_rev]
          _ = (π ^ (n0 + 1))⁻¹ * σ.val := by rw [pow_succ]
    have hσ_inv_pow_nat : ∀ n0 : ℕ, σ.val * π⁻¹ ^ n0 = π ^ n0 * σ.val := by
      intro n0
      induction n0 with
      | zero => simp
      | succ n0 ihn =>
        calc σ.val * π⁻¹ ^ (n0 + 1) = (σ.val * π⁻¹) * π⁻¹ ^ n0 := by rw [pow_succ']; group
          _ = π * (σ.val * π⁻¹ ^ n0) := by rw [hσ_πinv, mul_assoc]
          _ = π * (π ^ n0 * σ.val) := by rw [ihn]
          _ = (π * π ^ n0) * σ.val := by simp only [π]; group
          _ = π ^ (n0 + 1) * σ.val := by rw [← pow_succ']
    have hσ_zpow : ∀ m : ℤ, σ.val * π ^ m = π ^ (-m) * σ.val := by
      intro m
      cases m with
      | ofNat n0 =>
        simp only [Int.ofNat_eq_natCast, zpow_natCast, zpow_neg]
        exact hσ_pow_nat n0
      | negSucc n0 =>
        rw [zpow_negSucc, Int.neg_negSucc, zpow_natCast, ← inv_pow]
        exact hσ_inv_pow_nat (n0 + 1)
    rcases Int.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have hfix : σ.val ((π ^ a) x) = (π ^ a) x := by
        calc σ.val ((π ^ a) x) = (σ.val * π ^ a) x := rfl
          _ = (π ^ (-a) * σ.val) x := by rw [hσ_zpow a]
          _ = (π ^ (-a)) ((π ^ (a + a)) x) := by simp [Equiv.Perm.mul_apply, hπk]
          _ = (π ^ (-a) * π ^ (a + a)) x := rfl
          _ = (π ^ a) x := by rw [← zpow_add]; congr 2; omega
      exact σ.ne_self ((π ^ a) x) hfix
    · have hfix : τ.val ((π ^ a) x) = (π ^ a) x := by
        have hτ_eq : τ.val = σ.val * π := by
          simp only [π]; calc τ.val = (σ.val * σ.val) * τ.val := by rw [σ.prop.1, one_mul]
            _ = σ.val * (σ.val * τ.val) := by group
        calc τ.val ((π ^ a) x) = σ.val (π ((π ^ a) x)) := by rw [hτ_eq]; rfl
          _ = (σ.val * π ^ (1 + a)) x := by rw [zpow_add, zpow_one]; rfl
          _ = (π ^ (-(1 + a)) * σ.val) x := by rw [hσ_zpow (1 + a)]
          _ = (π ^ (-(1 + a))) ((π ^ (2 * a + 1)) x) := by simp [Equiv.Perm.mul_apply, hπk]
          _ = (π ^ (-(1 + a)) * π ^ (2 * a + 1)) x := rfl
          _ = (π ^ a) x := by rw [← zpow_add]; congr 2; omega
      exact τ.ne_self ((π ^ a) x) hfix
  exact ⟨hmem, hne, hcard⟩

lemma even_card_cycleFactors {n : ℕ} (σ τ : PM n) :
    Even (σ.val * τ.val).cycleFactorsFinset.card := by
  let S := (σ.val * τ.val).cycleFactorsFinset
  have hlt_gt : ∃ f : Equiv.Perm (Fin (2 * n)) → Equiv.Perm (Fin (2 * n)),
      (∀ c ∈ S, f c ∈ S) ∧ (∀ c ∈ S, f (f c) = c) ∧ (∀ c ∈ S, f c ≠ c) := by
    refine ⟨fun c => σ.val * c⁻¹ * σ.val, fun c hc => (cycleFactors_fpf_pair σ τ hc).1,
      fun c _ => ?_, fun c hc => (cycleFactors_fpf_pair σ τ hc).2.1⟩
    simp only [mul_inv_rev, inv_inv, σ.inv_eq]
    calc σ.val * (σ.val * c * σ.val) * σ.val = (σ.val * σ.val) * c * (σ.val * σ.val) := by group
      _ = c := by rw [σ.prop.1, one_mul, mul_one]
  obtain ⟨f, hf_mem, hf_inv, hf_ne⟩ := hlt_gt
  have hgen : ∀ (k : ℕ) (T : Finset (Equiv.Perm (Fin (2 * n)))), T.card = k →
      (∀ c ∈ T, f c ∈ T) → (∀ c ∈ T, f (f c) = c) → (∀ c ∈ T, f c ≠ c) → Even T.card := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro T hT hmem hinv hne
      by_cases hk : k = 0
      · subst hk; rw [hT]; exact ⟨0, rfl⟩
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hT]; omega)
        let T' := (T.erase a).erase (f a)
        have hfa : f a ∈ T := hmem a ha
        have hfa_ne : f a ≠ a := hne a ha
        have hfa_er : f a ∈ T.erase a := Finset.mem_erase.mpr ⟨hfa_ne, hfa⟩
        have hT'card : T'.card = k - 2 := by
          rw [Finset.card_erase_of_mem hfa_er, Finset.card_erase_of_mem ha, hT]; omega
        have h2le : 2 ≤ k := by
          have : ({a, f a} : Finset _).card ≤ T.card := Finset.card_le_card (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)
          rw [Finset.card_pair hfa_ne.symm, hT] at this; omega
        have hev' : Even T'.card := ih (k - 2) (by omega) T' hT'card
          (fun c hc => by
            have hcT : c ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
            have hc1 : c ≠ f a := (Finset.mem_erase.mp hc).1
            have hc2 : c ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
            refine Finset.mem_erase.mpr ⟨fun h => hc2 ?_, Finset.mem_erase.mpr ⟨fun h => hc1 ?_, hmem c hcT⟩⟩
            · have := congrArg f h; rwa [hinv c hcT, hinv a ha] at this
            · have := congrArg f h; rwa [hinv c hcT] at this)
          (fun c hc => hinv c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)))
          (fun c hc => hne c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)))
        rw [hT]; rw [hT'card] at hev'
        obtain ⟨r, hr⟩ := hev'
        exact ⟨r + 1, by omega⟩
  exact hgen S.card S rfl hf_mem hf_inv hf_ne

/-! ### 6. Lemma `L1`: Flip-Graph Spectral Gap `= 2n - 1` & Lemma `L4`: 1-Part Peeling -/

/-- The identity partition `[1^n]`. -/
def idPart (n : ℕ) : Nat.Partition n where
  parts := Multiset.replicate n 1
  parts_pos := fun h => by rw [Multiset.mem_replicate] at h; omega
  parts_sum := by simp

lemma pmRel_idPart_iff {n : ℕ} (σ τ : PM n) : pmRel (idPart n) σ τ ↔ σ = τ := by
  unfold pmRel doubleGe2 idPart
  have hfilt : (Multiset.replicate n 1).filter (· ≥ 2) = 0 := by
    rw [Multiset.filter_eq_nil]; intro a ha; rw [Multiset.mem_replicate] at ha; omega
  rw [hfilt, add_zero, Equiv.Perm.cycleType_eq_zero]
  constructor
  · intro h
    apply Subtype.ext
    have h1 := congrArg (fun p => σ.val * p) h
    simp only [mul_one, ← mul_assoc, σ.prop.1, one_mul] at h1
    exact h1.symm
  · rintro rfl; exact σ.prop.1

lemma valency_idPart (n : ℕ) : valency n (idPart n) = 1 := by
  unfold valency
  have hf : Finset.univ.filter (fun τ : PM n => pmRel (idPart n) (stdPM n) τ) = {stdPM n} := by
    ext τ; simp [pmRel_idPart_iff, eq_comm]
  rw [hf, Finset.card_singleton]

lemma A_op_idPart {n : ℕ} (f : PMVec n) : A_op (idPart n) f = f := by
  ext σ
  rw [A_op_apply]
  rw [Finset.sum_eq_single σ]
  · simp [pmRel_idPart_iff]
  · intro τ _ hne; simp [pmRel_idPart_iff, hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The flip partition `[2, 1^{n-2}]` for `n ≥ 2`. -/
def flipPart (n : ℕ) (hn : 2 ≤ n) : Nat.Partition n where
  parts := 2 ::ₘ Multiset.replicate (n - 2) 1
  parts_pos := fun h => by
    simp only [Multiset.mem_cons, Multiset.mem_replicate] at h
    rcases h with rfl | ⟨_, rfl⟩ <;> omega
  parts_sum := by simp; omega

lemma partCount_flipPart_one {n : ℕ} (hn : 2 ≤ n) : partCount (flipPart n hn) 1 = n - 2 := by
  simp [partCount, flipPart]

lemma doubleGe2_flipPart {n : ℕ} (hn : 2 ≤ n) : doubleGe2 (flipPart n hn) = ({2, 2} : Multiset ℕ) := by
  unfold doubleGe2 flipPart
  have hfilt : (Multiset.replicate (n - 2) 1).filter (· ≥ 2) = 0 := by
    rw [Multiset.filter_eq_nil]; intro a ha; rw [Multiset.mem_replicate] at ha; omega
  simp [hfilt]

/-- Exact 4-vertex characterization of flip adjacency: `σ ~_flip τ ↔ |(σ * τ).support| = 4`. -/
theorem pmRel_flip_iff {n : ℕ} (hn : 2 ≤ n) (σ τ : PM n) :
    pmRel (flipPart n hn) σ τ ↔ (σ.val * τ.val).support.card = 4 := by
  unfold pmRel
  rw [doubleGe2_flipPart hn]
  constructor
  · intro h
    rw [← Equiv.Perm.sum_cycleType, h]; decide
  · intro hcard
    have hsum : (σ.val * τ.val).cycleType.sum = 4 := by
      rw [Equiv.Perm.sum_cycleType, hcard]
    have hge2 : ∀ x ∈ (σ.val * τ.val).cycleType, 2 ≤ x := fun _ hx =>
      Equiv.Perm.two_le_of_mem_cycleType hx
    have hev : Even (σ.val * τ.val).cycleType.card := by
      rw [Equiv.Perm.cycleType_def, Multiset.card_map]
      exact even_card_cycleFactors σ τ
    have h2card : 2 * (σ.val * τ.val).cycleType.card ≤ (σ.val * τ.val).cycleType.sum := by
      have := Multiset.card_nsmul_le_sum (s := (σ.val * τ.val).cycleType) (a := 2) hge2
      simpa [smul_eq_mul, mul_comm] using this
    have hcard_ne0 : (σ.val * τ.val).cycleType.card ≠ 0 := by
      intro h0
      rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hsum; omega
    have hcard2 : (σ.val * τ.val).cycleType.card = 2 := by
      obtain ⟨r, hr⟩ := hev; omega
    obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hcard2
    rw [hab] at hsum hge2 ⊢
    have ha : 2 ≤ a := hge2 a (by simp)
    have hb : 2 ≤ b := hge2 b (by simp)
    rw [Multiset.sum_pair] at hsum
    have ha2 : a = 2 := by omega
    have hb2 : b = 2 := by omega
    subst ha2; subst hb2; rfl

/-- Unique shared `(n - 2)`-matching of a flip-adjacent pair `(σ, τ)`. -/
lemma existsUnique_subMatch_of_flip {n : ℕ} (hn : 2 ≤ n) {σ τ : PM n}
    (h : pmRel (flipPart n hn) σ τ) :
    ∃! E : PartialMatch n (n - 2), subMatch E.val σ.val ∧ subMatch E.val τ.val := by
  let S := (σ.val * τ.val).supportᶜ
  have hScard : S.card = 2 * (n - 2) := by
    rw [Finset.card_compl, Fintype.card_fin, (pmRel_flip_iff hn σ τ).mp h]; omega
  have hS_iff : ∀ x, x ∈ S ↔ σ.val x = τ.val x := fun x => by
    simp only [S, Finset.mem_compl, Equiv.Perm.mem_support, not_not, Equiv.Perm.mul_apply]
    constructor
    · intro h1; have := congrArg σ.val h1; rw [σ.apply_apply] at this; exact this.symm
    · intro h1; rw [← h1, σ.apply_apply]
  have hS_inv : ∀ x ∈ S, σ.val x ∈ S := fun x hx => by
    rw [hS_iff] at hx ⊢
    have h1 := congrArg τ.val hx; rw [τ.apply_apply] at h1
    rw [σ.apply_apply, h1]
  let ρ := restrictToSet S σ
  have hρ_supp : ρ.val.support = S := by
    ext x
    simp only [Equiv.Perm.mem_support, ρ, restrictToSet_apply]
    by_cases hx : x ∈ S
    · simp only [hx, hS_inv x hx, and_self, ↓reduceIte]
      exact ⟨fun _ => trivial, fun _ => σ.ne_self x⟩
    · simp only [hx, false_and, ↓reduceIte]
      exact ⟨fun hc => hc rfl, False.elim⟩
  let E0 : PartialMatch n (n - 2) := ⟨ρ.val, ρ.prop.1, by rw [hρ_supp, hScard]⟩
  refine ⟨E0, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    have hxS : x ∈ S := by rw [← hρ_supp]; exact hx
    simp [E0, ρ, restrictToSet_apply, hxS, hS_inv x hxS]
  · intro x hx
    have hxS : x ∈ S := by rw [← hρ_supp]; exact hx
    have h1 : E0.val x = σ.val x := by simp [E0, ρ, restrictToSet_apply, hxS, hS_inv x hxS]
    rw [h1, (hS_iff x).mp hxS]
  · intro E ⟨hEσ, hEτ⟩
    have hsub : E.val.support ⊆ S := fun x hx =>
      (hS_iff x).mpr ((hEσ x hx).trans (hEτ x hx).symm)
    have heq_supp : E.val.support = S :=
      Finset.eq_of_subset_of_card_le hsub (by rw [E.prop.2, hScard])
    apply Subtype.ext; apply Equiv.Perm.ext; intro x
    by_cases hx : x ∈ S
    · have hxE : x ∈ E.val.support := heq_supp.symm ▸ hx
      rw [← hEσ x hxE]
      simp [E0, ρ, restrictToSet_apply, hx, hS_inv x hx]
    · have hxE : x ∉ E.val.support := heq_supp.symm ▸ hx
      rw [Equiv.Perm.notMem_support.mp hxE]
      simp [E0, ρ, restrictToSet_apply, hx]

/-- For `E : PartialMatch n (n - 2)` and distinct `σ, τ ∈ starPM E`, `σ` and `τ` are flip-adjacent. -/
lemma pmRel_flip_of_mem_starPM {n : ℕ} (hn : 2 ≤ n) (E : PartialMatch n (n - 2))
    {σ τ : PM n} (hσ : subMatch E.val σ.val) (hτ : subMatch E.val τ.val) (hne : σ ≠ τ) :
    pmRel (flipPart n hn) σ τ := by
  rw [pmRel_flip_iff hn]
  have hsub : (σ.val * τ.val).support ⊆ E.val.supportᶜ := fun x hx => by
    rw [Finset.mem_compl]
    intro hxE
    rw [Equiv.Perm.mem_support, Equiv.Perm.mul_apply] at hx
    have h1 : τ.val x = E.val x := hτ x hxE
    have h2 : E.val x ∈ E.val.support := E.apply_mem_support hxE
    have h3 : σ.val (E.val x) = E.val (E.val x) := hσ (E.val x) h2
    rw [h1, h3, E.apply_apply] at hx
    exact hx rfl
  have hle4 : (σ.val * τ.val).support.card ≤ 4 := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin, E.prop.2] at h1; omega
  have hpos : 0 < (σ.val * τ.val).support.card := by
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
    intro h0
    have h1 : σ.val * τ.val = 1 := Equiv.Perm.support_eq_empty_iff.mp h0
    apply hne; apply Subtype.ext
    have h2 := congrArg (fun p => σ.val * p) h1
    simp only [mul_one, ← mul_assoc, σ.prop.1, one_mul] at h2
    exact h2.symm
  have hge4 : 4 ≤ (σ.val * τ.val).support.card := by
    rw [← Equiv.Perm.sum_cycleType]
    have hge2 : ∀ x ∈ (σ.val * τ.val).cycleType, 2 ≤ x := fun _ hx =>
      Equiv.Perm.two_le_of_mem_cycleType hx
    have hev : Even (σ.val * τ.val).cycleType.card := by
      rw [Equiv.Perm.cycleType_def, Multiset.card_map]
      exact even_card_cycleFactors σ τ
    have hne0 : (σ.val * τ.val).cycleType.card ≠ 0 := by
      intro h0
      rw [← Equiv.Perm.sum_cycleType, Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hpos
      omega
    obtain ⟨r, hr⟩ := hev
    have h2le : 2 ≤ (σ.val * τ.val).cycleType.card := by omega
    have hmul := Multiset.card_nsmul_le_sum (s := (σ.val * τ.val).cycleType) (a := 2) hge2
    simp only [smul_eq_mul] at hmul; omega
  omega

/-- Number of `(n - 2)`-matchings contained in a fixed `σ : PM n` equals `n * (n - 1) / 2`. -/
lemma card_partialMatch_n_sub_two_in_PM {n : ℕ} (hn : 2 ≤ n) (σ : PM n) :
    2 * (Finset.univ.filter (fun E : PartialMatch n (n - 2) => subMatch E.val σ.val)).card =
      n * (n - 1) := by
  let Eset := Finset.univ.filter (fun E : PartialMatch n (n - 2) => subMatch E.val σ.val)
  let Fset := Finset.univ.filter (fun e : PartialMatch n 1 => subMatch e.val σ.val)
  let Pset := (Fset ×ˢ Fset).filter (fun p => p.1 ≠ p.2)
  have hPcard : Pset.card = n * (n - 1) := by
    let diag := Fset.image (fun e => (e, e))
    have hPeq : Pset = (Fset ×ˢ Fset) \ diag := by
      ext ⟨a, b⟩; simp [Pset, diag, eq_comm]; tauto
    have hdiag : diag.card = Fset.card :=
      Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h)
    rw [hPeq, Finset.card_sdiff_of_subset (by intro p hp; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp; simp [he]),
        Finset.card_product, hdiag, card_edges_in_PM σ]
    have hge : n ≤ n * n := Nat.le_mul_of_pos_right _ (by omega)
    zify [hge, show 1 ≤ n by omega]; ring
  have hcompl_pm : ∀ p ∈ Pset,
      ∃ E : PartialMatch n (n - 2), subMatch E.val σ.val ∧ E.val.support = (p.1.val.support ∪ p.2.val.support)ᶜ := by
    intro ⟨e1, e2⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨he1, he2⟩, hne⟩ := hp
    have h1 : subMatch e1.val σ.val := (Finset.mem_filter.mp he1).2
    have h2 : subMatch e2.val σ.val := (Finset.mem_filter.mp he2).2
    have hdisj : Disjoint e1.val.support e2.val.support := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; apply hne
      obtain ⟨u1, v1, huv1, rfl⟩ := e1.eq_edgeMatch_of_one
      obtain ⟨u2, v2, huv2, rfl⟩ := e2.eq_edgeMatch_of_one
      rw [edgeMatch_val, Equiv.Perm.support_swap huv1] at hx1
      rw [edgeMatch_val, Equiv.Perm.support_swap huv2] at hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      have hσ1 := (subMatch_edgeMatch_iff huv1 σ).mp h1
      have hσ2 := (subMatch_edgeMatch_iff huv2 σ).mp h2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> subst h
      · have : v1 = v2 := by rw [← hσ1, ← hσ2]
        subst this; rfl
      · have : v1 = u2 := by rw [← hσ1, ← hσ2, σ.apply_apply]
        subst this; exact edgeMatch_comm _ _ huv1
      · have : u1 = v2 := by rw [← hσ2, ← hσ1, σ.apply_apply]
        subst this; exact edgeMatch_comm _ _ huv1
      · have : u1 = u2 := by have := congrArg σ.val (hσ1.trans hσ2.symm); simpa [σ.apply_apply] using this
        subst this; rfl
    let S := (e1.val.support ∪ e2.val.support)ᶜ
    have hScard : S.card = 2 * (n - 2) := by
      rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, e1.prop.2, e2.prop.2, Fintype.card_fin]; omega
    have hSinv : ∀ x ∈ S, σ.val x ∈ S := fun x hx => by
      rw [Finset.mem_compl, Finset.mem_union] at hx ⊢
      rintro (hm | hm)
      · exact hx (Or.inl (by have := h1 (σ.val x) hm; rw [σ.apply_apply] at this; rw [this]; exact e1.apply_mem_support hm))
      · exact hx (Or.inr (by have := h2 (σ.val x) hm; rw [σ.apply_apply] at this; rw [this]; exact e2.apply_mem_support hm))
    let ρ := restrictToSet S σ
    have hρs : ρ.val.support = S := by
      ext x; simp only [Equiv.Perm.mem_support, ρ, restrictToSet_apply]
      by_cases hx : x ∈ S
      · simp only [hx, hSinv x hx, and_self, ↓reduceIte]; exact ⟨fun _ => trivial, fun _ => σ.ne_self x⟩
      · simp only [hx, false_and, ↓reduceIte]; exact ⟨fun hc => hc rfl, False.elim⟩
    refine ⟨⟨ρ.val, ρ.prop.1, by rw [hρs, hScard]⟩, fun x hx => ?_, hρs⟩
    have hxS : x ∈ S := hρs ▸ hx
    simp [ρ, restrictToSet_apply, hxS, hSinv x hxS]
  have hbij : Pset.card = 2 * Eset.card := by
    let rel (E : PartialMatch n (n - 2)) (p : PartialMatch n 1 × PartialMatch n 1) : Prop :=
      E.val.support = (p.1.val.support ∪ p.2.val.support)ᶜ
    have hlhs : ∑ p ∈ Pset, (Eset.filter (fun E => rel E p)).card = Pset.card := by
      have h1 : ∀ p ∈ Pset, (Eset.filter (fun E => rel E p)).card = 1 := fun p hp => by
        obtain ⟨E0, hE0σ, hE0s⟩ := hcompl_pm p hp
        have hsing : Eset.filter (fun E => rel E p) = {E0} := by
          ext E
          simp only [Finset.mem_filter, Finset.mem_singleton, Eset, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hEσ, hEs⟩
            apply Subtype.ext; apply Equiv.Perm.ext; intro x
            by_cases hx : x ∈ E0.val.support
            · have hxE : x ∈ E.val.support := by rw [hEs, ← hE0s]; exact hx
              rw [← hEσ x hxE, ← hE0σ x hx]
            · have hxE : x ∉ E.val.support := by rw [hEs, ← hE0s]; exact hx
              rw [Equiv.Perm.notMem_support.mp hxE, Equiv.Perm.notMem_support.mp hx]
          · rintro rfl; exact ⟨hE0σ, hE0s⟩
        rw [hsing, Finset.card_singleton]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hrhs : ∑ E ∈ Eset, (Pset.filter (fun p => rel E p)).card = 2 * Eset.card := by
      have h2 : ∀ E ∈ Eset, (Pset.filter (fun p => rel E p)).card = 2 := by
        intro E hE
        have hEσ : subMatch E.val σ.val := (Finset.mem_filter.mp hE).2
        -- There are exactly 2 edges of σ outside E.support
        let Rem := Fset.filter (fun e => e.val.support ⊆ E.val.supportᶜ)
        have hRem_card : Rem.card = 2 := by
          have hfib : (E.val.supportᶜ : Finset (Fin (2 * n))).card =
              ∑ e ∈ Rem, (E.val.supportᶜ.filter (fun x => edgeMatch x (σ.val x) (σ.ne_self x).symm = e)).card := by
            refine Finset.card_eq_sum_card_fiberwise fun x hx => ?_
            rw [Finset.mem_coe] at hx ⊢
            have hσx : σ.val x ∈ E.val.supportᶜ := by
              rw [Finset.mem_compl] at hx ⊢; intro hmem
              have := hEσ (σ.val x) hmem; rw [σ.apply_apply] at this
              exact hx (this ▸ E.apply_mem_support hmem)
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (subMatch_edgeMatch_iff _ σ).mpr rfl⟩, ?_⟩
            intro y hy; rw [edgeMatch_val, Equiv.Perm.support_swap (σ.ne_self x).symm] at hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> assumption
          have htwo : ∀ e ∈ Rem, (E.val.supportᶜ.filter (fun x => edgeMatch x (σ.val x) (σ.ne_self x).symm = e)).card = 2 := by
            intro e he
            have heF : subMatch e.val σ.val := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
            have heSub : e.val.support ⊆ E.val.supportᶜ := (Finset.mem_filter.mp he).2
            obtain ⟨u, v, huv, rfl⟩ := e.eq_edgeMatch_of_one
            have hσu := (subMatch_edgeMatch_iff huv σ).mp heF
            have huC : u ∈ E.val.supportᶜ := heSub (by rw [edgeMatch_val, Equiv.Perm.support_swap huv]; simp)
            have hvC : v ∈ E.val.supportᶜ := heSub (by rw [edgeMatch_val, Equiv.Perm.support_swap huv]; simp)
            have hset : E.val.supportᶜ.filter (fun x => edgeMatch x (σ.val x) (σ.ne_self x).symm = edgeMatch u v huv) = {u, v} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨_, hx⟩
                have hsupp : ({x, σ.val x} : Finset (Fin (2 * n))) = {u, v} := by
                  have := congrArg (fun E' : PartialMatch n 1 => E'.val.support) hx
                  simpa [edgeMatch_val, Equiv.Perm.support_swap (σ.ne_self x).symm, Equiv.Perm.support_swap huv] using this
                have : x ∈ ({u, v} : Finset (Fin (2 * n))) := hsupp ▸ by simp
                simpa using this
              · rintro (rfl | rfl)
                · exact ⟨huC, by apply Subtype.ext; simp [edgeMatch_val, hσu]⟩
                · exact ⟨hvC, by apply Subtype.ext; simp [edgeMatch_val, ← hσu, σ.apply_apply, Equiv.swap_comm]⟩
            rw [hset, Finset.card_pair huv]
          rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, Finset.card_compl,
              Fintype.card_fin, E.prop.2] at hfib
          omega
        obtain ⟨e1, e2, h12, hRem_eq⟩ := Finset.card_eq_two.mp hRem_card
        have he1R : e1 ∈ Rem := hRem_eq ▸ by simp
        have he2R : e2 ∈ Rem := hRem_eq ▸ by simp
        have he1F : e1 ∈ Fset := (Finset.mem_filter.mp he1R).1
        have he2F : e2 ∈ Fset := (Finset.mem_filter.mp he2R).1
        have hdisj12 : Disjoint e1.val.support e2.val.support := by
          rw [Finset.disjoint_left]; intro x hx1 hx2; apply h12
          have h1 := (Finset.mem_filter.mp he1F).2
          have h2 := (Finset.mem_filter.mp he2F).2
          obtain ⟨u1, v1, huv1, rfl⟩ := e1.eq_edgeMatch_of_one
          obtain ⟨u2, v2, huv2, rfl⟩ := e2.eq_edgeMatch_of_one
          rw [edgeMatch_val, Equiv.Perm.support_swap huv1] at hx1
          rw [edgeMatch_val, Equiv.Perm.support_swap huv2] at hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          have hσ1 := (subMatch_edgeMatch_iff huv1 σ).mp h1
          have hσ2 := (subMatch_edgeMatch_iff huv2 σ).mp h2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> subst h
          · have : v1 = v2 := by rw [← hσ1, ← hσ2]
            subst this; rfl
          · have : v1 = u2 := by rw [← hσ1, ← hσ2, σ.apply_apply]
            subst this; exact edgeMatch_comm _ _ _
          · have : u1 = v2 := by rw [← hσ2, ← hσ1, σ.apply_apply]
            subst this; exact edgeMatch_comm _ _ _
          · have : u1 = u2 := by have := congrArg σ.val (hσ1.trans hσ2.symm); simpa [σ.apply_apply] using this
            subst this; rfl
        have hunion : e1.val.support ∪ e2.val.support = E.val.supportᶜ :=
          Finset.eq_of_subset_of_card_le
            (Finset.union_subset (Finset.mem_filter.mp he1R).2 (Finset.mem_filter.mp he2R).2)
            (by rw [Finset.card_compl, Fintype.card_fin, E.prop.2,
                    Finset.card_union_of_disjoint hdisj12, e1.prop.2, e2.prop.2]; omega)
        have hset : Pset.filter (fun p => rel E p) = {(e1, e2), (e2, e1)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Pset, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨haF, hbF⟩, hab⟩, hrel⟩
            have haSub : a.val.support ⊆ E.val.supportᶜ := by
              rw [hrel, compl_compl]; exact Finset.subset_union_left
            have hbSub : b.val.support ⊆ E.val.supportᶜ := by
              rw [hrel, compl_compl]; exact Finset.subset_union_right
            have haR : a ∈ ({e1, e2} : Finset _) := hRem_eq ▸ Finset.mem_filter.mpr ⟨haF, haSub⟩
            have hbR : b ∈ ({e1, e2} : Finset _) := hRem_eq ▸ Finset.mem_filter.mpr ⟨hbF, hbSub⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at haR hbR
            rcases haR with rfl | rfl <;> rcases hbR with rfl | rfl
            · exact absurd rfl hab
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hab
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨he1F, he2F⟩, h12⟩, by change E.val.support = (a.val.support ∪ b.val.support)ᶜ; rw [hunion, compl_compl]⟩
            · exact ⟨⟨⟨he2F, he1F⟩, h12.symm⟩, by change E.val.support = (a.val.support ∪ b.val.support)ᶜ; rw [Finset.union_comm, hunion, compl_compl]⟩
        rw [hset, Finset.card_pair (by intro h; exact h12 (congrArg Prod.fst h))]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hswap : ∑ p ∈ Pset, (Eset.filter (fun E => rel E p)).card =
        ∑ E ∈ Eset, (Pset.filter (fun p => rel E p)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    rw [← hlhs, hswap, hrhs]
  rw [← hPcard, hbij]

/-- Valency of the flip graph `A_{[2, 1^{n-2}]}` is `n * (n - 1)`. -/
theorem valency_flipPart {n : ℕ} (hn : 2 ≤ n) : valency n (flipPart n hn) = n * (n - 1) := by
  unfold valency
  let σ := stdPM n
  let Eset := Finset.univ.filter (fun E : PartialMatch n (n - 2) => subMatch E.val σ.val)
  let Nset := Finset.univ.filter (fun τ : PM n => pmRel (flipPart n hn) σ τ)
  have hfib : Nset.card = ∑ E ∈ Eset, (Nset.filter (fun τ => subMatch E.val τ.val)).card := by
    have hsum : ∑ τ ∈ Nset, (Eset.filter (fun E => subMatch E.val τ.val)).card = Nset.card := by
      have h1 : ∀ τ ∈ Nset, (Eset.filter (fun E => subMatch E.val τ.val)).card = 1 := fun τ hτ => by
        obtain ⟨E0, ⟨hE0σ, hE0τ⟩, huniq⟩ := existsUnique_subMatch_of_flip hn (Finset.mem_filter.mp hτ).2
        have hsing : Eset.filter (fun E => subMatch E.val τ.val) = {E0} := by
          ext E; simp only [Finset.mem_filter, Eset, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => huniq E h, fun h => h ▸ ⟨hE0σ, hE0τ⟩⟩
        rw [hsing, Finset.card_singleton]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    rw [← hsum]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  have htwo : ∀ E ∈ Eset, (Nset.filter (fun τ => subMatch E.val τ.val)).card = 2 := by
    intro E hE
    have hEσ : subMatch E.val σ.val := (Finset.mem_filter.mp hE).2
    have hfilt : Nset.filter (fun τ => subMatch E.val τ.val) = (starPM E).erase σ := by
      ext τ
      simp only [Finset.mem_filter, Nset, Finset.mem_univ, true_and, Finset.mem_erase, mem_starPM]
      constructor
      · rintro ⟨hrel, hτ⟩
        refine ⟨?_, hτ⟩
        rintro rfl
        have h4 := (pmRel_flip_iff hn σ σ).mp hrel
        rw [σ.prop.1] at h4; simp at h4
      · rintro ⟨hne, hτ⟩
        exact ⟨pmRel_flip_of_mem_starPM hn E hEσ hτ hne.symm, hτ⟩
    rw [hfilt, Finset.card_erase_of_mem (mem_starPM.mpr hEσ), card_starPM E (by omega)]
    have h2 : n - (n - 2) = 2 := by omega
    rw [h2]; rfl
  rw [hfib, Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  exact card_partialMatch_n_sub_two_in_PM hn σ

/-- Flip-graph Laplacian `L_flip = v_flip • 1 - A_flip`. -/
def L_flip (n : ℕ) (hn : 2 ≤ n) : PMVec n →ₗ[ℝ] PMVec n :=
  (valency n (flipPart n hn) : ℝ) • LinearMap.id - A_op (flipPart n hn)

/-- Dirichlet form identity for any adjacency operator `A_μ`. -/
lemma inner_laplacian_eq_dirichlet {n : ℕ} (μ : Nat.Partition n) (f : PMVec n) :
    (valency n μ : ℝ) * ‖f‖ ^ 2 - inner ℝ f (A_op μ f) =
      (1 / 2 : ℝ) * ∑ σ : PM n, ∑ τ : PM n, if pmRel μ σ τ then (f σ - f τ) ^ 2 else 0 := by
  have hsq : ∑ σ : PM n, ∑ τ : PM n, (if pmRel μ σ τ then (f σ - f τ) ^ 2 else 0) =
      (∑ σ : PM n, ∑ τ : PM n, if pmRel μ σ τ then (f σ) ^ 2 else 0) +
      (∑ σ : PM n, ∑ τ : PM n, if pmRel μ σ τ then (f τ) ^ 2 else 0) -
      2 * (∑ σ : PM n, ∑ τ : PM n, if pmRel μ σ τ then f σ * f τ else 0) := by
    have hstep : ∀ σ τ : PM n, (if pmRel μ σ τ then (f σ - f τ) ^ 2 else 0) =
        (if pmRel μ σ τ then (f σ) ^ 2 else 0) +
        (if pmRel μ σ τ then (f τ) ^ 2 else 0) -
        2 * (if pmRel μ σ τ then f σ * f τ else 0) := fun σ τ => by split_ifs <;> ring
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ σ : PM n, ∑ τ : PM n, (if pmRel μ σ τ then (f σ) ^ 2 else 0) =
      (valency n μ : ℝ) * ‖f‖ ^ 2 := by
    rw [norm_sq_PMVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_pmRel]
  have h2 : ∑ σ : PM n, ∑ τ : PM n, (if pmRel μ σ τ then (f τ) ^ 2 else 0) =
      (valency n μ : ℝ) * ‖f‖ ^ 2 := by
    rw [Finset.sum_comm]
    have hsym : ∀ τ σ : PM n, (if pmRel μ σ τ then (f τ) ^ 2 else 0) =
        if pmRel μ τ σ then (f τ) ^ 2 else 0 := fun τ σ => by
      by_cases h : pmRel μ σ τ
      · simp [h, (pmRel_symm μ σ τ).mp h]
      · simp [h, mt (pmRel_symm μ τ σ).mp h]
    simp_rw [hsym]; exact h1
  have h3 : ∑ σ : PM n, ∑ τ : PM n, (if pmRel μ σ τ then f σ * f τ else 0) =
      inner ℝ f (A_op μ f) := by
    rw [inner_PMVec]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [A_op_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
  rw [hsq, h1, h2, h3]; ring

/-- Restriction of `f : PMVec n` to a 1-edge star `B_e` identified with `PM (n - 1)`. -/
def restrictStar {n : ℕ} (hn : 1 ≤ n) (e : PartialMatch n 1) (f : PMVec n) : PMVec (n - 1) :=
  WithLp.toLp 2 fun σ' => f ((starPM_equiv e hn).symm σ').val

/-- **`Lemma L1` (Flip-Graph Spectral Gap on `W_1`):** `L_flip f = (2n - 1) • f` on `W_1`. -/
theorem L1_flip_gap_W1 {n : ℕ} (hn : 2 ≤ n) {f : PMVec n} (hf : f ∈ W_layer n 1) :
    L_flip n hn f = ((2 * (n : ℝ) - 1)) • f := by
  simp only [L_flip, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
             L0_A_op_W1 hn (flipPart n hn) hf]
  rw [← sub_smul]
  congr 1
  rw [valency_flipPart hn, omegaW1, partCount_flipPart_one hn]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [Nat.cast_mul, hc1, hc2]
  field_simp [hn0, hn1]
  ring

/-- Helper: `starPM_equiv` preserves cycleType of products on a star `B_e`. -/
lemma cycleType_starPM_equiv {n r : ℕ} (hr : r ≤ n) (E : PartialMatch n r)
    (σ₁ σ₂ : { σ : PM n // subMatch E.val σ.val }) :
    ((starPM_equiv E hr σ₁).val * (starPM_equiv E hr σ₂).val).cycleType =
      (σ₁.val.val * σ₂.val.val).cycleType := by
  let τ₁ := starPM_equiv E hr σ₁
  let τ₂ := starPM_equiv E hr σ₂
  let e := complEquivFin E hr
  let π := σ₁.val.val * σ₂.val.val
  let π' := τ₁.val * τ₂.val
  have hfix : ∀ x ∈ E.val.support, π x = x := fun x hx => by
    simp only [π, Equiv.Perm.mul_apply]
    rw [σ₂.prop x hx, σ₁.prop (E.val x) (E.apply_mem_support hx), E.apply_apply]
  have hagree : ∀ (x : { x : Fin (2 * n) // x ∉ E.val.support }),
      e.symm (π' (e x)) = ⟨π x.val, fun hm => by
        have hσ2 : σ₂.val.val x.val ∉ E.val.support := ((starPM_equiv_fpfInv E σ₂).val x).prop
        have hσ1 : σ₁.val.val (σ₂.val.val x.val) ∉ E.val.support :=
          ((starPM_equiv_fpfInv E σ₁).val ⟨σ₂.val.val x.val, hσ2⟩).prop
        exact hσ1 hm⟩ := fun x => by
    apply Subtype.ext
    simp only [π', τ₁, τ₂, starPM_equiv, Equiv.trans_apply, Equiv.Perm.mul_apply,
               FpfInv.congr_val_apply, e, Equiv.symm_apply_apply]
    rfl
  let _ : DecidablePred (fun x : Fin (2 * n) => x ∉ E.val.support) := Classical.decPred _
  have hπ_eq : π = Equiv.Perm.ofSubtype (e.symm.permCongr π') := by
    apply Equiv.Perm.ext; intro x
    by_cases hx : x ∈ E.val.support
    · rw [hfix x hx]
      have hnx : ¬ (x ∉ E.val.support) := not_not.mpr hx
      exact (Equiv.Perm.ofSubtype_apply_of_not_mem (e.symm.permCongr π') hnx).symm
    · rw [Equiv.Perm.ofSubtype_apply_of_mem (e.symm.permCongr π') hx]
      simpa [Equiv.permCongr_apply] using (congrArg Subtype.val (hagree ⟨x, hx⟩)).symm
  change π'.cycleType = π.cycleType
  rw [hπ_eq, Equiv.Perm.cycleType_ofSubtype]
  -- (e.symm.permCongr π').cycleType = π'.cycleType
  rw [Equiv.Perm.cycleType_def, Equiv.Perm.cycleType_def]
  have hcyc_congr : ∀ {α β : Type} (φ : α ≃ β) {g : Equiv.Perm α}, g.IsCycle → (φ.permCongr g).IsCycle := by
    intro α β φ g ⟨x, hx, hsame⟩
    refine ⟨φ x, by simp [Equiv.permCongr_apply, hx], fun y hy => ?_⟩
    have hy' : g (φ.symm y) ≠ φ.symm y := fun h => hy (by simp [Equiv.permCongr_apply, h])
    obtain ⟨k, hk⟩ := hsame hy'
    refine ⟨k, ?_⟩
    let ψ : Equiv.Perm α →* Equiv.Perm β :=
      { toFun := φ.permCongr
        map_one' := by ext z; simp [Equiv.permCongr_apply]
        map_mul' := fun a b => by ext z; simp [Equiv.permCongr_apply] }
    have hpow : ∀ m : ℤ, ((φ.permCongr g) ^ m) (φ x) = φ ((g ^ m) x) := fun m => by
      have hm : ψ (g ^ m) = (ψ g) ^ m := map_zpow ψ g m
      simpa [ψ, Equiv.permCongr_apply] using congrArg (fun p : Equiv.Perm β => p (φ x)) hm.symm
    rw [hpow, hk, φ.apply_symm_apply]
  have hfactors : (e.symm.permCongr π').cycleFactorsFinset =
      π'.cycleFactorsFinset.map ⟨e.symm.permCongr, e.symm.permCongr.injective⟩ := by
    ext c
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hc
      refine ⟨e.permCongr c, ?_, by ext y; simp [Equiv.permCongr_apply]⟩
      rw [Equiv.Perm.mem_cycleFactorsFinset_iff] at hc ⊢
      refine ⟨hcyc_congr e hc.1, fun a ha => ?_⟩
      have ha' : e.symm a ∈ c.support := by
        rw [Equiv.Perm.mem_support] at ha ⊢
        intro hfix; apply ha; simp [Equiv.permCongr_apply, hfix]
      have hc1 := hc.2 (e.symm a) ha'
      simpa [Equiv.permCongr_apply] using congrArg e hc1
    · rintro ⟨d, hd, rfl⟩
      rw [Equiv.Perm.mem_cycleFactorsFinset_iff] at hd ⊢
      refine ⟨hcyc_congr e.symm hd.1, fun a ha => ?_⟩
      have ha' : e a ∈ d.support := by
        rw [Equiv.Perm.mem_support] at ha ⊢
        intro hfix; apply ha; simp [Equiv.permCongr_apply, hfix]
      have hd1 := hd.2 (e a) ha'
      simpa [Equiv.permCongr_apply] using congrArg e.symm hd1
  rw [hfactors, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun d _ => ?_
  change d.support.card = (e.symm.permCongr d).support.card
  symm
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx; rw [Equiv.Perm.mem_support] at hx ⊢
    intro h; apply hx; simp [Equiv.permCongr_apply, h]
  · intro x₁ _ x₂ _ h; exact e.injective h
  · intro y hy; refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [Equiv.Perm.mem_support] at hy ⊢
    intro h; apply hy; exact e.symm.injective (by simpa [Equiv.permCongr_apply] using h)

/-- Restriction of `f ∈ W_ge n (k + 1)` to any 1-edge star `B_e` lies in `W_ge (n - 1) k`. -/
theorem restrictStar_mem_W_ge {n k : ℕ} (hn : 1 ≤ n) (e : PartialMatch n 1) {f : PMVec n}
    (hf : f ∈ W_ge n (k + 1)) : restrictStar hn e f ∈ W_ge (n - 1) k := by
  cases k with
  | zero => trivial
  | succ k =>
    rw [mem_W_ge_succ_iff] at hf ⊢
    ext E'
    -- Lift E' : PartialMatch (n - 1) k on e.supportᶜ and combine with e to get PartialMatch n (k + 1)
    let cEq := complEquivFin e hn
    let E'_sub : Equiv.Perm { x : Fin (2 * n) // x ∉ e.val.support } := cEq.symm.permCongr E'.val
    let E_lift : Equiv.Perm (Fin (2 * n)) := e.val * Equiv.Perm.ofSubtype E'_sub
    have hdisj : Disjoint e.val (Equiv.Perm.ofSubtype E'_sub) := by
      rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
      intro x hx1 hx2
      rw [Equiv.Perm.mem_support] at hx2
      apply hx2
      exact Equiv.Perm.ofSubtype_apply_of_not_mem E'_sub (not_not.mpr hx1)
    have hE'_sq : E'_sub * E'_sub = 1 := by
      apply Equiv.Perm.ext; intro x
      simp [E'_sub, Equiv.Perm.mul_apply, Equiv.permCongr_apply, E'.apply_apply]
    have hE_sq : E_lift * E_lift = 1 := by
      have h1 : E_lift * E_lift = e.val * e.val := by
        calc E_lift * E_lift
            = e.val * ((Equiv.Perm.ofSubtype E'_sub * e.val) * Equiv.Perm.ofSubtype E'_sub) := by
                simp only [E_lift]; group
          _ = e.val * ((e.val * Equiv.Perm.ofSubtype E'_sub) * Equiv.Perm.ofSubtype E'_sub) := by
                rw [hdisj.commute.symm.eq]
          _ = e.val * e.val * (Equiv.Perm.ofSubtype (E'_sub * E'_sub)) := by
                rw [map_mul]; group
          _ = e.val * e.val := by rw [hE'_sq, map_one, mul_one]
      rw [h1]; exact e.prop.1
    have hcard_sub : (Equiv.Perm.ofSubtype E'_sub).support.card = 2 * k := by
      rw [← Equiv.Perm.sum_cycleType, Equiv.Perm.cycleType_ofSubtype, Equiv.Perm.sum_cycleType]
      have hbij : E'_sub.support.card = E'.val.support.card := by
        refine Finset.card_bij (fun x _ => cEq x) ?_ ?_ ?_
        · intro x hx; rw [Equiv.Perm.mem_support] at hx ⊢
          intro h; apply hx; simp [E'_sub, Equiv.permCongr_apply, h]
        · intro x₁ _ x₂ _ h; exact cEq.injective h
        · intro y hy; refine ⟨cEq.symm y, ?_, cEq.apply_symm_apply y⟩
          rw [Equiv.Perm.mem_support] at hy ⊢
          intro h; apply hy; exact cEq.symm.injective (by simpa [E'_sub, Equiv.permCongr_apply] using h)
      rw [hbij, E'.prop.2]
    let E : PartialMatch n (k + 1) :=
      ⟨E_lift, hE_sq, by rw [hdisj.card_support_mul, e.prop.2, hcard_sub]; omega⟩
    have h0 : N_op n (k + 1) f E = 0 := congrFun hf E
    rw [N_op_apply] at h0 ⊢
    change ∑ σ ∈ starPM E', restrictStar hn e f σ = 0
    rw [← h0]
    refine Finset.sum_bij (fun σ' _ => ((starPM_equiv e hn).symm σ').val) ?_ ?_ ?_ ?_
    · intro σ' hσ'
      rw [mem_starPM] at hσ' ⊢
      intro x hx
      have hsupp_eq : E.val.support = e.val.support ∪ (Equiv.Perm.ofSubtype E'_sub).support :=
        hdisj.support_mul
      rw [hsupp_eq, Finset.mem_union] at hx
      rcases hx with hxe | hxsub
      · have hfix : Equiv.Perm.ofSubtype E'_sub x = x :=
          Equiv.Perm.ofSubtype_apply_of_not_mem E'_sub (not_not.mpr hxe)
        change ((starPM_equiv e hn).symm σ').val.val x = e.val (Equiv.Perm.ofSubtype E'_sub x)
        rw [hfix]
        exact ((starPM_equiv e hn).symm σ').prop x hxe
      · have hxnot : x ∉ e.val.support := Finset.disjoint_right.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj) hxsub
        have he_fix : ∀ y ∉ e.val.support, e.val y = y := fun y hy => Equiv.Perm.notMem_support.mp hy
        have hcEq_mem : cEq ⟨x, hxnot⟩ ∈ E'.val.support := by
          rw [Equiv.Perm.mem_support] at hxsub ⊢
          intro hfix; apply hxsub
          rw [Equiv.Perm.ofSubtype_apply_of_mem E'_sub hxnot]
          simp [E'_sub, Equiv.permCongr_apply, hfix]
        have hσ'x := hσ' (cEq ⟨x, hxnot⟩) hcEq_mem
        change ((starPM_equiv e hn).symm σ').val.val x = e.val (Equiv.Perm.ofSubtype E'_sub x)
        rw [Equiv.Perm.ofSubtype_apply_of_mem E'_sub hxnot, he_fix _ (E'_sub ⟨x, hxnot⟩).prop]
        have hval : ((starPM_equiv e hn).symm σ').val.val x =
            (cEq.symm (σ'.val (cEq ⟨x, hxnot⟩))).val := by
          simp [starPM_equiv, starPM_equiv_fpfInv, FpfInv.congr, cEq, he_fix x hxnot]
        rw [hval, hσ'x]
        simp [E'_sub, Equiv.permCongr_apply]
    · intro σ₁' _ σ₂' _ h
      exact (starPM_equiv e hn).symm.injective (Subtype.ext h)
    · intro σ hσ
      rw [mem_starPM] at hσ
      have he_sub : subMatch e.val σ.val := fun x hx => by
        have hxE : x ∈ E.val.support := by
          rw [show E.val.support = e.val.support ∪ (Equiv.Perm.ofSubtype E'_sub).support from hdisj.support_mul]
          exact Finset.mem_union_left _ hx
        have hfix : Equiv.Perm.ofSubtype E'_sub x = x :=
          Equiv.Perm.ofSubtype_apply_of_not_mem E'_sub (not_not.mpr hx)
        simpa [E, E_lift, Equiv.Perm.mul_apply, hfix] using hσ x hxE
      refine ⟨starPM_equiv e hn ⟨σ, he_sub⟩, ?_, by simp⟩
      rw [mem_starPM]
      intro y hy
      let x := (cEq.symm y).val
      have hxnot : x ∉ e.val.support := (cEq.symm y).prop
      have hxE : x ∈ E.val.support := by
        rw [show E.val.support = e.val.support ∪ (Equiv.Perm.ofSubtype E'_sub).support from hdisj.support_mul]
        refine Finset.mem_union_right _ ?_
        rw [Equiv.Perm.mem_support, Equiv.Perm.ofSubtype_apply_of_mem E'_sub hxnot]
        intro hfix
        apply Equiv.Perm.mem_support.mp hy
        have := congrArg cEq (Subtype.ext hfix)
        simpa [E'_sub, Equiv.permCongr_apply, x] using this
      have hσx := hσ x hxE
      have he_fix : e.val (Equiv.Perm.ofSubtype E'_sub x) = Equiv.Perm.ofSubtype E'_sub x := by
        rw [Equiv.Perm.ofSubtype_apply_of_mem E'_sub hxnot]
        exact Equiv.Perm.notMem_support.mp (E'_sub ⟨x, hxnot⟩).prop
      change cEq ⟨σ.val x, _⟩ = E'.val y
      have h1 : σ.val x = (E'_sub ⟨x, hxnot⟩).val := by
        rw [← Equiv.Perm.ofSubtype_apply_of_mem E'_sub hxnot, ← he_fix]
        simpa [E, E_lift, Equiv.Perm.mul_apply] using hσx
      have h2 : (⟨σ.val x, (starPM_equiv_fpfInv e ⟨σ, he_sub⟩).val ⟨x, hxnot⟩ |>.prop⟩ :
          { z : Fin (2 * n) // z ∉ e.val.support }) = E'_sub ⟨x, hxnot⟩ := Subtype.ext h1
      rw [h2]; simp [E'_sub, Equiv.permCongr_apply, x]
    · intro σ' _; rfl

/-- **`Lemma L1` (Flip-Graph Spectral Gap on `W_ge 2` & `W_ge 1`):**
    For all `n ≥ 2` and `f ∈ W_ge n 1`, `⟪f, L_flip f⟫ ≥ (2n - 1) * ‖f‖²`;
    and for `n ≥ 3` and `f ∈ W_ge n 2`, `(2n - 4) * ⟪f, L_flip f⟫ ≥ 2n * (2n - 3) * ‖f‖²`. -/
theorem L1_flip_gap_Wge1 :
    ∀ (n : ℕ) (hn : 2 ≤ n) (f : PMVec n),
      (f ∈ W_ge n 1 → ((2 * (n : ℝ) - 1)) * ‖f‖ ^ 2 ≤ inner ℝ f (L_flip n hn f)) ∧
      (3 ≤ n → f ∈ W_ge n 2 →
        (2 * (n : ℝ) * (2 * (n : ℝ) - 3)) * ‖f‖ ^ 2 ≤
          (2 * (n : ℝ) - 4) * inner ℝ f (L_flip n hn f)) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro hn
    have hWge2 : ∀ (hn3 : 3 ≤ m + 1) (f : PMVec (m + 1)), f ∈ W_ge (m + 1) 2 →
        (2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) - 3)) * ‖f‖ ^ 2 ≤
          (2 * ((m + 1 : ℕ) : ℝ) - 4) * inner ℝ f (L_flip (m + 1) hn f) := by
      intro hn3 f hf
      have hm2 : 2 ≤ m := by omega
      have h1 : 1 ≤ m + 1 := by omega
      -- Sum Dirichlet forms over all 2(m+1) vertices v and partners u ≠ v (i.e., 2 * ∑_{e ∈ M_1})
      have hstar_norm : ∑ e : PartialMatch (m + 1) 1, ‖restrictStar h1 e f‖ ^ 2 =
          ((m + 1 : ℕ) : ℝ) * ‖f‖ ^ 2 := by
        simp_rw [norm_sq_PMVec]
        have hstep : ∀ e : PartialMatch (m + 1) 1,
            ∑ σ' : PM (m + 1 - 1), (restrictStar h1 e f σ') ^ 2 = ∑ σ : PM (m + 1), if subMatch e.val σ.val then (f σ) ^ 2 else 0 := by
          intro e
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun σ' _ => ((starPM_equiv e h1).symm σ').val) ?_ ?_ ?_ ?_
          · intro σ' _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((starPM_equiv e h1).symm σ').prop⟩
          · intro a _ b _ h; exact (starPM_equiv e h1).symm.injective (Subtype.ext h)
          · intro σ hσ; exact ⟨starPM_equiv e h1 ⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _, by simp [Equiv.symm_apply_apply]⟩
          · intro σ' _; rfl
        simp_rw [hstep]; rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_edges_in_PM σ]
      have hstar_dir : ∑ e : PartialMatch (m + 1) 1,
          inner ℝ (restrictStar h1 e f) (L_flip m hm2 (restrictStar h1 e f)) =
          (((m + 1 : ℕ) : ℝ) - 2) * inner ℝ f (L_flip (m + 1) hn f) := by
        have hL : ∀ {k : ℕ} (hk : 2 ≤ k) (g : PMVec k),
            inner ℝ g (L_flip k hk g) = (valency k (flipPart k hk) : ℝ) * ‖g‖ ^ 2 - inner ℝ g (A_op (flipPart k hk) g) := by
          intro k hk g
          simp only [L_flip, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
                     inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        simp_rw [hL hm2, hL hn, inner_laplacian_eq_dirichlet]
        rw [← Finset.mul_sum]
        have hinner_sum : ∑ e : PartialMatch (m + 1) 1, ∑ σ' : PM m, ∑ τ' : PM m,
            (if pmRel (flipPart m hm2) σ' τ' then (restrictStar h1 e f σ' - restrictStar h1 e f τ') ^ 2 else 0) =
            ∑ σ : PM (m + 1), ∑ τ : PM (m + 1),
              if pmRel (flipPart (m + 1) hn) σ τ then (((m + 1 : ℕ) : ℝ) - 2) * (f σ - f τ) ^ 2 else 0 := by
          have hstep : ∀ e : PartialMatch (m + 1) 1,
              ∑ σ' : PM m, ∑ τ' : PM m,
                (if pmRel (flipPart m hm2) σ' τ' then (restrictStar h1 e f σ' - restrictStar h1 e f τ') ^ 2 else 0) =
              ∑ σ : PM (m + 1), ∑ τ : PM (m + 1),
                if subMatch e.val σ.val ∧ subMatch e.val τ.val ∧ pmRel (flipPart (m + 1) hn) σ τ
                then (f σ - f τ) ^ 2 else 0 := by
            intro e
            let Φ := (starPM_equiv e h1).symm
            have hrel_iff : ∀ σ' τ' : PM m,
                pmRel (flipPart m hm2) σ' τ' ↔ pmRel (flipPart (m + 1) hn) (Φ σ').val (Φ τ').val := by
              intro σ' τ'
              unfold pmRel
              rw [doubleGe2_flipPart hm2, doubleGe2_flipPart hn]
              have hc := cycleType_starPM_equiv h1 e (Φ σ') (Φ τ')
              have hinv1 : starPM_equiv e h1 (Φ σ') = σ' := Equiv.apply_symm_apply _ _
              have hinv2 : starPM_equiv e h1 (Φ τ') = τ' := Equiv.apply_symm_apply _ _
              rw [hinv1, hinv2] at hc
              rw [hc]
            have h1' : ∑ σ' : PM m, ∑ τ' : PM m,
                (if pmRel (flipPart m hm2) σ' τ' then (restrictStar h1 e f σ' - restrictStar h1 e f τ') ^ 2 else 0) =
                ∑ σ ∈ starPM e, ∑ τ ∈ starPM e,
                  if pmRel (flipPart (m + 1) hn) σ τ then (f σ - f τ) ^ 2 else 0 := by
              refine Finset.sum_bij (fun σ' _ => (Φ σ').val)
                (fun σ' _ => mem_starPM.mpr (Φ σ').prop)
                (fun a _ b _ h => Φ.injective (Subtype.ext h))
                (fun σ hσ => ⟨starPM_equiv e h1 ⟨σ, mem_starPM.mp hσ⟩, Finset.mem_univ _, by simp [Φ]⟩)
                (fun σ' _ => ?_)
              refine Finset.sum_bij (fun τ' _ => (Φ τ').val)
                (fun τ' _ => mem_starPM.mpr (Φ τ').prop)
                (fun a _ b _ h => Φ.injective (Subtype.ext h))
                (fun τ hτ => ⟨starPM_equiv e h1 ⟨τ, mem_starPM.mp hτ⟩, Finset.mem_univ _, by simp [Φ]⟩)
                (fun τ' _ => ?_)
              by_cases hr : pmRel (flipPart m hm2) σ' τ'
              · simp [hr, (hrel_iff σ' τ').mp hr, restrictStar, Φ]
              · simp [hr, mt (hrel_iff σ' τ').mpr hr]
            rw [h1']
            simp_rw [starPM, Finset.sum_filter]
            refine Finset.sum_congr rfl fun σ _ => ?_
            by_cases hs : subMatch e.val σ.val
            · simp only [hs, true_and, ↓reduceIte]
              refine Finset.sum_congr rfl fun τ _ => by
                by_cases ht : subMatch e.val τ.val <;> by_cases hr : pmRel (flipPart (m + 1) hn) σ τ <;>
                  simp [ht, hr]
            · simp [hs]
          simp_rw [hstep]
          rw [Finset.sum_comm]
          have hswap : ∀ σ : PM (m + 1),
              ∑ e : PartialMatch (m + 1) 1, ∑ τ : PM (m + 1),
                (if subMatch e.val σ.val ∧ subMatch e.val τ.val ∧ pmRel (flipPart (m + 1) hn) σ τ
                 then (f σ - f τ) ^ 2 else 0) =
              ∑ τ : PM (m + 1), if pmRel (flipPart (m + 1) hn) σ τ
                then (((m + 1 : ℕ) : ℝ) - 2) * (f σ - f τ) ^ 2 else 0 := by
            intro σ
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ => ?_
            by_cases hr : pmRel (flipPart (m + 1) hn) σ τ
            · simp only [hr, and_true, ↓reduceIte]
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                  card_shared_edges (flipPart (m + 1) hn) hr, partCount_flipPart_one hn]
              have hcast : ((m + 1 - 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - 2 := by
                rw [Nat.cast_sub (by omega)]; push_cast; ring
              rw [hcast]
            · simp [hr]
          exact Finset.sum_congr rfl fun σ _ => hswap σ
        rw [hinner_sum]
        have hpull : ∑ σ : PM (m + 1), ∑ τ : PM (m + 1),
            (if pmRel (flipPart (m + 1) hn) σ τ then (((m + 1 : ℕ) : ℝ) - 2) * (f σ - f τ) ^ 2 else 0) =
            (((m + 1 : ℕ) : ℝ) - 2) * ∑ σ : PM (m + 1), ∑ τ : PM (m + 1),
              if pmRel (flipPart (m + 1) hn) σ τ then (f σ - f τ) ^ 2 else 0 := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
        rw [hpull]; ring
      have hge_sum : ((2 * (m : ℝ) - 1)) * ∑ e : PartialMatch (m + 1) 1, ‖restrictStar h1 e f‖ ^ 2 ≤
          ∑ e : PartialMatch (m + 1) 1, inner ℝ (restrictStar h1 e f) (L_flip m hm2 (restrictStar h1 e f)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ => ?_
        exact (ih hm2 (restrictStar h1 e f)).1 (restrictStar_mem_W_ge h1 e hf)
      rw [hstar_norm, hstar_dir] at hge_sum
      push_cast at hge_sum ⊢
      linarith
    intro f
    refine ⟨fun hf => ?_, fun hn3 hf => hWge2 hn3 f hf⟩
    by_cases hm1 : m + 1 = 2
    · have hfW1 : f ∈ W_layer (m + 1) 1 := by
        refine ⟨?_, hf⟩
        have hm_eq : m = 1 := by omega
        subst hm_eq
        rw [show W_le (1 + 1) 1 = ⊤ from W_le_top (n := 1 + 1) (by omega)]; trivial
      rw [L1_flip_gap_W1 hn hfW1, inner_smul_right, real_inner_self_eq_norm_sq]
    · have hn3 : 3 ≤ m + 1 := by omega
      obtain ⟨f1, hf1_le, f2, hf2_ge, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W_le (m + 1) 1) f
      have hf2_ge2 : f2 ∈ W_ge (m + 1) 2 := hf2_ge
      have hf1_W1 : f1 ∈ W_layer (m + 1) 1 := by
        refine ⟨hf1_le, ?_⟩
        have hf2_ge1 : f2 ∈ W_ge (m + 1) 1 := W_ge_anti (r := 1) (s := 2) (by omega) (by omega) hf2_ge2
        have : f1 = (f1 + f2) - f2 := by abel
        rw [this]
        exact Submodule.sub_mem _ hf hf2_ge1
      have horth12 : inner ℝ f1 f2 = 0 := hf2_ge f1 hf1_le
      have horth21 : inner ℝ f2 f1 = 0 := by rw [real_inner_comm]; exact horth12
      have hLf1 : L_flip (m + 1) hn f1 = (2 * ((m + 1 : ℕ) : ℝ) - 1) • f1 := L1_flip_gap_W1 hn hf1_W1
      have hLf2_mem : L_flip (m + 1) hn f2 ∈ W_ge (m + 1) 2 := by
        simp only [L_flip, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hf2_ge2) (A_op_mapsTo_W_ge (by omega) _ hf2_ge2)
      have hcross1 : inner ℝ f1 (L_flip (m + 1) hn f2) = 0 := hLf2_mem f1 hf1_le
      have hcross2 : inner ℝ f2 (L_flip (m + 1) hn f1) = 0 := by
        rw [hLf1, inner_smul_right, horth21, mul_zero]
      have hnorm_add : ‖f1 + f2‖ ^ 2 = ‖f1‖ ^ 2 + ‖f2‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            inner_add_left, inner_add_right, inner_add_right, horth12, horth21]; ring
      have hquad_add : inner ℝ (f1 + f2) (L_flip (m + 1) hn (f1 + f2)) =
          (2 * ((m + 1 : ℕ) : ℝ) - 1) * ‖f1‖ ^ 2 + inner ℝ f2 (L_flip (m + 1) hn f2) := by
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, hcross1, hcross2, hLf1,
            inner_smul_right, real_inner_self_eq_norm_sq]; ring
      have hf2_bnd := hWge2 hn3 f2 hf2_ge2
      have hden_pos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) - 4 := by
        have : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn3
        linarith
      have hstrict : (2 * ((m + 1 : ℕ) : ℝ) - 1) * (2 * ((m + 1 : ℕ) : ℝ) - 4) ≤
          2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) - 3) := by
        have : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn3
        nlinarith
      have hf2_ge_gap : (2 * ((m + 1 : ℕ) : ℝ) - 1) * ‖f2‖ ^ 2 ≤ inner ℝ f2 (L_flip (m + 1) hn f2) := by
        have hmul : (2 * ((m + 1 : ℕ) : ℝ) - 4) * ((2 * ((m + 1 : ℕ) : ℝ) - 1) * ‖f2‖ ^ 2) ≤
            (2 * ((m + 1 : ℕ) : ℝ) - 4) * inner ℝ f2 (L_flip (m + 1) hn f2) := by
          have hn2_nonneg : (0 : ℝ) ≤ ‖f2‖ ^ 2 := sq_nonneg _
          nlinarith
        exact le_of_mul_le_mul_left hmul hden_pos
      rw [hnorm_add, hquad_add]; linarith

/-- **`Lemma L4` (Edge-Disjoint `K_3` Lower Bound on `A_flip`):**
    For all `n ≥ 2` and `f : PMVec n`, `⟪f, A_flip f⟫ ≥ -(1 / 2) * v_flip * ‖f‖²`. -/
theorem A_flip_K3_lower_bound {n : ℕ} (hn : 2 ≤ n) (f : PMVec n) :
    -(1 / 2 : ℝ) * (valency n (flipPart n hn) : ℝ) * ‖f‖ ^ 2 ≤
      inner ℝ f (A_op (flipPart n hn) f) := by
  have hsum_sq : (0 : ℝ) ≤ ∑ E : PartialMatch n (n - 2), (∑ σ ∈ starPM E, f σ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ E : PartialMatch n (n - 2), (∑ σ ∈ starPM E, f σ) ^ 2 =
      ((valency n (flipPart n hn) : ℝ) / 2) * ‖f‖ ^ 2 + inner ℝ f (A_op (flipPart n hn) f) := by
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
      have h2 := card_partialMatch_n_sub_two_in_PM hn σ
      have h2R : (2 : ℝ) * ((Finset.univ.filter (fun E : PartialMatch n (n - 2) => subMatch E.val σ.val)).card : ℝ) =
          ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h2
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
      simp_rw [h1]
      rw [Finset.sum_comm]
      rw [inner_PMVec]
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
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hrel, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun E _ => ?_
        have hnot : ¬ (subMatch E.val σ.val ∧ subMatch E.val τ.val ∧ σ ≠ τ) := fun hc =>
          hrel (pmRel_flip_of_mem_starPM hn E hc.1 hc.2.1 hc.2.2)
        simp [hnot]
    rw [hdiag_tot, hoff_tot]
  linarith

/-- Peel one part of size `1` from `μ : Nat.Partition n`. -/
def peelOne {n : ℕ} (μ : Nat.Partition n) (h1 : 1 ∈ μ.parts) : Nat.Partition (n - 1) where
  parts := μ.parts.erase 1
  parts_pos := fun h => μ.parts_pos (Multiset.mem_of_mem_erase h)
  parts_sum := by
    have hsum := congrArg Multiset.sum (Multiset.cons_erase h1)
    rw [Multiset.sum_cons, μ.parts_sum] at hsum
    omega

lemma doubleGe2_peelOne {n : ℕ} (μ : Nat.Partition n) (h1 : 1 ∈ μ.parts) :
    doubleGe2 (peelOne μ h1) = doubleGe2 μ := by
  unfold doubleGe2 peelOne
  have hfilt : (μ.parts.erase 1).filter (· ≥ 2) = μ.parts.filter (· ≥ 2) := by
    have hcons := congrArg (Multiset.filter (· ≥ 2)) (Multiset.cons_erase h1)
    simpa [Multiset.filter_cons] using hcons
  rw [hfilt]

lemma partCount_peelOne_one {n : ℕ} (μ : Nat.Partition n) (h1 : 1 ∈ μ.parts) :
    partCount (peelOne μ h1) 1 = partCount μ 1 - 1 := by
  simp [partCount, peelOne, Multiset.count_erase_self]

/-- Valency 1-part peeling identity: `r_1(μ) * v_μ = n * v_{μ'}`. -/
theorem valency_peelOne {n : ℕ} (hn : 1 ≤ n) (μ : Nat.Partition n) (h1 : 1 ∈ μ.parts) :
    partCount μ 1 * valency n μ = n * valency (n - 1) (peelOne μ h1) := by
  let σ := stdPM n
  have hlhs : ∑ τ ∈ Finset.univ.filter (fun τ : PM n => pmRel μ σ τ),
      (Finset.univ.filter (fun e : PartialMatch n 1 => subMatch e.val σ.val ∧ subMatch e.val τ.val)).card =
      partCount μ 1 * valency n μ := by
    rw [Finset.sum_congr rfl fun τ hτ => card_shared_edges μ (Finset.mem_filter.mp hτ).2,
        Finset.sum_const, smul_eq_mul, card_filter_pmRel, mul_comm]
  have hrhs : ∑ e ∈ Finset.univ.filter (fun e : PartialMatch n 1 => subMatch e.val σ.val),
      (Finset.univ.filter (fun τ : PM n => pmRel μ σ τ ∧ subMatch e.val τ.val)).card =
      n * valency (n - 1) (peelOne μ h1) := by
    have hterm : ∀ e ∈ Finset.univ.filter (fun e : PartialMatch n 1 => subMatch e.val σ.val),
        (Finset.univ.filter (fun τ : PM n => pmRel μ σ τ ∧ subMatch e.val τ.val)).card =
          valency (n - 1) (peelOne μ h1) := by
      intro e he
      have heσ : subMatch e.val σ.val := (Finset.mem_filter.mp he).2
      rw [← card_filter_pmRel (peelOne μ h1) (starPM_equiv e hn ⟨σ, heσ⟩)]
      refine Finset.card_bij (fun τ hτ => starPM_equiv e hn ⟨τ, (Finset.mem_filter.mp hτ).2.2⟩) ?_ ?_ ?_
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        unfold pmRel at hτ ⊢
        rw [cycleType_starPM_equiv hn e ⟨σ, heσ⟩ ⟨τ, hτ.2⟩, doubleGe2_peelOne μ h1]
        exact hτ.1
      · intro τ₁ h₁ τ₂ h₂ heq
        exact congrArg Subtype.val ((starPM_equiv e hn).injective heq)
      · intro τ' hτ'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
        refine ⟨((starPM_equiv e hn).symm τ').val, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ((starPM_equiv e hn).symm τ').prop⟩
        unfold pmRel at hτ' ⊢
        rw [← doubleGe2_peelOne μ h1, ← cycleType_starPM_equiv hn e ⟨σ, heσ⟩ ((starPM_equiv e hn).symm τ')]
        simpa using hτ'
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_edges_in_PM σ]
  have hswap : ∑ τ ∈ Finset.univ.filter (fun τ : PM n => pmRel μ σ τ),
      (Finset.univ.filter (fun e : PartialMatch n 1 => subMatch e.val σ.val ∧ subMatch e.val τ.val)).card =
      ∑ e ∈ Finset.univ.filter (fun e : PartialMatch n 1 => subMatch e.val σ.val),
      (Finset.univ.filter (fun τ : PM n => pmRel μ σ τ ∧ subMatch e.val τ.val)).card := by
    simp_rw [Finset.card_filter, Finset.sum_filter]
    have h1 : ∀ τ : PM n,
        (if pmRel μ σ τ then ∑ e : PartialMatch n 1, if subMatch e.val σ.val ∧ subMatch e.val τ.val then 1 else 0 else 0) =
        ∑ e : PartialMatch n 1, if pmRel μ σ τ ∧ subMatch e.val σ.val ∧ subMatch e.val τ.val then 1 else 0 := fun τ => by
      by_cases h : pmRel μ σ τ <;> simp [h]
    have h2 : ∀ e : PartialMatch n 1,
        (if subMatch e.val σ.val then ∑ τ : PM n, if pmRel μ σ τ ∧ subMatch e.val τ.val then 1 else 0 else 0) =
        ∑ τ : PM n, if pmRel μ σ τ ∧ subMatch e.val σ.val ∧ subMatch e.val τ.val then 1 else 0 := fun e => by
      by_cases h : subMatch e.val σ.val
      · simp only [h, true_and, ↓reduceIte]
      · simp [h]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  rw [← hlhs, hswap, hrhs]

/-- **`Lemma L4` (1-Part Peeling Bilinear Identity):**
    `r_1(μ) * ⟪g, A_μ f⟫ = ∑_{e ∈ M_1} ⟪g|_{B_e}, A_{μ'} f|_{B_e}⟫`. -/
theorem L4_one_part_peeling_bilinear {n : ℕ} (hn : 1 ≤ n) (μ : Nat.Partition n) (h1 : 1 ∈ μ.parts)
    (g f : PMVec n) :
    (partCount μ 1 : ℝ) * inner ℝ g (A_op μ f) =
      ∑ e : PartialMatch n 1, inner ℝ (restrictStar hn e g) (A_op (peelOne μ h1) (restrictStar hn e f)) := by
  have hterm : ∀ e : PartialMatch n 1,
      inner ℝ (restrictStar hn e g) (A_op (peelOne μ h1) (restrictStar hn e f)) =
        ∑ σ : PM n, ∑ τ : PM n,
          if subMatch e.val σ.val ∧ subMatch e.val τ.val ∧ pmRel μ σ τ then g σ * f τ else 0 := by
    intro e
    let Φ := (starPM_equiv e hn).symm
    rw [inner_PMVec]
    simp_rw [A_op_apply, Finset.mul_sum]
    have hrel_iff : ∀ σ' τ' : PM (n - 1),
        pmRel (peelOne μ h1) σ' τ' ↔ pmRel μ (Φ σ').val (Φ τ').val := fun σ' τ' => by
      unfold pmRel
      have hc := cycleType_starPM_equiv hn e (Φ σ') (Φ τ')
      rw [doubleGe2_peelOne μ h1]
      simpa [Φ] using congrArg (· = doubleGe2 μ) hc
    have h1' : ∑ σ' : PM (n - 1), ∑ τ' : PM (n - 1),
        restrictStar hn e g σ' * (if pmRel (peelOne μ h1) σ' τ' then restrictStar hn e f τ' else 0) =
        ∑ σ ∈ starPM e, ∑ τ ∈ starPM e, if pmRel μ σ τ then g σ * f τ else 0 := by
      refine Finset.sum_bij (fun σ' _ => (Φ σ').val)
        (fun σ' _ => mem_starPM.mpr (Φ σ').prop)
        (fun a _ b _ h => Φ.injective (Subtype.ext h))
        (fun σ hσ => ⟨starPM_equiv e hn ⟨σ, mem_starPM.mp hσ⟩, Finset.mem_univ _, by simp [Φ]⟩)
        (fun σ' _ => ?_)
      refine Finset.sum_bij (fun τ' _ => (Φ τ').val)
        (fun τ' _ => mem_starPM.mpr (Φ τ').prop)
        (fun a _ b _ h => Φ.injective (Subtype.ext h))
        (fun τ hτ => ⟨starPM_equiv e hn ⟨τ, mem_starPM.mp hτ⟩, Finset.mem_univ _, by simp [Φ]⟩)
        (fun τ' _ => ?_)
      by_cases hr : pmRel (peelOne μ h1) σ' τ'
      · simp [hr, (hrel_iff σ' τ').mp hr, restrictStar, Φ]
      · simp [hr, mt (hrel_iff σ' τ').mpr hr]
    rw [h1']
    simp_rw [starPM, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hs : subMatch e.val σ.val
    · simp only [hs, true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun τ _ => by
        by_cases ht : subMatch e.val τ.val <;> by_cases hr : pmRel μ σ τ <;> simp [ht, hr]
    · simp [hs]
  simp_rw [hterm]
  rw [Finset.sum_comm, inner_PMVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm, A_op_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hr : pmRel μ σ τ
  · simp only [hr, and_true, ↓reduceIte]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_shared_edges μ hr]
  · simp [hr]

/-- Norm-squared sum over all 1-edge stars: `∑_{e ∈ M_1} ‖f|_{B_e}‖² = n * ‖f‖²`. -/
theorem norm_sq_restrictStar_sum {n : ℕ} (hn : 1 ≤ n) (f : PMVec n) :
    ∑ e : PartialMatch n 1, ‖restrictStar hn e f‖ ^ 2 = (n : ℝ) * ‖f‖ ^ 2 := by
  simp_rw [norm_sq_PMVec]
  have hstep : ∀ e : PartialMatch n 1,
      ∑ σ' : PM (n - 1), (restrictStar hn e f σ') ^ 2 =
        ∑ σ : PM n, if subMatch e.val σ.val then (f σ) ^ 2 else 0 := fun e => by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun σ' _ => ((starPM_equiv e hn).symm σ').val)
      (fun σ' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((starPM_equiv e hn).symm σ').prop⟩)
      (fun a _ b _ h => (starPM_equiv e hn).symm.injective (Subtype.ext h))
      (fun σ hσ => ⟨starPM_equiv e hn ⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _, by simp [Equiv.symm_apply_apply]⟩)
      (fun _ _ => rfl)
  simp_rw [hstep]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_edges_in_PM σ]

/-- Monotonicity of `ω^{[n-1,1]}` under 1-part peeling:
    `ω^{[n-1,1]}(μ) - ω^{[n-2,1]}(μ') = (n - r_1(μ)) / (n * (n - 2))`. -/
lemma omegaW1_peel_sub {n : ℕ} (hn : 3 ≤ n) (μ : Nat.Partition n) (h1 : 1 ∈ μ.parts) :
    omegaW1 n μ - omegaW1 (n - 1) (peelOne μ h1) =
      ((n : ℝ) - (partCount μ 1 : ℝ)) / ((n : ℝ) * ((n : ℝ) - 2)) := by
  rw [omegaW1, omegaW1, partCount_peelOne_one μ h1]
  have hr1 : 1 ≤ partCount μ 1 := Multiset.count_pos.mpr h1
  have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hc_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc_r : ((partCount μ 1 - 1 : ℕ) : ℝ) = (partCount μ 1 : ℝ) - 1 := by
    rw [Nat.cast_sub hr1]; push_cast; ring
  have hsub2 : (n : ℝ) - 1 - 1 = (n : ℝ) - 2 := by ring
  rw [hc_n, hc_r, hsub2]
  field_simp [hn0, hn1, hn2]
  ring

/-- **`Lemma L4` (Direct Flip Graph `§6` Two-Sided Bound for `n ≥ 5`):**
    For `n ≥ 5` and `f ∈ W_ge n 2`, `|⟪f, A_flip f⟫| ≤ v_flip * ω^{[n-1,1]}(flip) * ‖f‖²`. -/
theorem L4_flip_abs_bound {n : ℕ} (hn : 5 ≤ n) {f : PMVec n} (hf : f ∈ W_ge n 2) :
    |inner ℝ f (A_op (flipPart n (by omega)) f)| ≤
      (valency n (flipPart n (by omega)) : ℝ) * omegaW1 n (flipPart n (by omega)) * ‖f‖ ^ 2 := by
  have hn2 : 2 ≤ n := by omega
  have hup_gap := (L1_flip_gap_Wge1 n hn2 f).1 (W_ge_anti (by omega) (by omega) hf)
  have hv : (valency n (flipPart n hn2) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [valency_flipPart hn2, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hω : (valency n (flipPart n hn2) : ℝ) * omegaW1 n (flipPart n hn2) =
      (valency n (flipPart n hn2) : ℝ) - (2 * (n : ℝ) - 1) := by
    rw [hv, omegaW1, partCount_flipPart_one hn2]
    have hnr : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hc2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc2]; field_simp [hn0, hn1]; ring
  have hL_eq : inner ℝ f (L_flip n hn2 f) =
      (valency n (flipPart n hn2) : ℝ) * ‖f‖ ^ 2 - inner ℝ f (A_op (flipPart n hn2) f) := by
    simp only [L_flip, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
               inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hupper : inner ℝ f (A_op (flipPart n hn2) f) ≤
      (valency n (flipPart n hn2) : ℝ) * omegaW1 n (flipPart n hn2) * ‖f‖ ^ 2 := by
    rw [hω]; rw [hL_eq] at hup_gap; linarith
  have hlower := A_flip_K3_lower_bound hn2 f
  have hhalf_le : (1 / 2 : ℝ) ≤ omegaW1 n (flipPart n hn2) := by
    rw [omegaW1, partCount_flipPart_one hn2]
    have hnr : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hc2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc2]
    rw [le_div_iff₀ (by nlinarith)]
    nlinarith
  have hv_nonneg : (0 : ℝ) ≤ (valency n (flipPart n hn2) : ℝ) := Nat.cast_nonneg _
  have hnorm_nonneg : (0 : ℝ) ≤ ‖f‖ ^ 2 := sq_nonneg _
  rw [abs_le]
  exact ⟨by nlinarith, hupper⟩

/-- **`Lemma L4` (Single-Step 1-Part Peeling Transfer of Two-Sided Rayleigh Bounds):**
    Transfers `[a, b]` normalized Rayleigh bounds from `W_ge (n - 1) k` on `peelOne μ h1`
    to `W_ge n (k + 1)` on `μ`. -/
theorem L4_peel_step_bounds {n k : ℕ} (hn : 1 ≤ n) (μ : Nat.Partition n) (h1 : 1 ∈ μ.parts)
    (a b : ℝ)
    (hsub : ∀ g : PMVec (n - 1), g ∈ W_ge (n - 1) k →
      a * (valency (n - 1) (peelOne μ h1) : ℝ) * ‖g‖ ^ 2 ≤ inner ℝ g (A_op (peelOne μ h1) g) ∧
      inner ℝ g (A_op (peelOne μ h1) g) ≤ b * (valency (n - 1) (peelOne μ h1) : ℝ) * ‖g‖ ^ 2)
    {f : PMVec n} (hf : f ∈ W_ge n (k + 1)) :
    a * (valency n μ : ℝ) * ‖f‖ ^ 2 ≤ inner ℝ f (A_op μ f) ∧
    inner ℝ f (A_op μ f) ≤ b * (valency n μ : ℝ) * ‖f‖ ^ 2 := by
  have hr1_pos : (0 : ℝ) < (partCount μ 1 : ℝ) := by
    exact_mod_cast (Multiset.count_pos.mpr h1)
  have hpeel := L4_one_part_peeling_bilinear hn μ h1 f f
  have hval : (partCount μ 1 : ℝ) * (valency n μ : ℝ) =
      (n : ℝ) * (valency (n - 1) (peelOne μ h1) : ℝ) := by
    exact_mod_cast valency_peelOne hn μ h1
  have hnorm := norm_sq_restrictStar_sum hn f
  have hlow_sum : a * (valency (n - 1) (peelOne μ h1) : ℝ) * ((n : ℝ) * ‖f‖ ^ 2) ≤
      (partCount μ 1 : ℝ) * inner ℝ f (A_op μ f) := by
    rw [hpeel, ← hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have := (hsub (restrictStar hn e f) (restrictStar_mem_W_ge hn e hf)).1
    linarith
  have hup_sum : (partCount μ 1 : ℝ) * inner ℝ f (A_op μ f) ≤
      b * (valency (n - 1) (peelOne μ h1) : ℝ) * ((n : ℝ) * ‖f‖ ^ 2) := by
    rw [hpeel, ← hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have := (hsub (restrictStar hn e f) (restrictStar_mem_W_ge hn e hf)).2
    linarith
  have hlow_eq : a * (valency (n - 1) (peelOne μ h1) : ℝ) * ((n : ℝ) * ‖f‖ ^ 2) =
      (partCount μ 1 : ℝ) * (a * (valency n μ : ℝ) * ‖f‖ ^ 2) := by
    calc a * (valency (n - 1) (peelOne μ h1) : ℝ) * ((n : ℝ) * ‖f‖ ^ 2)
        = a * ((n : ℝ) * (valency (n - 1) (peelOne μ h1) : ℝ)) * ‖f‖ ^ 2 := by ring
      _ = a * ((partCount μ 1 : ℝ) * (valency n μ : ℝ)) * ‖f‖ ^ 2 := by rw [← hval]
      _ = (partCount μ 1 : ℝ) * (a * (valency n μ : ℝ) * ‖f‖ ^ 2) := by ring
  have hup_eq : b * (valency (n - 1) (peelOne μ h1) : ℝ) * ((n : ℝ) * ‖f‖ ^ 2) =
      (partCount μ 1 : ℝ) * (b * (valency n μ : ℝ) * ‖f‖ ^ 2) := by
    calc b * (valency (n - 1) (peelOne μ h1) : ℝ) * ((n : ℝ) * ‖f‖ ^ 2)
        = b * ((n : ℝ) * (valency (n - 1) (peelOne μ h1) : ℝ)) * ‖f‖ ^ 2 := by ring
      _ = b * ((partCount μ 1 : ℝ) * (valency n μ : ℝ)) * ‖f‖ ^ 2 := by rw [← hval]
      _ = (partCount μ 1 : ℝ) * (b * (valency n μ : ℝ) * ‖f‖ ^ 2) := by ring
  rw [hlow_eq] at hlow_sum
  rw [hup_eq] at hup_sum
  exact ⟨le_of_mul_le_mul_left hlow_sum hr1_pos, le_of_mul_le_mul_left hup_sum hr1_pos⟩

/-- Combine `W_1` scalar eigenvalue `omegaW1 n μ` with `[a, b]` bounds on `W_ge n 2` to obtain
    `[min a (omegaW1 n μ), max b (omegaW1 n μ)]` bounds on `W_ge n 1`. -/
theorem W_ge_one_bounds_of_W_ge_two {n : ℕ} (hn : 2 ≤ n) (μ : Nat.Partition n) (a b : ℝ)
    (hω_low : a ≤ omegaW1 n μ) (hω_up : omegaW1 n μ ≤ b)
    (h2 : ∀ g : PMVec n, g ∈ W_ge n 2 →
      a * (valency n μ : ℝ) * ‖g‖ ^ 2 ≤ inner ℝ g (A_op μ g) ∧
      inner ℝ g (A_op μ g) ≤ b * (valency n μ : ℝ) * ‖g‖ ^ 2)
    {f : PMVec n} (hf : f ∈ W_ge n 1) :
    a * (valency n μ : ℝ) * ‖f‖ ^ 2 ≤ inner ℝ f (A_op μ f) ∧
    inner ℝ f (A_op μ f) ≤ b * (valency n μ : ℝ) * ‖f‖ ^ 2 := by
  obtain ⟨f1, hf1_le, f2, hf2_ge, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W_le n 1) f
  have hf2_ge2 : f2 ∈ W_ge n 2 := hf2_ge
  have hf1_W1 : f1 ∈ W_layer n 1 := by
    refine ⟨hf1_le, ?_⟩
    have hf2_ge1 : f2 ∈ W_ge n 1 := W_ge_anti (by omega) (by omega) hf2_ge2
    have : f1 = (f1 + f2) - f2 := by abel
    rw [this]; exact Submodule.sub_mem _ hf hf2_ge1
  have horth12 : inner ℝ f1 f2 = 0 := hf2_ge f1 hf1_le
  have horth21 : inner ℝ f2 f1 = 0 := by rw [real_inner_comm]; exact horth12
  have hAf1 : A_op μ f1 = ((valency n μ : ℝ) * omegaW1 n μ) • f1 := L0_A_op_W1 hn μ hf1_W1
  have hAf2_mem : A_op μ f2 ∈ W_ge n 2 := A_op_mapsTo_W_ge (by omega) μ hf2_ge2
  have hcross1 : inner ℝ f1 (A_op μ f2) = 0 := hAf2_mem f1 hf1_le
  have hcross2 : inner ℝ f2 (A_op μ f1) = 0 := by rw [hAf1, inner_smul_right, horth21, mul_zero]
  have hnorm_add : ‖f1 + f2‖ ^ 2 = ‖f1‖ ^ 2 + ‖f2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_add_left, inner_add_right, inner_add_right, horth12, horth21]; ring
  have hquad_add : inner ℝ (f1 + f2) (A_op μ (f1 + f2)) =
      (valency n μ : ℝ) * omegaW1 n μ * ‖f1‖ ^ 2 + inner ℝ f2 (A_op μ f2) := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hcross1, hcross2, hAf1,
        inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have h2f := h2 f2 hf2_ge2
  have hv_nonneg : (0 : ℝ) ≤ (valency n μ : ℝ) := Nat.cast_nonneg _
  have hn1_nonneg : (0 : ℝ) ≤ ‖f1‖ ^ 2 := sq_nonneg _
  have hprod : (0 : ℝ) ≤ (valency n μ : ℝ) * ‖f1‖ ^ 2 := mul_nonneg hv_nonneg hn1_nonneg
  have h1lo : a * ((valency n μ : ℝ) * ‖f1‖ ^ 2) ≤ omegaW1 n μ * ((valency n μ : ℝ) * ‖f1‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hω_low hprod
  have h1hi : omegaW1 n μ * ((valency n μ : ℝ) * ‖f1‖ ^ 2) ≤ b * ((valency n μ : ℝ) * ‖f1‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hω_up hprod
  rw [hnorm_add, hquad_add]
  exact ⟨by linarith, by linarith⟩

/-- Helper: every partition `μ ⊢ n` with `r_1(μ) = n` is `idPart n`. -/
lemma eq_idPart_of_partCount_one_eq {n : ℕ} (μ : Nat.Partition n) (hr : partCount μ 1 = n) :
    μ = idPart n := by
  have hsum : μ.parts.sum = (μ.parts.filter (· = 1)).sum + (μ.parts.filter (· ≠ 1)).sum := by
    have := congrArg Multiset.sum (Multiset.filter_add_not (· = 1) μ.parts)
    simpa [Multiset.sum_add] using this.symm
  have h1sum : (μ.parts.filter (· = 1)).sum = n := by
    rw [Multiset.filter_eq', Multiset.sum_replicate, smul_eq_mul, mul_one]; exact hr
  rw [μ.parts_sum, h1sum] at hsum
  have hnil : μ.parts.filter (· ≠ 1) = 0 := by
    by_contra hne
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos : 0 < a := μ.parts_pos (Multiset.mem_of_mem_filter ha)
    have hle : a ≤ (μ.parts.filter (· ≠ 1)).sum := Multiset.le_sum_of_mem ha
    omega
  apply Nat.Partition.ext
  have hsplit := (Multiset.filter_add_not (· = 1) μ.parts).symm
  rw [hnil, add_zero, Multiset.filter_eq'] at hsplit
  simpa [idPart, partCount] using hsplit.trans (congrArg (fun k => Multiset.replicate k 1) hr)

/-- Helper: no partition `μ ⊢ n` has `r_1(μ) = n - 1` (for `n ≥ 1`). -/
lemma partCount_one_ne_sub_one {n : ℕ} (hn : 1 ≤ n) (μ : Nat.Partition n) :
    partCount μ 1 ≠ n - 1 := by
  intro hr
  have hsum : μ.parts.sum = (μ.parts.filter (· = 1)).sum + (μ.parts.filter (· ≠ 1)).sum := by
    have := congrArg Multiset.sum (Multiset.filter_add_not (· = 1) μ.parts)
    simpa [Multiset.sum_add] using this.symm
  have h1sum : (μ.parts.filter (· = 1)).sum = n - 1 := by
    rw [Multiset.filter_eq', Multiset.sum_replicate, smul_eq_mul, mul_one]; exact hr
  rw [μ.parts_sum, h1sum] at hsum
  have hrem : (μ.parts.filter (· ≠ 1)).sum = 1 := by omega
  have hne : μ.parts.filter (· ≠ 1) ≠ 0 := by intro h; rw [h] at hrem; simp at hrem
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have ha_pos : 0 < a := μ.parts_pos (Multiset.mem_of_mem_filter ha)
  have ha_ne1 : a ≠ 1 := (Multiset.mem_filter.mp ha).2
  have hle : a ≤ (μ.parts.filter (· ≠ 1)).sum := Multiset.le_sum_of_mem ha
  omega

/-- Helper: every partition `μ ⊢ n` (`n ≥ 2`) with `r_1(μ) = n - 2` is `flipPart n`. -/
lemma eq_flipPart_of_partCount_one_eq_sub_two {n : ℕ} (hn : 2 ≤ n) (μ : Nat.Partition n)
    (hr : partCount μ 1 = n - 2) : μ = flipPart n hn := by
  have hsum : μ.parts.sum = (μ.parts.filter (· = 1)).sum + (μ.parts.filter (· ≠ 1)).sum := by
    have := congrArg Multiset.sum (Multiset.filter_add_not (· = 1) μ.parts)
    simpa [Multiset.sum_add] using this.symm
  have h1sum : (μ.parts.filter (· = 1)).sum = n - 2 := by
    rw [Multiset.filter_eq', Multiset.sum_replicate, smul_eq_mul, mul_one]; exact hr
  rw [μ.parts_sum, h1sum] at hsum
  have hrem_sum : (μ.parts.filter (· ≠ 1)).sum = 2 := by omega
  have hne : μ.parts.filter (· ≠ 1) ≠ 0 := by intro h; rw [h] at hrem_sum; simp at hrem_sum
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have ha_pos : 0 < a := μ.parts_pos (Multiset.mem_of_mem_filter ha)
  have ha_ne1 : a ≠ 1 := (Multiset.mem_filter.mp ha).2
  have hle : a ≤ (μ.parts.filter (· ≠ 1)).sum := Multiset.le_sum_of_mem ha
  have ha2 : a = 2 := by omega
  subst ha2
  have herase_sum : ((μ.parts.filter (· ≠ 1)).erase 2).sum = 0 := by
    have := congrArg Multiset.sum (Multiset.cons_erase ha)
    rw [Multiset.sum_cons, hrem_sum] at this; omega
  have herase_zero : (μ.parts.filter (· ≠ 1)).erase 2 = 0 := by
    by_contra hne0
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne0
    have hb_pos : 0 < b := μ.parts_pos (Multiset.mem_of_mem_filter (Multiset.mem_of_mem_erase hb))
    have hble : b ≤ ((μ.parts.filter (· ≠ 1)).erase 2).sum := Multiset.le_sum_of_mem hb
    omega
  have hfilt2 : μ.parts.filter (· ≠ 1) = {2} := by
    have := (Multiset.cons_erase ha).symm
    rw [herase_zero] at this; exact this
  apply Nat.Partition.ext
  have hsplit := (Multiset.filter_add_not (· = 1) μ.parts).symm
  rw [hfilt2, Multiset.filter_eq'] at hsplit
  change μ.parts = 2 ::ₘ Multiset.replicate (n - 2) 1
  rw [hsplit, add_comm, Multiset.singleton_add]
  congr 1
  exact congrArg (fun k => Multiset.replicate k 1) hr

/-- Helper: `partCount μ 1 ≤ n` for any `μ : Nat.Partition n`. -/
lemma partCount_one_le {n : ℕ} (μ : Nat.Partition n) : partCount μ 1 ≤ n := by
  have hsum := congrArg Multiset.sum (Multiset.filter_add_not (· = 1) μ.parts)
  rw [Multiset.sum_add, μ.parts_sum, Multiset.filter_eq', Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
  change μ.parts.count 1 ≤ n; omega

/-- **`Lemma L4` (Complete Inductive Reduction `r_1(μ) ≥ 3 → r_1(μ) = 2` inside `n ≥ 5`):**
    If the §6 two-sided `|·|` bound holds for all `m ≥ 5` and `ν ⊢ m` with `partCount ν 1 = 2`,
    then it holds for ALL `n ≥ 5` and ALL `μ ⊢ n` with `partCount μ 1 ≥ 2`. -/
theorem L4_reduce_r1_ge_3_to_2
    (hbase : ∀ (m : ℕ), 5 ≤ m → ∀ (ν : Nat.Partition m), partCount ν 1 = 2 →
      ∀ (g : PMVec m), g ∈ W_ge m 2 →
        |inner ℝ g (A_op ν g)| ≤ (valency m ν : ℝ) * omegaW1 m ν * ‖g‖ ^ 2) :
    ∀ (n : ℕ), 5 ≤ n → ∀ (μ : Nat.Partition n), 2 ≤ partCount μ 1 →
      ∀ (f : PMVec n), f ∈ W_ge n 2 →
        |inner ℝ f (A_op μ f)| ≤ (valency n μ : ℝ) * omegaW1 n μ * ‖f‖ ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn μ hr1 f hf
    by_cases heq2 : partCount μ 1 = 2
    · exact hbase n hn μ heq2 f hf
    · by_cases heqn : partCount μ 1 = n
      · rw [eq_idPart_of_partCount_one_eq μ heqn, A_op_idPart,
            real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), valency_idPart]
        have hω1 : omegaW1 n (idPart n) = 1 := by
          rw [omegaW1]
          have hcnt : partCount (idPart n) 1 = n := by simp [partCount, idPart]
          rw [hcnt]
          have hnr : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hn0 : (n : ℝ) ≠ 0 := by linarith
          have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hn0, hn1]; ring
        rw [hω1]; simp
      · by_cases heqn2 : partCount μ 1 = n - 2
        · rw [eq_flipPart_of_partCount_one_eq_sub_two (by omega) μ heqn2]
          exact L4_flip_abs_bound hn hf
        · have hne1 := partCount_one_ne_sub_one (by omega) μ
          have hle := partCount_one_le μ
          have hr1_ge3 : 3 ≤ partCount μ 1 := by omega
          have hr1_le : partCount μ 1 ≤ n - 3 := by omega
          have hn6 : 6 ≤ n := by omega
          have h1mem : 1 ∈ μ.parts := Multiset.count_pos.mp (show 0 < partCount μ 1 by omega)
          let μ' := peelOne μ h1mem
          have hr1' : 2 ≤ partCount μ' 1 := by rw [partCount_peelOne_one]; omega
          have hω'_nonneg : (0 : ℝ) ≤ omegaW1 (n - 1) μ' := by
            rw [omegaW1]
            have hm : (5 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ n - 1 by omega)
            have hr' : (2 : ℝ) ≤ (partCount μ' 1 : ℝ) := by exact_mod_cast hr1'
            exact div_nonneg (by nlinarith) (by nlinarith)
          have hih_W2 : ∀ g : PMVec (n - 1), g ∈ W_ge (n - 1) 2 →
              (-omegaW1 (n - 1) μ') * (valency (n - 1) μ' : ℝ) * ‖g‖ ^ 2 ≤ inner ℝ g (A_op μ' g) ∧
              inner ℝ g (A_op μ' g) ≤ omegaW1 (n - 1) μ' * (valency (n - 1) μ' : ℝ) * ‖g‖ ^ 2 := fun g hg => by
            have habs := ih (n - 1) (by omega) (by omega) μ' hr1' g hg
            rw [abs_le] at habs
            exact ⟨by linarith, by linarith⟩
          have hih_W1 : ∀ g : PMVec (n - 1), g ∈ W_ge (n - 1) 1 →
              (-omegaW1 (n - 1) μ') * (valency (n - 1) μ' : ℝ) * ‖g‖ ^ 2 ≤ inner ℝ g (A_op μ' g) ∧
              inner ℝ g (A_op μ' g) ≤ omegaW1 (n - 1) μ' * (valency (n - 1) μ' : ℝ) * ‖g‖ ^ 2 :=
            fun _ hg => W_ge_one_bounds_of_W_ge_two (by omega) μ' (-omegaW1 (n - 1) μ') (omegaW1 (n - 1) μ')
              (by linarith) le_rfl hih_W2 hg
          have hlifted := L4_peel_step_bounds (by omega) μ h1mem (-omegaW1 (n - 1) μ') (omegaW1 (n - 1) μ')
            hih_W1 hf
          have hω_mono : omegaW1 (n - 1) μ' ≤ omegaW1 n μ := by
            have hdiff := omegaW1_peel_sub (by omega) μ h1mem
            have hnr : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
            have hleR : (partCount μ 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
            have hpos : (0 : ℝ) ≤ ((n : ℝ) - (partCount μ 1 : ℝ)) / ((n : ℝ) * ((n : ℝ) - 2)) :=
              div_nonneg (by linarith) (by nlinarith)
            linarith
          have hv_nonneg : (0 : ℝ) ≤ (valency n μ : ℝ) := Nat.cast_nonneg _
          have hnorm_nonneg : (0 : ℝ) ≤ ‖f‖ ^ 2 := sq_nonneg _
          have hprod : (0 : ℝ) ≤ (valency n μ : ℝ) * ‖f‖ ^ 2 := mul_nonneg hv_nonneg hnorm_nonneg
          have hstep_le : omegaW1 (n - 1) μ' * ((valency n μ : ℝ) * ‖f‖ ^ 2) ≤
              omegaW1 n μ * ((valency n μ : ℝ) * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_right hω_mono hprod
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩

/-! ### General Finite-Dimensional Real Symmetric Spectral Helpers -/

/-- Restrict a symmetric endomorphism to an invariant submodule while preserving symmetry. -/
lemma isSymmetric_restrict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {U : Submodule ℝ E}
    (hU : ∀ u ∈ U, T u ∈ U) : (T.restrict hU).IsSymmetric := fun u v =>
  hT u.val v.val

/-- If every eigenvector of a symmetric endomorphism `T` on a finite-dimensional real inner product
    space has eigenvalue in `[a, b]`, then every `f` has Rayleigh quotient in `[a, b]`. -/
theorem isSymmetric_rayleigh_bounds_of_eigenvectors {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {a b : ℝ}
    (heig : ∀ (μ : ℝ) (v : E), v ≠ 0 → T v = μ • v → a ≤ μ ∧ μ ≤ b) (f : E) :
    a * ‖f‖ ^ 2 ≤ inner ℝ f (T f) ∧ inner ℝ f (T f) ≤ b * ‖f‖ ^ 2 := by
  let B := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  have hnorm : ‖f‖ ^ 2 = ∑ i, (B.repr f i) ^ 2 := by
    rw [← B.repr.norm_map f, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  have hquad : inner ℝ f (T f) = ∑ i, hT.eigenvalues rfl i * (B.repr f i) ^ 2 := by
    rw [← B.repr.inner_map_map f (T f), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change inner ℝ (B.repr f i) (B.repr (T f) i) = hT.eigenvalues rfl i * (B.repr f i) ^ 2
    rw [hT.eigenvectorBasis_apply_self_apply rfl f i]
    simp only [RCLike.inner_apply, conj_trivial, RCLike.ofReal_real_eq_id, id]; ring
  have hterm : ∀ i, a ≤ hT.eigenvalues rfl i ∧ hT.eigenvalues rfl i ≤ b := fun i => by
    have hv := hT.hasEigenvector_eigenvectorBasis rfl i
    exact heig _ _ hv.2 (Module.End.mem_eigenspace_iff.mp hv.1)
  rw [hnorm, hquad, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ => ?_, Finset.sum_le_sum fun i _ => ?_⟩
  · have := (hterm i).1; nlinarith [sq_nonneg (B.repr f i)]
  · have := (hterm i).2; nlinarith [sq_nonneg (B.repr f i)]

private lemma mul_mem_interval_bounds {a b c d x y : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h1 : min (a * c) (b * c) ≤ x * c := by
    rcases le_total 0 c with hc | hc
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx1 hc)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx2 hc)
  have h2 : min (a * d) (b * d) ≤ x * d := by
    rcases le_total 0 d with hd | hd
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx1 hd)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx2 hd)
  have h3 : x * c ≤ max (a * c) (b * c) := by
    rcases le_total 0 c with hc | hc
    · exact le_trans (mul_le_mul_of_nonneg_right hx2 hc) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_right hx1 hc) (le_max_left _ _)
  have h4 : x * d ≤ max (a * d) (b * d) := by
    rcases le_total 0 d with hd | hd
    · exact le_trans (mul_le_mul_of_nonneg_right hx2 hd) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_right hx1 hd) (le_max_left _ _)
  constructor
  · rcases le_total 0 x with hx | hx
    · exact le_trans (le_min (min_le_of_left_le (min_le_left _ _)) (min_le_of_right_le (min_le_left _ _)))
        (le_trans h1 (mul_le_mul_of_nonneg_left hy1 hx))
    · exact le_trans (le_min (min_le_of_left_le (min_le_right _ _)) (min_le_of_right_le (min_le_right _ _)))
        (le_trans h2 (mul_le_mul_of_nonpos_left hy2 hx))
  · rcases le_total 0 x with hx | hx
    · exact le_trans (mul_le_mul_of_nonneg_left hy2 hx)
        (le_trans h4 (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_of_le_right (le_max_right _ _))))
    · exact le_trans (mul_le_mul_of_nonpos_left hy1 hx)
        (le_trans h3 (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _))))

/-- Single-operator commuting product bound: if symmetric `T, S` on finite-dimensional real `E`
    commute and have Rayleigh quotients in `[a, b]` and `[c, d]` respectively, then `T ∘ₗ S` has
    Rayleigh quotient bounded by the min and max of `{ac, ad, bc, bd}`. -/
theorem isSymmetric_comm_prod_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T S : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hcomm : T ∘ₗ S = S ∘ₗ T)
    {a b c d : ℝ}
    (hTbnd : ∀ v : E, a * ‖v‖ ^ 2 ≤ inner ℝ v (T v) ∧ inner ℝ v (T v) ≤ b * ‖v‖ ^ 2)
    (hSbnd : ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ v (S v) ∧ inner ℝ v (S v) ≤ d * ‖v‖ ^ 2)
    (f : E) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) * ‖f‖ ^ 2 ≤ inner ℝ f (T (S f)) ∧
    inner ℝ f (T (S f)) ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) * ‖f‖ ^ 2 := by
  let D := hT.diagonalization
  let w := D f
  have hS_eig : ∀ (μ : Module.End.Eigenvalues T) (v : Module.End.eigenspace T μ),
      S v.val ∈ Module.End.eigenspace T μ := fun μ v => by
    rw [Module.End.mem_eigenspace_iff]
    have hv : T v.val = (μ : ℝ) • v.val := Module.End.mem_eigenspace_iff.mp v.prop
    have hc : T (S v.val) = S (T v.val) := LinearMap.congr_fun hcomm v.val
    rw [hc, hv, map_smul]
  let Sw : PiLp 2 fun μ : Module.End.Eigenvalues T => Module.End.eigenspace T μ :=
    WithLp.toLp 2 fun μ => ⟨S (w μ).val, hS_eig μ (w μ)⟩
  have hDSf : D (S f) = Sw := by
    apply D.symm.injective
    rw [D.symm_apply_apply, LinearMap.IsSymmetric.diagonalization_symm_apply]
    have hf_sum : f = ∑ μ : Module.End.Eigenvalues T, (w μ).val := by
      rw [← D.symm_apply_apply f, LinearMap.IsSymmetric.diagonalization_symm_apply]
    conv_lhs => rw [hf_sum, map_sum]
  have hnorm : ‖f‖ ^ 2 = ∑ μ : Module.End.Eigenvalues T, ‖(w μ).val‖ ^ 2 := by
    rw [← D.norm_map f, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    change inner ℝ (w μ).val (w μ).val = ‖(w μ).val‖ ^ 2
    exact real_inner_self_eq_norm_sq _
  have hquad : inner ℝ f (T (S f)) = ∑ μ : Module.End.Eigenvalues T, (μ : ℝ) * inner ℝ (w μ).val (S (w μ).val) := by
    rw [← D.inner_map_map f (T (S f)), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hT.diagonalization_apply_self_apply (S f) μ, hDSf]
    change inner ℝ (w μ).val ((μ : ℝ) • S (w μ).val) = (μ : ℝ) * inner ℝ (w μ).val (S (w μ).val)
    rw [inner_smul_right]
  have hterm : ∀ μ : Module.End.Eigenvalues T,
      min (min (a * c) (a * d)) (min (b * c) (b * d)) * ‖(w μ).val‖ ^ 2 ≤
        (μ : ℝ) * inner ℝ (w μ).val (S (w μ).val) ∧
      (μ : ℝ) * inner ℝ (w μ).val (S (w μ).val) ≤
        max (max (a * c) (a * d)) (max (b * c) (b * d)) * ‖(w μ).val‖ ^ 2 := by
    intro μ
    by_cases hw0 : (w μ).val = 0
    · simp [hw0]
    · have hpos : (0 : ℝ) < ‖(w μ).val‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
      have hTμ : inner ℝ (w μ).val (T (w μ).val) = (μ : ℝ) * ‖(w μ).val‖ ^ 2 := by
        rw [Module.End.mem_eigenspace_iff.mp (w μ).prop, inner_smul_right, real_inner_self_eq_norm_sq]
      have hμ_ab : a ≤ (μ : ℝ) ∧ (μ : ℝ) ≤ b := by
        have hb := hTbnd (w μ).val
        rw [hTμ] at hb
        exact ⟨le_of_mul_le_mul_right hb.1 hpos, le_of_mul_le_mul_right hb.2 hpos⟩
      have hSμ := hSbnd (w μ).val
      let r := inner ℝ (w μ).val (S (w μ).val) / ‖(w μ).val‖ ^ 2
      have hr_cd : c ≤ r ∧ r ≤ d :=
        ⟨(le_div_iff₀ hpos).mpr hSμ.1, (div_le_iff₀ hpos).mpr hSμ.2⟩
      have hmul := mul_mem_interval_bounds hμ_ab.1 hμ_ab.2 hr_cd.1 hr_cd.2
      have hreq : (μ : ℝ) * inner ℝ (w μ).val (S (w μ).val) = ((μ : ℝ) * r) * ‖(w μ).val‖ ^ 2 := by
        simp only [r]; field_simp [ne_of_gt hpos]
      rw [hreq]
      exact ⟨mul_le_mul_of_nonneg_right hmul.1 (le_of_lt hpos),
             mul_le_mul_of_nonneg_right hmul.2 (le_of_lt hpos)⟩
  rw [hnorm, hquad, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun μ _ => (hterm μ).1, Finset.sum_le_sum fun μ _ => (hterm μ).2⟩

/-! ### Lemma L8: Subset-Averaging, `c`-Part Peeling, and Filtration Restriction -/

/-- `Equiv.permCongr` preserves `cycleType`. -/
lemma cycleType_permCongr {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (π : Equiv.Perm α) : (e.permCongr π).cycleType = π.cycleType := by
  let φ : α ≃ { _y : β // True } := e.trans (Equiv.subtypeUnivEquiv (fun _ : β => trivial)).symm
  have h1 : e.permCongr π = π.extendDomain φ := by
    ext y
    have hy : y = (φ (e.symm y)).val := by simp [φ]
    conv_rhs => rw [hy]
    rw [Equiv.Perm.extendDomain_apply_image]
    simp [φ, Equiv.permCongr_apply]
  rw [h1, Equiv.Perm.cycleType_extendDomain]

/-- Single-cycle partition `[c] ⊢ c` (`c ≥ 1`). -/
def singleCyclePart (c : ℕ) (hc : 1 ≤ c) : Nat.Partition c where
  parts := {c}
  parts_pos := fun h => by rw [Multiset.mem_singleton] at h; omega
  parts_sum := by simp

lemma doubleGe2_singleCyclePart {c : ℕ} (hc : 2 ≤ c) :
    doubleGe2 (singleCyclePart c (by omega)) = {c, c} := by
  unfold doubleGe2 singleCyclePart
  have h : Multiset.filter (· ≥ 2) ({c} : Multiset ℕ) = {c} := by
    rw [Multiset.filter_singleton]; simp only [hc, ↓reduceIte]
  rw [h]; rfl

/-- Peel one part of size `c` from `μ : Nat.Partition n`. -/
def peelPart {n c : ℕ} (μ : Nat.Partition n) (hc : c ∈ μ.parts) : Nat.Partition (n - c) where
  parts := μ.parts.erase c
  parts_pos := fun h => μ.parts_pos (Multiset.mem_of_mem_erase h)
  parts_sum := by
    have hsum := congrArg Multiset.sum (Multiset.cons_erase hc)
    rw [Multiset.sum_cons, μ.parts_sum] at hsum
    omega

lemma doubleGe2_peelPart {n c : ℕ} (μ : Nat.Partition n) (hc : c ∈ μ.parts) (hc2 : 2 ≤ c) :
    doubleGe2 μ = {c, c} + doubleGe2 (peelPart μ hc) := by
  unfold doubleGe2 peelPart
  have hcons := congrArg (Multiset.filter (· ≥ 2)) (Multiset.cons_erase hc)
  have hc2' : c ≥ 2 := hc2
  simp only [Multiset.filter_cons, hc2', ↓reduceIte] at hcons
  rw [← hcons]
  change (c ::ₘ (μ.parts.erase c).filter (· ≥ 2)) + (c ::ₘ (μ.parts.erase c).filter (· ≥ 2)) =
    (c ::ₘ ({c} : Multiset ℕ)) + ((μ.parts.erase c).filter (· ≥ 2) + (μ.parts.erase c).filter (· ≥ 2))
  simp only [Multiset.cons_add, Multiset.add_cons, Multiset.singleton_add]

/-- Perfect matchings of `Fin (2 * n)` that leave a subset `S` invariant (i.e. split across `S` and `Sᶜ`). -/
abbrev splitPM {n : ℕ} (S : Finset (Fin (2 * n))) : Type :=
  { σ : PM n // ∀ x ∈ S, σ.val x ∈ S }

lemma splitPM_apply_not_mem {n : ℕ} {S : Finset (Fin (2 * n))} (σ : splitPM S)
    {x : Fin (2 * n)} (hx : x ∉ S) : σ.val.val x ∉ S := fun hm => by
  have := σ.prop (σ.val.val x) hm
  rw [σ.val.apply_apply] at this
  exact hx this

def equivFinOfCard {n c : ℕ} (S : Finset (Fin (2 * n))) (hS : S.card = 2 * c) :
    { x : Fin (2 * n) // x ∈ S } ≃ Fin (2 * c) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])

def equivFinComplOfCard {n c : ℕ} (S : Finset (Fin (2 * n))) (hS : S.card = 2 * c) :
    { x : Fin (2 * n) // x ∉ S } ≃ Fin (2 * (n - c)) :=
  Fintype.equivFinOfCardEq (by
    have hle : S.card ≤ 2 * n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S
    have hcard : Fintype.card { x : Fin (2 * n) // x ∉ S } = Sᶜ.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr ⟨fun x => ⟨x.val, Finset.mem_compl.mpr x.prop⟩,
        fun x => ⟨x.val, Finset.mem_compl.mp x.prop⟩, fun _ => rfl, fun _ => rfl⟩
    rw [hcard, Finset.card_compl, Fintype.card_fin, hS]
    omega)

/-- Canonical product equivalence `splitPM S ≃ PM c × PM (n - c)` whenever `|S| = 2c`. -/
def splitEquiv {n c : ℕ} (S : Finset (Fin (2 * n))) (hS : S.card = 2 * c) :
    splitPM S ≃ PM c × PM (n - c) where
  toFun σ :=
    let σS : FpfInv { x : Fin (2 * n) // x ∈ S } :=
      ⟨{ toFun := fun x => ⟨σ.val.val x.val, σ.prop x.val x.prop⟩
         invFun := fun x => ⟨σ.val.val x.val, σ.prop x.val x.prop⟩
         left_inv := fun x => Subtype.ext (σ.val.apply_apply x.val)
         right_inv := fun x => Subtype.ext (σ.val.apply_apply x.val) },
       by apply Equiv.Perm.ext; intro x; apply Subtype.ext; exact σ.val.apply_apply x.val,
       fun x h => σ.val.ne_self x.val (congrArg Subtype.val h)⟩
    let σC : FpfInv { x : Fin (2 * n) // x ∉ S } :=
      ⟨{ toFun := fun x => ⟨σ.val.val x.val, splitPM_apply_not_mem σ x.prop⟩
         invFun := fun x => ⟨σ.val.val x.val, splitPM_apply_not_mem σ x.prop⟩
         left_inv := fun x => Subtype.ext (σ.val.apply_apply x.val)
         right_inv := fun x => Subtype.ext (σ.val.apply_apply x.val) },
       by apply Equiv.Perm.ext; intro x; apply Subtype.ext; exact σ.val.apply_apply x.val,
       fun x h => σ.val.ne_self x.val (congrArg Subtype.val h)⟩
    (σS.congr (equivFinOfCard S hS), σC.congr (equivFinComplOfCard S hS))
  invFun p :=
    let τS := p.1.congr (equivFinOfCard S hS).symm
    let τC := p.2.congr (equivFinComplOfCard S hS).symm
    let π := Equiv.Perm.ofSubtype τS.val * Equiv.Perm.ofSubtype τC.val
    have hdisj : Disjoint (Equiv.Perm.ofSubtype τS.val) (Equiv.Perm.ofSubtype τC.val) := by
      rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
      intro x hx1 hx2
      rw [Equiv.Perm.mem_support] at hx1 hx2
      by_cases hx : x ∈ S
      · exact hx2 (Equiv.Perm.ofSubtype_apply_of_not_mem τC.val (not_not.mpr hx))
      · exact hx1 (Equiv.Perm.ofSubtype_apply_of_not_mem τS.val hx)
    have hsq : π * π = 1 := by
      calc π * π = Equiv.Perm.ofSubtype τS.val * ((Equiv.Perm.ofSubtype τC.val * Equiv.Perm.ofSubtype τS.val) *
              Equiv.Perm.ofSubtype τC.val) := by simp only [π]; group
        _ = Equiv.Perm.ofSubtype τS.val * ((Equiv.Perm.ofSubtype τS.val * Equiv.Perm.ofSubtype τC.val) *
              Equiv.Perm.ofSubtype τC.val) := by rw [hdisj.commute.symm.eq]
        _ = Equiv.Perm.ofSubtype (τS.val * τS.val) * Equiv.Perm.ofSubtype (τC.val * τC.val) := by
              rw [map_mul, map_mul]; group
        _ = 1 := by rw [τS.prop.1, τC.prop.1, map_one, map_one, one_mul]
    have hfpf : ∀ x, π x ≠ x := fun x => by
      simp only [π, Equiv.Perm.mul_apply]
      by_cases hx : x ∈ S
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τC.val (not_not.mpr hx),
            Equiv.Perm.ofSubtype_apply_of_mem τS.val hx]
        intro h; exact τS.ne_self ⟨x, hx⟩ (Subtype.ext h)
      · rw [Equiv.Perm.ofSubtype_apply_of_mem τC.val hx,
            Equiv.Perm.ofSubtype_apply_of_not_mem τS.val (τC.val ⟨x, hx⟩).prop]
        intro h; exact τC.ne_self ⟨x, hx⟩ (Subtype.ext h)
    ⟨⟨π, hsq, hfpf⟩, fun x hx => by
      simp only [π, Equiv.Perm.mul_apply,
                 Equiv.Perm.ofSubtype_apply_of_not_mem τC.val (not_not.mpr hx),
                 Equiv.Perm.ofSubtype_apply_of_mem τS.val hx]
      exact (τS.val ⟨x, hx⟩).prop⟩
  left_inv σ := by
    let σS : FpfInv { x : Fin (2 * n) // x ∈ S } :=
      ⟨{ toFun := fun x => ⟨σ.val.val x.val, σ.prop x.val x.prop⟩
         invFun := fun x => ⟨σ.val.val x.val, σ.prop x.val x.prop⟩
         left_inv := fun x => Subtype.ext (σ.val.apply_apply x.val)
         right_inv := fun x => Subtype.ext (σ.val.apply_apply x.val) },
       by apply Equiv.Perm.ext; intro x; apply Subtype.ext; exact σ.val.apply_apply x.val,
       fun x h => σ.val.ne_self x.val (congrArg Subtype.val h)⟩
    let σC : FpfInv { x : Fin (2 * n) // x ∉ S } :=
      ⟨{ toFun := fun x => ⟨σ.val.val x.val, splitPM_apply_not_mem σ x.prop⟩
         invFun := fun x => ⟨σ.val.val x.val, splitPM_apply_not_mem σ x.prop⟩
         left_inv := fun x => Subtype.ext (σ.val.apply_apply x.val)
         right_inv := fun x => Subtype.ext (σ.val.apply_apply x.val) },
       by apply Equiv.Perm.ext; intro x; apply Subtype.ext; exact σ.val.apply_apply x.val,
       fun x h => σ.val.ne_self x.val (congrArg Subtype.val h)⟩
    let τS := (σS.congr (equivFinOfCard S hS)).congr (equivFinOfCard S hS).symm
    let τC := (σC.congr (equivFinComplOfCard S hS)).congr (equivFinComplOfCard S hS).symm
    apply Subtype.ext; apply Subtype.ext; apply Equiv.Perm.ext; intro x
    change (Equiv.Perm.ofSubtype τS.val * Equiv.Perm.ofSubtype τC.val) x = σ.val.val x
    simp only [Equiv.Perm.mul_apply]
    by_cases hx : x ∈ S
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τC.val (not_not.mpr hx),
          Equiv.Perm.ofSubtype_apply_of_mem τS.val hx]
      simp [τS, σS, FpfInv.congr, Equiv.permCongr_apply]
    · rw [Equiv.Perm.ofSubtype_apply_of_mem τC.val hx,
          Equiv.Perm.ofSubtype_apply_of_not_mem τS.val (τC.val ⟨x, hx⟩).prop]
      simp [τC, σC, FpfInv.congr, Equiv.permCongr_apply]
  right_inv p := by
    rcases p with ⟨σ₁, σ₂⟩
    let τS := σ₁.congr (equivFinOfCard S hS).symm
    let τC := σ₂.congr (equivFinComplOfCard S hS).symm
    apply Prod.ext
    · apply Subtype.ext; apply Equiv.Perm.ext; intro i
      let x := (equivFinOfCard S hS).symm i
      have hx : x.val ∈ S := x.prop
      change (equivFinOfCard S hS ⟨(Equiv.Perm.ofSubtype τS.val * Equiv.Perm.ofSubtype τC.val) x.val, _⟩) = σ₁.val i
      simp only [Equiv.Perm.mul_apply,
                 Equiv.Perm.ofSubtype_apply_of_not_mem τC.val (not_not.mpr hx),
                 Equiv.Perm.ofSubtype_apply_of_mem τS.val hx]
      simp [τS, FpfInv.congr, Equiv.permCongr_apply, x]
    · apply Subtype.ext; apply Equiv.Perm.ext; intro i
      let x := (equivFinComplOfCard S hS).symm i
      have hx : x.val ∉ S := x.prop
      change (equivFinComplOfCard S hS ⟨(Equiv.Perm.ofSubtype τS.val * Equiv.Perm.ofSubtype τC.val) x.val, _⟩) = σ₂.val i
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem τC.val hx,
                 Equiv.Perm.ofSubtype_apply_of_not_mem τS.val (τC.val ⟨x.val, hx⟩).prop]
      simp [τC, FpfInv.congr, Equiv.permCongr_apply, x]

lemma splitEquiv_symm_apply_mem {n c : ℕ} (S : Finset (Fin (2 * n))) (hS : S.card = 2 * c)
    (σ₁ : PM c) (σ₂ : PM (n - c)) {x : Fin (2 * n)} (hx : x ∈ S) :
    ((splitEquiv S hS).symm (σ₁, σ₂)).val.val x =
      ((equivFinOfCard S hS).symm (σ₁.val (equivFinOfCard S hS ⟨x, hx⟩))).val := by
  let τS := σ₁.congr (equivFinOfCard S hS).symm
  let τC := σ₂.congr (equivFinComplOfCard S hS).symm
  change (Equiv.Perm.ofSubtype τS.val * Equiv.Perm.ofSubtype τC.val) x = _
  rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem τC.val (not_not.mpr hx),
      Equiv.Perm.ofSubtype_apply_of_mem τS.val hx]
  simp [τS, FpfInv.congr, Equiv.permCongr_apply]

lemma splitEquiv_symm_apply_not_mem {n c : ℕ} (S : Finset (Fin (2 * n))) (hS : S.card = 2 * c)
    (σ₁ : PM c) (σ₂ : PM (n - c)) {x : Fin (2 * n)} (hx : x ∉ S) :
    ((splitEquiv S hS).symm (σ₁, σ₂)).val.val x =
      ((equivFinComplOfCard S hS).symm (σ₂.val (equivFinComplOfCard S hS ⟨x, hx⟩))).val := by
  let τS := σ₁.congr (equivFinOfCard S hS).symm
  let τC := σ₂.congr (equivFinComplOfCard S hS).symm
  change (Equiv.Perm.ofSubtype τS.val * Equiv.Perm.ofSubtype τC.val) x = _
  rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem τC.val hx,
      Equiv.Perm.ofSubtype_apply_of_not_mem τS.val (τC.val ⟨x, hx⟩).prop]
  simp [τC, FpfInv.congr, Equiv.permCongr_apply]

/-- Product of two split matchings on `S` decomposes its `cycleType` cleanly into `S` and `Sᶜ`. -/
lemma cycleType_splitEquiv {n c : ℕ} (S : Finset (Fin (2 * n))) (hS : S.card = 2 * c)
    (σ τ : splitPM S) :
    (σ.val.val * τ.val.val).cycleType =
      ((splitEquiv S hS σ).1.val * (splitEquiv S hS τ).1.val).cycleType +
      ((splitEquiv S hS σ).2.val * (splitEquiv S hS τ).2.val).cycleType := by
  let eS := equivFinOfCard S hS
  let eC := equivFinComplOfCard S hS
  let π1 := eS.symm.permCongr ((splitEquiv S hS σ).1.val * (splitEquiv S hS τ).1.val)
  let π2 := eC.symm.permCongr ((splitEquiv S hS σ).2.val * (splitEquiv S hS τ).2.val)
  have hdisj : Disjoint (Equiv.Perm.ofSubtype π1) (Equiv.Perm.ofSubtype π2) := by
    rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
    intro x hx1 hx2
    rw [Equiv.Perm.mem_support] at hx1 hx2
    by_cases hx : x ∈ S
    · exact hx2 (Equiv.Perm.ofSubtype_apply_of_not_mem π2 (not_not.mpr hx))
    · exact hx1 (Equiv.Perm.ofSubtype_apply_of_not_mem π1 hx)
  have hprod : σ.val.val * τ.val.val = Equiv.Perm.ofSubtype π1 * Equiv.Perm.ofSubtype π2 := by
    apply Equiv.Perm.ext; intro x
    simp only [Equiv.Perm.mul_apply]
    by_cases hx : x ∈ S
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem π2 (not_not.mpr hx),
          Equiv.Perm.ofSubtype_apply_of_mem π1 hx]
      simp [π1, splitEquiv, FpfInv.congr, Equiv.permCongr_apply, eS]
    · rw [Equiv.Perm.ofSubtype_apply_of_mem π2 hx,
          Equiv.Perm.ofSubtype_apply_of_not_mem π1 (π2 ⟨x, hx⟩).prop]
      simp [π2, splitEquiv, FpfInv.congr, Equiv.permCongr_apply, eC]
  rw [hprod, hdisj.cycleType_mul, Equiv.Perm.cycleType_ofSubtype, Equiv.Perm.cycleType_ofSubtype,
      cycleType_permCongr, cycleType_permCongr]

/-- Helper: distinct edges of a perfect matching `σ` have disjoint supports. -/
lemma disjoint_support_edges_of_PM {n : ℕ} (σ : PM n) {e₁ e₂ : PartialMatch n 1}
    (h1 : subMatch e₁.val σ.val) (h2 : subMatch e₂.val σ.val) (hne : e₁ ≠ e₂) :
    Disjoint e₁.val.support e₂.val.support := by
  rw [Finset.disjoint_left]; intro x hx1 hx2; apply hne
  obtain ⟨u1, v1, huv1, rfl⟩ := e₁.eq_edgeMatch_of_one
  obtain ⟨u2, v2, huv2, rfl⟩ := e₂.eq_edgeMatch_of_one
  rw [edgeMatch_val, Equiv.Perm.support_swap huv1] at hx1
  rw [edgeMatch_val, Equiv.Perm.support_swap huv2] at hx2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
  have hσ1 := (subMatch_edgeMatch_iff huv1 σ).mp h1
  have hσ2 := (subMatch_edgeMatch_iff huv2 σ).mp h2
  rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> subst h
  · have : v1 = v2 := by rw [← hσ1, ← hσ2]
    subst this; rfl
  · have : v1 = u2 := by rw [← hσ1, ← hσ2, σ.apply_apply]
    subst this; exact edgeMatch_comm _ _ huv1
  · have : u1 = v2 := by rw [← hσ2, ← hσ1, σ.apply_apply]
    subst this; exact edgeMatch_comm _ _ huv1
  · have : u1 = u2 := by have := congrArg σ.val (hσ1.trans hσ2.symm); simpa [σ.apply_apply] using this
    subst this; rfl

/-- For any `σ : PM n` and `c ≤ n`, the number of `σ`-invariant `2c`-subsets is `Nat.choose n c`. -/
lemma card_split_subsets_of_PM {n c : ℕ} (σ : PM n) :
    (((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).filter
      (fun S => ∀ x ∈ S, σ.val x ∈ S)).card = Nat.choose n c := by
  let Eσ := Finset.univ.filter (fun e : PartialMatch n 1 => subMatch e.val σ.val)
  have hEσ_card : Eσ.card = n := card_edges_in_PM σ
  conv_rhs => rw [← hEσ_card, ← Finset.card_powersetCard]
  symm
  refine Finset.card_bij (fun U _ => U.biUnion (fun e => e.val.support)) ?_ ?_ ?_
  · intro U hU
    rw [Finset.mem_powersetCard] at hU
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    have hdisj : Set.PairwiseDisjoint (U : Set (PartialMatch n 1)) (fun e => e.val.support) := by
      intro e₁ he₁ e₂ he₂ hne
      exact disjoint_support_edges_of_PM σ (Finset.mem_filter.mp (hU.1 he₁)).2
        (Finset.mem_filter.mp (hU.1 he₂)).2 hne
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_biUnion hdisj]
      have h2 : ∀ e ∈ U, e.val.support.card = 2 := fun e _ => e.prop.2
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hU.2, mul_comm]
    · intro x hx
      rw [Finset.mem_biUnion] at hx ⊢
      obtain ⟨e, heU, hxe⟩ := hx
      have heσ := (Finset.mem_filter.mp (hU.1 heU)).2
      exact ⟨e, heU, by rw [heσ x hxe]; exact e.apply_mem_support hxe⟩
  · intro U₁ hU₁ U₂ hU₂ heq
    rw [Finset.mem_powersetCard] at hU₁ hU₂
    ext e
    constructor
    · intro he1
      have he1_σ := (Finset.mem_filter.mp (hU₁.1 he1)).2
      obtain ⟨u, v, huv, rfl⟩ := e.eq_edgeMatch_of_one
      have hu : u ∈ U₂.biUnion (fun e' => e'.val.support) := by
        rw [← heq]; exact Finset.mem_biUnion.mpr ⟨_, he1, by rw [edgeMatch_val, Equiv.Perm.support_swap huv]; simp⟩
      rw [Finset.mem_biUnion] at hu
      obtain ⟨e', he'2, hue'⟩ := hu
      have he'_σ := (Finset.mem_filter.mp (hU₂.1 he'2)).2
      by_contra hnot
      have hne : edgeMatch u v huv ≠ e' := fun h => hnot (h ▸ he'2)
      exact Finset.disjoint_left.mp (disjoint_support_edges_of_PM σ he1_σ he'_σ hne)
        (by rw [edgeMatch_val, Equiv.Perm.support_swap huv]; simp) hue'
    · intro he2
      have he2_σ := (Finset.mem_filter.mp (hU₂.1 he2)).2
      obtain ⟨u, v, huv, rfl⟩ := e.eq_edgeMatch_of_one
      have hu : u ∈ U₁.biUnion (fun e' => e'.val.support) := by
        rw [heq]; exact Finset.mem_biUnion.mpr ⟨_, he2, by rw [edgeMatch_val, Equiv.Perm.support_swap huv]; simp⟩
      rw [Finset.mem_biUnion] at hu
      obtain ⟨e', he'1, hue'⟩ := hu
      have he'_σ := (Finset.mem_filter.mp (hU₁.1 he'1)).2
      by_contra hnot
      have hne : edgeMatch u v huv ≠ e' := fun h => hnot (h ▸ he'1)
      exact Finset.disjoint_left.mp (disjoint_support_edges_of_PM σ he2_σ he'_σ hne)
        (by rw [edgeMatch_val, Equiv.Perm.support_swap huv]; simp) hue'
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    let U := Eσ.filter (fun e => e.val.support ⊆ S)
    have hbiU : U.biUnion (fun e => e.val.support) = S := by
      ext x; rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨e, heU, hxe⟩; exact (Finset.mem_filter.mp heU).2 hxe
      · intro hx
        let ex := edgeMatch x (σ.val x) (σ.ne_self x).symm
        refine ⟨ex, ?_, by rw [edgeMatch_val, Equiv.Perm.support_swap (σ.ne_self x).symm]; simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (subMatch_edgeMatch_iff _ σ).mpr rfl⟩, ?_⟩
        intro y hy
        rw [edgeMatch_val, Equiv.Perm.support_swap (σ.ne_self x).symm] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hx
        · exact hS.2 x hx
    have hdisj : Set.PairwiseDisjoint (U : Set (PartialMatch n 1)) (fun e => e.val.support) := by
      intro e₁ he₁ e₂ he₂ hne
      exact disjoint_support_edges_of_PM σ (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2 hne
    have hUcard : U.card = c := by
      have h1 := congrArg Finset.card hbiU
      rw [Finset.card_biUnion hdisj, hS.1.2] at h1
      have h2 : ∀ e ∈ U, e.val.support.card = 2 := fun e _ => e.prop.2
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at h1
      omega
    exact ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hUcard⟩, hbiU⟩

/-- Predicate: `S` splits `(σ, τ)` with a single `2c`-cycle on `S`. -/
def goodSplitRel {n : ℕ} (c : ℕ) (hc : 2 ≤ c) (σ τ : PM n) (S : Finset (Fin (2 * n))) : Prop :=
  ∃ (hσ : ∀ x ∈ S, σ.val x ∈ S) (hτ : ∀ x ∈ S, τ.val x ∈ S) (hS : S.card = 2 * c),
    pmRel (singleCyclePart c (by omega)) (splitEquiv S hS ⟨σ, hσ⟩).1 (splitEquiv S hS ⟨τ, hτ⟩).1

/-- Helper: `cycleFactorsFinset` of a product of two disjoint permutations is the union. -/
lemma disjoint_cycleFactorsFinset_mul {α : Type*} [Fintype α] [DecidableEq α]
    {a b : Equiv.Perm α} (h : Disjoint a b) :
    (a * b).cycleFactorsFinset = a.cycleFactorsFinset ∪ b.cycleFactorsFinset := by
  ext c
  simp only [Finset.mem_union, Equiv.Perm.mem_cycleFactorsFinset_iff]
  have hdisj_s := Equiv.Perm.disjoint_iff_disjoint_support.mp h
  constructor
  · rintro ⟨hc, heq⟩
    obtain ⟨x, hx⟩ := hc.nonempty_support
    have hab : (a * b) x ≠ x := by rw [← heq x hx]; exact Equiv.Perm.mem_support.mp hx
    by_cases hxa : x ∈ a.support
    · left
      refine ⟨hc, fun y hy => ?_⟩
      have hya : y ∈ a.support := by
        obtain ⟨k, hk⟩ := hc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
        have hstep : ∀ z ∈ c.support, z ∈ a.support → c z ∈ a.support ∧ c⁻¹ z ∈ a.support := fun z hz hza => by
          have hzb : b z = z := Equiv.Perm.notMem_support.mp (Finset.disjoint_left.mp hdisj_s hza)
          have hcz : c z = a z := by rw [heq z hz, Equiv.Perm.mul_apply, hzb]
          have hcz_mem : c z ∈ a.support := by
            rw [hcz, Equiv.Perm.mem_support]; intro hf; exact Equiv.Perm.mem_support.mp hza (a.injective hf)
          have hcinv_supp : c⁻¹ z ∈ c.support := by
            rw [Equiv.Perm.mem_support]; intro hf
            have h1 : c⁻¹ z = z := hf.symm.trans (Equiv.apply_symm_apply c z)
            exact Equiv.Perm.mem_support.mp hz (by rw [← h1, hf])
          have hcinv_a : c⁻¹ z ∈ a.support := by
            by_contra hnot
            have h1 : a (c⁻¹ z) = c⁻¹ z := Equiv.Perm.notMem_support.mp hnot
            have h2 : b (c⁻¹ z) ∈ b.support ∨ b (c⁻¹ z) = c⁻¹ z := by
              by_cases hb : c⁻¹ z ∈ b.support
              · left; rw [Equiv.Perm.mem_support]; intro hf; exact Equiv.Perm.mem_support.mp hb (b.injective hf)
              · right; exact Equiv.Perm.notMem_support.mp hb
            have hz_eq : z = (a * b) (c⁻¹ z) := by
              rw [← heq _ hcinv_supp]; exact (Equiv.apply_symm_apply c z).symm
            rw [Equiv.Perm.mul_apply] at hz_eq
            rcases h2 with hbm | hbf
            · have ha_fix : a (b (c⁻¹ z)) = b (c⁻¹ z) :=
                Equiv.Perm.notMem_support.mp (Finset.disjoint_right.mp hdisj_s hbm)
              rw [ha_fix] at hz_eq
              exact Finset.disjoint_left.mp hdisj_s hza (hz_eq ▸ hbm)
            · rw [hbf, h1] at hz_eq
              exact hnot (hz_eq ▸ hza)
          exact ⟨hcz_mem, hcinv_a⟩
        have hnat : ∀ m : ℕ, (c ^ m) x ∈ c.support ∧ (c ^ m) x ∈ a.support := fun m => by
          induction m with
          | zero => exact ⟨hx, hxa⟩
          | succ m ihm =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact ⟨by rw [Equiv.Perm.mem_support]; intro hf; exact Equiv.Perm.mem_support.mp ihm.1 (c.injective hf),
                   (hstep _ ihm.1 ihm.2).1⟩
        have hneg : ∀ m : ℕ, (c⁻¹ ^ m) x ∈ c.support ∧ (c⁻¹ ^ m) x ∈ a.support := fun m => by
          induction m with
          | zero => exact ⟨hx, hxa⟩
          | succ m ihm =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            have hc1 : c⁻¹ ((c⁻¹ ^ m) x) ∈ c.support := by
              rw [Equiv.Perm.mem_support]; intro hf
              have h1 : c⁻¹ ((c⁻¹ ^ m) x) = (c⁻¹ ^ m) x := hf.symm.trans (Equiv.apply_symm_apply c ((c⁻¹ ^ m) x))
              exact Equiv.Perm.mem_support.mp ihm.1 (by rw [← h1, hf])
            exact ⟨hc1, (hstep _ ihm.1 ihm.2).2⟩
        cases k with
        | ofNat m =>
          rw [Int.ofNat_eq_natCast, zpow_natCast] at hk
          rw [← hk]; exact (hnat m).2
        | negSucc m =>
          have h1 : (c ^ Int.negSucc m) x = (c⁻¹ ^ (m + 1)) x := by rw [zpow_negSucc, inv_pow]
          rw [← hk, h1]; exact (hneg (m + 1)).2
      rw [heq y hy, Equiv.Perm.mul_apply, Equiv.Perm.notMem_support.mp (Finset.disjoint_left.mp hdisj_s hya)]
    · right
      have hxb : x ∈ b.support := by
        rw [Equiv.Perm.mem_support]; intro hfb
        apply hab; rw [Equiv.Perm.mul_apply, hfb, Equiv.Perm.notMem_support.mp hxa]
      refine ⟨hc, fun y hy => ?_⟩
      have hyb : y ∈ b.support := by
        obtain ⟨k, hk⟩ := hc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
        have hstep : ∀ z ∈ c.support, z ∈ b.support → c z ∈ b.support ∧ c⁻¹ z ∈ b.support := fun z hz hzb => by
          have hbz : b z ∈ b.support := by
            rw [Equiv.Perm.mem_support]; intro hf; exact Equiv.Perm.mem_support.mp hzb (b.injective hf)
          have haz : a (b z) = b z := Equiv.Perm.notMem_support.mp (Finset.disjoint_right.mp hdisj_s hbz)
          have hcz : c z = b z := by rw [heq z hz, Equiv.Perm.mul_apply, haz]
          have hcinv_supp : c⁻¹ z ∈ c.support := by
            rw [Equiv.Perm.mem_support]; intro hf
            have h1 : c⁻¹ z = z := hf.symm.trans (Equiv.apply_symm_apply c z)
            exact Equiv.Perm.mem_support.mp hz (by rw [← h1, hf])
          have hcinv_b : c⁻¹ z ∈ b.support := by
            by_contra hnot
            have h1 : b (c⁻¹ z) = c⁻¹ z := Equiv.Perm.notMem_support.mp hnot
            have hz_eq : z = (a * b) (c⁻¹ z) := by
              rw [← heq _ hcinv_supp]; exact (Equiv.apply_symm_apply c z).symm
            rw [Equiv.Perm.mul_apply, h1] at hz_eq
            by_cases ha : c⁻¹ z ∈ a.support
            · have ham : a (c⁻¹ z) ∈ a.support := by
                rw [Equiv.Perm.mem_support]; intro hf; exact Equiv.Perm.mem_support.mp ha (a.injective hf)
              exact Finset.disjoint_left.mp hdisj_s (hz_eq ▸ ham) hzb
            · rw [Equiv.Perm.notMem_support.mp ha] at hz_eq
              exact hnot (hz_eq ▸ hzb)
          exact ⟨hcz ▸ hbz, hcinv_b⟩
        have hnat : ∀ m : ℕ, (c ^ m) x ∈ c.support ∧ (c ^ m) x ∈ b.support := fun m => by
          induction m with
          | zero => exact ⟨hx, hxb⟩
          | succ m ihm =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact ⟨by rw [Equiv.Perm.mem_support]; intro hf; exact Equiv.Perm.mem_support.mp ihm.1 (c.injective hf),
                   (hstep _ ihm.1 ihm.2).1⟩
        have hneg : ∀ m : ℕ, (c⁻¹ ^ m) x ∈ c.support ∧ (c⁻¹ ^ m) x ∈ b.support := fun m => by
          induction m with
          | zero => exact ⟨hx, hxb⟩
          | succ m ihm =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            have hc1 : c⁻¹ ((c⁻¹ ^ m) x) ∈ c.support := by
              rw [Equiv.Perm.mem_support]; intro hf
              have h1 : c⁻¹ ((c⁻¹ ^ m) x) = (c⁻¹ ^ m) x := hf.symm.trans (Equiv.apply_symm_apply c ((c⁻¹ ^ m) x))
              exact Equiv.Perm.mem_support.mp ihm.1 (by rw [← h1, hf])
            exact ⟨hc1, (hstep _ ihm.1 ihm.2).2⟩
        cases k with
        | ofNat m =>
          rw [Int.ofNat_eq_natCast, zpow_natCast] at hk
          rw [← hk]; exact (hnat m).2
        | negSucc m =>
          have h1 : (c ^ Int.negSucc m) x = (c⁻¹ ^ (m + 1)) x := by rw [zpow_negSucc, inv_pow]
          rw [← hk, h1]; exact (hneg (m + 1)).2
      have hby : b y ∈ b.support := by
        rw [Equiv.Perm.mem_support]; intro hf; exact Equiv.Perm.mem_support.mp hyb (b.injective hf)
      rw [heq y hy, Equiv.Perm.mul_apply, Equiv.Perm.notMem_support.mp (Finset.disjoint_right.mp hdisj_s hby)]
  · rintro (⟨hc, heq⟩ | ⟨hc, heq⟩)
    · refine ⟨hc, fun y hy => ?_⟩
      have hya : y ∈ a.support := by rw [Equiv.Perm.mem_support, ← heq y hy]; exact Equiv.Perm.mem_support.mp hy
      rw [Equiv.Perm.mul_apply, Equiv.Perm.notMem_support.mp (Finset.disjoint_left.mp hdisj_s hya), heq y hy]
    · refine ⟨hc, fun y hy => ?_⟩
      have hyb : y ∈ b.support := by rw [Equiv.Perm.mem_support, ← heq y hy]; exact Equiv.Perm.mem_support.mp hy
      have hby : b y ∈ b.support := by
        rw [Equiv.Perm.mem_support]; intro hf; exact Equiv.Perm.mem_support.mp hyb (b.injective hf)
      rw [Equiv.Perm.mul_apply, Equiv.Perm.notMem_support.mp (Finset.disjoint_right.mp hdisj_s hby), heq y hy]

open Classical in
/-- For `pmRel μ σ τ` and `c ≥ 2`, the number of `2c`-subsets `S` isolating a `2c`-cycle
    of `σ ∪ τ` is exactly `partCount μ c`. -/
lemma card_good_subsets_c {n c : ℕ} (hc2 : 2 ≤ c) (μ : Nat.Partition n) {σ τ : PM n}
    (hrel : pmRel μ σ τ) :
    (((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).filter
      (goodSplitRel c hc2 σ τ)).card = partCount μ c := by
  let π := σ.val * τ.val
  let Cc := π.cycleFactorsFinset.filter (fun d => d.support.card = c)
  let GoodS := ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).filter (goodSplitRel c hc2 σ τ)
  let pair (d : Equiv.Perm (Fin (2 * n))) : Equiv.Perm (Fin (2 * n)) := σ.val * d⁻¹ * σ.val
  let Φ (d : Equiv.Perm (Fin (2 * n))) : Finset (Fin (2 * n)) := d.support ∪ (pair d).support
  have hCc_card : Cc.card = 2 * partCount μ c := by
    have hcnt : π.cycleType.count c = 2 * partCount μ c := by
      rw [hrel, doubleGe2, Multiset.count_add, Multiset.count_filter_of_pos hc2]; unfold partCount; omega
    rw [Equiv.Perm.cycleType_def] at hcnt
    rw [← hcnt]
    have h1 : (π.cycleFactorsFinset.val.map (Finset.card ∘ Equiv.Perm.support)).count c =
        (Multiset.filter (fun d : Equiv.Perm (Fin (2 * n)) => d.support.card = c) π.cycleFactorsFinset.val).card := by
      rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
      congr 1; apply Multiset.filter_congr; intro d _; simp [eq_comm]
    change (Multiset.filter (fun d : Equiv.Perm (Fin (2 * n)) => d.support.card = c) π.cycleFactorsFinset.val).card = _
    exact h1.symm
  have hΦ_maps : ∀ d ∈ Cc, Φ d ∈ GoodS := by
    intro d hd
    have hd_cyc := (Finset.mem_filter.mp hd).1
    have hd_card : d.support.card = c := (Finset.mem_filter.mp hd).2
    obtain ⟨hp_cyc, hp_ne, hp_card⟩ := cycleFactors_fpf_pair σ τ hd_cyc
    have hdisj_d : Disjoint d (pair d) := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π hd_cyc hp_cyc hp_ne.symm
    have hScard : (Φ d).card = 2 * c := by
      rw [Finset.card_union_of_disjoint (Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj_d), hp_card, hd_card]; omega
    have hσ_swap : ∀ x : Fin (2 * n), x ∈ d.support ↔ σ.val x ∈ (pair d).support := fun x => by
      simp only [Equiv.Perm.mem_support, pair, Equiv.Perm.mul_apply, σ.apply_apply]
      constructor
      · intro hx hfix
        have h1 := σ.val.injective hfix
        have h2 := congrArg d h1
        change d (d.symm x) = d x at h2
        rw [Equiv.apply_symm_apply] at h2
        exact hx h2.symm
      · intro hx hfix
        apply hx
        have h1 : d⁻¹ x = x := by
          have := congrArg (fun z => d⁻¹ z) hfix
          simpa [Equiv.Perm.inv_def] using this.symm
        rw [h1]
    have hσ_inv : ∀ x ∈ Φ d, σ.val x ∈ Φ d := fun x hx => by
      rw [Finset.mem_union] at hx ⊢
      rcases hx with h1 | h2
      · exact Or.inr ((hσ_swap x).mp h1)
      · exact Or.inl ((hσ_swap (σ.val x)).mpr (by rw [σ.apply_apply]; exact h2))
    have hπ_inv : ∀ x ∈ Φ d, π x ∈ Φ d := fun x hx => by
      rw [Finset.mem_union] at hx ⊢
      rcases hx with h1 | h2
      · left
        have heq := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hd_cyc).2 x h1
        rw [← heq, Equiv.Perm.mem_support]; intro hf; exact Equiv.Perm.mem_support.mp h1 (d.injective hf)
      · right
        have heq := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hp_cyc).2 x h2
        rw [← heq, Equiv.Perm.mem_support]; intro hf; exact Equiv.Perm.mem_support.mp h2 ((pair d).injective hf)
    have hτ_inv : ∀ x ∈ Φ d, τ.val x ∈ Φ d := fun x hx => by
      have hτ : τ.val x = σ.val (π x) := by simp [π, Equiv.Perm.mul_apply, σ.apply_apply]
      rw [hτ]; exact hσ_inv _ (hπ_inv x hx)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, hσ_inv, hτ_inv, hScard, ?_⟩
    unfold pmRel
    rw [doubleGe2_singleCyclePart hc2]
    let eS := equivFinOfCard (Φ d) hScard
    let π1 := eS.symm.permCongr ((splitEquiv (Φ d) hScard ⟨σ, hσ_inv⟩).1.val *
        (splitEquiv (Φ d) hScard ⟨τ, hτ_inv⟩).1.val)
    have hof_eq : Equiv.Perm.ofSubtype π1 = d * pair d := by
      apply Equiv.Perm.ext; intro x
      by_cases hx : x ∈ Φ d
      · rw [Equiv.Perm.ofSubtype_apply_of_mem π1 hx]
        have hπ1x : (π1 ⟨x, hx⟩).val = π x := by
          simp [π1, splitEquiv, FpfInv.congr, Equiv.permCongr_apply, eS, π, Equiv.Perm.mul_apply]
        rw [hπ1x]
        rw [Finset.mem_union] at hx
        rcases hx with h1 | h2
        · have hnot : x ∉ (pair d).support := Finset.disjoint_left.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj_d) h1
          conv_rhs => rw [Equiv.Perm.mul_apply, Equiv.Perm.notMem_support.mp hnot]
          exact ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hd_cyc).2 x h1).symm
        · have h2p : pair d x ∈ (pair d).support := by
            rw [Equiv.Perm.mem_support]; intro hf; exact Equiv.Perm.mem_support.mp h2 ((pair d).injective hf)
          have hnot : pair d x ∉ d.support := Finset.disjoint_right.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj_d) h2p
          conv_rhs => rw [Equiv.Perm.mul_apply, Equiv.Perm.notMem_support.mp hnot]
          exact ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hp_cyc).2 x h2).symm
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem π1 hx]
        rw [Finset.mem_union, not_or] at hx
        rw [Equiv.Perm.mul_apply, Equiv.Perm.notMem_support.mp hx.2, Equiv.Perm.notMem_support.mp hx.1]
    have hct : ((splitEquiv (Φ d) hScard ⟨σ, hσ_inv⟩).1.val *
        (splitEquiv (Φ d) hScard ⟨τ, hτ_inv⟩).1.val).cycleType = (d * pair d).cycleType := by
      rw [← hof_eq, Equiv.Perm.cycleType_ofSubtype, cycleType_permCongr]
    rw [hct, hdisj_d.cycleType_mul, (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hd_cyc).1.cycleType,
        (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hp_cyc).1.cycleType, hd_card, hp_card, hd_card]
    rfl
  have hfib_two : ∀ S ∈ GoodS, (Cc.filter (fun d => Φ d = S)).card = 2 := by
    intro S hS
    obtain ⟨hσ, hτ, hScard, hrel1⟩ := (Finset.mem_filter.mp hS).2
    let eS := equivFinOfCard S hScard
    let eC := equivFinComplOfCard S hScard
    let π1_sub := eS.symm.permCongr ((splitEquiv S hScard ⟨σ, hσ⟩).1.val * (splitEquiv S hScard ⟨τ, hτ⟩).1.val)
    let π2_sub := eC.symm.permCongr ((splitEquiv S hScard ⟨σ, hσ⟩).2.val * (splitEquiv S hScard ⟨τ, hτ⟩).2.val)
    let π1 := Equiv.Perm.ofSubtype π1_sub
    let π2 := Equiv.Perm.ofSubtype π2_sub
    have hdisj12 : Disjoint π1 π2 := by
      rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
      intro x hx1 hx2; rw [Equiv.Perm.mem_support] at hx1 hx2
      by_cases hx : x ∈ S
      · exact hx2 (Equiv.Perm.ofSubtype_apply_of_not_mem π2_sub (not_not.mpr hx))
      · exact hx1 (Equiv.Perm.ofSubtype_apply_of_not_mem π1_sub hx)
    have hπ_eq : π = π1 * π2 := by
      apply Equiv.Perm.ext; intro x
      simp only [π, π1, π2, Equiv.Perm.mul_apply]
      by_cases hx : x ∈ S
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem π2_sub (not_not.mpr hx),
            Equiv.Perm.ofSubtype_apply_of_mem π1_sub hx]
        simp [π1_sub, splitEquiv, FpfInv.congr, Equiv.permCongr_apply, eS]
      · rw [Equiv.Perm.ofSubtype_apply_of_mem π2_sub hx,
            Equiv.Perm.ofSubtype_apply_of_not_mem π1_sub (π2_sub ⟨x, hx⟩).prop]
        simp [π2_sub, splitEquiv, FpfInv.congr, Equiv.permCongr_apply, eC]
    have hπ1_ct : π1.cycleType = {c, c} := by
      rw [show π1 = Equiv.Perm.ofSubtype π1_sub from rfl, Equiv.Perm.cycleType_ofSubtype,
          cycleType_permCongr, ← doubleGe2_singleCyclePart hc2]
      exact hrel1
    have hπ1_card : π1.cycleFactorsFinset.card = 2 := by
      have := congrArg Multiset.card hπ1_ct
      rw [Equiv.Perm.cycleType_def, Multiset.card_map] at this
      simpa using this
    obtain ⟨d1, d2, h12, hπ1_eq⟩ := Finset.card_eq_two.mp hπ1_card
    have hd_in_π : ∀ d ∈ π1.cycleFactorsFinset, d ∈ Cc ∧ d.support ⊆ S := by
      intro d hd
      have hcard_d : d.support.card = c := by
        have hmem : d.support.card ∈ π1.cycleType := by
          rw [Equiv.Perm.cycleType_def, Multiset.mem_map]; exact ⟨d, hd, rfl⟩
        rw [hπ1_ct] at hmem; simp at hmem; exact hmem
      have hsub : d.support ⊆ S := fun x hx => by
        by_contra hnot
        have hfix : π1 x = x := Equiv.Perm.ofSubtype_apply_of_not_mem π1_sub hnot
        have heq := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hd).2 x hx
        exact Equiv.Perm.mem_support.mp hx (heq.trans hfix)
      have hdπ : d ∈ π.cycleFactorsFinset := by
        rw [hπ_eq, disjoint_cycleFactorsFinset_mul hdisj12]; exact Finset.mem_union_left _ hd
      exact ⟨Finset.mem_filter.mpr ⟨hdπ, hcard_d⟩, hsub⟩
    have hd1_in : d1 ∈ π1.cycleFactorsFinset := hπ1_eq ▸ by simp
    have hd2_in : d2 ∈ π1.cycleFactorsFinset := hπ1_eq ▸ by simp
    have hpair1 : pair d1 = d2 := by
      have hp_cyc := (cycleFactors_fpf_pair σ τ (Finset.mem_filter.mp (hd_in_π d1 hd1_in).1).1).1
      have hp_ne := (cycleFactors_fpf_pair σ τ (Finset.mem_filter.mp (hd_in_π d1 hd1_in).1).1).2.1
      have hp_sub : (pair d1).support ⊆ S := fun y hy => by
        have hσy : σ.val y ∈ d1.support := by
          rw [Equiv.Perm.mem_support] at hy ⊢
          intro hf; apply hy
          have h1 : d1⁻¹ (σ.val y) = σ.val y := by
            have := congrArg (fun z => d1⁻¹ z) hf
            simpa [Equiv.Perm.inv_def] using this.symm
          simp [pair, Equiv.Perm.mul_apply, h1, σ.apply_apply]
        have := hσ (σ.val y) ((hd_in_π d1 hd1_in).2 hσy)
        rwa [σ.apply_apply] at this
      change pair d1 ∈ π.cycleFactorsFinset at hp_cyc
      rw [hπ_eq, disjoint_cycleFactorsFinset_mul hdisj12, Finset.mem_union] at hp_cyc
      rcases hp_cyc with h1 | h2
      · rw [hπ1_eq] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        exact h1.resolve_left hp_ne
      · obtain ⟨y, hy⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp h2).1.nonempty_support
        have hyS : y ∈ S := hp_sub hy
        have hfix : π2 y = y := Equiv.Perm.ofSubtype_apply_of_not_mem π2_sub (not_not.mpr hyS)
        exact absurd ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp h2).2 y hy |>.trans hfix)
          (Equiv.Perm.mem_support.mp hy)
    have hpair2 : pair d2 = d1 := by
      rw [← hpair1]; simp only [pair, mul_inv_rev, inv_inv, σ.inv_eq]
      calc σ.val * (σ.val * d1 * σ.val) * σ.val = (σ.val * σ.val) * d1 * (σ.val * σ.val) := by group
        _ = d1 := by rw [σ.prop.1, one_mul, mul_one]
    have hunion : d1.support ∪ d2.support = S := by
      have hdisj12d : Disjoint d1.support d2.support :=
        Equiv.Perm.disjoint_iff_disjoint_support.mp
          (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π1 hd1_in hd2_in h12)
      refine Finset.eq_of_subset_of_card_le
        (Finset.union_subset (hd_in_π d1 hd1_in).2 (hd_in_π d2 hd2_in).2) ?_
      rw [Finset.card_union_of_disjoint hdisj12d, (Finset.mem_filter.mp (hd_in_π d1 hd1_in).1).2,
          (Finset.mem_filter.mp (hd_in_π d2 hd2_in).1).2, hScard]; omega
    have hfilt_eq : Cc.filter (fun d => Φ d = S) = {d1, d2} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hdC, hΦ⟩
        have hd_sub : d.support ⊆ S := by rw [← hΦ]; exact Finset.subset_union_left
        have hdπ := (Finset.mem_filter.mp hdC).1
        rw [hπ_eq, disjoint_cycleFactorsFinset_mul hdisj12, Finset.mem_union] at hdπ
        rcases hdπ with h1 | h2
        · rw [hπ1_eq] at h1; simpa using h1
        · obtain ⟨y, hy⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp h2).1.nonempty_support
          have hfix : π2 y = y := Equiv.Perm.ofSubtype_apply_of_not_mem π2_sub (not_not.mpr (hd_sub hy))
          exact absurd ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp h2).2 y hy |>.trans hfix)
            (Equiv.Perm.mem_support.mp hy)
      · rintro (hd1 | hd2)
        · subst hd1; exact ⟨(hd_in_π d hd1_in).1, by simp [Φ, hpair1, hunion]⟩
        · subst hd2; exact ⟨(hd_in_π d hd2_in).1, by simp [Φ, hpair2, Finset.union_comm, hunion]⟩
    rw [hfilt_eq, Finset.card_pair h12]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := Φ) (s := Cc) (t := GoodS) (fun d hd => hΦ_maps d hd)
  rw [Finset.sum_congr rfl hfib_two, Finset.sum_const, smul_eq_mul, hCc_card] at hfib
  change GoodS.card = partCount μ c
  omega

open Classical in
/-- Valency `c`-part peeling identity (`c ≥ 2`):
    `r_c(μ) * v_μ = choose n c * v_{[c]} * v_{μ \ {c}}`. -/
theorem valency_peelPart {n c : ℕ} (hc2 : 2 ≤ c) (μ : Nat.Partition n) (hc : c ∈ μ.parts) :
    partCount μ c * valency n μ =
      Nat.choose n c * valency c (singleCyclePart c (by omega)) * valency (n - c) (peelPart μ hc) := by
  let σ := stdPM n
  let Pset := (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)
  have hlhs : ∑ τ ∈ Finset.univ.filter (fun τ : PM n => pmRel μ σ τ),
      (Pset.filter (goodSplitRel c hc2 σ τ)).card = partCount μ c * valency n μ := by
    rw [Finset.sum_congr rfl fun τ hτ => card_good_subsets_c hc2 μ (Finset.mem_filter.mp hτ).2,
        Finset.sum_const, smul_eq_mul, card_filter_pmRel, mul_comm]
  have hrhs : ∑ S ∈ Pset.filter (fun S => ∀ x ∈ S, σ.val x ∈ S),
      (Finset.univ.filter (fun τ : PM n => pmRel μ σ τ ∧ goodSplitRel c hc2 σ τ S)).card =
      Nat.choose n c * valency c (singleCyclePart c (by omega)) * valency (n - c) (peelPart μ hc) := by
    have hterm : ∀ S ∈ Pset.filter (fun S => ∀ x ∈ S, σ.val x ∈ S),
        (Finset.univ.filter (fun τ : PM n => pmRel μ σ τ ∧ goodSplitRel c hc2 σ τ S)).card =
          valency c (singleCyclePart c (by omega)) * valency (n - c) (peelPart μ hc) := by
      intro S hS
      have hScard : S.card = 2 * c := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      have hσ : ∀ x ∈ S, σ.val x ∈ S := (Finset.mem_filter.mp hS).2
      let σ12 := splitEquiv S hScard ⟨σ, hσ⟩
      rw [← card_filter_pmRel (singleCyclePart c (by omega)) σ12.1,
          ← card_filter_pmRel (peelPart μ hc) σ12.2, ← Finset.card_product]
      refine Finset.card_bij
        (fun τ hτ => splitEquiv S hScard ⟨τ, (Finset.mem_filter.mp hτ).2.2.choose_spec.choose⟩) ?_ ?_ ?_
      · intro τ hτ
        obtain ⟨hrel, _, hτinv, hSc', hrel1⟩ := (Finset.mem_filter.mp hτ).2
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        have hct := cycleType_splitEquiv S hScard ⟨σ, hσ⟩ ⟨τ, hτinv⟩
        rw [hrel, doubleGe2_peelPart μ hc hc2] at hct
        have hrel1' : ((splitEquiv S hScard ⟨σ, hσ⟩).1.val * (splitEquiv S hScard ⟨τ, hτinv⟩).1.val).cycleType = {c, c} := by
          simpa [pmRel, doubleGe2_singleCyclePart hc2] using hrel1
        rw [hrel1'] at hct
        refine ⟨by simpa [pmRel, doubleGe2_singleCyclePart hc2] using hrel1', ?_⟩
        unfold pmRel; exact (add_left_cancel hct).symm
      · intro τ₁ h₁ τ₂ h₂ heq
        exact congrArg (fun x : splitPM S => x.val) ((splitEquiv S hScard).injective heq)
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        let τs := (splitEquiv S hScard).symm p
        refine ⟨τs.val, ?_, by simp [τs]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hct := cycleType_splitEquiv S hScard ⟨σ, hσ⟩ τs
        have hinv : splitEquiv S hScard τs = p := (splitEquiv S hScard).apply_symm_apply p
        rw [hinv] at hct
        refine ⟨?_, hσ, τs.prop, hScard, ?_⟩
        · unfold pmRel; rw [hct, doubleGe2_peelPart μ hc hc2]
          have h1 : (σ12.1.val * p.1.val).cycleType = {c, c} := by
            simpa [pmRel, doubleGe2_singleCyclePart hc2] using hp.1
          rw [h1, hp.2]
        · simpa [τs, hinv] using hp.1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_split_subsets_of_PM σ, mul_assoc]
  have hswap : ∑ τ ∈ Finset.univ.filter (fun τ : PM n => pmRel μ σ τ),
      (Pset.filter (goodSplitRel c hc2 σ τ)).card =
      ∑ S ∈ Pset.filter (fun S => ∀ x ∈ S, σ.val x ∈ S),
      (Finset.univ.filter (fun τ : PM n => pmRel μ σ τ ∧ goodSplitRel c hc2 σ τ S)).card := by
    simp_rw [Finset.card_filter, Finset.sum_filter]
    have h1 : ∀ τ : PM n,
        (if pmRel μ σ τ then ∑ S ∈ Pset, if goodSplitRel c hc2 σ τ S then 1 else 0 else 0) =
        ∑ S ∈ Pset, if pmRel μ σ τ ∧ goodSplitRel c hc2 σ τ S then 1 else 0 := fun τ => by
      by_cases h : pmRel μ σ τ <;> simp [h]
    have h2 : ∀ S ∈ Pset,
        (if ∀ x ∈ S, σ.val x ∈ S then ∑ τ : PM n, if pmRel μ σ τ ∧ goodSplitRel c hc2 σ τ S then 1 else 0 else 0) =
        ∑ τ : PM n, if pmRel μ σ τ ∧ goodSplitRel c hc2 σ τ S then 1 else 0 := fun S _ => by
      by_cases h : ∀ x ∈ S, σ.val x ∈ S
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
        symm; refine Finset.sum_eq_zero fun τ _ => ?_
        have hnot : ¬ (pmRel μ σ τ ∧ goodSplitRel c hc2 σ τ S) := fun hc => h hc.2.choose
        simp [hnot]
    simp_rw [h1]
    rw [Finset.sum_congr rfl h2]
    exact Finset.sum_comm
  rw [← hlhs, hswap, hrhs]

/-- Explicit shifted matching on `Fin c × Bool` proving `0 < valency c [c]` for all `c ≥ 1`. -/
lemma valency_singleCycle_pos {c : ℕ} (hc : 1 ≤ c) : 0 < valency c (singleCyclePart c hc) := by
  by_cases hc1 : c = 1
  · subst hc1
    have h1 : singleCyclePart 1 hc = idPart 1 := by apply Nat.Partition.ext; rfl
    rw [h1, valency_idPart]; omega
  · have hc2 : 2 ≤ c := by omega
    have : NeZero c := ⟨by omega⟩
    let φ : Fin c × Bool ≃ Fin (2 * c) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; omega)
    let σ0 : FpfInv (Fin c × Bool) :=
      ⟨{ toFun := fun p => (p.1, !p.2)
         invFun := fun p => (p.1, !p.2)
         left_inv := fun ⟨k, b⟩ => by cases b <;> rfl
         right_inv := fun ⟨k, b⟩ => by cases b <;> rfl },
       by ext ⟨k, b⟩ <;> cases b <;> rfl,
       fun ⟨k, b⟩ h => by cases b <;> simp at h⟩
    let τ0 : FpfInv (Fin c × Bool) :=
      ⟨{ toFun := fun p => if p.2 then (p.1 + 1, false) else (p.1 - 1, true)
         invFun := fun p => if p.2 then (p.1 + 1, false) else (p.1 - 1, true)
         left_inv := fun ⟨k, b⟩ => by cases b <;> simp
         right_inv := fun ⟨k, b⟩ => by cases b <;> simp },
       by ext ⟨k, b⟩ <;> cases b <;> simp [Equiv.Perm.mul_apply],
       fun ⟨k, b⟩ h => by cases b <;> simp at h⟩
    let df : Equiv.Perm (Fin c × Bool) :=
      { toFun := fun p => if p.2 then p else (p.1 - 1, false)
        invFun := fun p => if p.2 then p else (p.1 + 1, false)
        left_inv := fun ⟨k, b⟩ => by cases b <;> simp
        right_inv := fun ⟨k, b⟩ => by cases b <;> simp }
    let dt : Equiv.Perm (Fin c × Bool) :=
      { toFun := fun p => if p.2 then (p.1 + 1, true) else p
        invFun := fun p => if p.2 then (p.1 - 1, true) else p
        left_inv := fun ⟨k, b⟩ => by cases b <;> simp
        right_inv := fun ⟨k, b⟩ => by cases b <;> simp }
    have hprod0 : σ0.val * τ0.val = df * dt := by
      ext ⟨k, b⟩ <;> cases b <;> simp [σ0, τ0, df, dt, Equiv.Perm.mul_apply]
    have hdisj : Disjoint df dt := by
      rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
      intro ⟨k, b⟩ h1 h2; rw [Equiv.Perm.mem_support] at h1 h2
      cases b
      · exact h2 rfl
      · exact h1 rfl
    have h1ne0 : (1 : Fin c) ≠ 0 := by
      intro h; have hv := congrArg Fin.val h
      change 1 % c = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hofNat_succ : ∀ m : ℕ, Fin.ofNat c (m + 1) = Fin.ofNat c m + 1 := fun m => by
      apply Fin.ext; change (m + 1) % c = (m % c + 1 % c) % c
      rw [Nat.add_mod]
    have hofNat_val : ∀ k : Fin c, Fin.ofNat c k.val = k := fun k => by
      apply Fin.ext; change k.val % c = k.val; exact Nat.mod_eq_of_lt k.isLt
    have hdf_cyc : df.IsCycle := by
      refine ⟨(0, false), fun h => h1ne0 (by
        have h1 := congrArg Prod.fst h
        change (0 : Fin c) - 1 = 0 at h1
        exact (sub_eq_zero.mp h1).symm), fun ⟨k, b⟩ hy => ?_⟩
      cases b
      · refine ⟨-(k.val : ℤ), ?_⟩
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        have hpow : ∀ m : ℕ, (df⁻¹ ^ m) (0, false) = (Fin.ofNat c m, false) := fun m => by
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [pow_succ', Equiv.Perm.mul_apply, ihm]
            change df.symm (Fin.ofNat c m, false) = (Fin.ofNat c (m + 1), false)
            simp only [df, Equiv.coe_fn_symm_mk, Bool.false_eq_true, ↓reduceIte, hofNat_succ]
        rw [hpow k.val, hofNat_val]
      · exact absurd rfl hy
    have hdt_cyc : dt.IsCycle := by
      refine ⟨(0, true), fun h => h1ne0 (by
        have h1 := congrArg Prod.fst h
        change (0 : Fin c) + 1 = 0 at h1
        simpa using h1), fun ⟨k, b⟩ hy => ?_⟩
      cases b
      · exact absurd rfl hy
      · refine ⟨(k.val : ℤ), ?_⟩
        rw [zpow_natCast]
        have hpow : ∀ m : ℕ, (dt ^ m) (0, true) = (Fin.ofNat c m, true) := fun m => by
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [pow_succ', Equiv.Perm.mul_apply, ihm]
            simp only [dt, Equiv.coe_fn_mk, ↓reduceIte, hofNat_succ]
        rw [hpow k.val, hofNat_val]
    have hdf_card : df.support.card = c := by
      have hsupp : df.support = Finset.univ.image (fun k : Fin c => (k, false)) := by
        ext ⟨k, b⟩; simp only [Equiv.Perm.mem_support, Finset.mem_image, Finset.mem_univ, true_and]
        cases b
        · simp [df, sub_eq_self, h1ne0]
        · simp [df]
      rw [hsupp, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_univ, Fintype.card_fin]
    have hdt_card : dt.support.card = c := by
      have hsupp : dt.support = Finset.univ.image (fun k : Fin c => (k, true)) := by
        ext ⟨k, b⟩; simp only [Equiv.Perm.mem_support, Finset.mem_image, Finset.mem_univ, true_and]
        cases b
        · simp [dt]
        · simp [dt, h1ne0]
      rw [hsupp, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_univ, Fintype.card_fin]
    let σ := σ0.congr φ
    let τ := τ0.congr φ
    have hrel : pmRel (singleCyclePart c hc) σ τ := by
      unfold pmRel
      rw [doubleGe2_singleCyclePart hc2]
      have hmul : σ.val * τ.val = φ.permCongr (σ0.val * τ0.val) := by
        ext y; simp [σ, τ, FpfInv.congr, Equiv.permCongr_apply]
      rw [hmul, cycleType_permCongr, hprod0, hdisj.cycleType_mul,
          hdf_cyc.cycleType, hdt_cyc.cycleType, hdf_card, hdt_card]; rfl
    rw [← card_filter_pmRel (singleCyclePart c hc) σ]
    exact Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel⟩⟩

/-- Every relation `μ : Nat.Partition n` has strictly positive valency `valency n μ > 0`. -/
theorem valency_pos : ∀ (n : ℕ) (μ : Nat.Partition n), 0 < valency n μ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro μ
    by_cases hn0 : n = 0
    · subst hn0
      have hμ : μ = idPart 0 := eq_idPart_of_partCount_one_eq μ (by
        have hnil : μ.parts = 0 := by
          by_contra hne; obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
          have := μ.parts_pos ha; have := Multiset.le_sum_of_mem ha; rw [μ.parts_sum] at this; omega
        simp [partCount])
      rw [hμ, valency_idPart]; omega
    · by_cases h1 : 1 ∈ μ.parts
      · have hpeel := valency_peelOne (by omega) μ h1
        have hih := ih (n - 1) (by omega) (peelOne μ h1)
        have hpos : 0 < partCount μ 1 * valency n μ := by rw [hpeel]; exact Nat.mul_pos (by omega) hih
        exact Nat.pos_of_mul_pos_left hpos
      · have hne : μ.parts ≠ 0 := by intro h; have := μ.parts_sum; rw [h] at this; simp at this; omega
        obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
        have hc_pos : 0 < c := μ.parts_pos hc
        have hc2 : 2 ≤ c := by have : c ≠ 1 := fun h => h1 (h ▸ hc); omega
        have hcle : c ≤ n := by have := Multiset.le_sum_of_mem hc; rwa [μ.parts_sum] at this
        have hpeel := valency_peelPart hc2 μ hc
        have hih := ih (n - c) (by omega) (peelPart μ hc)
        have hch : 0 < Nat.choose n c := Nat.choose_pos hcle
        have hsc : 0 < valency c (singleCyclePart c (by omega)) := valency_singleCycle_pos (by omega)
        have hpos : 0 < partCount μ c * valency n μ := by
          rw [hpeel]; exact Nat.mul_pos (Nat.mul_pos hch hsc) hih
        exact Nat.pos_of_mul_pos_left hpos

/-- Right-slice restriction of `f : PMVec n` on a `2c`-subset `S` at fixed `σ₁ : PM c`. -/
def restrictSplit {n c : ℕ} (S : Finset (Fin (2 * n))) (hS : S.card = 2 * c)
    (f : PMVec n) (σ₁ : PM c) : PMVec (n - c) :=
  WithLp.toLp 2 fun σ₂ => f ((splitEquiv S hS).symm (σ₁, σ₂)).val

/-- Left-slice restriction of `f : PMVec n` on a `2c`-subset `S` at fixed `σ₂ : PM (n - c)`. -/
def restrictSplitLeft {n c : ℕ} (S : Finset (Fin (2 * n))) (hS : S.card = 2 * c)
    (f : PMVec n) (σ₂ : PM (n - c)) : PMVec c :=
  WithLp.toLp 2 fun σ₁ => f ((splitEquiv S hS).symm (σ₁, σ₂)).val

/-- Total norm-squared over all `2c`-subsets `S` equals `choose n c * ‖f‖²`. -/
theorem norm_sq_restrictSplit_sum {n c : ℕ} (f : PMVec n) :
    ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).attach,
      ∑ σ₁ : PM c, ‖restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁‖ ^ 2 =
      (Nat.choose n c : ℝ) * ‖f‖ ^ 2 := by
  have hstep : ∀ S : { S : Finset (Fin (2 * n)) // S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c) },
      ∑ σ₁ : PM c, ‖restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f σ₁‖ ^ 2 =
        ∑ σ : PM n, if ∀ x ∈ S.val, σ.val x ∈ S.val then (f σ) ^ 2 else 0 := by
    intro S
    have hScard := (Finset.mem_powersetCard.mp S.prop).2
    simp_rw [norm_sq_PMVec]
    rw [← Finset.sum_product']
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => ((splitEquiv S.val hScard).symm p).val)
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((splitEquiv S.val hScard).symm p).prop⟩)
      (fun a _ b _ h => (splitEquiv S.val hScard).symm.injective (Subtype.ext h))
      (fun σ hσ => ⟨splitEquiv S.val hScard ⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _,
        by simp [Equiv.symm_apply_apply]⟩)
      (fun _ _ => rfl)
  simp_rw [hstep]
  rw [Finset.sum_comm, norm_sq_PMVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).attach.filter
      (fun S => ∀ x ∈ S.val, σ.val x ∈ S.val)).card =
      (((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).filter
      (fun S => ∀ x ∈ S, σ.val x ∈ S)).card := by
    refine Finset.card_bij (fun S _ => S.val)
      (fun S hS => Finset.mem_filter.mpr ⟨S.prop, (Finset.mem_filter.mp hS).2⟩)
      (fun a _ b _ h => Subtype.ext h)
      (fun S hS => ⟨⟨S, (Finset.mem_filter.mp hS).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hS).2⟩, rfl⟩)
  rw [hcard, card_split_subsets_of_PM σ]

open Classical in
/-- **`Lemma L8` (Bilinear Subset-Averaging / `c`-Part Peeling Identity, `c ≥ 2`):**
    `r_c(μ) * ⟪g, A_μ f⟫ = ∑_{|S|=2c} ∑_{σ₁ ~_{[c]} τ₁} ⟪g|_{S,σ₁}, A_{μ\{c}} f|_{S,τ₁}⟫`. -/
theorem L8_subset_avg_bilinear {n c : ℕ} (hc2 : 2 ≤ c) (μ : Nat.Partition n) (hc : c ∈ μ.parts)
    (g f : PMVec n) :
    (partCount μ c : ℝ) * inner ℝ g (A_op μ f) =
      ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).attach,
        ∑ σ₁ : PM c, ∑ τ₁ : PM c,
          if pmRel (singleCyclePart c (by omega)) σ₁ τ₁ then
            inner ℝ (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 g σ₁)
              (A_op (peelPart μ hc) (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f τ₁))
          else 0 := by
  have hterm : ∀ S : { S : Finset (Fin (2 * n)) // S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c) },
      (∑ σ₁ : PM c, ∑ τ₁ : PM c,
        if pmRel (singleCyclePart c (by omega)) σ₁ τ₁ then
          inner ℝ (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 g σ₁)
            (A_op (peelPart μ hc) (restrictSplit S.val (Finset.mem_powersetCard.mp S.prop).2 f τ₁))
        else 0) =
      ∑ σ : PM n, ∑ τ : PM n,
        if pmRel μ σ τ ∧ goodSplitRel c hc2 σ τ S.val then g σ * f τ else 0 := by
    intro S
    have hScard := (Finset.mem_powersetCard.mp S.prop).2
    let Φ := (splitEquiv S.val hScard).symm
    have hprod_sum : (∑ σ₁ : PM c, ∑ τ₁ : PM c,
        if pmRel (singleCyclePart c (by omega)) σ₁ τ₁ then
          inner ℝ (restrictSplit S.val hScard g σ₁)
            (A_op (peelPart μ hc) (restrictSplit S.val hScard f τ₁))
        else 0) =
        ∑ p : PM c × PM (n - c), ∑ q : PM c × PM (n - c),
          if pmRel (singleCyclePart c (by omega)) p.1 q.1 ∧ pmRel (peelPart μ hc) p.2 q.2
          then g (Φ p).val * f (Φ q).val else 0 := by
      have hexp : ∀ σ₁ τ₁ : PM c,
          (if pmRel (singleCyclePart c (by omega)) σ₁ τ₁ then
            inner ℝ (restrictSplit S.val hScard g σ₁)
              (A_op (peelPart μ hc) (restrictSplit S.val hScard f τ₁)) else 0) =
          ∑ σ₂ : PM (n - c), ∑ τ₂ : PM (n - c),
            if pmRel (singleCyclePart c (by omega)) σ₁ τ₁ ∧ pmRel (peelPart μ hc) σ₂ τ₂
            then g (Φ (σ₁, σ₂)).val * f (Φ (τ₁, τ₂)).val else 0 := fun σ₁ τ₁ => by
        by_cases h1 : pmRel (singleCyclePart c (by omega)) σ₁ τ₁
        · simp only [h1, true_and, ↓reduceIte, inner_PMVec, A_op_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ₂ _ => Finset.sum_congr rfl fun τ₂ _ => ?_
          by_cases h2 : pmRel (peelPart μ hc) σ₂ τ₂ <;> simp [h2, restrictSplit, Φ]
        · simp [h1]
      simp_rw [hexp]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ₂ _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hprod_sum]
    have hbi : (∑ p : PM c × PM (n - c), ∑ q : PM c × PM (n - c),
        if pmRel (singleCyclePart c (by omega)) p.1 q.1 ∧ pmRel (peelPart μ hc) p.2 q.2
        then g (Φ p).val * f (Φ q).val else 0) =
        ∑ σ ∈ Finset.univ.filter (fun σ : PM n => ∀ x ∈ S.val, σ.val x ∈ S.val),
        ∑ τ ∈ Finset.univ.filter (fun τ : PM n => ∀ x ∈ S.val, τ.val x ∈ S.val),
          if pmRel μ σ τ ∧ goodSplitRel c hc2 σ τ S.val then g σ * f τ else 0 := by
      refine Finset.sum_bij (fun p _ => (Φ p).val)
        (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Φ p).prop⟩)
        (fun a _ b _ h => Φ.injective (Subtype.ext h))
        (fun σ hσ => ⟨splitEquiv S.val hScard ⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _,
          by simp [Φ, Equiv.symm_apply_apply]⟩)
        (fun p _ => ?_)
      refine Finset.sum_bij (fun q _ => (Φ q).val)
        (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Φ q).prop⟩)
        (fun a _ b _ h => Φ.injective (Subtype.ext h))
        (fun τ hτ => ⟨splitEquiv S.val hScard ⟨τ, (Finset.mem_filter.mp hτ).2⟩, Finset.mem_univ _,
          by simp [Φ, Equiv.symm_apply_apply]⟩)
        (fun q _ => ?_)
      have hiff : (pmRel (singleCyclePart c (by omega)) p.1 q.1 ∧ pmRel (peelPart μ hc) p.2 q.2) ↔
          (pmRel μ (Φ p).val (Φ q).val ∧ goodSplitRel c hc2 (Φ p).val (Φ q).val S.val) := by
        have hct := cycleType_splitEquiv S.val hScard (Φ p) (Φ q)
        have hp_inv : splitEquiv S.val hScard (Φ p) = p := (splitEquiv S.val hScard).apply_symm_apply p
        have hq_inv : splitEquiv S.val hScard (Φ q) = q := (splitEquiv S.val hScard).apply_symm_apply q
        rw [hp_inv, hq_inv] at hct
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, (Φ p).prop, (Φ q).prop, hScard, by simpa [hp_inv, hq_inv] using h1⟩
          unfold pmRel; rw [hct, doubleGe2_peelPart μ hc hc2]
          have h1' : (p.1.val * q.1.val).cycleType = {c, c} := by
            simpa [pmRel, doubleGe2_singleCyclePart hc2] using h1
          rw [h1', h2]
        · rintro ⟨hrel, _, _, _, h1⟩
          have h1' : pmRel (singleCyclePart c (by omega)) p.1 q.1 := by simpa [hp_inv, hq_inv] using h1
          refine ⟨h1', ?_⟩
          unfold pmRel at hrel h1' ⊢
          rw [doubleGe2_singleCyclePart hc2] at h1'
          rw [hrel, doubleGe2_peelPart μ hc hc2, h1'] at hct
          exact (add_left_cancel hct).symm
      by_cases hcond : pmRel (singleCyclePart c (by omega)) p.1 q.1 ∧ pmRel (peelPart μ hc) p.2 q.2
      · simp [hcond, hiff.mp hcond]
      · simp [hcond, mt hiff.mpr hcond]
    rw [hbi]
    simp_rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : ∀ x ∈ S.val, σ.val x ∈ S.val
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hσ hn)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases hτ : ∀ x ∈ S.val, τ.val x ∈ S.val
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hτ hn)]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hτ)]; symm
        have hnot : ¬ (pmRel μ σ τ ∧ goodSplitRel c hc2 σ τ S.val) := fun hc => hτ hc.2.choose_spec.choose
        simp [hnot]
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hσ)]; symm
      refine Finset.sum_eq_zero fun τ _ => ?_
      have hnot : ¬ (pmRel μ σ τ ∧ goodSplitRel c hc2 σ τ S.val) := fun hc => hσ hc.2.choose
      simp [hnot]
  simp_rw [hterm]
  rw [Finset.sum_comm, inner_PMVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm, A_op_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hr : pmRel μ σ τ
  · simp only [hr, true_and, ↓reduceIte]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).attach.filter
        (fun S => goodSplitRel c hc2 σ τ S.val)).card =
        (((Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * c)).filter
        (goodSplitRel c hc2 σ τ)).card := by
      refine Finset.card_bij (fun S _ => S.val)
        (fun S hS => Finset.mem_filter.mpr ⟨S.prop, (Finset.mem_filter.mp hS).2⟩)
        (fun a _ b _ h => Subtype.ext h)
        (fun S hS => ⟨⟨S, (Finset.mem_filter.mp hS).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hS).2⟩, rfl⟩)
    rw [hcard, card_good_subsets_c hc2 μ hr]
  · simp [hr]

/-- **`Lemma L8` (Filtration Restriction on Right Slices):**
    If `f ∈ W_ge n r` and `c ≤ r`, then for every `2c`-subset `S` and `σ₁ : PM c`,
    `restrictSplit S hS f σ₁ ∈ W_ge (n - c) (r - c)`. -/
theorem L8_restrictSplit_mem_W_ge {n c r : ℕ} (S : Finset (Fin (2 * n))) (hS : S.card = 2 * c)
    (hcr : c ≤ r) {f : PMVec n} (hf : f ∈ W_ge n r) (σ₁ : PM c) :
    restrictSplit S hS f σ₁ ∈ W_ge (n - c) (r - c) := by
  cases hrc : r - c with
  | zero => trivial
  | succ k =>
    have hr_eq : r = (c + k) + 1 := by omega
    rw [hr_eq, mem_W_ge_succ_iff] at hf
    rw [mem_W_ge_succ_iff]
    ext E2
    let eS := equivFinOfCard S hS
    let eC := equivFinComplOfCard S hS
    let E1_sub := eS.symm.permCongr σ₁.val
    let E2_sub := eC.symm.permCongr E2.val
    let E_lift : Equiv.Perm (Fin (2 * n)) := Equiv.Perm.ofSubtype E1_sub * Equiv.Perm.ofSubtype E2_sub
    have hdisj : Disjoint (Equiv.Perm.ofSubtype E1_sub) (Equiv.Perm.ofSubtype E2_sub) := by
      rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
      intro x hx1 hx2; rw [Equiv.Perm.mem_support] at hx1 hx2
      by_cases hx : x ∈ S
      · exact hx2 (Equiv.Perm.ofSubtype_apply_of_not_mem E2_sub (not_not.mpr hx))
      · exact hx1 (Equiv.Perm.ofSubtype_apply_of_not_mem E1_sub hx)
    have hE1_sq : E1_sub * E1_sub = 1 := by
      ext x; simp [E1_sub, Equiv.Perm.mul_apply, Equiv.permCongr_apply, σ₁.apply_apply]
    have hE2_sq : E2_sub * E2_sub = 1 := by
      ext x; simp [E2_sub, Equiv.Perm.mul_apply, Equiv.permCongr_apply, E2.apply_apply]
    have hE_sq : E_lift * E_lift = 1 := by
      calc E_lift * E_lift = Equiv.Perm.ofSubtype E1_sub * ((Equiv.Perm.ofSubtype E2_sub * Equiv.Perm.ofSubtype E1_sub) *
              Equiv.Perm.ofSubtype E2_sub) := by simp only [E_lift]; group
        _ = Equiv.Perm.ofSubtype E1_sub * ((Equiv.Perm.ofSubtype E1_sub * Equiv.Perm.ofSubtype E2_sub) *
              Equiv.Perm.ofSubtype E2_sub) := by rw [hdisj.commute.symm.eq]
        _ = Equiv.Perm.ofSubtype (E1_sub * E1_sub) * Equiv.Perm.ofSubtype (E2_sub * E2_sub) := by
              rw [map_mul, map_mul]; group
        _ = 1 := by rw [hE1_sq, hE2_sq, map_one, map_one, one_mul]
    have hcard1 : (Equiv.Perm.ofSubtype E1_sub).support.card = 2 * c := by
      rw [← Equiv.Perm.sum_cycleType, Equiv.Perm.cycleType_ofSubtype, cycleType_permCongr, Equiv.Perm.sum_cycleType]
      have hfull : σ₁.val.support = Finset.univ := by ext i; simp [Equiv.Perm.mem_support, σ₁.ne_self i]
      rw [hfull, Finset.card_univ, Fintype.card_fin]
    have hcard2 : (Equiv.Perm.ofSubtype E2_sub).support.card = 2 * k := by
      rw [← Equiv.Perm.sum_cycleType, Equiv.Perm.cycleType_ofSubtype, cycleType_permCongr, Equiv.Perm.sum_cycleType, E2.prop.2]
    let E : PartialMatch n (c + k) :=
      ⟨E_lift, hE_sq, by rw [hdisj.card_support_mul, hcard1, hcard2]; omega⟩
    have h0 : N_op n (c + k) f E = 0 := congrFun hf E
    rw [N_op_apply] at h0 ⊢
    change ∑ σ₂ ∈ starPM E2, restrictSplit S hS f σ₁ σ₂ = 0
    rw [← h0]
    refine Finset.sum_bij (fun σ₂ _ => ((splitEquiv S hS).symm (σ₁, σ₂)).val) ?_ ?_ ?_ ?_
    · intro σ₂ hσ₂
      rw [mem_starPM] at hσ₂ ⊢
      intro x hx
      rw [show E.val.support = (Equiv.Perm.ofSubtype E1_sub).support ∪ (Equiv.Perm.ofSubtype E2_sub).support from hdisj.support_mul,
          Finset.mem_union] at hx
      change ((splitEquiv S hS).symm (σ₁, σ₂)).val.val x = (Equiv.Perm.ofSubtype E1_sub * Equiv.Perm.ofSubtype E2_sub) x
      by_cases hxS : x ∈ S
      · rw [splitEquiv_symm_apply_mem S hS σ₁ σ₂ hxS, Equiv.Perm.mul_apply,
            Equiv.Perm.ofSubtype_apply_of_not_mem E2_sub (not_not.mpr hxS),
            Equiv.Perm.ofSubtype_apply_of_mem E1_sub hxS]
        simp [E1_sub, Equiv.permCongr_apply, eS]
      · have hx2 : x ∈ (Equiv.Perm.ofSubtype E2_sub).support := hx.resolve_left (fun hm =>
          Equiv.Perm.mem_support.mp hm (Equiv.Perm.ofSubtype_apply_of_not_mem E1_sub hxS))
        have heC_mem : eC ⟨x, hxS⟩ ∈ E2.val.support := by
          rw [Equiv.Perm.mem_support] at hx2 ⊢
          intro hfix; apply hx2
          rw [Equiv.Perm.ofSubtype_apply_of_mem E2_sub hxS]
          simp [E2_sub, Equiv.permCongr_apply, hfix]
        have hσ₂x := hσ₂ (eC ⟨x, hxS⟩) heC_mem
        rw [splitEquiv_symm_apply_not_mem S hS σ₁ σ₂ hxS, Equiv.Perm.mul_apply,
            Equiv.Perm.ofSubtype_apply_of_mem E2_sub hxS,
            Equiv.Perm.ofSubtype_apply_of_not_mem E1_sub (E2_sub ⟨x, hxS⟩).prop]
        rw [hσ₂x]
        simp [E2_sub, Equiv.permCongr_apply, eC]
    · intro a _ b _ h
      exact congrArg Prod.snd ((splitEquiv S hS).symm.injective (Subtype.ext h))
    · intro σ hσ
      rw [mem_starPM] at hσ
      have hσ_S : ∀ x (hx : x ∈ S), σ.val x = (E1_sub ⟨x, hx⟩).val := fun x hx => by
        have hx1 : x ∈ (Equiv.Perm.ofSubtype E1_sub).support := by
          rw [Equiv.Perm.mem_support, Equiv.Perm.ofSubtype_apply_of_mem E1_sub hx]
          intro h; apply σ₁.ne_self (eS ⟨x, hx⟩)
          have hsub : E1_sub ⟨x, hx⟩ = ⟨x, hx⟩ := Subtype.ext h
          have := congrArg eS hsub; simpa [E1_sub, Equiv.permCongr_apply] using this
        have hxE : x ∈ E.val.support := by
          rw [show E.val.support = (Equiv.Perm.ofSubtype E1_sub).support ∪ (Equiv.Perm.ofSubtype E2_sub).support from hdisj.support_mul]
          exact Finset.mem_union_left _ hx1
        have h1 := hσ x hxE
        simpa [E, E_lift, Equiv.Perm.mul_apply,
               Equiv.Perm.ofSubtype_apply_of_not_mem E2_sub (not_not.mpr hx),
               Equiv.Perm.ofSubtype_apply_of_mem E1_sub hx] using h1
      have hσ_inv : ∀ x ∈ S, σ.val x ∈ S := fun x hx => by
        rw [hσ_S x hx]; exact (E1_sub ⟨x, hx⟩).prop
      have h1_eq : (splitEquiv S hS ⟨σ, hσ_inv⟩).1 = σ₁ := by
        apply Subtype.ext; apply Equiv.Perm.ext; intro i
        let x := eS.symm i
        change eS ⟨σ.val x.val, hσ_inv x.val x.prop⟩ = σ₁.val i
        have h2 : (⟨σ.val x.val, hσ_inv x.val x.prop⟩ : { z // z ∈ S }) = E1_sub x := Subtype.ext (hσ_S x.val x.prop)
        rw [h2]; simp [E1_sub, Equiv.permCongr_apply, x]
      let σ₂ := (splitEquiv S hS ⟨σ, hσ_inv⟩).2
      refine ⟨σ₂, ?_, by
        have hp : (σ₁, σ₂) = splitEquiv S hS ⟨σ, hσ_inv⟩ := by rw [← h1_eq]
        rw [hp, (splitEquiv S hS).symm_apply_apply]⟩
      rw [mem_starPM]
      intro y hy
      let x := eC.symm y
      have hx2 : x.val ∈ (Equiv.Perm.ofSubtype E2_sub).support := by
        rw [Equiv.Perm.mem_support, Equiv.Perm.ofSubtype_apply_of_mem E2_sub x.prop]
        intro h; apply Equiv.Perm.mem_support.mp hy
        have hsub : E2_sub x = x := Subtype.ext h
        have := congrArg eC hsub; simpa [E2_sub, Equiv.permCongr_apply, x] using this
      have hxE : x.val ∈ E.val.support := by
        rw [show E.val.support = (Equiv.Perm.ofSubtype E1_sub).support ∪ (Equiv.Perm.ofSubtype E2_sub).support from hdisj.support_mul]
        exact Finset.mem_union_right _ hx2
      have hσx := hσ x.val hxE
      have h1 : σ.val x.val = (E2_sub x).val := by
        simpa [E, E_lift, Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem E2_sub x.prop,
               Equiv.Perm.ofSubtype_apply_of_not_mem E1_sub (E2_sub x).prop] using hσx
      change eC ⟨σ.val x.val, splitPM_apply_not_mem ⟨σ, hσ_inv⟩ x.prop⟩ = E2.val y
      have h2 : (⟨σ.val x.val, splitPM_apply_not_mem ⟨σ, hσ_inv⟩ x.prop⟩ : { z // z ∉ S }) = E2_sub x :=
        Subtype.ext h1
      rw [h2]; simp [E2_sub, Equiv.permCongr_apply, x]
    · intro _ _; rfl

/-- **`Lemma L8` (Filtration Restriction on Left Slices):**
    If `f ∈ W_ge n r` and `n - c ≤ r`, then for every `2c`-subset `S` (`c ≤ n`) and `σ₂ : PM (n - c)`,
    `restrictSplitLeft S hS f σ₂ ∈ W_ge c (r - (n - c))`. -/
theorem L8_restrictSplitLeft_mem_W_ge {n c r : ℕ} (S : Finset (Fin (2 * n))) (hS : S.card = 2 * c)
    (hcr : n - c ≤ r) {f : PMVec n} (hf : f ∈ W_ge n r) (σ₂ : PM (n - c)) :
    restrictSplitLeft S hS f σ₂ ∈ W_ge c (r - (n - c)) := by
  have hle : c ≤ n := by
    have := Finset.card_le_univ S; rw [Fintype.card_fin, hS] at this; omega
  have hSc : Sᶜ.card = 2 * (n - c) := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  -- Transport via Sᶜ and apply L8_restrictSplit_mem_W_ge
  let e1 : { x : Fin (2 * n) // x ∈ S } ≃ { x : Fin (2 * n) // x ∉ Sᶜ } :=
    ⟨fun x => ⟨x.val, by simp [x.prop]⟩, fun x => ⟨x.val, by simpa using x.prop⟩, fun _ => rfl, fun _ => rfl⟩
  let e2 : { x : Fin (2 * n) // x ∉ S } ≃ { x : Fin (2 * n) // x ∈ Sᶜ } :=
    ⟨fun x => ⟨x.val, Finset.mem_compl.mpr x.prop⟩, fun x => ⟨x.val, Finset.mem_compl.mp x.prop⟩, fun _ => rfl, fun _ => rfl⟩
  let φ1 : Fin (2 * c) ≃ Fin (2 * (n - (n - c))) :=
    (equivFinOfCard S hS).symm.trans (e1.trans (equivFinComplOfCard Sᶜ hSc))
  let φ2 : Fin (2 * (n - c)) ≃ Fin (2 * (n - c)) :=
    (equivFinComplOfCard S hS).symm.trans (e2.trans (equivFinOfCard Sᶜ hSc))
  have hmem := L8_restrictSplit_mem_W_ge Sᶜ hSc hcr hf (σ₂.congr φ2)
  cases hrc : r - (n - c) with
  | zero => trivial
  | succ k =>
    rw [hrc, mem_W_ge_succ_iff] at hmem
    rw [mem_W_ge_succ_iff]
    ext E1
    let E1' : PartialMatch (n - (n - c)) k :=
      ⟨φ1.permCongr E1.val, by ext y; simp [Equiv.Perm.mul_apply, Equiv.permCongr_apply, E1.apply_apply],
       by rw [← Equiv.Perm.sum_cycleType, cycleType_permCongr, Equiv.Perm.sum_cycleType, E1.prop.2]⟩
    have h0 : N_op (n - (n - c)) k (restrictSplit Sᶜ hSc f (σ₂.congr φ2)) E1' = 0 := congrFun hmem E1'
    rw [N_op_apply] at h0 ⊢
    change ∑ σ₁ ∈ starPM E1, restrictSplitLeft S hS f σ₂ σ₁ = 0
    rw [← h0]
    refine Finset.sum_bij (fun σ₁ _ => σ₁.congr φ1) ?_ ?_ ?_ ?_
    · intro σ₁ hσ₁
      rw [mem_starPM] at hσ₁ ⊢
      intro y hy
      have hy' : φ1.symm y ∈ E1.val.support := by
        rw [Equiv.Perm.mem_support] at hy ⊢; intro hf; apply hy; simp [E1', Equiv.permCongr_apply, hf]
      have h1 := hσ₁ (φ1.symm y) hy'
      simp [FpfInv.congr, E1', Equiv.permCongr_apply, h1]
    · intro a _ b _ h
      apply Subtype.ext; apply Equiv.Perm.ext; intro i
      have := congrArg (fun p : PM (n - (n - c)) => φ1.symm (p.val (φ1 i))) h
      simpa [FpfInv.congr, Equiv.permCongr_apply] using this
    · intro σ₁' hσ₁'
      refine ⟨σ₁'.congr φ1.symm, ?_, by apply Subtype.ext; ext y; simp [FpfInv.congr, Equiv.permCongr_apply]⟩
      rw [mem_starPM] at hσ₁' ⊢
      intro x hx
      have hx' : φ1 x ∈ E1'.val.support := by
        rw [Equiv.Perm.mem_support] at hx ⊢; intro hf; apply hx
        exact φ1.injective (by simpa [E1', Equiv.permCongr_apply] using hf)
      have h1 := hσ₁' (φ1 x) hx'
      have := congrArg φ1.symm h1
      simpa [FpfInv.congr, E1', Equiv.permCongr_apply] using this
    · intro σ₁ _
      exact congrArg (fun τ : PM n => f τ) (by
        apply Subtype.ext; apply Equiv.Perm.ext; intro x
        by_cases hx : x ∈ S
        · have hxC : x ∉ Sᶜ := by simp [hx]
          rw [splitEquiv_symm_apply_mem S hS σ₁ σ₂ hx,
              splitEquiv_symm_apply_not_mem Sᶜ hSc (σ₂.congr φ2) (σ₁.congr φ1) hxC]
          simp [FpfInv.congr, Equiv.permCongr_apply, φ1, e1]
        · have hxC : x ∈ Sᶜ := Finset.mem_compl.mpr hx
          rw [splitEquiv_symm_apply_not_mem S hS σ₁ σ₂ hx,
              splitEquiv_symm_apply_mem Sᶜ hSc (σ₂.congr φ2) (σ₁.congr φ1) hxC]
          simp [FpfInv.congr, φ2, e2])

end

end PMScheme
