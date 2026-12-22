import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R3

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H2.R3.H3.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H2.R3.H3
-- Credit: @agentcarlosian

/-!
# Parseval U^2 Fourier extraction + 2/3-fold derivative spectrum + cyclic-to-integer lift

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R3.H3` to three milestones:
1. `H1`: 1-variable `U^2` Fourier correlation bound for bounded functions on `ZMod p`.
2. `H2`: Super-polylogarithmic 5-AP and 6-AP existence in `ZMod q` from 2-fold and 3-fold
   derivative-spectrum Fourier correlation.
3. `H3`: Super-polylogarithmic integer `Erdos142.r k N` bound for `k ≥ 7`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R3_H3_R1

open Filter Real Finset

/-- 1-variable `U^2` Fourier correlation extraction for bounded real functions on `ZMod p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ZMod p → ℝ),
    (∀ x : ZMod p, |g x| ≤ 1) →
    ∃ ξ₀ : ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ x : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2

/-- Super-polylogarithmic 5-AP and 6-AP existence from 2-fold and 3-fold derivative spectra. -/
def H2 : Prop :=
  (∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in Filter.atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      (q : ℝ) * Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
            ‖∑ x : ZMod q, ((g2 h₁ h₂ x : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E) ∧
  (∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in Filter.atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
      (q : ℝ) * Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 5 * (α ^ 6 / 12) ^ 32 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
            ‖∑ x : ZMod q, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E)

/-- Super-polylogarithmic integer `Erdos142.r k N` upper bound for `k ≥ 7`. -/
def H3 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η))

lemma balanced_abs_le_one {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (S.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (S.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma u4_expanded_le_deriv2 (hu2 : H1) {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ)
    (hf : ∀ x : ZMod p, |f x| ≤ 1) :
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    ∃ ξ : ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((g2 h₁ h₂ x : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
  let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
  have hg1 : ∀ h₁ x, |g1 h₁ x| ≤ 1 := fun h₁ x => by
    dsimp only [g1]; rw [abs_mul]; exact mul_le_one₀ (hf _) (abs_nonneg _) (hf _)
  have hg2 : ∀ h₁ h₂ x, |g2 h₁ h₂ x| ≤ 1 := fun h₁ h₂ x => by
    dsimp only [g2]; rw [abs_mul]; exact mul_le_one₀ (hg1 _ _) (abs_nonneg _) (hg1 _ _)
  have hex : ∀ h₁ h₂ : ZMod p, ∃ ξ₀ : ZMod p,
      ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((g2 h₁ h₂ x : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
    intro h₁ h₂
    obtain ⟨ξ₀, hξ₀⟩ := hu2 p (g2 h₁ h₂) (hg2 h₁ h₂)
    refine ⟨ξ₀, ?_⟩
    have heq : ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
          (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) =
        ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
          g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃) * g2 h₁ h₂ (x + h₄) * g2 h₁ h₂ (x + h₃ + h₄) := by
      refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ =>
        Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g2, g1]
      have e1 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
      have e2 : x + h₃ + h₂ = x + h₂ + h₃ := by ring
      have e3 : x + h₃ + h₂ + h₁ = x + h₁ + h₂ + h₃ := by ring
      have e4 : x + h₄ + h₁ = x + h₁ + h₄ := by ring
      have e5 : x + h₄ + h₂ = x + h₂ + h₄ := by ring
      have e6 : x + h₄ + h₂ + h₁ = x + h₁ + h₂ + h₄ := by ring
      have e7 : x + h₃ + h₄ + h₁ = x + h₁ + h₃ + h₄ := by ring
      have e8 : x + h₃ + h₄ + h₂ = x + h₂ + h₃ + h₄ := by ring
      have e9 : x + h₃ + h₄ + h₂ + h₁ = x + h₁ + h₂ + h₃ + h₄ := by ring
      have e10 : x + h₂ + h₁ = x + h₁ + h₂ := by ring
      rw [e9, e6, e3, e8, e7, e5, e4, e2, e1, e10]
      ring
    rw [heq]
    exact hξ₀
  choose ξ hξ using hex
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₁ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun h₂ _ => hξ h₁ h₂

lemma u5_le_deriv3 (hu2 : H1) {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ)
    (hf : ∀ x : ZMod p, |f x| ≤ 1) :
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ :=
      fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    ∃ ξ : ZMod p → ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        ‖∑ x : ZMod p, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
  let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
  let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
  let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ :=
    fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
  have hg1 : ∀ h₁ x, |g1 h₁ x| ≤ 1 := fun h₁ x => by
    dsimp only [g1]; rw [abs_mul]; exact mul_le_one₀ (hf _) (abs_nonneg _) (hf _)
  have hg2 : ∀ h₁ h₂ x, |g2 h₁ h₂ x| ≤ 1 := fun h₁ h₂ x => by
    dsimp only [g2]; rw [abs_mul]; exact mul_le_one₀ (hg1 _ _) (abs_nonneg _) (hg1 _ _)
  have hg3 : ∀ h₁ h₂ h₃ x, |g3 h₁ h₂ h₃ x| ≤ 1 := fun h₁ h₂ h₃ x => by
    dsimp only [g3]; rw [abs_mul]; exact mul_le_one₀ (hg2 _ _ _) (abs_nonneg _) (hg2 _ _ _)
  have hex : ∀ h₁ h₂ h₃ : ZMod p, ∃ ξ₀ : ZMod p,
      ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
    intro h₁ h₂ h₃
    obtain ⟨ξ₀, hξ₀⟩ := hu2 p (g3 h₁ h₂ h₃) (hg3 h₁ h₂ h₃)
    refine ⟨ξ₀, ?_⟩
    have heq : ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
          g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) =
        ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
          g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄) * g3 h₁ h₂ h₃ (x + h₅) * g3 h₁ h₂ h₃ (x + h₄ + h₅) := by
      refine Finset.sum_congr rfl fun h₄ _ => Finset.sum_congr rfl fun h₅ _ =>
        Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g4]
      have e1 : x + h₅ + h₄ = x + h₄ + h₅ := by ring
      rw [e1]
      ring
    rw [heq]
    exact hξ₀
  choose ξ hξ using hex
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₂ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun h₃ _ => hξ h₁ h₂ h₃

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma zmod_card_le_r {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (E : Finset (ZMod m))
    (hE : ¬ ∃ a d : ZMod m, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod m) * d ∈ E) :
    E.card ≤ Erdos142.r k m := by
  have : NeZero m := ⟨by omega⟩
  let sh : ZMod m → ℕ := fun z => z.val + 1
  have hs : E.image sh ⊆ Finset.Icc 1 m := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr ⟨by dsimp [sh]; omega, by dsimp [sh]; have := ZMod.val_lt z; omega⟩
  have hinj : Function.Injective sh := fun x y h => ZMod.val_injective m (by dsimp [sh] at h; omega)
  rw [← Finset.card_image_of_injective E hinj]
  refine le_csSup ⟨m, by rintro _ ⟨T, hT, -, rfl⟩; simpa using Finset.card_le_card hT⟩
    ⟨E.image sh, hs, (apFree_iff (by omega)).mpr ?_, rfl⟩
  rintro ⟨a, d, hd, h⟩
  have p0 := Finset.mem_Icc.mp (hs (h 0 (by omega)))
  have p1 := Finset.mem_Icc.mp (hs (h 1 (by omega)))
  refine hE ⟨(a : ZMod m) - 1, (d : ZMod m), fun e => ?_, fun i hi => ?_⟩
  · have hdvd : m ∣ d := (ZMod.natCast_eq_zero_iff d m).mp e
    have hle := Nat.le_of_dvd hd hdvd
    omega
  · obtain ⟨z, hz, e⟩ := Finset.mem_image.mp (h i hi)
    dsimp [sh] at e
    have eC : ((z.val + 1 : ℕ) : ZMod m) = ((a + i * d : ℕ) : ZMod m) :=
      congrArg (Nat.cast : ℕ → ZMod m) e
    have hzEq : ((z.val : ℕ) : ZMod m) = z := ZMod.natCast_zmod_val z
    push_cast at eC
    rw [hzEq] at eC
    have htarget : z = ((a : ZMod m) - 1) + (i : ZMod m) * (d : ZMod m) := by
      linear_combination eC
    rwa [← htarget]

lemma superpolylog_le_inv_log5 {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop,
      Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) ≤ 1 / Real.log (p : ℝ) ^ 5 := by
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hpow : Tendsto (fun t : ℝ => t ^ η) atTop atTop := tendsto_rpow_atTop hη
  filter_upwards [(hpow.comp hloglog_top).eventually_gt_atTop (5 / c),
    hloglog_top.eventually_gt_atTop 1, eventually_gt_atTop 16] with p hgt ht1 hp16
  simp only [Function.comp_apply] at hgt
  set t : ℝ := Real.log (Real.log (p : ℝ))
  have ht0 : 0 < t := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hmul : 5 < c * t ^ η := by
    have := mul_lt_mul_of_pos_left hgt hc
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hmul2 := mul_lt_mul_of_pos_right hmul ht0
  have hpow_eq : t ^ η * t = t ^ (1 + η) := by
    conv_lhs => rhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht0]; congr 1; ring
  have h5t_lt : 5 * t < c * t ^ (1 + η) := by
    have : c * t ^ η * t = c * t ^ (1 + η) := by rw [mul_assoc, hpow_eq]
    linarith
  have hexp_t : Real.exp t = Real.log (p : ℝ) := Real.exp_log hlogp_pos
  have hlogp5 : Real.log (p : ℝ) ^ 5 = Real.exp (5 * t) := by
    rw [← hexp_t, ← Real.exp_nat_mul]; push_cast; rfl
  rw [le_div_iff₀ (pow_pos hlogp_pos 5), hlogp5, ← Real.exp_add]
  exact Real.exp_le_one_iff.mpr (by linarith)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R3.H3 := by
  intro hu2 ⟨h5, h6⟩ h7
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨A, c, hA, hc, hev⟩ := h5
    refine ⟨A, c, hA, hc, ?_⟩
    filter_upwards [hev, eventually_gt_atTop 2] with q hq hq2 hfact E α f hgt hu4
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
    have hpow : (q : ℝ) * ((q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16) = (q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 := by
      clear hu4 f; ring
    obtain ⟨ξ, hξ⟩ := u4_expanded_le_deriv2 hu2 f (balanced_abs_le_one E)
    have hmul := (hpow.trans_le hu4).trans hξ
    exact hq E hgt ⟨ξ, le_of_mul_le_mul_left hmul hq_pos⟩
  · obtain ⟨A, c, hA, hc, hev⟩ := h6
    refine ⟨A, c, hA, hc, ?_⟩
    filter_upwards [hev, eventually_gt_atTop 2] with q hq hq2 hfact E α f _g1 _g2 _g3 _g4 hgt hu5
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
    have hpow : (q : ℝ) * ((q : ℝ) ^ 5 * (α ^ 6 / 12) ^ 32) = (q : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 := by
      clear hu5 _g4 _g3 _g2 _g1 f; ring
    obtain ⟨ξ, hξ⟩ := u5_le_deriv3 hu2 f (balanced_abs_le_one E)
    have hmul := (hpow.trans_le hu5).trans hξ
    exact hq E hgt ⟨ξ, le_of_mul_le_mul_left hmul hq_pos⟩
  · intro k hk7
    obtain ⟨C, c, η, hC, hc, hη, hN⟩ := h7 k hk7
    refine ⟨C, hC, ?_⟩
    filter_upwards [hN, superpolylog_le_inv_log5 hc hη, eventually_gt_atTop 2] with p hp_bd hdom hp2 hp_prime E hfree
    have hle : E.card ≤ Erdos142.r k p := zmod_card_le_r (by omega) hp_prime.pos E hfree
    have hleR : (E.card : ℝ) ≤ (Erdos142.r k p : ℝ) := by exact_mod_cast hle
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    calc (E.card : ℝ) ≤ (Erdos142.r k p : ℝ) := hleR
      _ ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) := hp_bd
      _ ≤ C * (p : ℝ) * (1 / Real.log (p : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left hdom (by positivity)
      _ = C * (p : ℝ) / Real.log (p : ℝ) ^ 5 := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R3_H3_R1
