import OMAStatements.S_arxiv_2305_01814
import Mathlib

open MvPolynomial OMA.S_arxiv_2305_01814 in
theorem OMA.a2305_mono (s : ℝ) (m a b : ℕ) :
    poisson (ξ ^ 2 + C s * x ^ (m + 1)) (x ^ (a + 1) * ξ ^ (2 * b + 1)) =
      C (2 * ((a : ℝ) + 1)) * (x ^ a * ξ ^ (2 * b + 2)) -
        C (s * ((m : ℝ) + 1) * (2 * (b : ℝ) + 1)) * (x ^ (a + 1 + m) * ξ ^ (2 * b)) := by
  simp [poisson, x, ξ, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  simp only [show (C (2:ℝ) : MvPolynomial Bool ℝ) = 2 from map_ofNat C 2]
  ring

open MvPolynomial OMA.S_arxiv_2305_01814 in
theorem OMA.a2305_add (H u v : P) : poisson H (u + v) = poisson H u + poisson H v := by
  simp only [poisson, map_add]
  ring

open MvPolynomial OMA.S_arxiv_2305_01814 in
theorem OMA.a2305_cmul (H u : P) (c : ℝ) : poisson H (C c * u) = C c * poisson H u := by
  simp [poisson, Derivation.leibniz, pderiv_C]
  ring

open MvPolynomial OMA.S_arxiv_2305_01814 in
theorem OMA.a2305_zero (H : P) : poisson H 0 = 0 := by
  simp [poisson]

open MvPolynomial OMA.S_arxiv_2305_01814 in
theorem OMA.a2305_all (s : ℝ) (m : ℕ) : ∀ (j i : ℕ),
    poisson (ξ ^ 2 + C s * x ^ (m + 1)) (reductionPolynomial s (m + 1) j i) =
      x ^ i * ξ ^ (2 * j) -
        C (∏ p ∈ Finset.range j, reductionFactor s (m + 1) (i + p * (m + 1)) (j - 1 - p)) *
          x ^ (i + (m + 1) * j) := by
  intro j
  induction j with
  | zero =>
    intro i
    simp [reductionPolynomial, OMA.a2305_zero]
  | succ j ih =>
    intro i
    have hR : reductionPolynomial s (m + 1) (j + 1) i =
        C ((2 * ((i : ℝ) + 1))⁻¹) * (x ^ (i + 1) * ξ ^ (2 * j + 1)) +
          C (reductionFactor s (m + 1) i j) * reductionPolynomial s (m + 1) j (i + (m + 1)) := rfl
    rw [hR, OMA.a2305_add, OMA.a2305_cmul, OMA.a2305_cmul, OMA.a2305_mono, ih]
    have hprod : ∏ p ∈ Finset.range (j + 1),
        reductionFactor s (m + 1) (i + p * (m + 1)) (j + 1 - 1 - p) =
        (∏ p ∈ Finset.range j,
          reductionFactor s (m + 1) (i + (m + 1) + p * (m + 1)) (j - 1 - p)) *
          reductionFactor s (m + 1) i j := by
      rw [Finset.prod_range_succ']
      congr 1
      · apply Finset.prod_congr rfl
        intro p _
        congr 1
        · ring
        · omega
      · simp
    rw [hprod, map_mul C (∏ p ∈ Finset.range j,
          reductionFactor s (m + 1) (i + (m + 1) + p * (m + 1)) (j - 1 - p))]
    have hα : C ((2 * ((i : ℝ) + 1))⁻¹) * C (2 * ((i : ℝ) + 1)) = (1 : P) := by
      rw [← map_mul, inv_mul_cancel₀ (by positivity), map_one]
    have hf : C ((2 * ((i : ℝ) + 1))⁻¹) * C (s * ((m : ℝ) + 1) * (2 * (j : ℝ) + 1)) =
        (C (reductionFactor s (m + 1) i j) : P) := by
      rw [← map_mul]
      congr 1
      unfold reductionFactor
      push_cast
      field_simp
    generalize C ((2 * ((i : ℝ) + 1))⁻¹) = A at hα hf ⊢
    generalize C (2 * ((i : ℝ) + 1)) = B at hα hf ⊢
    generalize C (s * ((m : ℝ) + 1) * (2 * (j : ℝ) + 1)) = D at hα hf ⊢
    generalize C (reductionFactor s (m + 1) i j) = F at hα hf ⊢
    generalize C (∏ p ∈ Finset.range j,
          reductionFactor s (m + 1) (i + (m + 1) + p * (m + 1)) (j - 1 - p)) = Q at hα hf ⊢
    linear_combination (x ^ i * ξ ^ (2 * j + 2)) * hα - (x ^ (i + 1 + m) * ξ ^ (2 * j)) * hf

open MvPolynomial OMA.S_arxiv_2305_01814 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2305_01814.main := by
  intro s k i j _ hk _
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact OMA.a2305_all s m j i
