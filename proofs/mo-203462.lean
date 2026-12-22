import OMAStatements.S_mo_203462
import Mathlib

open MvPolynomial in
theorem OMA.sep_203462 {K : Type} [Field K] (u v : Fin 3 → K) (hv : v ≠ 0)
    (huv : ∀ c : K, u ≠ c • v) :
    ∃ ℓ : MvPolynomial (Fin 3) K, ℓ.IsHomogeneous 1 ∧ eval v ℓ = 0 ∧ eval u ℓ ≠ 0 := by
  by_contra h
  push_neg at h
  have key : ∀ a b : Fin 3, v b * u a = v a * u b := by
    intro a b
    have hh := h (C (v b) * X a - C (v a) * X b)
      (by
        apply IsHomogeneous.sub
        · simpa using (isHomogeneous_C_mul_X (v b) a)
        · simpa using (isHomogeneous_C_mul_X (v a) b))
      (by simp; ring)
    simp at hh
    linear_combination hh
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  apply huv (u k / v k)
  funext a
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
  field_simp
  linear_combination key a k

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_203462.main := by
  intro K _ d m hm p hp hpp y
  have hl : ∀ i j : Fin m, ∃ ℓ : MvPolynomial (Fin 3) K, ℓ.IsHomogeneous 1 ∧
      (i ≠ j → eval (p j) ℓ = 0 ∧ eval (p i) ℓ ≠ 0) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨X 0, isHomogeneous_X _ _, fun h => absurd hij h⟩
    · obtain ⟨ℓ, h1, h2, h3⟩ := OMA.sep_203462 (p i) (p j) (hp j) (hpp i j hij)
      exact ⟨ℓ, h1, fun _ => ⟨h2, h3⟩⟩
  choose ℓ hℓ using hl
  have hk : ∀ i, ∃ k, p i k ≠ 0 := fun i => Function.ne_iff.1 (hp i)
  choose k hk using hk
  let G : Fin m → MvPolynomial (Fin 3) K := fun i =>
    (∏ j ∈ Finset.univ.erase i, ℓ i j) * X (k i) ^ (d + 1 - m)
  have hG : ∀ i, (G i).IsHomogeneous d := by
    intro i
    have h1 := IsHomogeneous.prod (Finset.univ.erase i) (ℓ i) (fun _ => 1)
      (fun j _ => (hℓ i j).1)
    have h2 := h1.mul (isHomogeneous_X_pow (k i) (d + 1 - m))
    have hc : (∑ j ∈ Finset.univ.erase i, (fun _ => 1) j) + (d + 1 - m) = d := by
      simp [Finset.card_erase_of_mem]
      have := i.isLt
      omega
    rw [hc] at h2
    exact h2
  have hz : ∀ i j, i ≠ j → eval (p j) (G i) = 0 := by
    intro i j hij
    simp only [G, map_mul, map_prod]
    rw [Finset.prod_eq_zero (i := j) (Finset.mem_erase.2 ⟨fun h => hij h.symm, Finset.mem_univ _⟩)
      ((hℓ i j).2 hij).1, zero_mul]
  have hnz : ∀ i, eval (p i) (G i) ≠ 0 := by
    intro i
    simp only [G, map_mul, map_prod, map_pow, eval_X]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j hj => ?_) (pow_ne_zero _ (hk i))
    exact ((hℓ i j).2 (fun h => (Finset.ne_of_mem_erase hj) h.symm)).2
  refine ⟨∑ i, C (y i * (eval (p i) (G i))⁻¹) * G i, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro i _
    simpa using (hG i).C_mul (y i * (eval (p i) (G i))⁻¹)
  · intro i
    simp only [map_sum, map_mul, eval_C]
    rw [Finset.sum_eq_single i]
    · field_simp [hnz i]
    · intro j _ hji
      rw [hz j i hji, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
