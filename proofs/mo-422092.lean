import OMAStatements.S_mo_422092
import Mathlib

namespace OMA_H_S
open MvPolynomial

lemma mem_sq (K : Type) [Field K] (r : ℕ) (hr : 1 ≤ r) :
    (X 0 * X 1 - X 2 ^ r : MvPolynomial (Fin 3) K) ∈ (Ideal.span {X 0, X 1, X 2} : Ideal (MvPolynomial (Fin 3) K)) ^ 2 ↔ 2 ≤ r := by
  set m : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0, X 1, X 2} with hm
  have h0 : (X 0 : MvPolynomial (Fin 3) K) ∈ m := Ideal.subset_span (by simp)
  have h1 : (X 1 : MvPolynomial (Fin 3) K) ∈ m := Ideal.subset_span (by simp)
  have h2 : (X 2 : MvPolynomial (Fin 3) K) ∈ m := Ideal.subset_span (by simp)
  have hxy : (X 0 * X 1 : MvPolynomial (Fin 3) K) ∈ m ^ 2 := by
    rw [pow_two]; exact Ideal.mul_mem_mul h0 h1
  constructor
  · intro h
    by_contra hc
    have : r = 1 := by omega
    subst this
    have hz : (X 2 : MvPolynomial (Fin 3) K) ∈ m ^ 2 := by
      have := Ideal.sub_mem _ hxy h
      simpa using this
    let φ : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K := aeval ![0, 0, Polynomial.X]
    have hmap : Ideal.map φ m ≤ Ideal.span {Polynomial.X} := by
      rw [hm, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl
      · simp [φ]
      · simp [φ]
      · simp [φ, Ideal.mem_span_singleton]
    have h3 := Ideal.mem_map_of_mem φ hz
    rw [Ideal.map_pow] at h3
    have h4 := Ideal.pow_right_mono hmap 2 h3
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h4
    have h5 : φ (X 2) = Polynomial.X := by simp [φ]
    rw [h5, Polynomial.X_pow_dvd_iff] at h4
    have := h4 1 (by norm_num)
    simp at this
  · intro h
    refine Ideal.sub_mem _ hxy ?_
    exact Ideal.pow_le_pow_right h (Ideal.pow_mem_pow h2 r)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_422092.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ r hr
    by_cases h : r = 1
    · subst h; simp
    · simp [h]; omega
  · intro K _ r hr
    exact OMA_H_S.mem_sq K r hr
  · intro K _ u v
    refine ⟨by ring, by simp, ?_⟩
    intro r hr
    simp [Polynomial.derivative_X_pow]
    right; omega
