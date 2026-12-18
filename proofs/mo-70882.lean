import OMAStatements.S_mo_70882
import Mathlib

open MvPolynomial OMA.S_mo_70882

namespace P_mo_70882

variable {k : Type} [Field k]

/-- Polynomials with no monomial `z^0 y^b x^0 w^c` with `b ≤ 2`. -/
noncomputable def J (k : Type) [Field k] : Ideal (MvPolynomial (Fin 4) k) where
  carrier := {F | ∀ n : Fin 4 →₀ ℕ, n 0 = 0 → n 2 = 0 → n 1 ≤ 2 → coeff n F = 0}
  zero_mem' := by intro n _ _ _; simp
  add_mem' := by
    intro a b ha hb n h0 h2 h1
    simp only [Set.mem_setOf_eq] at ha hb
    rw [coeff_add, ha n h0 h2 h1, hb n h0 h2 h1, add_zero]
  smul_mem' := by
    classical
    intro c F hF n h0 h2 h1
    simp only [Set.mem_setOf_eq] at hF
    rw [smul_eq_mul, coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hle : p.2 ≤ n := by rw [← hp]; exact le_add_self
    rw [hF p.2 (Nat.eq_zero_of_le_zero (h0 ▸ hle 0)) (Nat.eq_zero_of_le_zero (h2 ▸ hle 2))
      ((hle 1).trans h1), mul_zero]

lemma mem_J {F : MvPolynomial (Fin 4) k} :
    F ∈ J k ↔ ∀ n : Fin 4 →₀ ℕ, n 0 = 0 → n 2 = 0 → n 1 ≤ 2 → coeff n F = 0 := Iff.rfl

lemma monomial_mem_J (s : Fin 4 →₀ ℕ) (h : s 0 ≠ 0 ∨ s 2 ≠ 0 ∨ 3 ≤ s 1) :
    monomial s (1 : k) ∈ J k := by
  classical
  rw [mem_J]
  intro n h0 h2 h1
  rw [coeff_monomial]
  split_ifs with hs
  · subst hs; omega
  · rfl

lemma rel_le_J : rel k ≤ J k := by
  classical
  rw [rel, Ideal.span_le]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · rw [X, X, monomial_mul, one_mul]
    exact monomial_mem_J _ (Or.inl (by simp))
  · rw [X_pow_eq_monomial]
    exact monomial_mem_J _ (Or.inr (Or.inr (by simp)))
  · rw [X, X, monomial_mul, one_mul]
    exact monomial_mem_J _ (Or.inr (Or.inl (by simp)))
  · apply Ideal.add_mem
    · rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
      exact monomial_mem_J _ (Or.inl (by simp))
    · rw [X_pow_eq_monomial]
      exact monomial_mem_J _ (Or.inr (Or.inl (by simp)))

end P_mo_70882

open P_mo_70882 in
theorem OMA.solution : type_of% @OMA.S_mo_70882.main := by
  classical
  intro k _ f
  have hspan : (Ideal.span {X 0, X 1, X 2} : Ideal (MvPolynomial (Fin 4) k)) =
      Ideal.span (X '' ({0, 1, 2} : Set (Fin 4))) := by
    simp [Set.image_insert_eq, Set.image_singleton]
  constructor
  · intro hf
    rw [hspan, mem_ideal_span_X_image]
    intro m hm
    by_contra hcon
    push Not at hcon
    have h0 : m 0 = 0 := hcon 0 (by simp)
    have h1 : m 1 = 0 := hcon 1 (by simp)
    have h2 : m 2 = 0 := hcon 2 (by simp)
    have hJ := (mem_J.1 (rel_le_J hf)) (m + Finsupp.single 1 2) (by simp [h0])
      (by simp [h2]) (by simp [h1])
    rw [X_pow_eq_monomial, coeff_mul_monomial] at hJ
    simp only [mul_one] at hJ
    exact (mem_support_iff.1 hm) hJ
  · intro hf
    refine Submodule.span_induction (p := fun g _ => g * X 1 ^ 2 ∈ rel k) ?_ ?_ ?_ ?_ hf
    · intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · have : (X 0 : MvPolynomial (Fin 4) k) * X 1 ^ 2 = (X 0 * X 1) * X 1 := by ring
        rw [this]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · have : (X 1 : MvPolynomial (Fin 4) k) * X 1 ^ 2 = X 1 ^ 3 := by ring
        rw [this]
        exact Ideal.subset_span (by simp)
      · have : (X 2 : MvPolynomial (Fin 4) k) * X 1 ^ 2 = (X 1 * X 2) * X 1 := by ring
        rw [this]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · simp
    · intro a b _ _ ha hb
      rw [add_mul]; exact Ideal.add_mem _ ha hb
    · intro c a _ ha
      rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ ha
