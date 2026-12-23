import OMAStatements.S_mo_343845
import Mathlib

namespace OMA.MO343845

open MvPolynomial OMA.S_mo_343845

theorem mono_eq (m : Fin 2 →₀ ℕ) (c : ℂ) :
    (monomial m c : MvPolynomial (Fin 2) ℂ) = C c * (X 0 ^ m 0 * X 1 ^ m 1) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]

theorem act_X0 (t : ℂ) : act t (X 0 : MvPolynomial (Fin 2) ℂ) = C t * X 0 := by
  simp [act]

theorem act_X1 (t : ℂ) : act t (X 1 : MvPolynomial (Fin 2) ℂ) = C t⁻¹ * X 1 := by
  simp [act]

theorem act_C (t c : ℂ) : act t (C c : MvPolynomial (Fin 2) ℂ) = C c := by
  simp [act]

theorem act_mono (t : ℂ) (m : Fin 2 →₀ ℕ) (c : ℂ) :
    act t (monomial m c) = monomial m (t ^ m 0 * t⁻¹ ^ m 1 * c) := by
  rw [mono_eq, mono_eq, map_mul, map_mul, map_pow, map_pow, act_X0, act_X1, act_C, C_mul, C_mul,
    C_pow, C_pow]
  ring

theorem coeff_act (t : ℂ) (p : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
    coeff m (act t p) = t ^ m 0 * t⁻¹ ^ m 1 * coeff m p := by
  refine MvPolynomial.induction_on' p (fun v c => ?_) (fun p q hp hq => ?_)
  · rw [act_mono, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  · rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]

theorem act_pull (t : ℂ) (ht : t ≠ 0) (f : Polynomial ℂ) : act t (pull f) = pull f := by
  have h : act t (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) = X 0 * X 1 := by
    rw [map_mul, act_X0, act_X1, mul_mul_mul_comm, ← C_mul, mul_inv_cancel₀ ht, C_1, one_mul]
  unfold pull
  rw [← Polynomial.aeval_algHom_apply, h]

theorem pull_X : pull Polynomial.X = (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) := by
  unfold pull
  exact Polynomial.aeval_X _

noncomputable def psi : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ := aeval ![Polynomial.X, 1]

theorem psi_pull (p : Polynomial ℂ) : psi (pull p) = p := by
  have h : psi (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) = Polynomial.X := by
    simp [psi]
  unfold pull
  rw [← Polynomial.aeval_algHom_apply, h, Polynomial.aeval_X_left_apply]

theorem mono_plus (m : Fin 2 →₀ ℕ) (c : ℂ) (h : m 1 = m 0 + 1) :
    (monomial m c : MvPolynomial (Fin 2) ℂ) = X 1 * pull (Polynomial.monomial (m 0) c) := by
  rw [mono_eq, h]
  unfold pull
  rw [Polynomial.aeval_monomial, algebraMap_eq]
  ring

theorem mono_minus (m : Fin 2 →₀ ℕ) (c : ℂ) (h : m 0 = m 1 + 1) :
    (monomial m c : MvPolynomial (Fin 2) ℂ) = X 0 * pull (Polynomial.monomial (m 1) c) := by
  rw [mono_eq, h]
  unfold pull
  rw [Polynomial.aeval_monomial, algebraMap_eq]
  ring

theorem two_pow_inj (i j : ℕ) (c : ℂ) (h : (2 : ℂ) ^ i * c = 2 ^ j * c) (hc : c ≠ 0) : i = j := by
  have h2 : (2 : ℂ) ^ i = 2 ^ j := mul_right_cancel₀ hc h
  have h3 : (2 : ℕ) ^ i = 2 ^ j := by exact_mod_cast h2
  exact Nat.pow_right_injective (le_refl 2) h3

theorem CC_one (t : ℂ) (ht : t ≠ 0) : (C t * C t⁻¹ : MvPolynomial (Fin 2) ℂ) = 1 := by
  rw [← C_mul, mul_inv_cancel₀ ht, C_1]

theorem char_plus (a : MvPolynomial (Fin 2) ℂ) :
    (∀ t : ℂ, t ≠ 0 → C t * act t a = a) ↔ ∃ f : Polynomial ℂ, a = X 1 * pull f := by
  constructor
  · intro h
    have hsupp : ∀ m ∈ a.support, m 1 = m 0 + 1 := by
      intro m hm
      have hc : coeff m a ≠ 0 := mem_support_iff.mp hm
      have h2 := congrArg (coeff m) (h 2 two_ne_zero)
      rw [coeff_C_mul, coeff_act] at h2
      have h4 : (2 : ℂ) ^ m 1 * (2⁻¹) ^ m 1 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      have h3 : (2 : ℂ) ^ (m 0 + 1) * coeff m a = 2 ^ m 1 * coeff m a := by
        calc (2 : ℂ) ^ (m 0 + 1) * coeff m a
            = 2 ^ m 1 * (2 * (2 ^ m 0 * 2⁻¹ ^ m 1 * coeff m a)) := by
              linear_combination (-(2 * (2 : ℂ) ^ m 0 * coeff m a)) * h4
          _ = 2 ^ m 1 * coeff m a := by rw [h2]
      exact (two_pow_inj _ _ _ h3 hc).symm
    refine ⟨∑ m ∈ a.support, Polynomial.monomial (m 0) (coeff m a), ?_⟩
    rw [map_sum, Finset.mul_sum]
    conv_lhs => rw [a.as_sum]
    exact Finset.sum_congr rfl (fun m hm => mono_plus m (coeff m a) (hsupp m hm))
  · rintro ⟨f, rfl⟩ t ht
    rw [map_mul, act_pull t ht, act_X1]
    linear_combination (X 1 * pull f) * CC_one t ht

theorem char_minus (b : MvPolynomial (Fin 2) ℂ) :
    (∀ t : ℂ, t ≠ 0 → C t⁻¹ * act t b = b) ↔ ∃ g : Polynomial ℂ, b = X 0 * pull g := by
  constructor
  · intro h
    have hsupp : ∀ m ∈ b.support, m 0 = m 1 + 1 := by
      intro m hm
      have hc : coeff m b ≠ 0 := mem_support_iff.mp hm
      have h2 := congrArg (coeff m) (h 2 two_ne_zero)
      rw [coeff_C_mul, coeff_act] at h2
      have h4 : (2 : ℂ) ^ (m 1 + 1) * (2⁻¹ * (2⁻¹) ^ m 1) = 1 := by
        rw [← pow_succ', ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      have h3 : (2 : ℂ) ^ m 0 * coeff m b = 2 ^ (m 1 + 1) * coeff m b := by
        calc (2 : ℂ) ^ m 0 * coeff m b
            = 2 ^ (m 1 + 1) * (2⁻¹ * (2 ^ m 0 * 2⁻¹ ^ m 1 * coeff m b)) := by
              linear_combination (-((2 : ℂ) ^ m 0 * coeff m b)) * h4
          _ = 2 ^ (m 1 + 1) * coeff m b := by rw [h2]
      exact two_pow_inj _ _ _ h3 hc
    refine ⟨∑ m ∈ b.support, Polynomial.monomial (m 1) (coeff m b), ?_⟩
    rw [map_sum, Finset.mul_sum]
    conv_lhs => rw [b.as_sum]
    exact Finset.sum_congr rfl (fun m hm => mono_minus m (coeff m b) (hsupp m hm))
  · rintro ⟨g, rfl⟩ t ht
    rw [map_mul, act_pull t ht, act_X0]
    linear_combination (X 0 * pull g) * CC_one t ht

end OMA.MO343845

open MvPolynomial OMA.S_mo_343845 OMA.MO343845 in
theorem OMA.solution : type_of% @OMA.S_mo_343845.main := by
  have hform : ∀ a b : MvPolynomial (Fin 2) ℂ, IsInvForm a b ↔
      ∃ f g : Polynomial ℂ, a = X 1 * pull f ∧ b = X 0 * pull g := by
    intro a b
    constructor
    · intro h
      obtain ⟨f, hf⟩ := (char_plus a).mp (fun t ht => (h t ht).1)
      obtain ⟨g, hg⟩ := (char_minus b).mp (fun t ht => (h t ht).2)
      exact ⟨f, g, hf, hg⟩
    · rintro ⟨f, g, hf, hg⟩ t ht
      exact ⟨(char_plus a).mpr ⟨f, hf⟩ t ht, (char_minus b).mpr ⟨g, hg⟩ t ht⟩
  have hfield : ∀ u v : MvPolynomial (Fin 2) ℂ, IsInvField u v ↔
      ∃ f g : Polynomial ℂ, u = X 0 * pull f ∧ v = X 1 * pull g := by
    intro u v
    constructor
    · intro h
      obtain ⟨f, hf⟩ := (char_minus u).mp (fun t ht => (h t ht).1)
      obtain ⟨g, hg⟩ := (char_plus v).mp (fun t ht => (h t ht).2)
      exact ⟨f, g, hf, hg⟩
    · rintro ⟨f, g, hf, hg⟩ t ht
      exact ⟨(char_minus u).mpr ⟨f, hf⟩ t ht, (char_plus v).mpr ⟨g, hg⟩ t ht⟩
  refine ⟨hform, ?_, hfield, ?_⟩
  · intro h
    obtain ⟨f, hf1, hf2⟩ := h (X 1) 0
      ((hform _ _).mpr ⟨1, 0, by rw [map_one, mul_one], by rw [map_zero, mul_zero]⟩)
    have hp : pull f = 0 := by
      rcases mul_eq_zero.mp hf2.symm with h0 | h0
      · exact absurd h0 (X_ne_zero 0)
      · exact h0
    rw [hp, mul_zero] at hf1
    exact X_ne_zero 1 hf1
  · intro h
    constructor
    · rintro ⟨u, v, huv, he⟩
      obtain ⟨f, g, rfl, rfl⟩ := (hfield u v).mp huv
      have hpe : pull (Polynomial.X * (f + g)) = pull h := by
        rw [← he, map_mul, map_add, pull_X]
        ring
      have h5 := congrArg psi hpe
      rw [psi_pull, psi_pull] at h5
      exact ⟨f + g, h5.symm⟩
    · rintro ⟨q, rfl⟩
      refine ⟨X 0 * pull q, 0, (hfield _ _).mpr ⟨q, 0, rfl, by rw [map_zero, mul_zero]⟩, ?_⟩
      rw [zero_mul, add_zero, map_mul, pull_X]
      ring
