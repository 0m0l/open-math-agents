import OMAStatements.S_mo_343845

open OMA.S_mo_343845 MvPolynomial
open scoped BigOperators

namespace OMA.P_mo_343845

abbrev P := MvPolynomial (Fin 2) ℂ

lemma act_x (t : ℂ) : act t (X 0 : P) = C t * X 0 := by
  simp [act, aeval_X]

lemma act_y (t : ℂ) : act t (X 1 : P) = C t⁻¹ * X 1 := by
  simp [act, aeval_X]

lemma mono (m : Fin 2 →₀ ℕ) (c : ℂ) :
    monomial m c = C c * (X 0 ^ m 0 * X 1 ^ m 1 : P) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]

lemma act_mono (t : ℂ) (m : Fin 2 →₀ ℕ) (c : ℂ) :
    act t (monomial m c) = monomial m (c * t ^ m 0 * t⁻¹ ^ m 1) := by
  simp only [mono, map_mul, map_pow, act_x, act_y, mul_pow, ← C_eq_algebraMap,
    show act t (C c) = C c from (act t).commutes c]
  ring

lemma coeff_act (t : ℂ) (p : P) (m : Fin 2 →₀ ℕ) :
    coeff m (act t p) = coeff m p * t ^ m 0 * t⁻¹ ^ m 1 := by
  classical
  calc
    _ = coeff m (act t (∑ d ∈ p.support, monomial d (coeff d p))) := by rw [support_sum_monomial_coeff p]
    _ = _ := by
      simp only [map_sum, act_mono, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [notMem_support_iff.mp h, zero_mul, zero_mul]

lemma weight (p : P) (a b : ℕ)
    (h : C ((2 : ℂ)^a) * act 2 p = C ((2 : ℂ)^b) * p)
    (m : Fin 2 →₀ ℕ) (hm : m ∈ p.support) : a + m 0 = b + m 1 := by
  have he := congrArg (coeff m) h
  simp only [coeff_C_mul, coeff_act] at he
  have hc := mem_support_iff.mp hm
  have ht : (2 : ℂ) ≠ 0 := by norm_num
  have hh : (2 : ℂ)^(a + m 0) = 2^(b + m 1) := by
    rw [pow_add, pow_add]
    rw [inv_pow] at he
    field_simp [pow_ne_zero _ ht] at he
    linear_combination he
  have hn : (2 : ℕ)^(a + m 0) = 2^(b + m 1) := by exact_mod_cast hh
  exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective hn

lemma from_y (p : P) (h : C (2 : ℂ) * act 2 p = p) :
    ∃ f : Polynomial ℂ, p = X 1 * pull f := by
  classical
  refine ⟨∑ d ∈ p.support, Polynomial.monomial (d 0) (coeff d p), ?_⟩
  have hw := weight p 1 0 (by simpa using h)
  rw [map_sum, Finset.mul_sum]
  conv_lhs => rw [p.as_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh : d 1 = d 0 + 1 := by have := hw d hd; omega
  simp only [mono, pull, Polynomial.aeval_monomial, ← C_eq_algebraMap, hh, pow_succ, mul_pow]
  ring

lemma from_x (p : P) (h : C ((2 : ℂ)⁻¹) * act 2 p = p) :
    ∃ f : Polynomial ℂ, p = X 0 * pull f := by
  classical
  refine ⟨∑ d ∈ p.support, Polynomial.monomial (d 1) (coeff d p), ?_⟩
  have hh := congrArg (fun q : P => C (2 : ℂ) * q) h
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), map_one, one_mul] at hh
  have hw := weight p 0 1 (by simpa using hh)
  rw [map_sum, Finset.mul_sum]
  conv_lhs => rw [p.as_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh : d 0 = d 1 + 1 := by have := hw d hd; omega
  simp only [mono, pull, Polynomial.aeval_monomial, ← C_eq_algebraMap, hh, pow_succ, mul_pow]
  ring

lemma act_pull (t : ℂ) (ht : t ≠ 0) (f : Polynomial ℂ) : act t (pull f) = pull f := by
  have hp : act t (X 0 * X 1 : P) = X 0 * X 1 := by
    rw [map_mul, act_x, act_y]
    calc
      C t * X 0 * (C t⁻¹ * X 1) = C t * C t⁻¹ * (X 0 * X 1 : P) := by ring
      _ = _ := by rw [← map_mul, mul_inv_cancel₀ ht, map_one, one_mul]
  simp only [pull, ← Polynomial.aeval_algHom_apply, hp]

lemma inv_y (f : Polynomial ℂ) (t : ℂ) (ht : t ≠ 0) :
    C t * act t (X 1 * pull f) = X 1 * pull f := by
  rw [map_mul, act_y, act_pull t ht, ← mul_assoc, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ ht, map_one, one_mul]

lemma inv_x (f : Polynomial ℂ) (t : ℂ) (ht : t ≠ 0) :
    C t⁻¹ * act t (X 0 * pull f) = X 0 * pull f := by
  rw [map_mul, act_x, act_pull t ht, ← mul_assoc, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ ht, map_one, one_mul]

lemma pull_inj : Function.Injective pull := by
  let e : P →ₐ[ℂ] Polynomial ℂ := aeval ![Polynomial.X, 1]
  have he : e.comp pull = AlgHom.id ℂ (Polynomial ℂ) := by
    apply Polynomial.algHom_ext
    simp [e, pull, aeval_X, Polynomial.aeval_X]
  intro f g h
  have hf := AlgHom.congr_fun he f
  have hg := AlgHom.congr_fun he g
  exact hf.symm.trans ((congrArg e h).trans hg)

end OMA.P_mo_343845

open OMA.P_mo_343845

theorem OMA.solution : type_of% @OMA.S_mo_343845.main := by
  have ht : (2 : ℂ) ≠ 0 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    constructor
    · intro h
      obtain ⟨f, hf⟩ := from_y a (h 2 ht).1
      obtain ⟨g, hg⟩ := from_x b (h 2 ht).2
      exact ⟨f, g, hf, hg⟩
    · rintro ⟨f, g, rfl, rfl⟩ t ht
      exact ⟨inv_y f t ht, inv_x g t ht⟩
  · intro h
    obtain ⟨f, hf, hg⟩ := h 0 (X 0) (by intro t ht; simpa using inv_x 1 t ht)
    have hz : pull f = 0 := (mul_eq_zero.mp hf.symm).resolve_left (X_ne_zero 1)
    rw [hz, mul_zero] at hg
    exact X_ne_zero 0 hg
  · intro u v
    constructor
    · intro h
      obtain ⟨f, hf⟩ := from_x u (h 2 ht).1
      obtain ⟨g, hg⟩ := from_y v (h 2 ht).2
      exact ⟨f, g, hf, hg⟩
    · rintro ⟨f, g, rfl, rfl⟩ t ht
      exact ⟨inv_x f t ht, inv_y g t ht⟩
  · intro h
    constructor
    · rintro ⟨u, v, hi, hp⟩
      obtain ⟨f, rfl⟩ := from_x u (hi 2 ht).1
      obtain ⟨g, rfl⟩ := from_y v (hi 2 ht).2
      refine ⟨f + g, pull_inj ?_⟩
      rw [← hp, map_mul, map_add, show pull Polynomial.X = X 0 * X 1 from Polynomial.aeval_X _]
      ring
    · rintro ⟨f, rfl⟩
      refine ⟨X 0 * pull f, 0, ?_, ?_⟩
      · intro t ht
        exact ⟨inv_x f t ht, by simp⟩
      · simp only [map_mul, show pull Polynomial.X = X 0 * X 1 from Polynomial.aeval_X _, zero_mul, add_zero]
        ring
