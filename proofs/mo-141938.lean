import OMAStatements.S_mo_141938
import Mathlib

open Polynomial OMA.S_mo_141938 in
theorem OMA.solution : type_of% @OMA.S_mo_141938.main := by
  intro K _ p _ _
  have h2 : ∀ i j : ℕ, (delta K i).comp (hasseDeriv j) =
      ((i + j).choose j : K) • delta K (i + j) := by
    intro i j
    apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, delta, lcoeff_apply,
      hasseDeriv_coeff, smul_eq_mul]
  have h0 : ∀ i : ℕ, (delta K 0).comp (hasseDeriv i) = delta K i := by
    intro i
    rw [h2]
    simp
  refine ⟨?_, h2, ?_, h0 p, ?_⟩
  · intro N u
    constructor
    · intro hu
      refine ⟨fun i => u (X ^ i), ?_⟩
      simp_rw [h0]
      apply Polynomial.lhom_ext'
      intro n
      apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, delta, lcoeff_apply, coeff_monomial, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with hn
      · rw [← C_mul_X_pow_eq_monomial, map_one, one_mul]
      · apply hu
        rw [Finset.mem_range, not_lt] at hn
        rw [← C_mul_X_pow_eq_monomial, map_one, one_mul]
        exact pow_dvd_pow X (by omega)
    · rintro ⟨a, rfl⟩ f ⟨g, rfl⟩
      simp_rw [h0]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, delta,
        lcoeff_apply, coeff_X_pow_mul', smul_eq_mul]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega), mul_zero]
  · ext f
    simp only [LinearMap.comp_apply, delta, lcoeff_apply, coeff_derivative,
      LinearMap.zero_apply]
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have : ((p - 1 : ℕ) : K) + 1 = 0 := by
      have h : ((p - 1 + 1 : ℕ) : K) = 0 := by
        rw [Nat.sub_add_cancel hp1]; exact CharP.cast_eq_zero K p
      simpa using h
    rw [this, mul_zero]
  · intro h
    have := LinearMap.congr_fun h (X ^ p)
    simp [delta] at this
