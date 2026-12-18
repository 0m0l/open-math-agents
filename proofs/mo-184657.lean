import OMAStatements.S_mo_184657

open OMA.S_mo_184657
open Filter Topology LaurentPolynomial
open scoped NNReal

namespace OMA.P_mo_184657

lemma gauss_T {p : ℕ} [Fact p.Prime] (ρ : ℝ≥0) (k : ℤ) :
    gauss ρ (T k : LaurentPolynomial ℤ_[p]) = (↑(ρ ^ k) : ℝ) := by
  classical
  have hs : (T k : LaurentPolynomial ℤ_[p]).coeff.support = {k} := by
    change (Finsupp.single k (1 : ℤ_[p])).support = {k}
    exact Finsupp.support_single _ one_ne_zero
  unfold gauss
  rw [hs, Finset.sup_singleton]
  simp

end OMA.P_mo_184657

open OMA.P_mo_184657

theorem OMA.solution : type_of% @OMA.S_mo_184657.main := by
  intro p hp
  have hpow (ρ : ℝ≥0) (n : ℕ) :
      gauss ρ ((T 1 : LaurentPolynomial ℤ_[p]) ^ n) = (ρ : ℝ) ^ n := by
    rw [T_pow, mul_one, gauss_T, zpow_natCast, NNReal.coe_pow]
  have ht : vanishingPowers (T 1 : LaurentPolynomial ℤ_[p]) := by
    refine ⟨0, zero_lt_one, ?_⟩
    intro ρ hρ hρ'
    simp only [hpow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one ρ.coe_nonneg (by exact_mod_cast hρ')
  have hu : (T (1 : ℤ) * T (-1) : LaurentPolynomial ℤ_[p]) = 1 := by
    rw [← T_add]
    norm_num
  have h1 (ρ : ℝ≥0) : gauss ρ (1 : LaurentPolynomial ℤ_[p]) = 1 := by
    rw [← T_zero, gauss_T, zpow_zero, NNReal.coe_one]
  have hn : ¬ vanishingPowers (1 : LaurentPolynomial ℤ_[p]) := by
    rintro ⟨r, hr, hh⟩
    obtain ⟨ρ, hrρ, hρ⟩ := exists_between hr
    have h := hh ρ hrρ hρ
    simp only [one_pow, h1] at h
    exact one_ne_zero (tendsto_const_nhds_iff.mp h)
  refine ⟨ht, hu, hn, ?_, ?_⟩
  · rintro ⟨I, hI⟩
    have hm := I.mul_mem_left (T (-1)) ((hI (T 1)).2 ht)
    rw [mul_comm, hu] at hm
    exact hn ((hI 1).1 hm)
  · intro n
    rw [hpow]
    simp
