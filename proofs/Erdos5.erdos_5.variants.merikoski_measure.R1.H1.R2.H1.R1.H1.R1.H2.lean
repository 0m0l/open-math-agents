import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H2

open Filter Real

-- If every prime factor of a fourth-power-free q is at most N, then q ≤ 64 ^ N.
lemma le_sixtyfour_pow {q N : ℕ} (hq0 : q ≠ 0) (hfree : ∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ q)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → p ≤ N) : q ≤ 64 ^ N := by
  have hdvd : q ∣ (primorial N) ^ 3 := by
    rw [← Nat.factorization_prime_le_iff_dvd hq0 (pow_ne_zero _ (primorial_pos N).ne')]
    intro p hp
    by_cases hpq : p ∣ q
    · have h4 : q.factorization p < 4 := by
        by_contra h
        push_neg at h
        exact hfree p hp ((hp.pow_dvd_iff_le_factorization hq0).mpr h)
      have hpN : p ≤ N := hsmall p hp hpq
      have hpdvd : p ∣ primorial N := by
        unfold primorial
        exact Finset.dvd_prod_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpN), hp⟩)
      have h1 : 1 ≤ (primorial N).factorization p :=
        (hp.dvd_iff_one_le_factorization (primorial_pos N).ne').mp hpdvd
      rw [Nat.factorization_pow]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpq]
      exact Nat.zero_le _
  calc q ≤ (primorial N) ^ 3 := Nat.le_of_dvd (pow_pos (primorial_pos N) 3) hdvd
    _ ≤ (4 ^ N) ^ 3 := Nat.pow_le_pow_left (primorial_le_four_pow N) 3
    _ = 64 ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H2

open Filter Real in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro c₁ hc₁
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  refine ⟨1 / (2 * Real.log 64), div_pos one_pos (mul_pos two_pos hlog64), ?_⟩
  have hl : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hl
  filter_upwards [hll.eventually_gt_atTop (max 0 (-2 * Real.log c₁)),
    hl.eventually_gt_atTop 0] with X hX hX0
  intro q₁ hq hfree
  by_contra hcon
  push_neg at hcon
  have hll0 : 0 < Real.log (Real.log (X : ℝ)) := lt_of_le_of_lt (le_max_left _ _) hX
  have hll1 : -2 * Real.log c₁ < Real.log (Real.log (X : ℝ)) :=
    lt_of_le_of_lt (le_max_right _ _) hX
  set L : ℝ := 1 / (2 * Real.log 64) * Real.log (Real.log (X : ℝ)) with hL
  have hLnn : 0 ≤ L :=
    mul_nonneg (div_nonneg zero_le_one (by linarith)) hll0.le
  have hqpos : (0 : ℝ) < (q₁ : ℝ) := lt_of_lt_of_le (mul_pos hc₁ hX0) hq
  have hq0 : q₁ ≠ 0 := by exact_mod_cast hqpos.ne'
  have hle : q₁ ≤ 64 ^ ⌊L⌋₊ :=
    OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H2.le_sixtyfour_pow
      hq0 hfree (fun p hp hpq => Nat.le_floor (hcon p hp hpq).le)
  have hleR : (q₁ : ℝ) ≤ (64 : ℝ) ^ ⌊L⌋₊ := by exact_mod_cast hle
  have hlogq : Real.log (q₁ : ℝ) ≤ (⌊L⌋₊ : ℝ) * Real.log 64 := by
    calc Real.log (q₁ : ℝ) ≤ Real.log ((64 : ℝ) ^ ⌊L⌋₊) := Real.log_le_log hqpos hleR
      _ = (⌊L⌋₊ : ℝ) * Real.log 64 := Real.log_pow _ _
  have hNL : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hLnn
  have hLlog : L * Real.log 64 = Real.log (Real.log (X : ℝ)) / 2 := by
    rw [hL]
    field_simp
  have hlower : Real.log c₁ + Real.log (Real.log (X : ℝ)) ≤ Real.log (q₁ : ℝ) := by
    rw [← Real.log_mul hc₁.ne' hX0.ne']
    exact Real.log_le_log (mul_pos hc₁ hX0) hq
  nlinarith [mul_le_mul_of_nonneg_right hNL hlog64.le]
