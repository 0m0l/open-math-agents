import OMAStatements.S_oeis_a092816

namespace OMA.R_oeis_a092816_R1

def H1 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 30 ≤ n →
    (k : ℝ) * (2 * OMA.S_oeis_a092816.twinPrimeConst * (n : ℝ)) ≤
      ((k : ℝ) + 1) * (OMA.S_oeis_a092816.sgCount n : ℝ) * (Real.log (n : ℝ)) ^ 2

def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 30 ≤ n →
    ((k : ℝ) + 1) * (OMA.S_oeis_a092816.sgCount n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
      ((k : ℝ) + 2) * (2 * OMA.S_oeis_a092816.twinPrimeConst * (n : ℝ))

section Helpers

open OMA.S_oeis_a092816

private lemma twinPrimeConst_nonneg : 0 ≤ twinPrimeConst := by
  unfold twinPrimeConst
  apply tprod_nonneg
  intro p
  have hp3 : (3 : ℝ) ≤ (p.1 : ℝ) := by
    have h : 3 ≤ p.1 := by have := p.2.2; omega
    exact_mod_cast h
  have hsq : (1 : ℝ) ≤ ((p.1 : ℝ) - 1) ^ 2 := by nlinarith
  have hdiv : 1 / ((p.1 : ℝ) - 1) ^ 2 ≤ 1 := by
    exact (div_le_one (by linarith)).mpr hsq
  linarith

private lemma sgCount_mono : Monotone sgCount := by
  intro a b hab
  unfold sgCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))

private lemma sgCount_thirty : sgCount 30 = 6 := by decide

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092816.main := by
  intro h1 h2
  have _ := sgCount_mono
  have _ := sgCount_thirty
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N1, hN1⟩ := h1 k
  obtain ⟨N2, hN2⟩ := h2 k
  rw [Filter.eventually_atTop]
  refine ⟨max 30 (max N1 N2), fun n hn => ?_⟩
  have hn30 : 30 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog2_pos : 0 < (Real.log (n : ℝ)) ^ 2 := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hc_nn : 0 ≤ OMA.S_oeis_a092816.twinPrimeConst := twinPrimeConst_nonneg
  set v : ℝ := 2 * OMA.S_oeis_a092816.twinPrimeConst * (n : ℝ) / (Real.log (n : ℝ)) ^ 2
  have hv_nn : 0 ≤ v := by positivity
  have hlow := hN1 n hn1 hn30
  have hhigh := hN2 n hn2 hn30
  have hsg_low : v - 1 / ((k : ℝ) + 1) * v ≤ (OMA.S_oeis_a092816.sgCount n : ℝ) := by
    have hmul : (k : ℝ) * (2 * OMA.S_oeis_a092816.twinPrimeConst * (n : ℝ)) ≤
        ((k : ℝ) + 1) * (OMA.S_oeis_a092816.sgCount n : ℝ) * (Real.log (n : ℝ)) ^ 2 := hlow
    have hden_pos : (0 : ℝ) < ((k : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 := by positivity
    have hstep : (k : ℝ) / ((k : ℝ) + 1) * v ≤ (OMA.S_oeis_a092816.sgCount n : ℝ) := by
      simp only [v]
      rw [show (k : ℝ) / ((k : ℝ) + 1) * (2 * OMA.S_oeis_a092816.twinPrimeConst * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) =
        (k : ℝ) * (2 * OMA.S_oeis_a092816.twinPrimeConst * (n : ℝ)) / (((k : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2) by
        field_simp [hk1_pos.ne', hlog2_pos.ne']]
      rw [div_le_iff₀ hden_pos]
      linarith
    have heq : v - 1 / ((k : ℝ) + 1) * v = (k : ℝ) / ((k : ℝ) + 1) * v := by
      field_simp [hk1_pos.ne']; ring
    linarith
  have hsg_high : (OMA.S_oeis_a092816.sgCount n : ℝ) ≤ v + 1 / ((k : ℝ) + 1) * v := by
    have hden_pos : (0 : ℝ) < ((k : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 := by positivity
    have hstep : (OMA.S_oeis_a092816.sgCount n : ℝ) ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) * v := by
      simp only [v]
      rw [show ((k : ℝ) + 2) / ((k : ℝ) + 1) * (2 * OMA.S_oeis_a092816.twinPrimeConst * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) =
        ((k : ℝ) + 2) * (2 * OMA.S_oeis_a092816.twinPrimeConst * (n : ℝ)) / (((k : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2) by
        field_simp [hk1_pos.ne', hlog2_pos.ne']]
      rw [le_div_iff₀ hden_pos]
      linarith
    have heq : v + 1 / ((k : ℝ) + 1) * v = ((k : ℝ) + 2) / ((k : ℝ) + 1) * v := by
      field_simp [hk1_pos.ne']; ring
    linarith
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv_nn]
  have habs : |(OMA.S_oeis_a092816.sgCount n : ℝ) - v| ≤ 1 / ((k : ℝ) + 1) * v := by
    rw [abs_le]
    constructor <;> linarith
  exact le_trans habs (mul_le_mul_of_nonneg_right hk.le hv_nn)

end OMA.R_oeis_a092816_R1
