import OMAReductions.R_wp_sarnak_conjecture_R1

-- Step wp-sarnak-conjecture.R1.H1: hypothesis H1 of reduction wp-sarnak-conjecture.R1
-- Credit: @58trgrgy2s-oss
-- H1: the real bounded-observable form (|Σ_{n≤N} μ(n) g(Tⁿx)| ≤ N/(m+1) eventually, for |g| ≤ 1)
-- implies the complex Sarnak limit. Proof: scale Re f and Im f by 1/(B+1) where ‖f‖ ≤ B on the
-- compact space, drop the n = 0 term (μ 0 = 0), and use ‖z‖ ≤ |Re z| + |Im z|.

open Filter Topology ArithmeticFunction

namespace OMA.P_wp_sarnak_conjecture_R1_H1

theorem real_to_complex
    (H : ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
      Dynamics.coverEntropy T Set.univ = 0 →
        ∀ (g : X → ℝ), Continuous g → (∀ y : X, |g y| ≤ 1) → ∀ x : X,
          ∀ m : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            |∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g (T^[n] x)| ≤ (N : ℝ) / ((m : ℝ) + 1))
    (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X) (hT : Continuous T)
    (hent : Dynamics.coverEntropy T Set.univ = 0)
    (f : X → ℂ) (hf : Continuous f) (x : X) :
    Tendsto (fun N : ℕ => (1 / (N : ℂ)) *
        ∑ n ∈ Finset.range (N + 1), (moebius n : ℂ) * f (T^[n] x)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hf.continuousOn
  set K : ℝ := max B 0 + 1 with hK
  have hKpos : 0 < K := by positivity
  have hfK : ∀ y, ‖f y‖ ≤ K := fun y =>
    (hB y (Set.mem_univ y)).trans (by rw [hK]; linarith [le_max_left B 0])
  set g1 : X → ℝ := fun y => (f y).re / K with hg1
  set g2 : X → ℝ := fun y => (f y).im / K with hg2
  have hc1 : Continuous g1 := (Complex.continuous_re.comp hf).div_const K
  have hc2 : Continuous g2 := (Complex.continuous_im.comp hf).div_const K
  have hb1 : ∀ y, |g1 y| ≤ 1 := fun y => by
    rw [hg1, abs_div, abs_of_pos hKpos, div_le_one hKpos]
    exact (Complex.abs_re_le_norm _).trans (hfK y)
  have hb2 : ∀ y, |g2 y| ≤ 1 := fun y => by
    rw [hg2, abs_div, abs_of_pos hKpos, div_le_one hKpos]
    exact (Complex.abs_im_le_norm _).trans (hfK y)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set m : ℕ := ⌈2 * K / ε⌉₊ with hm
  have hm' : 2 * K / ε ≤ m := Nat.le_ceil _
  have hm1 : 2 * K / ((m : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_le_iff₀ hε).1 hm'
    nlinarith
  obtain ⟨N1, hN1⟩ := H X T hT hent g1 hc1 hb1 x m
  obtain ⟨N2, hN2⟩ := H X T hT hent g2 hc2 hb2 x m
  refine ⟨max (max N1 N2) 1, fun N hN => ?_⟩
  have hN1' : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    exact_mod_cast this
  -- the sum over range (N+1) equals the sum over Icc 1 N
  have hsub : ∑ n ∈ Finset.range (N + 1), (moebius n : ℂ) * f (T^[n] x) =
      ∑ n ∈ Finset.Icc 1 N, (moebius n : ℂ) * f (T^[n] x) := by
    symm
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      simp only [Finset.mem_range]; omega
    · intro n hn hn'
      have : n = 0 := by
        simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hn hn'
        by_contra h0
        have := hn' (by omega)
        omega
      subst this
      simp
  set Ssum := ∑ n ∈ Finset.Icc 1 N, (moebius n : ℂ) * f (T^[n] x) with hS
  have hre : Ssum.re = K * ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g1 (T^[n] x) := by
    rw [hS, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [hg1]
    simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
    field_simp
  have him : Ssum.im = K * ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g2 (T^[n] x) := by
    rw [hS, Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [hg2]
    simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
    field_simp
  have hnorm : ‖Ssum‖ ≤ 2 * K * (N / ((m : ℝ) + 1)) := by
    refine (Complex.norm_le_abs_re_add_abs_im Ssum).trans ?_
    rw [hre, him, abs_mul, abs_mul, abs_of_pos hKpos]
    have h1 := hN1 N hN1'
    have h2 := hN2 N hN2'
    nlinarith
  rw [dist_zero_right, hsub, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc 1 / (N : ℝ) * ‖Ssum‖ ≤ 1 / (N : ℝ) * (2 * K * (N / ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = 2 * K / ((m : ℝ) + 1) := by field_simp
    _ < ε := hm1

end OMA.P_wp_sarnak_conjecture_R1_H1

theorem OMA.solution : OMA.R_wp_sarnak_conjecture_R1.H1 := by
  intro H X _ _ T hT hent f hf x
  exact OMA.P_wp_sarnak_conjecture_R1_H1.real_to_complex H X T hT hent f hf x
