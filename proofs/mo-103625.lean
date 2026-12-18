import OMAStatements.S_mo_103625
import Mathlib

namespace OMA.Aux103625

theorem key (a t : ℝ) (n : ℤ) (ha : 0 < a) (ht1 : a < t) (ht2 : t < 2 * a)
    (h1 : a < t * (2 : ℝ) ^ n) (h2 : t * (2 : ℝ) ^ n < 2 * a) : n = 0 := by
  by_contra hn
  have ht : 0 < t := lt_trans ha ht1
  rcases lt_or_gt_of_ne hn with h | h
  · have h3 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h4 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    rw [h4] at h3
    nlinarith [mul_le_mul_of_nonneg_left h3 ht.le]
  · have h3 : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ n := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h4 : (2 : ℝ) ^ (1 : ℤ) = 2 := by norm_num
    rw [h4] at h3
    nlinarith [mul_le_mul_of_nonneg_left h3 ht.le]

end OMA.Aux103625

theorem OMA.solution : type_of% @OMA.S_mo_103625.main := by
  constructor
  · intro p hp
    by_cases hp1 : p.1 = 0
    · have hp2 : p.2 ≠ 0 := by
        intro h
        apply hp
        exact Prod.ext hp1 h
      have hpos : 0 < |p.2| := abs_pos.mpr hp2
      refine ⟨(fun z : ℝ × ℝ => |z.2|) ⁻¹' Set.Ioo (2 / 3 * |p.2|) (2 * (2 / 3 * |p.2|)), ?_, ?_⟩
      · apply IsOpen.mem_nhds
        · exact isOpen_Ioo.preimage (continuous_abs.comp continuous_snd)
        · show 2 / 3 * |p.2| < |p.2| ∧ |p.2| < 2 * (2 / 3 * |p.2|)
          constructor <;> linarith
      · apply Set.Finite.subset (Set.finite_singleton (0 : ℤ))
        rintro n ⟨z, hz, hz0, hFz⟩
        have hz' : 2 / 3 * |p.2| < |z.2| ∧ |z.2| < 2 * (2 / 3 * |p.2|) := hz
        have hF' : 2 / 3 * |p.2| < |(2 : ℝ) ^ n * z.2| ∧
            |(2 : ℝ) ^ n * z.2| < 2 * (2 / 3 * |p.2|) := hFz
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos two_pos n
        have e : |(2 : ℝ) ^ n * z.2| = |z.2| * (2 : ℝ) ^ n := by
          rw [abs_mul, abs_of_pos h2n, mul_comm]
        rw [e] at hF'
        exact OMA.Aux103625.key _ _ n (by positivity) hz'.1 hz'.2 hF'.1 hF'.2
    · have hpos : 0 < |p.1| := abs_pos.mpr hp1
      refine ⟨(fun z : ℝ × ℝ => |z.1|) ⁻¹' Set.Ioo (2 / 3 * |p.1|) (2 * (2 / 3 * |p.1|)), ?_, ?_⟩
      · apply IsOpen.mem_nhds
        · exact isOpen_Ioo.preimage (continuous_abs.comp continuous_fst)
        · show 2 / 3 * |p.1| < |p.1| ∧ |p.1| < 2 * (2 / 3 * |p.1|)
          constructor <;> linarith
      · apply Set.Finite.subset (Set.finite_singleton (0 : ℤ))
        rintro n ⟨z, hz, hz0, hFz⟩
        have hz' : 2 / 3 * |p.1| < |z.1| ∧ |z.1| < 2 * (2 / 3 * |p.1|) := hz
        have hF' : 2 / 3 * |p.1| < |z.1 / (2 : ℝ) ^ n| ∧
            |z.1 / (2 : ℝ) ^ n| < 2 * (2 / 3 * |p.1|) := hFz
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos two_pos n
        have e : |z.1 / (2 : ℝ) ^ n| = |z.1| * (2 : ℝ) ^ (-n) := by
          rw [abs_div, abs_of_pos h2n, div_eq_mul_inv, zpow_neg]
        rw [e] at hF'
        have h0 := OMA.Aux103625.key _ _ (-n) (by positivity) hz'.1 hz'.2 hF'.1 hF'.2
        have h1 : n = 0 := by omega
        exact h1
  · refine ⟨(1, 0), (0, 1), ?_, ?_, ?_⟩
    · intro h
      have h' := congrArg Prod.fst h
      simp at h'
    · intro h
      have h' := congrArg Prod.snd h
      simp at h'
    · intro U hU V hV
      obtain ⟨ε₁, hε₁, hU'⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨ε₂, hε₂, hV'⟩ := Metric.mem_nhds_iff.mp hV
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (lt_min hε₁ hε₂) (by norm_num : (1 / 2 : ℝ) < 1)
      apply Set.Infinite.mono _ (Set.Ici_infinite (N : ℤ))
      intro n hn
      have hn' : (N : ℤ) ≤ n := hn
      have hpos : (0 : ℝ) < 2 ^ (-n) := zpow_pos two_pos _
      have hlt : (2 : ℝ) ^ (-n) < min ε₁ ε₂ := by
        have h3 : (2 : ℝ) ^ (-n) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h4 : (2 : ℝ) ^ (-(N : ℤ)) = (1 / 2) ^ N := by
          rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        rw [h4] at h3
        exact lt_of_le_of_lt h3 hN
      refine ⟨(1, (2 : ℝ) ^ (-n)), ?_, ?_, ?_⟩
      · apply hU'
        rw [Metric.mem_ball, Prod.dist_eq]
        show max (dist (1 : ℝ) 1) (dist ((2 : ℝ) ^ (-n)) 0) < ε₁
        rw [dist_self, Real.dist_eq, sub_zero, abs_of_pos hpos]
        exact max_lt hε₁ (lt_of_lt_of_le hlt (min_le_left _ _))
      · intro h
        have h' := congrArg Prod.fst h
        simp at h'
      · apply hV'
        rw [Metric.mem_ball, Prod.dist_eq]
        show max (dist ((1 : ℝ) / 2 ^ n) 0) (dist ((2 : ℝ) ^ n * 2 ^ (-n)) 1) < ε₂
        have e1 : (1 : ℝ) / 2 ^ n = 2 ^ (-n) := by rw [zpow_neg, one_div]
        have e2 : (2 : ℝ) ^ n * 2 ^ (-n) = 1 := by
          rw [zpow_neg]
          exact mul_inv_cancel₀ (zpow_ne_zero n two_ne_zero)
        rw [e1, e2, dist_self, Real.dist_eq, sub_zero, abs_of_pos hpos]
        exact max_lt (lt_of_lt_of_le hlt (min_le_right _ _)) hε₂
