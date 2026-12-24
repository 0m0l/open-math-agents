import OMAStatements.S_arxiv_1907_02782
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_1907_02782 MeasureTheory intervalIntegral

theorem avg_eq (γ : ℝ → ℝ) (hc : Continuous γ) (a b : ℝ) :
    cnAvg γ a b = ∫ t in (0:ℝ)..1, γ (a + (b - a) * t) := by
  unfold cnAvg gammaPrim
  split
  · rename_i h; subst h; simp
  · rename_i h
    have h' : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    rw [integral_comp_add_mul γ h', integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    simp [div_eq_inv_mul]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_02782.main := by
  intro γ hs hn h0 K hK E hE
  open OMA.S_arxiv_1907_02782 MeasureTheory intervalIntegral in
  obtain ⟨g, hg, heq⟩ : ∃ g : ℝ → ℝ, Continuous g ∧ ∀ r, 0 ≤ r → g r = γ r := by
    refine ⟨fun r => γ (max r 0), ?_, fun r hr => by simp [max_eq_left hr]⟩
    exact hs.continuousOn.comp_continuous (continuous_id.max continuous_const) (fun r => le_max_right r 0)
  have hcn : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      OMA.S_arxiv_1907_02782.cnAvg γ a b = ∫ t in (0:ℝ)..1, g (a + (b - a) * t) := by
    intro a b ha hb
    rw [← OMA_H_S.avg_eq g hg]
    unfold OMA.S_arxiv_1907_02782.cnAvg OMA.S_arxiv_1907_02782.gammaPrim
    have : ∀ x, 0 ≤ x → (∫ r in (0:ℝ)..x, γ r) = ∫ r in (0:ℝ)..x, g r := by
      intro x hx
      apply intervalIntegral.integral_congr
      intro r hr
      rw [Set.uIcc_of_le hx] at hr
      exact (heq r hr.1).symm
    rw [this a ha, this b hb, heq a ha]
  have hmem : ∀ a b t : ℝ, ∀ M : ℝ, a ∈ Set.Icc 0 M → b ∈ Set.Icc 0 M → t ∈ Set.Icc (0:ℝ) 1 →
      a + (b - a) * t ∈ Set.Icc 0 M := by
    intro a b t M ha hb ht
    have := (convex_Icc (0:ℝ) M).add_smul_sub_mem ha hb ht
    simpa [mul_comm] using this
  constructor
  · intro a b ha hb
    have hc : Continuous fun t : ℝ => g (a + (b - a) * t) := by fun_prop
    obtain ⟨c, hc1, hc2⟩ := exists_eq_interval_average (f := fun t : ℝ => g (a + (b - a) * t))
      (a := 0) (b := 1) (by norm_num) hc.continuousOn
    rw [interval_average_eq] at hc2
    simp at hc2
    have hc3 : c ∈ Set.Icc (0:ℝ) 1 := by
      have := Set.uIoo_subset_uIcc_self hc1
      rwa [Set.uIcc_of_le zero_le_one] at this
    have h4 : a + (b - a) * c ∈ Set.uIcc a b := by
      have := (convex_uIcc a b).add_smul_sub_mem Set.left_mem_uIcc Set.right_mem_uIcc hc3
      simpa [mul_comm] using this
    have h5 : 0 ≤ a + (b - a) * c := (le_min ha hb).trans h4.1
    exact ⟨_, h4, by rw [hcn a b ha hb, ← hc2, heq _ h5]⟩
  · set M := K ^ 2 with hM
    have hM0 : 0 ≤ M := sq_nonneg K
    obtain ⟨L, hL⟩ : ∃ L : NNReal, LipschitzOnWith L γ (Set.Icc 0 M) :=
      ((hs.mono Set.Icc_subset_Ici_self).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
        (by norm_num) (convex_Icc _ _) isCompact_Icc
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hs.continuousOn.mono (Set.Icc_subset_Ici_self : Set.Icc (0:ℝ) M ⊆ Set.Ici 0))
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hM0⟩)
    set A := B / 2 + 2 * (L:ℝ) * K ^ 2 with hA
    have hA0 : 0 ≤ A := by positivity
    refine ⟨2 * A * E, by positivity, ?_⟩
    intro Ω _ μ τ u0 u1 v0 v1 mu0 mu1 mv0 mv1 bu0 bu1 bv0 bv1 e0 e1
    have key : ∀ᵐ x ∂μ, ‖OMA.S_arxiv_1907_02782.cnNonlinearErr γ u0 u1 v0 v1 x‖ ≤
        A * ‖‖(u0 - v0) x‖ + ‖(u1 - v1) x‖‖ := by
      filter_upwards [bu0, bu1, bv0, bv1] with x h1 h2 h3 h4
      have sq : ∀ z : ℂ, ‖z‖ ≤ K → ‖z‖ ^ 2 ∈ Set.Icc 0 M := fun z hz =>
        ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) hz 2⟩
      have dsq : ∀ z w : ℂ, ‖z‖ ≤ K → ‖w‖ ≤ K → |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ 2 * K * ‖z - w‖ := by
        intro z w hz hw
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖z‖ + ‖w‖)]
        exact mul_le_mul (by linarith) (abs_norm_sub_norm_le z w) (abs_nonneg _) (by positivity)
      simp only [OMA.S_arxiv_1907_02782.cnNonlinearErr, Pi.sub_apply]
      set d0 := ‖u0 x - v0 x‖ with hd0
      set d1 := ‖u1 x - v1 x‖ with hd1
      have d00 : 0 ≤ d0 := norm_nonneg _
      have d10 : 0 ≤ d1 := norm_nonneg _
      rw [Real.norm_of_nonneg (add_nonneg d00 d10)]
      have a1 := sq _ h1
      have a2 := sq _ h2
      have a3 := sq _ h3
      have a4 := sq _ h4
      set P := OMA.S_arxiv_1907_02782.cnAvg γ (‖u0 x‖ ^ 2) (‖u1 x‖ ^ 2) with hP
      set Q := OMA.S_arxiv_1907_02782.cnAvg γ (‖v0 x‖ ^ 2) (‖v1 x‖ ^ 2) with hQ
      have i1 : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => g (a + (b - a) * t)) volume 0 1 :=
        fun a b => (by fun_prop : Continuous fun t : ℝ => g (a + (b - a) * t)).intervalIntegrable _ _
      have hPQ : |P - Q| ≤ (L:ℝ) * (2 * K * (d0 + d1)) := by
        rw [hP, hQ, hcn _ _ a1.1 a2.1, hcn _ _ a3.1 a4.1, ← intervalIntegral.integral_sub (i1 _ _) (i1 _ _)]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
          (C := (L:ℝ) * (2 * K * (d0 + d1)))
          (f := fun t => g (‖u0 x‖ ^ 2 + (‖u1 x‖ ^ 2 - ‖u0 x‖ ^ 2) * t) -
            g (‖v0 x‖ ^ 2 + (‖v1 x‖ ^ 2 - ‖v0 x‖ ^ 2) * t)) (by
            intro t ht
            rw [Set.uIoc_of_le zero_le_one] at ht
            have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
            have m1 := hmem _ _ t M a1 a2 ht'
            have m2 := hmem _ _ t M a3 a4 ht'
            rw [heq _ m1.1, heq _ m2.1]
            refine (hL.norm_sub_le m1 m2).trans (mul_le_mul_of_nonneg_left ?_ L.2)
            have q0 := abs_le.1 (dsq _ _ h1 h3)
            have q1 := abs_le.1 (dsq _ _ h2 h4)
            rw [← hd0] at q0
            rw [← hd1] at q1
            have n0 : 0 ≤ 2 * K * d0 := by positivity
            have n1 : 0 ≤ 2 * K * d1 := by positivity
            have s := ht'.1
            have s' : 0 ≤ 1 - t := by linarith [ht'.2]
            rw [Real.norm_eq_abs, abs_le]
            constructor <;> nlinarith [mul_le_mul_of_nonneg_left q0.1 s', mul_le_mul_of_nonneg_left q0.2 s',
              mul_le_mul_of_nonneg_left q1.1 s, mul_le_mul_of_nonneg_left q1.2 s,
              mul_nonneg s n0, mul_nonneg s' n1])
        simpa using this
      have hQB : |Q| ≤ B := by
        rw [hQ, hcn _ _ a3.1 a4.1]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := B)
          (f := fun t => g (‖v0 x‖ ^ 2 + (‖v1 x‖ ^ 2 - ‖v0 x‖ ^ 2) * t)) (by
            intro t ht
            rw [Set.uIoc_of_le zero_le_one] at ht
            have m := hmem _ _ t M a3 a4 ⟨ht.1.le, ht.2⟩
            rw [heq _ m.1]
            exact hB _ m)
        simpa using this
      have split : (P:ℂ) * ((u0 x + u1 x) / 2) - (Q:ℂ) * ((v0 x + v1 x) / 2) =
          ((P - Q : ℝ) : ℂ) * ((u0 x + u1 x) / 2) + (Q:ℂ) * (((u0 x - v0 x) + (u1 x - v1 x)) / 2) := by
        push_cast; ring
      rw [split]
      have n1 : ‖(u0 x + u1 x) / 2‖ ≤ K := by
        rw [norm_div, RCLike.norm_ofNat]
        linarith [norm_add_le (u0 x) (u1 x)]
      have n2 : ‖((u0 x - v0 x) + (u1 x - v1 x)) / 2‖ ≤ (d0 + d1) / 2 := by
        rw [norm_div, RCLike.norm_ofNat]
        linarith [norm_add_le (u0 x - v0 x) (u1 x - v1 x)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have t1 := mul_le_mul hPQ n1 (norm_nonneg _) (by positivity)
      have t2 := mul_le_mul hQB n2 (norm_nonneg _) hB0
      refine (add_le_add t1 t2).trans (le_of_eq ?_)
      rw [hA]; ring
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul key 2).trans ?_
    have hadd := eLpNorm_add_le (μ := μ) (p := 2) (mu0.sub mv0).norm (mu1.sub mv1).norm (by norm_num)
    rw [eLpNorm_norm, eLpNorm_norm] at hadd
    refine (mul_le_mul_right (hadd.trans (add_le_add e0 e1)) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hA0]
    congr 1; ring
