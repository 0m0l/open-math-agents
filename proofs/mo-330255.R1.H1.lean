import OMAReductions.R_mo_330255_R1
import Mathlib

-- Step mo-330255.R1.H1: hypothesis H1 of reduction mo-330255.R1.
-- Credit: @perturbedmuffin

/-! Fewer than continuum many points of the Hilbert cube are separated by one continuous function.

For `0 < t ≤ 1/2` put `F t x = ∑ x n * t ^ n`, a continuous function on the cube. For two distinct
points `x`, `y` the difference `F t x - F t y` is a nonzero power series in `t` with bounded
coefficients, hence analytic on `(-1, 1)`, so it vanishes for only finitely many `t` in
`[0, 1/2]` (`zeros_finite`). The union of these finite sets over the pairs of points of `X` has
cardinality below the continuum, while `(0, 1/2]` has cardinality continuum, so some `t` separates
all pairs.
-/

namespace OMA.HilbertCubeSep

open Set Filter Topology Cardinal

/-- A nonzero power series with coefficients bounded by `1` has finitely many zeros in
`[0, 1/2]`. -/
lemma zeros_finite (d : ℕ → ℝ) (hd : ∀ n, |d n| ≤ 1) (hne : d ≠ 0) :
    {t : ℝ | t ∈ Icc (0 : ℝ) (1 / 2) ∧ ∑' n, d n * t ^ n = 0}.Finite := by
  by_contra hinf
  have hinf' : {t : ℝ | t ∈ Icc (0 : ℝ) (1 / 2) ∧ ∑' n, d n * t ^ n = 0}.Infinite := hinf
  set p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ d with hp
  have hrad : ((1 : NNReal) : ENNReal) ≤ p.radius := by
    apply FormalMultilinearSeries.le_radius_of_bound p 1
    intro n
    rw [hp, FormalMultilinearSeries.ofScalars_norm]
    simpa using hd n
  have hpos : 0 < p.radius := lt_of_lt_of_le (by simp) hrad
  have hball := p.hasFPowerSeriesOnBall hpos
  have hsub : Metric.ball (0 : ℝ) 1 ⊆ Metric.eball (0 : ℝ) p.radius := by
    rw [← Metric.eball_ofReal]
    apply Metric.eball_subset_eball
    simpa using hrad
  have han : AnalyticOnNhd ℝ p.sum (Metric.ball (0 : ℝ) 1) := hball.analyticOnNhd.mono hsub
  have hsum : ∀ t : ℝ, p.sum t = ∑' n, d n * t ^ n := by
    intro t
    have := FormalMultilinearSeries.ofScalars_sum_eq (E := ℝ) d t
    simpa [FormalMultilinearSeries.ofScalarsSum, hp, smul_eq_mul] using this
  obtain ⟨z, hz, hacc⟩ := hinf'.exists_accPt_of_subset_isCompact isCompact_Icc
    (fun t ht => ht.1)
  have hzU : z ∈ Metric.ball (0 : ℝ) 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have hfreq : ∃ᶠ t in 𝓝[≠] z, p.sum t = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hacc
    refine hacc.mono ?_
    intro t ht
    rw [hsum t]
    exact ht.2
  have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℝ) 1).isPreconnected hzU hfreq
  have hev : p.sum =ᶠ[𝓝 (0 : ℝ)] 0 := by
    have hmem : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 one_pos
    filter_upwards [hmem] with t ht
    exact hzero ht
  have hp0 : p = 0 := hball.hasFPowerSeriesAt.eq_zero_of_eventually hev
  rw [hp, FormalMultilinearSeries.ofScalars_series_eq_zero] at hp0
  exact hne hp0

/-- The separating functions. -/
noncomputable def F (t : ℝ) (x : ℕ → unitInterval) : ℝ := ∑' n, (x n : ℝ) * t ^ n

lemma coord_abs_le (x : ℕ → unitInterval) (n : ℕ) : |(x n : ℝ)| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [(x n).2.1, (x n).2.2]

lemma summable_term (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) (x : ℕ → unitInterval) :
    Summable fun n => (x n : ℝ) * t ^ n := by
  have hgeo : Summable fun n : ℕ => t ^ n :=
    summable_geometric_of_lt_one ht.1.le (by linarith [ht.2])
  refine Summable.of_norm_bounded hgeo ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le n)]
  calc |(x n : ℝ)| * t ^ n ≤ 1 * t ^ n :=
        mul_le_mul_of_nonneg_right (coord_abs_le x n) (pow_nonneg ht.1.le n)
    _ = t ^ n := one_mul _

lemma continuous_F (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) : Continuous (F t) := by
  have hgeo : Summable fun n : ℕ => t ^ n :=
    summable_geometric_of_lt_one ht.1.le (by linarith [ht.2])
  unfold F
  refine continuous_tsum (u := fun n : ℕ => t ^ n) ?_ hgeo ?_
  · intro n
    exact (continuous_subtype_val.comp (continuous_apply n)).mul continuous_const
  · intro n x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le n)]
    calc |(x n : ℝ)| * t ^ n ≤ 1 * t ^ n :=
          mul_le_mul_of_nonneg_right (coord_abs_le x n) (pow_nonneg ht.1.le n)
      _ = t ^ n := one_mul _

/-- The parameters at which two given points are not separated. -/
def bad (x y : ℕ → unitInterval) : Set ℝ :=
  {t : ℝ | t ∈ Ioc (0 : ℝ) (1 / 2) ∧ x ≠ y ∧ F t x = F t y}

lemma bad_finite (x y : ℕ → unitInterval) : (bad x y).Finite := by
  by_cases hxy : x = y
  · have : bad x y = ∅ := by
      ext t
      simp [bad, hxy]
    rw [this]
    exact finite_empty
  · set d : ℕ → ℝ := fun n => (x n : ℝ) - (y n : ℝ) with hd
    have hdb : ∀ n, |d n| ≤ 1 := by
      intro n
      rw [hd, abs_le]
      constructor <;> linarith [(x n).2.1, (x n).2.2, (y n).2.1, (y n).2.2]
    have hdne : d ≠ 0 := by
      intro h0
      apply hxy
      funext n
      have := congrFun h0 n
      simp only [hd, Pi.zero_apply] at this
      exact Subtype.ext (by linarith)
    refine (zeros_finite d hdb hdne).subset ?_
    intro t ht
    obtain ⟨htI, _, hF⟩ := ht
    refine ⟨⟨htI.1.le, htI.2⟩, ?_⟩
    have h1 := summable_term t htI x
    have h2 := summable_term t htI y
    have hsub : ∑' n, d n * t ^ n = F t x - F t y := by
      unfold F
      rw [← Summable.tsum_sub h1 h2]
      congr 1
      funext n
      simp only [hd]
      ring
    rw [hsub, hF, sub_self]

end OMA.HilbertCubeSep

theorem OMA.solution : OMA.R_mo_330255_R1.H1 := by
  intro X hX
  classical
  -- the union of the bad parameter sets over all pairs of points of `X`
  set B : Set ℝ := ⋃ p : X × X, OMA.HilbertCubeSep.bad p.1.1 p.2.1 with hB
  have hBcard : Cardinal.mk B < Cardinal.continuum := by
    have h1 : Cardinal.mk B ≤ Cardinal.mk (X × X) *
        ⨆ p : X × X, Cardinal.mk (OMA.HilbertCubeSep.bad p.1.1 p.2.1) :=
      Cardinal.mk_iUnion_le _
    have h2 : (⨆ p : X × X, Cardinal.mk (OMA.HilbertCubeSep.bad p.1.1 p.2.1)) ≤
        Cardinal.aleph0 := by
      apply ciSup_le'
      intro p
      exact (OMA.HilbertCubeSep.bad_finite p.1.1 p.2.1).countable.le_aleph0
    have h3 : Cardinal.mk (X × X) < Cardinal.continuum := by
      rw [Cardinal.mk_prod, Cardinal.lift_id]
      exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hX hX
    calc Cardinal.mk B ≤ Cardinal.mk (X × X) * Cardinal.aleph0 :=
          h1.trans (mul_le_mul' le_rfl h2)
      _ < Cardinal.continuum :=
          Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum h3 Cardinal.aleph0_lt_continuum
  have hIoc : Cardinal.mk (Set.Ioc (0 : ℝ) (1 / 2)) = Cardinal.continuum :=
    Cardinal.mk_Ioc_real (by norm_num)
  have hnot : ¬ Set.Ioc (0 : ℝ) (1 / 2) ⊆ B := by
    intro hsub
    have := Cardinal.mk_le_mk_of_subset hsub
    rw [hIoc] at this
    exact absurd this (not_le.mpr hBcard)
  obtain ⟨t, htI, htB⟩ := Set.not_subset.mp hnot
  refine ⟨OMA.HilbertCubeSep.F t, OMA.HilbertCubeSep.continuous_F t htI, ?_⟩
  intro x hx y hy hxy
  by_contra hne
  apply htB
  rw [hB, Set.mem_iUnion]
  exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), htI, hne, hxy⟩
