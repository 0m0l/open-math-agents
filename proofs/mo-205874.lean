import OMAStatements.S_mo_205874
import Mathlib

namespace P11j0G205874
open MeasureTheory Metric Filter Topology

theorem key (n : ℕ) (p : ℝ) (hp : 1 ≤ p) (c1 r V : ℝ) (hc1 : 0 < c1) (hr : 0 < r)
    (hV : c1 * r ^ n / 2 ≤ V) :
    (c1 / 2 ^ (n + 1)) ^ (1 / p) ≤ (2 * r) ^ (-((n : ℝ) / p)) * V ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have e1 : (2 * r : ℝ) ^ (-((n : ℝ) / p)) * (c1 * r ^ n / 2) ^ (1 / p) = (c1 / 2 ^ (n + 1)) ^ (1 / p) := by
    rw [show -((n : ℝ) / p) = (n : ℝ) * (-(1 / p)) by ring, Real.rpow_mul (by positivity),
      Real.rpow_natCast, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [mul_pow, pow_succ]
    field_simp
  rw [← e1]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow (by positivity) hV (by positivity)

end P11j0G205874

open MeasureTheory Metric Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_205874.main := by
  intro n p hp f hf ⟨C, hC⟩
  have hp0 : 0 < p := by linarith
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume with hμ
  set c1 := (μ (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal with hc1def
  have hc1 : 0 < c1 :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne
  set K := (c1 / 2 ^ (n + 1)) ^ (1 / p) with hK
  have hKpos : 0 < K := by positivity
  set M := |C| / K + 1 with hM
  have hMpos : 0 < M := by positivity
  refine ⟨M, ?_⟩
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  set S := {y : EuclideanSpace ℝ (Fin n) | M < |f y|} with hSdef
  have hS : MeasurableSet S := measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
  have hdens := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ hS
  obtain ⟨y, hy, hyS⟩ := (hdens.and_frequently hnot).exists
  push Not at hyS
  have hyS' : y ∈ S := hyS
  rw [Set.indicator_of_mem hyS'] at hy
  simp only [Pi.one_apply] at hy
  have hev := hy.eventually (lt_mem_nhds (show (1 / 2 : ENNReal) < 1 by norm_num))
  obtain ⟨r, hr1, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hr : 0 < r := hr0
  have hB := Measure.addHaar_closedBall μ y hr.le
  rw [finrank_euclideanSpace_fin] at hB
  have hBfin : μ (closedBall y r) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hBpos : μ (closedBall y r) ≠ 0 := (measure_closedBall_pos μ y hr).ne'
  have h1 : 1 / 2 * μ (closedBall y r) < μ (S ∩ closedBall y r) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hBpos) (Or.inl hBfin)).mp hr1
  have hAfin : μ (S ∩ closedBall y r) ≠ ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top |>.ne
  have h2 := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (by norm_num) hBfin) hAfin).mpr h1
  rw [ENNReal.toReal_mul, hB, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  have hsub : S ∩ closedBall y r ⊆ ball y (2 * r) ∩ {z | M < |f z|} := by
    intro z ⟨hz1, hz2⟩
    exact ⟨closedBall_subset_ball (by linarith) hz2, hz1⟩
  have hbfin : μ (ball y (2 * r) ∩ {z | M < |f z|}) ≠ ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top |>.ne
  have h3 := ENNReal.toReal_mono hbfin (measure_mono hsub)
  set V := (μ (ball y (2 * r) ∩ {z | M < |f z|})).toReal with hV
  have hVge : c1 * r ^ n / 2 ≤ V := by
    have : (1 / 2 : ENNReal).toReal = 1 / 2 := by norm_num
    rw [this] at h2
    linarith
  have hk := P11j0G205874.key n p hp c1 r V hc1 hr hVge
  have hCy := hC y (2 * r) M (by positivity) hMpos
  have h4 : M * K ≤ C := by
    calc M * K ≤ M * ((2 * r) ^ (-((n : ℝ) / p)) * V ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hk hMpos.le
      _ = (2 * r) ^ (-((n : ℝ) / p)) * (M * V ^ (1 / p)) := by ring
      _ ≤ C := hCy
  have h5 : M * K = |C| + K := by
    rw [hM, add_mul, div_mul_cancel₀ _ hKpos.ne', one_mul]
  have := le_abs_self C
  linarith
