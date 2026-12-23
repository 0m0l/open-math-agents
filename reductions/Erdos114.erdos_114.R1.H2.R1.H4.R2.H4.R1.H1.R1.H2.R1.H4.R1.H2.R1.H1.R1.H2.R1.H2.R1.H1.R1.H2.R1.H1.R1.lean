import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Parseval identity for the lemniscate length (Zhang `exterior_length_parseval`).
Inner levels of the scaled polynomial are exterior levels, whose length is a circle
mean of the exterior Jacobian; the square-root Parseval identity expands that mean,
and continuity of the scaled length passes the identity to the critical level. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
open Polynomial Complex Metric Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Scaling of levels, and continuity of the scaled length at the unit scale
(Zhang `length_scaleRoots_level`, `continuous_length_scaleRoots`). -/
def H1 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 9 →
    Tendsto (fun t : ℝ => Erdos114.lemniscateLength (q.scaleRoots (t:ℂ)))
      (𝓝[<] (1:ℝ)) (𝓝 (Erdos114.lemniscateLength q)) ∧
    ∀ r : ℝ, 0 < r → Erdos114.lemniscateLength (q.scaleRoots ((r:ℂ)⁻¹)) =
      ENNReal.ofReal r⁻¹ * μH[1] {z : ℂ | ‖q.eval z‖ = r ^ 9}

/-- Length of an exterior level as a circle mean of the exterior Jacobian
(Zhang `exterior_level_length_eq_mean`). -/
def H2 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 9 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ ≤ 1) →
    ∀ g : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (9+1),
      q.coeff k * t^(9-k) * (g t)^k = 1) →
    ∀ r : ℝ, 1 < r → μH[1] {z : ℂ | ‖q.eval z‖ = r ^ 9} =
      ENNReal.ofReal (2 * Real.pi * r *
        Real.circleAverage (fun t => ‖g t - t * deriv g t‖) 0 r⁻¹)

/-- Circle Parseval identity for an analytic square root
(Zhang `square_root_circle_parseval`). -/
def H3 : Prop :=
  ∀ (J H : ℂ → ℂ) (R r : ℝ), 0 < r → r < R → AnalyticOnNhd ℂ H (Metric.ball 0 R) →
    (∀ β ∈ Metric.ball (0:ℂ) R, H β ^ 2 = J β) →
    HasSum (fun k : ℕ => ‖iteratedDeriv k H 0 / ((Nat.factorial k) : ℂ)‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun β => ‖J β‖) 0 r)

private lemma series_boundary (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (L : ℝ → ℝ≥0∞) (b : ℝ≥0∞) (hlim : Tendsto L (𝓝[<] (1 : ℝ)) (𝓝 b))
    (heq : ∀ t : ℝ, 0 < t → t < 1 →
      L t = ∑' k : ℕ, ENNReal.ofReal (a k * t ^ (2 * k))) :
    b = ∑' k : ℕ, ENNReal.ofReal (a k) := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), 0 < t :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  apply le_antisymm
  · apply le_of_tendsto hlim
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht1
    rw [heq t ht ht1]
    apply ENNReal.tsum_le_tsum
    intro k
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_right (ha k) (pow_le_one₀ ht.le (show t ≤ 1 from ht1.le))
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro S
    have hs : Tendsto (fun t : ℝ => ∑ k ∈ S, ENNReal.ofReal (a k * t ^ (2 * k)))
        (𝓝[<] (1 : ℝ)) (𝓝 (∑ k ∈ S, ENNReal.ofReal (a k))) := by
      have hc : Continuous (fun t : ℝ => ∑ k ∈ S, ENNReal.ofReal (a k * t ^ (2 * k))) :=
        continuous_finset_sum S (fun k _ =>
          ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow (2 * k))))
      simpa only [one_pow, mul_one] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto hs hlim
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht1
    rw [heq t ht ht1]
    exact ENNReal.sum_le_tsum S

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro hscale hlevel hpar q hq hd hcv g hg0 hga hg H hHa hH
  obtain ⟨hlim, hlev⟩ := hscale q hq hd
  have hmean (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
      Erdos114.lemniscateLength (q.scaleRoots (t : ℂ)) =
        ENNReal.ofReal (2 * Real.pi *
          Real.circleAverage (fun z => ‖g z - z * deriv g z‖) 0 t) := by
    have hs := hlev t⁻¹ (inv_pos.mpr ht)
    simp only [Complex.ofReal_inv, inv_inv] at hs
    rw [hs, hlevel q hq hd hcv g hg0 hga hg t⁻¹ ((one_lt_inv₀ ht).mpr ht1), inv_inv,
      ← ENNReal.ofReal_mul ht.le]
    congr 1
    field_simp
  apply series_boundary
    (fun k => 2 * Real.pi * ‖iteratedDeriv k H 0 / ((Nat.factorial k) : ℂ)‖ ^ 2)
    (fun k => by positivity) (fun t : ℝ => Erdos114.lemniscateLength (q.scaleRoots (t : ℂ)))
    (Erdos114.lemniscateLength q) hlim
  intro t ht ht1
  rw [hmean t ht ht1]
  have hs := (hpar (fun z => g z - z * deriv g z) H 1 t ht ht1 hHa hH).mul_left (2 * Real.pi)
  have he : (∑' k : ℕ, ENNReal.ofReal
      (2 * Real.pi * (‖iteratedDeriv k H 0 / ((Nat.factorial k) : ℂ)‖ ^ 2 * t ^ (2 * k)))) =
      ENNReal.ofReal (2 * Real.pi *
        Real.circleAverage (fun z => ‖g z - z * deriv g z‖) 0 t) := by
    rw [← hs.tsum_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable).symm
  simpa only [mul_assoc] using he.symm

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
