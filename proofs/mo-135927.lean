import OMAStatements.S_mo_135927
import Mathlib
open MeasureTheory OMA.S_mo_135927 Filter
open scoped Topology ENNReal
private abbrev E := Space 1
private noncomputable def v (t : ℝ) : E := EuclideanSpace.single 0 t
private lemma approxP (n : ℕ) : ∃ p q : ℤ, (2*(p:ℝ)+1) - Real.sqrt 2 * (2*(q:ℝ)+1) = (1-Real.sqrt 2)*(3-2*Real.sqrt 2)^n := by
  induction n with
  | zero => exact ⟨0,0,by simp⟩
  | succ n ih =>
    obtain ⟨p,q,h⟩ := ih
    refine ⟨3*p+4*q+3,2*p+3*q+2, ?_⟩
    rw [pow_succ, ← mul_assoc, ← h]
    push_cast
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), congrArg (fun z : ℝ => z*(q:ℝ)) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]
private noncomputable def m (a : ℝ) : Measure E := (4:ℝ≥0∞)⁻¹ • (Measure.dirac (v 1) + Measure.dirac (-v 1) + Measure.dirac (v a) + Measure.dirac (-v a))
private instance (a : ℝ) : IsProbabilityMeasure (m a) := ⟨by
  simp only [m,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply_of_mem,Set.mem_univ, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
private lemma reflm (a : ℝ) : Measure.map (fun x : E => -x) (m a) = m a := by
  simp [m, Measure.map_smul, Measure.map_add, measurable_neg, Measure.map_dirac, add_comm, add_assoc, add_left_comm]
private lemma oddCos (p : ℤ) (z : ℝ) : Real.cos ((2*(p:ℝ)+1)*Real.pi + z) = -Real.cos z := by
  rw [show (2*(p:ℝ)+1)*Real.pi + z = (z+Real.pi)+p*(2*Real.pi) by ring, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
private lemma lowerB (b : ℝ) (h : ∀ t : ℝ, b ≤ (Real.cos (2*Real.pi*t)+Real.cos (2*Real.pi*t*Real.sqrt 2))/2) : b ≤ -1 := by
  let e := fun n : ℕ => (1-Real.sqrt 2)*(3-2*Real.sqrt 2)^n
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_const_nhds (x := 1-Real.sqrt 2)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by nlinarith [Real.sqrt_nonneg 2] : 0 ≤ 3-2*Real.sqrt 2) (by nlinarith [Real.sqrt_nonneg 2] : 3-2*Real.sqrt 2 < 1))
  have hc := Real.continuous_cos.continuousAt.tendsto.comp ((tendsto_const_nhds (x := -Real.pi)).mul he)
  apply le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := b)) (show Tendsto (fun n => (-1 - Real.cos (-Real.pi * e n))/2) atTop (𝓝 (-1)) by convert ((tendsto_const_nhds (x := (-1:ℝ))).sub hc).div_const 2 using 1 <;> norm_num)
  intro n
  obtain ⟨p,q,hpq⟩ := approxP n
  specialize h ((2*q+1)/2)
  rwa [show 2*Real.pi*((2*(q:ℝ)+1)/2) = (2*(q:ℝ)+1)*Real.pi+0 by ring, oddCos, Real.cos_zero, show ((2*(q:ℝ)+1)*Real.pi+0)*Real.sqrt 2 = (2*(p:ℝ)+1)*Real.pi + (-Real.pi*e n) by dsimp [e]; rw [← hpq]; ring, oddCos, ← sub_eq_add_neg] at h
private lemma calcM (a : ℝ) (x : E) : transform (m a) x = (Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 0 * a))/2 := by
  let f := fun y : E => Real.cos (2 * Real.pi * inner ℝ x y)
  have hd (y : E) : Integrable f (Measure.dirac y) := integrable_dirac (by simp)
  unfold transform m
  change (∫ y, f y ∂_) = _
  rw [integral_smul_measure, integral_add_measure (((hd _).add_measure (hd _)).add_measure (hd _)) (hd _), integral_add_measure ((hd _).add_measure (hd _)) (hd _), integral_add_measure (hd _) (hd _)]
  simp [f,v,EuclideanSpace.inner_single_right] <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135927.main) := by
  intro h
  let a := Real.sqrt 2
  let P := Metric.closedBall (0:E) 2
  have hs : m a Pᶜ = 0 := by
    have ha : |a| ≤ 2 := by dsimp [a]; rw [abs_of_nonneg (Real.sqrt_nonneg _)]; norm_num
    simp [m,P,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply', measurableSet_closedBall.compl, Metric.mem_closedBall, dist_zero_right,v,ha]
  obtain ⟨x,hx⟩ := h 1 P (isCompact_closedBall ..) (convex_closedBall ..) ⟨0, interior_mono Metric.ball_subset_closedBall (by simp [Metric.isOpen_ball.interior_eq])⟩ (by simp [P,Metric.mem_closedBall]) (m a) hs (reflm a)
  simp only [calcM] at hx
  have hb := lowerB ((Real.cos (2*Real.pi*x 0)+Real.cos (2*Real.pi*x 0*a))/2) (fun t => by simpa [v] using hx (v t))
  have hc : Real.cos (2*Real.pi*x 0) = -1 := by linarith [Real.neg_one_le_cos (2*Real.pi*x 0*a), Real.neg_one_le_cos (2*Real.pi*x 0)]
  have hd : Real.cos (2*Real.pi*x 0*a) = -1 := by linarith [Real.neg_one_le_cos (2*Real.pi*x 0*a)]
  obtain ⟨k,hk⟩ := Real.cos_eq_neg_one_iff.mp hc
  obtain ⟨j,hj⟩ := Real.cos_eq_neg_one_iff.mp hd
  apply irrational_sqrt_two
  refine ⟨((2*j+1:ℚ)/(2*k+1)), ?_⟩
  push_cast
  have hn : 2*(k:ℝ)+1 ≠ 0 := by exact_mod_cast (show 2*k+1 ≠ 0 by omega)
  apply (div_eq_iff hn).2
  apply mul_left_cancel₀ Real.pi_ne_zero
  change Real.pi * (2*(j:ℝ)+1) = Real.pi * (a*(2*(k:ℝ)+1))
  linear_combination hj - a*hk
