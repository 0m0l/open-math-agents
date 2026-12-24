import OMAReductions.R_mo_324112_R1
import Mathlib
open OMA.S_mo_324112 MeasureTheory Filter Topology

theorem OMA.solution : OMA.R_mo_324112_R1.H1 := by
  intro d n _ hn P
  have : NeZero n := ⟨by omega⟩
  have := P.prob
  have le w x i : lowerEnvelope P w x ≤ dist x (P.site i) ^ 2 - w i :=
    ciInf_le (Finite.bddBelow_range _) i
  have half w v x : lowerEnvelope P w x - ‖w - v‖ ≤ lowerEnvelope P v x := le_ciInf fun i => by
    have := (abs_le.1 (norm_le_pi_norm (w - v) i)).1
    have := le w x i
    simp at *
    linarith
  have lip w v x : ‖lowerEnvelope P w x - lowerEnvelope P v x‖ ≤ ‖w - v‖ := by
    have := half w v x
    have := half v w x
    rw [norm_sub_rev] at this
    exact abs_le.2 (by constructor <;> linarith)
  have I w v : Integrable (fun x => lowerEnvelope P w x - lowerEnvelope P v x) P.μ :=
    .of_bound (by unfold lowerEnvelope; fun_prop) _ (.of_forall (lip w v))
  have C : Continuous (dual P) := by
    refine .add (by fun_prop) (LipschitzWith.of_dist_le_mul (K := 1) fun w v => ?_).continuous
    rw [dist_eq_norm, ← integral_sub (I ..) (I ..)]
    simpa [dist_eq_norm] using norm_integral_le_of_norm_le_const (.of_forall (lip w v)) (μ := P.μ)
  have S u b : dual P (fun i => u i - b) = dual P u := by
    have h x : lowerEnvelope P (fun i => u i - b) x = lowerEnvelope P u x + b := by
      simp only [lowerEnvelope, ← sub_add, ciInf_add (Finite.bddBelow_range _)]
    simp only [dual, h, add_sub_right_comm]
    rw [integral_add (I ..) (integrable_const _)]
    simp [mul_sub, ← Finset.sum_mul, P.total]
  have B k (v : W n) x : ‖min (dist x (P.site k) ^ 2 / ‖v‖) 1‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact min_le_right ..
  have J k (v : W n) : Integrable (fun x => min (dist x (P.site k) ^ 2 / ‖v‖) 1) P.μ :=
    .of_bound (by fun_prop) 1 (.of_forall (B k v))
  have T k := tendsto_integral_filter_of_dominated_convergence (l := comap norm atTop) (f := 0) (fun _ => 1)
    (.of_forall fun v => (J k v).1) (.of_forall fun v => .of_forall (B k v))
    (integrable_const _) (.of_forall fun x => by
      simpa [-comap_norm_atTop] using (tendsto_const_nhds.div_atTop tendsto_comap).min (tendsto_const_nhds (x := (1 : ℝ))))
  simp [-comap_norm_atTop] at T
  obtain ⟨b, h⟩ := eventually_atTop.1 (eventually_comap.1 (eventually_all.2 fun k => eventually_all.2 fun j =>
    (T k).eventually_le_const (P.positive j)))
  obtain ⟨w, _, best⟩ := ((isCompact_closedBall 0 b).insert 0).exists_isMaxOn ⟨0, by simp⟩ C.continuousOn
  refine ⟨w, fun u => ?_⟩
  obtain ⟨k, hk⟩ := Finite.exists_max u
  obtain ⟨j, hj⟩ := Finite.exists_min u
  rw [← S u (u k)]
  set v := fun i => u i - u k with hv
  by_cases hK : v ∈ insert 0 (Metric.closedBall 0 b)
  · exact best hK
  refine le_trans ?_ (best (.inl rfl))
  have nv : ‖v‖ ≤ - v j := (pi_norm_le_iff_of_nonempty _).2 fun i => abs_le.2 (by simp [hv]; grind)
  simp at hK
  have p := norm_pos_iff.2 hK.1
  have q : ∫ x, lowerEnvelope P v x - lowerEnvelope P 0 x ∂P.μ ≤ _ := integral_mono (I v 0) ((J k v).const_mul ‖v‖) fun x => by
    have := le v x k
    have := lip v 0 x
    have : 0 ≤ lowerEnvelope P 0 x := le_ciInf fun i => by simp
    simp [mul_min_of_nonneg, p.ne', mul_div_cancel₀, abs_le] at *
    grind
  rw [integral_const_mul] at q
  have r := Finset.single_le_sum (f := fun i => -(P.α i * v i)) (fun i _ => by have := P.positive i; have := hk i; simp [hv]; nlinarith) (Finset.mem_univ j)
  have z : dual P 0 = 0 := by simp [dual]
  simp only [Finset.sum_neg_distrib] at r
  rw [z, dual]
  nlinarith [mul_le_mul_of_nonneg_left (h _ hK.2.le v rfl k j) p.le, mul_le_mul_of_nonneg_left nv (P.positive j).le]
