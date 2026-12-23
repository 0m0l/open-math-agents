import OMAStatements.S_mo_492189

open OMA.S_mo_492189
open MeasureTheory GromovHausdorff ProbabilityTheory Metric Set
open scoped ENNReal

namespace OMA.P_mo_492189

lemma scaling (g : CylinderMetric) (t : ℝ) (x y : UnitAddCircle) :
    dist (g.arcCoordinate t x) (g.arcCoordinate t y) = g.radius t * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  generalize x - y = z
  obtain ⟨z⟩ := z
  change ‖g.arcCoordinate t (z : AddCircle (1 : ℝ))‖ = g.radius t * ‖(z : AddCircle (1 : ℝ))‖
  rw [CylinderMetric.arcCoordinate, AddCircle.equivAddCircle_apply_mk]
  simp only [inv_one, one_mul]
  rw [AddCircle.norm_eq' _ (g.radius_pos t)]
  rw [AddCircle.norm_eq' _ (by norm_num : (0 : ℝ) < 1)]
  simp [mul_comm z (g.radius t), inv_mul_cancel_left₀ (g.radius_pos t).ne']

lemma circlebound (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    letI : Fact (0 < a) := ⟨ha⟩
    letI : Fact (0 < b) := ⟨hb⟩
    b / 2 ≤ a / 2 + 2 * (ghDist (AddCircle a) (AddCircle b) + 1) := by
  letI : Fact (0 < a) := ⟨ha⟩
  letI : Fact (0 < b) := ⟨hb⟩
  obtain ⟨F, G, hF, hG, hGH⟩ := ghDist_eq_hausdorffDist (AddCircle a) (AddCircle b)
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (range_nonempty F) (range_nonempty G)
    (isCompact_range hF.continuous).isBounded (isCompact_range hG.continuous).isBounded
  have hlt : hausdorffDist (range F) (range G) <
      ghDist (AddCircle a) (AddCircle b) + 1 := by rw [← hGH]; linarith
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_dist_lt_of_hausdorffDist_lt'
    (mem_range_self (0 : AddCircle b)) hlt hfin
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := exists_dist_lt_of_hausdorffDist_lt'
    (mem_range_self ((b / 2 : ℝ) : AddCircle b)) hlt hfin
  have huv : dist (F u) (F v) ≤ a / 2 := by
    rw [hF.dist_eq, dist_eq_norm]
    simpa [abs_of_pos ha] using (AddCircle.norm_le_half_period a ha.ne' (x := u - v))
  have hb' : dist (G ((b / 2 : ℝ) : AddCircle b)) (G 0) = b / 2 := by
    rw [hG.dist_eq, dist_zero_right, AddCircle.norm_half_period_eq, abs_of_pos hb]
  have ht := dist_triangle4 (G ((b / 2 : ℝ) : AddCircle b)) (F v) (F u) (G 0)
  rw [dist_comm (G _) (F v), dist_comm (F v) (F u), hb'] at ht
  linarith

noncomputable def metric : CylinderMetric where
  radius := Real.exp
  lapse := fun t => gaussianPDFReal 0 1 t / Real.exp t
  radius_pos := Real.exp_pos
  lapse_pos := fun t => div_pos (gaussianPDFReal_pos 0 1 t one_ne_zero) (Real.exp_pos t)
  radius_smooth := Real.contDiff_exp
  lapse_smooth := by
    unfold gaussianPDFReal
    apply ContDiff.div
    · fun_prop
    · exact Real.contDiff_exp
    · exact fun x => (Real.exp_pos x).ne'

lemma vol_eq : metric.volumeMeasure = (gaussianReal 0 1).prod (volume : Measure UnitAddCircle) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, CylinderMetric.volumeMeasure]
  congr 2
  ext t
  simp [metric, gaussianPDF_def, (Real.exp_pos t).ne']

lemma var_eq : metric.variation = fun _ => (2 : ℝ) := by
  funext z
  unfold CylinderMetric.variation
  change |deriv (fun t : ℝ => Real.exp t ^ 2) z.1| / Real.exp z.1 ^ 2 = 2
  rw [deriv_fun_pow (Real.differentiableAt_exp) 2, Real.deriv_exp]
  have h := Real.exp_pos z.1
  rw [abs_of_nonneg (by positivity)]
  field_simp
  ring

lemma counter (p : ℝ≥0∞) (C : ℝ) :
    ∃ (g : CylinderMetric) (s t : ℝ), s < t ∧
      MemLp g.variation p g.volumeMeasure ∧
      C * lpNorm g.variation p g.volumeMeasure < g.leafDist s t := by
  let L := C * lpNorm metric.variation p metric.volumeMeasure
  let t := 8 * |L| + 10
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨metric, 0, t, ht, ?_, ?_⟩
  · rw [vol_eq, var_eq]
    exact memLp_const 2
  · have hb := circlebound (Real.exp 0) (Real.exp t) (Real.exp_pos 0) (Real.exp_pos t)
    change Real.exp t / 2 ≤ Real.exp 0 / 2 + 2 * (metric.leafDist 0 t + 1) at hb
    have hezero : Real.exp 0 = 1 := Real.exp_zero
    have he : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    change L < metric.leafDist 0 t
    dsimp [t] at he
    linarith [le_abs_self L]

end OMA.P_mo_492189

open OMA.P_mo_492189

theorem OMA.solution : type_of% @OMA.S_mo_492189.main := by
  refine ⟨scaling, ?_, ?_⟩
  · intro p C _ _
    exact counter p C
  · intro X Y _ _ _ _ _ _ e δ h
    have H := ghDist_le_of_approx_subsets (s := (Set.univ : Set X))
      (fun x => e x.1) (ε₁ := 0) (ε₂ := δ) (ε₃ := 0)
      (fun x => ⟨x, mem_univ x, by simp⟩)
      (fun y => ⟨⟨e.symm y, mem_univ _⟩, by simp⟩)
      (fun x y => h x.1 y.1)
    simpa only [zero_add, add_zero] using H
