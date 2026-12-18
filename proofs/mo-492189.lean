import OMAStatements.S_mo_492189
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

open MeasureTheory ProbabilityTheory GromovHausdorff Metric Set
open OMA.S_mo_492189
open scoped ENNReal

private theorem arcCoordinate_dist (g : CylinderMetric) (t : ℝ) (x y : UnitAddCircle) :
    dist (g.arcCoordinate t x) (g.arcCoordinate t y) = g.radius t * dist x y := by
  simp only [dist_eq_norm, ← map_sub]
  generalize x - y = z
  obtain ⟨u⟩ := z
  change ‖g.arcCoordinate t (u : UnitAddCircle)‖ = g.radius t * ‖(u : UnitAddCircle)‖
  rw [CylinderMetric.arcCoordinate, AddCircle.equivAddCircle_apply_mk, inv_one, one_mul,
    mul_comm u]
  have hnorm (q : ℝ) (hq : g.radius t * 1 = q) :
      ‖((g.radius t * u : ℝ) : AddCircle q)‖ = |g.radius t| * ‖(u : UnitAddCircle)‖ := by
    subst q
    exact AddCircle.norm_coe_mul 1 u (g.radius t)
  rw [hnorm _ (mul_one _), abs_of_pos (g.radius_pos t)]

private theorem circle_distance_le (r : ℝ) (hr : 0 < r) (x y : AddCircle r) :
    dist x y ≤ r / 2 := by
  simpa [dist_eq_norm, abs_of_pos hr] using
    (AddCircle.norm_le_half_period r (x := x - y) hr.ne')

private theorem circle_gh_lower (a b : ℝ) [Fact (0 < a)] [Fact (0 < b)] :
    (b - a) / 4 ≤ ghDist (AddCircle a) (AddCircle b) := by
  obtain ⟨f, h, hf, hh, heq⟩ := ghDist_eq_hausdorffDist (AddCircle a) (AddCircle b)
  by_contra! hlt
  rw [heq] at hlt
  have hfin : hausdorffEDist (range f) (range h) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty _) (range_nonempty _)
      (isCompact_range hf.continuous).isBounded (isCompact_range hh.continuous).isBounded
  let x : AddCircle b := ((b / 2 : ℝ) : AddCircle b)
  obtain ⟨z₀, ⟨y₀, rfl⟩, h₀⟩ :=
    exists_dist_lt_of_hausdorffDist_lt' (mem_range_self (0 : AddCircle b)) hlt hfin
  obtain ⟨z₁, ⟨y₁, rfl⟩, h₁⟩ :=
    exists_dist_lt_of_hausdorffDist_lt' (mem_range_self x) hlt hfin
  have hend : dist (h x) (h 0) = b / 2 := by
    simp [hh.dist_eq, dist_zero_right, x, abs_of_pos (Fact.out : 0 < b)]
  have hy : dist (f y₁) (f y₀) ≤ a / 2 := by
    rw [hf.dist_eq]
    exact circle_distance_le a Fact.out _ _
  have htri₁ := dist_triangle (h x) (f y₁) (h 0)
  have htri₂ := dist_triangle (f y₁) (f y₀) (h 0)
  rw [dist_comm (f y₁) (h x)] at h₁
  linarith

/-- A Gaussian time marginal keeps the total ambient volume equal to one at every rate. -/
private def exampleMetric (k : ℝ) : CylinderMetric where
  lapse t := gaussianPDFReal 0 1 t / Real.exp (k * t)
  radius t := Real.exp (k * t)
  lapse_pos t := div_pos (gaussianPDFReal_pos 0 1 t one_ne_zero) (Real.exp_pos _)
  radius_pos t := Real.exp_pos _
  lapse_smooth := by
    have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gaussianPDFReal 0 1) := by
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, div_eq_mul_inv]
      fun_prop
    exact h.div (by fun_prop) (fun _ ↦ (Real.exp_pos _).ne')
  radius_smooth := by fun_prop

private theorem example_volume (k : ℝ) :
    (exampleMetric k).volumeMeasure =
      (gaussianReal 0 1).prod (volume : Measure UnitAddCircle) := by
  rw [CylinderMetric.volumeMeasure, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  congr 2
  funext t
  simp [exampleMetric, gaussianPDF, (Real.exp_pos (k * t)).ne']

private theorem example_variation (k : ℝ) (hk : 0 < k) :
    (exampleMetric k).variation = fun _ ↦ 2 * k := by
  funext z
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (k * t)) (Real.exp (k * z.1) * k) z.1 := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id z.1).const_mul k).exp
  change |deriv ((fun t : ℝ ↦ Real.exp (k * t)) ^ 2) z.1| / Real.exp (k * z.1) ^ 2 = 2 * k
  rw [(hd.pow 2).deriv, abs_of_nonneg (by positivity)]
  field_simp [ne_of_gt (Real.exp_pos (k * z.1))]
  ring

private theorem distortion_bound {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (e : X ≃ Y) (δ : ℝ)
    (he : ∀ x y, |dist x y - dist (e x) (e y)| ≤ δ) : ghDist X Y ≤ δ / 2 := by
  suffices h : ghDist X Y ≤ 0 + δ / 2 + 0 by simpa using h
  apply ghDist_le_of_approx_subsets (s := (univ : Set X)) (fun x ↦ e x.val)
  · exact fun x ↦ ⟨x, mem_univ _, by simp⟩
  · exact fun y ↦ ⟨⟨e.symm y, mem_univ _⟩, by simp⟩
  · exact fun x y ↦ he x.val y.val

theorem OMA.solution : type_of% @OMA.S_mo_492189.main := by
  refine ⟨arcCoordinate_dist, ?_, fun _ _ _ _ _ _ _ _ ↦ distortion_bound⟩
  intro p C hp hC
  have hp₀ : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  let k : ℝ := 1 / (16 * C)
  have hk : 0 < k := by dsimp [k]; positivity
  let t : ℝ := Real.log 2 / k
  have ht : 0 < t := div_pos (Real.log_pos (by norm_num)) hk
  refine ⟨exampleMetric k, 0, t, ht, ?_⟩
  rw [example_variation k hk, example_volume]
  let ν := (gaussianReal 0 1).prod (volume : Measure UnitAddCircle)
  have hν : ν univ = 1 := by
    dsimp only [ν]
    rw [← univ_prod_univ, Measure.prod_prod]
    simp [AddCircle.measure_univ]
  let : IsProbabilityMeasure ν := ⟨hν⟩
  change MemLp (fun _ ↦ 2 * k) p ν ∧ C * lpNorm (fun _ ↦ 2 * k) p ν <
    (exampleMetric k).leafDist 0 t
  refine ⟨memLp_const _, ?_⟩
  have hlp : lpNorm (fun _ ↦ 2 * k) p ν = 2 * k := by
    have hnonneg : 0 ≤ 2 * k := mul_nonneg (by norm_num) hk.le
    rw [lpNorm_const hp₀ (IsProbabilityMeasure.ne_zero ν), Measure.real, hν,
      ENNReal.toReal_one, Real.one_rpow, mul_one, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hr₀ : (exampleMetric k).radius 0 = 1 := by simp [exampleMetric]
  have hkt : k * t = Real.log 2 := by
    dsimp [t]
    field_simp [hk.ne']
  have hr₁ : (exampleMetric k).radius t = 2 := by
    dsimp [exampleMetric]
    rw [hkt, Real.exp_log (by norm_num)]
  have hgh : (1 : ℝ) / 4 ≤ (exampleMetric k).leafDist 0 t := by
    let : Fact (0 < (exampleMetric k).radius 0) := ⟨(exampleMetric k).radius_pos 0⟩
    let : Fact (0 < (exampleMetric k).radius t) := ⟨(exampleMetric k).radius_pos t⟩
    calc
      (1 : ℝ) / 4 = ((exampleMetric k).radius t - (exampleMetric k).radius 0) / 4 := by
        rw [hr₀, hr₁]; norm_num
      _ ≤ _ := circle_gh_lower _ _
  rw [hlp]
  refine lt_of_lt_of_le ?_ hgh
  dsimp [k]
  have hmul : C * (2 * (1 / (16 * C))) = (1 : ℝ) / 8 := by
    field_simp [hC.ne']
    ring
  rw [hmul]
  norm_num
