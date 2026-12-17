import OMAStatements.S_mo_416934

open Filter Set
open scoped Topology
open OMA.S_mo_416934

namespace OMA.ShrinkingSphere

private theorem one_add_deriv (r : ℝ) : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
  simpa using (hasDerivAt_id r).const_add (1 : ℝ)

private theorem log_radial_deriv (t r : ℝ) (ht : t < 1) (hr : -1 < r) :
    HasDerivAt (fun s : ℝ => Real.log (radial t s)) (-2 / (1 + r)) r := by
  have hd : 1 + r ≠ 0 := by linarith
  have hc : 2 * (1 - t) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (ne_of_gt (sub_pos.mpr ht))
  have hradial : radial t r ≠ 0 := div_ne_zero hc (pow_ne_zero 2 hd)
  have hden := (one_add_deriv r).pow 2
  have hquot := (hasDerivAt_const r (2 * (1 - t))).div hden (pow_ne_zero 2 hd)
  have h := hquot.log hradial
  change HasDerivAt (fun s : ℝ => Real.log (radial t s)) _ r at h
  convert h using 1
  simp [radial]
  field_simp [hd, ne_of_gt (sub_pos.mpr ht)]
  <;> ring

private theorem ricci_eq (t : ℝ) (ht : t < 1) (z : ℂ) :
    ricciCoefficient t z = 2 / (1 + Complex.normSq z) ^ 2 := by
  let r := Complex.normSq z
  have hr : -1 < r := by
    have := Complex.normSq_nonneg z
    dsimp [r]
    linarith
  have hd : 1 + r ≠ 0 := by linarith
  have heq : (fun x : ℝ => x * deriv (fun s : ℝ => Real.log (radial t s)) x)
      =ᶠ[𝓝 r] (fun x : ℝ => (-2 : ℝ) * x / (1 + x)) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [(log_radial_deriv t x ht hx).deriv]
    ring
  change -deriv (fun x : ℝ => x * deriv (fun s : ℝ => Real.log (radial t s)) x) r =
    2 / (1 + r) ^ 2
  rw [heq.deriv_eq]
  have h := ((hasDerivAt_id r).const_mul (-2 : ℝ)).div (one_add_deriv r) hd
  change HasDerivAt (fun x : ℝ => (-2 : ℝ) * x / (1 + x)) _ r at h
  rw [h.deriv]
  simp
  <;> ring

private theorem chart_inversion (t : ℝ) (z : ℂ) (hz : z ≠ 0) :
    metricCoefficient t z⁻¹ * Complex.normSq (-(z ^ 2)⁻¹) = metricCoefficient t z := by
  have h : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  simp only [metricCoefficient, radial, Complex.normSq_neg, Complex.normSq_inv, map_pow]
  have hh : 1 + (Complex.normSq z)⁻¹ ≠ 0 := by positivity
  have h' : Complex.normSq z ≠ 0 := h.ne'
  have h'' : 1 + Complex.normSq z ≠ 0 := by positivity
  field_simp
  <;> ring

private theorem metric_positive (t : ℝ) (ht : t < 1) (z : ℂ) :
    0 < metricCoefficient t z := by
  unfold metricCoefficient radial
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr ht))
    (pow_pos (by have := Complex.normSq_nonneg z; linarith) 2)

private theorem flow_deriv (t : ℝ) (ht : t < 1) (z : ℂ) :
    HasDerivAt (fun s : ℝ => metricCoefficient s z) (-ricciCoefficient t z) t := by
  rw [ricci_eq t ht z]
  have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul (2 : ℝ)).div_const
    ((1 + Complex.normSq z) ^ 2)
  change HasDerivAt (fun s : ℝ => metricCoefficient s z) _ t at h
  convert h using 1 <;> norm_num [neg_div]

private theorem frames_not_compact : ¬ IsCompact unitFramesAtOrigin := by
  intro hc
  obtain ⟨B, hB⟩ := (hc.image Complex.continuous_normSq).bddAbove
  let q : ℝ := max B 1 + 1
  have hq : 1 < q := by dsimp [q]; linarith [le_max_right B (1 : ℝ)]
  have hBq : B < q := by dsimp [q]; linarith [le_max_left B (1 : ℝ)]
  let t := 1 - 1 / (2 * q)
  have ht₀ : 0 ≤ t := by
    dsimp [t]
    have ht : 1 / (2 * q) ≤ (1 : ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * q)).mpr
      linarith
    linarith
  have ht₁ : t < 1 := by
    dsimp [t]
    have ht : 0 < 1 / (2 * q) := by positivity
    linarith
  let v : ℂ := (Real.sqrt q : ℝ)
  have hv : Complex.normSq v = q := by
    change Complex.normSq ((Real.sqrt q : ℝ) : ℂ) = q
    rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by linarith)]
  have hmem : v ∈ unitFramesAtOrigin := by
    refine ⟨t, ht₀, ht₁, ?_⟩
    simp only [metricCoefficient, radial, map_zero, add_zero, one_pow, div_one, hv, t]
    have hne : q ≠ 0 := by linarith
    field_simp
    <;> ring
  exact (not_le_of_gt hBq) (hB ⟨v, hmem, hv⟩)

theorem main_proof : type_of% @OMA.S_mo_416934.main := by
  exact ⟨inferInstance, fun _ hz => hasDerivAt_inv hz, chart_inversion,
    fun t _ ht => metric_positive t ht, fun t _ ht => flow_deriv t ht, frames_not_compact⟩

end OMA.ShrinkingSphere

theorem OMA.solution : type_of% @OMA.S_mo_416934.main := OMA.ShrinkingSphere.main_proof
