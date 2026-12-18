import OMAStatements.S_mo_473972

open OMA.S_mo_473972
open MeasureTheory
open scoped Matrix ContDiff

namespace OMA.P_mo_473972

def mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]

def sol (x : Plane) : ℝ := 20 * x 0 + x 0 ^ 3 - 6 * x 0 * x 1 ^ 2

@[simp] theorem g0 (x : Plane) : grad sol x 0 = 20 + 3 * x 0 ^ 2 - 6 * x 1 ^ 2 := by
  unfold grad partialDeriv sol
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  norm_num
  simp (disch := fun_prop) [deriv_add, deriv_sub, deriv_mul, deriv_pow,
    deriv_const_mul_field, deriv_mul_const_field, deriv_const_add_id]
  <;> ring

@[simp] theorem g1 (x : Plane) : grad sol x 1 = -12 * x 0 * x 1 := by
  unfold grad partialDeriv sol
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  norm_num
  simp (disch := fun_prop) [deriv_add, deriv_sub, deriv_mul, deriv_pow,
    deriv_const_mul_field, deriv_mul_const_field, deriv_const_add_id]
  <;> ring

theorem flux0 (x : Plane) : (mat *ᵥ grad sol x) 0 = 2 * (20 + 3 * x 0 ^ 2 - 6 * x 1 ^ 2) := by
  simp [mat, Matrix.mulVec_diagonal]

theorem flux1 (x : Plane) : (mat *ᵥ grad sol x) 1 = -12 * x 0 * x 1 := by
  simp [mat, Matrix.mulVec_diagonal]

theorem d0 (x : Plane) :
    partialDeriv (fun y => (mat *ᵥ grad sol y) 0) 0 x = 12 * x 0 := by
  unfold partialDeriv
  simp only [flux0, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  norm_num
  simp (disch := fun_prop) [deriv_add, deriv_sub, deriv_mul, deriv_pow,
    deriv_const_mul_field, deriv_mul_const_field, deriv_const_add_id]
  <;> ring

theorem d1 (x : Plane) :
    partialDeriv (fun y => (mat *ᵥ grad sol y) 1) 1 x = -12 * x 0 := by
  unfold partialDeriv
  simp only [flux1, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  norm_num

theorem coords (i : Fin 2) : ContDiff ℝ ∞ (fun x : Plane => x i) :=
  (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 => ℝ) i).contDiff

abbrev Sph := Metric.sphere (0 : Plane) 1

def posfun (x : Sph) : ℝ :=
  24 * (x.1 0)^2 * (x.1 1)^2 * (20 + 3 * (x.1 0)^2 - 12 * (x.1 1)^2)

theorem sphere_sq (x : Sph) : (x.1 0)^2 + (x.1 1)^2 = 1 := by
  have h : ‖x.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.2
  have hh := EuclideanSpace.real_norm_sq_eq x.1
  rw [h, Fin.sum_univ_two] at hh
  linarith

theorem pf_nonneg (x : Sph) : 0 ≤ posfun x := by
  unfold posfun
  have h := sphere_sq x
  apply mul_nonneg
  · positivity
  · nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]

theorem pf_pos : 0 < ∫ x : Sph, posfun x ∂(volume : Measure Plane).toSphere := by
  let z : Plane := WithLp.toLp 2 ![(3/5 : ℝ), 4/5]
  have hz : z ∈ Metric.sphere (0 : Plane) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have h := EuclideanSpace.real_norm_sq_eq z
    simp [Fin.sum_univ_two, z] at h
    norm_num at h
    change ‖z‖ = 1 ∨ ‖z‖ = -1 at h
    rcases h with h | h
    · exact h
    · linarith [norm_nonneg z]
  have hc (i : Fin 2) : Continuous (fun x : Sph => x.1 i) :=
    (coords i).continuous.comp continuous_subtype_val
  have hcont : Continuous posfun := by unfold posfun; fun_prop
  apply integral_pos_of_integrable_nonneg_nonzero (μ := (volume : Measure Plane).toSphere)
    (x := ⟨z, hz⟩) hcont
  · exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact pf_nonneg
  · norm_num [posfun, z]

end OMA.P_mo_473972

open OMA.P_mo_473972

theorem OMA.solution : type_of% @OMA.S_mo_473972.main := by
  refine ⟨mat, sol, Matrix.isSymm_diagonal _, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [mat, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0)]
  · intro x
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [mat, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 1)]
  · unfold sol
    have h0 := coords 0
    have h1 := coords 1
    fun_prop
  · intro x
    rw [Fin.sum_univ_two, d0, d1]
    ring
  · simp only [Fin.sum_univ_two, flux0, flux1, g0, g1]
    have heq : (fun x : Sph => (2 * (20 + 3 * x.1 0 ^ 2 - 6 * x.1 1 ^ 2) * x.1 0 +
        -12 * x.1 0 * x.1 1 * x.1 1) *
        ((2 * (20 + 3 * x.1 0 ^ 2 - 6 * x.1 1 ^ 2) -
        2 * (20 + 3 * x.1 0 ^ 2 - 6 * x.1 1 ^ 2)) * x.1 0 +
        (2 * (-12 * x.1 0 * x.1 1) - -12 * x.1 0 * x.1 1) * x.1 1)) =
        (fun x : Sph => -posfun x) := by
      funext x
      unfold posfun
      ring
    rw [heq, integral_neg]
    exact neg_lt_zero.mpr pf_pos
