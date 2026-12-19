import OMAStatements.S_mo_407148

open Filter
open scoped Topology

namespace OMA.Mo407148

open S_mo_407148

noncomputable section

private def position (t : ℝ) : Fin 2 → ℝ := ![Real.cos t, Real.sin t]

private def velocity (t : ℝ) : Fin 2 → ℝ := ![-Real.sin t, Real.cos t]

/-- In the rotating orthonormal frame `(position t, velocity t)`, the stiffness matrix
has diagonal entries `2` and off-diagonal entries `-1`. -/
private def stiffness (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => (if i = j then 2 else 0) -
    (position t i * velocity t j + velocity t i * position t j)

private theorem stiffness_smooth (i j : Fin 2) :
    ContDiff ℝ 1 (fun t => stiffness t i j) := by
  fin_cases i <;> fin_cases j <;> simp [stiffness, position, velocity] <;> fun_prop

private theorem stiffness_bounds : UniformlyPosDef 1 3 stiffness := by
  refine ⟨by norm_num, by norm_num, fun t _ => ⟨?_, ?_⟩⟩
  · ext i j
    simp only [Matrix.transpose_apply, stiffness, eq_comm (a := j) (b := i)]
    ring
  · intro v
    let a := Real.cos t * v 0 + Real.sin t * v 1
    let b := -Real.sin t * v 0 + Real.cos t * v 1
    have hnorm : a ^ 2 + b ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      dsimp [a, b]
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq t
    have hform : quadForm (stiffness t) v = 2 * (v 0 ^ 2 + v 1 ^ 2) - 2 * a * b := by
      simp [quadForm, Fin.sum_univ_two, stiffness, position, velocity, a, b]
      ring
    rw [Fin.sum_univ_two, hform, ← hnorm]
    constructor
    · nlinarith [sq_nonneg (a - b)]
    · nlinarith [sq_nonneg (a + b)]

private theorem stiffness_mul_position (t : ℝ) (i : Fin 2) :
    (∑ j : Fin 2, stiffness t i j * position t j) = 2 * position t i - velocity t i := by
  fin_cases i <;> simp [Fin.sum_univ_two, stiffness, position, velocity]
  · linear_combination Real.sin t * Real.sin_sq_add_cos_sq t
  · linear_combination -Real.cos t * Real.sin_sq_add_cos_sq t

private theorem rotating_solution : IsLTVSolution (1 / 2) stiffness position velocity := by
  intro t _ i
  have hacc :
      -(1 / 2 : ℝ) * (∑ j : Fin 2, stiffness t i j * position t j) -
        (1 / 2 : ℝ) * velocity t i = -position t i := by
    rw [stiffness_mul_position]
    ring
  rw [hacc]
  fin_cases i
  · exact ⟨Real.hasDerivAt_cos t, (Real.hasDerivAt_sin t).neg⟩
  · exact ⟨Real.hasDerivAt_sin t, Real.hasDerivAt_cos t⟩

private theorem position_not_tendsto_zero : ¬ Tendsto position atTop (𝓝 0) := by
  intro h
  have hc : Tendsto Real.cos atTop (𝓝 0) := tendsto_pi_nhds.mp h 0
  have hs : Tendsto Real.sin atTop (𝓝 0) := tendsto_pi_nhds.mp h 1
  have hzero : Tendsto (fun t : ℝ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.cos_sq_add_sin_sq, zero_pow (by decide : 2 ≠ 0), add_zero] using
      (hc.pow 2).add (hs.pow 2)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)

end

end OMA.Mo407148

open OMA.Mo407148 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407148.main) := by
  intro h
  exact position_not_tendsto_zero
    (h 2 (by decide) (1 / 2) 1 3 (by norm_num) stiffness stiffness_smooth stiffness_bounds
      position velocity rotating_solution).1
