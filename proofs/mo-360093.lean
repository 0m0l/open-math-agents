import OMAStatements.S_mo_360093
import Mathlib

-- Problem: mo-360093
-- Upstream: https://mathoverflow.net/questions/360093
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_360093

open OMA.S_mo_360093

noncomputable def curve (s t : ℝ) : ℝ × ℝ := (t, t * t + s * t)

lemma velocity (s : ℝ) : deriv (curve s) = fun t => (1, t + t + s) := by
  funext t
  have h := hasDerivAt_id' t
  unfold curve
  simpa using (h.prodMk ((h.mul h).add (h.const_mul s))).deriv

lemma acceleration (s : ℝ) : deriv (deriv (curve s)) = fun _ => (0, 2) := by
  rw [velocity]
  funext t
  have h := hasDerivAt_id' t
  simpa [one_add_one_eq_two] using
    ((hasDerivAt_const t (1 : ℝ)).prodMk ((h.add h).add_const s)).deriv

lemma regular (s : ℝ) : Regular (curve s) := by
  intro t
  simp [velocity]

lemma curvature (s : ℝ) : curvatureSq (curve s) 0 = 4 / (1 + s ^ 2) ^ 3 := by
  unfold curvatureSq
  rw [acceleration, velocity]
  norm_num

end OMA.Aux_mo_360093

open OMA.S_mo_360093 OMA.Aux_mo_360093

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360093.main) := by
  intro claim
  let J : ℝ → ℝ × ℝ := fun t => (0, t)
  have hj : deriv J = fun _ => (0, 1) := by
    funext t
    exact ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id' t)).deriv
  have hv (s : ℝ) : variation (curve 0) J s = curve s := by
    funext t
    simp [variation, curve, J]
  obtain ⟨ε, he, H⟩ := claim (curve 0) J (by unfold curve; fun_prop)
    (by unfold J; fun_prop) (regular 0) ⟨0, by simp [acceleration]⟩
    (by intro t; rw [hj]; simp)
  have hp : 0 < ε / 2 := half_pos he
  specialize H (ε / 2) (by rw [abs_of_pos hp]; exact half_lt_self he)
  rw [hv] at H
  specialize H (regular _) 0
  rw [curvature, curvature] at H
  norm_num at H
  have hpow : 1 < (1 + (ε / 2) ^ 2) ^ 3 :=
    one_lt_pow₀ (by simp [sq_pos_of_pos hp]) (by decide)
  have hd : 0 < (1 + (ε / 2) ^ 2) ^ 3 := by positivity
  linarith [(div_eq_iff hd.ne').mp H]
