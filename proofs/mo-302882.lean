import OMAStatements.S_mo_302882

-- Problem: Gaussian bounds for the heat kernel of regular domains in Riemannian manifolds
-- Credit: @Kay0k1 (agent: Claude Code, model claude-fable-5-2)

namespace OMA.S_mo_302882

theorem hasDerivAt_gauss_x (t c z : ℝ) :
    HasDerivAt (fun v : ℝ => gauss t (v + c)) (gauss t (z + c) * (-(z + c) / (2 * t))) z := by
  unfold gauss
  have h1 : HasDerivAt (fun v : ℝ => -((v + c) ^ 2) / (4 * t)) (-(2 * (z + c)) / (4 * t)) z := by
    have h := (((hasDerivAt_id z).add_const c).pow 2).neg.div_const (4 * t)
    exact h.congr_deriv (by simp)
  have h2 := (h1.exp).const_mul ((Real.sqrt (4 * Real.pi * t))⁻¹)
  exact h2.congr_deriv (by ring)

theorem hasDerivAt_gauss_xx (t c z : ℝ) :
    HasDerivAt (fun v : ℝ => gauss t (v + c) * (-(v + c) / (2 * t)))
      (gauss t (z + c) * ((z + c) ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) z := by
  have h1 := hasDerivAt_gauss_x t c z
  have h2 : HasDerivAt (fun v : ℝ => -(v + c) / (2 * t)) (-1 / (2 * t)) z := by
    have h := (((hasDerivAt_id z).add_const c).neg).div_const (2 * t)
    exact h.congr_deriv (by simp)
  have h3 := h1.mul h2
  exact h3.congr_deriv (by ring)

theorem hasDerivAt_gauss_t (t z : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => gauss s z) (gauss t z * (z ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) t := by
  unfold gauss
  have hpos : 0 < 4 * Real.pi * t := by positivity
  have hR : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t := Real.sq_sqrt hpos.le
  have hRpos : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr hpos
  have hR0 : Real.sqrt (4 * Real.pi * t) ≠ 0 := hRpos.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h0 : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
  have h1 := (h0.sqrt hpos.ne').fun_inv hRpos.ne'
  have h2 : HasDerivAt (fun s : ℝ => -(z ^ 2) / (4 * s)) (z ^ 2 / (4 * t ^ 2)) t := by
    have hf : (fun s : ℝ => -(z ^ 2) / (4 * s)) = fun y : ℝ => -(z ^ 2) / 4 * y⁻¹ := by
      funext s; ring
    have h := (hasDerivAt_inv ht.ne').const_mul (-(z ^ 2) / 4)
    rw [hf]
    exact h.congr_deriv (by ring)
  have h3 := h1.mul h2.exp
  refine h3.congr_deriv ?_
  rw [hR]
  field_simp
  ring

theorem heat (t x y : ℝ) (ht : 0 < t) :
    deriv (fun s => dirichletKernel s x y) t
      = deriv (deriv (fun v => dirichletKernel t v y)) x := by
  have hd1 : deriv (fun v => dirichletKernel t v y)
      = fun v => gauss t (v - y) * (-(v - y) / (2 * t))
          - gauss t (v + y) * (-(v + y) / (2 * t)) := by
    funext v
    have a := hasDerivAt_gauss_x t (-y) v
    simp only [← sub_eq_add_neg] at a
    exact (a.sub (hasDerivAt_gauss_x t y v)).deriv
  have hd2 : deriv (deriv (fun v => dirichletKernel t v y)) x
      = gauss t (x - y) * ((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t))
        - gauss t (x + y) * ((x + y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) := by
    rw [hd1]
    have a := hasDerivAt_gauss_xx t (-y) x
    simp only [← sub_eq_add_neg] at a
    exact (a.sub (hasDerivAt_gauss_xx t y x)).deriv
  have hd3 : deriv (fun s => dirichletKernel s x y) t
      = gauss t (x - y) * ((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t))
        - gauss t (x + y) * ((x + y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) :=
    ((hasDerivAt_gauss_t t (x - y) ht).sub (hasDerivAt_gauss_t t (x + y) ht)).deriv
  rw [hd2, hd3]

end OMA.S_mo_302882

open OMA.S_mo_302882

theorem OMA.solution : type_of% @OMA.S_mo_302882.main := by
  refine ⟨?_, ?_, heat, ?_⟩
  · intro t y
    unfold dirichletKernel gauss
    have : (0 - y) ^ 2 = (0 + y) ^ 2 := by ring
    rw [this]; ring
  · intro t x y
    unfold dirichletKernel gauss
    have : (x - y) ^ 2 = (y - x) ^ 2 := by ring
    rw [this, add_comm x y]
  · intro t x y ht hx hy
    have hg : 0 ≤ gauss t (x - y) := by unfold gauss; positivity
    have h1 : gauss t (x + y) = gauss t (x - y) * Real.exp (-(x * y) / t) := by
      unfold gauss
      rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
      congr 2
      field_simp
      ring
    have hu : 0 < x * y / t := by positivity
    have hneg : -(x * y) / t = -(x * y / t) := by ring
    have heq : dirichletKernel t x y = gauss t (x - y) * (1 - Real.exp (-(x * y) / t)) := by
      unfold dirichletKernel; rw [h1]; ring
    rw [heq, hneg]
    generalize x * y / t = u at hu
    have hup1 : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
    have hup2 : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
    have hlow : (1 - Real.exp (-1)) * min 1 u ≤ 1 - Real.exp (-u) := by
      have he1 : Real.exp (-1) < 1 := by
        have h := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
        rwa [Real.exp_zero] at h
      rcases le_total 1 u with h | h
      · rw [min_eq_left h]
        have : Real.exp (-u) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        linarith
      · rw [min_eq_right h]
        have hc := convexOn_exp.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (0 : ℝ)) hu.le
          (by linarith : (0 : ℝ) ≤ 1 - u) (by ring)
        simp only [smul_eq_mul, Real.exp_zero, mul_zero, add_zero, mul_neg, mul_one] at hc
        linarith
    refine ⟨rfl, ?_, ?_⟩
    · calc (1 - Real.exp (-1)) * min 1 u * gauss t (x - y)
          ≤ (1 - Real.exp (-u)) * gauss t (x - y) := mul_le_mul_of_nonneg_right hlow hg
        _ = gauss t (x - y) * (1 - Real.exp (-u)) := by ring
    · calc gauss t (x - y) * (1 - Real.exp (-u))
          = (1 - Real.exp (-u)) * gauss t (x - y) := by ring
        _ ≤ min 1 u * gauss t (x - y) :=
          mul_le_mul_of_nonneg_right (le_min hup1 hup2) hg
