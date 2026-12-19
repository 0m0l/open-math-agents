import OMAStatements.S_mo_455753
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455753.main) := by
  intro h
  let f : ℝ → ℝ := fun x => -x ^ 4
  have hd : ∀ x, HasDerivAt f (-(4 * x ^ 3)) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
    exact h1.neg
  have hdf : deriv f = fun x => -(4 * x ^ 3) := funext fun x => (hd x).deriv
  have hd2 : ∀ x, HasDerivAt (fun x : ℝ => -(4 * x ^ 3)) (-(4 * (3 * x ^ 2))) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    exact (h1.const_mul 4).neg
  have hmin := h f (by fun_prop) (by rw [hdf]; simp) (by rw [hdf, (hd2 0).deriv]; simp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmin
  have hx : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have := hball hx
  simp only [f] at this
  have hpos : 0 < (ε / 2) ^ 4 := by positivity
  linarith [show (0 : ℝ) ^ 4 = 0 by norm_num]
