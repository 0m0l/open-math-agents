import OMAStatements.S_arxiv_2403_03158
import Mathlib

private lemma nzseg {x : ℝ} (hx : x ∈ Set.uIcc (1:ℝ) 2) : x ≠ 0 := by
  rw [Set.uIcc_of_le (by norm_num)] at hx
  linarith [hx.1]

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03158.main := by
  intro a ha _
  let u := fun r : ℝ => r ^ a - 1
  let v := fun r : ℝ => a * r ^ (a - 1)
  let w := fun r : ℝ => a * (a - 1) * r ^ (a - 2)
  let t := fun r : ℝ => a * (a - 1) * (a - 2) * r ^ (a - 3)
  let d := fun r : ℝ => 2 - r
  let F := fun r : ℝ => u r ^ 2 + 2 * u r * v r * d r + (v r ^ 2 + u r * w r) * d r ^ 2
  let g := fun r : ℝ => (3 * v r * w r - (1 - r ^ a) * t r) * d r ^ 2
  have hd : ∀ x ∈ Set.uIcc (1:ℝ) 2, HasDerivAt F (g x) x := by
    intro x hx
    have hn := nzseg hx
    have hu : HasDerivAt u (v x) x := by
      simpa [u, v] using (Real.hasDerivAt_rpow_const (p := a) (Or.inl hn)).sub_const 1
    have hv : HasDerivAt v (w x) x := by
      apply ((Real.hasDerivAt_rpow_const (p := a-1) (Or.inl hn)).const_mul a).congr_deriv
      dsimp [w]; ring_nf
    have hw : HasDerivAt w (t x) x := by
      apply ((Real.hasDerivAt_rpow_const (p := a-2) (Or.inl hn)).const_mul (a*(a-1))).congr_deriv
      dsimp [t]; ring_nf
    have hh : HasDerivAt d (-1) x := by simpa [d] using (hasDerivAt_id x).const_sub (2:ℝ)
    apply (((hu.pow 2).add ((((hu.const_mul 2).mul hv).mul hh))).add (((hv.pow 2).add (hu.mul hw)).mul (hh.pow 2))).congr_deriv
    dsimp [g,u]; ring
  have hc : ContinuousOn g (Set.uIcc (1:ℝ) 2) := by
    intro x hx
    have hn := nzseg hx
    have h0 : ContinuousAt (fun r : ℝ => r ^ a) x :=
      Real.continuousAt_rpow_const x a (Or.inl hn)
    have h1 : ContinuousAt (fun r : ℝ => r ^ (a - 1)) x :=
      Real.continuousAt_rpow_const x (a - 1) (Or.inl hn)
    have h2 : ContinuousAt (fun r : ℝ => r ^ (a - 2)) x :=
      Real.continuousAt_rpow_const x (a - 2) (Or.inl hn)
    have h3 : ContinuousAt (fun r : ℝ => r ^ (a - 3)) x :=
      Real.continuousAt_rpow_const x (a - 3) (Or.inl hn)
    dsimp [g, v, w, t, d]
    fun_prop
  have hi : IntervalIntegrable g MeasureTheory.volume 1 2 := hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [F, u, v, w, d]
  nlinarith [sq_pos_of_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) ha))]
