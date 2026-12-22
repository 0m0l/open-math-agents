import OMAStatements.S_mo_440755

open OMA.S_mo_440755

theorem OMA.solution : type_of% @OMA.S_mo_440755.main := by
  intro r Δ a₂ hΔ ha
  rw [ha]
  have hd1 : ∀ t : ℝ, t ≠ 0 → HasDerivAt Δ
      (∑ p ∈ r.support, ((-1 : ℝ) ^ p.1 * r p) * ((p.2 : ℝ) * t ^ (p.2 - 1))) t := by
    intro t ht
    have h : HasDerivAt (fun y : ℝ => ∑ p ∈ r.support, ((-1 : ℝ) ^ p.1 * r p) * y ^ p.2)
        (∑ p ∈ r.support, ((-1 : ℝ) ^ p.1 * r p) * ((p.2 : ℝ) * t ^ (p.2 - 1))) t :=
      HasDerivAt.fun_sum (fun p _ => (hasDerivAt_zpow p.2 t (Or.inl ht)).const_mul _)
    apply h.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ht] with y hy
    exact hΔ y hy
  have heq : deriv Δ =ᶠ[nhds (1:ℝ)] fun t : ℝ =>
      ∑ p ∈ r.support, ((-1 : ℝ) ^ p.1 * r p) * ((p.2 : ℝ) * t ^ (p.2 - 1)) := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0)] with y hy
    exact (hd1 y hy).deriv
  rw [heq.deriv_eq]
  have h2 : HasDerivAt (fun t : ℝ =>
      ∑ p ∈ r.support, ((-1 : ℝ) ^ p.1 * r p) * ((p.2 : ℝ) * t ^ (p.2 - 1)))
      (∑ p ∈ r.support, ((-1 : ℝ) ^ p.1 * r p) *
        ((p.2 : ℝ) * (((p.2 - 1 : ℤ) : ℝ) * (1:ℝ) ^ (p.2 - 1 - 1)))) 1 :=
    HasDerivAt.fun_sum (fun p _ =>
      ((hasDerivAt_zpow (p.2 - 1) (1:ℝ) (Or.inl one_ne_zero)).const_mul _).const_mul _)
  rw [h2.deriv]
  apply Finset.sum_congr rfl
  intro p _
  simp only [one_zpow, mul_one]
  push_cast
  ring
