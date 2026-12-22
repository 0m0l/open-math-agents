import OMAStatements.S_mo_230963
import Mathlib
open OMA.S_mo_230963 in
theorem OMA.solution : type_of% @OMA.S_mo_230963.main := by
  intro lam L α hlam hL hα
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hss : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  have hsh : 0 < Real.sinh (Real.sqrt lam * L / 2) := Real.sinh_pos_iff.2 (by positivity)
  set s := Real.sqrt lam with hs
  set K := α / (s * Real.sinh (s * L / 2)) with hK
  have hK0 : 0 < K := by positivity
  have hu : u lam L α = fun x => K * Real.cosh (s * (x - L / 2)) := rfl
  have hd1 : ∀ x, HasDerivAt (u lam L α)
      (K * (Real.sinh (s * (x - L / 2)) * (s * 1))) x := by
    intro x
    rw [hu]
    exact ((((hasDerivAt_id' x).sub_const (L / 2)).const_mul s).cosh).const_mul K
  have hderiv : deriv (u lam L α) = fun x => K * (Real.sinh (s * (x - L / 2)) * (s * 1)) :=
    funext fun x => (hd1 x).deriv
  have hd2 : ∀ x, HasDerivAt (fun x => K * (Real.sinh (s * (x - L / 2)) * (s * 1)))
      (K * (Real.cosh (s * (x - L / 2)) * (s * 1) * (s * 1))) x := by
    intro x
    exact (((((hasDerivAt_id' x).sub_const (L / 2)).const_mul s).sinh).mul_const
      (s * 1)).const_mul K
  have e0 : s * (0 - L / 2) = -(s * L / 2) := by ring
  have eL : s * (L - L / 2) = s * L / 2 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hderiv, (hd2 x).deriv, hu]
    simp only
    rw [← hss]; ring
  · rw [hderiv]
    simp only
    rw [e0, Real.sinh_neg, hK]
    field_simp
  · rw [hderiv]
    simp only
    rw [eL, hK]
    field_simp
  · intro x hx
    rw [hu]
    simp only
    apply mul_le_mul_of_nonneg_left _ hK0.le
    rw [Real.cosh_le_cosh, e0, abs_neg, abs_mul, abs_of_pos hs0, abs_of_pos (by positivity : 0 < s * L / 2)]
    have : |x - L / 2| ≤ L / 2 := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    nlinarith
  · rw [hu]
    simp only
    rw [e0, Real.cosh_neg, hK]
    field_simp
  · show 1 < u 1 1 1 0
    unfold u
    rw [Real.sqrt_one]
    have h1 : 0 < Real.sinh (1 * 1 / 2) := Real.sinh_pos_iff.2 (by norm_num)
    have h2 : Real.sinh (1 * 1 / 2) < Real.cosh (1 * 1 / 2) := Real.sinh_lt_cosh _
    rw [show (1 : ℝ) * (0 - 1 / 2) = -(1 * 1 / 2) by ring, Real.cosh_neg, one_mul, one_div,
      ← div_eq_inv_mul, one_lt_div h1]
    exact h2
  · intro lam' α' hl' ha' M
    have hs' : 0 < Real.sqrt lam' := Real.sqrt_pos.2 hl'
    set s' := Real.sqrt lam'
    set ε := α' / (s' * (|M| + 1)) with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 Real.continuous_sinh.continuousAt ε hε0
    refine ⟨δ / s', by positivity, ?_⟩
    have ht : s' * (δ / s') / 2 = δ / 2 := by field_simp
    rw [ht]
    have hpos : 0 < Real.sinh (δ / 2) := Real.sinh_pos_iff.2 (by positivity)
    have hlt : Real.sinh (δ / 2) < ε := by
      have := hδε (x := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
      rw [Real.dist_eq, Real.sinh_zero, sub_zero, abs_of_pos hpos] at this
      exact this
    have hc : 1 ≤ Real.cosh (δ / 2) := Real.one_le_cosh _
    have hM : M < |M| + 1 := by linarith [le_abs_self M]
    have hkey : |M| + 1 < α' / s' * (1 / Real.sinh (δ / 2)) := by
      have : |M| + 1 = α' / s' * (1 / ε) := by rw [hε]; field_simp
      rw [this]
      apply mul_lt_mul_of_pos_left _ (by positivity)
      exact one_div_lt_one_div_of_lt hpos hlt
    have hmono : α' / s' * (1 / Real.sinh (δ / 2)) ≤
        α' / s' * (Real.cosh (δ / 2) / Real.sinh (δ / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_right hc hpos.le
    linarith
