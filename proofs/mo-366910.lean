import OMAStatements.S_mo_366910

open OMA.S_mo_366910 intervalIntegral
open scoped BigOperators

private theorem scalar_bound (h : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (hh : ContDiff ℝ 1 h) :
    (h T - h 0)^2 ≤ T * (∫ t in (0 : ℝ)..T, deriv h t ^ 2) := by
  have hc : Continuous (deriv h) := hh.continuous_deriv_one
  let c := (h T - h 0) / T
  have hi : (∫ t in (0 : ℝ)..T, deriv h t) = h T - h 0 :=
    integral_deriv_eq_sub (fun t _ => hh.differentiable (by norm_num) t) (hc.intervalIntegrable _ _)
  have hp : 0 ≤ ∫ t in (0 : ℝ)..T, (deriv h t - c)^2 :=
    integral_nonneg hT.le (fun t _ => sq_nonneg _)
  have he : (∫ t in (0 : ℝ)..T, (deriv h t - c)^2) =
      (∫ t in (0 : ℝ)..T, deriv h t ^ 2) - (2*c)*(h T-h 0) + T*c^2 := by
    calc
      _ = ∫ t in (0 : ℝ)..T, (deriv h t ^ 2 - (2*c)*deriv h t) + c^2 := by
        apply integral_congr
        intro t _
        ring
      _ = _ := by
        rw [integral_add, integral_sub, integral_const_mul, hi, integral_const]
        · simp
        all_goals apply Continuous.intervalIntegrable <;> fun_prop
  rw [he] at hp
  have hct : T*c = h T-h 0 := by
    dsimp [c]
    field_simp [hT.ne']
  nlinarith [mul_nonneg hT.le hp, congrArg (fun a : ℝ => a*c) hct,
    congrArg (fun a : ℝ => a*(h T-h 0)) hct]

theorem OMA.solution : type_of% @OMA.S_mo_366910.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n γ T hT hγ
    constructor
    · rw [integral_finset_sum, Finset.mul_sum]
      · exact Finset.sum_le_sum fun i _ => scalar_bound _ _ hT (hγ i)
      · intro i _
        exact ((hγ i).continuous_deriv_one.pow 2).intervalIntegrable _ _
    · intro x₀ x₁
      dsimp
      have hd (i : Fin n) (t : ℝ) :
          deriv (fun τ => x₀ i + τ / T * (x₁ i - x₀ i)) t = (x₁ i - x₀ i) / T := by
        have H := ((((hasDerivAt_id t).div_const T).mul_const (x₁ i - x₀ i)).const_add (x₀ i)).deriv
        change deriv (fun τ => x₀ i + τ / T * (x₁ i - x₀ i)) t = _ at H
        rw [H]
        ring
      simp_rw [hd]
      rw [integral_const]
      simp only [sub_zero, smul_eq_mul, ← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hT.ne'] <;> ring
  · intro f t x
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [shearJac, Matrix.det_fin_three]
    · ext i
      fin_cases i <;> simp [shearFlow] <;> ring
    · ext i
      fin_cases i <;> simp [shearFlow] <;> ring
    · intro i
      fin_cases i <;> simp [shearFlow]
    · simp
  · intro x₀ x₁
    dsimp
    constructor
    · simp
    · constructor <;> simp [deriv_neg] <;> ring
  · intro A t h
    subst A
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.trace, Fin.sum_univ_three]
    · simp [Matrix.det_fin_three, Matrix.one_apply]
