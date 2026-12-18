import OMAStatements.S_mo_480500
import Mathlib.Tactic.Linarith

open OMA.S_mo_480500

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_unitDir (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  have hsq : ‖unitDir θ‖ ^ 2 = 1 := by
    rw [norm_sq_fin2]
    simp only [unitDir, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (unitDir θ)]

private lemma proj_unitDir (θ : ℝ) : proj θ (unitDir θ) = 1 := by
  simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, unitDir, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Real.cos_sq_add_sin_sq θ
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_480500.main := by
  intro θ
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨t • unitDir θ, ?_⟩
    rw [map_smul, proj_unitDir, smul_eq_mul, mul_one]
  · intro x y
    have hdiff : proj θ x - proj θ y = (x - y) 0 * Real.cos θ + (x - y) 1 * Real.sin θ := by
      rw [← map_sub]
      rfl
    have hcs : ((x - y) 0 * Real.cos θ + (x - y) 1 * Real.sin θ) ^ 2 ≤
        ((x - y) 0 ^ 2 + (x - y) 1 ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
      nlinarith [sq_nonneg ((x - y) 0 * Real.sin θ - (x - y) 1 * Real.cos θ)]
    rw [Real.cos_sq_add_sin_sq, mul_one, ← norm_sq_fin2, ← hdiff] at hcs
    have habs : |proj θ x - proj θ y| ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rwa [sq_abs]
    nlinarith [abs_nonneg (proj θ x - proj θ y), norm_nonneg (x - y)]
  · intro x y t ht
    rw [← map_sub, ht, map_smul, proj_unitDir, smul_eq_mul, mul_one, norm_smul,
      Real.norm_eq_abs, norm_unitDir, mul_one]
