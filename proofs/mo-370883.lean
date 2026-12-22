import OMAStatements.S_mo_370883
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370883.main := by
  let f : (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    { toFun := fun p => !![0, p.1, p.2; p.1, 0, 0; p.2, 0, 0]
      map_add' := by
        intro p q
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      map_smul' := by
        intro c p
        ext i j
        fin_cases i <;> fin_cases j <;> simp }
  have hf : ∀ p : ℝ × ℝ, f p = !![0, p.1, p.2; p.1, 0, 0; p.2, 0, 0] := fun p => rfl
  have hinj : Function.Injective f := by
    intro p q h
    rw [hf, hf] at h
    have h1 := congrFun (congrFun h 0) 1
    have h2 := congrFun (congrFun h 0) 2
    simp at h1 h2
    exact Prod.ext h1 h2
  refine ⟨LinearMap.range f, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj]
    simp
  · rintro A ⟨p, rfl⟩
    rw [hf]
    refine ⟨Matrix.IsSymm.ext fun i j => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> rfl
    · simp [Matrix.trace_fin_three]
  · rintro A ⟨⟨s, t⟩, rfl⟩ hA
    have hst : 0 < s ^ 2 + t ^ 2 := by
      by_contra hle
      have hs : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
      have ht : t = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
      apply hA
      subst hs ht
      exact map_zero f
    have hr : 0 < Real.sqrt (s ^ 2 + t ^ 2) := Real.sqrt_pos.2 hst
    have hr2 : Real.sqrt (s ^ 2 + t ^ 2) ^ 2 = s ^ 2 + t ^ 2 := Real.sq_sqrt hst.le
    refine ⟨-Real.sqrt (s ^ 2 + t ^ 2), 0, Real.sqrt (s ^ 2 + t ^ 2), by linarith, hr, ?_⟩
    have key : Polynomial.C s * Polynomial.C s + Polynomial.C t * Polynomial.C t =
        Polynomial.C (Real.sqrt (s ^ 2 + t ^ 2)) * Polynomial.C (Real.sqrt (s ^ 2 + t ^ 2)) := by
      have e : s * s + t * t = Real.sqrt (s ^ 2 + t ^ 2) * Real.sqrt (s ^ 2 + t ^ 2) := by
        nlinarith [hr2]
      rw [← map_mul, ← map_mul, ← map_add, e, map_mul]
    rw [hf, Matrix.charpoly, Matrix.det_fin_three]
    simp
    linear_combination (-Polynomial.X) * key
