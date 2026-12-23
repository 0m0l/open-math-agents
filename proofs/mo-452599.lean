import OMAStatements.S_mo_452599

theorem OMA.solution : type_of% @OMA.S_mo_452599.main := by
  intro n U V
  refine ⟨?_, ?_, ?_⟩
  · simp only [Submonoid.coe_mul, Matrix.trace_mul_cycle (V : Matrix (Fin n) (Fin n) ℂ)]
    have hV : (V⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 * V.1 = 1 := V.2.1
    rw [hV, Matrix.one_mul]
  · change Matrix.trace (star (U : Matrix (Fin n) (Fin n) ℂ)) = _
    exact Matrix.trace_conjTranspose (U : Matrix (Fin n) (Fin n) ℂ)
  · rw [Matrix.trace]
    change ‖∑ i : Fin n, (U : Matrix (Fin n) (Fin n) ℂ) i i‖ ≤ (n : ℝ)
    calc ‖∑ i : Fin n, (U : Matrix (Fin n) (Fin n) ℂ) i i‖
        ≤ ∑ i : Fin n, ‖(U : Matrix (Fin n) (Fin n) ℂ) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hU : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
            U.2.1
          have hdiag := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i i).re) hU
          simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq,
            Complex.one_re] at hdiag
          rw [show (∑ x : Fin n, star ((U : Matrix (Fin n) (Fin n) ℂ) x i) *
              (U : Matrix (Fin n) (Fin n) ℂ) x i).re =
              ∑ x : Fin n, (star ((U : Matrix (Fin n) (Fin n) ℂ) x i) *
                (U : Matrix (Fin n) (Fin n) ℂ) x i).re from
              map_sum Complex.reAddGroupHom _ _] at hdiag
          have hterm : ∀ j : Fin n,
              (star ((U : Matrix (Fin n) (Fin n) ℂ) j i) *
                (U : Matrix (Fin n) (Fin n) ℂ) j i).re =
              ‖(U : Matrix (Fin n) (Fin n) ℂ) j i‖ ^ 2 := by
            intro j
            rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
            simp [Complex.star_def, Complex.mul_re]
          simp_rw [hterm] at hdiag
          have hle : ‖(U : Matrix (Fin n) (Fin n) ℂ) i i‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
            rw [one_pow, ← hdiag]
            exact Finset.single_le_sum
              (f := fun j : Fin n => ‖(U : Matrix (Fin n) (Fin n) ℂ) j i‖ ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ i)
          exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hle
      _ = (n : ℝ) := by simp
