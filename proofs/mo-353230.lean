import OMAStatements.S_mo_353230

open Matrix OMA.S_mo_353230

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353230.main) := by
  intro h
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1/2, 1/2; 1/2, 0, 1/2; 1/2, 1/2, 0]
  let S : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1/2, 1/2; -1/2, 0, 1/2; -1/2, -1/2, 0]
  have hA : A.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hS : Sᵀ = -S := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S] <;> norm_num
  have hev : IsRealEigenvalue A 1 := by
    refine ⟨![1, 1, 1], ?_, ?_⟩
    · intro h0; have := congrFun h0 0; simp at this
    · ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hmax : ∀ ν' : ℝ, IsRealEigenvalue A ν' → ν' ≤ 1 := by
    rintro ν' ⟨v, hv0, hv⟩
    have e0 := congrFun hv 0
    have e1 := congrFun hv 1
    have e2 := congrFun hv 2
    simp [A, mulVec, dotProduct, Fin.sum_univ_three] at e0 e1 e2
    by_contra hlt
    push Not at hlt
    apply hv0
    have key : (ν' - 1) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ 0 := by
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 0 - v 2)]
    have hs : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 0 := by
      by_contra hc; push Not at hc; nlinarith
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    ext i; fin_cases i <;> simp [h0, h1, h2]
  have hnorm : specNorm S ≤ 9/10 := by
    unfold specNorm
    refine ContinuousLinearMap.opNorm_le_bound _ (by try norm_num) (fun x => ?_)
    have hx := EuclideanSpace.real_norm_sq_eq x
    have hy := EuclideanSpace.real_norm_sq_eq (toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) S x)
    simp only [Fin.sum_univ_three] at hx hy
    have k : ∀ i, (toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) S x) i = (S *ᵥ (WithLp.ofLp x)) i := by
      intro i; rw [← Matrix.ofLp_toEuclideanCLM]
    have c0 : (S *ᵥ (WithLp.ofLp x)) 0 = (x 1 + x 2) / 2 := by
      simp [S, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    have c1 : (S *ᵥ (WithLp.ofLp x)) 1 = (x 2 - x 0) / 2 := by
      simp [S, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    have c2 : (S *ᵥ (WithLp.ofLp x)) 2 = (- x 0 - x 1) / 2 := by
      simp [S, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    rw [k, k, k, c0, c1, c2] at hy
    have hn := norm_nonneg x
    have hn2 := norm_nonneg (toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) S x)
    have : ‖toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) S x‖ ^ 2 ≤ (9/10 * ‖x‖) ^ 2 := by
      rw [mul_pow, hy, hx]
      nlinarith [sq_nonneg (x 0 - x 1 + x 2), sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 0 - x 2),
        sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 0 + x 2)]
    nlinarith
  obtain ⟨μ, ⟨v, hv0, hv⟩, -, hle⟩ := h 3 A S 1 hA hS hev hmax
  have hM : (A + S).map Complex.ofReal = !![0, 1, 1; 0, 0, 1; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, S] <;> norm_num
  rw [hM] at hv
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  have e2 := congrFun hv 2
  simp [mulVec, dotProduct, Fin.sum_univ_three] at e0 e1 e2
  have hμ : μ = 0 := by
    by_contra hμ
    apply hv0
    have h2 : v 2 = 0 := by simpa [hμ] using e2
    have h1 : v 1 = 0 := by simpa [h2, hμ] using e1
    have h0 : v 0 = 0 := by simpa [h1, h2, hμ] using e0
    ext i; fin_cases i <;> simp [h0, h1, h2]
  subst hμ
  simp at hle
  linarith
