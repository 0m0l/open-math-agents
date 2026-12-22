import OMAReductions.R_oeis_a076823_R1

open OMA.S_oeis_a076823 Complex
open scoped InnerProductSpace ComplexConjugate

theorem OMA.solution : OMA.R_oeis_a076823_R1.H1 := by
  intro R M hM
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R)
  let A := I • L
  have herm : (I • T R).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    by_cases h : i = j
    · simp [T,h]
    · simp [T,h,Ne.symm h]
      rw [← neg_sub (i.val:ℂ) (j.val:ℂ), inv_neg, mul_neg,neg_neg]
  have adj : IsSelfAdjoint A := by
    have e : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (I • T R) = A := map_smul _ _ _
    rw [← e]
    exact (Matrix.isHermitian_iff_isSelfAdjoint.mp herm).map _
  have norm : normT R = ‖A‖ := by simp [A,L,normT,norm_smul]
  rw [norm]
  have equal (x : EuclideanSpace ℂ (Fin R)) : A.rayleighQuotient x =
      (⟪x, Complex.I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R) x)⟫_ℂ).re / ‖x‖^2 := by
    unfold ContinuousLinearMap.rayleighQuotient
    rw [ContinuousLinearMap.reApplyInnerSelf_apply,inner_re_symm]
    rfl
  constructor
  · intro hn x
    by_cases hx : x = 0
    · simp [hx]
    have := (A.rayleighQuotient_le_norm x).trans hn
    rw [equal,abs_div,abs_sq] at this
    exact (div_le_iff₀ (by positivity)).mp this
  · intro h
    rw [A.norm_eq_iSup_rayleighQuotient adj.isSymmetric]
    apply ciSup_le
    intro x
    by_cases hx : x = 0
    · simpa [hx] using hM
    rw [equal,abs_div,abs_sq]
    exact (div_le_iff₀ (by positivity)).mpr (h x)
