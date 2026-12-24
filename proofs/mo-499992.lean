import OMAStatements.S_mo_499992
import Mathlib
open OMA.S_mo_499992 in
theorem OMA.solution : type_of% @OMA.S_mo_499992.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g E _ _ ι Φ _ hinj hc hne
    refine ⟨?_, fun x => funext fun i => hc i x, ?_⟩
    · rintro (i|i) (j|j) h
      · exact congrArg _ (hinj h)
      · exact absurd h (hne i j)
      · exact absurd h.symm (hne j i)
      · refine congrArg _ (hinj ?_)
        ext x
        have := DFunLike.congr_fun h x
        exact (starRingEnd ℂ).injective this
    · intro hg x y h
      exact (Φ ⟨0, hg⟩).toRingHom.injective (congrFun h ⟨0, hg⟩)
  · intro g k M₁ M₂ τI τJ f h h1 h2 e1 e2 e3
    refine ⟨fun hh => ⟨?_, ?_⟩, fun hf => ?_⟩
    · rw [e2]; exact mul_ne_zero (pow_ne_zero _ h1) hh
    · rw [e1, e2, mul_div_mul_left _ _ (pow_ne_zero _ h1)]
    · rw [e1, e3, div_pow, mul_div_mul_comm]
  · intro ι S a b q
    have hs : ∀ (σ : ℂ ≃+* ℂ) (c : ι → ℚ), σ (qEval S c q) = qEval S c (fun T ↦ σ (q T)) := by
      intro σ c
      simp [qEval, map_sum]
    refine ⟨fun σ => ⟨hs σ a, fun _ => by rw [map_div₀, hs, hs]⟩, fun hq => ?_⟩
    have ha : ∀ c : ι → ℚ, IsAlgebraic ℚ (qEval S c q) := by
      intro c
      rw [← mem_algebraicClosure_iff]
      exact sum_mem fun T hT => mul_mem ((algebraicClosure ℚ ℂ).algebraMap_mem (c T))
        (mem_algebraicClosure_iff.mpr (hq T hT))
    refine ⟨ha a, fun _ => ?_⟩
    rw [div_eq_mul_inv]
    exact (ha a).mul (ha b).inv
  · intro k f S1 τ0
    have a : blkA S1 = 0 := rfl
    have b : blkB S1 = -1 := rfl
    have c : blkC S1 = 1 := rfl
    have d : blkD S1 = 0 := rfl
    have hJ : siegelJ S1 τ0 = Complex.I := by
      unfold siegelJ
      rw [c, d, Matrix.one_mul, add_zero, Matrix.det_fin_one]
    have hA : siegelAct S1 τ0 = τ0 := by
      unfold siegelAct
      rw [a, b, c, d, Matrix.one_mul, add_zero, Matrix.zero_mul, zero_add]
      have hi : τ0⁻¹ = -τ0 := by
        apply Matrix.inv_eq_right_inv
        ext i j
        fin_cases i; fin_cases j
        simp [τ0, Matrix.mul_apply]
        change (∑ _x : Fin 1, Complex.I * -Complex.I) = 1
        simp
      rw [hi, neg_mul_neg, Matrix.one_mul]
    refine ⟨hA, hJ, fun hk h => ?_⟩
    rw [hA, hJ] at h
    by_contra hf
    have h1 : Complex.I ^ k = 1 := mul_right_cancel₀ hf (by rw [one_mul]; exact h.symm)
    exact hk ((Complex.isPrimitiveRoot_I).dvd_of_pow_eq_one k h1)
