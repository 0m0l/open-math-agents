import OMAStatements.S_mo_384909

open OMA.S_mo_384909
open Matrix
open scoped ComplexOrder

namespace OMA.P_mo_384909

lemma j_sq (n : ℕ) : J n * J n = -1 := by
  calc
    J n * J n = fromBlocks (-1) 0 0 (-1) := by
      simp [OMA.S_mo_384909.J, fromBlocks_multiply]
    _ = -1 := by
      ext i j
      cases i <;> cases j <;> simp [fromBlocks, Matrix.one_apply]

lemma det_ne_zero_of_add_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (c : ℝ) (hc : c ≠ 0)
    (hA : A + Aᴴ = c • (1 : Matrix ι ι ℂ)) : A.det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, hz⟩ := exists_mulVec_eq_zero_iff.mpr hd
  have hs : star v ᵥ* Aᴴ = 0 := by
    rw [← star_mulVec, hz, star_zero]
  have hq : star v ⬝ᵥ (Aᴴ *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, hs, zero_dotProduct]
  have hzero : star v ⬝ᵥ ((A + Aᴴ) *ᵥ v) = 0 := by
    rw [add_mulVec, hz, zero_add, hq]
  rw [hA, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_zero] at hzero
  exact hv (dotProduct_star_self_eq_zero.mp (hzero.resolve_left hc))

end OMA.P_mo_384909

open OMA.P_mo_384909

theorem OMA.solution : type_of% @OMA.S_mo_384909.main := by
  classical
  intro n M hM hS
  have hJ : (J n).det ≠ 0 := by
    apply det_ne_zero_of_right_inverse (B := -J n)
    rw [Matrix.mul_neg, j_sq, neg_neg]
  have hMJ : Mᵀ * J n = J n * (-M) := by
    rw [Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_left hS
  let N : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    fun t => t • 1 + (1-t) • M
  have hNH (t : ℝ) : (N t)ᴴ = t • 1 + (1-t) • (-M) := by
    simp [N, hM]
  have hdet (t : ℝ) : star (N t).det = (N t).det := by
    have he : (N t)ᵀ * J n = J n * (N t)ᴴ := by
      rw [hNH]
      simp [N, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hMJ]
    have hd := congrArg Matrix.det he
    rw [det_mul, det_mul, det_transpose, det_conjTranspose, mul_comm (N t).det] at hd
    exact (mul_left_cancel₀ hJ hd).symm
  let f : ℝ → ℝ := fun t => (N t).det.re
  have hf (t : ℝ) : (f t : ℂ) = (N t).det := by
    apply Complex.conj_eq_iff_re.mp
    exact hdet t
  have hcont : Continuous f := by
    have hN : Continuous N := by
      dsimp [N]
      fun_prop
    exact Complex.continuous_re.comp hN.matrix_det
  have h0 : N 0 = M := by simp [N]
  have h1 : f 1 = 1 := by simp [f, N]
  have hne (t : ℝ) (ht : 0 < t) : f t ≠ 0 := by
    intro hfzero
    have hd : (N t).det = 0 := by
      rw [← hf t, hfzero, Complex.ofReal_zero]
    have hsum : N t + (N t)ᴴ = (t+t) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := by
      rw [hNH, add_smul]
      dsimp [N]
      rw [smul_neg]
      abel
    exact det_ne_zero_of_add_conjTranspose (N t) (t+t) (by linarith) hsum hd
  have hpos : 0 ≤ f 0 := by
    by_contra! hn
    have hm : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
      rw [h1]
      exact ⟨hn.le, zero_le_one⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hcont.continuousOn hm
    have htp : 0 < t := by
      by_contra! ht'
      have : t = 0 := le_antisymm ht' ht.1
      subst t
      linarith
    exact hne t htp he
  exact ⟨f 0, hpos, by simpa [h0] using (hf 0).symm⟩
