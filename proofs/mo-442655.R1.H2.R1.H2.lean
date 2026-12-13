import OMAReductions.R_mo_442655_R1_H2_R1

/-!
# Proof of `mo-442655.R1.H2.R1.H2`

For any odd `n ≥ 3` and any `U, V ∈ U(n)`, set `W = Uᴴ * V ∈ U(n)`.
Since `(W.map star)ᵀ = Wᴴ = W⁻¹`, we have
`W * W.map star - 1 = W * (W.map star - (W.map star)ᵀ)`,
where `A = W.map star - (W.map star)ᵀ` is skew-symmetric (`Aᵀ = -A`).
For odd `n`, `det A = det Aᵀ = (-1)^n * det A = -det A`, hence `det A = 0` and
`det (W * W.map star - 1) = 0`. Thus there exists `v ≠ 0` with `W *ᵥ star (W *ᵥ star v) = v`.
Setting `x = I • v` when `W *ᵥ star v = v`, and `x = v - W *ᵥ star v` otherwise, yields
`x ≠ 0` with `W *ᵥ star x = -x`. By unitary invariance of the Euclidean norm,
`euclid (U *ᵥ x - V *ᵥ star x) = euclid (x - W *ᵥ star x) = 2 * euclid x`,
forcing `2 ≤ m` for every `m ∈ radii n`.
-/

namespace OMA.Proof_mo_442655_R1_H2_R1_H2

open Matrix OMA.S_mo_442655

private lemma euclid_sq {n : ℕ} (x : Fin n → ℂ) :
    euclid x ^ 2 = (star x ⬝ᵥ x).re := by
  have h1 : euclid x ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2 := by
    rw [euclid, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  rw [h1, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.conj_mul']
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private lemma euclid_unitary_mulVec {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (x : Fin n → ℂ) :
    euclid ((U : Mat n) *ᵥ x) = euclid x := by
  have hsq : euclid ((U : Mat n) *ᵥ x) ^ 2 = euclid x ^ 2 := by
    rw [euclid_sq, euclid_sq]
    have hdot : star ((U : Mat n) *ᵥ x) ⬝ᵥ ((U : Mat n) *ᵥ x) = star x ⬝ᵥ x := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      have hU : (U : Mat n)ᴴ * (U : Mat n) = 1 := (Unitary.mem_iff.mp U.2).1
      rw [hU, Matrix.vecMul_one]
    rw [hdot]
  have hnn1 : 0 ≤ euclid ((U : Mat n) *ᵥ x) := norm_nonneg _
  have hnn2 : 0 ≤ euclid x := norm_nonneg _
  nlinarith

private lemma euclid_pos_of_ne_zero {n : ℕ} {x : Fin n → ℂ} (hx : x ≠ 0) :
    0 < euclid x := by
  rw [euclid, norm_pos_iff]
  intro h0
  apply hx
  ext i
  exact congrFun (congrArg WithLp.ofLp h0) i

private lemma det_eq_zero_of_skew_odd {n : ℕ} (hodd : Odd n) (A : Mat n) (hskew : Aᵀ = -A) :
    A.det = 0 := by
  have h1 : A.det = Aᵀ.det := (Matrix.det_transpose A).symm
  rw [hskew, Matrix.det_neg, Fintype.card_fin, hodd.neg_one_pow] at h1
  have h2 : (2 : ℂ) * A.det = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma star_mulVec_star {n : ℕ} (W : Mat n) (v : Fin n → ℂ) :
    star (W *ᵥ star v) = W.map star *ᵥ v := by
  ext i
  simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.map_apply,
    star_star]

end OMA.Proof_mo_442655_R1_H2_R1_H2

open Matrix OMA.S_mo_442655 OMA.Proof_mo_442655_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_442655_R1_H2_R1.H2 := by
  intro n _ hodd m hm
  rcases hm with ⟨_, U, V, hUV⟩
  let W : Mat n := (U : Mat n)ᴴ * (V : Mat n)
  have hU1 : (U : Mat n) * (U : Mat n)ᴴ = 1 := (Unitary.mem_iff.mp U.2).2
  have hU2 : (U : Mat n)ᴴ * (U : Mat n) = 1 := (Unitary.mem_iff.mp U.2).1
  have hV1 : (V : Mat n) * (V : Mat n)ᴴ = 1 := (Unitary.mem_iff.mp V.2).2
  have hUW : (U : Mat n) * W = (V : Mat n) := by
    dsimp [W]
    rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
  have hWW : W * Wᴴ = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (V : Mat n) (V : Mat n)ᴴ, hV1, Matrix.one_mul, hU2]
  let A : Mat n := W.map star - (W.map star)ᵀ
  have hskew : Aᵀ = -A := by
    dsimp [A]
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
  have hAdet : A.det = 0 := det_eq_zero_of_skew_odd hodd A hskew
  have hconjT : (W.map star)ᵀ = Wᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hM : W * W.map star - (1 : Mat n) = W * A := by
    dsimp [A]
    rw [Matrix.mul_sub]
    change W * W.map star - 1 = W * W.map star - W * (W.map star)ᵀ
    rw [hconjT, hWW]
  have hMdet : (W * W.map star - (1 : Mat n)).det = 0 := by
    rw [hM, Matrix.det_mul, hAdet, mul_zero]
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  have hT_fix : W *ᵥ star (W *ᵥ star v) = v := by
    rw [star_mulVec_star, Matrix.mulVec_mulVec]
    have hsub : (W * W.map star) *ᵥ v - v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hv_eq
    exact sub_eq_zero.mp hsub
  let x : Fin n → ℂ := if W *ᵥ star v = v then Complex.I • v else v - W *ᵥ star v
  have hx_ne : x ≠ 0 := by
    dsimp [x]
    split_ifs with h
    · intro h0
      apply hv_ne
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      ext i
      have hi := congrFun h0 i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hI
    · exact sub_ne_zero.mpr (Ne.symm h)
  have hx_anti : W *ᵥ star x = -x := by
    dsimp [x]
    split_ifs with h
    · rw [star_smul, Complex.star_def, Complex.conj_I, Matrix.mulVec_smul, h, neg_smul]
    · rw [star_sub, Matrix.mulVec_sub, hT_fix, neg_sub]
  have hdiff : (U : Mat n) *ᵥ x - (V : Mat n) *ᵥ star x = (U : Mat n) *ᵥ ((2 : ℂ) • x) := by
    rw [← hUW, ← Matrix.mulVec_mulVec, hx_anti, Matrix.mulVec_neg, sub_neg_eq_add,
      ← Matrix.mulVec_add, two_smul]
  have hbound := hUV x
  rw [hdiff, euclid_unitary_mulVec] at hbound
  have htwo : euclid ((2 : ℂ) • x) = 2 * euclid x := by
    change ‖(2 : ℂ) • (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))‖ = 2 * euclid x
    rw [norm_smul, Complex.norm_ofNat]
    rfl
  rw [htwo] at hbound
  exact le_of_mul_le_mul_right hbound (euclid_pos_of_ne_zero hx_ne)
