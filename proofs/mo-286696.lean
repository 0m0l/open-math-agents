import OMAStatements.S_mo_286696

open OMA.S_mo_286696 Polynomial Matrix
open scoped BigOperators NumberField

namespace Mo286696

/-- Integer symmetric tridiagonal matrix with diagonal `[-3, -3, -3, -5, -4]` and off-diagonal `1`. -/
def AZ : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j =>
    if i = j then
      match i with
      | ⟨0, _⟩ => -3
      | ⟨1, _⟩ => -3
      | ⟨2, _⟩ => -3
      | ⟨3, _⟩ => -5
      | ⟨4, _⟩ => -4
    else if (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) then 1
    else 0

/-- Rational version of `AZ`. -/
def AQ : Matrix (Fin 5) (Fin 5) ℚ := AZ.map (Int.castRingHom ℚ)

/-- Real version of `AZ`. -/
def AR : Matrix (Fin 5) (Fin 5) ℝ := AZ.map (Int.castRingHom ℝ)

/-- Characteristic polynomial of `AZ` over `ℤ`. -/
noncomputable def pZ : ℤ[X] :=
  X ^ 5 + C 18 * X ^ 4 + C 124 * X ^ 3 + C 407 * X ^ 2 + C 632 * X + C 367

/-- Characteristic polynomial of `AQ` over `ℚ`. -/
noncomputable def pQ : ℚ[X] := pZ.map (Int.castRingHom ℚ)

lemma AZ_transpose : AZ.transpose = AZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

lemma AR_isHermitian : AR.IsHermitian := by
  ext i j
  change AR j i = AR i j
  simp only [AR, Matrix.map_apply]
  congr 1
  have := congr_fun (congr_fun AZ_transpose i) j
  simpa [Matrix.transpose_apply] using this

lemma AR_transpose : AR.transpose = AR := by
  ext i j
  have := congr_fun (congr_fun AZ_transpose i) j
  simpa [AR, Matrix.transpose_apply, Matrix.map_apply] using congrArg (Int.cast : ℤ → ℝ) this

/-- Explicit sum-of-squares formula for `-vᵀ AR v` over `ℝ`. -/
lemma neg_AR_quad_real (v : Fin 5 → ℝ) :
    dotProduct v ((-AR).mulVec v) =
      2 * (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + 3 * (v 3) ^ 2 + 3 * (v 4) ^ 2 +
      (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 3) ^ 2 + (v 3 - v 4) ^ 2 := by
  simp [AR, AZ, dotProduct, mulVec, Fin.sum_univ_five]
  ring

/-- `-AR` is positive definite. -/
lemma neg_AR_posDef : (-AR).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_neg, AR_transpose], ?_⟩
  intro v hv
  have h := neg_AR_quad_real v
  simp only [star_trivial]
  rw [h]
  by_contra hle
  push Not at hle
  have hs0 : 0 ≤ (v 0) ^ 2 := sq_nonneg _
  have hs1 : 0 ≤ (v 1) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (v 2) ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ (v 3) ^ 2 := sq_nonneg _
  have hs4 : 0 ≤ (v 4) ^ 2 := sq_nonneg _
  have hs01 : 0 ≤ (v 0 - v 1) ^ 2 := sq_nonneg _
  have hs12 : 0 ≤ (v 1 - v 2) ^ 2 := sq_nonneg _
  have hs23 : 0 ≤ (v 2 - v 3) ^ 2 := sq_nonneg _
  have hs34 : 0 ≤ (v 3 - v 4) ^ 2 := sq_nonneg _
  have h0 : v 0 = 0 := by nlinarith
  have h1 : v 1 = 0 := by nlinarith
  have h2 : v 2 = 0 := by nlinarith
  have h3 : v 3 = 0 := by nlinarith
  have h4 : v 4 = 0 := by nlinarith
  apply hv
  ext i
  fin_cases i <;> assumption

/-- `AR` is Hurwitz: every complex root of `AR.charpoly` has negative real part. -/
lemma isHurwitz_AR : IsHurwitz AR := by
  intro z hz
  let AC : Matrix (Fin 5) (Fin 5) ℂ := AR.map (algebraMap ℝ ℂ)
  have hdet : (Matrix.scalar (Fin 5) z - AC).det = 0 := by
    have hmap : AC.charpoly = AR.charpoly.map (algebraMap ℝ ℂ) :=
      Matrix.charpoly_map AR (algebraMap ℝ ℂ)
    have : AC.charpoly.eval z = 0 := by
      rw [hmap, eval_map]
      simpa [Polynomial.aeval_def] using hz
    rwa [Matrix.eval_charpoly] at this
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAv : AC.mulVec v = z • v := by
    have : (Matrix.scalar (Fin 5) z).mulVec v - AC.mulVec v = 0 := by
      simpa [Matrix.sub_mulVec] using hv_ker
    have : AC.mulVec v = (Matrix.scalar (Fin 5) z).mulVec v := (sub_eq_zero.mp this).symm
    simpa [Matrix.scalar_apply, Matrix.diagonal_mulVec_single] using this
  have hre_eq : (dotProduct (star v) ((-AC).mulVec v)).re =
      (-z.re) * ∑ i : Fin 5, ‖v i‖ ^ 2 := by
    have h1 : (-AC).mulVec v = (-z) • v := by
      rw [Matrix.neg_mulVec, hAv, neg_smul]
    rw [h1, dotProduct_smul, smul_eq_mul]
    have hnorm : dotProduct (star v) v = ∑ i : Fin 5, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hnorm, Complex.mul_re]
    have hre_s : (∑ i : Fin 5, ((‖v i‖ ^ 2 : ℝ) : ℂ)).re = ∑ i : Fin 5, ‖v i‖ ^ 2 := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    have him_s : (∑ i : Fin 5, ((‖v i‖ ^ 2 : ℝ) : ℂ)).im = 0 := by
      rw [Complex.im_sum]
      simp only [Complex.ofReal_im, Finset.sum_const_zero]
    rw [hre_s, him_s]
    simp
  have hpos_v : 0 < ∑ i : Fin 5, ‖v i‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have hzero : ∀ i : Fin 5, v i = 0 := by
      intro i
      have : ‖v i‖ ^ 2 ≤ 0 := by
        have hsum_nonneg : ∀ j ∈ Finset.univ, 0 ≤ ‖v j‖ ^ 2 := fun j _ => sq_nonneg _
        have := Finset.single_le_sum hsum_nonneg (Finset.mem_univ i)
        linarith
      have : ‖v i‖ = 0 := by nlinarith [norm_nonneg (v i)]
      exact norm_eq_zero.mp this
    exact hv_ne (funext hzero)
  have hquad : (dotProduct (star v) ((-AC).mulVec v)).re =
      2 * ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 + 3 * ‖v 3‖ ^ 2 + 3 * ‖v 4‖ ^ 2 +
      ‖v 0 - v 1‖ ^ 2 + ‖v 1 - v 2‖ ^ 2 + ‖v 2 - v 3‖ ^ 2 + ‖v 3 - v 4‖ ^ 2 := by
    have h02 : (0 : Fin 5) ≠ 2 := by decide
    have h03 : (0 : Fin 5) ≠ 3 := by decide
    have h04 : (0 : Fin 5) ≠ 4 := by decide
    have h12 : (1 : Fin 5) ≠ 2 := by decide
    have h13 : (1 : Fin 5) ≠ 3 := by decide
    have h14 : (1 : Fin 5) ≠ 4 := by decide
    have h20 : (2 : Fin 5) ≠ 0 := by decide
    have h21 : (2 : Fin 5) ≠ 1 := by decide
    have h23 : (2 : Fin 5) ≠ 3 := by decide
    have h24 : (2 : Fin 5) ≠ 4 := by decide
    have h30 : (3 : Fin 5) ≠ 0 := by decide
    have h31 : (3 : Fin 5) ≠ 1 := by decide
    have h32 : (3 : Fin 5) ≠ 2 := by decide
    have h34 : (3 : Fin 5) ≠ 4 := by decide
    have h40 : (4 : Fin 5) ≠ 0 := by decide
    have h41 : (4 : Fin 5) ≠ 1 := by decide
    have h42 : (4 : Fin 5) ≠ 2 := by decide
    have h43 : (4 : Fin 5) ≠ 3 := by decide
    simp only [AC, AR, AZ, dotProduct, mulVec, Pi.star_apply, Complex.star_def,
      Matrix.neg_apply, Matrix.map_apply, Fin.sum_univ_five, Matrix.of_apply,
      h02, h03, h04, h12, h13, h14, h20, h21, h23, h24, h30, h31, h32, h34,
      h40, h41, h42, h43, ↓reduceIte]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    norm_num
    ring
  have hpos_lhs : 0 < (dotProduct (star v) ((-AC).mulVec v)).re := by
    rw [hquad]
    have h01 : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 + ‖v 3‖ ^ 2 + ‖v 4‖ ^ 2 =
        ∑ i : Fin 5, ‖v i‖ ^ 2 := by simp [Fin.sum_univ_five]
    nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖, sq_nonneg ‖v 3‖,
      sq_nonneg ‖v 4‖, sq_nonneg ‖v 0 - v 1‖, sq_nonneg ‖v 1 - v 2‖,
      sq_nonneg ‖v 2 - v 3‖, sq_nonneg ‖v 3 - v 4‖]
  nlinarith

/-- Characteristic polynomial of `AZ`. -/
lemma charpoly_AZ : AZ.charpoly = pZ := by
  have hdet : ∀ (M : Matrix (Fin 5) (Fin 5) ℤ[X]),
      M.det =
        M 0 0 * (M 1 1 * (M 2 2 * (M 3 3 * M 4 4 - M 3 4 * M 4 3) -
          M 2 3 * (M 3 2 * M 4 4 - M 3 4 * M 4 2) +
          M 2 4 * (M 3 2 * M 4 3 - M 3 3 * M 4 2)) -
        M 1 2 * (M 2 1 * (M 3 3 * M 4 4 - M 3 4 * M 4 3) -
          M 2 3 * (M 3 1 * M 4 4 - M 3 4 * M 4 1) +
          M 2 4 * (M 3 1 * M 4 3 - M 3 3 * M 4 1)) +
        M 1 3 * (M 2 1 * (M 3 2 * M 4 4 - M 3 4 * M 4 2) -
          M 2 2 * (M 3 1 * M 4 4 - M 3 4 * M 4 1) +
          M 2 4 * (M 3 1 * M 4 2 - M 3 2 * M 4 1)) -
        M 1 4 * (M 2 1 * (M 3 2 * M 4 3 - M 3 3 * M 4 2) -
          M 2 2 * (M 3 1 * M 4 3 - M 3 3 * M 4 1) +
          M 2 3 * (M 3 1 * M 4 2 - M 3 2 * M 4 1))) -
      M 0 1 * (M 1 0 * (M 2 2 * (M 3 3 * M 4 4 - M 3 4 * M 4 3) -
          M 2 3 * (M 3 2 * M 4 4 - M 3 4 * M 4 2) +
          M 2 4 * (M 3 2 * M 4 3 - M 3 3 * M 4 2)) -
        M 1 2 * (M 2 0 * (M 3 3 * M 4 4 - M 3 4 * M 4 3) -
          M 2 3 * (M 3 0 * M 4 4 - M 3 4 * M 4 0) +
          M 2 4 * (M 3 0 * M 4 3 - M 3 3 * M 4 0)) +
        M 1 3 * (M 2 0 * (M 3 2 * M 4 4 - M 3 4 * M 4 2) -
          M 2 2 * (M 3 0 * M 4 4 - M 3 4 * M 4 0) +
          M 2 4 * (M 3 0 * M 4 2 - M 3 2 * M 4 0)) -
        M 1 4 * (M 2 0 * (M 3 2 * M 4 3 - M 3 3 * M 4 2) -
          M 2 2 * (M 3 0 * M 4 3 - M 3 3 * M 4 0) +
          M 2 3 * (M 3 0 * M 4 2 - M 3 2 * M 4 0))) +
      M 0 2 * (M 1 0 * (M 2 1 * (M 3 3 * M 4 4 - M 3 4 * M 4 3) -
          M 2 3 * (M 3 1 * M 4 4 - M 3 4 * M 4 1) +
          M 2 4 * (M 3 1 * M 4 3 - M 3 3 * M 4 1)) -
        M 1 1 * (M 2 0 * (M 3 3 * M 4 4 - M 3 4 * M 4 3) -
          M 2 3 * (M 3 0 * M 4 4 - M 3 4 * M 4 0) +
          M 2 4 * (M 3 0 * M 4 3 - M 3 3 * M 4 0)) +
        M 1 3 * (M 2 0 * (M 3 1 * M 4 4 - M 3 4 * M 4 1) -
          M 2 1 * (M 3 0 * M 4 4 - M 3 4 * M 4 0) +
          M 2 4 * (M 3 0 * M 4 1 - M 3 1 * M 4 0)) -
        M 1 4 * (M 2 0 * (M 3 1 * M 4 3 - M 3 3 * M 4 1) -
          M 2 1 * (M 3 0 * M 4 3 - M 3 3 * M 4 0) +
          M 2 3 * (M 3 0 * M 4 1 - M 3 1 * M 4 0))) -
      M 0 3 * (M 1 0 * (M 2 1 * (M 3 2 * M 4 4 - M 3 4 * M 4 2) -
          M 2 2 * (M 3 1 * M 4 4 - M 3 4 * M 4 1) +
          M 2 4 * (M 3 1 * M 4 2 - M 3 2 * M 4 1)) -
        M 1 1 * (M 2 0 * (M 3 2 * M 4 4 - M 3 4 * M 4 2) -
          M 2 2 * (M 3 0 * M 4 4 - M 3 4 * M 4 0) +
          M 2 4 * (M 3 0 * M 4 2 - M 3 2 * M 4 0)) +
        M 1 2 * (M 2 0 * (M 3 1 * M 4 4 - M 3 4 * M 4 1) -
          M 2 1 * (M 3 0 * M 4 4 - M 3 4 * M 4 0) +
          M 2 4 * (M 3 0 * M 4 1 - M 3 1 * M 4 0)) -
        M 1 4 * (M 2 0 * (M 3 1 * M 4 2 - M 3 2 * M 4 1) -
          M 2 1 * (M 3 0 * M 4 2 - M 3 2 * M 4 0) +
          M 2 2 * (M 3 0 * M 4 1 - M 3 1 * M 4 0))) +
      M 0 4 * (M 1 0 * (M 2 1 * (M 3 2 * M 4 3 - M 3 3 * M 4 2) -
          M 2 2 * (M 3 1 * M 4 3 - M 3 3 * M 4 1) +
          M 2 3 * (M 3 1 * M 4 2 - M 3 2 * M 4 1)) -
        M 1 1 * (M 2 0 * (M 3 2 * M 4 3 - M 3 3 * M 4 2) -
          M 2 2 * (M 3 0 * M 4 3 - M 3 3 * M 4 0) +
          M 2 3 * (M 3 0 * M 4 2 - M 3 2 * M 4 0)) +
        M 1 2 * (M 2 0 * (M 3 1 * M 4 3 - M 3 3 * M 4 1) -
          M 2 1 * (M 3 0 * M 4 3 - M 3 3 * M 4 0) +
          M 2 3 * (M 3 0 * M 4 1 - M 3 1 * M 4 0)) -
        M 1 3 * (M 2 0 * (M 3 1 * M 4 2 - M 3 2 * M 4 1) -
          M 2 1 * (M 3 0 * M 4 2 - M 3 2 * M 4 0) +
          M 2 2 * (M 3 0 * M 4 1 - M 3 1 * M 4 0))) := by
    intro M
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.det_fin_two,
      Matrix.submatrix_apply, Fin.succAbove]
    ring
  rw [Matrix.charpoly, hdet]
  simp [Matrix.charmatrix, AZ, pZ, map_ofNat]
  ring

lemma charpoly_AR : AR.charpoly = pZ.map (Int.castRingHom ℝ) := by
  simpa [AR, charpoly_AZ] using (Matrix.charpoly_map AZ (Int.castRingHom ℝ))

lemma charpoly_AQ : AQ.charpoly = pQ := by
  simpa [AQ, pQ, charpoly_AZ] using (Matrix.charpoly_map AZ (Int.castRingHom ℚ))

lemma pZ_monic : pZ.Monic := by
  unfold pZ
  monicity!

lemma pQ_monic : pQ.Monic := pZ_monic.map _

lemma pZ_natDegree : pZ.natDegree = 5 := by
  unfold pZ
  compute_degree!

lemma pQ_natDegree : pQ.natDegree = 5 := by
  rw [pQ, pZ_monic.natDegree_map, pZ_natDegree]

/-- For a positive semidefinite real matrix `Y`, `tr(Y^2) ≤ tr(Y)^2`. -/
lemma trace_mul_self_le_trace_sq {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosSemidef) :
    (Y * Y).trace ≤ Y.trace ^ 2 := by
  have hspec := hY.1.spectral_theorem
  let U : Matrix (Fin n) (Fin n) ℝ := (hY.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hY.1.eigenvalues
  have hU_mul : U * U.transpose = 1 := by
    have := hY.1.eigenvectorUnitary.2.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU_tmul : U.transpose * U = 1 := by
    have := hY.1.eigenvectorUnitary.2.1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hYeq : Y = U * D * U.transpose := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using hspec
  have htr : Y.trace = ∑ i, hY.1.eigenvalues i := by
    calc Y.trace = (U * D * U.transpose).trace := by rw [hYeq]
      _ = (U.transpose * U * D).trace := Matrix.trace_mul_cycle U D U.transpose
      _ = D.trace := by rw [hU_tmul, one_mul]
      _ = ∑ i, hY.1.eigenvalues i := Matrix.trace_diagonal _
  have htr2 : (Y * Y).trace = ∑ i, (hY.1.eigenvalues i) ^ 2 := by
    have hYY : Y * Y = U * (D * D) * U.transpose := by
      rw [hYeq]
      calc (U * D * U.transpose) * (U * D * U.transpose)
          = U * D * (U.transpose * U) * D * U.transpose := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * U.transpose := by rw [hU_tmul, mul_one]; simp only [Matrix.mul_assoc]
    rw [hYY, Matrix.trace_mul_cycle, hU_tmul, one_mul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    simp [sq]
  rw [htr, htr2]
  have hnn : ∀ i : Fin n, 0 ≤ hY.1.eigenvalues i := hY.eigenvalues_nonneg
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hnn i

/-- For `AR`, the maximum feasible score is `1 / (2 * μ)` where `-μ` is the largest eigenvalue of `AR`. -/
lemma exists_isGreatest_AR :
    ∃ (μ : ℝ), 0 < μ ∧ aeval (-μ) pQ = 0 ∧ IsGreatest (feasibleScores AR) (1 / (2 * μ)) := by
  have hA : AR.IsHermitian := AR_isHermitian
  let U : Matrix (Fin 5) (Fin 5) ℝ := (hA.eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℝ)
  let ev : Fin 5 → ℝ := hA.eigenvalues
  have hU_mul : U * U.transpose = 1 := by
    have := hA.eigenvectorUnitary.2.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU_tmul : U.transpose * U = 1 := by
    have := hA.eigenvectorUnitary.2.1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hspec : AR = U * Matrix.diagonal ev * U.transpose := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using
      hA.spectral_theorem
  have hev_neg : ∀ i : Fin 5, ev i < 0 := by
    intro i
    have hpos : 0 < (-ev i) := by
      have hPD := (Matrix.posDef_iff_dotProduct_mulVec.mp neg_AR_posDef).2
      let v : Fin 5 → ℝ := U.mulVec (Pi.single i 1)
      have hv_ne : v ≠ 0 := by
        intro hv0
        have := congrArg U.transpose.mulVec hv0
        rw [Matrix.mulVec_mulVec, hU_tmul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        have := congr_fun this i
        simp at this
      have h1 := hPD hv_ne
      have hAv : (-AR).mulVec v = (-ev i) • v := by
        rw [Matrix.neg_mulVec, hspec]
        change -((U * Matrix.diagonal ev * U.transpose).mulVec (U.mulVec (Pi.single i 1))) =
          (-ev i) • (U.mulVec (Pi.single i 1))
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU_tmul, mul_one,
          ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single]
        have hsm : U.mulVec (Pi.single i (ev i * 1)) = ev i • U.mulVec (Pi.single i 1) := by
          rw [mul_one, show Pi.single i (ev i) = ev i • Pi.single i (1 : ℝ) by
            ext j; by_cases h : j = i <;> simp [h], Matrix.mulVec_smul]
        rw [hsm, neg_smul]
      rw [hAv, dotProduct_smul, smul_eq_mul] at h1
      simp only [star_trivial] at h1
      have hv_sq : 0 < dotProduct v v := by
        simp [dotProduct]
        have : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv_ne
        obtain ⟨j, hj⟩ := this
        have hpos_j : 0 < v j * v j := mul_self_pos.mpr hj
        exact lt_of_lt_of_le hpos_j (Finset.single_le_sum (fun k _ => mul_self_nonneg (v k)) (Finset.mem_univ j))
      nlinarith
    linarith
  let a : Fin 5 → ℝ := fun i => -ev i
  have ha_pos : ∀ i : Fin 5, 0 < a i := fun i => by simp [a]; linarith [hev_neg i]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let μ : ℝ := a i₀
  have hμ_pos : 0 < μ := ha_pos i₀
  have hμ_le : ∀ i : Fin 5, μ ≤ a i := fun i => hi₀ i (Finset.mem_univ i)
  refine ⟨μ, hμ_pos, ?_, ?_, ?_⟩
  · -- `aeval (-μ) pQ = 0`
    have hneg : -μ = ev i₀ := by simp [μ, a]
    rw [hneg]
    have hroot : AR.charpoly.eval (ev i₀) = 0 := by
      have := hA.charpoly_eq
      rw [this, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [ev])
    rw [charpoly_AR, eval_map] at hroot
    have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
      Subsingleton.elim _ _
    rw [Polynomial.aeval_def, pQ, Polynomial.eval₂_map, hcomp]
    exact hroot
  · -- Lower bound: `1 / (2 * μ) ∈ feasibleScores AR`
    let t : ℝ := 1 / (2 * μ)
    let E : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal (Pi.single i₀ (1 : ℝ))
    let X : Matrix (Fin 5) (Fin 5) ℝ := U * E * U.transpose
    let P : Matrix (Fin 5) (Fin 5) ℝ := t • X
    refine ⟨X, P, ?_, ?_, ?_, ?_⟩
    · -- `X.PosSemidef`
      have hE : E.PosSemidef := Matrix.PosSemidef.diagonal fun i => by
        by_cases h : i = i₀ <;> simp [h]
      simpa [X, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hE.mul_mul_conjTranspose_same U
    · -- `X.trace = 1`
      rw [show X = U * E * U.transpose from rfl, Matrix.trace_mul_cycle, hU_tmul, one_mul,
        Matrix.trace_diagonal]
      simp [E]
    · -- `AR * P + P * ARᵀ = -X`
      have hAX : AR * X = (-μ) • X := by
        calc AR * X
            = (U * Matrix.diagonal ev * U.transpose) * (U * E * U.transpose) := by rw [hspec]
          _ = U * (Matrix.diagonal ev * (U.transpose * U) * E) * U.transpose := by
              simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal ev * E) * U.transpose := by rw [hU_tmul, mul_one]
          _ = U * ((-μ) • E) * U.transpose := by
              congr 2
              rw [Matrix.diagonal_mul_diagonal]
              ext i j
              by_cases hij : i = j
              · subst hij
                by_cases hi : i = i₀
                · subst hi; simp [E, μ, a]
                · simp [E, hi]
              · simp [E, hij]
          _ = (-μ) • X := by simp [X, Matrix.mul_smul, Matrix.smul_mul]
      have hXA : X * AR = (-μ) • X := by
        calc X * AR
            = (U * E * U.transpose) * (U * Matrix.diagonal ev * U.transpose) := by rw [hspec]
          _ = U * (E * (U.transpose * U) * Matrix.diagonal ev) * U.transpose := by
              simp only [Matrix.mul_assoc]
          _ = U * (E * Matrix.diagonal ev) * U.transpose := by rw [hU_tmul, mul_one]
          _ = U * ((-μ) • E) * U.transpose := by
              congr 2
              rw [Matrix.diagonal_mul_diagonal]
              ext i j
              by_cases hij : i = j
              · subst hij
                by_cases hi : i = i₀
                · subst hi; simp [E, μ, a]
                · simp [E, hi]
              · simp [E, hij]
          _ = (-μ) • X := by simp [X, Matrix.mul_smul, Matrix.smul_mul]
      rw [AR_transpose]
      simp only [P, Matrix.mul_smul, Matrix.smul_mul, hAX, hXA]
      rw [← smul_add, ← add_smul, smul_smul]
      have hcoef : t * (-μ + -μ) = -1 := by
        simp [t]
        field_simp
        ring
      rw [hcoef, neg_one_smul]
    · -- `(P * X).trace = t`
      have hXX : X * X = X := by
        calc X * X
            = (U * E * U.transpose) * (U * E * U.transpose) := rfl
          _ = U * (E * (U.transpose * U) * E) * U.transpose := by simp only [Matrix.mul_assoc]
          _ = U * (E * E) * U.transpose := by rw [hU_tmul, mul_one]
          _ = U * E * U.transpose := by
              congr 2
              rw [Matrix.diagonal_mul_diagonal]
              ext i j
              by_cases hij : i = j
              · subst hij
                by_cases hi : i = i₀
                · subst hi; simp [E]
                · simp [E, hi]
              · simp [E, hij]
      have hXtr : X.trace = 1 := by
        rw [show X = U * E * U.transpose from rfl, Matrix.trace_mul_cycle, hU_tmul, one_mul,
          Matrix.trace_diagonal]
        simp [E]
      simp only [P, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hXX, hXtr, mul_one, t]
  · -- Upper bound: `∀ s ∈ feasibleScores AR, s ≤ 1 / (2 * μ)`
    rintro s ⟨X, P, hX_psd, hX_tr, hLyap, htr⟩
    let Y : Matrix (Fin 5) (Fin 5) ℝ := U.transpose * X * U
    let Q : Matrix (Fin 5) (Fin 5) ℝ := U.transpose * P * U
    have hY_psd : Y.PosSemidef := by
      simpa [Y, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hX_psd.mul_mul_conjTranspose_same U.transpose
    have hY_sym : ∀ i j, Y j i = Y i j := by
      intro i j
      have := hY_psd.1
      have h := congr_fun (congr_fun this i) j
      simpa [Matrix.conjTranspose_apply] using h
    have hY_tr : Y.trace = 1 := by
      rw [show Y = U.transpose * X * U from rfl, Matrix.trace_mul_cycle, hU_mul, one_mul, hX_tr]
    have hdiag_eq : Matrix.diagonal ev * Q + Q * Matrix.diagonal ev = -Y := by
      have h1 := congrArg (fun M => U.transpose * M * U) hLyap
      rw [AR_transpose] at h1
      have hL1 : U.transpose * (AR * P) * U = Matrix.diagonal ev * Q := by
        rw [hspec]
        calc U.transpose * ((U * Matrix.diagonal ev * U.transpose) * P) * U
            = (U.transpose * U) * Matrix.diagonal ev * (U.transpose * P * U) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal ev * Q := by rw [hU_tmul, one_mul]
      have hL2 : U.transpose * (P * AR) * U = Q * Matrix.diagonal ev := by
        rw [hspec]
        calc U.transpose * (P * (U * Matrix.diagonal ev * U.transpose)) * U
            = (U.transpose * P * U) * Matrix.diagonal ev * (U.transpose * U) := by
              simp only [Matrix.mul_assoc]
          _ = Q * Matrix.diagonal ev := by rw [hU_tmul, mul_one]
      have hL : U.transpose * (AR * P + P * AR) * U =
          Matrix.diagonal ev * Q + Q * Matrix.diagonal ev := by
        rw [Matrix.mul_add, Matrix.add_mul, hL1, hL2]
      rw [hL] at h1
      simpa [Y, Matrix.mul_neg, Matrix.neg_mul] using h1
    have hQ_entry : ∀ i j : Fin 5, Q i j = Y i j / (a i + a j) := by
      intro i j
      have h := congr_fun (congr_fun hdiag_eq i) j
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, a] at h
      have hpos : 0 < a i + a j := add_pos (ha_pos i) (ha_pos j)
      rw [eq_div_iff (ne_of_gt hpos)]
      simp only [a]
      linarith
    have htr_QY : s = ∑ i : Fin 5, ∑ j : Fin 5, (Y i j) ^ 2 / (a i + a j) := by
      rw [← htr]
      have hcycle : (P * X).trace = (Q * Y).trace := by
        calc (P * X).trace
            = (P * (U * U.transpose) * X * (U * U.transpose)).trace := by
              rw [hU_mul, mul_one, mul_one]
          _ = ((P * U) * (U.transpose * X * U * U.transpose)).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((U.transpose * X * U * U.transpose) * (P * U)).trace := Matrix.trace_mul_comm _ _
          _ = ((U.transpose * X * U) * (U.transpose * P * U)).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((U.transpose * P * U) * (U.transpose * X * U)).trace := Matrix.trace_mul_comm _ _
      rw [hcycle]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hQ_entry i j, hY_sym i j]
      ring
    have hbound : s ≤ (1 / (2 * μ)) * ∑ i : Fin 5, ∑ j : Fin 5, (Y i j) ^ 2 := by
      rw [htr_QY, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hle : 2 * μ ≤ a i + a j := by linarith [hμ_le i, hμ_le j]
      have hsq : 0 ≤ (Y i j) ^ 2 := sq_nonneg _
      have hpos1 : 0 < 2 * μ := by linarith
      have : (Y i j) ^ 2 / (a i + a j) ≤ (Y i j) ^ 2 / (2 * μ) :=
        div_le_div_of_nonneg_left hsq hpos1 hle
      simpa [div_eq_mul_inv, mul_comm] using this
    have hYY_eq : ∑ i : Fin 5, ∑ j : Fin 5, (Y i j) ^ 2 = (Y * Y).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hY_sym i j]
      ring
    have hYY_le : (Y * Y).trace ≤ 1 := by
      have := trace_mul_self_le_trace_sq hY_psd
      rwa [hY_tr, one_pow] at this
    calc s ≤ (1 / (2 * μ)) * ∑ i : Fin 5, ∑ j : Fin 5, (Y i j) ^ 2 := hbound
      _ = (1 / (2 * μ)) * (Y * Y).trace := by rw [hYY_eq]
      _ ≤ (1 / (2 * μ)) * 1 := by exact mul_le_mul_of_nonneg_left hYY_le (by positivity)
      _ = 1 / (2 * μ) := mul_one _

/-- `pZ mod 2 = X^5 + X^2 + 1` is irreducible over `ZMod 2`. -/
private lemma zmod2_f_ne0_0 : (0 : ZMod 2) ^ 5 + 0 ^ 2 + 1 ≠ 0 := by decide
private lemma zmod2_f_ne0_1 : (1 : ZMod 2) ^ 5 + 1 ^ 2 + 1 ≠ 0 := by decide
private lemma zmod2_101 : (1 : ZMod 2) + 0 + 1 = 0 := by decide
private lemma zmod2_no_quad_aux (d2 d1 d0 : ZMod 2)
    (hc4 : d2 + 1 = 0) (hc3 : d1 + d2 + 1 = 0) (hc2 : d0 + d1 + d2 = 1)
    (hc1 : d0 + d1 = 0) (hc0 : d0 = 1) : False := by
  revert d2 d1 d0; decide
private lemma zmod2_mul_eq_one_l (u v : ZMod 2) (h : u * v = 1) : u = 1 := by
  revert u v; decide
private lemma zmod2_mul_eq_one_r (u v : ZMod 2) (h : u * v = 1) : v = 1 := by
  revert u v; decide
private lemma zmod5_g_ne0 (x : ZMod 5) : x ^ 3 + 2 * x + 1 ≠ 0 := by
  revert x; decide

lemma irreducible_pZ_mod2 : Irreducible (pZ.map (Int.castRingHom (ZMod 2))) := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  let f : (ZMod 2)[X] := X ^ 5 + X ^ 2 + 1
  have hmap : pZ.map (Int.castRingHom (ZMod 2)) = f := by
    have h18 : (Int.castRingHom (ZMod 2)) 18 = 0 := rfl
    have h124 : (Int.castRingHom (ZMod 2)) 124 = 0 := rfl
    have h407 : (Int.castRingHom (ZMod 2)) 407 = 1 := rfl
    have h632 : (Int.castRingHom (ZMod 2)) 632 = 0 := rfl
    have h367 : (Int.castRingHom (ZMod 2)) 367 = 1 := rfl
    unfold pZ
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    rw [h18, h124, h407, h632, h367]
    simp [f]
  rw [hmap]
  have hf_deg : f.natDegree = 5 := by unfold f; compute_degree!
  have hf_monic : f.Monic := by unfold f; monicity!
  have hf_noroots : ∀ x : ZMod 2, f.eval x ≠ 0 := by
    intro x
    simp only [f, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x
    · exact zmod2_f_ne0_0
    · exact zmod2_f_ne0_1
  have hf_no_quad : ∀ (a b : (ZMod 2)[X]), a.natDegree = 2 → b.natDegree = 3 →
      a.Monic → b.Monic → a * b ≠ f := by
    intro a b ha hb ham hbm hab
    have hna : ∀ x : ZMod 2, a.eval x ≠ 0 := by
      intro x hx
      apply hf_noroots x
      rw [← hab, eval_mul, hx, zero_mul]
    have ha_eq : a = X ^ 2 + X + 1 := by
      have ha_repr : a = C (a.coeff 2) * X ^ 2 + C (a.coeff 1) * X + C (a.coeff 0) := by
        ext k
        by_cases hk : k ≤ 2
        · interval_cases k <;> simp [coeff_X_pow, coeff_C, coeff_X]
        · have : a.natDegree < k := by omega
          rw [coeff_eq_zero_of_natDegree_lt this]
          have h1 : k ≠ 2 := by omega
          have h2 : k ≠ 1 := by omega
          have h3 : k ≠ 0 := by omega
          simp [coeff_X_pow, coeff_C, coeff_X, h1, h2, h3, h1.symm, h2.symm, h3.symm]
      have hlc : a.coeff 2 = 1 := by
        have := ham.leadingCoeff
        rw [Polynomial.leadingCoeff, ha] at this
        exact this
      have h0 : a.coeff 0 ≠ 0 := by
        have := hna 0
        rw [ha_repr] at this
        simpa using this
      have h01 : a.coeff 0 = 1 := by
        have hc : a.coeff 0 = 0 ∨ a.coeff 0 = 1 := by
          generalize a.coeff 0 = c
          fin_cases c
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact hc.resolve_left h0
      have h1 : a.coeff 1 ≠ 0 := by
        have := hna 1
        rw [ha_repr, hlc, h01] at this
        simp at this
        intro h1z
        rw [h1z] at this
        exact this zmod2_101
      have h11 : a.coeff 1 = 1 := by
        have hc : a.coeff 1 = 0 ∨ a.coeff 1 = 1 := by
          generalize a.coeff 1 = c
          fin_cases c
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact hc.resolve_left h1
      rw [ha_repr, hlc, h11, h01]
      simp
    have hb_repr : b = X ^ 3 + C (b.coeff 2) * X ^ 2 + C (b.coeff 1) * X + C (b.coeff 0) := by
      have hlc : b.coeff 3 = 1 := by
        have := hbm.leadingCoeff
        rw [Polynomial.leadingCoeff, hb] at this
        exact this
      ext k
      by_cases hk : k ≤ 3
      · interval_cases k <;> simp [coeff_X_pow, coeff_C, coeff_X, hlc]
      · have : b.natDegree < k := by omega
        rw [coeff_eq_zero_of_natDegree_lt this]
        have h1 : k ≠ 3 := by omega
        have h2 : k ≠ 2 := by omega
        have h3 : k ≠ 1 := by omega
        have h4 : k ≠ 0 := by omega
        simp [coeff_X_pow, coeff_C, coeff_X, h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm]
    have hexp : a * b =
        X ^ 5 + C (b.coeff 2 + 1) * X ^ 4 + C (b.coeff 1 + b.coeff 2 + 1) * X ^ 3 +
        C (b.coeff 0 + b.coeff 1 + b.coeff 2) * X ^ 2 + C (b.coeff 0 + b.coeff 1) * X +
        C (b.coeff 0) := by
      conv_lhs => rw [ha_eq, hb_repr]
      simp only [map_add, map_one]
      ring
    rw [hexp] at hab
    have hc4 : b.coeff 2 + 1 = 0 := by
      have h := congrArg (fun p : (ZMod 2)[X] => p.coeff 4) hab
      simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_one] at h
      simpa using h
    have hc3 : b.coeff 1 + b.coeff 2 + 1 = 0 := by
      have h := congrArg (fun p : (ZMod 2)[X] => p.coeff 3) hab
      simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_one] at h
      simpa using h
    have hc2 : b.coeff 0 + b.coeff 1 + b.coeff 2 = 1 := by
      have h := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) hab
      simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_one] at h
      simpa using h
    have hc1 : b.coeff 0 + b.coeff 1 = 0 := by
      have h := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) hab
      simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_one] at h
      simpa using h
    have hc0 : b.coeff 0 = 1 := by
      have h := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) hab
      simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_one] at h
      simpa using h
    exact zmod2_no_quad_aux (b.coeff 2) (b.coeff 1) (b.coeff 0)
      hc4 hc3 hc2 hc1 hc0
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha_ne : a ≠ 0 := fun h => by simp [h] at hab; exact hf_monic.ne_zero hab
    have hb_ne : b ≠ 0 := fun h => by simp [h] at hab; exact hf_monic.ne_zero hab
    have hdeg_sum : a.natDegree + b.natDegree = 5 := by
      rw [← natDegree_mul ha_ne hb_ne, ← hab, hf_deg]
    by_cases ha0 : a.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero ha0]
      exact (isUnit_C).mpr (isUnit_iff_ne_zero.mpr (by
        intro h; apply ha_ne; rw [eq_C_of_natDegree_eq_zero ha0, h, map_zero]))
    · by_cases hb0 : b.natDegree = 0
      · right
        rw [eq_C_of_natDegree_eq_zero hb0]
        exact (isUnit_C).mpr (isUnit_iff_ne_zero.mpr (by
          intro h; apply hb_ne; rw [eq_C_of_natDegree_eq_zero hb0, h, map_zero]))
      · exfalso
        have ham : a.Monic := by
          have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
            rw [← leadingCoeff_mul, ← hab, hf_monic.leadingCoeff]
          exact zmod2_mul_eq_one_l _ _ hlc
        have hbm : b.Monic := by
          have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
            rw [← leadingCoeff_mul, ← hab, hf_monic.leadingCoeff]
          exact zmod2_mul_eq_one_r _ _ hlc
        have hcases : a.natDegree = 1 ∨ b.natDegree = 1 ∨
            (a.natDegree = 2 ∧ b.natDegree = 3) ∨ (a.natDegree = 3 ∧ b.natDegree = 2) := by
          omega
        rcases hcases with h1 | h1 | ⟨h2, h3⟩ | ⟨h3, h2⟩
        · obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree ha_ne, h1]; norm_num)
          exact hf_noroots x (by rw [hab, eval_mul, hx, zero_mul])
        · obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hb_ne, h1]; norm_num)
          exact hf_noroots x (by rw [hab, eval_mul, hx, mul_zero])
        · exact hf_no_quad a b h2 h3 ham hbm hab.symm
        · exact hf_no_quad b a h2 h3 hbm ham (by rw [mul_comm, ← hab])

lemma irreducible_pZ : Irreducible pZ := by
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [pZ_natDegree] at this
    omega
  · intro a b hab
    have hmap : pZ.map (Int.castRingHom (ZMod 2)) =
        a.map (Int.castRingHom (ZMod 2)) * b.map (Int.castRingHom (ZMod 2)) := by
      rw [hab, Polynomial.map_mul]
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hab, pZ_monic.leadingCoeff]
    have ha_lc : a.leadingCoeff = 1 ∨ a.leadingCoeff = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hlc
    have hb_lc : b.leadingCoeff = 1 ∨ b.leadingCoeff = -1 :=
      Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm a.leadingCoeff b.leadingCoeff ▸ hlc)
    have ha_deg : (a.map (Int.castRingHom (ZMod 2))).natDegree = a.natDegree := by
      apply Polynomial.natDegree_map_of_leadingCoeff_ne_zero
      rcases ha_lc with h | h <;> simp [h] <;> decide
    have hb_deg : (b.map (Int.castRingHom (ZMod 2))).natDegree = b.natDegree := by
      apply Polynomial.natDegree_map_of_leadingCoeff_ne_zero
      rcases hb_lc with h | h <;> simp [h] <;> decide
    rcases irreducible_pZ_mod2.isUnit_or_isUnit hmap with hua | hub
    · left
      have h0 : a.natDegree = 0 := by
        rw [← ha_deg]
        exact Polynomial.natDegree_eq_zero_of_isUnit hua
      rw [eq_C_of_natDegree_eq_zero h0]
      exact isUnit_C.mpr (by
        have h := ha_lc
        rw [leadingCoeff, h0] at h
        rcases h with h1 | h1 <;> rw [h1] <;> simp)
    · right
      have h0 : b.natDegree = 0 := by
        rw [← hb_deg]
        exact Polynomial.natDegree_eq_zero_of_isUnit hub
      rw [eq_C_of_natDegree_eq_zero h0]
      exact isUnit_C.mpr (by
        have h := hb_lc
        rw [leadingCoeff, h0] at h
        rcases h with h1 | h1 <;> rw [h1] <;> simp)

lemma irreducible_pQ : Irreducible pQ := by
  exact (pZ_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp irreducible_pZ

/-- `g = X^3 + 2X + 1` is an irreducible factor of `pZ mod 5`. -/
lemma irreducible_g_mod5 : Irreducible ((X ^ 3 + C (2 : ZMod 5) * X + 1 : (ZMod 5)[X])) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let g : (ZMod 5)[X] := X ^ 3 + C 2 * X + 1
  have hg_deg : g.natDegree = 3 := by unfold g; compute_degree!
  have hg_monic : g.Monic := by unfold g; monicity!
  have hg_noroots : ∀ x : ZMod 5, g.eval x ≠ 0 := by
    intro x
    simp only [g, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one]
    exact zmod5_g_ne0 x
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha_ne : a ≠ 0 := fun h => hg_monic.ne_zero (by simpa [h] using hab)
    have hb_ne : b ≠ 0 := fun h => hg_monic.ne_zero (by simpa [h] using hab)
    have hdeg_sum : a.natDegree + b.natDegree = 3 := by
      rw [← natDegree_mul ha_ne hb_ne, ← hab, hg_deg]
    by_cases ha0 : a.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero ha0]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro h; apply ha_ne; rw [eq_C_of_natDegree_eq_zero ha0, h, map_zero]))
    · by_cases hb0 : b.natDegree = 0
      · right
        rw [eq_C_of_natDegree_eq_zero hb0]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro h; apply hb_ne; rw [eq_C_of_natDegree_eq_zero hb0, h, map_zero]))
      · exfalso
        have h1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases h1 with ha1 | hb1
        · obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree ha_ne, ha1]; norm_num)
          have he := congrArg (eval x) hab
          rw [eval_mul, hx, zero_mul] at he
          exact hg_noroots x he
        · obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hb_ne, hb1]; norm_num)
          have he := congrArg (eval x) hab
          rw [eval_mul, hx, mul_zero] at he
          exact hg_noroots x he

lemma g_dvd_pZ_mod5 :
    (X ^ 3 + C (2 : ZMod 5) * X + 1 : (ZMod 5)[X]) ∣ pZ.map (Int.castRingHom (ZMod 5)) := by
  refine ⟨(X + 1) * (X + C 2), ?_⟩
  have h18 : (Int.castRingHom (ZMod 5)) 18 = 3 := rfl
  have h124 : (Int.castRingHom (ZMod 5)) 124 = 4 := rfl
  have h407 : (Int.castRingHom (ZMod 5)) 407 = 2 := rfl
  have h632 : (Int.castRingHom (ZMod 5)) 632 = 2 := rfl
  have h367 : (Int.castRingHom (ZMod 5)) 367 = 2 := rfl
  have h5 : (5 : (ZMod 5)[X]) = 0 := by
    rw [show (5 : (ZMod 5)[X]) = C (5 : ZMod 5) by simp [map_ofNat],
      show (5 : ZMod 5) = 0 from rfl, map_zero]
  unfold pZ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rw [h18, h124, h407, h632, h367]
  simp only [map_ofNat]
  linear_combination -(X ^ 2 + X) * h5

/-- `3 ∣ Nat.card pQ.Gal` via the inertia degree at `5`. -/
lemma three_dvd_card_gal : 3 ∣ Nat.card pQ.Gal := by
  haveI : NumberField pQ.SplittingField := NumberField.mk
  haveI : Polynomial.IsSplittingField ℚ pQ.SplittingField pQ :=
    Polynomial.IsSplittingField.splittingField pQ
  haveI : IsGalois ℚ pQ.SplittingField :=
    IsGalois.of_separable_splitting_field (p := pQ) irreducible_pQ.separable
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let p : Ideal ℤ := Ideal.span {(5 : ℤ)}
  have hp_prime : p.IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num)]
    exact Nat.prime_iff_prime_int.mp (by norm_num)
  have hp_ne_bot : p ≠ ⊥ := by
    simp [p]
  have hp_max : p.IsMaximal := Ideal.IsPrime.isMaximal hp_prime hp_ne_bot
  haveI : p.IsPrime := hp_prime
  haveI : p.IsMaximal := hp_max
  obtain ⟨P, hP_max, hP_over⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 pQ.SplittingField) p
    (by
      intro x hx
      have hx' : algebraMap ℤ pQ.SplittingField x = 0 := by
        rw [IsScalarTower.algebraMap_eq ℤ (𝓞 pQ.SplittingField) pQ.SplittingField]
        exact congrArg (algebraMap (𝓞 pQ.SplittingField) pQ.SplittingField) hx |> fun h => by
          simpa using h
      have hx0 : x = 0 := by
        have : (x : pQ.SplittingField) = 0 := by simpa using hx'
        exact_mod_cast this
      simp [hx0])
  haveI : P.IsPrime := hP_max.isPrime
  haveI : P.IsMaximal := hP_max
  haveI : P.LiesOver p := ⟨hP_over.symm⟩
  -- `p.ResidueField ≃+* ZMod 5`, which is finite hence perfect
  have hres_equiv : p.ResidueField ≃+* ZMod 5 := by
    have e1 : (ℤ ⧸ p) ≃+* ZMod 5 := Int.quotientSpanNatEquivZMod 5
    have e2 : (ℤ ⧸ p) ≃+* p.ResidueField :=
      RingEquiv.ofBijective _ p.bijective_algebraMap_quotient_residueField
    exact e2.symm.trans e1
  haveI : Finite p.ResidueField := Finite.of_equiv (ZMod 5) hres_equiv.symm.toEquiv
  haveI : PerfectField p.ResidueField := inferInstance
  -- `P.inertiaDeg ℤ ∣ Nat.card pQ.Gal`
  have hdvd_gal : P.inertiaDeg ℤ ∣ Nat.card pQ.Gal := by
    have h := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(pQ.SplittingField/ℚ)) p P
    have hcard_eq : Nat.card Gal(pQ.SplittingField/ℚ) = Nat.card pQ.Gal := rfl
    rw [hcard_eq] at h
    exact ⟨(p.primesOver (𝓞 pQ.SplittingField)).ncard *
      Nat.card (P.inertia Gal(pQ.SplittingField/ℚ)), by linarith⟩
  -- Map `g` to `p.ResidueField[X]`; it is irreducible of degree 3 and divides `pZ` mapped there
  let g : (ZMod 5)[X] := X ^ 3 + C 2 * X + 1
  let φ : ZMod 5 →+* p.ResidueField := hres_equiv.symm.toRingHom
  let g' : p.ResidueField[X] := g.map φ
  have hg'_irr : Irreducible g' :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv hres_equiv.symm).toMulEquiv).mpr
      irreducible_g_mod5
  have hg'_deg : g'.natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective hres_equiv.symm.injective]
    unfold g; compute_degree!
  -- Show `pZ.map (algebraMap ℤ P.ResidueField)` splits completely in `P.ResidueField`
  have hsplit_L : (pQ.map (algebraMap ℚ pQ.SplittingField)).Splits := SplittingField.splits pQ
  have hroots_int : ∀ x : pQ.SplittingField, x ∈ (pQ.map (algebraMap ℚ pQ.SplittingField)).roots → IsIntegral ℤ x := by
    intro x hx
    refine ⟨pZ, pZ_monic, ?_⟩
    have := Polynomial.isRoot_of_mem_roots hx
    rw [Polynomial.IsRoot, eval_map] at this
    have hcomp : (algebraMap ℚ pQ.SplittingField).comp (Int.castRingHom ℚ) =
        Int.castRingHom pQ.SplittingField :=
      Subsingleton.elim _ _
    change Polynomial.eval₂ (algebraMap ℚ pQ.SplittingField) x
      (pZ.map (Int.castRingHom ℚ)) = 0 at this
    rwa [Polynomial.eval₂_map, hcomp] at this
  have hsplit_OL : (pZ.map (algebraMap ℤ (𝓞 pQ.SplittingField))).Splits := by
    have hprod : pQ.map (algebraMap ℚ pQ.SplittingField) =
        ((pQ.map (algebraMap ℚ pQ.SplittingField)).roots.map (fun r => X - C r)).prod := by
      have hm : (pQ.map (algebraMap ℚ pQ.SplittingField)).Monic := pQ_monic.map _
      have := hsplit_L.eq_prod_roots
      simpa [hm.leadingCoeff] using this
    let rOL : Multiset (𝓞 pQ.SplittingField) :=
      (pQ.map (algebraMap ℚ pQ.SplittingField)).roots.pmap
        (fun r hr => (⟨r, hroots_int r hr⟩ : 𝓞 pQ.SplittingField))
        (fun r hr => hr)
    have hpeq : pZ.map (algebraMap ℤ (𝓞 pQ.SplittingField)) = (rOL.map (fun r => X - C r)).prod := by
      apply Polynomial.map_injective (algebraMap (𝓞 pQ.SplittingField) pQ.SplittingField)
        (IsFractionRing.injective (𝓞 pQ.SplittingField) pQ.SplittingField)
      rw [Polynomial.map_map, Polynomial.map_multiset_prod]
      have hlhs : (pZ.map ((algebraMap (𝓞 pQ.SplittingField) pQ.SplittingField).comp
            (algebraMap ℤ (𝓞 pQ.SplittingField)))) =
          pQ.map (algebraMap ℚ pQ.SplittingField) := by
        rw [pQ, Polynomial.map_map]
        congr 1
      rw [hlhs, hprod]
      congr 1
      have hmap_rOL : rOL.map (algebraMap (𝓞 pQ.SplittingField) pQ.SplittingField) =
          (pQ.map (algebraMap ℚ pQ.SplittingField)).roots := by
        dsimp only [rOL]
        have h : ∀ (p : pQ.SplittingField → Prop) (s : Multiset pQ.SplittingField)
            (hs : ∀ r ∈ s, p r) (g : ∀ r, p r → IsIntegral ℤ r),
            (s.pmap (fun r hr => (⟨r, g r hr⟩ : 𝓞 pQ.SplittingField)) hs).map
              (algebraMap (𝓞 pQ.SplittingField) pQ.SplittingField) = s := by
          intro p s
          induction s using Multiset.induction_on with
          | empty => intro _ _; rfl
          | cons a t ih =>
            intro hs g
            rw [Multiset.pmap_cons]
            exact (Multiset.map_cons _ _ _).trans
              (congrArg₂ (· ::ₘ ·) rfl (ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr)) g))
        exact h _ _ (fun _ hr => hr) hroots_int
      symm
      calc (rOL.map (fun r => X - C r)).map (Polynomial.map (algebraMap _ _))
          = rOL.map (fun r => (X - C r).map (algebraMap _ _)) := Multiset.map_map _ _ _
        _ = rOL.map (fun r => X - C (algebraMap _ _ r)) :=
            congrArg (fun f => rOL.map f) (funext fun r => by
              simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C])
        _ = (rOL.map (algebraMap _ _)).map (fun r => X - C r) :=
            (Multiset.map_map (fun r => X - C r) (algebraMap _ _) rOL).symm
        _ = (pQ.map (algebraMap ℚ pQ.SplittingField)).roots.map (fun r => X - C r) := by
            rw [hmap_rOL]
    rw [hpeq]
    refine Multiset.induction_on rOL (by simpa using Polynomial.Splits.one) fun r s ih => ?_
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (Polynomial.Splits.X_sub_C r).mul ih
  have hsplit_res : (pZ.map (algebraMap ℤ P.ResidueField)).Splits := by
    have := hsplit_OL.map (algebraMap (𝓞 pQ.SplittingField) P.ResidueField)
    rw [Polynomial.map_map] at this
    simpa [IsScalarTower.algebraMap_eq ℤ (𝓞 pQ.SplittingField) P.ResidueField] using this
  -- `g'` divides `pZ.map (algebraMap ℤ p.ResidueField)`, hence splits in `P.ResidueField`
  letI := Localization.AtPrime.algebraOfLiesOver p P
  have hg'_dvd : g' ∣ pZ.map (algebraMap ℤ p.ResidueField) := by
    have hcomp : φ.comp (Int.castRingHom (ZMod 5)) = algebraMap ℤ p.ResidueField := by
      ext n; simp
    have h := map_dvd (Polynomial.mapRingHom φ) g_dvd_pZ_mod5
    change g.map φ ∣ pZ.map (algebraMap ℤ p.ResidueField)
    have hrhs : (pZ.map (Int.castRingHom (ZMod 5))).map φ = pZ.map (algebraMap ℤ p.ResidueField) := by
      rw [Polynomial.map_map, hcomp]
    rwa [show Polynomial.mapRingHom φ g = g.map φ from rfl,
      show Polynomial.mapRingHom φ (pZ.map (Int.castRingHom (ZMod 5))) =
        (pZ.map (Int.castRingHom (ZMod 5))).map φ from rfl, hrhs] at h
  have hg'_map_dvd : g'.map (algebraMap p.ResidueField P.ResidueField) ∣
      pZ.map (algebraMap ℤ P.ResidueField) := by
    have h := map_dvd (Polynomial.mapRingHom (algebraMap p.ResidueField P.ResidueField)) hg'_dvd
    have htower : (algebraMap p.ResidueField P.ResidueField).comp (algebraMap ℤ p.ResidueField) =
        algebraMap ℤ P.ResidueField := by
      ext n; simp
    change (g'.map (algebraMap p.ResidueField P.ResidueField)) ∣
      pZ.map (algebraMap ℤ P.ResidueField)
    have hrhs : (pZ.map (algebraMap ℤ p.ResidueField)).map (algebraMap p.ResidueField P.ResidueField) =
        pZ.map (algebraMap ℤ P.ResidueField) := by
      rw [Polynomial.map_map, htower]
    rwa [show Polynomial.mapRingHom (algebraMap p.ResidueField P.ResidueField) g' =
        g'.map (algebraMap p.ResidueField P.ResidueField) from rfl,
      show Polynomial.mapRingHom (algebraMap p.ResidueField P.ResidueField)
          (pZ.map (algebraMap ℤ p.ResidueField)) =
        (pZ.map (algebraMap ℤ p.ResidueField)).map (algebraMap p.ResidueField P.ResidueField) from rfl,
      hrhs] at h
  have hg'_splits : (g'.map (algebraMap p.ResidueField P.ResidueField)).Splits :=
    hsplit_res.of_dvd (pZ_monic.map (algebraMap ℤ P.ResidueField)).ne_zero hg'_map_dvd
  -- Pick a root `β` of `g'` in `P.ResidueField`; its degree over `p.ResidueField` is 3
  have hg'_deg_pos : g'.degree ≠ 0 := by
    rw [degree_eq_natDegree hg'_irr.ne_zero, hg'_deg]
    norm_num
  have hroot_exists : ∃ β : P.ResidueField, aeval β g' = 0 := by
    have := Polynomial.Splits.exists_eval_eq_zero hg'_splits
      (by rwa [degree_map_eq_of_injective (algebraMap p.ResidueField P.ResidueField).injective])
    obtain ⟨β, hβ⟩ := this
    exact ⟨β, by rwa [Polynomial.aeval_def, ← Polynomial.eval_map]⟩
  obtain ⟨β, hβ⟩ := hroot_exists
  have hg'_monic : g'.Monic := Polynomial.Monic.map φ (by unfold g; monicity!)
  have hβ_int : IsIntegral p.ResidueField β := ⟨g', hg'_monic, hβ⟩
  have hmin : minpoly p.ResidueField β = g' := by
    have hdvd : minpoly p.ResidueField β ∣ g' := minpoly.dvd _ _ hβ
    have hdvd2 : g' ∣ minpoly p.ResidueField β :=
      (minpoly.irreducible hβ_int).dvd_symm hg'_irr hdvd
    exact eq_of_monic_of_associated (minpoly.monic hβ_int) hg'_monic
      (associated_of_dvd_dvd hdvd hdvd2)
  have h3_dvd_inertia : 3 ∣ P.inertiaDeg ℤ := by
    rw [Ideal.inertiaDeg_eq p P]
    have htower := Module.finrank_mul_finrank p.ResidueField
      (IntermediateField.adjoin p.ResidueField {β}) P.ResidueField
    rw [IntermediateField.adjoin.finrank hβ_int, hmin, hg'_deg] at htower
    exact ⟨Module.finrank (IntermediateField.adjoin p.ResidueField {β}) P.ResidueField, htower.symm⟩
  exact h3_dvd_inertia.trans hdvd_gal

/-- No element of `Equiv.Perm (Fin 5)` has order 15. -/
lemma perm_fin5_orderOf_ne_15 (σ : Equiv.Perm (Fin 5)) : orderOf σ ≠ 15 := by
  intro h15
  have hsum : σ.cycleType.sum ≤ 5 := by
    have := Equiv.Perm.sum_cycleType σ
    have hcard : σ.support.card ≤ 5 := by
      simpa using Finset.card_le_univ σ.support
    omega
  have hlcm : σ.cycleType.lcm = 15 := by
    rw [← Equiv.Perm.lcm_cycleType] at h15
    exact h15
  have h5_dvd : 5 ∣ σ.cycleType.lcm := by rw [hlcm]; norm_num
  have h3_dvd : 3 ∣ σ.cycleType.lcm := by rw [hlcm]; norm_num
  have hex5 : ∃ c ∈ σ.cycleType, 5 ∣ c := by
    have hprime : Nat.Prime 5 := by norm_num
    by_contra hall
    push_neg at hall
    have hcop : ∀ c ∈ σ.cycleType, Nat.Coprime 5 c := fun c hc =>
      (hprime.coprime_iff_not_dvd).mpr (hall c hc)
    have hcop_lcm : Nat.Coprime 5 σ.cycleType.lcm := by
      have : ∀ s : Multiset ℕ, (∀ c ∈ s, Nat.Coprime 5 c) → Nat.Coprime 5 s.lcm := by
        intro s
        refine Multiset.induction_on s (by simp) fun a t ih h => ?_
        rw [Multiset.lcm_cons]
        have hlc : Nat.lcm a t.lcm ∣ a * t.lcm := by
          have : a ∣ a * t.lcm := dvd_mul_right a _
          have : t.lcm ∣ a * t.lcm := dvd_mul_left t.lcm _
          exact Nat.lcm_dvd (dvd_mul_right a _) (dvd_mul_left t.lcm _)
        exact Nat.Coprime.coprime_dvd_right hlc
          ((h a (Multiset.mem_cons_self _ _)).mul_right
            (ih fun c hc => h c (Multiset.mem_cons_of_mem hc)))
      exact this σ.cycleType hcop
    exact (hprime.coprime_iff_not_dvd.mp hcop_lcm) h5_dvd
  obtain ⟨c, hc_mem, hc5⟩ := hex5
  have hc_ge2 : 2 ≤ c := σ.two_le_of_mem_cycleType hc_mem
  have hc_le5 : c ≤ 5 := le_trans (Multiset.le_sum_of_mem hc_mem) hsum
  have hc_eq5 : c = 5 := by omega
  subst hc_eq5
  have hrest : σ.cycleType = {5} := by
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hc_mem
    rw [ht, Multiset.sum_cons] at hsum
    have ht0 : t = 0 := by
      by_contra hne
      obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero hne
      have hd2 : 2 ≤ d := σ.two_le_of_mem_cycleType (by rw [ht]; exact Multiset.mem_cons_of_mem hd)
      have := Multiset.le_sum_of_mem hd
      omega
    rw [ht, ht0]
    rfl
  rw [hrest, Multiset.lcm_singleton] at hlcm
  norm_num at hlcm

/-- Any subgroup of `Equiv.Perm (Fin 5)` whose order is divisible by 15 is not solvable. -/
lemma not_isSolvable_of_fifteen_dvd (H : Subgroup (Equiv.Perm (Fin 5)))
    (h15 : 15 ∣ Nat.card H) : ¬ Group.IsSolvable H := by
  intro hsolv
  let A5 : Subgroup (Equiv.Perm (Fin 5)) := alternatingGroup (Fin 5)
  let K : Subgroup A5 := (H ⊓ A5).subgroupOf A5
  have hK_card_eq : Nat.card K = Nat.card (H ⊓ A5 : Subgroup (Equiv.Perm (Fin 5))) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
  have hH_idx : ((H ⊓ A5).subgroupOf H).index ∣ 2 := by
    have hidxA5 : A5.index = 2 := alternatingGroup.index_eq_two
    haveI : A5.Normal := Subgroup.normal_of_index_eq_two hidxA5
    have hmap : ((H ⊓ A5).subgroupOf H).index = A5.relIndex H := by
      change ((H ⊓ A5).subgroupOf H).index = (A5.subgroupOf H).index
      congr 1; ext ⟨x, hx⟩; simp [hx]
    rw [hmap, ← hidxA5]
    exact Subgroup.relIndex_dvd_index_of_normal (H := A5) (K := H)
  have h15_K : 15 ∣ Nat.card K := by
    rw [hK_card_eq]
    have hlag : Nat.card ((H ⊓ A5).subgroupOf H) * ((H ⊓ A5).subgroupOf H).index = Nat.card H :=
      Subgroup.card_mul_index _
    have hsub : Nat.card ((H ⊓ A5).subgroupOf H) = Nat.card (H ⊓ A5 : Subgroup _) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    rw [hsub] at hlag
    have hdvd : 15 ∣ Nat.card (H ⊓ A5 : Subgroup _) * 2 := by
      exact h15.trans (hlag ▸ mul_dvd_mul_left _ hH_idx)
    exact (Nat.Coprime.dvd_of_dvd_mul_right (by norm_num) hdvd)
  have hK_dvd60 : Nat.card K ∣ 60 := by
    have h60 : Nat.card A5 = 60 := by
      have h := Subgroup.card_mul_index A5
      have hidx2 : A5.index = 2 := alternatingGroup.index_eq_two
      have h120 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
        simp [Nat.card_eq_fintype_card, Fintype.card_perm]; decide
      rw [hidx2, h120] at h
      omega
    rw [← h60]
    exact Subgroup.card_subgroup_dvd_card K
  have hK_solv : Group.IsSolvable K := by
    let f : K →* H :=
      (Subgroup.inclusion (inf_le_left : H ⊓ A5 ≤ H)).comp
        (Subgroup.subgroupOfEquivOfLe inf_le_right).toMonoidHom
    have hfinj : Function.Injective f :=
      (Subgroup.inclusion_injective inf_le_left).comp
        (Subgroup.subgroupOfEquivOfLe inf_le_right).injective
    exact solvable_of_ker_le_range (1 : PUnit.{1} →* K) f (by
      rw [f.ker_eq_bot_iff.mpr hfinj]; exact bot_le)
  have hcard_cases : Nat.card K = 15 ∨ Nat.card K = 30 ∨ Nat.card K = 60 := by
    have hpos : 0 < Nat.card K := Nat.card_pos
    have hle : Nat.card K ≤ 60 := Nat.le_of_dvd (by norm_num) hK_dvd60
    obtain ⟨m, hm⟩ := h15_K
    have hm_dvd : m ∣ 4 := by
      obtain ⟨k, hk⟩ := hK_dvd60
      refine ⟨k, ?_⟩
      rw [hm] at hk
      have h15_eq : 15 * 4 = 15 * (m * k) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 15) h15_eq
    have hm_le : m ≤ 4 := Nat.le_of_dvd (by norm_num) hm_dvd
    have : m = 1 ∨ m = 2 ∨ m = 4 := by
      interval_cases m
      · omega
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · norm_num at hm_dvd
      · exact Or.inr (Or.inr rfl)
    rcases this with rfl | rfl | rfl <;> omega
  have hA5_simple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup_five
  rcases hcard_cases with hK15 | hK30 | hK60
  · -- `|K| = 15`: unique Sylow 5 and Sylow 3 commute, giving an element of order 15
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    obtain ⟨P5⟩ := (inferInstance : Nonempty (Sylow 5 K))
    obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 K))
    have hP5_card : Nat.card P5 = 5 := by
      have hv : (15 : ℕ).factorization 5 = 1 := by
        rw [show (15 : ℕ) = 3 * 5 by norm_num,
          Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num),
          Nat.Prime.factorization_self (by norm_num)]
      rw [P5.card_eq_multiplicity, hK15, hv, pow_one]
    have hP3_card : Nat.card P3 = 3 := by
      have hv : (15 : ℕ).factorization 3 = 1 := by
        rw [show (15 : ℕ) = 3 * 5 by norm_num,
          Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
          Nat.Prime.factorization_self (by norm_num),
          Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
      rw [P3.card_eq_multiplicity, hK15, hv, pow_one]
    have hP5_uniq : Subsingleton (Sylow 5 K) := by
      have hmod := card_sylow_modEq_one 5 K
      have hdvd : Nat.card (Sylow 5 K) ∣ 3 := by
        have := P5.card_dvd_index
        have hidx : P5.toSubgroup.index = 3 := by
          have := Subgroup.card_mul_index P5.toSubgroup
          rw [hP5_card, hK15] at this; omega
        rwa [hidx] at this
      have hle : Nat.card (Sylow 5 K) ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
      have heq1 : Nat.card (Sylow 5 K) = 1 := by
        have hpos : 0 < Nat.card (Sylow 5 K) := Nat.card_pos
        interval_cases h : Nat.card (Sylow 5 K)
        · rfl
        · norm_num [Nat.ModEq] at hmod
        · norm_num [Nat.ModEq] at hmod
      haveI := Fintype.ofFinite (Sylow 5 K)
      exact Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    have hP3_uniq : Subsingleton (Sylow 3 K) := by
      have hmod := card_sylow_modEq_one 3 K
      have hdvd : Nat.card (Sylow 3 K) ∣ 5 := by
        have := P3.card_dvd_index
        have hidx : P3.toSubgroup.index = 5 := by
          have := Subgroup.card_mul_index P3.toSubgroup
          rw [hP3_card, hK15] at this; omega
        rwa [hidx] at this
      have hle : Nat.card (Sylow 3 K) ≤ 5 := Nat.le_of_dvd (by norm_num) hdvd
      have heq1 : Nat.card (Sylow 3 K) = 1 := by
        have hpos : 0 < Nat.card (Sylow 3 K) := Nat.card_pos
        interval_cases h : Nat.card (Sylow 3 K)
        · rfl
        · norm_num [Nat.ModEq] at hmod
        · norm_num [Nat.ModEq] at hmod
        · norm_num at hdvd
        · norm_num [Nat.ModEq] at hmod
      haveI := Fintype.ofFinite (Sylow 3 K)
      exact Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    have hP5_norm : P5.toSubgroup.Normal := P5.normal_of_subsingleton
    have hP3_norm : P3.toSubgroup.Normal := P3.normal_of_subsingleton
    have hdisj : P5.toSubgroup ⊓ P3.toSubgroup = ⊥ := by
      refine Subgroup.eq_bot_of_card_eq _ ?_
      have hd5 : Nat.card (P5.toSubgroup ⊓ P3.toSubgroup : Subgroup K) ∣ 5 :=
        (Subgroup.card_dvd_of_le (inf_le_left : P5.toSubgroup ⊓ P3.toSubgroup ≤ P5.toSubgroup)).trans
          (dvd_of_eq hP5_card)
      have hd3 : Nat.card (P5.toSubgroup ⊓ P3.toSubgroup : Subgroup K) ∣ 3 :=
        (Subgroup.card_dvd_of_le (inf_le_right : P5.toSubgroup ⊓ P3.toSubgroup ≤ P3.toSubgroup)).trans
          (dvd_of_eq hP3_card)
      exact Nat.eq_one_of_dvd_coprimes (by norm_num) hd5 hd3
    haveI : Fintype P5.toSubgroup := Fintype.ofFinite _
    haveI : Fintype P3.toSubgroup := Fintype.ofFinite _
    obtain ⟨g5, hg5_ord⟩ := exists_prime_orderOf_dvd_card (G := P5.toSubgroup) 5
      (by rw [← Nat.card_eq_fintype_card, hP5_card])
    obtain ⟨g3, hg3_ord⟩ := exists_prime_orderOf_dvd_card (G := P3.toSubgroup) 3
      (by rw [← Nat.card_eq_fintype_card, hP3_card])
    have hcomm : Commute (g5 : K) (g3 : K) := by
      have hc : (g5 : K) * (g3 : K) * (g5 : K)⁻¹ * (g3 : K)⁻¹ ∈ P5.toSubgroup ⊓ P3.toSubgroup := by
        refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
        · have h1 : (g5 : K) ∈ P5.toSubgroup := g5.2
          have h2 : (g3 : K) * (g5 : K)⁻¹ * (g3 : K)⁻¹ ∈ P5.toSubgroup :=
            hP5_norm.conj_mem _ (inv_mem h1) _
          have hm : (g5 : K) * ((g3 : K) * (g5 : K)⁻¹ * (g3 : K)⁻¹) ∈ P5.toSubgroup :=
            mul_mem h1 h2
          rwa [show (g5 : K) * (g3 : K) * (g5 : K)⁻¹ * (g3 : K)⁻¹ =
            (g5 : K) * ((g3 : K) * (g5 : K)⁻¹ * (g3 : K)⁻¹) by group]
        · have h1 : (g3 : K)⁻¹ ∈ P3.toSubgroup := inv_mem g3.2
          have h2 : (g5 : K) * (g3 : K) * (g5 : K)⁻¹ ∈ P3.toSubgroup :=
            hP3_norm.conj_mem _ g3.2 _
          have hm : ((g5 : K) * (g3 : K) * (g5 : K)⁻¹) * (g3 : K)⁻¹ ∈ P3.toSubgroup :=
            mul_mem h2 h1
          exact hm
      rw [hdisj, Subgroup.mem_bot] at hc
      rw [Commute, SemiconjBy]
      have h := congrArg (fun x : K => x * (g3 : K) * (g5 : K)) hc
      simpa [mul_assoc] using h
    have hord_g5 : orderOf (g5 : K) = 5 := by simpa using hg5_ord
    have hord_g3 : orderOf (g3 : K) = 3 := by simpa using hg3_ord
    have hord_prod : orderOf ((g5 : K) * (g3 : K)) = 15 := by
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hord_g5, hord_g3]; norm_num),
        hord_g5, hord_g3]
    let σ : Equiv.Perm (Fin 5) := ((g5 : K) * (g3 : K)).val.val
    have hord_σ : orderOf σ = 15 := by
      have hinj : Function.Injective (A5.subtype.comp K.subtype) :=
        Subtype.val_injective.comp Subtype.val_injective
      change orderOf ((A5.subtype.comp K.subtype) ((g5 : K) * (g3 : K))) = 15
      rw [orderOf_injective (A5.subtype.comp K.subtype) hinj]
      exact hord_prod
    exact perm_fin5_orderOf_ne_15 σ hord_σ
  · -- `|K| = 30`: index 2 in `A_5`, hence normal, contradicting simplicity
    have hidx : K.index = 2 := by
      have h60 : Nat.card A5 = 60 := by
        have h := Subgroup.card_mul_index A5
        have hidx2 : A5.index = 2 := alternatingGroup.index_eq_two
        have h120 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
          simp [Nat.card_eq_fintype_card, Fintype.card_perm]; decide
        rw [hidx2, h120] at h
        omega
      have := Subgroup.card_mul_index K
      rw [hK30, h60] at this; omega
    have hnorm : K.Normal := Subgroup.normal_of_index_eq_two hidx
    rcases hA5_simple.eq_bot_or_eq_top_of_normal K hnorm with hbot | htop
    · rw [hbot, Subgroup.card_bot] at hK30; norm_num at hK30
    · rw [htop, Subgroup.index_top] at hidx; norm_num at hidx
  · -- `|K| = 60`: `K = ⊤`, so `A_5` is solvable, contradicting simplicity + non-commutativity
    have htop : K = ⊤ := by
      have h60 : Nat.card A5 = 60 := by
        have h := Subgroup.card_mul_index A5
        have hidx2 : A5.index = 2 := alternatingGroup.index_eq_two
        have h120 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
          simp [Nat.card_eq_fintype_card, Fintype.card_perm]; decide
        rw [hidx2, h120] at h
        omega
      exact Subgroup.eq_top_of_card_eq K (hK60.trans h60.symm)
    have hA5_solv : Group.IsSolvable A5 := by
      have e : K ≃* A5 := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
      exact solvable_of_surjective (f := e.toMonoidHom) e.surjective
    haveI : Nontrivial A5 := hA5_simple.toNontrivial
    have hcomm_bot : commutator A5 = ⊥ := by
      rcases hA5_simple.eq_bot_or_eq_top_of_normal (commutator A5) inferInstance with hbot | htop'
      · exact hbot
      · exfalso
        have hne : commutator A5 < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial A5
        exact hne.ne htop'
    have h1 : Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 ∈ A5 := by
      rw [Equiv.Perm.mem_alternatingGroup]
      decide
    have h2 : Equiv.swap (0 : Fin 5) 2 * Equiv.swap 2 3 ∈ A5 := by
      rw [Equiv.Perm.mem_alternatingGroup]
      decide
    let a5 : A5 := ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2, h1⟩
    let b5 : A5 := ⟨Equiv.swap (0 : Fin 5) 2 * Equiv.swap 2 3, h2⟩
    have hnc : a5 * b5 ≠ b5 * a5 := by
      intro h
      have hval : (a5 * b5).val = (b5 * a5).val := congrArg Subtype.val h
      exact (by decide : Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 * (Equiv.swap 0 2 * Equiv.swap 2 3) ≠
          Equiv.swap 0 2 * Equiv.swap 2 3 * (Equiv.swap 0 1 * Equiv.swap 1 2)) hval
    have hmem : a5 * b5 * a5⁻¹ * b5⁻¹ ∈ commutator A5 :=
      Subgroup.commutator_mem_commutator (H₁ := (⊤ : Subgroup A5)) (H₂ := (⊤ : Subgroup A5))
        (Subgroup.mem_top a5) (Subgroup.mem_top b5)
    rw [hcomm_bot, Subgroup.mem_bot] at hmem
    have hmul : a5 * b5 = b5 * a5 := by
      calc a5 * b5 = (a5 * b5 * a5⁻¹ * b5⁻¹) * b5 * a5 := by group
        _ = 1 * b5 * a5 := by rw [hmem]
        _ = b5 * a5 := by group
    exact hnc hmul

lemma not_isSolvable_gal_pQ : ¬ Group.IsSolvable pQ.Gal := by
  intro hsolv
  haveI : Fact (pQ.map (algebraMap ℚ pQ.SplittingField)).Splits := ⟨SplittingField.splits pQ⟩
  have h5 : 5 ∣ Nat.card pQ.Gal := by
    simpa [pQ_natDegree] using
      Polynomial.Gal.prime_degree_dvd_card irreducible_pQ (by rw [pQ_natDegree]; norm_num)
  have h3 : 3 ∣ Nat.card pQ.Gal := three_dvd_card_gal
  have h15 : 15 ∣ Nat.card pQ.Gal := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h5
  have hcard_roots : Fintype.card (pQ.rootSet pQ.SplittingField) = 5 :=
    (card_rootSet_eq_natDegree irreducible_pQ.separable (SplittingField.splits pQ)).trans pQ_natDegree
  let e : pQ.rootSet pQ.SplittingField ≃ Fin 5 := Fintype.equivFinOfCardEq hcard_roots
  let φ : pQ.Gal →* Equiv.Perm (Fin 5) :=
    e.permCongrHom.toMonoidHom.comp (Polynomial.Gal.galActionHom pQ pQ.SplittingField)
  have hφ_inj : Function.Injective φ :=
    e.permCongr.injective.comp (Polynomial.Gal.galActionHom_injective pQ pQ.SplittingField)
  have hrange_card : Nat.card φ.range = Nat.card pQ.Gal :=
    Nat.card_congr (Equiv.ofInjective φ hφ_inj).symm
  have hrange_solv : Group.IsSolvable φ.range :=
    solvable_of_surjective φ.rangeRestrict_surjective
  exact not_isSolvable_of_fifteen_dvd φ.range (hrange_card ▸ h15) hrange_solv

lemma inputField_AR_eq_bot : inputField AR = ⊥ := by
  rw [eq_bot_iff]
  unfold inputField
  rw [IntermediateField.adjoin_le_iff]
  rintro x ⟨⟨i, j⟩, rfl⟩
  change ((AZ i j : ℤ) : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ)
  exact_mod_cast (IntermediateField.algebraMap_mem (⊥ : IntermediateField ℚ ℂ) (AZ i j : ℚ))

end Mo286696

theorem OMA.solution : type_of% @OMA.S_mo_286696.main := by
  intro hall
  obtain ⟨μ, hμ_pos, hroot, hgreat⟩ := Mo286696.exists_isGreatest_AR
  obtain ⟨t, ht_great, ht_solv⟩ := hall 5 (by norm_num) Mo286696.AR Mo286696.isHurwitz_AR
  have ht_eq : t = 1 / (2 * μ) := ht_great.unique hgreat
  subst ht_eq
  -- Transfer from `solvableByRad (inputField AR) ℂ` to `solvableByRad ℚ ℂ`
  have hmem_Q : ((1 / (2 * μ) : ℝ) : ℂ) ∈ solvableByRad ℚ ℂ := by
    have hbot : ∀ x : ℂ, x ∈ inputField Mo286696.AR → x ∈ solvableByRad ℚ ℂ := by
      intro x hx
      rw [Mo286696.inputField_AR_eq_bot] at hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
      exact IntermediateField.algebraMap_mem _ q
    have hsub : ∀ y : ℂ, y ∈ solvableByRad (inputField Mo286696.AR) ℂ → y ∈ solvableByRad ℚ ℂ := by
      intro y hy
      induction hy using solvableByRad.induction with
      | mem x => exact hbot x.val x.property
      | add x y _ _ ihx ihy => exact add_mem ihx ihy
      | mul x y _ _ ihx ihy => exact mul_mem ihx ihy
      | rad n x hn _ ih => exact solvableByRad.rad_mem hn ih
    exact hsub _ ht_solv
  -- Recover `-μ = -(2 * (1 / (2 * μ)))⁻¹ ∈ solvableByRad ℚ ℂ`
  have hnegμ_mem : ((-μ : ℝ) : ℂ) ∈ solvableByRad ℚ ℂ := by
    have heq : ((-μ : ℝ) : ℂ) = -(((2 : ℂ) * ((1 / (2 * μ) : ℝ) : ℂ))⁻¹) := by
      push_cast
      field_simp [ne_of_gt hμ_pos]
    rw [heq]
    exact neg_mem (inv_mem (mul_mem (by exact_mod_cast IntermediateField.algebraMap_mem _ (2 : ℚ)) hmem_Q))
  have hrootC : Polynomial.aeval ((-μ : ℝ) : ℂ) Mo286696.pQ = 0 := by
    have h := congrArg Complex.ofRealHom hroot
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at h
    have hcomp : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ :=
      Subsingleton.elim _ _
    rw [hcomp, map_zero] at h
    simpa [Polynomial.aeval_def] using h
  exact Mo286696.not_isSolvable_gal_pQ
    (solvableByRad.isSolvable' hnegμ_mem Mo286696.irreducible_pQ hrootC)
