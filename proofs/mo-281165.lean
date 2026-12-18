import OMAStatements.S_mo_281165
import Mathlib

open Matrix

namespace OMA.P281165

theorem inner_toLp {d : ℕ} (u v : Fin d → ℝ) :
    inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v) = u ⬝ᵥ v := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

theorem nrm_sq {d : ℕ} (u : Fin d → ℝ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ ^ 2 = u ⬝ᵥ u := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp]

theorem dot_U {k : ℕ} (U : Matrix (Fin k) (Fin k) ℝ) (hU : Uᵀ * U = 1) (x y : Fin k → ℝ) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hU, vecMul_one]

theorem key {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      ∀ y : Fin n → ℝ, A *ᵥ (U *ᵥ y) = U *ᵥ (diagonal hA.eigenvalues *ᵥ y) := by
  set U : Matrix (Fin n) (Fin n) ℝ := ↑hA.eigenvectorUnitary with hUdef
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hU' : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hst : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [hst] at hU hU'
  have hAeq : A = U * diagonal hA.eigenvalues * Uᵀ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← hUdef, hst]
    congr 2
  refine ⟨U, hU, hU', fun y => ?_⟩
  conv_lhs => rw [hAeq]
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one]

theorem diag_bound {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosSemidef) (y : Fin d → ℝ) :
    OMA.S_mo_281165.leastGain B * (y ⬝ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y) := by
  obtain ⟨U, hU, hU', hk⟩ := key B hB.1
  set lam := hB.1.eigenvalues
  have hsplit : y = U *ᵥ (Uᵀ *ᵥ y) := by rw [mulVec_mulVec, hU', one_mulVec]
  set a := Uᵀ *ᵥ y
  have hlam : ∀ k, OMA.S_mo_281165.leastGain B ≤ lam k := by
    intro k
    have hnn : 0 ≤ lam k := hB.eigenvalues_nonneg k
    unfold OMA.S_mo_281165.leastGain
    refine csInf_le ⟨0, fun r ⟨x, _, hr⟩ => hr ▸ norm_nonneg _⟩
      ⟨WithLp.toLp 2 (U *ᵥ Pi.single k 1), ?_, ?_⟩
    · have := nrm_sq (U *ᵥ Pi.single k 1)
      rw [dot_U U hU, dotProduct_single, Pi.single_eq_same, mul_one] at this
      have h0 := norm_nonneg (WithLp.toLp 2 (U *ᵥ Pi.single k (1 : ℝ)) : EuclideanSpace ℝ (Fin d))
      nlinarith
    · change lam k = ‖(WithLp.toLp 2 (B *ᵥ (U *ᵥ Pi.single k 1)) : EuclideanSpace ℝ (Fin d))‖
      have hv : B *ᵥ (U *ᵥ Pi.single k 1) = U *ᵥ (diagonal lam *ᵥ Pi.single k 1) := hk _
      have h2 := nrm_sq (B *ᵥ (U *ᵥ Pi.single k 1))
      have h4 : (B *ᵥ (U *ᵥ Pi.single k 1)) ⬝ᵥ (B *ᵥ (U *ᵥ Pi.single k 1)) = lam k ^ 2 := by
        rw [hv, dot_U U hU, diagonal_mulVec_single, dotProduct_single, Pi.single_eq_same]
        ring
      rw [h4] at h2
      have h3 : ‖(WithLp.toLp 2 (B *ᵥ (U *ᵥ Pi.single k 1)) : EuclideanSpace ℝ (Fin d))‖ =
          |lam k| := by
        rw [← Real.sqrt_sq (norm_nonneg _), h2, Real.sqrt_sq_eq_abs]
      rw [h3, abs_of_nonneg hnn]
  rw [hsplit, hk, dot_U U hU, dot_U U hU]
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have := hlam k
  nlinarith [mul_self_nonneg (a k)]

theorem off_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    -(‖M.toEuclideanLin.toContinuousLinearMap‖ *
        ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ *
          ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖) ≤ u ⬝ᵥ (M *ᵥ v) := by
  have h1 := abs_real_inner_le_norm (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))
    (M.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 v))
  have h2 := M.toEuclideanLin.toContinuousLinearMap.le_opNorm (WithLp.toLp 2 v)
  have e : inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))
      (M.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 v)) = u ⬝ᵥ (M *ᵥ v) := by
    rw [← inner_toLp]; rfl
  rw [e] at h1
  have := neg_abs_le (u ⬝ᵥ (M *ᵥ v))
  nlinarith [norm_nonneg (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))]

end OMA.P281165

open Matrix OMA.P281165 in
theorem OMA.solution : type_of% @OMA.S_mo_281165.main := by
  intro n d A side hA hdiag hzero hC
  refine PosSemidef.of_dotProduct_mulVec_nonneg hA fun x => ?_
  rw [star_trivial]
  let xs : Fin n → Fin d → ℝ := fun i a => x (i, a)
  let t : Fin n → ℝ := fun i => ‖(WithLp.toLp 2 (xs i) : EuclideanSpace ℝ (Fin d))‖
  let s : Fin n → ℝ := fun i => if side i then 1 else -1
  have hs2 : ∀ i, s i * s i = 1 := by intro i; simp only [s]; split_ifs <;> norm_num
  have hdec : x ⬝ᵥ (A *ᵥ x) =
      ∑ i, ∑ j, xs i ⬝ᵥ (OMA.S_mo_281165.block A i j *ᵥ xs j) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, OMA.S_mo_281165.block,
      submatrix_apply, xs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have hCnn := hC.dotProduct_mulVec_nonneg (fun i => s i * t i)
  rw [star_trivial] at hCnn
  have hCdec : (fun i => s i * t i) ⬝ᵥ (OMA.S_mo_281165.condensed A *ᵥ fun i => s i * t i) =
      ∑ i, ∑ j, s i * t i * OMA.S_mo_281165.condensed A i j * (s j * t j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdec]
  rw [hCdec] at hCnn
  refine le_trans hCnn (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
  by_cases hij : i = j
  · subst hij
    have hc : OMA.S_mo_281165.condensed A i i =
        OMA.S_mo_281165.leastGain (OMA.S_mo_281165.block A i i) := by
      simp [OMA.S_mo_281165.condensed]
    rw [hc]
    have h := diag_bound _ (hdiag i) (xs i)
    have ht : t i ^ 2 = xs i ⬝ᵥ xs i := nrm_sq (xs i)
    have : s i * t i * OMA.S_mo_281165.leastGain (OMA.S_mo_281165.block A i i) * (s i * t i) =
        OMA.S_mo_281165.leastGain (OMA.S_mo_281165.block A i i) * (xs i ⬝ᵥ xs i) := by
      rw [← ht]
      linear_combination (OMA.S_mo_281165.leastGain (OMA.S_mo_281165.block A i i) * t i ^ 2) * hs2 i
    rw [this]; exact h
  · have hc : OMA.S_mo_281165.condensed A i j =
        ‖(OMA.S_mo_281165.block A i j).toEuclideanLin.toContinuousLinearMap‖ := by
      simp [OMA.S_mo_281165.condensed, hij]
    rw [hc]
    by_cases hsd : side i = side j
    · rw [hzero i j hij hsd]
      simp
    · have hss : s i * s j = -1 := by
        simp only [s]
        cases h1 : side i <;> cases h2 : side j <;> simp_all
      have h := off_bound (OMA.S_mo_281165.block A i j) (xs i) (xs j)
      have : s i * t i * ‖(OMA.S_mo_281165.block A i j).toEuclideanLin.toContinuousLinearMap‖ *
          (s j * t j) = -(‖(OMA.S_mo_281165.block A i j).toEuclideanLin.toContinuousLinearMap‖ *
            t i * t j) := by
        linear_combination (t i * t j *
          ‖(OMA.S_mo_281165.block A i j).toEuclideanLin.toContinuousLinearMap‖) * hss
      rw [this]; exact h
