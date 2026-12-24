import OMAStatements.S_mo_324666
import Mathlib

open OMA.S_mo_324666
open Matrix
open scoped InnerProductSpace

-- Ordered index pairs of Fin 4 forming a basis of Λ²(ℂ⁴)
private def pairAt : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
  | 3 => (2, 3) | 4 => (1, 3) | 5 => (1, 2)

private def ext2 (U : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun α β =>
    let (i, j) := pairAt α
    let (k, l) := pairAt β
    U i k * U j l - U i l * U j k

private lemma ext2_one : ext2 (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
  ext α β
  fin_cases α <;> fin_cases β <;> simp [ext2, pairAt, Matrix.one_apply]

private lemma ext2_neg (U : Matrix (Fin 4) (Fin 4) ℂ) : ext2 (-U) = ext2 U := by
  ext α β; simp only [ext2, Matrix.of_apply, Matrix.neg_apply]; ring

private lemma ext2_mul (U V : Matrix (Fin 4) (Fin 4) ℂ) :
    ext2 (U * V) = ext2 U * ext2 V := by
  ext α β
  fin_cases α <;> fin_cases β <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_six] <;>
    simp [ext2, pairAt, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

private lemma ext2_conjTranspose (U : Matrix (Fin 4) (Fin 4) ℂ) :
    ext2 Uᴴ = (ext2 U)ᴴ := by
  ext α β
  fin_cases α <;> fin_cases β <;>
    simp [ext2, pairAt, Matrix.conjTranspose_apply] <;> ring

-- Hodge pairing matrix J representing e_p ∧ e_q = ± e₀₁₂₃
private def matJ : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of
    ![![0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, -1, 0],
      ![0, 0, 0, 0, 0, 1],
      ![1, 0, 0, 0, 0, 0],
      ![0, -1, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0]]

set_option maxHeartbeats 1200000 in
private lemma ext2_transpose_J_mul (U : Matrix (Fin 4) (Fin 4) ℂ) :
    (ext2 U)ᵀ * matJ * ext2 U = U.det • matJ := by
  ext α β
  have hdet : U.det =
      U 0 0 * (U 1 1 * (U 2 2 * U 3 3 - U 2 3 * U 3 2) - U 1 2 * (U 2 1 * U 3 3 - U 2 3 * U 3 1) + U 1 3 * (U 2 1 * U 3 2 - U 2 2 * U 3 1)) -
      U 0 1 * (U 1 0 * (U 2 2 * U 3 3 - U 2 3 * U 3 2) - U 1 2 * (U 2 0 * U 3 3 - U 2 3 * U 3 0) + U 1 3 * (U 2 0 * U 3 2 - U 2 2 * U 3 0)) +
      U 0 2 * (U 1 0 * (U 2 1 * U 3 3 - U 2 3 * U 3 1) - U 1 1 * (U 2 0 * U 3 3 - U 2 3 * U 3 0) + U 1 3 * (U 2 0 * U 3 1 - U 2 1 * U 3 0)) -
      U 0 3 * (U 1 0 * (U 2 1 * U 3 2 - U 2 2 * U 3 1) - U 1 1 * (U 2 0 * U 3 2 - U 2 2 * U 3 0) + U 1 2 * (U 2 0 * U 3 1 - U 2 1 * U 3 0)) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    ring
  rw [hdet]
  fin_cases α <;> fin_cases β <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_six] <;>
    simp [matJ, ext2, pairAt] <;>
    ring

-- Self-dual orthonormal real basis matrix P via Matrix.of ![![...]]
private def matPGen (s : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of
    ![![s, Complex.I * s, 0, 0, 0, 0],
      ![0, 0, s, Complex.I * s, 0, 0],
      ![0, 0, 0, 0, s, Complex.I * s],
      ![s, -Complex.I * s, 0, 0, 0, 0],
      ![0, 0, -s, Complex.I * s, 0, 0],
      ![0, 0, 0, 0, s, -Complex.I * s]]

private noncomputable def matP : Matrix (Fin 6) (Fin 6) ℂ :=
  matPGen (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)

private lemma sq_inv_sqrt2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
  have h : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast h
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hne]; exact hc.symm

private lemma matP_conjT_mul_self : matPᴴ * matP = 1 := by
  have hgen : ∀ (s : ℂ), s ^ 2 = 1 / 2 → (starRingEnd ℂ) s = s →
      (matPGen s)ᴴ * matPGen s = 1 := by
    intro s hs hstar
    ext α β
    fin_cases α <;> fin_cases β <;>
      simp [matPGen, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_six,
        Matrix.one_apply, hstar] <;>
      ring_nf <;> simp [hs, Complex.I_sq] <;> norm_num
  exact hgen _ sq_inv_sqrt2 (by simp)

private lemma matP_mul_conjT : matP * matPᴴ = 1 :=
  mul_eq_one_comm.mp matP_conjT_mul_self

private lemma matP_transpose_J_mul : matPᵀ * matJ * matP = 1 := by
  have hgen : ∀ (s : ℂ), s ^ 2 = 1 / 2 → (matPGen s)ᵀ * matJ * matPGen s = 1 := by
    intro s hs
    ext α β
    fin_cases α <;> fin_cases β <;>
      simp [matPGen, matJ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six,
        Matrix.one_apply] <;>
      ring_nf <;> simp [hs, Complex.I_sq] <;> norm_num
  exact hgen _ sq_inv_sqrt2

private lemma matP_mul_transpose : matP * matPᵀ = matJ := by
  have hgen : ∀ (s : ℂ), s ^ 2 = 1 / 2 → matPGen s * (matPGen s)ᵀ = matJ := by
    intro s hs
    ext α β
    fin_cases α <;> fin_cases β <;>
      simp [matPGen, matJ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six] <;>
      ring_nf <;> simp [hs, Complex.I_sq] <;> norm_num
  exact hgen _ sq_inv_sqrt2

private lemma matJ_conjT : matJᴴ = matJ := by
  ext α β; fin_cases α <;> fin_cases β <;> simp [matJ, Matrix.conjTranspose_apply]

private noncomputable def phiC (U : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  matPᴴ * ext2 U * matP

private lemma phiC_one : phiC 1 = 1 := by
  simp [phiC, ext2_one, matP_conjT_mul_self]

private lemma phiC_neg (U : Matrix (Fin 4) (Fin 4) ℂ) : phiC (-U) = phiC U := by
  simp [phiC, ext2_neg]

private lemma phiC_mul (U V : Matrix (Fin 4) (Fin 4) ℂ) :
    phiC (U * V) = phiC U * phiC V := by
  unfold phiC; rw [ext2_mul]
  calc matPᴴ * (ext2 U * ext2 V) * matP
      = matPᴴ * ext2 U * (matP * matPᴴ) * ext2 V * matP := by
        rw [matP_mul_conjT]; simp [Matrix.mul_assoc]
    _ = (matPᴴ * ext2 U * matP) * (matPᴴ * ext2 V * matP) := by
        simp [Matrix.mul_assoc]

private lemma phiC_conjT (U : Matrix (Fin 4) (Fin 4) ℂ) :
    (phiC U)ᴴ = phiC Uᴴ := by
  simp [phiC, ext2_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma phiC_unitary {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : Uᴴ * U = 1) :
    (phiC U)ᴴ * phiC U = 1 := by
  rw [phiC_conjT, ← phiC_mul, hU, phiC_one]

private lemma phiC_orth {U : Matrix (Fin 4) (Fin 4) ℂ} (hdet : U.det = 1) :
    (phiC U)ᵀ * phiC U = 1 := by
  unfold phiC
  have hJ : (matPᴴ)ᵀ * matPᴴ = matJ := by
    calc (matPᴴ)ᵀ * matPᴴ = (matP * matPᵀ)ᴴ := by rw [Matrix.conjTranspose_mul]; rfl
      _ = matJᴴ := by rw [matP_mul_transpose]
      _ = matJ := matJ_conjT
  calc (matPᴴ * ext2 U * matP)ᵀ * (matPᴴ * ext2 U * matP)
      = matPᵀ * (ext2 U)ᵀ * ((matPᴴ)ᵀ * matPᴴ) * ext2 U * matP := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = matPᵀ * ((ext2 U)ᵀ * matJ * ext2 U) * matP := by
        rw [hJ]; simp [Matrix.mul_assoc]
    _ = matPᵀ * (U.det • matJ) * matP := by rw [ext2_transpose_J_mul]
    _ = matPᵀ * matJ * matP := by rw [hdet, one_smul]
    _ = 1 := matP_transpose_J_mul

private lemma phiC_real {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : Uᴴ * U = 1) (hdet : U.det = 1) :
    ∀ i j : Fin 6, (phiC U i j).im = 0 := by
  have h1 := phiC_unitary hU
  have h2 := phiC_orth hdet
  have heq : (phiC U)ᴴ = (phiC U)ᵀ := by
    calc (phiC U)ᴴ = (phiC U)ᴴ * 1 := (Matrix.mul_one _).symm
      _ = (phiC U)ᴴ * (phiC U * (phiC U)ᵀ) := by rw [mul_eq_one_comm.mp h2]
      _ = ((phiC U)ᴴ * phiC U) * (phiC U)ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (phiC U)ᵀ := by rw [h1, Matrix.one_mul]
  intro i j
  have hij := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M j i) heq
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, RCLike.star_def] at hij
  have him := congrArg Complex.im hij
  simp only [Complex.conj_im] at him
  linarith

private noncomputable def phiR (U : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => (phiC U i j).re

private lemma phiR_map_complex {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : Uᴴ * U = 1) (hdet : U.det = 1) :
    (phiR U).map Complex.ofRealHom = phiC U := by
  ext i j; apply Complex.ext
  · simp [phiR]
  · simp [phiR, phiC_real hU hdet i j]

private lemma phiR_one : phiR 1 = 1 := by
  ext i j; simp [phiR, phiC_one, Matrix.one_apply]; split_ifs <;> simp

private lemma phiR_neg (U : Matrix (Fin 4) (Fin 4) ℂ) : phiR (-U) = phiR U := by
  ext i j; simp [phiR, phiC_neg]

private lemma phiR_mul {U V : Matrix (Fin 4) (Fin 4) ℂ}
    (hU : Uᴴ * U = 1) (hUd : U.det = 1) (hV : Vᴴ * V = 1) (hVd : V.det = 1) :
    phiR (U * V) = phiR U * phiR V := by
  ext i j
  have hre := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => (M i j).re) (phiC_mul U V)
  simp only [phiR, Matrix.of_apply, Matrix.mul_apply, Complex.re_sum, Complex.mul_re] at hre ⊢
  rw [hre]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [phiC_real hU hUd i k, phiC_real hV hVd k j]; ring

private lemma phiR_orth {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : Uᴴ * U = 1) (hdet : U.det = 1) :
    (phiR U)ᵀ * phiR U = 1 := by
  have h := phiC_orth hdet
  rw [← phiR_map_complex hU hdet] at h
  ext i j
  have hre := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => (M i j).re) h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Complex.coe_algebraMap, Matrix.one_apply] at hre ⊢
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.re_sum] at hre
  by_cases hij : i = j <;> simpa [hij] using hre

-- 2-plane rotation matrix in SO(6)
private noncomputable def rot6 (a b : Fin 6) (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    if i = a ∧ j = a then Real.cos θ
    else if i = b ∧ j = b then Real.cos θ
    else if i = a ∧ j = b then -Real.sin θ
    else if i = b ∧ j = a then Real.sin θ
    else if i = j then 1
    else 0

private lemma exists_perm01 {a b : Fin 6} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 6), σ 0 = a ∧ σ 1 = b := by
  let σ1 := Equiv.swap (0 : Fin 6) a
  refine ⟨σ1.trans (Equiv.swap (σ1 1) b), ?_, by simp⟩
  simp only [Equiv.trans_apply]
  have h0 : σ1 0 = a := by simp [σ1]
  rw [h0]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; rw [← h0] at h
    have := σ1.injective h; norm_num at this
  · exact hab

private lemma rot6_submatrix_perm {a b : Fin 6} {σ : Equiv.Perm (Fin 6)}
    (h0 : σ 0 = a) (h1 : σ 1 = b) (θ : ℝ) :
    (rot6 a b θ).submatrix σ σ = rot6 0 1 θ := by
  ext i j
  have hi0 : σ i = a ↔ i = 0 := by rw [← h0]; exact σ.injective.eq_iff
  have hi1 : σ i = b ↔ i = 1 := by rw [← h1]; exact σ.injective.eq_iff
  have hj0 : σ j = a ↔ j = 0 := by rw [← h0]; exact σ.injective.eq_iff
  have hj1 : σ j = b ↔ j = 1 := by rw [← h1]; exact σ.injective.eq_iff
  simp only [Matrix.submatrix_apply, rot6, Matrix.of_apply, hi0, hi1, hj0, hj1, σ.injective.eq_iff]

private lemma rot6_01_mem_SO6 (θ : ℝ) : rot6 0 1 θ ∈ SO6 := by
  let B : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ :=
    Matrix.fromBlocks
      (Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]) 0 0 1
  let e : Fin 2 ⊕ Fin 4 ≃ Fin 6 := finSumFinEquiv
  have hB_eq : rot6 0 1 θ = B.submatrix e.symm e.symm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot6, B, e, finSumFinEquiv, Matrix.fromBlocks, Fin.addCases]
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    change (rot6 0 1 θ)ᵀ * rot6 0 1 θ = 1
    rw [hB_eq]
    have htr : (B.submatrix e.symm e.symm)ᵀ = Bᵀ.submatrix e.symm e.symm := rfl
    rw [htr, Matrix.submatrix_mul_equiv]
    have hB_orth : Bᵀ * B = 1 := by
      simp only [B, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.transpose_zero, Matrix.transpose_one, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, Matrix.one_mul]
      have h2 : (Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]])ᵀ *
          Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
          nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [h2, Matrix.fromBlocks_one]
    rw [hB_orth, Matrix.submatrix_one_equiv]
  · change (rot6 0 1 θ).det = 1
    rw [hB_eq]
    change (Matrix.reindex e e B).det = 1
    rw [Matrix.det_reindex_self]
    simp [B, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two]
    nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma rot6_mem_SO6 {a b : Fin 6} (hab : a ≠ b) (θ : ℝ) :
    rot6 a b θ ∈ SO6 := by
  obtain ⟨σ, h0, h1⟩ := exists_perm01 hab
  have hsub := rot6_submatrix_perm h0 h1 θ
  have hinv : rot6 a b θ = (rot6 0 1 θ).submatrix σ.symm σ.symm := by
    rw [← hsub]; ext i j; simp [Matrix.submatrix_apply]
  have hm := Matrix.mem_specialOrthogonalGroup_iff.mp (rot6_01_mem_SO6 θ)
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    change (rot6 a b θ)ᵀ * rot6 a b θ = 1
    rw [hinv]
    change (rot6 0 1 θ)ᵀ.submatrix σ.symm σ.symm * (rot6 0 1 θ).submatrix σ.symm σ.symm = 1
    have h01_orth : (rot6 0 1 θ)ᵀ * rot6 0 1 θ = 1 := Matrix.mem_unitaryGroup_iff'.mp hm.1
    rw [Matrix.submatrix_mul_equiv, h01_orth, Matrix.submatrix_one_equiv]
  · change (rot6 a b θ).det = 1
    rw [hinv]
    change (Matrix.reindex σ σ (rot6 0 1 θ)).det = 1
    rw [Matrix.det_reindex_self]; exact hm.2

private lemma rot6_det {a b : Fin 6} (hab : a ≠ b) (θ : ℝ) :
    (rot6 a b θ).det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp (rot6_mem_SO6 hab θ)).2

-- Diagonal SU(4) matrices
private noncomputable def diagSU4 (θ0 θ1 θ2 : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal
    ![Complex.exp (Complex.I * θ0), Complex.exp (Complex.I * θ1),
      Complex.exp (Complex.I * θ2), Complex.exp (Complex.I * -(θ0 + θ1 + θ2))]

private lemma diagSU4_mem (θ0 θ1 θ2 : ℝ) : diagSU4 θ0 θ1 θ2 ∈ SU4 := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    change (diagSU4 θ0 θ1 θ2)ᴴ * diagSU4 θ0 θ1 θ2 = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagSU4, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_four, Matrix.one_apply, ← Complex.exp_conj, ← Complex.exp_add] <;>
      (try ring_nf) <;> simp
  · simp [diagSU4, Matrix.det_diagonal, Fin.prod_univ_four, ← Complex.exp_add]
    ring_nf; simp

private lemma rot6_diag_prod (a b c : ℝ) :
    rot6 0 1 a * rot6 2 3 b * rot6 4 5 c =
      Matrix.of
        ![![Real.cos a, -Real.sin a, 0, 0, 0, 0],
          ![Real.sin a, Real.cos a, 0, 0, 0, 0],
          ![0, 0, Real.cos b, -Real.sin b, 0, 0],
          ![0, 0, Real.sin b, Real.cos b, 0, 0],
          ![0, 0, 0, 0, Real.cos c, -Real.sin c],
          ![0, 0, 0, 0, Real.sin c, Real.cos c]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot6, Matrix.mul_apply, Fin.sum_univ_six]

private lemma phiR_diag (θ0 θ1 θ2 : ℝ) :
    phiR (diagSU4 θ0 θ1 θ2) =
      rot6 0 1 (θ0 + θ1) * rot6 2 3 (θ0 + θ2) * rot6 4 5 (-(θ1 + θ2)) := by
  rw [rot6_diag_prod]
  have hgen : ∀ (s : ℂ) (w0 w1 w2 w3 : ℂ),
      s ^ 2 = 1 / 2 → (starRingEnd ℂ) s = s →
      w0 * w1 = Complex.exp (Complex.I * ((θ0 + θ1 : ℝ) : ℂ)) →
      w0 * w2 = Complex.exp (Complex.I * ((θ0 + θ2 : ℝ) : ℂ)) →
      w0 * w3 = Complex.exp (Complex.I * ((-(θ1 + θ2) : ℝ) : ℂ)) →
      w2 * w3 = Complex.exp (-(Complex.I * ((θ0 + θ1 : ℝ) : ℂ))) →
      w1 * w3 = Complex.exp (-(Complex.I * ((θ0 + θ2 : ℝ) : ℂ))) →
      w1 * w2 = Complex.exp (-(Complex.I * ((-(θ1 + θ2) : ℝ) : ℂ))) →
      (Matrix.of fun i j => ((matPGen s)ᴴ * ext2 (Matrix.diagonal ![w0, w1, w2, w3]) * matPGen s) i j |>.re) =
        Matrix.of
          ![![Real.cos (θ0 + θ1), -Real.sin (θ0 + θ1), 0, 0, 0, 0],
            ![Real.sin (θ0 + θ1), Real.cos (θ0 + θ1), 0, 0, 0, 0],
            ![0, 0, Real.cos (θ0 + θ2), -Real.sin (θ0 + θ2), 0, 0],
            ![0, 0, Real.sin (θ0 + θ2), Real.cos (θ0 + θ2), 0, 0],
            ![0, 0, 0, 0, Real.cos (-(θ1 + θ2)), -Real.sin (-(θ1 + θ2))],
            ![0, 0, 0, 0, Real.sin (-(θ1 + θ2)), Real.cos (-(θ1 + θ2))]] := by
    intro s w0 w1 w2 w3 hs hstar h01 h02 h03 h23 h13 h12
    have hD : ext2 (Matrix.diagonal ![w0, w1, w2, w3]) =
        Matrix.diagonal ![w0 * w1, w0 * w2, w0 * w3, w2 * w3, w1 * w3, w1 * w2] := by
      ext α β; fin_cases α <;> fin_cases β <;> simp [ext2, pairAt, Matrix.diagonal_apply]
    have hre_im : s.im = 0 := by
      have := congrArg Complex.im hstar; simp at this; linarith
    have hsre : s.re ^ 2 = 1 / 2 := by
      have := congrArg Complex.re hs; simp [sq, Complex.mul_re, hre_im] at this; rw [sq]; linarith
    have hsre' : s.re * s.re = 1 / 2 := by nlinarith [hsre]
    have hre : ∀ x : ℝ, (Complex.exp (Complex.I * x)).re = Real.cos x := by
      intro x; rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re x
    have him : ∀ x : ℝ, (Complex.exp (Complex.I * x)).im = Real.sin x := by
      intro x; rw [mul_comm]; exact Complex.exp_ofReal_mul_I_im x
    have hre' : ∀ x : ℝ, (Complex.exp (-(Complex.I * x))).re = Real.cos x := by
      intro x; rw [show -(Complex.I * (x : ℂ)) = Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring, hre, Real.cos_neg]
    have him' : ∀ x : ℝ, (Complex.exp (-(Complex.I * x))).im = -Real.sin x := by
      intro x; rw [show -(Complex.I * (x : ℂ)) = Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring, him, Real.sin_neg]
    have hmul_diag : ∀ (d : Fin 6 → ℂ) (i j : Fin 6),
        ((matPGen s)ᴴ * Matrix.diagonal d * matPGen s) i j =
          ∑ k : Fin 6, (starRingEnd ℂ) (matPGen s k i) * d k * matPGen s k j := fun d i j => by
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    have hre_01 : (w0 * w1).re = Real.cos (θ0 + θ1) := by rw [h01, hre]
    have him_01 : (w0 * w1).im = Real.sin (θ0 + θ1) := by rw [h01, him]
    have hre_02 : (w0 * w2).re = Real.cos (θ0 + θ2) := by rw [h02, hre]
    have him_02 : (w0 * w2).im = Real.sin (θ0 + θ2) := by rw [h02, him]
    have hre_03 : (w0 * w3).re = Real.cos (-(θ1 + θ2)) := by rw [h03, hre]
    have him_03 : (w0 * w3).im = Real.sin (-(θ1 + θ2)) := by rw [h03, him]
    have hre_23 : (w2 * w3).re = Real.cos (θ0 + θ1) := by rw [h23, hre']
    have him_23 : (w2 * w3).im = -Real.sin (θ0 + θ1) := by rw [h23, him']
    have hre_13 : (w1 * w3).re = Real.cos (θ0 + θ2) := by rw [h13, hre']
    have him_13 : (w1 * w3).im = -Real.sin (θ0 + θ2) := by rw [h13, him']
    have hre_12 : (w1 * w2).re = Real.cos (-(θ1 + θ2)) := by rw [h12, hre']
    have him_12 : (w1 * w2).im = -Real.sin (-(θ1 + θ2)) := by rw [h12, him']
    rw [hD]
    ext i j
    change (((matPGen s)ᴴ * Matrix.diagonal ![w0 * w1, w0 * w2, w0 * w3, w2 * w3, w1 * w3, w1 * w2] *
      matPGen s) i j).re = _
    rw [hmul_diag, Fin.sum_univ_six]
    fin_cases i <;> fin_cases j <;>
      simp only [matPGen, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, hstar, map_zero, map_neg, map_mul,
        Complex.conj_I, mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_neg, neg_neg,
        Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.add_im, Complex.mul_im,
        Complex.neg_im, Complex.I_re, Complex.I_im, hre_im,
        hre_01, him_01, hre_02, him_02, hre_03, him_03,
        hre_23, him_23, hre_13, him_13, hre_12, him_12,
        sub_zero, zero_sub] <;>
      try norm_num
    all_goals
      ring_nf
      simp only [hsre, hsre', hre_im, one_div]
      ring
  exact hgen (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
    (Complex.exp (Complex.I * θ0)) (Complex.exp (Complex.I * θ1))
    (Complex.exp (Complex.I * θ2)) (Complex.exp (Complex.I * -(θ0 + θ1 + θ2)))
    sq_inv_sqrt2 (by simp)
    (by rw [← Complex.exp_add]; congr 1; push_cast; ring)
    (by rw [← Complex.exp_add]; congr 1; push_cast; ring)
    (by rw [← Complex.exp_add]; congr 1; push_cast; ring)
    (by rw [← Complex.exp_add]; congr 1; push_cast; ring)
    (by rw [← Complex.exp_add]; congr 1; push_cast; ring)
    (by rw [← Complex.exp_add]; congr 1; push_cast; ring)

-- Unitary diagonalization of any U ∈ SU(4)
private lemma exists_unitary_eigenbasis :
    ∀ (k : ℕ) (U : Matrix (Fin 4) (Fin 4) ℂ), Uᴴ * U = 1 →
      ∀ (S : Submodule ℂ (EuclideanSpace ℂ (Fin 4))),
        Module.finrank ℂ S = k →
        (∀ x ∈ S, Matrix.toEuclideanLin U x ∈ S) →
        (∀ x ∈ S, Matrix.toEuclideanLin Uᴴ x ∈ S) →
        ∃ (b : OrthonormalBasis (Fin k) ℂ S) (μ : Fin k → ℂ),
          ∀ i : Fin k, Matrix.toEuclideanLin U (b i : EuclideanSpace ℂ (Fin 4)) =
            μ i • (b i : EuclideanSpace ℂ (Fin 4)) := by
  intro k
  induction k with
  | zero =>
    intro U _ S hfin _ _
    have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp hfin
    refine ⟨OrthonormalBasis.mkOfOrthogonalEqBot (v := Fin.elim0)
      (by simp [orthonormal_iff_ite]) ?_, Fin.elim0, fun i => i.elim0⟩
    rw [Submodule.eq_bot_iff]; intro x _
    have hx : (x : EuclideanSpace ℂ (Fin 4)) ∈ (⊥ : Submodule ℂ _) := hbot ▸ x.2
    exact Subtype.ext ((Submodule.mem_bot ℂ).mp hx)
  | succ k ih =>
    intro U hU S hfin hinv hinvA
    have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
    set T : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) := Matrix.toEuclideanLin U
    set TA : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) := Matrix.toEuclideanLin Uᴴ
    have hT_TA : ∀ x, TA (T x) = x := fun x => by
      ext i
      change ((Uᴴ *ᵥ (U *ᵥ x)) i) = x i
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    have hTA_T : ∀ x, T (TA x) = x := fun x => by
      ext i
      change ((U *ᵥ (Uᴴ *ᵥ x)) i) = x i
      rw [Matrix.mulVec_mulVec, hUR, Matrix.one_mulVec]
    have hinner_adj : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, TA y⟫_ℂ := fun x y => by
      simp [EuclideanSpace.inner_eq_star_dotProduct, T, TA, Matrix.toEuclideanLin_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hnorm_T : ∀ x, ‖T x‖ = ‖x‖ := fun x => by
      have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
        have h' : ⟪T x, T x⟫_ℂ = ⟪x, x⟫_ℂ := by
          have := hinner_adj x (T x); rw [hT_TA] at this; exact this
        have hre := congrArg Complex.re h'
        simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hre
      nlinarith [norm_nonneg (T x), norm_nonneg x]
    set TS : Module.End ℂ S := T.restrict hinv
    haveI : Nontrivial S := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ S)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue TS
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    have hv_ne : v ≠ 0 := hv.2
    have hv_T : T (v : EuclideanSpace ℂ (Fin 4)) = μ • (v : EuclideanSpace ℂ (Fin 4)) :=
      congrArg Subtype.val hv.apply_eq_smul
    have hv_norm_pos : 0 < ‖(v : EuclideanSpace ℂ (Fin 4))‖ :=
      norm_pos_iff.mpr (fun h => hv_ne (Subtype.ext h))
    set u : EuclideanSpace ℂ (Fin 4) := ((‖(v : EuclideanSpace ℂ (Fin 4))‖ : ℂ)⁻¹) • (v : EuclideanSpace ℂ (Fin 4))
    have hu_S : u ∈ S := S.smul_mem _ v.2
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_norm_pos.le,
        inv_mul_cancel₀ hv_norm_pos.ne']
    have hu_T : T u = μ • u := by
      dsimp only [u]; rw [map_smul, hv_T, smul_comm]
    have hμ_norm : ‖μ‖ = 1 := by
      have := hnorm_T u; rw [hu_T, norm_smul, hu_norm, mul_one] at this; exact this
    have hμ_ne : μ ≠ 0 := fun h => by simp [h] at hμ_norm
    have hu_TA : TA u = μ⁻¹ • u := by
      have h1 := hT_TA u; rw [hu_T, map_smul] at h1
      calc TA u = μ⁻¹ • (μ • TA u) := by rw [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
        _ = μ⁻¹ • u := by rw [h1]
    set S' : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) := S ⊓ (Submodule.span ℂ {u})ᗮ
    have hS'_inv : ∀ x ∈ S', T x ∈ S' := fun x ⟨hxS, hxO⟩ => by
      refine ⟨hinv x hxS, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_⟩
      have hx0 : ⟪x, u⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hxO
      have h1 : ⟪T x, u⟫_ℂ = ⟪x, TA u⟫_ℂ := hinner_adj x u
      rw [h1, hu_TA, inner_smul_right, hx0, mul_zero]
    have hS'_invA : ∀ x ∈ S', TA x ∈ S' := fun x ⟨hxS, hxO⟩ => by
      refine ⟨hinvA x hxS, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_⟩
      have hx0 : ⟪x, u⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hxO
      have h1 : ⟪TA x, u⟫_ℂ = ⟪x, T u⟫_ℂ := by
        have h' : ⟪TA x, u⟫_ℂ = ⟪T (TA x), T u⟫_ℂ := by
          have ha := hinner_adj (TA x) (T u); rw [hT_TA] at ha; exact ha.symm
        rwa [hTA_T] at h'
      rw [h1, hu_T, inner_smul_right, hx0, mul_zero]
    have hS'_fin : Module.finrank ℂ S' = k := by
      have hsup : Submodule.span ℂ {u} ⊔ S' = S := by
        apply le_antisymm
        · exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_S)) inf_le_left
        · intro x hxS
          set c : ℂ := ⟪u, x⟫_ℂ
          have hx1 : c • u ∈ Submodule.span ℂ {u} := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
          have hx2 : x - c • u ∈ S' := by
            refine ⟨S.sub_mem hxS (S.smul_mem _ hu_S),
              Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_⟩
            have hux : ⟪u, x - c • u⟫_ℂ = 0 := by
              rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]; simp [c]
            rw [← inner_conj_symm, hux, map_zero]
          rw [show x = c • u + (x - c • u) by abel]
          exact Submodule.add_mem_sup hx1 hx2
      have hdisj : Disjoint (Submodule.span ℂ {u}) S' := by
        rw [Submodule.disjoint_def]
        intro x hx1 hx2
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
        have h0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hx2.2
        rw [inner_smul_left, inner_self_eq_norm_sq_to_K, hu_norm] at h0
        simp at h0; simp [h0]
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ {u}) S'
      rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at hsum
      have hu1 : Module.finrank ℂ (Submodule.span ℂ {u}) = 1 :=
        finrank_span_singleton (fun h => by simp [h] at hu_norm)
      omega
    obtain ⟨b', μ', hb'⟩ := ih U hU S' hS'_fin hS'_inv hS'_invA
    let vf : Fin (k + 1) → S := Fin.cons ⟨u, hu_S⟩ fun i => ⟨(b' i : EuclideanSpace ℂ (Fin 4)), (b' i).2.1⟩
    have horth : Orthonormal ℂ vf := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [vf, inner_self_eq_norm_sq_to_K, hu_norm]
      · change ⟪u, (b' j' : EuclideanSpace ℂ (Fin 4))⟫_ℂ = if (0 : Fin (k + 1)) = j'.succ then 1 else 0
        rw [if_neg (Fin.succ_ne_zero j').symm]
        have hmem := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b' j').2.2
        rw [← inner_conj_symm, hmem, map_zero]
      · change ⟪(b' i' : EuclideanSpace ℂ (Fin 4)), u⟫_ℂ = if i'.succ = (0 : Fin (k + 1)) then 1 else 0
        rw [if_neg (Fin.succ_ne_zero i')]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b' i').2.2
      · simp only [vf, Fin.cons_succ, Fin.succ_inj]
        exact (orthonormal_iff_ite.mp b'.orthonormal) i' j'
    refine ⟨OrthonormalBasis.mkOfOrthogonalEqBot horth ?_, Fin.cons μ μ', ?_⟩
    · rw [Submodule.eq_bot_iff]
      intro x hx
      have hxS' : (x : EuclideanSpace ℂ (Fin 4)) ∈ S' := by
        refine ⟨x.2, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_⟩
        have h0 := (Submodule.mem_orthogonal _ _).mp hx (vf 0) (Submodule.subset_span ⟨0, rfl⟩)
        change ⟪u, (x : EuclideanSpace ℂ (Fin 4))⟫_ℂ = 0 at h0
        rw [← inner_conj_symm, h0, map_zero]
      have hxs : ∀ i' : Fin k, ⟪b' i', (⟨(x : EuclideanSpace ℂ (Fin 4)), hxS'⟩ : S')⟫_ℂ = 0 := fun i' => by
        have h0 := (Submodule.mem_orthogonal _ _).mp hx (vf i'.succ) (Submodule.subset_span ⟨i'.succ, rfl⟩)
        simpa [vf] using h0
      have hx0 : (⟨(x : EuclideanSpace ℂ (Fin 4)), hxS'⟩ : S') = 0 := by
        rw [← b'.sum_repr' ⟨(x : EuclideanSpace ℂ (Fin 4)), hxS'⟩]; simp [hxs]
      exact Subtype.ext (congrArg (Subtype.val : S' → EuclideanSpace ℂ (Fin 4)) hx0)
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [vf, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, hu_T]
      · simp only [vf, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, Fin.cons_succ]; exact hb' i'

private lemma exists_su4_diag {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : U ∈ SU4) :
    ∃ (W : Matrix (Fin 4) (Fin 4) ℂ) (θ0 θ1 θ2 : ℝ),
      W ∈ SU4 ∧ U = W * diagSU4 θ0 θ1 θ2 * Wᴴ := by
  have hm := Matrix.mem_specialUnitaryGroup_iff.mp hU
  have hunit : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hm.1
  have hdet : U.det = 1 := hm.2
  have hfin : Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 4))) = 4 := by simp
  obtain ⟨b, μ, hb⟩ := exists_unitary_eigenbasis 4 U hunit ⊤ hfin (fun _ _ => trivial) (fun _ _ => trivial)
  have he_ex : ∃ e : OrthonormalBasis (Fin 4) ℂ (EuclideanSpace ℂ (Fin 4)),
      ∀ i : Fin 4, e i = (b i : EuclideanSpace ℂ (Fin 4)) := by
    have horth : Orthonormal ℂ (fun i => (b i : EuclideanSpace ℂ (Fin 4))) := by
      simpa [orthonormal_iff_ite] using orthonormal_iff_ite.mp b.orthonormal
    have hsp : (Submodule.span ℂ (Set.range (fun i => (b i : EuclideanSpace ℂ (Fin 4)))))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x hx
      have hxs : ∀ i : Fin 4, ⟪b i, (⟨x, trivial⟩ : (⊤ : Submodule ℂ _))⟫_ℂ = 0 := fun i =>
        (Submodule.mem_orthogonal _ _).mp hx (b i) (Submodule.subset_span ⟨i, rfl⟩)
      have hx0 : (⟨x, trivial⟩ : (⊤ : Submodule ℂ _)) = 0 := by
        rw [← b.sum_repr' ⟨x, trivial⟩]; simp [hxs]
      exact congrArg (Subtype.val : (⊤ : Submodule ℂ _) → EuclideanSpace ℂ (Fin 4)) hx0
    exact ⟨OrthonormalBasis.mkOfOrthogonalEqBot horth hsp, fun i => by
      simp [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]⟩
  obtain ⟨e, he_val⟩ := he_ex
  have hW0_ex : ∃ W0 : Matrix (Fin 4) (Fin 4) ℂ,
      W0ᴴ * W0 = 1 ∧ (∀ k j : Fin 4, W0 k j = (e j) k) := by
    let W0 : Matrix (Fin 4) (Fin 4) ℂ :=
      (EuclideanSpace.basisFun (Fin 4) ℂ).toBasis.toMatrix e.toBasis
    have hW0_mem : W0 ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
      OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ _
    exact ⟨W0, Matrix.mem_unitaryGroup_iff'.mp hW0_mem, fun k j => by
      simp [W0, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]⟩
  obtain ⟨W0, hW0_u, hcol⟩ := hW0_ex
  have hW0_d : ‖W0.det‖ = 1 := by
    have h := congrArg Matrix.det hW0_u
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
    have hre : Complex.normSq W0.det = 1 := by
      have h' := congrArg Complex.re h
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at h'
      exact h'
    rw [Complex.normSq_eq_norm_sq] at hre
    nlinarith [norm_nonneg W0.det]
  have hW0_d_ne : W0.det ≠ 0 := fun h => by simp [h] at hW0_d
  let Dscale : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![W0.det⁻¹, 1, 1, 1]
  have hDs_u : Dscaleᴴ * Dscale = 1 := by
    ext i j
    have hmul : star W0.det⁻¹ * W0.det⁻¹ = 1 := by
      rw [star_inv₀, ← mul_inv, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hW0_d]
      norm_num
    have hmul' : ((starRingEnd ℂ) W0.det)⁻¹ * W0.det⁻¹ = 1 := by
      simpa [Complex.star_def, star_inv₀] using hmul
    fin_cases i <;> fin_cases j <;>
      simp [Dscale, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_four, Matrix.one_apply, hmul']
  let W : Matrix (Fin 4) (Fin 4) ℂ := W0 * Dscale
  have hW_mem : W ∈ SU4 := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff']
      change (W0 * Dscale)ᴴ * (W0 * Dscale) = 1
      calc (W0 * Dscale)ᴴ * (W0 * Dscale)
          = Dscaleᴴ * (W0ᴴ * W0) * Dscale := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hW0_u, Matrix.mul_one, hDs_u]
    · simp [W, Dscale, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four, hW0_d_ne]
  have hUW0 : U * W0 = W0 * Matrix.diagonal μ := by
    ext i j
    have heig : (U *ᵥ (e j).ofLp) i = μ j * (e j) i := by
      rw [he_val j]
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 4) => v i) (hb j)
      simpa [Matrix.toEuclideanLin_apply] using this
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcol]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using heig
  have hUeq : U = W * Matrix.diagonal μ * Wᴴ := by
    have hW_u : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hW_mem).1
    have hW_r : W * Wᴴ = 1 := mul_eq_one_comm.mp hW_u
    have hcomm : Matrix.diagonal μ * Dscale = Dscale * Matrix.diagonal μ := by
      change Matrix.diagonal μ * Matrix.diagonal ![W0.det⁻¹, 1, 1, 1] =
        Matrix.diagonal ![W0.det⁻¹, 1, 1, 1] * Matrix.diagonal μ
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact mul_comm _ _
    have hUW : U * W = W * Matrix.diagonal μ := by
      calc U * W = (U * W0) * Dscale := by simp [W, Matrix.mul_assoc]
        _ = W0 * (Matrix.diagonal μ * Dscale) := by rw [hUW0, Matrix.mul_assoc]
        _ = W0 * (Dscale * Matrix.diagonal μ) := by rw [hcomm]
        _ = W * Matrix.diagonal μ := by simp [W, Matrix.mul_assoc]
    calc U = U * (W * Wᴴ) := by rw [hW_r, Matrix.mul_one]
      _ = (U * W) * Wᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = W * Matrix.diagonal μ * Wᴴ := by rw [hUW]
  have hμ_norm : ∀ k : Fin 4, ‖μ k‖ = 1 := fun k => by
    have hnorm1 : ‖(b k : EuclideanSpace ℂ (Fin 4))‖ = 1 := b.orthonormal.1 k
    have hdot : ⟪Matrix.toEuclideanLin U (b k : EuclideanSpace ℂ (Fin 4)),
        Matrix.toEuclideanLin U (b k : EuclideanSpace ℂ (Fin 4))⟫_ℂ =
        ⟪(b k : EuclideanSpace ℂ (Fin 4)), (b k : EuclideanSpace ℂ (Fin 4))⟫_ℂ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin_apply]
      rw [dotProduct_comm (U *ᵥ (b k).1.ofLp), Matrix.star_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, hunit, Matrix.vecMul_one, dotProduct_comm]
    have hsq : ‖μ k‖ ^ 2 = 1 := by
      rw [hb k, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm1] at hdot
      have hdot' : μ k * (starRingEnd ℂ) (μ k) = 1 := by
        simpa [mul_comm] using hdot
      have hre := congrArg Complex.re hdot'
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] at hre
      exact hre
    nlinarith [norm_nonneg (μ k)]
  have hμ_prod : μ 0 * μ 1 * μ 2 * μ 3 = 1 := by
    have h := congrArg Matrix.det hUeq
    rw [hdet, Matrix.det_mul, Matrix.det_mul, (Matrix.mem_specialUnitaryGroup_iff.mp hW_mem).2,
      Matrix.det_conjTranspose, (Matrix.mem_specialUnitaryGroup_iff.mp hW_mem).2,
      Matrix.det_diagonal, Fin.prod_univ_four] at h
    simpa [mul_assoc] using h.symm
  let θ0 := (μ 0).arg
  let θ1 := (μ 1).arg
  let θ2 := (μ 2).arg
  have harg : ∀ k : Fin 4, Complex.exp (Complex.I * (μ k).arg) = μ k := fun k => by
    have h := Complex.norm_mul_exp_arg_mul_I (μ k)
    rw [hμ_norm k, Complex.ofReal_one, one_mul, mul_comm] at h; exact h
  have hdiag : Matrix.diagonal μ = diagSU4 θ0 θ1 θ2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagSU4, Matrix.diagonal_apply, harg, θ0, θ1, θ2]
    have h012 : Complex.exp (Complex.I * θ0) * Complex.exp (Complex.I * θ1) *
        Complex.exp (Complex.I * θ2) * Complex.exp (Complex.I * -(θ0 + θ1 + θ2)) = 1 := by
      simp only [← Complex.exp_add]
      rw [show Complex.I * θ0 + Complex.I * θ1 + Complex.I * θ2 + Complex.I * -(θ0 + θ1 + θ2) = 0 by ring,
        Complex.exp_zero]
    rw [harg 0, harg 1, harg 2] at h012
    have hne : μ 0 * μ 1 * μ 2 ≠ 0 := fun h => by
      rw [h, zero_mul] at hμ_prod; exact zero_ne_one hμ_prod
    have h3eq : Complex.exp (Complex.I * -(↑θ0 + ↑θ1 + ↑θ2)) =
        Complex.exp (Complex.I * (-↑(μ 2).arg + (-↑(μ 1).arg + -↑(μ 0).arg))) := by
      congr 1; ring
    exact mul_left_cancel₀ hne (by rw [hμ_prod, ← h3eq, h012])
  rw [hdiag] at hUeq
  exact ⟨W, θ0, θ1, θ2, hW_mem, hUeq⟩

private lemma phiR_det_diag (θ0 θ1 θ2 : ℝ) :
    (phiR (diagSU4 θ0 θ1 θ2)).det = 1 := by
  rw [phiR_diag, Matrix.det_mul, Matrix.det_mul,
    rot6_det (by decide) _, rot6_det (by decide) _, rot6_det (by decide) _]
  norm_num

private lemma phiR_mem_SO6 {U : SU4} : phiR U.1 ∈ SO6 := by
  have hm := Matrix.mem_specialUnitaryGroup_iff.mp U.2
  have hU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hm.1
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    change (phiR U.1)ᵀ * phiR U.1 = 1
    exact phiR_orth hU hm.2
  obtain ⟨W, θ0, θ1, θ2, hWm, hUeq⟩ := exists_su4_diag U.2
  have hW_m := Matrix.mem_specialUnitaryGroup_iff.mp hWm
  have hW_u : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_m.1
  have hW_hu : (Wᴴ)ᴴ * Wᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hW_u
  have hW_hd : Wᴴ.det = 1 := by rw [Matrix.det_conjTranspose, hW_m.2]; simp
  have hD_m := Matrix.mem_specialUnitaryGroup_iff.mp (diagSU4_mem θ0 θ1 θ2)
  have hD_u : (diagSU4 θ0 θ1 θ2)ᴴ * diagSU4 θ0 θ1 θ2 = 1 := Matrix.mem_unitaryGroup_iff'.mp hD_m.1
  have hWD_u : (W * diagSU4 θ0 θ1 θ2)ᴴ * (W * diagSU4 θ0 θ1 θ2) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW_u, Matrix.one_mul, hD_u]
  have hWD_d : (W * diagSU4 θ0 θ1 θ2).det = 1 := by rw [Matrix.det_mul, hW_m.2, hD_m.2, mul_one]
  rw [hUeq, phiR_mul hWD_u hWD_d hW_hu hW_hd, phiR_mul hW_u hW_m.2 hD_u hD_m.2,
    Matrix.det_mul, Matrix.det_mul, phiR_det_diag, mul_one]
  have hinv : phiR Wᴴ = (phiR W)ᵀ := by
    have h1 := phiC_conjT W
    rw [← phiR_map_complex hW_u hW_m.2] at h1
    ext i j
    have hre := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => (M i j).re) h1
    simpa [phiR, Matrix.conjTranspose_apply, Matrix.transpose_apply] using hre.symm
  rw [hinv, Matrix.det_transpose]
  have horth := congrArg Matrix.det (phiR_orth hW_u hW_m.2)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at horth
  exact horth

private noncomputable def phi : SU4 →* SO6 where
  toFun U := ⟨phiR U.1, phiR_mem_SO6⟩
  map_one' := Subtype.ext phiR_one
  map_mul' U V := by
    apply Subtype.ext
    have hU := Matrix.mem_specialUnitaryGroup_iff.mp U.2
    have hV := Matrix.mem_specialUnitaryGroup_iff.mp V.2
    exact phiR_mul (Matrix.mem_unitaryGroup_iff'.mp hU.1) hU.2
      (Matrix.mem_unitaryGroup_iff'.mp hV.1) hV.2

private lemma phi_ker_iff (U : SU4) :
    phi U = 1 ↔ (U : Matrix (Fin 4) (Fin 4) ℂ) = 1 ∨ (U : Matrix (Fin 4) (Fin 4) ℂ) = -1 := by
  constructor
  · intro h
    have hR : phiR U.1 = 1 := congrArg Subtype.val h
    have hm := Matrix.mem_specialUnitaryGroup_iff.mp U.2
    have hC : phiC U.1 = 1 := by
      rw [← phiR_map_complex (Matrix.mem_unitaryGroup_iff'.mp hm.1) hm.2, hR]
      ext i j; simp [Matrix.one_apply]
    obtain ⟨W, θ0, θ1, θ2, hWm, hUeq⟩ := exists_su4_diag U.2
    have hW_m := Matrix.mem_specialUnitaryGroup_iff.mp hWm
    have hW_u : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_m.1
    have hD_C : phiC (diagSU4 θ0 θ1 θ2) = 1 := by
      have h1 : phiC W * phiC (diagSU4 θ0 θ1 θ2) * (phiC W)ᴴ = 1 := by
        rw [phiC_conjT, ← phiC_mul, ← phiC_mul, ← hUeq, hC]
      have hWu := phiC_unitary hW_u
      calc phiC (diagSU4 θ0 θ1 θ2)
          = ((phiC W)ᴴ * phiC W) * phiC (diagSU4 θ0 θ1 θ2) * ((phiC W)ᴴ * phiC W) := by
            rw [hWu, Matrix.one_mul, Matrix.mul_one]
        _ = (phiC W)ᴴ * (phiC W * phiC (diagSU4 θ0 θ1 θ2) * (phiC W)ᴴ) * phiC W := by
            simp [Matrix.mul_assoc]
        _ = 1 := by rw [h1, Matrix.mul_one, hWu]
    have hE : ext2 (diagSU4 θ0 θ1 θ2) = 1 := by
      calc ext2 (diagSU4 θ0 θ1 θ2)
          = (matP * matPᴴ) * ext2 (diagSU4 θ0 θ1 θ2) * (matP * matPᴴ) := by
            rw [matP_mul_conjT, Matrix.one_mul, Matrix.mul_one]
        _ = matP * phiC (diagSU4 θ0 θ1 θ2) * matPᴴ := by simp [phiC, Matrix.mul_assoc]
        _ = 1 := by rw [hD_C, Matrix.mul_one, matP_mul_conjT]
    set z0 := Complex.exp (Complex.I * θ0)
    set z1 := Complex.exp (Complex.I * θ1)
    set z2 := Complex.exp (Complex.I * θ2)
    set z3 := Complex.exp (Complex.I * -(θ0 + θ1 + θ2))
    have h01 : z0 * z1 = 1 := by simpa [ext2, pairAt, diagSU4, z0, z1] using congrArg (fun M => M 0 0) hE
    have h02 : z0 * z2 = 1 := by simpa [ext2, pairAt, diagSU4, z0, z2] using congrArg (fun M => M 1 1) hE
    have h03 : z0 * z3 = 1 := by simpa [ext2, pairAt, diagSU4, z0, z3] using congrArg (fun M => M 2 2) hE
    have h12 : z1 * z2 = 1 := by simpa [ext2, pairAt, diagSU4, z1, z2] using congrArg (fun M => M 5 5) hE
    have heq12 : z1 = z2 := mul_left_cancel₀ (Complex.exp_ne_zero _) (h01.trans h02.symm)
    have heq01 : z0 = z1 := mul_right_cancel₀ (Complex.exp_ne_zero _) (h02.trans h12.symm)
    have heq31 : z3 = z1 := mul_left_cancel₀ (Complex.exp_ne_zero _) (h03.trans h01.symm)
    have hsq : z0 ^ 2 = 1 := by
      have h00 : z0 * z0 = 1 := by simpa [heq01] using h01
      simpa [sq] using h00
    have hD_pm : diagSU4 θ0 θ1 θ2 = 1 ∨ diagSU4 θ0 θ1 θ2 = -1 := by
      rcases sq_eq_one_iff.mp hsq with hz | hz
      · left; ext i j; fin_cases i <;> fin_cases j <;>
          simp [diagSU4, z0, z1, z2, z3] at heq01 heq12 heq31 hz ⊢ <;> simp_all
      · right; ext i j; fin_cases i <;> fin_cases j <;>
          simp [diagSU4, z0, z1, z2, z3] at heq01 heq12 heq31 hz ⊢ <;> simp_all
    have hWr : W * Wᴴ = 1 := mul_eq_one_comm.mp hW_u
    rcases hD_pm with hD | hD
    · left; rw [hUeq, hD, Matrix.mul_one, hWr]
    · right; rw [hUeq, hD, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hWr]
  · intro h; apply Subtype.ext
    rcases h with h1 | h1
    · change phiR U.1 = 1; rw [h1, phiR_one]
    · change phiR U.1 = 1; rw [h1, phiR_neg, phiR_one]

-- Surjectivity generators
private lemma rot6_zero {a b : Fin 6} (hab : a ≠ b) : rot6 a b 0 = 1 := by
  ext i j
  by_cases h1 : i = a <;> by_cases h2 : j = a <;> by_cases h3 : i = b <;> by_cases h4 : j = b <;>
    simp_all [rot6, Matrix.one_apply, Ne.symm hab]

private lemma rot6_01_mem_range (θ : ℝ) : ⟨rot6 0 1 θ, rot6_mem_SO6 (by decide) θ⟩ ∈ phi.range := by
  refine ⟨⟨diagSU4 (θ / 2) (θ / 2) (-(θ / 2)), diagSU4_mem _ _ _⟩, Subtype.ext ?_⟩
  change phiR (diagSU4 (θ / 2) (θ / 2) (-(θ / 2))) = rot6 0 1 θ
  rw [phiR_diag, show θ / 2 + θ / 2 = θ by ring, show θ / 2 + -(θ / 2) = 0 by ring,
    neg_zero, rot6_zero (by decide), rot6_zero (by decide),
    Matrix.mul_one, Matrix.mul_one]

private lemma rot6_23_mem_range (θ : ℝ) : ⟨rot6 2 3 θ, rot6_mem_SO6 (by decide) θ⟩ ∈ phi.range := by
  refine ⟨⟨diagSU4 (θ / 2) (-(θ / 2)) (θ / 2), diagSU4_mem _ _ _⟩, Subtype.ext ?_⟩
  change phiR (diagSU4 (θ / 2) (-(θ / 2)) (θ / 2)) = rot6 2 3 θ
  rw [phiR_diag, show θ / 2 + -(θ / 2) = 0 by ring, show θ / 2 + θ / 2 = θ by ring,
    show -(-(θ / 2) + θ / 2) = 0 by ring, rot6_zero (by decide), rot6_zero (by decide),
    Matrix.one_mul, Matrix.mul_one]

private lemma rot6_45_mem_range (θ : ℝ) : ⟨rot6 4 5 θ, rot6_mem_SO6 (by decide) θ⟩ ∈ phi.range := by
  refine ⟨⟨diagSU4 (θ / 2) (-(θ / 2)) (-(θ / 2)), diagSU4_mem _ _ _⟩, Subtype.ext ?_⟩
  change phiR (diagSU4 (θ / 2) (-(θ / 2)) (-(θ / 2))) = rot6 4 5 θ
  rw [phiR_diag, show θ / 2 + -(θ / 2) = 0 by ring,
    show -(-(θ / 2) + -(θ / 2)) = θ by ring, rot6_zero (by decide), rot6_zero (by decide),
    Matrix.one_mul, Matrix.one_mul]

private noncomputable def g01g23 (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let c : ℂ := Real.cos (θ / 2)
  let s : ℂ := Real.sin (θ / 2)
  Matrix.of
    ![![c, -s, 0, 0], ![s, c, 0, 0], ![0, 0, c, -s], ![0, 0, s, c]]

private lemma g01g23_mem (θ : ℝ) : g01g23 θ ∈ SU4 := by
  let R2 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ)],
      ![(Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]]
  let B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks R2 0 0 R2
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have hB_eq : g01g23 θ = B.submatrix e.symm e.symm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g01g23, B, R2, e, finSumFinEquiv, Matrix.fromBlocks, Fin.addCases]
  have hscC : (Real.sin (θ / 2) : ℂ) ^ 2 + (Real.cos (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (θ / 2)
  have hR2_u : R2ᴴ * R2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
    · linear_combination hscC
    · ring
    · ring
    · linear_combination hscC
  have hR2_d : R2.det = 1 := by
    simp only [R2, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linear_combination hscC
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    change (g01g23 θ)ᴴ * g01g23 θ = 1
    rw [hB_eq]
    have htr : (B.submatrix e.symm e.symm)ᴴ = Bᴴ.submatrix e.symm e.symm := rfl
    rw [htr, Matrix.submatrix_mul_equiv]
    have hBu : Bᴴ * B = 1 := by
      simp only [B, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        hR2_u, Matrix.fromBlocks_one]
    rw [hBu, Matrix.submatrix_one_equiv]
  · change (g01g23 θ).det = 1
    rw [hB_eq]
    change (Matrix.reindex e e B).det = 1
    rw [Matrix.det_reindex_self]
    simp [B, hR2_d]

private lemma rot6_24_mem_range (θ : ℝ) : ⟨rot6 2 4 θ, rot6_mem_SO6 (by decide) θ⟩ ∈ phi.range := by
  refine ⟨⟨g01g23 θ, g01g23_mem θ⟩, Subtype.ext ?_⟩
  have hgen : ∀ (s : ℂ) (c sn : ℝ), s ^ 2 = 1 / 2 → (starRingEnd ℂ) s = s →
      sn ^ 2 + c ^ 2 = 1 → c ^ 2 - sn ^ 2 = Real.cos θ → 2 * sn * c = Real.sin θ →
      (Matrix.of fun i j => ((matPGen s)ᴴ * ext2 (Matrix.of
        ![![(c : ℂ), -(sn : ℂ), 0, 0], ![(sn : ℂ), (c : ℂ), 0, 0],
          ![0, 0, (c : ℂ), -(sn : ℂ)], ![0, 0, (sn : ℂ), (c : ℂ)]]) * matPGen s) i j |>.re) =
        rot6 2 4 θ := by
    intro s c sn hs hstar hsq hcos hsin
    set M : Matrix (Fin 6) (Fin 6) ℂ := ext2 (Matrix.of
      ![![(c : ℂ), -(sn : ℂ), 0, 0], ![(sn : ℂ), (c : ℂ), 0, 0],
        ![0, 0, (c : ℂ), -(sn : ℂ)], ![0, 0, (sn : ℂ), (c : ℂ)]])
    have hM : M = Matrix.of
        ![![1, 0, 0, 0, 0, 0],
          ![0, (c : ℂ)^2, -(c : ℂ)*sn, 0, (sn : ℂ)^2, -(sn : ℂ)*c],
          ![0, (c : ℂ)*sn, (c : ℂ)^2, 0, -(sn : ℂ)*c, -(sn : ℂ)^2],
          ![0, 0, 0, 1, 0, 0],
          ![0, (sn : ℂ)^2, (sn : ℂ)*c, 0, (c : ℂ)^2, (c : ℂ)*sn],
          ![0, (sn : ℂ)*c, -(sn : ℂ)^2, 0, -(c : ℂ)*sn, (c : ℂ)^2]] := by
      have hcs : (c : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
          show c ^ 2 + sn ^ 2 = 1 by linarith [hsq], Complex.ofReal_one]
      ext α β; fin_cases α <;> fin_cases β <;>
        simp [M, ext2, pairAt]
      all_goals first | ring1 | linear_combination hcs
    have hre_im : s.im = 0 := by
      have := congrArg Complex.im hstar; simp at this; linarith
    have hsre : s.re ^ 2 = 1 / 2 := by
      have := congrArg Complex.re hs; simp [sq, Complex.mul_re, hre_im] at this; rw [sq]; linarith
    have hsre' : s.re * s.re = 1 / 2 := by nlinarith [hsre]
    have hmul : ∀ i j : Fin 6, ((matPGen s)ᴴ * M * matPGen s) i j =
        ∑ k : Fin 6, (∑ l : Fin 6, (starRingEnd ℂ) (matPGen s l i) * M l k) * matPGen s k j := by
      intro i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    ext i j
    change (((matPGen s)ᴴ * M * matPGen s) i j).re = rot6 2 4 θ i j
    rw [hmul, hM]
    fin_cases i <;> fin_cases j <;>
      simp [matPGen, rot6, Fin.sum_univ_six, hstar, hre_im, Complex.I_sq, hs] <;>
      ring_nf <;> simp [hsre, hsre', ← Complex.ofReal_pow] <;> nlinarith [hsq, hcos, hsin]
  exact hgen (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) (Real.cos (θ / 2)) (Real.sin (θ / 2))
    sq_inv_sqrt2 (by simp) (Real.sin_sq_add_cos_sq (θ / 2))
    (by have := Real.cos_two_mul (θ / 2); have hsc := Real.sin_sq_add_cos_sq (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this; linarith)
    (by have := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this; linarith)

private def sigMat : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0]]

private lemma sigMat_mem : sigMat ∈ SU4 := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    change sigMatᴴ * sigMat = 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, Matrix.one_apply]
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [sigMat, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

private def sigPerm : Equiv.Perm (Fin 6) where
  toFun | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 0 | 5 => 1
  invFun | 0 => 4 | 1 => 5 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma phiR_sigMat :
    phiR sigMat = Matrix.of fun i j => if i = sigPerm j then (1 : ℝ) else 0 := by
  have hgen : ∀ (s : ℂ), s ^ 2 = 1 / 2 → (starRingEnd ℂ) s = s →
      (Matrix.of fun i j => ((matPGen s)ᴴ * ext2 sigMat * matPGen s) i j |>.re) =
        Matrix.of fun i j => if i = sigPerm j then (1 : ℝ) else 0 := by
    intro s hs hstar
    have hre_im : s.im = 0 := by
      have := congrArg Complex.im hstar; simp at this; linarith
    have hsre : s.re ^ 2 = 1 / 2 := by
      have := congrArg Complex.re hs; simp [sq, Complex.mul_re, hre_im] at this; rw [sq]; linarith
    have hsre' : s.re * s.re = 1 / 2 := by nlinarith [hsre]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matPGen, ext2, pairAt, sigMat, sigPerm, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_six, hstar, hre_im] <;>
      (try ring_nf) <;> (try simp [hs, hsre, hsre', Complex.I_sq]) <;> (try norm_num)
  exact hgen (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) sq_inv_sqrt2 (by simp)

private lemma conj_perm_rot6 (σ : Equiv.Perm (Fin 6)) (a b : Fin 6) (θ : ℝ) :
    (Matrix.of fun i j => if i = σ j then (1 : ℝ) else 0) * rot6 a b θ *
    (Matrix.of fun i j => if i = σ j then (1 : ℝ) else 0)ᵀ = rot6 (σ a) (σ b) θ := by
  ext i j
  rw [Matrix.mul_apply]
  have h1 : ∀ l : Fin 6,
      ((Matrix.of fun x y => if x = σ y then (1 : ℝ) else 0) * rot6 a b θ) i l =
      rot6 a b θ (σ.symm i) l := fun l => by
    rw [Matrix.mul_apply]
    have hiff : ∀ k : Fin 6, i = σ k ↔ k = σ.symm i := fun k =>
      ⟨fun h => by rw [h, σ.symm_apply_apply], fun h => by rw [h, σ.apply_symm_apply]⟩
    simp [hiff]
  simp only [h1, Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  have hiff : ∀ l : Fin 6, j = σ l ↔ l = σ.symm j := fun l =>
    ⟨fun h => by rw [h, σ.symm_apply_apply], fun h => by rw [h, σ.apply_symm_apply]⟩
  simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hia : σ.symm i = a ↔ i = σ a := ⟨fun h => by rw [← h, σ.apply_symm_apply], fun h => by rw [h, σ.symm_apply_apply]⟩
  have hib : σ.symm i = b ↔ i = σ b := ⟨fun h => by rw [← h, σ.apply_symm_apply], fun h => by rw [h, σ.symm_apply_apply]⟩
  have hja : σ.symm j = a ↔ j = σ a := ⟨fun h => by rw [← h, σ.apply_symm_apply], fun h => by rw [h, σ.symm_apply_apply]⟩
  have hjb : σ.symm j = b ↔ j = σ b := ⟨fun h => by rw [← h, σ.apply_symm_apply], fun h => by rw [h, σ.symm_apply_apply]⟩
  simp only [rot6, Matrix.of_apply, hia, hib, hja, hjb, σ.symm.injective.eq_iff]

private lemma rot6_swap_neg {a b : Fin 6} (hab : a ≠ b) (θ : ℝ) :
    rot6 b a θ = rot6 a b (-θ) := by
  ext i j; simp only [rot6, Matrix.of_apply, Real.cos_neg, Real.sin_neg]
  by_cases h1 : i = a ∧ j = a
  · simp [h1, hab]
  · by_cases h2 : i = b ∧ j = b
    · simp [h2, hab.symm]
    · by_cases h3 : i = a ∧ j = b
      · simp [h3, hab, hab.symm]
      · by_cases h4 : i = b ∧ j = a
        · simp [h4, hab, hab.symm]
        · simp [h1, h2, h3, h4]

set_option maxHeartbeats 800000 in
private lemma rot6_mem_range_all {a b : Fin 6} (hab : a ≠ b) (θ : ℝ) :
    ⟨rot6 a b θ, rot6_mem_SO6 hab θ⟩ ∈ phi.range := by
  have hsig : (⟨phiR sigMat, phiR_mem_SO6 (U := ⟨sigMat, sigMat_mem⟩)⟩ : SO6) ∈ phi.range :=
    ⟨⟨sigMat, sigMat_mem⟩, rfl⟩
  have h01 := rot6_01_mem_range
  have h23 := rot6_23_mem_range
  have h45 := rot6_45_mem_range
  have h24 := rot6_24_mem_range
  have h34 : ∀ θ' : ℝ, ⟨rot6 3 4 θ', rot6_mem_SO6 (by decide) θ'⟩ ∈ phi.range := fun θ' => by
    have heq : rot6 2 3 (Real.pi / 2) * rot6 2 4 θ' * (rot6 2 3 (Real.pi / 2))ᵀ = rot6 3 4 θ' := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rot6, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hm := phi.range.mul_mem (phi.range.mul_mem (h23 (Real.pi / 2)) (h24 θ')) (phi.range.inv_mem (h23 (Real.pi / 2)))
    convert hm using 1; exact Subtype.ext heq.symm
  have h25 : ∀ θ' : ℝ, ⟨rot6 2 5 θ', rot6_mem_SO6 (by decide) θ'⟩ ∈ phi.range := fun θ' => by
    have heq : rot6 4 5 (Real.pi / 2) * rot6 2 4 θ' * (rot6 4 5 (Real.pi / 2))ᵀ = rot6 2 5 θ' := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rot6, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hm := phi.range.mul_mem (phi.range.mul_mem (h45 (Real.pi / 2)) (h24 θ')) (phi.range.inv_mem (h45 (Real.pi / 2)))
    convert hm using 1; exact Subtype.ext heq.symm
  have h35 : ∀ θ' : ℝ, ⟨rot6 3 5 θ', rot6_mem_SO6 (by decide) θ'⟩ ∈ phi.range := fun θ' => by
    have heq : rot6 4 5 (Real.pi / 2) * rot6 3 4 θ' * (rot6 4 5 (Real.pi / 2))ᵀ = rot6 3 5 θ' := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rot6, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hm := phi.range.mul_mem (phi.range.mul_mem (h45 (Real.pi / 2)) (h34 θ')) (phi.range.inv_mem (h45 (Real.pi / 2)))
    convert hm using 1; exact Subtype.ext heq.symm
  have hsig_conj : ∀ {x y : Fin 6} (hxy : x ≠ y) (θ' : ℝ),
      ⟨rot6 x y θ', rot6_mem_SO6 hxy θ'⟩ ∈ phi.range →
      ⟨rot6 (sigPerm x) (sigPerm y) θ', rot6_mem_SO6 (sigPerm.injective.ne hxy) θ'⟩ ∈ phi.range := by
    intro x y hxy θ' hxy_m
    have heq : phiR sigMat * rot6 x y θ' * (phiR sigMat)ᵀ = rot6 (sigPerm x) (sigPerm y) θ' := by
      rw [phiR_sigMat]; exact conj_perm_rot6 sigPerm x y θ'
    have hm := phi.range.mul_mem (phi.range.mul_mem hsig hxy_m) (phi.range.inv_mem hsig)
    convert hm using 1; exact Subtype.ext heq.symm
  have hswap : ∀ {x y : Fin 6} (hxy : x ≠ y) (θ' : ℝ),
      ⟨rot6 y x (-θ'), rot6_mem_SO6 hxy.symm (-θ')⟩ ∈ phi.range →
      ⟨rot6 x y θ', rot6_mem_SO6 hxy θ'⟩ ∈ phi.range := fun hxy θ' hm => by
    have heq : (⟨rot6 _ _ θ', rot6_mem_SO6 hxy θ'⟩ : SO6) =
        ⟨rot6 _ _ (-θ'), rot6_mem_SO6 hxy.symm (-θ')⟩ :=
      Subtype.ext (by dsimp only; rw [rot6_swap_neg hxy (-θ'), neg_neg])
    rwa [heq]
  have h04 : ∀ θ' : ℝ, ⟨rot6 0 4 θ', rot6_mem_SO6 (by decide) θ'⟩ ∈ phi.range := fun θ' =>
    hswap (by decide) θ' (hsig_conj (by decide : (2 : Fin 6) ≠ 4) (-θ') (h24 (-θ')))
  have h05 : ∀ θ' : ℝ, ⟨rot6 0 5 θ', rot6_mem_SO6 (by decide) θ'⟩ ∈ phi.range := fun θ' =>
    hswap (by decide) θ' (hsig_conj (by decide : (3 : Fin 6) ≠ 4) (-θ') (h34 (-θ')))
  have h14 : ∀ θ' : ℝ, ⟨rot6 1 4 θ', rot6_mem_SO6 (by decide) θ'⟩ ∈ phi.range := fun θ' =>
    hswap (by decide) θ' (hsig_conj (by decide : (2 : Fin 6) ≠ 5) (-θ') (h25 (-θ')))
  have h15 : ∀ θ' : ℝ, ⟨rot6 1 5 θ', rot6_mem_SO6 (by decide) θ'⟩ ∈ phi.range := fun θ' =>
    hswap (by decide) θ' (hsig_conj (by decide : (3 : Fin 6) ≠ 5) (-θ') (h35 (-θ')))
  have h02 : ∀ θ' : ℝ, ⟨rot6 0 2 θ', rot6_mem_SO6 (by decide) θ'⟩ ∈ phi.range := fun θ' =>
    hswap (by decide) θ' (hsig_conj (by decide : (0 : Fin 6) ≠ 4) (-θ') (h04 (-θ')))
  have h03 : ∀ θ' : ℝ, ⟨rot6 0 3 θ', rot6_mem_SO6 (by decide) θ'⟩ ∈ phi.range := fun θ' =>
    hswap (by decide) θ' (hsig_conj (by decide : (1 : Fin 6) ≠ 4) (-θ') (h14 (-θ')))
  have h12 : ∀ θ' : ℝ, ⟨rot6 1 2 θ', rot6_mem_SO6 (by decide) θ'⟩ ∈ phi.range := fun θ' =>
    hswap (by decide) θ' (hsig_conj (by decide : (0 : Fin 6) ≠ 5) (-θ') (h05 (-θ')))
  have h13 : ∀ θ' : ℝ, ⟨rot6 1 3 θ', rot6_mem_SO6 (by decide) θ'⟩ ∈ phi.range := fun θ' =>
    hswap (by decide) θ' (hsig_conj (by decide : (1 : Fin 6) ≠ 5) (-θ') (h15 (-θ')))
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  · exact h01 θ
  · exact h02 θ
  · exact h03 θ
  · exact h04 θ
  · exact h05 θ
  · exact hswap (by decide) θ (h01 (-θ))
  · exact h12 θ
  · exact h13 θ
  · exact h14 θ
  · exact h15 θ
  · exact hswap (by decide) θ (h02 (-θ))
  · exact hswap (by decide) θ (h12 (-θ))
  · exact h23 θ
  · exact h24 θ
  · exact h25 θ
  · exact hswap (by decide) θ (h03 (-θ))
  · exact hswap (by decide) θ (h13 (-θ))
  · exact hswap (by decide) θ (h23 (-θ))
  · exact h34 θ
  · exact h35 θ
  · exact hswap (by decide) θ (h04 (-θ))
  · exact hswap (by decide) θ (h14 (-θ))
  · exact hswap (by decide) θ (h24 (-θ))
  · exact hswap (by decide) θ (h34 (-θ))
  · exact h45 θ
  · exact hswap (by decide) θ (h05 (-θ))
  · exact hswap (by decide) θ (h15 (-θ))
  · exact hswap (by decide) θ (h25 (-θ))
  · exact hswap (by decide) θ (h35 (-θ))
  · exact hswap (by decide) θ (h45 (-θ))

private lemma givens_step (R : SO6) (a b : Fin 6) (hab : a ≠ b) (k : Fin 6) :
    ∃ θ : ℝ, (rot6 a b θ * R.1) b k = 0 := by
  set x := R.1 a k
  set y := R.1 b k
  by_cases hr : x = 0 ∧ y = 0
  · exact ⟨0, by rw [rot6_zero hab, Matrix.one_mul]; exact hr.2⟩
  · set r := Real.sqrt (x ^ 2 + y ^ 2)
    have hrp : 0 < r := Real.sqrt_pos.mpr (by
      by_contra hle; push Not at hle
      exact hr ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩)
    set z : ℂ := ⟨x / r, -y / r⟩
    have hzn : ‖z‖ = 1 := by
      have hsq : Complex.normSq z = 1 := by
        simp only [Complex.normSq_apply, z]
        have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hrp.ne']; linarith
      rw [Complex.norm_def, hsq, Real.sqrt_one]
    have hzne : z ≠ 0 := fun h => by simp [h] at hzn
    refine ⟨z.arg, ?_⟩
    have hc : Real.cos z.arg = x / r := by rw [Complex.cos_arg hzne, hzn, div_one]
    have hs : Real.sin z.arg = -y / r := by rw [Complex.sin_arg, hzn, div_one]
    have hrow : ∀ j : Fin 6, rot6 a b z.arg b j * R.1 j k =
        (if j = a then Real.sin z.arg * R.1 a k else 0) +
        (if j = b then Real.cos z.arg * R.1 b k else 0) := fun j => by
      by_cases hja : j = a
      · rw [hja]; simp [rot6, hab.symm, hab]
      · by_cases hjb : j = b
        · rw [hjb]; simp [rot6, hab.symm]
        · simp [rot6, hja, hjb, hab.symm, Ne.symm hjb]
    rw [Matrix.mul_apply]; simp only [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    change Real.sin z.arg * x + Real.cos z.arg * y = 0
    rw [hc, hs]; field_simp [hrp.ne']; ring

private lemma rot6_mul_preserves_other {a b : Fin 6} (θ : ℝ)
    (M : Matrix (Fin 6) (Fin 6) ℝ) (i j : Fin 6) (hia : i ≠ a) (hib : i ≠ b) :
    (rot6 a b θ * M) i j = M i j := by
  have hrow : ∀ k : Fin 6, rot6 a b θ i k = if k = i then 1 else 0 := fun k => by
    by_cases hki : k = i
    · rw [hki]; simp [rot6, hia, hib]
    · simp [rot6, hia, hib, hki, Ne.symm hki]
  rw [Matrix.mul_apply]; simp [hrow]

private lemma SO6_col_clear (R : SO6) (k : Fin 6) (m : ℕ)
    (hprev : ∀ j : Fin 6, j < k → ∀ i : Fin 6, R.1 i j = if i = j then 1 else 0) :
    ∃ G ∈ phi.range,
      (∀ j : Fin 6, j < k → ∀ i : Fin 6, (G * R).1 i j = if i = j then 1 else 0) ∧
      (∀ i : Fin 6, k < i → i.val < k.val + 1 + m → (G * R).1 i k = 0) := by
  induction m with
  | zero =>
    exact ⟨1, phi.range.one_mem, fun j hj i => by simpa using hprev j hj i,
      fun i hki hlt => by omega⟩
  | succ m ih =>
    obtain ⟨G, hG, hGp, hGz⟩ := ih
    by_cases hm : k.val + 1 + m < 6
    · set b : Fin 6 := ⟨k.val + 1 + m, hm⟩
      have hkb : k ≠ b := fun h => by have := congrArg Fin.val h; dsimp only [b] at this; omega
      obtain ⟨θ, hθ⟩ := givens_step (G * R) k b hkb k
      set Rrot : SO6 := ⟨rot6 k b θ, rot6_mem_SO6 hkb θ⟩
      refine ⟨Rrot * G, phi.range.mul_mem (rot6_mem_range_all hkb θ) hG, ?_, ?_⟩
      · intro j hj i
        rw [mul_assoc]
        change (rot6 k b θ * (G * R).1) i j = if i = j then 1 else 0
        have hjk : (G * R).1 k j = 0 := by rw [hGp j hj k]; simp [ne_of_gt hj]
        have hbj : b ≠ j := fun h => by have := congrArg Fin.val h; dsimp only [b] at this; omega
        have hjb : (G * R).1 b j = 0 := by rw [hGp j hj b]; simp [hbj]
        by_cases hik : i = k
        · rw [hik, if_neg (ne_of_gt hj), Matrix.mul_apply]
          refine Finset.sum_eq_zero fun l _ => ?_
          by_cases hlk : l = k
          · rw [hlk, hjk, mul_zero]
          · by_cases hlb : l = b
            · rw [hlb, hjb, mul_zero]
            · rw [hGp j hj l]
              by_cases hlj : l = j
              · rw [hlj, if_pos rfl, mul_one]; simp [rot6, ne_of_gt hj, ne_of_lt hj, hbj, hbj.symm]
              · rw [if_neg hlj, mul_zero]
        · by_cases hib : i = b
          · rw [hib, if_neg hbj, Matrix.mul_apply]
            refine Finset.sum_eq_zero fun l _ => ?_
            by_cases hlk : l = k
            · rw [hlk, hjk, mul_zero]
            · by_cases hlb : l = b
              · rw [hlb, hjb, mul_zero]
              · rw [hGp j hj l]
                by_cases hlj : l = j
                · rw [hlj, if_pos rfl, mul_one]; simp [rot6, ne_of_gt hj, ne_of_lt hj, hbj, hbj.symm]
                · rw [if_neg hlj, mul_zero]
          · rw [rot6_mul_preserves_other θ _ i j hik hib, hGp j hj i]
      · intro i hki hilt
        rw [mul_assoc]
        change (rot6 k b θ * (G * R).1) i k = 0
        by_cases hib : i = b
        · rw [hib]; exact hθ
        · rw [rot6_mul_preserves_other θ _ i k (ne_of_gt hki) hib]
          exact hGz i hki (by have : i.val ≠ k.val + 1 + m := fun h => hib (Fin.ext h); omega)
    · exact ⟨G, hG, hGp, fun i hki hilt => hGz i hki (by omega)⟩

private lemma SO6_reduce_col (R : SO6) :
    ∀ k : ℕ, k ≤ 6 →
      ∃ G ∈ phi.range,
        ∀ j : Fin 6, j.val < k → ∀ i : Fin 6, (G * R).1 i j = if i = j then 1 else 0 := by
  intro k
  induction k with
  | zero => intro _; exact ⟨1, phi.range.one_mem, fun j hj => by omega⟩
  | succ k ih =>
    intro hk1
    obtain ⟨G0, hG0, hprev⟩ := ih (by omega)
    set kf : Fin 6 := ⟨k, by omega⟩
    obtain ⟨G1, hG1, hG1p, hG1z⟩ := SO6_col_clear (G0 * R) kf 6 (fun j hj => hprev j hj)
    set S : SO6 := G1 * (G0 * R)
    have hS_orth : S.1ᵀ * S.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp S.2).1
    have hS_det : S.1.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp S.2).2
    have hS_above : ∀ i : Fin 6, i < kf → S.1 i kf = 0 := fun i hi => by
      have hdot := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M i kf) hS_orth
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ne_of_lt hi, ↓reduceIte] at hdot
      have : ∀ l : Fin 6, S.1 l i * S.1 l kf = if l = i then S.1 i kf else 0 := fun l => by
        rw [hG1p i hi l]; split_ifs with h <;> simp [h]
      simp [this] at hdot; exact hdot
    have hS_below : ∀ i : Fin 6, kf < i → S.1 i kf = 0 := fun i hki => hG1z i hki (by omega)
    have hS_diag : S.1 kf kf = 1 ∨ S.1 kf kf = -1 := by
      have hdot := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M kf kf) hS_orth
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at hdot
      have hterm : ∀ l : Fin 6, S.1 l kf * S.1 l kf = if l = kf then S.1 kf kf * S.1 kf kf else 0 := fun l => by
        rcases lt_trichotomy l kf with h | rfl | h
        · rw [hS_above l h]; simp [ne_of_lt h]
        · simp
        · rw [hS_below l h]; simp [ne_of_gt h]
      have hsum_eq : ∑ l : Fin 6, S.1 l kf * S.1 l kf = S.1 kf kf * S.1 kf kf := by
        rw [Finset.sum_congr rfl fun l _ => hterm l]; simp
      rw [hsum_eq] at hdot
      exact sq_eq_one_iff.mp (by simpa [sq] using hdot)
    rcases hS_diag with hpos | hneg
    · refine ⟨G1 * G0, phi.range.mul_mem hG1 hG0, fun j hj i => ?_⟩
      rw [mul_assoc]
      by_cases hjk : j.val < k
      · exact hG1p j hjk i
      · have hjeq : j = kf := Fin.ext (by dsimp only [kf]; omega)
        rw [hjeq]
        rcases lt_trichotomy i kf with h | rfl | h
        · rw [hS_above i h]; simp [ne_of_lt h]
        · change S.1 kf kf = if kf = kf then 1 else 0; simp [hpos]
        · rw [hS_below i h]; simp [ne_of_gt h]
    · by_cases hk5 : k < 5
      · set nf : Fin 6 := ⟨k + 1, by omega⟩
        have hkn : kf ≠ nf := fun h => by have := congrArg Fin.val h; dsimp only [kf, nf] at this; omega
        set F : SO6 := ⟨rot6 kf nf Real.pi, rot6_mem_SO6 hkn Real.pi⟩
        refine ⟨F * (G1 * G0), phi.range.mul_mem (rot6_mem_range_all hkn Real.pi) (phi.range.mul_mem hG1 hG0),
          fun j hj i => ?_⟩
        have hmul : (F * (G1 * G0) * R).1 = rot6 kf nf Real.pi * S.1 := by simp [F, S, mul_assoc]
        rw [hmul]
        by_cases hjk : j.val < k
        · have hkj : kf ≠ j := fun h => by have := congrArg Fin.val h; dsimp only [kf] at this; omega
          have hnj : nf ≠ j := fun h => by have := congrArg Fin.val h; dsimp only [nf] at this; omega
          have h1 : S.1 kf j = 0 := by rw [hG1p j hjk kf]; simp [hkj]
          have h2 : S.1 nf j = 0 := by rw [hG1p j hjk nf]; simp [hnj]
          by_cases hik : i = kf
          · rw [hik, if_neg hkj, Matrix.mul_apply]
            refine Finset.sum_eq_zero fun l _ => ?_
            by_cases hl : l = kf
            · rw [hl, h1, mul_zero]
            · by_cases hln : l = nf
              · rw [hln, h2, mul_zero]
              · rw [hG1p j hjk l]
                by_cases hlj : l = j
                · rw [hlj, if_pos rfl, mul_one]; simp [rot6, hkj, hnj, hkj.symm, hnj.symm]
                · rw [if_neg hlj, mul_zero]
          · by_cases hin : i = nf
            · rw [hin, if_neg hnj, Matrix.mul_apply]
              refine Finset.sum_eq_zero fun l _ => ?_
              by_cases hl : l = kf
              · rw [hl, h1, mul_zero]
              · by_cases hln : l = nf
                · rw [hln, h2, mul_zero]
                · rw [hG1p j hjk l]
                  by_cases hlj : l = j
                  · rw [hlj, if_pos rfl, mul_one]; simp [rot6, hkj, hnj, hkj.symm, hnj.symm]
                  · rw [if_neg hlj, mul_zero]
            · rw [rot6_mul_preserves_other Real.pi _ i j hik hin, hG1p j hjk i]
        · have hjeq : j = kf := Fin.ext (by dsimp only [kf]; omega)
          rw [hjeq]
          by_cases hik : i = kf
          · rw [hik, if_pos rfl, Matrix.mul_apply]
            have : ∀ l : Fin 6, rot6 kf nf Real.pi kf l * S.1 l kf = if l = kf then 1 else 0 := fun l => by
              by_cases hl : l = kf
              · rw [hl]; simp [rot6, hkn, Real.cos_pi, hneg]
              · by_cases hln : l = nf
                · rw [hln, hS_below nf (by change k < k + 1; omega), mul_zero]; simp [hkn.symm]
                · rcases lt_trichotomy l kf with hlt | rfl | hgt
                  · rw [hS_above l hlt, mul_zero, if_neg hl]
                  · exact absurd rfl hl
                  · rw [hS_below l hgt, mul_zero, if_neg hl]
            simp [this]
          · by_cases hin : i = nf
            · rw [hin, if_neg hkn.symm, Matrix.mul_apply]
              refine Finset.sum_eq_zero fun l _ => ?_
              by_cases hl : l = kf
              · rw [hl]; simp [rot6, hkn, hkn.symm, Real.sin_pi]
              · by_cases hln : l = nf
                · rw [hln, hS_below nf (by change k < k + 1; omega), mul_zero]
                · rcases lt_trichotomy l kf with hlt | rfl | hgt
                  · rw [hS_above l hlt, mul_zero]
                  · exact absurd rfl hl
                  · rw [hS_below l hgt, mul_zero]
            · rw [rot6_mul_preserves_other Real.pi _ i kf hik hin]
              rcases lt_trichotomy i kf with h | rfl | h
              · rw [hS_above i h]; simp [ne_of_lt h]
              · exact absurd rfl hik
              · rw [hS_below i h]; simp [ne_of_gt h]
      · exfalso
        have hkeq : kf = 5 := Fin.ext (by dsimp only [kf]; omega)
        have hSeq : S.1 = Matrix.diagonal ![1, 1, 1, 1, 1, -1] := by
          ext i j
          by_cases hj5 : j.val < 5
          · rw [hG1p j (by omega) i, Matrix.diagonal_apply]
            by_cases hij : i = j
            · rw [hij, if_pos rfl, if_pos rfl]
              fin_cases j <;> simp_all
            · rw [if_neg hij, if_neg hij]
          · have hjeq5 : j = 5 := Fin.ext (by omega)
            rw [hjeq5]
            by_cases hi5 : i = 5
            · rw [hi5, show (5 : Fin 6) = kf from hkeq.symm, hneg]
              rw [hkeq]; simp
            · have hilt : i < kf := by rw [hkeq]; exact lt_of_le_of_ne (Fin.le_last i) hi5
              rw [show (5 : Fin 6) = kf from hkeq.symm, hS_above i hilt]
              rw [hkeq]; simp [hi5]
        rw [hSeq, Matrix.det_diagonal, Fin.prod_univ_six] at hS_det
        change (1 : ℝ) * 1 * 1 * 1 * 1 * (-1) = 1 at hS_det
        norm_num at hS_det

private lemma phi_surjective : Function.Surjective phi := by
  intro R
  obtain ⟨G, hG, hcol⟩ := SO6_reduce_col R 6 le_rfl
  have heq : G * R = 1 := Subtype.ext (by ext i j; simpa [Matrix.one_apply] using hcol j j.isLt i)
  rw [eq_inv_of_mul_eq_one_right heq]; exact phi.range.inv_mem hG

private lemma i_one_mem_SU4 : (Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∈ SU4 := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, Matrix.one_apply]
  · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    norm_num [pow_succ, Complex.I_sq]

private lemma phi_i_one : (phi ⟨Complex.I • 1, i_one_mem_SU4⟩ : Matrix (Fin 6) (Fin 6) ℝ) = -1 := by
  ext i j
  have hE : ext2 (Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) = -1 := by
    ext α β; fin_cases α <;> fin_cases β <;> simp [ext2, pairAt, Matrix.one_apply, Complex.I_sq]
  have hC : phiC (Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) = -1 := by
    simp [phiC, hE, matP_conjT_mul_self]
  change (phiC _ i j).re = _
  rw [hC]; simp [Matrix.one_apply]; split_ifs <;> simp

private lemma center_SU4 (U : SU4) :
    U ∈ Subgroup.center SU4 ↔
      ∃ c : ℂ, c ^ 4 = 1 ∧ (U : Matrix (Fin 4) (Fin 4) ℂ) = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  constructor
  · intro hU
    have hcomm : ∀ V : SU4, U.1 * V.1 = V.1 * U.1 := fun V =>
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hU V).symm
    have hdiag_off : ∀ i j : Fin 4, i ≠ j → U.1 i j = 0 := fun i j hij => by
      let D : SU4 := ⟨diagSU4 0 (Real.pi / 2) (Real.pi / 4), diagSU4_mem _ _ _⟩
      have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j) (hcomm D)
      have he : diagSU4 0 (Real.pi / 2) (Real.pi / 4) i i ≠ diagSU4 0 (Real.pi / 2) (Real.pi / 4) j j := by
        have hexp : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := fun x => by
          rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        set a : ℝ := Real.sqrt 2 / 2
        have ha_pos : 0 < a := by positivity
        have h0 : diagSU4 0 (Real.pi / 2) (Real.pi / 4) 0 0 = 1 := by simp [diagSU4]
        have h1 : diagSU4 0 (Real.pi / 2) (Real.pi / 4) 1 1 = Complex.I := by
          simp only [diagSU4, Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_one, hexp,
            Real.cos_pi_div_two, Real.sin_pi_div_two]
          simp
        have h2 : diagSU4 0 (Real.pi / 2) (Real.pi / 4) 2 2 = (a : ℂ) + (a : ℂ) * Complex.I := by
          simp only [diagSU4, Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val, hexp,
            Real.cos_pi_div_four, Real.sin_pi_div_four, a]
        have h3 : diagSU4 0 (Real.pi / 2) (Real.pi / 4) 3 3 = -(a : ℂ) - (a : ℂ) * Complex.I := by
          simp only [diagSU4, Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val]
          rw [show -(((0 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) + ((Real.pi / 4 : ℝ) : ℂ)) =
            (((Real.pi / 4 - Real.pi : ℝ) : ℂ)) by push_cast; ring]
          rw [hexp, Real.cos_sub_pi, Real.sin_sub_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
          dsimp only [a]; push_cast; ring
        have hval : ∀ k : Fin 4, diagSU4 0 (Real.pi / 2) (Real.pi / 4) k k =
            ![1, Complex.I, (a : ℂ) + (a : ℂ) * Complex.I, -(a : ℂ) - (a : ℂ) * Complex.I] k := fun k => by
          fin_cases k
          · exact h0
          · exact h1
          · exact h2
          · exact h3
        rw [hval i, hval j]
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd rfl hij
          | (intro heq; have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq;
             simp at hre him; try linarith [ha_pos])
      have hL : (U.1 * D.1) i j = U.1 i j * diagSU4 0 (Real.pi / 2) (Real.pi / 4) j j := by
        simp [Matrix.mul_apply, D, diagSU4, Matrix.diagonal_apply]
      have hR : (D.1 * U.1) i j = diagSU4 0 (Real.pi / 2) (Real.pi / 4) i i * U.1 i j := by
        simp [Matrix.mul_apply, D, diagSU4, Matrix.diagonal_apply]
      rw [hL, hR] at h
      have h0 : U.1 i j * (diagSU4 0 (Real.pi / 2) (Real.pi / 4) j j - diagSU4 0 (Real.pi / 2) (Real.pi / 4) i i) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr he.symm)
    have hsig := hcomm ⟨sigMat, sigMat_mem⟩
    have h12 : U.1 1 1 = U.1 2 2 :=
      (by simpa [sigMat, Matrix.mul_apply, Fin.sum_univ_four] using congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 2 1) hsig : U.1 2 2 = U.1 1 1).symm
    have h23 : U.1 2 2 = U.1 3 3 :=
      (by simpa [sigMat, Matrix.mul_apply, Fin.sum_univ_four] using congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 3 2) hsig : U.1 3 3 = U.1 2 2).symm
    have h01 : U.1 0 0 = U.1 1 1 :=
      (by simpa [g01g23, Matrix.mul_apply, Fin.sum_univ_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
        using congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 1 0) (hcomm ⟨g01g23 Real.pi, g01g23_mem Real.pi⟩) : U.1 1 1 = U.1 0 0).symm
    refine ⟨U.1 0 0, ?_, ?_⟩
    · have hmat : U.1 = U.1 0 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        ext i j; by_cases hij : i = j
        · subst hij; fin_cases i <;> simp [h01, h12, h23]
        · simp [Matrix.one_apply, hij, hdiag_off i j hij]
      have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
      rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet; exact hdet
    · ext i j; by_cases hij : i = j
      · subst hij; fin_cases i <;> simp [h01, h12, h23]
      · simp [Matrix.one_apply, hij, hdiag_off i j hij]
  · rintro ⟨c, _, hc⟩
    rw [Subgroup.mem_center_iff]; intro V; apply Subtype.ext
    change V.1 * U.1 = U.1 * V.1
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

private lemma center_SO6 (R : SO6) :
    R ∈ Subgroup.center SO6 ↔
      (R : Matrix (Fin 6) (Fin 6) ℝ) = 1 ∨ (R : Matrix (Fin 6) (Fin 6) ℝ) = -1 := by
  constructor
  · intro hR
    have hcomm : ∀ S : SO6, R.1 * S.1 = S.1 * R.1 := fun S =>
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hR S).symm
    have hdiag_off : ∀ i j : Fin 6, i ≠ j → R.1 i j = 0 := fun i j hij => by
      have ⟨k, hki, hkj⟩ : ∃ k : Fin 6, k ≠ i ∧ k ≠ j := by fin_cases i <;> fin_cases j <;> decide
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M i j)
        (hcomm ⟨rot6 i k Real.pi, rot6_mem_SO6 hki.symm Real.pi⟩)
      have hcolL : ∀ l : Fin 6, rot6 i k Real.pi l j = if l = j then 1 else 0 := fun l => by
        by_cases hlj : l = j
        · rw [hlj]; simp [rot6, hkj.symm, hij.symm]
        · simp [rot6, hlj, hkj.symm, hij.symm, Ne.symm hlj]
      have hrowR : ∀ l : Fin 6, rot6 i k Real.pi i l = if l = i then -1 else 0 := fun l => by
        by_cases hli : l = i
        · rw [hli]; simp [rot6, Ne.symm hki, Real.cos_pi]
        · by_cases hlk : l = k
          · rw [hlk]; simp [rot6, hki, Ne.symm hki, Real.sin_pi]
          · simp [rot6, hli, hlk, Ne.symm hki, Ne.symm hli]
      simp [Matrix.mul_apply, hcolL, hrowR] at h; linarith
    have hdiag_eq : ∀ i j : Fin 6, R.1 i i = R.1 j j := fun i j => by
      by_cases hij : i = j
      · rw [hij]
      · have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M i j)
          (hcomm ⟨rot6 i j (Real.pi / 2), rot6_mem_SO6 hij (Real.pi / 2)⟩)
        have hcolL : ∀ l : Fin 6, rot6 i j (Real.pi / 2) l j = if l = i then -1 else 0 := fun l => by
          by_cases hli : l = i
          · rw [hli]; simp [rot6, hij, Ne.symm hij, Real.sin_pi_div_two]
          · by_cases hlj : l = j
            · rw [hlj]; simp [rot6, hij, Ne.symm hij, Real.cos_pi_div_two]
            · simp [rot6, hli, hlj, hij, Ne.symm hij, Ne.symm hli]
        have hrowR : ∀ l : Fin 6, rot6 i j (Real.pi / 2) i l = if l = j then -1 else 0 := fun l => by
          by_cases hlj : l = j
          · rw [hlj]; simp [rot6, hij, Ne.symm hij, Real.sin_pi_div_two]
          · by_cases hli : l = i
            · rw [hli]; simp [rot6, hij, Ne.symm hij, Real.cos_pi_div_two]
            · simp [rot6, hli, hlj, hij, Ne.symm hij, Ne.symm hli]
        simp [Matrix.mul_apply, hcolL, hrowR] at h; exact h
    have hsq : R.1 0 0 ^ 2 = 1 := by
      have ho := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 0)
        (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1)
      have : ∀ l : Fin 6, R.1 l 0 * R.1 l 0 = if l = 0 then R.1 0 0 ^ 2 else 0 := fun l => by
        by_cases hl : l = 0
        · rw [hl]; simp [sq]
        · simp [hl, hdiag_off l 0 hl]
      simpa [Matrix.mul_apply, Matrix.transpose_apply, this] using ho
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · left; ext i j; by_cases hij : i = j
      · subst hij; simp [hdiag_eq i 0, h1]
      · simp [Matrix.one_apply, hij, hdiag_off i j hij]
    · right; ext i j; by_cases hij : i = j
      · subst hij; simp [hdiag_eq i 0, h1]
      · simp [Matrix.one_apply, hij, hdiag_off i j hij]
  · intro h; rw [Subgroup.mem_center_iff]; intro S; apply Subtype.ext
    change S.1 * R.1 = R.1 * S.1
    rcases h with h1 | h1
    · rw [h1, Matrix.mul_one, Matrix.one_mul]
    · rw [h1, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_324666.main := by
  refine ⟨⟨phi, phi_surjective, phi_ker_iff⟩, center_SU4, center_SO6, ?_⟩
  let q : SO6 →* SO6 ⧸ Subgroup.center SO6 := QuotientGroup.mk' (Subgroup.center SO6)
  let comp : SU4 →* SO6 ⧸ Subgroup.center SO6 := q.comp phi
  have hsurj : Function.Surjective comp := (QuotientGroup.mk'_surjective _).comp phi_surjective
  have hker : comp.ker = Subgroup.center SU4 := by
    ext U
    simp only [MonoidHom.mem_ker, comp, MonoidHom.comp_apply, q, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, center_SO6, center_SU4]
    constructor
    · rintro (h1 | h1)
      · rcases (phi_ker_iff U).mp (Subtype.ext h1) with hu | hu
        · exact ⟨1, by norm_num, by simp [hu]⟩
        · exact ⟨-1, by norm_num, by simp [hu]⟩
      · let iSU4 : SU4 := ⟨Complex.I • 1, i_one_mem_SU4⟩
        have hphi_iU : phi (iSU4 * U) = 1 := by
          apply Subtype.ext; rw [map_mul]
          change (phi iSU4).1 * (phi U).1 = 1; rw [phi_i_one, h1]; simp
        rcases (phi_ker_iff (iSU4 * U)).mp hphi_iU with hu | hu
        · refine ⟨-Complex.I, by norm_num [pow_succ, Complex.I_sq], ?_⟩
          have hu' : iSU4.1 * U.1 = 1 := hu
          have : U.1 = (-Complex.I) • (iSU4.1 * U.1) := by
            simp [iSU4, smul_smul]
          rw [this, hu']
        · refine ⟨Complex.I, by norm_num [pow_succ, Complex.I_sq], ?_⟩
          have hu' : iSU4.1 * U.1 = -1 := hu
          have : U.1 = (-Complex.I) • (iSU4.1 * U.1) := by
            simp [iSU4, smul_smul]
          rw [this, hu']; simp
    · rintro ⟨c, hc4, hc⟩
      have hcases : c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I := by
        have hfac : (c ^ 2 - 1) * (c ^ 2 + 1) = 0 := by linear_combination hc4
        rcases mul_eq_zero.mp hfac with h1 | h2
        · rcases sq_eq_one_iff.mp (sub_eq_zero.mp h1) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · have : c ^ 2 = Complex.I ^ 2 := by rw [Complex.I_sq]; linear_combination h2
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
      rcases hcases with rfl | rfl | rfl | rfl
      · left; exact congrArg Subtype.val ((phi_ker_iff U).mpr (Or.inl (by simpa using hc)))
      · left; exact congrArg Subtype.val ((phi_ker_iff U).mpr (Or.inr (by simpa using hc)))
      · right; rw [show U = ⟨Complex.I • 1, i_one_mem_SU4⟩ from Subtype.ext hc]; exact phi_i_one
      · right
        have hphi_eq : phi U = phi ⟨Complex.I • 1, i_one_mem_SU4⟩ :=
          Subtype.ext (by change phiR U.1 = phiR (Complex.I • 1); rw [hc, neg_smul, phiR_neg])
        rw [hphi_eq]; exact phi_i_one
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective comp hsurj)⟩
