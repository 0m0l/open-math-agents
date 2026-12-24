import OMAStatements.S_arxiv_2407_04623
import Mathlib

open scoped Matrix ComplexOrder

private noncomputable abbrev powerMatrix {n : ℕ} := @OMA.S_arxiv_2407_04623.powerMatrix n
private abbrev isPowerPos {n : ℕ} := @OMA.S_arxiv_2407_04623.isPowerPos n

/-- If `A` is invertible, `A.adjugate = A.det • A⁻¹`. -/
private lemma adjugate_eq_det_smul_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det) :
    A.adjugate = A.det • A⁻¹ := by
  have hm : A * A.adjugate = A * (A.det • A⁻¹) := by
    rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_nonsing_inv A hA, Matrix.smul_one_eq_diagonal]
  have hinv := congrArg (A⁻¹ * ·) hm
  simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA] using hinv

/-- Positive real scalar multiple of a positive definite complex Hermitian matrix is positive definite. -/
private lemma posDef_real_smul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) : ((c : ℂ) • M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hM.1.eq]
  · intro x hx
    have hpos := hM.2 hx
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [Complex.lt_def] at hpos ⊢
    constructor
    · simp only [Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      exact mul_pos hc hpos.1
    · simp only [Complex.zero_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero]
      rw [← hpos.2]; simp

/-- Determinant of a complex positive definite matrix is a strictly positive real number. -/
private lemma posDef_det_eq_ofReal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) :
    ∃ d : ℝ, 0 < d ∧ M.det = (d : ℂ) := by
  have hdet := hM.det_pos
  rw [Complex.lt_def] at hdet
  refine ⟨M.det.re, hdet.1, ?_⟩
  apply Complex.ext
  · simp
  · simpa using hdet.2.symm

/-- `powerMatrix` maps positive definite matrices to positive definite matrices. -/
private lemma posDef_powerMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    (powerMatrix A).PosDef := by
  obtain ⟨d, hd, hdet⟩ := posDef_det_eq_ofReal hA
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hdet]; exact_mod_cast hd.ne')
  have heq : powerMatrix A = (((Nat.factorial (n - 1) : ℝ) * d : ℝ) : ℂ) • A⁻¹ := by
    unfold powerMatrix OMA.S_arxiv_2407_04623.powerMatrix
    rw [adjugate_eq_det_smul_inv A hunit, smul_smul, hdet]
    push_cast; rfl
  rw [heq]
  exact posDef_real_smul hA.inv (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hd)

/-- For `n ≥ 2`, every positive definite matrix `H` is `powerMatrix A` for a unique `A.PosDef`. -/
private lemma existsUnique_posDef_powerMatrix {n : ℕ} (hn : 2 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.PosDef) :
    ∃! A : Matrix (Fin n) (Fin n) ℂ, A.PosDef ∧ powerMatrix A = H := by
  obtain ⟨d, hd, hdetH⟩ := posDef_det_eq_ofReal hH
  have hunitH : IsUnit H.det := isUnit_iff_ne_zero.mpr (by rw [hdetH]; exact_mod_cast hd.ne')
  let k : ℝ := (Nat.factorial (n - 1) : ℝ)
  have hk : 0 < k := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hn1_pos : 0 < n - 1 := by omega
  have hn1_r : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr hn1_pos
  let c : ℝ := (d / k ^ n) ^ (1 / ((n - 1 : ℕ) : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos hd (pow_pos hk n)) _
  have hc_pow : c ^ (n - 1) = d / k ^ n := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hd (pow_pos hk n)).le,
      one_div_mul_cancel hn1_r.ne', Real.rpow_one]
  let α : ℂ := ((k * c : ℝ) : ℂ)
  have hα_ne : α ≠ 0 := by dsimp [α]; exact_mod_cast (mul_pos hk hc).ne'
  let A : Matrix (Fin n) (Fin n) ℂ := α • H⁻¹
  have hA_pd : A.PosDef := posDef_real_smul hH.inv (mul_pos hk hc)
  have hdetA : A.det = (c : ℂ) := by
    have hsm : A.det = α ^ Fintype.card (Fin n) * (H⁻¹).det := Matrix.det_smul H⁻¹ α
    rw [hsm, Fintype.card_fin, Matrix.det_nonsing_inv H, hdetH]
    have hceq : (k ^ n * c ^ n) / d = c := by
      have hd_eq : d = k ^ n * c ^ (n - 1) := by
        rw [hc_pow]; field_simp [hk.ne']
      rw [hd_eq]
      have hcn : c ^ n = c ^ (n - 1) * c := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [hcn]
      field_simp [hk.ne', hc.ne']
    have hcast : α ^ n * (d : ℂ)⁻¹ = (((k ^ n * c ^ n) / d : ℝ) : ℂ) := by
      dsimp [α]; push_cast; rw [mul_pow, div_eq_mul_inv]
    rw [Ring.inverse_eq_inv', hcast, hceq]
  have hunitA : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hdetA]; exact_mod_cast hc.ne')
  have hpow : powerMatrix A = H := by
    unfold powerMatrix OMA.S_arxiv_2407_04623.powerMatrix
    rw [adjugate_eq_det_smul_inv A hunitA, hdetA, smul_smul]
    have hA_inv : A⁻¹ = α⁻¹ • H := by
      have hmul : A * (α⁻¹ • H) = 1 := by
        dsimp [A]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα_ne, one_smul,
          Matrix.nonsing_inv_mul H hunitH]
      exact Matrix.inv_eq_right_inv hmul
    rw [hA_inv, smul_smul]
    have hcoeff : ((Nat.factorial (n - 1) : ℂ)) * (c : ℂ) * α⁻¹ = 1 := by
      have hk_eq : (Nat.factorial (n - 1) : ℂ) = (k : ℂ) := by dsimp [k]
      rw [hk_eq]
      dsimp [α]; push_cast
      field_simp [show (k : ℂ) ≠ 0 by exact_mod_cast hk.ne',
        show (c : ℂ) ≠ 0 by exact_mod_cast hc.ne']
    rw [hcoeff, one_smul]
  refine ⟨A, ⟨hA_pd, hpow⟩, fun B ⟨hB_pd, hB_pow⟩ => ?_⟩
  have hkne : (Nat.factorial (n - 1) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hadj_eq : B.adjugate = A.adjugate := by
    have : (Nat.factorial (n - 1) : ℂ) • B.adjugate = (Nat.factorial (n - 1) : ℂ) • A.adjugate := by
      simpa [powerMatrix, OMA.S_arxiv_2407_04623.powerMatrix] using hB_pow.trans hpow.symm
    exact smul_right_injective _ hkne this
  obtain ⟨dB, hdB, hdetB⟩ := posDef_det_eq_ofReal hB_pd
  have hdet_adj : B.adjugate.det = A.adjugate.det := congrArg Matrix.det hadj_eq
  rw [Matrix.det_adjugate, Matrix.det_adjugate, Fintype.card_fin, hdetB, hdetA] at hdet_adj
  have hr_eq : dB ^ (n - 1) = c ^ (n - 1) := by exact_mod_cast hdet_adj
  have hdB_eq : dB = c :=
    StrictMonoOn.injOn (fun x (hx : 0 ≤ x) y _ hxy =>
      pow_lt_pow_left₀ hxy hx hn1_pos.ne') hdB.le hc.le hr_eq
  have hdetBA : B.det = A.det := by rw [hdetB, hdetA, hdB_eq]
  have hunitB : IsUnit B.det := isUnit_iff_ne_zero.mpr (by rw [hdetBA, hdetA]; exact_mod_cast hc.ne')
  have hinv_eq : B⁻¹ = A⁻¹ := by
    rw [adjugate_eq_det_smul_inv B hunitB, adjugate_eq_det_smul_inv A hunitA, hdetBA] at hadj_eq
    exact smul_right_injective _ (isUnit_iff_ne_zero.mp hunitA) hadj_eq
  have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M⁻¹) hinv_eq
  simpa [Matrix.nonsing_inv_nonsing_inv B hunitB, Matrix.nonsing_inv_nonsing_inv A hunitA] using h1

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_04623.main := by
  intro n hn
  have hiff : ∀ H : Matrix (Fin n) (Fin n) ℂ, H.PosDef ↔ isPowerPos H := by
    intro H
    constructor
    · intro hH
      obtain ⟨A, hA, _⟩ := existsUnique_posDef_powerMatrix hn H hH
      exact ⟨A, hA⟩
    · rintro ⟨A, hA, rfl⟩
      exact posDef_powerMatrix hA
  refine ⟨hiff, existsUnique_posDef_powerMatrix hn, ?_, ?_, ?_, ?_, ?_⟩
  · -- Rank-1 matrix determinant lemma
    intro A hA x y t
    let u : Fin n → ℂ := A⁻¹.mulVec x
    let M : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ => u i
    let N : Matrix (Fin 1) (Fin n) ℂ := Matrix.of fun _ j => t * star y j
    have hfac : A + t • Matrix.vecMulVec x (star y) = A * (1 + M * N) := by
      rw [mul_add, mul_one, ← Matrix.mul_assoc]
      congr 1
      ext i j
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        Matrix.mul_apply, M, N, Matrix.of_apply, Fin.sum_univ_one]
      have hAu : ∑ k : Fin n, A i k * u k = x i := by
        change (A.mulVec u) i = x i
        dsimp [u]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
      rw [hAu]; ring
    rw [hfac, Matrix.det_mul, Matrix.det_one_add_mul_comm M N, Matrix.det_fin_one]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, M, N, Matrix.of_apply]
    rw [mul_add, mul_one]
    congr 1
    rw [adjugate_eq_det_smul_inv A hA, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    change A.det * (∑ k : Fin n, t * star y k * u k) = t * (A.det * (∑ k : Fin n, star y k * u k))
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · -- GL_n(ℂ) covariance
    intro A g hg
    have hgH : IsUnit gᴴ.det := by
      rw [Matrix.det_conjTranspose]
      exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr (isUnit_iff_ne_zero.mp hg))
    unfold OMA.S_arxiv_2407_04623.powerMatrix
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
      adjugate_eq_det_smul_inv g hg, adjugate_eq_det_smul_inv gᴴ hgH,
      Matrix.det_conjTranspose]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · ring
    · rw [Matrix.mul_assoc]
  · -- Closed under addition
    intro H₁ H₂ h₁ h₂
    exact (hiff _).mp (((hiff _).mpr h₁).add ((hiff _).mpr h₂))
  · -- Closed under positive real scaling
    intro t H ht hH
    exact (hiff _).mp (posDef_real_smul ((hiff _).mpr hH) ht)
  · -- Pointed: cannot contain both H and -H
    rintro H ⟨h1, h2⟩
    have hp1 := (hiff H).mpr h1
    have hp2 := (hiff (-H)).mpr h2
    have h0 : (0 : Matrix (Fin n) (Fin n) ℂ).PosDef := by
      simpa using hp1.add hp2
    rw [Matrix.posDef_iff_dotProduct_mulVec] at h0
    have he : (Pi.single ⟨0, by omega⟩ (1 : ℂ) : Fin n → ℂ) ≠ 0 := by
      intro h
      have := congrFun h ⟨0, by omega⟩
      simp at this
    have hlt := h0.2 he
    simp at hlt
