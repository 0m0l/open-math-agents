import OMAStatements.S_mo_93161

open OMA.S_mo_93161
open Matrix
open scoped MatrixOrder

namespace OMA.P_mo_93161

lemma symm_of_psd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef) : Aᵀ = A := by
  have := h.isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

lemma symm_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : 0 ≤ A) : Aᵀ = A :=
  symm_of_psd (nonneg_iff_posSemidef.mp h)

lemma quad_conj {n : ℕ} (X P : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ ((X * P * Xᵀ) *ᵥ v) = (Xᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (Xᵀ *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

lemma psd_conj {n : ℕ} (X P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosSemidef) :
    (X * P * Xᵀ).PosSemidef := by
  have := hP.mul_mul_conjTranspose_same X
  rwa [conjTranspose_eq_transpose_of_trivial] at this

lemma eq_zero_of_trace {n : ℕ} (X P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosSemidef)
    (hker : ∀ w, w ⬝ᵥ (P *ᵥ w) = 0 → w = 0) (h : (X * P * Xᵀ).trace = 0) : X = 0 := by
  have h0 : X * P * Xᵀ = 0 := (psd_conj X P hP).trace_eq_zero_iff.mp h
  have hv : ∀ v, Xᵀ *ᵥ v = 0 := fun v => hker _ (by rw [← quad_conj, h0]; simp)
  have : Xᵀ = 0 := ext_of_mulVec_single (fun i => by rw [hv, zero_mulVec])
  simpa using congrArg transpose this

lemma lyap_psd {n : ℕ} (T Y R : Matrix (Fin n) (Fin n) ℝ) (hT : T.PosDef) (hY : Y.IsHermitian)
    (hR : R.PosSemidef) (h : T * Y + Y * T = R) : Y.PosSemidef := by
  rw [hY.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
  intro i
  have hv : Y *ᵥ ⇑(hY.eigenvectorBasis i) = hY.eigenvalues i • ⇑(hY.eigenvectorBasis i) :=
    hY.mulVec_eigenvectorBasis i
  have hv0 : ⇑(hY.eigenvectorBasis i) ≠ 0 := by
    intro h0
    apply (hY.eigenvectorBasis).orthonormal.ne_zero i
    ext j
    simpa using congrFun h0 j
  set v : Fin n → ℝ := ⇑(hY.eigenvectorBasis i) with hvdef
  have hYt : Yᵀ = Y := by
    have := hY.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hq : 0 < v ⬝ᵥ (T *ᵥ v) := by simpa using hT.dotProduct_mulVec_pos hv0
  have hr : 0 ≤ v ⬝ᵥ (R *ᵥ v) := by simpa using hR.dotProduct_mulVec_nonneg v
  have key : v ⬝ᵥ (R *ᵥ v) = 2 * hY.eigenvalues i * (v ⬝ᵥ (T *ᵥ v)) := by
    rw [← h, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_add, hv,
      dotProduct_mulVec v Y, ← mulVec_transpose, hYt, hv]
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  show (0:ℝ) ≤ _
  nlinarith

lemma lyap_exists {n : ℕ} (T R : Matrix (Fin n) (Fin n) ℝ) (hT : T.PosDef) (hR : R.PosSemidef) :
    ∃ Y : Matrix (Fin n) (Fin n) ℝ, Y.PosSemidef ∧ T * Y + Y * T = R := by
  have hTt : Tᵀ = T := symm_of_psd hT.posSemidef
  have hRt : Rᵀ = R := symm_of_psd hR
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.mulLeft ℝ T + LinearMap.mulRight ℝ T
  have hL : ∀ Y, L Y = T * Y + Y * T := fun Y => by simp [L]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Y hY
    rw [hL] at hY
    have e : (Yᵀ * T * Yᵀᵀ).trace + (Y * T * Yᵀ).trace = 0 := by
      have := congrArg (fun A => (Yᵀ * A).trace) hY
      simp only [mul_add, trace_add, mul_zero, trace_zero] at this
      rw [transpose_transpose, mul_assoc Yᵀ T Y, ← trace_mul_comm Yᵀ (Y * T)]
      exact this
    have h1 := (psd_conj Yᵀ T hT.posSemidef).trace_nonneg
    have h2 := (psd_conj Y T hT.posSemidef).trace_nonneg
    have h3 : (Yᵀ * T * Yᵀᵀ).trace = 0 := by linarith
    have := eq_zero_of_trace Yᵀ T hT.posSemidef (fun w hw => by
      by_contra hne
      have := hT.dotProduct_mulVec_pos hne
      simp only [star_trivial] at this
      linarith) h3
    simpa using congrArg transpose this
  obtain ⟨Y, hY⟩ := (LinearMap.injective_iff_surjective.mp hinj) R
  rw [hL] at hY
  have hYt : Yᵀ = Y := by
    apply hinj
    rw [hL, hL, hY, ← hRt, ← hY, transpose_add, transpose_mul, transpose_mul, hTt, add_comm]
  refine ⟨_, lyap_psd T Y R hT ?_ hR hY, hY⟩
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact hYt

end OMA.P_mo_93161

theorem OMA.solution : type_of% @OMA.S_mo_93161.main := by
  intro n m Ω U Sg hΩ hU
  set Q := Sg * Sgᵀ with hQdef
  have hQ : Q.PosSemidef := by
    have := posSemidef_self_mul_conjTranspose Sg
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  set Ks := Kstar U Ω with hKsdef
  set S := CFC.sqrt U with hSdef
  have hU0 : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ U := nonneg_iff_posSemidef.mpr hU.posSemidef
  have hSS : S * S = U := CFC.sqrt_mul_sqrt_self U hU0
  have hSt : Sᵀ = S := OMA.P_mo_93161.symm_of_nonneg (CFC.sqrt_nonneg U)
  have hSu : IsUnit S.det := by
    have : U.det ≠ 0 := hU.det_pos.ne'
    rw [← hSS, det_mul] at this
    exact isUnit_iff_ne_zero.mpr (fun h => this (by rw [h, zero_mul]))
  have hSit : S⁻¹ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hSt]
  have hSid : S⁻¹.det ≠ 0 := by
    have := congrArg det (nonsing_inv_mul S hSu)
    rw [det_mul, det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  set W := S⁻¹ * Ω * S⁻¹ with hWdef
  have hWpsd : W.PosSemidef := by
    have := OMA.P_mo_93161.psd_conj S⁻¹ Ω hΩ.posSemidef
    rwa [hSit] at this
  set T := CFC.sqrt W with hTdef
  have hTT : T * T = W := CFC.sqrt_mul_sqrt_self W (nonneg_iff_posSemidef.mpr hWpsd)
  have hT0 : 0 ≤ T := CFC.sqrt_nonneg W
  have hTt : Tᵀ = T := OMA.P_mo_93161.symm_of_nonneg hT0
  have hTpd : T.PosDef := by
    rw [(nonneg_iff_posSemidef.mp hT0).posDef_iff_det_ne_zero]
    intro h
    have : W.det = 0 := by rw [← hTT, det_mul, h, zero_mul]
    rw [hWdef, det_mul, det_mul] at this
    have hΩd := hΩ.det_pos.ne'
    simp_all
  set G := S * T * S with hGdef
  have hK : Ks = S⁻¹ * T * S := by
    rw [hKsdef]
    show U⁻¹ * (S * T * S) = _
    rw [← hSS, Matrix.mul_inv_rev]
    simp only [mul_assoc]
    rw [nonsing_inv_mul_cancel_left S _ hSu]
  have hKt : Ksᵀ = S * T * S⁻¹ := by
    rw [hK, transpose_mul, transpose_mul, hSt, hTt, hSit, mul_assoc]
  have hUK : U * Ks = G := by
    rw [hK, ← hSS]
    simp only [mul_assoc]
    rw [mul_nonsing_inv_cancel_left S _ hSu, hGdef, mul_assoc]
  have hKU : Ksᵀ * U = G := by
    rw [hKt, ← hSS]
    simp only [mul_assoc]
    rw [nonsing_inv_mul_cancel_left S _ hSu, hGdef, mul_assoc]
  have hGK : G * Ks = Ω := by
    rw [hK, hGdef]
    simp only [mul_assoc]
    rw [mul_nonsing_inv_cancel_left S _ hSu, ← mul_assoc T T S, hTT, hWdef]
    simp only [mul_assoc]
    rw [mul_nonsing_inv_cancel_left S _ hSu, nonsing_inv_mul S hSu, mul_one]
  have hcost : ∀ K P : Matrix (Fin n) (Fin n) ℝ, K * P + P * Kᵀ = Q →
      cost Ω U K P = ((S * (K - Ks)) * P * (S * (K - Ks))ᵀ).trace + (G * Q).trace := by
    intro K P hKP
    show ((Ω + Kᵀ * U * K) * P).trace = _
    have hid : Ω + Kᵀ * U * K = (K - Ks)ᵀ * U * (K - Ks) + Kᵀ * G + G * K := by
      rw [transpose_sub]
      simp only [sub_mul, mul_sub]
      rw [show Kᵀ * U * Ks = Kᵀ * G by rw [mul_assoc, hUK], hKU, hGK]
      abel
    have t1 : ((K - Ks)ᵀ * U * (K - Ks) * P).trace
        = ((S * (K - Ks)) * P * (S * (K - Ks))ᵀ).trace := by
      rw [transpose_mul, hSt, trace_mul_comm (S * (K - Ks) * P), ← hSS]
      simp only [mul_assoc]
    have a1 : (Kᵀ * G * P).trace = (G * (P * Kᵀ)).trace := by
      rw [mul_assoc, trace_mul_comm, mul_assoc]
    have a2 : (G * K * P).trace = (G * (K * P)).trace := by rw [mul_assoc]
    rw [hid, add_mul, add_mul, trace_add, trace_add, ← hKP, mul_add, trace_add, a1, a2, t1]
    ring
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Y, hY, hYeq⟩ := OMA.P_mo_93161.lyap_exists T (S * Q * S) hTpd
      (by have := OMA.P_mo_93161.psd_conj S Q hQ; rwa [hSt] at this)
    refine ⟨S⁻¹ * Y * S⁻¹, ?_, ?_⟩
    · have := OMA.P_mo_93161.psd_conj S⁻¹ Y hY
      rwa [hSit] at this
    · have e : S⁻¹ * (T * Y + Y * T) * S⁻¹ = Q := by
        rw [hYeq]
        simp only [mul_assoc]
        rw [nonsing_inv_mul_cancel_left S _ hSu, mul_nonsing_inv S hSu, mul_one]
      show Ks * (S⁻¹ * Y * S⁻¹) + S⁻¹ * Y * S⁻¹ * Ksᵀ = Q
      rw [← e, hKt, hK]
      simp only [mul_add, add_mul, mul_assoc]
      rw [mul_nonsing_inv_cancel_left S _ hSu, nonsing_inv_mul_cancel_left S _ hSu]
  · intro P₀ hP₀ K P hKP
    rw [hcost K P hKP.2, hcost Ks P₀ hP₀.2]
    simp only [sub_self, mul_zero, zero_mul, trace_zero]
    have := (OMA.P_mo_93161.psd_conj (S * (K - Ks)) P hKP.1).trace_nonneg
    linarith
  · intro hQpd P₀ hP₀ K P hKP heq
    rw [hcost K P hKP.2, hcost Ks P₀ hP₀.2] at heq
    simp only [sub_self, mul_zero, zero_mul, trace_zero] at heq
    have htr : ((S * (K - Ks)) * P * (S * (K - Ks))ᵀ).trace = 0 := by linarith
    have hker : ∀ w, w ⬝ᵥ (P *ᵥ w) = 0 → w = 0 := by
      intro w hw
      have hPw : P *ᵥ w = 0 :=
        (hKP.1.dotProduct_mulVec_zero_iff w).mp (by simpa using hw)
      by_contra hne
      have hpos : 0 < star w ⬝ᵥ (Q *ᵥ w) := hQpd.dotProduct_mulVec_pos hne
      have hKQ : K * P + P * Kᵀ = Q := hKP.2
      rw [← hKQ] at hpos
      simp only [star_trivial, add_mulVec, ← mulVec_mulVec, hPw, mulVec_zero, dotProduct_add,
        dotProduct_zero, zero_add] at hpos
      rw [dotProduct_mulVec, ← mulVec_transpose, OMA.P_mo_93161.symm_of_psd hKP.1, hPw,
        zero_dotProduct] at hpos
      exact lt_irrefl _ hpos
    have hX := OMA.P_mo_93161.eq_zero_of_trace _ P hKP.1 hker htr
    have := congrArg (S⁻¹ * ·) hX
    rw [nonsing_inv_mul_cancel_left S _ hSu, mul_zero] at this
    exact sub_eq_zero.mp this
