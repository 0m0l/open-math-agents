import OMAStatements.S_mo_93161
import Mathlib

namespace OMA.H93161
open OMA.S_mo_93161 Matrix
open scoped MatrixOrder

variable {n : ℕ}

abbrev Mt (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

lemma symm_of_psd {A : Mt n} (hA : A.PosSemidef) : Aᵀ = A := by
  have := hA.1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

lemma sqrt_psd {A : Mt n} : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef

lemma sqrt_sq {A : Mt n} (hA : A.PosSemidef) : CFC.sqrt A * CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A hA.nonneg

lemma dot_sq (Q : Mt n) (hQ : Qᵀ = Q) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Q * Q) *ᵥ v) = (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hQ]

lemma pd_of_sq {X M : Mt n} (hX : X.PosSemidef) (hXX : X * X = M) (hM : M.PosDef) : X.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hX.1 (fun v hv => ?_)
  simp only [star_trivial]
  set Q := CFC.sqrt X with hQdef
  have hQ : Q.PosSemidef := sqrt_psd
  have hQQ : Q * Q = X := sqrt_sq hX
  have hQt := symm_of_psd hQ
  have hXt := symm_of_psd hX
  by_contra h
  have h0 : v ⬝ᵥ (X *ᵥ v) = 0 := by
    have := hX.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at this
    linarith [not_lt.1 h]
  rw [← hQQ, dot_sq Q hQt, dotProduct_self_eq_zero] at h0
  have hXv : X *ᵥ v = 0 := by rw [← hQQ, ← mulVec_mulVec, h0, mulVec_zero]
  have hMv : M *ᵥ v = 0 := by rw [← hXX, ← mulVec_mulVec, hXv, mulVec_zero]
  have := hM.dotProduct_mulVec_pos hv
  rw [hMv, dotProduct_zero] at this
  exact lt_irrefl 0 this

/-- the Sylvester operator -/
def syl (X : Mt n) : Mt n →ₗ[ℝ] Mt n where
  toFun Y := X * Y + Y * X
  map_add' Y Z := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c Y := by simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]

lemma col_zero {X Y : Mt n} (hX : X.PosDef) (h : Yᵀ * X * Y = 0) : Y = 0 := by
  ext i j
  have e := congrFun (congrFun h j) j
  rw [mul_mul_apply] at e
  rw [Matrix.zero_apply] at e
  have hc : (Yᵀ j) = 0 := by
    by_contra hne
    have := hX.dotProduct_mulVec_pos hne
    simp only [star_trivial] at this
    rw [e] at this
    exact lt_irrefl 0 this
  have := congrFun hc i
  simpa using this

lemma syl_inj {X : Mt n} (hX : X.PosDef) : Function.Injective (syl X) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro Y hY
  change X * Y + Y * X = 0 at hY
  set Q := CFC.sqrt X with hQdef
  have hQ : Q.PosSemidef := sqrt_psd
  have hQQ : Q * Q = X := sqrt_sq hX.posSemidef
  have hQt := symm_of_psd hQ
  have h1 : (Yᵀ * X * Y).PosSemidef := by
    have := hX.posSemidef.conjTranspose_mul_mul_same Y
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have h2 : ((Y * Q)ᵀ * (Y * Q)).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self (Y * Q)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have htr : (Yᵀ * X * Y).trace + ((Y * Q)ᵀ * (Y * Q)).trace = 0 := by
    have e1 : ((Y * Q)ᵀ * (Y * Q)).trace = (Yᵀ * (Y * X)).trace := by
      rw [transpose_mul, hQt, ← hQQ]
      rw [show Q * Yᵀ * (Y * Q) = Q * (Yᵀ * Y * Q) by simp only [Matrix.mul_assoc]]
      rw [trace_mul_comm Q, show Yᵀ * Y * Q * Q = Yᵀ * (Y * (Q * Q)) by simp only [Matrix.mul_assoc]]
    rw [e1, Matrix.mul_assoc, ← trace_add, ← Matrix.mul_add, hY, Matrix.mul_zero, trace_zero]
  have ht1 := h1.trace_nonneg
  have ht2 := h2.trace_nonneg
  have h0 : (Yᵀ * X * Y).trace = 0 := by linarith
  exact col_zero hX ((h1.trace_eq_zero_iff).1 h0)

lemma syl_solve {X S : Mt n} (hX : X.PosDef) (hS : S.PosSemidef) :
    ∃ Y : Mt n, Y.PosSemidef ∧ X * Y + Y * X = S := by
  have hsurj : Function.Surjective (syl X) :=
    LinearMap.injective_iff_surjective.1 (syl_inj hX)
  obtain ⟨Y, hY⟩ := hsurj S
  change X * Y + Y * X = S at hY
  have hXt := symm_of_psd hX.posSemidef
  have hSt := symm_of_psd hS
  have hYs : Yᵀ = Y := by
    apply syl_inj hX
    change X * Yᵀ + Yᵀ * X = X * Y + Y * X
    rw [hY]
    have := congrArg transpose hY
    rw [transpose_add, transpose_mul, transpose_mul, hXt, hSt] at this
    rw [← this]; abel
  have hYh : Y.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hYs
  refine ⟨Y, ?_, hY⟩
  rw [hYh.posSemidef_iff_eigenvalues_nonneg]
  intro j
  set v : Fin n → ℝ := ⇑(hYh.eigenvectorBasis j) with hv
  set μ := hYh.eigenvalues j with hμ
  have hYv : Y *ᵥ v = μ • v := hYh.mulVec_eigenvectorBasis j
  have hv0 : v ≠ 0 := by
    intro h0
    have hn := (hYh.eigenvectorBasis).orthonormal.1 j
    have : hYh.eigenvectorBasis j = 0 := by
      ext i; exact congrFun h0 i
    rw [this, norm_zero] at hn
    exact zero_ne_one hn
  have hpos := hX.dotProduct_mulVec_pos hv0
  simp only [star_trivial] at hpos
  have hSv := hS.dotProduct_mulVec_nonneg v
  simp only [star_trivial] at hSv
  have e : v ⬝ᵥ (S *ᵥ v) = 2 * μ * (v ⬝ᵥ (X *ᵥ v)) := by
    rw [← hY, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, hYv, mulVec_smul,
      dotProduct_smul, dotProduct_mulVec v Y, ← mulVec_transpose, hYs, hYv, smul_dotProduct,
      smul_eq_mul]
    ring
  rw [e] at hSv
  have : 0 ≤ μ * (v ⬝ᵥ (X *ᵥ v)) := by linarith
  exact nonneg_of_mul_nonneg_left this hpos

lemma tr_cyc (A B C : Mt n) : (A * B * C).trace = (B * C * A).trace := by
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

lemma key_identity (Ω U R Ri G K P S : Mt n) (hRR : R * R = U) (hRRi : R * Ri = 1)
    (hRt : Rᵀ = R) (hRit : Riᵀ = Ri) (hGt : Gᵀ = G)
    (hGUG : G * (Ri * Ri) * G = Ω) (hS : K * P + P * Kᵀ = S) :
    cost Ω U K P = (G * S).trace + ((R * K - Ri * G) * P * (R * K - Ri * G)ᵀ).trace := by
  have hN : (R * K - Ri * G)ᵀ = Kᵀ * R - G * Ri := by
    rw [transpose_sub, transpose_mul, transpose_mul, hRt, hGt, hRit]
  rw [hN, ← hS]
  unfold cost
  have t1 : (R * K * P * (Kᵀ * R)).trace = (Kᵀ * U * K * P).trace := by
    have : R * K * P * (Kᵀ * R) = R * (K * P * Kᵀ * R) := by simp only [Matrix.mul_assoc]
    rw [this, trace_mul_comm, ← hRR]
    have e1 : K * P * Kᵀ * R * R = (K * P) * (Kᵀ * (R * R)) := by simp only [Matrix.mul_assoc]
    have e2 : Kᵀ * (R * R) * K * P = Kᵀ * (R * R) * (K * P) := by simp only [Matrix.mul_assoc]
    rw [e1, trace_mul_comm, e2]
  have t2 : (R * K * P * (G * Ri)).trace = (G * (K * P)).trace := by
    have : R * K * P * (G * Ri) = R * (K * P * G * Ri) := by simp only [Matrix.mul_assoc]
    rw [this, trace_mul_comm]
    have e1 : K * P * G * Ri * R = (K * P) * G * (Ri * R) := by simp only [Matrix.mul_assoc]
    have hRiR : Ri * R = 1 := by
      have := congrArg transpose hRRi
      rwa [transpose_mul, hRt, hRit, transpose_one] at this
    rw [e1, hRiR, Matrix.mul_one, trace_mul_comm]
  have t3 : (Ri * G * P * (Kᵀ * R)).trace = (G * (P * Kᵀ)).trace := by
    have : Ri * G * P * (Kᵀ * R) = Ri * (G * P * Kᵀ * R) := by simp only [Matrix.mul_assoc]
    rw [this, trace_mul_comm]
    have e1 : G * P * Kᵀ * R * Ri = G * (P * Kᵀ) * (R * Ri) := by simp only [Matrix.mul_assoc]
    rw [e1, hRRi, Matrix.mul_one]
  have t4 : (Ri * G * P * (G * Ri)).trace = (Ω * P).trace := by
    have : Ri * G * P * (G * Ri) = Ri * (G * P * G * Ri) := by simp only [Matrix.mul_assoc]
    rw [this, trace_mul_comm, ← hGUG]
    have e1 : G * P * G * Ri * Ri = G * P * (G * (Ri * Ri)) := by simp only [Matrix.mul_assoc]
    rw [e1, tr_cyc]
    rw [show P * (G * (Ri * Ri)) * G = P * (G * (Ri * Ri) * G) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, trace_sub, trace_add]
  simp only [← Matrix.mul_assoc] at t1 t2 t3 t4 ⊢
  rw [t1, t2, t3, t4]
  ring

lemma P_pd {K P S : Mt n} (hP : P.PosSemidef) (hS : S.PosDef) (h : K * P + P * Kᵀ = S) :
    P.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hP.1 (fun v hv => ?_)
  simp only [star_trivial]
  set Q := CFC.sqrt P with hQdef
  have hQ : Q.PosSemidef := sqrt_psd
  have hQQ : Q * Q = P := sqrt_sq hP
  have hQt := symm_of_psd hQ
  have hPt := symm_of_psd hP
  by_contra hneg
  have h0 : v ⬝ᵥ (P *ᵥ v) = 0 := by
    have := hP.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at this
    linarith [not_lt.1 hneg]
  rw [← hQQ, dot_sq Q hQt, dotProduct_self_eq_zero] at h0
  have hPv : P *ᵥ v = 0 := by rw [← hQQ, ← mulVec_mulVec, h0, mulVec_zero]
  have hpos := hS.dotProduct_mulVec_pos hv
  simp only [star_trivial] at hpos
  rw [← h, add_mulVec, dotProduct_add, ← mulVec_mulVec, hPv, mulVec_zero, dotProduct_zero,
    ← mulVec_mulVec, dotProduct_mulVec v P, ← mulVec_transpose, hPt, hPv, zero_dotProduct,
    add_zero] at hpos
  exact lt_irrefl 0 hpos

end OMA.H93161

open scoped MatrixOrder

open OMA.H93161 OMA.S_mo_93161 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_93161.main := by
  intro n m Ω U Sg hΩ hU
  set R := CFC.sqrt U with hRdef
  have hRpsd : R.PosSemidef := sqrt_psd
  have hRR : R * R = U := sqrt_sq hU.posSemidef
  have hRt : Rᵀ = R := symm_of_psd hRpsd
  have hdet : IsUnit R.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    have : U.det = 0 := by rw [← hRR, det_mul, h0, zero_mul]
    exact (hU.det_pos).ne' this
  set Ri := R⁻¹ with hRidef
  have hRRi : R * Ri = 1 := mul_nonsing_inv R hdet
  have hRiR : Ri * R = 1 := nonsing_inv_mul R hdet
  have hRit : Riᵀ = Ri := by rw [hRidef, transpose_nonsing_inv, hRt]
  have hUinv : U⁻¹ = Ri * Ri := by rw [← hRR, Matrix.mul_inv_rev]
  have hRiinj : Function.Injective Ri.mulVec := fun v w h => by
    have := congrArg (R *ᵥ ·) h
    simpa [mulVec_mulVec, hRRi] using this
  set Mm := Ri * Ω * Ri with hMm
  have hMpd : Mm.PosDef := by
    have := hΩ.conjTranspose_mul_mul_same hRiinj
    rwa [conjTranspose_eq_transpose_of_trivial, hRit] at this
  set X := CFC.sqrt Mm with hXdef
  have hXpsd : X.PosSemidef := sqrt_psd
  have hXX : X * X = Mm := sqrt_sq hMpd.posSemidef
  have hXt : Xᵀ = X := symm_of_psd hXpsd
  have hXpd : X.PosDef := pd_of_sq hXpsd hXX hMpd
  set G := R * X * R with hGdef
  have hgeom : geomMean U Ω = G := rfl
  have hGt : Gᵀ = G := by rw [hGdef, transpose_mul, transpose_mul, hRt, hXt, Matrix.mul_assoc]
  have hGUG : G * (Ri * Ri) * G = Ω := by
    calc G * (Ri * Ri) * G = R * X * (R * Ri) * (Ri * R) * X * R := by
          simp only [hGdef, Matrix.mul_assoc]
      _ = R * (Ri * Ω * Ri) * R := by
          rw [hRRi, hRiR, ← hMm, ← hXX]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (R * Ri) * Ω * (Ri * R) := by simp only [Matrix.mul_assoc]
      _ = Ω := by rw [hRRi, hRiR, Matrix.one_mul, Matrix.mul_one]
  have hK : Kstar U Ω = Ri * X * R := by
    unfold Kstar; rw [hgeom, hUinv, hGdef]
    calc Ri * Ri * (R * X * R) = Ri * (Ri * R) * X * R := by simp only [Matrix.mul_assoc]
      _ = Ri * X * R := by rw [hRiR, Matrix.mul_one]
  have hN0 : R * Kstar U Ω - Ri * G = 0 := by
    rw [hK, hGdef]
    have h1 : R * (Ri * X * R) = (R * Ri) * X * R := by simp only [Matrix.mul_assoc]
    have h2 : Ri * (R * X * R) = (Ri * R) * X * R := by simp only [Matrix.mul_assoc]
    rw [h1, h2, hRRi, hRiR, sub_self]
  set S := Sg * Sgᵀ with hSdef
  have hSpsd : S.PosSemidef := by
    have := posSemidef_self_mul_conjTranspose Sg
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hcostK : ∀ K P, IsInvariantMoment K Sg P → cost Ω U K P =
      (G * S).trace + ((R * K - Ri * G) * P * (R * K - Ri * G)ᵀ).trace :=
    fun K P hKP => key_identity Ω U R Ri G K P S hRR hRRi hRt hRit hGt hGUG hKP.2
  have hcost0 : ∀ P₀, IsInvariantMoment (Kstar U Ω) Sg P₀ →
      cost Ω U (Kstar U Ω) P₀ = (G * S).trace := by
    intro P₀ h; rw [hcostK _ _ h, hN0]; simp
  refine ⟨?_, ?_, ?_⟩
  · have hS' : (R * S * R).PosSemidef := by
      have := hSpsd.conjTranspose_mul_mul_same R
      rwa [conjTranspose_eq_transpose_of_trivial, hRt] at this
    obtain ⟨Y, hYpsd, hY⟩ := syl_solve hXpd hS'
    refine ⟨Ri * Y * Ri, ?_, ?_⟩
    · have := hYpsd.conjTranspose_mul_mul_same Ri
      rwa [conjTranspose_eq_transpose_of_trivial, hRit] at this
    · rw [hK]
      have hKt : (Ri * X * R)ᵀ = R * X * Ri := by
        rw [transpose_mul, transpose_mul, hRt, hXt, hRit, Matrix.mul_assoc]
      rw [hKt]
      calc Ri * X * R * (Ri * Y * Ri) + Ri * Y * Ri * (R * X * Ri)
          = Ri * (X * (R * Ri) * Y) * Ri + Ri * (Y * (Ri * R) * X) * Ri := by
            simp only [Matrix.mul_assoc]
        _ = Ri * (X * Y + Y * X) * Ri := by
            rw [hRRi, hRiR]; simp only [Matrix.mul_one, Matrix.mul_add, Matrix.add_mul]
        _ = (Ri * R) * S * (R * Ri) := by rw [hY]; simp only [Matrix.mul_assoc]
        _ = S := by rw [hRiR, hRRi, Matrix.one_mul, Matrix.mul_one]
  · intro P₀ hP₀ K P hKP
    rw [hcost0 P₀ hP₀, hcostK K P hKP]
    have := (hKP.1.mul_mul_conjTranspose_same (R * K - Ri * G)).trace_nonneg
    rw [conjTranspose_eq_transpose_of_trivial] at this
    linarith
  · intro hSpd P₀ hP₀ K P hKP heq
    rw [hcost0 P₀ hP₀, hcostK K P hKP] at heq
    have htr : ((R * K - Ri * G) * P * (R * K - Ri * G)ᵀ).trace = 0 := by linarith
    have hpsd := hKP.1.mul_mul_conjTranspose_same (R * K - Ri * G)
    rw [conjTranspose_eq_transpose_of_trivial] at hpsd
    have hz := (hpsd.trace_eq_zero_iff).1 htr
    have hPpd : P.PosDef := P_pd hKP.1 hSpd hKP.2
    have hN : R * K - Ri * G = 0 := by
      have := col_zero hPpd (Y := (R * K - Ri * G)ᵀ) (by rw [transpose_transpose]; exact hz)
      rw [← transpose_transpose (R * K - Ri * G), this, transpose_zero]
    have hRK : R * K = Ri * G := sub_eq_zero.1 hN
    rw [hK]
    calc K = (Ri * R) * K := by rw [hRiR, Matrix.one_mul]
      _ = Ri * (R * K) := by rw [Matrix.mul_assoc]
      _ = Ri * (Ri * G) := by rw [hRK]
      _ = Ri * (Ri * R) * X * R := by rw [hGdef]; simp only [Matrix.mul_assoc]
      _ = Ri * X * R := by rw [hRiR, Matrix.mul_one]
