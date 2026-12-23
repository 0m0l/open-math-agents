import OMAStatements.S_mo_292843

open OMA.S_mo_292843
open Matrix

namespace MO292843

lemma posdef_add {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef) (c : ℝ) (hc : 0 < c) :
    (K + c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hK (Matrix.PosDef.one.smul hc)

lemma posdef_gram {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 < c) :
    (Kᵀ * K + c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have h : (Kᵀ * K).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self K
  exact posdef_add _ h c hc

lemma inv_mulVec_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {w z : Fin n → ℝ}
    (h : M *ᵥ w = z) : M⁻¹ *ᵥ z = w := by
  have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

lemma mulVec_inv_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (z : Fin n → ℝ) :
    M *ᵥ (M⁻¹ *ᵥ z) = z := by
  have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

lemma dot_symm {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hs : Kᵀ = K) (x y : Fin n → ℝ) :
    x ⬝ᵥ K *ᵥ y = y ⬝ᵥ K *ᵥ x := by
  have h : ∀ x y : Fin n → ℝ, x ⬝ᵥ K *ᵥ y = (K *ᵥ x) ⬝ᵥ y := by
    intro x y
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hs]
  rw [h x y, dotProduct_comm]

lemma kernel_expand {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hs : Kᵀ = K) (Y a d : Fin n → ℝ)
    (c : ℝ) (hc : K *ᵥ a + c • a = Y) :
    ((Y - K *ᵥ (a + d)) ⬝ᵥ (Y - K *ᵥ (a + d)) + c * ((a + d) ⬝ᵥ K *ᵥ (a + d))) =
      ((Y - K *ᵥ a) ⬝ᵥ (Y - K *ᵥ a) + c * (a ⬝ᵥ K *ᵥ a)) +
        ((K *ᵥ d) ⬝ᵥ (K *ᵥ d) + c * (d ⬝ᵥ K *ᵥ d)) := by
  have e1 : Y - K *ᵥ (a + d) = c • a - K *ᵥ d := by
    rw [← hc, Matrix.mulVec_add]; ext i; simp
  have e2 : Y - K *ᵥ a = c • a := by
    rw [← hc]; ext i; simp
  have h1 := dot_symm hs d a
  have h2 : (K *ᵥ d) ⬝ᵥ a = a ⬝ᵥ K *ᵥ d := dotProduct_comm _ _
  rw [e1, e2]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [h1, h2]
  ring

lemma ridge_expand {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (Y a d : Fin n → ℝ)
    (c : ℝ) (hc : (Kᵀ * K + c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ a = Kᵀ *ᵥ Y) :
    ((Y - K *ᵥ (a + d)) ⬝ᵥ (Y - K *ᵥ (a + d)) + c * ((a + d) ⬝ᵥ (a + d))) =
      ((Y - K *ᵥ a) ⬝ᵥ (Y - K *ᵥ a) + c * (a ⬝ᵥ a)) +
        ((K *ᵥ d) ⬝ᵥ (K *ᵥ d) + c * (d ⬝ᵥ d)) := by
  have hc' : (Kᵀ *ᵥ (K *ᵥ a)) + c • a = Kᵀ *ᵥ Y := by
    rw [← hc, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have key : d ⬝ᵥ (Kᵀ *ᵥ (Y - K *ᵥ a)) = c * (d ⬝ᵥ a) := by
    have : Kᵀ *ᵥ (Y - K *ᵥ a) = c • a := by
      rw [Matrix.mulVec_sub, ← hc']; ext i; simp
    rw [this, dotProduct_smul, smul_eq_mul]
  have key2 : (K *ᵥ d) ⬝ᵥ (Y - K *ᵥ a) = c * (d ⬝ᵥ a) := by
    rw [← key, dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct] at *
  have h3 : a ⬝ᵥ d = d ⬝ᵥ a := dotProduct_comm _ _
  have h4 : (Y - K *ᵥ a) ⬝ᵥ (K *ᵥ d) = (K *ᵥ d) ⬝ᵥ (Y - K *ᵥ a) := dotProduct_comm _ _
  simp only [dotProduct_sub, sub_dotProduct] at h4
  have h5 : (K *ᵥ d) ⬝ᵥ Y = Y ⬝ᵥ (K *ᵥ d) := dotProduct_comm _ _
  have h6 : (K *ᵥ d) ⬝ᵥ (K *ᵥ a) = (K *ᵥ a) ⬝ᵥ (K *ᵥ d) := dotProduct_comm _ _
  have h3' : c * (a ⬝ᵥ d) = c * (d ⬝ᵥ a) := by rw [h3]
  linarith

lemma dot_self_nn {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simpa using dotProduct_star_self_nonneg v

lemma kernelObj_eq {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ) (Y : Fin n → ℝ) (lam : ℝ)
    (b : Fin n → ℝ) :
    kernelObj K Y lam b =
      (1 / (n : ℝ)) * ((Y - K *ᵥ b) ⬝ᵥ (Y - K *ᵥ b) + (lam * n) * (b ⬝ᵥ K *ᵥ b)) := by
  have : (n : ℝ) ≠ 0 := by positivity
  unfold kernelObj
  field_simp

lemma ridgeObj_eq {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ) (Y : Fin n → ℝ) (lam : ℝ)
    (b : Fin n → ℝ) :
    ridgeObj K Y lam b =
      (1 / (n : ℝ)) * ((Y - K *ᵥ b) ⬝ᵥ (Y - K *ᵥ b) + (lam * n) * (b ⬝ᵥ b)) := by
  have : (n : ℝ) ≠ 0 := by positivity
  unfold ridgeObj
  field_simp

end MO292843

theorem OMA.solution : type_of% @OMA.S_mo_292843.main := by
  intro n hn K hK Y lam hlam
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < lam * n := mul_pos hlam hn'
  generalize hcdef : lam * (n : ℝ) = c at hc ⊢
  have hKt : Kᵀ = K := by
    have h := hK.1.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hA := MO292843.posdef_add K hK c hc
  have hB := MO292843.posdef_gram K c hc
  have hA1 : K *ᵥ ((K + c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ Y) +
      c • ((K + c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ Y) = Y := by
    have := MO292843.mulVec_inv_eq hA Y
    rwa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at this
  have hB1 := MO292843.mulVec_inv_eq hB (Kᵀ *ᵥ Y)
  generalize ha1 : (K + c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ Y = a1 at hA1 ⊢
  generalize ha2 : (Kᵀ * K + c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Kᵀ *ᵥ Y) = a2 at hB1 ⊢
  have hnn : ∀ d : Fin n → ℝ, 0 ≤ d ⬝ᵥ K *ᵥ d := by
    intro d
    simpa using hK.dotProduct_mulVec_nonneg d
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    rw [MO292843.kernelObj_eq hn, MO292843.kernelObj_eq hn, hcdef]
    have h := MO292843.kernel_expand hKt Y a1 (b - a1) c hA1
    rw [show a1 + (b - a1) = b by abel] at h
    rw [h]
    have h1 := mul_nonneg hc.le (hnn (b - a1))
    have h2 := MO292843.dot_self_nn (K *ᵥ (b - a1))
    have : 0 ≤ (1 / (n : ℝ)) * ((K *ᵥ (b - a1)) ⬝ᵥ (K *ᵥ (b - a1)) + c * ((b - a1) ⬝ᵥ K *ᵥ (b - a1))) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  · intro a
    constructor
    · intro h
      have h0 := h a2
      rw [MO292843.ridgeObj_eq hn, MO292843.ridgeObj_eq hn, hcdef] at h0
      have he := MO292843.ridge_expand (K := K) Y a2 (a - a2) c hB1
      rw [show a2 + (a - a2) = a by abel] at he
      rw [he] at h0
      have h3 : 0 ≤ (1 / (n : ℝ)) := by positivity
      have h4 := MO292843.dot_self_nn (K *ᵥ (a - a2))
      have h5 := MO292843.dot_self_nn (a - a2)
      have h6 : (1 / (n : ℝ)) * (c * ((a - a2) ⬝ᵥ (a - a2))) ≤ 0 := by
        nlinarith [mul_nonneg h3 h4]
      have h7 : (a - a2) ⬝ᵥ (a - a2) = 0 := by
        have : 0 < (1 / (n : ℝ)) * c := by positivity
        have h8 : (1 / (n : ℝ)) * c * ((a - a2) ⬝ᵥ (a - a2)) ≤ 0 := by linarith
        nlinarith
      have h9 := (dotProduct_self_eq_zero).mp h7
      exact sub_eq_zero.mp h9
    · intro h b
      rw [h, MO292843.ridgeObj_eq hn, MO292843.ridgeObj_eq hn, hcdef]
      have he := MO292843.ridge_expand (K := K) Y a2 (b - a2) c hB1
      rw [show a2 + (b - a2) = b by abel] at he
      rw [he]
      have h4 := MO292843.dot_self_nn (K *ᵥ (b - a2))
      have h5 := mul_nonneg hc.le (MO292843.dot_self_nn (b - a2))
      have : 0 ≤ (1 / (n : ℝ)) * ((K *ᵥ (b - a2)) ⬝ᵥ (K *ᵥ (b - a2)) + c * ((b - a2) ⬝ᵥ (b - a2))) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
  · have hc0 : c ≠ 0 := hc.ne'
    have hB1' := hB1
    rw [hKt] at hB1'
    have hB2 : K *ᵥ (K *ᵥ a2) + c • a2 = K *ᵥ Y := by
      rw [← hB1', Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    constructor
    · intro h
      rw [h] at hA1
      have hKY : K *ᵥ Y = K *ᵥ (K *ᵥ a2) + c • (K *ᵥ a2) := by
        conv_lhs => rw [← hA1]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      have h1 : K *ᵥ a2 = a2 := by
        have : c • (K *ᵥ a2) = c • a2 := by
          have h2 := hB2.trans hKY
          exact (add_left_cancel h2).symm
        exact smul_right_injective _ hc0 this
      rw [h1] at hA1
      rw [← hA1, Matrix.mulVec_add, Matrix.mulVec_smul, h1]
    · intro h
      set w : Fin n → ℝ := (1 / (1 + c)) • Y with hw
      have hc1 : (1 + c) ≠ 0 := by positivity
      have hKw : K *ᵥ w = w := by
        rw [hw, Matrix.mulVec_smul, h]
      have hAw : (K + c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w = Y := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hKw, hw]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
      have hBw : (Kᵀ * K + c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w = Kᵀ *ᵥ Y := by
        rw [hKt, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
          hKw, hKw, h, ← hAw, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hKw]
      have e1 : a1 = w := by
        rw [← ha1]; exact MO292843.inv_mulVec_eq hA hAw
      have e2 : a2 = w := by
        rw [← ha2]; exact MO292843.inv_mulVec_eq hB hBw
      rw [e1, e2]
  · intro v μ hv
    have hsv : ∀ x : Fin n → ℝ, v ⬝ᵥ K *ᵥ x = μ * (v ⬝ᵥ x) := by
      intro x
      rw [MO292843.dot_symm hKt v x, hv, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have hB2 : K *ᵥ (K *ᵥ a2) + c • a2 = K *ᵥ Y := by
      rw [hKt] at hB1
      rw [← hB1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    refine ⟨?_, ?_⟩
    · by_cases hv0 : v = 0
      · subst hv0; simp
      · have hpos : 0 < v ⬝ᵥ v :=
          lt_of_le_of_ne (MO292843.dot_self_nn v)
            (Ne.symm (fun h => hv0 (dotProduct_self_eq_zero.mp h)))
        have hμ : 0 ≤ μ := by
          by_contra hneg
          have h1 := hnn v
          rw [hsv] at h1
          nlinarith
        have h2 : v ⬝ᵥ Y = (μ + c) * (v ⬝ᵥ a1) := by
          conv_lhs => rw [← hA1]
          rw [dotProduct_add, hsv, dotProduct_smul, smul_eq_mul]
          ring
        have h3 : μ + c ≠ 0 := by positivity
        rw [h2]
        field_simp
    · have h2 : μ * (v ⬝ᵥ Y) = (μ ^ 2 + c) * (v ⬝ᵥ a2) := by
        have h3 : v ⬝ᵥ K *ᵥ Y = v ⬝ᵥ (K *ᵥ (K *ᵥ a2) + c • a2) := by rw [hB2]
        rw [dotProduct_add, hsv, hsv, dotProduct_smul, smul_eq_mul] at h3
        rw [hsv] at h3
        nlinarith [h3]
      have h3 : μ ^ 2 + c ≠ 0 := by positivity
      rw [mul_comm (μ ^ 2 + c) (v ⬝ᵥ a2)] at h2
      field_simp
      linarith
