import OMAStatements.S_mo_478267
import Mathlib.Tactic.Ring

open OMA.S_mo_478267

namespace OMA_Helpers

section Koszul

variable {K : Type} [Field K] {n : ℕ}

private lemma frobPairing_zero_of_skew_symm (h2 : (2 : K) ≠ 0)
    {A B : Matrix (Fin n) (Fin n) K} (hA : isSkewSymm A) (hB : isSymm B) :
    frobPairing A B = 0 := by
  have hneg : frobPairing A B = -frobPairing A B := by
    calc
      frobPairing A B = ∑ j : Fin n, ∑ i : Fin n, A i j * B i j := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, -(A j i * B j i) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hAji : A i j = -A j i := by
          have := congr_fun (congr_fun hA j) i
          simpa [Matrix.transpose_apply] using this
        have hBji : B i j = B j i := by
          have := congr_fun (congr_fun hB j) i
          simpa [Matrix.transpose_apply] using this
        rw [hAji, hBji]
        ring
      _ = -frobPairing A B := by
        unfold frobPairing
        simp [Finset.sum_neg_distrib]
  have hmul : (2 : K) * frobPairing A B = 0 := by
    calc
      (2 : K) * frobPairing A B = frobPairing A B + frobPairing A B := by ring
      _ = frobPairing A B + (-frobPairing A B) := by nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp hmul).resolve_left h2

private def eMat (i j : Fin n) : Matrix (Fin n) (Fin n) K :=
  fun r c => if r = i ∧ c = j then 1 else 0

private lemma frobPairing_eMat_left (i j : Fin n) (B : Matrix (Fin n) (Fin n) K) :
    frobPairing (eMat i j) B = B i j := by
  unfold frobPairing eMat
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro c _ hcj
      simp [hcj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro r _ hri
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [hri]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma frobPairing_eMat_right (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    frobPairing A (eMat i j) = A i j := by
  unfold frobPairing eMat
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro c _ hcj
      simp [hcj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro r _ hri
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [hri]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma frobPairing_sub_left (A₁ A₂ B : Matrix (Fin n) (Fin n) K) :
    frobPairing (A₁ - A₂) B = frobPairing A₁ B - frobPairing A₂ B := by
  unfold frobPairing
  simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma frobPairing_add_right (A B₁ B₂ : Matrix (Fin n) (Fin n) K) :
    frobPairing A (B₁ + B₂) = frobPairing A B₁ + frobPairing A B₂ := by
  unfold frobPairing
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma isSkewSymm_eMat_sub (i j : Fin n) :
    isSkewSymm (eMat (K := K) i j - eMat j i) := by
  ext r c
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, eMat]
  have h1 : (r = i ∧ c = j) ↔ (c = j ∧ r = i) := and_comm
  have h2 : (r = j ∧ c = i) ↔ (c = i ∧ r = j) := and_comm
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  ring

private lemma isSymm_eMat_add (i j : Fin n) :
    isSymm (eMat (K := K) i j + eMat j i) := by
  ext r c
  simp only [Matrix.transpose_apply, Matrix.add_apply, eMat]
  have h1 : (r = i ∧ c = j) ↔ (c = j ∧ r = i) := and_comm
  have h2 : (r = j ∧ c = i) ↔ (c = i ∧ r = j) := and_comm
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  ring

end Koszul

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_478267.main := by
  intro K _ h2 n
  refine ⟨?_, ?_, ?_⟩
  · intro B
    constructor
    · intro hB A hA
      exact OMA_Helpers.frobPairing_zero_of_skew_symm h2 hA hB
    · intro h
      ext i j
      have h0 := h (OMA_Helpers.eMat i j - OMA_Helpers.eMat j i)
        (OMA_Helpers.isSkewSymm_eMat_sub i j)
      rw [OMA_Helpers.frobPairing_sub_left, OMA_Helpers.frobPairing_eMat_left,
        OMA_Helpers.frobPairing_eMat_left] at h0
      exact (sub_eq_zero.mp h0).symm
  · intro A
    constructor
    · intro hA B hB
      exact OMA_Helpers.frobPairing_zero_of_skew_symm h2 hA hB
    · intro h
      ext i j
      have h0 := h (OMA_Helpers.eMat i j + OMA_Helpers.eMat j i)
        (OMA_Helpers.isSymm_eMat_add i j)
      rw [OMA_Helpers.frobPairing_add_right, OMA_Helpers.frobPairing_eMat_right,
        OMA_Helpers.frobPairing_eMat_right] at h0
      exact eq_neg_of_add_eq_zero_right h0
  · intro M
    refine ⟨((2 : K)⁻¹ • (M - M.transpose), (2 : K)⁻¹ • (M + M.transpose)), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · ext i j
        simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply,
          Matrix.sub_apply, smul_eq_mul]
        ring
      · ext i j
        simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        ring
      · ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.transpose_apply, smul_eq_mul]
        have hinv : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
        calc
          (2 : K)⁻¹ * (M i j - M j i) + (2 : K)⁻¹ * (M i j + M j i)
              = ((2 : K)⁻¹ * 2) * M i j := by ring
          _ = 1 * M i j := by rw [hinv]
          _ = M i j := one_mul _
    · rintro ⟨A, B⟩ ⟨hA, hB, hAB⟩
      have hA_eq : A = (2 : K)⁻¹ • (M - M.transpose) := by
        ext i j
        have h1 : A i j + B i j = M i j := congr_fun (congr_fun hAB i) j
        have h2' : -A i j + B i j = M j i := by
          have hAi : A j i = -A i j := by
            simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA i) j
          have hBi : B j i = B i j := by
            simpa [Matrix.transpose_apply] using congr_fun (congr_fun hB i) j
          have := congr_fun (congr_fun hAB j) i
          simpa [Matrix.add_apply, hAi, hBi] using this
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
        have hinv : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
        calc
          A i j = 1 * A i j := (one_mul _).symm
          _ = ((2 : K)⁻¹ * 2) * A i j := by rw [hinv]
          _ = (2 : K)⁻¹ * ((A i j + B i j) - (-A i j + B i j)) := by ring
          _ = (2 : K)⁻¹ * (M i j - M j i) := by rw [h1, h2']
      have hB_eq : B = (2 : K)⁻¹ • (M + M.transpose) := by
        ext i j
        have h1 : A i j + B i j = M i j := congr_fun (congr_fun hAB i) j
        have h2' : -A i j + B i j = M j i := by
          have hAi : A j i = -A i j := by
            simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA i) j
          have hBi : B j i = B i j := by
            simpa [Matrix.transpose_apply] using congr_fun (congr_fun hB i) j
          have := congr_fun (congr_fun hAB j) i
          simpa [Matrix.add_apply, hAi, hBi] using this
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
        have hinv : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
        calc
          B i j = 1 * B i j := (one_mul _).symm
          _ = ((2 : K)⁻¹ * 2) * B i j := by rw [hinv]
          _ = (2 : K)⁻¹ * ((A i j + B i j) + (-A i j + B i j)) := by ring
          _ = (2 : K)⁻¹ * (M i j + M j i) := by rw [h1, h2']
      exact Prod.ext hA_eq hB_eq
