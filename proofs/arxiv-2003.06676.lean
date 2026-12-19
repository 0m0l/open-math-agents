import OMAStatements.S_arxiv_2003_06676
import Mathlib

lemma OMA.half_bound_2003_06676 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (B : H →L[ℂ] H) (hB : 0 ≤ B) : ‖B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)‖ ≤ ‖B‖ / 2 := by
  have hsa : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg hB
  have e : B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2) = cfc (fun x : ℝ => x - ‖B‖ / 2) B := by
    rw [cfc_sub (fun x : ℝ => x) (fun _ => ‖B‖ / 2) B, cfc_id' ℝ B, cfc_const (‖B‖ / 2) B]
  rw [e]
  refine norm_cfc_le (by positivity) fun x hx => ?_
  have h0 : 0 ≤ x := spectrum_nonneg_of_nonneg hB hx
  have h1 : x ≤ ‖B‖ := (le_algebraMap_iff_spectrum_le (a := B)).mp hsa.le_algebraMap_norm_self x hx
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_06676.main := by
  intro H _ _ _ B C hB
  set B' := B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2) with hB'
  have hb := OMA.half_bound_2003_06676 B hB
  have comm : B * C - C * B = B' * C - C * B' := by
    simp only [hB', sub_mul, mul_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]; abel
  constructor
  · rw [comm]
    calc ‖B' * C - C * B'‖ ≤ ‖B' * C‖ + ‖C * B'‖ := norm_sub_le _ _
      _ ≤ ‖B'‖ * ‖C‖ + ‖C‖ * ‖B'‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖B‖ / 2 * ‖C‖ + ‖C‖ * (‖B‖ / 2) := by gcongr
      _ = ‖B‖ * ‖C‖ := by ring
  · intro hC
    set C' := C - algebraMap ℝ (H →L[ℂ] H) (‖C‖ / 2) with hC'
    have hc := OMA.half_bound_2003_06676 C hC
    have comm2 : B * C - C * B = B' * C' - C' * B' := by
      simp only [hB', hC', sub_mul, mul_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_sub, smul_smul]
      rw [mul_comm (‖B‖ / 2) (‖C‖ / 2)]; abel
    rw [comm2]
    calc ‖B' * C' - C' * B'‖ ≤ ‖B' * C'‖ + ‖C' * B'‖ := norm_sub_le _ _
      _ ≤ ‖B'‖ * ‖C'‖ + ‖C'‖ * ‖B'‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖B‖ / 2 * (‖C‖ / 2) + ‖C‖ / 2 * (‖B‖ / 2) := by gcongr
      _ = ‖B‖ * ‖C‖ / 2 := by ring
