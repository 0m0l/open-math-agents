import OMAStatements.S_mo_501508
import Mathlib

namespace OMA_Helpers

def U : ℕ → ℤ
  | 0 => 2
  | n + 1 => U n + (U n ^ 2 + 1)

theorem U_prop (n : ℕ) : (5 : ℤ) ^ (n + 1) ∣ U n ^ 2 + 1 ∧ (5 : ℤ) ∣ U n - 2 := by
  induction n with
  | zero => norm_num [U]
  | succ n ih =>
    obtain ⟨h1, k, hk⟩ := ih
    refine ⟨?_, ?_⟩
    · have e : U (n+1) ^ 2 + 1 = (U n ^ 2 + 1) * ((U n + 1) ^ 2 + 1) := by
        simp only [U]; ring
      rw [e, pow_succ]
      refine mul_dvd_mul h1 ⟨2 + 6 * k + 5 * k ^ 2, ?_⟩
      have : U n = 5 * k + 2 := by linarith
      rw [this]; ring
    · have e : U (n+1) - 2 = (U n - 2) + (U n ^ 2 + 1) := by simp only [U]; ring
      rw [e]
      exact dvd_add ⟨k, hk⟩ (dvd_trans (dvd_pow_self 5 (by omega)) h1)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_501508.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩ h
    simp only [OMA.S_mo_501508.plus] at h
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    simp [hx, hy, hz]
  · refine ⟨(1, 0, 1), by simp, ?_⟩
    simp [OMA.S_mo_501508.minus]
  · refine ⟨U, rfl, fun n => ⟨?_, ?_⟩⟩
    · have e : U (n+1) - U n = U n ^ 2 + 1 := by simp only [U]; ring
      rw [e]; exact (U_prop n).1
    · intro A _ h5
      obtain ⟨k, hk⟩ := (U_prop n).1
      have ha : ((U n : A)) ^ 2 + 1 = 0 := by
        have := congrArg (fun t : ℤ => (t : A)) hk
        push_cast at this
        rw [this, h5, zero_mul]
      intro a p
      obtain ⟨x, y, z⟩ := p
      have ha' : a ^ 2 = -1 := by
        show (U n : A) ^ 2 = -1
        linear_combination ha
      simp only [OMA.S_mo_501508.scaleZ, OMA.S_mo_501508.plus, OMA.S_mo_501508.minus,
        Prod.mk.injEq, true_and]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination (-z) * ha'
      · linear_combination (-z) * ha'
      · linear_combination (-z ^ 2) * ha'
      · linear_combination (z ^ 2) * ha'
