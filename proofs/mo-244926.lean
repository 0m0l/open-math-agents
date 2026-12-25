import OMAStatements.S_mo_244926
import Mathlib

open OMA.S_mo_244926

theorem OMA.solution : type_of% @OMA.S_mo_244926.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r1 r2 d1 d2 a1 a2
    unfold parDeg
    rw [Fin.sum_univ_add]
    have h1 : ∀ i : Fin r1, Fin.append a1 a2 (Fin.castAdd r2 i) = a1 i := fun i => Fin.append_left a1 a2 i
    have h2 : ∀ j : Fin r2, Fin.append a1 a2 (Fin.natAdd r1 j) = a2 j := fun j => Fin.append_right a1 a2 j
    simp only [h1, h2, Int.cast_add]
    ring
  · intro r1 r2 p1 p2 hr1 hr2
    dsimp only
    have h1 : (0 : ℚ) < r1 := by exact_mod_cast hr1
    have h2 : (0 : ℚ) < r2 := by exact_mod_cast hr2
    have h12 : (0 : ℚ) < r1 + r2 := by linarith
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [div_lt_div_iff₀ h1 h12, div_lt_div_iff₀ h1 h2]; constructor <;> intro h <;> linarith
    · rw [div_lt_div_iff₀ h1 h2, div_lt_div_iff₀ h12 h2]; constructor <;> intro h <;> linarith
    · rw [div_eq_div_iff h1.ne' h12.ne', div_eq_div_iff h1.ne' h2.ne']; constructor <;> intro h <;> linarith
    · rw [div_eq_div_iff h1.ne' h2.ne', div_eq_div_iff h12.ne' h2.ne']; constructor <;> intro h <;> linarith
  · intro r d alpha c hr
    have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hpd : parDeg d (fun i => alpha i + c) = parDeg d alpha + (r : ℚ) * c := by
      unfold parDeg
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    refine ⟨hpd, ?_⟩
    unfold parSlope
    rw [hpd]
    field_simp [hrq]
  · intro r1 r2 d1 d2 a1 a2 c hr1 hr2
    have h1 : parSlope d1 (fun i => a1 i + c) = parSlope d1 a1 + c := by
      have hrq : (r1 : ℚ) ≠ 0 := by exact_mod_cast (by omega : r1 ≠ 0)
      unfold parSlope parDeg
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hrq]; ring
    have h2 : parSlope d2 (fun i => a2 i + c) = parSlope d2 a2 + c := by
      have hrq : (r2 : ℚ) ≠ 0 := by exact_mod_cast (by omega : r2 ≠ 0)
      unfold parSlope parDeg
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hrq]; ring
    rw [h1, h2]; constructor <;> intro h <;> linarith
  · intro k rk pk mu hpos hpk
    have hsum_ne : ((∑ i : Fin k, rk i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hnum : (∑ i : Fin k, pk i) = mu * ((∑ i : Fin k, rk i : ℕ) : ℚ) := by
      calc ∑ i : Fin k, pk i = ∑ i : Fin k, mu * (rk i : ℚ) := Finset.sum_congr rfl fun i _ => hpk i
        _ = mu * ∑ i : Fin k, (rk i : ℚ) := (Finset.mul_sum _ _ _).symm
        _ = mu * ((∑ i : Fin k, rk i : ℕ) : ℚ) := by push_cast; rfl
    rw [hnum, mul_div_cancel_right₀ _ hsum_ne]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold parDeg; rw [Fin.sum_univ_two]; norm_num
    · unfold parSlope parDeg; rw [Fin.sum_univ_two]; norm_num
    · unfold parDeg; rw [Fin.sum_univ_two]; norm_num
    · unfold parSlope parDeg; rw [Fin.sum_univ_two]; norm_num
    · intro d w hw hEq
      rcases hw with rfl | rfl
      · have : (10 : ℤ) * d = 1 := by exact_mod_cast (show (10 : ℚ) * (d : ℚ) = 1 by linarith)
        omega
      · have : (10 : ℤ) * d = -1 := by exact_mod_cast (show (10 : ℚ) * (d : ℚ) = -1 by linarith)
        omega
