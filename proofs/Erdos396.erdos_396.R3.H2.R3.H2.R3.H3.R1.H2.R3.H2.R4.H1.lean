import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R4.H1 := by
  intro p k i e u hp hkp hik he hu hpu
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hpe : p ≤ p ^ e := Nat.le_self_pow (by omega) p
  have hi : i < p ^ e := by omega
  have hk : k < p ^ e := by omega
  have hvu : padicValNat p u = 0 := padicValNat.eq_zero_of_not_dvd hpu
  have hL : ((p ^ e * u + i).descFactorial (k + 1)).factorization p = e := by
    rw [WindowDemand.local_demand hp hu hi hk, Finset.sum_eq_single i]
    · rw [if_pos rfl, hvu, add_zero]
    · intro j hj hji
      show (if j = i then e + padicValNat p u else padicValNat p (i - j + (j - i))) = 0
      rw [if_neg hji]
      exact padicValNat.eq_zero_of_not_dvd fun hd => by
        have := Nat.le_of_dvd (by omega) hd
        have := Finset.mem_range.mp hj
        omega
    · exact fun hi' => absurd (Finset.mem_range.mpr (by omega)) hi'
  have hCi : padicValNat p (Nat.centralBinom i) = if p ≤ 2 * i then 1 else 0 := by
    have c := WindowBlocks.binomial_balance p i
    have z := WindowBlocks.factorial_digit p 0 i (by omega)
    simp only [mul_zero, zero_add, Nat.factorial_zero, padicValNat_one_right, add_zero] at z
    split_ifs with h
    · have d := WindowBlocks.factorial_digit p 1 (2 * i - p) (by omega)
      rw [show p * 1 + (2 * i - p) = 2 * i by omega] at d
      simp only [Nat.factorial_one, padicValNat_one_right, zero_add] at d
      omega
    · have d := WindowBlocks.factorial_digit p 0 (2 * i) (by omega)
      simp only [mul_zero, zero_add, Nat.factorial_zero, padicValNat_one_right, add_zero] at d
      omega
  rw [hL, Nat.factorization_def _ hp]
  by_cases hb : 2 * i < p ^ e
  · rw [WindowBlocks.no_boundary hb, hCi]
  · push_neg at hb
    have hpi : p ≤ 2 * i := le_trans hpe hb
    have he1 : e = 1 := by
      by_contra hne
      have h1 := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ e)
      have h3 := Nat.mul_le_mul_right p hp2
      rw [sq] at h1
      omega
    rw [WindowBlocks.boundary hi hb, hCi, if_pos hpi]
    exact ⟨fun _ => by omega, fun _ => by omega⟩
