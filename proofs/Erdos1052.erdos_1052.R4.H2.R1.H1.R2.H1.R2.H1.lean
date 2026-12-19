import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H1_R2
import Mathlib

namespace OMASol1052H1

lemma minFac_five (N : ℕ) (h2 : N % 2 = 1) (h3 : N % 3 ≠ 0) (h5 : N % 5 = 0) :
    N.minFac = 5 := by
  have hN1 : N ≠ 1 := by omega
  have hp := Nat.minFac_prime hN1
  have hle : N.minFac ≤ 5 := Nat.minFac_le_of_dvd (by norm_num) (Nat.dvd_of_mod_eq_zero h5)
  have hdvd := Nat.minFac_dvd N
  have htwo := hp.two_le
  rcases (by omega : N.minFac = 2 ∨ N.minFac = 3 ∨ N.minFac = 4 ∨ N.minFac = 5)
    with h | h | h | h
  · rw [h] at hdvd; omega
  · rw [h] at hdvd; omega
  · rw [h] at hdvd; omega
  · exact h

lemma sq_mod_r (r : ℕ) (h3 : r < 60) (h1 : r % 2 = 1) (h5 : r % 5 = 2 ∨ r % 5 = 3) :
    r * r % 60 = 9 ∨ r * r % 60 = 49 := by
  interval_cases r <;> omega

lemma sq_mod (x : ℕ) (h2 : x % 2 = 1) (h5 : x % 5 = 2 ∨ x % 5 = 3) :
    x * x % 60 = 9 ∨ x * x % 60 = 49 := by
  rw [Nat.mul_mod]
  exact sq_mod_r (x % 60) (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)

lemma half_minFac (y : ℕ) (h : y % 60 = 9 ∨ y % 60 = 49) : ((1 + y) / 2).minFac = 5 :=
  minFac_five _ (by omega) (by omega) (by omega)

end OMASol1052H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H1_R2.H1 := by
  intro q e hq he h5
  obtain ⟨m, rfl⟩ := he
  have hm : (m + m) / 2 = m := by omega
  rw [hm] at h5
  rw [pow_add]
  have hodd : q ^ m % 2 = 1 := Nat.odd_iff.mp hq.pow
  exact OMASol1052H1.half_minFac _ (OMASol1052H1.sq_mod (q ^ m) hodd h5)
