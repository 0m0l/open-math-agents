import OMAReductions.R_Erdos376_erdos_376_R2
import Mathlib

/-! `105 = 3 * 5 * 7`; a number divisible by none of these primes is coprime to `105`. -/

theorem OMA.solution : OMA.R_Erdos376_erdos_376_R2.H3 := by
  rintro ⟨S, hS, hn⟩
  refine hS.mono fun n hmem => ?_
  obtain ⟨h3, h5, h7⟩ := hn n hmem
  show n.centralBinom.Coprime 105
  have c3 : n.centralBinom.Coprime 3 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h3)
  have c5 : n.centralBinom.Coprime 5 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5)
  have c7 : n.centralBinom.Coprime 7 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h7)
  have : (105 : ℕ) = 3 * 5 * 7 := by norm_num
  rw [this]
  exact Nat.Coprime.mul_right (Nat.Coprime.mul_right c3 c5) c7
