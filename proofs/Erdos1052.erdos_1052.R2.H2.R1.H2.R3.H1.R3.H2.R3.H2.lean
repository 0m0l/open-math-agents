import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H2_R3.H2 := by
  intro P e
  have hne : ∀ p ∈ P, 1 + p ^ e p ≠ 0 := fun p _ => by omega
  rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨_, h2, hodd⟩ := hp
        have hz : ((1 + p ^ e p : ℕ) : ZMod 3) = 0 := by
          have hp' : (p : ZMod 3) = -1 := by
            have : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm
            rw [this, h2]; decide
          push_cast; rw [hp', Odd.neg_one_pow hodd]; ring
        have hd : 3 ∣ 1 + p ^ e p := (ZMod.natCast_eq_zero_iff _ _).mp hz
        exact (Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) hd)
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
