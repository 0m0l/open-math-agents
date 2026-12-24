import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R3_H1_R1
import Mathlib

/-! Base cases `k ≤ 2` and local admissibility of `(k - 1)! / j` for `k ≥ 3`. -/

-- Credit: @ava-huang-dev

theorem OMA.solution :
    OMA.R_Erdos647_erdos_647_variants_infinite_R3_H1_R1.H1 := by
  constructor
  · intro k _
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (N + 1)
    refine ⟨p + 1, ?_, by omega⟩
    intro j hj0 hjk
    obtain rfl : j = 1 := by omega
    exact ⟨p, hp, by simp⟩
  · intro k hk3
    have hquot : ∀ j : ℕ, 0 < j → j < k →
        0 < (k - 1).factorial / j ∧ j * ((k - 1).factorial / j) = (k - 1).factorial := by
      intro j hj0 hjk
      have hmul : j * ((k - 1).factorial / j) = (k - 1).factorial :=
        Nat.mul_div_cancel' (Nat.dvd_factorial hj0 (by omega))
      have hpos : 0 < (k - 1).factorial / j := by
        have hF : 0 < (k - 1).factorial := Nat.factorial_pos (k - 1)
        by_contra! hz
        rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hmul
        omega
      exact ⟨hpos, hmul⟩
    refine ⟨hquot, fun p hp => ⟨p, hp.pos, fun j hj0 hjk hdvd => ?_⟩⟩
    obtain ⟨hcpos, _⟩ := hquot j hj0 hjk
    let c := (k - 1).factorial / j
    have heq : (c * p - 1) + 1 = c * p := Nat.sub_add_cancel (Nat.mul_pos hcpos hp.pos)
    have hdvd_cp : p ∣ c * p := dvd_mul_left p c
    rw [← heq] at hdvd_cp
    exact hp.not_dvd_one ((Nat.dvd_add_right hdvd).mp hdvd_cp)
