import OMAReductions.R_oeis_a032448_R1

-- Step oeis-a032448.R1.H1: hypothesis H1 of reduction oeis-a032448.R1
-- Kernel search for k < 23 with kp - 1 prime (trial division up to 100), for every prime p <= 300.

namespace OMAHelp_a2pr
def pc (B n : ℕ) : Bool := decide (2 ≤ n ∧ ∀ m < B, 2 ≤ m → m < n → n % m ≠ 0)
lemma pc_of_prime {B n : ℕ} (h : n.Prime) : pc B n = true := by
  simp only [pc, decide_eq_true_eq]
  refine ⟨h.two_le, fun m _ hm2 hmn hmod => ?_⟩
  rcases h.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h' | h' <;> omega
lemma prime_of_pc {B n : ℕ} (hB : n < B * B) (h : pc B n = true) : n.Prime := by
  simp only [pc, decide_eq_true_eq] at h
  obtain ⟨h2, hm⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hlt := (Nat.not_prime_iff_minFac_lt h2).mp hp
  have hpr := Nat.minFac_prime (show n ≠ 1 by omega)
  have h2' := hpr.two_le
  have hB' : n.minFac < B := by
    by_contra hc
    push Not at hc
    have : B * B ≤ n.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hc hc
    omega
  exact hm _ hB' h2' hlt (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
def pp (B n : ℕ) : Bool := decide (n < B * B) && pc B n
lemma prime_of_pp {B n : ℕ} (h : pp B n = true) : n.Prime := by
  simp only [pp, Bool.and_eq_true, decide_eq_true_eq] at h
  exact prime_of_pc h.1 h.2
end OMAHelp_a2pr

open OMAHelp_a2pr in
theorem OMA.solution : OMA.R_oeis_a032448_R1.H1 := by
  show ∀ p : ℕ, p ≤ 300 → Nat.Prime p → ∃ q : ℕ, Nat.Prime q ∧ p ∣ (q + 1) ∧ q ≤ p ^ 2 - 1
  have key : ∀ p < 301, p.Prime → ∃ k < 23, 1 ≤ k * p ∧ pp 100 (k * p - 1) = true ∧ k * p - 1 ≤ p ^ 2 - 1 := by
    decide +kernel
  intro p h1 hp
  obtain ⟨k, -, h0, hq, hle⟩ := key p (by omega) hp
  refine ⟨k * p - 1, prime_of_pp hq, ?_, hle⟩
  rw [Nat.sub_add_cancel h0]
  exact Dvd.intro_left k rfl
