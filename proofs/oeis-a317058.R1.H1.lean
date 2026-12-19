import OMAReductions.R_oeis_a317058_R1
open Finset in
theorem OMA.solution : OMA.R_oeis_a317058_R1.H1 := by
  intro n hn hsq h
  obtain ⟨p, hp, k, hk⟩ : ∃ p, p.Prime ∧ p * p ∣ n + 1 := by simpa [Nat.squarefree_iff_prime_squarefree] using hsq
  have := Fact.mk hp
  have L (q) : ∑ i ∈ range (p * q), (i : ZMod p) ^ n = q * ∑ i ∈ range p, (i : ZMod p) ^ n := by
    induction q with
    | zero => simp
    | succ q ih => simp [Nat.mul_succ, sum_range_add, ih]; ring
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).2 (h.of_dvd ⟨p * k, by rw [hk]; ring⟩)
  have L := L (p * k)
  rw [← mul_assoc, ← hk, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), Ico_add_one_right_eq_Icc] at L
  push_cast at e
  simp [e, zero_pow (by omega : n ≠ 0)] at L
  have : ((n + 1 : ℕ) : ZMod p) = 0 := by simp [hk]
  simp [L] at this
