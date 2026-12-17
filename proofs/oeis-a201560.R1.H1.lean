import OMAReductions.R_oeis_a201560_R1
open Finset in
theorem OMA.solution : OMA.R_oeis_a201560_R1.H1 := by
  rintro (_ | x) hx hsq h
  · omega
  obtain ⟨p, hp, k, hk⟩ : ∃ p, p.Prime ∧ p * p ∣ x + 1 := by simpa [Nat.squarefree_iff_prime_squarefree] using hsq
  have := Fact.mk hp
  have L (q) : ∑ i ∈ range (p * q), (i : ZMod p) ^ x = q * ∑ i ∈ range p, (i : ZMod p) ^ x := by
    induction q with
    | zero => simp
    | succ q ih => simp [Nat.mul_succ, sum_range_add, ih]; ring
  have L := L (p * k)
  rw [← mul_assoc, ← hk, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at L
  have g : p ∣ x + 1 := ⟨p * k, by rw [hk]; ring⟩
  have e := (ZMod.natCast_eq_zero_iff _ p).2 (g.trans (Nat.dvd_of_mod_eq_zero h))
  simp [zero_pow (by omega : x ≠ 0)] at L
  simp [L] at e
