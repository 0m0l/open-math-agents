import OMAReductions.R_opg_giugas_conjecture_on_primality_R1
open Finset in
theorem OMA.solution : OMA.R_opg_giugas_conjecture_on_primality_R1.H1 := by
  rintro (_ | m) hn hsq h
  · omega
  obtain ⟨p, hp, k, hk⟩ : ∃ p, p.Prime ∧ p * p ∣ m + 1 := by simpa [Nat.squarefree_iff_prime_squarefree] using hsq
  have := Fact.mk hp
  have L (q) : ∑ i ∈ range (p * q), (i : ZMod p) ^ m = q * ∑ i ∈ range p, (i : ZMod p) ^ m := by
    induction q with
    | zero => simp
    | succ q ih => simp [Nat.mul_succ, sum_range_add, ih]; ring
  have L := L (p * k)
  rw [← mul_assoc, ← hk, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), Ico_add_one_right_eq_Icc] at L
  have e := congrArg (ZMod.castHom (⟨p * k, by rw [hk]; ring⟩ : p ∣ m + 1) (ZMod p)) h
  simp only [map_sum, map_pow, map_natCast, map_neg, map_one] at e
  simp [zero_pow (by omega : m ≠ 0)] at L
  simp [L] at e
