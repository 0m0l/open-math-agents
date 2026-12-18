import OMAReductions.R_opg_giugas_conjecture_on_primality_R2

-- Credit: @longvvy

/-- Modulo p, each successive block of p terms gives the same power sum. -/
private lemma powerSum_blocks (p d k : ℕ) :
    (∑ j ∈ Finset.range (k * p), (j : ZMod p) ^ d) =
      (k : ZMod p) * ∑ j ∈ Finset.range p, (j : ZMod p) ^ d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp [Nat.cast_succ, add_mul]

theorem OMA.solution : OMA.R_opg_giugas_conjecture_on_primality_R2.H1 := by
  intro n hn _ _ hsq hsum
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hp, hpp⟩ := hsq
  have : Fact p.Prime := ⟨hp⟩
  have hpN : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
  -- Reduction modulo p preserves the proposed congruence.
  have h := congrArg (ZMod.castHom hpN (ZMod p)) hsum
  simp only [map_sum, map_pow, map_natCast, map_neg, map_one] at h
  have hI : Finset.Icc 1 (n - 1) = (Finset.range n).erase 0 := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  -- Include the vanishing term at zero. The block count is divisible by p.
  have hz : ((0 : ℕ) : ZMod p) ^ (n - 1) = 0 := by
    rw [Nat.cast_zero, zero_pow (by omega)]
  rw [hI, Finset.sum_erase (Finset.range n) (f := fun j => (j : ZMod p) ^ (n - 1)) hz] at h
  obtain ⟨k, hk⟩ := hpp
  have heq : n = (k * p) * p := by rw [hk, mul_comm (p * p), mul_assoc]
  have hzero := powerSum_blocks p (n - 1) (k * p)
  rw [← heq, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul] at hzero
  exact neg_ne_zero.mpr one_ne_zero (h.symm.trans hzero)
