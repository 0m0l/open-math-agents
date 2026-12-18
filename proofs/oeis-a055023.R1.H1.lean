import OMAReductions.R_oeis_a055023_R1

theorem OMA.solution : OMA.R_oeis_a055023_R1.H1 := fun n hn hs h => by
  simp only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] at hs
  obtain ⟨p, hp, c, hc⟩ := hs
  have : Fact p.Prime := ⟨hp⟩
  have key (m) : ∑ k ∈ Finset.range (p * m), (k : ZMod p) ^ (n - 1) = m * ∑ j ∈ Finset.range p, (j : ZMod p) ^ (n - 1) := by
    induction m with
    | zero => simp
    | succ m ih => simp [Nat.mul_succ, Finset.sum_range_add, ih]; ring
  have A := key (p * c)
  rw [← mul_assoc, ← hc, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), show Finset.Ico (0 + 1) n = Finset.Icc 1 (n - 1) by ext; simp; omega] at A
  have := (ZMod.natCast_eq_zero_iff _ p).2 ((Dvd.intro (p * c) (by rw [hc]; ring)).trans h)
  push_cast at *
  rw [zero_pow (by omega), zero_add] at A
  simp_all
