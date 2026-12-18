import OMAStatements.S_oeis_a239800

/- Jianing Song's conjecture, statement #32177 and first proof #32188.
   The previous shortening, receipt #10962 in merge 27d4685278, uses a factorial seed.
   Here the seed is a prime p = 2Km + 1. Every earlier candidate divides
   (p - 1)!, which is coprime to p. -/

private theorem prime_shift {a d : ℕ} (hd : 0 < d) (h : a.Coprime d) :
    ∃ t : ℕ, 0 < t ∧ (a + d * t).Prime := by
  obtain ⟨p, hlt, hp, heq⟩ := Nat.forall_exists_prime_gt_and_modEq a hd.ne' h
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hlt.le).mp heq.symm
  refine ⟨t, ?_, ?_⟩
  · by_contra! hz
    have : t = 0 := by omega
    simp [this] at ht
    omega
  · rwa [show a + d * t = p by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a239800.main := by
  intro K hK
  obtain ⟨m, hm, hp⟩ := prime_shift (d := 2 * K) (by omega) (Nat.coprime_one_left _)
  let L := (2 * K * m).factorial
  have hL : 0 < L := Nat.factorial_pos _
  have hc : (1 + 2 * K * m).Coprime (2 * K * L) := by
    apply Nat.coprime_mul_iff_right.mpr
    refine ⟨hp.coprime_iff_not_dvd.mpr ?_, hp.coprime_factorial_of_lt (by omega)⟩
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by nlinarith [Nat.mul_le_mul_left (2*K) hm])
  obtain ⟨t, ht, hprime⟩ := prime_shift (by positivity) hc
  let n := m + L * t
  have htop : (2 * n * K + 1).Prime := by
    convert hprime using 1
    dsimp only [n]
    ring
  refine ⟨n, by dsimp [n]; omega, ?_⟩
  unfold OMA.S_oeis_a239800.A016014
  apply le_antisymm
  · exact Nat.sInf_le ⟨hK, htop⟩
  refine le_csInf ⟨K, hK, htop⟩ ?_
  rintro k ⟨hk, hkprime⟩
  by_contra! hlt
  have hd : 2 * m * k + 1 ∣ L := Nat.dvd_factorial (by positivity)
    (by nlinarith [Nat.mul_le_mul_left (2*m) (Nat.succ_le_of_lt hlt)])
  have he : 2 * n * k + 1 = (2 * m * k + 1) + L * (2 * k * t) := by dsimp [n]; ring
  rw [he] at hkprime
  rcases hkprime.eq_one_or_self_of_dvd _ (dvd_add dvd_rfl (hd.mul_right _)) with h | h
  · have : 0 < 2 * m * k := by positivity
    omega
  · have : 0 < L * (2 * k * t) := by positivity
    omega
