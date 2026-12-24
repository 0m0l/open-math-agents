import OMAReductions.R_oeis_a132129_R1

theorem OMA.solution : OMA.R_oeis_a132129_R1.H2 := by
  intro n p hn hp hnd
  by_contra hcon
  push Not at hcon
  set L := Nat.digits n p with hL
  have hlt : ∀ d ∈ L, d < n := fun d hd => Nat.digits_lt_base (by omega) hd
  have hsub : L.toFinset ⊆ Finset.range n := by
    intro d hd
    rw [List.mem_toFinset] at hd
    exact Finset.mem_range.mpr (hlt d hd)
  have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
  have hlen : L.length ≤ n := by
    rw [← hcard]
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range n)
  have heq : L.length = n := by omega
  have hfs : L.toFinset = Finset.range n :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, hcard, heq])
  have hsum : L.sum = ∑ d ∈ Finset.range n, d := by
    rw [← hfs, List.sum_toFinset _ hnd]; simp
  -- p is congruent to its digit sum modulo n - 1
  have hmod : n % (n - 1) = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hpmod : p ≡ L.sum [MOD n - 1] := Nat.modEq_digits_sum (n - 1) n hmod p
  -- p is large
  have hp0 : p ≠ 0 := hp.ne_zero
  have hbig : n ^ n ≤ n * p := by
    have := Nat.base_pow_length_digits_le n p (by omega) hp0
    rw [← hL, heq] at this
    exact this
  have hpow : n ^ n = n * n ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hge : n ^ (n - 1) ≤ p := by
    rw [hpow] at hbig
    exact Nat.le_of_mul_le_mul_left hbig (by omega)
  have hnp : n ≤ p := by
    have : n ≤ n ^ (n - 1) :=
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  -- a common divisor d ≥ 2 of n - 1 and the digit sum divides p, contradicting primality
  have key : ∀ d : ℕ, 2 ≤ d → d ∣ n - 1 → d ∣ L.sum → False := by
    intro d hd hd1 hd2
    have h1 : p ≡ L.sum [MOD d] := hpmod.of_dvd hd1
    have hdp : d ∣ p := (Nat.modEq_zero_iff_dvd).mp (h1.trans ((Nat.modEq_zero_iff_dvd).mpr hd2))
    have hdle : d ≤ n - 1 := Nat.le_of_dvd (by omega) hd1
    rcases hp.eq_one_or_self_of_dvd d hdp with h | h <;> omega
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- n even: n - 1 divides the digit sum
    apply key (n - 1) (by omega) dvd_rfl
    rw [hsum, Finset.sum_range_id]
    refine ⟨k, ?_⟩
    subst hk
    rw [show (k + k) * (k + k - 1) = 2 * ((k + k - 1) * k) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  · -- n odd: (n - 1) / 2 is a common divisor
    apply key k (by omega)
    · exact ⟨2, by omega⟩
    · rw [hsum, Finset.sum_range_id]
      refine ⟨2 * k + 1, ?_⟩
      subst hk
      rw [show (2 * k + 1 - 1) = 2 * k by omega,
        show (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) by ring]
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
