import OMAReductions.R_oeis_a283806_R1

private theorem residue {L q : ℕ} (period : 2^L ≡ 1 [MOD q]) (i : ℕ) :
    2^i ≡ 2^(i%L) [MOD q] := by
  have v := (period.pow (i/L)).mul_left (2^(i%L))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at v
  exact v

theorem OMA.solution : OMA.R_oeis_a283806_R1.H1 := by
  rintro n ⟨_, j, ⟨small, prime⟩, _⟩ ⟨_, _, S, primes, cover⟩
  let L := ∏ q ∈ S, (q-1)
  have pos : 0 < L := Finset.prod_pos fun q h => Nat.sub_pos_of_lt (primes q h).one_lt
  let p := n-2^j
  have repr : p+2^j = n := Nat.sub_add_cancel small.le
  have finite (i : ℕ) (hi : i < L) :
      ∃ q : ℕ, q.Prime ∧ q ∣ 2^L-1 ∧ p+2^(j%L) ≡ 2^i [MOD q] := by
    obtain ⟨q, hq, dvd⟩ := cover (L-i) (by omega)
    have pr := primes q hq
    have low : 1 ≤ n*2^(L-i) := by
      have : 0 < n := Nat.zero_lt_of_lt small
      apply Nat.succ_le_of_lt
      positivity
    have eq := ((Nat.modEq_iff_dvd' low).mpr dvd).symm
    have odd : q ≠ 2 := by
      intro two
      rw [two] at eq
      have even : 2 ∣ n*2^(L-i) := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
      have bad := even.modEq_zero_nat.symm.trans eq
      exact (by decide : ¬ 0 ≡ 1 [MOD 2]) bad
    have dv : q-1 ∣ L := Finset.dvd_prod_of_mem (fun r : ℕ => r-1) hq
    have period : 2^L ≡ 1 [MOD q] := by
      obtain ⟨m, hm⟩ := dv
      rw [hm, pow_mul]
      simpa using (Nat.ModEq.pow_card_sub_one_eq_one pr
        (Nat.coprime_two_left.mpr (pr.odd_of_ne_two odd))).pow m
    have mult := eq.mul_right (2^i)
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hi.le, one_mul] at mult
    have shift := (residue period j).symm.add_left p
    rw [repr] at shift
    have drop := period.mul_left n
    rw [mul_one] at drop
    exact ⟨q, pr, (Nat.modEq_iff_dvd' (by apply Nat.succ_le_of_lt; positivity)).mp period.symm,
      shift.trans (drop.symm.trans mult)⟩
  have jm := Nat.mod_lt j pos
  obtain ⟨q, pr, dv, h⟩ := finite _ jm
  have eq : p ≡ 0 [MOD q] := by
    apply Nat.ModEq.add_right_cancel' (2^(j%L))
    rwa [zero_add]
  have same := (Nat.prime_dvd_prime_iff_eq pr prime).mp (Nat.modEq_zero_iff_dvd.mp eq)
  exact ⟨L, p, j%L, pos, prime, by change q = p at same; rwa [← same], jm, finite⟩
