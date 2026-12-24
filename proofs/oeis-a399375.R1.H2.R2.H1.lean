import OMAReductions.R_oeis_a399375_R1_H2_R2

/-!
# oeis-a399375.R1.H2.R2.H1

Fix `d > 0` and `m` with `2^d ≡ 1 (mod m)`. By strong induction on `k ≥ 1` we show, for every `j`:
if `2^j * A163511 k` is a `d`-th power then `2^(j+1) * k + 2 ≡ 3 * 2^r (mod m)` for some `r < d`.

* `k = 1`: `2^(j+1)` is a `d`-th power, so `d ∣ j + 1` and `2^(j+1) + 2 ≡ 3`.
* `k = 2n`: `2^j * A163511 (2n) = 2^(j+1) * A163511 n`; use the claim for `n` and `j + 1`.
* `k = 2n+1`: `A163511 k = A003961 (A163511 n)` is odd, so `d ∣ j` and it is a `d`-th power; by
  `shift_power` so is `A163511 n`, and the claim for `n` with `j = 0` gives
  `2n + 2 ≡ 3 * 2^r`, hence `2^(j+1) (2n+1) + 2 ≡ 2 (2n+2) ≡ 3 * 2^(r+1)`.

The case `j = 0` is H1. Uses `shift_power` and `tree_pos` from the reduction by @ddanila
(prime-shift inverse adapted there from the upstream R1.H1 proof).
-/

namespace OMA.P_oeis_a399375_R1_H2_R2_H1

open OMA.S_oeis_a399375 OMA.R_oeis_a399375_R1_H2_R2

theorem tree_eq (n : ℕ) : A163511 n =
    if n ≤ 1 then n + 1
    else if n % 2 = 0 then 2 * A163511 (n / 2) else A003961 (A163511 (n / 2)) := by
  rw [A163511]

theorem shift_odd (n : ℕ) : ¬ 2 ∣ A003961 n := by
  unfold A003961
  rw [Prime.dvd_prod_iff Nat.prime_two.prime]
  rintro ⟨q, hq, h2⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  have hpp := Nat.prime_of_mem_primeFactorsList hp
  have hge : p + 1 ≤ nextPrime p := (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).1
  have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (nextPrime_is_prime p)).1 h2
  have := hpp.two_le
  omega

theorem split_two {j O u d : ℕ} (hO : ¬ 2 ∣ O) (hd : 0 < d) (h : 2 ^ j * O = u ^ d) :
    d ∣ j ∧ ∃ w, O = w ^ d := by
  have hO0 : O ≠ 0 := by rintro rfl; exact hO (dvd_zero 2)
  have hu : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hd.ne'] at h
    exact hO0 ((mul_eq_zero.1 h).resolve_left (by positivity))
  obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu 2 (by norm_num)
  rw [mul_pow, ← pow_mul] at h
  have hbd : ¬ 2 ∣ b ^ d := fun h2 => hb (Nat.prime_two.dvd_of_dvd_pow h2)
  have hbd0 : b ^ d ≠ 0 := by rintro h0; rw [h0] at hbd; exact hbd (dvd_zero 2)
  have hv : j = a * d := by
    have := congrArg (padicValNat 2) h
    rw [padicValNat.mul (by positivity) hO0, padicValNat.mul (by positivity) hbd0,
      padicValNat.prime_pow, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hO,
      padicValNat.eq_zero_of_not_dvd hbd] at this
    simpa using this
  refine ⟨⟨a, by rw [hv, mul_comm]⟩, b, ?_⟩
  rw [hv] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

theorem pow_one_of_dvd {d m t : ℕ} (hm : 2 ^ d ≡ 1 [MOD m]) (h : d ∣ t) : 2 ^ t ≡ 1 [MOD m] := by
  obtain ⟨c, rfl⟩ := h
  rw [pow_mul]
  simpa using hm.pow c

theorem reduce {d m : ℕ} (hd : 0 < d) (hm : 2 ^ d ≡ 1 [MOD m]) (e : ℕ) :
    ∃ r < d, 2 ^ e ≡ 2 ^ r [MOD m] := by
  refine ⟨e % d, Nat.mod_lt e hd, ?_⟩
  have he : 2 ^ e = (2 ^ d) ^ (e / d) * 2 ^ (e % d) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [he]
  simpa using (hm.pow (e / d)).mul_right (2 ^ (e % d))

theorem key {d m : ℕ} (hd : 0 < d) (hm : 2 ^ d ≡ 1 [MOD m]) :
    ∀ k, 0 < k → ∀ j, (∃ u, 2 ^ j * A163511 k = u ^ d) →
      ∃ r < d, 2 ^ (j + 1) * k + 2 ≡ 3 * 2 ^ r [MOD m] := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk j ⟨u, hu⟩
    rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
    · -- k = 2n
      have hn : 0 < n := by omega
      rw [tree_eq, if_neg (by omega), if_pos (by omega), show 2 * n / 2 = n by omega] at hu
      obtain ⟨r, hr, e⟩ := ih n (by omega) hn (j + 1) ⟨u, by rw [← hu]; ring⟩
      refine ⟨r, hr, ?_⟩
      have : 2 ^ (j + 1) * (2 * n) + 2 = 2 ^ (j + 1 + 1) * n + 2 := by ring
      rw [this]
      exact e
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · -- k = 1
        rw [tree_eq, if_pos (by norm_num)] at hu
        have h1 : 2 ^ (j + 1) * 1 = u ^ d := by rw [← hu]; ring
        obtain ⟨hdj, -⟩ := split_two (O := 1) (by norm_num) hd h1
        refine ⟨0, hd, ?_⟩
        have := (pow_one_of_dvd hm hdj).add_right 2
        simpa using this
      · -- k = 2n+1
        rw [tree_eq, if_neg (by omega), if_neg (by omega), show (2 * n + 1) / 2 = n by omega] at hu
        obtain ⟨hdj, w, hw⟩ := split_two (shift_odd _) hd hu
        obtain ⟨x, hx⟩ := (shift_power (tree_pos n)).1 ⟨w, hw⟩
        obtain ⟨r, -, e⟩ := ih n (by omega) hn 0 ⟨x, by rw [hx]; ring⟩
        obtain ⟨r', hr', e'⟩ := reduce hd hm (r + 1)
        refine ⟨r', hr', ?_⟩
        have h1 : 2 ^ j ≡ 1 [MOD m] := pow_one_of_dvd hm hdj
        have s1 : 2 ^ (j + 1) * (2 * n + 1) + 2 = 2 ^ j * (4 * n + 2) + 2 := by ring
        have s2 : 2 ^ j * (4 * n + 2) + 2 ≡ 1 * (4 * n + 2) + 2 [MOD m] :=
          (h1.mul_right _).add_right 2
        have s3 : 1 * (4 * n + 2) + 2 = 2 * (2 ^ (0 + 1) * n + 2) := by ring
        have s4 : 2 * (2 ^ (0 + 1) * n + 2) ≡ 2 * (3 * 2 ^ r) [MOD m] := e.mul_left 2
        have s5 : 2 * (3 * 2 ^ r) = 3 * 2 ^ (r + 1) := by ring
        have s6 : 3 * 2 ^ (r + 1) ≡ 3 * 2 ^ r' [MOD m] := e'.mul_left 3
        rw [s1]
        refine s2.trans ?_
        rw [s3]
        refine s4.trans ?_
        rw [s5]
        exact s6

end OMA.P_oeis_a399375_R1_H2_R2_H1

open OMA.P_oeis_a399375_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a399375_R1_H2_R2.H1 := by
  intro k d m hk hd hm ⟨u, hu⟩
  obtain ⟨r, hr, e⟩ := key hd hm k hk 0 ⟨u, by rw [hu]; ring⟩
  refine ⟨r, hr, ?_⟩
  have : 2 * (k + 1) = 2 ^ (0 + 1) * k + 2 := by ring
  rw [this]
  exact e
