import OMAStatements.S_oeis_a388012

/-!
# A388012: abundancy index `5/3`, reduced to odd perfect numbers `5 * s ^ 2`

Source: https://oeis.org/A388012

Write `σ` for the sum-of-divisors function and suppose `3 * σ(k) = 5 * k` with `k ≥ 1`.

* `3 ∣ 5 * k`, so `3 ∣ k`.
* `k` is odd: for `c ≥ 1` one has `σ(d) * c ≤ σ(d * c)` (the divisors `e * c`, `e ∣ d`), so an even
  `k = 6 * j` would give `σ(k) ≥ σ(6) * j = 12 * j = 2 * k`, more than `5 * k / 3`.
* Hence `σ(k) = 5 * k / 3` is odd. An odd number with an odd sum of divisors is a perfect square
  (for an odd prime `q`, `σ(q ^ e) = 1 + q + … + q ^ e` has the parity of `e + 1`, and `σ` is
  multiplicative), so `k = s ^ 2` with `s` odd and `3 ∣ s`.
* `5 ∤ s`: otherwise `225 ∣ k` and `σ(k) ≥ σ(225) * (k / 225) = 403 * k / 225`, more than `5 * k / 3`.
* So `5` is prime to `k` and `σ(5 * k) = 6 * σ(k) = 10 * k`: the number `5 * s ^ 2` is an odd
  perfect number.

The reduction splits by the power of 3 in `s`. If `9 ∤ s`, write `s = 3 * w` with `3 ∤ w`; then
`σ(k) = σ(9) * σ(w ^ 2) = 13 * σ(w ^ 2)` and `39 * σ(w ^ 2) = 45 * w ^ 2`, which forces `13 ∣ w`.
So the conjecture follows from two statements about odd perfect numbers of the shape `5 * s ^ 2`:
none with `3 ∣ s`, `9 ∤ s`, `13 ∣ s`, `5 ∤ s` (`H1`), and none with `9 ∣ s`, `5 ∤ s` (`H2`).
-/

namespace OMA.R_oeis_a388012_R1

open ArithmeticFunction

/-- For odd `q`, the sum `1 + q + … + q ^ e` has the parity of `e + 1`. -/
theorem geom_parity {q : ℕ} (hq : q % 2 = 1) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 1), q ^ i) % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hq, Nat.one_pow]
    omega

/-- The divisors `e * c` with `e ∣ d` show `σ(d) * c ≤ σ(d * c)`. -/
theorem sigma_mul_le (d c : ℕ) (hd : 0 < d) (hc : 0 < c) :
    sigma 1 d * c ≤ sigma 1 (d * c) := by
  rw [sigma_one_apply, sigma_one_apply, Finset.sum_mul]
  have himg : ∑ x ∈ d.divisors.image (fun e => e * c), x = ∑ e ∈ d.divisors, e * c :=
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hc h)
  rw [← himg]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  exact Nat.mem_divisors.mpr
    ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors he) c, (Nat.mul_pos hd hc).ne'⟩

/-- An odd number whose sum of divisors is odd is a perfect square. -/
theorem sq_of_odd_sigma : ∀ n : ℕ, n % 2 = 1 → sigma 1 n % 2 = 1 → ∃ s : ℕ, n = s * s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hs
    by_cases h1 : n = 1
    · exact ⟨1, by rw [h1]⟩
    have hn0 : n ≠ 0 := by omega
    obtain ⟨q, hq, hqn⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ n :=
      ⟨n.minFac, Nat.minFac_prime h1, Nat.minFac_dvd n⟩
    obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 q hq.ne_one
    have hcop : Nat.Coprime (q ^ e) m :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq).mpr hm)
    have hmul : sigma 1 (q ^ e * m) = sigma 1 (q ^ e) * sigma 1 m :=
      isMultiplicative_sigma.map_mul_of_coprime hcop
    have he : e ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at hnm
      exact hm (hnm ▸ hqn)
    subst hnm
    rw [hmul] at hs
    have hodd : Odd (sigma 1 (q ^ e)) ∧ Odd (sigma 1 m) := Nat.odd_mul.mp (Nat.odd_iff.mpr hs)
    have hnodd : Odd (q ^ e) ∧ Odd m := Nat.odd_mul.mp (Nat.odd_iff.mpr hn)
    have hq2 : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with h2 | h2
      · exfalso
        have h3 : 2 ∣ q ^ e * m := by
          rw [← h2]
          exact hqn
        omega
      · exact h2
    have hm1 : m % 2 = 1 := Nat.odd_iff.mp hnodd.2
    have hlt : m < q ^ e * m := by
      have h2 : 2 ≤ q ^ e :=
        calc 2 ≤ q := hq.two_le
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ e := Nat.pow_le_pow_right hq.pos (by omega)
      have h3 : 2 * m ≤ q ^ e * m := Nat.mul_le_mul_right m h2
      omega
    obtain ⟨t, ht⟩ := ih m hlt hm1 (Nat.odd_iff.mp hodd.2)
    have hpar := geom_parity hq2 e
    rw [← sigma_one_apply_prime_pow hq] at hpar
    have hs1 := Nat.odd_iff.mp hodd.1
    obtain ⟨f, hf⟩ : ∃ f : ℕ, e = f + f := ⟨e / 2, by omega⟩
    refine ⟨q ^ f * t, ?_⟩
    rw [hf, pow_add, ht]
    ring

/-- `σ(6) = 12`. -/
theorem sigma_six : sigma 1 6 = 12 := by
  rw [sigma_one_apply]
  decide

/-- `σ(5) = 6`. -/
theorem sigma_five : sigma 1 5 = 6 := by
  rw [sigma_one_apply]
  decide

/-- `σ(9) = 13`. -/
theorem sigma_nine : sigma 1 (3 ^ 2) = 13 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]
  decide

/-- `σ(225) = 403`. -/
theorem sigma_225 : sigma 1 225 = 403 := by
  have e : (225 : ℕ) = 3 ^ 2 * 5 ^ 2 := by norm_num
  have hcop : Nat.Coprime (3 ^ 2) (5 ^ 2) := by norm_num
  rw [e, isMultiplicative_sigma.map_mul_of_coprime hcop,
    sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow Nat.prime_five]
  decide

/-- No odd perfect number `5 * s ^ 2` with `3 ∣ s`, `9 ∤ s`, `13 ∣ s` and `5 ∤ s`. -/
def H1 : Prop := ∀ s : ℕ, Odd s → 3 ∣ s → ¬ 9 ∣ s → 13 ∣ s → ¬ 5 ∣ s →
  ArithmeticFunction.sigma 1 (5 * s ^ 2) ≠ 2 * (5 * s ^ 2)

/-- No odd perfect number `5 * s ^ 2` with `9 ∣ s` and `5 ∤ s`. -/
def H2 : Prop := ∀ s : ℕ, Odd s → 9 ∣ s → ¬ 5 ∣ s →
  ArithmeticFunction.sigma 1 (5 * s ^ 2) ≠ 2 * (5 * s ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a388012.main := by
  intro h1 h2 hex
  obtain ⟨k, hk1, hk⟩ := hex
  -- `k` is odd
  have hodd : k % 2 = 1 := by
    by_contra hc
    obtain ⟨j, hj⟩ : ∃ j : ℕ, k = 6 * j := ⟨k / 6, by omega⟩
    have hle := sigma_mul_le 6 j (by norm_num) (by omega)
    rw [sigma_six, ← hj] at hle
    omega
  -- so `σ(k)` is odd and `k` is a square
  have hsig : sigma 1 k % 2 = 1 := by omega
  obtain ⟨s, hs⟩ := sq_of_odd_sigma k hodd hsig
  have hs3 : 3 ∣ s := by
    have h3 : 3 ∣ s * s := by
      rw [← hs]
      omega
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h <;> exact h
  have hs2 : s % 2 = 1 := by
    by_contra hc
    obtain ⟨u, hu⟩ : ∃ u : ℕ, s = 2 * u := ⟨s / 2, by omega⟩
    have h4 : k = 2 * (u * s) := by
      rw [hs]
      nth_rewrite 1 [hu]
      ring
    omega
  have hs5 : ¬ 5 ∣ s := by
    intro h5
    obtain ⟨x, hx⟩ : ∃ x : ℕ, s = 15 * x := ⟨s / 15, by omega⟩
    have hk225 : k = 225 * (x * x) := by
      rw [hs, hx]
      ring
    have hxpos : 0 < x * x := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · rw [h0] at hk225
        omega
      · exact Nat.mul_pos h0 h0
    have hle := sigma_mul_le 225 (x * x) (by norm_num) hxpos
    rw [sigma_225, ← hk225] at hle
    omega
  -- `5 * s ^ 2` is perfect
  have hk2 : k = s ^ 2 := by
    rw [hs]
    ring
  have hcop : Nat.Coprime 5 (s ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hs5)
  have hperf : sigma 1 (5 * s ^ 2) = 2 * (5 * s ^ 2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_five, ← hk2]
    omega
  by_cases h9 : 9 ∣ s
  · exact h2 s (Nat.odd_iff.mpr hs2) h9 hs5 hperf
  · obtain ⟨w, hw⟩ := hs3
    have hw3 : ¬ 3 ∣ w := by
      rintro ⟨y, hy⟩
      exact h9 ⟨y, by rw [hw, hy]; ring⟩
    have hcop9 : Nat.Coprime (3 ^ 2) (w ^ 2) :=
      Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hw3)
    have hk9 : k = 3 ^ 2 * w ^ 2 := by
      rw [hs, hw]
      ring
    have hsk : sigma 1 k = 13 * sigma 1 (w ^ 2) := by
      rw [hk9, isMultiplicative_sigma.map_mul_of_coprime hcop9, sigma_nine]
    have hk9' : k = 9 * w ^ 2 := by
      rw [hk9]
      norm_num
    have hd : 13 ∣ w ^ 2 := by omega
    have hd' : 13 ∣ w := Nat.Prime.dvd_of_dvd_pow (by norm_num) hd
    have h13 : 13 ∣ s := by
      rw [hw]
      exact Dvd.dvd.mul_left hd' 3
    exact h1 s (Nat.odd_iff.mpr hs2) ⟨w, hw⟩ h9 h13 hs5 hperf

end OMA.R_oeis_a388012_R1
