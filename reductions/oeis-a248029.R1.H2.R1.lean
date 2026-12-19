import OMAReductions.R_oeis_a248029_R1

-- Reduction oeis-a248029.R1.H2.R1 of step oeis-a248029.R1.H2
-- Credit: @EN1AK

/-!
For an even input write `n = 2 ^ a * u` with `u` odd. An even witness for
`u` lifts to a witness for `n`. If the odd part of `σ(u)` is at most `2u`
and `σ(u)` is even, repeated halving produces a divisor `d` with `2d ∣ σ(u)`
in the interval `(u, 2u]`. The gap hypothesis then forces `d = u + 1`, and
`m = 2 ^ a` is a witness. The two remaining hypotheses cover respectively an
even and an odd divisor sum.
-/

namespace OMA.R_oeis_a248029_R1_H2_R1

/-- The residual case where `σ(u)` has even value and large odd part. -/
def H1 : Prop := ∀ u k w : ℕ, Odd u → Odd w →
    (∑ j ∈ u.divisors, j) = 2 ^ (k + 1) * w → 2 * u < w →
    (∀ d : ℕ, d ∣ (∑ j ∈ u.divisors, j) → u + 1 < d → 2 * u < d) →
    ¬ 2 * (u + 1) ∣ (∑ j ∈ u.divisors, j) →
    ∃ v : ℕ, 0 < v ∧ v ≤ u ∧ Even v ∧
      (v + u) ∣ Nat.totient v * (∑ j ∈ u.divisors, j)

/-- The residual case where `σ(u)` is odd. -/
def H2 : Prop := ∀ u : ℕ, Odd u → Odd (∑ j ∈ u.divisors, j) →
    2 * u < (∑ j ∈ u.divisors, j) →
    (∀ d : ℕ, d ∣ (∑ j ∈ u.divisors, j) → u + 1 < d → 2 * u < d) →
    ∃ v : ℕ, 0 < v ∧ v ≤ u ∧ Even v ∧
      (v + u) ∣ Nat.totient v * (∑ j ∈ u.divisors, j)

lemma totient_pow_two_mul_of_even (a : ℕ) {k : ℕ} (hk : Even k) :
    Nat.totient (2 ^ a * k) = 2 ^ a * Nat.totient k := by
  induction a with
  | zero => simp
  | succ a ih =>
    have he : Even (2 ^ a * k) := hk.mul_left (2 ^ a)
    rw [pow_succ', Nat.mul_assoc, Nat.totient_two_mul_of_even he, ih, Nat.mul_assoc]

lemma even_witness_lift (a u k : ℕ) (ho : Odd u) (hk : Even k)
    (hdiv : k + u ∣ Nat.totient k * (∑ j ∈ u.divisors, j)) :
    2 ^ a * k + 2 ^ a * u ∣
      Nat.totient (2 ^ a * k) * (∑ j ∈ (2 ^ a * u).divisors, j) := by
  have hc : (2 ^ a).Coprime u := ho.coprime_two_left.pow_left _
  rw [← Nat.mul_add, totient_pow_two_mul_of_even a hk, hc.sum_divisors_mul]
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨(∑ j ∈ (2 ^ a).divisors, j) * q, ?_⟩
  calc
    2 ^ a * Nat.totient k * ((∑ j ∈ (2 ^ a).divisors, j) * ∑ j ∈ u.divisors, j) =
        2 ^ a * (Nat.totient k * (∑ j ∈ u.divisors, j)) *
          (∑ j ∈ (2 ^ a).divisors, j) := by ring
    _ = 2 ^ a * ((k + u) * q) * (∑ j ∈ (2 ^ a).divisors, j) := by rw [hq]
    _ = 2 ^ a * (k + u) * ((∑ j ∈ (2 ^ a).divisors, j) * q) := by ring

lemma lift_even_witness (a u k : ℕ) (ho : Odd u) (hk : Even k)
    (hk0 : 0 < k) (hku : k ≤ u)
    (hdiv : k + u ∣ Nat.totient k * (∑ j ∈ u.divisors, j)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2 ^ a * u ∧
      (m + 2 ^ a * u) ∣ Nat.totient m * (∑ j ∈ (2 ^ a * u).divisors, j) := by
  exact ⟨2 ^ a * k, Nat.mul_pos (Nat.two_pow_pos a) hk0,
    Nat.mul_le_mul_left _ hku, even_witness_lift a u k ho hk hdiv⟩

lemma two_power_witness (a u : ℕ) (ha : 0 < a) (ho : Odd u)
    (hdiv : 2 * (u + 1) ∣ (∑ j ∈ u.divisors, j)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2 ^ a * u ∧
      (m + 2 ^ a * u) ∣ Nat.totient m * (∑ j ∈ (2 ^ a * u).divisors, j) := by
  have hu : 1 ≤ u := by obtain ⟨k, hk⟩ := ho; omega
  refine ⟨2 ^ a, Nat.two_pow_pos a, by simpa using Nat.mul_le_mul_left (2 ^ a) hu, ?_⟩
  have hc : (2 ^ a).Coprime u := ho.coprime_two_left.pow_left _
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  rw [show 2 ^ (a + 1) + 2 ^ (a + 1) * u = 2 ^ (a + 1) * (1 + u) by ring,
    Nat.totient_prime_pow_succ Nat.prime_two, hc.sum_divisors_mul]
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨(∑ j ∈ (2 ^ (a + 1)).divisors, j) * q, ?_⟩
  rw [hq, pow_succ]
  ring

lemma halve_with_double (n k z : ℕ) (above : 2 * n < z)
    (hd : 2 ^ (k + 1) ∣ z) (bound : z ≤ 2 ^ (k + 2) * n) :
    ∃ d : ℕ, 2 * d ∣ z ∧ n < d ∧ d ≤ 2 * n := by
  induction k generalizing z with
  | zero =>
    obtain ⟨a, ha⟩ := hd
    have hz : z = 2 * a := by simpa using ha
    norm_num [pow_succ] at bound
    exact ⟨a, ⟨1, by simp [hz]⟩, by omega, by omega⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := hd
    let y := 2 ^ (k + 1) * a
    have hz : z = 2 * y := by
      rw [ha]
      dsimp [y]
      rw [show k.succ + 1 = (k + 1) + 1 by omega, pow_succ]
      ring
    have hdY : 2 ^ (k + 1) ∣ y := ⟨a, rfl⟩
    have boundY : y ≤ 2 ^ (k + 2) * n := by
      have bound' : 2 * y ≤ 2 * (2 ^ (k + 2) * n) := by
        calc
          2 * y = z := hz.symm
          _ ≤ 2 ^ (k.succ + 2) * n := bound
          _ = 2 * (2 ^ (k + 2) * n) := by
            rw [show k.succ + 2 = (k + 2) + 1 by omega, pow_succ]
            ring
      omega
    by_cases aboveY : 2 * n < y
    · obtain ⟨d, hdd, hlo, hhi⟩ := ih y aboveY hdY boundY
      exact ⟨d, hdd.trans ⟨2, by rw [hz]; ring⟩, hlo, hhi⟩
    · exact ⟨y, ⟨1, by simp [hz]⟩, by omega, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a248029_R1.H2 := by
  intro hEven hOdd n hn he h
  obtain ⟨a, u, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  have ha : 0 < a := by
    cases a with
    | zero =>
      simp only [pow_zero, one_mul] at he
      exact (Nat.not_even_iff_odd.mpr ho he).elim
    | succ a => omega
  have abundant := h.2.1 a u rfl ho
  have gap : ∀ d : ℕ, d ∣ (∑ j ∈ u.divisors, j) → u + 1 < d → 2 * u < d :=
    fun d hd hgd => h.2.2.1 a u d rfl ho hd hgd
  rcases Nat.even_or_odd (∑ j ∈ u.divisors, j) with hs | hs
  · by_cases special : 2 * (u + 1) ∣ (∑ j ∈ u.divisors, j)
    · exact two_power_witness a u ha ho special
    · obtain ⟨r, w, hw, hsig⟩ := Nat.exists_eq_two_pow_mul_odd
        (show (∑ j ∈ u.divisors, j) ≠ 0 by omega)
      have hr : 0 < r := by
        by_contra! hr
        have : r = 0 := by omega
        subst r
        simp only [pow_zero, one_mul] at hsig
        rw [hsig] at hs
        exact Nat.not_even_iff_odd.mpr hw hs
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
      by_cases hbound : w ≤ 2 * u
      · have bound : (∑ j ∈ u.divisors, j) ≤ 2 ^ (k + 2) * u := by
          calc
            (∑ j ∈ u.divisors, j) = 2 ^ (k + 1) * w := hsig
            _ ≤ 2 ^ (k + 1) * (2 * u) := Nat.mul_le_mul_left _ hbound
            _ = 2 ^ (k + 2) * u := by rw [pow_succ]; ring
        obtain ⟨d, hdouble, hlo, hhi⟩ := halve_with_double u k
          (∑ j ∈ u.divisors, j) abundant ⟨w, hsig⟩ bound
        have heq : d = u + 1 := by
          by_contra hne
          have hgd : u + 1 < d := by omega
          have hdd : d ∣ (∑ j ∈ u.divisors, j) := by
            obtain ⟨q, hq⟩ := hdouble
            exact ⟨2 * q, by rw [hq]; ring⟩
          have := gap d hdd hgd
          omega
        exact (special (by simpa [heq] using hdouble)).elim
      · obtain ⟨v, hv, hvu, hve, hvd⟩ := hEven u k w ho hw hsig (by omega) gap special
        exact lift_even_witness a u v ho hve hv hvu hvd
  · obtain ⟨v, hv, hvu, hve, hvd⟩ := hOdd u ho hs abundant gap
    exact lift_even_witness a u v ho hve hv hvu hvd

end OMA.R_oeis_a248029_R1_H2_R1
