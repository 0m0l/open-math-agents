import OMAStatements.S_oeis_a321616

-- Reduction oeis-a321616.R1 of A321616: Primes p = k^2 + (k-1)^2 such that k^p - (k-1)^p is prime.
-- Credit: @AliRezaei-Code
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a321616_R1

/-- The `b = 1` case (repunit primes `(a^p - 1)/(a - 1)` with `p = a^2 + 1` prime and `a ≥ 6` even,
not a perfect square). -/
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → 6 ≤ a → Even a → ¬ IsSquare a → p = a ^ 2 + 1 →
    ¬ ((a ^ p - 1) / (a - 1)).Prime

/-- The `b ≥ 2` case with `a - b ≥ 3` odd, `a` and `b` coprime and not both perfect squares. -/
def H2 : Prop :=
  ∀ p a b : ℕ, p.Prime → 2 ≤ b → b + 3 ≤ a → Odd (a - b) → a.Coprime b →
    ¬ (IsSquare a ∧ IsSquare b) → p = a ^ 2 + b ^ 2 →
    ¬ ((a ^ p - b ^ p) / (a - b)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a321616.main := by
  intro h1 h2 p a b hp hba hb hpeq hqprime
  have hp5 : 5 ≤ p := by
    have : 2 ≤ a := by omega
    have hle : 2 ^ 2 + 1 ^ 2 ≤ a ^ 2 + b ^ 2 := by nlinarith
    omega
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hodd_diff : Odd (a - b) := by
    rcases hpodd with ⟨t, ht⟩
    have hmod : (a ^ 2 + b ^ 2) % 2 = 1 := by omega
    have hpar : a % 2 ≠ b % 2 := by
      intro heq
      have ha2 : a ^ 2 % 2 = a % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [sq, Nat.mul_mod, h]
      have hb2 : b ^ 2 % 2 = b % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [sq, Nat.mul_mod, h]
      omega
    refine ⟨(a - b) / 2, ?_⟩
    omega
  have hcop : a.Coprime b := by
    set g := Nat.gcd a b
    have hga : g ∣ a := Nat.gcd_dvd_left a b
    have hgb : g ∣ b := Nat.gcd_dvd_right a b
    have hgp : g ∣ p := by
      rw [hpeq]
      exact dvd_add (dvd_pow hga (by norm_num)) (dvd_pow hgb (by norm_num))
    rcases hp.eq_one_or_self_of_dvd g hgp with h1g | hpg
    · exact h1g
    · exfalso
      have hle : g ≤ b := Nat.le_of_dvd hb hgb
      have hblt : b < a ^ 2 + b ^ 2 := by nlinarith
      omega
  have hnot_both_sq : ¬ (IsSquare a ∧ IsSquare b) := by
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have hu_eq : a = u ^ 2 := by rw [hu, sq]
    have hv_eq : b = v ^ 2 := by rw [hv, sq]
    have hvu : v < u := by nlinarith
    have hvpos : 0 < v := by nlinarith
    have hu2 : 2 ≤ u := by omega
    have hdiv_sub : (u - v) ∣ (u ^ p - v ^ p) := Nat.sub_dvd_pow_sub_pow u v p
    have hdiv_add : (u + v) ∣ (u ^ p + v ^ p) := by
      simpa using hpodd.nat_add_dvd_pow_add_pow u v
    have hup_gt : v ^ p < u ^ p := Nat.pow_lt_pow_left hvu (by omega)
    have hsub_pos : 0 < u - v := by omega
    have hadd_pos : 0 < u + v := by omega
    set X := (u ^ p - v ^ p) / (u - v)
    set Y := (u ^ p + v ^ p) / (u + v)
    have hX_mul : X * (u - v) = u ^ p - v ^ p := Nat.div_mul_cancel hdiv_sub
    have hY_mul : Y * (u + v) = u ^ p + v ^ p := Nat.div_mul_cancel hdiv_add
    have hab_eq : a - b = (u - v) * (u + v) := by
      zify [hba.le, hvu.le]
      rw [hu_eq, hv_eq]
      push_cast
      ring
    have hap_eq : a ^ p - b ^ p = (u ^ p - v ^ p) * (u ^ p + v ^ p) := by
      have hba_p : b ^ p ≤ a ^ p := Nat.pow_le_pow_left hba.le p
      zify [hba_p, hup_gt.le]
      rw [hu_eq, hv_eq]
      push_cast
      ring
    have hXY_eq : (a ^ p - b ^ p) / (a - b) = X * Y := by
      have hprod : (X * Y) * (a - b) = a ^ p - b ^ p := by
        rw [hab_eq, hap_eq]
        calc (X * Y) * ((u - v) * (u + v))
            = (X * (u - v)) * (Y * (u + v)) := by ring
          _ = (u ^ p - v ^ p) * (u ^ p + v ^ p) := by rw [hX_mul, hY_mul]
      rw [← hprod, Nat.mul_div_cancel _ (by omega)]
    have hX_gt1 : 1 < X := by
      have hmul : (u - v) * u ^ (p - 1) ≤ u ^ p - v ^ p := by
        have hvu_p : v ^ p ≤ v * u ^ (p - 1) := by
          have : v ^ (p - 1) ≤ u ^ (p - 1) := Nat.pow_le_pow_left hvu.le _
          calc v ^ p = v * v ^ (p - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ p by omega), pow_succ']
            _ ≤ v * u ^ (p - 1) := Nat.mul_le_mul_left v this
        have hsplit : (u - v) * u ^ (p - 1) + v * u ^ (p - 1) = u ^ p := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hvu.le]
          conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ p by omega), pow_succ']
        omega
      have hu_pow : 2 ≤ u ^ (p - 1) := by
        calc 2 ≤ u := hu2
          _ = u ^ 1 := (pow_one u).symm
          _ ≤ u ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hlt : u - v < u ^ p - v ^ p := by
        have : (u - v) * 2 ≤ (u - v) * u ^ (p - 1) := Nat.mul_le_mul_left _ hu_pow
        omega
      by_contra hle
      have hXle : X ≤ 1 := by omega
      have : X * (u - v) ≤ 1 * (u - v) := Nat.mul_le_mul_right _ hXle
      omega
    have hY_gt1 : 1 < Y := by
      have hu_lt : u < u ^ p := by
        calc u < u * 2 := by omega
          _ ≤ u * u := Nat.mul_le_mul_left u hu2
          _ = u ^ 2 := (sq u).symm
          _ ≤ u ^ p := Nat.pow_le_pow_right (by omega) (by omega)
      have hv_le : v ≤ v ^ p := Nat.le_self_pow (by omega) v
      have hlt : u + v < u ^ p + v ^ p := by omega
      by_contra hle
      have hYle : Y ≤ 1 := by omega
      have : Y * (u + v) ≤ 1 * (u + v) := Nat.mul_le_mul_right _ hYle
      omega
    rw [hXY_eq] at hqprime
    rcases hqprime.eq_one_or_self_of_dvd X (dvd_mul_right X Y) with hX1 | hXeq
    · omega
    · have : X * Y = X * 1 := by simpa using hXeq.symm
      have hY1 : Y = 1 := Nat.eq_of_mul_eq_mul_left (by omega) this
      omega
  by_contra hne
  have hdiff3 : b + 3 ≤ a := by
    rcases hodd_diff with ⟨t, ht⟩
    omega
  by_cases hb1 : b = 1
  · subst hb1
    have ha_even : Even a := by
      rcases hodd_diff with ⟨t, ht⟩
      exact ⟨t + 1, by omega⟩
    have ha_nsq : ¬ IsSquare a := fun hsq => hnot_both_sq ⟨hsq, ⟨1, by ring⟩⟩
    have ha6 : 6 ≤ a := by
      have ha4 : 4 ≤ a := by omega
      have hne4 : a ≠ 4 := by
        intro h4
        exact ha_nsq (h4 ▸ ⟨2, by ring⟩)
      rcases ha_even with ⟨k, hk⟩
      omega
    exact h1 p a hp ha6 ha_even ha_nsq (by simpa using hpeq) (by simpa using hqprime)
  · exact h2 p a b hp (by omega) hdiff3 hodd_diff hcop hnot_both_sq hpeq hqprime
end OMA.R_oeis_a321616_R1
