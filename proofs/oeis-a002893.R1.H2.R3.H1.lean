import OMAReductions.R_oeis_a002893_R1_H2_R3

open Polynomial Finset
namespace SunArithmetic

private theorem off_prime (p n i : ℕ) [Fact p.Prime] (hi : ¬p ∣ i) :
    p ∣ (p*n).choose i := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p*n) (k:=i)
  have hz : (0:ℕ).choose (i%p) = 0 :=
    Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero (by simpa [Nat.dvd_iff_mod_eq_zero] using hi))
  apply Nat.modEq_zero_iff_dvd.mp
  simpa [hz] using h

/-- Simultaneously multiplying the two entries of a binomial coefficient by
    a prime preserves it modulo the square of that prime. -/
theorem binomial_prime_square (p n k : ℕ) [hp : Fact p.Prime] :
    ((p*n).choose (p*k) : ZMod (p^2)) = (n.choose k : ZMod (p^2)) := by
  have hp0 := hp.out.pos
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (Nat.mul_pos hp0 (Nat.succ_pos k))]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      let t := p*(k+1)
      have ht : p ≤ t := by dsimp [t]; rw [Nat.mul_succ]; omega
      have hsum (i : ℕ) (hi : i ∈ range (t+1)) :
          ((p.choose i : ℕ) : ZMod (p^2)) * ((p*n).choose (t-i) : ZMod (p^2)) =
           (if i=0 then ((p*n).choose t : ZMod (p^2)) else 0) +
           (if i=p then ((p*n).choose (p*k) : ZMod (p^2)) else 0) := by
        by_cases hz : i=0
        · subst i; simp [Ne.symm hp0.ne']
        by_cases heq : i=p
        · subst i; simp [hp0.ne',t,Nat.mul_succ]
        simp only [if_neg hz, if_neg heq, add_zero]
        by_cases hgt : p < i
        · simp [Nat.choose_eq_zero_of_lt hgt]
        have ho : ¬p ∣ i := fun h => heq (le_antisymm (by omega) (Nat.le_of_dvd (by omega) h))
        have hji : ¬p ∣ t-i := by
          intro h
          have hit : i ≤ t := by simpa using hi
          have hsumt : p ∣ i + (t-i) := by rw [Nat.add_sub_of_le hit]; exact dvd_mul_right ..
          exact ho ((Nat.dvd_add_iff_left h).mpr hsumt)
        have hdiv : p^2 ∣ p.choose i * (p*n).choose (t-i) := by
          rw [sq]
          exact Nat.mul_dvd_mul (by simpa using off_prime p 1 i ho) (off_prime p n (t-i) hji)
        exact_mod_cast (ZMod.natCast_eq_zero_iff ..).mpr hdiv
      rw [Nat.mul_succ p n, add_comm (p*n) p, Nat.add_choose_eq,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
      change (∑ i ∈ range (t+1), ((p.choose i * (p*n).choose (t-i) : ℕ) : ZMod (p^2))) = _
      simp only [Nat.cast_mul]
      rw [sum_congr rfl hsum, sum_add_distrib]
      simp [sum_ite_eq', mem_range, Nat.lt_succ_of_le ht, t, ih, Nat.choose_succ_succ]; ring

private theorem sun_coef_step {p : ℕ} [Fact p.Prime] (n k : ℕ) :
    ((((p*n).choose (p*k) ^ 2 * (2*(p*k)).choose (p*k) : ℕ) : ZMod (p^2))) =
    (((n.choose k ^ 2 * (2*k).choose k : ℕ) : ZMod (p^2))) := by
  rw [show 2*(p*k) = p*(2*k) by ring]
  push_cast
  rw [binomial_prime_square p n k,
      binomial_prime_square p (2*k) k]

private theorem sun_coef_pow_step {p : ℕ} [Fact p.Prime] (n k a : ℕ) :
    ((((p^a*n).choose (p^a*k) ^ 2 * (2*(p^a*k)).choose (p^a*k) : ℕ) : ZMod (p^2))) =
    (((n.choose k ^ 2 * (2*k).choose k : ℕ) : ZMod (p^2))) := by
  induction a with
  | zero => simp
  | succ a ih =>
    simp only [pow_succ' p a, Nat.mul_assoc]; rw [sun_coef_step, ih]

private theorem sun_coef_pow_off {p : ℕ} [Fact p.Prime] (n k a : ℕ) (hk : ¬p^a ∣ k) :
    ((((p^a*n).choose k ^ 2 * (2*k).choose k : ℕ) : ZMod (p^2))) = 0 := by
  induction a generalizing k with
  | zero => simp at hk
  | succ a ih =>
    simp only [pow_succ' p a, Nat.mul_assoc]
    by_cases h : p ∣ k
    · obtain ⟨j,rfl⟩ := h
      rw [sun_coef_step]
      apply ih
      exact fun hd => hk (by rw [pow_succ']; exact Nat.mul_dvd_mul_left p hd)
    · obtain ⟨s,hs⟩ := off_prime p (p^a*n) k h
      apply (ZMod.natCast_eq_zero_iff ..).mpr
      rw [hs]
      exact ⟨s^2 * (2*k).choose k, by ring⟩

/-- For degree 2*p^a the reduction modulo the square of p is supported
    on the constant, middle and leading terms. -/
theorem integral_tower (p a : ℕ) [hp : Fact p.Prime] (F : ℤ[X])
    (hc : ∀ k : ℕ, F.coeff k = ((((2*p^a).choose k)^2 * (2*k).choose k : ℕ) : ℤ)) :
    F.map (Int.castRingHom (ZMod (p^2))) =
      1 + 8*X^(p^a) + 6*X^(2*p^a) := by
  ext k
  rw [coeff_map, hc, eq_intCast]
  push_cast
  have h0 : 0 < p^a := pow_pos hp.out.pos _
  have hn : 2*p^a = p^a*2 := Nat.mul_comm _ _
  by_cases h : p^a ∣ k
  · obtain ⟨j,rfl⟩ := h
    have hdiag := sun_coef_pow_step (p:=p) 2 j a
    push_cast at hdiag
    rw [hn, hdiag]
    rcases j with _ | j
    · simp [hp.out.ne_zero, Ne.symm h0.ne']
    rcases j with _ | j
    · simp [hp.out.ne_zero, coeff_one, show p^a ≠ p^a*2 by omega, Nat.choose]
      norm_num
    rcases j with _ | j
    · simp [hp.out.ne_zero, coeff_one, show p^a*2 ≠ p^a by omega, Nat.choose]
    · have ht : 2 < j.succ.succ.succ := by omega
      have hb : 2*p^a < p^a*j.succ.succ.succ := by
        rw [Nat.mul_comm 2]; exact Nat.mul_lt_mul_of_pos_left ht h0
      simp [hp.out.ne_zero, Nat.choose_eq_zero_of_lt ht, coeff_one, coeff_X_pow,
        show p^a*j.succ.succ.succ ≠ 0 by omega, show p^a*j.succ.succ.succ ≠ p^a by omega]
  · have hz := sun_coef_pow_off (p:=p) 2 k a h
    push_cast at hz
    rw [hn, hz]
    have hk0 : k ≠ 0 := by rintro rfl; exact h (dvd_zero _)
    have hk1 : p^a ≠ k := by rintro rfl; exact h (dvd_refl _)
    have hk2 : 2*p^a ≠ k := by rintro rfl; exact h (dvd_mul_left _ _)
    simp [coeff_one, coeff_X_pow, hk0, Ne.symm hk1, show k ≠ p^a*2 by simpa [Nat.mul_comm] using Ne.symm hk2 ]

end SunArithmetic

namespace SunArithmetic

/-- Sun's polynomial is irreducible at twice every positive power of five. -/
theorem irreducible_double_five (a : ℕ) :
    Irreducible (OMA.S_oeis_a002893.g (2*5^(a+1))) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact OMA.R_oeis_a002893_R1_H2_R3.SunFive.sun_five_tower (a+1) (integral_tower 5 (a+1))

/-- Sun's polynomial is irreducible at twice every positive power of seven. -/
theorem irreducible_double_seven (a : ℕ) :
    Irreducible (OMA.S_oeis_a002893.g (2*7^(a+1))) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact OMA.R_oeis_a002893_R1_H2_R3.Sun.sun_seven_tower_of_coeff a (integral_tower 7 (a+1))

end SunArithmetic

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R3.H1 := by
  intro p a hp F hc
  have : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> decide⟩
  exact SunArithmetic.integral_tower p a F hc
