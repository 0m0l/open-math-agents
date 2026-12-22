import OMAReductions.R_OeisA76495_conjecture_R1

-- Reduction OeisA76495.conjecture.R1.H1.R1 of step OeisA76495.conjecture.R1.H1
-- Credit: @wesleyfei1

namespace OMA.R_OeisA76495_conjecture_R1_H1_R1

open Finset ArithmeticFunction

/-- In each prime-power block the geometric sum has inverse 1-p.
This gives an exact congruence test at the full prime power. -/
private theorem prime_power_criterion (p e m : ℕ) (hp : p.Prime) (hcop : (p ^ e).Coprime m) :
    sigma 1 (p ^ e * m) ≡ 5 [MOD p ^ e] ↔ p ^ e ∣ sigma 1 m + 5 * (p - 1) := by
  let R := ZMod (p ^ e)
  have hp0 : (p : R) ^ e = 0 := by
    change (p : ZMod (p ^ e)) ^ e = 0
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  have hgeom : (sigma 1 (p ^ e) : R) * ((p : R) - 1) = -1 := by
    rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
    push_cast
    rw [geom_sum_mul, pow_succ, hp0, zero_mul, zero_sub]
  have hmul := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  have hleft : sigma 1 (p ^ e * m) ≡ 5 [MOD p ^ e] ↔
      (sigma 1 (p ^ e) : R) * (sigma 1 m : R) = 5 := by
    rw [← ZMod.natCast_eq_natCast_iff, hmul, Nat.cast_mul]
    norm_num
  have hright : p ^ e ∣ sigma 1 m + 5 * (p - 1) ↔
      (sigma 1 m : R) + 5 * ((p : R) - 1) = 0 := by
    rw [← ZMod.natCast_eq_zero_iff _ (p ^ e)]
    push_cast [Nat.cast_sub (show 1 ≤ p from hp.two_le.trans' (by decide))]
    rfl
  rw [hleft, hright]
  constructor
  · intro h
    have he : -(sigma 1 m : R) = 5 * ((p : R) - 1) := calc
      -(sigma 1 m : R) =
          ((sigma 1 (p ^ e) : R) * ((p : R) - 1)) * (sigma 1 m : R) := by rw [hgeom]; ring
      _ = ((sigma 1 (p ^ e) : R) * (sigma 1 m : R)) * ((p : R) - 1) := by ring
      _ = _ := by rw [h]
    linear_combination -he
  · intro h
    have he : (sigma 1 m : R) = -(5 * ((p : R) - 1)) := eq_neg_of_add_eq_zero_left h
    calc
      (sigma 1 (p ^ e) : R) * (sigma 1 m : R) =
          -5 * ((sigma 1 (p ^ e) : R) * ((p : R) - 1)) := by rw [he]; ring
      _ = 5 := by rw [hgeom]; ring

private theorem block_divisor (p e m : ℕ) (hp : p.Prime) (hcop : (p ^ e).Coprime m)
    (hs : sigma 1 (p ^ e * m) % (p ^ e * m) = 5) :
    p ^ e ∣ sigma 1 m + 5 * (p - 1) := by
  have hn : 5 < p ^ e * m := by
    have hlt := Nat.mod_lt (sigma 1 (p ^ e * m))
      (by
        by_contra! hh
        have hz : p ^ e * m = 0 := Nat.eq_zero_of_le_zero hh
        simp [hz] at hs)
    omega
  have heq : sigma 1 (p ^ e * m) ≡ 5 [MOD p ^ e * m] := by
    exact hs.trans (Nat.mod_eq_of_lt hn).symm
  exact (prime_power_criterion p e m hp hcop).mp (heq.of_dvd (dvd_mul_right _ _))

private theorem sigma_mod25_for_square {n : ℕ} (hsq : IsSquare n) (h5 : 5 ∣ n)
    (hs : sigma 1 n % n = 5) :
    sigma 1 n % 25 = 5 := by
  obtain ⟨r, rfl⟩ := hsq
  have hr : 5 ∣ r := (Nat.prime_five.dvd_mul.mp h5).elim id id
  have hm : 25 ∣ r * r := mul_dvd_mul hr hr
  rw [← Nat.mod_mod_of_dvd (sigma 1 (r * r)) hm, hs]

private theorem fourth_power_one (a : ZMod 5) : a ≠ 0 → a ^ 4 = 1 := by
  revert a
  decide

private theorem cube_one (a : ZMod 5) : a ^ 3 = 1 → a = 1 := by
  revert a
  decide

private theorem even_mod_ten (e : ℕ) (he : e % 2 = 0) :
    5 ∣ e + 1 ↔ e % 10 = 4 := by omega

/-- Divisibility by 5 of a square's prime-power divisor sum is possible only
in the residue-1 class of primes, with exponent 4 modulo 10. -/
private theorem square_block_five (p e : ℕ) (hp : p.Prime) (he : Even e) :
    5 ∣ sigma 1 (p ^ e) ↔ p % 5 = 1 ∧ e % 10 = 4 := by
  let a : ZMod 5 := p
  have hcast : (sigma 1 (p ^ e) : ZMod 5) =
      ∑ j ∈ range (e + 1), a ^ j := by
    rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
    push_cast
    rfl
  have he2 : e % 2 = 0 := Nat.even_iff.mp he
  have hmod := even_mod_ten e he2
  have ha : a = 1 ↔ p % 5 = 1 := by
    change (p : ZMod 5) = ((1 : ℕ) : ZMod 5) ↔ _
    rw [ZMod.natCast_eq_natCast_iff']
  rw [← ZMod.natCast_eq_zero_iff _ 5, hcast]
  constructor
  · intro hs
    have hroot : a ^ (e + 1) = 1 := by
      have h := geom_sum_mul a (e + 1)
      rw [hs, zero_mul] at h
      exact sub_eq_zero.mp h.symm
    have hm : a ≠ 0 := by
      intro h
      simp [h] at hroot
      exact (by decide : (0 : ZMod 5) ≠ 1) hroot
    have hper := fourth_power_one a hm
    have hsmall : a ^ ((e + 1) % 4) = 1 := by
      calc
        a ^ ((e + 1) % 4) = a ^ (e + 1) := by
          conv_rhs => rw [← Nat.mod_add_div (e + 1) 4]
          rw [pow_add, pow_mul, hper, one_pow, mul_one]
        _ = 1 := hroot
    have hd : (e + 1) % 4 = 1 ∨ (e + 1) % 4 = 3 := by omega
    have ha' : a = 1 := by
      rcases hd with h | h
      · simpa [h] using hsmall
      · exact cube_one a (by simpa [h] using hsmall)
    simp [ha'] at hs
    have h5 := (ZMod.natCast_eq_zero_iff (e + 1) 5).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hs)
    exact ⟨ha.mp ha', hmod.mp h5⟩
  · rintro ⟨h, h'⟩
    have h5 : 5 ∣ e + 1 := hmod.mpr h'
    have hcast' := (ZMod.natCast_eq_zero_iff (e + 1) 5).mpr h5
    simpa [ha.mpr h] using hcast'

/-- For a square divisible by 5 with remainder 5, exactly one prime-power
block supplies the factor 5, and that block is not divisible by 25. -/
private theorem unique_five_block {n : ℕ} (hsq : IsSquare n) (h5 : 5 ∣ n)
    (hs : sigma 1 n % n = 5) :
    ∃! q : ℕ, q ∈ n.primeFactors ∧
      5 ∣ sigma 1 (q ^ n.factorization q) ∧ ¬25 ∣ sigma 1 (q ^ n.factorization q) := by
  have h25 := sigma_mod25_for_square hsq h5 hs
  have hn : n ≠ 0 := by
    intro h
    subst n
    simp at hs
  let b (q : ℕ) := sigma 1 (q ^ n.factorization q)
  have hprod : sigma 1 n = ∏ q ∈ n.primeFactors, b q := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    apply prod_congr rfl
    intro q hq
    simp [b, sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)]
  have hdiv : 5 ∣ ∏ q ∈ n.primeFactors, b q := by
    rw [← hprod]
    omega
  have hprime : Prime (5 : ℕ) := Nat.prime_iff.mp Nat.prime_five
  obtain ⟨q, hq, hq5⟩ := (hprime.dvd_finsetProd_iff b).mp hdiv
  have hnot25 : ¬25 ∣ b q := by
    intro hd
    have hd' : 25 ∣ sigma 1 n := by
      rw [hprod]
      exact hd.trans (dvd_prod_of_mem b hq)
    omega
  refine ⟨q, ⟨hq, hq5, hnot25⟩, ?_⟩
  rintro p ⟨hp, hp5, _⟩
  by_contra hne
  have hm : p ∈ n.primeFactors.erase q := mem_erase.mpr ⟨hne, hp⟩
  have hd : 25 ∣ sigma 1 n := by
    rw [hprod, ← mul_prod_erase _ b hq, ← mul_prod_erase _ b hm, ← mul_assoc]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hq5 hp5) _
  omega

private theorem full_block_conditions {n : ℕ} (hs : sigma 1 n % n = 5) :
    ∀ p ∈ n.primeFactors,
      p ^ n.factorization p ∣ sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1) := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  have he := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop := (Nat.coprime_ordCompl hpp hn).pow_left (n.factorization p)
  exact block_divisor p (n.factorization p) (n / p ^ n.factorization p)
    hpp hcop (by rw [he]; exact hs)

private theorem even_square_factorization {n : ℕ} (hsq : IsSquare n) (p : ℕ) :
    Even (n.factorization p) := by
  obtain ⟨r, rfl⟩ := hsq
  rw [← pow_two, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact even_two_mul _

private theorem unique_residue_factor {n : ℕ} (hsq : IsSquare n) (h5 : 5 ∣ n)
    (hs : sigma 1 n % n = 5) :
    ∃! q : ℕ, q ∈ n.primeFactors ∧ q % 5 = 1 ∧ n.factorization q % 10 = 4 ∧
      ¬ 25 ∣ sigma 1 (q ^ n.factorization q) := by
  obtain ⟨q, ⟨hq, hq5, hq25⟩, hu⟩ := unique_five_block hsq h5 hs
  have h (p : ℕ) (hp : p ∈ n.primeFactors) :=
    square_block_five p (n.factorization p) (Nat.prime_of_mem_primeFactors hp)
      (even_square_factorization hsq p)
  obtain ⟨hqr, hqe⟩ := (h q hq).mp hq5
  refine ⟨q, ⟨hq, hqr, hqe, hq25⟩, ?_⟩
  rintro p ⟨hp, hpr, hpe, hp25⟩
  exact hu p ⟨hp, (h p hp).mpr ⟨hpr, hpe⟩, hp25⟩

/-- Remaining odd square case after the prime-power tests and the
unique mod-5 factor test, where applicable. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 5 ≤ n.primeFactors.card → IsSquare n →
    (∀ p ∈ n.primeFactors,
      p ^ n.factorization p ∣ sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1)) →
    (5 ∣ n → ∃! q : ℕ, q ∈ n.primeFactors ∧ q % 5 = 1 ∧
      n.factorization q % 10 = 4 ∧ ¬ 25 ∣ sigma 1 (q ^ n.factorization q)) →
    sigma 1 n % n ≠ 5

/-- Remaining odd nonsquare case after every prime-power test. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 8 ≤ n.primeFactors.card → ¬ IsSquare n →
    (∀ p ∈ n.primeFactors,
      p ^ n.factorization p ∣ sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1)) →
    sigma 1 n % n ≠ 5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R1.H1 := by
  intro hsquare hnonsquare n hn hcard hcases h
  have hlocal := full_block_conditions h
  by_cases hsq : IsSquare n
  · exact hsquare n hn hcard hsq hlocal (fun h5 => unique_residue_factor hsq h5 h) h
  · exact hnonsquare n hn (hcases.resolve_left hsq) hsq hlocal h

end OMA.R_OeisA76495_conjecture_R1_H1_R1
