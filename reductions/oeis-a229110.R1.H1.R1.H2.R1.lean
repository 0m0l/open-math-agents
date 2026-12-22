import OMAReductions.R_oeis_a229110_R1_H1_R1

/-!
# Reduction oeis-a229110.R1.H1.R1.H2.R1: Euler's form of an odd non-square perfect number

`sigmaFun` is the divisor sum `σ`, so the claim is that no odd non-square has `σ(n) = 2n`.
Let `m` be odd and not a square with `σ(m) = 2m`, so `4 ∤ σ(m)`.

* Since `m` is not a square, some prime `p` has odd exponent `e` in `m`. Write `m = p^e t` with
  `p ∤ t`, so `σ(m) = σ(p^e) σ(t)` and `σ(p^e) = 1 + p + ... + p^e`.
* If `p ≡ 3 (mod 4)`, the `e + 1` terms (an even number) pair up as `p^(2i) (1 + p)`, so
  `4 ∣ σ(p^e)`, which is impossible.
* So `p ≡ 1 (mod 4)` and `σ(p^e) ≡ e + 1 (mod 4)`, which forces `e ≡ 1 (mod 4)` and
  `σ(p^e) ≡ 2 (mod 4)`, so `σ(t)` is odd.
* `t` is odd with `σ(t)` odd, so pairing each divisor `d` with `t / d` shows that `t = s^2`, where
  `s` is odd and `p ∤ s`.

What remains is to rule out Euler's form `p^e s^2`, split by the special exponent: `e = 1` (H1) and
`e ≥ 5` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a229110_R1_H1_R1_H2_R1

open ArithmeticFunction

/-- Euler's form with special exponent `1`: `p s^2` (`p ≡ 1 mod 4`, `s` odd, `p ∤ s`) has `σ ≠ 2n`. -/
def H1 : Prop :=
  ∀ p s : ℕ, p.Prime → p % 4 = 1 → Odd s → ¬ p ∣ s → sigma 1 (p * s ^ 2) ≠ 2 * (p * s ^ 2)

/-- Euler's form with special exponent `e ≥ 5`, `e ≡ 1 mod 4`: `p^e s^2` has `σ ≠ 2n`. -/
def H2 : Prop :=
  ∀ p e s : ℕ, p.Prime → p % 4 = 1 → 5 ≤ e → e % 4 = 1 → Odd s → ¬ p ∣ s →
    sigma 1 (p ^ e * s ^ 2) ≠ 2 * (p ^ e * s ^ 2)

/-- For odd `k` with `σ(k)` odd, `k` is a perfect square. -/
theorem isSquare_of_odd_sigma (k : ℕ) (hk : Odd k) (hs : Odd (sigma 1 k)) : IsSquare k := by
  by_contra hns
  have hk0 : k ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hk)
  have hsum : ∑ d ∈ k.divisors, (d : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun d _ => k / d) ?_ ?_ ?_ ?_
    · intro d hd
      have hdk := Nat.dvd_of_mem_divisors hd
      have h1 : Odd d := hk.of_dvd_nat hdk
      have h2 : Odd (k / d) := hk.of_dvd_nat (Nat.div_dvd_of_dvd hdk)
      rw [(ZMod.natCast_eq_one_iff_odd).2 h1, (ZMod.natCast_eq_one_iff_odd).2 h2]
      decide
    · intro d hd _ heq
      apply hns
      refine ⟨d, ?_⟩
      have hdk := Nat.dvd_of_mem_divisors hd
      have := Nat.div_mul_cancel hdk
      rw [heq] at this
      exact this.symm
    · intro d hd
      have hdk := Nat.dvd_of_mem_divisors hd
      exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hdk, hk0⟩
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hk0
  have hcast : ((sigma 1 k : ℕ) : ZMod 2) = 0 := by
    rw [sigma_one_apply, Nat.cast_sum]
    exact hsum
  rw [ZMod.natCast_eq_zero_iff_even] at hcast
  exact (Nat.not_even_iff_odd.2 hs) hcast

/-- For `p ≡ 3 (mod 4)`, an even-length geometric sum of powers of `p` is divisible by `4`. -/
theorem four_dvd_geom_of_mod_three {p : ℕ} (hp : p % 4 = 3) :
    ∀ n : ℕ, 4 ∣ ∑ i ∈ Finset.range (2 * n), p ^ i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      add_assoc]
    refine dvd_add ih ?_
    have h4 : 4 ∣ 1 + p := Nat.dvd_of_mod_eq_zero (by omega)
    have : p ^ (2 * n) + p ^ (2 * n + 1) = p ^ (2 * n) * (1 + p) := by ring
    rw [this]
    exact Dvd.dvd.mul_left h4 _

/-- For `p ≡ 1 (mod 4)`, a geometric sum of `k` powers of `p` is `≡ k (mod 4)`. -/
theorem geom_mod_four_of_mod_one {p : ℕ} (hp : p % 4 = 1) :
    ∀ k : ℕ, (∑ i ∈ Finset.range k, p ^ i) % 4 = k % 4 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    omega

/-- Euler's form: an odd non-square `m` with `σ(m) = 2m` is `p^e s^2` with `p ≡ e ≡ 1 (mod 4)`,
`s` odd and `p ∤ s`. -/
theorem euler_form (m : ℕ) (hm : Odd m) (hns : ¬ IsSquare m) (hσ : sigma 1 m = 2 * m) :
    ∃ p e r : ℕ, p.Prime ∧ p % 4 = 1 ∧ e % 4 = 1 ∧ Odd r ∧ ¬ p ∣ r ∧ m = p ^ e * r ^ 2 := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hm; exact Nat.not_odd_zero hm)
  -- some prime has odd exponent
  obtain ⟨p, hp, hodd⟩ : ∃ p, p.Prime ∧ Odd (m.factorization p) := by
    by_contra hcon
    push Not at hcon
    apply hns
    refine ⟨m.factorization.prod (fun q k => q ^ (k / 2)), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0.ne']
    rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro q hq
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors (by rwa [Nat.support_factorization] at hq)
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp (hcon q hq')
    rw [hj, ← pow_add]
    congr 1
    omega
  set e := m.factorization p with he
  set t := m / p ^ e with ht
  have hdvd : p ^ e ∣ m := Nat.ordProj_dvd m p
  have hmt : m = p ^ e * t := (Nat.mul_div_cancel' hdvd).symm
  have hcop : Nat.Coprime (p ^ e) t := (Nat.coprime_ordCompl hp hm0.ne').pow_left e
  have hpt : ¬ p ∣ t := Nat.not_dvd_ordCompl hp hm0.ne'
  have hmul : sigma 1 m = sigma 1 (p ^ e) * sigma 1 t := by
    rw [hmt]; exact isMultiplicative_sigma.map_mul_of_coprime hcop
  have hpe : sigma 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := sigma_one_apply_prime_pow hp
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
  have hpm : p ∣ m := dvd_trans (dvd_pow_self p (Nat.pos_of_ne_zero
    (fun h0 => by rw [h0] at hodd; exact Nat.not_odd_zero hodd)).ne') hdvd
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hm.of_dvd_nat hpm)
  have hnot4 : ¬ 4 ∣ sigma 1 (p ^ e) := by
    intro h4
    have : 4 ∣ 2 * m := by rw [← hσ, hmul]; exact Dvd.dvd.mul_right h4 _
    omega
  obtain ⟨n, hn⟩ := hodd
  have hp4 : p % 4 = 1 := by
    by_contra hp1
    apply hnot4
    rw [hpe, show e + 1 = 2 * (n + 1) by omega]
    exact four_dvd_geom_of_mod_three (by omega) (n + 1)
  have hS := geom_mod_four_of_mod_one hp4 (e + 1)
  rw [← hpe] at hS
  have he4 : e % 4 = 1 := by
    by_contra he1
    apply hnot4
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hS2 : sigma 1 (p ^ e) = 2 * (sigma 1 (p ^ e) / 2) := by omega
  have hmeq : m = (sigma 1 (p ^ e) / 2) * sigma 1 t := by
    have h2 : 2 * m = 2 * ((sigma 1 (p ^ e) / 2) * sigma 1 t) := by
      rw [← hσ, hmul, ← mul_assoc, ← hS2]
    omega
  have hσt : Odd (sigma 1 t) := by
    rw [hmeq] at hm
    exact (Nat.odd_mul.mp hm).2
  have htodd : Odd t := hm.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
  obtain ⟨r, hr⟩ := isSquare_of_odd_sigma t htodd hσt
  have hrodd : Odd r := by
    have := htodd; rw [hr] at this; exact (Nat.odd_mul.mp this).1
  have hpr : ¬ p ∣ r := fun hpr => hpt (by rw [hr]; exact Dvd.dvd.mul_right hpr r)
  exact ⟨p, e, r, hp, hp4, he4, hrodd, hpr, by rw [sq, ← hr, ← hmt]⟩

theorem main : H1 → H2 → OMA.R_oeis_a229110_R1_H1_R1.H2 := by
  intro h1 h2 m hm hns hσ'
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hm; exact Nat.not_odd_zero hm)
  have hσ : sigma 1 m = 2 * m := by
    rw [← hσ', sigma_one_apply, OMA.S_oeis_a229110.sigmaFun]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hm0, Nat.le_of_dvd hm0 hd⟩, Nat.mod_eq_zero_of_dvd hd⟩
    · rintro ⟨-, hd⟩
      exact ⟨Nat.dvd_of_mod_eq_zero hd, hm0.ne'⟩
  obtain ⟨p, e, r, hp, hp4, he4, hr, hpr, hmeq⟩ := euler_form m hm hns hσ
  rw [hmeq] at hσ
  by_cases he1 : e = 1
  · rw [he1, pow_one] at hσ
    exact h1 p r hp hp4 hr hpr hσ
  · exact h2 p e r hp hp4 (by omega) he4 hr hpr hσ

end OMA.R_oeis_a229110_R1_H1_R1_H2_R1
