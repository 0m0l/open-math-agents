import OMAReductions.R_OeisA17666_conjecture_R1_H1_R1_H2_R1_H2_R1

/-!
# Reduction OeisA17666.conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1: Euler's form of an odd perfect number with at least four prime factors

The parent step asks that no odd number with at least four distinct prime factors,
already written in Euler form n = p^a m^2 with p ≡ a ≡ 1 (mod 4) and a ≥ 5, is perfect. An odd
square cannot be perfect, and Euler's theorem puts any remaining odd perfect number
in the form `p^e s^2` with `p ≡ e ≡ 1 (mod 4)`. Ruling this form out is the remaining
open core, split by the special exponent: `e = 1` (H1) and `e ≥ 5` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_OeisA17666_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-- Euler's form with special exponent `1`: no `p s^2` (`p ≡ 1 mod 4`, `s` odd, `p ∤ s`) is perfect. -/
def H1 : Prop :=
  ∀ p s : ℕ, p.Prime → p % 4 = 1 → Odd s → ¬ p ∣ s → ¬ (p * s ^ 2).Perfect

/-- Euler's form with special exponent `e ≥ 5`, `e ≡ 1 mod 4`: no `p^e s^2` is perfect. -/
def H2 : Prop :=
  ∀ p e s : ℕ, p.Prime → p % 4 = 1 → 5 ≤ e → e % 4 = 1 → Odd s → ¬ p ∣ s →
    ¬ (p ^ e * s ^ 2).Perfect


open ArithmeticFunction

/-- An odd square cannot be perfect: after pairing divisors `d` with `n / d`, a unique
square-root divisor remains, so `σ(n)` is odd, while `2n` is even. -/
theorem odd_square_not_perfect {n : ℕ} (hodd : Odd n) (hsq : IsSquare n) : ¬ n.Perfect := by
  intro hperf
  have hpos := hperf.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hσ : sigma 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).1 hperf
  obtain ⟨r, hr⟩ := hsq
  have hr_mem : r ∈ n.divisors := by
    refine Nat.mem_divisors.2 ⟨?_, hn0⟩
    exact ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hn0 hr
  have hsum : ∑ d ∈ n.divisors.erase r, (d : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro d hd
      have hd' : d ∈ n.divisors := Finset.mem_of_mem_erase hd
      have hdk := Nat.dvd_of_mem_divisors hd'
      have h1 : Odd d := hodd.of_dvd_nat hdk
      have h2 : Odd (n / d) := hodd.of_dvd_nat (Nat.div_dvd_of_dvd hdk)
      rw [(ZMod.natCast_eq_one_iff_odd).2 h1, (ZMod.natCast_eq_one_iff_odd).2 h2]
      decide
    · intro d hd _ heq
      have hd' : d ∈ n.divisors := Finset.mem_of_mem_erase hd
      have hne : d ≠ r := (Finset.mem_erase.mp hd).1
      have hdk := Nat.dvd_of_mem_divisors hd'
      have hdd : d * d = n := by
        have := Nat.div_mul_cancel hdk
        rw [heq] at this
        exact this
      have : d = r := by
        have hsqeq : d * d = r * r := hdd.trans hr
        have hs1 : Nat.sqrt (d * d) = d := Nat.sqrt_eq d
        have hs2 : Nat.sqrt (r * r) = r := Nat.sqrt_eq r
        rw [← hs1, hsqeq, hs2]
      exact (hne this).elim
    · intro d hd
      have hd' : d ∈ n.divisors := Finset.mem_of_mem_erase hd
      have hdk := Nat.dvd_of_mem_divisors hd'
      have hne : d ≠ r := (Finset.mem_erase.mp hd).1
      have hneq : n / d ≠ r := by
        intro h
        have : d = r := by
          have : r * r = d * r := by
            calc r * r = n := hr.symm
              _ = d * (n / d) := (Nat.mul_div_cancel' hdk).symm
              _ = d * r := by rw [h]
          have : r * r = r * d := by
            simpa [mul_comm d r] using this
          exact (Nat.mul_left_cancel (Nat.pos_of_ne_zero hr0) this).symm
        exact hne this
      exact Finset.mem_erase.2 ⟨hneq, Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hdk, hn0⟩⟩
    · intro d hd
      have hd' : d ∈ n.divisors := Finset.mem_of_mem_erase hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd') hn0
  have hcast : ((sigma 1 n : ℕ) : ZMod 2) = 1 := by
    rw [sigma_one_apply, Nat.cast_sum, ← Finset.sum_erase_add n.divisors (fun d => (d : ZMod 2)) hr_mem, hsum,
      zero_add]
    exact (ZMod.natCast_eq_one_iff_odd).2 (hodd.of_dvd_nat (Nat.dvd_of_mem_divisors hr_mem))
  have hoddσ : Odd (sigma 1 n) := (ZMod.natCast_eq_one_iff_odd).1 hcast
  have : Even (sigma 1 n) := by
    rw [hσ]
    exact even_two_mul n
  exact Nat.not_even_iff_odd.2 hoddσ this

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

/-- Euler's form of an odd non-square perfect number, split on the special exponent. -/
theorem euler_core (h1 : H1) (h2 : H2) {m : ℕ}
    (hm : Odd m) (hns : ¬ IsSquare m) (hperf : m.Perfect) : False := by
  have hm0 : 0 < m := hperf.2
  have hσ : sigma 1 m = 2 * m := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hm0).1 hperf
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
  have hfin : (p ^ e * r ^ 2).Perfect := by rw [sq, ← hr, ← hmt]; exact hperf
  by_cases he1 : e = 1
  · rw [he1, pow_one] at hfin
    exact h1 p r hp hp4 hrodd hpr hfin
  · exact h2 p e r hp hp4 (by omega) he4 hrodd hpr hfin


theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n p a m hn ho hcount hp hpm ha he hc heq hσ
  have hpos : 0 < n := Nat.pos_of_ne_zero (fun h => Nat.not_odd_zero (h ▸ ho))
  have hperf : n.Perfect :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).2 (by
      rw [← sigma_one_apply]
      exact hσ)
  have hns : ¬ IsSquare n := fun hsq => odd_square_not_perfect ho hsq hperf
  exact euler_core h1 h2 ho hns hperf

end OMA.R_OeisA17666_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
