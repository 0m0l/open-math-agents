import OMAReductions.R_arxiv_1801_04770_R2_H3_R1
import Mathlib

-- Credit: @TheBeems
/-!
# Prime divisors of the squarefree coefficient and the gap of the bases

Each prime `q` dividing `d` makes the two `p`-th powers equal modulo `q`.
If `p` does not divide `q-1`, the exponentiation map is injective on
`ZMod q`. Thus the product of those primes, multiplied by eight, divides
the difference between the two bases. If all prime divisors satisfy
this restriction, squarefreeness gives divisibility by `8*d`. The other
case has a prime divisor of `d` congruent to one modulo `2*p` at which
two is a `p`-th power residue.
-/

namespace OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R1

open scoped BigOperators

private theorem coprime_power_injective (p q : ℕ) [Fact (Nat.Prime q)]
    (hp : 0 < p) (hc : Nat.Coprime p (q-1)) :
    Function.Injective (fun a : ZMod q => a^p) := by
  intro a b hab
  change a^p = b^p at hab
  by_cases hb : b = 0
  · subst b
    by_contra ha
    exact pow_ne_zero p ha (by simpa only [zero_pow hp.ne'] using hab)
  have hr : (a/b)^p = 1 := by
    rw [div_pow, hab, div_self (pow_ne_zero p hb)]
  have hr₀ : a/b ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne'] at hr
    exact zero_ne_one hr
  have hd₁ : orderOf (a/b) ∣ p := orderOf_dvd_of_pow_eq_one hr
  have hd₂ : orderOf (a/b) ∣ q-1 := ZMod.orderOf_dvd_card_sub_one hr₀
  have ho : orderOf (a/b) = 1 := Nat.eq_one_of_dvd_coprimes hc hd₁ hd₂
  exact (div_eq_one_iff_eq hb).mp (orderOf_eq_one_iff.mp ho)

private theorem power_at_coefficient_prime {d p a u q : ℕ} (hqd : q ∣ d)
    (ha : d*u^2+2 = a^p) : (a : ZMod q)^p = 2 := by
  have hzero : (d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff d q).2 hqd
  have h := congrArg (fun x : ℕ => (x : ZMod q)) ha
  change ((d*u^2+2 : ℕ) : ZMod q) = ((a^p : ℕ) : ZMod q) at h
  push_cast at h
  simpa only [hzero, zero_mul, zero_add] using h.symm

private theorem prime_divides_gap {d p a b u v q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hqd : q ∣ d) (hqp : ¬ p ∣ q-1) (hab : a ≤ b)
    (ha : d*u^2+2 = a^p) (hb : d*v^2+2 = b^p) : q ∣ b-a := by
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  have ha' := power_at_coefficient_prime hqd ha
  have hb' := power_at_coefficient_prime hqd hb
  have hcop := hp.coprime_iff_not_dvd.mpr hqp
  have hEq : (a : ZMod q) = (b : ZMod q) :=
    coprime_power_injective p q hp.pos hcop (ha'.trans hb'.symm)
  apply (ZMod.natCast_eq_zero_iff (b-a) q).1
  rw [Nat.cast_sub hab, hEq, sub_self]

private theorem modulus_divides_gap {d p a b u v : ℕ} (hd : Odd d) (hp : Nat.Prime p)
    (hab : a ≤ b) (hmod : a%8 = b%8)
    (ha : d*u^2+2 = a^p) (hb : d*v^2+2 = b^p) :
    8 * (∏ q ∈ d.primeFactors.filter (fun q => ¬ p ∣ q-1), q) ∣ b-a := by
  let T := d.primeFactors.filter (fun q => ¬ p ∣ q-1)
  have hprimes : ∀ q ∈ T, Nat.Prime q := fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hdiv (q : ℕ) (hq : q ∈ T) : q ∣ d :=
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).2.1
  have htD : (∏ q ∈ T,q) ∣ d :=
    T.prod_primes_dvd d (fun q hq => (hprimes q hq).prime) hdiv
  have htGap : (∏ q ∈ T,q) ∣ b-a := by
    refine T.prod_primes_dvd _ (fun q hq => (hprimes q hq).prime) ?_
    intro q hq
    exact prime_divides_gap hp (hprimes q hq) (hdiv q hq) (Finset.mem_filter.mp hq).2 hab ha hb
  have htOdd : ¬ 2 ∣ ∏ q ∈ T,q := fun h => hd.not_two_dvd_nat (h.trans htD)
  have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr htOdd
  have hcop₈ : Nat.Coprime 8 (∏ q ∈ T,q) := by simpa only [show (2 : ℕ)^3 = 8 by decide] using hcop.pow_left 3
  have h8 : 8 ∣ b-a := Nat.dvd_of_mod_eq_zero (by omega)
  exact hcop₈.mul_dvd_of_dvd_of_dvd h8 htGap

private theorem aligned_prime_condition {d p q a u : ℕ} (hd : Odd d) (hp : Nat.Prime p) (hp₇ : 7 ≤ p)
    (hq : q ∈ d.primeFactors) (hqp : p ∣ q-1) (ha : d*u^2+2 = a^p) :
    2*p ∣ q-1 ∧ (2 : ZMod q)^((q-1)/p) = 1 := by
  obtain ⟨hqP,hqD,_⟩ := Nat.mem_primeFactors.mp hq
  letI : Fact (Nat.Prime q) := ⟨hqP⟩
  have hq₂ : q ≠ 2 := fun h => hd.not_two_dvd_nat (h ▸ hqD)
  have hqOdd := hqP.odd_of_ne_two hq₂
  rw [Nat.odd_iff] at hqOdd
  have hqEven : 2 ∣ q-1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hpOdd := hp.odd_of_ne_two (by omega : p ≠ 2)
  have hc : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr hpOdd.not_two_dvd_nat
  refine ⟨hc.mul_dvd_of_dvd_of_dvd hqEven hqp, ?_⟩
  have haEq := power_at_coefficient_prime hqD ha
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa only [Nat.cast_ofNat] using h)
    have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hdiv
    have hlo := hqP.two_le
    exact hq₂ (by omega)
  have ha₀ : (a : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.pos.ne'] at haEq
    exact htwo haEq.symm
  rw [← haEq, ← pow_mul, Nat.mul_div_cancel' hqp]
  exact ZMod.pow_card_sub_one_eq_one ha₀

/-- A prime divisor of the coefficient is one modulo twice the exponent. -/
def H1 : Prop := ∀ d p a b u v : ℕ,
  Squarefree d → Odd d → Nat.Prime p → 7 ≤ p → 2 < a → 2 < b → Odd u → Odd v →
  a % 8 = (d + 2) % 8 → b % 8 = (d + 2) % 8 →
  a.Coprime (d * u) → b.Coprime (d * v) →
  d * u ^ 2 + 2 = a ^ p → d * v ^ 2 + 2 = b ^ p → a < b →
  (∃ q ∈ d.primeFactors, 2*p ∣ q-1 ∧ (2 : ZMod q)^((q-1)/p) = 1) →
  8 * (∏ q ∈ d.primeFactors.filter (fun q => ¬ p ∣ q-1), q) ∣ b-a → False

/-- Every prime divisor contributes to the divisibility by eight times the coefficient. -/
def H2 : Prop := ∀ d p a b u v : ℕ,
  Squarefree d → Odd d → Nat.Prime p → 7 ≤ p → 2 < a → 2 < b → Odd u → Odd v →
  a % 8 = (d + 2) % 8 → b % 8 = (d + 2) % 8 →
  a.Coprime (d * u) → b.Coprime (d * v) →
  d * u ^ 2 + 2 = a ^ p → d * v ^ 2 + 2 = b ^ p → a < b →
  (∀ q ∈ d.primeFactors, ¬ p ∣ q-1) → 8*d ∣ b-a → 8*d ≤ b-a → False

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2_H3_R1.H1 := by
  intro h1 h2 d p a b u v hd hOdd hp hp₇ ha hb hu hv ham hbm hca hcb hA hB
  have ordered (a b u v : ℕ) (ha : 2 < a) (hb : 2 < b) (hu : Odd u) (hv : Odd v)
      (ham : a%8 = (d+2)%8) (hbm : b%8 = (d+2)%8) (hca : a.Coprime (d*u))
      (hcb : b.Coprime (d*v)) (hA : d*u^2+2 = a^p) (hB : d*v^2+2 = b^p)
      (hab : a < b) : False := by
    have hgap := modulus_divides_gap hOdd hp hab.le (ham.trans hbm.symm) hA hB
    by_cases h : ∃ q ∈ d.primeFactors, p ∣ q-1
    · obtain ⟨q,hq,hqp⟩ := h
      exact h1 d p a b u v hd hOdd hp hp₇ ha hb hu hv ham hbm hca hcb hA hB hab
        ⟨q,hq,aligned_prime_condition hOdd hp hp₇ hq hqp hA⟩ hgap
    · push_neg at h
      have he : d.primeFactors.filter (fun q => ¬ p ∣ q-1) = d.primeFactors :=
        Finset.filter_eq_self.mpr h
      rw [he, Nat.prod_primeFactors_of_squarefree hd] at hgap
      have hlarge := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hgap
      exact h2 d p a b u v hd hOdd hp hp₇ ha hb hu hv ham hbm hca hcb hA hB hab h hgap hlarge
  by_contra hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact ordered a b u v ha hb hu hv ham hbm hca hcb hA hB h
  · exact ordered b a v u hb ha hv hu hbm ham hcb hca hB hA h

end OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R1
