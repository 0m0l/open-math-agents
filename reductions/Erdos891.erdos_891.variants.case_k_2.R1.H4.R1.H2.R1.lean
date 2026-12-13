import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1

/-!
# Exponent cases for the `b ≡ 1 (mod 3)` windows

The main proof below completely handles the ray `a = 1` when `b` is an odd
composite number.  If `b = uv` is odd, then `M + 2` factors using
`3 ^ u + 1 ∣ 3 ^ b + 1`.  Lifting the exponent shows that the cofactor has a
new prime divisor.  Together with the prime divisor of `3 ^ u + 1` other than
two and with the factor two, this gives three distinct prime divisors.

Only the prime-exponent ray, the even-exponent ray, and exponents `a > 1`
remain as hypotheses.  Thus the reduction proves an infinite family of cases
rather than merely partitioning the original assertion.
-/

namespace OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H2_R1

open Finset Filter
open scoped ArithmeticFunction.omega
open OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1

/-- The unresolved ray `a = 1` with prime exponent `b`. -/
def H1 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ b : ℕ, 0 < b → M = 2 * 3 ^ b → b.Prime →
    ∀ i : ℕ, i ≤ 2 → ∃ m ∈ Ico (M - i) (M - i + 6), 3 ≤ ω m

/-- The unresolved ray `a = 1` with even exponent `b`. -/
def H2 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ b : ℕ, 0 < b → M = 2 * 3 ^ b → Even b →
    ∀ i : ℕ, i ≤ 2 → ∃ m ∈ Ico (M - i) (M - i + 6), 3 ≤ ω m

/-- The unresolved exponents `a > 1`. -/
def H3 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 1 < a → 0 < b → M = 2 ^ a * 3 ^ b →
    b % 3 = 1 → a % 3 ≠ 0 →
    ∀ i : ℕ, i ≤ 2 → ∃ m ∈ Ico (M - i) (M - i + 6), 3 ≤ ω m

lemma cofactor_growth {x v : ℕ} (hx : 3 ≤ x) (hv : 2 ≤ v) :
    (x + 1) * v < x ^ v + 1 := by
  induction v, hv using Nat.le_induction with
  | base => nlinarith [Nat.mul_le_mul_right x hx]
  | succ v hv ih =>
    have hbase := Nat.le_self_pow (by omega : v ≠ 0) x
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (x ^ v) hx]

/-- An odd prime in `x + 1` does not account for the whole odd cofactor. -/
lemma cofactor_prime {x v p : ℕ} (hx : 3 ≤ x) (hv : 2 ≤ v) (hodd : Odd v)
    (hp : p.Prime) (hpOdd : Odd p) (hpx : p ∣ x + 1) :
    ∃ c q : ℕ, x ^ v + 1 = (x + 1) * c ∧ q.Prime ∧ q ∣ c ∧ q ≠ p := by
  have hdiv : x + 1 ∣ x ^ v + 1 := by
    simpa using hodd.nat_add_dvd_pow_add_pow x 1
  obtain ⟨c, hc⟩ := hdiv
  have hlarge := cofactor_growth hx hv
  rw [hc] at hlarge
  have hvc : v < c := Nat.lt_of_mul_lt_mul_left hlarge
  have hc0 : c ≠ 0 := by omega
  have hxp : ¬ p ∣ x := by
    intro hd
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_right hd).mpr hpx
    have := Nat.le_of_dvd (by decide : 0 < 1) h1
    have := hp.two_le
    omega
  let : Fact p.Prime := ⟨hp⟩
  have hlte := padicValNat.pow_add_pow hpOdd hpx hxp hodd
  rw [one_pow, hc, padicValNat.mul (by omega) hc0] at hlte
  have hfac : c.factorization p = v.factorization p := by
    rw [Nat.factorization_def c hp, Nat.factorization_def v hp]
    omega
  have hrest : ordCompl[p] c ≠ 1 := by
    intro h1
    have he := Nat.ordProj_mul_ordCompl_eq_self c p
    rw [h1, mul_one, hfac] at he
    have hle := Nat.ordProj_le p (by omega : v ≠ 0)
    omega
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hrest
  exact ⟨c, q, hc, hq, hd.trans (Nat.ordCompl_dvd c p),
    fun he => Nat.not_dvd_ordCompl hp hc0 (he ▸ hd)⟩

lemma pow_three_mod_eight {b : ℕ} (hb : Odd b) : 3 ^ b % 8 = 3 := by
  rw [pow_mod_period 3 (k := 2) (m := 8) (by decide) (by decide), Nat.odd_iff.mp hb]
  decide

/-- On the odd-composite exponent ray, `M + 2` has three prime divisors. -/
lemma oddCompositeRay (b : ℕ) (hb : Odd b) (hb1 : 1 < b) (hc : ¬ b.Prime) :
    3 ≤ ω (2 * 3 ^ b + 2) := by
  obtain ⟨u, v, hu, hv, huv⟩ := (Nat.not_prime_iff_exists_mul_eq hb1).mp hc
  have hu2 : 2 ≤ u := by
    by_contra! h
    interval_cases u <;> simp_all
  have hv2 : 2 ≤ v := by
    by_contra! h
    interval_cases v <;> simp_all
  have huOdd := hb.of_dvd_nat (show u ∣ b from ⟨v, huv.symm⟩)
  have hvOdd := hb.of_dvd_nat (show v ∣ b from ⟨u, by simpa [Nat.mul_comm] using huv.symm⟩)
  have hx : 3 ≤ 3 ^ u := Nat.le_self_pow (by omega) _
  obtain ⟨p, hp, hpd, hp2⟩ := exists_prime_ne (by omega : 2 ≤ 3 ^ u + 1)
    (three_pow_add_one_ne hu2)
  obtain ⟨c, q, he, hq, hqc, hqp⟩ :=
    cofactor_prime hx hv2 hvOdd hp (hp.eq_two_or_odd'.resolve_left hp2) hpd
  rw [← pow_mul, huv] at he
  have hfull : 2 * 3 ^ b + 2 = 2 * ((3 ^ u + 1) * c) := by omega
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hu8 := pow_three_mod_eight huOdd
    have hb8 := pow_three_mod_eight hb
    have h8 := Nat.mul_dvd_mul (by omega : 4 ∣ 3 ^ u + 1) hqc
    rw [← he] at h8
    omega
  have hpos : 2 * 3 ^ b + 2 ≠ 0 := by omega
  rw [hfull] at hpos ⊢
  exact three_le_omega hpos Nat.prime_two hp hq hp2.symm hq2.symm hqp.symm
    (dvd_mul_right _ _) ((hpd.mul_right c).mul_left 2) ((hqc.mul_left _).mul_left 2)

theorem main : H1 → H2 → H3 → OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1.H2 := by
  intro primeRay evenRay higherRay
  filter_upwards [primeRay, evenRay, higherRay,
    eventually_ge_atTop (2 * 3 ^ 8)] with M hp he hh hlarge
  intro a b ha hb hM hb3 ha3 i hi
  by_cases ha1 : a = 1
  · subst a
    simp only [pow_one] at hM
    by_cases hbp : b.Prime
    · exact hp b hb hM hbp i hi
    by_cases hbe : Even b
    · exact he b hb hM hbe i hi
    have hbo : Odd b := Nat.not_even_iff_odd.mp hbe
    have hb7 : 7 < b := by
      by_contra! hbs
      have hpow : 3 ^ b ≤ 3 ^ 7 := Nat.pow_le_pow_right (by decide) hbs
      rw [hM] at hlarge
      omega
    refine ⟨M + 2, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [hM]
    exact oddCompositeRay b hbo (by omega) hbp
  · exact hh a b (by omega) hb hM hb3 ha3 i hi

end OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H2_R1
