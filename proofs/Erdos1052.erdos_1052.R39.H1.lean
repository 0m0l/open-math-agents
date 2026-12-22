import OMAReductions.R_Erdos1052_erdos_1052_R39
import Mathlib

-- Step Erdos1052.erdos_1052.R39.H1: the tenth cyclotomic factor of 1 + x ^ 5 (its 5-adic valuation,
-- its prime factors 5 or 1 (mod 10), a prime factor 1 (mod 10)) and the resulting prime r = 1 (mod 10)
-- dividing n when some exponent is a multiple of 5.
-- Credit: @faddat

/-!
`Φ₁₀(x) = x ^ 4 - x ^ 3 + x ^ 2 - x + 1` is `5 (mod 25)` when `x = 4 (mod 5)` and `1 (mod 5)` otherwise.
For a prime `r` dividing it, `x ^ 5 = -1` in `ZMod r`, so the order of `x` divides 10: order 1 or 5 is
impossible, order 2 forces `r = 5`, order 10 gives `10 ∣ r - 1`. As `Φ₁₀(x) ≥ 11` and its 5-part is at
most 5, it has a prime factor other than 5. If `p ^ e = x ^ 5`, that prime divides `1 + p ^ e`, hence `n`.
-/

namespace OMA.E1052R39H1

theorem hle (x : ℕ) : x ^ 3 + x ≤ x ^ 4 + x ^ 2 + 1 := by
  have h1 : x ^ 3 ≤ x ^ 4 := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · subst h0; simp
    · exact Nat.pow_le_pow_right h0 (by norm_num)
  have h2 : x ≤ x ^ 2 := Nat.le_self_pow two_ne_zero x
  omega

theorem quint (x : ℕ) : 1 + x ^ 5 = (1 + x) * ((x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x)) := by
  have h := hle x
  zify [h]
  ring

theorem mod25 (x : ℕ) (hx : x % 5 = 4) : ((x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x)) % 25 = 5 := by
  have h := hle x
  have h2 : x ^ 2 % 25 = (x % 25) ^ 2 % 25 := Nat.pow_mod x 2 25
  have h3 : x ^ 3 % 25 = (x % 25) ^ 3 % 25 := Nat.pow_mod x 3 25
  have h4 : x ^ 4 % 25 = (x % 25) ^ 4 % 25 := Nat.pow_mod x 4 25
  have hc : x % 25 = 4 ∨ x % 25 = 9 ∨ x % 25 = 14 ∨ x % 25 = 19 ∨ x % 25 = 24 := by omega
  generalize x ^ 2 = y2 at h h2 ⊢
  generalize x ^ 3 = y3 at h h3 ⊢
  generalize x ^ 4 = y4 at h h4 ⊢
  rcases hc with hc | hc | hc | hc | hc <;> rw [hc] at h2 h3 h4 <;> norm_num at h2 h3 h4 <;> omega

theorem mod5 (x : ℕ) (hx : x % 5 ≠ 4) : ((x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x)) % 5 = 1 := by
  have h := hle x
  have h2 : x ^ 2 % 5 = (x % 5) ^ 2 % 5 := Nat.pow_mod x 2 5
  have h3 : x ^ 3 % 5 = (x % 5) ^ 3 % 5 := Nat.pow_mod x 3 5
  have h4 : x ^ 4 % 5 = (x % 5) ^ 4 % 5 := Nat.pow_mod x 4 5
  have hc : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 := by omega
  generalize x ^ 2 = y2 at h h2 ⊢
  generalize x ^ 3 = y3 at h h3 ⊢
  generalize x ^ 4 = y4 at h h4 ⊢
  rcases hc with hc | hc | hc | hc <;> rw [hc] at h2 h3 h4 <;> norm_num at h2 h3 h4 <;> omega

theorem mododd (x : ℕ) : ((x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x)) % 2 = 1 := by
  have h := hle x
  have h2 : x ^ 2 % 2 = (x % 2) ^ 2 % 2 := Nat.pow_mod x 2 2
  have h3 : x ^ 3 % 2 = (x % 2) ^ 3 % 2 := Nat.pow_mod x 3 2
  have h4 : x ^ 4 % 2 = (x % 2) ^ 4 % 2 := Nat.pow_mod x 4 2
  have hc : x % 2 = 0 ∨ x % 2 = 1 := by omega
  generalize x ^ 2 = y2 at h h2 ⊢
  generalize x ^ 3 = y3 at h h3 ⊢
  generalize x ^ 4 = y4 at h h4 ⊢
  rcases hc with hc | hc <;> rw [hc] at h2 h3 h4 <;> norm_num at h2 h3 h4 <;> omega

theorem v5 (x : ℕ) :
    ((x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x)).factorization 5 = if x % 5 = 4 then 1 else 0 := by
  split_ifs with hx
  · have h := mod25 x hx
    have e : (x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x) = 5 * (((x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x)) / 5) := by
      omega
    rw [e, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_self (by norm_num : Nat.Prime 5),
      Nat.factorization_eq_zero_of_not_dvd (by omega)]
  · have h := mod5 x hx
    exact Nat.factorization_eq_zero_of_not_dvd (by omega)

theorem prime_div (x r : ℕ) (hr : r.Prime) (hd : r ∣ (x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x)) :
    r = 5 ∨ r % 10 = 1 := by
  haveI := Fact.mk hr
  have h0 : (((x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x) : ℕ) : ZMod r) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast [Nat.cast_sub (hle x)] at h0
  set y : ZMod r := (x : ZMod r)
  have h5 : y ^ 5 = -1 := by linear_combination (y + 1) * h0
  have h10 : y ^ 10 = 1 := by linear_combination (y ^ 5 - 1) * h5
  have hcast : ∀ k : ℕ, ((k : ℕ) : ZMod r) = 0 → r ∣ k := fun k h => (ZMod.natCast_eq_zero_iff _ _).mp h
  have hy0 : y ≠ 0 := by
    intro h; rw [h] at h0; norm_num at h0
  have hdvd : orderOf y ∣ 10 := orderOf_dvd_of_pow_eq_one h10
  have hmem : orderOf y ∈ Nat.divisors 10 := Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
  have hdiv : Nat.divisors 10 = {1, 2, 5, 10} := by decide
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exfalso
    have : y = 1 := orderOf_eq_one_iff.mp h
    rw [this] at h0; norm_num at h0
  · left
    have hy2 : y ^ 2 = 1 := by rw [← h]; exact pow_orderOf_eq_one y
    have hy : y = -1 := by linear_combination h5 - y * (y ^ 2 + 1) * hy2
    have : ((5 : ℕ) : ZMod r) = 0 := by
      push_cast
      rw [hy] at h0
      linear_combination h0
    exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hcast 5 this)
  · exfalso
    have hy5 : y ^ 5 = 1 := by rw [← h]; exact pow_orderOf_eq_one y
    have : ((2 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination h5 - hy5
    have h2 := Nat.le_of_dvd (by norm_num) (hcast 2 this)
    have := hr.two_le
    have hr2 : r = 2 := by omega
    subst hr2
    have := mododd x
    omega
  · right
    have h1 := ZMod.orderOf_dvd_card_sub_one hy0
    rw [h] at h1
    have := hr.two_le
    omega

theorem exists_prime (x : ℕ) (hx : 2 ≤ x) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x) ∧ r % 10 = 1 := by
  have h := hle x
  have hbig : 11 ≤ (x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x) := by
    have e1 : 2 * x ^ 3 ≤ x ^ 4 := by
      rw [pow_succ x 3, mul_comm]; exact Nat.mul_le_mul_left _ hx
    have e2 : 2 * x ≤ x ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hx
    have e3 : 8 ≤ x ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ x ^ 3 := Nat.pow_le_pow_left hx 3
    omega
  obtain ⟨k, hk1, hk5, hkm⟩ : ∃ k, 1 < k ∧ ¬ 5 ∣ k ∧ k ∣ (x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x) := by
    by_cases hx5 : x % 5 = 4
    · have h := mod25 x hx5
      exact ⟨((x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x)) / 5, by omega, by omega,
        Nat.div_dvd_of_dvd (by omega)⟩
    · have h := mod5 x hx5
      exact ⟨(x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x), by omega, by omega, dvd_rfl⟩
  obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hrm := hrk.trans hkm
  rcases prime_div x r hr hrm with h | h
  · subst h; exact absurd hrk hk5
  · exact ⟨r, hr, hrm, h⟩

end OMA.E1052R39H1

open OMA.E1052R39H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R39.H1 := by
  refine ⟨fun x hx => ⟨quint x, v5 x, fun r hr hd => prime_div x r hr hd, exists_prime x hx⟩, ?_⟩
  intro n hn hsig ⟨p, hp, c, hc⟩
  have hpp := Nat.prime_of_mem_primeFactors hp
  have he : 1 ≤ n.factorization p := by
    have := hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at this; omega
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h] at hc; omega
    · exact h
  have hx : 2 ≤ p ^ c := le_trans hpp.two_le (Nat.le_self_pow (by omega) p)
  obtain ⟨r, hr, hrd, hr10⟩ := exists_prime (p ^ c) hx
  have h1 : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← hsig]; exact Finset.dvd_prod_of_mem _ hp
  rw [hc, mul_comm, pow_mul, quint] at h1
  have h2 : r ∣ 2 * n := (hrd.trans (Dvd.intro_left _ rfl)).trans h1
  have hcop : Nat.Coprime r 2 := (Nat.coprime_primes hr Nat.prime_two).mpr (by omega)
  refine ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hcop.dvd_of_dvd_mul_left h2, hn.ne'⟩, hr10, ?_⟩
  have := hr.two_le
  omega
