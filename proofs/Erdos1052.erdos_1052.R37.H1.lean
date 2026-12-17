import OMAReductions.R_Erdos1052_erdos_1052_R37
import Mathlib

-- Step Erdos1052.erdos_1052.R37.H1: the sixth cyclotomic factor x ^ 2 - x + 1 of 1 + x ^ 3 (its
-- 3-adic valuation, its prime factors 3 or 1 (mod 6), a prime factor 1 (mod 6) for x ≥ 3) and the
-- resulting prime r = 1 (mod 6) dividing n when some exponent is a multiple of 3.
-- Credit: @faddat

/-!
Modulo 9 the value of `x ^ 2 - x + 1` is 3 when `x = 2 (mod 3)` and it is prime to 3 otherwise. For a
prime `r` dividing it, `x ^ 3 = -1` in `ZMod r`, so the order of `x` divides 6: order 1 or 3 is
impossible, order 2 forces `r = 3`, and order 6 gives `6 ∣ r - 1`. For `x ≥ 3` the value exceeds 3
and its 3-part is at most 3, so it has a prime factor other than 3. If `q = p ^ e = x ^ 3` with
`x ≥ 3`, that prime divides `1 + q`, hence `2 n`, hence `n`.
-/

namespace OMA.E1052R37H1

theorem le_sq (x : ℕ) : x ≤ x ^ 2 := Nat.le_self_pow two_ne_zero x

theorem cube (x : ℕ) : 1 + x ^ 3 = (1 + x) * (x ^ 2 - x + 1) := by
  have h := le_sq x
  zify [h]
  ring

theorem mod9 (x : ℕ) (hx : x % 3 = 2) : (x ^ 2 - x + 1) % 9 = 3 := by
  have h := le_sq x
  have h2 : x ^ 2 % 9 = (x % 9) ^ 2 % 9 := Nat.pow_mod x 2 9
  have hc : x % 9 = 2 ∨ x % 9 = 5 ∨ x % 9 = 8 := by omega
  generalize x ^ 2 = y at h h2 ⊢
  rcases hc with hc | hc | hc <;> rw [hc] at h2 <;> norm_num at h2 <;> omega

theorem mod3 (x : ℕ) (hx : x % 3 ≠ 2) : (x ^ 2 - x + 1) % 3 = 1 := by
  have h := le_sq x
  have h2 : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := Nat.pow_mod x 2 3
  have hc : x % 3 = 0 ∨ x % 3 = 1 := by omega
  generalize x ^ 2 = y at h h2 ⊢
  rcases hc with hc | hc <;> rw [hc] at h2 <;> norm_num at h2 <;> omega

theorem v3 (x : ℕ) : (x ^ 2 - x + 1).factorization 3 = if x % 3 = 2 then 1 else 0 := by
  split_ifs with hx
  · have h := mod9 x hx
    have e : x ^ 2 - x + 1 = 3 * ((x ^ 2 - x + 1) / 3) := by omega
    rw [e, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_three, Nat.factorization_eq_zero_of_not_dvd (by omega)]
  · have h := mod3 x hx
    exact Nat.factorization_eq_zero_of_not_dvd (by omega)

theorem prime_div (x r : ℕ) (hr : r.Prime) (hd : r ∣ x ^ 2 - x + 1) : r = 3 ∨ r % 6 = 1 := by
  haveI := Fact.mk hr
  have hle := le_sq x
  have h0 : ((x ^ 2 - x + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast [Nat.cast_sub hle] at h0
  set y : ZMod r := (x : ZMod r)
  have h3 : y ^ 3 = -1 := by linear_combination (y + 1) * h0
  have h6 : y ^ 6 = 1 := by linear_combination (y ^ 3 - 1) * h3
  have hcast : ∀ k : ℕ, ((k : ℕ) : ZMod r) = 0 → r ∣ k := fun k h => (ZMod.natCast_eq_zero_iff _ _).mp h
  have hy0 : y ≠ 0 := by
    intro h; rw [h] at h0; norm_num at h0
  have hdvd : orderOf y ∣ 6 := orderOf_dvd_of_pow_eq_one h6
  have hmem : orderOf y ∈ Nat.divisors 6 := Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
  have hdiv : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exfalso
    have : y = 1 := orderOf_eq_one_iff.mp h
    rw [this] at h0; norm_num at h0
  · left
    have hy2 : y ^ 2 = 1 := by rw [← h]; exact pow_orderOf_eq_one y
    have hy : y = 2 := by linear_combination hy2 - h0
    have : ((3 : ℕ) : ZMod r) = 0 := by
      push_cast
      have := hy2
      rw [hy] at this
      linear_combination this
    exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hcast 3 this)
  · exfalso
    have hy3 : y ^ 3 = 1 := by rw [← h]; exact pow_orderOf_eq_one y
    have : ((2 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination h3 - hy3
    have h2 := Nat.le_of_dvd (by norm_num) (hcast 2 this)
    have := hr.two_le
    have hr2 : r = 2 := by omega
    subst hr2
    have hodd : (x ^ 2 - x + 1) % 2 = 1 := by
      have : x ^ 2 % 2 = x % 2 := by
        rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> norm_num
      omega
    omega
  · right
    have h1 := ZMod.orderOf_dvd_card_sub_one hy0
    rw [h] at h1
    have := hr.two_le
    omega

theorem exists_prime (x : ℕ) (hx : 3 ≤ x) :
    ∃ r : ℕ, r.Prime ∧ r ∣ x ^ 2 - x + 1 ∧ r % 6 = 1 := by
  have hle := le_sq x
  have hbig : 7 ≤ x ^ 2 - x + 1 := by
    have : 3 * x ≤ x ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right x hx
    omega
  obtain ⟨k, hk1, hk3, hkm⟩ : ∃ k, 1 < k ∧ ¬ 3 ∣ k ∧ k ∣ x ^ 2 - x + 1 := by
    by_cases hx3 : x % 3 = 2
    · have h := mod9 x hx3
      exact ⟨(x ^ 2 - x + 1) / 3, by omega, by omega, Nat.div_dvd_of_dvd (by omega)⟩
    · have h := mod3 x hx3
      exact ⟨x ^ 2 - x + 1, by omega, by omega, dvd_rfl⟩
  obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hrm := hrk.trans hkm
  rcases prime_div x r hr hrm with h | h
  · subst h; exact absurd hrk hk3
  · exact ⟨r, hr, hrm, h⟩

theorem from_cube {n p : ℕ} (hn : 0 < n)
    (hsig : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hp : p ∈ n.primeFactors) (x : ℕ) (hx : 3 ≤ x) (hq : p ^ n.factorization p = x ^ 3) :
    ∃ r ∈ n.primeFactors, r % 6 = 1 := by
  obtain ⟨r, hr, hrd, hr6⟩ := exists_prime x hx
  have h1 : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← hsig]; exact Finset.dvd_prod_of_mem _ hp
  rw [hq, cube] at h1
  have h2 : r ∣ 2 * n := (hrd.trans (Dvd.intro_left _ rfl)).trans h1
  have hcop : Nat.Coprime r 2 := (Nat.coprime_primes hr Nat.prime_two).mpr (by omega)
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hcop.dvd_of_dvd_mul_left h2, hn.ne'⟩, hr6⟩

end OMA.E1052R37H1

open OMA.E1052R37H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R37.H1 := by
  refine ⟨fun x hx => ⟨cube x, v3 x, fun r hr hd => prime_div x r hr hd,
    fun hx3 => exists_prime x hx3⟩, ?_⟩
  intro n hn ha hsig hcase
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  rcases hcase with ⟨c, hc⟩ | ⟨p, hp, c, hc⟩
  · have hc2 : 2 ≤ c := by omega
    refine from_cube hn hsig h2mem (2 ^ c) ?_ (by rw [hc, pow_mul, ← pow_mul, mul_comm, pow_mul])
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc2
  · have hp' := Finset.mem_of_mem_erase hp
    have hpp := Nat.prime_of_mem_primeFactors hp'
    have hp2 := Finset.ne_of_mem_erase hp
    have he : 1 ≤ n.factorization p := by
      have := hp'
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at this; omega
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h] at hc; omega
      · exact h
    refine from_cube hn hsig hp' (p ^ c) ?_ (by rw [hc, ← pow_mul, mul_comm])
    calc 3 ≤ p := by have := hpp.two_le; omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ c := Nat.pow_le_pow_right hpp.pos hc1
