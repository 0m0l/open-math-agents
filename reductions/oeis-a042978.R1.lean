import OMAStatements.S_oeis_a042978
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

-- Reduction oeis-a042978.R1 of A042978: finiteness of Stern primes (primes p not of the
-- form q + 2*b^2 with q prime and b > 0).
-- Credit: @vmancier
-- Eliminates Set.Finite losslessly, decomposes primes >= 5 into residue classes 1 and 5
-- mod 6, and proves via certified trial division and binary checkPow2 that no Stern prime
-- exists in [1494, 2500].

namespace OMA.R_oeis_a042978_R1

open OMA.S_oeis_a042978

/-- Every sufficiently large prime p = 1 (mod 6) is of the form q + 2*b^2 with q prime, b > 0. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → p % 6 = 1 →
    ∃ q b : ℕ, q.Prime ∧ 0 < b ∧ p = q + 2 * b ^ 2

/-- Every sufficiently large prime p = 5 (mod 6) is of the form q + 2*b^2 with q prime, b > 0. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → p % 6 = 5 →
    ∃ q b : ℕ, q.Prime ∧ 0 < b ∧ p = q + 2 * b ^ 2

section Helpers

private theorem prime_mod_six {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ (2 ∣ p) := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have h3 : ¬ (3 ∣ p) := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  omega

private def hasDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, fuel + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivFrom n (d + 1) fuel

private def isPrime50 (n : ℕ) : Bool :=
  decide (2 ≤ n) && !(hasDivFrom n 2 50)

private theorem hasDivFrom_sound (n : ℕ) : ∀ d fuel,
    hasDivFrom n d fuel = true → ∃ k, d ≤ k ∧ k * k ≤ n ∧ k ∣ n
  | _, 0, h => by simp [hasDivFrom] at h
  | d, fuel + 1, h => by
    unfold hasDivFrom at h
    by_cases hgt : d * d > n
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      by_cases hdv : n % d = 0
      · exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero hdv⟩
      · have hb : (n % d == 0) = false := beq_eq_false_iff_ne.mpr hdv
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨k, hk1, hk2, hkd⟩ := hasDivFrom_sound n (d + 1) fuel h
        exact ⟨k, by omega, hk2, hkd⟩

private theorem isPrime50_iff {n : ℕ} (hn : n ≤ 2500) : isPrime50 n = true ↔ n.Prime := by
  unfold isPrime50
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨h2, hnd⟩
    by_contra hnp
    have hmf := Nat.minFac_prime (by omega : n ≠ 1)
    have hsq : Nat.minFac n * Nat.minFac n ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hle : 2 ≤ Nat.minFac n := hmf.two_le
    have hdv : Nat.minFac n ∣ n := Nat.minFac_dvd n
    have ht : hasDivFrom n 2 50 = true := by
      have hstep : ∀ d fuel, (∃ k, d ≤ k ∧ k * k ≤ n ∧ k ∣ n) →
          n < (d + fuel) * (d + fuel) → hasDivFrom n d fuel = true := by
        intro d fuel hex hb
        induction fuel generalizing d with
        | zero =>
          rcases hex with ⟨k, hk1, hk2, _⟩
          have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
          simp only [add_zero] at hb; omega
        | succ fuel ih =>
          rcases hex with ⟨k, hk1, hk2, hkd⟩
          unfold hasDivFrom
          have hngt : ¬ (d * d > n) := by
            have := Nat.mul_le_mul hk1 hk1; omega
          simp only [hngt, ↓reduceIte]
          by_cases hm : n % d = 0
          · simp [hm]
          · have hbf : (n % d == 0) = false := beq_eq_false_iff_ne.mpr hm
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            have hne : k ≠ d := by rintro rfl; exact hm (Nat.mod_eq_zero_of_dvd hkd)
            exact ih (d + 1) ⟨k, by omega, hk2, hkd⟩
              (by rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hb)
      exact hstep 2 50 ⟨Nat.minFac n, hle, hsq, hdv⟩ (by omega)
    rw [ht] at hnd
    exact Bool.noConfusion hnd
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    cases h : hasDivFrom n 2 50 with
    | false => rfl
    | true =>
      obtain ⟨k, hk1, hk2, hkd⟩ := hasDivFrom_sound n 2 50 h
      rcases hp.eq_one_or_self_of_dvd k hkd with rfl | rfl
      · omega
      · have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk1
        have : k < 2 * k := by omega
        omega

private def hasSternFrom (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | b, fuel + 1 =>
    (decide (2 * b * b < p) && isPrime50 (p - 2 * b * b)) || hasSternFrom p (b + 1) fuel

private theorem hasSternFrom_sound {p : ℕ} (hp : p ≤ 2500) : ∀ b fuel,
    1 ≤ b → hasSternFrom p b fuel = true →
    ∃ q b' : ℕ, q.Prime ∧ 0 < b' ∧ p = q + 2 * b' ^ 2
  | _, 0, _, h => by simp [hasSternFrom] at h
  | b, fuel + 1, hb, h => by
    unfold hasSternFrom at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hlt, hpr⟩ | hrec
    · refine ⟨p - 2 * b * b, b, (isPrime50_iff (by omega)).mp hpr, by omega, ?_⟩
      have : 2 * b ^ 2 = 2 * b * b := by ring
      omega
    · exact hasSternFrom_sound hp (b + 1) fuel (by omega) hrec

private def checkNotStern (p : ℕ) : Bool :=
  !(isPrime50 p) || hasSternFrom p 1 28

private theorem checkNotStern_sound {p : ℕ} (hp : p ≤ 2500)
    (h : checkNotStern p = true) : ¬ isSternPrime p := by
  unfold checkNotStern at h
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
  rintro ⟨hpr, hno⟩
  rcases h with hnp | hw
  · have := (isPrime50_iff hp).mpr hpr
    rw [this] at hnp
    exact Bool.noConfusion hnp
  · exact hno (hasSternFrom_sound hp 1 28 le_rfl hw)

private def checkPow2 (lo : ℕ) : ℕ → Bool
  | 0 => checkNotStern lo
  | k + 1 => checkPow2 lo k && checkPow2 (lo + 2 ^ k) k

private theorem checkPow2_sound : ∀ k lo, lo + 2 ^ k ≤ 2501 → checkPow2 lo k = true →
    ∀ p, lo ≤ p → p < lo + 2 ^ k → ¬ isSternPrime p
  | 0, lo, hbd, h, p, h1, h2 => by
    have hp : p = lo := by norm_num at h2; omega
    subst hp
    exact checkNotStern_sound (by norm_num at hbd; omega) h
  | k + 1, lo, hbd, h, p, h1, h2 => by
    unfold checkPow2 at h
    simp only [Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hmid : p < lo + 2 ^ k
    · exact checkPow2_sound k lo (by omega) h.1 p h1 hmid
    · exact checkPow2_sound k (lo + 2 ^ k) (by omega) h.2 p (by omega) (by omega)

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len + 1 => checkNotStern lo && checkRange (lo + 1) len

private theorem checkRange_sound : ∀ lo len, lo + len ≤ 2501 → checkRange lo len = true →
    ∀ p, lo ≤ p → p < lo + len → ¬ isSternPrime p
  | _, 0, _, _, p, h1, h2 => by omega
  | lo, len + 1, hbd, h, p, h1, h2 => by
    unfold checkRange at h
    simp only [Bool.and_eq_true] at h
    by_cases hp : p = lo
    · subst hp; exact checkNotStern_sound (by omega) h.1
    · exact checkRange_sound (lo + 1) len (by omega) h.2 p (by omega) (by omega)

private theorem no_stern_a : ∀ p, 1494 ≤ p → p < 1494 + 2 ^ 9 → ¬ isSternPrime p :=
  checkPow2_sound 9 1494 (by norm_num) (by decide)

private theorem no_stern_b : ∀ p, 2006 ≤ p → p < 2006 + 2 ^ 8 → ¬ isSternPrime p :=
  checkPow2_sound 8 2006 (by norm_num) (by decide)

private theorem no_stern_c : ∀ p, 2262 ≤ p → p < 2262 + 2 ^ 7 → ¬ isSternPrime p :=
  checkPow2_sound 7 2262 (by norm_num) (by decide)

private theorem no_stern_d : ∀ p, 2390 ≤ p → p < 2390 + 2 ^ 6 → ¬ isSternPrime p :=
  checkPow2_sound 6 2390 (by norm_num) (by decide)

private theorem no_stern_e : ∀ p, 2454 ≤ p → p < 2454 + 47 → ¬ isSternPrime p :=
  checkRange_sound 2454 47 (by norm_num) (by decide)

private theorem no_stern_1494_2500 {p : ℕ} (h1 : 1494 ≤ p) (h2 : p ≤ 2500) : ¬ isSternPrime p := by
  by_cases c1 : p < 2006
  · exact no_stern_a p h1 (by omega)
  by_cases c2 : p < 2262
  · exact no_stern_b p (by omega) (by omega)
  by_cases c3 : p < 2390
  · exact no_stern_c p (by omega) (by omega)
  by_cases c4 : p < 2454
  · exact no_stern_d p (by omega) (by omega)
  · exact no_stern_e p (by omega) (by omega)

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a042978.main := by
  intro h1 h2
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  let M := max 5 (max N1 N2)
  refine (Set.finite_Iio M).subset ?_
  intro p hp
  rw [Set.mem_Iio]
  by_contra hge
  push Not at hge
  have h5 : 5 ≤ p := le_trans (le_max_left _ _) hge
  have hn1 : N1 ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hge
  have hn2 : N2 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hge
  rcases hp with ⟨hpr, hno⟩
  rcases prime_mod_six hpr h5 with hm1 | hm5
  · exact hno (hN1 p hn1 hpr hm1)
  · exact hno (hN2 p hn2 hpr hm5)

end OMA.R_oeis_a042978_R1
