import OMAReductions.R_oeis_a113604_R1_H2_R1
import Mathlib.Data.Nat.Prime.Basic

open OMA.S_oeis_a113604

private lemma vanishes_f (n : ℕ) (h : vanishes n) : vanishes (f n) := by
  intro k
  simpa [Function.iterate_succ_apply] using h (k + 1)

private def digitSumFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, k, acc =>
    if k == 0 then acc
    else digitSumFuel fuel (k / 10) (acc + k % 10)

private lemma digitSumFuel_eq (fuel k acc : ℕ) (hbound : k < 10 ^ fuel) :
    digitSumFuel fuel k acc = (Nat.digits 10 k).sum + acc := by
  induction fuel generalizing k acc with
  | zero =>
    simp only [Nat.pow_zero] at hbound
    have hk : k = 0 := by omega
    subst hk
    simp [digitSumFuel]
  | succ fuel ih =>
    simp only [digitSumFuel]
    by_cases hk : k = 0
    · subst hk; simp
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hdiv_lt : k / 10 < 10 ^ fuel := by
        rw [Nat.pow_succ] at hbound
        exact Nat.div_lt_of_lt_mul (by omega)
      simp only [beq_iff_eq, hk, ↓reduceIte]
      rw [ih (k / 10) (acc + k % 10) hdiv_lt]
      rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) hkpos]
      simp only [List.sum_cons]
      omega

private def hasNoOddDiv (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else if n % d == 0 then false
    else hasNoOddDiv n (d + 2) fuel

private lemma hasNoOddDiv_sound (n : ℕ) (hodd_n : n % 2 = 1) :
    ∀ (fuel d : ℕ), d % 2 = 1 →
      hasNoOddDiv n d fuel = true →
      ∀ m : ℕ, d ≤ m → m * m ≤ n → ¬ m ∣ n
  | 0, _, _, h, _, _, _, _ => by simp [hasNoOddDiv] at h
  | fuel + 1, d, hodd_d, h, m, hdm, hmsq, hdvd => by
    unfold hasNoOddDiv at h
    split at h
    · next hlt =>
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · split at h
      · contradiction
      · next hnd =>
        simp only [beq_iff_eq] at hnd
        by_cases hm : m = d
        · subst hm
          have : n % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
          exact hnd this
        · have hodd_m : m % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
            · exfalso
              have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero h0
              have h2n : 2 ∣ n := dvd_trans h2m hdvd
              have : n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2n
              omega
            · exact h1
          have hdm2 : d + 2 ≤ m := by omega
          exact hasNoOddDiv_sound n hodd_n fuel (d + 2) (by omega) h m hdm2 hmsq hdvd

private def isPrimeBool (divFuel n : ℕ) : Bool :=
  (n == 2) || (decide (3 ≤ n) && (n % 2 == 1) && hasNoOddDiv n 3 divFuel)

private lemma isPrimeBool_sound {divFuel n : ℕ} (h : isPrimeBool divFuel n = true) : n.Prime := by
  unfold isPrimeBool at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨hge3, hodd_n⟩, hnd⟩
  · exact Nat.prime_two
  · rw [Nat.prime_def_lt']
    refine ⟨by omega, fun m hm2 hmlt hdvd => ?_⟩
    by_cases hmsq : m * m ≤ n
    · by_cases hm2eq : m = 2
      · subst hm2eq
        have : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
        omega
      · exact hasNoOddDiv_sound n hodd_n divFuel 3 (by decide) hnd m (by omega) hmsq hdvd
    · have hq_dvd : n / m ∣ n := Nat.div_dvd_of_dvd hdvd
      have hq_ge2 : 2 ≤ n / m := by
        have hmul : m * (n / m) = n := Nat.mul_div_cancel' hdvd
        by_contra hlt2
        have hqle1 : n / m ≤ 1 := by omega
        have : n ≤ m := by
          calc n = m * (n / m) := hmul.symm
            _ ≤ m * 1 := Nat.mul_le_mul_left m hqle1
            _ = m := Nat.mul_one m
        omega
      have hq_sq : (n / m) * (n / m) ≤ n := by
        have hmul : m * (n / m) = n := Nat.mul_div_cancel' hdvd
        have hqm : n / m ≤ m := by
          by_contra hgt
          have : m * m ≤ m * (n / m) := Nat.mul_le_mul_left m (by omega)
          omega
        calc (n / m) * (n / m) ≤ m * (n / m) := Nat.mul_le_mul_right _ hqm
          _ = n := hmul
      by_cases hq2 : n / m = 2
      · rw [hq2] at hq_dvd
        have : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
        omega
      · exact hasNoOddDiv_sound n hodd_n divFuel 3 (by decide) hnd (n / m) (by omega) hq_sq hq_dvd

private def hitPrime (digitFuel divFuel : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, n =>
    if isPrimeBool divFuel n then true
    else if n < 10 ^ digitFuel then
      hitPrime digitFuel divFuel fuel (n + digitSumFuel digitFuel n 0)
    else false

private lemma hitPrime_sound (digitFuel divFuel : ℕ) :
    ∀ (fuel n : ℕ), hitPrime digitFuel divFuel fuel n = true → ¬ vanishes n
  | 0, _, h => by simp [hitPrime] at h
  | fuel + 1, n, h => by
    unfold hitPrime at h
    split at h
    · next hp =>
      intro hv
      exact hv 0 (isPrimeBool_sound hp)
    · split at h
      · next hbound =>
        have hstep : n + digitSumFuel digitFuel n 0 = f n := by
          rw [digitSumFuel_eq digitFuel n 0 hbound]
          simp [f]
        rw [hstep] at h
        intro hv
        exact hitPrime_sound digitFuel divFuel fuel (f n) h (vanishes_f n hv)
      · contradiction

private def checkRange (digitFuel divFuel fuel lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    let n := lo + len
    ((n % 3 == 0) || hitPrime digitFuel divFuel fuel n) &&
      checkRange digitFuel divFuel fuel lo len

private lemma checkRange_sound (digitFuel divFuel fuel lo : ℕ) :
    ∀ (len : ℕ), checkRange digitFuel divFuel fuel lo len = true →
      ∀ n : ℕ, lo ≤ n → n < lo + len → vanishes n → 3 ∣ n
  | 0, _, n, hlo, hhi, _ => by omega
  | len + 1, h, n, hlo, hhi, hv => by
    simp only [checkRange, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨hcur, hrest⟩
    by_cases hlast : n = lo + len
    · subst hlast
      rcases hcur with hmod | hhit
      · exact Nat.dvd_of_mod_eq_zero hmod
      · exact False.elim (hitPrime_sound digitFuel divFuel fuel (lo + len) hhit hv)
    · exact checkRange_sound digitFuel divFuel fuel lo len hrest n hlo (by omega) hv

private lemma range_201_400 : checkRange 5 30 20 201 200 = true := by decide
private lemma range_401_600 : checkRange 5 30 20 401 200 = true := by decide
private lemma range_601_800 : checkRange 5 30 20 601 200 = true := by decide
private lemma range_801_1000 : checkRange 5 30 20 801 200 = true := by decide

theorem OMA.solution : OMA.R_oeis_a113604_R1_H2_R1.H2 := by
  intro n hgt hle hv
  by_cases h1 : n < 401
  · exact checkRange_sound 5 30 20 201 200 range_201_400 n (by omega) h1 hv
  · by_cases h2 : n < 601
    · exact checkRange_sound 5 30 20 401 200 range_401_600 n (by omega) h2 hv
    · by_cases h3 : n < 801
      · exact checkRange_sound 5 30 20 601 200 range_601_800 n (by omega) h3 hv
      · exact checkRange_sound 5 30 20 801 200 range_801_1000 n (by omega) (by omega) hv
