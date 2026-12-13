import OMAStatements.S_oeis_a226617
import Mathlib

/-!
Write `N = 3^n - 2^n` (an odd number), let `d` be the totient of `N`, so that `N` divides
`2^d - 1`, say `2^d - 1 = N * q`, and take `k = 2^n * q - 1`. Starting from `1`, the first `n`
iterates are the odd numbers `2^(n-j) * (3^j - 2^j) * q + 1`, the `n`-th iterate is `2^d`, and the
next `d` steps halve it down to `1`. None of the intermediate values is `1`, so the minimal period
is `n + d` and exactly the first `n` elements of the cycle are odd.
-/

open OMA.S_oeis_a226617 in
private lemma oeis_a226617_step_odd {k M A x : ℕ} (hk : k + 1 = 2 * M)
    (hx : x + 2 * M = 2 * A + 1) : T k x + 2 * M = 3 * A + 1 := by
  unfold T
  split_ifs
  · omega
  · omega

open OMA.S_oeis_a226617 in
private lemma oeis_a226617_step_even (k y : ℕ) : T k (2 * y) = y := by
  unfold T
  split_ifs
  · omega
  · omega

open OMA.S_oeis_a226617 in
private lemma oeis_a226617_odd_phase {k M q n : ℕ} (hk : k + 1 = 2 * M)
    (hM : 2 * M = 2 ^ n * q) :
    ∀ j i : ℕ, j + i = n → (T k)^[j] 1 + 2 * M = 2 ^ i * 3 ^ j * q + 1 := by
  intro j
  induction j with
  | zero =>
    intro i hi
    have hi' : i = n := by omega
    subst hi'
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
    linarith
  | succ j ih =>
    intro i hi
    have h := ih (i + 1) (by omega)
    have hA : 2 ^ (i + 1) * 3 ^ j * q = 2 * (2 ^ i * 3 ^ j * q) := by ring
    rw [hA] at h
    have h2 := oeis_a226617_step_odd hk h
    have h3 : 2 ^ i * 3 ^ (j + 1) * q = 3 * (2 ^ i * 3 ^ j * q) := by ring
    rw [Function.iterate_succ_apply', h3]
    exact h2

open OMA.S_oeis_a226617 in
private lemma oeis_a226617_even_phase {k n d : ℕ} (h0 : (T k)^[n] 1 = 2 ^ d) :
    ∀ i e : ℕ, i + e = d → (T k)^[n + i] 1 = 2 ^ e := by
  intro i
  induction i with
  | zero =>
    intro e he
    have he' : e = d := by omega
    subst he'
    exact h0
  | succ i ih =>
    intro e he
    have h := ih (e + 1) (by omega)
    rw [← add_assoc, Function.iterate_succ_apply', h, pow_succ, mul_comm]
    exact oeis_a226617_step_even k (2 ^ e)

open OMA.S_oeis_a226617 in
theorem OMA.solution : type_of% @OMA.S_oeis_a226617.main := by
  intro n hn
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hlt : 2 ^ (n' + 1) < 3 ^ (n' + 1) := Nat.pow_lt_pow_left (by norm_num) (by omega)
  obtain ⟨N, hN⟩ : ∃ N, 3 ^ (n' + 1) = 2 ^ (n' + 1) + N :=
    ⟨3 ^ (n' + 1) - 2 ^ (n' + 1), by omega⟩
  have hNpos : 0 < N := by omega
  have hcop : Nat.Coprime 2 N := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h2N
    have h2 : 2 ∣ 2 ^ (n' + 1) := dvd_pow_self 2 (by omega)
    have h3 : 2 ∣ 3 ^ (n' + 1) := by
      rw [hN]
      exact dvd_add h2 h2N
    have h4 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h3
    omega
  have hdpos : 0 < Nat.totient N := Nat.totient_pos.mpr hNpos
  have hmod : 2 ^ Nat.totient N ≡ 1 [MOD N] := Nat.ModEq.pow_totient hcop
  have hpow1 : 1 ≤ 2 ^ Nat.totient N := Nat.one_le_two_pow
  obtain ⟨q, hq⟩ : N ∣ 2 ^ Nat.totient N - 1 := (Nat.modEq_iff_dvd' hpow1).mp hmod.symm
  generalize Nat.totient N = d at hdpos hmod hpow1 hq
  have h2d : 2 ^ d = N * q + 1 := by omega
  have hd2 : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hdpos
  rw [pow_one] at hd2
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, Nat.mul_zero] at h2d
      omega
    · exact h
  have hMpos : 0 < 2 ^ n' * q := Nat.mul_pos (by positivity) hqpos
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = 2 * (2 ^ n' * q) := ⟨2 * (2 ^ n' * q) - 1, by omega⟩
  have hM : 2 * (2 ^ n' * q) = 2 ^ (n' + 1) * q := by ring
  have hA := oeis_a226617_odd_phase hk hM
  have h0 : (T k)^[n' + 1] 1 = 2 ^ d := by
    have h := hA (n' + 1) 0 (by omega)
    rw [pow_zero, one_mul, hN, add_mul] at h
    omega
  have hB := oeis_a226617_even_phase h0
  have hP : (T k)^[n' + 1 + d] 1 = 1 := by
    have h := hB d 0 (by omega)
    rw [pow_zero] at h
    exact h
  have hne : ∀ j, 0 < j → j < n' + 1 + d → (T k)^[j] 1 ≠ 1 := by
    intro j hj0 hjP hx
    by_cases hjn : j ≤ n' + 1
    · have h1 := hA j (n' + 1 - j) (by omega)
      have h2 : 2 ^ (n' + 1) = 2 ^ (n' + 1 - j) * 2 ^ j := by
        rw [← pow_add]
        congr 1
        omega
      have h3 : 2 ^ j < 3 ^ j := Nat.pow_lt_pow_left (by norm_num) (by omega)
      have h4 : 2 ^ (n' + 1 - j) * 2 ^ j * q < 2 ^ (n' + 1 - j) * 3 ^ j * q :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h3 (by positivity)) hqpos
      rw [hx, hM, h2] at h1
      omega
    · have h1 := hB (j - (n' + 1)) (d - (j - (n' + 1))) (by omega)
      rw [show n' + 1 + (j - (n' + 1)) = j by omega, hx] at h1
      have h2 : 2 ^ 1 ≤ 2 ^ (d - (j - (n' + 1))) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_one] at h2
      omega
  have hper : Function.IsPeriodicPt (T k) (n' + 1 + d) 1 := hP
  have hmp : Function.minimalPeriod (T k) 1 = n' + 1 + d := by
    have hle := Function.IsPeriodicPt.minimalPeriod_le (by omega) hper
    have hpos := Function.IsPeriodicPt.minimalPeriod_pos (by omega) hper
    have hmin : (T k)^[Function.minimalPeriod (T k) 1] 1 = 1 :=
      Function.isPeriodicPt_minimalPeriod (T k) 1
    by_contra hcon
    exact hne _ hpos (lt_of_le_of_ne hle hcon) hmin
  refine ⟨k, Nat.odd_iff.mpr (by omega), ?_, ?_⟩
  · rw [hmp]
    omega
  · rw [hmp]
    have hfilter : (Finset.range (n' + 1 + d)).filter (fun i => Odd ((T k)^[i] 1)) =
        Finset.range (n' + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, hodd⟩
        by_contra hin
        have h1 := hB (i - (n' + 1)) (d - (i - (n' + 1)) - 1 + 1) (by omega)
        rw [show n' + 1 + (i - (n' + 1)) = i by omega, pow_succ] at h1
        rw [h1, Nat.odd_iff] at hodd
        omega
      · intro hi
        refine ⟨by omega, ?_⟩
        have h1 := hA i (n' - i + 1) (by omega)
        have hA2 : 2 ^ (n' - i + 1) * 3 ^ i * q = 2 * (2 ^ (n' - i) * 3 ^ i * q) := by ring
        rw [hA2] at h1
        rw [Nat.odd_iff]
        omega
    rw [hfilter, Finset.card_range]
