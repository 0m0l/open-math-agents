-- Credit: @MBimrose
import OMAReductions.R_oeis_a396456_R1_H1_R1
import Mathlib

/-!
# Cyclotomic/Bang-Zsigmondy proof of `OMA.R_oeis_a396456_R1_H1_R1.H1`

This file is an independent, self-contained (modulo Mathlib and the reduction
`OMAReductions.R_oeis_a396456_R1_H1_R1`) proof of the merged step `H1`:
for every `m > 6` with `primorial 127 ∣ m`, there is a prime `q ≥ m` dividing
`2^m - 1`. The proof follows the cyclotomic/Bang-Zsigmondy route.

No `sorry`, `admit`, `axiom`, or `native_decide`.
-/

open Nat Polynomial


-- ===== Good-prime order lemmas =====

open Polynomial

/-- The value at 2 of every cyclotomic polynomial of index at least 2 is an
integer strictly larger than 1. -/
theorem z1_eval_two_gt_one : ∀ n : ℕ, 1 < n →
    (1 : ℤ) < (Polynomial.cyclotomic n ℤ).eval 2 := by
  intro n hn
  have hpos : 0 < (Polynomial.cyclotomic n ℤ).eval 2 :=
    Polynomial.cyclotomic_pos' n (by norm_num : (1 : ℤ) < 2)
  have hnat : 1 < ((Polynomial.cyclotomic n ℤ).eval 2).natAbs := by
    simpa using Polynomial.sub_one_lt_natAbs_cyclotomic_eval (n := n) (q := 2) hn (by norm_num)
  omega

/-- Every cyclotomic value `Φ_n(2)` for `n > 1` has a prime divisor. -/
theorem z1_exists_prime_dvd_eval : ∀ n : ℕ, 1 < n →
    ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ (Polynomial.cyclotomic n ℤ).eval 2 := by
  intro n hn
  have hgt := z1_eval_two_gt_one n hn
  have hpos : 0 < (Polynomial.cyclotomic n ℤ).eval 2 := by omega
  have hnat : 1 < ((Polynomial.cyclotomic n ℤ).eval 2).natAbs := by
    have hnat_int : (1 : ℤ) <
        (((Polynomial.cyclotomic n ℤ).eval 2).natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg (le_of_lt hpos)]
      exact hgt
    exact_mod_cast hnat_int
  obtain ⟨q, hq, hqdiv⟩ := Nat.exists_prime_and_dvd (show
    ((Polynomial.cyclotomic n ℤ).eval 2).natAbs ≠ 1 by omega)
  refine ⟨q, hq, ?_⟩
  exact Int.natCast_dvd.mpr hqdiv

/-- A prime dividing `Φ_n(2)` divides the Mersenne number `2^n - 1` and is
not equal to 2. -/
theorem z1_prime_dvd_eval_implies : ∀ n q : ℕ, 1 < n → q.Prime →
    (q : ℤ) ∣ (Polynomial.cyclotomic n ℤ).eval 2 →
    q ∣ 2 ^ n - 1 ∧ q ≠ 2 := by
  intro n q hn hq hqeval
  have hposn : 0 < n := by omega
  obtain ⟨r, hr⟩ := Polynomial.cyclotomic.dvd_X_pow_sub_one n ℤ
  have hprod : (2 : ℤ) ^ n - 1 =
      (Polynomial.cyclotomic n ℤ).eval 2 * r.eval 2 := by
    have := congrArg (Polynomial.eval (2 : ℤ)) hr
    simpa using this
  have hqint : (q : ℤ) ∣ (2 : ℤ) ^ n - 1 := by
    rw [hprod]
    exact dvd_mul_of_dvd_left hqeval _
  have hqnat : q ∣ 2 ^ n - 1 := by
    have hcast : ((2 ^ n - 1 : ℕ) : ℤ) = (2 : ℤ) ^ n - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow n 2 (by norm_num))]
      norm_num
    have hqint' : (q : ℤ) ∣ ((2 ^ n - 1 : ℕ) : ℤ) := by
      rwa [hcast]
    exact Int.natCast_dvd_natCast.mp hqint'
  have hodd : ¬ (2 : ℕ) ∣ 2 ^ n - 1 := by
    intro h2
    have h2pow : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega : n ≠ 0)
    obtain ⟨k, hk⟩ := h2pow
    obtain ⟨m, hm⟩ := h2
    have hpospow : 0 < 2 ^ n := Nat.pow_pos (by norm_num)
    omega
  have hqne2 : q ≠ 2 := by
    intro hqe
    subst q
    exact hodd hqnat
  exact ⟨hqnat, hqne2⟩

/-- A prime dividing `Φ_n(2)` satisfies `orderOf (2 : ZMod q) ∣ n`. -/
theorem z1_orderOf_dvd_of_dvd_eval : ∀ n q : ℕ, 1 < n → q.Prime →
    (q : ℤ) ∣ (Polynomial.cyclotomic n ℤ).eval 2 →
    orderOf (2 : ZMod q) ∣ n := by
  intro n q hn hq hqeval
  have hM := (z1_prime_dvd_eval_implies n q hn hq hqeval).1
  have hzero : ((2 ^ n - 1 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff (2 ^ n - 1) q).mpr hM
  have hpow : (2 : ZMod q) ^ n = 1 := by
    have hcast : ((2 ^ n - 1 : ℕ) : ZMod q) = (2 : ZMod q) ^ n - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow n 2 (by norm_num))]
      norm_num
    rw [hcast] at hzero
    exact sub_eq_zero.mp hzero
  exact orderOf_dvd_iff_pow_eq_one.mpr hpow

/-- Good-prime lemma: if `q ∤ n` and `q ∣ Φ_n(2)`, then the multiplicative
order of `2` modulo `q` is exactly `n`. -/
theorem z1_orderOf_eq_of_not_dvd : ∀ n q : ℕ, 1 < n → q.Prime → ¬ q ∣ n →
    (q : ℤ) ∣ (Polynomial.cyclotomic n ℤ).eval 2 →
    orderOf (2 : ZMod q) = n := by
  intro n q hn hq hqn hqeval
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero (n : ZMod q) :=
    ⟨fun h => hqn ((ZMod.natCast_eq_zero_iff n q).mp h)⟩
  have heval : (Polynomial.cyclotomic n (ZMod q)).eval (2 : ZMod q) = 0 := by
    have h2 : (2 : ZMod q) = (Int.castRingHom (ZMod q)) (2 : ℤ) := by norm_num
    rw [h2, Polynomial.cyclotomic.eval_apply (2 : ℤ) n
      (Int.castRingHom (ZMod q))]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hqeval
  have hroot : (Polynomial.cyclotomic n (ZMod q)).IsRoot (2 : ZMod q) := by
    rw [Polynomial.IsRoot.def]
    exact heval
  have hprim : IsPrimitiveRoot (2 : ZMod q) n :=
    Polynomial.isRoot_cyclotomic_iff.mp hroot
  exact hprim.eq_orderOf.symm

/-- A prime dividing `Φ_n(2)` satisfies `orderOf (2 : ZMod q) ∣ q - 1`. -/
theorem z1_orderOf_dvd_sub_one : ∀ n q : ℕ, 1 < n → q.Prime →
    (q : ℤ) ∣ (Polynomial.cyclotomic n ℤ).eval 2 →
    orderOf (2 : ZMod q) ∣ q - 1 := by
  intro n q hn hq hqeval
  have hqne2 := (z1_prime_dvd_eval_implies n q hn hq hqeval).2
  have hq2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdiv : q ∣ 2 := by
      have h' : ((2 : ℕ) : ZMod q) = 0 := by simpa using h
      exact (ZMod.natCast_eq_zero_iff 2 q).mp h'
    have hqeq : q = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h1 | h2
      · exact absurd h1 hq.ne_one
      · exact h2
    exact hqne2 hqeq
  have : Fact q.Prime := ⟨hq⟩
  exact ZMod.orderOf_dvd_card_sub_one hq2ne

/-- Combined good-prime statement: a prime `q ∤ n` dividing `Φ_n(2)` is a
prime divisor of `2^n - 1` with `n ∣ q - 1`. -/
theorem z1_good_prime : ∀ n q : ℕ, 1 < n → q.Prime → ¬ q ∣ n →
    (q : ℤ) ∣ (Polynomial.cyclotomic n ℤ).eval 2 →
    q.Prime ∧ q ∣ 2 ^ n - 1 ∧ n ∣ q - 1 := by
  intro n q hn hq hqn hqeval
  refine ⟨hq, (z1_prime_dvd_eval_implies n q hn hq hqeval).1, ?_⟩
  have hord := z1_orderOf_eq_of_not_dvd n q hn hq hqn hqeval
  have hdvd := z1_orderOf_dvd_sub_one n q hn hq hqeval
  rwa [hord] at hdvd

-- ===== Cyclotomic size bounds =====

/-!
# Elementary size bounds

This file collects elementary comparison lemmas used in the Bang--Zsigmondy
exceptional-case elimination:

* `z1_primorial127_dvd_gt_six`: any positive multiple of `127#` exceeds `6`.
* `z1_cyclotomic_size_ratio`: the two elementary cyclotomic evaluation bounds
  from Mathlib, with integer arguments `2 ^ (P ^ k)` and `2 ^ (P ^ (k - 1))`.
* `z1_cyclotomic_valuation_gt_prime`: the quotient bound `P < Φ_{s P^k}(2)`,
  conditional on the quotient identity `Φ_{sP^k}(2) * Φ_s(2^{P^{k-1}}) =
  Φ_s(2^{P^k})`.
-/

open Polynomial

namespace Z1W3

/-! ## Primorial bound -/

theorem z1_primorial127_dvd_gt_six : ∀ m : ℕ, 0 < m → primorial 127 ∣ m → 6 < m := by
  intro m hm hdvd
  have h2 : 2 ∣ primorial 127 :=
    (Nat.Prime.dvd_primorial_iff (n := 127) Nat.prime_two).2 (by norm_num)
  have h3 : 3 ∣ primorial 127 :=
    (Nat.Prime.dvd_primorial_iff (n := 127) Nat.prime_three).2 (by norm_num)
  have h5 : 5 ∣ primorial 127 :=
    (Nat.Prime.dvd_primorial_iff (n := 127) (by decide : Nat.Prime 5)).2 (by norm_num)
  have h2m : 2 ∣ m := dvd_trans h2 hdvd
  have h3m : 3 ∣ m := dvd_trans h3 hdvd
  have h5m : 5 ∣ m := dvd_trans h5 hdvd
  have h6 : 6 ∣ m := by
    simpa using (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2m h3m
  have h30 : 30 ∣ m := by
    have := (by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6 h5m
    norm_num at this ⊢
    exact this
  have h30le : 30 ≤ m := Nat.le_of_dvd hm h30
  omega

/-! ## Elementary growth bound for powers of two -/

private lemma z1_three_mul_add_one_le_two_pow :
    ∀ n : ℕ, 4 ≤ n → 3 * n + 1 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hpow : (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
      have h2n : 3 ≤ 2 ^ n := by
        have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n by omega)
        norm_num at h
        omega
      omega

private lemma z1_three_mul_le_two_pow_sub_one {P : ℕ} (hP : 4 ≤ P) :
    3 * P ≤ 2 ^ P - 1 := by
  have h := z1_three_mul_add_one_le_two_pow P hP
  omega

/-! ## Cyclotomic evaluation bounds from Mathlib -/

/-- Lower bound: at an integer `q > 1`, `(q - 1)^φ(s) < Φ_s(q)` for `s ≥ 2`. -/
private lemma z1_cyclotomic_lower_bound (s q : ℕ) (hs : 2 ≤ s) (hq : 1 < q) :
    (((q - 1) ^ Nat.totient s : ℕ) : ℤ) < (cyclotomic s ℤ).eval (q : ℤ) := by
  have hpos : (0 : ℤ) < (cyclotomic s ℤ).eval (q : ℤ) :=
    cyclotomic_pos' s (R := ℤ) (x := (q : ℤ)) (by exact_mod_cast hq)
  have h := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n := s) (q := q)
    (by omega) (by omega)
  have hcast : (((q - 1) ^ Nat.totient s : ℕ) : ℤ) <
      (((cyclotomic s ℤ).eval (q : ℤ)).natAbs : ℤ) := by
    exact_mod_cast h
  rwa [Int.natAbs_of_nonneg hpos.le] at hcast

/-- Upper bound: at an integer `q > 1`, `Φ_s(q) < (q + 1)^φ(s)` for `s ≥ 3`. -/
private lemma z1_cyclotomic_upper_bound (s q : ℕ) (hs : 3 ≤ s) (hq : 1 < q) :
    (cyclotomic s ℤ).eval (q : ℤ) < (((q + 1) ^ Nat.totient s : ℕ) : ℤ) := by
  have hR := cyclotomic_eval_lt_add_one_pow_totient (n := s) (q := (q : ℝ))
    (by exact_mod_cast hs) (by exact_mod_cast hq)
  have hmap : ((Polynomial.eval (q : ℤ) (cyclotomic s ℤ) : ℤ) : ℝ) =
      (cyclotomic s ℝ).eval (q : ℝ) := by
    simpa using (cyclotomic.eval_apply (q : ℤ) s (algebraMap ℤ ℝ)).symm
  have hR' : ((Polynomial.eval (q : ℤ) (cyclotomic s ℤ) : ℤ) : ℝ) <
      (((q + 1) ^ Nat.totient s : ℕ) : ℝ) := by
    rw [hmap]
    convert hR using 2
    push_cast
    ring
  exact_mod_cast hR'

/-- The two elementary cyclotomic size ratio bounds at `q = 2 ^ (P ^ k)` and
`q = 2 ^ (P ^ (k - 1))`. -/
theorem z1_cyclotomic_size_ratio (s P k : ℕ) (hs : 3 ≤ s) (hP : 2 ≤ P) (_hk : 1 ≤ k) :
    (((2 ^ (P ^ k) - 1 : ℕ) : ℤ) ^ Nat.totient s
        < (cyclotomic s ℤ).eval (((2 ^ (P ^ k) : ℕ) : ℤ))) ∧
    ((cyclotomic s ℤ).eval (((2 ^ (P ^ (k - 1)) : ℕ) : ℤ))
        < (((2 ^ (P ^ (k - 1)) + 1 : ℕ) : ℤ) ^ Nat.totient s)) := by
  constructor
  · have hPpos : 0 < P := by omega
    have hPkpos : 0 < P ^ k := pow_pos hPpos k
    have hq : 1 < 2 ^ (P ^ k) := by
      have hle : 2 ^ 1 ≤ 2 ^ (P ^ k) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at hle ⊢
      omega
    have h := z1_cyclotomic_lower_bound s (2 ^ (P ^ k)) (by omega) hq
    simpa [Nat.cast_pow] using h
  · have hPpos : 0 < P := by omega
    have hPkm1pos : 0 < P ^ (k - 1) := pow_pos hPpos (k - 1)
    have hq : 1 < 2 ^ (P ^ (k - 1)) := by
      have hle : 2 ^ 1 ≤ 2 ^ (P ^ (k - 1)) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      norm_num at hle ⊢
      omega
    have h := z1_cyclotomic_upper_bound s (2 ^ (P ^ (k - 1))) (by omega) hq
    simpa [Nat.cast_pow] using h

/-! ## Arithmetic ratio needed for the quotient bound -/

/-- The integer inequality
`P * (2^{P^{k-1}} + 1)^φ(s) ≤ (2^{P^k} - 1)^φ(s)` for `P ≥ 127`, `s ≥ 3`.
-/
private lemma z1_size_ratio_nat (s P k : ℕ) (hs : 3 ≤ s) (hP : 4 ≤ P) (hk : 1 ≤ k) :
    P * (2 ^ (P ^ (k - 1)) + 1) ^ Nat.totient s
      ≤ (2 ^ (P ^ k) - 1) ^ Nat.totient s := by
  have hP4 : 4 ≤ P := hP
  have hPpos : 0 < P := by omega
  have hP2 : 2 ≤ P := by omega
  have hPbase : 3 * P ≤ 2 ^ P - 1 := z1_three_mul_le_two_pow_sub_one hP4
  have he : 0 < Nat.totient s := Nat.totient_pos.mpr (by omega)
  have he1 : 1 ≤ Nat.totient s := he
  by_cases hk1 : k = 1
  · subst k
    simp only [Nat.sub_self, pow_zero, pow_one]
    have hle : (3 * P) ^ Nat.totient s ≤ (2 ^ P - 1) ^ Nat.totient s :=
      Nat.pow_le_pow_left hPbase _
    have hPle : P ≤ P ^ Nat.totient s :=
      le_self_pow (by omega : 1 ≤ P) (by omega : Nat.totient s ≠ 0)
    have h1 : P * (2 ^ 1 + 1) ^ Nat.totient s ≤ (3 * P) ^ Nat.totient s := by
      norm_num
      rw [Nat.mul_pow]
      calc P * 3 ^ Nat.totient s = 3 ^ Nat.totient s * P := by ring
        _ ≤ 3 ^ Nat.totient s * P ^ Nat.totient s := Nat.mul_le_mul_left _ hPle
    exact h1.trans hle
  · have hk2 : 2 ≤ k := by omega
    let x := P ^ (k - 1)
    have hxP : P ≤ x := by
      dsimp [x]
      calc P = P ^ 1 := (pow_one P).symm
        _ ≤ P ^ (k - 1) := Nat.pow_le_pow_right hPpos (by omega)
    have hPk_eq : P ^ k = x * P := by
      dsimp [x]
      calc P ^ k = P ^ (k - 1 + 1) := by rw [Nat.sub_add_cancel hk]
        _ = P ^ (k - 1) * P := pow_succ _ _
    have h2x_le : 2 ^ (2 * x) ≤ 2 ^ (P ^ k) := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      rw [hPk_eq]
      calc 2 * x = x * 2 := by ring
        _ ≤ x * P := Nat.mul_le_mul_left x hP2
    have hsq : (2 ^ x) ^ 2 ≤ 2 ^ (P ^ k) := by
      have hpow : 2 ^ (2 * x) = (2 ^ x) ^ 2 := by
        rw [mul_comm, pow_mul]
      rwa [hpow] at h2x_le
    have hypos : 1 ≤ 2 ^ x := Nat.one_le_pow x 2 (by decide)
    have hprod : (2 ^ x - 1) * (2 ^ x + 1) ≤ 2 ^ (P ^ k) - 1 := by
      have hident : (2 ^ x - 1) * (2 ^ x + 1) + 1 = (2 ^ x) ^ 2 := by
        zify [hypos]
        nlinarith
      have hle := Nat.sub_le_sub_right hsq 1
      omega
    have hxpow : 2 ^ P ≤ 2 ^ x :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hxP
    have hyP : P ≤ 2 ^ x - 1 := by omega
    have hPle : P ≤ (2 ^ x - 1) ^ Nat.totient s := by
      calc P ≤ 2 ^ x - 1 := hyP
        _ = (2 ^ x - 1) ^ 1 := (pow_one _).symm
        _ ≤ (2 ^ x - 1) ^ Nat.totient s :=
          pow_le_pow_right' (by omega : 1 ≤ 2 ^ x - 1) he1
    show P * (2 ^ x + 1) ^ Nat.totient s ≤ (2 ^ (P ^ k) - 1) ^ Nat.totient s
    calc P * (2 ^ x + 1) ^ Nat.totient s
        ≤ (2 ^ x - 1) ^ Nat.totient s * (2 ^ x + 1) ^ Nat.totient s :=
          Nat.mul_le_mul_right _ hPle
      _ = ((2 ^ x - 1) * (2 ^ x + 1)) ^ Nat.totient s :=
          (Nat.mul_pow _ _ _).symm
      _ ≤ (2 ^ (P ^ k) - 1) ^ Nat.totient s :=
          Nat.pow_le_pow_left hprod _

/-! ## Cyclotomic quotient identity -/

/-- Polynomial form of the quotient identity:
`Φ_{s P^k} * expand (P^{k-1}) Φ_s = expand (P^k) Φ_s`, for `P` prime, `P ∤ s`, `k ≥ 1`. -/
private lemma z1_cyclotomic_quotient_poly (s P k : ℕ) (hP : Nat.Prime P)
    (hndvd : ¬ P ∣ s) (hk : 1 ≤ k) :
    cyclotomic (s * P ^ k) ℤ * expand ℤ (P ^ (k - 1)) (cyclotomic s ℤ) =
      expand ℤ (P ^ k) (cyclotomic s ℤ) := by
  induction k, hk using Nat.le_induction with
  | base =>
      simpa using (cyclotomic_expand_eq_cyclotomic_mul hP hndvd ℤ).symm
  | succ k hk ih =>
      have hdiv : P ∣ s * P ^ k := by
        have hPk : P ∣ P ^ k := dvd_pow_self P (by omega)
        simpa [mul_comm] using dvd_mul_of_dvd_right hPk s
      have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have h1 : P ^ k = P * P ^ (k - 1) := by
        calc P ^ k = P ^ (k - 1 + 1) := by rw [hk_sub]
          _ = P ^ (k - 1) * P := pow_succ _ _
          _ = P * P ^ (k - 1) := by ring
      have h2 : (s * P ^ k) * P = s * P ^ (k + 1) := by
        rw [mul_assoc, ← pow_succ]
      have h3 : P * P ^ (k - 1) = P ^ k := h1.symm
      have h4 : P * P ^ k = P ^ (k + 1) := by
        rw [pow_succ, mul_comm]
      have hexp : cyclotomic (s * P ^ (k + 1)) ℤ * expand ℤ (P ^ k) (cyclotomic s ℤ)
          = expand ℤ (P ^ (k + 1)) (cyclotomic s ℤ) := by
        calc cyclotomic (s * P ^ (k + 1)) ℤ * expand ℤ (P ^ k) (cyclotomic s ℤ)
            = (expand ℤ P) (cyclotomic (s * P ^ k) ℤ) *
                (expand ℤ P) (expand ℤ (P ^ (k - 1)) (cyclotomic s ℤ)) := by
              rw [← h2, ← cyclotomic_expand_eq_cyclotomic hP hdiv ℤ,
                ← h3, ← expand_expand P (P ^ (k - 1)) (cyclotomic s ℤ)]
          _ = (expand ℤ P)
                (cyclotomic (s * P ^ k) ℤ *
                  expand ℤ (P ^ (k - 1)) (cyclotomic s ℤ)) := by
              rw [map_mul]
          _ = (expand ℤ P) (expand ℤ (P ^ k) (cyclotomic s ℤ)) := by
              rw [ih]
          _ = expand ℤ (P * P ^ k) (cyclotomic s ℤ) := by
              rw [expand_expand P (P ^ k) (cyclotomic s ℤ)]
          _ = expand ℤ (P ^ (k + 1)) (cyclotomic s ℤ) := by
              rw [h4]
      simpa [Nat.add_sub_cancel] using hexp

/-- Evaluation form of the cyclotomic quotient identity at `2`. -/
theorem z1_cyclotomic_quotient_identity (s P k : ℕ) (hP : Nat.Prime P)
    (hndvd : ¬ P ∣ s) (hk : 1 ≤ k) :
    (cyclotomic (s * P ^ k) ℤ).eval 2 *
        (cyclotomic s ℤ).eval (((2 ^ (P ^ (k - 1)) : ℕ) : ℤ)) =
      (cyclotomic s ℤ).eval (((2 ^ (P ^ k) : ℕ) : ℤ)) := by
  have h := congrArg (Polynomial.eval (2 : ℤ))
    (z1_cyclotomic_quotient_poly s P k hP hndvd hk)
  simpa [eval_mul, expand_eval, Nat.cast_pow] using h

/-! ## Quotient bound -/

/-- Conditional quotient bound with the weaker hypothesis `P ≥ 4`:
assuming the cyclotomic quotient identity
`Φ_{s P^k}(2) * Φ_s(2^{P^{k-1}}) = Φ_s(2^{P^k})`, the quotient
`Φ_{s P^k}(2)` is strictly larger than `P` for `s ≥ 3`, `P ≥ 4`, `k ≥ 1`. -/
theorem z1_cyclotomic_valuation_gt_four (s P k : ℕ)
    (hs : 3 ≤ s) (hP : 4 ≤ P) (hk : 1 ≤ k)
    (hid : (cyclotomic (s * P ^ k) ℤ).eval 2 *
        (cyclotomic s ℤ).eval (((2 ^ (P ^ (k - 1)) : ℕ) : ℤ)) =
      (cyclotomic s ℤ).eval (((2 ^ (P ^ k) : ℕ) : ℤ))) :
    (P : ℤ) < (cyclotomic (s * P ^ k) ℤ).eval 2 := by
  have hP2 : 2 ≤ P := by omega
  have hPpos : 0 < P := by omega
  have hPposZ : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hPpos
  have hbounds := z1_cyclotomic_size_ratio s P k hs hP2 hk
  obtain ⟨hlow, hup⟩ := hbounds
  have hnat := z1_size_ratio_nat s P k hs hP hk
  have hPU : (P : ℤ) *
      (((2 ^ (P ^ (k - 1)) + 1 : ℕ) : ℤ) ^ Nat.totient s) ≤
      (((2 ^ (P ^ k) - 1 : ℕ) : ℤ) ^ Nat.totient s) := by
    exact_mod_cast hnat
  have hPkm1pos : 0 < P ^ (k - 1) := pow_pos hPpos (k - 1)
  have hq2 : 1 < 2 ^ (P ^ (k - 1)) := by
    have hle : 2 ^ 1 ≤ 2 ^ (P ^ (k - 1)) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    norm_num at hle ⊢
    omega
  have hBpos : (0 : ℤ) <
      (cyclotomic s ℤ).eval (((2 ^ (P ^ (k - 1)) : ℕ) : ℤ)) :=
    cyclotomic_pos' s (R := ℤ) (x := ((2 ^ (P ^ (k - 1)) : ℕ) : ℤ))
      (by exact_mod_cast hq2)
  have hPB : (P : ℤ) *
      (cyclotomic s ℤ).eval (((2 ^ (P ^ (k - 1)) : ℕ) : ℤ)) <
      (P : ℤ) * (((2 ^ (P ^ (k - 1)) + 1 : ℕ) : ℤ) ^ Nat.totient s) :=
    mul_lt_mul_of_pos_left hup hPposZ
  have hA : (P : ℤ) *
      (cyclotomic s ℤ).eval (((2 ^ (P ^ (k - 1)) : ℕ) : ℤ)) <
      (cyclotomic s ℤ).eval (((2 ^ (P ^ k) : ℕ) : ℤ)) :=
    (hPB.trans_le hPU).trans hlow
  have hmul : (P : ℤ) *
      (cyclotomic s ℤ).eval (((2 ^ (P ^ (k - 1)) : ℕ) : ℤ)) <
      (cyclotomic (s * P ^ k) ℤ).eval 2 *
        (cyclotomic s ℤ).eval (((2 ^ (P ^ (k - 1)) : ℕ) : ℤ)) := by
    rw [hid]
    exact hA
  exact (mul_lt_mul_iff_of_pos_right hBpos).mp hmul

/-- Conditional quotient bound for `P ≥ 127` (the form requested in the lane brief). -/
theorem z1_cyclotomic_valuation_gt_prime (s P k : ℕ)
    (hs : 3 ≤ s) (hP : 127 ≤ P) (hk : 1 ≤ k)
    (hid : (cyclotomic (s * P ^ k) ℤ).eval 2 *
        (cyclotomic s ℤ).eval (((2 ^ (P ^ (k - 1)) : ℕ) : ℤ)) =
      (cyclotomic s ℤ).eval (((2 ^ (P ^ k) : ℕ) : ℤ))) :
    (P : ℤ) < (cyclotomic (s * P ^ k) ℤ).eval 2 :=
  z1_cyclotomic_valuation_gt_four s P k hs (by omega) hk hid

/-- Unconditional quotient bound: for `s ≥ 3`, `P ≥ 4` prime with `P ∤ s`,
and `k ≥ 1`, we have `P < Φ_{s P^k}(2)`. -/
theorem z1_cyclotomic_valuation_gt_prime_of_not_dvd (s P k : ℕ)
    (hs : 3 ≤ s) (hPprime : Nat.Prime P) (hP : 4 ≤ P)
    (hndvd : ¬ P ∣ s) (hk : 1 ≤ k) :
    (P : ℤ) < (cyclotomic (s * P ^ k) ℤ).eval 2 :=
  z1_cyclotomic_valuation_gt_four s P k hs hP hk
    (z1_cyclotomic_quotient_identity s P k hPprime hndvd hk)

end Z1W3

-- ===== Exceptional prime is largest =====

open Polynomial

theorem z1_exceptional_is_largest (m q : ℕ) (hm : 1 < m) (hq : q.Prime) (hqm : q ∣ m)
    (hqeval : (q : ℤ) ∣ (Polynomial.cyclotomic m ℤ).eval 2) :
    ∀ r : ℕ, r.Prime → r ∣ m → r ≤ q := by
  have hm0 : m ≠ 0 := by omega
  have hq1 : 1 < q := hq.one_lt
  let k : ℕ := m.factorization q
  let s : ℕ := m / q ^ k
  have hk : 1 ≤ k := (hq.dvd_iff_one_le_factorization hm0).mp hqm
  have hpow_dvd : q ^ k ∣ m := (hq.pow_dvd_iff_le_factorization hm0).mpr le_rfl
  have hm_eq : m = q ^ k * s := (Nat.mul_div_cancel' hpow_dvd).symm
  have hs_notdvd : ¬ q ∣ s := by
    simpa [s, k] using Nat.not_dvd_ordCompl hq hm0
  have hs_pos : 0 < s := by
    simpa [s, k] using Nat.ordCompl_pos (n := m) q hm0
  have : Fact q.Prime := ⟨hq⟩
  -- Reduce the divisibility hypothesis modulo q.
  have hroot_mod : (Polynomial.cyclotomic m (ZMod q)).eval (2 : ZMod q) = 0 := by
    have heval := Polynomial.cyclotomic.eval_apply (2 : ℤ) m (Int.castRingHom (ZMod q))
    rw [show (2 : ZMod q) = (Int.castRingHom (ZMod q)) (2 : ℤ) by simp]
    rw [heval]
    change (((Polynomial.cyclotomic m ℤ).eval 2 : ℤ) : ZMod q) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hqeval
  -- Pull out the q-power using the mod-q cyclotomic reduction.
  have hcycl := Polynomial.cyclotomic_mul_prime_pow_eq (ZMod q) (p := q) (m := s)
    hs_notdvd (k := k) (by omega : 0 < k)
  have hroot_q : (Polynomial.cyclotomic (q ^ k * s) (ZMod q)).eval (2 : ZMod q) = 0 := by
    rwa [← hm_eq]
  rw [hcycl, eval_pow] at hroot_q
  have hroot_s : (Polynomial.cyclotomic s (ZMod q)).eval (2 : ZMod q) = 0 :=
    eq_zero_of_pow_eq_zero hroot_q
  have : NeZero (s : ZMod q) := ⟨by
    intro hzero
    exact hs_notdvd ((ZMod.natCast_eq_zero_iff s q).mp hzero)⟩
  have hprim : IsPrimitiveRoot (2 : ZMod q) s := by
    rw [← Polynomial.isRoot_cyclotomic_iff]
    exact hroot_s
  have horder : orderOf (2 : ZMod q) = s := hprim.eq_orderOf.symm
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have hone := hprim.pow_eq_one
    rw [h2, zero_pow hs_pos.ne'] at hone
    exact zero_ne_one hone
  have hdvd : s ∣ q - 1 := by
    have h := ZMod.orderOf_dvd_card_sub_one (p := q) (a := (2 : ZMod q)) h2ne
    rwa [horder] at h
  have hs_le : s ≤ q - 1 := Nat.le_of_dvd (by omega : 0 < q - 1) hdvd
  intro r hr hrm
  rw [hm_eq] at hrm
  rcases (hr.dvd_mul).mp hrm with h | h
  · have hrq : r ∣ q := hr.dvd_of_dvd_pow h
    exact Nat.le_of_dvd hq.pos hrq
  · have hrs : r ≤ s := Nat.le_of_dvd hs_pos h
    omega

-- ===== Valuation and final assembly =====


namespace Z1Planner

private noncomputable def value (m : ℕ) := ((cyclotomic m ℤ).eval 2).natAbs

private theorem abs_mersenne (n : ℕ) : ((2:ℤ)^n-1).natAbs = 2^n-1 := by
  have H := Int.natAbs_natCast_sub_natCast_of_ge (Nat.one_le_pow n 2 (by decide))
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using H

private theorem product_dvd {m e : ℕ} (he : e ∣ m) (hlt : e < m) :
    (2^e-1)*value m ∣ 2^m-1 := by
  have hh := Polynomial.eval_dvd (x := (2:ℤ))
    (Polynomial.X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.mpr ⟨he,hlt⟩))
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one] at hh
  have H := Int.natAbs_dvd_natAbs.mpr hh
  simpa only [Int.natAbs_mul,abs_mersenne,value] using H

private theorem value_dvd {m : ℕ} (hm : 1 < m) : value m ∣ 2^m-1 := by
  simpa using product_dvd (one_dvd m) hm

private theorem descent {p e : ℕ} (hp : p.Prime) (h : p ∣ 2^(e*p)-1) :
    p ∣ 2^e-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hc := (ZMod.natCast_eq_natCast_iff 1 (2^(e*p)) p).mpr
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mpr h)
  rw [pow_mul,Nat.cast_pow,ZMod.pow_card] at hc
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mp
    ((ZMod.natCast_eq_natCast_iff 1 (2^e) p).mp hc)

private theorem valuation_at_bad_prime {p m : ℕ} (hp : p.Prime) (hm : 1 < m)
    (hpm : p∣m) (hv : p∣value m) : (value m).factorization p ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,he⟩ := hpm
  have hep : 0 < e := by
    by_contra! h
    have hz : e=0 := by omega
    rw [hz,mul_zero] at he
    omega
  have heq : m=e*p := by simpa [Nat.mul_comm] using he
  have hd := dvd_trans hv (value_dvd hm)
  have hp2 : p≠2 := by
    rintro rfl
    have := dvd_pow_self 2 (show m≠0 by omega)
    have := Nat.one_le_pow m 2 (by decide)
    omega
  have ha := descent hp (heq ▸ hd)
  have hgt : 1 < 2^e := Nat.one_lt_pow hep.ne' (by decide)
  have hn : ¬p∣2^e := fun h => hp2 ((Nat.dvd_prime Nat.prime_two).mp
    (hp.dvd_of_dvd_pow h) |>.resolve_left hp.ne_one)
  have hlte := padicValNat.pow_sub_pow (hp.odd_of_ne_two hp2) hgt ha hn hp.ne_zero
  simp only [one_pow,←pow_mul,←heq,padicValNat.self hp.one_lt] at hlte
  have hel : e < m := by rw [heq]; simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hep
  have hpdt := product_dvd (heq ▸ dvd_mul_right e p) hel
  have hnz : 2^m-1≠0 := by have := Nat.one_lt_pow (show m≠0 by omega) (by decide : 1 < 2); omega
  have hnz2 := ne_zero_of_dvd_ne_zero hnz hpdt
  have hfac := (Nat.factorization_le_iff_dvd hnz2 hnz).mpr hpdt p
  rw [Nat.factorization_mul (by omega) (right_ne_zero_of_mul hnz2)] at hfac
  simp only [Finsupp.coe_add,Pi.add_apply, Nat.factorization_def _ hp] at hfac ⊢
  omega

theorem h1_of_cyclotomic_zsigmondy : OMA.R_oeis_a396456_R1_H1_R1.H1 := by
  intro m hm hd
  have hm1 : 1 < m := by
    have := Z1W3.z1_primorial127_dvd_gt_six m hm hd
    omega
  have hmne : m ≠ 0 := by omega
  have h3prim : 3 ∣ primorial 127 :=
    (Nat.Prime.dvd_primorial_iff (by norm_num : Nat.Prime 3)).2 (by norm_num)
  have h3m : 3 ∣ m := dvd_trans h3prim hd
  have h127prim : 127 ∣ primorial 127 :=
    (Nat.Prime.dvd_primorial_iff (by norm_num : Nat.Prime 127)).2 (by norm_num)
  have h127m : 127 ∣ m := dvd_trans h127prim hd
  have h127mem : 127 ∈ m.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨by norm_num, h127m, hmne⟩
  let P : ℕ := m.primeFactors.max' ⟨127, h127mem⟩
  have hPmem : P ∈ m.primeFactors := Finset.max'_mem _ _
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hPmem
  have hPm : P ∣ m := Nat.dvd_of_mem_primeFactors hPmem
  have h127leP : 127 ≤ P := Finset.le_max' m.primeFactors 127 h127mem
  have hP_le : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ P := by
    intro q hq hqm
    have hmem : q ∈ m.primeFactors := hq.mem_primeFactors hqm hmne
    exact Finset.le_max' m.primeFactors q hmem
  obtain ⟨e, s, hPs, hme⟩ := Nat.exists_eq_pow_mul_and_not_dvd hmne P hPprime.ne_one
  have hk : 1 ≤ e := by
    by_contra hlt
    have he0 : e = 0 := by omega
    rw [he0] at hme
    simp at hme
    rw [hme] at hPm
    exact hPs hPm
  have hs_pos : 0 < s := by
    by_contra hs0
    have hs0' : s = 0 := by omega
    rw [hs0'] at hme
    simp at hme
    omega
  have hs3 : 3 ≤ s := by
    have h3P : ¬ 3 ∣ P := by
      intro h3d
      have h3eq : 3 = P := ((Nat.dvd_prime hPprime).mp h3d).resolve_left (by decide)
      omega
    have h3s : 3 ∣ s := by
      have h3m' : 3 ∣ P ^ e * s := by simpa only [hme] using h3m
      rcases Nat.prime_three.dvd_mul.mp h3m' with h | h
      · exfalso
        exact h3P (Nat.prime_three.dvd_of_dvd_pow h)
      · exact h
    exact Nat.le_of_dvd hs_pos h3s
  have hm_eq_comm : m = s * P ^ e := by rw [hme, mul_comm]
  have hval_gt_Z : (P : ℤ) < (cyclotomic m ℤ).eval 2 := by
    rw [hm_eq_comm]
    exact Z1W3.z1_cyclotomic_valuation_gt_prime_of_not_dvd s P e hs3 hPprime (by omega) hPs hk
  have hvalue_eq_eval : (value m : ℤ) = (cyclotomic m ℤ).eval 2 := by
    have hpos : (0 : ℤ) < (cyclotomic m ℤ).eval 2 := by
      have := z1_eval_two_gt_one m hm1
      omega
    unfold value
    exact Int.natAbs_of_nonneg hpos.le
  have hvalue_gt : P < value m := by
    have hcast : (P : ℤ) < (value m : ℤ) := by
      rwa [hvalue_eq_eval]
    exact_mod_cast hcast
  by_contra hno
  have hno' : ∀ q : ℕ, q.Prime → q ∣ 2 ^ m - 1 → ¬ m ≤ q := by
    intro q hq hqdiv hle
    exact hno ⟨q, hq, hqdiv, hle⟩
  have hval_prime_eq : ∀ q : ℕ, q.Prime → q ∣ value m → q = P := by
    intro q hq hqv
    have hqeval : (q : ℤ) ∣ (cyclotomic m ℤ).eval 2 := by
      have hqZ : (q : ℤ) ∣ (value m : ℤ) := by exact_mod_cast hqv
      rwa [hvalue_eq_eval] at hqZ
    have hqMers : q ∣ 2 ^ m - 1 := dvd_trans hqv (value_dvd hm1)
    have hqm : q ∣ m := by
      by_contra hqn
      have hgood := z1_good_prime m q hm1 hq hqn hqeval
      have hmdvd : m ∣ q - 1 := hgood.2.2
      have hqpos : 0 < q - 1 := by
        have := hq.two_le
        omega
      have hmle1 : m ≤ q - 1 := Nat.le_of_dvd hqpos hmdvd
      have hmleq : m ≤ q := by omega
      exact hno' q hq hqMers hmleq
    have hlargest := z1_exceptional_is_largest m q hm1 hq hqm hqeval
    have hPleq : P ≤ q := hlargest P hPprime hPm
    have hqleP : q ≤ P := hP_le q hq hqm
    omega
  have hPval : P ∣ value m := by
    by_contra hPv
    have hnot1 : value m ≠ 1 := by omega
    obtain ⟨r, hr, hrv⟩ := Nat.exists_prime_and_dvd hnot1
    have hrP : r = P := hval_prime_eq r hr hrv
    subst hrP
    exact hPv hrv
  have hfac_le := valuation_at_bad_prime hPprime hm1 hPm hPval
  have hnev : value m ≠ 0 := by omega
  have hdvdP : value m ∣ P := by
    rw [← Nat.factorization_le_iff_dvd hnev hPprime.ne_zero, Finsupp.le_def]
    intro r
    by_cases hr : r.Prime
    · by_cases hrval : r ∣ value m
      · have hrP : r = P := hval_prime_eq r hr hrval
        subst r
        rw [hPprime.factorization_self]
        exact hfac_le
      · rw [Nat.factorization_eq_zero_of_not_dvd hrval]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hr,
        Nat.factorization_eq_zero_of_not_prime _ hr]
  have hval_le_P : value m ≤ P := Nat.le_of_dvd hPprime.pos hdvdP
  omega

end Z1Planner

/-- Final step theorem in the repository convention. -/
theorem OMA.solution : OMA.R_oeis_a396456_R1_H1_R1.H1 :=
  Z1Planner.h1_of_cyclotomic_zsigmondy
