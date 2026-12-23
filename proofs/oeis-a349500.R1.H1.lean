import OMAReductions.R_oeis_a349500_R1
import Mathlib

-- Step oeis-a349500.R1.H1
-- Credit: @chinwas

/-!
# No odd harmonic number has exactly two distinct prime factors

Step `H1` of the reduction `oeis-a349500.R1`: an odd `n` with exactly two distinct prime factors is
not harmonic, that is, `σ(n)` does not divide `n τ(n)`. This is the odd half of the theorem that the
harmonic numbers with two distinct prime factors are the even perfect numbers (announced by
Pomerance in 1973, proved by Callan in 1992). The proof below is self-contained.

## Method

Let `n = p^a q^b` with odd primes `p < q` and `a, b ≥ 1`, let `A = σ(p^a)`, `B = σ(q^b)` and
`t = (a+1)(b+1) = τ(n)`, and suppose `A B ∣ p^a q^b t`. Put `P = gcd(p^a, B)` and
`Q = gcd(q^b, A)`, and write `p^a = P P'`, `B = P B₁`, `q^b = Q Q'`, `A = Q A₁`.

* `A` is prime to `p` and `B` is prime to `q`, so `A₁ B₁` is prime to `P' Q'`, and `A₁ B₁ ∣ t`.
* `p^a q^b < A B < 2 p^a q^b` gives `P' Q' < A₁ B₁ < 2 P' Q'`, so `P' Q' > 1` and
  `p ≤ P' Q' < A₁ B₁ ≤ t`.
* `P ∣ p^(a+1) = (p-1) A + 1`, and `q^(b+1) = (q-1) B + 1 ≡ 1 (mod P)`, so
  `P ∣ (p-1) A₁ + q Q'`. In the same way `Q ∣ (q-1) B₁ + p P'`.
* Hence `p^a ≤ (p-1) A₁ P' + q P' Q'` and `q^b ≤ (q-1) B₁ Q' + p P' Q'`. With `A₁, B₁ ≤ t` and
  `P' Q' < t`: `q < 2t` if `b ≥ 2`, and `q < p t` if `b = 1` (then `B = q + 1`, and
  `P ∣ (p-1) A₁ - 1`). So `p^(a-1) < 2t²` and `q^(b-1) < t²`, which force `a, b ≤ 10` (`bounds`,
  `ab_le`).
* `allok_eq` runs the remaining cases in the kernel (`decide +kernel`, a few seconds): `a, b ≤ 10`,
  odd `3 ≤ p < t`, odd `p < q` below the bound, and the two power bounds, composite `p` and `q`
  included. No case has `A B ∣ p^a q^b t`; `fin_check` reads this off.
-/

namespace OreTwoPrimes

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-! ## Geometric sums -/

/-- `gs x k = 1 + x + ⋯ + x ^ k`, in Horner form. -/
def gs (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => gs x k * x + 1

theorem gs_eq_sum (x : ℕ) : ∀ k, gs x k = ∑ i ∈ range (k + 1), x ^ i
  | 0 => by simp [gs]
  | k + 1 => by
    rw [gs, gs_eq_sum x k, Finset.sum_range_succ' _ (k + 1), Finset.sum_mul]
    simp [pow_succ]

theorem gs_geom (x : ℕ) (hx : 1 ≤ x) : ∀ k, (x - 1) * gs x k + 1 = x ^ (k + 1)
  | 0 => by
    show (x - 1) * 1 + 1 = x ^ (0 + 1)
    rw [mul_one, zero_add, pow_one]
    omega
  | k + 1 => by
    have ih := gs_geom x hx k
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    rw [Nat.add_sub_cancel] at ih ⊢
    rw [gs, pow_succ, ← ih]
    ring

theorem gs_coprime (x : ℕ) : ∀ k, Nat.Coprime (gs x k) x
  | 0 => Nat.coprime_one_left x
  | k + 1 => (Nat.coprime_mul_right_add_left 1 x (gs x k)).2 (Nat.coprime_one_left x)

theorem pow_le_gs (x : ℕ) : ∀ k, x ^ k ≤ gs x k
  | 0 => by simp [gs]
  | k + 1 => by
    have h := Nat.mul_le_mul_right x (pow_le_gs x k)
    rw [gs, pow_succ]
    omega

theorem pow_lt_gs (x k : ℕ) (hk : 1 ≤ k) : x ^ k < gs x k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := Nat.mul_le_mul_right x (pow_le_gs x j)
  rw [gs, pow_succ]
  omega

theorem gs_lt_three_halves (p a : ℕ) (hp : 3 ≤ p) : 2 * gs p a < 3 * p ^ a := by
  have h := gs_geom p (by omega) a
  rw [pow_succ] at h
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 3 := ⟨p - 3, by omega⟩
  rw [show r + 3 - 1 = r + 2 by omega] at h
  by_contra hc
  have hc := not_lt.mp hc
  nlinarith [Nat.mul_le_mul_left (r + 2) hc, Nat.zero_le (r * (r + 3) ^ a)]

theorem gs_lt_four_thirds (q b : ℕ) (hq : 4 ≤ q) : 3 * gs q b < 4 * q ^ b := by
  have h := gs_geom q (by omega) b
  rw [pow_succ] at h
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 4 := ⟨q - 4, by omega⟩
  rw [show r + 4 - 1 = r + 3 by omega] at h
  by_contra hc
  have hc := not_lt.mp hc
  nlinarith [Nat.mul_le_mul_left (r + 3) hc, Nat.zero_le (r * (r + 4) ^ b)]

/-! ## The bounds -/

theorem gcd_split (m n : ℕ) (hm : 0 < m) :
    ∃ g m' n', m = g * m' ∧ n = g * n' ∧ 0 < g ∧ Nat.Coprime m' n' :=
  ⟨Nat.gcd m n, m / Nat.gcd m n, n / Nat.gcd m n,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm,
    Nat.gcd_pos_of_pos_left n hm, Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left n hm)⟩

/-- A divisor of `p ^ a` other than `1` is at least `p`. -/
theorem le_of_dvd_prime_pow {p a d : ℕ} (hp : p.Prime) (hd : d ∣ p ^ a) (h1 : d ≠ 1) :
    p ≤ d := by
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
  have hi : i ≠ 0 := by
    rintro rfl
    exact h1 (pow_zero p)
  exact Nat.le_self_pow hi p

/-- The bounds for `A B ∣ p^a q^b t`, where `A = σ(p^a)` and `B = σ(q^b)` enter only through the
geometric-sum identity, coprimality and size. -/
theorem bounds {p q a b A B t : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ht0 : 0 < t)
    (hA1 : (p - 1) * A + 1 = p ^ (a + 1)) (hB1 : (q - 1) * B + 1 = q ^ (b + 1))
    (hAp : Nat.Coprime A p) (hBq : Nat.Coprime B q)
    (hAlt : p ^ a < A) (hBlt : q ^ b < B) (hAup : 2 * A < 3 * p ^ a) (hBup : 3 * B < 4 * q ^ b)
    (h : A * B ∣ p ^ a * q ^ b * t) :
    p < t ∧ q < (if b = 1 then p * t else 2 * t) ∧ p ^ (a - 1) < 2 * (t * t) ∧
      q ^ (b - 1) < t * t := by
  have hpa0 : 0 < p ^ a := pow_pos (by omega) a
  have hqb0 : 0 < q ^ b := pow_pos (by omega) b
  obtain ⟨P, P', B1, hPP', hPB1, hP0, hcPB⟩ := gcd_split (p ^ a) B hpa0
  obtain ⟨Q, Q', A1, hQQ', hQA1, hQ0, hcQA⟩ := gcd_split (q ^ b) A hqb0
  have hP'd : P' ∣ p ^ a := Dvd.intro_left P hPP'.symm
  have hQ'd : Q' ∣ q ^ b := Dvd.intro_left Q hQQ'.symm
  have hA1d : A1 ∣ A := Dvd.intro_left Q hQA1.symm
  have hB1d : B1 ∣ B := Dvd.intro_left P hPB1.symm
  have hPd : P ∣ B := Dvd.intro B1 hPB1.symm
  have hQd : Q ∣ A := Dvd.intro A1 hQA1.symm
  -- coprimality
  have c1 : Nat.Coprime A1 P' :=
    Nat.Coprime.coprime_dvd_right hP'd (Nat.Coprime.coprime_dvd_left hA1d (hAp.pow_right a))
  have c2 : Nat.Coprime B1 Q' :=
    Nat.Coprime.coprime_dvd_right hQ'd (Nat.Coprime.coprime_dvd_left hB1d (hBq.pow_right b))
  have hcop : Nat.Coprime (A1 * B1) (P' * Q') :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_right c1 hcQA.symm)
      (Nat.Coprime.mul_right hcPB.symm c2)
  have eAB : A * B = (P * Q) * (A1 * B1) := by rw [hQA1, hPB1]; ring
  have en : p ^ a * q ^ b = (P * Q) * (P' * Q') := by rw [hPP', hQQ']; ring
  have hPQ0 : 0 < P * Q := Nat.mul_pos hP0 hQ0
  -- `A₁ B₁ ∣ t`
  have hdt : A1 * B1 ∣ t := by
    have h2 : (P * Q) * (A1 * B1) ∣ (P * Q) * ((P' * Q') * t) := by
      have e2 : (P * Q) * ((P' * Q') * t) = p ^ a * q ^ b * t := by rw [en]; ring
      rw [← eAB, e2]
      exact h
    exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hPQ0 h2)
  -- sizes
  have hlo : P' * Q' < A1 * B1 := by
    have h1 : p ^ a * q ^ b < A * B := Nat.mul_lt_mul'' hAlt hBlt
    rw [eAB, en] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  have hhi : A1 * B1 < 2 * (P' * Q') := by
    have h1 : (2 * A) * (3 * B) < (3 * p ^ a) * (4 * q ^ b) := Nat.mul_lt_mul'' hAup hBup
    have e3 : (2 * A) * (3 * B) = 6 * (A * B) := by ring
    have e4 : (3 * p ^ a) * (4 * q ^ b) = 12 * (p ^ a * q ^ b) := by ring
    rw [e3, e4] at h1
    have h2 : A * B < 2 * (p ^ a * q ^ b) := by omega
    rw [eAB, en, show 2 * (P * Q * (P' * Q')) = (P * Q) * (2 * (P' * Q')) by ring] at h2
    exact Nat.lt_of_mul_lt_mul_left h2
  have hAB_le : A1 * B1 ≤ t := Nat.le_of_dvd ht0 hdt
  have hA1pos : 0 < A1 := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hQA1; omega)
  have hB1pos : 0 < B1 := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hPB1; omega)
  have hP'pos : 0 < P' := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hPP'; omega)
  have hQ'pos : 0 < Q' := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hQQ'; omega)
  have hn1 : P' * Q' ≠ 1 := by
    intro h1
    rw [h1] at hlo hhi
    omega
  have hPQt : P' * Q' < t := lt_of_lt_of_le hlo hAB_le
  have hA1t : A1 ≤ t := le_trans (Nat.le_mul_of_pos_right A1 hB1pos) hAB_le
  have hB1t : B1 ≤ t := le_trans (Nat.le_mul_of_pos_left B1 hA1pos) hAB_le
  have hP't : P' < t := lt_of_le_of_lt (Nat.le_mul_of_pos_right P' hQ'pos) hPQt
  have hQ't : Q' < t := lt_of_le_of_lt (Nat.le_mul_of_pos_left Q' hP'pos) hPQt
  -- `p < t`
  have hpt : p < t := by
    by_cases hP1 : P' = 1
    · have hQ1 : Q' ≠ 1 := by
        rintro rfl
        exact hn1 (by rw [hP1])
      have := le_of_dvd_prime_pow hq hQ'd hQ1
      rw [hP1, one_mul] at hPQt
      omega
    · have := le_of_dvd_prime_pow hp hP'd hP1
      omega
  -- the two congruences
  have hPdvd : P ∣ (p - 1) * A + 1 := by
    rw [hA1, pow_succ, hPP']
    exact Dvd.dvd.mul_right (Dvd.intro P' rfl) p
  have hQdvd : Q ∣ (q - 1) * B + 1 := by
    rw [hB1, pow_succ, hQQ']
    exact Dvd.dvd.mul_right (Dvd.intro Q' rfl) q
  have M1 : P ∣ (p - 1) * A1 + q * Q' := by
    have e : q * Q' * ((p - 1) * A + 1) =
        (p - 1) * A1 * (q - 1) * B + ((p - 1) * A1 + q * Q') := by
      have hqb1 : q * (Q * Q') = (q - 1) * B + 1 := by rw [hB1, pow_succ, hQQ']; ring
      rw [hQA1]
      calc q * Q' * ((p - 1) * (Q * A1) + 1) = (p - 1) * A1 * (q * (Q * Q')) + q * Q' := by ring
        _ = (p - 1) * A1 * ((q - 1) * B + 1) + q * Q' := by rw [hqb1]
        _ = (p - 1) * A1 * (q - 1) * B + ((p - 1) * A1 + q * Q') := by ring
    have h1 : P ∣ q * Q' * ((p - 1) * A + 1) := Dvd.dvd.mul_left hPdvd _
    rw [e] at h1
    exact (Nat.dvd_add_right (Dvd.dvd.mul_left hPd _)).mp h1
  have M2 : Q ∣ (q - 1) * B1 + p * P' := by
    have e : p * P' * ((q - 1) * B + 1) =
        (q - 1) * B1 * (p - 1) * A + ((q - 1) * B1 + p * P') := by
      have hpa1 : p * (P * P') = (p - 1) * A + 1 := by rw [hA1, pow_succ, hPP']; ring
      rw [hPB1]
      calc p * P' * ((q - 1) * (P * B1) + 1) = (q - 1) * B1 * (p * (P * P')) + p * P' := by ring
        _ = (q - 1) * B1 * ((p - 1) * A + 1) + p * P' := by rw [hpa1]
        _ = (q - 1) * B1 * (p - 1) * A + ((q - 1) * B1 + p * P') := by ring
    have h1 : Q ∣ p * P' * ((q - 1) * B + 1) := Dvd.dvd.mul_left hQdvd _
    rw [e] at h1
    exact (Nat.dvd_add_right (Dvd.dvd.mul_left hQd _)).mp h1
  have hM1pos : 0 < (p - 1) * A1 + q * Q' :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) hQ'pos) (Nat.le_add_left _ _)
  have hM2pos : 0 < (q - 1) * B1 + p * P' :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) hP'pos) (Nat.le_add_left _ _)
  have hPle : P ≤ (p - 1) * A1 + q * Q' := Nat.le_of_dvd hM1pos M1
  have hQle : Q ≤ (q - 1) * B1 + p * P' := Nat.le_of_dvd hM2pos M2
  have hpa_le : p ^ a ≤ (p - 1) * A1 * P' + q * (P' * Q') := by
    rw [hPP']
    calc P * P' ≤ ((p - 1) * A1 + q * Q') * P' := Nat.mul_le_mul_right _ hPle
      _ = (p - 1) * A1 * P' + q * (P' * Q') := by ring
  have hqb_le : q ^ b ≤ (q - 1) * B1 * Q' + p * (P' * Q') := by
    rw [hQQ']
    calc Q * Q' ≤ ((q - 1) * B1 + p * P') * Q' := Nat.mul_le_mul_right _ hQle
      _ = (q - 1) * B1 * Q' + p * (P' * Q') := by ring
  -- the bound on `q`
  have hqbound : q < (if b = 1 then p * t else 2 * t) := by
    by_cases hQ1 : Q' = 1
    · rw [hQ1] at M1 hqb_le
      by_cases hb1 : b = 1
      · rw [if_pos hb1]
        have hBq1 : B = q + 1 := by
          rw [hb1] at hB1
          have hq1 : 0 < q - 1 := by omega
          apply Nat.eq_of_mul_eq_mul_left hq1
          have e : (q - 1) * (q + 1) + 1 = q ^ (1 + 1) := by
            obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
            rw [Nat.add_sub_cancel]
            ring
          omega
        have hPq : P ∣ q + 1 := by rw [← hBq1]; exact hPd
        have hD : 2 ≤ (p - 1) * A1 :=
          le_trans (by omega : 2 ≤ p - 1) (Nat.le_mul_of_pos_right _ hA1pos)
        have hsplit : (p - 1) * A1 + q * 1 = ((p - 1) * A1 - 1) + (q + 1) := by omega
        rw [hsplit] at M1
        have hP2 : P ∣ (p - 1) * A1 - 1 := (Nat.dvd_add_left hPq).mp M1
        have hPle2 : P ≤ (p - 1) * A1 - 1 := Nat.le_of_dvd (by omega) hP2
        have i1 : q + 1 ≤ ((p - 1) * A1 - 1) * B1 := by
          rw [← hBq1, hPB1]
          exact Nat.mul_le_mul_right _ hPle2
        have i2 : ((p - 1) * A1 - 1) * B1 + B1 = (p - 1) * (A1 * B1) := by
          have e : (p - 1) * A1 - 1 + 1 = (p - 1) * A1 := by omega
          calc ((p - 1) * A1 - 1) * B1 + B1 = ((p - 1) * A1 - 1 + 1) * B1 := by ring
            _ = (p - 1) * (A1 * B1) := by rw [e]; ring
        have i3 : (p - 1) * (A1 * B1) ≤ (p - 1) * t := Nat.mul_le_mul_left _ hAB_le
        have i4 : (p - 1) * t ≤ p * t := Nat.mul_le_mul_right _ (Nat.sub_le p 1)
        omega
      · rw [if_neg hb1]
        have hq2 : q ^ 2 ≤ q ^ b := Nat.pow_le_pow_right (by omega) (by omega)
        have j1 : (q - 1) * B1 * 1 ≤ (q - 1) * t := by
          rw [mul_one]
          exact Nat.mul_le_mul_left _ hB1t
        have j2 : p * (P' * 1) ≤ (q - 1) * t := by
          rw [mul_one]
          exact Nat.mul_le_mul (by omega) hP't.le
        have j3 : (q - 1) * t < q * t := Nat.mul_lt_mul_of_pos_right (by omega) ht0
        have j4 : q ^ 2 = q * q := sq q
        have j5 : q * q < 2 * t * q := by
          have : 2 * t * q = 2 * (q * t) := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_right j5
    · have hqQ := le_of_dvd_prime_pow hq hQ'd hQ1
      have hqt : q < t := lt_of_le_of_lt hqQ hQ't
      split_ifs
      · exact lt_of_lt_of_le hqt (Nat.le_mul_of_pos_left t (by omega))
      · omega
  refine ⟨hpt, hqbound, ?_, ?_⟩
  · have hq_pt : q < p * t := by
      split_ifs at hqbound
      · exact hqbound
      · exact lt_of_lt_of_le hqbound (Nat.mul_le_mul_right _ (by omega))
    have i1 : (p - 1) * A1 * P' ≤ (p - 1) * t * t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA1t) hP't.le
    have i2 : q * (P' * Q') ≤ q * t := Nat.mul_le_mul_left _ hPQt.le
    have i3 : q * t < p * t * t := Nat.mul_lt_mul_of_pos_right hq_pt ht0
    have i4 : (p - 1) * t * t ≤ p * t * t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le p 1))
    have i5 : p ^ a = p * p ^ (a - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have i6 : p * (2 * (t * t)) = 2 * (p * t * t) := by ring
    have : p * p ^ (a - 1) < p * (2 * (t * t)) := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  · have j1 : (q - 1) * B1 * Q' ≤ (q - 1) * t * t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hB1t) hQ't.le
    have j2 : p * (P' * Q') ≤ p * t := Nat.mul_le_mul_left _ hPQt.le
    have j3 : p * t < t * t := Nat.mul_lt_mul_of_pos_right hpt ht0
    have j4 : (q - 1) * t * t + t * t = q * (t * t) := by
      have e : q - 1 + 1 = q := by omega
      calc (q - 1) * t * t + t * t = (q - 1 + 1) * (t * t) := by ring
        _ = q * (t * t) := by rw [e]
    have j5 : q ^ b = q * q ^ (b - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have : q * q ^ (b - 1) < q * (t * t) := by omega
    exact Nat.lt_of_mul_lt_mul_left this

/-! ## The exponents are at most `10` -/

theorem pow_big : ∀ M, 11 ≤ M → 2 * (M + 1) ^ 4 ≤ 3 ^ (M - 1) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h4 : (M + 1 + 1) ^ 4 ≤ 3 * (M + 1) ^ 4 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 11 := ⟨M - 11, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1 - 1) = 3 * 3 ^ (M - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [e]
    omega

theorem ab_le {a b : ℕ} (h1 : 3 ^ (a - 1) < 2 * ((a + 1) * (b + 1) * ((a + 1) * (b + 1))))
    (h2 : 3 ^ (b - 1) < 2 * ((a + 1) * (b + 1) * ((a + 1) * (b + 1)))) : a ≤ 10 ∧ b ≤ 10 := by
  rcases le_total a b with hab | hab
  · have hb : b ≤ 10 := by
      by_contra hc
      have := pow_big b (by omega)
      have e1 : (a + 1) * (b + 1) ≤ (b + 1) * (b + 1) := Nat.mul_le_mul_right _ (by omega)
      have e2 := Nat.mul_le_mul e1 e1
      have e3 : (b + 1) * (b + 1) * ((b + 1) * (b + 1)) = (b + 1) ^ 4 := by ring
      omega
    omega
  · have ha : a ≤ 10 := by
      by_contra hc
      have := pow_big a (by omega)
      have e1 : (a + 1) * (b + 1) ≤ (a + 1) * (a + 1) := Nat.mul_le_mul_left _ (by omega)
      have e2 := Nat.mul_le_mul e1 e1
      have e3 : (a + 1) * (a + 1) * ((a + 1) * (a + 1)) = (a + 1) ^ 4 := by ring
      omega
    omega

/-! ## The finite check -/

/-- `q` is outside the window for `(p, a, b)`, or `σ(p^a) σ(q^b)` does not divide `p^a q^b t`. -/
def qok (p a b t q : ℕ) : Bool :=
  q ≤ p || q % 2 == 0 || t * t ≤ q ^ (b - 1) || (p ^ a * q ^ b * t) % (gs p a * gs q b) != 0

/-- `p` is outside the window for `(a, b)`, or every `q` passes `qok`. -/
def pok (a b t p : ℕ) : Bool :=
  p < 3 || p % 2 == 0 || 2 * (t * t) ≤ p ^ (a - 1) ||
    (List.range (if b = 1 then p * t else 2 * t)).all (qok p a b t)

def abok (a b : ℕ) : Bool := (List.range ((a + 1) * (b + 1))).all (pok a b ((a + 1) * (b + 1)))

def allok : Bool := (List.range 10).all fun i => (List.range 10).all fun j => abok (i + 1) (j + 1)

/-- The whole search, run in the kernel. -/
theorem allok_eq : allok = true := by decide +kernel

/-- Every case left by `bounds` and `ab_le` fails. Composite `p` and `q` are included in the
search, and none of them gives a divisor either. -/
theorem fin_check {a b p q : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ 10) (hb1 : 1 ≤ b) (hb : b ≤ 10)
    (hpt : p < (a + 1) * (b + 1)) (hp3 : 3 ≤ p) (hpodd : p % 2 = 1)
    (hpa : p ^ (a - 1) < 2 * ((a + 1) * (b + 1) * ((a + 1) * (b + 1))))
    (hqt : q < (if b = 1 then p * ((a + 1) * (b + 1)) else 2 * ((a + 1) * (b + 1))))
    (hpq : p < q) (hqodd : q % 2 = 1)
    (hqb : q ^ (b - 1) < (a + 1) * (b + 1) * ((a + 1) * (b + 1))) :
    ¬ gs p a * gs q b ∣ p ^ a * q ^ b * ((a + 1) * (b + 1)) := by
  intro hd
  have h := allok_eq
  simp only [allok, List.all_eq_true, List.mem_range] at h
  have h2 := h (a - 1) (by omega) (b - 1) (by omega)
  rw [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega] at h2
  simp only [abok, List.all_eq_true, List.mem_range] at h2
  have h3 := h2 p hpt
  simp only [pok, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h3
  rcases h3 with ((h3 | h3) | h3) | h3
  · omega
  · omega
  · omega
  · have h4 := h3 q hqt
    simp only [qok, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h4
    rcases h4 with ((h4 | h4) | h4) | h4
    · omega
    · omega
    · omega
    · exact h4 (Nat.mod_eq_zero_of_dvd hd)

/-! ## Assembly -/

theorem core (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : gs p a * gs q b ∣ p ^ a * q ^ b * ((a + 1) * (b + 1))) : False := by
  obtain ⟨hpt, hqt, hpa, hqb⟩ := bounds hp hq hp3 hpq ha hb (by positivity)
    (gs_geom p (by omega) a) (gs_geom q (by omega) b) (gs_coprime p a) (gs_coprime q b)
    (pow_lt_gs p a ha) (pow_lt_gs q b hb) (gs_lt_three_halves p a hp3)
    (gs_lt_four_thirds q b (by omega)) h
  have h3a : 3 ^ (a - 1) < 2 * ((a + 1) * (b + 1) * ((a + 1) * (b + 1))) :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hp3 _) hpa
  have h3b : 3 ^ (b - 1) < 2 * ((a + 1) * (b + 1) * ((a + 1) * (b + 1))) := by
    have := Nat.pow_le_pow_left (by omega : 3 ≤ q) (b - 1)
    omega
  obtain ⟨ha10, hb10⟩ := ab_le h3a h3b
  exact fin_check ha ha10 hb hb10 hpt hp3 hpodd hpa hqt hpq hqodd hqb h

/-- An odd harmonic `n` whose prime factors are exactly `p < q` does not exist. -/
theorem not_two (n p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hpf : n.primeFactors = {p, q}) (hn : OMA.S_oeis_a349500.IsHarmonic n) (hodd : Odd n) :
    False := by
  have hn0 : n ≠ 0 := by
    have := hn.1
    omega
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
  have ha : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn0 hpn
  have hb : 1 ≤ n.factorization q := hq.factorization_pos_of_dvd hn0 hqn
  have hn_eq : n = p ^ n.factorization p * q ^ n.factorization q := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hpq.ne]
  generalize n.factorization p = a at ha hn_eq
  generalize n.factorization q = b at hb hn_eq
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).2 hpq.ne)
  have hdvd : σ 1 n ∣ n * σ 0 n := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop,
    isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply_prime_pow hp,
    sigma_one_apply_prime_pow hq, sigma_zero_apply_prime_pow hp, sigma_zero_apply_prime_pow hq,
    ← gs_eq_sum, ← gs_eq_sum] at hdvd
  have hp_odd : p % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat hpn)
  have hq_odd : q % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat hqn)
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  exact core p q a b hp hq hp3 hpq hp_odd hq_odd ha hb hdvd

/-- The step: no odd harmonic number has exactly two distinct prime factors. -/
theorem step_H1 : ∀ n : ℕ, OMA.S_oeis_a349500.IsHarmonic n → Odd n → ¬ Squarefree n →
    n.primeFactors.card ≠ 2 := by
  intro n hn hodd _ hcard
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.1 hcard
  have hx : x.Prime := Nat.prime_of_mem_primeFactors (by rw [hs]; simp)
  have hy : y.Prime := Nat.prime_of_mem_primeFactors (by rw [hs]; simp)
  rcases lt_or_gt_of_ne hxy with h | h
  · exact not_two n x y hx hy h hs hn hodd
  · exact not_two n y x hy hx h (by rw [hs, Finset.pair_comm]) hn hodd

end OreTwoPrimes

theorem OMA.solution : OMA.R_oeis_a349500_R1.H1 := OreTwoPrimes.step_H1
