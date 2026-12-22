import OMAReductions.R_oeis_a349500_R1_H2_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H1
-- Credit: @chinwas

/-!
# No odd harmonic number has the form `p^a q r`

Step `H1` of the reduction `oeis-a349500.R1.H2.R1`: if `p, q, r` are distinct odd primes and
`a ≥ 2`, then `n = p^a q r` is not harmonic, that is, `σ(n) ∤ n τ(n)`.

## Method

Write `P` for `p`, `A = σ(P^a) = 1 + P + ⋯ + P^a` and `T = τ(n) = 4(a + 1)`, and suppose
`A (q + 1)(r + 1) ∣ P^a q r T`. Since `A` is prime to `P`, `A ∣ q r T`, and there are three cases.

* Neither `q` nor `r` divides `A`: then `A ∣ T`.
* `q ∣ A` and `r ∤ A` (or the same with `q` and `r` exchanged): then `A = q A₁` with `A₁ ∣ T`, and
  `r + 1 ∣ P^a T`, so `r + 1 = P^i f` with `i ≤ a` and `f ∣ T`.
* `q ∣ A` and `r ∣ A`: then `A = q r A₁` with `A₁ ∣ T`, and `q + 1 = P^i f` with `i ≤ a`, `f ∣ T`.

So once `P` and `a` are known, `q` and `r` come from short lists. The bounds `P ≤ T + 1` and
`P^a < P^3 T^7` (`c0_bounds`, `c1_bounds`, `c2_bounds`) come from two facts:

* `(P - 1) A + 1 = P^(a+1)`, so a power `g` of `P` that divides `q + c` also divides
  `(P - 1) c A₁ - 1` when `A = q A₁` (`cong1`), and divides `(P - 1) A₁ + 1` when `A = q r A₁` and
  `g` divides both `q + 1` and `r + 1` (`cong2`);
* `H = P^a q r T / (A (q + 1)(r + 1))` is less than `T`, and `P^a ∣ (q + 1)(r + 1) H`
  (`quot_facts`); with `r + 1` even and `P` odd this rules out `P^a ∣ r + 1` in the relevant case.

They force `a ≤ 34` (`a_le`). `allok1` to `allok4` then run the 197 pairs `(P, a)` left and about
110 000 candidate pairs `(q, r)` in the kernel (`decide +kernel`); composite candidates are
included, and none gives a divisor.
-/

namespace OrePQR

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

/-! ## Divisibility helpers -/

/-- A divisor of `P^a X` is `P^i f` with `i ≤ a` and `f ∣ X`. -/
theorem dvd_split {P a m X : ℕ} (hP : P.Prime) (h : m ∣ P ^ a * X) :
    ∃ i f, i ≤ a ∧ f ∣ X ∧ m = P ^ i * f := by
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.1 h
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hP).1 hy
  exact ⟨i, z, hi, hz, rfl⟩

/-- If `g ∣ q + c` and `g ∣ m q A₁ + 1`, then `g ∣ m c A₁ - 1`. -/
theorem cong1 {g q c m A1 : ℕ} (hq : g ∣ q + c) (h : g ∣ m * (q * A1) + 1)
    (h1 : 1 ≤ m * c * A1) : g ∣ m * c * A1 - 1 := by
  have e : m * (q * A1) + 1 + (m * c * A1 - 1) = m * A1 * (q + c) := by
    have : m * (q * A1) + m * c * A1 = m * A1 * (q + c) := by ring
    omega
  exact (Nat.dvd_add_right h).1 (by rw [e]; exact Dvd.dvd.mul_left hq _)

/-- If `g ∣ q + 1`, `g ∣ r + 1` and `g ∣ m q r A₁ + 1`, then `g ∣ m A₁ + 1`. -/
theorem cong2 {g q r m A1 : ℕ} (hq : g ∣ q + 1) (hr : g ∣ r + 1)
    (h : g ∣ m * (q * r * A1) + 1) : g ∣ m * A1 + 1 := by
  have e : m * (q * r * A1) + 1 + (m * A1 * (q + 1) + m * A1 * (r + 1)) =
      m * A1 * ((q + 1) * (r + 1)) + (m * A1 + 1) := by ring
  have h1 : g ∣ m * A1 * ((q + 1) * (r + 1)) + (m * A1 + 1) := by
    rw [← e]
    exact dvd_add h (dvd_add (Dvd.dvd.mul_left hq _) (Dvd.dvd.mul_left hr _))
  exact (Nat.dvd_add_right (Dvd.dvd.mul_left (Dvd.dvd.mul_right hq _) _)).1 h1

/-- If `P ∣ q + 1` and `P ∣ (P - 1) q A₁ + 1`, then `P ∣ A₁ + 1`. -/
theorem cong0 {P q A1 : ℕ} (hP : 2 ≤ P) (hA1 : 1 ≤ A1) (hq : P ∣ q + 1)
    (h : P ∣ (P - 1) * (q * A1) + 1) : P ∣ A1 + 1 := by
  have hpos : 1 ≤ (P - 1) * A1 := Nat.mul_pos (by omega) hA1
  have h1 := cong1 (c := 1) hq h (by rw [mul_one]; exact hpos)
  rw [mul_one] at h1
  have e : (P - 1) * A1 - 1 + (A1 + 1) = P * A1 := by
    have e2 : (P - 1) * A1 + A1 = P * A1 := by
      have e3 : P - 1 + 1 = P := by omega
      calc (P - 1) * A1 + A1 = (P - 1 + 1) * A1 := by ring
        _ = P * A1 := by rw [e3]
    omega
  exact (Nat.dvd_add_right h1).1 (by rw [e]; exact Dvd.intro A1 rfl)

/-- With `P^a q r T = A (q + 1)(r + 1) H`: `0 < H < T` and `P^a ∣ (q + 1)(r + 1) H`. -/
theorem quot_facts {P a q r A T : ℕ} (hAP : Nat.Coprime A P) (hAlt : P ^ a < A) (hP0 : 0 < P)
    (hT : 1 ≤ T) (hq : 1 ≤ q) (hr : 1 ≤ r) (h : A * (q + 1) * (r + 1) ∣ P ^ a * q * r * T) :
    ∃ H, 0 < H ∧ H < T ∧ P ^ a ∣ (q + 1) * (r + 1) * H := by
  obtain ⟨H, hH⟩ := h
  have hpos : 0 < P ^ a * q * r * T :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hP0 a) hq) hr) hT
  have h1 : P ^ a * q * r < A * (q + 1) * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hAlt (by omega)) (by omega)
  refine ⟨H, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos H with h0 | h0
    · rw [h0, mul_zero] at hH
      omega
    · exact h0
  · by_contra hc
    have h2 : P ^ a * q * r * T < A * (q + 1) * (r + 1) * T :=
      Nat.mul_lt_mul_of_pos_right h1 (by omega)
    have h3 : A * (q + 1) * (r + 1) * T ≤ A * (q + 1) * (r + 1) * H :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · have h4 : P ^ a ∣ A * ((q + 1) * (r + 1) * H) := by
      rw [show A * ((q + 1) * (r + 1) * H) = A * (q + 1) * (r + 1) * H by ring, ← hH]
      exact Dvd.intro (q * r * T) (by ring)
    exact (Nat.Coprime.pow_left a hAP.symm).dvd_of_dvd_mul_left h4

/-- `A = q A₁` lets `q` cancel. -/
theorem red1 {P a q r A A1 T : ℕ} (hq : 0 < q) (hA : A = q * A1)
    (h : A * (q + 1) * (r + 1) ∣ P ^ a * q * r * T) :
    A1 * (q + 1) * (r + 1) ∣ P ^ a * r * T := by
  have e1 : A * (q + 1) * (r + 1) = q * (A1 * (q + 1) * (r + 1)) := by rw [hA]; ring
  have e2 : P ^ a * q * r * T = q * (P ^ a * r * T) := by ring
  rw [e1, e2] at h
  exact Nat.dvd_of_mul_dvd_mul_left hq h

theorem r1_of_red1 {P a q r A1 T : ℕ} (h : A1 * (q + 1) * (r + 1) ∣ P ^ a * r * T) :
    r + 1 ∣ P ^ a * T := by
  have h1 : r + 1 ∣ r * (P ^ a * T) := by
    rw [show r * (P ^ a * T) = P ^ a * r * T by ring]
    exact (Dvd.intro_left (A1 * (q + 1)) rfl).trans h
  exact (Nat.coprime_self_add_left.2 (Nat.coprime_one_left r)).dvd_of_dvd_mul_left h1

/-- `A = q r A₁` lets `q r` cancel. -/
theorem red2 {P a q r A A1 T : ℕ} (hqr : 0 < q * r) (hA : A = q * r * A1)
    (h : A * (q + 1) * (r + 1) ∣ P ^ a * q * r * T) :
    A1 * (q + 1) * (r + 1) ∣ P ^ a * T := by
  have e1 : A * (q + 1) * (r + 1) = (q * r) * (A1 * (q + 1) * (r + 1)) := by rw [hA]; ring
  have e2 : P ^ a * q * r * T = (q * r) * (P ^ a * T) := by ring
  rw [e1, e2] at h
  exact Nat.dvd_of_mul_dvd_mul_left hqr h

/-! ## The bounds -/

/-- Neither `q` nor `r` divides `A`, so `A ∣ T`. -/
theorem c0_bounds {P a A T : ℕ} (hP3 : 3 ≤ P) (ha : 1 ≤ a) (hT : 1 ≤ T) (hAlt : P ^ a < A)
    (hAT : A ∣ T) : P ≤ T + 1 ∧ P ^ a < P ^ 3 * T ^ 7 := by
  have hA : A ≤ T := Nat.le_of_dvd (by omega) hAT
  have hPP : P ≤ P ^ a := Nat.le_self_pow (by omega) P
  have h1 : T ≤ T ^ 7 := Nat.le_self_pow (by norm_num) T
  have h2 : T ^ 7 ≤ P ^ 3 * T ^ 7 := Nat.le_mul_of_pos_left _ (pow_pos (by omega) 3)
  omega

/-- `q ∣ A` and `r ∤ A`, so `A = q A₁` with `A₁ ∣ T`. -/
theorem c1_bounds {P a q r A A1 T : ℕ} (hP : P.Prime) (hP3 : 3 ≤ P) (hPodd : P % 2 = 1)
    (hr : r.Prime) (hq3 : 3 ≤ q) (hr3 : 3 ≤ r) (hrodd : r % 2 = 1) (ha : 2 ≤ a) (hT : 1 ≤ T)
    (hA1e : (P - 1) * A + 1 = P ^ (a + 1)) (hAP : Nat.Coprime A P) (hAlt : P ^ a < A)
    (hAup : 2 * A < 3 * P ^ a) (hA : A = q * A1) (hA1T : A1 ∣ T)
    (h : A * (q + 1) * (r + 1) ∣ P ^ a * q * r * T) :
    P ≤ T + 1 ∧ P ^ a < P ^ 3 * T ^ 7 := by
  have hA1pos : 1 ≤ A1 := by
    rcases Nat.eq_zero_or_pos A1 with h0 | h0
    · rw [h0, mul_zero] at hA
      omega
    · exact h0
  have hA1le : A1 ≤ T := Nat.le_of_dvd (by omega) hA1T
  have hqA : q ≤ A := by
    rw [hA]
    exact Nat.le_mul_of_pos_right q hA1pos
  have hred := red1 (by omega) hA h
  have hq1 : q + 1 ∣ P ^ a * (r * T) := by
    rw [← mul_assoc]
    exact ((Dvd.intro_left A1 rfl).mul_right (r + 1)).trans hred
  have hr1 := r1_of_red1 hred
  obtain ⟨H, hH0, hHT, hPaH⟩ := quot_facts hAP hAlt (by omega) hT (by omega) (by omega) h
  have hPa1 : P ^ (a + 1) = (P - 1) * (q * A1) + 1 := by rw [← hA, hA1e]
  have hD : 2 ≤ (P - 1) * A1 := le_trans (by omega : 2 ≤ P - 1) (Nat.le_mul_of_pos_right _ hA1pos)
  have hPaq : P ^ a < q * T := by
    have : q * A1 ≤ q * T := Nat.mul_le_mul_left _ hA1le
    omega
  -- `q + 1 = P^i u f` with `u ∣ r` and `f ∣ T`
  obtain ⟨i, w, hi, hw, hqw⟩ := dvd_split hP hq1
  obtain ⟨u, f, hu, hf, rfl⟩ := Nat.dvd_mul.1 hw
  have hfpos : 0 < f := Nat.pos_of_dvd_of_pos hf (by omega)
  have hfT : f ≤ T := Nat.le_of_dvd (by omega) hf
  have hg : P ^ i ∣ (P - 1) * 1 * A1 - 1 :=
    cong1 (by rw [hqw]; exact Dvd.intro _ rfl)
      (by rw [← hPa1]; exact Nat.pow_dvd_pow P (by omega)) (by rw [mul_one]; omega)
  rw [mul_one] at hg
  have hgle : P ^ i ≤ (P - 1) * A1 - 1 := Nat.le_of_dvd (by omega) hg
  have hgT : P ^ i < P * T := by
    have : (P - 1) * A1 ≤ (P - 1) * T := Nat.mul_le_mul_left _ hA1le
    have : (P - 1) * T < P * T := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  refine ⟨?_, ?_⟩
  · -- `P ≤ T + 1`
    by_cases hPq : P ∣ q + 1
    · have h1 := cong0 (by omega) hA1pos hPq (by rw [← hPa1]; exact dvd_pow_self P (by omega))
      have := Nat.le_of_dvd (by omega) h1
      omega
    · have hi0 : i = 0 := by
        by_contra hi0
        exact hPq (by rw [hqw]; exact Dvd.dvd.mul_right (dvd_pow_self P hi0) _)
      rw [hi0, pow_zero, one_mul] at hqw
      rcases (Nat.dvd_prime hr).1 hu with hu1 | hu1
      · -- `q + 1 = f ≤ T`, so `P^2 ≤ P^a < q T < T^2`
        rw [hu1, one_mul] at hqw
        have h3 : P ^ a < T * T := by
          have : q * T < T * T := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          omega
        have h4 : P * P ≤ P ^ a := by
          rw [← sq]
          exact Nat.pow_le_pow_right (by omega) ha
        by_contra hc
        have : T * T ≤ P * P := Nat.mul_le_mul (by omega) (by omega)
        omega
      · -- `q + 1 = r f`
        rw [hu1] at hqw
        by_cases hPH : P ∣ H
        · have := Nat.le_of_dvd hH0 hPH
          omega
        · -- then `P^a ∣ r + 1`, so `r + 1 ≥ 2 P^a`, but `r ≤ q + 1 < (3/2) P^a + 1`
          have hc1 : Nat.Coprime (P ^ a) ((q + 1) * H) :=
            Nat.Coprime.pow_left a (Nat.Coprime.mul_right
              ((Nat.Prime.coprime_iff_not_dvd hP).2 hPq) ((Nat.Prime.coprime_iff_not_dvd hP).2 hPH))
          have h2 : P ^ a ∣ (r + 1) * ((q + 1) * H) := by
            rw [show (r + 1) * ((q + 1) * H) = (q + 1) * (r + 1) * H by ring]
            exact hPaH
          have hPr1 : P ^ a ∣ r + 1 := hc1.dvd_of_dvd_mul_right h2
          have h22 : 2 * P ^ a ∣ r + 1 :=
            Nat.Coprime.mul_dvd_of_dvd_of_dvd
              (Nat.Coprime.pow_right a (Nat.coprime_two_left.2 (Nat.odd_iff.2 hPodd)))
              (by omega) hPr1
          have hr2 : 2 * P ^ a ≤ r + 1 := Nat.le_of_dvd (by omega) h22
          have hrq : r ≤ q + 1 := by
            rw [hqw]
            exact Nat.le_mul_of_pos_right r hfpos
          have h9 : 9 ≤ P ^ a :=
            calc 9 = 3 ^ 2 := by norm_num
              _ ≤ P ^ 2 := Nat.pow_le_pow_left hP3 2
              _ ≤ P ^ a := Nat.pow_le_pow_right (by omega) ha
          omega
  · -- `P^a < P^3 T^7`
    rcases (Nat.dvd_prime hr).1 hu with hu1 | hu1
    · -- `q + 1 = P^i f < P T^2`
      rw [hu1, one_mul] at hqw
      have hqT : q + 1 ≤ P * T * T := by
        rw [hqw]
        exact Nat.mul_le_mul hgT.le hfT
      have h2 : q * T < P * T * T * T := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have h3 : P * T * T * T ≤ P ^ 3 * T ^ 7 :=
        calc P * T * T * T = P * T ^ 3 := by ring
          _ ≤ P ^ 3 * T ^ 7 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) P)
              (Nat.pow_le_pow_right hT (by norm_num))
      omega
    · -- `q + 1 = P^i r f`, and `r + 1 = P^j f'`
      rw [hu1] at hqw
      obtain ⟨j, f', hj, hf', hrw⟩ := dvd_split hP hr1
      have hf'pos : 0 < f' := Nat.pos_of_dvd_of_pos hf' (by omega)
      have hf'T : f' ≤ T := Nat.le_of_dvd (by omega) hf'
      have hc2 : 2 ≤ (P - 1) * (P ^ i * f + 1) * A1 :=
        le_trans (le_trans (by omega : 2 ≤ P - 1) (Nat.le_mul_of_pos_right _ (by omega)))
          (Nat.le_mul_of_pos_right _ hA1pos)
      have hc : 1 ≤ (P - 1) * (P ^ i * f + 1) * A1 := by omega
      have hg' : P ^ j ∣ (P - 1) * (P ^ i * f + 1) * A1 - 1 := by
        refine cong1 ?_ (by rw [← hPa1]; exact Nat.pow_dvd_pow P (by omega)) hc
        have e : q + (P ^ i * f + 1) = P ^ i * f * (r + 1) := by
          have : P ^ i * f * (r + 1) = P ^ i * (r * f) + P ^ i * f := by ring
          omega
        rw [e, hrw]
        exact Dvd.dvd.mul_left (Dvd.intro _ rfl) _
      have hg'le : P ^ j ≤ (P - 1) * (P ^ i * f + 1) * A1 - 1 := Nat.le_of_dvd (by omega) hg'
      have k1 : P ^ i * f + 1 ≤ P * T * T := by
        have h1 : P ^ i * f ≤ (P * T - 1) * T := Nat.mul_le_mul (by omega) hfT
        have h2 : (P * T - 1) * T = P * T * T - T := by rw [Nat.sub_mul, one_mul]
        have h3 : T ≤ P * T * T := Nat.le_mul_of_pos_left T (Nat.mul_pos (by omega) (by omega))
        omega
      have k2 : (P - 1) * (P ^ i * f + 1) * A1 ≤ P * (P * T * T) * T :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le P 1) k1) hA1le
      have k3 : r + 1 ≤ P * (P * T * T) * T * T := by
        rw [hrw]
        exact Nat.mul_le_mul (by omega) hf'T
      have k4 : q + 1 ≤ P * T * (P * (P * T * T) * T * T) * T := by
        rw [hqw]
        have : r * f ≤ P * (P * T * T) * T * T * T := Nat.mul_le_mul (by omega) hfT
        calc P ^ i * (r * f) ≤ (P * T) * (P * (P * T * T) * T * T * T) := Nat.mul_le_mul hgT.le this
          _ = P * T * (P * (P * T * T) * T * T) * T := by ring
      have k5 : P * T * (P * (P * T * T) * T * T) * T * T = P ^ 3 * T ^ 7 := by ring
      have k6 : q * T < (q + 1) * T := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have k7 : (q + 1) * T ≤ P * T * (P * (P * T * T) * T * T) * T * T := Nat.mul_le_mul_right _ k4
      omega

/-- `q r ∣ A` (`A = q r A₁`), on the side where the power of `P` in `r + 1` divides the one in
`q + 1`. -/
theorem c2_side {P a q r A A1 T i1 i2 f1 f2 : ℕ} (hP3 : 3 ≤ P) (hr3 : 3 ≤ r) (hT : 1 ≤ T)
    (hA1e : (P - 1) * A + 1 = P ^ (a + 1)) (hAlt : P ^ a < A) (hA : A = q * r * A1)
    (hA1pos : 1 ≤ A1) (hA1le : A1 ≤ T) (hqw : q + 1 = P ^ i1 * f1) (hrw : r + 1 = P ^ i2 * f2)
    (hi1 : i1 ≤ a) (hi21 : i2 ≤ i1) (hf1 : f1 ≤ T) (hf2 : f2 ≤ T) : P ^ a < P ^ 3 * T ^ 7 := by
  have hPa1 : P ^ (a + 1) = (P - 1) * (q * r * A1) + 1 := by rw [← hA, hA1e]
  have hdP : ∀ k, k ≤ a → P ^ k ∣ (P - 1) * (q * r * A1) + 1 := fun k hk => by
    rw [← hPa1]
    exact Nat.pow_dvd_pow P (by omega)
  have hg2q : P ^ i2 ∣ q + 1 := by
    rw [hqw]
    exact Dvd.dvd.mul_right (Nat.pow_dvd_pow P hi21) _
  have hg2r : P ^ i2 ∣ r + 1 := by
    rw [hrw]
    exact Dvd.intro _ rfl
  have hg2 : P ^ i2 ∣ (P - 1) * A1 + 1 := cong2 hg2q hg2r (hdP i2 (by omega))
  have hg2le : P ^ i2 ≤ P * T := by
    have h1 := Nat.le_of_dvd (by omega) hg2
    have h2 : (P - 1) * A1 ≤ (P - 1) * T := Nat.mul_le_mul_left _ hA1le
    have h3 : (P - 1) * T + T = P * T := by
      have e : P - 1 + 1 = P := by omega
      calc (P - 1) * T + T = (P - 1 + 1) * T := by ring
        _ = P * T := by rw [e]
    omega
  have hr1 : r + 1 ≤ P * T * T := by
    rw [hrw]
    exact Nat.mul_le_mul hg2le hf2
  have hpos : 1 ≤ (P - 1) * 1 * (r * A1) := by
    rw [mul_one]
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hA1pos)
  have hg1 : P ^ i1 ∣ (P - 1) * 1 * (r * A1) - 1 :=
    cong1 (by rw [hqw]; exact Dvd.intro _ rfl)
      (by rw [show q * (r * A1) = q * r * A1 by ring]; exact hdP i1 hi1) hpos
  rw [mul_one] at hg1 hpos
  have hpos2 : 2 ≤ (P - 1) * (r * A1) :=
    le_trans (by omega : 2 ≤ P - 1) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hA1pos))
  have hg1le : P ^ i1 ≤ (P - 1) * (r * A1) - 1 := Nat.le_of_dvd (by omega) hg1
  have k1 : (P - 1) * (r * A1) ≤ P * (P * T * T * T) :=
    Nat.mul_le_mul (Nat.sub_le P 1) (Nat.mul_le_mul (by omega) hA1le)
  have k2 : q + 1 ≤ P * (P * T * T * T) * T := by
    rw [hqw]
    exact Nat.mul_le_mul (by omega) hf1
  have k3 : q * r * A1 ≤ q * r * T := Nat.mul_le_mul_left _ hA1le
  have k4 : q * r < (q + 1) * (r + 1) := Nat.mul_lt_mul'' (by omega) (by omega)
  have k5 : q * r * T < (q + 1) * (r + 1) * T := Nat.mul_lt_mul_of_pos_right k4 (by omega)
  have k6 : (q + 1) * (r + 1) * T ≤ P * (P * T * T * T) * T * (P * T * T) * T :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul k2 hr1)
  have k7 : P * (P * T * T * T) * T * (P * T * T) * T = P ^ 3 * T ^ 7 := by ring
  rw [hA] at hAlt
  omega

/-- `q ∣ A` and `r ∣ A`, so `A = q r A₁` with `A₁ ∣ T`. -/
theorem c2_bounds {P a q r A A1 T : ℕ} (hP : P.Prime) (hP3 : 3 ≤ P) (hPodd : P % 2 = 1)
    (hq3 : 3 ≤ q) (hr3 : 3 ≤ r) (hqodd : q % 2 = 1) (hrodd : r % 2 = 1) (hT : 1 ≤ T)
    (hA1e : (P - 1) * A + 1 = P ^ (a + 1)) (hAP : Nat.Coprime A P) (hAlt : P ^ a < A)
    (hAup : 2 * A < 3 * P ^ a) (hA : A = q * r * A1) (hA1T : A1 ∣ T)
    (h : A * (q + 1) * (r + 1) ∣ P ^ a * q * r * T) :
    P ≤ T + 1 ∧ P ^ a < P ^ 3 * T ^ 7 := by
  have hA1pos : 1 ≤ A1 := by
    rcases Nat.eq_zero_or_pos A1 with h0 | h0
    · rw [h0, mul_zero] at hA
      omega
    · exact h0
  have hA1le : A1 ≤ T := Nat.le_of_dvd (by omega) hA1T
  have hred := red2 (Nat.mul_pos (by omega) (by omega)) hA h
  have hq1 : q + 1 ∣ P ^ a * T := ((Dvd.intro_left A1 rfl).mul_right (r + 1)).trans hred
  have hr1 : r + 1 ∣ P ^ a * T := (Dvd.intro_left (A1 * (q + 1)) rfl).trans hred
  obtain ⟨H, hH0, hHT, hPaH⟩ := quot_facts hAP hAlt (by omega) hT (by omega) (by omega) h
  refine ⟨?_, ?_⟩
  · by_cases hPH : P ∣ H
    · have := Nat.le_of_dvd hH0 hPH
      omega
    · -- then `P^a ∣ (q + 1)(r + 1)`, so `4 P^a ≤ (q + 1)(r + 1) < 2 q r ≤ 2 A < 3 P^a`
      have hc : Nat.Coprime (P ^ a) H :=
        Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hP).2 hPH)
      have h1 : P ^ a ∣ (q + 1) * (r + 1) := hc.dvd_of_dvd_mul_right hPaH
      have h4 : 2 * 2 ∣ (q + 1) * (r + 1) := Nat.mul_dvd_mul (by omega) (by omega)
      have hc4 : Nat.Coprime (2 * 2) (P ^ a) := by
        have h2 : Nat.Coprime 2 P := Nat.coprime_two_left.2 (Nat.odd_iff.2 hPodd)
        exact Nat.Coprime.pow_right a (Nat.Coprime.mul_left h2 h2)
      have h5 : 2 * 2 * P ^ a ∣ (q + 1) * (r + 1) := hc4.mul_dvd_of_dvd_of_dvd h4 h1
      have h6 : 2 * 2 * P ^ a ≤ (q + 1) * (r + 1) := Nat.le_of_dvd (by positivity) h5
      have h7 : (q + 1) * (r + 1) < 2 * (q * r) := by nlinarith
      have h8 : q * r ≤ A := by
        rw [hA]
        exact Nat.le_mul_of_pos_right _ hA1pos
      omega
  · obtain ⟨i1, f1, hi1, hf1, hqw⟩ := dvd_split hP hq1
    obtain ⟨i2, f2, hi2, hf2, hrw⟩ := dvd_split hP hr1
    have hf1T : f1 ≤ T := Nat.le_of_dvd (by omega) hf1
    have hf2T : f2 ≤ T := Nat.le_of_dvd (by omega) hf2
    rcases le_total i2 i1 with h21 | h12
    · exact c2_side hP3 hr3 hT hA1e hAlt hA hA1pos hA1le hqw hrw hi1 h21 hf1T hf2T
    · exact c2_side hP3 hq3 hT hA1e hAlt (by rw [hA]; ring) hA1pos hA1le hrw hqw hi2 h12 hf2T hf1T

/-! ## The exponent is at most `34` -/

theorem pow_big7 : ∀ M, 32 ≤ M → (4 * (M + 4)) ^ 7 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : (4 * (M + 1 + 4)) ^ 7 ≤ 3 * (4 * (M + 4)) ^ 7 := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 32 := ⟨M - 32, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

theorem a_le {P a : ℕ} (hP3 : 3 ≤ P) (h : P ^ a < P ^ 3 * (4 * (a + 1)) ^ 7) : a ≤ 34 := by
  by_contra hc
  obtain ⟨M, rfl⟩ : ∃ M, a = M + 3 := ⟨a - 3, by omega⟩
  rw [pow_add, mul_comm (P ^ M)] at h
  have h1 : P ^ M < (4 * (M + 3 + 1)) ^ 7 := Nat.lt_of_mul_lt_mul_left h
  have h2 : 3 ^ M ≤ P ^ M := Nat.pow_le_pow_left hP3 M
  have h3 := pow_big7 M (by omega)
  rw [show M + 3 + 1 = M + 4 by ring] at h1
  omega

/-! ## The finite check -/

/-- `(q, r)` is not a pair of distinct odd numbers `≥ 3`, or `A (q + 1)(r + 1) ∤ P^a q r T`
(`Pa` stands for `P^a`). -/
def chk (A Pa T q r : ℕ) : Bool :=
  q % 2 == 0 || r % 2 == 0 || q < 3 || r < 3 || q == r ||
    Pa * q * r * T % (A * (q + 1) * (r + 1)) != 0

/-- The two candidates from `M = A / A₁` and `s = P^i f`: `(M, s - 1)`, and `(s - 1, M / (s - 1))`
when `s - 1 ∣ M`. -/
def okE (A Pa T M s : ℕ) : Bool :=
  chk A Pa T M (s - 1) && (M % (s - 1) != 0 || chk A Pa T (s - 1) (M / (s - 1)))

/-- The divisors of `T`. -/
def divs (T : ℕ) : List ℕ := (List.range (T + 1)).filter fun d => d != 0 && T % d == 0

def okM (A Pa T P a M : ℕ) (ds : List ℕ) : Bool :=
  (List.range (a + 1)).all fun i => ds.all fun f => okE A Pa T M (P ^ i * f)

def okA (A Pa T P a : ℕ) (ds : List ℕ) : Bool :=
  T % A != 0 && ds.all fun A1 => A % A1 != 0 || okM A Pa T P a (A / A1) ds

def okPa (P a : ℕ) : Bool := okA (gs P a) (P ^ a) (4 * (a + 1)) P a (divs (4 * (a + 1)))

/-- The pairs `(P, a)` with `lo ≤ a - 2 < hi`: odd `3 ≤ P ≤ T + 1` with `P^a < P^3 T^7`. -/
def allokR (lo hi : ℕ) : Bool :=
  (List.range 33).all fun k =>
    k < lo || hi ≤ k ||
      (List.range (4 * (k + 3) + 2)).all fun P =>
        P < 3 || P % 2 == 0 || P ^ 3 * (4 * (k + 3)) ^ 7 ≤ P ^ (k + 2) || okPa P (k + 2)

/-- The search, run in the kernel in four parts (`2 ≤ a < 10`, `10 ≤ a < 14`, `14 ≤ a < 20`,
`20 ≤ a ≤ 34`). -/
theorem allok1 : allokR 0 8 = true := by decide +kernel

theorem allok2 : allokR 8 12 = true := by decide +kernel

theorem allok3 : allokR 12 18 = true := by decide +kernel

theorem allok4 : allokR 18 33 = true := by decide +kernel

theorem okPa_of_R {lo hi P a : ℕ} (hR : allokR lo hi = true) (hlo : lo + 2 ≤ a) (hhi : a < hi + 2)
    (ha34 : a ≤ 34) (hP3 : 3 ≤ P) (hPodd : P % 2 = 1) (hPT : P ≤ 4 * (a + 1) + 1)
    (hPa : P ^ a < P ^ 3 * (4 * (a + 1)) ^ 7) : okPa P a = true := by
  simp only [allokR, List.all_eq_true, List.mem_range] at hR
  have h2 := hR (a - 2) (by omega)
  rw [show a - 2 + 2 = a by omega, show a - 2 + 3 = a + 1 by omega] at h2
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h2
  rcases h2 with (h2 | h2) | h2
  · omega
  · omega
  · rcases h2 P (by omega) with ((h3 | h3) | h3) | h3
    · omega
    · omega
    · omega
    · exact h3

theorem okPa_of {P a : ℕ} (ha : 2 ≤ a) (ha34 : a ≤ 34) (hP3 : 3 ≤ P) (hPodd : P % 2 = 1)
    (hPT : P ≤ 4 * (a + 1) + 1) (hPa : P ^ a < P ^ 3 * (4 * (a + 1)) ^ 7) : okPa P a = true := by
  rcases (by omega : a < 10 ∨ (10 ≤ a ∧ a < 14) ∨ (14 ≤ a ∧ a < 20) ∨ 20 ≤ a) with h | h | h | h
  · exact okPa_of_R allok1 (by omega) (by omega) ha34 hP3 hPodd hPT hPa
  · exact okPa_of_R allok2 (by omega) (by omega) ha34 hP3 hPodd hPT hPa
  · exact okPa_of_R allok3 (by omega) (by omega) ha34 hP3 hPodd hPT hPa
  · exact okPa_of_R allok4 (by omega) (by omega) ha34 hP3 hPodd hPT hPa

theorem mem_divs {T d : ℕ} (hT : 0 < T) (hd : d ∣ T) (hd0 : 0 < d) : d ∈ divs T := by
  simp only [divs, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq]
  exact ⟨by have := Nat.le_of_dvd hT hd; omega, by omega, Nat.mod_eq_zero_of_dvd hd⟩

theorem okPa_T {P a : ℕ} (h : okPa P a = true) : ¬ gs P a ∣ 4 * (a + 1) := by
  simp only [okPa, okA, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)

theorem okPa_E {P a A1 i f : ℕ} (h : okPa P a = true) (hA1 : 0 < A1) (hA1T : A1 ∣ 4 * (a + 1))
    (hA1A : A1 ∣ gs P a) (hi : i ≤ a) (hf : 0 < f) (hfT : f ∣ 4 * (a + 1)) :
    okE (gs P a) (P ^ a) (4 * (a + 1)) (gs P a / A1) (P ^ i * f) = true := by
  simp only [okPa, okA, okM, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  rcases h.2 A1 (mem_divs (by omega) hA1T hA1) with h1 | h1
  · exact absurd (Nat.mod_eq_zero_of_dvd hA1A) h1
  · exact h1 i (by omega) f (mem_divs (by omega) hfT hf)

theorem chk_sound {A Pa T q r : ℕ} (hq : q % 2 = 1) (hr : r % 2 = 1) (hq3 : 3 ≤ q) (hr3 : 3 ≤ r)
    (hqr : q ≠ r) (hd : A * (q + 1) * (r + 1) ∣ Pa * q * r * T) (hc : chk A Pa T q r = true) :
    False := by
  simp only [chk, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
  rcases hc with ((((hc | hc) | hc) | hc) | hc) | hc
  · omega
  · omega
  · omega
  · omega
  · exact hqr hc
  · exact hc (Nat.mod_eq_zero_of_dvd hd)

/-! ## Assembly -/

theorem core {P q r a : ℕ} (hP : P.Prime) (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (ha : 2 ≤ a) (hPodd : P % 2 = 1) (hqodd : q % 2 = 1) (hrodd : r % 2 = 1)
    (h : gs P a * (q + 1) * (r + 1) ∣ P ^ a * q * r * (4 * (a + 1))) : False := by
  have hP3 : 3 ≤ P := by
    have := hP.two_le
    omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    omega
  have hT : 1 ≤ 4 * (a + 1) := by omega
  have hA1e := gs_geom P (by omega) a
  have hAP := gs_coprime P a
  have hAlt := pow_lt_gs P a (by omega)
  have hAup := gs_lt_three_halves P a hP3
  have hD1 : gs P a ∣ q * r * (4 * (a + 1)) := by
    have h1 : gs P a ∣ P ^ a * (q * r * (4 * (a + 1))) := by
      rw [show P ^ a * (q * r * (4 * (a + 1))) = P ^ a * q * r * (4 * (a + 1)) by ring]
      exact ((dvd_mul_right (gs P a) (q + 1)).mul_right (r + 1)).trans h
    exact (Nat.Coprime.pow_right a hAP).dvd_of_dvd_mul_left h1
  have hswap : gs P a * (r + 1) * (q + 1) ∣ P ^ a * r * q * (4 * (a + 1)) := by
    rw [show gs P a * (r + 1) * (q + 1) = gs P a * (q + 1) * (r + 1) by ring,
      show P ^ a * r * q * (4 * (a + 1)) = P ^ a * q * r * (4 * (a + 1)) by ring]
    exact h
  have fin : P ≤ 4 * (a + 1) + 1 → P ^ a < P ^ 3 * (4 * (a + 1)) ^ 7 → okPa P a = true :=
    fun h1 h2 => okPa_of ha (a_le hP3 h2) hP3 hPodd h1 h2
  by_cases hqA : q ∣ gs P a <;> by_cases hrA : r ∣ gs P a
  · -- `q r ∣ A`
    obtain ⟨A1, hA1⟩ :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hq hr).2 hqr) hqA hrA
    have hA1pos : 0 < A1 := by
      rcases Nat.eq_zero_or_pos A1 with h0 | h0
      · rw [h0, mul_zero] at hA1
        omega
      · exact h0
    have hA1T : A1 ∣ 4 * (a + 1) := by
      rw [hA1] at hD1
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (by omega) (by omega)) hD1
    obtain ⟨hb1, hb2⟩ :=
      c2_bounds hP hP3 hPodd hq3 hr3 hqodd hrodd hT hA1e hAP hAlt hAup hA1 hA1T h
    have hred := red2 (Nat.mul_pos (by omega) (by omega)) hA1 h
    have hq1 : q + 1 ∣ P ^ a * (4 * (a + 1)) :=
      ((Dvd.intro_left A1 rfl).mul_right (r + 1)).trans hred
    obtain ⟨i, f, hi, hf, hqw⟩ := dvd_split hP hq1
    have hE := okPa_E (fin hb1 hb2) hA1pos hA1T (Dvd.intro_left _ hA1.symm) hi
      (Nat.pos_of_dvd_of_pos hf (by omega)) hf
    rw [show gs P a / A1 = q * r by rw [hA1]; exact Nat.mul_div_cancel _ hA1pos, ← hqw] at hE
    simp only [okE, Bool.and_eq_true, Bool.or_eq_true, Nat.add_sub_cancel, bne_iff_ne,
      ne_eq] at hE
    rcases hE.2 with h1 | h1
    · exact h1 (Nat.mul_mod_right q r)
    · rw [Nat.mul_div_cancel_left r (by omega)] at h1
      exact chk_sound hqodd hrodd hq3 hr3 hqr h h1
  · -- `q ∣ A`, `r ∤ A`
    obtain ⟨A1, hA1⟩ := hqA
    have hA1pos : 0 < A1 := by
      rcases Nat.eq_zero_or_pos A1 with h0 | h0
      · rw [h0, mul_zero] at hA1
        omega
      · exact h0
    have hA1T : A1 ∣ 4 * (a + 1) := by
      have hc : Nat.Coprime (gs P a) r := ((Nat.Prime.coprime_iff_not_dvd hr).2 hrA).symm
      have h1 : gs P a ∣ r * (q * (4 * (a + 1))) := by
        rw [show r * (q * (4 * (a + 1))) = q * r * (4 * (a + 1)) by ring]
        exact hD1
      have h2 := hc.dvd_of_dvd_mul_left h1
      rw [hA1] at h2
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) h2
    obtain ⟨hb1, hb2⟩ :=
      c1_bounds hP hP3 hPodd hr hq3 hr3 hrodd ha hT hA1e hAP hAlt hAup hA1 hA1T h
    have hr1 := r1_of_red1 (red1 (by omega) hA1 h)
    obtain ⟨i, f, hi, hf, hrw⟩ := dvd_split hP hr1
    have hE := okPa_E (fin hb1 hb2) hA1pos hA1T (Dvd.intro_left _ hA1.symm) hi
      (Nat.pos_of_dvd_of_pos hf (by omega)) hf
    rw [show gs P a / A1 = q by rw [hA1]; exact Nat.mul_div_cancel _ hA1pos, ← hrw] at hE
    simp only [okE, Bool.and_eq_true, Nat.add_sub_cancel] at hE
    exact chk_sound hqodd hrodd hq3 hr3 hqr h hE.1
  · -- `r ∣ A`, `q ∤ A`
    obtain ⟨A1, hA1⟩ := hrA
    have hA1pos : 0 < A1 := by
      rcases Nat.eq_zero_or_pos A1 with h0 | h0
      · rw [h0, mul_zero] at hA1
        omega
      · exact h0
    have hA1T : A1 ∣ 4 * (a + 1) := by
      have hc : Nat.Coprime (gs P a) q := ((Nat.Prime.coprime_iff_not_dvd hq).2 hqA).symm
      have h1 : gs P a ∣ q * (r * (4 * (a + 1))) := by
        rw [show q * (r * (4 * (a + 1))) = q * r * (4 * (a + 1)) by ring]
        exact hD1
      have h2 := hc.dvd_of_dvd_mul_left h1
      rw [hA1] at h2
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) h2
    obtain ⟨hb1, hb2⟩ :=
      c1_bounds hP hP3 hPodd hq hr3 hq3 hqodd ha hT hA1e hAP hAlt hAup hA1 hA1T hswap
    have hq1 := r1_of_red1 (red1 (by omega) hA1 hswap)
    obtain ⟨i, f, hi, hf, hqw⟩ := dvd_split hP hq1
    have hE := okPa_E (fin hb1 hb2) hA1pos hA1T (Dvd.intro_left _ hA1.symm) hi
      (Nat.pos_of_dvd_of_pos hf (by omega)) hf
    rw [show gs P a / A1 = r by rw [hA1]; exact Nat.mul_div_cancel _ hA1pos, ← hqw] at hE
    simp only [okE, Bool.and_eq_true, Nat.add_sub_cancel] at hE
    exact chk_sound hrodd hqodd hr3 hq3 (Ne.symm hqr) hswap hE.1
  · -- neither: `A ∣ T`
    have hc : Nat.Coprime (gs P a) (q * r) :=
      Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hq).2 hqA).symm
        ((Nat.Prime.coprime_iff_not_dvd hr).2 hrA).symm
    have hAT : gs P a ∣ 4 * (a + 1) := hc.dvd_of_dvd_mul_left hD1
    obtain ⟨hb1, hb2⟩ := c0_bounds hP3 (by omega) hT hAlt hAT
    exact okPa_T (fin hb1 hb2) hAT

/-- `σ(p^a q r) ∣ p^a q r τ(p^a q r)` in the form used above. -/
theorem harmonic_dvd {p q r a : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q * r)) :
    gs p a * (q + 1) * (r + 1) ∣ p ^ a * q * r * (4 * (a + 1)) := by
  have hdvd : σ 1 (p ^ a * q * r) ∣ p ^ a * q * r * σ 0 (p ^ a * q * r) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) q := Nat.Coprime.pow_left a ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).2 hpr))
      ((Nat.coprime_primes hq hr).2 hqr)
  have s1 : ∀ x : ℕ, x.Prime → σ 1 x = x + 1 := fun x hx => by
    have := sigma_one_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have s0 : ∀ x : ℕ, x.Prime → σ 0 x = 2 := fun x hx => by
    have := sigma_zero_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    exact this
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply_prime_pow hp, ← gs_eq_sum, sigma_zero_apply_prime_pow hp, s1 q hq, s1 r hr,
    s0 q hq, s0 r hr] at hdvd
  rw [show 4 * (a + 1) = (a + 1) * 2 * 2 by ring]
  exact hdvd

/-- The step: no odd `p^a q r` (distinct primes, `a ≥ 2`) is harmonic. -/
theorem step_H1 : ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 2 ≤ a →
    Odd (p ^ a * q * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q * r) := by
  intro p q r a hp hq hr hpq hpr hqr ha hodd hn
  have hd := harmonic_dvd hp hq hr hpq hpr hqr hn
  have hpodd : p % 2 = 1 :=
    Nat.odd_iff.1 (hodd.of_dvd_nat ((dvd_pow_self p (by omega)).mul_right q |>.mul_right r))
  have hqodd : q % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat ((Dvd.intro_left _ rfl).mul_right r))
  have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat (Dvd.intro_left _ rfl))
  exact core hp hq hr hqr ha hpodd hqodd hrodd hd

end OrePQR

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1.H1 := OrePQR.step_H1
