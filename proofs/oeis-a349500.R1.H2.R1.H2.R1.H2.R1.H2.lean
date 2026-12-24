import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a349500.R1.H2.R1.H2.R1.H2.R1
-- Credit: @solomoncyj
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.lean (via LTS Wiki)

/-!
# No odd harmonic number has the form `p^a q^b r` with `a, b ≥ 4`

Unified self-contained proof of `OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1.H2`:
if `p, q, r` are distinct odd primes and `a, b ≥ 4`, then `n = p^a q^b r` is not harmonic.

We adapt the geometric-sum helpers and the integer identity `core` from `OreTail`
(by `@chinwas`, credited above), combine them with a case split comparing `p, q, r` against
`T = 2 (a + 1)(b + 1)`:
* `p, q, r > T` and `p, q > T > r` and `p < T < q` with `r < q` (and symmetric) are eliminated
  purely algebraically for all `a, b ≥ 4`.
* `p < T < q < r` (and symmetric) forces `q < 2 (p - 1) T` and either `r ∣ B` (`4 ≤ b ≤ 9`,
  `4 ≤ a ≤ 28`, `A / gcd(A, T) = q^α` for `2 ≤ α ≤ b`) or `r ∣ A` (`b ∈ {4, 6}`, `p ≡ 1 mod (b+1)`,
  `q` uniquely determined mod `p^k > 2 p T` by Hensel uniqueness).
* `p, q < T` (WLOG `p^(a+1) < q^(b+1)`) forces `a + b ≤ 78` and finite divisibility checks.
-/

namespace OreH2Unified

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-! ## Section 1: Geometric sums and divisibility helpers -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.lean (via LTS Wiki)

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

theorem gs_ge_two (x : ℕ) : ∀ k, 1 ≤ k → x ^ k + x ^ (k - 1) ≤ gs x k
  | 0, hk => by omega
  | 1, _ => by simp [gs]
  | k + 2, _ => by
    have ih := gs_ge_two x (k + 1) (by omega)
    have hmul := Nat.mul_le_mul_right x ih
    rw [gs]
    have h1 : (x ^ (k + 1) + x ^ (k + 1 - 1)) * x = x ^ (k + 2) + x ^ (k + 1) := by
      simp [pow_succ]; ring
    rw [show k + 2 - 1 = k + 1 by omega]
    omega

theorem gs_mul_gt (x k : ℕ) (hx : 1 ≤ x) (hk : 2 ≤ k) : (x + 1) * x ^ k < x * gs x k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h1 := gs_ge_two x (j + 1) (by omega)
  have h2 : x ^ (j + 2) + x ^ (j + 1) + 1 ≤ gs x (j + 2) := by
    have hmul := Nat.mul_le_mul_right x h1
    rw [gs]
    have e : (x ^ (j + 1) + x ^ (j + 1 - 1)) * x = x ^ (j + 2) + x ^ (j + 1) := by
      simp [pow_succ]; ring
    omega
  have h3 := Nat.mul_le_mul_left x h2
  have e1 : x * (x ^ (j + 2) + x ^ (j + 1) + 1) = (x + 1) * x ^ (j + 2) + x := by
    rw [pow_succ']; ring
  omega

theorem gs_lt_three_halves (p a : ℕ) (hp : 3 ≤ p) : 2 * gs p a < 3 * p ^ a := by
  have h := gs_geom p (by omega) a
  rw [pow_succ] at h
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 3 := ⟨p - 3, by omega⟩
  rw [show r + 3 - 1 = r + 2 by omega] at h
  by_contra hc
  have hc := not_lt.mp hc
  nlinarith [Nat.mul_le_mul_left (r + 2) hc, Nat.zero_le (r * (r + 3) ^ a)]

theorem cong1 {g q c m A1 : ℕ} (hq : g ∣ q + c) (h : g ∣ m * (q * A1) + 1)
    (h1 : 1 ≤ m * c * A1) : g ∣ m * c * A1 - 1 := by
  have e : m * (q * A1) + 1 + (m * c * A1 - 1) = m * A1 * (q + c) := by
    have : m * (q * A1) + m * c * A1 = m * A1 * (q + c) := by ring
    omega
  exact (Nat.dvd_add_right h).1 (by rw [e]; exact Dvd.dvd.mul_left hq _)

theorem sq_le {D r s : ℕ} (hs : 2 ≤ s) (h1 : D ∣ r + 1) (h2 : D ∣ s - 1) : D * D ≤ r * s + 1 := by
  obtain ⟨c, hc⟩ := h1
  obtain ⟨k, hk⟩ := h2
  have hs' : s = D * k + 1 := by omega
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp at hc
    · exact h
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · omega
    · exact h
  have e : r * s + 1 + D * k = D * (D * c * k + c) := by
    calc r * s + 1 + D * k = (r + 1) * (D * k + 1) := by rw [hs']; ring
      _ = D * c * (D * k + 1) := by rw [hc]
      _ = D * (D * c * k + c) := by ring
  have h3 : D + k ≤ D * c * k + c := by
    have h4 : D * k * 1 ≤ D * k * c := Nat.mul_le_mul_left (D * k) hc1
    nlinarith
  have h5 : D * (D + k) ≤ D * (D * c * k + c) := Nat.mul_le_mul_left D h3
  nlinarith

theorem sq_le_even {D r s : ℕ} (hDodd : D % 2 = 1) (hrodd : r % 2 = 1) (hs : 2 ≤ s)
    (h1 : D ∣ r + 1) (h2 : D ∣ s - 1) (hrpos : 1 ≤ r) : 2 * (D * D) < r * s + 1 := by
  rcases Nat.eq_or_lt_of_le (show 1 ≤ D by omega) with rfl | hD2
  · nlinarith
  obtain ⟨c, hc⟩ := h1
  obtain ⟨k, hk⟩ := h2
  have hs' : s = D * k + 1 := by omega
  have hc2 : 2 ≤ c := by
    have hev : (r + 1) % 2 = 0 := by omega
    rw [hc, Nat.mul_mod, hDodd, one_mul, Nat.mod_mod] at hev
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp at hc
    · omega
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · omega
    · exact h
  have hr1 : 2 * D - 1 ≤ r := by
    have : D * 2 ≤ D * c := Nat.mul_le_mul_left D hc2
    omega
  have hs1 : D + 1 ≤ s := by
    have : D * 1 ≤ D * k := Nat.mul_le_mul_left D hk1
    omega
  have hmul : (2 * D - 1) * (D + 1) ≤ r * s := Nat.mul_le_mul hr1 hs1
  have hcalc : 2 * (D * D) + D = (2 * D - 1) * (D + 1) + 1 := by
    zify [show 1 ≤ 2 * D by omega]; ring
  omega

theorem core {p q r H T A B P Q : ℤ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 0 < r) (hH : 0 < H)
    (hT : 0 < T) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (zA : (p - 1) * A + 1 = P * p)
    (zB : (q - 1) * B + 1 = Q * q) (zN : P * Q * r * T = A * B * (r + 1) * H)
    (hXY : P * p < Q * q) (hr2 : ∃ m, r + 1 = 2 * m) (hodd : ∀ k, P * p * (Q * q) ≠ 2 * k) :
    P < 2 * q * (r + 1) * H ∧ (P < 2 * q * H ∨ r + 1 < (p - 1) * (q - 1) * T) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr1 : 0 < r + 1 := by linarith
  have hX : 0 < P * p := mul_pos (by linarith) hp0
  have hY : 0 < Q * q := mul_pos (by linarith) hq0
  have hpq1 : 0 < (p - 1) * (q - 1) * T := mul_pos (mul_pos (by linarith) (by linarith)) hT
  have hK : 0 < p * q * (r + 1) * H := mul_pos (mul_pos (mul_pos hp0 hq0) hr1) hH
  have iden : P * p * (Q * q) * (p * q * (r + 1) * H - (p - 1) * (q - 1) * r * T) =
      p * q * (r + 1) * H * (P * p + Q * q - 1) := by
    linear_combination (-(p * q * (r + 1) * H * (q - 1) * B)) * zA
      + (-(p * q * (r + 1) * H * (P * p - 1))) * zB + (-(p * q * (p - 1) * (q - 1))) * zN
  obtain ⟨D, hDdef⟩ : ∃ D, p * q * (r + 1) * H - (p - 1) * (q - 1) * r * T = D := ⟨_, rfl⟩
  rw [hDdef] at iden
  have hD : 1 ≤ D := by
    by_contra hc
    have h1 : P * p * (Q * q) * D ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hX hY)) (by linarith)
    have h2 : 0 < p * q * (r + 1) * H * (P * p + Q * q - 1) := mul_pos hK (by linarith)
    linarith
  have hXD : P * p * D < 2 * (p * q * (r + 1) * H) := by
    have h1 : Q * q * (P * p * D) < Q * q * (2 * (p * q * (r + 1) * H)) := by
      calc Q * q * (P * p * D) = p * q * (r + 1) * H * (P * p + Q * q - 1) := by
            linear_combination iden
        _ < p * q * (r + 1) * H * (2 * (Q * q)) := mul_lt_mul_of_pos_left (by linarith) hK
        _ = Q * q * (2 * (p * q * (r + 1) * H)) := by ring
    exact lt_of_mul_lt_mul_left h1 (le_of_lt hY)
  have c1 : P < 2 * q * (r + 1) * H := by
    have h1 : P * p * 1 ≤ P * p * D := mul_le_mul_of_nonneg_left hD (le_of_lt hX)
    have h2 : P * p < 2 * q * (r + 1) * H * p := by linarith
    exact lt_of_mul_lt_mul_right h2 (le_of_lt hp0)
  refine ⟨c1, ?_⟩
  rcases lt_trichotomy (p * q * H) ((p - 1) * (q - 1) * T) with h | h | h
  · right
    have h1 : p * q * H + 1 ≤ (p - 1) * (q - 1) * T := by linarith
    have h2 : (r + 1) * (p * q * H + 1) ≤ (r + 1) * ((p - 1) * (q - 1) * T) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hr1)
    rw [← hDdef] at hD
    linarith
  · exfalso
    have e1 : D = p * q * H := by rw [← hDdef]; linear_combination r * h
    have hpqH : 0 < p * q * H := mul_pos (mul_pos hp0 hq0) hH
    have e2 : p * q * H * (P * p * (Q * q)) = p * q * H * ((P * p + Q * q - 1) * (r + 1)) := by
      linear_combination iden - P * p * (Q * q) * e1
    have e3 := mul_left_cancel₀ (ne_of_gt hpqH) e2
    obtain ⟨m, hm⟩ := hr2
    exact hodd ((P * p + Q * q - 1) * m) (by rw [e3, hm]; ring)
  · left
    have h1 : (p - 1) * (q - 1) * T + 1 ≤ p * q * H := by linarith
    have h2 : (r + 1) * ((p - 1) * (q - 1) * T + 1) ≤ (r + 1) * (p * q * H) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hr1)
    have h3 : r + 1 < D := by rw [← hDdef]; linarith
    have h4 : P * p * (r + 1) < P * p * D := mul_lt_mul_of_pos_left h3 hX
    have h5 : P * (p * (r + 1)) < 2 * q * H * (p * (r + 1)) := by linarith
    exact lt_of_mul_lt_mul_right h5 (le_of_lt (mul_pos hp0 hr1))

theorem coprime_of_prime_gt {x m : ℕ} (hx : x.Prime) (hm0 : 0 < m) (hmx : m < x) :
    Nat.Coprime x m :=
  hx.coprime_iff_not_dvd.2 (fun h => absurd (Nat.le_of_dvd hm0 h) (by omega))

theorem div_gcd_dvd {a b c : ℕ} (ha : 0 < a) (h : a ∣ b * c) : a / Nat.gcd a c ∣ b := by
  have hd : 0 < Nat.gcd a c := Nat.gcd_pos_of_pos_left c ha
  have hcop : Nat.Coprime (a / Nat.gcd a c) (c / Nat.gcd a c) :=
    Nat.coprime_div_gcd_div_gcd hd
  have hmul : Nat.gcd a c * (a / Nat.gcd a c) ∣ Nat.gcd a c * (b * (c / Nat.gcd a c)) := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a c), ← mul_assoc,
      mul_comm (Nat.gcd a c) b, mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)]
    exact h
  exact hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left hd).1 hmul)

/-! ## Section 2: Setting `Ctx` for `a, b ≥ 4` -/

structure Ctx (p q r a b T A B H : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hpq : p ≠ q
  hpr : p ≠ r
  hqr : q ≠ r
  hpo : p % 2 = 1
  hqo : q % 2 = 1
  hro : r % 2 = 1
  ha : 4 ≤ a
  hb : 4 ≤ b
  hT : T = 2 * (a + 1) * (b + 1)
  hA : A = gs p a
  hB : B = gs q b
  hN : p ^ a * q ^ b * r * T = A * B * (r + 1) * H

namespace Ctx

variable {p q r a b T A B H : ℕ} (c : Ctx p q r a b T A B H)
include c

theorem p3 : 3 ≤ p := by have := c.hp.two_le; have := c.hpo; omega
theorem q3 : 3 ≤ q := by have := c.hq.two_le; have := c.hqo; omega
theorem r3 : 3 ≤ r := by have := c.hr.two_le; have := c.hro; omega
theorem T50 : 50 ≤ T := by have := c.ha; have := c.hb; rw [c.hT]; nlinarith
theorem Tpos : 0 < T := by have := c.T50; omega
theorem Teven : T % 2 = 0 := by rw [c.hT, mul_assoc]; exact Nat.mul_mod_right 2 _

theorem p_lt_or_gt_T : p < T ∨ T < p := by
  have := c.hpo; have := c.Teven; omega
theorem q_lt_or_gt_T : q < T ∨ T < q := by
  have := c.hqo; have := c.Teven; omega
theorem r_lt_or_gt_T : r < T ∨ T < r := by
  have := c.hro; have := c.Teven; omega

theorem geomA : (p - 1) * A + 1 = p ^ (a + 1) := by
  rw [c.hA]; exact gs_geom p (by have := c.p3; omega) a
theorem geomB : (q - 1) * B + 1 = q ^ (b + 1) := by
  rw [c.hB]; exact gs_geom q (by have := c.q3; omega) b
theorem Alt : p ^ a < A := by rw [c.hA]; exact pow_lt_gs p a (by have := c.ha; omega)
theorem Blt : q ^ b < B := by rw [c.hB]; exact pow_lt_gs q b (by have := c.hb; omega)
theorem Apos : 0 < A := lt_of_le_of_lt (Nat.zero_le _) c.Alt
theorem Bpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) c.Blt
theorem A32 : 2 * A < 3 * p ^ a := by rw [c.hA]; exact gs_lt_three_halves p a c.p3
theorem B32 : 2 * B < 3 * q ^ b := by rw [c.hB]; exact gs_lt_three_halves q b c.q3
theorem paA : Nat.Coprime (p ^ a) A := by
  rw [c.hA]; exact Nat.Coprime.pow_left a (gs_coprime p a).symm
theorem qbB : Nat.Coprime (q ^ b) B := by
  rw [c.hB]; exact Nat.Coprime.pow_left b (gs_coprime q b).symm

theorem Hpos : 0 < H := by
  rcases Nat.eq_zero_or_pos H with h | h
  · exfalso
    have e := c.hN
    rw [h, mul_zero] at e
    have : 0 < p ^ a * q ^ b * r * T := by
      have := c.hp.pos; have := c.hq.pos; have := c.hr.pos; have := c.Tpos; positivity
    omega
  · exact h

theorem HT : H < T := by
  by_contra hc
  have hc := not_lt.1 hc
  have h1 : p ^ a * q ^ b * r < A * B * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c.Alt c.Blt) (by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 c.Tpos
  have h3 : A * B * (r + 1) * T ≤ A * B * (r + 1) * H := Nat.mul_le_mul_left _ hc
  have := c.hN
  omega

theorem A_dvd : A ∣ q ^ b * r * T := by
  refine c.paA.symm.dvd_of_dvd_mul_left (⟨B * (r + 1) * H, ?_⟩ : A ∣ p ^ a * (q ^ b * r * T))
  rw [show p ^ a * (q ^ b * r * T) = p ^ a * q ^ b * r * T by ring, c.hN]
  ring

theorem B_dvd : B ∣ p ^ a * r * T := by
  refine c.qbB.symm.dvd_of_dvd_mul_left (⟨A * (r + 1) * H, ?_⟩ : B ∣ q ^ b * (p ^ a * r * T))
  rw [show q ^ b * (p ^ a * r * T) = p ^ a * q ^ b * r * T by ring, c.hN]
  ring

theorem qb_dvd : q ^ b ∣ (r + 1) * (A * H) := by
  refine c.qbB.dvd_of_dvd_mul_left (⟨p ^ a * r * T, ?_⟩ : q ^ b ∣ B * ((r + 1) * (A * H)))
  rw [show B * ((r + 1) * (A * H)) = A * B * (r + 1) * H by ring, ← c.hN]
  ring

theorem r1_dvd : r + 1 ∣ p ^ a * q ^ b * T := by
  have hcop : Nat.Coprime (r + 1) r := by simp
  refine hcop.dvd_of_dvd_mul_right (⟨A * B * H, ?_⟩ : r + 1 ∣ p ^ a * q ^ b * T * r)
  rw [show p ^ a * q ^ b * T * r = p ^ a * q ^ b * r * T by ring, c.hN]
  ring

theorem swap : Ctx q p r b a T B A H :=
  ⟨c.hq, c.hp, c.hr, c.hpq.symm, c.hqr, c.hpr, c.hqo, c.hpo, c.hro, c.hb, c.ha,
    by rw [c.hT]; ring, c.hB, c.hA,
    by rw [show q ^ b * p ^ a * r * T = p ^ a * q ^ b * r * T by ring, c.hN]; ring⟩

theorem key (hXY : p ^ (a + 1) < q ^ (b + 1)) :
    p ^ a < 2 * q * (r + 1) * H ∧ (p ^ a < 2 * q * H ∨ r + 1 < (p - 1) * (q - 1) * T) := by
  have hp3 := c.p3
  have hq3 := c.q3
  have gA := c.geomA
  have gB := c.geomB
  rw [pow_succ p a] at gA hXY
  rw [pow_succ q b] at gB hXY
  have zA : ((p : ℤ) - 1) * A + 1 = (p : ℤ) ^ a * p := by
    have h : (((p - 1) * A + 1 : ℕ) : ℤ) = ((p ^ a * p : ℕ) : ℤ) := by rw [gA]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at h
    exact h
  have zB : ((q : ℤ) - 1) * B + 1 = (q : ℤ) ^ b * q := by
    have h : (((q - 1) * B + 1 : ℕ) : ℤ) = ((q ^ b * q : ℕ) : ℤ) := by rw [gB]
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at h
    exact h
  have zN : (p : ℤ) ^ a * (q : ℤ) ^ b * r * T = A * B * (r + 1) * H := by exact_mod_cast c.hN
  have zXY : (p : ℤ) ^ a * p < (q : ℤ) ^ b * q := by exact_mod_cast hXY
  have hodd : ∀ k : ℤ, (p : ℤ) ^ a * p * ((q : ℤ) ^ b * q) ≠ 2 * k := by
    intro k hk
    have op : Odd (p : ℤ) := Int.odd_iff.2 (by have := c.hpo; omega)
    have oq : Odd (q : ℤ) := Int.odd_iff.2 (by have := c.hqo; omega)
    have h3 : Odd ((p : ℤ) ^ a * p * ((q : ℤ) ^ b * q)) := (op.pow.mul op).mul (oq.pow.mul oq)
    obtain ⟨j, hj⟩ := h3
    omega
  have hr2 : ∃ m : ℤ, (r : ℤ) + 1 = 2 * m := ⟨((r : ℤ) + 1) / 2, by have := c.hro; omega⟩
  obtain ⟨k1, k2⟩ := core (p := p) (q := q) (r := r) (H := H) (T := T) (A := A) (B := B)
    (P := (p : ℤ) ^ a) (Q := (q : ℤ) ^ b) (by exact_mod_cast hp3) (by exact_mod_cast hq3)
    (by exact_mod_cast c.hr.pos) (by exact_mod_cast c.Hpos) (by exact_mod_cast c.Tpos)
    (by exact_mod_cast Nat.one_le_pow a p c.hp.pos)
    (by exact_mod_cast Nat.one_le_pow b q c.hq.pos) zA zB zN zXY hr2 hodd
  refine ⟨by exact_mod_cast k1, ?_⟩
  rcases k2 with k2 | k2
  · left; exact_mod_cast k2
  · right
    have h : ((r + 1 : ℕ) : ℤ) < (((p - 1) * (q - 1) * T : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q)]
      exact k2
    exact_mod_cast h

theorem rB_gcd_sq (hrB : r ∣ B) :
    2 * (Nat.gcd (q ^ b) (r + 1) * Nat.gcd (q ^ b) (r + 1)) < q ^ (b + 1) := by
  obtain ⟨B1, hB1⟩ := hrB
  have hq3 := c.q3
  have hB10 : 1 ≤ B1 := by
    rcases Nat.eq_zero_or_pos B1 with h | h
    · have := c.Bpos; rw [hB1, h, mul_zero] at this; omega
    · exact h
  have hs : 2 ≤ (q - 1) * B1 :=
    le_trans (by omega : 2 ≤ (q - 1) * 1) (Nat.mul_le_mul_left _ hB10)
  have hGd : Nat.gcd (q ^ b) (r + 1) ∣ (q - 1) * (r * B1) + 1 := by
    rw [← hB1, c.geomB]
    exact (Nat.gcd_dvd_left _ _).trans (pow_dvd_pow q (Nat.le_succ b))
  have h2 := cong1 (g := Nat.gcd (q ^ b) (r + 1)) (q := r) (c := 1) (m := q - 1) (A1 := B1)
    (Nat.gcd_dvd_right _ _) hGd (by rw [mul_one]; omega)
  rw [mul_one] at h2
  have hGodd : Nat.gcd (q ^ b) (r + 1) % 2 = 1 := by
    have hqodd : Odd (q ^ b) := (Nat.odd_iff.2 c.hqo).pow
    exact Nat.odd_iff.1 (hqodd.of_dvd_nat (Nat.gcd_dvd_left _ _))
  have h3 := sq_le_even hGodd c.hro hs (Nat.gcd_dvd_right (q ^ b) (r + 1)) h2 (by have := c.r3; omega)
  calc 2 * (Nat.gcd (q ^ b) (r + 1) * Nat.gcd (q ^ b) (r + 1))
      < r * ((q - 1) * B1) + 1 := h3
    _ = (q - 1) * (r * B1) + 1 := by ring
    _ = q ^ (b + 1) := by rw [← hB1]; exact c.geomB

theorem rB_bound (hP : p ^ a < 2 * q * H) (hrB : r ∣ B) : q ^ b ≤ 9 * q ^ 3 * T ^ 4 := by
  have hGG : Nat.gcd (q ^ b) (r + 1) * Nat.gcd (q ^ b) (r + 1) ≤ q * q ^ b := by
    have h1 := c.rB_gcd_sq hrB
    rw [pow_succ'] at h1
    omega
  obtain ⟨G, hG⟩ : ∃ G, G = Nat.gcd (q ^ b) (r + 1) := ⟨_, rfl⟩
  rw [← hG] at hGG
  have hdvd : q ^ b ∣ G * (A * H) := by rw [hG]; exact Nat.dvd_gcd_mul_iff_dvd_mul.2 c.qb_dvd
  have hG0 : 0 < G := by rw [hG]; exact Nat.gcd_pos_of_pos_left _ (pow_pos c.hq.pos b)
  have hle : q ^ b ≤ G * (A * H) :=
    Nat.le_of_dvd (Nat.mul_pos hG0 (Nat.mul_pos c.Apos c.Hpos)) hdvd
  have hA3 : A ≤ 3 * q * H := by have := c.A32; linarith
  have hAH : A * H ≤ 3 * q * (T * T) := by
    calc A * H ≤ 3 * q * H * H := Nat.mul_le_mul_right _ hA3
      _ = 3 * q * (H * H) := by ring
      _ ≤ 3 * q * (T * T) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_of_lt c.HT) (le_of_lt c.HT))
  have hQ : q ^ b ≤ G * (3 * q * (T * T)) := le_trans hle (Nat.mul_le_mul_left _ hAH)
  have hsq : q ^ b * q ^ b ≤ q ^ b * (q * (3 * q * (T * T)) * (3 * q * (T * T))) := by
    calc q ^ b * q ^ b ≤ (G * (3 * q * (T * T))) * (G * (3 * q * (T * T))) :=
          Nat.mul_le_mul hQ hQ
      _ = G * G * ((3 * q * (T * T)) * (3 * q * (T * T))) := by ring
      _ ≤ q * q ^ b * ((3 * q * (T * T)) * (3 * q * (T * T))) := Nat.mul_le_mul_right _ hGG
      _ = q ^ b * (q * (3 * q * (T * T)) * (3 * q * (T * T))) := by ring
  calc q ^ b ≤ q * (3 * q * (T * T)) * (3 * q * (T * T)) :=
        Nat.le_of_mul_le_mul_left hsq (pow_pos c.hq.pos b)
    _ = 9 * q ^ 3 * T ^ 4 := by ring

/-! ## Section 3: Pure-algebra elimination of Cases 1, 2, 3, and Case 4 with `r < q` -/

theorem kill_all_gt (hpT : T < p) (hqT : T < q) (hrT : T < r) : False := by
  have hpH : Nat.Coprime (p ^ a) H :=
    (coprime_of_prime_gt c.hp c.Hpos (lt_trans c.HT hpT)).pow_left a
  have hqH : Nat.Coprime (q ^ b) H :=
    (coprime_of_prime_gt c.hq c.Hpos (lt_trans c.HT hqT)).pow_left b
  have hrH : Nat.Coprime r H := coprime_of_prime_gt c.hr c.Hpos (lt_trans c.HT hrT)
  have hcop : Nat.Coprime H (p ^ a * q ^ b * r) := ((hpH.mul_left hqH).mul_left hrH).symm
  have hHT : H ∣ T := hcop.dvd_of_dvd_mul_left ⟨A * B * (r + 1), by rw [c.hN]; ring⟩
  obtain ⟨k, hk⟩ := hHT
  have hk2 : 2 ≤ k := by
    have := c.HT; have := c.Hpos
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; omega
    · omega
  have h2H : 2 * H ≤ T := by rw [hk]; nlinarith [c.Hpos]
  have hlow : 2 * (p ^ a * q ^ b * r) ≤ A * B * (r + 1) := by
    have h1 : 2 * (p ^ a * q ^ b * r) * H ≤ A * B * (r + 1) * H := by
      calc 2 * (p ^ a * q ^ b * r) * H = p ^ a * q ^ b * r * (2 * H) := by ring
        _ ≤ p ^ a * q ^ b * r * T := Nat.mul_le_mul_left _ h2H
        _ = A * B * (r + 1) * H := c.hN
    exact Nat.le_of_mul_le_mul_right h1 c.Hpos
  have hA : (p - 1) * A < p * p ^ a := by have := c.geomA; rw [pow_succ'] at this; omega
  have hB : (q - 1) * B < q * q ^ b := by have := c.geomB; rw [pow_succ'] at this; omega
  have hprod : (p - 1) * (q - 1) * (A * B) < p * q * (p ^ a * q ^ b) := by
    have h1 := Nat.mul_lt_mul'' hA hB
    calc (p - 1) * (q - 1) * (A * B) = (p - 1) * A * ((q - 1) * B) := by ring
      _ < p * p ^ a * (q * q ^ b) := h1
      _ = p * q * (p ^ a * q ^ b) := by ring
  have hup : (p - 1) * (q - 1) * (A * B * (r + 1)) < p * q * (r + 1) * (p ^ a * q ^ b) := by
    have h1 := Nat.mul_lt_mul_of_pos_right hprod (Nat.succ_pos r)
    calc (p - 1) * (q - 1) * (A * B * (r + 1)) = (p - 1) * (q - 1) * (A * B) * (r + 1) := by ring
      _ < p * q * (p ^ a * q ^ b) * (r + 1) := h1
      _ = p * q * (r + 1) * (p ^ a * q ^ b) := by ring
  have hcomb : 2 * (p - 1) * (q - 1) * r * (p ^ a * q ^ b) <
      p * q * (r + 1) * (p ^ a * q ^ b) := by
    calc 2 * (p - 1) * (q - 1) * r * (p ^ a * q ^ b)
        = (p - 1) * (q - 1) * (2 * (p ^ a * q ^ b * r)) := by ring
      _ ≤ (p - 1) * (q - 1) * (A * B * (r + 1)) := Nat.mul_le_mul_left _ hlow
      _ < p * q * (r + 1) * (p ^ a * q ^ b) := hup
  have hfin : 2 * (p - 1) * (q - 1) * r < p * q * (r + 1) :=
    Nat.lt_of_mul_lt_mul_right hcomb
  have hp50 : 50 < p := lt_of_le_of_lt c.T50 hpT
  have hq50 : 50 < q := lt_of_le_of_lt c.T50 hqT
  have hr50 : 50 < r := lt_of_le_of_lt c.T50 hrT
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 51 := ⟨p - 51, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 51 := ⟨q - 51, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 51 := ⟨r - 51, by omega⟩
  rw [show p' + 51 - 1 = p' + 50 by omega, show q' + 51 - 1 = q' + 50 by omega] at hfin
  have hpq : 3 * ((p' + 51) * (q' + 51)) ≤ 4 * ((p' + 50) * (q' + 50)) := by nlinarith
  have hr : 4 * (r' + 52) ≤ 6 * (r' + 51) := by omega
  have hmul := Nat.mul_le_mul hpq hr
  have h12 : 12 * ((p' + 51) * (q' + 51) * (r' + 52)) ≤
      12 * (2 * (p' + 50) * (q' + 50) * (r' + 51)) := by linarith
  have hle : (p' + 51) * (q' + 51) * (r' + 52) ≤ 2 * (p' + 50) * (q' + 50) * (r' + 51) :=
    Nat.le_of_mul_le_mul_left h12 (by norm_num)
  exact absurd hfin (not_lt.2 hle)

theorem kill_pq_gt_r_lt (hpT : T < p) (hqT : T < q) (hrT : r < T) : False := by
  have hr1T : r + 1 ≤ T := by have := c.hro; have := c.Teven; omega
  have hpB : p ^ a ∣ B := by
    have c1 : Nat.Coprime (p ^ a) A := c.paA
    have c2 : Nat.Coprime (p ^ a) (r + 1) :=
      (coprime_of_prime_gt c.hp (Nat.succ_pos r) (lt_of_le_of_lt hr1T hpT)).pow_left a
    have c3 : Nat.Coprime (p ^ a) H :=
      (coprime_of_prime_gt c.hp c.Hpos (lt_trans c.HT hpT)).pow_left a
    have c123 : Nat.Coprime (p ^ a) (A * (r + 1) * H) := (c1.mul_right c2).mul_right c3
    exact c123.dvd_of_dvd_mul_left ⟨q ^ b * r * T, by
      rw [show A * (r + 1) * H * B = A * B * (r + 1) * H by ring, ← c.hN]; ring⟩
  have hqA : q ^ b ∣ A := by
    have c1 : Nat.Coprime (q ^ b) B := c.qbB
    have c2 : Nat.Coprime (q ^ b) (r + 1) :=
      (coprime_of_prime_gt c.hq (Nat.succ_pos r) (lt_of_le_of_lt hr1T hqT)).pow_left b
    have c3 : Nat.Coprime (q ^ b) H :=
      (coprime_of_prime_gt c.hq c.Hpos (lt_trans c.HT hqT)).pow_left b
    have c123 : Nat.Coprime (q ^ b) (B * (r + 1) * H) := (c1.mul_right c2).mul_right c3
    exact c123.dvd_of_dvd_mul_left ⟨p ^ a * r * T, by
      rw [show B * (r + 1) * H * A = A * B * (r + 1) * H by ring, ← c.hN]; ring⟩
  obtain ⟨v, hv⟩ := hpB
  obtain ⟨u, hu⟩ := hqA
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with rfl | h
    · have := c.Apos; rw [hu, mul_zero] at this; omega
    · exact h
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with rfl | h
    · have := c.Bpos; rw [hv, mul_zero] at this; omega
    · exact h
  have hA : (p - 1) * A < p * p ^ a := by have := c.geomA; rw [pow_succ'] at this; omega
  have hB : (q - 1) * B < q * q ^ b := by have := c.geomB; rw [pow_succ'] at this; omega
  have hprod : (p - 1) * (q - 1) * (u * v) * (p ^ a * q ^ b) < p * q * (p ^ a * q ^ b) := by
    have h1 := Nat.mul_lt_mul'' hA hB
    calc (p - 1) * (q - 1) * (u * v) * (p ^ a * q ^ b)
        = (p - 1) * (q ^ b * u) * ((q - 1) * (p ^ a * v)) := by ring
      _ = (p - 1) * A * ((q - 1) * B) := by rw [← hu, ← hv]
      _ < p * p ^ a * (q * q ^ b) := h1
      _ = p * q * (p ^ a * q ^ b) := by ring
  have huv : (p - 1) * (q - 1) * (u * v) < p * q := Nat.lt_of_mul_lt_mul_right hprod
  have hp50 : 50 < p := lt_of_le_of_lt c.T50 hpT
  have hq50 : 50 < q := lt_of_le_of_lt c.T50 hqT
  have h2 : p * q < 2 * ((p - 1) * (q - 1)) := by
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 51 := ⟨p - 51, by omega⟩
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 51 := ⟨q - 51, by omega⟩
    rw [show p' + 51 - 1 = p' + 50 by omega, show q' + 51 - 1 = q' + 50 by omega]
    nlinarith
  have huv_pos : 1 ≤ u * v := Nat.mul_pos hu1 hv1
  have hpq_pos : 0 < (p - 1) * (q - 1) := by nlinarith
  have huv1 : u * v = 1 := by
    by_contra hne
    have hge2 : 2 ≤ u * v := by omega
    have : 2 * ((p - 1) * (q - 1)) ≤ (p - 1) * (q - 1) * (u * v) := by
      have := Nat.mul_le_mul_left ((p - 1) * (q - 1)) hge2
      linarith
    omega
  have hu_eq : u = 1 := by nlinarith
  have hv_eq : v = 1 := by nlinarith
  rw [hu_eq, mul_one] at hu
  rw [hv_eq, mul_one] at hv
  have := c.Alt; have := c.Blt
  omega

theorem kill_q_gt_T_gt_r (hpT : p < T) (hqT : T < q) (hrq : r < q) : False := by
  have hr1q : r + 1 < q := by have := c.hro; have := c.hqo; omega
  have hqA : q ^ b ∣ A := by
    have c1 : Nat.Coprime (q ^ b) B := c.qbB
    have c2 : Nat.Coprime (q ^ b) (r + 1) :=
      (coprime_of_prime_gt c.hq (Nat.succ_pos r) hr1q).pow_left b
    have c3 : Nat.Coprime (q ^ b) H :=
      (coprime_of_prime_gt c.hq c.Hpos (lt_trans c.HT hqT)).pow_left b
    have c123 : Nat.Coprime (q ^ b) (B * (r + 1) * H) := (c1.mul_right c2).mul_right c3
    exact c123.dvd_of_dvd_mul_left ⟨p ^ a * r * T, by
      rw [show B * (r + 1) * H * A = A * B * (r + 1) * H by ring, ← c.hN]; ring⟩
  obtain ⟨u, hu⟩ := hqA
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with rfl | h
    · have := c.Apos; rw [hu, mul_zero] at this; omega
    · exact h
  have hN1 : u * B * (r + 1) * H = p ^ a * (r * T) := by
    have h1 : q ^ b * (u * B * (r + 1) * H) = q ^ b * (p ^ a * (r * T)) := by
      calc q ^ b * (u * B * (r + 1) * H) = (q ^ b * u) * B * (r + 1) * H := by ring
        _ = A * B * (r + 1) * H := by rw [← hu]
        _ = p ^ a * q ^ b * r * T := c.hN.symm
        _ = q ^ b * (p ^ a * (r * T)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos c.hq.pos b) h1
  set g := Nat.gcd B (p ^ a) with hg_def
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ c.Bpos
  set B0 := B / g
  set P0 := p ^ a / g
  have hB0 : g * B0 = B := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hP0 : g * P0 = p ^ a := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcopBP : Nat.Coprime B0 P0 := Nat.coprime_div_gcd_div_gcd hg0
  have hcopuP : Nat.Coprime u P0 := by
    have h1 : Nat.Coprime (p ^ a) u := c.paA.coprime_dvd_right ⟨q ^ b, by rw [hu]; ring⟩
    exact (h1.coprime_dvd_left ⟨g, by rw [← hP0]; ring⟩).symm
  have hN2 : u * B0 * (r + 1) * H = P0 * (r * T) := by
    have h1 : g * (u * B0 * (r + 1) * H) = g * (P0 * (r * T)) := by
      calc g * (u * B0 * (r + 1) * H) = u * (g * B0) * (r + 1) * H := by ring
        _ = u * B * (r + 1) * H := by rw [hB0]
        _ = p ^ a * (r * T) := hN1
        _ = g * P0 * (r * T) := by rw [← hP0]
        _ = g * (P0 * (r * T)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg0 h1
  have huB0 : u * B0 ∣ r * T :=
    (hcopuP.mul_left hcopBP).dvd_of_dvd_mul_left ⟨(r + 1) * H, by rw [← hN2]; ring⟩
  have huBle : u * B ≤ g * (r * T) := by
    have h1 : u * B0 ≤ r * T := Nat.le_of_dvd (Nat.mul_pos c.hr.pos c.Tpos) huB0
    calc u * B = g * (u * B0) := by rw [← hB0]; ring
      _ ≤ g * (r * T) := Nat.mul_le_mul_left g h1
  have hgdvd : g ∣ q + (p - 1) * u := by
    have h1 : g ∣ p ^ (a + 1) := (Nat.gcd_dvd_right B (p ^ a)).trans (pow_dvd_pow p (Nat.le_succ a))
    have h2 : g ∣ (p - 1) * u * (q - 1) * B :=
      (Nat.gcd_dvd_left B (p ^ a)).mul_left ((p - 1) * u * (q - 1))
    have heq : q * p ^ (a + 1) = (p - 1) * u * (q - 1) * B + (q + (p - 1) * u) := by
      have gA := c.geomA
      have gB := c.geomB
      rw [hu] at gA
      rw [pow_succ'] at gB
      calc q * p ^ (a + 1) = q * ((p - 1) * (q ^ b * u) + 1) := by rw [← gA]
        _ = (p - 1) * u * (q * q ^ b) + q := by ring
        _ = (p - 1) * u * ((q - 1) * B + 1) + q := by rw [← gB]
        _ = (p - 1) * u * (q - 1) * B + (q + (p - 1) * u) := by ring
    exact (Nat.dvd_add_right h2).1 (by rw [← heq]; exact h1.mul_left q)
  have hgle : g ≤ q + (p - 1) * u := Nat.le_of_dvd (by have := c.q3; omega) hgdvd
  have hqp : q + (p - 1) * u < 2 * q * u := by
    have : q ≤ q * u := Nat.le_mul_of_pos_right q hu1
    have : p - 1 < q := by omega
    nlinarith
  have hrTq2 : r * T < q * q := Nat.mul_lt_mul'' hrq hqT
  have hchain : u * q ^ b < u * (2 * q ^ 3) := by
    calc u * q ^ b < u * B := Nat.mul_lt_mul_of_pos_left c.Blt hu1
      _ ≤ g * (r * T) := huBle
      _ ≤ (q + (p - 1) * u) * (r * T) := Nat.mul_le_mul_right _ hgle
      _ < (2 * q * u) * (q * q) := Nat.mul_lt_mul'' hqp hrTq2
      _ = u * (2 * q ^ 3) := by ring
  have hqb : q ^ b < 2 * q ^ 3 := Nat.lt_of_mul_lt_mul_left hchain
  have hq3le : 3 * q ^ 3 ≤ q ^ b := by
    have h1 : q ^ 4 ≤ q ^ b := Nat.pow_le_pow_right c.hq.pos c.hb
    have hq3 := c.q3
    calc 3 * q ^ 3 ≤ q * q ^ 3 := Nat.mul_le_mul_right _ hq3
      _ = q ^ 4 := by ring
      _ ≤ q ^ b := h1
  omega

theorem case4_q_lt (hpT : p < T) (hqT : T < q) (hqr : q < r) : q < 2 * (p - 1) * T := by
  have hpH_lt : p * H < (p - 1) * T := by
    by_contra hge
    have hge := not_lt.1 hge
    have h1 : (p - 1) * A * B * (r + 1) ≤ p * p ^ a * q ^ b * r := by
      have hmul : (p - 1) * (A * B * (r + 1) * H) ≤ p * H * (p ^ a * q ^ b * r) := by
        rw [← c.hN]
        calc (p - 1) * (p ^ a * q ^ b * r * T) = ((p - 1) * T) * (p ^ a * q ^ b * r) := by ring
          _ ≤ (p * H) * (p ^ a * q ^ b * r) := Nat.mul_le_mul_right _ hge
      have hmul2 : (p - 1) * A * B * (r + 1) * H ≤ p * p ^ a * q ^ b * r * H := by linarith
      exact Nat.le_of_mul_le_mul_right hmul2 c.Hpos
    have hqB : (q + 1) * q ^ b < q * B := by
      rw [c.hB]; exact gs_mul_gt q b (by have := c.q3; omega) (by have := c.hb; omega)
    have h2 : (p - 1) * A * ((q + 1) * q ^ b) * (r + 1) <
        ((p - 1) * A + 1) * q * q ^ b * r := by
      have hpa : p * p ^ a = (p - 1) * A + 1 := by rw [← pow_succ', c.geomA]
      calc (p - 1) * A * ((q + 1) * q ^ b) * (r + 1)
          < (p - 1) * A * (q * B) * (r + 1) := by
            have hA0 : 0 < (p - 1) * A := Nat.mul_pos (by have := c.p3; omega) c.Apos
            exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hqB hA0) (Nat.succ_pos r)
        _ = q * ((p - 1) * A * B * (r + 1)) := by ring
        _ ≤ q * (p * p ^ a * q ^ b * r) := Nat.mul_le_mul_left q h1
        _ = ((p - 1) * A + 1) * q * q ^ b * r := by rw [hpa]; ring
    have h3 : (p - 1) * A * (q + 1) * (r + 1) < ((p - 1) * A + 1) * q * r := by
      have h2' : (p - 1) * A * (q + 1) * (r + 1) * q ^ b < ((p - 1) * A + 1) * q * r * q ^ b := by
        linarith
      exact Nat.lt_of_mul_lt_mul_right h2'
    have h4 : (p - 1) * A * (q + r + 1) < q * r := by
      have eL : (p - 1) * A * (q + 1) * (r + 1) = (p - 1) * A * q * r + (p - 1) * A * (q + r + 1) := by ring
      have eR : ((p - 1) * A + 1) * q * r = (p - 1) * A * q * r + q * r := by ring
      omega
    have hAq : A < q := by
      have hp2 : 2 ≤ p - 1 := by have := c.p3; omega
      have h5 : A * r < q * r := by
        calc A * r ≤ (p - 1) * A * r :=
              Nat.mul_le_mul_right r (Nat.le_mul_of_pos_left A (by omega))
          _ < (p - 1) * A * (q + r + 1) :=
              Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by omega) c.Apos)
          _ < q * r := h4
      exact Nat.lt_of_mul_lt_mul_right h5
    have hAr : A < r := lt_trans hAq hqr
    have hqA : Nat.Coprime (q ^ b) A := (coprime_of_prime_gt c.hq c.Apos hAq).pow_left b
    have hrA : Nat.Coprime r A := coprime_of_prime_gt c.hr c.Apos hAr
    have hrH : Nat.Coprime r H := coprime_of_prime_gt c.hr c.Hpos (lt_trans c.HT (lt_trans hqT hqr))
    have hrr1 : Nat.Coprime r (r + 1) := by simp
    have hrB : r ∣ B := by
      have c123 : Nat.Coprime r (A * (r + 1) * H) := (hrA.mul_right hrr1).mul_right hrH
      exact c123.dvd_of_dvd_mul_left ⟨p ^ a * q ^ b * T, by
        rw [show A * (r + 1) * H * B = A * B * (r + 1) * H by ring, ← c.hN]; ring⟩
    have hqH : Nat.Coprime (q ^ b) H :=
      (coprime_of_prime_gt c.hq c.Hpos (lt_trans c.HT hqT)).pow_left b
    have hqr1 : q ^ b ∣ r + 1 := by
      have c123 : Nat.Coprime (q ^ b) (A * B * H) := (hqA.mul_right c.qbB).mul_right hqH
      exact c123.dvd_of_dvd_mul_left ⟨p ^ a * r * T, by
        rw [show A * B * H * (r + 1) = A * B * (r + 1) * H by ring, ← c.hN]; ring⟩
    have hsq := c.rB_gcd_sq hrB
    rw [Nat.gcd_eq_left hqr1] at hsq
    have hpow : q ^ (b + 1) ≤ q ^ b * q ^ b := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right c.hq.pos (by have := c.hb; omega)
    omega
  have hpH_le : p * H + 1 ≤ (p - 1) * T := hpH_lt
  have hstep1 : (p - 1) * (q - 1) * q ^ b * r * T < p * H * (q - 1) * B * (r + 1) := by
    have hpa : (p - 1) * A < p * p ^ a := by have := c.geomA; rw [pow_succ'] at this; omega
    have h1 : (p - 1) * A * ((q - 1) * q ^ b * r * T) < p * p ^ a * ((q - 1) * q ^ b * r * T) :=
      Nat.mul_lt_mul_of_pos_right hpa
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := c.q3; omega) (pow_pos c.hq.pos b))
          c.hr.pos) c.Tpos)
    have h2 : (p - 1) * (q - 1) * q ^ b * r * T * A < p * H * (q - 1) * B * (r + 1) * A := by
      calc (p - 1) * (q - 1) * q ^ b * r * T * A
          = (p - 1) * A * ((q - 1) * q ^ b * r * T) := by ring
        _ < p * p ^ a * ((q - 1) * q ^ b * r * T) := h1
        _ = p * (q - 1) * (p ^ a * q ^ b * r * T) := by ring
        _ = p * (q - 1) * (A * B * (r + 1) * H) := by rw [c.hN]
        _ = p * H * (q - 1) * B * (r + 1) * A := by ring
    exact Nat.lt_of_mul_lt_mul_right h2
  have hstep2 : (p - 1) * (q - 1) * r * T < p * H * q * (r + 1) := by
    have hqb : (q - 1) * B < q * q ^ b := by have := c.geomB; rw [pow_succ'] at this; omega
    have h1 : p * H * (q - 1) * B * (r + 1) < p * H * q * (r + 1) * q ^ b := by
      have hpos : 0 < p * H * (r + 1) := Nat.mul_pos (Nat.mul_pos c.hp.pos c.Hpos) (Nat.succ_pos r)
      calc p * H * (q - 1) * B * (r + 1) = (q - 1) * B * (p * H * (r + 1)) := by ring
        _ < q * q ^ b * (p * H * (r + 1)) := Nat.mul_lt_mul_of_pos_right hqb hpos
        _ = p * H * q * (r + 1) * q ^ b := by ring
    have h2 : (p - 1) * (q - 1) * r * T * q ^ b < p * H * q * (r + 1) * q ^ b := by linarith
    exact Nat.lt_of_mul_lt_mul_right h2
  have hstep3 : q * (r + 1) < (p - 1) * T * (q + r) := by
    have h1 : p * H * q * (r + 1) + q * (r + 1) ≤ (p - 1) * T * q * (r + 1) := by
      calc p * H * q * (r + 1) + q * (r + 1) = (p * H + 1) * (q * (r + 1)) := by ring
        _ ≤ ((p - 1) * T) * (q * (r + 1)) := Nat.mul_le_mul_right _ hpH_le
        _ = (p - 1) * T * q * (r + 1) := by ring
    have h2 : (p - 1) * (q - 1) * r * T + (p - 1) * T * r = (p - 1) * T * q * r := by
      have hq1 : 1 ≤ q := by have := c.q3; omega
      zify [hq1]; ring
    linarith
  have hstep4 : q * r < 2 * (p - 1) * T * r := by
    have hqr2 : q + r < 2 * r := by omega
    have hpos : 0 < (p - 1) * T := Nat.mul_pos (by have := c.p3; omega) c.Tpos
    calc q * r < q * (r + 1) := by nlinarith [c.q3]
      _ < (p - 1) * T * (q + r) := hstep3
      _ < (p - 1) * T * (2 * r) := Nat.mul_lt_mul_of_pos_left hqr2 hpos
      _ = 2 * (p - 1) * T * r := by ring
  exact Nat.lt_of_mul_lt_mul_right hstep4

theorem r_dvd_A_or_B (hrT : T < r) : (r ∣ B ∧ ¬ r ∣ A) ∨ (r ∣ A ∧ ¬ r ∣ B) := by
  have hrH : Nat.Coprime r H := coprime_of_prime_gt c.hr c.Hpos (lt_trans c.HT hrT)
  have hrr1 : Nat.Coprime r (r + 1) := by simp
  have hrAB : r ∣ A * B := by
    have c1 : Nat.Coprime r ((r + 1) * H) := hrr1.mul_right hrH
    exact c1.dvd_of_dvd_mul_right ⟨p ^ a * q ^ b * T, by
      rw [show A * B * ((r + 1) * H) = A * B * (r + 1) * H by ring, ← c.hN]; ring⟩
  have hnotboth : ¬ (r ∣ A ∧ r ∣ B) := by
    rintro ⟨hA, hB⟩
    have hr2 : r * r ∣ A * B := Nat.mul_dvd_mul hA hB
    have hr2N : r * r ∣ p ^ a * q ^ b * T * r := by
      rw [show p ^ a * q ^ b * T * r = p ^ a * q ^ b * r * T by ring, c.hN]
      exact hr2.trans ⟨(r + 1) * H, by ring⟩
    have hr_dvd_rest : r ∣ p ^ a * q ^ b * T := (Nat.mul_dvd_mul_iff_right c.hr.pos).1 hr2N
    have cp : Nat.Coprime r (p ^ a) := ((Nat.coprime_primes c.hr c.hp).2 c.hpr.symm).pow_right a
    have cq : Nat.Coprime r (q ^ b) := ((Nat.coprime_primes c.hr c.hq).2 c.hqr.symm).pow_right b
    have cT : Nat.Coprime r T := coprime_of_prime_gt c.hr c.Tpos hrT
    have cAll : Nat.Coprime r (p ^ a * q ^ b * T) := (cp.mul_right cq).mul_right cT
    have := cAll.dvd_of_dvd_mul_right (show r ∣ 1 * (p ^ a * q ^ b * T) by simpa using hr_dvd_rest)
    exact c.hr.not_dvd_one this
  rcases c.hr.dvd_mul.1 hrAB with hA | hB
  · right; exact ⟨hA, fun hB => hnotboth ⟨hA, hB⟩⟩
  · left; exact ⟨hB, fun hA => hnotboth ⟨hA, hB⟩⟩

end Ctx

/-! ## Section 4: Computable checkers and helper lemmas -/

def allFrom (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f lo && allFrom (lo + 1) n f

theorem allFrom_spec (lo n : ℕ) (f : ℕ → Bool) (h : allFrom lo n f = true) :
    ∀ x, lo ≤ x → x < lo + n → f x = true := by
  induction n generalizing lo with
  | zero => intro x h1 h2; omega
  | succ k ih =>
    simp only [allFrom, Bool.and_eq_true] at h
    intro x h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 x (by omega) (by omega)

def allOddFrom (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f lo && allOddFrom (lo + 2) n f

theorem allOddFrom_spec (lo n : ℕ) (f : ℕ → Bool) (h : allOddFrom lo n f = true) :
    ∀ x, lo ≤ x → x < lo + 2 * n → x % 2 = lo % 2 → f x = true := by
  induction n generalizing lo with
  | zero => intro x h1 h2 _; omega
  | succ k ih =>
    simp only [allOddFrom, Bool.and_eq_true] at h
    intro x h1 h2 hpar
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 2) h.2 x (by omega) (by omega) (by omega)

def allOddWhile (lo : ℕ) (cond f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => if cond lo then f lo && allOddWhile (lo + 2) cond f n else true

theorem allOddWhile_spec (lo n : ℕ) (cond f : ℕ → Bool)
    (hmono : ∀ x y, x ≤ y → cond y = true → cond x = true)
    (h : allOddWhile lo cond f n = true) :
    ∀ x, lo ≤ x → x < lo + 2 * n → x % 2 = lo % 2 → cond x = true → f x = true := by
  induction n generalizing lo with
  | zero => intro x h1 h2 _ _; omega
  | succ k ih =>
    intro x h1 h2 hpar hcx
    have hclo : cond lo = true := hmono lo x h1 hcx
    simp only [allOddWhile, hclo, ↓reduceIte, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 2) h.2 x (by omega) (by omega) (by omega) hcx

def isPrimeAux (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAux n (d + 2) fuel

def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else isPrimeAux n 3 n

theorem isPrimeAux_of_prime {n : ℕ} (hn : n.Prime) :
    ∀ fuel d, 3 ≤ d → isPrimeAux n d fuel = true
  | 0, _, _ => rfl
  | fuel + 1, d, hd => by
    simp only [isPrimeAux]
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.1 h2)
      rcases hn.eq_one_or_self_of_dvd d hdvd with h | h
      · omega
      · subst h; nlinarith
    · exact isPrimeAux_of_prime hn fuel (d + 2) (by omega)

theorem isPrimeB_of_prime {n : ℕ} (hn : n.Prime) : isPrimeB n = true := by
  simp only [isPrimeB]
  have h2 := hn.two_le
  split_ifs with h1 h2' h3
  · omega
  · rfl
  · exfalso
    have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.1 h3)
    rcases hn.eq_one_or_self_of_dvd 2 h2n with h | h
    · omega
    · exact h2' (beq_iff_eq.2 h.symm)
  · exact isPrimeAux_of_prime hn n 3 (by omega)

def noPowIn (n k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi < lo then true
    else
      let mid := (lo + hi) / 2
      let v := mid ^ k
      if v == n then false
      else if v < n then noPowIn n k fuel (mid + 1) hi
      else if mid == 0 then true
      else noPowIn n k fuel lo (mid - 1)

theorem noPowIn_spec (n k : ℕ) (hk : 1 ≤ k) :
    ∀ fuel lo hi, noPowIn n k fuel lo hi = true →
      ∀ q, lo ≤ q → q ≤ hi → q ^ k ≠ n
  | 0, _, _, h => by simp [noPowIn] at h
  | fuel + 1, lo, hi, h => by
    intro q hlo hhi hq
    simp only [noPowIn] at h
    by_cases h1 : hi < lo
    · omega
    · rw [if_neg h1] at h
      set mid := (lo + hi) / 2
      by_cases h2 : mid ^ k = n
      · rw [if_pos (beq_iff_eq.2 h2)] at h; exact Bool.noConfusion h
      · rw [if_neg (fun hm => h2 (beq_iff_eq.1 hm))] at h
        by_cases h3 : mid ^ k < n
        · rw [if_pos h3] at h
          have hmid : mid < q := by
            by_contra hc
            have := Nat.pow_le_pow_left (not_lt.1 hc) k
            omega
          exact noPowIn_spec n k hk fuel (mid + 1) hi h q (by omega) hhi hq
        · rw [if_neg h3] at h
          have hgt : n < mid ^ k := by omega
          by_cases h4 : mid = 0
          · rw [h4, Nat.zero_pow (by omega)] at hgt; omega
          · rw [if_neg (fun hm => h4 (beq_iff_eq.1 hm))] at h
            have hqlt : q < mid := by
              by_contra hc
              have := Nat.pow_le_pow_left (not_lt.1 hc) k
              omega
            exact noPowIn_spec n k hk fuel lo (mid - 1) h q hlo (by omega) hq

/-! ## Section 5: Case 4a (`p < T < q < r` and `r ∣ B`, `¬ r ∣ A`) -/

theorem grow4a_step (x : ℕ) : (x + 31) ^ 4 ≤ 3 * (x + 30) ^ 4 := by
  have h1 : (30 * (x + 31)) ^ 4 ≤ (31 * (x + 30)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (31 : ℕ) ^ 4 ≤ 3 * 30 ^ 4 := by norm_num
  rw [mul_pow, mul_pow] at h1
  have h3 : 30 ^ 4 * (x + 31) ^ 4 ≤ 30 ^ 4 * (3 * (x + 30) ^ 4) := by
    calc 30 ^ 4 * (x + 31) ^ 4 ≤ 31 ^ 4 * (x + 30) ^ 4 := h1
      _ ≤ 3 * 30 ^ 4 * (x + 30) ^ 4 := Nat.mul_le_mul_right _ h2
      _ = 30 ^ 4 * (3 * (x + 30) ^ 4) := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by norm_num)

theorem bound_a_4a : ∀ a : ℕ, 29 ≤ a → 8 * (20 * (a + 1)) ^ 4 ≤ 3 ^ (a - 3) := by
  intro a ha
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 29 := ⟨a - 29, by omega⟩
  clear ha
  rw [show x + 29 - 3 = x + 26 by omega, show x + 29 + 1 = x + 30 by omega]
  induction x with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 30 = k + 31 by omega, show k + 1 + 26 = (k + 26) + 1 by omega, pow_succ' 3 (k + 26)]
    calc 8 * (20 * (k + 31)) ^ 4 = 8 * 20 ^ 4 * (k + 31) ^ 4 := by rw [mul_pow, mul_assoc]
      _ ≤ 8 * 20 ^ 4 * (3 * (k + 30) ^ 4) := Nat.mul_le_mul_left _ (grow4a_step k)
      _ = 3 * (8 * (20 * (k + 30)) ^ 4) := by rw [mul_pow]; ring
      _ ≤ 3 * 3 ^ (k + 26) := Nat.mul_le_mul_left 3 ih

def check4a_ab (a b : ℕ) : Bool :=
  let T := 2 * (a + 1) * (b + 1)
  let lim := 8 * T ^ 4
  allOddWhile 3 (fun p => decide (p ^ (a - 3) < lim && p < T))
    (fun p =>
      if isPrimeB p then
        let A := gs p a
        let A0 := A / Nat.gcd A T
        allFrom 2 (b - 1) (fun alpha => noPowIn A0 alpha 25 (T + 1) (2 * p * T))
      else true)
    (T / 2)

def check4a : Bool :=
  allFrom 4 6 (fun b => allFrom 4 25 (fun a => check4a_ab a b))

set_option maxHeartbeats 400000 in
theorem check4a_ok : check4a = true := by decide

set_option maxHeartbeats 600000 in
theorem Ctx.kill_case4a {p q r a b T A B H : ℕ} (c : Ctx p q r a b T A B H)
    (hpT : p < T) (hqT : T < q) (hqr : q < r) (hrB : r ∣ B) (hrnA : ¬ r ∣ A) : False := by
  have hq2pT : q < 2 * (p - 1) * T := c.case4_q_lt hpT hqT hqr
  have hq_le : q < 2 * p * T := by
    have h1 : (p - 1) * T ≤ p * T := Nat.mul_le_mul_right T (Nat.sub_le p 1)
    calc q < 2 * (p - 1) * T := hq2pT
      _ = 2 * ((p - 1) * T) := by ring
      _ ≤ 2 * (p * T) := Nat.mul_le_mul_left 2 h1
      _ = 2 * p * T := by ring
  have hArT : A ∣ q ^ b * T := by
    have cop : Nat.Coprime A r := ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrnA).symm
    exact cop.dvd_of_dvd_mul_right (by rw [show q ^ b * T * r = q ^ b * r * T by ring]; exact c.A_dvd)
  have hba : b ≤ 9 ∧ p ^ (a - 3) < 8 * T ^ 4 := by
    rcases lt_trichotomy (p ^ (a + 1)) (q ^ (b + 1)) with hXY | hXY | hXY
    · obtain ⟨k1, k2⟩ := c.key hXY
      rcases k2 with k2 | k2
      · have hpa1 : p ^ a < 2 * q * T :=
          lt_of_lt_of_le k2 (Nat.mul_le_mul_left _ (le_of_lt c.HT))
        have hpa3 : p ^ (a - 3) < 8 * T ^ 4 := by
          have hp0 : 0 < p ^ 3 := pow_pos c.hp.pos 3
          have h1 : p ^ (a - 3) * p ^ 3 < 8 * T ^ 4 * p ^ 3 := by
            have ha3 : a - 3 + 3 = a := by have := c.ha; omega
            rw [← pow_add, ha3]
            have hT50 := c.T50
            have hp3 := c.p3
            have h1' : 1 < 2 * T ^ 2 * p ^ 2 := by
              have : 50 ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hT50 2
              have : 3 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
              nlinarith
            calc p ^ a < 2 * q * T := hpa1
              _ ≤ 2 * (2 * p * T) * T := Nat.mul_le_mul_right T (Nat.mul_le_mul_left 2 (le_of_lt hq_le))
              _ = 4 * p * T ^ 2 * 1 := by ring
              _ < 4 * p * T ^ 2 * (2 * T ^ 2 * p ^ 2) := Nat.mul_lt_mul_of_pos_left h1' (by positivity)
              _ = 8 * T ^ 4 * p ^ 3 := by ring
          exact Nat.lt_of_mul_lt_mul_right h1
        have hqb : q ^ b ≤ 9 * q ^ 3 * T ^ 4 := c.rB_bound k2 hrB
        have hb9 : b ≤ 9 := by
          by_contra hc
          have hb10 : 10 ≤ b := by omega
          have h1 : q ^ 7 * q ^ 3 ≤ q ^ b := by
            rw [← pow_add]; exact Nat.pow_le_pow_right c.hq.pos hb10
          have h2 : q ^ 7 ≤ 9 * T ^ 4 :=
            Nat.le_of_mul_le_mul_right (by linarith) (pow_pos c.hq.pos 3)
          have h3 : T ^ 7 < q ^ 7 := Nat.pow_lt_pow_left hqT (by omega)
          have hT50 := c.T50
          have h4 : 9 * T ^ 4 < T ^ 7 := by
            calc 9 * T ^ 4 < 50 ^ 3 * T ^ 4 := by nlinarith [pow_pos c.Tpos 4]
              _ ≤ T ^ 3 * T ^ 4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hT50 3)
              _ = T ^ 7 := by ring
          omega
        exact ⟨hb9, hpa3⟩
      · have hr1 : r + 1 ≤ p * q * T :=
          le_trans (le_of_lt k2)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1)))
        have hpa : p ^ a < 2 * p * q ^ 2 * T ^ 2 := by
          have h1 : p ^ a < 2 * q * (p * q * T) * T :=
            lt_of_lt_of_le k1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr1) (le_of_lt c.HT))
          linarith
        have hpa3 : p ^ (a - 3) < 8 * T ^ 4 := by
          have ha3 : a - 3 + 3 = a := by have := c.ha; omega
          have h1 : p ^ (a - 3) * p ^ 3 < 8 * T ^ 4 * p ^ 3 := by
            rw [← pow_add, ha3]
            calc p ^ a < 2 * p * q ^ 2 * T ^ 2 := hpa
              _ ≤ 2 * p * (2 * p * T) ^ 2 * T ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hq_le) 2))
              _ = 8 * T ^ 4 * p ^ 3 := by ring
          exact Nat.lt_of_mul_lt_mul_right h1
        have hqb : q ^ b < 2 * p ^ 2 * q ^ 3 * T ^ 4 := by
          calc q ^ b < B := c.Blt
            _ ≤ p ^ a * r * T :=
              Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (pow_pos c.hp.pos a) c.hr.pos) c.Tpos) c.B_dvd
            _ ≤ (2 * p * q ^ 2 * T ^ 2) * (p * q * T) * T :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_of_lt hpa) (by omega))
            _ = 2 * p ^ 2 * q ^ 3 * T ^ 4 := by ring
        have hb9 : b ≤ 9 := by
          by_contra hc
          have hb10 : 10 ≤ b := by omega
          have h1 : q ^ 7 * q ^ 3 ≤ q ^ b := by
            rw [← pow_add]; exact Nat.pow_le_pow_right c.hq.pos hb10
          have h2 : q ^ 7 < 2 * p ^ 2 * T ^ 4 :=
            Nat.lt_of_mul_lt_mul_right (show q ^ 7 * q ^ 3 < 2 * p ^ 2 * T ^ 4 * q ^ 3 by linarith)
          have h3 : T ^ 7 < q ^ 7 := Nat.pow_lt_pow_left hqT (by omega)
          have h4 : 2 * p ^ 2 * T ^ 4 < T ^ 7 := by
            have hp2 : p ^ 2 < T ^ 2 := Nat.pow_lt_pow_left hpT (by omega)
            have hT50 := c.T50
            calc 2 * p ^ 2 * T ^ 4 < 2 * T ^ 2 * T ^ 4 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp2 (by omega)) (pow_pos c.Tpos 4)
              _ = 2 * T ^ 6 := by ring
              _ < T * T ^ 6 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos c.Tpos 6)
              _ = T ^ 7 := by ring
          omega
        exact ⟨hb9, hpa3⟩
    · exfalso
      have h' : p ∣ q ^ (b + 1) := by rw [← hXY]; exact dvd_pow_self p (by omega)
      exact c.hpq ((Nat.prime_dvd_prime_iff_eq c.hp c.hq).1 (c.hp.dvd_of_dvd_pow h'))
    · obtain ⟨k1, k2⟩ := c.swap.key hXY
      rcases k2 with k2 | k2
      · exfalso
        have hqb : q ^ b < 2 * p * T := lt_of_lt_of_le k2 (Nat.mul_le_mul_left _ (le_of_lt c.HT))
        have h1 : 2 * p * T < 2 * q ^ 2 := by
          have : p * T < q * q := Nat.mul_lt_mul'' (lt_trans hpT hqT) hqT
          nlinarith
        have h2 : 3 * q ^ 2 ≤ q ^ b := by
          have hq4 : q ^ 4 ≤ q ^ b := Nat.pow_le_pow_right c.hq.pos c.hb
          have hq3 := c.q3
          calc 3 * q ^ 2 ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
            _ = q ^ 4 := by ring
            _ ≤ q ^ b := hq4
        omega
      · have hr1 : r + 1 ≤ q * p * T :=
          le_trans (le_of_lt k2)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le q 1) (Nat.sub_le p 1)))
        have hqb : q ^ b < 2 * p ^ 2 * q * T ^ 2 := by
          have h1 : q ^ b < 2 * p * (q * p * T) * T :=
            lt_of_lt_of_le k1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr1) (le_of_lt c.HT))
          linarith
        have hb9 : b ≤ 9 := by
          by_contra hc
          have hb6 : 6 ≤ b := by omega
          have h1 : q ^ 5 * q ≤ q ^ b := by
            rw [← pow_succ]; exact Nat.pow_le_pow_right c.hq.pos hb6
          have h2 : q ^ 5 < 2 * p ^ 2 * T ^ 2 :=
            Nat.lt_of_mul_lt_mul_right (show q ^ 5 * q < 2 * p ^ 2 * T ^ 2 * q by linarith)
          have h3 : T ^ 5 < q ^ 5 := Nat.pow_lt_pow_left hqT (by omega)
          have h4 : 2 * p ^ 2 * T ^ 2 < T ^ 5 := by
            have hp2 : p ^ 2 < T ^ 2 := Nat.pow_lt_pow_left hpT (by omega)
            have hT50 := c.T50
            calc 2 * p ^ 2 * T ^ 2 < 2 * T ^ 2 * T ^ 2 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp2 (by omega)) (pow_pos c.Tpos 2)
              _ = 2 * T ^ 4 := by ring
              _ < T * T ^ 4 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos c.Tpos 4)
              _ = T ^ 5 := by ring
          omega
        have hpa3 : p ^ (a - 3) < 8 * T ^ 4 := by
          have hpa : p ^ a < q ^ b * T :=
            lt_of_lt_of_le c.Alt (Nat.le_of_dvd (Nat.mul_pos (pow_pos c.hq.pos b) c.Tpos) hArT)
          have ha3 : a - 3 + 3 = a := by have := c.ha; omega
          have h1 : p ^ (a - 3) * p ^ 3 < 8 * T ^ 4 * p ^ 3 := by
            rw [← pow_add, ha3]
            calc p ^ a < q ^ b * T := hpa
              _ ≤ (2 * p ^ 2 * q * T ^ 2) * T := Nat.mul_le_mul_right T (le_of_lt hqb)
              _ ≤ (2 * p ^ 2 * (2 * p * T) * T ^ 2) * T :=
                Nat.mul_le_mul_right T (Nat.mul_le_mul_right _
                  (Nat.mul_le_mul_left _ (le_of_lt hq_le)))
              _ = 4 * T ^ 4 * p ^ 3 := by ring
              _ < 8 * T ^ 4 * p ^ 3 := by nlinarith [pow_pos c.Tpos 4, pow_pos c.hp.pos 3]
          exact Nat.lt_of_mul_lt_mul_right h1
        exact ⟨hb9, hpa3⟩
  obtain ⟨hb9, hpa3⟩ := hba
  have ha28 : a ≤ 28 := by
    by_contra hc
    have ha29 : 29 ≤ a := by omega
    have hT20 : T ≤ 20 * (a + 1) := by rw [c.hT]; nlinarith
    have h1 := bound_a_4a a ha29
    have h2 : 3 ^ (a - 3) ≤ p ^ (a - 3) := Nat.pow_le_pow_left c.p3 (a - 3)
    have h3 : 8 * T ^ 4 ≤ 8 * (20 * (a + 1)) ^ 4 :=
      Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hT20 4)
    omega
  -- Prove A / gcd(A, T) = q^alpha with 2 ≤ alpha ≤ b
  have hA0dvd : A / Nat.gcd A T ∣ q ^ b := div_gcd_dvd c.Apos hArT
  obtain ⟨alpha, halphale, hA0eq⟩ := (Nat.dvd_prime_pow c.hq).1 hA0dvd
  have hGsq := c.rB_gcd_sq hrB
  obtain ⟨gamma, hgammale, hGeq⟩ := (Nat.dvd_prime_pow c.hq).1 (Nat.gcd_dvd_left (q ^ b) (r + 1))
  have h2gamma : 2 * gamma ≤ b := by
    by_contra hc
    have hge : b + 1 ≤ 2 * gamma := by omega
    rw [hGeq, ← pow_add] at hGsq
    have : q ^ (b + 1) ≤ q ^ (gamma + gamma) := Nat.pow_le_pow_right c.hq.pos (by omega)
    omega
  have hqbg : q ^ (b - gamma) ∣ A := by
    have hqAr1 : q ^ b ∣ A * (r + 1) := by
      have c1 : Nat.Coprime (q ^ b) H :=
        (coprime_of_prime_gt c.hq c.Hpos (lt_trans c.HT hqT)).pow_left b
      exact c1.dvd_of_dvd_mul_right (by rw [show A * (r + 1) * H = (r + 1) * (A * H) by ring]; exact c.qb_dvd)
    have hdiv : q ^ b / Nat.gcd (q ^ b) (r + 1) = q ^ (b - gamma) := by
      rw [hGeq, Nat.pow_div hgammale c.hq.pos]
    have h2 : q ^ b / Nat.gcd (q ^ b) (r + 1) ∣ A := div_gcd_dvd (pow_pos c.hq.pos b) hqAr1
    rwa [hdiv] at h2
  have hqbgA0 : q ^ (b - gamma) ∣ A / Nat.gcd A T := by
    have hcopT : Nat.Coprime (q ^ (b - gamma)) T :=
      (coprime_of_prime_gt c.hq c.Tpos hqT).pow_left (b - gamma)
    have hcopd : Nat.Coprime (q ^ (b - gamma)) (Nat.gcd A T) :=
      hcopT.coprime_dvd_right (Nat.gcd_dvd_right A T)
    refine hcopd.dvd_of_dvd_mul_left ?_
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left A T)]
    exact hqbg
  rw [hA0eq] at hqbgA0
  have halpha_ge : b - gamma ≤ alpha := (Nat.pow_dvd_pow_iff_le_right c.hq.one_lt).1 hqbgA0
  have halpha2 : 2 ≤ alpha := by have := c.hb; omega
  -- Apply check4a_ok!
  have h1 := allFrom_spec 4 6 _ check4a_ok b c.hb (by omega)
  have h2 := allFrom_spec 4 25 _ h1 a c.ha (by omega)
  simp only [check4a_ab] at h2
  have hmono : ∀ x y, x ≤ y → decide (y ^ (a - 3) < 8 * T ^ 4 && y < T) = true →
      decide (x ^ (a - 3) < 8 * T ^ 4 && x < T) = true := by
    intro x y hxy hy
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hy ⊢
    exact ⟨lt_of_le_of_lt (Nat.pow_le_pow_left hxy (a - 3)) hy.1, lt_of_le_of_lt hxy hy.2⟩
  rw [← c.hT] at h2
  have hp_lt_loop : p < 3 + 2 * (T / 2) := by have := c.Teven; omega
  have hcond : decide (p ^ (a - 3) < 8 * T ^ 4 && p < T) = true := by
    simp [hpa3, hpT]
  have h3 := allOddWhile_spec 3 (T / 2) _ _ hmono h2 p c.p3 hp_lt_loop (by have := c.hpo; omega) hcond
  rw [isPrimeB_of_prime c.hp, if_pos rfl] at h3
  have h4 := allFrom_spec 2 (b - 1) _ h3 alpha halpha2 (by omega)
  have h5 := noPowIn_spec (gs p a / Nat.gcd (gs p a) T) alpha (by omega) 25 (T + 1) (2 * p * T) h4
    q (by omega) (le_of_lt hq_le)
  rw [← c.hA] at h5
  exact h5 hA0eq.symm

/-! ## Section 6: Case 4b (`p < T < q < r` and `r ∣ A`, `¬ r ∣ B`) -/

def gsum2 (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => gsum2 x y k * x + y ^ k

theorem gsum2_mul (x y : ℕ) (hxy : y ≤ x) :
    ∀ m, (x - y) * gsum2 x y m = x ^ m - y ^ m
  | 0 => by simp [gsum2]
  | k + 1 => by
    have ih := gsum2_mul x y hxy k
    have hpow : y ^ k ≤ x ^ k := Nat.pow_le_pow_left hxy k
    have h1 : (x - y) * gsum2 x y (k + 1) = (x ^ k - y ^ k) * x + (x - y) * y ^ k := by
      rw [gsum2, mul_add, ← mul_assoc, ih]
    rw [h1]
    zify [hxy, hpow, Nat.pow_le_pow_left hxy (k + 1)]
    ring

theorem gsum2_mod (x y p : ℕ) (hmod : x % p = y % p) :
    ∀ m, (y * gsum2 x y m) % p = (m * y ^ m) % p
  | 0 => by simp [gsum2]
  | k + 1 => by
    have ih := gsum2_mod x y p hmod k
    rw [gsum2, mul_add, ← mul_assoc, Nat.add_mod, Nat.mul_mod, ih, hmod, ← Nat.mul_mod,
      ← Nat.add_mod]
    congr 1
    ring

theorem pow_mod_unique {p m k x y : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hpy : ¬ p ∣ y)
    (hxy : x % p = y % p) (hx : x ^ m % p ^ k = 1 % p ^ k) (hy : y ^ m % p ^ k = 1 % p ^ k) :
    x % p ^ k = y % p ^ k := by
  have aux : ∀ u v, v ≤ u → u % p = v % p → ¬ p ∣ v →
      u ^ m % p ^ k = v ^ m % p ^ k → u % p ^ k = v % p ^ k := by
    intro u v hvu huv hpv hpow
    have hdvd_pow : p ^ k ∣ u ^ m - v ^ m := by
      have h1 : v ^ m ≤ u ^ m := Nat.pow_le_pow_left hvu m
      exact (Nat.modEq_iff_dvd' h1).1 hpow.symm
    rw [← gsum2_mul u v hvu m] at hdvd_pow
    have hng : ¬ p ∣ gsum2 u v m := by
      intro hdiv
      have h1 : p ∣ v * gsum2 u v m := hdiv.mul_left v
      have h2 : (v * gsum2 u v m) % p = 0 := Nat.mod_eq_zero_of_dvd h1
      rw [gsum2_mod u v p huv m] at h2
      have h3 : p ∣ m * v ^ m := Nat.dvd_of_mod_eq_zero h2
      rcases hp.dvd_mul.1 h3 with h4 | h4
      · exact hpm h4
      · exact hpv (hp.dvd_of_dvd_pow h4)
    have hcop : Nat.Coprime (p ^ k) (gsum2 u v m) :=
      (hp.coprime_iff_not_dvd.2 hng).pow_left k
    have hdvd : p ^ k ∣ u - v := hcop.dvd_of_dvd_mul_right hdvd_pow
    exact ((Nat.modEq_iff_dvd' hvu).2 hdvd).symm
  rcases le_total y x with hle | hle
  · exact aux x y hle hxy hpy (by rw [hx, hy])
  · have hpx : ¬ p ∣ x := by
      intro h; exact hpy (Nat.dvd_of_mod_eq_zero (by rw [← hxy]; exact Nat.mod_eq_zero_of_dvd h))
    exact (aux y x hle hxy.symm hpx (by rw [hx, hy])).symm

theorem gs_mod_one {q p : ℕ} (hq : q % p = 1 % p) : ∀ b, gs q b % p = (b + 1) % p
  | 0 => by simp [gs]
  | k + 1 => by
    rw [gs, Nat.add_mod, Nat.mul_mod, gs_mod_one hq k, hq, ← Nat.mul_mod, ← Nat.add_mod]
    simp

theorem not_dvd_25_gs4 (q : ℕ) (hq : q % 5 = 1) : ¬ 25 ∣ gs q 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, q = 5 * m + 1 := ⟨q / 5, by omega⟩
  have e : gs (5 * m + 1) 4 = 5 + 25 * (2 * m + 10 * m ^ 2 + 25 * m ^ 3 + 25 * m ^ 4) := by
    simp [gs]; ring
  rw [e]; omega

theorem not_dvd_49_gs6 (q : ℕ) (hq : q % 7 = 1) : ¬ 49 ∣ gs q 6 := by
  obtain ⟨m, rfl⟩ : ∃ m, q = 7 * m + 1 := ⟨q / 7, by omega⟩
  have e : gs (7 * m + 1) 6 =
      7 + 49 * (3 * m + 35 * m ^ 2 + 245 * m ^ 3 + 1029 * m ^ 4 + 2401 * m ^ 5 + 2401 * m ^ 6) := by
    simp [gs]; ring
  rw [e]; omega

theorem prime_mod_of_pow_mod_one {p q m : ℕ} (hp : p.Prime) (hm : m.Prime)
    (hpq : ¬ p ∣ q) (hq1 : q % p ≠ 1) (hpow : p ∣ q ^ m - 1) : m ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hqz : (q : ZMod p) ≠ 0 := by
    intro h; exact hpq ((ZMod.natCast_eq_zero_iff q p).1 h)
  let u : (ZMod p)ˣ := Units.mk0 (q : ZMod p) hqz
  have hu1 : u ≠ 1 := by
    intro h
    have h1 : (q : ZMod p) = (1 : ℕ) := by
      have := congrArg Units.val h
      simpa [u] using this
    have h2 : q % p = 1 % p := (ZMod.natCast_eq_natCast_iff' q 1 p).1 h1
    have hp2 := hp.two_le
    rw [Nat.mod_eq_of_lt (show 1 < p by omega)] at h2
    exact hq1 h2
  have hum : u ^ m = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
    have h1 : (q ^ m : ℕ) ≡ 1 [MOD p] := by
      have hpos : 1 ≤ q ^ m := Nat.one_le_pow m q (by
        rcases Nat.eq_zero_or_pos q with rfl | h
        · exfalso; exact hpq (dvd_zero p)
        · exact h)
      exact ((Nat.modEq_iff_dvd' hpos).2 hpow).symm
    have h2 := (ZMod.natCast_eq_natCast_iff' (q ^ m) 1 p).2 h1
    simpa using h2
  have hord_dvd_m : orderOf u ∣ m := orderOf_dvd_of_pow_eq_one hum
  have hord_ne1 : orderOf u ≠ 1 := fun h => hu1 (orderOf_eq_one_iff.1 h)
  have hord_eq : orderOf u = m := (hm.eq_one_or_self_of_dvd _ hord_dvd_m).resolve_left hord_ne1
  have hord_card : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [hord_eq, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hord_card
  exact hord_card

theorem bound_a_4b4 : ∀ a : ℕ, 20 ≤ a → 8 * (10 * (a + 1)) ^ 6 ≤ 11 ^ (a - 5) := by
  intro a ha
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 20 := ⟨a - 20, by omega⟩
  clear ha
  rw [show x + 20 - 5 = x + 15 by omega, show x + 20 + 1 = x + 21 by omega]
  induction x with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 21 = k + 22 by omega, show k + 1 + 15 = (k + 15) + 1 by omega, pow_succ' 11 (k + 15)]
    have hstep : (k + 22) ^ 6 ≤ 11 * (k + 21) ^ 6 := by
      have h1 : (21 * (k + 22)) ^ 6 ≤ (22 * (k + 21)) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      have h2 : (22 : ℕ) ^ 6 ≤ 11 * 21 ^ 6 := by norm_num
      rw [mul_pow, mul_pow] at h1
      have h3 : 21 ^ 6 * (k + 22) ^ 6 ≤ 21 ^ 6 * (11 * (k + 21) ^ 6) := by
        calc 21 ^ 6 * (k + 22) ^ 6 ≤ 22 ^ 6 * (k + 21) ^ 6 := h1
          _ ≤ 11 * 21 ^ 6 * (k + 21) ^ 6 := Nat.mul_le_mul_right _ h2
          _ = 21 ^ 6 * (11 * (k + 21) ^ 6) := by ring
      exact Nat.le_of_mul_le_mul_left h3 (by norm_num)
    calc 8 * (10 * (k + 22)) ^ 6 = 8 * 10 ^ 6 * (k + 22) ^ 6 := by rw [mul_pow, mul_assoc]
      _ ≤ 8 * 10 ^ 6 * (11 * (k + 21) ^ 6) := Nat.mul_le_mul_left _ hstep
      _ = 11 * (8 * (10 * (k + 21)) ^ 6) := by rw [mul_pow]; ring
      _ ≤ 11 * 11 ^ (k + 15) := Nat.mul_le_mul_left 11 ih

theorem bound_a_4b6 : ∀ a : ℕ, 10 ≤ a → 8 * (14 * (a + 1)) ^ 4 ≤ 29 ^ (a - 3) := by
  intro a ha
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 10 := ⟨a - 10, by omega⟩
  clear ha
  rw [show x + 10 - 3 = x + 7 by omega, show x + 10 + 1 = x + 11 by omega]
  induction x with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 11 = k + 12 by omega, show k + 1 + 7 = (k + 7) + 1 by omega, pow_succ' 29 (k + 7)]
    have hstep : (k + 12) ^ 4 ≤ 29 * (k + 11) ^ 4 := by
      have h1 : (11 * (k + 12)) ^ 4 ≤ (12 * (k + 11)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h2 : (12 : ℕ) ^ 4 ≤ 29 * 11 ^ 4 := by norm_num
      rw [mul_pow, mul_pow] at h1
      have h3 : 11 ^ 4 * (k + 12) ^ 4 ≤ 11 ^ 4 * (29 * (k + 11) ^ 4) := by
        calc 11 ^ 4 * (k + 12) ^ 4 ≤ 12 ^ 4 * (k + 11) ^ 4 := h1
          _ ≤ 29 * 11 ^ 4 * (k + 11) ^ 4 := Nat.mul_le_mul_right _ h2
          _ = 11 ^ 4 * (29 * (k + 11) ^ 4) := by ring
      exact Nat.le_of_mul_le_mul_left h3 (by norm_num)
    calc 8 * (14 * (k + 12)) ^ 4 = 8 * 14 ^ 4 * (k + 12) ^ 4 := by rw [mul_pow, mul_assoc]
      _ ≤ 8 * 14 ^ 4 * (29 * (k + 11) ^ 4) := Nat.mul_le_mul_left _ hstep
      _ = 29 * (8 * (14 * (k + 11)) ^ 4) := by rw [mul_pow]; ring
      _ ≤ 29 * 29 ^ (k + 7) := Nat.mul_le_mul_left 29 ih

def powModAux (b m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, e, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      powModAux ((b * b) % m) m fuel (e / 2) acc'

def powMod (b e m : ℕ) : ℕ := powModAux (b % m) m 32 e (1 % m)

def isPowOfAux (p : ℕ) : ℕ → ℕ → Bool
  | 0, n => n == 1
  | fuel + 1, n =>
    if n == 1 then true
    else if n % p == 0 then isPowOfAux p fuel (n / p)
    else false

def isPowOf (n p : ℕ) : Bool :=
  if n == 0 || p ≤ 1 then false else isPowOfAux p 80 n

theorem isPowOfAux_of_pow (p : ℕ) (hp : 2 ≤ p) :
    ∀ fuel k, k ≤ fuel → isPowOfAux p fuel (p ^ k) = true
  | 0, k, hk => by
    have : k = 0 := by omega
    subst this; simp [isPowOfAux]
  | fuel + 1, 0, _ => by simp [isPowOfAux]
  | fuel + 1, k + 1, hk => by
    simp only [isPowOfAux]
    have hgt : 1 < p ^ (k + 1) := by
      calc 1 < p := by omega
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hne1 : (p ^ (k + 1) == 1) = false := beq_false_of_ne (by omega)
    have hmod : (p ^ (k + 1) % p == 0) = true := beq_iff_eq.2 (by rw [pow_succ]; exact Nat.mul_mod_left _ _)
    rw [hne1, if_neg Bool.false_ne_true, hmod, if_pos rfl]
    have hdiv : p ^ (k + 1) / p = p ^ k := by rw [pow_succ]; exact Nat.mul_div_cancel _ (by omega)
    rw [hdiv]
    exact isPowOfAux_of_pow p hp fuel k (by omega)

theorem isPowOf_of_pow {p k : ℕ} (hp : 2 ≤ p) (hk : k ≤ 80) : isPowOf (p ^ k) p = true := by
  simp only [isPowOf]
  have h1 : (p ^ k == 0) = false := beq_false_of_ne (by positivity)
  have h2 : decide (p ≤ 1) = false := by simp; omega
  simp only [h1, h2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact isPowOfAux_of_pow p hp 80 k hk

def findK0 (p lim : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, k, _ => k
  | fuel + 1, k, pk =>
    if lim < pk then k else findK0 p lim fuel (k + 1) (pk * p)

theorem findK0_spec (p lim : ℕ) (hp : 2 ≤ p) :
    ∀ fuel k pk, pk = p ^ k → lim < p ^ (k + fuel) →
      lim < p ^ (findK0 p lim fuel k pk) ∧
      (∀ j, lim < p ^ j → findK0 p lim fuel k pk ≤ j ∨ j < k)
  | 0, k, pk, hpk, hlim => by
    simp only [findK0, add_zero] at hlim ⊢
    exact ⟨hlim, fun j _ => by omega⟩
  | fuel + 1, k, pk, hpk, hlim => by
    simp only [findK0]
    split_ifs with h1
    · rw [hpk] at h1
      exact ⟨h1, fun j _ => by omega⟩
    · rw [hpk] at h1
      have hle : p ^ k ≤ lim := not_lt.1 h1
      have ih := findK0_spec p lim hp fuel (k + 1) (pk * p) (by rw [hpk, pow_succ])
        (by rwa [show k + 1 + fuel = k + (fuel + 1) by omega])
      refine ⟨ih.1, fun j hj => ?_⟩
      rcases ih.2 j hj with h | h
      · left; exact h
      · rcases Nat.eq_or_lt_of_le (show j ≤ k by omega) with rfl | hlt
        · omega
        · right; exact hlt

def liftAux (r0 m p inv : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | steps + 1, x, pk =>
    let pk' := pk * p
    let val := (x ^ m + pk' - 1) % pk'
    let q := (val / pk) % p
    let t := ((p - q) * inv) % p
    liftAux r0 m p inv steps (x + t * pk) pk'

def liftRoot (r0 m p k0 : ℕ) : ℕ :=
  let df := (m * (r0 ^ (m - 1) % p)) % p
  let inv := powMod df (p - 2) p
  liftAux r0 m p inv (k0 - 1) r0 p

def check4b_abp (a b p : ℕ) : Bool :=
  let T := 2 * (a + 1) * (b + 1)
  let m := b + 1
  let k0 := findK0 p (2 * p * T) 10 1 p
  let pk := p ^ k0
  allFrom 2 (p - 2) (fun r0 =>
    if r0 ^ m % p == 1 then
      let x := liftRoot r0 m p k0
      (x < pk) && (x % p == r0) && (x ^ m % pk == 1) &&
      (!(T < x && x < 2 * p * T && isPowOf (gs x b / Nat.gcd (gs x b) T) p))
    else true)

def check4b4 : Bool :=
  allFrom 4 16 (fun a =>
    let T := 2 * (a + 1) * 5
    allOddFrom 11 (T / 2) (fun p =>
      if p < T && p % 5 == 1 && isPrimeB p then check4b_abp a 4 p else true))

def check4b6 : Bool :=
  allFrom 4 6 (fun a =>
    let T := 2 * (a + 1) * 7
    allOddFrom 29 (T / 2) (fun p =>
      if p < T && p % 7 == 1 && isPrimeB p then check4b_abp a 6 p else true))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
theorem check4b4_ok : check4b4 = true := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
theorem check4b6_ok : check4b6 = true := by decide

set_option maxHeartbeats 1200000 in
theorem Ctx.kill_case4b {p q r a b T A B H : ℕ} (c : Ctx p q r a b T A B H)
    (hpT : p < T) (hqT : T < q) (hqr : q < r) (_hrA : r ∣ A) (hrnB : ¬ r ∣ B) : False := by
  have hq2pT : q < 2 * (p - 1) * T := c.case4_q_lt hpT hqT hqr
  have hq_le : q < 2 * p * T := by
    have h1 : (p - 1) * T ≤ p * T := Nat.mul_le_mul_right T (Nat.sub_le p 1)
    calc q < 2 * (p - 1) * T := hq2pT
      _ = 2 * ((p - 1) * T) := by ring
      _ ≤ 2 * (p * T) := Nat.mul_le_mul_left 2 h1
      _ = 2 * p * T := by ring
  have hBpT : B ∣ p ^ a * T := by
    have cop : Nat.Coprime B r := ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrnB).symm
    exact cop.dvd_of_dvd_mul_right (by rw [show p ^ a * T * r = p ^ a * r * T by ring]; exact c.B_dvd)
  have hB0dvd : B / Nat.gcd B T ∣ p ^ a := div_gcd_dvd c.Bpos hBpT
  obtain ⟨k, hka, hB0eq⟩ := (Nat.dvd_prime_pow c.hp).1 hB0dvd
  have hpk_gt_Tb : T ^ (b - 1) < p ^ k := by
    have hgcd_le : Nat.gcd B T ≤ T := Nat.gcd_le_right B c.Tpos
    have h1 : T ^ b < p ^ k * T := by
      calc T ^ b < q ^ b := Nat.pow_lt_pow_left hqT (by have := c.hb; omega)
        _ < B := c.Blt
        _ = B / Nat.gcd B T * Nat.gcd B T := (Nat.div_mul_cancel (Nat.gcd_dvd_left B T)).symm
        _ = p ^ k * Nat.gcd B T := by rw [hB0eq]
        _ ≤ p ^ k * T := Nat.mul_le_mul_left _ hgcd_le
    have h2 : T ^ (b - 1) * T < p ^ k * T := by
      have hb1 : b - 1 + 1 = b := by have := c.hb; omega
      rwa [← pow_succ, hb1]
    exact Nat.lt_of_mul_lt_mul_right h2
  have hpk_gt_2pT : 2 * p * T < p ^ k := by
    have hT50 := c.T50
    have h1 : 2 * p * T < T ^ 3 := by
      calc 2 * p * T < 2 * T * T := by nlinarith [c.Tpos]
        _ = 2 * T ^ 2 := by ring
        _ < T * T ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos c.Tpos 2)
        _ = T ^ 3 := by ring
    have h2 : T ^ 3 ≤ T ^ (b - 1) := Nat.pow_le_pow_right c.Tpos (by have := c.hb; omega)
    omega
  have hpk_dvd_B : p ^ k ∣ B := by
    rw [← hB0eq]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left B T)
  -- Narrow b to {4, 5, 6} and get bounds on q and p^a
  have hshape : (b ≤ 5 ∧ q ^ (b - 1) < 2 * p ^ 2 * T ^ 2 ∧ p ^ a < 8 * p ^ 5 * T ^ 6) ∨
      (b ≤ 6 ∧ q ^ (b - 2) < 2 * p * T ^ 3 ∧ p ^ (a - 3) < 8 * T ^ 4) := by
    rcases lt_trichotomy (p ^ (a + 1)) (q ^ (b + 1)) with hXY | hXY | hXY
    · obtain ⟨k1, k2⟩ := c.key hXY
      rcases k2 with k2 | k2
      · exfalso
        have hpa : p ^ a < 2 * q * T := lt_of_lt_of_le k2 (Nat.mul_le_mul_left _ (le_of_lt c.HT))
        have hqb : q ^ b < 2 * q * T ^ 2 := by
          calc q ^ b < B := c.Blt
            _ ≤ p ^ a * T := Nat.le_of_dvd (Nat.mul_pos (pow_pos c.hp.pos a) c.Tpos) hBpT
            _ ≤ 2 * q * T * T := Nat.mul_le_mul_right T (le_of_lt hpa)
            _ = 2 * q * T ^ 2 := by ring
        have h1 : 2 * q * T ^ 2 < 2 * q ^ 3 := by
          have : T ^ 2 < q ^ 2 := Nat.pow_lt_pow_left hqT (by omega)
          nlinarith [c.q3]
        have h2 : 3 * q ^ 3 ≤ q ^ b := by
          have : q ^ 4 ≤ q ^ b := Nat.pow_le_pow_right c.hq.pos c.hb
          calc 3 * q ^ 3 ≤ q * q ^ 3 := Nat.mul_le_mul_right _ c.q3
            _ = q ^ 4 := by ring
            _ ≤ q ^ b := this
        omega
      · right
        have hr1 : r + 1 ≤ p * q * T :=
          le_trans (le_of_lt k2)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1)))
        have hpa : p ^ a < 2 * p * q ^ 2 * T ^ 2 := by
          have h1 : p ^ a < 2 * q * (p * q * T) * T :=
            lt_of_lt_of_le k1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr1) (le_of_lt c.HT))
          linarith
        have hpa3 : p ^ (a - 3) < 8 * T ^ 4 := by
          have ha3 : a - 3 + 3 = a := by have := c.ha; omega
          have h1 : p ^ (a - 3) * p ^ 3 < 8 * T ^ 4 * p ^ 3 := by
            rw [← pow_add, ha3]
            calc p ^ a < 2 * p * q ^ 2 * T ^ 2 := hpa
              _ ≤ 2 * p * (2 * p * T) ^ 2 * T ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hq_le) 2))
              _ = 8 * T ^ 4 * p ^ 3 := by ring
          exact Nat.lt_of_mul_lt_mul_right h1
        have hqb2 : q ^ (b - 2) < 2 * p * T ^ 3 := by
          have hb2 : b - 2 + 2 = b := by have := c.hb; omega
          have h1 : q ^ (b - 2) * q ^ 2 < 2 * p * T ^ 3 * q ^ 2 := by
            rw [← pow_add, hb2]
            calc q ^ b < B := c.Blt
              _ ≤ p ^ a * T := Nat.le_of_dvd (Nat.mul_pos (pow_pos c.hp.pos a) c.Tpos) hBpT
              _ ≤ (2 * p * q ^ 2 * T ^ 2) * T := Nat.mul_le_mul_right T (le_of_lt hpa)
              _ = 2 * p * T ^ 3 * q ^ 2 := by ring
          exact Nat.lt_of_mul_lt_mul_right h1
        have hb6 : b ≤ 6 := by
          by_contra hc
          have hb7 : 7 ≤ b := by omega
          have h1 : T ^ 5 < q ^ (b - 2) :=
            lt_of_lt_of_le (Nat.pow_lt_pow_left hqT (by omega))
              (Nat.pow_le_pow_right c.hq.pos (by omega))
          have hT50 := c.T50
          have h2 : 2 * p * T ^ 3 < T ^ 5 := by
            calc 2 * p * T ^ 3 < 2 * T * T ^ 3 := by nlinarith [pow_pos c.Tpos 3]
              _ < T * T * T ^ 3 := by nlinarith [pow_pos c.Tpos 4]
              _ = T ^ 5 := by ring
          omega
        exact ⟨hb6, hqb2, hpa3⟩
    · exfalso
      have h' : p ∣ q ^ (b + 1) := by rw [← hXY]; exact dvd_pow_self p (by omega)
      exact c.hpq ((Nat.prime_dvd_prime_iff_eq c.hp c.hq).1 (c.hp.dvd_of_dvd_pow h'))
    · obtain ⟨k1, k2⟩ := c.swap.key hXY
      rcases k2 with k2 | k2
      · exfalso
        have hqb : q ^ b < 2 * p * T := lt_of_lt_of_le k2 (Nat.mul_le_mul_left _ (le_of_lt c.HT))
        have h1 : 2 * p * T < 2 * q ^ 2 := by
          have : p * T < q * q := Nat.mul_lt_mul'' (lt_trans hpT hqT) hqT
          nlinarith
        have h2 : 3 * q ^ 2 ≤ q ^ b := by
          have : q ^ 4 ≤ q ^ b := Nat.pow_le_pow_right c.hq.pos c.hb
          calc 3 * q ^ 2 ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_right _ (by nlinarith [c.q3])
            _ = q ^ 4 := by ring
            _ ≤ q ^ b := this
        omega
      · left
        have hr1 : r + 1 ≤ q * p * T :=
          le_trans (le_of_lt k2)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le q 1) (Nat.sub_le p 1)))
        have hqb : q ^ b < 2 * p ^ 2 * q * T ^ 2 := by
          have h1 : q ^ b < 2 * p * (q * p * T) * T :=
            lt_of_lt_of_le k1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr1) (le_of_lt c.HT))
          linarith
        have hqb1 : q ^ (b - 1) < 2 * p ^ 2 * T ^ 2 := by
          have hb1 : b - 1 + 1 = b := by have := c.hb; omega
          have h1 : q ^ (b - 1) * q < 2 * p ^ 2 * T ^ 2 * q := by
            rw [← pow_succ, hb1]; linarith
          exact Nat.lt_of_mul_lt_mul_right h1
        have hb5 : b ≤ 5 := by
          by_contra hc
          have hb6 : 6 ≤ b := by omega
          have h1 : T ^ 5 < q ^ (b - 1) :=
            lt_of_lt_of_le (Nat.pow_lt_pow_left hqT (by omega))
              (Nat.pow_le_pow_right c.hq.pos (by omega))
          have h2 : 2 * p ^ 2 * T ^ 2 < T ^ 5 := by
            have hp2 : p ^ 2 < T ^ 2 := Nat.pow_lt_pow_left hpT (by omega)
            have hT50 := c.T50
            calc 2 * p ^ 2 * T ^ 2 < 2 * T ^ 2 * T ^ 2 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp2 (by omega)) (pow_pos c.Tpos 2)
              _ = 2 * T ^ 4 := by ring
              _ < T * T ^ 4 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos c.Tpos 4)
              _ = T ^ 5 := by ring
          omega
        have hpa : p ^ a < 8 * p ^ 5 * T ^ 6 := by
          calc p ^ a < A := c.Alt
            _ ≤ q ^ b * r * T :=
              Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (pow_pos c.hq.pos b) c.hr.pos) c.Tpos) c.A_dvd
            _ ≤ (2 * p ^ 2 * q * T ^ 2) * (q * p * T) * T :=
              Nat.mul_le_mul_right T (Nat.mul_le_mul (le_of_lt hqb) (by omega))
            _ = 2 * p ^ 3 * q ^ 2 * T ^ 4 := by ring
            _ ≤ 2 * p ^ 3 * (2 * p * T) ^ 2 * T ^ 4 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hq_le) 2))
            _ = 8 * p ^ 5 * T ^ 6 := by ring
        exact ⟨hb5, hqb1, hpa⟩
  -- Eliminate b = 5 purely algebraically!
  have hb_ne5 : b ≠ 5 := by
    intro hb5
    subst hb5
    have hBfac : B = (q + 1) * (q ^ 2 - q + 1) * (q ^ 2 + q + 1) := by
      rw [c.hB]
      have hq3 := c.q3
      zify [show q ≤ q ^ 2 by nlinarith]
      simp [gs]; ring
    have hpkT4 : T ^ 4 < p ^ k := by simpa using hpk_gt_Tb
    have hq2_bound : q ^ 2 + q + 1 < T ^ 4 := by
      have hT50 := c.T50
      have hq3 := c.q3
      rcases hshape with ⟨_, hqb1, _⟩ | ⟨_, hqb2, _⟩
      · have hq4 : q ^ 4 < 2 * T ^ 4 := by
          have hp2 : p ^ 2 < T ^ 2 := Nat.pow_lt_pow_left hpT (by omega)
          have : q ^ 4 < 2 * p ^ 2 * T ^ 2 := hqb1
          nlinarith [pow_pos c.Tpos 2]
        have hsq : (q ^ 2 + q + 1) ^ 2 < (T ^ 4) ^ 2 := by
          have h1 : q ^ 2 + q + 1 ≤ 2 * q ^ 2 := by nlinarith
          have hT4 : 50 ^ 4 ≤ T ^ 4 := Nat.pow_le_pow_left hT50 4
          calc (q ^ 2 + q + 1) ^ 2 ≤ (2 * q ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
            _ = 4 * q ^ 4 := by ring
            _ < 4 * (2 * T ^ 4) := Nat.mul_lt_mul_of_pos_left hq4 (by omega)
            _ = 8 * T ^ 4 := by ring
            _ < T ^ 4 * T ^ 4 := by nlinarith [pow_pos c.Tpos 4]
            _ = (T ^ 4) ^ 2 := by ring
        nlinarith
      · have hq3b : q ^ 3 < 2 * T ^ 4 := by
          have : q ^ 3 < 2 * p * T ^ 3 := hqb2
          nlinarith [pow_pos c.Tpos 3]
        have hcu : (q ^ 2 + q + 1) ^ 3 < (T ^ 4) ^ 3 := by
          have h1 : q ^ 2 + q + 1 ≤ 2 * q ^ 2 := by nlinarith
          have hT4 : 50 ^ 4 ≤ T ^ 4 := Nat.pow_le_pow_left hT50 4
          calc (q ^ 2 + q + 1) ^ 3 ≤ (2 * q ^ 2) ^ 3 := Nat.pow_le_pow_left h1 3
            _ = 8 * (q ^ 3) ^ 2 := by ring
            _ < 8 * (2 * T ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hq3b (by omega)) (by omega)
            _ = 32 * T ^ 8 := by ring
            _ < T ^ 4 * T ^ 8 := by nlinarith [pow_pos c.Tpos 8]
            _ = (T ^ 4) ^ 3 := by ring
        by_contra hge
        have := Nat.pow_le_pow_left (not_lt.1 hge) 3
        omega
    -- Check p = 3 vs p ≥ 5
    by_cases hp3 : p = 3
    · subst hp3
      have hq3mod : q % 3 = 1 ∨ q % 3 = 2 := by
        have : ¬ 3 ∣ q := fun h => c.hpq ((Nat.prime_dvd_prime_iff_eq c.hp c.hq).1 h)
        omega
      rcases hq3mod with h1 | h2
      · obtain ⟨m, rfl⟩ : ∃ m, q = 3 * m + 1 := ⟨q / 3, by omega⟩
        have hc1 : Nat.Coprime 3 (3 * m + 1 + 1) :=
          (Nat.Prime.coprime_iff_not_dvd c.hp).2 (by omega)
        have hc2 : Nat.Coprime 3 ((3 * m + 1) ^ 2 - (3 * m + 1) + 1) := by
          have e : (3 * m + 1) ^ 2 - (3 * m + 1) + 1 = 9 * m ^ 2 + 3 * m + 1 := by
            zify [show 3 * m + 1 ≤ (3 * m + 1) ^ 2 by nlinarith]; ring
          rw [e]; exact (Nat.Prime.coprime_iff_not_dvd c.hp).2 (by omega)
        have h9 : ¬ 9 ∣ (3 * m + 1) ^ 2 + (3 * m + 1) + 1 := by
          have e : (3 * m + 1) ^ 2 + (3 * m + 1) + 1 = 9 * m ^ 2 + 9 * m + 3 := by ring
          rw [e]; omega
        have hdvd : 3 ^ k ∣ (3 * m + 1) ^ 2 + (3 * m + 1) + 1 := by
          rw [hBfac] at hpk_dvd_B
          have hcop : Nat.Coprime (3 ^ k) ((3 * m + 1 + 1) * ((3 * m + 1) ^ 2 - (3 * m + 1) + 1)) :=
            (hc1.mul_right hc2).pow_left k
          exact hcop.dvd_of_dvd_mul_left hpk_dvd_B
        have hk2 : 2 ≤ k := by
          by_contra hc
          have : 3 ^ k ≤ 3 := by
            rcases k with _ | _ | k <;> simp at hc ⊢
          have hT50 := c.T50
          have : 50 ^ 4 ≤ T ^ 4 := Nat.pow_le_pow_left hT50 4
          omega
        exact h9 ((show 9 ∣ 3 ^ k from by
          rw [show (9 : ℕ) = 3 ^ 2 by norm_num]; exact pow_dvd_pow 3 hk2).trans hdvd)
      · obtain ⟨m, rfl⟩ : ∃ m, q = 3 * m + 2 := ⟨q / 3, by omega⟩
        have hc3 : Nat.Coprime 3 ((3 * m + 2) ^ 2 + (3 * m + 2) + 1) := by
          have e : (3 * m + 2) ^ 2 + (3 * m + 2) + 1 = 9 * m ^ 2 + 15 * m + 7 := by ring
          rw [e]; exact (Nat.Prime.coprime_iff_not_dvd c.hp).2 (by omega)
        have h9 : ¬ 9 ∣ (3 * m + 2) ^ 2 - (3 * m + 2) + 1 := by
          have e : (3 * m + 2) ^ 2 - (3 * m + 2) + 1 = 9 * m ^ 2 + 9 * m + 3 := by
            zify [show 3 * m + 2 ≤ (3 * m + 2) ^ 2 by nlinarith]; ring
          rw [e]; omega
        have hdvd : 3 ^ k ∣ (3 * m + 2 + 1) * ((3 * m + 2) ^ 2 - (3 * m + 2) + 1) := by
          rw [hBfac] at hpk_dvd_B
          exact (hc3.pow_left k).dvd_of_dvd_mul_right hpk_dvd_B
        have hdiv3 : 3 ^ (k - 1) ∣ 3 * m + 2 + 1 := by
          have hgcd : Nat.gcd (3 ^ k) ((3 * m + 2) ^ 2 - (3 * m + 2) + 1) ∣ 3 := by
            obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (3 ^ k) ((3 * m + 2) ^ 2 - (3 * m + 2) + 1))
            rcases j with _ | _ | j
            · rw [hj]; simp
            · rw [hj]; simp
            · exfalso
              have : 9 ∣ (3 * m + 2) ^ 2 - (3 * m + 2) + 1 := by
                have h1 := Nat.gcd_dvd_right (3 ^ k) ((3 * m + 2) ^ 2 - (3 * m + 2) + 1)
                rw [hj] at h1
                exact (show 9 ∣ 3 ^ (j + 2) by
                  rw [show (9 : ℕ) = 3 ^ 2 by norm_num]; exact pow_dvd_pow 3 (by omega)).trans h1
              exact h9 this
          have h1 := div_gcd_dvd (pow_pos (by omega) k) hdvd
          have hk1 : 1 ≤ k := by
            by_contra hc; have hk0 : k = 0 := by omega
            rw [hk0] at hpkT4; have hT50 := c.T50; have : 50 ^ 4 ≤ T ^ 4 := Nat.pow_le_pow_left hT50 4; omega
          have hle3 : Nat.gcd (3 ^ k) ((3 * m + 2) ^ 2 - (3 * m + 2) + 1) ≤ 3 :=
            Nat.le_of_dvd (by omega) hgcd
          obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow c.hp).1
            (Nat.gcd_dvd_left (3 ^ k) ((3 * m + 2) ^ 2 - (3 * m + 2) + 1))
          have hj1 : j ≤ 1 := by
            rw [hj] at hle3
            by_contra hc
            have h2 : 2 ≤ j := by omega
            have : 9 ≤ 3 ^ j := by
              rw [show (9 : ℕ) = 3 ^ 2 by norm_num]; exact Nat.pow_le_pow_right (by omega) h2
            omega
          rw [hj, Nat.pow_div hjle (by omega)] at h1
          exact (pow_dvd_pow 3 (by omega : k - 1 ≤ k - j)).trans h1
        have hle : 3 ^ (k - 1) ≤ 3 * m + 2 + 1 := Nat.le_of_dvd (by omega) hdiv3
        have hk1 : 1 ≤ k := by
          by_contra hc; have hk0 : k = 0 := by omega
          rw [hk0] at hpkT4; have hT50 := c.T50; have : 50 ^ 4 ≤ T ^ 4 := Nat.pow_le_pow_left hT50 4; omega
        have h3k : 3 ^ k ≤ 3 * (3 * m + 2 + 1) := by
          calc 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
            _ ≤ 3 * (3 * m + 2 + 1) := Nat.mul_le_mul_left 3 hle
        have hT50 := c.T50
        have h3m_lt : 3 * (3 * m + 2 + 1) < T ^ 4 := by
          have : 3 * m + 2 < 6 * T := by linarith [hq_le]
          have : 50 ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left hT50 3
          have : T ^ 4 = T ^ 3 * T := by ring
          nlinarith
        omega
    · -- p ≠ 3: the three factors of B cannot share p!
      have hp5 : 5 ≤ p := by have := c.p3; have := c.hpo; omega
      have h12 : ¬ (p ∣ q + 1 ∧ p ∣ q ^ 2 - q + 1) := by
        rintro ⟨h1, h2⟩
        have e : q ^ 2 - q + 1 + 2 * (q + 1) = (q + 1) * q + 3 := by
          zify [show q ≤ q ^ 2 by nlinarith [c.q3]]; ring
        have h3 : p ∣ 3 := by
          have hl : p ∣ q ^ 2 - q + 1 + 2 * (q + 1) := dvd_add h2 (h1.mul_left 2)
          rw [e] at hl
          exact (Nat.dvd_add_right (h1.mul_right q)).1 hl
        have := Nat.le_of_dvd (by omega) h3
        omega
      have h13 : ¬ (p ∣ q + 1 ∧ p ∣ q ^ 2 + q + 1) := by
        rintro ⟨h1, h2⟩
        have e : q ^ 2 + q + 1 = (q + 1) * q + 1 := by ring
        rw [e] at h2
        have h3 : p ∣ 1 := (Nat.dvd_add_right (h1.mul_right q)).1 h2
        exact c.hp.not_dvd_one h3
      have h23 : ¬ (p ∣ q ^ 2 - q + 1 ∧ p ∣ q ^ 2 + q + 1) := by
        rintro ⟨h1, h2⟩
        have e : (q ^ 2 - q + 1) + 2 * q = q ^ 2 + q + 1 := by
          zify [show q ≤ q ^ 2 by nlinarith [c.q3]]; ring
        have h3 : p ∣ 2 * q := (Nat.dvd_add_right h1).1 (by rw [e]; exact h2)
        rcases c.hp.dvd_mul.1 h3 with h4 | h4
        · have := Nat.le_of_dvd (by omega) h4; omega
        · exact c.hpq ((Nat.prime_dvd_prime_iff_eq c.hp c.hq).1 h4)
      have hpk_one : p ^ k ∣ q + 1 ∨ p ^ k ∣ q ^ 2 - q + 1 ∨ p ^ k ∣ q ^ 2 + q + 1 := by
        rw [hBfac] at hpk_dvd_B
        by_cases d1 : p ∣ q + 1
        · left
          have c2 : Nat.Coprime (p ^ k) (q ^ 2 - q + 1) :=
            (c.hp.coprime_iff_not_dvd.2 (fun h => h12 ⟨d1, h⟩)).pow_left k
          have c3 : Nat.Coprime (p ^ k) (q ^ 2 + q + 1) :=
            (c.hp.coprime_iff_not_dvd.2 (fun h => h13 ⟨d1, h⟩)).pow_left k
          exact (c2.mul_right c3).dvd_of_dvd_mul_right (by
            rw [mul_assoc] at hpk_dvd_B; exact hpk_dvd_B)
        · by_cases d2 : p ∣ q ^ 2 - q + 1
          · right; left
            have c1 : Nat.Coprime (p ^ k) (q + 1) := (c.hp.coprime_iff_not_dvd.2 d1).pow_left k
            have c3 : Nat.Coprime (p ^ k) (q ^ 2 + q + 1) :=
              (c.hp.coprime_iff_not_dvd.2 (fun h => h23 ⟨d2, h⟩)).pow_left k
            exact (c1.mul_right c3).dvd_of_dvd_mul_left (by
              rw [show (q + 1) * (q ^ 2 + q + 1) * (q ^ 2 - q + 1) =
                (q + 1) * (q ^ 2 - q + 1) * (q ^ 2 + q + 1) by ring]
              exact hpk_dvd_B)
          · right; right
            have c1 : Nat.Coprime (p ^ k) (q + 1) := (c.hp.coprime_iff_not_dvd.2 d1).pow_left k
            have c2 : Nat.Coprime (p ^ k) (q ^ 2 - q + 1) := (c.hp.coprime_iff_not_dvd.2 d2).pow_left k
            exact (c1.mul_right c2).dvd_of_dvd_mul_left hpk_dvd_B
      rcases hpk_one with hd | hd | hd
      · have hle : p ^ k ≤ q + 1 := Nat.le_of_dvd (by omega) hd
        omega
      · have hle : p ^ k ≤ q ^ 2 - q + 1 := Nat.le_of_dvd (by nlinarith [c.q3]) hd
        have : q ^ 2 - q + 1 ≤ q ^ 2 + q + 1 := by omega
        omega
      · have hle : p ^ k ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by nlinarith [c.q3]) hd
        omega
  -- Now b = 4 or b = 6!
  have hb46 : b = 4 ∨ b = 6 := by
    have := c.hb
    rcases hshape with ⟨hb5, _, _⟩ | ⟨hb6, _, _⟩ <;> omega
  have hqmod_ne1 : ∀ (m : ℕ), b + 1 = m → (m = 5 ∨ m = 7) → q % p ≠ 1 := by
    intro m hm hm57 hq1
    have h1 : B % p = m % p := by
      rw [c.hB, ← hm]
      exact gs_mod_one (by rw [hq1, Nat.mod_eq_of_lt c.hp.one_lt]) b
    have hk1 : 1 ≤ k := by
      by_contra hc; have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hpk_gt_2pT; have := c.T50; have := c.p3; nlinarith
    have hpB : p ∣ B := (by simpa using pow_dvd_pow p hk1 : p ∣ p ^ k).trans hpk_dvd_B
    have hpm : p ∣ m := Nat.dvd_of_mod_eq_zero (by rw [← h1]; exact Nat.mod_eq_zero_of_dvd hpB)
    have hmprime : m.Prime := by rcases hm57 with rfl | rfl <;> norm_num
    have hpeq : p = m := (Nat.prime_dvd_prime_iff_eq c.hp hmprime).1 hpm
    have hk2 : 2 ≤ k := by
      by_contra hc
      have : p ^ k ≤ p := by
        have hp1 := c.hp.pos
        rcases k with _ | _ | k
        · simp; omega
        · simp
        · omega
      have := c.T50
      nlinarith
    have hp2B : p * p ∣ B := by
      rw [← sq]; exact (pow_dvd_pow p hk2).trans hpk_dvd_B
    rcases hm57 with rfl | rfl
    · have hb4 : b = 4 := by omega
      subst hb4; subst hpeq
      rw [c.hB] at hp2B
      exact not_dvd_25_gs4 q hq1 hp2B
    · have hb6 : b = 6 := by omega
      subst hb6; subst hpeq
      rw [c.hB] at hp2B
      exact not_dvd_49_gs6 q hq1 hp2B
  have hpk_dvd_qm : p ^ k ∣ q ^ (b + 1) - 1 := by
    have h1 : (q - 1) * B = q ^ (b + 1) - 1 := by have := c.geomB; omega
    rw [← h1]; exact hpk_dvd_B.mul_left (q - 1)
  have hqpow_mod : q ^ (b + 1) % p ^ k = 1 % p ^ k := by
    have hpos : 1 ≤ q ^ (b + 1) := Nat.one_le_pow (b + 1) q c.hq.pos
    exact ((Nat.modEq_iff_dvd' hpos).2 hpk_dvd_qm).symm
  have hnpq : ¬ p ∣ q := fun h => c.hpq ((Nat.prime_dvd_prime_iff_eq c.hp c.hq).1 h)
  have hk1 : 1 ≤ k := by
    by_contra hc; have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hpk_gt_2pT; have := c.T50; have := c.p3; nlinarith
  have hp_dvd_qm : p ∣ q ^ (b + 1) - 1 := (by simpa using pow_dvd_pow p hk1 : p ∣ p ^ k).trans hpk_dvd_qm
  -- Helper to close using check4b_abp
  have finish : ∀ (hb_eq : b = 4 ∨ b = 6), 11 ≤ p → a ≤ 19 → q % p ≠ 1 →
      ¬ p ∣ (b + 1) → check4b_abp a b p = true → False := by
    intro hb_eq hp11 ha19 hq1 hnpm hchk
    simp only [check4b_abp] at hchk
    rw [← c.hT] at hchk
    set k0 := findK0 p (2 * p * T) 10 1 p with hk0_def
    have hT280 : T ≤ 280 := by
      rw [c.hT]; rcases hb_eq with rfl | rfl <;> omega
    have hlim_lt : 2 * p * T < p ^ (1 + 10) := by
      have h1 : 2 * p * T < 2 * 280 * 280 := by nlinarith
      have h2 : 2 * 280 * 280 < 11 ^ 11 := by norm_num
      have h3 : 11 ^ 11 ≤ p ^ 11 := Nat.pow_le_pow_left hp11 11
      rw [show (1 : ℕ) + 10 = 11 by rfl]
      omega
    obtain ⟨hk0_gt, hk0_min⟩ := findK0_spec p (2 * p * T) (by omega) 10 1 p (by simp) hlim_lt
    have hk0_le_k : k0 ≤ k := by
      rcases hk0_min k hpk_gt_2pT with h | h
      · exact h
      · omega
    have hpk0_dvd : p ^ k0 ∣ q ^ (b + 1) - 1 := (pow_dvd_pow p hk0_le_k).trans hpk_dvd_qm
    have hqpow_k0 : q ^ (b + 1) % p ^ k0 = 1 % p ^ k0 := by
      have hpos : 1 ≤ q ^ (b + 1) := Nat.one_le_pow (b + 1) q c.hq.pos
      exact ((Nat.modEq_iff_dvd' hpos).2 hpk0_dvd).symm
    set r0 := q % p with hr0_def
    have hr0_pos : 1 ≤ r0 := by
      by_contra hc
      have : q % p = 0 := by omega
      exact hnpq (Nat.dvd_of_mod_eq_zero this)
    have hr0_ge2 : 2 ≤ r0 := by omega
    have hr0_lt : r0 < p := Nat.mod_lt q c.hp.pos
    have h1 := allFrom_spec 2 (p - 2) _ hchk r0 hr0_ge2 (by omega)
    have hr0_pow : (r0 ^ (b + 1) % p == 1) = true := by
      refine beq_iff_eq.2 ?_
      have hpos : 1 ≤ q ^ (b + 1) := Nat.one_le_pow (b + 1) q c.hq.pos
      have hmod1 : q ^ (b + 1) % p = 1 % p := ((Nat.modEq_iff_dvd' hpos).2 hp_dvd_qm).symm
      rw [Nat.mod_eq_of_lt c.hp.one_lt] at hmod1
      rw [hr0_def, ← Nat.pow_mod, hmod1]
    rw [hr0_pow, if_pos rfl] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at h1
    obtain ⟨⟨⟨hx_lt, hx_mod⟩, hx_pow⟩, hx_bad⟩ := h1
    set x := liftRoot r0 (b + 1) p k0
    have hpk0_gt1 : 1 < p ^ k0 := by have := c.T50; have := c.p3; nlinarith
    have hx_pow' : x ^ (b + 1) % p ^ k0 = 1 % p ^ k0 := by
      rw [Nat.mod_eq_of_lt hpk0_gt1]; exact hx_pow
    have huniq : x % p ^ k0 = q % p ^ k0 :=
      pow_mod_unique c.hp hnpm hnpq hx_mod hx_pow' hqpow_k0
    have hxq : x = q := by
      rw [Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt (lt_trans hq_le hk0_gt)] at huniq
      exact huniq
    rw [hxq] at hx_bad
    have hBpow : isPowOf (gs q b / Nat.gcd (gs q b) T) p = true := by
      rw [← c.hB, hB0eq]
      exact isPowOf_of_pow (by omega) (by omega)
    have htrue : (decide (T < q) && decide (q < 2 * p * T) && isPowOf (gs q b / Nat.gcd (gs q b) T) p) = true := by
      simp [hqT, hq_le, hBpow]
    rw [htrue] at hx_bad
    exact Bool.noConfusion hx_bad
  rcases hb46 with rfl | rfl
  · -- b = 4
    have hq1 : q % p ≠ 1 := hqmod_ne1 5 rfl (Or.inl rfl)
    have h5p : 5 ∣ p - 1 := prime_mod_of_pow_mod_one c.hp (by norm_num) hnpq hq1 hp_dvd_qm
    have hpmod5 : p % 5 = 1 := by have := c.p3; omega
    have hp11 : 11 ≤ p := by have := c.p3; have := c.hpo; omega
    have ha19 : a ≤ 19 := by
      by_contra hc
      have ha20 : 20 ≤ a := by omega
      have hT10 : T = 10 * (a + 1) := by rw [c.hT]; ring
      have h1 := bound_a_4b4 a ha20
      have h2 : 11 ^ (a - 5) ≤ p ^ (a - 5) := Nat.pow_le_pow_left hp11 (a - 5)
      rcases hshape with ⟨_, _, hpa⟩ | ⟨_, _, hpa3⟩
      · have ha5 : a - 5 + 5 = a := by omega
        have h3 : p ^ (a - 5) * p ^ 5 < 8 * T ^ 6 * p ^ 5 := by
          rw [← pow_add, ha5]; linarith
        have h4 : p ^ (a - 5) < 8 * T ^ 6 := Nat.lt_of_mul_lt_mul_right h3
        rw [hT10] at h4
        omega
      · have h3 : p ^ (a - 5) ≤ p ^ (a - 3) := Nat.pow_le_pow_right c.hp.pos (by omega)
        have h4 : 8 * T ^ 4 ≤ 8 * T ^ 6 :=
          Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right c.Tpos (by omega))
        rw [hT10] at h4 hpa3
        omega
    have h1 := allFrom_spec 4 16 _ check4b4_ok a c.ha (by omega)
    have h2 := allOddFrom_spec 11 (2 * (a + 1) * 5 / 2) _ h1 p hp11
      (by have : T = 2 * (a + 1) * 5 := c.hT; omega) (by have := c.hpo; omega)
    have hcond : (p < 2 * (a + 1) * 5 && p % 5 == 1 && isPrimeB p) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨by rwa [← c.hT], hpmod5⟩, isPrimeB_of_prime c.hp⟩
    rw [hcond, if_pos rfl] at h2
    exact finish (Or.inl rfl) hp11 ha19 hq1 (fun h => by have := Nat.le_of_dvd (by omega) h; omega) h2
  · -- b = 6
    have hq1 : q % p ≠ 1 := hqmod_ne1 7 rfl (Or.inr rfl)
    have h7p : 7 ∣ p - 1 := prime_mod_of_pow_mod_one c.hp (by norm_num) hnpq hq1 hp_dvd_qm
    have hpmod7 : p % 7 = 1 := by have := c.p3; omega
    have hp29 : 29 ≤ p := by
      have hp3 := c.p3; have hpo := c.hpo
      have hp_ne15 : p ≠ 15 := fun h => by have hp' := c.hp; rw [h] at hp'; norm_num at hp'
      omega
    have ha9 : a ≤ 9 := by
      by_contra hc
      have ha10 : 10 ≤ a := by omega
      have hT14 : T = 14 * (a + 1) := by rw [c.hT]; ring
      have h1 := bound_a_4b6 a ha10
      have h2 : 29 ^ (a - 3) ≤ p ^ (a - 3) := Nat.pow_le_pow_left hp29 (a - 3)
      rcases hshape with ⟨hb5, _, _⟩ | ⟨_, _, hpa3⟩
      · omega
      · rw [hT14] at hpa3
        omega
    have h1 := allFrom_spec 4 6 _ check4b6_ok a c.ha (by omega)
    have h2 := allOddFrom_spec 29 (2 * (a + 1) * 7 / 2) _ h1 p hp29
      (by have : T = 2 * (a + 1) * 7 := c.hT; omega) (by have := c.hpo; omega)
    have hcond : (p < 2 * (a + 1) * 7 && p % 7 == 1 && isPrimeB p) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨by rwa [← c.hT], hpmod7⟩, isPrimeB_of_prime c.hp⟩
    rw [hcond, if_pos rfl] at h2
    exact finish (Or.inr rfl) (by omega) (by omega) hq1 (fun h => by have := Nat.le_of_dvd (by omega) h; omega) h2

/-! ## Section 7: Cases 5 & 6 (`p < T` and `q < T`) -/

theorem grow56_step (x : ℕ) : (x + 82) ^ 20 ≤ 3 * (x + 81) ^ 20 := by
  have h1 : (81 * (x + 82)) ^ 20 ≤ (82 * (x + 81)) ^ 20 := Nat.pow_le_pow_left (by omega) 20
  have h2 : (82 : ℕ) ^ 20 ≤ 3 * 81 ^ 20 := by norm_num
  rw [mul_pow, mul_pow] at h1
  have h3 : 81 ^ 20 * (x + 82) ^ 20 ≤ 81 ^ 20 * (3 * (x + 81) ^ 20) := by
    calc 81 ^ 20 * (x + 82) ^ 20 ≤ 82 ^ 20 * (x + 81) ^ 20 := h1
      _ ≤ 3 * 81 ^ 20 * (x + 81) ^ 20 := Nat.mul_le_mul_right _ h2
      _ = 81 ^ 20 * (3 * (x + 81) ^ 20) := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by norm_num)

theorem bound_s_56 : ∀ s : ℕ, 79 ≤ s → (s + 2) ^ 20 ≤ 256 * 3 ^ (s - 4) := by
  intro s hs
  obtain ⟨x, rfl⟩ : ∃ x, s = x + 79 := ⟨s - 79, by omega⟩
  clear hs
  rw [show x + 79 - 4 = x + 75 by omega, show x + 79 + 2 = x + 81 by omega]
  induction x with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 81 = k + 82 by omega, show k + 1 + 75 = (k + 75) + 1 by omega, pow_succ' 3 (k + 75)]
    calc (k + 82) ^ 20 ≤ 3 * (k + 81) ^ 20 := grow56_step k
      _ ≤ 3 * (256 * 3 ^ (k + 75)) := Nat.mul_le_mul_left 3 ih
      _ = 256 * (3 * 3 ^ (k + 75)) := by rw [← mul_assoc, mul_comm 3 256, mul_assoc]

def check56_ab (a b : ℕ) : Bool :=
  let T := 2 * (a + 1) * (b + 1)
  let limP := 2 * T ^ 4
  let limQ := 2 * T ^ 6
  if !(3 ^ (a - 1) < limP && 3 ^ (b - 3) < limQ) then true
  else
    allOddWhile 3 (fun p => decide (p ^ (a - 1) < limP && p < T))
      (fun p =>
        if isPrimeB p then
          let pa := p ^ a
          let A := gs p a
          allOddWhile 3 (fun q => decide (q ^ (b - 3) < limQ && q < T))
            (fun q =>
              if q == p then true
              else
                let qb := q ^ b
                let sharp :=
                  (pa < 2 * (p - 1) * q * (q - 1) * T ^ 2 && qb < pa * (p - 1) * (q - 1) * T ^ 2) ||
                  (pa < 2 * q * T && (qb < pa * T || qb ≤ 9 * q ^ 3 * T ^ 4))
                if pa * p < qb * q && sharp && isPrimeB q then
                  let B := gs q b
                  let rA := A / Nat.gcd A (qb * T)
                  let rB := B / Nat.gcd B (pa * T)
                  if rA == 1 && rB == 1 then false
                  else if 1 < rA && 1 < rB && rA != rB then true
                  else
                    let r := if 1 < rA then rA else rB
                    r % 2 == 0 || r == p || r == q || (pa * qb * T) % (r + 1) != 0
                else true)
            (T / 2)
        else true)
      (T / 2)

def check56_range (a0 len : ℕ) : Bool :=
  allFrom a0 len (fun a => allFrom 4 (75 - a) (fun b => check56_ab a b))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem check56_c1 : check56_range 4 3 = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem check56_c2 : check56_range 7 4 = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem check56_c3 : check56_range 11 5 = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem check56_c4 : check56_range 16 16 = true := by decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
theorem check56_c5 : check56_range 32 43 = true := by decide

theorem check56_all (a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) (hab : a + b ≤ 78) :
    check56_ab a b = true := by
  have h1 : ∀ a0 len, check56_range a0 len = true → a0 ≤ a → a < a0 + len →
      check56_ab a b = true := by
    intro a0 len hr hlo hhi
    have h2 := allFrom_spec a0 len _ hr a hlo hhi
    exact allFrom_spec 4 (75 - a) _ h2 b hb (by omega)
  by_cases ha7 : a < 7
  · exact h1 4 3 check56_c1 ha ha7
  · by_cases ha11 : a < 11
    · exact h1 7 4 check56_c2 (by omega) ha11
    · by_cases ha16 : a < 16
      · exact h1 11 5 check56_c3 (by omega) ha16
      · by_cases ha32 : a < 32
        · exact h1 16 16 check56_c4 (by omega) ha32
        · exact h1 32 43 check56_c5 (by omega) (by omega)

theorem Ctx.kill_case56_lt {p q r a b T A B H : ℕ} (c : Ctx p q r a b T A B H)
    (hpT : p < T) (hqT : q < T) (hXY : p ^ (a + 1) < q ^ (b + 1)) : False := by
  obtain ⟨k1, k2⟩ := c.key hXY
  have hsharp :
      (p ^ a < 2 * (p - 1) * q * (q - 1) * T ^ 2 ∧ q ^ b < p ^ a * (p - 1) * (q - 1) * T ^ 2) ∨
      (p ^ a < 2 * q * T ∧ (q ^ b < p ^ a * T ∨ q ^ b ≤ 9 * q ^ 3 * T ^ 4)) := by
    rcases k2 with k2 | k2
    · right
      have hpa : p ^ a < 2 * q * T := lt_of_lt_of_le k2 (Nat.mul_le_mul_left _ (le_of_lt c.HT))
      refine ⟨hpa, ?_⟩
      by_cases hrB : r ∣ B
      · right; exact c.rB_bound k2 hrB
      · left
        have cop : Nat.Coprime B r := ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrB).symm
        have hBd : B ∣ p ^ a * T :=
          cop.dvd_of_dvd_mul_right (by rw [show p ^ a * T * r = p ^ a * r * T by ring]; exact c.B_dvd)
        exact lt_of_lt_of_le c.Blt (Nat.le_of_dvd (Nat.mul_pos (pow_pos c.hp.pos a) c.Tpos) hBd)
    · left
      have hpa : p ^ a < 2 * (p - 1) * q * (q - 1) * T ^ 2 := by
        have h1 : p ^ a < 2 * q * ((p - 1) * (q - 1) * T) * T :=
          lt_of_lt_of_le k1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_of_lt k2)) (le_of_lt c.HT))
        linarith
      have hqb : q ^ b < p ^ a * (p - 1) * (q - 1) * T ^ 2 := by
        calc q ^ b < B := c.Blt
          _ ≤ p ^ a * r * T :=
            Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (pow_pos c.hp.pos a) c.hr.pos) c.Tpos) c.B_dvd
          _ < p ^ a * ((p - 1) * (q - 1) * T) * T := by
            have hrlt : r < (p - 1) * (q - 1) * T := by omega
            have hpos : 0 < p ^ a := pow_pos c.hp.pos a
            exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hrlt hpos) c.Tpos
          _ = p ^ a * (p - 1) * (q - 1) * T ^ 2 := by ring
      exact ⟨hpa, hqb⟩
  have hpa1 : p ^ (a - 1) < 2 * T ^ 4 := by
    have ha1 : a - 1 + 1 = a := by have := c.ha; omega
    have h1 : p ^ (a - 1) * p < 2 * T ^ 4 * p := by
      rw [← pow_succ, ha1]
      rcases hsharp with ⟨hpa, _⟩ | ⟨hpa, _⟩
      · have hp1 : p - 1 ≤ p := Nat.sub_le p 1
        have hq1 : q - 1 ≤ T := by omega
        have hq2 : q ≤ T := le_of_lt hqT
        calc p ^ a < 2 * (p - 1) * q * (q - 1) * T ^ 2 := hpa
          _ ≤ 2 * p * T * T * T ^ 2 := by
            gcongr
          _ = 2 * T ^ 4 * p := by ring
      · have hT50 := c.T50
        have hp3 := c.p3
        have hT2 : 1 < T ^ 2 * p := by nlinarith [Nat.pow_le_pow_left hT50 2]
        calc p ^ a < 2 * q * T := hpa
          _ < 2 * T * T := by nlinarith [c.Tpos]
          _ = 2 * T ^ 2 * 1 := by ring
          _ < 2 * T ^ 2 * (T ^ 2 * p) := Nat.mul_lt_mul_of_pos_left hT2 (by positivity)
          _ = 2 * T ^ 4 * p := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hqb3 : q ^ (b - 3) < 2 * T ^ 6 := by
    have hb3 : b - 3 + 3 = b := by have := c.hb; omega
    have h1 : q ^ (b - 3) * q ^ 3 < 2 * T ^ 6 * q ^ 3 := by
      rw [← pow_add, hb3]
      rcases hsharp with ⟨hpa, hqb⟩ | ⟨hpa, hqb | hqb⟩
      · have hp1 : p - 1 < T := by omega
        have hq1 : q - 1 < q := by have := c.q3; omega
        have hpa' : p ^ a < 2 * p * q ^ 2 * T ^ 2 := by
          have : p - 1 ≤ p := Nat.sub_le p 1
          have : q - 1 ≤ q := Nat.sub_le q 1
          calc p ^ a < 2 * (p - 1) * q * (q - 1) * T ^ 2 := hpa
            _ ≤ 2 * p * q * q * T ^ 2 := by gcongr
            _ = 2 * p * q ^ 2 * T ^ 2 := by ring
        calc q ^ b < p ^ a * (p - 1) * (q - 1) * T ^ 2 := hqb
          _ ≤ (2 * p * q ^ 2 * T ^ 2) * T * q * T ^ 2 := by
            have h1' : p ^ a ≤ 2 * p * q ^ 2 * T ^ 2 := le_of_lt hpa'
            have h2' : p - 1 ≤ T := le_of_lt hp1
            have h3' : q - 1 ≤ q := le_of_lt hq1
            gcongr
          _ = 2 * p * T ^ 5 * q ^ 3 := by ring
          _ < 2 * T ^ 6 * q ^ 3 := by
            have : 2 * p * T ^ 5 < 2 * T ^ 6 := by
              calc 2 * p * T ^ 5 < 2 * T * T ^ 5 := by nlinarith [pow_pos c.Tpos 5]
                _ = 2 * T ^ 6 := by ring
            exact Nat.mul_lt_mul_of_pos_right this (pow_pos c.hq.pos 3)
      · have hq3 := c.q3
        have hT50 := c.T50
        have h1 : 1 < T ^ 4 * q ^ 2 := by
          have : 50 ^ 4 ≤ T ^ 4 := Nat.pow_le_pow_left hT50 4
          have : 3 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
          nlinarith
        calc q ^ b < p ^ a * T := hqb
          _ ≤ (2 * q * T) * T := Nat.mul_le_mul_right T (le_of_lt hpa)
          _ = 2 * T ^ 2 * q * 1 := by ring
          _ < 2 * T ^ 2 * q * (T ^ 4 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
          _ = 2 * T ^ 6 * q ^ 3 := by ring
      · have hT50 := c.T50
        calc q ^ b ≤ 9 * q ^ 3 * T ^ 4 := hqb
          _ < 2 * T ^ 6 * q ^ 3 := by
            have hT2 : 9 < 2 * T ^ 2 := by nlinarith
            have h1 : 9 * T ^ 4 < 2 * T ^ 2 * T ^ 4 :=
              Nat.mul_lt_mul_of_pos_right hT2 (pow_pos c.Tpos 4)
            have h2 : 9 * T ^ 4 < 2 * T ^ 6 := by linarith
            nlinarith [pow_pos c.hq.pos 3]
    exact Nat.lt_of_mul_lt_mul_right h1
  have hab78 : a + b ≤ 78 := by
    by_contra hc
    have hs79 : 79 ≤ a + b := by omega
    have h3a : 3 ^ (a - 1) < 2 * T ^ 4 := lt_of_le_of_lt (Nat.pow_le_pow_left c.p3 (a - 1)) hpa1
    have h3b : 3 ^ (b - 3) < 2 * T ^ 6 := lt_of_le_of_lt (Nat.pow_le_pow_left c.q3 (b - 3)) hqb3
    have hmul : 3 ^ (a + b - 4) < 4 * T ^ 10 := by
      have hexp : a - 1 + (b - 3) = a + b - 4 := by have := c.ha; have := c.hb; omega
      calc 3 ^ (a + b - 4) = 3 ^ (a - 1) * 3 ^ (b - 3) := by rw [← pow_add, hexp]
        _ < (2 * T ^ 4) * (2 * T ^ 6) := Nat.mul_lt_mul'' h3a h3b
        _ = 4 * T ^ 10 := by ring
    have h2T : 2 * T ≤ (a + b + 2) ^ 2 := by
      rw [c.hT]; zify; nlinarith [sq_nonneg ((a : ℤ) - b)]
    have hpow20 : 256 * 3 ^ (a + b - 4) < (a + b + 2) ^ 20 := by
      calc 256 * 3 ^ (a + b - 4) < 256 * (4 * T ^ 10) := Nat.mul_lt_mul_of_pos_left hmul (by omega)
        _ = (2 * T) ^ 10 := by ring
        _ ≤ ((a + b + 2) ^ 2) ^ 10 := Nat.pow_le_pow_left h2T 10
        _ = (a + b + 2) ^ 20 := by ring
    have hbd := bound_s_56 (a + b) hs79
    omega
  have hchk := check56_all a b c.ha c.hb hab78
  simp only [check56_ab] at hchk
  rw [← c.hT] at hchk
  have h3a : 3 ^ (a - 1) < 2 * T ^ 4 := lt_of_le_of_lt (Nat.pow_le_pow_left c.p3 (a - 1)) hpa1
  have h3b : 3 ^ (b - 3) < 2 * T ^ 6 := lt_of_le_of_lt (Nat.pow_le_pow_left c.q3 (b - 3)) hqb3
  have hgate : (!(decide (3 ^ (a - 1) < 2 * T ^ 4) && decide (3 ^ (b - 3) < 2 * T ^ 6))) = false := by
    simp [h3a, h3b]
  rw [hgate, if_neg Bool.false_ne_true] at hchk
  have hmonoP : ∀ x y, x ≤ y → decide (y ^ (a - 1) < 2 * T ^ 4 && y < T) = true →
      decide (x ^ (a - 1) < 2 * T ^ 4 && x < T) = true := by
    intro x y hxy hy
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hy ⊢
    exact ⟨lt_of_le_of_lt (Nat.pow_le_pow_left hxy (a - 1)) hy.1, lt_of_le_of_lt hxy hy.2⟩
  have hmonoQ : ∀ x y, x ≤ y → decide (y ^ (b - 3) < 2 * T ^ 6 && y < T) = true →
      decide (x ^ (b - 3) < 2 * T ^ 6 && x < T) = true := by
    intro x y hxy hy
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hy ⊢
    exact ⟨lt_of_le_of_lt (Nat.pow_le_pow_left hxy (b - 3)) hy.1, lt_of_le_of_lt hxy hy.2⟩
  have hp_loop : p < 3 + 2 * (T / 2) := by have := c.Teven; omega
  have hq_loop : q < 3 + 2 * (T / 2) := by have := c.Teven; omega
  have hp_step := allOddWhile_spec 3 (T / 2) _ _ hmonoP hchk p c.p3 hp_loop
    (by have := c.hpo; omega) (by simp [hpa1, hpT])
  rw [isPrimeB_of_prime c.hp, if_pos rfl] at hp_step
  have hq_step := allOddWhile_spec 3 (T / 2) _ _ hmonoQ hp_step q c.q3 hq_loop
    (by have := c.hqo; omega) (by simp [hqb3, hqT])
  have hqnep : (q == p) = false := beq_false_of_ne c.hpq.symm
  rw [hqnep, if_neg Bool.false_ne_true] at hq_step
  have hXY' : p ^ a * p < q ^ b * q := by rwa [← pow_succ, ← pow_succ]
  have hsharpB :
      ((decide (p ^ a < 2 * (p - 1) * q * (q - 1) * T ^ 2) &&
        decide (q ^ b < p ^ a * (p - 1) * (q - 1) * T ^ 2)) ||
       (decide (p ^ a < 2 * q * T) &&
        (decide (q ^ b < p ^ a * T) || decide (q ^ b ≤ 9 * q ^ 3 * T ^ 4)))) = true := by
    rcases hsharp with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ <;> simp [h1, h2]
  have hif : (decide (p ^ a * p < q ^ b * q) &&
      ((decide (p ^ a < 2 * (p - 1) * q * (q - 1) * T ^ 2) &&
        decide (q ^ b < p ^ a * (p - 1) * (q - 1) * T ^ 2)) ||
       (decide (p ^ a < 2 * q * T) &&
        (decide (q ^ b < p ^ a * T) || decide (q ^ b ≤ 9 * q ^ 3 * T ^ 4)))) &&
      isPrimeB q) = true := by
    simp [hXY', hsharpB, isPrimeB_of_prime c.hq]
  rw [hif, if_pos rfl] at hq_step
  rw [← c.hA, ← c.hB] at hq_step
  set rA := A / Nat.gcd A (q ^ b * T)
  set rB := B / Nat.gcd B (p ^ a * T)
  have hrA_dvd : rA ∣ r := div_gcd_dvd c.Apos (by rw [show r * (q ^ b * T) = q ^ b * r * T by ring]; exact c.A_dvd)
  have hrB_dvd : rB ∣ r := div_gcd_dvd c.Bpos (by rw [show r * (p ^ a * T) = p ^ a * r * T by ring]; exact c.B_dvd)
  have hrA_cases : rA = 1 ∨ rA = r := c.hr.eq_one_or_self_of_dvd rA hrA_dvd
  have hrB_cases : rB = 1 ∨ rB = r := c.hr.eq_one_or_self_of_dvd rB hrB_dvd
  have hr3 := c.r3
  by_cases h1 : (rA == 1 && rB == 1) = true
  · rw [if_pos h1] at hq_step; exact Bool.noConfusion hq_step
  · rw [if_neg h1] at hq_step
    by_cases h2 : (decide (1 < rA) && decide (1 < rB) && rA != rB) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h2
      rcases hrA_cases with hA1 | hAr <;> rcases hrB_cases with hB1 | hBr <;> omega
    · rw [if_neg h2] at hq_step
      have hr_eq : (if 1 < rA then rA else rB) = r := by
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        rcases hrA_cases with hA1 | hAr
        · have hBne1 : rB ≠ 1 := fun h => h1 ⟨hA1, h⟩
          have hBr : rB = r := hrB_cases.resolve_left hBne1
          rw [if_neg (by omega), hBr]
        · rw [if_pos (by omega), hAr]
      rw [hr_eq] at hq_step
      have hdiv : (p ^ a * q ^ b * T) % (r + 1) = 0 := Nat.mod_eq_zero_of_dvd c.r1_dvd
      have hro := c.hro
      have hpr := c.hpr
      have hqr := c.hqr
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hq_step
      rcases hq_step with ((h | h) | h) | h
      · omega
      · exact hpr h.symm
      · exact hqr h.symm
      · exact h hdiv

theorem Ctx.kill_case56 {p q r a b T A B H : ℕ} (c : Ctx p q r a b T A B H)
    (hpT : p < T) (hqT : q < T) : False := by
  rcases lt_trichotomy (p ^ (a + 1)) (q ^ (b + 1)) with h | h | h
  · exact c.kill_case56_lt hpT hqT h
  · have h' : p ∣ q ^ (b + 1) := by rw [← h]; exact dvd_pow_self p (by omega)
    exact c.hpq ((Nat.prime_dvd_prime_iff_eq c.hp c.hq).1 (c.hp.dvd_of_dvd_pow h'))
  · exact c.swap.kill_case56_lt hqT hpT h

theorem Ctx.kill_case4 {p q r a b T A B H : ℕ} (c : Ctx p q r a b T A B H)
    (hpT : p < T) (hqT : T < q) (hrT : T < r) : False := by
  rcases lt_trichotomy r q with hrq | hrq | hqr
  · exact c.kill_q_gt_T_gt_r hpT hqT hrq
  · exact c.hqr hrq.symm
  · rcases c.r_dvd_A_or_B hrT with ⟨hrB, hrnA⟩ | ⟨hrA, hrnB⟩
    · exact c.kill_case4a hpT hqT hqr hrB hrnA
    · exact c.kill_case4b hpT hqT hqr hrA hrnB

theorem Ctx.elim {p q r a b T A B H : ℕ} (c : Ctx p q r a b T A B H) : False := by
  rcases c.p_lt_or_gt_T with hpT | hpT <;> rcases c.q_lt_or_gt_T with hqT | hqT
  · exact c.kill_case56 hpT hqT
  · rcases c.r_lt_or_gt_T with hrT | hrT
    · exact c.kill_q_gt_T_gt_r hpT hqT (lt_trans hrT hqT)
    · exact c.kill_case4 hpT hqT hrT
  · rcases c.r_lt_or_gt_T with hrT | hrT
    · exact c.swap.kill_q_gt_T_gt_r hqT hpT (lt_trans hrT hpT)
    · exact c.swap.kill_case4 hqT hpT hrT
  · rcases c.r_lt_or_gt_T with hrT | hrT
    · exact c.kill_pq_gt_r_lt hpT hqT hrT
    · exact c.kill_all_gt hpT hqT hrT

theorem harmonic_dvd {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r)) :
    gs p a * gs q b * (r + 1) ∣ p ^ a * q ^ b * r * (2 * (a + 1) * (b + 1)) := by
  have hdvd : σ 1 (p ^ a * q ^ b * r) ∣ p ^ a * q ^ b * r * σ 0 (p ^ a * q ^ b * r) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) (q ^ b) := Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q ^ b) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).2 hpr))
      (Nat.Coprime.pow_left b ((Nat.coprime_primes hq hr).2 hqr))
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
    sigma_one_apply_prime_pow hp, ← gs_eq_sum, sigma_one_apply_prime_pow hq, ← gs_eq_sum,
    sigma_zero_apply_prime_pow hp, sigma_zero_apply_prime_pow hq, s1 r hr, s0 r hr] at hdvd
  rw [show p ^ a * q ^ b * r * (2 * (a + 1) * (b + 1)) = p ^ a * q ^ b * r * ((a + 1) * (b + 1) * 2)
    by ring]
  exact hdvd

theorem step_H2 : ∀ p q r a b : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    4 ≤ a → 4 ≤ b → Odd (p ^ a * q ^ b * r) →
      ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r) := by
  intro p q r a b hp hq hr hpq hpr hqr ha hb hodd hn
  obtain ⟨H, hH⟩ := harmonic_dvd hp hq hr hpq hpr hqr hn
  have hpodd : p % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat ((dvd_pow_self p (by omega)).mul_right (q ^ b) |>.mul_right r))
  have hqodd : q % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self q (by omega)).mul_left (p ^ a)).mul_right r))
  have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat (Dvd.intro_left _ rfl))
  exact (Ctx.mk hp hq hr hpq hpr hqr hpodd hqodd hrodd ha hb rfl rfl rfl hH).elim

end OreH2Unified

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1.H2 := OreH2Unified.step_H2
