import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @chinwas

/-!
# No odd harmonic number has the form `p^a q⁴ r`

Step `H1` of the reduction `oeis-a349500.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1`: if `p, q, r` are distinct
odd primes and `a ≥ 4`, then `n = p^a q⁴ r` is not harmonic, that is, `σ(n) ∤ n τ(n)`.

## Method

Write `A = σ(p^a) = 1 + p + ⋯ + p^a`, `B = σ(q⁴) = q⁴ + q³ + q² + q + 1`, `C = r + 1` and
`T = τ(n) = 10(a + 1)`, and suppose `A B C H = p^a q⁴ r T` (`Ctx`). Then `0 < H < T`, and a prime
above `T` is prime to `H` and to `T`. No prime equals `T`, so each of `p, q, r` is below or above
`T`; `Ctx.elim` treats the cases.

* `p > T`:
  * `q, r > T`: `H ∣ T`, so `σ(n) ≥ 2 n`, but `σ(n) / n < (51/50)² (52/51)` (`cfg_bbb`).
  * `q > T > r`: `A = q⁴ u` and `B = p^a v`, and `50 A < 51 p^a`, `50 B < 51 q⁴` leave no room
    (`cfg_bbs`).
  * `q, r < T`: `p^a ∣ B < T⁴ < p⁴` (`cfg_bss`).
  * `q < T < r` (`cfg_bsb`): if `r ∣ A`, then `gcd(p^a, r + 1)² ≤ p^(a+1)` gives `a ≤ 7` and
    `B / gcd(B, T) = p^j` with `j ∈ {2, 3}`, and the kernel tries these (`ok4i`); if `r ∣ B`, then
    `A ∣ q⁴ T < p⁵` forces `a = 4` and `p ≤ 131`, and `σ(p⁴) ∤ 50 q⁴` (`ok4ii`).
* `p < T`. Each case gives `p^a < 2 p T¹⁰` (so `a ≤ 60`) or, in the last one,
  `p^a < 13122 p⁹ T¹⁰` (so `a ≤ 37`), and the kernel runs over the pairs `(p, a)` (`srchA`):
  * `q < T` (`cfg_pq`): `A / gcd(A, q⁴ T)` is `r` or `1`; in the second case `r < T` or
    `r = B / gcd(B, p^a T)`.
  * `q > T > r` (`cfg_qbs`): `A = q⁴ u` with `u ∣ r T`, so `q⁴ = A / gcd(A, T!)`, and
    `gcd(B, p^a) ∣ q + (p - 1) u` (`quart_cong`) bounds `q`.
  * `q, r > T` (`cfg_qbb`): `q < r` (`r_gt_q`), and `(p - 1) A + 1 = p^(a+1)` gives `q < 3 p T`
    (`abund6`, `q_lt_3pT`). If `r ∣ B`, then `A / gcd(A, T!) = q^α` with `1 ≤ α ≤ 4` and
    `r = B / gcd(B, p^a T)` (`bb_rB`). If `r ∣ A`, then `gcd(B, p^a) > T³`, so `p ≡ 1 (mod 5)`
    and `q⁵ ≡ 1 (mod p^k)` with `3 p T < p^k`, so `q` is the lift of `q mod p` (`lift_unique`),
    and `r = A / gcd(A, q⁴ T)` (`bb_rA`).

Roots in the kernel use Newton's method (`isq`, `icb`, `iqt`) and every result is checked (`sqOK`,
`cbOK`, `qtOK`); lifts are computed by repeated squaring (`powMod`) and checked too (`okW`).
-/
namespace OreQ4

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

/-- If `g ∣ q + c` and `g ∣ m q A₁ + 1`, then `g ∣ m c A₁ - 1`. -/
theorem cong1 {g q c m A1 : ℕ} (hq : g ∣ q + c) (h : g ∣ m * (q * A1) + 1)
    (h1 : 1 ≤ m * c * A1) : g ∣ m * c * A1 - 1 := by
  have e : m * (q * A1) + 1 + (m * c * A1 - 1) = m * A1 * (q + c) := by
    have : m * (q * A1) + m * c * A1 = m * A1 * (q + c) := by ring
    omega
  exact (Nat.dvd_add_right h).1 (by rw [e]; exact Dvd.dvd.mul_left hq _)

/-- Removing a factor with a gcd: `y u / gcd(y u, K) = y` when `u ∣ K` and `y` is prime to `K`. -/
theorem div_gcd_of {x y u K : ℕ} (hx : x = y * u) (hu : u ∣ K) (hy : Nat.Coprime y K)
    (hu0 : 0 < u) : x / Nat.gcd x K = y := by
  rw [hx, Nat.Coprime.gcd_mul_left_cancel u hy, Nat.gcd_eq_left hu, Nat.mul_div_cancel y hu0]

/-- `x ∣ y K` gives `x / gcd(x, K) ∣ y`. -/
theorem div_gcd_dvd {x y K : ℕ} (hx : 0 < x) (h : x ∣ y * K) : x / Nat.gcd x K ∣ y := by
  have hg : 0 < Nat.gcd x K := Nat.gcd_pos_of_pos_left K hx
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have e1 : x / Nat.gcd x K * Nat.gcd x K = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x K)
  have e2 : K / Nat.gcd x K * Nat.gcd x K = K := Nat.div_mul_cancel (Nat.gcd_dvd_right x K)
  have h3 : x / Nat.gcd x K * Nat.gcd x K ∣ y * (K / Nat.gcd x K) * Nat.gcd x K := by
    rw [e1, mul_assoc, e2]
    exact h
  exact hc.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_right hg h3)

/-- `x ∣ P K` gives `x ≤ gcd(x, P) K`. -/
theorem le_gcd_mul {x P K : ℕ} (hK : 0 < K) (hP : 0 < P) (h : x ∣ P * K) :
    x ≤ Nat.gcd x P * K :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right x hP) hK) (Nat.dvd_gcd_mul_iff_dvd_mul.2 h)

/-- `P ∣ B C H` gives `P ∣ gcd(P, B) gcd(P, C) H`. -/
theorem dvd_gcd_gcd {P B C H : ℕ} (h : P ∣ B * C * H) :
    P ∣ Nat.gcd P B * Nat.gcd P C * H := by
  have h1 : P ∣ Nat.gcd P B * (C * H) :=
    Nat.dvd_gcd_mul_iff_dvd_mul.2 (by rw [← mul_assoc]; exact h)
  have h2 : P ∣ Nat.gcd P C * (Nat.gcd P B * H) := Nat.dvd_gcd_mul_iff_dvd_mul.2 (by
    rw [show C * (Nat.gcd P B * H) = Nat.gcd P B * (C * H) by ring]
    exact h1)
  rw [show Nat.gcd P B * Nat.gcd P C * H = Nat.gcd P C * (Nat.gcd P B * H) by ring]
  exact h2

/-- A prime above `m > 0` is prime to `m`. -/
theorem big_cop {t m : ℕ} (ht : t.Prime) (hm : 0 < m) (hlt : m < t) : Nat.Coprime t m :=
  (Nat.Prime.coprime_iff_not_dvd ht).2 fun h => absurd (Nat.le_of_dvd hm h) (by omega)

/-! ## More helpers -/

/-- Removing a prime factor `y` with a gcd. -/
theorem strip {x y K : ℕ} (hy : 0 < y) (hyx : y ∣ x) (hx : x ∣ y * K) (hc : Nat.Coprime y K)
    (hx0 : 0 < x) : x / Nat.gcd x K = y := by
  obtain ⟨u, rfl⟩ := hyx
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hx0)
  exact div_gcd_of rfl (Nat.dvd_of_mul_dvd_mul_left hy hx) hc hu0

/-- Two divisors of `p ^ a` (`p` prime): one of them divides the other. -/
theorem pp_cases {p a x y : ℕ} (hp : p.Prime) (hx : x ∣ p ^ a) (hy : y ∣ p ^ a) :
    x ∣ y ∨ y ∣ x := by
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hx
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hy
  rcases le_total i j with h | h
  · exact Or.inl (pow_dvd_pow p h)
  · exact Or.inr (pow_dvd_pow p h)

/-- `D ∣ r + 1` and `D ∣ s - 1` (`s ≥ 2`) give `D² ≤ r s + 1`. -/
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

/-! ## `B = σ(q⁴) = q⁴ + q³ + q² + q + 1` -/

def B5 (q : ℕ) : ℕ := q * q * q * q + q * q * q + q * q + q + 1

theorem B5_geom {q : ℕ} (hq : 1 ≤ q) : (q - 1) * B5 q + 1 = q * q * q * q * q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel, B5]
  ring

theorem B5_cop (q : ℕ) : Nat.Coprime (B5 q) q := by
  rw [show B5 q = (q * q * q + q * q + q + 1) * q + 1 by rw [B5]; ring]
  exact (Nat.coprime_mul_right_add_left 1 q _).2 (Nat.coprime_one_left q)

theorem B5_gt (q : ℕ) : q * q * q * q < B5 q := by rw [B5]; omega

theorem B5_pos (q : ℕ) : 0 < B5 q := by rw [B5]; omega

theorem B5_le {q : ℕ} (hq : 2 ≤ q) : B5 q ≤ 2 * (q * q * q * q) := by
  have h1 : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq
  have h2 : 2 * (q * q) ≤ q * q * q := by
    have := Nat.mul_le_mul_right (q * q) hq
    calc 2 * (q * q) ≤ q * (q * q) := this
      _ = q * q * q := by ring
  have h3 : 2 * (q * q * q) ≤ q * q * q * q := by
    have := Nat.mul_le_mul_right (q * q * q) hq
    calc 2 * (q * q * q) ≤ q * (q * q * q) := this
      _ = q * q * q * q := by ring
  rw [B5]
  omega

theorem B5_lt {q : ℕ} (hq : 1 ≤ q) : B5 q < (q + 1) * (q + 1) * (q + 1) * (q + 1) := by
  have e : (q + 1) * (q + 1) * (q + 1) * (q + 1) =
      B5 q + (3 * (q * q * q) + 5 * (q * q) + 3 * q) := by rw [B5]; ring
  omega

theorem B5_odd {q : ℕ} (hq : q % 2 = 1) : B5 q % 2 = 1 := by
  have h2 : q * q % 2 = 1 := by rw [Nat.mul_mod, hq]
  have h3 : q * q * q % 2 = 1 := by rw [Nat.mul_mod, h2, hq]
  have h4 : q * q * q * q % 2 = 1 := by rw [Nat.mul_mod, h3, hq]
  rw [B5]
  omega

theorem B5_not25 (q : ℕ) : ¬ 25 ∣ B5 q := by
  intro h
  have key : ∀ x : ZMod 25, x * x * x * x + x * x * x + x * x + x + 1 ≠ 0 := by decide
  apply key (q : ZMod 25)
  have h0 := (ZMod.natCast_eq_zero_iff (B5 q) 25).2 h
  rw [B5] at h0
  push_cast at h0
  exact h0

/-- `g ∣ B` and `g ∣ m q⁴ + 1` give `g ∣ q + m`. -/
theorem quart_cong {g q m : ℕ} (h1 : g ∣ B5 q) (h2 : g ∣ m * (q * q * q * q) + 1) :
    g ∣ q + m := by
  have i1 : (g : ℤ) ∣ (B5 q : ℤ) := by exact_mod_cast h1
  have i2 : (g : ℤ) ∣ (m : ℤ) * (q * q * q * q) + 1 := by exact_mod_cast h2
  have i3 : (g : ℤ) ∣ (q : ℤ) + m := by
    have e : (q : ℤ) + m =
        q * ((m : ℤ) * (q * q * q * q) + 1) - (m : ℤ) * (q - 1) * (B5 q : ℤ) := by
      rw [B5]; push_cast; ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left i2 _) (Dvd.dvd.mul_left i1 _)
  exact_mod_cast i3

/-- Fifth roots of `1` modulo `p^k` (`p ≠ 5` prime) are fixed by their residue modulo `p`. -/
theorem lift_unique {p k : ℕ} {x w : ℤ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hx : (p : ℤ) ^ k ∣ x ^ 5 - 1) (hw : (p : ℤ) ^ k ∣ w ^ 5 - 1) (hxw : (p : ℤ) ∣ x - w)
    (hpx : ¬ (p : ℤ) ∣ x) : (p : ℤ) ^ k ∣ x - w := by
  have e1 : (x - w) * (x ^ 4 + x ^ 3 * w + x ^ 2 * w ^ 2 + x * w ^ 3 + w ^ 4) =
      (x ^ 5 - 1) - (w ^ 5 - 1) := by ring
  have e2 : 5 * x ^ 4 = (x ^ 4 + x ^ 3 * w + x ^ 2 * w ^ 2 + x * w ^ 3 + w ^ 4) +
      (x - w) * (x ^ 3 + x ^ 2 * (w + x) + x * (w ^ 2 + w * x + x ^ 2) +
        (w ^ 3 + w ^ 2 * x + w * x ^ 2 + x ^ 3)) := by ring
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpS : ¬ (p : ℤ) ∣ x ^ 4 + x ^ 3 * w + x ^ 2 * w ^ 2 + x * w ^ 3 + w ^ 4 := by
    intro h
    have h5 : (p : ℤ) ∣ 5 * x ^ 4 := by rw [e2]; exact dvd_add h (Dvd.dvd.mul_right hxw _)
    rcases hpp.dvd_or_dvd h5 with h | h
    · have : p ∣ 5 := by exact_mod_cast h
      exact hp5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 this)
    · exact hpx (hpp.dvd_of_dvd_pow h)
  have hcop : IsCoprime ((p : ℤ) ^ k) (x ^ 4 + x ^ 3 * w + x ^ 2 * w ^ 2 + x * w ^ 3 + w ^ 4) := by
    have : IsCoprime (p : ℤ) (x ^ 4 + x ^ 3 * w + x ^ 2 * w ^ 2 + x * w ^ 3 + w ^ 4) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => hpS (Int.ofNat_dvd_left.2 h))
    exact this.pow_left
  have h3 : (p : ℤ) ^ k ∣ (x - w) * (x ^ 4 + x ^ 3 * w + x ^ 2 * w ^ 2 + x * w ^ 3 + w ^ 4) := by
    rw [e1]; exact dvd_sub hx hw
  exact hcop.dvd_of_dvd_mul_right h3

/-- A prime `p ≠ 5` dividing `B` is `1` modulo `5` (`q` has order `5` modulo `p`). -/
theorem p_mod5 {p q : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (hd : p ∣ B5 q) : p % 5 = 1 := by
  have := Fact.mk hp
  have h0 : ((B5 q : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hB : (q : ZMod p) ^ 4 + (q : ZMod p) ^ 3 + (q : ZMod p) ^ 2 + (q : ZMod p) + 1 = 0 := by
    rw [B5] at h0
    push_cast at h0
    linear_combination h0
  have hx5 : (q : ZMod p) ^ 5 = 1 := by linear_combination ((q : ZMod p) - 1) * hB
  have hx1 : (q : ZMod p) ≠ 1 := by
    intro h1
    rw [h1] at hB
    have h5 : ((5 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination hB
    have : p ∣ 5 := (ZMod.natCast_eq_zero_iff _ _).1 h5
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 this)
  have hx0 : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h] at hx5
    simp at hx5
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hord : orderOf (q : ZMod p) = 5 := orderOf_eq_prime hx5 hx1
  have hdvd : orderOf (q : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hx0
  rw [hord] at hdvd
  have := hp.two_le
  omega

/-- `3^a > 10 (a + 1)` for `a ≥ 4`. -/
theorem pow3_big : ∀ a, 4 ≤ a → 10 * (a + 1) < 3 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    rw [pow_succ]
    omega

/-! ## The finite search

The search runs in the kernel. Roots are computed by Newton's method (`isq`, `icb`, `iqt`) and
every use is guarded by a check (`sqOK`, `cbOK`, `qtOK`); lifts of fifth roots of `1` are
computed by repeated squaring (`powMod`) and checked too, so none of these needs a proof. -/

/-- `f x && f (x + 2) && ⋯` (`n` terms). -/
def allOdd (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, n + 1 => f x && allOdd f (x + 2) n

/-- `f 0 && f 1 && ⋯ && f (n - 1)`. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allBelow f n && f n

/-- Newton's iteration for the integer square root, with fuel. -/
def nwt2 (n : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | f + 1, g => if (g + n / g) / 2 < g then nwt2 n f ((g + n / g) / 2) else g

/-- An integer square root, used only through `sqOK`. -/
def isq (n : ℕ) : ℕ := if n ≤ 1 then n else nwt2 n 200 (1 <<< (Nat.log2 n / 2 + 1))

/-- Newton's iteration for the integer cube root, with fuel. -/
def nwt3 (n : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | f + 1, g =>
    if (2 * g + n / (g * g)) / 3 < g then nwt3 n f ((2 * g + n / (g * g)) / 3) else g

/-- An integer cube root, used only through `cbOK`. -/
def icb (n : ℕ) : ℕ := if n ≤ 1 then n else nwt3 n 200 (1 <<< (Nat.log2 n / 3 + 1))

/-- An integer fourth root, used only through `qtOK`. -/
def iqt (n : ℕ) : ℕ := isq (isq n)

def sqOK (n y : ℕ) : Bool := y * y ≤ n && n < (y + 1) * (y + 1)
def cbOK (n y : ℕ) : Bool := y * y * y ≤ n && n < (y + 1) * (y + 1) * (y + 1)
def qtOK (n y : ℕ) : Bool :=
  y * y * y * y ≤ n && n < (y + 1) * (y + 1) * (y + 1) * (y + 1)

/-- `(q, r)` is not admissible, or `A B (r + 1) ∤ p^a q⁴ r T` (`Pa` stands for `p^a`). -/
def chk (p Pa A T q r : ℕ) : Bool :=
  q % 2 == 0 || r % 2 == 0 || q < 3 || r < 3 || q == r || q == p || r == p ||
    Pa * (q * q * q * q) * r * T % (A * B5 q * (r + 1)) != 0

/-- `p, q < T`: `A / gcd(A, q⁴ T)` is `r`, or it is `1` and then `r < T` or
`r = B / gcd(B, p^a T)`. -/
def okPQ (p Pa A T : ℕ) : Bool :=
  allOdd (fun q => if A / Nat.gcd A (q * q * q * q * T) == 1 then
      allOdd (fun r => chk p Pa A T q r) 3 (T / 2 - 1) &&
        chk p Pa A T q (B5 q / Nat.gcd (B5 q) (Pa * T))
    else chk p Pa A T q (A / Nat.gcd A (q * q * q * q * T))) 3 (T / 2 - 1)

/-- `q = y`, `r ∣ B`: `r = B / gcd(B, p^a T)`. -/
def okR (p Pa A T y : ℕ) : Bool := chk p Pa A T y (B5 y / Nat.gcd (B5 y) (Pa * T))

/-- `q > T`: `M = A / gcd(A, T!)` is `q^α` (`1 ≤ α ≤ 4`) when `r ∣ B` (flag `g6`), and `q⁴` when
`r < T` (flag `g5`). -/
def okRoots (p Pa A T M : ℕ) (g5 g6 : Bool) : Bool :=
  (!g6 || okR p Pa A T M) &&
  (sqOK M (isq M) && (isq M * isq M != M || !g6 || okR p Pa A T (isq M))) &&
  (cbOK M (icb M) && (icb M * icb M * icb M != M || !g6 || okR p Pa A T (icb M))) &&
  (qtOK M (iqt M) && (iqt M * iqt M * iqt M * iqt M != M ||
    ((!g6 || okR p Pa A T (iqt M)) &&
      (!g5 || allOdd (fun r => chk p Pa A T (iqt M) r) 3 (T / 2 - 1)))))

/-- `b^e % m` by repeated squaring, with fuel (used only through checks). -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
    if e == 0 then acc else
      powMod m f (b * b % m) (e / 2) (if e % 2 == 1 then acc * b % m else acc)

/-- The least `k' ≥ k` with `p^k' > t` (fuel `f`). -/
def lexp (p t : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | f + 1, k => if p ^ k ≤ t then lexp p t f (k + 1) else k

/-- `w` is a fifth root of `1` modulo `pk` with `w ≡ z₀ (mod p)`, and `(w, A / gcd(A, w⁴ T))`
is not a solution. -/
def okW (p Pa A T pk z0 w : ℕ) : Bool :=
  w ^ 5 % pk == 1 && w % p == z0 && w < pk &&
    chk p Pa A T w (A / Nat.gcd A (w * w * w * w * T))

def okLift1 (p Pa A T k z0 : ℕ) : Bool :=
  z0 ^ 5 % p != 1 || okW p Pa A T (p ^ k) z0 (powMod (p ^ k) 64 z0 (p ^ (k - 1)) 1)

/-- `q, r > T`, `r ∣ A`: `q` is the lift modulo `p^k` (`p^(k-1) ≤ 3 p T < p^k`) of a fifth root
of `1` modulo `p`. -/
def okLift (p Pa A T : ℕ) : Bool :=
  decide (3 * p * T < p ^ lexp p (3 * p * T) 64 1) &&
    decide (p ^ (lexp p (3 * p * T) 64 1 - 1) ≤ 3 * p * T) &&
    allBelow (okLift1 p Pa A T (lexp p (3 * p * T) 64 1)) p

/-- `p < T`, `p^a < 2 p T¹⁰`. -/
def okLow (p a : ℕ) : Bool :=
  okPQ p (p ^ a) (gs p a) (10 * (a + 1)) &&
    okRoots p (p ^ a) (gs p a) (10 * (a + 1))
      (gs p a / Nat.gcd (gs p a) (Nat.factorial (10 * (a + 1))))
      (decide (p ^ a < 2 * (10 * (a + 1)) ^ 7)) (decide (p ^ a < 81 * p ^ 4 * (10 * (a + 1)) ^ 5))

def okAP (p a : ℕ) : Bool :=
  (decide (2 * p * (10 * (a + 1)) ^ 10 ≤ p ^ a) || okLow p a) &&
    (p % 5 != 1 || decide (13122 * p ^ 9 * (10 * (a + 1)) ^ 10 ≤ p ^ a) ||
      okLift p (p ^ a) (gs p a) (10 * (a + 1)))

/-- The odd `p < T = 10 (a + 1)`, for one `a`. -/
def okA (a : ℕ) : Bool := allOdd (fun p => okAP p a) 3 (5 * (a + 1) - 1)

def okAll (a0 : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okA a0 && okAll (a0 + 1) k

/-- `p > T > q`, `r ∣ A`: `p^j = B / gcd(B, T)` with `j ∈ {2, 3}` and `r = A / gcd(A, q⁴ T)`. -/
def ok4iP (a q p : ℕ) : Bool :=
  chk p (p ^ a) (gs p a) (10 * (a + 1)) q
    (gs p a / Nat.gcd (gs p a) (q * q * q * q * (10 * (a + 1))))

def ok4iM (a q M : ℕ) : Bool :=
  sqOK M (isq M) && (isq M * isq M != M || ok4iP a q (isq M)) &&
    cbOK M (icb M) && (icb M * icb M * icb M != M || ok4iP a q (icb M))

def ok4i (a : ℕ) : Bool :=
  allOdd (fun q => ok4iM a q (B5 q / Nat.gcd (B5 q) (10 * (a + 1)))) 3 (5 * (a + 1) - 1)

/-- `a = 4`, `p > T = 50 > q`, `r ∣ B`: `σ(p⁴) ∤ 50 q⁴` for odd `p ∈ [51, 131]`. -/
def ok4ii : Bool :=
  allOdd (fun p => allOdd (fun q => q * q * q * q * 50 % gs p 4 != 0) 3 24) 51 41

/-! ### What the search covers -/

theorem allOdd_spec {f : ℕ → Bool} : ∀ {x n : ℕ}, allOdd f x n = true →
    ∀ y, x ≤ y → y < x + 2 * n → y % 2 = x % 2 → f y = true
  | x, 0, _, y, h1, h2, _ => by omega
  | x, n + 1, h, y, h1, h2, h3 => by
    simp only [allOdd, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact allOdd_spec h.2 y (by omega) (by omega) (by omega)

theorem allBelow_spec {f : ℕ → Bool} : ∀ {n : ℕ}, allBelow f n = true → ∀ i, i < n → f i = true
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · exact allBelow_spec h.1 i hlt
    · exact h.2

theorem sqOK_eq {n y k : ℕ} (h : sqOK n y = true) (h1 : k * k ≤ n) (h2 : n < (k + 1) * (k + 1)) :
    y = k := by
  simp only [sqOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have a1 : y < k + 1 := by
    by_contra hc
    have := Nat.mul_le_mul (not_lt.1 hc) (not_lt.1 hc)
    omega
  have a2 : k < y + 1 := by
    by_contra hc
    have := Nat.mul_le_mul (not_lt.1 hc) (not_lt.1 hc)
    omega
  omega

theorem cbOK_eq {n y k : ℕ} (h : cbOK n y = true) (h1 : k * k * k ≤ n)
    (h2 : n < (k + 1) * (k + 1) * (k + 1)) : y = k := by
  simp only [cbOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have a1 : y < k + 1 := by
    by_contra hc
    have := Nat.mul_le_mul (Nat.mul_le_mul (not_lt.1 hc) (not_lt.1 hc)) (not_lt.1 hc)
    omega
  have a2 : k < y + 1 := by
    by_contra hc
    have := Nat.mul_le_mul (Nat.mul_le_mul (not_lt.1 hc) (not_lt.1 hc)) (not_lt.1 hc)
    omega
  omega

theorem qtOK_eq {n y k : ℕ} (h : qtOK n y = true) (h1 : k * k * k * k ≤ n)
    (h2 : n < (k + 1) * (k + 1) * (k + 1) * (k + 1)) : y = k := by
  simp only [qtOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have a1 : y < k + 1 := by
    by_contra hc
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (not_lt.1 hc) (not_lt.1 hc))
      (not_lt.1 hc)) (not_lt.1 hc)
    omega
  have a2 : k < y + 1 := by
    by_contra hc
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (not_lt.1 hc) (not_lt.1 hc))
      (not_lt.1 hc)) (not_lt.1 hc)
    omega
  omega

theorem lt_succ_sq (k : ℕ) : k * k < (k + 1) * (k + 1) :=
  Nat.mul_lt_mul'' (Nat.lt_succ_self k) (Nat.lt_succ_self k)

theorem lt_succ_cb (k : ℕ) : k * k * k < (k + 1) * (k + 1) * (k + 1) :=
  Nat.mul_lt_mul'' (lt_succ_sq k) (Nat.lt_succ_self k)

theorem lt_succ_qt (k : ℕ) : k * k * k * k < (k + 1) * (k + 1) * (k + 1) * (k + 1) :=
  Nat.mul_lt_mul'' (lt_succ_cb k) (Nat.lt_succ_self k)

theorem chk_sound {p Pa A T q r : ℕ} (hq : q % 2 = 1) (hr : r % 2 = 1) (hq3 : 3 ≤ q)
    (hr3 : 3 ≤ r) (hqr : q ≠ r) (hpq : p ≠ q) (hpr : p ≠ r)
    (hd : A * B5 q * (r + 1) ∣ Pa * (q * q * q * q) * r * T)
    (hc : chk p Pa A T q r = true) : False := by
  simp only [chk, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
  rcases hc with ((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc
  · omega
  · omega
  · omega
  · omega
  · exact hqr hc
  · exact hpq hc.symm
  · exact hpr hc.symm
  · exact hc (Nat.mod_eq_zero_of_dvd hd)

/-- `M = q⁴` with the flag `g5`: the loop over `r < T` ran for `q`. -/
theorem okRoots_r4 {p Pa A T M q : ℕ} {g6 : Bool} (h : okRoots p Pa A T M true g6 = true)
    (hM : M = q * q * q * q) : allOdd (fun r => chk p Pa A T q r) 3 (T / 2 - 1) = true := by
  simp only [okRoots, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_true,
    Bool.false_eq_true, false_or] at h
  obtain ⟨-, hqt, h4⟩ := h
  subst hM
  have hy : iqt (q * q * q * q) = q := qtOK_eq hqt le_rfl (lt_succ_qt q)
  rw [hy] at h4
  rcases h4 with h4 | h4
  · exact absurd rfl h4
  · exact h4.2

/-- `M = q^α` (`1 ≤ α ≤ 4`) with the flag `g6`: `okR` ran for `q`. -/
theorem okRoots_k {p Pa A T M q : ℕ} {g5 : Bool} (h : okRoots p Pa A T M g5 true = true)
    (hM : M = q ∨ M = q * q ∨ M = q * q * q ∨ M = q * q * q * q) : okR p Pa A T q = true := by
  simp only [okRoots, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_true,
    Bool.false_eq_true, false_or, or_false] at h
  obtain ⟨⟨⟨h1, hsq, hs2⟩, hcb, hc2⟩, hqt, hq2⟩ := h
  rcases hM with rfl | rfl | rfl | rfl
  · exact h1
  · have hy : isq (q * q) = q := sqOK_eq hsq le_rfl (lt_succ_sq q)
    rw [hy] at hs2
    rcases hs2 with h | h
    · exact absurd rfl h
    · exact h
  · have hy : icb (q * q * q) = q := cbOK_eq hcb le_rfl (lt_succ_cb q)
    rw [hy] at hc2
    rcases hc2 with h | h
    · exact absurd rfl h
    · exact h
  · have hy : iqt (q * q * q * q) = q := qtOK_eq hqt le_rfl (lt_succ_qt q)
    rw [hy] at hq2
    rcases hq2 with h | h
    · exact absurd rfl h
    · exact h.1

theorem okLift_spec {p Pa A T : ℕ} (h : okLift p Pa A T = true) :
    ∃ k, 3 * p * T < p ^ k ∧ p ^ (k - 1) ≤ 3 * p * T ∧
      ∀ z0, z0 < p → okLift1 p Pa A T k z0 = true := by
  simp only [okLift, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, h.1.1, h.1.2, allBelow_spec h.2⟩

theorem okLift1_spec {p Pa A T k z0 : ℕ} (h : okLift1 p Pa A T k z0 = true)
    (hz : z0 ^ 5 % p = 1) : ∃ w, w ^ 5 % p ^ k = 1 ∧ w % p = z0 ∧ w < p ^ k ∧
      chk p Pa A T w (A / Nat.gcd A (w * w * w * w * T)) = true := by
  simp only [okLift1, okW, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd hz h
  · exact ⟨_, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem okAll_spec : ∀ {a0 k : ℕ}, okAll a0 k = true → ∀ a, a0 ≤ a → a < a0 + k → okA a = true
  | a0, 0, _, a, h1, h2 => by omega
  | a0, k + 1, h, a, h1, h2 => by
    simp only [okAll, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact okAll_spec h.2 a (by omega) (by omega)

/-! ### The exponent is at most `60` -/

theorem pow_big1 : ∀ M, 60 ≤ M → 2 * (10 * (M + 2)) ^ 10 ≤ 3 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : 2 * (10 * (M + 1 + 2)) ^ 10 ≤ 3 * (2 * (10 * (M + 2)) ^ 10) := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 60 := ⟨M - 60, by omega⟩
      ring_nf
      omega
    have e : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

theorem a_le1 {p a : ℕ} (hp3 : 3 ≤ p) (h : p ^ a < 2 * p * (10 * (a + 1)) ^ 10) : a ≤ 60 := by
  by_contra hc
  obtain ⟨M, rfl⟩ : ∃ M, a = M + 1 := ⟨a - 1, by omega⟩
  rw [pow_succ, show M + 1 + 1 = M + 2 by ring,
    show 2 * p * (10 * (M + 2)) ^ 10 = p * (2 * (10 * (M + 2)) ^ 10) by ring, mul_comm] at h
  have h1 : p ^ M < 2 * (10 * (M + 2)) ^ 10 := Nat.lt_of_mul_lt_mul_left h
  have h2 : 3 ^ M ≤ p ^ M := Nat.pow_le_pow_left hp3 M
  have h3 := pow_big1 M (by omega)
  omega

theorem pow_big2 : ∀ M, 29 ≤ M → 13122 * (10 * (M + 10)) ^ 10 ≤ 11 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h7 : 13122 * (10 * (M + 1 + 10)) ^ 10 ≤ 11 * (13122 * (10 * (M + 10)) ^ 10) := by
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 29 := ⟨M - 29, by omega⟩
      ring_nf
      omega
    have e : 11 ^ (M + 1) = 11 * 11 ^ M := by rw [pow_succ]; ring
    rw [e]
    omega

theorem a_le2 {p a : ℕ} (hp : 11 ≤ p) (h : p ^ a < 13122 * p ^ 9 * (10 * (a + 1)) ^ 10) :
    a ≤ 37 := by
  by_contra hc
  obtain ⟨M, rfl⟩ : ∃ M, a = M + 9 := ⟨a - 9, by omega⟩
  rw [pow_add, show M + 9 + 1 = M + 10 by ring,
    show 13122 * p ^ 9 * (10 * (M + 10)) ^ 10 = p ^ 9 * (13122 * (10 * (M + 10)) ^ 10) by ring,
    mul_comm] at h
  have h1 : p ^ M < 13122 * (10 * (M + 10)) ^ 10 := Nat.lt_of_mul_lt_mul_left h
  have h2 : 11 ^ M ≤ p ^ M := Nat.pow_le_pow_left hp M
  have h3 := pow_big2 M (by omega)
  omega

/-! ### Running the search -/

/-- The search for `p < T`, `4 ≤ a ≤ 60`. Each `decide +kernel` checks its part in an auxiliary
lemma at once, so the kernel runs the eleven parts one after another and its peak memory is that
of one part. -/
theorem srchA {a : ℕ} (h4 : 4 ≤ a) (h60 : a ≤ 60) : okA a = true := by
  have c1 : okAll 4 4 = true := by decide +kernel
  have c2 : okAll 8 2 = true := by decide +kernel
  have c3 : okAll 10 1 = true := by decide +kernel
  have c4 : okAll 11 1 = true := by decide +kernel
  have c5 : okAll 12 1 = true := by decide +kernel
  have c6 : okAll 13 2 = true := by decide +kernel
  have c7 : okAll 15 3 = true := by decide +kernel
  have c8 : okAll 18 5 = true := by decide +kernel
  have c9 : okAll 23 9 = true := by decide +kernel
  have c10 : okAll 32 17 = true := by decide +kernel
  have c11 : okAll 49 12 = true := by decide +kernel
  rcases Nat.lt_or_ge a 8 with h1 | h1
  · exact okAll_spec c1 a h4 h1
  rcases Nat.lt_or_ge a 10 with h2 | h2
  · exact okAll_spec c2 a h1 h2
  rcases Nat.lt_or_ge a 11 with h3 | h3
  · exact okAll_spec c3 a h2 h3
  rcases Nat.lt_or_ge a 12 with h4' | h4'
  · exact okAll_spec c4 a h3 h4'
  rcases Nat.lt_or_ge a 13 with h5 | h5
  · exact okAll_spec c5 a h4' h5
  rcases Nat.lt_or_ge a 15 with h6 | h6
  · exact okAll_spec c6 a h5 h6
  rcases Nat.lt_or_ge a 18 with h7 | h7
  · exact okAll_spec c7 a h6 h7
  rcases Nat.lt_or_ge a 23 with h8 | h8
  · exact okAll_spec c8 a h7 h8
  rcases Nat.lt_or_ge a 32 with h9 | h9
  · exact okAll_spec c9 a h8 h9
  rcases Nat.lt_or_ge a 49 with h10 | h10
  · exact okAll_spec c10 a h9 h10
  · exact okAll_spec c11 a h10 (by omega)

theorem okAP_of {p a : ℕ} (ha : 4 ≤ a) (ha60 : a ≤ 60) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 10 * (a + 1)) : okAP p a = true :=
  allOdd_spec (srchA ha ha60) p hp3 (by omega) (by omega)

theorem okLow_of {p a : ℕ} (ha : 4 ≤ a) (hp3 : 3 ≤ p) (hpo : p % 2 = 1) (hpT : p < 10 * (a + 1))
    (hb : p ^ a < 2 * p * (10 * (a + 1)) ^ 10) : okLow p a = true := by
  have h := okAP_of ha (a_le1 hp3 hb) hp3 hpo hpT
  simp only [okAP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.1 with h1 | h1
  · omega
  · exact h1

theorem okLift_of {p a : ℕ} (ha : 4 ≤ a) (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hpT : p < 10 * (a + 1)) (h5 : p % 5 = 1)
    (hb : p ^ a < 13122 * p ^ 9 * (10 * (a + 1)) ^ 10) :
    okLift p (p ^ a) (gs p a) (10 * (a + 1)) = true := by
  have hp11 : 11 ≤ p := by omega
  have h := okAP_of ha (le_trans (a_le2 hp11 hb) (by norm_num)) hp3 hpo hpT
  simp only [okAP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h.2 with (h2 | h2) | h2
  · exact absurd h5 h2
  · omega
  · exact h2

theorem ok4i_true {a : ℕ} (h4 : 4 ≤ a) (h7 : a ≤ 7) : ok4i a = true := by
  have c : ok4i 4 && ok4i 5 && ok4i 6 && ok4i 7 = true := by decide +kernel
  simp only [Bool.and_eq_true] at c
  interval_cases a
  · exact c.1.1.1
  · exact c.1.1.2
  · exact c.1.2
  · exact c.2

theorem ok4ii_true : ok4ii = true := by decide +kernel

/-! ## The setting: `A B C H = p^a q⁴ r T` -/

/-- `x ⊥ n` gives `x⁴ ⊥ n`. -/
theorem cop4 {x n : ℕ} (h : Nat.Coprime x n) : Nat.Coprime (x * x * x * x) n :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left h h) h) h

/-- `n ⊥ x` gives `n ⊥ x⁴`. -/
theorem cop4r {x n : ℕ} (h : Nat.Coprime n x) : Nat.Coprime n (x * x * x * x) :=
  Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right h h) h) h

/-- `50 A < 51 P` when `(x - 1) A + 1 = x P` and `x ≥ 51`. -/
theorem abund_le {x A P : ℕ} (hx : 51 ≤ x) (g : (x - 1) * A + 1 = x * P) : 50 * A < 51 * P := by
  obtain ⟨s, rfl⟩ : ∃ s, x = s + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel] at g
  by_contra hc
  have hc := not_lt.1 hc
  have h1 := Nat.mul_le_mul_left s hc
  have h2 : 50 * P ≤ s * P := Nat.mul_le_mul_right P (by omega)
  nlinarith

/-- `p^a q⁴ r` (odd, distinct primes, `a ≥ 4`) with `A B (r + 1) H = p^a q⁴ r T`. -/
structure Ctx (p q r a T A H : ℕ) : Prop where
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
  hT : T = 10 * (a + 1)
  hA : A = gs p a
  hN : p ^ a * (q * q * q * q) * r * T = A * B5 q * (r + 1) * H

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

theorem p3 : 3 ≤ p := by have := c.hp.two_le; have := c.hpo; omega
theorem q3 : 3 ≤ q := by have := c.hq.two_le; have := c.hqo; omega
theorem r3 : 3 ≤ r := by have := c.hr.two_le; have := c.hro; omega
theorem T50 : 50 ≤ T := by have := c.ha; rw [c.hT]; omega
theorem Tev : T % 2 = 0 := by rw [c.hT]; omega
theorem Tpos : 0 < T := by have := c.T50; omega

theorem geom : (p - 1) * A + 1 = p ^ (a + 1) := by
  rw [c.hA]; exact gs_geom p (by have := c.p3; omega) a
theorem geom' : (p - 1) * A + 1 = p * p ^ a := by rw [c.geom, pow_succ, mul_comm]
theorem Alt : p ^ a < A := by rw [c.hA]; exact pow_lt_gs p a (by have := c.ha; omega)
theorem Apos : 0 < A := lt_of_le_of_lt (Nat.zero_le _) c.Alt
theorem pA : Nat.Coprime p A := by rw [c.hA]; exact (gs_coprime p a).symm
theorem paA : Nat.Coprime (p ^ a) A := Nat.Coprime.pow_left a c.pA

omit c in
theorem qqqqB : Nat.Coprime (q * q * q * q) (B5 q) := cop4 (B5_cop q).symm
omit c in
theorem rC : Nat.Coprime r (r + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right r)

theorem E1 : p ^ a ∣ B5 q * (r + 1) * H := by
  refine c.paA.dvd_of_dvd_mul_left
    (⟨q * q * q * q * r * T, ?_⟩ : p ^ a ∣ A * (B5 q * (r + 1) * H))
  rw [show A * (B5 q * (r + 1) * H) = A * B5 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E2 : q * q * q * q ∣ A * (r + 1) * H := by
  refine qqqqB.dvd_of_dvd_mul_left
    (⟨p ^ a * r * T, ?_⟩ : q * q * q * q ∣ B5 q * (A * (r + 1) * H))
  rw [show B5 q * (A * (r + 1) * H) = A * B5 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem E3 : r ∣ A * B5 q * H := by
  refine rC.dvd_of_dvd_mul_left
    (⟨p ^ a * (q * q * q * q) * T, ?_⟩ : r ∣ (r + 1) * (A * B5 q * H))
  rw [show (r + 1) * (A * B5 q * H) = A * B5 q * (r + 1) * H by ring, ← c.hN]
  ring

theorem D1 : A ∣ r * (q * q * q * q * T) := by
  refine c.paA.symm.dvd_of_dvd_mul_left
    (⟨B5 q * (r + 1) * H, ?_⟩ : A ∣ p ^ a * (r * (q * q * q * q * T)))
  rw [show p ^ a * (r * (q * q * q * q * T)) = p ^ a * (q * q * q * q) * r * T by ring, c.hN]
  ring

theorem D2 : B5 q ∣ r * (p ^ a * T) := by
  refine qqqqB.symm.dvd_of_dvd_mul_left
    (⟨A * (r + 1) * H, ?_⟩ : B5 q ∣ q * q * q * q * (r * (p ^ a * T)))
  rw [show q * q * q * q * (r * (p ^ a * T)) = p ^ a * (q * q * q * q) * r * T by ring, c.hN]
  ring

theorem Hpos : 0 < H := by
  rcases Nat.eq_zero_or_pos H with h | h
  · exfalso
    have e := c.hN
    rw [h, mul_zero] at e
    have : 0 < p ^ a * (q * q * q * q) * r * T := by
      have := c.hp.pos; have := c.hq.pos; have := c.hr.pos; have := c.Tpos; positivity
    omega
  · exact h

theorem HT : H < T := by
  by_contra hc
  have hc := not_lt.1 hc
  have h1 : p ^ a * (q * q * q * q) * r < A * B5 q * (r + 1) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c.Alt (B5_gt q)) (by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 c.Tpos
  have h3 : A * B5 q * (r + 1) * T ≤ A * B5 q * (r + 1) * H := Nat.mul_le_mul_left _ hc
  have := c.hN
  omega

theorem bigH {t : ℕ} (ht : t.Prime) (htT : T < t) : Nat.Coprime t H :=
  big_cop ht c.Hpos (by have := c.HT; omega)
theorem bigT {t : ℕ} (ht : t.Prime) (htT : T < t) : Nat.Coprime t T := big_cop ht c.Tpos htT
omit c in
theorem bigle {t m : ℕ} (ht : t.Prime) (htT : T < t) (hm : 0 < m) (hmT : m ≤ T) :
    Nat.Coprime t m := big_cop ht hm (by omega)

theorem ne_T {t : ℕ} (ht : t % 2 = 1) : t < T ∨ T < t := by have := c.Tev; omega

/-- A prime `t > T`, `t ≠ p`, is prime to `p^a T`. -/
theorem cop_paT {t : ℕ} (ht : t.Prime) (htp : t ≠ p) (htT : T < t) :
    Nat.Coprime t (p ^ a * T) :=
  Nat.Coprime.mul_right (Nat.Coprime.pow_right a ((Nat.coprime_primes ht c.hp).2 htp))
    (c.bigT ht htT)

/-- A prime `t > T`, `t ≠ q`, is prime to `q⁴ T`. -/
theorem cop_qT {t : ℕ} (ht : t.Prime) (htq : t ≠ q) (htT : T < t) :
    Nat.Coprime t (q * q * q * q * T) :=
  Nat.Coprime.mul_right (cop4r ((Nat.coprime_primes ht c.hq).2 htq)) (c.bigT ht htT)

theorem chkF (h : chk p (p ^ a) A T q r = true) : False :=
  chk_sound c.hqo c.hro c.q3 c.r3 c.hqr c.hpq c.hpr ⟨H, c.hN⟩ h

/-- `p^a ∣ X Y H` with `X ≤ U`, `Y ≤ V`: `p^a < U V T`. -/
theorem pa_lt {X Y U V : ℕ} (h : p ^ a ∣ X * Y * H) (hX : X ≤ U) (hY : Y ≤ V) (hX0 : 0 < X)
    (hY0 : 0 < Y) : p ^ a < U * V * T := by
  calc p ^ a ≤ X * Y * H := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hX0 hY0) c.Hpos) h
    _ ≤ U * V * H := Nat.mul_le_mul_right H (Nat.mul_le_mul hX hY)
    _ < U * V * T := Nat.mul_lt_mul_of_pos_left c.HT
        (Nat.mul_pos (lt_of_lt_of_le hX0 hX) (lt_of_lt_of_le hY0 hY))

theorem pa_gt_T : T < p ^ a := by
  have h1 := pow3_big a c.ha
  have h2 : 3 ^ a ≤ p ^ a := Nat.pow_le_pow_left c.p3 a
  rw [c.hT]; omega

theorem A_gt_T : T < A := lt_trans c.pa_gt_T c.Alt

/-- A prime `r > T` divides `A` or `B`. -/
theorem rAB (hrT : T < r) : r ∣ A ∨ r ∣ B5 q :=
  (Nat.Prime.dvd_mul c.hr).1 ((c.bigH c.hr hrT).dvd_of_dvd_mul_right c.E3)

/-- A prime `r > T` does not divide both `A` and `B`. -/
theorem not_both (hrT : T < r) (h1 : r ∣ A) (h2 : r ∣ B5 q) : False := by
  have h3 : r * r ∣ A * B5 q * (r + 1) * H :=
    Dvd.dvd.mul_right (Dvd.dvd.mul_right (Nat.mul_dvd_mul h1 h2) _) _
  rw [← c.hN, show p ^ a * (q * q * q * q) * r * T = r * (p ^ a * (q * q * q * q) * T) by ring]
    at h3
  have h5 : r ∣ p ^ a * (q * q * q * q) * T := Nat.dvd_of_mul_dvd_mul_left c.hr.pos h3
  have hc : Nat.Coprime r (p ^ a * (q * q * q * q) * T) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right a ((Nat.coprime_primes c.hr c.hp).2 c.hpr.symm))
      (cop4r ((Nat.coprime_primes c.hr c.hq).2 c.hqr.symm))) (c.bigT c.hr hrT)
  exact c.hr.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h5)

/-- `r ∣ A`: `A = r A₁` with `A₁ ∣ q⁴ T`. -/
theorem rA_split (hrA : r ∣ A) : ∃ A1, A = r * A1 ∧ A1 ∣ q * q * q * q * T ∧ 1 ≤ A1 := by
  obtain ⟨A1, hA1⟩ := hrA
  refine ⟨A1, hA1, ?_, ?_⟩
  · have h := c.D1
    rw [hA1] at h
    exact Nat.dvd_of_mul_dvd_mul_left c.hr.pos h
  · rcases Nat.eq_zero_or_pos A1 with h | h
    · have := c.Apos; rw [hA1, h, mul_zero] at this; omega
    · exact h

/-- `r ∣ A`: `gcd(p^a, r + 1) ∣ (p - 1) A₁ - 1` and `gcd(p^a, r + 1)² ≤ p^(a+1)`. -/
theorem rA_D {A1 : ℕ} (hA1 : A = r * A1) (h1 : 1 ≤ A1) :
    Nat.gcd (p ^ a) (r + 1) ∣ (p - 1) * A1 - 1 ∧
      Nat.gcd (p ^ a) (r + 1) * Nat.gcd (p ^ a) (r + 1) ≤ p ^ (a + 1) := by
  have hpA : 1 ≤ (p - 1) * A1 := le_trans (by have := c.p3; omega : 1 ≤ (p - 1) * 1)
    (Nat.mul_le_mul_left _ h1)
  have hd : Nat.gcd (p ^ a) (r + 1) ∣ (p - 1) * (r * A1) + 1 := by
    rw [← hA1, c.geom]
    exact (Nat.gcd_dvd_left _ _).trans (pow_dvd_pow p (Nat.le_succ a))
  have h2 := cong1 (g := Nat.gcd (p ^ a) (r + 1)) (q := r) (c := 1) (m := p - 1) (A1 := A1)
    (Nat.gcd_dvd_right _ _) hd (by rw [mul_one]; exact hpA)
  rw [mul_one] at h2
  refine ⟨h2, ?_⟩
  have h3 := sq_le (D := Nat.gcd (p ^ a) (r + 1)) (r := r) (s := (p - 1) * A1)
    (le_trans (by have := c.p3; omega : 2 ≤ (p - 1) * 1) (Nat.mul_le_mul_left _ h1))
    (Nat.gcd_dvd_right _ _) h2
  rw [← c.geom, hA1]
  calc Nat.gcd (p ^ a) (r + 1) * Nat.gcd (p ^ a) (r + 1) ≤ r * ((p - 1) * A1) + 1 := h3
    _ = (p - 1) * (r * A1) + 1 := by ring

/-- `p^a ∣ gcd(p^a, B) gcd(p^a, r + 1) H`. -/
theorem E1g : p ^ a ∣ Nat.gcd (p ^ a) (B5 q) * Nat.gcd (p ^ a) (r + 1) * H := dvd_gcd_gcd c.E1

/-- `q > T` and `q ∤ r + 1`: `A = q⁴ u` with `u ∣ r T`. -/
theorem qA_split (hqT : T < q) (hqC : ¬ q ∣ r + 1) :
    ∃ u, A = q * q * q * q * u ∧ u ∣ r * T ∧ 1 ≤ u := by
  have hc : Nat.Coprime (q * q * q * q) ((r + 1) * H) :=
    cop4 (Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd c.hq).2 hqC) (c.bigH c.hq hqT))
  have h := c.E2
  rw [show A * (r + 1) * H = A * ((r + 1) * H) by ring] at h
  obtain ⟨u, hu⟩ := hc.dvd_of_dvd_mul_right h
  refine ⟨u, hu, ?_, ?_⟩
  · have h2 := c.D1
    rw [hu, show r * (q * q * q * q * T) = q * q * q * q * (r * T) by ring] at h2
    exact Nat.dvd_of_mul_dvd_mul_left (by have := c.hq.pos; positivity) h2
  · rcases Nat.eq_zero_or_pos u with h0 | h0
    · have := c.Apos; rw [hu, h0, mul_zero] at this; omega
    · exact h0

/-- `r ∤ A`: `A ∣ q⁴ T`. -/
theorem A_dvd (hrA : ¬ r ∣ A) : A ∣ q * q * q * q * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrA).symm.dvd_of_dvd_mul_left c.D1

/-- `r ∤ B`: `B ∣ p^a T`. -/
theorem B_dvd (hrB : ¬ r ∣ B5 q) : B5 q ∣ p ^ a * T :=
  ((Nat.Prime.coprime_iff_not_dvd c.hr).2 hrB).symm.dvd_of_dvd_mul_left c.D2

theorem okLow' (hpT : p < T) (hb : p ^ a < 2 * p * T ^ 10) :
    okPQ p (p ^ a) A T = true ∧
      okRoots p (p ^ a) A T (A / Nat.gcd A (Nat.factorial T)) (decide (p ^ a < 2 * T ^ 7))
        (decide (p ^ a < 81 * p ^ 4 * T ^ 5)) = true := by
  have h := okLow_of c.ha c.p3 c.hpo (by rw [← c.hT]; exact hpT) (by rw [← c.hT]; exact hb)
  simp only [okLow, Bool.and_eq_true] at h
  rw [← c.hT, ← c.hA] at h
  exact h

theorem okLift' (hpT : p < T) (h5 : p % 5 = 1) (hb : p ^ a < 13122 * p ^ 9 * T ^ 10) :
    okLift p (p ^ a) A T = true := by
  have h := okLift_of c.ha c.p3 c.hpo (by rw [← c.hT]; exact hpT) h5 (by rw [← c.hT]; exact hb)
  rw [← c.hT, ← c.hA] at h
  exact h

end Ctx

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `p > T` -/

/-- `p > T > r`: `p^a ∣ B`. -/
theorem pa_dvd_B (hpT : T < p) (hrT : r < T) : p ^ a ∣ B5 q := by
  have hCT : r + 1 ≤ T := by have := c.Tev; have := c.hro; omega
  have hc : Nat.Coprime (p ^ a) ((r + 1) * H) :=
    Nat.Coprime.pow_left a (Nat.Coprime.mul_right (bigle c.hp hpT (by omega) hCT)
      (c.bigH c.hp hpT))
  have h := c.E1
  rw [show B5 q * (r + 1) * H = B5 q * ((r + 1) * H) by ring] at h
  exact hc.dvd_of_dvd_mul_right h

/-- `q < T`: `B < T⁴`. -/
theorem B_lt_T4 (hqT : q < T) : B5 q < T * T * T * T := by
  have h2 := B5_lt (q := q) (by have := c.q3; omega)
  have hq1 : q + 1 ≤ T := by have := c.Tev; have := c.hqo; omega
  have h3 : (q + 1) * (q + 1) * (q + 1) * (q + 1) ≤ T * T * T * T :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq1 hq1) hq1) hq1
  omega

omit c in
theorem T4_lt (hpT : T < p) : T * T * T * T < p ^ 4 := by
  calc T * T * T * T < p * p * p * p :=
        Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hpT hpT) hpT) hpT
    _ = p ^ 4 := by ring

/-- `p > T`, `q, r < T`: `p^a ∣ B < T⁴ < p⁴`. -/
theorem cfg_bss (hpT : T < p) (hqT : q < T) (hrT : r < T) : False := by
  have h1 := Nat.le_of_dvd (B5_pos q) (c.pa_dvd_B hpT hrT)
  have h2 := c.B_lt_T4 hqT
  have h3 := T4_lt hpT
  have h4 : p ^ 4 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos c.ha
  omega

/-- `p, q > T > r`: `A = q⁴ u`, `B = p^a v`, and `50 A < 51 p^a`, `50 B < 51 q⁴`. -/
theorem cfg_bbs (hpT : T < p) (hqT : T < q) (hrT : r < T) : False := by
  have hCT : r + 1 ≤ T := by have := c.Tev; have := c.hro; omega
  have hqC : ¬ q ∣ r + 1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  obtain ⟨u, hu, -, hu1⟩ := c.qA_split hqT hqC
  obtain ⟨v, hv⟩ := c.pa_dvd_B hpT hrT
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · have := B5_pos q; rw [hv, h, mul_zero] at this; omega
    · exact h
  have hp51 : 51 ≤ p := by have := c.T50; omega
  have hq51 : 51 ≤ q := by have := c.T50; omega
  have hA := abund_le hp51 c.geom'
  have hB := abund_le hq51
    (show (q - 1) * B5 q + 1 = q * (q * q * q * q) by rw [B5_geom (by omega)]; ring)
  rw [hu] at hA
  rw [hv] at hB
  have e2 : p ^ a * 1 ≤ p ^ a * v := Nat.mul_le_mul_left _ hv1
  rcases Nat.lt_or_ge u 2 with hu2 | hu2
  · rcases Nat.lt_or_ge v 2 with hv2 | hv2
    · obtain rfl : u = 1 := by omega
      obtain rfl : v = 1 := by omega
      have h1 := c.Alt
      have h2 := B5_gt q
      rw [hu] at h1
      rw [hv] at h2
      omega
    · have e3 : p ^ a * 2 ≤ p ^ a * v := Nat.mul_le_mul_left _ hv2
      have e1 : q * q * q * q * 1 ≤ q * q * q * q * u := Nat.mul_le_mul_left _ (by omega)
      omega
  · have e3 : q * q * q * q * 2 ≤ q * q * q * q * u := Nat.mul_le_mul_left _ hu2
    omega

/-- `p, q, r > T`: `H ∣ T`, so `σ(n) ≥ 2 n`, against `σ(n) / n < (51/50)² (52/51)`. -/
theorem cfg_bbb (hpT : T < p) (hqT : T < q) (hrT : T < r) : False := by
  have hcop : Nat.Coprime H (p ^ a * (q * q * q * q) * r) :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left a (c.bigH c.hp hpT))
      (cop4 (c.bigH c.hq hqT))) (c.bigH c.hr hrT)).symm
  have hHT : H ∣ T := hcop.dvd_of_dvd_mul_left ⟨A * B5 q * (r + 1), by rw [c.hN]; ring⟩
  obtain ⟨k, hk⟩ := hHT
  have hk2 : 2 ≤ k := by
    have h1 := c.HT
    have h2 := c.Tpos
    by_contra h
    interval_cases k <;> omega
  have hXY : A * B5 q * (r + 1) = p ^ a * (q * q * q * q) * r * k := by
    have e := c.hN
    rw [hk] at e
    have e2 : (p ^ a * (q * q * q * q) * r * k) * H = (A * B5 q * (r + 1)) * H := by
      rw [← e]; ring
    exact (Nat.eq_of_mul_eq_mul_right c.Hpos e2).symm
  have hp51 : 51 ≤ p := by have := c.T50; omega
  have hq51 : 51 ≤ q := by have := c.T50; omega
  have hr51 : 51 ≤ r := by have := c.T50; omega
  have hA := abund_le hp51 c.geom'
  have hB := abund_le hq51
    (show (q - 1) * B5 q + 1 = q * (q * q * q * q) by rw [B5_geom (by omega)]; ring)
  have hC : 51 * (r + 1) ≤ 52 * r := by omega
  have key : 127500 * (A * B5 q * (r + 1)) < 135252 * (p ^ a * (q * q * q * q) * r) := by
    calc 127500 * (A * B5 q * (r + 1)) = (50 * A) * (50 * B5 q) * (51 * (r + 1)) := by ring
      _ ≤ (50 * A) * (50 * B5 q) * (52 * r) := Nat.mul_le_mul_left _ hC
      _ < (51 * p ^ a) * (51 * (q * q * q * q)) * (52 * r) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' hA hB) (by omega)
      _ = 135252 * (p ^ a * (q * q * q * q) * r) := by ring
  rw [hXY] at key
  have e3 : p ^ a * (q * q * q * q) * r * 2 ≤ p ^ a * (q * q * q * q) * r * k :=
    Nat.mul_le_mul_left _ hk2
  omega

/-- `p > T > q`, `r > T`, `r ∣ A`: `gcd(p^a, B) ∈ {p², p³}` equals `B / gcd(B, T)` and `a ≤ 7`;
the kernel search `ok4i` finishes. -/
theorem bsb_rA (hpT : T < p) (hqT : q < T) (hrT : T < r) (hrA : r ∣ A) : False := by
  have hrB : ¬ r ∣ B5 q := fun h => c.not_both hrT hrA h
  have hBd := c.B_dvd hrB
  obtain ⟨A1, hA1, -, h1⟩ := c.rA_split hrA
  obtain ⟨-, hD2⟩ := c.rA_D hA1 h1
  have hPGD : p ^ a ∣ Nat.gcd (p ^ a) (B5 q) * Nat.gcd (p ^ a) (r + 1) :=
    (Nat.Coprime.pow_left a (c.bigH c.hp hpT)).dvd_of_dvd_mul_right c.E1g
  have hG4 : Nat.gcd (p ^ a) (B5 q) < p ^ 4 := by
    have h1 : Nat.gcd (p ^ a) (B5 q) ≤ B5 q := Nat.le_of_dvd (B5_pos q) (Nat.gcd_dvd_right _ _)
    have h2 := c.B_lt_T4 hqT
    have h3 := T4_lt hpT
    omega
  obtain ⟨j, -, hGj⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (B5 q))
  obtain ⟨i, -, hDi⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_left (p ^ a) (r + 1))
  have hj3 : j ≤ 3 := by
    by_contra h
    have : p ^ 4 ≤ p ^ j := Nat.pow_le_pow_right c.hp.pos (by omega)
    omega
  have hai : a ≤ i + j := by
    rw [hGj, hDi, ← pow_add] at hPGD
    have := (Nat.pow_dvd_pow_iff_le_right c.hp.one_lt).1 hPGD
    omega
  have h2i : 2 * i ≤ a + 1 := by
    rw [hDi, ← pow_add] at hD2
    by_contra h
    have := Nat.pow_lt_pow_right c.hp.one_lt (show a + 1 < i + i by omega)
    omega
  have ha7 : a ≤ 7 := by omega
  have hj2 : 2 ≤ j := by have := c.ha; omega
  have hBG : B5 q / Nat.gcd (B5 q) T = p ^ j := by
    have hcopT : Nat.Coprime (p ^ a) T := Nat.Coprime.pow_left a (c.bigT c.hp hpT)
    have e1 : Nat.gcd (B5 q) (p ^ a * T) = Nat.gcd (B5 q) (p ^ a) * Nat.gcd (B5 q) T :=
      Nat.Coprime.gcd_mul (B5 q) hcopT
    rw [Nat.gcd_eq_left hBd] at e1
    have hgT : 0 < Nat.gcd (B5 q) T := Nat.gcd_pos_of_pos_left _ (B5_pos q)
    rw [← hGj, Nat.gcd_comm (p ^ a) (B5 q)]
    calc B5 q / Nat.gcd (B5 q) T = Nat.gcd (B5 q) (p ^ a) * Nat.gcd (B5 q) T / Nat.gcd (B5 q) T := by
          rw [← e1]
      _ = Nat.gcd (B5 q) (p ^ a) := Nat.mul_div_cancel _ hgT
  have hr : A / Nat.gcd A (q * q * q * q * T) = r :=
    strip c.hr.pos hrA c.D1 (c.cop_qT c.hr c.hqr.symm hrT) c.Apos
  have hs := allOdd_spec (ok4i_true c.ha ha7) q c.q3 (by have := c.hT; omega) (by have := c.hqo; omega)
  simp only [ok4iM, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hs
  rw [← c.hT, hBG] at hs
  have hP : ok4iP a q p = true → False := by
    intro h
    simp only [ok4iP] at h
    rw [← c.hT, ← c.hA, hr] at h
    exact c.chkF h
  obtain ⟨⟨⟨hsq, hs2⟩, hcb⟩, hs3⟩ := hs
  rcases (show j = 2 ∨ j = 3 by omega) with rfl | rfl
  · have hy : isq (p ^ 2) = p := sqOK_eq hsq (le_of_eq (by ring)) (by rw [pow_two]; exact lt_succ_sq p)
    rw [hy] at hs2
    rcases hs2 with h | h
    · exact h (by ring)
    · exact hP h
  · have hy : icb (p ^ 3) = p :=
      cbOK_eq hcb (le_of_eq (by ring)) (by rw [show p ^ 3 = p * p * p by ring]; exact lt_succ_cb p)
    rw [hy] at hs3
    rcases hs3 with h | h
    · exact h (by ring)
    · exact hP h

/-- `p > T > q`, `r > T`, `r ∣ B`: `A ∣ q⁴ T < T⁵` forces `a = 4` and `p ≤ 131`, and
`σ(p⁴) ∤ 50 q⁴` (kernel search `ok4ii`). -/
theorem bsb_rB (hpT : T < p) (hqT : q < T) (hrA : ¬ r ∣ A) : False := by
  have hAd := c.A_dvd hrA
  have hA_le : A ≤ q * q * q * q * T :=
    Nat.le_of_dvd (by have := c.q3; have := c.Tpos; positivity) hAd
  have hqT4 : q * q * q * q < T * T * T * T :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hqT hqT) hqT) hqT
  have h5 : q * q * q * q * T < T * T * T * T * T := Nat.mul_lt_mul_of_pos_right hqT4 c.Tpos
  have hAlt := c.Alt
  have ha4 : a = 4 := by
    by_contra h
    have h1 : p ^ 5 ≤ p ^ a := Nat.pow_le_pow_right c.hp.pos (by have := c.ha; omega)
    have h2 : T * T * T * T * T < p ^ 5 := by
      calc T * T * T * T * T < p * p * p * p * p :=
            Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hpT hpT) hpT)
              hpT) hpT
        _ = p ^ 5 := by ring
    omega
  have hT50 : T = 50 := by rw [c.hT, ha4]
  have hp131 : p ≤ 131 := by
    by_contra h
    have hp133 : 133 ≤ p := by have := c.hpo; omega
    have h1 : 312900721 ≤ p ^ 4 := by
      have := Nat.pow_le_pow_left hp133 4
      norm_num at this
      exact this
    rw [ha4] at hAlt
    have hq49 : q ≤ 49 := by omega
    have h3 : q * q * q * q ≤ 49 * 49 * 49 * 49 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq49 hq49) hq49) hq49
    rw [hT50] at hA_le
    omega
  have h0 : allOdd (fun p => allOdd (fun q => q * q * q * q * 50 % gs p 4 != 0) 3 24) 51 41 =
    true := ok4ii_true
  have hs := allOdd_spec h0 p (by omega) (by omega) (by have := c.hpo; omega)
  have hs2 := allOdd_spec hs q c.q3 (by omega) (by have := c.hqo; omega)
  simp only [bne_iff_ne, ne_eq] at hs2
  apply hs2
  rw [show gs p 4 = A by rw [c.hA, ha4], show (50 : ℕ) = T by rw [hT50]]
  exact Nat.mod_eq_zero_of_dvd hAd

/-- `p > T > q`, `r > T`. -/
theorem cfg_bsb (hpT : T < p) (hqT : q < T) (hrT : T < r) : False := by
  rcases c.rAB hrT with hrA | hrB
  · exact c.bsb_rA hpT hqT hrT hrA
  · exact c.bsb_rB hpT hqT (fun h => c.not_both hrT h hrB)

end Ctx

theorem T6_le {p T : ℕ} (hp : 1 ≤ p) (hT : 1 ≤ T) : T * T * T * T * T * T ≤ 2 * p * T ^ 10 := by
  calc T * T * T * T * T * T = 1 * 1 * T ^ 6 := by ring
    _ ≤ 2 * p * T ^ 10 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hp) (Nat.pow_le_pow_right hT (by norm_num))

theorem T7_le {p T : ℕ} (hp : 1 ≤ p) (hT : 1 ≤ T) : 2 * T ^ 7 ≤ 2 * p * T ^ 10 := by
  calc 2 * T ^ 7 ≤ 2 * 1 * T ^ 10 := by
        rw [mul_one]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hT (by norm_num))
    _ ≤ 2 * p * T ^ 10 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hp)

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `p < T` -/

/-- `p, q < T`: `p^a < 2 p T¹⁰`. -/
theorem pq_bound (hqT : q < T) : p ^ a < 2 * p * T ^ 10 := by
  have hT0 := c.Tpos
  have h6 := T6_le (p := p) (T := T) c.hp.one_lt.le (by omega)
  have hq4 : q * q * q * q ≤ T * T * T * T :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hqT.le hqT.le) hqT.le) hqT.le
  have hq4T : q * q * q * q * T ≤ T * T * T * T * T := Nat.mul_le_mul_right T hq4
  have hA_lt : A ≤ q * q * q * q * T → p ^ a < 2 * p * T ^ 10 := by
    intro h
    have h1 := c.Alt
    have h2 : T * T * T * T * T ≤ T * T * T * T * T * T := Nat.le_mul_of_pos_right _ hT0
    omega
  rcases c.ne_T c.hro with hrT | hrT
  · -- `r < T`: `A ∣ r q⁴ T`
    have h1 : A ≤ r * (q * q * q * q * T) :=
      Nat.le_of_dvd (by have := c.hr.pos; have := c.q3; positivity) c.D1
    have h2 : r * (q * q * q * q * T) ≤ T * (T * T * T * T * T) := Nat.mul_le_mul hrT.le hq4T
    have h3 : T * (T * T * T * T * T) = T * T * T * T * T * T := by ring
    have h4 := c.Alt
    omega
  · rcases c.rAB hrT with hrA | hrB
    · -- `r ∣ A`: `p^a ∣ G D H` with `G ≤ B ≤ 2 q⁴` and `D ≤ (p - 1) A₁ ≤ p q⁴ T`
      obtain ⟨A1, hA1, hA1d, h1⟩ := c.rA_split hrA
      obtain ⟨hD1, -⟩ := c.rA_D hA1 h1
      have hA1le : A1 ≤ T * T * T * T * T :=
        le_trans (Nat.le_of_dvd (by have := c.q3; positivity) hA1d) hq4T
      have hpA1 : 2 ≤ (p - 1) * A1 :=
        le_trans (by have := c.p3; omega : 2 ≤ (p - 1) * 1) (Nat.mul_le_mul_left _ h1)
      have hD : Nat.gcd (p ^ a) (r + 1) ≤ p * (T * T * T * T * T) := by
        have e1 := Nat.le_of_dvd (by omega) hD1
        have e2 : (p - 1) * A1 ≤ p * (T * T * T * T * T) := Nat.mul_le_mul (Nat.sub_le p 1) hA1le
        omega
      have hG : Nat.gcd (p ^ a) (B5 q) ≤ 2 * (T * T * T * T) := by
        have e1 : Nat.gcd (p ^ a) (B5 q) ≤ B5 q := Nat.le_of_dvd (B5_pos q) (Nat.gcd_dvd_right _ _)
        have e2 := B5_le (q := q) (by have := c.q3; omega)
        omega
      have hpa := c.pa_lt c.E1g hG hD (Nat.gcd_pos_of_pos_left _ (pow_pos c.hp.pos a))
        (Nat.gcd_pos_of_pos_left _ (pow_pos c.hp.pos a))
      calc p ^ a < 2 * (T * T * T * T) * (p * (T * T * T * T * T)) * T := hpa
        _ = 2 * p * T ^ 10 := by ring
    · -- `r ∣ B`: `A ∣ q⁴ T`
      exact hA_lt (Nat.le_of_dvd (by have := c.q3; positivity)
        (c.A_dvd (fun h => c.not_both hrT h hrB)))

/-- `p, q < T`: the search `okPQ`. `A / gcd(A, q⁴ T)` divides `r`; if it is `r` the search
tried `(q, r)`; if it is `1`, then `r < T` (tried) or `r ∣ B` and `r = B / gcd(B, p^a T)` (tried). -/
theorem cfg_pq (hpT : p < T) (hqT : q < T) : False := by
  obtain ⟨hP, -⟩ := c.okLow' hpT (c.pq_bound hqT)
  have hs := allOdd_spec hP q c.q3 (by have := c.Tev; omega) (by have := c.hqo; omega)
  have hA2 : A / Nat.gcd A (q * q * q * q * T) ∣ r := div_gcd_dvd c.Apos c.D1
  split at hs
  · rename_i h1
    simp only [beq_iff_eq] at h1
    simp only [Bool.and_eq_true] at hs
    rcases c.ne_T c.hro with hrT | hrT
    · exact c.chkF (allOdd_spec hs.1 r c.r3 (by have := c.Tev; omega) (by have := c.hro; omega))
    · rcases c.rAB hrT with hrA | hrB
      · have e := strip c.hr.pos hrA c.D1 (c.cop_qT c.hr c.hqr.symm hrT) c.Apos
        rw [h1] at e
        exact c.hr.one_lt.ne e
      · have e := strip c.hr.pos hrB c.D2 (c.cop_paT c.hr c.hpr.symm hrT) (B5_pos q)
        rw [e] at hs
        exact c.chkF hs.2
  · rename_i h1
    simp only [beq_iff_eq] at h1
    rcases (Nat.dvd_prime c.hr).1 hA2 with h | h
    · exact absurd h h1
    · rw [h] at hs
      exact c.chkF hs

/-- `p < T < q`, `r < T` (case 5): `A = q⁴ u` with `u ∣ r T`, so `A / gcd(A, T!) = q⁴`; the bound
`p^a < 2 T⁷` comes from `gcd(B, p^a) ∣ q + (p - 1) u` and `B ≤ gcd(B, p^a) r T`. -/
theorem cfg_qbs (hpT : p < T) (hqT : T < q) (hrT : r < T) : False := by
  have hCT : r + 1 ≤ T := by have := c.Tev; have := c.hro; omega
  have hqC : ¬ q ∣ r + 1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  obtain ⟨u, hu, hurT, hu1⟩ := c.qA_split hqT hqC
  have hrT0 : 0 < r * T := Nat.mul_pos c.hr.pos c.Tpos
  have hule : u ≤ r * T := Nat.le_of_dvd hrT0 hurT
  -- the bound `p^a < 2 T⁷`
  have hG1 : Nat.gcd (B5 q) (p ^ a) ∣ q + (p - 1) * u := by
    apply quart_cong (Nat.gcd_dvd_left _ _)
    have h1 : Nat.gcd (B5 q) (p ^ a) ∣ p ^ (a + 1) :=
      (Nat.gcd_dvd_right _ _).trans (pow_dvd_pow p (Nat.le_succ a))
    rw [← c.geom, hu] at h1
    rw [show (p - 1) * u * (q * q * q * q) + 1 = (p - 1) * (q * q * q * q * u) + 1 by ring]
    exact h1
  have hG2 : Nat.gcd (B5 q) (p ^ a) ≤ q + (p - 1) * u :=
    Nat.le_of_dvd (by have := c.q3; omega) hG1
  have hB : B5 q ≤ Nat.gcd (B5 q) (p ^ a) * (r * T) :=
    le_gcd_mul hrT0 (pow_pos c.hp.pos a)
      (by have h := c.D2; rw [show r * (p ^ a * T) = p ^ a * (r * T) by ring] at h; exact h)
  have hrT2 : r * T ≤ T * T := Nat.mul_le_mul_right T hrT.le
  have hpu : (p - 1) * u ≤ T * (T * T) := Nat.mul_le_mul (by omega) (le_trans hule hrT2)
  have hQ : q * q * q * q < (q + T * (T * T)) * (T * T) := by
    calc q * q * q * q < B5 q := B5_gt q
      _ ≤ Nat.gcd (B5 q) (p ^ a) * (r * T) := hB
      _ ≤ (q + T * (T * T)) * (T * T) := Nat.mul_le_mul (by omega) hrT2
  have hq3 : q < T * (T * T) := by
    by_contra hc
    have hc := not_lt.1 hc
    have e1 : (q + T * (T * T)) * (T * T) ≤ (q + q) * (T * T) := Nat.mul_le_mul_right _ (by omega)
    have e2 : T * T * 2 ≤ q * q * q := by
      have f1 : T * T * T ≤ q * q * q := Nat.mul_le_mul (Nat.mul_le_mul hqT.le hqT.le) hqT.le
      have f2 : T * T * 2 ≤ T * T * T := Nat.mul_le_mul_left _ (by have := c.T50; omega)
      omega
    have e3 : q * (T * T * 2) ≤ q * (q * q * q) := Nat.mul_le_mul_left q e2
    have e4 : (q + q) * (T * T) = q * (T * T * 2) := by ring
    have e5 : q * (q * q * q) = q * q * q * q := by ring
    omega
  have hQ2 : q * q * q * q < 2 * (T * T * T * T * T) := by
    calc q * q * q * q < (q + T * (T * T)) * (T * T) := hQ
      _ ≤ (T * (T * T) + T * (T * T)) * (T * T) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (T * T * T * T * T) := by ring
  have hb7 : p ^ a < 2 * T ^ 7 := by
    calc p ^ a < A := c.Alt
      _ = q * q * q * q * u := hu
      _ ≤ q * q * q * q * (T * T) := Nat.mul_le_mul_left _ (le_trans hule hrT2)
      _ < 2 * (T * T * T * T * T) * (T * T) :=
          Nat.mul_lt_mul_of_pos_right hQ2 (Nat.mul_pos c.Tpos c.Tpos)
      _ = 2 * T ^ 7 := by ring
  have hb10 : p ^ a < 2 * p * T ^ 10 :=
    lt_of_lt_of_le hb7 (T7_le c.hp.one_lt.le (by have := c.Tpos; omega))
  obtain ⟨-, hR⟩ := c.okLow' hpT hb10
  rw [decide_eq_true hb7] at hR
  -- `A / gcd(A, T!) = q⁴`
  have hqF : Nat.Coprime (q * q * q * q) (Nat.factorial T) :=
    cop4 ((Nat.Prime.coprime_iff_not_dvd c.hq).2 fun h => by
      have := (Nat.Prime.dvd_factorial c.hq).1 h; omega)
  have huF : u ∣ Nat.factorial T := by
    refine hurT.trans ?_
    have h1 : r ∣ Nat.factorial (T - 1) := Nat.dvd_factorial c.hr.pos (by omega)
    calc r * T ∣ Nat.factorial (T - 1) * T := mul_dvd_mul_right h1 T
      _ = Nat.factorial T := by
          rw [mul_comm]; exact Nat.mul_factorial_pred (by have := c.Tpos; omega)
  have hM : A / Nat.gcd A (Nat.factorial T) = q * q * q * q := div_gcd_of hu huF hqF (by omega)
  have h4 := okRoots_r4 hR hM
  exact c.chkF (allOdd_spec h4 r c.r3 (by have := c.Tev; omega) (by have := c.hro; omega))

end Ctx

/-- The abundancy argument of case 6. From `(p - 1) A + 1 = p P` and `P Z T = A (Z + X) H`:
`(p - 1) P Z T + (Z + X) H = p P (Z + X) H`. If `p H > (p - 1) T` this forces `H ≥ P`; if
`p H = (p - 1) T` then `p P Z = (p - 1) A (Z + X)` is odd and even; so `p H < (p - 1) T`, and then
`Z < p H X`. -/
theorem abund6 {p P A Z X T H : ℕ} (hg : (p - 1) * A + 1 = p * P)
    (hN : P * Z * T = A * (Z + X) * H) (hHP : H < P) (hH0 : 0 < H) (hT0 : 0 < T) (hZ0 : 0 < Z)
    (hodd : p * P * Z % 2 = 1) (hpo : p % 2 = 1) : Z < p * H * X := by
  have k : (p - 1) * (P * Z * T) + (Z + X) * H = p * P * (Z + X) * H := by
    rw [hN, ← hg]; ring
  rcases lt_trichotomy (p * H) ((p - 1) * T) with h | h | h
  · have e1 : (p * H + 1) * (P * Z) ≤ (p - 1) * T * (P * Z) := Nat.mul_le_mul_right _ h
    have e2 : (p - 1) * (P * Z * T) = (p - 1) * T * (P * Z) := by ring
    have e3 : p * P * (Z + X) * H = P * (p * H * X) + p * H * (P * Z) := by ring
    have e4 : (p * H + 1) * (P * Z) = p * H * (P * Z) + P * Z := by ring
    have e5 : 0 < (Z + X) * H := Nat.mul_pos (by omega) hH0
    have e6 : P * Z < P * (p * H * X) := by omega
    exact Nat.lt_of_mul_lt_mul_left e6
  · exfalso
    have e0 : p * P * Z * T = A * (Z + X) * (p - 1) * T := by
      calc p * P * Z * T = p * (P * Z * T) := by ring
        _ = p * (A * (Z + X) * H) := by rw [hN]
        _ = A * (Z + X) * (p * H) := by ring
        _ = A * (Z + X) * ((p - 1) * T) := by rw [h]
        _ = A * (Z + X) * (p - 1) * T := by ring
    have e := Nat.eq_of_mul_eq_mul_right hT0 e0
    have h2 : 2 ∣ A * (Z + X) * (p - 1) := Dvd.dvd.mul_left (by omega) _
    omega
  · exfalso
    have f1 : P * (Z + X) * ((p - 1) * T + 1) ≤ P * (Z + X) * (p * H) := Nat.mul_le_mul_left _ h
    have f2 : P * (Z + X) * ((p - 1) * T + 1) =
        (p - 1) * T * (P * Z) + (p - 1) * T * (P * X) + (Z + X) * P := by ring
    have f3 : p * P * (Z + X) * H = P * (Z + X) * (p * H) := by ring
    have f4 : (p - 1) * (P * Z * T) = (p - 1) * T * (P * Z) := by ring
    have f5 : (Z + X) * P ≤ (Z + X) * H := by omega
    have f6 : P ≤ H := Nat.le_of_mul_le_mul_left f5 (by omega)
    omega

theorem P81_le {p T : ℕ} (hpT : p < T) (hT : 7 ≤ T) : 81 * p ^ 4 * T ^ 5 ≤ 2 * p * T ^ 10 := by
  have h1 : p ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left hpT.le 3
  have h2 : 81 ≤ 2 * T ^ 2 := by
    have := Nat.pow_le_pow_left hT 2
    norm_num at this
    omega
  calc 81 * p ^ 4 * T ^ 5 = p * (81 * p ^ 3 * T ^ 5) := by ring
    _ ≤ p * (81 * T ^ 3 * T ^ 5) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1))
    _ = p * (81 * T ^ 8) := by ring
    _ ≤ p * (2 * T ^ 2 * T ^ 8) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
    _ = 2 * p * T ^ 10 := by ring

namespace Ctx

variable {p q r a T A H : ℕ} (c : Ctx p q r a T A H)
include c

/-! ### `p < T < q, r` (case 6) -/

/-- `A = q⁴ u`: `gcd(B, p^a) ∣ q + (p - 1) u`. -/
theorem qA_G {u : ℕ} (hu : A = q * q * q * q * u) : Nat.gcd (B5 q) (p ^ a) ∣ q + (p - 1) * u := by
  apply quart_cong (Nat.gcd_dvd_left _ _)
  have h1 : Nat.gcd (B5 q) (p ^ a) ∣ p ^ (a + 1) :=
    (Nat.gcd_dvd_right _ _).trans (pow_dvd_pow p (Nat.le_succ a))
  rw [← c.geom, hu] at h1
  rw [show (p - 1) * u * (q * q * q * q) + 1 = (p - 1) * (q * q * q * q * u) + 1 by ring]
  exact h1

/-- `p < T < q, r`: `q < r`. Otherwise `q ∤ r + 1` (parity), so `A = q⁴ u`, and
`q⁴ < B ≤ gcd(B, p^a) r T` (or `≤ gcd(B, p^a) T`) with `gcd(B, p^a) ≤ q + (p - 1) u` is too small. -/
theorem r_gt_q (hpT : p < T) (hqT : T < q) (hrT : T < r) : q < r := by
  rcases lt_trichotomy q r with h | h | h
  · exact h
  · exact absurd h c.hqr
  · exfalso
    have hqC : ¬ q ∣ r + 1 := fun hd => by
      have := Nat.le_of_dvd (by omega) hd
      have := c.hqo; have := c.hro
      omega
    obtain ⟨u, hu, hurT, hu1⟩ := c.qA_split hqT hqC
    have hG2 : Nat.gcd (B5 q) (p ^ a) ≤ q + (p - 1) * u :=
      Nat.le_of_dvd (by have := c.q3; omega) (c.qA_G hu)
    have hp1 : p - 1 ≤ T := by omega
    by_cases hrB : r ∣ B5 q
    · -- `r ∤ A`, so `u ∣ T`
      have hrA : ¬ r ∣ A := fun h' => c.not_both hrT h' hrB
      have huT : u ∣ T := by
        have hru : Nat.Coprime u r := ((Nat.Prime.coprime_iff_not_dvd c.hr).2 fun h' =>
          hrA (by rw [hu]; exact Dvd.dvd.mul_left h' _)).symm
        exact hru.dvd_of_dvd_mul_left hurT
      have huT' : u ≤ T := Nat.le_of_dvd c.Tpos huT
      have hB : B5 q ≤ Nat.gcd (B5 q) (p ^ a) * (r * T) :=
        le_gcd_mul (Nat.mul_pos c.hr.pos c.Tpos) (pow_pos c.hp.pos a)
          (by have h' := c.D2; rw [show r * (p ^ a * T) = p ^ a * (r * T) by ring] at h'; exact h')
      have hpu : (p - 1) * u ≤ T * T := Nat.mul_le_mul hp1 huT'
      have hrq : r * T ≤ q * T := Nat.mul_le_mul_right T h.le
      have hQ : q * q * q * q < (q + T * T) * (q * T) := by
        calc q * q * q * q < B5 q := B5_gt q
          _ ≤ Nat.gcd (B5 q) (p ^ a) * (r * T) := hB
          _ ≤ (q + T * T) * (q * T) := Nat.mul_le_mul (by omega) hrq
      have f1 : q * q * (T + 1) ≤ q * q * q := Nat.mul_le_mul_left _ hqT
      have f2 : T * T * T ≤ q * q * T := Nat.mul_le_mul_right T (Nat.mul_le_mul hqT.le hqT.le)
      have f3 : q * T ≤ q * q := Nat.mul_le_mul_left q hqT.le
      have f4 : q * q * (T + 1) = q * q * T + q * q := by ring
      have f5 : q * T + T * T * T ≤ q * q * q := by omega
      have f6 : q * (q * T + T * T * T) ≤ q * (q * q * q) := Nat.mul_le_mul_left q f5
      have f7 : (q + T * T) * (q * T) = q * (q * T + T * T * T) := by ring
      have f8 : q * (q * q * q) = q * q * q * q := by ring
      omega
    · -- `B ∣ p^a T`
      have hB : B5 q ≤ Nat.gcd (B5 q) (p ^ a) * T :=
        le_gcd_mul c.Tpos (pow_pos c.hp.pos a) (c.B_dvd hrB)
      have hule : u ≤ q * T := le_trans (Nat.le_of_dvd (Nat.mul_pos c.hr.pos c.Tpos) hurT)
        (Nat.mul_le_mul_right T h.le)
      have hpu : (p - 1) * u ≤ T * (q * T) := Nat.mul_le_mul hp1 hule
      have hQ : q * q * q * q < (q + T * (q * T)) * T := by
        calc q * q * q * q < B5 q := B5_gt q
          _ ≤ Nat.gcd (B5 q) (p ^ a) * T := hB
          _ ≤ (q + T * (q * T)) * T := Nat.mul_le_mul_right T (by omega)
      have f1 : (T + 1) * (T + 1) * (T + 1) ≤ q * q * q := Nat.mul_le_mul (Nat.mul_le_mul hqT hqT) hqT
      have f2 : (T + 1) * (T + 1) * (T + 1) = T * T * T + 3 * (T * T) + 3 * T + 1 := by ring
      have f3 : T + T * T * T ≤ q * q * q := by omega
      have f4 : q * (T + T * T * T) ≤ q * (q * q * q) := Nat.mul_le_mul_left q f3
      have f5 : (q + T * (q * T)) * T = q * (T + T * T * T) := by ring
      have f6 : q * (q * q * q) = q * q * q * q := by ring
      omega

/-- `p < T < q < r`: `q < 3 p T`, from `abund6` with `Z = q⁴ r`, `X = (q³ + q² + q + 1) r + B`. -/
theorem q_lt_3pT (hpT : p < T) (hqT : T < q) (hqr : q < r) : q < 3 * p * T := by
  obtain ⟨X, hX⟩ : ∃ X, X = (q * q * q + q * q + q + 1) * r + B5 q := ⟨_, rfl⟩
  have eB : B5 q * (r + 1) = q * q * q * q * r + X := by rw [hX, B5]; ring
  have hN' : p ^ a * (q * q * q * q * r) * T = A * (q * q * q * q * r + X) * H := by
    rw [← eB]
    calc p ^ a * (q * q * q * q * r) * T = p ^ a * (q * q * q * q) * r * T := by ring
      _ = A * B5 q * (r + 1) * H := c.hN
      _ = A * (B5 q * (r + 1)) * H := by ring
  have hodd : p * p ^ a * (q * q * q * q * r) % 2 = 1 := by
    have hp' : Odd p := Nat.odd_iff.2 c.hpo
    have hq' : Odd q := Nat.odd_iff.2 c.hqo
    have hr' : Odd r := Nat.odd_iff.2 c.hro
    exact Nat.odd_iff.1 ((hp'.mul hp'.pow).mul ((((hq'.mul hq').mul hq').mul hq').mul hr'))
  have hZ := abund6 c.geom' hN' (lt_trans c.HT c.pa_gt_T) c.Hpos c.Tpos
    (by have := c.hq.pos; have := c.hr.pos; positivity) hodd c.hpo
  have hK : q < 3 * (p * H) := by
    by_contra hc
    have hc := not_lt.1 hc
    have g2 : 3 * (p * H * X) ≤ q * X := by
      calc 3 * (p * H * X) = 3 * (p * H) * X := by ring
        _ ≤ q * X := Nat.mul_le_mul_right _ hc
    have g3 : q * B5 q < r * B5 q := Nat.mul_lt_mul_of_pos_right hqr (B5_pos q)
    have g4 : q * X = q * ((q * q * q + q * q + q + 1) * r) + q * B5 q := by rw [hX]; ring
    have g5 : q * ((q * q * q + q * q + q + 1) * r) + r * B5 q =
        r * (2 * (q * q * q * q) + 2 * (q * q * q) + 2 * (q * q) + 2 * q + 1) := by rw [B5]; ring
    have i1 : q * q * q * 3 ≤ q * q * q * q := Nat.mul_le_mul_left _ c.q3
    have i2 : q * q * 3 ≤ q * q * q := Nat.mul_le_mul_left _ c.q3
    have i3 : q * 3 ≤ q * q := Nat.mul_le_mul_left _ c.q3
    have g6 : 2 * (q * q * q * q) + 2 * (q * q * q) + 2 * (q * q) + 2 * q + 1 ≤
        3 * (q * q * q * q) := by omega
    have g7 := Nat.mul_le_mul_left r g6
    have g8 : r * (3 * (q * q * q * q)) = 3 * (q * q * q * q * r) := by ring
    omega
  have hpH : p * H < p * T := Nat.mul_lt_mul_of_pos_left c.HT c.hp.pos
  have e : 3 * p * T = 3 * (p * T) := by ring
  omega

/-- Case 6, `r ∣ B` (so `r ∤ A`): `A ∣ q⁴ T`, so `A / gcd(A, T!) = gcd(A, q⁴) = q^α` with
`1 ≤ α ≤ 4`, and `r = B / gcd(B, p^a T)`; `p^a < A ≤ q⁴ T < 81 p⁴ T⁵`. -/
theorem bb_rB (hpT : p < T) (hqT : T < q) (hrT : T < r) (hqr : q < r) (hrB : r ∣ B5 q) :
    False := by
  have hrA : ¬ r ∣ A := fun h => c.not_both hrT h hrB
  have hAd := c.A_dvd hrA
  have h3 := c.q_lt_3pT hpT hqT hqr
  have hb81 : p ^ a < 81 * p ^ 4 * T ^ 5 := by
    have h1 : A ≤ q * q * q * q * T :=
      Nat.le_of_dvd (by have := c.q3; have := c.Tpos; positivity) hAd
    have h2 : q * q * q * q < (3 * p * T) * (3 * p * T) * (3 * p * T) * (3 * p * T) :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h3 h3) h3) h3
    have h4 : q * q * q * q * T < (3 * p * T) * (3 * p * T) * (3 * p * T) * (3 * p * T) * T :=
      Nat.mul_lt_mul_of_pos_right h2 c.Tpos
    have h5 : (3 * p * T) * (3 * p * T) * (3 * p * T) * (3 * p * T) * T = 81 * p ^ 4 * T ^ 5 := by
      ring
    have h6 := c.Alt
    omega
  have hb10 : p ^ a < 2 * p * T ^ 10 :=
    lt_of_lt_of_le hb81 (P81_le hpT (by have := c.T50; omega))
  obtain ⟨-, hR⟩ := c.okLow' hpT hb10
  rw [decide_eq_true hb81] at hR
  -- `A / gcd(A, T!) = q^α`
  have hg4 : Nat.gcd A (q * q * q * q) ∣ q ^ 4 :=
    (Nat.gcd_dvd_right A _).trans (dvd_of_eq (by ring))
  obtain ⟨α, hα4, hgα⟩ := (Nat.dvd_prime_pow c.hq).1 hg4
  have hAd' : A ∣ T * (q * q * q * q) := by rw [mul_comm T]; exact hAd
  have hu : A / Nat.gcd A (q * q * q * q) ∣ T := div_gcd_dvd c.Apos hAd'
  have hA_eq : A = Nat.gcd A (q * q * q * q) * (A / Nat.gcd A (q * q * q * q)) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hu0 : 0 < A / Nat.gcd A (q * q * q * q) :=
    Nat.div_pos (Nat.le_of_dvd c.Apos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ c.Apos)
  have hcopF : Nat.Coprime (Nat.gcd A (q * q * q * q)) (Nat.factorial T) := by
    rw [hgα]
    exact Nat.Coprime.pow_left α ((Nat.Prime.coprime_iff_not_dvd c.hq).2 fun h => by
      have := (Nat.Prime.dvd_factorial c.hq).1 h; omega)
  have huF : A / Nat.gcd A (q * q * q * q) ∣ Nat.factorial T :=
    hu.trans (Nat.dvd_factorial c.Tpos le_rfl)
  have hM : A / Nat.gcd A (Nat.factorial T) = q ^ α := by
    rw [← hgα]; exact div_gcd_of hA_eq huF hcopF hu0
  have hα1 : 1 ≤ α := by
    by_contra h0
    have hα0 : α = 0 := by omega
    rw [hα0, pow_zero] at hgα
    rw [hgα, Nat.div_one] at hu
    have := Nat.le_of_dvd c.Tpos hu
    have := c.A_gt_T
    omega
  have hMq : A / Nat.gcd A (Nat.factorial T) = q ∨ A / Nat.gcd A (Nat.factorial T) = q * q ∨
      A / Nat.gcd A (Nat.factorial T) = q * q * q ∨
      A / Nat.gcd A (Nat.factorial T) = q * q * q * q := by
    rw [hM]
    interval_cases α
    · left; ring
    · right; left; ring
    · right; right; left; ring
    · right; right; right; ring
  have hk := okRoots_k hR hMq
  simp only [okR] at hk
  rw [strip c.hr.pos hrB c.D2 (c.cop_paT c.hr c.hpr.symm hrT) (B5_pos q)] at hk
  exact c.chkF hk

/-- Case 6, `r ∣ A` (so `r ∤ B`): `B ∣ p^a T` gives `G = gcd(B, p^a) > T³`, so `p ≠ 5`,
`p ∣ B`, `p ≡ 1 (mod 5)`. With `p^(k-1) ≤ 3 p T < p^k`, `p^k ∣ G ∣ B ∣ q⁵ - 1`, and `q < 3 p T < p^k`
is the lift of `q mod p` (`lift_unique`); `r = A / gcd(A, q⁴ T)`. -/
theorem bb_rA (hpT : p < T) (hqT : T < q) (hrT : T < r) (hqr : q < r) (hrA : r ∣ A) : False := by
  have hrB : ¬ r ∣ B5 q := fun h => c.not_both hrT hrA h
  have hBd := c.B_dvd hrB
  have h3 := c.q_lt_3pT hpT hqT hqr
  have hT1 : 1 ≤ T := by have := c.Tpos; omega
  have hT50 := c.T50
  have hT3 : 1 * 1 * T ≤ T * T * T := Nat.mul_le_mul (Nat.mul_le_mul hT1 hT1) le_rfl
  -- `G = gcd(B, p^a) > T³`
  have hBG : B5 q ≤ Nat.gcd (B5 q) (p ^ a) * T := le_gcd_mul c.Tpos (pow_pos c.hp.pos a) hBd
  have hT4 : T * T * T * T < B5 q := by
    have h1 : T * T * T * T < q * q * q * q :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hqT hqT) hqT) hqT
    have h2 := B5_gt q
    omega
  have hG3 : T * T * T < Nat.gcd (B5 q) (p ^ a) := by
    by_contra hc
    have hc := not_lt.1 hc
    have := Nat.mul_le_mul_right T hc
    omega
  obtain ⟨j, -, hGj⟩ := (Nat.dvd_prime_pow c.hp).1 (Nat.gcd_dvd_right (B5 q) (p ^ a))
  have hp5 : p ≠ 5 := by
    intro h5
    have hj1 : j ≤ 1 := by
      by_contra hj
      apply B5_not25 q
      have h25 : 25 ∣ Nat.gcd (B5 q) (p ^ a) := by
        rw [hGj, h5, show (25 : ℕ) = 5 ^ 2 by norm_num]
        exact pow_dvd_pow 5 (by omega)
      exact h25.trans (Nat.gcd_dvd_left _ _)
    have hG5 : Nat.gcd (B5 q) (p ^ a) ≤ 5 := by
      rw [hGj, h5]
      calc 5 ^ j ≤ 5 ^ 1 := Nat.pow_le_pow_right (by norm_num) hj1
        _ = 5 := by norm_num
    omega
  have hj0 : 1 ≤ j := by
    by_contra h0
    have hj : j = 0 := by omega
    rw [hj, pow_zero] at hGj
    omega
  have hpB : p ∣ B5 q := by
    have h1 : p ∣ Nat.gcd (B5 q) (p ^ a) := by rw [hGj]; exact dvd_pow_self p (by omega)
    exact h1.trans (Nat.gcd_dvd_left _ _)
  have h5 := p_mod5 c.hp hp5 hpB
  -- the bound `p^a < 13122 p⁹ T¹⁰`
  obtain ⟨A1, hA1, hA1d, hA11⟩ := c.rA_split hrA
  obtain ⟨hD1, -⟩ := c.rA_D hA1 hA11
  have hq4T0 : 0 < q * q * q * q * T := by have := c.q3; have := c.Tpos; positivity
  have hA1le : A1 ≤ q * q * q * q * T := Nat.le_of_dvd hq4T0 hA1d
  have hpA1 : 2 ≤ (p - 1) * A1 :=
    le_trans (by have := c.p3; omega : 2 ≤ (p - 1) * 1) (Nat.mul_le_mul_left _ hA11)
  have hD : Nat.gcd (p ^ a) (r + 1) ≤ p * (q * q * q * q * T) := by
    have e1 := Nat.le_of_dvd (by omega) hD1
    have e2 : (p - 1) * A1 ≤ p * (q * q * q * q * T) := Nat.mul_le_mul (Nat.sub_le p 1) hA1le
    omega
  have hG : Nat.gcd (p ^ a) (B5 q) ≤ 2 * (q * q * q * q) := by
    have e1 : Nat.gcd (p ^ a) (B5 q) ≤ B5 q := Nat.le_of_dvd (B5_pos q) (Nat.gcd_dvd_right _ _)
    have e2 := B5_le (q := q) (by have := c.q3; omega)
    omega
  have hpa := c.pa_lt c.E1g hG hD (Nat.gcd_pos_of_pos_left _ (pow_pos c.hp.pos a))
    (Nat.gcd_pos_of_pos_left _ (pow_pos c.hp.pos a))
  have hb : p ^ a < 13122 * p ^ 9 * T ^ 10 := by
    have e1 : q * q * q * q < (3 * p * T) * (3 * p * T) * (3 * p * T) * (3 * p * T) :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h3 h3) h3) h3
    calc p ^ a < 2 * (q * q * q * q) * (p * (q * q * q * q * T)) * T := hpa
      _ = 2 * p * T * T * ((q * q * q * q) * (q * q * q * q)) := by ring
      _ ≤ 2 * p * T * T * (((3 * p * T) * (3 * p * T) * (3 * p * T) * (3 * p * T)) *
            ((3 * p * T) * (3 * p * T) * (3 * p * T) * (3 * p * T))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul e1.le e1.le)
      _ = 13122 * p ^ 9 * T ^ 10 := by ring
  -- the lift
  obtain ⟨k, hk1, hk2, hk3⟩ := okLift_spec (c.okLift' hpT h5 hb)
  have h3T : 3 * p * T < T * T * T := by
    have e1 : 3 * T ≤ T * T := Nat.mul_le_mul_right T (by omega)
    have e2 : 3 * p < T * T := by omega
    exact Nat.mul_lt_mul_of_pos_right e2 c.Tpos
  have hkj : k ≤ j := by
    by_contra hc
    have h1 : p ^ j ≤ p ^ (k - 1) := Nat.pow_le_pow_right c.hp.pos (by omega)
    omega
  have hpkB : p ^ k ∣ B5 q := by
    have h1 : p ^ k ∣ Nat.gcd (B5 q) (p ^ a) := by rw [hGj]; exact pow_dvd_pow p hkj
    exact h1.trans (Nat.gcd_dvd_left _ _)
  have hqB : (q : ℤ) ^ 5 - 1 = ((q : ℤ) - 1) * (B5 q : ℤ) := by
    have e := B5_geom (q := q) (by have := c.q3; omega)
    zify [show 1 ≤ q by have := c.q3; omega] at e
    linear_combination -e
  have hx : (p : ℤ) ^ k ∣ (q : ℤ) ^ 5 - 1 := by
    rw [hqB]
    exact Dvd.dvd.mul_left (by exact_mod_cast hpkB) _
  have hq5 : q ^ 5 % p = 1 := by
    obtain ⟨m, hm⟩ := id hpB
    have e := B5_geom (q := q) (by have := c.q3; omega)
    have e2 : q ^ 5 = 1 + p * ((q - 1) * m) := by
      calc q ^ 5 = q * q * q * q * q := by ring
        _ = (q - 1) * B5 q + 1 := e.symm
        _ = 1 + p * ((q - 1) * m) := by rw [hm]; ring
    rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.hp.one_lt]
  have hz : (q % p) ^ 5 % p = 1 := by rw [← Nat.pow_mod]; exact hq5
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ := okLift1_spec (hk3 (q % p) (Nat.mod_lt q c.hp.pos)) hz
  have hw : (p : ℤ) ^ k ∣ (w : ℤ) ^ 5 - 1 := by
    obtain ⟨m, hm⟩ : ∃ m, m = w ^ 5 / p ^ k := ⟨_, rfl⟩
    have e := Nat.div_add_mod (w ^ 5) (p ^ k)
    rw [hw1, ← hm] at e
    refine ⟨(m : ℤ), ?_⟩
    have e2 : ((p ^ k * m + 1 : ℕ) : ℤ) = ((w ^ 5 : ℕ) : ℤ) := by rw [e]
    push_cast at e2
    linarith
  have hxw : (p : ℤ) ∣ (q : ℤ) - (w : ℤ) := Nat.modEq_iff_dvd.1 hw2
  have hpx : ¬ (p : ℤ) ∣ (q : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact fun h => c.hpq ((Nat.prime_dvd_prime_iff_eq c.hp c.hq).1 h)
  have hl := lift_unique c.hp hp5 hx hw hxw hpx
  have hqw : q = w := by
    have hm : Nat.ModEq (p ^ k) w q := by
      apply Nat.modEq_iff_dvd.2
      rw [Nat.cast_pow]
      exact hl
    have hqk : q < p ^ k := lt_trans h3 hk1
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt hw3, Nat.mod_eq_of_lt hqk] at hm
    exact hm.symm
  rw [← hqw] at hw4
  rw [strip c.hr.pos hrA c.D1 (c.cop_qT c.hr c.hqr.symm hrT) c.Apos] at hw4
  exact c.chkF hw4

/-- `p < T < q, r` (case 6). -/
theorem cfg_qbb (hpT : p < T) (hqT : T < q) (hrT : T < r) : False := by
  have hqr := c.r_gt_q hpT hqT hrT
  rcases c.rAB hrT with hrA | hrB
  · exact c.bb_rA hpT hqT hrT hqr hrA
  · exact c.bb_rB hpT hqT hrT hqr hrB

/-- Every configuration of `p, q, r` around `T` is impossible. -/
theorem elim : False := by
  rcases c.ne_T c.hpo with hpT | hpT
  · rcases c.ne_T c.hqo with hqT | hqT
    · exact c.cfg_pq hpT hqT
    · rcases c.ne_T c.hro with hrT | hrT
      · exact c.cfg_qbs hpT hqT hrT
      · exact c.cfg_qbb hpT hqT hrT
  · rcases c.ne_T c.hqo with hqT | hqT
    · rcases c.ne_T c.hro with hrT | hrT
      · exact c.cfg_bss hpT hqT hrT
      · exact c.cfg_bsb hpT hqT hrT
    · rcases c.ne_T c.hro with hrT | hrT
      · exact c.cfg_bbs hpT hqT hrT
      · exact c.cfg_bbb hpT hqT hrT

end Ctx

/-! ## From `σ(n) ∣ n τ(n)` to the setting -/

theorem harmonic_dvd {p q r a : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hn : OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 4 * r)) :
    gs p a * B5 q * (r + 1) ∣ p ^ a * (q * q * q * q) * r * (10 * (a + 1)) := by
  have hdvd : σ 1 (p ^ a * q ^ 4 * r) ∣ p ^ a * q ^ 4 * r * σ 0 (p ^ a * q ^ 4 * r) := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  have c1 : Nat.Coprime (p ^ a) (q ^ 4) := Nat.Coprime.pow a 4 ((Nat.coprime_primes hp hq).2 hpq)
  have c2 : Nat.Coprime (p ^ a * q ^ 4) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a ((Nat.coprime_primes hp hr).2 hpr))
      (Nat.Coprime.pow_left 4 ((Nat.coprime_primes hq hr).2 hqr))
  have s1 : ∀ x : ℕ, x.Prime → σ 1 x = x + 1 := fun x hx => by
    have := sigma_one_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have s0 : ∀ x : ℕ, x.Prime → σ 0 x = 2 := fun x hx => by
    have := sigma_zero_apply_prime_pow (i := 1) hx
    rw [pow_one] at this
    exact this
  have sq1 : σ 1 (q ^ 4) = B5 q := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, B5]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply_prime_pow hp, ← gs_eq_sum, sigma_zero_apply_prime_pow hp, sq1,
    sigma_zero_apply_prime_pow hq, s1 r hr, s0 r hr] at hdvd
  rw [show p ^ a * (q * q * q * q) * r * (10 * (a + 1)) =
    p ^ a * q ^ 4 * r * ((a + 1) * (4 + 1) * 2) by ring]
  exact hdvd

/-- The step: no odd `p^a q⁴ r` (distinct primes, `a ≥ 4`) is harmonic. -/
theorem step_H1 : ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 4 ≤ a →
    Odd (p ^ a * q ^ 4 * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ 4 * r) := by
  intro p q r a hp hq hr hpq hpr hqr ha hodd hn
  obtain ⟨H, hH⟩ := harmonic_dvd hp hq hr hpq hpr hqr hn
  have hpodd : p % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat ((dvd_pow_self p (by omega)).mul_right (q ^ 4) |>.mul_right r))
  have hqodd : q % 2 = 1 := Nat.odd_iff.1
    (hodd.of_dvd_nat (((dvd_pow_self q (by norm_num)).mul_left (p ^ a)).mul_right r))
  have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hodd.of_dvd_nat (Dvd.intro_left _ rfl))
  exact (Ctx.mk hp hq hr hpq hpr hqr hpodd hqodd hrodd ha rfl rfl hH).elim

end OreQ4

theorem OMA.solution : OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := OreQ4.step_H1
