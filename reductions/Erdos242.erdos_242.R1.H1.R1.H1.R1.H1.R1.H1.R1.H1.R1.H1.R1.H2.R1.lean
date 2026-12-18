import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Type I and unbounded Type II sieving of the `p ≡ 169 (mod 840)` Erdős–Straus residual

Reduces `Erdos242.erdos_242.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2` by proving two infinite
families of solutions outright, so that the remaining hypothesis only concerns primes that
escape both of them.

1. Generalized Type II (all `c, d ≥ 1`, not only `c²d ≤ 144`): if `q ∣ 4c²dp + 1`,
   `q ≡ -1 (mod 4cd)` and `q² ≠ 4c²dp + 1`, then `4/p = 1/(abd) + 1/(acdp) + 1/(bcdp)`.
   The parent's bound `c²d ≤ 144` is removed.
2. Generalized Type I (proved here): if `q ∣ p² + 4d`, `4d ∣ q + p`, `p ∤ d` and
   `q² ≠ p² + 4d`, then with `q t = p² + 4d` one gets `4d ∣ t + p` (since
   `t (q + p) = p (t + p) + 4d` and `gcd(p, 4d) = 1`). Writing `q + p = 4dc`, `t + p = 4db`
   gives `4bcd = p(b + c) + 1` with `b ≠ c`, and then for `{u, v} = {b, c}`, `u < v`,
   `4/p = 1/(ud) + 1/(vd) + 1/(uvdp)`.

The residual in which both families are excluded for every parameter is split at the
verification horizon `10⁸`: `H1` is the bounded window `10000 < p < 10⁸`, `H2` is `p ≥ 10⁸`.
-/

namespace OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-- Bounded window `10000 < p < 10⁸` of the residual `p ≡ 169 (mod 840)` after excluding
every generalized Type II family (all `c, d ≥ 1`) and every generalized Type I family
(`p² + 4d` divisors): a finite verification. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 840 = 169 → 10000 < p → p < 10 ^ 8 →
    (p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 9) →
    (p % 13 = 1 ∨ p % 13 = 2 ∨ p % 13 = 3 ∨ p % 13 = 4 ∨ p % 13 = 5 ∨
      p % 13 = 7 ∨ p % 13 = 9 ∨ p % 13 = 10 ∨ p % 13 = 12) →
    (∀ q : ℕ, q ∣ p + 4 → q % 4 ≠ 3) →
    (∀ q : ℕ, q ∣ 4 * p + 1 → q % 4 ≠ 3) →
    (p + 4).Coprime (4 * p + 1) →
    (∀ c d : ℕ, 0 < c → 0 < d → ∀ q : ℕ, q ∣ 4 * c ^ 2 * d * p + 1 →
      q % (4 * c * d) = 4 * c * d - 1 → q * q = 4 * c ^ 2 * d * p + 1) →
    (∀ d q : ℕ, 0 < d → ¬ p ∣ d → q ∣ p ^ 2 + 4 * d → 4 * d ∣ q + p →
      q * q = p ^ 2 + 4 * d) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ 4 * x * y * z = p * (y * z + x * z + x * y)

/-- Unbounded residual `p ≥ 10⁸`, `p ≡ 169 (mod 840)`, after excluding every generalized
Type II family and every generalized Type I family. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 840 = 169 → 10 ^ 8 ≤ p →
    (p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 9) →
    (p % 13 = 1 ∨ p % 13 = 2 ∨ p % 13 = 3 ∨ p % 13 = 4 ∨ p % 13 = 5 ∨
      p % 13 = 7 ∨ p % 13 = 9 ∨ p % 13 = 10 ∨ p % 13 = 12) →
    (∀ q : ℕ, q ∣ p + 4 → q % 4 ≠ 3) →
    (∀ q : ℕ, q ∣ 4 * p + 1 → q % 4 ≠ 3) →
    (p + 4).Coprime (4 * p + 1) →
    (∀ c d : ℕ, 0 < c → 0 < d → ∀ q : ℕ, q ∣ 4 * c ^ 2 * d * p + 1 →
      q % (4 * c * d) = 4 * c * d - 1 → q * q = 4 * c ^ 2 * d * p + 1) →
    (∀ d q : ℕ, 0 < d → ¬ p ∣ d → q ∣ p ^ 2 + 4 * d → 4 * d ∣ q + p →
      q * q = p ^ 2 + 4 * d) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ 4 * x * y * z = p * (y * z + x * z + x * y)

/-- Clearing denominators of a strict rational solution. -/
theorem nat_of_rat {p x y z : ℕ} (hp : 0 < p) (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z)
    (h : (4 / p : ℚ) = 1 / x + 1 / y + 1 / z) :
    4 * x * y * z = p * (y * z + x * z + x * y) := by
  have hx0 : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hy0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz0 : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_add_div _ _ hx0 hy0, div_add_div _ _ (mul_ne_zero hx0 hy0) hz0,
    div_eq_div_iff hp0 (mul_ne_zero (mul_ne_zero hx0 hy0) hz0)] at h
  have h' : ((4 * x * y * z : ℕ) : ℚ) = ((p * (y * z + x * z + x * y) : ℕ) : ℚ) := by
    push_cast
    linear_combination h
  exact_mod_cast h'

/-- The Type I identity: `4uvd = p(u + v) + 1` gives a solution with `x = ud`, `y = vd`,
`z = uvdp`. -/
theorem typeI_identity {p u v d : ℕ} (h : 4 * u * v * d = p * (u + v) + 1) :
    4 * (u * d) * (v * d) * (u * v * d * p) =
      p * ((v * d) * (u * v * d * p) + (u * d) * (u * v * d * p) + (u * d) * (v * d)) := by
  calc 4 * (u * d) * (v * d) * (u * v * d * p)
      = p * u * v * d ^ 2 * (4 * u * v * d) := by ring
    _ = p * u * v * d ^ 2 * (p * (u + v) + 1) := by rw [h]
    _ = p * ((v * d) * (u * v * d * p) + (u * d) * (u * v * d * p) + (u * d) * (v * d)) := by
      ring

theorem typeI_ordered {p u v d : ℕ} (hp : 2 ≤ p) (hu : 0 < u) (hd : 0 < d) (huv : u < v)
    (h : 4 * u * v * d = p * (u + v) + 1) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ 4 * x * y * z = p * (y * z + x * z + x * y) := by
  refine ⟨u * d, v * d, u * v * d * p, ?_, ?_, ?_, typeI_identity h⟩
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hu hd).ne'
  · exact Nat.mul_lt_mul_of_pos_right huv hd
  · have hvd : 0 < v * d := by
      have : 0 < v := by omega
      positivity
    have hup : 2 ≤ u * p := by nlinarith
    calc v * d = v * d * 1 := by ring
      _ < v * d * (u * p) := Nat.mul_lt_mul_of_pos_left (by omega) hvd
      _ = u * v * d * p := by ring

/-- Generalized Type I divisor theorem for an odd prime `p`. -/
theorem typeI_divisor {p d q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hd : 0 < d) (hnd : ¬ p ∣ d)
    (hdvd : q ∣ p ^ 2 + 4 * d) (hmod : 4 * d ∣ q + p) (hsq : q * q ≠ p ^ 2 + 4 * d) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ 4 * x * y * z = p * (y * z + x * z + x * y) := by
  obtain ⟨t, ht⟩ := hdvd
  obtain ⟨c, hc⟩ := hmod
  have hnot4 : ¬ p ∣ 4 := by
    intro h4
    have := Nat.le_of_dvd (by norm_num) h4
    interval_cases p
    · revert h4; decide
    · exact absurd hp (by decide)
  have hnot4d : ¬ p ∣ 4 * d := fun h => (hp.dvd_mul.mp h).elim hnot4 hnd
  have hcop : (4 * d).Coprime p :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnot4d)
  have hid : t * (q + p) = (t + p) * p + 4 * d := by
    calc t * (q + p) = q * t + t * p := by ring
      _ = (p ^ 2 + 4 * d) + t * p := by rw [← ht]
      _ = (t + p) * p + 4 * d := by ring
  have hmul : 4 * d ∣ (t + p) * p := by
    have htot : 4 * d ∣ (t + p) * p + 4 * d := by
      rw [← hid, hc]
      exact ⟨t * c, by ring⟩
    exact (Nat.dvd_add_left (dvd_refl (4 * d))).mp htot
  obtain ⟨b, hb⟩ := hcop.dvd_of_dvd_mul_right hmul
  have hp0 : 0 < p := by omega
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0] at hc; omega
    · exact h0
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0] at hb; omega
    · exact h0
  have key : ((4 * d : ℕ) : ℤ) * ((4 * d * b * c : ℕ) - ((p * (b + c) + 1 : ℕ) : ℤ)) = 0 := by
    have E1 : ((q : ℤ) * t) = (p : ℤ) ^ 2 + 4 * d := by exact_mod_cast ht.symm
    have E2 : ((q : ℤ) + p) = 4 * d * c := by exact_mod_cast hc
    have E3 : ((t : ℤ) + p) = 4 * d * b := by exact_mod_cast hb
    push_cast
    linear_combination E1 - (q : ℤ) * E3 - (t : ℤ) * E2 + ((q : ℤ) + p - 4 * d * c) * E3
  have hrel : 4 * d * b * c = p * (b + c) + 1 := by
    have h4d : ((4 * d : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have := (mul_eq_zero.mp key).resolve_left h4d
    exact_mod_cast sub_eq_zero.mp this
  have hbc : b ≠ c := by
    intro hbc
    subst hbc
    have : t = q := by linarith
    subst this
    exact hsq ht.symm
  rcases Nat.lt_or_gt_of_ne hbc with hlt | hlt
  · exact typeI_ordered (by omega) hb0 hd hlt (by rw [← hrel]; ring)
  · have hrel' : 4 * c * b * d = p * (c + b) + 1 := by
      rw [show p * (c + b) = p * (b + c) by ring, ← hrel]; ring
    exact typeI_ordered (by omega) hc0 hd hlt hrel'

theorem main : H1 → H2 →
    OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p hp h840 hbig h11 h13 hA hB hcop _
  by_cases hII : ∀ c d : ℕ, 0 < c → 0 < d → ∀ q : ℕ, q ∣ 4 * c ^ 2 * d * p + 1 →
      q % (4 * c * d) = 4 * c * d - 1 → q * q = 4 * c ^ 2 * d * p + 1
  · by_cases hI : ∀ d q : ℕ, 0 < d → ¬ p ∣ d → q ∣ p ^ 2 + 4 * d → 4 * d ∣ q + p →
        q * q = p ^ 2 + 4 * d
    · rcases Nat.lt_or_ge p (10 ^ 8) with hlt | hge
      · exact h1 p hp h840 hbig hlt h11 h13 hA hB hcop hII hI
      · exact h2 p hp h840 hge h11 h13 hA hB hcop hII hI
    · push Not at hI
      obtain ⟨d, q, hd, hnd, hdvd, hmod, hsq⟩ := hI
      exact typeI_divisor hp (by omega) hd hnd hdvd hmod hsq
  · push Not at hII
    obtain ⟨c, d, hc, hd, q, hq, hm, hs⟩ := hII
    obtain ⟨x, y, z, hx, hxy, hyz, h⟩ :=
      OMA.Erdos242TypeIIGeneral.of_typeII_divisor hp.pos hc hd hm hq hs
    exact ⟨x, y, z, hx, hxy, hyz, nat_of_rat hp.pos hx hxy hyz h⟩

end OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
