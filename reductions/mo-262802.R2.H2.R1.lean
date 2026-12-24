import OMAReductions.R_mo_262802_R2

-- Reduction mo-262802.R2.H2.R1 of mo-262802.R2.H2.
-- Eliminates x = 1, constrains x = 2 to Even b with z ≡ 9 (mod 24) (so 3 ≤ x when Odd b),
-- derives the exact mod x^3 binomial congruence from z = 1 + k*x and k ≡ b [MOD x],
-- and splits on the parity of b.

/-!
From `x^(2b+1) + (x + z)^b = z^(b+1)` with `0 < x < z`, `3 ≤ b`, `x.Coprime z`,
`z ∣ x^(b+1) + 1`, and `z = 1 + k*x`, `k ≡ b [MOD x]`:

1. `x ≠ 1`: otherwise `z ∣ 2` and `1 < z` force `z = 2`, giving `1 + 3^b = 2^(b+1)`,
   impossible since `2^(b+1) < 3^b` for `b ≥ 3`.
2. If `x = 2`: `z ≠ 3` (since `3^(b+1) < 5^b` for `b ≥ 3`). Modulo `3`, `2^(2b+1) ≡ -1`
   forces `3 ∣ z` and `Even b`; modulo `8`, `2^(2b+1) ≡ 0` and `Even b` force `z ≡ 1 (mod 8)`.
   Hence `Even b ∧ z % 24 = 9`. In particular, when `Odd b`, we necessarily have `3 ≤ x`.
3. Modulo `x^3` (using `2b + 1 ≥ 7 ≥ 3`), expanding `2*(1 + (k+1)*x)^b` and `2*(1 + k*x)^(b+1)`
   with `k ≡ b [MOD x]` gives:
   * `((1 + (k+1)*x : ℕ) : ZMod (x^3))^b = ((1 + k*x : ℕ) : ZMod (x^3))^(b+1)`
   * `(x : ℤ)^2 ∣ 2 * ((k : ℤ) - b) + (b : ℤ) * (b + 1) * x`
   * `(2 : ZMod (x^3)) * z = 2 + 2 * (b : ZMod (x^3)) * x - (b : ZMod (x^3)) * ((b : ZMod (x^3)) + 1) * x^2`.
-/

namespace OMA.R_mo_262802_R2_H2_R1

private lemma two_succ_lt_three_pow {b : ℕ} (hb : 3 ≤ b) : 2 ^ (b + 1) < 3 ^ b := by
  induction b with
  | zero => omega
  | succ n ih =>
    by_cases h : n < 3
    · have : n = 2 := by omega
      subst this; norm_num
    · have ih' := ih (by omega)
      have h1 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
      have h2 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
      omega

private lemma three_succ_lt_five_pow {b : ℕ} (hb : 3 ≤ b) : 3 ^ (b + 1) < 5 ^ b := by
  induction b with
  | zero => omega
  | succ n ih =>
    by_cases h : n < 3
    · have : n = 2 := by omega
      subst this; norm_num
    · have ih' := ih (by omega)
      have h1 : 3 ^ (n + 1 + 1) = 3 * 3 ^ (n + 1) := by ring
      have h2 : 5 ^ (n + 1) = 5 * 5 ^ n := by ring
      omega

private lemma x_ne_one {z b : ℕ} (hz : 1 < z) (hb : 3 ≤ b)
    (hzd : z ∣ 1 ^ (b + 1) + 1) (h : 1 ^ (b + (b + 1)) + (1 + z) ^ b = z ^ (b + 1)) :
    False := by
  have hz2 : z ≤ 2 := Nat.le_of_dvd (by decide) (by simpa using hzd)
  have : z = 2 := by omega
  subst z
  have hlt := two_succ_lt_three_pow hb
  simp only [one_pow, show 1 + 2 = 3 by norm_num] at h
  omega

private lemma x_eq_two_imp {z b : ℕ} (hz : 2 < z) (hb : 3 ≤ b)
    (hcop : (2 : ℕ).Coprime z)
    (h : 2 ^ (b + (b + 1)) + (2 + z) ^ b = z ^ (b + 1)) :
    Even b ∧ z % 24 = 9 := by
  have hodd : z % 2 = 1 := by
    have hnd : ¬ 2 ∣ z := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop
    omega
  have hz_ne3 : z ≠ 3 := by
    intro h3
    subst z
    have hlt := three_succ_lt_five_pow hb
    have hpos : 0 < 2 ^ (b + (b + 1)) := by positivity
    simp only [show 2 + 3 = 5 by norm_num] at h
    omega
  -- Mod 3 analysis
  have h3 : ((2 : ZMod 3) ^ (b + (b + 1)) + ((2 + z : ℕ) : ZMod 3) ^ b) =
      (z : ZMod 3) ^ (b + 1) := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ZMod 3)) h
  have h2m3 : (2 : ZMod 3) = -1 := by decide
  have h2pow3 : (2 : ZMod 3) ^ (b + (b + 1)) = -1 := by
    rw [h2m3]
    have hodd_exp : Odd (b + (b + 1)) := ⟨b, by omega⟩
    exact hodd_exp.neg_one_pow
  have hzmod3 : z % 3 = 0 ∧ Even b := by
    have hcases : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
    rcases hcases with hm0 | hm1 | hm2
    · have hz0 : (z : ZMod 3) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; omega
      rw [h2pow3, Nat.cast_add, Nat.cast_ofNat, hz0, add_zero, h2m3, zero_pow (by omega : b + 1 ≠ 0)] at h3
      refine ⟨hm0, ?_⟩
      rcases Nat.even_or_odd b with he | ho
      · exact he
      · rw [ho.neg_one_pow] at h3
        exact absurd h3 (by decide)
    · have hz1 : (z : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod z 3, hm1]; norm_num
      have h2z0 : ((2 + z : ℕ) : ZMod 3) = 0 := by
        push_cast; rw [hz1]; decide
      rw [h2pow3, h2z0, hz1, zero_pow (by omega : b ≠ 0), add_zero, one_pow] at h3
      exact absurd h3 (by decide)
    · have hz2 : (z : ZMod 3) = 2 := by
        rw [← ZMod.natCast_mod z 3, hm2]; norm_num
      have h2z1 : ((2 + z : ℕ) : ZMod 3) = 1 := by
        push_cast; rw [hz2]; decide
      rw [h2pow3, h2z1, hz2, one_pow, show (-1 : ZMod 3) + 1 = 0 by decide, h2m3] at h3
      rcases Nat.even_or_odd (b + 1) with he | ho
      · rw [he.neg_one_pow] at h3; exact absurd h3 (by decide)
      · rw [ho.neg_one_pow] at h3; exact absurd h3 (by decide)
  obtain ⟨hz3, hb_even⟩ := hzmod3
  -- Mod 8 analysis using Even b
  have h8 : ((2 : ZMod 8) ^ (b + (b + 1)) + ((2 + z : ℕ) : ZMod 8) ^ b) =
      (z : ZMod 8) ^ (b + 1) := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ZMod 8)) h
  have h2pow8 : (2 : ZMod 8) ^ (b + (b + 1)) = 0 := by
    have hsplit : b + (b + 1) = 3 + (b + (b + 1) - 3) := by omega
    rw [hsplit, pow_add, show (2 : ZMod 8) ^ 3 = 0 by decide, zero_mul]
  rw [h2pow8, zero_add] at h8
  obtain ⟨m, rfl⟩ := hb_even
  have hz8 : z % 8 = 1 := by
    have hsq_odd : ∀ u : ZMod 8, u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 → u ^ 2 = 1 := by decide
    have hz_cast : (z : ZMod 8) = 1 ∨ (z : ZMod 8) = 3 ∨ (z : ZMod 8) = 5 ∨ (z : ZMod 8) = 7 := by
      rw [← ZMod.natCast_mod z 8]
      have : z % 8 = 1 ∨ z % 8 = 3 ∨ z % 8 = 5 ∨ z % 8 = 7 := by omega
      rcases this with h1 | h3' | h5 | h7
      · left; rw [h1]; norm_num
      · right; left; rw [h3']; norm_num
      · right; right; left; rw [h5]; norm_num
      · right; right; right; rw [h7]; norm_num
    have h2z_cast : ((2 + z : ℕ) : ZMod 8) = 1 ∨ ((2 + z : ℕ) : ZMod 8) = 3 ∨
        ((2 + z : ℕ) : ZMod 8) = 5 ∨ ((2 + z : ℕ) : ZMod 8) = 7 := by
      push_cast
      rcases hz_cast with h1 | h3' | h5 | h7
      · rw [h1]; right; left; decide
      · rw [h3']; right; right; left; decide
      · rw [h5]; right; right; right; decide
      · rw [h7]; left; decide
    have hlhs : ((2 + z : ℕ) : ZMod 8) ^ (m + m) = 1 := by
      rw [show m + m = 2 * m by omega, pow_mul, hsq_odd _ h2z_cast, one_pow]
    have hrhs : (z : ZMod 8) ^ (m + m + 1) = (z : ZMod 8) := by
      rw [show m + m + 1 = 2 * m + 1 by omega, pow_add, pow_mul, hsq_odd _ hz_cast, one_pow,
        one_mul, pow_one]
    rw [hlhs, hrhs] at h8
    have hzmod_eq : z % 8 = 1 % 8 := by
      have : ((z : ℕ) : ZMod 8) = ((1 : ℕ) : ZMod 8) := by simpa using h8.symm
      exact (ZMod.natCast_eq_natCast_iff z 1 8).mp this
    simpa using hzmod_eq
  exact ⟨⟨m, rfl⟩, by omega⟩

private lemma quadratic_binomial (k x n : ℕ) :
    ∃ s : ℕ, 2 * (1 + k * x) ^ n = 2 + 2 * n * k * x + n * (n - 1) * k ^ 2 * x ^ 2 + s * x ^ 3 := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨n * (n - 1) * k ^ 3 + s * (1 + k * x), ?_⟩
    rw [pow_succ, ← mul_assoc, hs, Nat.succ_sub_one]
    have hn : n * (n - 1) + 2 * n = (n + 1) * n := by
      cases n with
      | zero => simp
      | succ n => simp; ring
    have he :
        (2 + 2 * n * k * x + n * (n - 1) * k ^ 2 * x ^ 2 + s * x ^ 3) * (1 + k * x) =
        2 + 2 * (n + 1) * k * x + (n * (n - 1) + 2 * n) * k ^ 2 * x ^ 2 +
          (n * (n - 1) * k ^ 3 + s * (1 + k * x)) * x ^ 3 := by ring
    rw [he, hn]

private lemma mod_x_cube_eq {x z b k : ℕ} (hb : 3 ≤ b) (hz : z = 1 + k * x)
    (h : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) :
    ((1 + (k + 1) * x : ℕ) : ZMod (x ^ 3)) ^ b =
      ((1 + k * x : ℕ) : ZMod (x ^ 3)) ^ (b + 1) := by
  have hmod : ((x ^ (b + (b + 1)) + (x + z) ^ b : ℕ) : ZMod (x ^ 3)) =
      ((z ^ (b + 1) : ℕ) : ZMod (x ^ 3)) := by rw [h]
  have hxdvd : ((x ^ (b + (b + 1)) : ℕ) : ZMod (x ^ 3)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.pow_dvd_pow x (by omega)
  push_cast at hmod
  have hxdvd' : ((x : ZMod (x ^ 3)) ^ (b + (b + 1))) = 0 := by simpa using hxdvd
  rw [hxdvd', zero_add, hz] at hmod
  have hxz : x + (1 + k * x) = 1 + (k + 1) * x := by ring
  rw [← Nat.cast_add, hxz] at hmod
  simpa using hmod

private lemma mod_x_sq_dvd {x z b k : ℕ} (hx : 0 < x) (hb : 3 ≤ b) (hz : z = 1 + k * x)
    (hkb : k ≡ b [MOD x])
    (h : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) :
    (x : ℤ) ^ 2 ∣ 2 * ((k : ℤ) - b) + (b : ℤ) * (b + 1) * x := by
  obtain ⟨r, hr⟩ := quadratic_binomial (k + 1) x b
  obtain ⟨s, hs⟩ := quadratic_binomial k x (b + 1)
  have hfactor : x ^ (b + (b + 1)) = x ^ 3 * x ^ (b + (b + 1) - 3) := by
    rw [← pow_add, show 3 + (b + (b + 1) - 3) = b + (b + 1) by omega]
  have h2 := congrArg (fun t : ℕ => 2 * t) h
  change 2 * (x ^ (b + (b + 1)) + (x + z) ^ b) = 2 * z ^ (b + 1) at h2
  rw [mul_add, hfactor, hz, show x + (1 + k * x) = 1 + (k + 1) * x by ring, hr, hs] at h2
  rw [show b + 1 - 1 = b by omega] at h2
  have h2z :
      2 * ((x : ℤ) ^ 3 * (x : ℤ) ^ (b + (b + 1) - 3)) +
        (2 + 2 * (b : ℤ) * (k + 1) * x + (b : ℤ) * ((b : ℤ) - 1) * (k + 1) ^ 2 * x ^ 2 + (r : ℤ) * x ^ 3) =
      2 + 2 * ((b : ℤ) + 1) * k * x + ((b : ℤ) + 1) * b * k ^ 2 * x ^ 2 + (s : ℤ) * x ^ 3 := by
    have hb1 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
    have hcast :
        ((2 * (x ^ 3 * x ^ (b + (b + 1) - 3)) +
          (2 + 2 * b * (k + 1) * x + b * (b - 1) * (k + 1) ^ 2 * x ^ 2 + r * x ^ 3) : ℕ) : ℤ) =
        ((2 + 2 * (b + 1) * k * x + (b + 1) * b * k ^ 2 * x ^ 2 + s * x ^ 3 : ℕ) : ℤ) := by
      exact_mod_cast h2
    push_cast at hcast
    rwa [hb1] at hcast
  have hxdvd_kb : (x : ℤ) ∣ (k : ℤ) - b := by
    exact (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hkb.symm))
  obtain ⟨t, ht⟩ := hxdvd_kb
  have hk_eq : (k : ℤ) = b + x * t := by omega
  have hdiv :
      (x : ℤ) * (2 * ((k : ℤ) - b) + (b : ℤ) * (b + 1) * x) =
      (x : ℤ) ^ 3 * (2 * (x : ℤ) ^ (b + (b + 1) - 3) + r - s -
        2 * (b : ℤ) * ((b : ℤ) + 1) * b * t - (b : ℤ) * ((b : ℤ) + 1) * x * t ^ 2 +
        2 * (b : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) + 1) * t +
        (b : ℤ) * ((b : ℤ) - 1) * x * t ^ 2) := by
    have hdiff :
        ((b : ℤ) + 1) * b * k ^ 2 - (b : ℤ) * ((b : ℤ) - 1) * (k + 1) ^ 2 =
        (b : ℤ) * ((b : ℤ) + 1) +
          (x : ℤ) * (2 * (b : ℤ) * ((b : ℤ) + 1) * b * t +
            (b : ℤ) * ((b : ℤ) + 1) * x * t ^ 2 -
            2 * (b : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) + 1) * t -
            (b : ℤ) * ((b : ℤ) - 1) * x * t ^ 2) := by
      rw [hk_eq]; ring
    linear_combination -h2z - (x : ℤ) ^ 2 * hdiff
  have hxne : (x : ℤ) ≠ 0 := by positivity
  refine ⟨2 * (x : ℤ) ^ (b + (b + 1) - 3) + r - s -
      2 * (b : ℤ) * ((b : ℤ) + 1) * b * t - (b : ℤ) * ((b : ℤ) + 1) * x * t ^ 2 +
      2 * (b : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) + 1) * t +
      (b : ℤ) * ((b : ℤ) - 1) * x * t ^ 2, ?_⟩
  apply mul_left_cancel₀ hxne
  linear_combination hdiv

private lemma mod_x_cube_linear {x z b k : ℕ} (hx : 0 < x) (hb : 3 ≤ b) (hz : z = 1 + k * x)
    (hkb : k ≡ b [MOD x])
    (h : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) :
    (2 : ZMod (x ^ 3)) * z =
      2 + 2 * (b : ZMod (x ^ 3)) * x - (b : ZMod (x ^ 3)) * ((b : ZMod (x ^ 3)) + 1) * x ^ 2 := by
  have hdvd := mod_x_sq_dvd hx hb hz hkb h
  obtain ⟨q, hq⟩ := hdvd
  have hrel :
      (2 * (z : ℤ)) =
      2 + 2 * (b : ℤ) * x - (b : ℤ) * ((b : ℤ) + 1) * x ^ 2 + q * (x : ℤ) ^ 3 := by
    have hz_int : (z : ℤ) = 1 + k * x := by exact_mod_cast hz
    rw [hz_int]
    linear_combination (x : ℤ) * hq
  have hcast := congrArg (fun n : ℤ => (n : ZMod (x ^ 3))) hrel
  push_cast at hcast
  have hzero : ((x : ZMod (x ^ 3)) ^ 3) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hzero, mul_zero, add_zero] at hcast
  exact hcast

/-- Even-`b` branch with `x ≥ 2`, `x = 2 → z % 24 = 9`, and the exact mod `x^3`
binomial obstructions from `z = 1 + k*x` and `k ≡ b [MOD x]`. -/
def H1 : Prop := ∀ x z b : ℕ, 2 ≤ x → x < z → 3 ≤ b → x ≤ b → Even b →
  (x = 2 → z % 24 = 9) →
  z ≤ max (x ^ 2 - 1) (x + 2 ^ b) → x.Coprime z →
  z ∣ x ^ (b + 1) + 1 → (x : ZMod (x + z)) ^ b = (-1 : ZMod (x + z)) ^ (b + 1) →
  (2 : ZMod (x ^ 3)) * z =
    2 + 2 * (b : ZMod (x ^ 3)) * x - (b : ZMod (x ^ 3)) * ((b : ZMod (x ^ 3)) + 1) * x ^ 2 →
  (∃ k : ℕ, z = 1 + k * x ∧ k ≡ b [MOD x] ∧
    ((1 + (k + 1) * x : ℕ) : ZMod (x ^ 3)) ^ b = ((1 + k * x : ℕ) : ZMod (x ^ 3)) ^ (b + 1) ∧
    (x : ℤ) ^ 2 ∣ 2 * ((k : ℤ) - b) + (b : ℤ) * (b + 1) * x) →
  x ^ (b + (b + 1)) + (x + z) ^ b ≠ z ^ (b + 1)

/-- Odd-`b` branch with `3 ≤ x` and the exact mod `x^3` binomial obstructions
from `z = 1 + k*x` and `k ≡ b [MOD x]`. -/
def H2 : Prop := ∀ x z b : ℕ, 3 ≤ x → x < z → 3 ≤ b → x ≤ b → Odd b →
  z ≤ max (x ^ 2 - 1) (x + 2 ^ b) → x.Coprime z →
  z ∣ x ^ (b + 1) + 1 → (x : ZMod (x + z)) ^ b = (-1 : ZMod (x + z)) ^ (b + 1) →
  (2 : ZMod (x ^ 3)) * z =
    2 + 2 * (b : ZMod (x ^ 3)) * x - (b : ZMod (x ^ 3)) * ((b : ZMod (x ^ 3)) + 1) * x ^ 2 →
  (∃ k : ℕ, z = 1 + k * x ∧ k ≡ b [MOD x] ∧
    ((1 + (k + 1) * x : ℕ) : ZMod (x ^ 3)) ^ b = ((1 + k * x : ℕ) : ZMod (x ^ 3)) ^ (b + 1) ∧
    (x : ℤ) ^ 2 ∣ 2 * ((k : ℤ) - b) + (b : ℤ) * (b + 1) * x) →
  x ^ (b + (b + 1)) + (x + z) ^ b ≠ z ^ (b + 1)

theorem main : H1 → H2 → OMA.R_mo_262802_R2.H2 := by
  intro h1 h2 x z b hx hxz hb hxb hzmax hcop hzd hmod hlift heq
  have hxne1 : x ≠ 1 := by
    intro hx1; subst x; exact x_ne_one hxz hb hzd heq
  have hx2 : 2 ≤ x := by omega
  obtain ⟨k, hzk, hkb⟩ := hlift
  have hcube_eq := mod_x_cube_eq hb hzk heq
  have hsq_dvd := mod_x_sq_dvd hx hb hzk hkb heq
  have hcube_lin := mod_x_cube_linear hx hb hzk hkb heq
  have hlift' : ∃ k : ℕ, z = 1 + k * x ∧ k ≡ b [MOD x] ∧
      ((1 + (k + 1) * x : ℕ) : ZMod (x ^ 3)) ^ b = ((1 + k * x : ℕ) : ZMod (x ^ 3)) ^ (b + 1) ∧
      (x : ℤ) ^ 2 ∣ 2 * ((k : ℤ) - b) + (b : ℤ) * (b + 1) * x :=
    ⟨k, hzk, hkb, hcube_eq, hsq_dvd⟩
  rcases Nat.even_or_odd b with he | ho
  · have hx2_imp : x = 2 → z % 24 = 9 := by
      intro hx_eq; subst x; exact (x_eq_two_imp hxz hb hcop heq).2
    exact h1 x z b hx2 hxz hb hxb he hx2_imp hzmax hcop hzd hmod hcube_lin hlift' heq
  · have hx3 : 3 ≤ x := by
      by_contra! hlt
      have hx_eq : x = 2 := by omega
      subst x
      have he := (x_eq_two_imp hxz hb hcop heq).1
      exact Nat.not_even_iff_odd.mpr ho he
    exact h2 x z b hx3 hxz hb hxb ho hzmax hcop hzd hmod hcube_lin hlift' heq

end OMA.R_mo_262802_R2_H2_R1
