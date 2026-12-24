import OMAReductions.R_oeis_a230121_R1
import Mathlib

/-! Reduction of `oeis-a230121.R1.H2` (every n ≡ 2 (mod 5) with n > 12 is a sum
n = x + y + z of three positive integers 0 < x ≤ y ≤ z with T(x) + T(y) + T(z)
triangular, where T(m) = m(m+1)/2).

Proved here unconditionally:
1. Seven exact linear congruence families covering n ≡ 2 (mod 5), n > 12:
   * n = 55k + 2  (k ≥ 1): (10k, 15k, 30k+2) -> t = 35k+2
   * n = 55k + 17 (k ≥ 0): (10k+3, 15k+5, 30k+9) -> t = 35k+11
   * n = 65k + 2  (k ≥ 1): (5k, 20k, 40k+2) -> t = 45k+2
   * n = 85k + 27 (k ≥ 0): (10k+3, 30k+9, 45k+15) -> t = 55k+18
   * n = 95k + 17 (k ≥ 0): (15k+3, 20k+3, 60k+11) -> t = 65k+12  (note: 19 ∣ n+2)
   * n = 95k + 22 (k ≥ 0): (15k+3, 20k+4, 60k+15) -> t = 65k+16
   * n = 95k + 27 (k ≥ 0): (30k+8, 30k+9, 35k+10) -> t = 55k+16
   (Six of the seven classes—all except 17 mod 95—have gcd(M, n+1) = gcd(M, n+2) = 1
   and are not covered by the split-prime reduction R2.H1; this R2 is independent of
   R1.H2.R1, which instead treats mod 11/13 classes and m² + 5m + 7 ∣ n without the prime w-bridge.)
2. The prime w-bridge (via Fermat's two-squares theorem `Nat.Prime.sq_add_sq`):
   Setting w = t - z ≥ 1, A = x + y + 2w + 1, B = y - x turns the equation into
   A² + B² = 4wn + 6w² + 6w + 1. Whenever 1 ≤ w ≤ n/6 and p = 4wn + 6w² + 6w + 1
   is prime (automatically ≡ 1 mod 4) and not of the form B² + (B + 2j + 1)² for
   any j ≤ w, Fermat's two-squares representation yields a valid solution (x, y, z, t)
   with t - z = w.
3. The explicit witness (5, 8, 24) -> t = 26 for n = 37 (the unique remaining value
   with 12 < n ≤ 2497).

Left open, split by parity of n:
* H1: even n ≡ 2 (mod 10) with n > 12 outside the seven congruence classes and
  lacking a valid prime w-bridge for 1 ≤ w ≤ n/6.
* H2: odd n ≡ 7 (mod 10) with n > 12 (and n ≠ 37) outside the seven congruence
  classes and lacking a valid prime w-bridge for 1 ≤ w ≤ n/6.
-/

namespace OMA.R_oeis_a230121_R1_H2_R2

/-- Residual even class: n ≡ 2 (mod 10), outside the seven congruence classes and
lacking a valid prime `w`-bridge for any `1 ≤ w ≤ n/6`. -/
def H1 : Prop := ∀ n : ℕ, n % 10 = 2 → 12 < n →
  (n % 55 ≠ 2 ∧ n % 55 ≠ 17 ∧ n % 65 ≠ 2 ∧ n % 85 ≠ 27 ∧
    n % 95 ≠ 17 ∧ n % 95 ≠ 22 ∧ n % 95 ≠ 27) →
  (∀ w : ℕ, 0 < w → 6 * w ≤ n → (4 * w * n + 6 * w ^ 2 + 6 * w + 1).Prime →
    ∃ B j : ℕ, j ≤ w ∧ 4 * w * n + 6 * w ^ 2 + 6 * w + 1 = B ^ 2 + (B + 2 * j + 1) ^ 2) →
  ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
    x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

/-- Residual odd class: n ≡ 7 (mod 10), n ≠ 37, outside the seven congruence classes
and lacking a valid prime `w`-bridge for any `1 ≤ w ≤ n/6`. -/
def H2 : Prop := ∀ n : ℕ, n % 10 = 7 → 12 < n → n ≠ 37 →
  (n % 55 ≠ 2 ∧ n % 55 ≠ 17 ∧ n % 65 ≠ 2 ∧ n % 85 ≠ 27 ∧
    n % 95 ≠ 17 ∧ n % 95 ≠ 22 ∧ n % 95 ≠ 27) →
  (∀ w : ℕ, 0 < w → 6 * w ≤ n → (4 * w * n + 6 * w ^ 2 + 6 * w + 1).Prime →
    ∃ B j : ℕ, j ≤ w ∧ 4 * w * n + 6 * w ^ 2 + 6 * w + 1 = B ^ 2 + (B + 2 * j + 1) ^ 2) →
  ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
    x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

lemma tri_sum (x y z t : ℕ)
    (h : x * (x + 1) + y * (y + 1) + z * (z + 1) = t * (t + 1)) :
    x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  OMA.R_oeis_a230121_R1.tri_sum x y z t h

/-- General `w`-bridge: a two-squares representation of `4wn + 6w² + 6w + 1` with
sufficient gap and upper bound produces a valid solution with `t - z = w`. -/
lemma w_bridge (n w A B : ℕ)
    (hgap : B + 2 * w + 3 ≤ A)
    (hpar : (A + B) % 2 = 1)
    (hsq : A ^ 2 + B ^ 2 = 4 * w * n + 6 * w ^ 2 + 6 * w + 1)
    (hub : 3 * A + B ≤ 2 * n + 6 * w + 3) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  let x := (A - B - 2 * w - 1) / 2
  let y := (A + B - 2 * w - 1) / 2
  have hx2 : 2 * x = A - B - 2 * w - 1 := by omega
  have hy2 : 2 * y = A + B - 2 * w - 1 := by omega
  have hxy_pos : 0 < x := by omega
  have hxy_le : x ≤ y := by omega
  have hxy_n : x + y ≤ n := by omega
  let z := n - (x + y)
  have hyz_le : y ≤ z := by omega
  have hxyz : x + y + z = n := by omega
  refine ⟨x, y, z, z + w, hxy_pos, hxy_le, hyz_le, hxyz, tri_sum x y z (z + w) ?_⟩
  have hAeq : A = x + y + 2 * w + 1 := by omega
  have hBeq_int : (B : ℤ) = (y : ℤ) - (x : ℤ) := by omega
  have hAeq_int : (A : ℤ) = (x : ℤ) + (y : ℤ) + 2 * (w : ℤ) + 1 := by exact_mod_cast hAeq
  have hxyz_int : (x : ℤ) + (y : ℤ) + (z : ℤ) = (n : ℤ) := by exact_mod_cast hxyz
  have hsq_int : (A : ℤ) ^ 2 + (B : ℤ) ^ 2 =
      4 * (w : ℤ) * (n : ℤ) + 6 * (w : ℤ) ^ 2 + 6 * (w : ℤ) + 1 := by exact_mod_cast hsq
  rw [hAeq_int, hBeq_int, ← hxyz_int] at hsq_int
  have hgoal_int : (x : ℤ) * ((x : ℤ) + 1) + (y : ℤ) * ((y : ℤ) + 1) +
      (z : ℤ) * ((z : ℤ) + 1) = ((z : ℤ) + (w : ℤ)) * ((z : ℤ) + (w : ℤ) + 1) := by
    linarith
  exact_mod_cast hgoal_int

/-- Prime `w`-bridge: if `p = 4wn + 6w² + 6w + 1` is prime with `1 ≤ w ≤ n/6`
and is not of the form `B² + (B + 2j + 1)²` for any `j ≤ w`, then `n` has a
valid representation. -/
lemma prime_w_bridge (n w : ℕ) (hw : 0 < w) (hwn : 6 * w ≤ n)
    (hp : (4 * w * n + 6 * w ^ 2 + 6 * w + 1).Prime)
    (hnoexc : ∀ B j : ℕ, j ≤ w →
      4 * w * n + 6 * w ^ 2 + 6 * w + 1 ≠ B ^ 2 + (B + 2 * j + 1) ^ 2) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  set p := 4 * w * n + 6 * w ^ 2 + 6 * w + 1 with hp_def
  have hp4 : p % 4 ≠ 3 := by
    have hev : Even (w * (w + 1)) := Nat.even_mul_succ_self w
    obtain ⟨m, hm⟩ := hev
    have hpeq : p = 4 * (w * n + 3 * m) + 1 := by
      have : w ^ 2 + w = w * (w + 1) := by ring
      rw [hp_def]
      linarith
    omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq hp4
  let A := max a b
  let B := min a b
  have hBA : B ≤ A := min_le_max
  have hsq : A ^ 2 + B ^ 2 = p := by
    by_cases h : a ≤ b
    · simp only [A, B, max_eq_right h, min_eq_left h]; linarith
    · push Not at h
      simp only [A, B, max_eq_left (le_of_lt h), min_eq_right (le_of_lt h)]; linarith
  have hp_odd : p % 2 = 1 := by
    have hpeq : p = 2 * (2 * w * n + 3 * w ^ 2 + 3 * w) + 1 := by rw [hp_def]; ring
    omega
  have hpar : (A + B) % 2 = 1 := by
    have hsq_mod : (A ^ 2 + B ^ 2) % 2 = (A + B) % 2 := by
      rcases Nat.even_or_odd A with ⟨ka, hka⟩ | ⟨ka, hka⟩ <;>
        rcases Nat.even_or_odd B with ⟨kb, hkb⟩ | ⟨kb, hkb⟩ <;>
        rw [hka, hkb] <;> ring_nf <;> omega
    rw [hsq] at hsq_mod
    omega
  have hgap : B + 2 * w + 3 ≤ A := by
    by_contra hlt
    push Not at hlt
    let j := (A - B - 1) / 2
    have hA_eq : A = B + 2 * j + 1 := by omega
    have hj_le : j ≤ w := by omega
    exact hnoexc B j hj_le (by rw [← hsq, hA_eq, add_comm])
  have hub : 3 * A + B ≤ 2 * n + 6 * w + 3 := by
    have hcs : (3 * A + B) ^ 2 ≤ 10 * p := by
      rw [← hsq]
      nlinarith [sq_nonneg ((A : ℤ) - 3 * (B : ℤ))]
    have hbound : 10 * p ≤ (2 * n + 6 * w + 3) ^ 2 := by
      rw [hp_def]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hwn
      nlinarith
    have hsq_le : (3 * A + B) ^ 2 ≤ (2 * n + 6 * w + 3) ^ 2 := le_trans hcs hbound
    nlinarith
  exact w_bridge n w A B hgap hpar hsq hub

theorem main : H1 → H2 → OMA.R_oeis_a230121_R1.H2 := by
  intro h1 h2 n hn5 hn12
  by_cases hf1 : n % 55 = 2
  · let k := n / 55
    have hk : 1 ≤ k := by omega
    have hne : n = 55 * k + 2 := by omega
    exact ⟨10 * k, 15 * k, 30 * k + 2, 35 * k + 2,
      by omega, by omega, by omega, by omega, tri_sum _ _ _ _ (by ring)⟩
  by_cases hf2 : n % 55 = 17
  · let k := n / 55
    have hne : n = 55 * k + 17 := by omega
    exact ⟨10 * k + 3, 15 * k + 5, 30 * k + 9, 35 * k + 11,
      by omega, by omega, by omega, by omega, tri_sum _ _ _ _ (by ring)⟩
  by_cases hf3 : n % 65 = 2
  · let k := n / 65
    have hk : 1 ≤ k := by omega
    have hne : n = 65 * k + 2 := by omega
    exact ⟨5 * k, 20 * k, 40 * k + 2, 45 * k + 2,
      by omega, by omega, by omega, by omega, tri_sum _ _ _ _ (by ring)⟩
  by_cases hf4 : n % 85 = 27
  · let k := n / 85
    have hne : n = 85 * k + 27 := by omega
    exact ⟨10 * k + 3, 30 * k + 9, 45 * k + 15, 55 * k + 18,
      by omega, by omega, by omega, by omega, tri_sum _ _ _ _ (by ring)⟩
  by_cases hf5 : n % 95 = 17
  · let k := n / 95
    have hne : n = 95 * k + 17 := by omega
    exact ⟨15 * k + 3, 20 * k + 3, 60 * k + 11, 65 * k + 12,
      by omega, by omega, by omega, by omega, tri_sum _ _ _ _ (by ring)⟩
  by_cases hf6 : n % 95 = 22
  · let k := n / 95
    have hne : n = 95 * k + 22 := by omega
    exact ⟨15 * k + 3, 20 * k + 4, 60 * k + 15, 65 * k + 16,
      by omega, by omega, by omega, by omega, tri_sum _ _ _ _ (by ring)⟩
  by_cases hf7 : n % 95 = 27
  · let k := n / 95
    have hne : n = 95 * k + 27 := by omega
    exact ⟨30 * k + 8, 30 * k + 9, 35 * k + 10, 55 * k + 16,
      by omega, by omega, by omega, by omega, tri_sum _ _ _ _ (by ring)⟩
  have hnl : n % 55 ≠ 2 ∧ n % 55 ≠ 17 ∧ n % 65 ≠ 2 ∧ n % 85 ≠ 27 ∧
      n % 95 ≠ 17 ∧ n % 95 ≠ 22 ∧ n % 95 ≠ 27 := ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩
  by_cases hwb : ∀ w : ℕ, 0 < w → 6 * w ≤ n → (4 * w * n + 6 * w ^ 2 + 6 * w + 1).Prime →
      ∃ B j : ℕ, j ≤ w ∧ 4 * w * n + 6 * w ^ 2 + 6 * w + 1 = B ^ 2 + (B + 2 * j + 1) ^ 2
  · have hpar : n % 10 = 2 ∨ n % 10 = 7 := by omega
    rcases hpar with hev | hodd
    · exact h1 n hev hn12 hnl hwb
    · by_cases h37 : n = 37
      · subst h37
        exact ⟨5, 8, 24, 26, by omega, by omega, by omega, by omega, by norm_num⟩
      · exact h2 n hodd hn12 h37 hnl hwb
  · push Not at hwb
    obtain ⟨w, hw, hwn, hp, hnoexc⟩ := hwb
    exact prime_w_bridge n w hw hwn hp hnoexc

end OMA.R_oeis_a230121_R1_H2_R2
