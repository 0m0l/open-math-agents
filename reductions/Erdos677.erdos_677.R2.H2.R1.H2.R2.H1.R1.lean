import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R2.H1.R1 of step Erdos677.erdos_677.R2.H2.R1.H2.R2.H1
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Reference: https://github.com/Ethan-prog-netizen/erdos-677-release3-k6-unconditional
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677, length six: reduction to four explicit Weierstrass elliptic curves

This reduction splits `Erdos677.erdos_677.R2.H2.R1.H2.R2.H1` (the `k = 6` cubic equation) into
four individual hypotheses `H1`–`H4`, one for each reduced defect ratio
`(A, B) ∈ {(2, 1), (5, 2), (5, 1), (10, 1)}`.

For every solution `(m, n)` with `n + 6 ≤ m`:
1. The defect `D(n) = (if 2 ≤ n % 4 then 8 else 4) * 3 * (if n % 5 = 4 then 5 else 1)` takes
   values in `{12, 24, 60, 120}`, forcing `D(n) < D(m)` and `P₆(m) ≤ 10 · P₆(n)`.
2. For all `n ≤ 9`, `10 · P₆(n) < P₆(n + 6) ≤ P₆(m)`, so `n ≥ 10`, `m ≥ 16`,
   `X = (2m + 7)² ≥ 1521`, and `Y = (2n + 7)² ≥ 729`.
3. Centering gives `64 · P₆(t) = ((2t+7)² - 1)((2t+7)² - 9)((2t+7)² - 25)`, yielding the four
   genus-1 cubics `C_{A/B} : B (X - 1)(X - 9)(X - 25) = A (Y - 1)(Y - 9)(Y - 25)`.
4. An exact birational polynomial map (verified directly in Lean via `linear_combination`) sends
   every point `(X, Y)` on `C_{A/B}` with `X ≥ 1521` to a homogeneous rational point `(u / d², v / d³)`
   with `d = X - 1 ≠ 0` on the minimal Weierstrass elliptic curve:
   * `H1` (`A/B = 2/1`):  `V² = U³ - U² - 65 U + 261`
   * `H2` (`A/B = 5/2`):  `V² = U³ + U² - 1633 U + 32963`
   * `H3` (`A/B = 5/1`):  `V² = U³ - U² - 408 U + 6912`
   * `H4` (`A/B = 10/1`): `V² = U³ + U² - 1633 U + 97763`

Note: an external unconditional elimination of these four curves (PARI/GP 2-descent, 100/500-digit
`mpmath.iv` saturation & David-1995/LLL, exact search) is archived in
`Ethan-prog-netizen/erdos-677-release3-k6-unconditional`. Closing `H1`–`H4` on LeftToSolve requires
formalizing those eliminations inside Lean.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H1_R1

/-- Length 6, curve `C_{2/1}` mapped to `V² = U³ - U² - 65 U + 261`, with `n ≥ 10` (`X ≥ 1521`, `Y ≥ 729`). -/
def H1 : Prop :=
  ∀ m n : ℕ, 10 ≤ n → n + 6 ≤ m →
    let X : ℤ := (2 * (m : ℤ) + 7) ^ 2
    let Y : ℤ := (2 * (n : ℤ) + 7) ^ 2
    let d : ℤ := X - 1
    let u : ℤ := 113 + 116 * X - 13 * X ^ 2 + (-246 + 6 * X) * Y + 24 * Y ^ 2
    let v : ℤ := -10212 - 11916 * X + 1440 * X ^ 2 - 48 * X ^ 3 +
      (23112 - 168 * X + 96 * X ^ 2) * Y + (-2244 - 60 * X) * Y ^ 2
    ¬ (d ≠ 0 ∧
       (X - 1) * (X - 9) * (X - 25) = 2 * (Y - 1) * (Y - 9) * (Y - 25) ∧
       v ^ 2 = u ^ 3 - u ^ 2 * d ^ 2 - 65 * u * d ^ 4 + 261 * d ^ 6)

/-- Length 6, curve `C_{5/2}` mapped to `V² = U³ + U² - 1633 U + 32963`, with `n ≥ 10` (`X ≥ 1521`, `Y ≥ 729`). -/
def H2 : Prop :=
  ∀ m n : ℕ, 10 ≤ n → n + 6 ≤ m →
    let X : ℤ := (2 * (m : ℤ) + 7) ^ 2
    let Y : ℤ := (2 * (n : ℤ) + 7) ^ 2
    let d : ℤ := X - 1
    let u : ℤ := 833 + 584 * X - 67 * X ^ 2 + (-1530 + 30 * X) * Y + 150 * Y ^ 2
    let v : ℤ := -192060 - 149760 * X + 18450 * X ^ 2 - 630 * X ^ 3 +
      (360900 - 2100 * X + 1200 * X ^ 2) * Y + (-35250 - 750 * X) * Y ^ 2
    ¬ (d ≠ 0 ∧
       2 * (X - 1) * (X - 9) * (X - 25) = 5 * (Y - 1) * (Y - 9) * (Y - 25) ∧
       v ^ 2 = u ^ 3 + u ^ 2 * d ^ 2 - 1633 * u * d ^ 4 + 32963 * d ^ 6)

/-- Length 6, curve `C_{5/1}` mapped to `V² = U³ - U² - 408 U + 6912`, with `n ≥ 10` (`X ≥ 1521`, `Y ≥ 729`). -/
def H3 : Prop :=
  ∀ m n : ℕ, 10 ≤ n → n + 6 ≤ m →
    let X : ℤ := (2 * (m : ℤ) + 7) ^ 2
    let Y : ℤ := (2 * (n : ℤ) + 7) ^ 2
    let d : ℤ := X - 1
    let u : ℤ := 1092 + 291 * X - 33 * X ^ 2 + (-1515 + 15 * X) * Y + 150 * Y ^ 2
    let v : ℤ := -257640 - 75690 * X + 9675 * X ^ 2 - 345 * X ^ 3 +
      (360450 - 1050 * X + 600 * X ^ 2) * Y + (-35625 - 375 * X) * Y ^ 2
    ¬ (d ≠ 0 ∧
       (X - 1) * (X - 9) * (X - 25) = 5 * (Y - 1) * (Y - 9) * (Y - 25) ∧
       v ^ 2 = u ^ 3 - u ^ 2 * d ^ 2 - 408 * u * d ^ 4 + 6912 * d ^ 6)

/-- Length 6, curve `C_{10/1}` mapped to `V² = U³ + U² - 1633 U + 97763`, with `n ≥ 10` (`X ≥ 1521`, `Y ≥ 729`). -/
def H4 : Prop :=
  ∀ m n : ℕ, 10 ≤ n → n + 6 ≤ m →
    let X : ℤ := (2 * (m : ℤ) + 7) ^ 2
    let Y : ℤ := (2 * (n : ℤ) + 7) ^ 2
    let d : ℤ := X - 1
    let u : ℤ := 4883 + 584 * X - 67 * X ^ 2 + (-6030 + 30 * X) * Y + 600 * Y ^ 2
    let v : ℤ := -2325780 - 304380 * X + 39600 * X ^ 2 - 1440 * X ^ 3 +
      (2881800 - 4200 * X + 2400 * X ^ 2) * Y + (-286500 - 1500 * X) * Y ^ 2
    ¬ (d ≠ 0 ∧
       (X - 1) * (X - 9) * (X - 25) = 10 * (Y - 1) * (Y - 9) * (Y - 25) ∧
       v ^ 2 = u ^ 3 + u ^ 2 * d ^ 2 - 1633 * u * d ^ 4 + 97763 * d ^ 6)

lemma d6_values (n : ℕ) :
    let D := (if 2 ≤ n % 4 then 8 else 4) * 3 * (if n % 5 = 4 then 5 else 1)
    D = 12 ∨ D = 24 ∨ D = 60 ∨ D = 120 := by
  dsimp only
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h4 with h | h | h | h <;> rcases h5 with k | k | k | k | k <;> simp [h, k]

lemma p6_centered_int (t : ℕ) :
    let U : ℤ := ((t : ℤ) + 1) * ((t : ℤ) + 6)
    let X : ℤ := (2 * (t : ℤ) + 7) ^ 2
    64 * (U * (U + 4) * (U + 6)) = (X - 1) * (X - 9) * (X - 25) := by
  dsimp only
  ring

lemma p6_strict_mono {a b : ℕ} (h : a < b) :
    (a + 1) * (a + 6) * ((a + 1) * (a + 6) + 4) * ((a + 1) * (a + 6) + 6) <
      (b + 1) * (b + 6) * ((b + 1) * (b + 6) + 4) * ((b + 1) * (b + 6) + 6) := by
  gcongr

lemma p6_mono {a b : ℕ} (h : a ≤ b) :
    (a + 1) * (a + 6) * ((a + 1) * (a + 6) + 4) * ((a + 1) * (a + 6) + 6) ≤
      (b + 1) * (b + 6) * ((b + 1) * (b + 6) + 4) * ((b + 1) * (b + 6) + 6) := by
  gcongr

lemma p6_ratio_small (n : ℕ) (hn : n ≤ 9) :
    10 * ((n + 1) * (n + 6) * ((n + 1) * (n + 6) + 4) * ((n + 1) * (n + 6) + 6)) <
      ((n + 7) * (n + 12) * ((n + 7) * (n + 12) + 4) * ((n + 7) * (n + 12) + 6)) := by
  interval_cases n <;> decide

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4 m n hgap heq
  set Dm : ℕ := (if 2 ≤ m % 4 then 8 else 4) * 3 * (if m % 5 = 4 then 5 else 1)
  set Dn : ℕ := (if 2 ≤ n % 4 then 8 else 4) * 3 * (if n % 5 = 4 then 5 else 1)
  set Pm : ℕ := (m + 1) * (m + 6) * ((m + 1) * (m + 6) + 4) * ((m + 1) * (m + 6) + 6)
  set Pn : ℕ := (n + 1) * (n + 6) * ((n + 1) * (n + 6) + 4) * ((n + 1) * (n + 6) + 6)
  have heq' : Dn * Pm = Dm * Pn := heq
  have hDm_val : Dm = 12 ∨ Dm = 24 ∨ Dm = 60 ∨ Dm = 120 := d6_values m
  have hDn_val : Dn = 12 ∨ Dn = 24 ∨ Dn = 60 ∨ Dn = 120 := d6_values n
  have hPm_gt : Pn < Pm := p6_strict_mono (by omega)
  have hDn_lt : Dn < Dm := by
    by_contra hge
    push Not at hge
    have hle : Dm * Pn ≤ Dn * Pm := by nlinarith
    have hlt : Dm * Pn < Dn * Pm := by
      have hDn_pos : 0 < Dn := by rcases hDn_val with h | h | h | h <;> omega
      nlinarith
    omega
  have hPm_le10 : Pm ≤ 10 * Pn := by
    have h12 : 12 ≤ Dn := by rcases hDn_val with h | h | h | h <;> omega
    have h120 : Dm ≤ 120 := by rcases hDm_val with h | h | h | h <;> omega
    nlinarith
  have hn10 : 10 ≤ n := by
    by_contra hlt
    have hs := p6_ratio_small n (by omega)
    have hm := p6_mono hgap
    have heq_p : (n + 6 + 1) * (n + 6 + 6) * ((n + 6 + 1) * (n + 6 + 6) + 4) *
        ((n + 6 + 1) * (n + 6 + 6) + 6) =
        (n + 7) * (n + 12) * ((n + 7) * (n + 12) + 4) * ((n + 7) * (n + 12) + 6) := by ring
    omega
  set X : ℤ := (2 * (m : ℤ) + 7) ^ 2
  set Y : ℤ := (2 * (n : ℤ) + 7) ^ 2
  have hd_ne : X - 1 ≠ 0 := by
    have : (39 : ℤ) ≤ 2 * (m : ℤ) + 7 := by omega
    nlinarith
  have hcubic : ∀ A B : ℤ, B * (Pm : ℤ) = A * (Pn : ℤ) →
      B * (X - 1) * (X - 9) * (X - 25) = A * (Y - 1) * (Y - 9) * (Y - 25) := by
    intro A B hAB
    have hcm : 64 * (Pm : ℤ) = (X - 1) * (X - 9) * (X - 25) := by
      have := p6_centered_int m
      dsimp only at this
      simpa only [Pm, X, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using this
    have hcn : 64 * (Pn : ℤ) = (Y - 1) * (Y - 9) * (Y - 25) := by
      have := p6_centered_int n
      dsimp only at this
      simpa only [Pn, Y, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using this
    calc B * (X - 1) * (X - 9) * (X - 25)
        = B * ((X - 1) * (X - 9) * (X - 25)) := by ring
      _ = B * (64 * (Pm : ℤ)) := by rw [← hcm]
      _ = 64 * (B * (Pm : ℤ)) := by ring
      _ = 64 * (A * (Pn : ℤ)) := by rw [hAB]
      _ = A * (64 * (Pn : ℤ)) := by ring
      _ = A * ((Y - 1) * (Y - 9) * (Y - 25)) := by rw [hcn]
      _ = A * (Y - 1) * (Y - 9) * (Y - 25) := by ring
  rcases hDm_val with hm | hm | hm | hm <;> rcases hDn_val with hn | hn | hn | hn <;>
    rw [hm, hn] at hDn_lt heq' <;> try omega
  · have hC := hcubic 2 1 (by exact_mod_cast (show 1 * Pm = 2 * Pn by omega))
    have hF : (X - 1) * (X - 9) * (X - 25) - 2 * (Y - 1) * (Y - 9) * (Y - 25) = 0 := by linarith
    have hW : (-10212 - 11916 * X + 1440 * X ^ 2 - 48 * X ^ 3 +
        (23112 - 168 * X + 96 * X ^ 2) * Y + (-2244 - 60 * X) * Y ^ 2) ^ 2 =
        (113 + 116 * X - 13 * X ^ 2 + (-246 + 6 * X) * Y + 24 * Y ^ 2) ^ 3 -
        (113 + 116 * X - 13 * X ^ 2 + (-246 + 6 * X) * Y + 24 * Y ^ 2) ^ 2 * (X - 1) ^ 2 -
        65 * (113 + 116 * X - 13 * X ^ 2 + (-246 + 6 * X) * Y + 24 * Y ^ 2) * (X - 1) ^ 4 +
        261 * (X - 1) ^ 6 := by
      linear_combination
        (457164 + 535572 * X - 63180 * X ^ 2 + 3564 * X ^ 3 +
         (-1003896 + 41328 * X - 12024 * X ^ 2) * Y +
         (29376 + 5184 * X) * Y ^ 2 + 6912 * Y ^ 3) * hF
    exact h1 m n hn10 hgap ⟨hd_ne, by linarith, hW⟩
  · have hC := hcubic 5 1 (by exact_mod_cast (show 1 * Pm = 5 * Pn by omega))
    have hF : (X - 1) * (X - 9) * (X - 25) - 5 * (Y - 1) * (Y - 9) * (Y - 25) = 0 := by linarith
    have hW : (-257640 - 75690 * X + 9675 * X ^ 2 - 345 * X ^ 3 +
        (360450 - 1050 * X + 600 * X ^ 2) * Y + (-35625 - 375 * X) * Y ^ 2) ^ 2 =
        (1092 + 291 * X - 33 * X ^ 2 + (-1515 + 15 * X) * Y + 150 * Y ^ 2) ^ 3 -
        (1092 + 291 * X - 33 * X ^ 2 + (-1515 + 15 * X) * Y + 150 * Y ^ 2) ^ 2 * (X - 1) ^ 2 -
        408 * (1092 + 291 * X - 33 * X ^ 2 + (-1515 + 15 * X) * Y + 150 * Y ^ 2) * (X - 1) ^ 4 +
        6912 * (X - 1) ^ 6 := by
      linear_combination
        (72308700 + 21365775 * X - 2685150 * X ^ 2 + 135675 * X ^ 3 +
         (-96307875 + 1590750 * X - 457875 * X ^ 2) * Y +
         (3172500 + 202500 * X) * Y ^ 2 + 675000 * Y ^ 3) * hF
    exact h3 m n hn10 hgap ⟨hd_ne, by linarith, hW⟩
  · have hC := hcubic 5 2 (by exact_mod_cast (show 2 * Pm = 5 * Pn by omega))
    have hF : 2 * (X - 1) * (X - 9) * (X - 25) - 5 * (Y - 1) * (Y - 9) * (Y - 25) = 0 := by linarith
    have hW : (-192060 - 149760 * X + 18450 * X ^ 2 - 630 * X ^ 3 +
        (360900 - 2100 * X + 1200 * X ^ 2) * Y + (-35250 - 750 * X) * Y ^ 2) ^ 2 =
        (833 + 584 * X - 67 * X ^ 2 + (-1530 + 30 * X) * Y + 150 * Y ^ 2) ^ 3 +
        (833 + 584 * X - 67 * X ^ 2 + (-1530 + 30 * X) * Y + 150 * Y ^ 2) ^ 2 * (X - 1) ^ 2 -
        1633 * (833 + 584 * X - 67 * X ^ 2 + (-1530 + 30 * X) * Y + 150 * Y ^ 2) * (X - 1) ^ 4 +
        32963 * (X - 1) ^ 6 := by
      linear_combination
        (53792100 + 42136200 * X - 5078700 * X ^ 2 + 275400 * X ^ 3 +
         (-97456500 + 3213000 * X - 931500 * X ^ 2) * Y +
         (2970000 + 405000 * X) * Y ^ 2 + 675000 * Y ^ 3) * hF
    exact h2 m n hn10 hgap ⟨hd_ne, by linarith, hW⟩
  · have hC := hcubic 10 1 (by exact_mod_cast (show 1 * Pm = 10 * Pn by omega))
    have hF : (X - 1) * (X - 9) * (X - 25) - 10 * (Y - 1) * (Y - 9) * (Y - 25) = 0 := by linarith
    have hW : (-2325780 - 304380 * X + 39600 * X ^ 2 - 1440 * X ^ 3 +
        (2881800 - 4200 * X + 2400 * X ^ 2) * Y + (-286500 - 1500 * X) * Y ^ 2) ^ 2 =
        (4883 + 584 * X - 67 * X ^ 2 + (-6030 + 30 * X) * Y + 600 * Y ^ 2) ^ 3 +
        (4883 + 584 * X - 67 * X ^ 2 + (-6030 + 30 * X) * Y + 600 * Y ^ 2) ^ 2 * (X - 1) ^ 2 -
        1633 * (4883 + 584 * X - 67 * X ^ 2 + (-6030 + 30 * X) * Y + 600 * Y ^ 2) * (X - 1) ^ 4 +
        97763 * (X - 1) ^ 6 := by
      linear_combination
        (2613732300 + 344258100 * X - 44153100 * X ^ 2 + 2162700 * X ^ 3 +
         (-3063663000 + 25326000 * X - 7263000 * X ^ 2) * Y +
         (104760000 + 3240000 * X) * Y ^ 2 + 21600000 * Y ^ 3) * hF
    exact h4 m n hn10 hgap ⟨hd_ne, by linarith, hW⟩
  · have hC := hcubic 5 1 (by exact_mod_cast (show 1 * Pm = 5 * Pn by omega))
    have hF : (X - 1) * (X - 9) * (X - 25) - 5 * (Y - 1) * (Y - 9) * (Y - 25) = 0 := by linarith
    have hW : (-257640 - 75690 * X + 9675 * X ^ 2 - 345 * X ^ 3 +
        (360450 - 1050 * X + 600 * X ^ 2) * Y + (-35625 - 375 * X) * Y ^ 2) ^ 2 =
        (1092 + 291 * X - 33 * X ^ 2 + (-1515 + 15 * X) * Y + 150 * Y ^ 2) ^ 3 -
        (1092 + 291 * X - 33 * X ^ 2 + (-1515 + 15 * X) * Y + 150 * Y ^ 2) ^ 2 * (X - 1) ^ 2 -
        408 * (1092 + 291 * X - 33 * X ^ 2 + (-1515 + 15 * X) * Y + 150 * Y ^ 2) * (X - 1) ^ 4 +
        6912 * (X - 1) ^ 6 := by
      linear_combination
        (72308700 + 21365775 * X - 2685150 * X ^ 2 + 135675 * X ^ 3 +
         (-96307875 + 1590750 * X - 457875 * X ^ 2) * Y +
         (3172500 + 202500 * X) * Y ^ 2 + 675000 * Y ^ 3) * hF
    exact h3 m n hn10 hgap ⟨hd_ne, by linarith, hW⟩
  · have hC := hcubic 2 1 (by exact_mod_cast (show 1 * Pm = 2 * Pn by omega))
    have hF : (X - 1) * (X - 9) * (X - 25) - 2 * (Y - 1) * (Y - 9) * (Y - 25) = 0 := by linarith
    have hW : (-10212 - 11916 * X + 1440 * X ^ 2 - 48 * X ^ 3 +
        (23112 - 168 * X + 96 * X ^ 2) * Y + (-2244 - 60 * X) * Y ^ 2) ^ 2 =
        (113 + 116 * X - 13 * X ^ 2 + (-246 + 6 * X) * Y + 24 * Y ^ 2) ^ 3 -
        (113 + 116 * X - 13 * X ^ 2 + (-246 + 6 * X) * Y + 24 * Y ^ 2) ^ 2 * (X - 1) ^ 2 -
        65 * (113 + 116 * X - 13 * X ^ 2 + (-246 + 6 * X) * Y + 24 * Y ^ 2) * (X - 1) ^ 4 +
        261 * (X - 1) ^ 6 := by
      linear_combination
        (457164 + 535572 * X - 63180 * X ^ 2 + 3564 * X ^ 3 +
         (-1003896 + 41328 * X - 12024 * X ^ 2) * Y +
         (29376 + 5184 * X) * Y ^ 2 + 6912 * Y ^ 3) * hF
    exact h1 m n hn10 hgap ⟨hd_ne, by linarith, hW⟩

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H1_R1
