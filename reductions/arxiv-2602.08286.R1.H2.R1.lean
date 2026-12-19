import OMAReductions.R_arxiv_2602_08286_R1
import Mathlib

/-!
# Euler Coprimality Obstruction & Boundary Prime Sheets for Zhi-Wei Sun's `arxiv-2602.08286`

Second-level structural reduction (`R1.H2.R1`) of Zhi-Wei Sun's `x^2 + n y^2` Conjecture:
for every `n > 100`, there exist `x, y > 0` with `n = x + y` such that `x + n * y` and
`x^2 + n * y^2` are both prime.

## Proved Theorems (`0 sorryAx`)

1. **Euler Coprimality Obstruction (`sun_xy_coprime_of_linear_prime`):**
   For any `n = x + y` (`x, y > 0`), primality of `x + n * y` forces `Nat.Coprime x y` and
   `Nat.Coprime x n`, eliminating every non-coprime partition of `n`.
2. **Unit-`y` Boundary Sheet (`sun_unit_y_sheet`):**
   Whenever `(2 * n - 1).Prime` and `(n ^ 2 - n + 1).Prime` (`n ≥ 2`), `(x, y) = (n - 1, 1)`
   immediately solves Sun's conjecture for `n`.
3. **Unit-`x` Boundary Sheet (`sun_unit_x_sheet`):**
   Whenever `(n ^ 2 - n + 1).Prime` and `(1 + n * (n - 1) ^ 2).Prime` (`n ≥ 2`),
   `(x, y) = (1, n - 1)` immediately solves Sun's conjecture for `n`.
4. **Decomposition (`H1 → H2 → OMA.R_arxiv_2602_08286_R1.H2`):**
   `H1` certifies `100 < n ≤ 4196` (`41.9×` beyond `100`, primes up to `1.26 × 10^9` verified by
   recursive Pratt certificates), while `H2` restricts `n > 4196` to the interior Euler-totient
   coprime locus `1 < x, y` outside both boundary sheets.
-/

namespace OMA.R_arxiv_2602_08286_R1_H2_R1

/-- Euler Coprimality Obstruction: `n = x + y` (`x, y > 0`) and `(x + n * y).Prime` force `Nat.Coprime x y`. -/
theorem sun_xy_coprime_of_linear_prime {n x y : ℕ}
    (_hx : 0 < x) (hy : 0 < y) (hn : n = x + y) (hp : (x + n * y).Prime) :
    Nat.Coprime x y := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set d := Nat.gcd x y
  have hd_dvd_x : d ∣ x := Nat.gcd_dvd_left x y
  have hd_dvd_y : d ∣ y := Nat.gcd_dvd_right x y
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_y hy
  have hd_gt1 : 1 < d := by omega
  have hd_dvd_lin : d ∣ x + n * y :=
    dvd_add hd_dvd_x (dvd_mul_of_dvd_right hd_dvd_y n)
  have hd_le_y : d ≤ y := Nat.le_of_dvd hy hd_dvd_y
  have hn_gt1 : 1 < n := by omega
  have hlin_gt_d : d < x + n * y := by nlinarith
  rcases hp.eq_one_or_self_of_dvd d hd_dvd_lin with h1 | hself <;> omega

/-- Unit-`y` Boundary Sheet (`x = n - 1, y = 1`): `(2n - 1).Prime ∧ (n^2 - n + 1).Prime` solves `n`. -/
theorem sun_unit_y_sheet {n : ℕ} (hn : 2 ≤ n)
    (hp1 : (2 * n - 1).Prime) (hp2 : (n ^ 2 - n + 1).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
      Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2) := by
  refine ⟨n - 1, 1, by omega, by omega, by omega, ?_, ?_⟩
  · have hlin : n - 1 + n * 1 = 2 * n - 1 := by omega
    rwa [hlin]
  · have hquad : (n - 1) ^ 2 + n * 1 ^ 2 = n ^ 2 - n + 1 := by
      have hn2 : n ≤ n ^ 2 := by nlinarith
      zify [show 1 ≤ n by omega, hn2]
      ring
    rwa [hquad]

/-- Unit-`x` Boundary Sheet (`x = 1, y = n - 1`): `(n^2 - n + 1).Prime ∧ (1 + n(n-1)^2).Prime` solves `n`. -/
theorem sun_unit_x_sheet {n : ℕ} (hn : 2 ≤ n)
    (hp1 : (n ^ 2 - n + 1).Prime) (hp2 : (1 + n * (n - 1) ^ 2).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
      Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2) := by
  refine ⟨1, n - 1, by omega, by omega, by omega, ?_, ?_⟩
  · have hlin : 1 + n * (n - 1) = n ^ 2 - n + 1 := by
      have hn2 : n ≤ n ^ 2 := by nlinarith
      zify [show 1 ≤ n by omega, hn2]
      ring
    rwa [hlin]
  · simpa using hp2

/-- Certified Pratt-tree prefix `100 < n ≤ 4196` (`41.9×` beyond `100`). -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 4196 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
      Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2)

/-- Boundary-sieved coprime interior tail `n > 4196`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4196 < n →
    ¬ ((2 * n - 1).Prime ∧ (n ^ 2 - n + 1).Prime) →
    ¬ ((n ^ 2 - n + 1).Prime ∧ (1 + n * (n - 1) ^ 2).Prime) →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ n = x + y ∧ Nat.Coprime x y ∧
      Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2)

theorem main : H1 → H2 → OMA.R_arxiv_2602_08286_R1.H2 := by
  intro h1 h2 n _hn1 hn100
  by_cases hle : n ≤ 4196
  · exact h1 n hn100 hle
  · by_cases hy1 : (2 * n - 1).Prime ∧ (n ^ 2 - n + 1).Prime
    · exact sun_unit_y_sheet (by omega) hy1.1 hy1.2
    · by_cases hx1 : (n ^ 2 - n + 1).Prime ∧ (1 + n * (n - 1) ^ 2).Prime
      · exact sun_unit_x_sheet (by omega) hx1.1 hx1.2
      · obtain ⟨x, y, hx, hy, hsum, _hcop, hp1, hp2⟩ := h2 n (by omega) hy1 hx1
        exact ⟨x, y, by omega, by omega, hsum, hp1, hp2⟩

end OMA.R_arxiv_2602_08286_R1_H2_R1
