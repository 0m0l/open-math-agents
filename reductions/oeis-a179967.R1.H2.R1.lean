import OMAReductions.R_oeis_a179967_R1
import Mathlib

/-!
# A179967: reduce closed form and generating function to order-5 recurrence and 11 base terms

The denominator in `OMA.R_oeis_a179967_R1.H2` expands to

  (1 - 8 X)(1 - 14 X)(1 - 18 X)(1 - 20 X)^2
    = 1 - 80 X + 2508 X^2 - 38336 X^3 + 283840 X^4 - 806400 X^5.

Its roots are `8, 14, 18, 20, 20`, matching the diagonal multipliers
`(8 - q₀)(1 + q₀) ∈ {0, 8, 14, 18, 20}` (with multiplicity 2 at `20` for `q₀ = 3, 4`)
of the spanning-path-cover transfer matrix on the half-graph core `H_n` obtained by
removing the 9 central/extreme vertices `{0,1,2,3, n+4, 2n+5,2n+6,2n+7,2n+8}`.

This reduction splits `OMA.R_oeis_a179967_R1.H2` into:
- `H1`: the pure order-5 linear recurrence for `a n` when `11 ≤ n`;
- `H2`: the exact values of `a 0, …, a 10`.

`main` proves both conjuncts of `OMA.R_oeis_a179967_R1.H2` (the closed form for all
`n > 25`, indeed all `n > 5`, and the full cleared-denominator generating function
identity in `PowerSeries ℚ`) from `H1` and `H2`.
-/

namespace OMA.R_oeis_a179967_R1_H2_R1

open OMA.S_oeis_a179967 PowerSeries

/-- Pure order-5 linear recurrence corresponding to `(1 - 8X)(1 - 14X)(1 - 18X)(1 - 20X)^2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 11 ≤ n →
    (a n : ℚ) =
      80 * (a (n - 1) : ℚ) - 2508 * (a (n - 2) : ℚ) + 38336 * (a (n - 3) : ℚ)
        - 283840 * (a (n - 4) : ℚ) + 806400 * (a (n - 5) : ℚ)

/-- Exact initial values `a 0` through `a 10`. -/
def H2 : Prop :=
  a 0 = 362880 ∧ a 1 = 5296790 ∧ a 2 = 88422296 ∧ a 3 = 1634227958 ∧
  a 4 = 32096768008 ∧ a 5 = 649347224736 ∧ a 6 = 13291588850304 ∧
  a 7 = 272770133833728 ∧ a 8 = 5592974244848640 ∧
  a 9 = 114589457811509760 ∧ a 10 = 2346003227357153280

private lemma closed_rec (m : ℕ) :
    ((154924827300000 * ((m + 5 : ℕ) : ℚ) + 5704752193340625) / 31250000000 * 20 ^ (m + 5)
      - 3073238635 / 354294 * 18 ^ (m + 5) - 13406475 / 235298 * 14 ^ (m + 5)
      - 105 / 8192 * 8 ^ (m + 5)) =
    80 * ((154924827300000 * ((m + 4 : ℕ) : ℚ) + 5704752193340625) / 31250000000 * 20 ^ (m + 4)
      - 3073238635 / 354294 * 18 ^ (m + 4) - 13406475 / 235298 * 14 ^ (m + 4)
      - 105 / 8192 * 8 ^ (m + 4))
    - 2508 * ((154924827300000 * ((m + 3 : ℕ) : ℚ) + 5704752193340625) / 31250000000 * 20 ^ (m + 3)
      - 3073238635 / 354294 * 18 ^ (m + 3) - 13406475 / 235298 * 14 ^ (m + 3)
      - 105 / 8192 * 8 ^ (m + 3))
    + 38336 * ((154924827300000 * ((m + 2 : ℕ) : ℚ) + 5704752193340625) / 31250000000 * 20 ^ (m + 2)
      - 3073238635 / 354294 * 18 ^ (m + 2) - 13406475 / 235298 * 14 ^ (m + 2)
      - 105 / 8192 * 8 ^ (m + 2))
    - 283840 * ((154924827300000 * ((m + 1 : ℕ) : ℚ) + 5704752193340625) / 31250000000 * 20 ^ (m + 1)
      - 3073238635 / 354294 * 18 ^ (m + 1) - 13406475 / 235298 * 14 ^ (m + 1)
      - 105 / 8192 * 8 ^ (m + 1))
    + 806400 * ((154924827300000 * (m : ℚ) + 5704752193340625) / 31250000000 * 20 ^ m
      - 3073238635 / 354294 * 18 ^ m - 13406475 / 235298 * 14 ^ m
      - 105 / 8192 * 8 ^ m) := by
  push_cast
  ring

private lemma coeff_mul_X_pow_sub (f : PowerSeries ℚ) (d k : ℕ) :
    PowerSeries.coeff k (f * X ^ d) = if d ≤ k then PowerSeries.coeff (k - d) f else 0 := by
  rw [PowerSeries.coeff_mul_X_pow']

theorem main : H1 → H2 → OMA.R_oeis_a179967_R1.H2 := by
  intro hrec hinit
  rcases hinit with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hclosed_all : ∀ n : ℕ, 6 ≤ n →
      (a n : ℚ) =
        (154924827300000 * (n : ℚ) + 5704752193340625) / 31250000000 * 20 ^ n
          - 3073238635 / 354294 * 18 ^ n - 13406475 / 235298 * 14 ^ n - 105 / 8192 * 8 ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hle : n ≤ 10
      · interval_cases n
        · rw [h6]; norm_num
        · rw [h7]; norm_num
        · rw [h8]; norm_num
        · rw [h9]; norm_num
        · rw [h10]; norm_num
      · have h11 : 11 ≤ n := by omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
        have hm6 : 6 ≤ m := by omega
        have hr := hrec (m + 5) h11
        have i1 := ih (m + 4) (by omega) (by omega)
        have i2 := ih (m + 3) (by omega) (by omega)
        have i3 := ih (m + 2) (by omega) (by omega)
        have i4 := ih (m + 1) (by omega) (by omega)
        have i5 := ih m (by omega) hm6
        have hsub1 : m + 5 - 1 = m + 4 := by omega
        have hsub2 : m + 5 - 2 = m + 3 := by omega
        have hsub3 : m + 5 - 3 = m + 2 := by omega
        have hsub4 : m + 5 - 4 = m + 1 := by omega
        have hsub5 : m + 5 - 5 = m := by omega
        rw [hsub1, hsub2, hsub3, hsub4, hsub5] at hr
        rw [hr, i1, i2, i3, i4, i5]
        exact (closed_rec m).symm
  refine ⟨fun n hn => hclosed_all n (by omega), ?_⟩
  have hden :
      ((1 - 8 * X) * (1 - 14 * X) * (1 - 18 * X) * (1 - 20 * X) ^ 2 : PowerSeries ℚ) =
        1 - 80 * X + 2508 * X ^ 2 - 38336 * X ^ 3 + 283840 * X ^ 4 - 806400 * X ^ 5 := by
    ring
  rw [hden]
  ext k
  set f : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
  have hlhs :
      PowerSeries.coeff k
          (f * (1 - 80 * X + 2508 * X ^ 2 - 38336 * X ^ 3 + 283840 * X ^ 4 - 806400 * X ^ 5)) =
        PowerSeries.coeff k f
          - 80 * (if 1 ≤ k then PowerSeries.coeff (k - 1) f else 0)
          + 2508 * (if 2 ≤ k then PowerSeries.coeff (k - 2) f else 0)
          - 38336 * (if 3 ≤ k then PowerSeries.coeff (k - 3) f else 0)
          + 283840 * (if 4 ≤ k then PowerSeries.coeff (k - 4) f else 0)
          - 806400 * (if 5 ≤ k then PowerSeries.coeff (k - 5) f else 0) := by
    have hexp :
        f * (1 - 80 * X + 2508 * X ^ 2 - 38336 * X ^ 3 + 283840 * X ^ 4 - 806400 * X ^ 5) =
          f - (80 : ℚ) • (f * X ^ 1) + (2508 : ℚ) • (f * X ^ 2)
            - (38336 : ℚ) • (f * X ^ 3) + (283840 : ℚ) • (f * X ^ 4)
            - (806400 : ℚ) • (f * X ^ 5) := by
      simp only [PowerSeries.smul_eq_C_mul, map_ofNat]
      ring
    rw [hexp]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, coeff_mul_X_pow_sub]
  rw [hlhs]
  have hcf : ∀ j : ℕ, PowerSeries.coeff j f = (a j : ℚ) := fun j => PowerSeries.coeff_mk j _
  have hpoly :
      (362880 - 23733610 * X + 574782136 * X ^ 2 - 6066574082 * X ^ 3
        + 23063767496 * X ^ 4 + 1306804904 * X ^ 5 + 19195078240 * X ^ 6
        + 99691196928 * X ^ 7 + 5798373293056 * X ^ 8 + 140546260769280 * X ^ 9
        - 1838864889858048 * X ^ 10 : PowerSeries ℚ) =
      PowerSeries.C (362880 : ℚ) * X ^ 0
        - PowerSeries.C (23733610 : ℚ) * X ^ 1
        + PowerSeries.C (574782136 : ℚ) * X ^ 2
        - PowerSeries.C (6066574082 : ℚ) * X ^ 3
        + PowerSeries.C (23063767496 : ℚ) * X ^ 4
        + PowerSeries.C (1306804904 : ℚ) * X ^ 5
        + PowerSeries.C (19195078240 : ℚ) * X ^ 6
        + PowerSeries.C (99691196928 : ℚ) * X ^ 7
        + PowerSeries.C (5798373293056 : ℚ) * X ^ 8
        + PowerSeries.C (140546260769280 : ℚ) * X ^ 9
        - PowerSeries.C (1838864889858048 : ℚ) * X ^ 10 := by
    simp only [map_ofNat, pow_zero, pow_one, mul_one]
  have hterm : ∀ (c : ℚ) (d : ℕ),
      PowerSeries.coeff k (PowerSeries.C c * (X : PowerSeries ℚ) ^ d) =
        if k = d then c else 0 := by
    intro c d
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> ring
  rw [hpoly]
  simp only [map_sub, map_add, hterm, hcf]
  by_cases hk : k ≤ 10
  · interval_cases k <;>
      simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] <;>
      norm_num
  · have h11 : 11 ≤ k := by omega
    have hr := hrec k h11
    have h1' : 1 ≤ k := by omega
    have h2' : 2 ≤ k := by omega
    have h3' : 3 ≤ k := by omega
    have h4' : 4 ≤ k := by omega
    have h5' : 5 ≤ k := by omega
    have n0 : k ≠ 0 := by omega
    have n1 : k ≠ 1 := by omega
    have n2 : k ≠ 2 := by omega
    have n3 : k ≠ 3 := by omega
    have n4 : k ≠ 4 := by omega
    have n5 : k ≠ 5 := by omega
    have n6 : k ≠ 6 := by omega
    have n7 : k ≠ 7 := by omega
    have n8 : k ≠ 8 := by omega
    have n9 : k ≠ 9 := by omega
    have n10 : k ≠ 10 := by omega
    simp only [h1', h2', h3', h4', h5', n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, ↓reduceIte]
    linarith

end OMA.R_oeis_a179967_R1_H2_R1
