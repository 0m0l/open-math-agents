import OMAReductions.R_oeis_a358618_R1
import Mathlib.Tactic

/-!
# Reduction `oeis-a358618.R1.H1.R1`: Shifted Forward-Difference Regime Split (Even `k ≥ 41`)

For `k ≥ 1` and `m : ℕ`, consider the shifted `(k - 1)`-st forward difference of the prime sequence:
`S(k, m) = ∑ j ∈ Finset.range k, (-1)^(k - 1 - j) * C(k - 1, j) * p_{j + m}`.

By Pascal's identity, `S(k + 1, m) = S(k, m + 1) - S(k, m)`, yielding the exact linear identities:
- `S(k, 1) = primeForwardDiff k + primeForwardDiff (k + 1)`
- `S(k, 3) = primeForwardDiff k + 3 * primeForwardDiff (k + 1) + 3 * primeForwardDiff (k + 2) + primeForwardDiff (k + 3)`.

For every even `k ≥ 41` with `InA258036 k` (so `primeForwardDiff k < 0`), we partition on `S(k, 1)`:
1. **Deep dip** (`S(k, 1) < primeForwardDiff k`): discharged unconditionally, since
   `primeForwardDiff (k + 1) = S(k, 1) - primeForwardDiff k < 0`, giving `InA258036 (k + 1)`.
2. **Normal shift** (`0 ≤ S(k, 1)`): `H1` asserts `primeForwardDiff (k + 2) < 0`.
3. **Shallow dip** (`primeForwardDiff k ≤ S(k, 1) < 0`): `H2` asserts `S(k, 3) < primeForwardDiff k`,
   which combined with `primeForwardDiff (k + 1) ≥ 0` forces `primeForwardDiff (k + 2) < 0` or
   `primeForwardDiff (k + 3) < 0`.
-/

namespace OMA.R_oeis_a358618_R1_H1_R1

open OMA.S_oeis_a358618
open OMA.R_oeis_a358618_R1

private lemma shifted_zero (k : ℕ) :
    (∑ j ∈ Finset.range k,
      (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (k - 1) j : ℤ) * (Nat.nth Nat.Prime (j + 0) : ℤ))
    = primeForwardDiff k := by
  simp [primeForwardDiff]

private lemma shifted_succ (k m : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (k - j) * (Nat.choose k j : ℤ) * (Nat.nth Nat.Prime (j + m) : ℤ))
    = (∑ j ∈ Finset.range k,
        (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (k - 1) j : ℤ) *
          (Nat.nth Nat.Prime (j + (m + 1)) : ℤ))
      - (∑ j ∈ Finset.range k,
          (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (k - 1) j : ℤ) *
            (Nat.nth Nat.Prime (j + m) : ℤ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add]
  have hsplit :
      ∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n + 1 - (j + 1)) * (Nat.choose (n + 1) (j + 1) : ℤ) *
            (Nat.nth Nat.Prime (j + 1 + m) : ℤ)
        = (∑ j ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n - j) * (Nat.choose n j : ℤ) *
              (Nat.nth Nat.Prime (j + (m + 1)) : ℤ))
        + (∑ j ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n - j) * (Nat.choose n (j + 1) : ℤ) *
              (Nat.nth Nat.Prime (j + 1 + m) : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : n + 1 - (j + 1) = n - j := by omega
    have hidx : j + 1 + m = j + (m + 1) := by omega
    rw [hsub, hidx, Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [hsplit]
  have hneg :
      (∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - j) * (Nat.choose n (j + 1) : ℤ) *
            (Nat.nth Nat.Prime (j + 1 + m) : ℤ))
        + (-1 : ℤ) ^ (n + 1) * (Nat.nth Nat.Prime m : ℤ)
      = - ∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - j) * (Nat.choose n j : ℤ) *
            (Nat.nth Nat.Prime (j + m) : ℤ) := by
    rw [Finset.sum_range_succ (f := fun j =>
          (-1 : ℤ) ^ (n - j) * (Nat.choose n (j + 1) : ℤ) *
            (Nat.nth Nat.Prime (j + 1 + m) : ℤ))]
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ' (f := fun j =>
          (-1 : ℤ) ^ (n - j) * (Nat.choose n j : ℤ) *
            (Nat.nth Nat.Prime (j + m) : ℤ))]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add]
    have hsum :
        ∑ j ∈ Finset.range n,
            (-1 : ℤ) ^ (n - j) * (Nat.choose n (j + 1) : ℤ) *
              (Nat.nth Nat.Prime (j + 1 + m) : ℤ)
          = - ∑ j ∈ Finset.range n,
              (-1 : ℤ) ^ (n - (j + 1)) * (Nat.choose n (j + 1) : ℤ) *
                (Nat.nth Nat.Prime (j + 1 + m) : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      have hpow : n - j = (n - (j + 1)) + 1 := by omega
      rw [hpow, pow_succ]
      ring
    rw [hsum, pow_succ]
    ring
  linarith

private lemma shifted_one (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range k,
      (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (k - 1) j : ℤ) * (Nat.nth Nat.Prime (j + 1) : ℤ))
    = primeForwardDiff k + primeForwardDiff (k + 1) := by
  have h := shifted_succ k 0 hk
  have h0 := shifted_zero k
  have h1 : (∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (k - j) * (Nat.choose k j : ℤ) * (Nat.nth Nat.Prime (j + 0) : ℤ))
      = primeForwardDiff (k + 1) := by
    simp [primeForwardDiff]
  linarith

private lemma shifted_two (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range k,
      (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (k - 1) j : ℤ) * (Nat.nth Nat.Prime (j + 2) : ℤ))
    = primeForwardDiff k + 2 * primeForwardDiff (k + 1) + primeForwardDiff (k + 2) := by
  have h := shifted_succ k 1 hk
  have h1 := shifted_one k hk
  have h2 := shifted_one (k + 1) (by omega)
  simp only [add_tsub_cancel_right] at h2
  linarith

private lemma shifted_three (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range k,
      (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (k - 1) j : ℤ) * (Nat.nth Nat.Prime (j + 3) : ℤ))
    = primeForwardDiff k + 3 * primeForwardDiff (k + 1) +
        3 * primeForwardDiff (k + 2) + primeForwardDiff (k + 3) := by
  have h := shifted_succ k 2 hk
  have h1 := shifted_two k hk
  have h2 := shifted_two (k + 1) (by omega)
  simp only [add_tsub_cancel_right] at h2
  linarith

/-- Normal shift regime (even `k ≥ 41`): when `primeForwardDiff k < 0` and the first shifted
forward difference `(Δ^(k - 1) p)(1)` is nonnegative, `primeForwardDiff (k + 2) < 0`. -/
def H1 : Prop :=
  ∀ k : ℕ, 41 ≤ k → Even k → primeForwardDiff k < 0 →
    0 ≤ (∑ j ∈ Finset.range k,
      (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (k - 1) j : ℤ) * (Nat.nth Nat.Prime (j + 1) : ℤ)) →
      primeForwardDiff (k + 2) < 0

/-- Shallow dip regime (even `k ≥ 41`): when `primeForwardDiff k ≤ (Δ^(k - 1) p)(1) < 0`,
the third shifted forward difference `(Δ^(k - 1) p)(3)` drops strictly below `primeForwardDiff k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 41 ≤ k → Even k → primeForwardDiff k < 0 →
    primeForwardDiff k ≤ (∑ j ∈ Finset.range k,
      (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (k - 1) j : ℤ) * (Nat.nth Nat.Prime (j + 1) : ℤ)) →
    (∑ j ∈ Finset.range k,
      (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (k - 1) j : ℤ) * (Nat.nth Nat.Prime (j + 1) : ℤ)) < 0 →
      (∑ j ∈ Finset.range k,
        (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (k - 1) j : ℤ) * (Nat.nth Nat.Prime (j + 3) : ℤ)) <
        primeForwardDiff k

theorem main : H1 → H2 → OMA.R_oeis_a358618_R1.H1 := by
  intro h1 h2 k hk41 heven hk
  have hk1 : 1 ≤ k := by omega
  have hD : primeForwardDiff k < 0 := hk.2
  have hs1 := shifted_one k hk1
  by_cases hneg :
      (∑ j ∈ Finset.range k,
        (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (k - 1) j : ℤ) * (Nat.nth Nat.Prime (j + 1) : ℤ)) < 0
  · by_cases hdeep :
        (∑ j ∈ Finset.range k,
          (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (k - 1) j : ℤ) * (Nat.nth Nat.Prime (j + 1) : ℤ)) <
          primeForwardDiff k
    · exact Or.inl ⟨by omega, by linarith⟩
    · have hge : primeForwardDiff k ≤
          (∑ j ∈ Finset.range k,
            (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (k - 1) j : ℤ) * (Nat.nth Nat.Prime (j + 1) : ℤ)) :=
        le_of_not_gt hdeep
      have hD1_nonneg : 0 ≤ primeForwardDiff (k + 1) := by linarith
      have hs3 := shifted_three k hk1
      have hlt3 := h2 k hk41 heven hD hge hneg
      by_cases hD2 : primeForwardDiff (k + 2) < 0
      · exact Or.inr (Or.inl ⟨by omega, hD2⟩)
      · have hD2_nonneg : 0 ≤ primeForwardDiff (k + 2) := le_of_not_gt hD2
        exact Or.inr (Or.inr ⟨by omega, by linarith⟩)
  · have hge0 : 0 ≤
        (∑ j ∈ Finset.range k,
          (-1 : ℤ) ^ (k - 1 - j) * (Nat.choose (k - 1) j : ℤ) * (Nat.nth Nat.Prime (j + 1) : ℤ)) :=
      le_of_not_gt hneg
    exact Or.inr (Or.inl ⟨by omega, h1 k hk41 heven hD hge0⟩)

end OMA.R_oeis_a358618_R1_H1_R1
