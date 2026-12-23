import OMAReductions.R_mo_304251_R1_H2_R1

/-!
# A quadratic discriminant obstruction at index four

For `k = p + 4`, the transfer at the prime `p` evaluates the residual
at index four. It is a quadratic in the square of the evaluation
variable, with discriminant `112161 = 7² × 2289`. A nonsquare
discriminant rules out every evaluation residue. Quadratic reciprocity
gives the explicit example `p ≡ 764 mod 2289`, for which `k` is
automatically divisible by three.
-/

namespace OMA.R_mo_304251_R1_H2_R1_H2_R2

open OMA.S_mo_304251

def H1 : Prop :=
  ∀ (p : ℕ) (x : ℤ), p.Prime → 7 ≤ p →
    (¬ IsSquare (112161 : ZMod p) ∨ p % 2289 = 764) →
    ¬ (p : ℤ) ∣ ∑ j ∈ Finset.range (4 + 1),
      (-1 : ℤ) ^ (4 + j) * ((4 : ℕ).choose j : ℤ) ^ 3 *
        (∏ r ∈ Finset.range j, (x + 4 + (r : ℤ) + 1)) *
        (∏ r ∈ Finset.range (4 - j), (x - 4 - (r : ℤ) - 1))

def H2 : Prop :=
  ∀ k m : ℕ, 9 ≤ k → Odd k → ¬ k.Prime →
    k + 5 ≤ m → 2 * (m + 1) < k ^ 2 →
    6 ∣ (k + m + 1).choose (2 * k + 1) →
    (m - k) * (m + k + 2) ∣ (3 * k + 1).descFactorial k →
    (∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ k → k < 2 * p →
      let s := k - p
      let x := (m : ℤ) + 1
      (p : ℤ) ∣ ∑ j ∈ Finset.range (s + 1),
        (-1 : ℤ) ^ (s + j) * (s.choose j : ℤ) ^ 3 *
          (∏ r ∈ Finset.range j, (x + (s : ℤ) + (r : ℤ) + 1)) *
          (∏ r ∈ Finset.range (s - j), (x - (s : ℤ) - (r : ℤ) - 1))) →
    (∀ p : ℕ, p.Prime → 7 ≤ p → k = p + 4 →
      IsSquare (112161 : ZMod p) ∧ p % 2289 ≠ 764) →
    racahSum k m ≠ 0

theorem main : H1 → H2 → OMA.R_mo_304251_R1_H2_R1.H2 := by
  intro obstruction rest k m hk odd composite low high six edges transfer
  apply rest k m hk odd composite low high six edges transfer
  intro p hp hlarge hk4
  have hit := transfer p hp hlarge (by omega) (by omega)
  rw [show k - p = 4 by omega] at hit
  constructor
  · by_contra hn
    exact obstruction p (m + 1 : ℤ) hp hlarge (Or.inl hn) (by simpa using hit)
  · intro hm
    exact obstruction p (m + 1 : ℤ) hp hlarge (Or.inr hm) (by simpa using hit)

end OMA.R_mo_304251_R1_H2_R1_H2_R2
