import OMAReductions.R_oeis_a235709_R1
import Mathlib

-- Reduction oeis-a235709.R1.H2.R1 of step oeis-a235709.R1.H2
-- Credit: @shakayami

/-!
# The tail of A235709 by quadratic reciprocity for 3, 7 and 31

Step `H2` of `oeis-a235709.R1` asks, for every prime `p > 700`, for a prime `q < p` with
`2 ^ q - 1` a quadratic residue modulo `p`. The first three candidates are
`2 ^ 2 - 1 = 3`, `2 ^ 3 - 1 = 7` and `2 ^ 5 - 1 = 31`, all primes congruent to `3` modulo `4`.
For such a prime `r` and a prime `p ≠ r`, quadratic reciprocity says that `r` is a square modulo
`p` exactly when

* `p % 4 = 1` and `p` is a square modulo `r`, or
* `p % 4 = 3` and `p` is not a square modulo `r`.

This is a condition on `p` modulo `4 * r`, written out below with explicit residues.

* `H1`: the primes `p ≡ 1, 11 (mod 12)`, where `q = 2` works (`3` is a square modulo `p`).
* `H2`: the primes for which `7` is a square modulo `p`, where `q = 3` works.
* `H3`: the primes for which `31` is a square modulo `p`, where `q = 5` works.
* `H4` (open): the primes `p > 700` for which `3`, `7` and `31` are all non-residues, one eighth
  of all primes by density.

`H1`, `H2` and `H3` are theorems (quadratic reciprocity); `main` is the case split.
-/

namespace OMA.R_oeis_a235709_R1_H2_R1

open OMA.S_oeis_a235709

/-- `3` is a square modulo `p`: take `q = 2`. -/
def H1 : Prop :=
  ∀ p : ℕ, 700 < p → Nat.Prime p → (p % 12 = 1 ∨ p % 12 = 11) →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p

/-- `7` is a square modulo `p`: take `q = 3`. -/
def H2 : Prop :=
  ∀ p : ℕ, 700 < p → Nat.Prime p →
    ((p % 4 = 1 ∧ p % 7 ∈ ({1, 2, 4} : Finset ℕ)) ∨
      (p % 4 = 3 ∧ p % 7 ∈ ({3, 5, 6} : Finset ℕ))) →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p

/-- `31` is a square modulo `p`: take `q = 5`. -/
def H3 : Prop :=
  ∀ p : ℕ, 700 < p → Nat.Prime p →
    ((p % 4 = 1 ∧
        p % 31 ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28} : Finset ℕ)) ∨
      (p % 4 = 3 ∧
        p % 31 ∈ ({3, 6, 11, 12, 13, 15, 17, 21, 22, 23, 24, 26, 27, 29, 30} : Finset ℕ))) →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p

/-- The open core: `3`, `7` and `31` are all non-residues modulo `p`. -/
def H4 : Prop :=
  ∀ p : ℕ, 700 < p → Nat.Prime p → (p % 12 = 5 ∨ p % 12 = 7) →
    ((p % 4 = 1 ∧ p % 7 ∈ ({3, 5, 6} : Finset ℕ)) ∨
      (p % 4 = 3 ∧ p % 7 ∈ ({1, 2, 4} : Finset ℕ))) →
    ((p % 4 = 1 ∧
        p % 31 ∈ ({3, 6, 11, 12, 13, 15, 17, 21, 22, 23, 24, 26, 27, 29, 30} : Finset ℕ)) ∨
      (p % 4 = 3 ∧
        p % 31 ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28} : Finset ℕ))) →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p

/-- A prime above `700` is not divisible by a smaller number `r ≥ 2`. -/
theorem mod_ne_zero {p r : ℕ} (hp : p.Prime) (hlt : r < p) (hr : 2 ≤ r) : p % r ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega

/-- Modulo `7`: outside the residue pattern of `H2` lies the complementary pattern. -/
theorem split7 : ∀ a : Fin 7, ∀ b : Fin 4, a.val ≠ 0 → (b.val = 1 ∨ b.val = 3) →
    ¬ ((b.val = 1 ∧ a.val ∈ ({1, 2, 4} : Finset ℕ)) ∨
      (b.val = 3 ∧ a.val ∈ ({3, 5, 6} : Finset ℕ))) →
    ((b.val = 1 ∧ a.val ∈ ({3, 5, 6} : Finset ℕ)) ∨
      (b.val = 3 ∧ a.val ∈ ({1, 2, 4} : Finset ℕ))) := by
  decide

/-- Modulo `31`: outside the residue pattern of `H3` lies the complementary pattern. -/
theorem split31 : ∀ a : Fin 31, ∀ b : Fin 4, a.val ≠ 0 → (b.val = 1 ∨ b.val = 3) →
    ¬ ((b.val = 1 ∧
        a.val ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28} : Finset ℕ)) ∨
      (b.val = 3 ∧
        a.val ∈ ({3, 6, 11, 12, 13, 15, 17, 21, 22, 23, 24, 26, 27, 29, 30} : Finset ℕ))) →
    ((b.val = 1 ∧
        a.val ∈ ({3, 6, 11, 12, 13, 15, 17, 21, 22, 23, 24, 26, 27, 29, 30} : Finset ℕ)) ∨
      (b.val = 3 ∧
        a.val ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28} : Finset ℕ))) := by
  decide

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a235709_R1.H2 := by
  intro h1 h2 h3 h4 p hlarge hp _
  have m2 := mod_ne_zero hp (r := 2) (by omega) (by omega)
  have m3 := mod_ne_zero hp (r := 3) (by omega) (by omega)
  have m7 := mod_ne_zero hp (r := 7) (by omega) (by omega)
  have m31 := mod_ne_zero hp (r := 31) (by omega) (by omega)
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  by_cases c3 : p % 12 = 1 ∨ p % 12 = 11
  · exact h1 p hlarge hp c3
  by_cases c7 : (p % 4 = 1 ∧ p % 7 ∈ ({1, 2, 4} : Finset ℕ)) ∨
      (p % 4 = 3 ∧ p % 7 ∈ ({3, 5, 6} : Finset ℕ))
  · exact h2 p hlarge hp c7
  by_cases c31 : (p % 4 = 1 ∧
        p % 31 ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28} : Finset ℕ)) ∨
      (p % 4 = 3 ∧
        p % 31 ∈ ({3, 6, 11, 12, 13, 15, 17, 21, 22, 23, 24, 26, 27, 29, 30} : Finset ℕ))
  · exact h3 p hlarge hp c31
  exact h4 p hlarge hp (by omega)
    (split7 ⟨p % 7, Nat.mod_lt _ (by omega)⟩ ⟨p % 4, Nat.mod_lt _ (by omega)⟩ m7 hmod4 c7)
    (split31 ⟨p % 31, Nat.mod_lt _ (by omega)⟩ ⟨p % 4, Nat.mod_lt _ (by omega)⟩ m31 hmod4 c31)

end OMA.R_oeis_a235709_R1_H2_R1
