import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H4.R1.H2.R1 of step BealConjecture.beal_conjecture.R1.H2.R1.H4.R1.H2
-- Credit: @ryoiwata

/-!
# The signature `(3, 5, 4)` split off as the generalized Fermat equation `x³ + y⁴ = z⁵`

The step asks that `A ^ p + B ^ q = C ^ 4` have no positive coprime solution for odd primes
`2 < p ≤ q` (with a mod-8 filter). Its one case with `{p, q, 4} = {3, 4, 5}` is `(p, q) = (3, 5)`:
`A ^ 3 + B ^ 5 = C ^ 4` is `(-A) ^ 3 + C ^ 4 = B ^ 5`, a coprime solution of `x³ + y⁴ = z⁵`.

* `H1`: `a ^ 3 + b ^ 4 = c ^ 5` has no solution in pairwise coprime nonzero integers. This is the
  theorem of S. Siksek and M. Stoll, *Partial descent on hyperelliptic curves and the generalized
  Fermat equation x³ + y⁴ + z⁵ = 0*, Bull. London Math. Soc. 44 (2012) 151–166 (their equation is
  this one with `c` replaced by `-c`).
* `H2`: the step with the case `(p, q) = (3, 5)` removed, otherwise unchanged.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1

/-- `x³ + y⁴ = z⁵` has no solution in pairwise coprime nonzero integers (Siksek–Stoll). -/
def H1 : Prop :=
  ∀ a b c : ℤ, IsCoprime a b → IsCoprime a c → IsCoprime b c → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a ^ 3 + b ^ 4 ≠ c ^ 5

/-- The step `A ^ p + B ^ q ≠ C ^ 4` for every pair of odd primes `2 < p ≤ q` except `(3, 5)`. -/
def H2 : Prop :=
  ∀ {A B C p q : ℕ}, 0 < A → 0 < B → 0 < C → A.Coprime B →
    2 < p → p.Prime → 2 < q → q.Prime → p ≤ q → ¬ (p = 3 ∧ q = 5) →
    ((2 ∣ C ∧ 8 ∣ A + B) ∨ (2 ∣ A ∧ B % 8 = 1) ∨ (2 ∣ B ∧ A % 8 = 1)) →
    A ^ p + B ^ q ≠ C ^ 4

/-- A solution of `A ^ 3 + B ^ 5 = C ^ 4` with `A` and `B` coprime is pairwise coprime. -/
theorem coprime_of_eq {A B C : ℕ} (hAB : A.Coprime B) (heq : A ^ 3 + B ^ 5 = C ^ 4) :
    A.Coprime C ∧ B.Coprime C := by
  constructor
  · refine Nat.coprime_of_dvd fun l hl h1 h2 => ?_
    have hB : l ∣ B ^ 5 := (Nat.dvd_add_right (dvd_pow h1 (by norm_num))).mp
      (heq ▸ dvd_pow h2 (by norm_num))
    exact hl.not_dvd_one (hAB ▸ Nat.dvd_gcd h1 (hl.dvd_of_dvd_pow hB))
  · refine Nat.coprime_of_dvd fun l hl h1 h2 => ?_
    have hA : l ∣ A ^ 3 := (Nat.dvd_add_left (dvd_pow h1 (by norm_num))).mp
      (heq ▸ dvd_pow h2 (by norm_num))
    exact hl.not_dvd_one (hAB ▸ Nat.dvd_gcd (hl.dvd_of_dvd_pow hA) h1)

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 A B C p q hA hB hC hAB hp hpp hq hqp hpq hmod heq
  by_cases h35 : p = 3 ∧ q = 5
  · obtain ⟨rfl, rfl⟩ := h35
    obtain ⟨hAC, hBC⟩ := coprime_of_eq hAB heq
    refine h1 (-(A : ℤ)) (C : ℤ) (B : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (Nat.isCoprime_iff_coprime.mpr hAC).neg_left
    · exact (Nat.isCoprime_iff_coprime.mpr hAB).neg_left
    · exact (Nat.isCoprime_iff_coprime.mpr hBC).symm
    · exact neg_ne_zero.mpr (by exact_mod_cast hA.ne')
    · exact_mod_cast hC.ne'
    · exact_mod_cast hB.ne'
    · have h : (A : ℤ) ^ 3 + (B : ℤ) ^ 5 = (C : ℤ) ^ 4 := by exact_mod_cast heq
      linear_combination -h
  · exact h2 hA hB hC hAB hp hpp hq hqp hpq h35 hmod heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1
