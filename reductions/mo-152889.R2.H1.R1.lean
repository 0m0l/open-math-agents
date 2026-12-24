import OMAReductions.R_mo_152889_R2

/-!
# Two-prime transfers for the first pair of Jagy forms

The reduction by @Oceanswave leaves two kinds of values. We consider the
odd values congruent to one modulo three. The first step below, proved
separately, handles 207 of the 455 residue classes modulo 5*7*13, without
needing either the parity or the modulo-three condition.

The first family uses the primes 7 and 13. After the direct transfers from
one prime at a time there are four possible linear congruences at 7 and
five at 13. All but two of the twenty combinations give a transfer. The
two exceptions have different coordinates at both primes. Unless 91 divides
the value, one of the primes gives two choices and we can avoid the exceptions.

The second family uses 5 and 13. There are two choices of linear congruence
at each prime. Every resulting two by two array contains a transfer.
For 5 and 7 one exceptional array remains. The two planes at five
allow a rotation and its inverse, so a divisibility descent applies
as in PR 270365 for the other congruence class modulo three.
-/

namespace OMA.R_mo_152889_R2_H1_R1
open OMA.S_mo_152889

/-- Equivalence in the three families covered by pairs of primes. -/
def H1 : Prop :=
  ∀ n : ℤ, (((n % 7 = 0 ∨ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) ∧
       (n % 13 = 0 ∨ n % 13 = 2 ∨ n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 7 ∨
         n % 13 = 8 ∨ n % 13 = 11) ∧ ¬ 91 ∣ n) ∨
     ((n % 5 = 2 ∨ n % 5 = 3) ∧
       (n % 13 = 2 ∨ n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 7 ∨
         n % 13 = 8 ∨ n % 13 = 11)) ∨
     ((n % 5 = 2 ∨ n % 5 = 3) ∧ (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6))) →
    (n ∈ Rep Q₁ ↔ n ∈ Rep Q₂)

/-- The remaining odd classes congruent to one modulo three. -/
def H2 : Prop :=
  ∀ n : ℤ, Odd n → n % 3 = 1 →
    ¬ (((n % 7 = 0 ∨ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) ∧
       (n % 13 = 0 ∨ n % 13 = 2 ∨ n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 7 ∨
         n % 13 = 8 ∨ n % 13 = 11) ∧ ¬ 91 ∣ n) ∨
     ((n % 5 = 2 ∨ n % 5 = 3) ∧
       (n % 13 = 2 ∨ n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 7 ∨
         n % 13 = 8 ∨ n % 13 = 11)) ∨
     ((n % 5 = 2 ∨ n % 5 = 3) ∧ (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6))) →
    (n ∈ Rep Q₁ ↔ n ∈ Rep Q₂)

theorem main : H1 → H2 → OMA.R_mo_152889_R2.H1 := by
  intro small rest n hn h3
  by_cases covered : ((n % 7 = 0 ∨ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) ∧
       (n % 13 = 0 ∨ n % 13 = 2 ∨ n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 7 ∨
         n % 13 = 8 ∨ n % 13 = 11) ∧ ¬ 91 ∣ n) ∨
     ((n % 5 = 2 ∨ n % 5 = 3) ∧
       (n % 13 = 2 ∨ n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 7 ∨
         n % 13 = 8 ∨ n % 13 = 11)) ∨
     ((n % 5 = 2 ∨ n % 5 = 3) ∧ (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6))
  · exact small n covered
  exact rest n hn h3 covered

end OMA.R_mo_152889_R2_H1_R1
