import OMAReductions.R_oeis_a288247_R1_H2_R1_H2_R1
import Mathlib

/-!
# Two more families of minimum-area permutation polygons

A different treatment of the last horizontal edge gives two additional
progressions. Together with the preceding step this covers the residue
classes 1, 2 and 3 modulo 6 above 482.
-/

namespace OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1

open OMA.S_oeis_a288247

def H1 : Prop :=
  ∀ n : ℕ, ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H2 : Prop :=
  ∀ n : ℕ, 41 < n → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
    ¬ ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n)) → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

theorem main : H1 → H2 → OMA.R_oeis_a288247_R1_H2_R1_H2_R1.H3 := by
  intro one rest n hn a b
  by_cases c : ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n))
  · exact one n c
  exact rest n hn a b c

end OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1
