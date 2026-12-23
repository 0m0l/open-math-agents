import OMAReductions.R_oeis_a288247_R1_H2_R1
import Mathlib

/-!
# Four arithmetic progressions of minimum-area permutation polygons

The first two cases cover all sufficiently large n congruent to 2 or 3
modulo 6. We retain the individual thresholds for the four progressions.
The last case asks for the remaining sizes with the same integer edge tests.
-/

namespace OMA.R_oeis_a288247_R1_H2_R1_H2_R1

open OMA.S_oeis_a288247

def H1 : Prop :=
  ∀ n : ℕ, ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ∃ x y : Equiv.Perm (Fin n),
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
  ∀ n : ℕ, ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) → ∃ x y : Equiv.Perm (Fin n),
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

def H3 : Prop :=
  ∀ n : ℕ, 41 < n → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) → ∃ x y : Equiv.Perm (Fin n),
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

theorem main : H1 → H2 → H3 → OMA.R_oeis_a288247_R1_H2_R1.H2 := by
  intro even odd rest n hn
  by_cases a : ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n))
  · exact even n a
  by_cases b : ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n))
  · exact odd n b
  exact rest n hn a b

end OMA.R_oeis_a288247_R1_H2_R1_H2_R1
