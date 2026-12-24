import OMAReductions.R_oeis_a288247_R1
import Mathlib

/-!
# Attainment through forty-one vertices

The first step uses explicit lattice polygons and the integer test of
@Deldor14. The second step retains the remaining infinite family.
-/

namespace OMA.R_oeis_a288247_R1_H2_R1

open OMA.S_oeis_a288247

def H1 : Prop :=
  ∀ n : ℕ, 21 ≤ n → n ≤ 41 → ∃ x y : Equiv.Perm (Fin n),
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
  ∀ n : ℕ, 41 < n → ∃ x y : Equiv.Perm (Fin n),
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

theorem main : H1 → H2 → OMA.R_oeis_a288247_R1.H2 := by
  intro small large n hn
  by_cases h : n ≤ 41
  · exact small n hn h
  exact large n (lt_of_not_ge h)

end OMA.R_oeis_a288247_R1_H2_R1
