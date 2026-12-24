import OMAReductions.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Further bounds on the finite polygon search

The first step covers fifteen small sizes. The next two cover the
remaining forty-nine sizes at the upper end of the range.
-/

namespace OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

open OMA.S_oeis_a288247

def H1 : Prop :=
  ∀ n : ℕ, 41 < n → n ≤ 58 → n ≠ 48 → n ≠ 56 → ∃ x y : Equiv.Perm (Fin n),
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
  ∀ n : ℕ, 467 ≤ n → n ≤ 516 → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
    ¬ ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n)) →
    ¬ ((n%12=4 ∧ 604≤n) ∨ (n%12=5 ∧ 605≤n)) → ¬ ((n%12=10 ∧ 526≤n) ∨ (n%12=11 ∧ 575≤n)) →
    ¬ ((n%12=6 ∧ 534≤n) ∨ (n%12=0 ∧ 564≤n)) → ∃ x y : Equiv.Perm (Fin n),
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
  ∀ n : ℕ, 517 ≤ n → n ≤ 593 → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
    ¬ ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n)) →
    ¬ ((n%12=4 ∧ 604≤n) ∨ (n%12=5 ∧ 605≤n)) → ¬ ((n%12=10 ∧ 526≤n) ∨ (n%12=11 ∧ 575≤n)) →
    ¬ ((n%12=6 ∧ 534≤n) ∨ (n%12=0 ∧ 564≤n)) → ∃ x y : Equiv.Perm (Fin n),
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

def H4 : Prop :=
  ∀ n : ℕ, 41 < n → n ≤ 466 → (n = 48 ∨ n = 56 ∨ 59 ≤ n) → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
    ¬ ((n%12=1 ∧ 265≤n) ∨ (n%12=7 ∧ 367≤n)) →
    ¬ ((n%12=4 ∧ 604≤n) ∨ (n%12=5 ∧ 605≤n)) → ¬ ((n%12=10 ∧ 526≤n) ∨ (n%12=11 ∧ 575≤n)) →
    ¬ ((n%12=6 ∧ 534≤n) ∨ (n%12=0 ∧ 564≤n)) → ∃ x y : Equiv.Perm (Fin n),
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro small lo hi rest n hn h a b c d e f
  by_cases high : 517 ≤ n
  · exact hi n high h a b c d e f
  by_cases mid : 467 ≤ n
  · exact lo n mid (by omega) a b c d e f
  by_cases low : n = 48 ∨ n = 56 ∨ 59 ≤ n
  · exact rest n hn (by omega) low a b c d e f
  exact small n hn (by omega) (by omega) (by omega)

end OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
