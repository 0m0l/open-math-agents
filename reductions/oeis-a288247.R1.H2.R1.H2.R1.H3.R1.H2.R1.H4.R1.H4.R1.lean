import OMAReductions.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-!
# Reduction to sizes at most 321

The three upper ranges are sized to give comparable costs in the kernel.
Each retains all six exclusions from the infinite constructions.
-/

namespace OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1

open OMA.S_oeis_a288247

def H1 : Prop :=
  ∀ n : ℕ, 322 ≤ n → n ≤ 377 → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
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

def H2 : Prop :=
  ∀ n : ℕ, 378 ≤ n → n ≤ 421 → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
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
  ∀ n : ℕ, 422 ≤ n → n ≤ 466 → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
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
  ∀ n : ℕ, 41 < n → n ≤ 321 → (n = 48 ∨ n = 56 ∨ 59 ≤ n) → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro lo mid hi rest n hn h small a b c d e f
  by_cases high : 422 ≤ n
  · exact hi n high h a b c d e f
  by_cases medium : 378 ≤ n
  · exact mid n medium (by omega) a b c d e f
  by_cases low : 322 ≤ n
  · exact lo n low (by omega) a b c d e f
  exact rest n hn (by omega) small a b c d e f

end OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
