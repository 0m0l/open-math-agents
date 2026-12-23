import OMAReductions.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Reduction to finitely many polygon sizes

Three pairs of arithmetic progressions cover all remaining sufficiently
large sizes. The fourth case is finite and keeps the individual cutoffs
of all twelve progressions.
-/

namespace OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1

open OMA.S_oeis_a288247

def H1 : Prop :=
  ∀ n : ℕ, ((n%12=4 ∧ 604≤n) ∨ (n%12=5 ∧ 605≤n)) → ∃ x y : Equiv.Perm (Fin n),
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
  ∀ n : ℕ, ((n%12=10 ∧ 526≤n) ∨ (n%12=11 ∧ 575≤n)) → ∃ x y : Equiv.Perm (Fin n),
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
  ∀ n : ℕ, ((n%12=6 ∧ 534≤n) ∨ (n%12=0 ∧ 564≤n)) → ∃ x y : Equiv.Perm (Fin n),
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
  ∀ n : ℕ, 41 < n → n ≤ 593 → ¬ ((n%12=2 ∧ 326≤n) ∨ (n%12=8 ∧ 452≤n)) → ¬ ((n%12=9 ∧ 429≤n) ∨ (n%12=3 ∧ 483≤n)) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro hfirst hsecond hthird rest n hn a b c
  by_cases d : ((n%12=4 ∧ 604≤n) ∨ (n%12=5 ∧ 605≤n))
  · exact hfirst n d
  by_cases e : ((n%12=10 ∧ 526≤n) ∨ (n%12=11 ∧ 575≤n))
  · exact hsecond n e
  by_cases f : ((n%12=6 ∧ 534≤n) ∨ (n%12=0 ∧ 564≤n))
  · exact hthird n f
  have small : n ≤ 593 := by
    have r : n%12 < 12 := Nat.mod_lt _ (by decide)
    omega
  exact rest n hn small a b c d e f

end OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1
