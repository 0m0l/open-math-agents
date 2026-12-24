import OMAReductions.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
# Further reduction of the finite polygon search

Three groups of explicit examples leave a short interval and a list
of exceptional sizes. The final group skips the sizes covered by the
earlier progression starting at 265.
-/

namespace OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1

open OMA.S_oeis_a288247

def H1 : Prop :=
  ∀ n : ℕ, 106 ≤ n → n ≤ 202 → ¬ (n = 107 ∨ n = 108 ∨ n = 110 ∨ n = 111 ∨ n = 113 ∨ n = 114 ∨ n = 116) → ∃ x y : Equiv.Perm (Fin n),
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
  ∀ n : ℕ, 203 ≤ n → n ≤ 263 → ¬ (False) → ∃ x y : Equiv.Perm (Fin n),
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
  ∀ n : ℕ, 264 ≤ n → n ≤ 321 → ¬ (n = 272 ∨ n = 282 ∨ n = 296 ∨ n = 302 ∨ n = 314) → ¬ (n%12=1 ∧ 265≤n) → ∃ x y : Equiv.Perm (Fin n),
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
  ∀ n : ℕ, (n = 48 ∨ n = 56 ∨ (59 ≤ n ∧ n ≤ 105) ∨ n = 107 ∨ n = 108 ∨ n = 110 ∨ n = 111 ∨ n = 113 ∨ n = 114 ∨ n = 116 ∨ n = 272 ∨ n = 282 ∨ n = 296 ∨ n = 302 ∨ n = 314) → ∃ x y : Equiv.Perm (Fin n),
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

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro lo mid hi rest n _ h small _ _ c _ _ _
  by_cases upper : 264 ≤ n
  · by_cases bad : n = 272 ∨ n = 282 ∨ n = 296 ∨ n = 302 ∨ n = 314
    · rcases bad with rfl | rfl | rfl | rfl | rfl <;> apply rest <;> decide
    exact hi n upper h bad (fun u => c (Or.inl u))
  have top : n ≤ 263 := Nat.le_of_lt_succ (Nat.lt_of_not_ge upper)
  by_cases medium : 203 ≤ n
  · exact mid n medium top (fun h => h)
  have bound : n ≤ 202 := Nat.le_of_lt_succ (Nat.lt_of_not_ge medium)
  by_cases lower : 106 ≤ n
  · by_cases bad : n = 107 ∨ n = 108 ∨ n = 110 ∨ n = 111 ∨ n = 113 ∨ n = 114 ∨ n = 116
    · rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply rest <;> decide
    exact lo n lower bound bad
  apply rest
  rcases small with h48 | h56 | h59
  · exact Or.inl h48
  · exact Or.inr (Or.inl h56)
  · exact Or.inr (Or.inr (Or.inl ⟨h59,Nat.le_of_lt_succ (Nat.lt_of_not_ge lower)⟩))

end OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1
