import OMAReductions.R_oeis_a272336_R1
import Mathlib

-- Reduction oeis-a272336.R1.H2.R1 of step oeis-a272336.R1.H2
-- Credit: @EN1AK

/-!
# Reduction to squarefree kernels

A representation of `n` scales to one of `s ^ 2 * n`: scale all four
variables by `s`.  The expression `x ^ 4 + y ^ 3 * z` is then multiplied by
`s ^ 4`, so its squareness is preserved.  Since every integer is a square
multiple of a squarefree integer, it suffices to treat squarefree kernels.
The two steps separate the finitely many kernels at most `100` from the
unbounded case.
-/

namespace OMA.R_oeis_a272336_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, n % 8 = 7 → Squarefree n → 100 < n →
  ∃ x y z w : ℕ, 0 < z ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare (x ^ 4 + y ^ 3 * z)

def H2 : Prop := ∀ n : ℕ, n % 8 = 7 → Squarefree n → n ≤ 100 →
  ∃ x y z w : ℕ, 0 < z ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare (x ^ 4 + y ^ 3 * z)

lemma scale (s n : ℕ) (hs : 0 < s)
    (h : ∃ x y z w : ℕ, 0 < z ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (x ^ 4 + y ^ 3 * z)) :
    ∃ x y z w : ℕ, 0 < z ∧ s ^ 2 * n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (x ^ 4 + y ^ 3 * z) := by
  obtain ⟨x, y, z, w, hz, hn, t, ht⟩ := h
  refine ⟨s * x, s * y, s * z, s * w, Nat.mul_pos hs hz, ?_, s ^ 2 * t, ?_⟩
  · rw [hn]
    ring
  · calc
      (s * x) ^ 4 + (s * y) ^ 3 * (s * z) = s ^ 4 * (x ^ 4 + y ^ 3 * z) := by ring
      _ = s ^ 4 * (t * t) := by rw [ht]
      _ = s ^ 2 * t * (s ^ 2 * t) := by ring

theorem main : H1 → H2 → OMA.R_oeis_a272336_R1.H2 := by
  intro hlarge hsmall m hm
  obtain ⟨n, s, hdecomp, hsquarefree⟩ := Nat.sq_mul_squarefree m
  have hmpos : 0 < m := by omega
  have hspos : 0 < s := by
    by_contra hs
    have hs0 : s = 0 := by omega
    subst s
    simp at hdecomp
    omega
  have hsodd : s % 2 = 1 := by
    by_cases hs : s % 2 = 0
    · have hmeven : m % 2 = 0 := by
        rw [← hdecomp, Nat.mul_mod, Nat.pow_mod, hs]
        simp
      omega
    · omega
  have hssq : s ^ 2 % 8 = 1 := by
    have hs8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rcases hs8 with hs | hs | hs | hs <;> simp [Nat.pow_mod, hs]
  have hnmod : n % 8 = 7 := by
    have hprod : (s ^ 2 * n) % 8 = n % 8 := by
      rw [Nat.mul_mod, hssq]
      simp
    rw [← hprod, hdecomp]
    exact hm
  have hrep : ∃ x y z w : ℕ, 0 < z ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (x ^ 4 + y ^ 3 * z) := by
    by_cases hn : n ≤ 100
    · exact hsmall n hnmod hsquarefree hn
    · exact hlarge n hnmod hsquarefree (by omega)
  have hscaled := scale s n hspos hrep
  rwa [hdecomp] at hscaled

end OMA.R_oeis_a272336_R1_H2_R1
