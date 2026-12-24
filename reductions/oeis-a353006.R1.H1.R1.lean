import OMAReductions.R_oeis_a353006_R1
import Mathlib

/-
  Threshold split for H1 of oeis-a353006.R1 at N = 20.
  For N ≤ 20, n = 21 gives a(21) = 11 and a(22) = 27, equal mod 2.
  The leftover is the same statement for N > 20.
-/

namespace OMA.R_oeis_a353006_R1_H1_R1

open OMA.S_oeis_a353006

private lemma next_eq (l : List ℕ) (v : ℕ) (h0 : l ≠ []) (h1 : l ≠ [1])
    (hv : 0 < v ∧ v ∉ l ∧ 1 < Nat.gcd v ((l.getLastD 0 + l.dropLast.getLastD 0) * Nat.dist (l.getLastD 0) (l.dropLast.getLastD 0)))
    (hmin : ∀ m < v, ¬ (0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m ((l.getLastD 0 + l.dropLast.getLastD 0) * Nat.dist (l.getLastD 0) (l.dropLast.getLastD 0)))) :
    next l = v := by
  unfold next
  rw [if_neg h0, if_neg h1]
  exact le_antisymm (Nat.sInf_le hv)
    (le_csInf ⟨v, hv⟩ (fun m hm => by by_contra h; exact hmin m (by omega) hm))

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 20 → ∃ n ≥ N, a (n+1)%2=a n%2

def H2 : Prop :=
  ∀ N : ℕ, 20 < N → ∃ n ≥ N, a (n+1)%2=a n%2

theorem H1_holds : H1 := by
  intro N hN
  refine ⟨21, by omega, ?_⟩
  have hp0 : pre 0 = [] := rfl
  have hp1 : pre 1 = [1] := by simp [pre, next]
  have hp2 : pre 2 = [1, 2] := by simp [pre, next]
  have hn2 : next [1, 2] = 3 := next_eq [1, 2] 3 (by decide) (by decide) (by decide) (by decide)
  have hp3 : pre 3 = [1, 2, 3] := by rw [pre, hp2, hn2]; rfl
  have hn3 : next [1, 2, 3] = 5 := next_eq [1, 2, 3] 5 (by decide) (by decide) (by decide) (by decide)
  have hp4 : pre 4 = [1, 2, 3, 5] := by rw [pre, hp3, hn3]; rfl
  have hn4 : next [1, 2, 3, 5] = 4 := next_eq [1, 2, 3, 5] 4 (by decide) (by decide) (by decide) (by decide)
  have hp5 : pre 5 = [1, 2, 3, 5, 4] := by rw [pre, hp4, hn4]; rfl
  have hn5 : next [1, 2, 3, 5, 4] = 6 := next_eq [1, 2, 3, 5, 4] 6 (by decide) (by decide) (by decide) (by decide)
  have hp6 : pre 6 = [1, 2, 3, 5, 4, 6] := by rw [pre, hp5, hn5]; rfl
  have hn6 : next [1, 2, 3, 5, 4, 6] = 8 := next_eq [1, 2, 3, 5, 4, 6] 8 (by decide) (by decide) (by decide) (by decide)
  have hp7 : pre 7 = [1, 2, 3, 5, 4, 6, 8] := by rw [pre, hp6, hn6]; rfl
  have hn7 : next [1, 2, 3, 5, 4, 6, 8] = 7 := next_eq [1, 2, 3, 5, 4, 6, 8] 7 (by decide) (by decide) (by decide) (by decide)
  have hp8 : pre 8 = [1, 2, 3, 5, 4, 6, 8, 7] := by rw [pre, hp7, hn7]; rfl
  have hn8 : next [1, 2, 3, 5, 4, 6, 8, 7] = 9 := next_eq [1, 2, 3, 5, 4, 6, 8, 7] 9 (by decide) (by decide) (by decide) (by decide)
  have hp9 : pre 9 = [1, 2, 3, 5, 4, 6, 8, 7, 9] := by rw [pre, hp8, hn8]; rfl
  have hn9 : next [1, 2, 3, 5, 4, 6, 8, 7, 9] = 10 := next_eq [1, 2, 3, 5, 4, 6, 8, 7, 9] 10 (by decide) (by decide) (by decide) (by decide)
  have hp10 : pre 10 = [1, 2, 3, 5, 4, 6, 8, 7, 9, 10] := by rw [pre, hp9, hn9]; rfl
  have hn10 : next [1, 2, 3, 5, 4, 6, 8, 7, 9, 10] = 19 := next_eq [1, 2, 3, 5, 4, 6, 8, 7, 9, 10] 19 (by decide) (by decide) (by decide) (by decide)
  have hp11 : pre 11 = [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19] := by rw [pre, hp10, hn10]; rfl
  have hn11 : next [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19] = 12 := next_eq [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19] 12 (by decide) (by decide) (by decide) (by decide)
  have hp12 : pre 12 = [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12] := by rw [pre, hp11, hn11]; rfl
  have hn12 : next [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12] = 14 := next_eq [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12] 14 (by decide) (by decide) (by decide) (by decide)
  have hp13 : pre 13 = [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14] := by rw [pre, hp12, hn12]; rfl
  have hn13 : next [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14] = 13 := next_eq [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14] 13 (by decide) (by decide) (by decide) (by decide)
  have hp14 : pre 14 = [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13] := by rw [pre, hp13, hn13]; rfl
  have hn14 : next [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13] = 15 := next_eq [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13] 15 (by decide) (by decide) (by decide) (by decide)
  have hp15 : pre 15 = [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15] := by rw [pre, hp14, hn14]; rfl
  have hn15 : next [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15] = 16 := next_eq [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15] 16 (by decide) (by decide) (by decide) (by decide)
  have hp16 : pre 16 = [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16] := by rw [pre, hp15, hn15]; rfl
  have hn16 : next [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16] = 31 := next_eq [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16] 31 (by decide) (by decide) (by decide) (by decide)
  have hp17 : pre 17 = [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31] := by rw [pre, hp16, hn16]; rfl
  have hn17 : next [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31] = 18 := next_eq [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31] 18 (by decide) (by decide) (by decide) (by decide)
  have hp18 : pre 18 = [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31, 18] := by rw [pre, hp17, hn17]; rfl
  have hn18 : next [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31, 18] = 21 := next_eq [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31, 18] 21 (by decide) (by decide) (by decide) (by decide)
  have hp19 : pre 19 = [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31, 18, 21] := by rw [pre, hp18, hn18]; rfl
  have hn19 : next [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31, 18, 21] = 24 := next_eq [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31, 18, 21] 24 (by decide) (by decide) (by decide) (by decide)
  have hp20 : pre 20 = [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31, 18, 21, 24] := by rw [pre, hp19, hn19]; rfl
  have hn20 : next [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31, 18, 21, 24] = 20 := next_eq [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31, 18, 21, 24] 20 (by decide) (by decide) (by decide) (by decide)
  have hp21 : pre 21 = [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31, 18, 21, 24, 20] := by rw [pre, hp20, hn20]; rfl
  have hn21 : next [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31, 18, 21, 24, 20] = 11 := next_eq [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31, 18, 21, 24, 20] 11 (by decide) (by decide) (by decide) (by decide)
  have hp22 : pre 22 = [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31, 18, 21, 24, 20, 11] := by rw [pre, hp21, hn21]; rfl
  have hn22 : next [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31, 18, 21, 24, 20, 11] = 27 := next_eq [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31, 18, 21, 24, 20, 11] 27 (by decide) (by decide) (by decide) (by decide)
  have hp23 : pre 23 = [1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 12, 14, 13, 15, 16, 31, 18, 21, 24, 20, 11, 27] := by rw [pre, hp22, hn22]; rfl
  have ha1 : a 21 = 11 := by rw [a, hp21, hn21]
  have ha2 : a (21 + 1) = 27 := by rw [a, hp22, hn22]
  rw [ha1, ha2]

theorem main : H1 → H2 → OMA.R_oeis_a353006_R1.H1 := by
  intro h1 h2 N
  rcases Nat.lt_or_ge 20 N with h | h
  · exact h2 N h
  · exact h1 N h

end OMA.R_oeis_a353006_R1_H1_R1
