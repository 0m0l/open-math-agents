import OMAReductions.R_oeis_a326406_R1
import Mathlib

/-
  Threshold split for H2 of oeis-a326406.R1 at N = 1000.
  For N ≤ 1000, n = 1482 (antidiagonal 53, row 50, col 3) has 4 adjacent primes, witnessing H1.
  The leftover is the same statement for N > 1000.
-/

namespace OMA.R_oeis_a326406_R1_H2_R1

open OMA.S_oeis_a326406

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 1000 → ∃ n > N, 4 ≤ OMA.S_oeis_a326406.a n

def H2 : Prop :=
  ∀ N : ℕ, 1000 < N → ∃ n > N, 4 ≤ OMA.S_oeis_a326406.a n

theorem H1_holds : H1 := by
  intro N hN
  refine ⟨1482, by omega, ?_⟩
  have hdiag : diag 1482 = 53 := by
    unfold diag
    rw [Nat.findGreatest_eq_iff]
    refine ⟨by omega, by decide, ?_⟩
    intro m hm1 hm2
    have : 54 * 55 / 2 ≤ m * (m + 1) / 2 := Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    omega
  have hpos : pos 1482 = 50 := by simp [pos, hdiag]
  have hrow : row 1482 = 50 := by simp [row, hdiag, hpos]
  have hcol : col 1482 = 3 := by simp [col, hdiag, hrow]
  unfold OMA.S_oeis_a326406.a
  rw [if_neg (by norm_num), hrow, hcol]
  have hsub : ({(49, 4), (50, 2), (51, 2), (51, 3)} : Finset (ℕ × ℕ)) ⊆
      (Finset.Icc (50 - 1) (50 + 1) ×ˢ Finset.Icc (3 - 1) (3 + 1)).filter
        (fun p => p ≠ (50, 3) ∧ (val p.1 p.2).Prime) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, by decide, ?_⟩ <;>
      (dsimp [val]; norm_num)
  have hcard : ({(49, 4), (50, 2), (51, 2), (51, 3)} : Finset (ℕ × ℕ)).card = 4 := by decide
  have hle : 4 ≤ ((Finset.Icc (50 - 1) (50 + 1) ×ˢ Finset.Icc (3 - 1) (3 + 1)).filter
      (fun p => p ≠ (50, 3) ∧ (val p.1 p.2).Prime)).card := by
    linarith [Finset.card_le_card hsub]
  exact_mod_cast hle

theorem main : H1 → H2 → OMA.R_oeis_a326406_R1.H2 := by
  intro h1 h2 N
  rcases Nat.lt_or_ge 1000 N with h | h
  · exact h2 N h
  · exact h1 N h

end OMA.R_oeis_a326406_R1_H2_R1
