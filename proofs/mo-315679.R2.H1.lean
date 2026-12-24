import OMAReductions.R_mo_315679_R2
import Mathlib.Tactic

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_315679 (PrimeProductsMinusTwo)

private def smallPrime : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 13
  | 6 => 17
  | 7 => 19
  | 8 => 23
  | 9 => 29
  | 10 => 31
  | _ => 0

private theorem nth_eq_smallPrime (i : ℕ) (hi : i < 11) :
    Nat.nth Nat.Prime i = smallPrime i := by
  interval_cases i
  · exact Nat.nth_count (p := Nat.Prime) (n := 2) (by decide)
  · exact Nat.nth_count (p := Nat.Prime) (n := 3) (by decide)
  · exact Nat.nth_count (p := Nat.Prime) (n := 5) (by decide)
  · exact Nat.nth_count (p := Nat.Prime) (n := 7) (by decide)
  · exact Nat.nth_count (p := Nat.Prime) (n := 11) (by decide)
  · exact Nat.nth_count (p := Nat.Prime) (n := 13) (by decide)
  · exact Nat.nth_count (p := Nat.Prime) (n := 17) (by decide)
  · exact Nat.nth_count (p := Nat.Prime) (n := 19) (by decide)
  · exact Nat.nth_count (p := Nat.Prime) (n := 23) (by decide)
  · exact Nat.nth_count (p := Nat.Prime) (n := 29) (by decide)
  · exact Nat.nth_count (p := Nat.Prime) (n := 31) (by decide)

private theorem verifyProducts {n : ℕ} {σ : Equiv.Perm (Fin n)} (hn : n ≤ 11)
    (h : ∀ i : Fin n, Nat.Prime (smallPrime i * smallPrime (σ i) - 2)) :
    PrimeProductsMinusTwo σ := by
  intro i
  rw [nth_eq_smallPrime _ (i.isLt.trans_le hn),
    nth_eq_smallPrime _ ((σ i).isLt.trans_le hn)]
  exact h i

private abbrev sw {n : ℕ} (a b : Fin n) : Equiv.Perm (Fin n) := Equiv.swap a b

set_option maxRecDepth 2048 in
theorem OMA.solution : OMA.R_mo_315679_R2.H1 := by
  constructor
  · intro n hn hn11
    interval_cases n
    · refine ⟨1, map_one _, verifyProducts (by decide) (by decide)⟩
    · refine ⟨1, map_one _, verifyProducts (by decide) (by decide)⟩
    · refine ⟨1, map_one _, verifyProducts (by decide) (by decide)⟩
    · refine ⟨1, map_one _, verifyProducts (by decide) (by decide)⟩
    · refine ⟨sw 1 2 * sw 1 4, ?_, verifyProducts (by decide) (by decide)⟩
      simp only [map_mul, Equiv.Perm.sign_swap'] <;> decide
    · refine ⟨sw 2 4 * sw 3 5, ?_, verifyProducts (by decide) (by decide)⟩
      simp only [map_mul, Equiv.Perm.sign_swap'] <;> decide
    · refine ⟨sw 1 4 * sw 2 6, ?_, verifyProducts (by decide) (by decide)⟩
      simp only [map_mul, Equiv.Perm.sign_swap'] <;> decide
    · refine ⟨sw 1 4 * sw 2 6, ?_, verifyProducts (by decide) (by decide)⟩
      simp only [map_mul, Equiv.Perm.sign_swap'] <;> decide
    · refine ⟨sw 2 4 * sw 6 8, ?_, verifyProducts (by decide) (by decide)⟩
      simp only [map_mul, Equiv.Perm.sign_swap'] <;> decide
    · refine ⟨sw 4 8 * sw 6 9, ?_, verifyProducts (by decide) (by decide)⟩
      simp only [map_mul, Equiv.Perm.sign_swap'] <;> decide
    · refine ⟨sw 4 8 * sw 4 6 * sw 4 9 * sw 7 10, ?_, verifyProducts (by decide) (by decide)⟩
      simp only [map_mul, Equiv.Perm.sign_swap'] <;> decide
  · intro n hn hn11
    interval_cases n
    · refine ⟨sw 1 2, ?_, verifyProducts (by decide) (by decide)⟩
      exact Equiv.Perm.sign_swap (by decide)
    · refine ⟨sw 1 2, ?_, verifyProducts (by decide) (by decide)⟩
      exact Equiv.Perm.sign_swap (by decide)
    · refine ⟨sw 2 4, ?_, verifyProducts (by decide) (by decide)⟩
      exact Equiv.Perm.sign_swap (by decide)
    · refine ⟨sw 2 4, ?_, verifyProducts (by decide) (by decide)⟩
      exact Equiv.Perm.sign_swap (by decide)
    · refine ⟨sw 1 4 * sw 2 6 * sw 3 5, ?_, verifyProducts (by decide) (by decide)⟩
      simp only [map_mul, Equiv.Perm.sign_swap'] <;> decide
    · refine ⟨sw 1 4 * sw 2 6 * sw 3 5, ?_, verifyProducts (by decide) (by decide)⟩
      simp only [map_mul, Equiv.Perm.sign_swap'] <;> decide
    · refine ⟨sw 2 4 * sw 2 8 * sw 2 6, ?_, verifyProducts (by decide) (by decide)⟩
      simp only [map_mul, Equiv.Perm.sign_swap'] <;> decide
    · refine ⟨sw 4 8 * sw 4 6 * sw 4 9, ?_, verifyProducts (by decide) (by decide)⟩
      simp only [map_mul, Equiv.Perm.sign_swap'] <;> decide
    · refine ⟨sw 4 8 * sw 6 9 * sw 7 10, ?_, verifyProducts (by decide) (by decide)⟩
      simp only [map_mul, Equiv.Perm.sign_swap'] <;> decide
