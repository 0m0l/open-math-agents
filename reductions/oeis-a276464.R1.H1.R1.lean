import OMAReductions.R_oeis_a276464_R1

-- Reduction oeis-a276464.R1.H1.R1 of step oeis-a276464.R1.H1
-- Credit: @EN1AK

/-!
The positive Pell equation `y² = 5x² + 4` has exactly the even-indexed
Fibonacci numbers as its `x`-coordinates.  This separates that classical
Diophantine classification from the remaining Fibbinary assertion.
-/

namespace OMA.R_oeis_a276464_R1_H1_R1

/-- Classical classification of the positive Pell equation with constant four. -/
def H1 : Prop :=
  ∀ x : ℕ, ∀ y : ℤ, y ^ 2 = 5 * (x : ℤ) ^ 2 + 4 →
    ∃ k : ℕ, x = Nat.fib (2 * k)

/-- No sufficiently large even-indexed Fibonacci number is fibbinary. -/
def H2 : Prop :=
  ∀ k : ℕ, 500000 ≤ k → Nat.fib (2 * k) &&& (2 * Nat.fib (2 * k)) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a276464_R1.H1 := by
  intro pell fibbinary x hx hbits y hy
  obtain ⟨k, rfl⟩ := pell x y hy
  have hk : 500000 ≤ k := by
    by_contra hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [Nat.mul_zero, Nat.fib_zero] at hx
      have hpos : 0 < Nat.fib 1000000 := Nat.fib_pos.mpr (by omega)
      omega
    · have hlt : Nat.fib (2 * k) < Nat.fib 1000000 :=
        (Nat.fib_lt_fib (m := 2 * k) (n := 1000000) (by omega)).2 (by omega)
      omega
  exact fibbinary k hk hbits

end OMA.R_oeis_a276464_R1_H1_R1
