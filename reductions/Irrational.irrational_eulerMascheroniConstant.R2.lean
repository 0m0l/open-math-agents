import FormalConjectures.Wikipedia.Irrational
import Mathlib

/-
Logarithms cancel in 2 H_N - H_(N²), leaving a rational approximation
to Euler's constant. Take N = 16 n! and scale by n!. A rational value
of Euler's constant would then force every sufficiently late scaled
approximant into the open 1/8-neighbourhood of an integer.

H2 is a purely rational separation problem. It asks only for arbitrarily
late exceptions and is the unresolved arithmetic input.
-/

namespace OMA.R_Irrational_irrational_eulerMascheroniConstant_R2

/-- Uniform logarithm-free harmonic approximation. -/
def H1 : Prop :=
  ∀ N : ℕ, 0 < N →
    |2 * (harmonic N : ℝ) - (harmonic (N ^ 2) : ℝ) - Real.eulerMascheroniConstant| <
      2 / (N : ℝ)

/-- A separation test using only rational harmonic sums. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧
    ∀ z : ℤ, let N := 16 * n.factorial
             (1 : ℚ) / 8 ≤ |(n.factorial : ℚ) * (2 * harmonic N - harmonic (N ^ 2)) - z|

theorem main : H1 → H2 → type_of% @Irrational.irrational_eulerMascheroniConstant := by
  intro approx sep
  rw [Irrational]
  rintro ⟨q,hq⟩
  obtain ⟨n,hn,hgap⟩ := sep q.den
  obtain ⟨k,hk⟩ := Nat.dvd_factorial q.den_pos hn
  have hq' : (n.factorial : ℝ) * Real.eulerMascheroniConstant = ↑((k : ℤ) * q.num) := by
    rw [← hq, hk, Rat.cast_def]
    push_cast
    have hp : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    field_simp
  let N := 16 * n.factorial
  have fp : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have small := mul_lt_mul_of_pos_left (approx N (by dsimp [N]; positivity)) fp
  have bound : (n.factorial : ℝ) * (2 / (N : ℝ)) = 1 / 8 := by
    dsimp [N]
    push_cast
    field_simp
    <;> ring
  rw [bound, ← abs_of_pos fp, ← abs_mul, mul_sub, hq'] at small
  have hg := hgap ((k : ℤ) * q.num)
  change (1 : ℚ) / 8 ≤ |(n.factorial : ℚ) * (2 * harmonic N - harmonic (N ^ 2)) -
    ↑((k : ℤ) * q.num)| at hg
  have hh := (Rat.cast_le (K := ℝ)).mpr hg
  push_cast at hh small
  exact (not_lt_of_ge hh) small

end OMA.R_Irrational_irrational_eulerMascheroniConstant_R2
