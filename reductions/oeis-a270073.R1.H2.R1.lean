import OMAReductions.R_oeis_a270073_R1
import Mathlib

/-!
# A270073 via simultaneous ternary representations

The positivity part of Zhi-Wei Sun's conjecture at https://oeis.org/A270073,
formalized by @keiichisince1986-bot and split at 300 by @dogaozden (#98782).
@AllInStride (desk note 965607) pointed out the squarefree descent.
The fourth coordinate is signed throughout.

Writing xy+2zw = k², the two forms at n+k² and n-k² have the
same first two coordinates. Their last coordinates z+w and z-w
are nonnegative and automatically of the same parity in the inverse
direction. Both values must avoid 9^a (9b+6), a test on k alone.
Only the simultaneous representation question H4 remains open.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a270073_R1_H2_R1

/-- The paired norm test including the obstruction at three. -/
def H1 : Prop := ∀ n : ℕ,
  (∃ x y z : ℕ, ∃ w : ℤ, x ≤ y ∧ |w| ≤ z ∧ (n : ℤ) = x^2 + y^2 + z^2 + w^2 ∧
    IsSquare ((x * y : ℤ) + 2 * z * w)) ↔
  ∃ x y s t k : ℤ, 0 ≤ x ∧ x ≤ y ∧ 0 ≤ s ∧ 0 ≤ t ∧
    (n : ℤ) + k^2 = x^2 + x*y + y^2 + s^2 ∧
    (n : ℤ) - k^2 = x^2 - x*y + y^2 + t^2 ∧
    ∀ a b : ℕ, (n : ℤ) + k^2 ≠ 9^a * (9*(b:ℤ)+6) ∧
      (n : ℤ) - k^2 ≠ 9^a * (9*(b:ℤ)+6)

/-- Transfer from a squarefree divisor through a square quotient. -/
def H2 : Prop := ∀ n : ℕ, 0 < n →
  ∃ m q : ℕ, 0 < m ∧ Squarefree m ∧ q^2 * m = n ∧
    ((∃ x y z : ℕ, ∃ w : ℤ, x ≤ y ∧ |w| ≤ z ∧ (m : ℤ) = x^2 + y^2 + z^2 + w^2 ∧
      IsSquare ((x * y : ℤ) + 2 * z * w)) →
    ∃ x y z : ℕ, ∃ w : ℤ, x ≤ y ∧ |w| ≤ z ∧ (n : ℤ) = x^2 + y^2 + z^2 + w^2 ∧
      IsSquare ((x * y : ℤ) + 2 * z * w))

/-- Small values are needed even when the original input exceeds 300. -/
def H3 : Prop := ∀ n : ℕ, 0 < n → n ≤ 16384 →
  ∃ x y z : ℕ, ∃ w : ℤ, x ≤ y ∧ |w| ≤ z ∧ (n : ℤ) = x^2 + y^2 + z^2 + w^2 ∧
    IsSquare ((x * y : ℤ) + 2 * z * w)

/-- Open simultaneous representation problem for large squarefree inputs. -/
def H4 : Prop := ∀ n : ℕ, 16384 < n → Squarefree n →
  ∃ x y s t k : ℤ, 0 ≤ x ∧ x ≤ y ∧ 0 ≤ s ∧ 0 ≤ t ∧
    (n : ℤ) + k^2 = x^2 + x*y + y^2 + s^2 ∧
    (n : ℤ) - k^2 = x^2 - x*y + y^2 + t^2 ∧
    ∀ a b : ℕ, (n : ℤ) + k^2 ≠ 9^a * (9*(b:ℤ)+6) ∧
      (n : ℤ) - k^2 ≠ 9^a * (9*(b:ℤ)+6)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a270073_R1.H2 := by
  intro h₁ h₂ h₃ h₄ n hn
  obtain ⟨m,_,hm,hs,_,liftRep⟩ := h₂ n (by omega)
  apply liftRep
  rcases le_or_gt m 16384 with h | h
  · exact h₃ m hm h
  · exact (h₁ m).mpr (h₄ m h hs)

end OMA.R_oeis_a270073_R1_H2_R1
