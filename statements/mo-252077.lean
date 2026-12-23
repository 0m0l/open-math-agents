import Mathlib

/-!
# The Moore-Penrose pseudo-inverse is not continuous along a continuous family
Source: https://mathoverflow.net/questions/252077
The asker wonders whether the pseudo-inverse A(z)^+ of a continuously varying family of
operators depends continuously on z. The claim below says no, already for 2x2 real matrices:
there is a continuous (indeed polynomial) family A(z) such that for every z a Moore-Penrose
inverse exists (it is unique), and any choice B(z) of Moore-Penrose inverses (the four Penrose
equations) fails to be continuous at z = 0 (the rank drops there). Finite matrices are the
standard special case of operators on a separable Hilbert space with the basis expansion.
-/

namespace OMA.S_mo_252077

/-- `B` is a Moore-Penrose inverse of `A`: the four Penrose equations. -/
def IsMoorePenrose (A B : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  A * B * A = A ∧ B * A * B = B ∧ (A * B).transpose = A * B ∧ (B * A).transpose = B * A

theorem main : ∃ A : ℝ → Matrix (Fin 2) (Fin 2) ℝ, Continuous A ∧
    (∀ z, ∃ X, IsMoorePenrose (A z) X) ∧
    ∀ B : ℝ → Matrix (Fin 2) (Fin 2) ℝ, (∀ z, IsMoorePenrose (A z) (B z)) →
      ¬ ContinuousAt B 0 := by
  sorry

end OMA.S_mo_252077
