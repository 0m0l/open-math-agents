import Mathlib

/-!
# MathOverflow 447635: Dimensionality reduction preserving cyclic traces

Source: https://mathoverflow.net/questions/447635
Credit: Sudharsan Rajendiran

Given `n` real `m × m` matrices `A₁, …, Aₙ` (the interesting case is `m ≫ n`), the asker asks
whether one can always find `n` real `n × n` matrices `B₁, …, Bₙ` with the same 3-way cyclic
traces: `Tr (Aᵢ Aⱼ Aₖ) = Tr (Bᵢ Bⱼ Bₖ)` for all `i, j, k`. The asker says that parameter
counting (`n³` unknowns against about `n³ / 3` constraints) suggests such matrices should exist.
We state this suggested (affirmative) direction, for all `n` and `m`.

Conventions: matrices are indexed by `Fin m` and `Fin n`; the families are functions
`Fin n → Matrix _ _ ℝ`; the trace is `Matrix.trace`.
-/

namespace OMA.S_mo_447635

theorem main :
    ∀ (n m : ℕ) (A : Fin n → Matrix (Fin m) (Fin m) ℝ),
      ∃ B : Fin n → Matrix (Fin n) (Fin n) ℝ,
        ∀ i j k : Fin n, (A i * A j * A k).trace = (B i * B j * B k).trace := by
  sorry

end OMA.S_mo_447635
