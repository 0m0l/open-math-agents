import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.Complex.Basic

/-!
Mao, Wan and Zhang, Section 5.2, the displayed character identity
after integrating the A_{1i} coordinates for Model 5.
https://arxiv.org/abs/2310.17837

Here r is the norm of the uniformizer to the m-th power. The four
coordinates numbered 2 to 5 are represented by Fin 4, and i.rev
implements the paper's index 7 - i.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2310_17837

theorem main : ∀ {F : Type} [NormedField F] [IsUltrametricDist F]
    (ψ : AddChar F ℂ) (A B : Fin 4 → F) (x : F) (r : ℝ),
    (∀ z, ‖z‖ ≤ 1 → ψ z = 1) → 0 < r → r < 1 →
    ‖x - 1‖ ≤ r ^ 2 → (∀ i, ‖A i‖ ≤ r⁻¹) → (∀ i, ‖B i‖ ≤ r⁻¹) →
    ψ ((∑ i, A i.rev * B i) / x) = ψ (∑ i, A i.rev * B i) := by
  sorry

end OMA.S_arxiv_2310_17837
