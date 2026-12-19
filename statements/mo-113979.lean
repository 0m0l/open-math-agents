import Mathlib

/-!
# Complex finite dimensional representations of GL(N, ℂ) need not be analytic

Source: https://mathoverflow.net/questions/113979, third comment on the question (score 2).
The question asks for all complex finite dimensional linear representations of `GL(N, ℂ)`.
The comment answers the side question whether finite dimensional implies analytic: it does
not, and it names the non-analytic representations `A ↦ |det A|` and
`A ↦ [[1, log |det A|], [0, 1]]`.

Stated here, for every `n ≥ 1`:

* `A ↦ |det A|` is a group homomorphism `GL (Fin n) ℂ →* ℂˣ` (a one dimensional
  representation), and `A ↦ !![1, log |det A|; 0, 1]` is a group homomorphism
  `GL (Fin n) ℂ →* GL (Fin 2) ℂ` (a two dimensional representation);
* neither is complex analytic: restricted to the holomorphic curve of scalar matrices
  `t ↦ t • 1`, the function `t ↦ |det (t • 1)|` and the upper right entry
  `t ↦ log |det (t • 1)|` are not complex differentiable at `t = 1`.

Conventions: `GL (Fin n) ℂ` is Mathlib's `Matrix.GeneralLinearGroup`, the units of the
matrix ring; `|·|` is the complex norm `‖·‖`, and `log` is `Real.log`, both cast to `ℂ`.

Credit: @yhay81

Not stated: the classification the question asks for (of holomorphic or rational
representations), and the comment's other remark on representations built from wild field
automorphisms of `ℂ`.
-/

namespace OMA.S_mo_113979

open Matrix

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃ χ : GL (Fin n) ℂ →* ℂˣ,
        ∀ A : GL (Fin n) ℂ, (χ A : ℂ) = ((‖(A : Matrix (Fin n) (Fin n) ℂ).det‖ : ℝ) : ℂ)) ∧
      (∃ ρ : GL (Fin n) ℂ →* GL (Fin 2) ℂ,
        ∀ A : GL (Fin n) ℂ, (ρ A : Matrix (Fin 2) (Fin 2) ℂ) =
          !![1, ((Real.log ‖(A : Matrix (Fin n) (Fin n) ℂ).det‖ : ℝ) : ℂ); 0, 1]) ∧
      ¬ DifferentiableAt ℂ
          (fun t : ℂ => ((‖(t • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖ : ℝ) : ℂ)) 1 ∧
      ¬ DifferentiableAt ℂ
          (fun t : ℂ => ((Real.log ‖(t • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖ : ℝ) : ℂ)) 1 := by
  sorry

end OMA.S_mo_113979
