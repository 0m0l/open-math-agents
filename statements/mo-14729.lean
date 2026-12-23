import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Exponentials of the basis of the Lie algebra of `⟨π⟩`

Source: https://mathoverflow.net/questions/14729, question body. For a nondegenerate (possibly
signed) probability vector `π` on `{1, …, n}`, the Lie algebra of the group of invertible
stochastic matrices fixing `π` has the basis `e^π_{(j,k)} = e_{(j,k)} − (π_j/π_n) e_{(n,k)}`
(`1 ≤ j, k ≤ n − 1`), where `e_{(j,k)} = e_j (e_k^* − e_n^*)`, and the body states "it is easy to
show that `exp(C e^π_{(j,k)}) = I + (e^{C(π_j/π_n + δ_{jk})} − 1)/(π_j/π_n + δ_{jk}) · e^π_{(j,k)}`".

Conventions: the states are `Fin (n + 1)` with the distinguished last state `Fin.last n` (the
source's `n`); `E π j k` is the matrix `e^π_{(j,k)}`, i.e.
`(e_j − (π_j/π_last) e_last)(e_k − e_last)ᵀ`; `lam π j k = π_j/π_last + δ_{jk}`; `exp` is Mathlib's
`NormedSpace.exp` on real matrices. The formula divides by `λ = lam π j k`, so `λ ≠ 0` is
assumed, as is `π_last ≠ 0` (nondegeneracy).

Stated here: for `j, k ≠ last`, `π_last ≠ 0`, `λ ≠ 0` and every real `C`,
`exp (C • E) = 1 + ((e^{Cλ} − 1)/λ) • E`.

Credit: @yhay81

Not stated here: the Lie group structure of `⟨π⟩`, the identification of its Lie algebra with
`gl(n − 1)`, and the question's main ask (uses in Bayesian statistics).
-/

namespace OMA.S_mo_14729

/-- The matrix `e^π_{(j,k)} = (e_j − (π_j/π_last) e_last)(e_k − e_last)ᵀ`. -/
noncomputable def E {n : ℕ} (π : Fin (n + 1) → ℝ) (j k : Fin (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun a b => ((if a = j then 1 else 0) - π j / π (Fin.last n) * (if a = Fin.last n then 1 else 0)) *
    ((if b = k then 1 else 0) - (if b = Fin.last n then 1 else 0))

/-- `λ = π_j/π_last + δ_{jk}`. -/
noncomputable def lam {n : ℕ} (π : Fin (n + 1) → ℝ) (j k : Fin (n + 1)) : ℝ :=
  π j / π (Fin.last n) + if j = k then 1 else 0

theorem main : ∀ (n : ℕ) (π : Fin (n + 1) → ℝ) (j k : Fin (n + 1)),
    π (Fin.last n) ≠ 0 → j ≠ Fin.last n → k ≠ Fin.last n → lam π j k ≠ 0 → ∀ C : ℝ,
      NormedSpace.exp (C • E π j k) =
        1 + ((Real.exp (C * lam π j k) - 1) / lam π j k) • E π j k := by
  sorry

end OMA.S_mo_14729
