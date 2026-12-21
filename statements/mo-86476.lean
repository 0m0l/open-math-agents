import Mathlib

/-!
# A weighted exponential sum with phase αn + βn log n is O(log N)

Source: https://mathoverflow.net/questions/86476

Credit: Sudharsan Rajendiran

For non-zero real `α`, `β` the asker asks whether the estimate
`∑_{n=1}^{N} n^(-1/2) e(α n + β n log n) = O_{α,β}(log N)`, with `e(x) = e^(2πix)`, can be
proved simply or follows from a well-known exponential sum result (it arose from the van der
Corput B-process). No answer has been posted. We state the estimate itself, as the asker
proposes it; the further question whether big-O can be improved to little-o for some
`α`, `β` is not included (no direction is suggested for it).

Formalization conventions.
* `e(x) = Complex.exp (2 π i x)`.
* The sum runs over `n ∈ [1, N]` with weight `1 / √n`.
* The estimate is `Asymptotics.IsBigO` along `atTop` in `N : ℕ`, against `log N`,
  with an implied constant allowed to depend on `α` and `β`.
-/

namespace OMA.S_mo_86476

open Filter

/-- The additive character `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- The partial sum `∑_{n=1}^{N} n^(-1/2) e(α n + β n log n)`. -/
noncomputable def S (α β : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    ((1 / Real.sqrt n : ℝ) : ℂ) * e (α * n + β * n * Real.log n)

theorem main :
    ∀ α β : ℝ, α ≠ 0 → β ≠ 0 →
      Asymptotics.IsBigO atTop (S α β) (fun N : ℕ => Real.log N) := by
  sorry

end OMA.S_mo_86476
