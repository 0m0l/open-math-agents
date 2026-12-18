import Mathlib

/-!
# Orthonormal frames orthogonal to a given frame along a curve
Source: https://mathoverflow.net/questions/152119

The asker trivialises the normal bundle of an embedded curve `phi : (-eps, eps) -> M` by Levi-Civita
parallel transport, so it is `(-eps, eps) x R^(n-1)` with an orthogonal trivialisation.  A global
section `eta` of the bundle of `(n-k)`-frames is then a smooth map `eta : (-eps, eps) -> V_(n-k)(R^(n-1))`.
The asker wants the bundle of orthonormal `(k-1)`-frames orthogonal to `eta` to be smoothly trivial
by an elementary argument.  Writing `m = n-k` and `r = k-1` (so `n-1 = m + r`), the claim is that
there is a smooth global section `psi` of that bundle, namely a smooth family of orthonormal
`r`-frames with `psi_j(t)` orthogonal to every `eta_i(t)` for all `t` in `(-eps, eps)`.
(A section of this principal `O(r)`-bundle is equivalent to a trivialisation.)
The proof is by parallel transport inside the complement bundle (a linear ODE), as the asker hoped.
-/

open scoped ContDiff

namespace OMA.S_mo_152119

theorem main : ∀ (m r : ℕ) (ε : ℝ), 0 < ε →
    ∀ (η : Fin m → ℝ → EuclideanSpace ℝ (Fin (m + r))),
    (∀ i, ContDiffOn ℝ ∞ (η i) (Set.Ioo (-ε) ε)) →
    (∀ t ∈ Set.Ioo (-ε) ε, Orthonormal ℝ (fun i => η i t)) →
    ∃ ψ : Fin r → ℝ → EuclideanSpace ℝ (Fin (m + r)),
      (∀ j, ContDiffOn ℝ ∞ (ψ j) (Set.Ioo (-ε) ε)) ∧
      (∀ t ∈ Set.Ioo (-ε) ε, Orthonormal ℝ (fun j => ψ j t)) ∧
      (∀ t ∈ Set.Ioo (-ε) ε, ∀ i j, inner ℝ (η i t) (ψ j t) = 0) := by
  sorry

end OMA.S_mo_152119
