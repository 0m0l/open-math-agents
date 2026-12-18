import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.Analysis.Convex.Combination

/-!
# Divergence in a closed convex set via Henstock-Kurzweil integration

Source: https://mathoverflow.net/questions/445269

Let `E` be a real Banach space and let `C ⊆ E` be a nonempty closed convex set.
Consider a continuous vector field `f : ([0, 1]^(n+1)) → Fin (n + 1) → E` that is
Fréchet-differentiable within `[0, 1]^(n+1)` outside a countable set `S`, with
derivative `Df x`.

If the divergence `∑ i, (Df x (Pi.basisFun ℝ (Fin (n + 1)) i)) i` lies in `C`
at every point of `[0, 1]^(n+1) \ S`, and for each coordinate `i` the jump
`f (update x i 1) i - f (update x i 0) i` across opposite faces is a constant
vector `Δ i`, then `∑ i, Δ i ∈ C`.
-/

namespace OMA.S_mo_445269

theorem main :
    ∀ {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : (Fin (n + 1) → ℝ) → Fin (n + 1) → E)
      (Df : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → E))
      (S : Set (Fin (n + 1) → ℝ)) (C : Set E) (Δ : Fin (n + 1) → E),
      Convex ℝ C →
      IsClosed C →
      C.Nonempty →
      S.Countable →
      ContinuousOn f (Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) →
      (∀ x ∈ (Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) \ S,
        HasFDerivWithinAt f (Df x)
          (Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) x) →
      (∀ x ∈ (Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) \ S,
        (∑ i, (Df x (Pi.basisFun ℝ (Fin (n + 1)) i)) i) ∈ C) →
      (∀ i : Fin (n + 1),
        ∀ x ∈ Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1),
        f (Function.update x i 1) i - f (Function.update x i 0) i = Δ i) →
      (∑ i, Δ i) ∈ C := by
  sorry

end OMA.S_mo_445269
