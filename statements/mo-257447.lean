import Mathlib

/-!
# Singular bases of the truncated weighted Laplace transform

Source: https://mathoverflow.net/questions/257447

The kernel is continuous on a compact rectangle, so the operator and
its adjoint are compact. Both are injective by differentiating the
Laplace transform at zero and using density of polynomials. The compact
spectral theorem gives the two complete singular bases. Approximating
the kernel by the first n Taylor terms gives an operator of rank at
most n and the stated factorial bound on the nth singular value.
-/

namespace OMA.S_mo_257447

open MeasureTheory Set

def CompleteOrthonormal (a b : ℝ) (u : ℕ → ℝ → ℝ) : Prop :=
  (∀ n, ContinuousOn (u n) (Icc a b)) ∧
  (∀ i j, (∫ x in a..b, u i x * u j x) = if i = j then 1 else 0) ∧
  (∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Icc a b)) →
    (∀ i, (∫ x in a..b, f x * u i x) = 0) →
    f =ᵐ[volume.restrict (Icc a b)] (fun _ => 0))

theorem main :
    ∀ W : ℝ, 0 < W →
      ∃ (u v : ℕ → ℝ → ℝ) (σ : ℕ → ℝ),
        CompleteOrthonormal (-1) 1 u ∧
        CompleteOrthonormal (-W) W v ∧
        Antitone σ ∧
        (∀ n, 0 < σ n ∧
          σ n ≤ 2 * Real.sqrt W * Real.exp W * W ^ n / (n.factorial : ℝ)) ∧
        (∀ n x, x ∈ Icc (-1 : ℝ) 1 →
          (∫ y in (-W)..W, (Real.exp (-(x * y)) / Real.cosh y) * v n y) = σ n * u n x) ∧
        (∀ n y, y ∈ Icc (-W) W →
          (∫ x in (-1 : ℝ)..1, (Real.exp (-(x * y)) / Real.cosh y) * u n x) = σ n * v n y) := by
  sorry

end OMA.S_mo_257447
