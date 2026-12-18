import Mathlib

/-!
# Uniform density and interpolation bounds

Source https://mathoverflow.net/questions/145699

The first assertion concerns the original, unaugmented radial product. The
second concerns the follow-up question about a density-only threshold for
contractive interpolation. The exponential parameter there measures type in
radians; rescaling it by the Fourier normalization leaves the nonexistence
of a universal ratio unchanged.
-/

namespace OMA.S_mo_145699

open Set Filter Complex
open scoped Topology

noncomputable section

/-- Upper uniform density, using closed observation intervals. -/
def density (s : Set ℝ) (d : ℝ) : Prop :=
  Tendsto (fun r : ℝ => (⨆ x : ℝ, ((s ∩ Icc x (x + r)).ncard : ℝ)) / r)
    atTop (𝓝 d)

/-- The zeros of the unaugmented product, including its interpolation node. -/
def squares : Set ℝ := range (fun n : ℕ => (n : ℝ) ^ 2)

/-- The nonzero nodes are indexed starting at one. -/
def squareCut (R : ℝ) : ℕ := ⌈Real.sqrt R⌉₊ - 1

/-- The finite product at radius `R`. -/
def squareProduct (R : ℝ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range (squareCut R), (1 - z / ((j : ℂ) + 1) ^ 2)

/-- The unit lattice with an extra interpolation node. -/
def closePairSet (u : ℝ) : Set ℝ := Set.range ((↑) : ℤ → ℝ) ∪ {u}

/-- A kernel at the node zero with the real and complex bounds from the
interpolation construction. A contractive cardinal family must have such a
kernel. -/
def ContractiveKernel (s : Set ℝ) (a : ℝ) : Prop :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 1 ∧
    (∀ x ∈ s, x ≠ 0 → g (x : ℂ) = 0) ∧
    (∀ x : ℝ, ‖g (x : ℂ)‖ ≤ 1) ∧
    ∃ C : ℝ, ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp (a * |z.im|)

/-- The radial product has no bound of the proposed form in general, and
there is no finite density-only threshold for contractive interpolation. -/
theorem main :
    (0 ∈ squares ∧ density squares 0 ∧
      (∀ R > 0, ∀ j, j < squareCut R ↔ ((j : ℝ) + 1) ^ 2 < R) ∧
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z, Tendsto (fun R => squareProduct R z) atTop (𝓝 (f z))) ∧
        ∀ a > (0 : ℝ), ∀ C m : ℝ,
          ¬ ∀ z : ℂ, ‖f z‖ ≤ C * (‖z‖ + 1) ^ m * Real.exp (a * |z.im|)) ∧
    (∀ a > (1 : ℝ), ∃ u : ℝ, 0 < u ∧ u < 1 / 2 ∧
      density (closePairSet u) 1 ∧ (closePairSet u).Pairwise (fun x y => u ≤ |x - y|) ∧
      ¬ ContractiveKernel (closePairSet u) a) := by
  sorry

end
end OMA.S_mo_145699
