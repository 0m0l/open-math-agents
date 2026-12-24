import Mathlib

/-!
# Volume fraction in the three hard-sphere scaling regimes

Shan Gao, *Comment on Hilbert’s Sixth Problem: Derivation of Fluid Equations
via Boltzmann’s Kinetic Theory by Deng, Hani, and Ma*, Section 3, Cases 1–3.
https://arxiv.org/abs/2504.06297

Under the specified particle scaling, the volume fraction is the product
of the collision parameter and the diameter. Its limit distinguishes
subcritical, critical and supercritical growth. The reciprocal collision
parameter models the mean free path and tends to zero in all three regimes.
The leading coefficient is retained, including the exact critical scaling.
-/

namespace OMA.S_arxiv_2504_06297

open Filter
open scoped Topology

theorem main :
    ∀ {ι : Type*} (l : Filter ι) [l.NeBot] (ε α : ι → ℝ) (N : ι → ℕ) (d : ℕ)
      (m c : ℝ), 0 < d → 0 < m → 0 < c →
      Tendsto ε l (𝓝[>] 0) →
      (∀ᶠ i in l, (N i : ℝ) * ε i ^ (d - 1) = α i) →
      Tendsto (fun i => α i / ε i ^ (-m)) l (𝓝 c) →
      let φ := fun i => (N i : ℝ) * ε i ^ d
      let meanFreePath := fun i => (α i)⁻¹
      (∀ᶠ i in l, φ i = α i * ε i) ∧
      Tendsto (fun i => φ i / ε i ^ (1 - m)) l (𝓝 c) ∧
      Tendsto (fun i => meanFreePath i / ε i ^ m) l (𝓝 c⁻¹) ∧
      Tendsto meanFreePath l (𝓝 0) ∧
      (m < 1 → Tendsto φ l (𝓝 0)) ∧
      (1 < m → Tendsto φ l atTop) ∧
      (m = 1 → Tendsto φ l (𝓝 c)) ∧
      ((∀ᶠ i in l, α i = c * (ε i)⁻¹) → ∀ᶠ i in l, φ i = c) := by
  sorry

end OMA.S_arxiv_2504_06297
