import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# A Fueter residue sum formula for quaternionic functions

Source: https://mathoverflow.net/questions/421499
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

We formulate the proposed summation identity in the Cauchy–Fueter setting
with poles off the integer lattice. The analogue of the cotangent kernel
is the integer periodization of the Cauchy–Fueter kernel. Each paired
residue is the normalized spherical flux of the kernel and the function,
with the outward normal between the two factors.
-/

namespace OMA.S_mo_421499

open scoped Quaternion Topology
open Filter MeasureTheory

noncomputable section

local instance : MeasurableSpace ℍ := borel ℍ
local instance : BorelSpace ℍ := ⟨rfl⟩

/-- The left Cauchy–Fueter operator in the ordered basis 1, i, j, k. -/
def fueter (f : ℍ → ℍ) (q : ℍ) : ℍ :=
  let df := fderiv ℝ f q
  let i : ℍ := ⟨0, 1, 0, 0⟩
  let j : ℍ := ⟨0, 0, 1, 0⟩
  let k : ℍ := ⟨0, 0, 0, 1⟩
  df 1 + i * df i + j * df j + k * df k

/-- The Cauchy–Fueter kernel, indexed by its translates along the real axis. -/
def kernelTerm (q : ℍ) (m : ℤ) : ℍ :=
  let z := q - (m : ℍ)
  (‖z‖ ^ 4)⁻¹ • star z

/-- The integer-periodic analogue of the cotangent kernel. -/
def periodicKernel (q : ℍ) : ℍ :=
  ∑' m : ℤ, kernelTerm q m

/-- The normalized boundary flux through the sphere of radius r about a. -/
def pairedFlux (f : ℍ → ℍ) (a : ℍ) (r : ℝ) : ℍ :=
  let σ := (volume : Measure ℍ).toSphere
  (r ^ 3 / σ.real Set.univ) •
    ∫ u, periodicKernel (a + r • (u : ℍ)) * (u : ℍ) * f (a + r • (u : ℍ)) ∂σ

theorem main :
    ∀ (P : Finset ℍ) (f : ℍ → ℍ),
      (∀ m : ℤ, (m : ℍ) ∉ P) →
      (∀ q : ℍ, q ∉ P → DifferentiableAt ℝ f q ∧ fueter f q = 0) →
      (∃ (C R : ℝ) (k : ℕ), 0 < C ∧ 0 < R ∧ 1 < k ∧
        ∀ q : ℍ, q ∉ P → R ≤ ‖q‖ → ‖f q‖ ≤ C / ‖q‖ ^ k) →
      ∃ residues : ℍ → ℍ,
        (∀ a ∈ P, Tendsto (pairedFlux f a) (𝓝[>] (0 : ℝ)) (𝓝 (residues a))) ∧
        HasSum (fun m : ℤ => f (m : ℍ)) (-∑ a ∈ P, residues a) := by
  sorry

end

end OMA.S_mo_421499
