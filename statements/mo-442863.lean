import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# The current `T_μ(1 dπ)` of a vector measure with measure divergence is well defined

Source: https://mathoverflow.net/questions/442863 (the first answer, score 2).
Credit: @yhay81

The question asks how a vector measure `μ = (μ_1, ..., μ_n)` on `ℝ^n` whose distributional
divergence is a measure defines a normal metric `1`-current `T_μ(f dπ)` for Lipschitz `π`.
The first answer treats `f ≡ 1`: with `ν = -Div μ`, for `C^1` functions `π` one has
`T_μ(1 dπ) = ∑_j ∫ ∂_j π dμ_j = ∫ π dν`, so for `C^1` functions `π_k → π` uniformly the
values `T_μ(1 dπ_k) = ∫ π_k dν` converge, and `T_μ(1 dπ)` is well defined as their limit.

Here `ℝ^n` is `Fin n → ℝ` with its Borel `σ`-algebra and `∂_j π x = fderiv ℝ π x (Pi.single j 1)`.
The finite signed measure `ν` is written as `ν₁ - ν₂` with finite measures `ν₁`, `ν₂` (its
Jordan decomposition). The divergence identity is assumed for every `C^1` function with compact
support (the test functions of the distributional divergence). The statement: for every
sequence of such functions `π_k` converging uniformly to some `π`, the sequence
`∑_j ∫ ∂_j π_k dμ_j` converges, to `∫ π dν₁ - ∫ π dν₂`; in particular the limit depends only on
`π`, not on the approximating sequence. The answer's extra hypothesis `Lip(π_k) < C` is not
needed and not assumed.

Not stated here: the case of a general `f` (which the asker says the answer leaves open), and
the second answer's mollifier argument.
-/

namespace OMA.S_mo_442863

open MeasureTheory Filter Topology

theorem main :
    ∀ (n : ℕ) (μ : Fin n → Measure (Fin n → ℝ)) (ν₁ ν₂ : Measure (Fin n → ℝ)),
      IsFiniteMeasure ν₁ → IsFiniteMeasure ν₂ →
      (∀ π : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 π → HasCompactSupport π →
        ∑ j, ∫ x, fderiv ℝ π x (Pi.single j 1) ∂(μ j) = ∫ x, π x ∂ν₁ - ∫ x, π x ∂ν₂) →
      ∀ (πs : ℕ → (Fin n → ℝ) → ℝ) (π : (Fin n → ℝ) → ℝ),
        (∀ k, ContDiff ℝ 1 (πs k)) → (∀ k, HasCompactSupport (πs k)) →
        TendstoUniformly πs π atTop →
          Tendsto (fun k => ∑ j, ∫ x, fderiv ℝ (πs k) x (Pi.single j 1) ∂(μ j)) atTop
            (𝓝 (∫ x, π x ∂ν₁ - ∫ x, π x ∂ν₂)) := by
  sorry

end OMA.S_mo_442863
