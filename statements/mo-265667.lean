import Mathlib

/-!
# Is the group $\operatorname{Diff}^1_0(\mathbb R^d)$ connected?

Source: https://mathoverflow.net/questions/265667
Credit: @huddster2000

The question asks whether the group
`Diff¹₀(ℝ^d) = Diff¹(ℝ^d) ∩ (Id + C¹₀(ℝ^d, ℝ^d))`, with the uniform `C¹`-topology, is connected.
Here `C¹₀(ℝ^d, ℝ^d)` consists of the `C¹` maps `f` with `|f(x)| → 0` and `|Df(x)| → 0`
as `x → ∞`. There are no answers; this statement records the affirmative claim, for every `d`.

Conventions:
* `ℝ^d` is `EuclideanSpace ℝ (Fin d)`; `x → ∞` is the cocompact filter.
* A `C¹`-diffeomorphism is a bijection `φ` such that `φ` and `φ⁻¹` are `C¹`.
* The uniform `C¹`-topology is the topology of the norm `sup |f| + sup ‖Df‖` on `f = φ - Id`.
  We encode it by the injective map `φ ↦ (φ - Id, Dφ - Id)` into the product of the spaces of
  bounded continuous functions with the sup norm; this map is a homeomorphism onto its image
  for the uniform `C¹`-topology, so `Diff¹₀(ℝ^d)` is connected exactly when the image set
  `diffOneZero d` below is connected.
-/

namespace OMA.S_mo_265667

open Filter Topology BoundedContinuousFunction

/-- The image of `Diff¹₀(ℝ^d)` under `φ ↦ (φ - Id, Dφ - Id)`, as a subset of
`C_b(ℝ^d, ℝ^d) × C_b(ℝ^d, L(ℝ^d, ℝ^d))` with the sup norms. -/
def diffOneZero (d : ℕ) :
    Set ((EuclideanSpace ℝ (Fin d) →ᵇ EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) →ᵇ
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))) :=
  {p | ∃ φ : EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d),
      ContDiff ℝ 1 φ ∧ ContDiff ℝ 1 φ.symm ∧
      (∀ x, p.1 x = φ x - x) ∧
      (∀ x, p.2 x = fderiv ℝ φ x - ContinuousLinearMap.id ℝ _) ∧
      Tendsto (fun x => p.1 x) (cocompact _) (𝓝 0) ∧
      Tendsto (fun x => p.2 x) (cocompact _) (𝓝 0)}

theorem main : ∀ d : ℕ, IsConnected (diffOneZero d) := by
  sorry

end OMA.S_mo_265667
