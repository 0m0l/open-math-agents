import Mathlib

/-!
# The isotopy class of a Boothby–Wang contact structure

Source: https://mathoverflow.net/questions/270150

Let `p : Σ → M` be a non-trivial principal `S¹`-bundle over a closed orientable surface `M`,
and let `V` be the vector field generating the `S¹`-action. Let `α` be a Boothby–Wang contact
form on `Σ`, i.e., `α(V) = 1` and `dα = p* ω` for a symplectic form `ω` on `M`. Let `ξ₊` and
`ξ₋` be the co-oriented contact structures associated to `α` and `-α` respectively.

Question: is it true that if `Σ ≠ S³, ℝP³`, then `ξ₋` and `ξ₊` are not contact isotopic?

Formalization notes:
* `M` is a closed connected smooth 2-manifold (orientability follows automatically from the
  existence of the nowhere-vanishing smooth 2-form `ω`), and `N` (representing `Σ`) is a closed
  connected smooth 3-manifold not homeomorphic to `S³` or `ℝP³` (in dimension 3, homeomorphism
  agrees with diffeomorphism by Moise's theorem).
* `p : N → M` is a smooth principal `Circle`-bundle: `act : Circle → N → N` is a smooth free
  group action whose orbits are precisely the fibers of `p`, admitting smooth local
  `Circle`-equivariant trivializations over open neighborhoods covering `M`, and non-trivial
  (admitting no global continuous section).
* The generating vector field is `V x = mfderiv (fun t : ℝ => act (Circle.exp t) x) 0 1`.
* `α` is a smooth 1-form on `N` with `α x (V x) = 1` and `dα = p* ω` expressed in local charts
  of `N` via the standard exterior derivative formula
  `dβ(y)(u, v) = (fderiv ℝ β y u) v - (fderiv ℝ β y v) u`.
  Since `ω` is nowhere vanishing on `M` and `α(V) = 1`, `α` is automatically a contact form
  (`α ∧ dα ≠ 0`).
* Co-oriented contact isotopy between `ξ₊ = ker α` and `ξ₋ = ker (-α)` is a smooth 1-parameter
  family of diffeomorphisms `φ : ℝ → N → N` (`φ 0 = id`) such that `(φ 1)* α = -f • α` for
  some smooth strictly positive function `f : N → ℝ`.
-/

namespace OMA.S_mo_270150

open Bundle Manifold Set
open scoped Manifold ContDiff

noncomputable section

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev S3 := Metric.sphere (0 : E4) 1

/-- Real projective 3-space as the antipodal quotient of `S³`. -/
def RP3 : Type := Quot (fun x y : S3 => x = y ∨ x = -y)

instance : TopologicalSpace RP3 := inferInstanceAs (TopologicalSpace (Quot _))

/-- Pullback of a 1-form `α` on a 3-manifold into the chart `extChartAt (𝓡 3) x₀`. -/
noncomputable def chartOneForm {N : Type} [TopologicalSpace N]
    [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
    (α : ∀ x : N, TangentSpace (𝓡 3) x →L[ℝ] ℝ) (x₀ : N) (y : E3) : E3 →L[ℝ] ℝ :=
  let φ := (extChartAt (𝓡 3) x₀).symm
  (α (φ y)).comp (mfderiv (𝓡 3) (𝓡 3) φ y)

/-- Exterior derivative of a 1-form `β : E3 → (E3 →L[ℝ] ℝ)`. -/
noncomputable def extDeriv1 (β : E3 → (E3 →L[ℝ] ℝ)) (y u v : E3) : ℝ :=
  (fderiv ℝ β y u) v - (fderiv ℝ β y v) u

/-- Smoothness of a 1-form `α` on a smooth 3-manifold. -/
def IsSmoothOneForm {N : Type} [TopologicalSpace N]
    [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
    (α : ∀ x : N, TangentSpace (𝓡 3) x →L[ℝ] ℝ) : Prop :=
  ∀ x₀ : N, ContDiffOn ℝ ∞ (chartOneForm α x₀) (extChartAt (𝓡 3) x₀).target

/-- Smoothness and nondegeneracy of a symplectic (area) 2-form on a smooth 2-manifold. -/
def IsSmoothSymplectic2Form {M : Type} [TopologicalSpace M]
    [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
    (om : ∀ m : M, TangentSpace (𝓡 2) m →L[ℝ] (TangentSpace (𝓡 2) m →L[ℝ] ℝ)) : Prop :=
  (∀ m₀ : M, ∀ u v : E2,
    let φ := (extChartAt (𝓡 2) m₀).symm
    ContDiffOn ℝ ∞
      (fun y : E2 =>
        om (φ y) (mfderiv (𝓡 2) (𝓡 2) φ y u) (mfderiv (𝓡 2) (𝓡 2) φ y v))
      (extChartAt (𝓡 2) m₀).target) ∧
  (∀ m : M, ∀ u v : TangentSpace (𝓡 2) m, om m u v = -om m v u) ∧
  (∀ m : M, ∀ u : TangentSpace (𝓡 2) m, u ≠ 0 → ∃ v : TangentSpace (𝓡 2) m, om m u v ≠ 0)

/-- `p : N → M` with action `act` is a smooth non-trivial principal `Circle`-bundle. -/
def IsNonTrivialPrincipalCircleBundle {M N : Type}
    [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
    [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
    (act : Circle → N → N) (p : N → M) : Prop :=
  (∀ x : N, act 1 x = x) ∧
  (∀ θ₁ θ₂ : Circle, ∀ x : N, act (θ₁ * θ₂) x = act θ₁ (act θ₂ x)) ∧
  (∀ θ : Circle, ∀ x : N, act θ x = x → θ = 1) ∧
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × N => act (Circle.exp q.1) q.2) ∧
  ContMDiff (𝓡 3) (𝓡 2) ∞ p ∧
  Function.Surjective p ∧
  (∀ x y : N, p x = p y ↔ ∃ θ : Circle, act θ x = y) ∧
  (∀ m : M, ∃ U : Set M, IsOpen U ∧ m ∈ U ∧
    ∃ (triv : N → Circle) (sec : M → N),
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => (triv x : ℂ)) (p ⁻¹' U) ∧
      ContMDiffOn (𝓡 2) (𝓡 3) ∞ sec U ∧
      (∀ x ∈ p ⁻¹' U, ∀ θ : Circle, triv (act θ x) = θ * triv x) ∧
      (∀ m' ∈ U, p (sec m') = m' ∧ triv (sec m') = 1) ∧
      (∀ x ∈ p ⁻¹' U, act (triv x) (sec (p x)) = x)) ∧
  (¬ ∃ s : M → N, Continuous s ∧ ∀ m : M, p (s m) = m)

/-- Co-oriented contact isotopy between `ker α` and `ker (-α)`. -/
def AreOppCoorientedIsotopic {N : Type} [TopologicalSpace N]
    [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
    (α : ∀ x : N, TangentSpace (𝓡 3) x →L[ℝ] ℝ) : Prop :=
  ∃ (φ ψ : ℝ → N → N) (f : N → ℝ),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (Function.uncurry φ) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (Function.uncurry ψ) ∧
    (∀ x : N, φ 0 x = x) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : N, ψ t (φ t x) = x ∧ φ t (ψ t x) = x) ∧
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
    (∀ x : N, 0 < f x) ∧
    (∀ x : N, ∀ v : TangentSpace (𝓡 3) x,
      α (φ 1 x) (mfderiv (𝓡 3) (𝓡 3) (φ 1) x v) = -f x * α x v)

/-- For a non-trivial principal `S¹`-bundle `N → M` over a closed orientable surface `M` with
`N ≠ S³` and `N ≠ ℝP³`, the co-oriented Boothby–Wang contact structures `ξ₊ = ker α` and
`ξ₋ = ker (-α)` are not contact isotopic. -/
theorem main :
    ∀ (M N : Type)
      [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
      [T2Space M] [SecondCountableTopology M]
      [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
      [TopologicalSpace N] [CompactSpace N] [ConnectedSpace N]
      [T2Space N] [SecondCountableTopology N]
      [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N],
      IsEmpty (N ≃ₜ S3) →
      IsEmpty (N ≃ₜ RP3) →
      ∀ (act : Circle → N → N) (p : N → M),
        IsNonTrivialPrincipalCircleBundle act p →
        ∀ (om : ∀ m : M, TangentSpace (𝓡 2) m →L[ℝ] (TangentSpace (𝓡 2) m →L[ℝ] ℝ))
          (α : ∀ x : N, TangentSpace (𝓡 3) x →L[ℝ] ℝ),
          IsSmoothSymplectic2Form om →
          IsSmoothOneForm α →
          (∀ x : N, α x (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => act (Circle.exp t) x) 0 1) = 1) →
          (∀ x₀ : N, ∀ y ∈ (extChartAt (𝓡 3) x₀).target, ∀ u v : E3,
            let φ := (extChartAt (𝓡 3) x₀).symm
            extDeriv1 (chartOneForm α x₀) y u v =
              om (p (φ y))
                (mfderiv (𝓡 3) (𝓡 2) (p ∘ φ) y u)
                (mfderiv (𝓡 3) (𝓡 2) (p ∘ φ) y v)) →
          ¬ AreOppCoorientedIsotopic α := by
  sorry

end

end OMA.S_mo_270150
