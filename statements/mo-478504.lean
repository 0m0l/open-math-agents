import Mathlib

/-!
# Analytic continuation of automorphisms of a type IV Cartan domain

Source: https://mathoverflow.net/questions/478504 (Mathqwerty987, 2024-09-09; CC BY-SA).
Credit: @Toolbloxindex

“Can we extend $\phi$ analytically on a neighbourhood of $\overline \Omega$ ?”
For every positive dimension and every biholomorphic automorphism of the domain
defined by the two type IV inequalities, there is a complex analytic map on an
open neighbourhood of the closure that agrees with the automorphism on the domain.

Conventions: The dimension is a positive `ℕ`, with `Fin n` indexing the `n`
coordinates of `Fin n → ℂ`. The real number `Q(z, bar z)` is represented by
the sum of the coordinate squared moduli, and `|Q(z, z)|²` by `Complex.normSq`.
The displayed inequalities define the domain for all positive dimensions.
The ambient topology is the product topology. `Set.MapsTo` and `Set.InvOn`
express that the map and its inverse restrict to mutually inverse self-maps
of the domain, and `AnalyticOnNhd ℂ` expresses complex analyticity of each map
on the domain and of the extension on an open set. The closure is ambient,
and the extension takes values in the ambient complex coordinate space.

Not stated here: The background assertions about continuous extension,
analytic extension for Euclidean unit balls, and Cartan domains as Banach unit balls.
-/

namespace OMA.S_mo_478504

/-- The complex bilinear form `Q(z, w)` given by the sum of coordinate products. -/
def cartanForm {n : ℕ} (z w : Fin n → ℂ) : ℂ :=
  ∑ i, z i * w i

/-- The domain defined by the two strict type IV inequalities. -/
def cartanDomain (n : ℕ) : Set (Fin n → ℂ) :=
  {z | let radial := ∑ i, Complex.normSq (z i)
       0 < 1 - 2 * radial + Complex.normSq (cartanForm z z) ∧ radial < 1}

/-- The restriction of an ambient map to a set is a biholomorphic self-map. -/
def IsBiholomorphicAutomorphism {n : ℕ} (Ω : Set (Fin n → ℂ))
    (φ : (Fin n → ℂ) → (Fin n → ℂ)) : Prop :=
  Set.MapsTo φ Ω Ω ∧ AnalyticOnNhd ℂ φ Ω ∧
    (∃ ψ : (Fin n → ℂ) → (Fin n → ℂ),
      Set.MapsTo ψ Ω Ω ∧ Set.InvOn ψ φ Ω Ω ∧ AnalyticOnNhd ℂ ψ Ω)

theorem main :
    ∀ (n : ℕ), (0 < n →
      ∀ φ : (Fin n → ℂ) → (Fin n → ℂ),
        (IsBiholomorphicAutomorphism (cartanDomain n) φ →
          ∃ (U : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → (Fin n → ℂ)),
            IsOpen U ∧ closure (cartanDomain n) ⊆ U ∧
              AnalyticOnNhd ℂ F U ∧ Set.EqOn F φ (cartanDomain n))) := by
  sorry

end OMA.S_mo_478504
