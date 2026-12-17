import Mathlib

/-!
# Rational expression for j

Source: https://mathoverflow.net/questions/330131
Credit: @Andyi955

Let `F_{N, ℂ}` be the field of modular functions of level `N ≥ 1`, so that
`Gal(F_{N, ℂ} / ℂ(j)) ≅ SL₂(ℤ / Nℤ) / {±1}`. The MathOverflow question asks whether
there exists a modular function `f ∈ F_{N, ℂ}` of some level `N` such that `ℂ(j) ⊄ ℂ(f)`,
or whether the `j`-invariant is always rationally expressible through every modular
function `f ∈ F_{N, ℂ}`.

Conventions used in this formalization:
* `jInvariant τ := ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ` is the classical
  modular `j`-invariant `1728 E₄³ / (E₄³ - E₆²) = q⁻¹ + 744 + 196884 q + ...`.
* `IsModularFunction N f` characterizes elements `f ∈ F_{N, ℂ}`: functions `f : ℍ → ℂ`
  in canonical meromorphic normal form on the upper half-plane (`MeromorphicNFOn`, so
  elements of the field of meromorphic functions on `ℍ` are represented uniquely with no
  removable-singularity ambiguity), invariant under the principal congruence subgroup
  `Γ(N)`, and meromorphic at every cusp `γ • ∞` (`γ ∈ SL(2, ℤ)`) in the cusp parameter
  `q_N = exp(2πiτ / N)` via `UpperHalfPlane.cuspFunction`.
* We include the natural non-constancy hypothesis `∃ τ₁ τ₂ : ℍ, f τ₁ ≠ f τ₂` (which,
  for a function in meromorphic normal form, is equivalent to `f ∉ ℂ` in `F_{N, ℂ}`)
  to rule out trivial constant functions.
* `IsRationallyExpressible g f` expresses `g ∈ ℂ(f)` in the field of meromorphic
  functions on `ℍ`: there exist polynomials `P, Q ∈ ℂ[X]` with `Q ≠ 0` such that
  `Q(f(z)) * g(z) = P(f(z))` on a nonempty open subset `U ⊆ ℍ`. (For non-constant
  meromorphic `f`, `Q(f)` is not identically zero on `U`, and by the identity theorem
  this is equivalent to `g = P(f) / Q(f)` in `F_{N, ℂ}`.)
-/

namespace OMA.S_mo_330131

open UpperHalfPlane

open scoped MatrixGroups

/-- The classical modular `j`-invariant `j(τ) = E₄(τ)³ / Δ(τ)` on the upper half-plane. -/
noncomputable def jInvariant (τ : ℍ) : ℂ :=
  ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ

/-- A function `f : ℍ → ℂ` is a modular function of level `N` (an element of `F_{N, ℂ}`) if it
is meromorphic in normal form on `ℍ`, invariant under the principal congruence subgroup `Γ(N)`,
and meromorphic at every cusp in the local parameter `q_N = exp(2πiτ / N)`. -/
def IsModularFunction (N : ℕ) (f : ℍ → ℂ) : Prop :=
  MeromorphicNFOn (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet ∧
  (∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ τ : ℍ, f (γ • τ) = f τ) ∧
  (∀ γ : SL(2, ℤ), MeromorphicAt (UpperHalfPlane.cuspFunction (N : ℝ) (fun τ => f (γ • τ))) 0)

/-- `g` is rationally expressible in terms of `f` over `ℂ` if there exist polynomials `P, Q ∈ ℂ[X]`
with `Q ≠ 0` such that `Q(f(z)) * g(z) = P(f(z))` on a nonempty open subset of the upper
half-plane. -/
def IsRationallyExpressible (g f : ℍ → ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
    ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ U ⊆ UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ z ∈ U,
        Q.eval (f (UpperHalfPlane.ofComplex z)) * g (UpperHalfPlane.ofComplex z) =
          P.eval (f (UpperHalfPlane.ofComplex z))

/-- Is the modular `j`-invariant always rationally expressible through every non-constant
modular function of any positive level `N`? -/
theorem main :
    ∀ (N : ℕ), 0 < N →
      ∀ (f : ℍ → ℂ),
        IsModularFunction N f →
        (∃ τ₁ τ₂ : ℍ, f τ₁ ≠ f τ₂) →
        IsRationallyExpressible jInvariant f := by
  sorry

end OMA.S_mo_330131
