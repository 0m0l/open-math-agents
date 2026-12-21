import Mathlib

/-!
# Realise a deformation of a complex singular complete intersection of dimension zero as a real variety

Source: https://mathoverflow.net/questions/487738
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.

## The question

Let `(X,0)` be a singular zero-dimensional complete intersection germ in `(ℂⁿ,0)`. Is there, for every
such `(X,0)`, an isomorphic (biholomorphic) ICIS `(X̄,0)` with real equations admitting a real smooth
deformation whose (nearby) fibre points are all real?

## Conventions of the formalization

* A germ of holomorphic function at `0 ∈ ℂⁿ` is a convergent power series (`IsConvergent`).
  The germ `(X,0) = V(f₁,…,fₙ) ⊆ (ℂⁿ,0)` is given by `n` convergent power series vanishing at `0`
  (complete intersection: `n` equations in `ℂⁿ`).
* Its local algebra is `LocalAlgebra f = ℂ[[x₁,…,xₙ]] ⧸ (f₁,…,fₙ)`. `(X,0)` has dimension zero iff this
  algebra is finite dimensional; then it equals `ℂ{x}/(f)` (the ideal contains a power of the maximal
  ideal), and two complex space germs are isomorphic (biholomorphic) iff their local algebras are
  isomorphic as `ℂ`-algebras. A zero-dimensional germ is singular iff its local algebra is not `ℂ`,
  i.e. has dimension `≥ 2`.
* `(X̄,0) ⊆ (ℂᵐ,0)` has real equations: `g₁,…,gₘ` are convergent power series with real coefficients.
* A real deformation of `X̄` with `k` real parameters `t` is given by convergent real power series
  `G₁,…,Gₘ` in `(y,t)` with `G(y,0) = g(y)`. It is a real smoothing whose points are all real if, for
  every small `ε > 0`, some real parameter `t` with `‖t‖ < ε` has a fibre `{G(·,t) = 0}` inside the
  `ε`-ball of `ℂᵐ` consisting of exactly `μ = dim_ℂ (local algebra)` points (the Milnor number /
  multiplicity), all of them real and nondegenerate (so the fibre is smooth).
-/

namespace OMA.S_mo_487738

open MvPowerSeries

/-- `P ∈ ℂ[[x]]` is a convergent power series (an element of `ℂ{x}`): it converges absolutely on
the polydisc of some positive radius `r`. -/
def IsConvergent {σ : Type} (P : MvPowerSeries σ ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Summable fun α : σ →₀ ℕ => ‖coeff α P‖ * r ^ α.degree

/-- The value `∑_α P_α w^α` of a power series `P` at the point `w`. -/
noncomputable def evalAt {σ : Type} (P : MvPowerSeries σ ℂ) (w : σ → ℂ) : ℂ :=
  ∑' α : σ →₀ ℕ, coeff α P * α.prod fun i e => w i ^ e

/-- A real power series viewed as a complex one. -/
noncomputable def complexify {σ : Type} (P : MvPowerSeries σ ℝ) : MvPowerSeries σ ℂ :=
  MvPowerSeries.map Complex.ofRealHom P

/-- The local algebra `ℂ[[x₁,…,xₙ]] ⧸ (f₁,…,fₙ)` of the germ at `0` cut out by `f`. -/
abbrev LocalAlgebra {n : ℕ} (f : Fin n → MvPowerSeries (Fin n) ℂ) : Type :=
  MvPowerSeries (Fin n) ℂ ⧸ Ideal.span (Set.range f)

/-- `f` defines a singular zero-dimensional complete intersection germ `(X,0) ⊆ (ℂⁿ,0)`. -/
def IsSingularZeroDimICIS {n : ℕ} (f : Fin n → MvPowerSeries (Fin n) ℂ) : Prop :=
  (∀ i, IsConvergent (f i)) ∧ (∀ i, constantCoeff (f i) = 0) ∧
    Module.Finite ℂ (LocalAlgebra f) ∧ 2 ≤ Module.finrank ℂ (LocalAlgebra f)

/-- The map `z ↦ (G₁(z,t),…,Gₘ(z,t))` on `ℂᵐ`, for a real parameter value `t`. -/
noncomputable def fibreMap {m k : ℕ} (G : Fin m → MvPowerSeries (Fin m ⊕ Fin k) ℝ)
    (t : Fin k → ℝ) (z : Fin m → ℂ) : Fin m → ℂ :=
  fun i => evalAt (complexify (G i)) (Sum.elim z fun j => (t j : ℂ))

/-- The real equations `g` admit a real deformation `G` (with `k` real parameters, `G(y,0) = g(y)`)
whose fibres over arbitrarily small real parameters consist, near `0`, of exactly `μ` points, all
real and nondegenerate. -/
def HasTotallyRealSmoothing {m : ℕ} (g : Fin m → MvPowerSeries (Fin m) ℝ) (μ : ℕ) : Prop :=
  ∃ (k : ℕ) (G : Fin m → MvPowerSeries (Fin m ⊕ Fin k) ℝ),
    (∀ i (α : Fin m →₀ ℕ), coeff (α.mapDomain Sum.inl) (G i) = coeff α (g i)) ∧
    ∃ r : ℝ, 0 < r ∧
      (∀ i, ∀ w : Fin m ⊕ Fin k → ℂ, ‖w‖ < r →
        Summable fun α : Fin m ⊕ Fin k →₀ ℕ =>
          coeff α (complexify (G i)) * α.prod fun j e => w j ^ e) ∧
      ∀ ε : ℝ, 0 < ε → ε < r → ∃ t : Fin k → ℝ, ‖t‖ < ε ∧
        {z : Fin m → ℂ | ‖z‖ < ε ∧ fibreMap G t z = 0}.encard = μ ∧
        ∀ z : Fin m → ℂ, ‖z‖ < ε → fibreMap G t z = 0 →
          (∀ j, (z j).im = 0) ∧ (fderiv ℂ (fibreMap G t) z).IsInvertible

/-- Every singular zero-dimensional complete intersection germ `(X,0) ⊆ (ℂⁿ,0)` is isomorphic to an
ICIS `(X̄,0) ⊆ (ℂᵐ,0)` with real equations admitting a real smoothing whose points are all real. -/
theorem main :
    ∀ (n : ℕ) (f : Fin n → MvPowerSeries (Fin n) ℂ), IsSingularZeroDimICIS f →
      ∃ (m : ℕ) (g : Fin m → MvPowerSeries (Fin m) ℝ),
        (∀ i, IsConvergent (complexify (g i))) ∧ (∀ i, constantCoeff (g i) = 0) ∧
        Nonempty (LocalAlgebra f ≃ₐ[ℂ] LocalAlgebra fun i => complexify (g i)) ∧
        HasTotallyRealSmoothing g (Module.finrank ℂ (LocalAlgebra f)) := by
  sorry

end OMA.S_mo_487738
