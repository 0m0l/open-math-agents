import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Choose

/-!
Source: https://mathoverflow.net/questions/247274
Credit: @Kay0k1

Plancherel reduction for an arbitrary parabolic P with Levi quotient
L = MA, kernel N and splitting s. Given Levi Plancherel data W, the
formula is the direct integral over the Levi spectrum of normalized
parabolic inductions with the Levi multiplicity spaces retained. In
particular the input is the full regular spectrum of MA, not just its
discrete part. Each spectral fiber H can include multiplicity (and may
be realized inside a fixed ambient space). The action rho uses inverse
left translation. The weight d is the square root of the parabolic
modulus; we write the covariance with d on the left.

This is a test-function version. We prove a bijection onto covariant
spectral sections with slices in the Levi transform range, equivariance
for G, and the squared norm formula with spectral integral outermost.
The compact-picture measure on G/N is written in K,L coordinates with
d squared density. Levi Plancherel, the integration coordinates, joint
measurability and passage from test functions to Hilbert completions are
inputs or outside scope; no irreducibility of the inductions is assumed.
-/

namespace OMA.S_mo_247274

open MeasureTheory

variable {G L S H : Type} [Group G] [Group L] [NormedAddCommGroup H] [NormedSpace ℂ H]

structure Levi (G L S H : Type) [Group G] [Group L] [NormedAddCommGroup H]
    [NormedSpace ℂ H] where
  P : Subgroup G
  q : P →* L
  s : L →* P
  split : ∀ l, q (s l) = l
  d : L →* ℂ
  D : Submodule ℂ (L → ℂ)
  W : (L → ℂ) →ₗ[ℂ] (S → H)
  rho : S → L → H → H
  stable : ∀ l (u : L → ℂ), u ∈ D → (fun t => u (l * t)) ∈ D
  faithful : Set.InjOn W D
  intertwine : ∀ l (u : L → ℂ), u ∈ D →
    ∀ z, W (fun t => u (l * t)) z = rho z l (W u z)

variable (A : Levi G L S H)

def slice (f : G → ℂ) (g : G) (l : L) := A.d l * f (g * (A.s l).val)

def Source (f : G → ℂ) :=
  (∀ g (p : A.P), A.q p = 1 → f (g * p.val) = f g) ∧
  ∀ g, slice A f g ∈ A.D

def Target (U : G → S → H) :=
  (∀ g, ∃ u ∈ A.D, A.W u = U g) ∧
  ∀ g (p : A.P) z, A.d (A.q p) • U (g * p.val) z = A.rho z (A.q p) (U g z)

def transform (f : G → ℂ) (g : G) := A.W (slice A f g)

theorem main :
    ∀ (G L S H : Type) [Group G] [Group L] [NormedAddCommGroup H] [NormedSpace ℂ H]
      (A : Levi G L S H),
    Set.BijOn (transform A) (Source A) (Target A) ∧
    (∀ (f : G → ℂ) (h g : G), transform A (fun x => f (h⁻¹ * x)) g =
      transform A f (h⁻¹ * g)) ∧
    ∀ (K : Type) [MeasurableSpace K] [MeasurableSpace L] [MeasurableSpace S]
      (κ : Measure K) (μ : Measure L) (ν : Measure S) [SFinite κ] [SFinite ν]
      (k : K → G),
      (∀ u ∈ A.D, (∫⁻ l, ‖u l‖ₑ ^ 2 ∂μ) = ∫⁻ z, ‖A.W u z‖ₑ ^ 2 ∂ν) →
      ∀ f, Source A f →
        AEMeasurable (fun p : K × S => ‖transform A f (k p.1) p.2‖ₑ ^ 2) (κ.prod ν) →
        (∫⁻ t, ∫⁻ l, ‖slice A f (k t) l‖ₑ ^ 2 ∂μ ∂κ) =
          ∫⁻ z, ∫⁻ t, ‖transform A f (k t) z‖ₑ ^ 2 ∂κ ∂ν := by
  sorry

end OMA.S_mo_247274
