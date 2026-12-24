import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Sobolev spaces from a Plancherel transform
Source: https://mathoverflow.net/questions/81274
See https://mathoverflow.net/a/172123 and P. Górka & E. G. Reyes,
Sobolev spaces on locally compact abelian groups and the bosonic
string equation, doi:10.1017/S1446788714000433.

For a locally compact abelian G, take X=G and Y=its Pontryagin
dual with Plancherel measures. F is the L² Fourier transform supplied
in the question. Choose a measurable length γ on Y and, for s≥0,
m=(1+γ²)^(s/2). No canonical choice is necessary. Even subadditivity
is unnecessary for the following Hilbert space construction. It works
equally for a spectral transform diagonalizing a nonnegative operator.

Use the graph below for the weighted transform on H^s. We prove that
it identifies this domain bijectively with L²(Y), so pulling back the
L² inner product gives a complete space. The second assertion solves
the Bessel equation F⁻¹(m Fu)=h for arbitrary L² data, with a
contractive L² estimate. For s=2 and γ² the Laplacian symbol this
is the resolvent equation. No scalar group Fourier transform is
postulated for general nonabelian groups.
-/

open MeasureTheory
namespace OMA.S_mo_81274

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

def Graph (F : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (m : Y → ℂ)
    (u : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : Prop :=
  ∀ᵐ y ∂ν, m y * F u y = g y

def Sobolev (F : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (m : Y → ℂ) :=
  {u | ∃ g, Graph F m u g}

theorem main : ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (F : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    (m : Y → ℂ), Measurable m → (∀ᵐ y ∂ν, 1 ≤ ‖m y‖) →
    (∃ e : Sobolev F m ≃ Lp ℂ 2 ν, ∀ u, Graph F m u.val (e u)) ∧
    ∀ h : Lp ℂ 2 μ, ∃ u, Graph F m u (F h) ∧ ‖u‖ ≤ ‖h‖ ∧
      ∀ v, Graph F m v (F h) → v = u := by
  sorry

end OMA.S_mo_81274
