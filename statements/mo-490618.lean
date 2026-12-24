import Mathlib

/-!
# Archimedean dagger de Rham cohomology
Source: https://mathoverflow.net/questions/490618
Credit: @asieke

We work over ℝ or ℂ with all finite products of discs and annuli.
For radius R > 1 the disc has |x| < R and the annulus has
1/R < |x| < R. Use Laurent expansions in the basis x^a dlog(x_S)
in increasing wedge order. In disc directions aᵢ is nonnegative
and is strictly positive if i occurs in S. Thus the apparent poles
of the logarithmic basis cancel. Normal convergence means weighted
absolute summability on each smaller closed product. Real coefficients
give the model with real structure by complexification.

The dagger complex requires convergence on a strictly larger product.
We ask for the differential, a simultaneous contraction onto the constant
logarithmic forms on the annulus factors, and a quasi-isomorphism to
the ordinary open-product complex. Exactness is tested by the Laurent
coefficient of weight zero in every degree.
-/

namespace OMA.S_mo_490618
noncomputable section
open Finset

variable {n : ℕ} {K : Type*} [RCLike K]

abbrev Index (n : ℕ) := Fin n → ℤ
abbrev Series (n : ℕ) (K : Type*) := Index n → Finset (Fin n) → K

def weight (a : Index n) := ∑ i, (a i).natAbs

/-- A regular monomial on the disc factors, with arbitrary Laurent
powers on the annular factors U. -/
def Valid (U : Finset (Fin n)) (p : ℕ) (a : Index n) (S : Finset (Fin n)) :=
  S.card = p ∧ ∀ i, i ∉ U → 0 ≤ a i ∧ (i ∈ S → a i ≠ 0)

def Normal (r : ℝ) (ω : Series n K) : Prop :=
  ∀ S, Summable (fun a => ‖ω a S‖ * r ^ weight a)

def Analytic (U : Finset (Fin n)) (R : ℝ) (p : ℕ) (ω : Series n K) : Prop :=
  (∀ a S, ω a S ≠ 0 → Valid U p a S) ∧
  ∀ r : ℝ, 1 ≤ r → r < R → Normal r ω

def Dagger (U : Finset (Fin n)) (R : ℝ) (p : ℕ) (ω : Series n K) : Prop :=
  ∃ T : ℝ, R < T ∧ Analytic U T p ω

def sign (K : Type*) [RCLike K] (i : Fin n) (S : Finset (Fin n)) : K :=
  ∏ j ∈ S, if j < i then -1 else 1

/-- Termwise exterior derivative. -/
def d (ω : Series n K) : Series n K :=
  fun a S => ∑ i ∈ S, sign K i S * (a i : K) * ω a (S.erase i)

/-- Projection to the constant logarithmic forms. -/
def residue (ω : Series n K) : Series n K :=
  fun a S => if a = 0 then ω 0 S else 0

def ExactIn (F : Series n K → Prop) (ω : Series n K) :=
  ∃ η, F η ∧ d η = ω

theorem main :
    ∀ (K : Type*) [RCLike K] (n : ℕ) (U : Finset (Fin n)),
      (∀ ω η : Series n K, d (ω + η) = d ω + d η) ∧
      (∀ (c : K) (ω : Series n K), d (c • ω) = c • d ω) ∧
      (∀ ω : Series n K, d (d ω) = 0 ∧ residue (d ω) = 0 ∧ d (residue ω) = 0) ∧
      ∃ H : Series n K →ₗ[K] Series n K,
        (∀ ω, d (H ω) + H (d ω) = ω - residue ω) ∧
        (∀ (r : ℝ) (ω : Series n K), 1 ≤ r → Normal r ω → Normal r (H ω)) ∧
        ∀ (R : ℝ), 1 < R → ∀ (p : ℕ) (ω : Series n K),
          (Analytic U R p ω →
            Analytic U R (p+1) (d ω) ∧ Analytic U R (p-1) (H ω) ∧
            Dagger U R p (residue ω) ∧
            (d ω = 0 → ExactIn (Analytic U R (p-1)) (ω - residue ω))) ∧
          (Dagger U R p ω →
            Analytic U R p ω ∧ Dagger U R (p+1) (d ω) ∧ Dagger U R (p-1) (H ω) ∧
            (ExactIn (Analytic U R (p-1)) ω ↔ ExactIn (Dagger U R (p-1)) ω) ∧
            (d ω = 0 → (ExactIn (Dagger U R (p-1)) ω ↔ residue ω = 0))) := by
  sorry

end
end OMA.S_mo_490618
