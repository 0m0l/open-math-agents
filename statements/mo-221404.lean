import Mathlib

/-!
# The local compact negative Sobolev embedding in dimension two

Source: https://mathoverflow.net/questions/221404

A locally bounded family has bounded absolute integrals on each compact
subset of the open set. The local negative Sobolev topology is defined by
uniform convergence on the unit smooth Sobolev test balls of relatively
compact open subdomains. The maximum of the function and derivative norms
is equivalent to the usual Sobolev norm. The test functions are extended
by zero, so both norms can be computed on the plane.

The coordinate for each subdomain uses the uniform closure of the
restrictions of the unit tests. The original tests are dense there, so
the supremum norm of two continuous pairings is the same as their
supremum difference over the original tests. Uniform limits extend to
the corresponding completed Sobolev test spaces by density. The
linearity and restriction identities are preserved by pointwise limits
on smooth tests.
-/

noncomputable section
namespace OMA.S_mo_221404

open MeasureTheory Set BoundedContinuousFunction
open scoped ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Relatively compact open subdomains are the indices of the local Sobolev topology. -/
def Subdomain (Ω : Set Plane) :=
  {U : Set Plane // IsOpen U ∧ IsCompact (closure U) ∧ closure U ⊆ Ω}

abbrev Region {Ω : Set Plane} (U : Subdomain Ω) := closure U.val

instance {Ω : Set Plane} (U : Subdomain Ω) : CompactSpace (Region U : Set Plane) :=
  isCompact_iff_compactSpace.mp U.property.2.1

/-- The unit ball for the maximum of the two first-order Sobolev norm components,
on smooth tests extended by zero to the plane. -/
def Test (U : Set Plane) (q : ℝ) :=
  {φ : Plane → ℝ // ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
    eLpNorm φ (ENNReal.ofReal q) volume ≤ 1 ∧
    eLpNorm (fderiv ℝ φ) (ENNReal.ofReal q) volume ≤ 1}

def restrictTest {Ω : Set Plane} (U : Subdomain Ω) {q : ℝ} (φ : Test U.val q) :
    (Region U : Set Plane) →ᵇ ℝ :=
  mkOfCompact ⟨fun x ↦ φ.val x, φ.property.1.continuous.comp continuous_subtype_val⟩

def TestClosure {Ω : Set Plane} (U : Subdomain Ω) (q : ℝ) :
    Set ((Region U : Set Plane) →ᵇ ℝ) :=
  closure (range (restrictTest U (q := q)))

def testPoint {Ω : Set Plane} (U : Subdomain Ω) {q : ℝ} (φ : Test U.val q) :
    TestClosure U q :=
  ⟨restrictTest U φ, subset_closure (mem_range_self φ)⟩

/-- The canonically induced local pairings of any locally bounded family
have compact closure for the local negative Sobolev topology. -/
theorem main :
    ∀ (Ω : Set Plane) (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    (p q : ℝ) (hp : 1 < p) (hp₂ : p < 2) (hpq : p.HolderConjugate q)
    (B : Set (Plane → ℝ))
    (hB : ∀ f ∈ B, ∀ K ⊆ Ω, IsCompact K → IntegrableOn f K volume)
    (hM : ∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ, ∀ f ∈ B, (∫ x in K, ‖f x‖) ≤ M),
    ∃ F : B → (∀ U : Subdomain Ω, TestClosure U q →ᵇ ℝ),
      (∀ (f : B) (U : Subdomain Ω) (φ : Test U.val q),
          F f U (testPoint U φ) = ∫ x in Region U, f.val x * φ.val x) ∧
        IsCompact (closure (range F)) := by sorry

end OMA.S_mo_221404
