import Mathlib

/-!
# Electric and magnetic potentials cannot both be regular where sources live

Source: https://mathoverflow.net/questions/388985
Credit: @pankajarm

The question proposes the naive action (eq.2em), with an electric gauge 1-form A
and a magnetic (dual) gauge 1-form V tied by the constraint dA = ⋆dV, and asks
whether A and V can be local variables at the same time when both electric and
magnetic sources are present, or whether singularities are unavoidable.

We answer the classical local part: no. On any open region of four-dimensional
spacetime on which both potentials are twice continuously differentiable and the
constraint F = dA = ⋆dV holds, the Maxwell equations dF = (magnetic source) and
d⋆F = (electric source) force both sources to vanish on that region. So with both
kinds of charge present, at least one of the two potentials must fail to be
regular (Dirac strings, patching) somewhere where the sources are.

Reading choices. Spacetime is the coordinate space with four real coordinates,
which covers any chart of a spacetime and any local trivialization of a U(1)
bundle, where the curvature of an abelian connection is the exterior derivative
of its local 1-form. Sources enter as 3-forms (the duals of the electric and
magnetic current 1-forms), each vanishing exactly when its current does, and all
overall signs in the equations are absorbed into them. The Hodge star on 2-forms
is allowed to be ANY pointwise linear automorphism of the 2-covectors obeying
the Lorentzian identity ⋆⋆ = -1, which includes the Hodge star of every
Lorentzian metric; no regularity of the star in the point is assumed.
Behaviour outside the region is unrestricted.
-/

namespace OMA.S_mo_388985

/-- Points of a four-dimensional coordinate patch. -/
abbrev Pt := Fin 4 → ℝ

/-- Alternating k-covectors at a point of the patch. -/
abbrev Covec (k : ℕ) := Pt [⋀^Fin k]→L[ℝ] ℝ

/-- A (not necessarily smooth) differential k-form on the patch. -/
abbrev KForm (k : ℕ) := Pt → Covec k

/-- A pointwise duality operator on 2-forms squaring to minus one on the region,
as the Hodge star of a Lorentzian metric does. -/
def LorentzStar (W : Set Pt) (hs : Pt → (Covec 2 ≃ₗ[ℝ] Covec 2)) : Prop :=
  ∀ p ∈ W, ∀ ω : Covec 2, hs p (hs p ω) = -ω

/-- The curvature F is simultaneously the field strength dA of the electric
potential and the dual ⋆dV of the field strength of the magnetic potential. -/
def DualPotentials (W : Set Pt) (hs : Pt → (Covec 2 ≃ₗ[ℝ] Covec 2))
    (A V : KForm 1) (F : KForm 2) : Prop :=
  (∀ p ∈ W, F p = extDerivWithin A W p) ∧
  (∀ p ∈ W, F p = hs p (extDerivWithin V W p))

/-- Maxwell equations with magnetic source dF = Jm and electric source d⋆F = Je. -/
def MaxwellWithSources (W : Set Pt) (hs : Pt → (Covec 2 ≃ₗ[ℝ] Covec 2))
    (F : KForm 2) (Je Jm : KForm 3) : Prop :=
  (∀ p ∈ W, extDerivWithin F W p = Jm p) ∧
  (∀ p ∈ W, extDerivWithin (fun q => hs q (F q)) W p = Je p)

/-- If both potentials are C² on an open region and satisfy the constraint of the
naive dyonic action, then both electric and magnetic sources vanish there. -/
theorem main :
    ∀ (W : Set Pt), IsOpen W →
    ∀ (hs : Pt → (Covec 2 ≃ₗ[ℝ] Covec 2)), LorentzStar W hs →
    ∀ (A V : KForm 1), ContDiffOn ℝ 2 A W → ContDiffOn ℝ 2 V W →
    ∀ (F : KForm 2) (Je Jm : KForm 3),
      DualPotentials W hs A V F → MaxwellWithSources W hs F Je Jm →
      (∀ p ∈ W, Je p = 0) ∧ (∀ p ∈ W, Jm p = 0) := by
  sorry

end OMA.S_mo_388985
