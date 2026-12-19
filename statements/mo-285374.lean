import Mathlib

/-!
# Distributional de Rham cohomology with support in a closed set

Source: https://mathoverflow.net/questions/285374

Let X be a paracompact Hausdorff smooth manifold and A a closed subset. Does the
canonical comparison from the cohomology of the complex of real distributional
forms supported in A to the right derived functors of sections supported in A,
evaluated on the constant real sheaf, give an isomorphism in every degree?

We use U = X \\ A, so that U ranges over all open subsets. Distributional forms
are alternating distribution-valued coefficients in each chart, with the
distributional pullback rule on overlaps. The negative transpose of the
directional derivative defines differentiation of coefficients.

The target uses the shifted mapping cone of restriction from X to U.
Indeed the localization triangle for sections with support gives this model for
derived supported sections: the distributional de Rham sheaves resolve the
constant real sheaf by the Poincaré lemma from the question. Each term is fine
on X and on U, by multiplication by a smooth partition of unity. Both spaces
are paracompact, so the terms compute ordinary derived global sections there.
These facts identify the comparison with the inclusion z ↦ (z, 0) of the
kernel complex into the shifted cone. We express bijectivity by surjectivity
on cocycles modulo cone coboundaries and injectivity modulo coboundaries in
the kernel. Degree zero is automatic: a degree-zero cone cocycle is exactly
a supported closed zero-form, and there are no degree-zero boundaries.
The displayed conditions cover every positive degree, beginning with degree one.
-/

namespace OMA.S_mo_285374

open Set TopologicalSpace
open scoped Distributions Manifold ContDiff

universe u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type u} [TopologicalSpace X] [ChartedSpace E X]

abbrev Test (V : Opens E) := TestFunction V ℝ ⊤
abbrev Dist (V : Opens E) := Distribution V ℝ ⊤

def chartOpen (x : X) (U : Opens X) : Opens E :=
  ⟨(chartAt E x).target ∩ (chartAt E x).symm ⁻¹' (U : Set X),
    (chartAt E x).isOpen_inter_preimage_symm U.isOpen⟩

def changeChart (x y : X) : OpenPartialHomeomorph E E :=
  (chartAt E x).symm.trans (chartAt E y)

abbrev Forms (U : Opens X) (p : ℕ) :=
  (x : X) → E [⋀^Fin p]→ₗ[ℝ] Dist (chartOpen (E := E) x U)

open scoped Classical in
/-- The coordinate change uses the Jacobian of the inverse change on the test density. -/
def Compatible [FiniteDimensional ℝ E] {U : Opens X} {p : ℕ}
    (a : Forms (E := E) U p) : Prop :=
  ∀ (x y : X) (v : Fin p → E) (φ : Test (chartOpen (E := E) x U)),
    tsupport φ ⊆ (changeChart (E := E) x y).source →
    ∀ ψ : (Fin p → Fin (Module.finrank ℝ E)) → Test (chartOpen (E := E) y U),
    (∀ J t, ψ J t =
      if t ∈ (changeChart (E := E) x y).target then
        let q := (changeChart (E := E) x y).symm t
        φ q * |(fderiv ℝ (changeChart (E := E) x y).symm t).toLinearMap.det| *
          ∏ j, (Module.finBasis ℝ E).repr
            (fderiv ℝ (changeChart (E := E) x y) q (v j)) (J j)
      else 0) →
    a x v φ = ∑ J, a y ((Module.finBasis ℝ E) ∘ J) (ψ J)

noncomputable def differential {U : Opens X} {p : ℕ} (a : Forms (E := E) U p)
    (x : X) (v : Fin (p + 1) → E) : Dist (chartOpen (E := E) x U) :=
  ∑ j : Fin (p + 1), (-1 : ℝ) ^ j.val •
    Distribution.lineDerivCLM (v j) (a x (v ∘ j.succAbove))

def Closed {U : Opens X} {p : ℕ} (a : Forms (E := E) U p) : Prop :=
  ∀ x v, differential a x v = 0

def Derivative {U : Opens X} {p : ℕ} (a : Forms (E := E) U p)
    (b : Forms (E := E) U (p + 1)) : Prop :=
  ∀ x v, differential a x v = b x v

/-- The restriction pairs the larger-open distribution with the same test function. -/
def Restricts {U V : Opens X} {p : ℕ} (a : Forms (E := E) V p)
    (b : Forms (E := E) U p) : Prop :=
  ∀ (x : X) (v : Fin p → E) (φ : Test (chartOpen (E := E) x U)) (ψ : Test (chartOpen (E := E) x V)),
    (φ : E → ℝ) = (ψ : E → ℝ) → a x v ψ = b x v φ

def Boundary [FiniteDimensional ℝ E] {U : Opens X} :
    (p : ℕ) → Forms (E := E) U p → Prop
  | 0, a => a = 0
  | p + 1, a => ∃ b : Forms (E := E) U p, Compatible b ∧ Derivative b a

def Comparison [FiniteDimensional ℝ E] (U : Opens X) (p : ℕ) : Prop :=
  (∀ (a : Forms (E := E) (⊤ : Opens X) (p + 1)) (b : Forms (E := E) U p),
    Compatible a → Compatible b → Closed a →
    (∀ (x : X) (v : Fin (p + 1) → E)
      (φ : Test (chartOpen (E := E) x U)) (ψ : Test (chartOpen (E := E) x (⊤ : Opens X))),
      (φ : E → ℝ) = (ψ : E → ℝ) → a x v ψ = differential b x v φ) →
    ∃ (z : Forms (E := E) (⊤ : Opens X) (p + 1))
      (c : Forms (E := E) (⊤ : Opens X) p) (r : Forms (E := E) U p),
      Compatible z ∧ Closed z ∧ Restricts z (0 : Forms (E := E) U (p + 1)) ∧
      Compatible c ∧ Compatible r ∧ Derivative c (a - z) ∧
      Restricts c r ∧ Boundary p (r - b)) ∧
  (∀ (z : Forms (E := E) (⊤ : Opens X) (p + 1))
    (c : Forms (E := E) (⊤ : Opens X) p) (r : Forms (E := E) U p),
    Compatible z → Closed z → Restricts z (0 : Forms (E := E) U (p + 1)) →
    Compatible c → Compatible r → Derivative c z → Restricts c r → Boundary p r →
    ∃ w : Forms (E := E) (⊤ : Opens X) p,
      Compatible w ∧ Restricts w (0 : Forms (E := E) U p) ∧ Derivative w z)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [ParacompactSpace X]
      [IsManifold (modelWithCornersSelf ℝ E) ∞ X]
      (U : Opens X) (p : ℕ), Comparison (E := E) U p := by
  sorry

end OMA.S_mo_285374
