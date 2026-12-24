import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Harmonicity criterion for an implicitly defined map

Source: https://mathoverflow.net/questions/339483

Use local coordinates around the source point and its image, taking the
coordinate frame orthonormal at the source point. The two Christoffel bilinear
maps are those of the given metrics at the respective points. In these
coordinates the tension is the trace of the second coordinate derivative,
plus the target Christoffel term, minus the source Christoffel term transported
by the first derivative. Both Christoffel maps below are arbitrary, so normal
coordinates or flat metrics are not required.

Let (D) be the first derivative of the defining function on the product,
(A) its invertible target partial derivative, and (V(v)=-A^{-1}D(v,0)).
The criterion in the conclusion uses only the first and second derivatives
of the defining function at the graph point, (A^{-1}), and the given
Christoffel maps. The level-set hypothesis holds in a neighborhood of the
source point. Local coordinate representatives can be extended with a cutoff
equal to one near that point before applying the Euclidean formulation.
-/

open Filter
open scoped Topology BigOperators

namespace OMA.S_mo_339483

abbrev Model (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Christoffel (d : ℕ) := Model d →L[ℝ] Model d →L[ℝ] Model d

noncomputable def axis {m : ℕ} (i : Fin m) : Model m :=
  EuclideanSpace.basisFun (Fin m) ℝ i

def graphMap {m n : ℕ} (φ : Model m → Model n) (x : Model m) : Model m × Model n :=
  (x, φ x)

noncomputable def velocity {m n : ℕ}
    (D : (Model m × Model n) →L[ℝ] Model n) (A : Model n ≃L[ℝ] Model n)
    (v : Model m) : Model n := -A.symm (D (v, 0))

noncomputable def tension {m n : ℕ} (φ : Model m → Model n)
    (ΓM : Christoffel m) (ΓN : Christoffel n) (x : Model m) : Model n :=
  ∑ i : Fin m, let e := axis i
    let b := fderiv ℝ φ x e
    fderiv ℝ (fderiv ℝ φ) x e e + ΓN b b - fderiv ℝ φ x (ΓM e e)

noncomputable def criterion {m n : ℕ} (G : Model m × Model n → Model n)
    (z : Model m × Model n) (A : Model n ≃L[ℝ] Model n)
    (ΓM : Christoffel m) (ΓN : Christoffel n) : Model n :=
  ∑ i : Fin m, let e := axis i
    let b := velocity (fderiv ℝ G z) A e
    fderiv ℝ (fderiv ℝ G) z (e, b) (e, b) - fderiv ℝ G z (ΓM e e, ΓN b b)

theorem main : ∀ {m n : ℕ} (G : Model m × Model n → Model n)
    (φ : Model m → Model n) (x : Model m)
    (A : Model n ≃L[ℝ] Model n) (ΓM : Christoffel m) (ΓN : Christoffel n),
    ContDiff ℝ 2 G → ContDiff ℝ 2 φ →
    (∀ᶠ y in 𝓝 x, G (graphMap φ y) = 0) →
    (∀ w, fderiv ℝ G (graphMap φ x) (0, w) = A w) →
    (tension φ ΓM ΓN x = 0 ↔ criterion G (graphMap φ x) A ΓM ΓN = 0) := by sorry

end OMA.S_mo_339483
