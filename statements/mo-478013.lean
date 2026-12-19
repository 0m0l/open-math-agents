import Mathlib

/-!
# Computing the second Vassiliev invariant only using the configuration spaces of triples and quadruples of points on a knot

Source: https://mathoverflow.net/questions/478013
Credit: @bufoproover

For a smooth knot γ : S¹ → ℝ³, write out the scalar coordinate integrands
in Polyak–Viro's Corollary 5.D. The original triple configuration integral
has an independent point z in ℝ³ distinct from the three knot points.
The requested formula uses only knot positions, their first derivatives,
and, in the triple terms, a real parameter along a line determined by
two of the knot points.

Use the smooth real lift of γ for S¹ = ℝ/ℤ. Its derivative is nowhere
zero, and two parameters have the same image exactly when they differ
by an integer. Coordinates 0, 1, 2, 3 stand for (t₁,t₂,t₃,t₄) on
0 < t₁ < t₂ < t₃ < t₄ < 1, and for (t₁,t₂,t₃,t) on
0 < t₁ < t₂ < t₃ < 1. Write xᵢ = γ(tᵢ). The quadruple sphere arguments
are x₁ − x₃ and x₄ − x₂, with orientation dt₁ ∧ dt₂ ∧ dt₃ ∧ dt₄.

For the triple terms the three arrows are x₁ − z, z − x₂, x₃ − z.
When two of their sphere directions coincide, take the wedge for the
common direction and the remaining arrow. The three slices use
z = x₂ + t(x₁ − x₂), z = x₂ + t(x₃ − x₂), and z = x₁ + t(x₃ − x₁),
respectively. The first two have 0 < t < 1; the last has t < 0 or 1 < t.
The line is oriented in the common arrow direction after the three knot
coordinates. Relative to the vector pairs displayed in the post, the
two bounded slices each contribute a minus sign in positive coordinate
measure. On the exterior slice, both the common arrow and the line
orientation reverse between the two rays, so there is no net extra sign.

Use the outward sphere area form of total area 4π, pulled back by radial
normalization, as in the displayed form to be expanded. With unit-mass
sphere forms the entire sum is divided by (4π)². A density is extended by
zero when a sphere argument vanishes. This cannot occur in the quadruple
domain and occurs at most at one line parameter for each fixed triple
in each slice. The integrals are Lebesgue set integrals in the indicated
coordinates, with weight 1 on the quadruple term and 1/2 on each triple
term. A solution gives the densities term by term and the assembled
scalar integral; the numerical trefoil example motivates the request
but is not a restriction on γ.
-/

namespace OMA.S_mo_478013

open MeasureTheory
open scoped BigOperators Matrix

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def quadruples : Set (E 4) :=
  {q | 0 < q 0 ∧ q 0 < q 1 ∧ q 1 < q 2 ∧ q 2 < q 3 ∧ q 3 < 1}

def triplesWith (J : Set ℝ) : Set (E 4) :=
  {q | 0 < q 0 ∧ q 0 < q 1 ∧ q 1 < q 2 ∧ q 2 < 1 ∧ q 3 ∈ J}

noncomputable def det3 (a b c : E 3) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin 3 => (![a, b, c] : Fin 3 → E 3) j i)

noncomputable def spherePullback (v : E 4 → E 3) (q a b : E 4) : ℝ :=
  let n : E 4 → E 3 := fun p => NormedSpace.normalize (v p)
  det3 (n q) ((fderiv ℝ n q) a) ((fderiv ℝ n q) b)

noncomputable def wedgeDensity (v w : E 4 → E 3) (q : E 4) : ℝ :=
  let e : Fin 4 → E 4 := fun i => EuclideanSpace.single i (1 : ℝ)
  (∑ σ : Equiv.Perm (Fin 4),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      spherePullback v q (e (σ 0)) (e (σ 1)) *
      spherePullback w q (e (σ 2)) (e (σ 3))) / 4

noncomputable def sliceDensity (z common remaining : E 4 → E 3) (q : E 4) : ℝ :=
  let tangent := (fderiv ℝ z q) (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
  if 0 < inner ℝ (common q) tangent then
    wedgeDensity common remaining q
  else
    -wedgeDensity common remaining q

noncomputable def gaussFactor (v a b : E 3) : ℝ :=
  det3 v a b / ‖v‖ ^ (3 : ℕ)

noncomputable def configurationIntegral (f₄ f₁ f₂ f₃ : E 4 → ℝ) : ℝ :=
  (∫ q in quadruples, f₄ q) +
    (1 / 2 : ℝ) * (∫ q in triplesWith (Set.Ioo 0 1), f₁ q) +
    (1 / 2 : ℝ) * (∫ q in triplesWith (Set.Ioo 0 1), f₂ q) +
    (1 / 2 : ℝ) * (∫ q in triplesWith (Set.Iio 0 ∪ Set.Ioi 1), f₃ q)

theorem main :
    ∀ γ : ℝ → E 3,
    ContDiff ℝ (↑(⊤ : ENat)) γ →
    (∀ s : ℝ, deriv γ s ≠ 0) →
    (∀ s u : ℝ, γ s = γ u ↔ ∃ k : ℤ, s - u = (k : ℝ)) →
    let x (q : E 4) (i : Fin 4) := γ (q i)
    let d (q : E 4) (i : Fin 4) := deriv γ (q i)
    let v₄ (q : E 4) := x q 0 - x q 2
    let w₄ (q : E 4) := x q 3 - x q 1
    let v₁ (q : E 4) := x q 0 - x q 1
    let w₁ (q : E 4) := x q 1 - x q 2 + q 3 • v₁ q
    let v₂ (q : E 4) := x q 1 - x q 2
    let w₂ (q : E 4) := x q 0 - x q 1 + q 3 • v₂ q
    let v₃ (q : E 4) := x q 2 - x q 0
    let w₃ (q : E 4) := x q 0 - x q 1 + q 3 • v₃ q
    let z₁ (q : E 4) := x q 1 + q 3 • v₁ q
    let z₂ (q : E 4) := x q 1 - q 3 • v₂ q
    let z₃ (q : E 4) := x q 0 + q 3 • v₃ q
    let f₄ := wedgeDensity v₄ w₄
    let f₁ := sliceDensity z₁ (fun q => x q 0 - z₁ q) (fun q => x q 2 - z₁ q)
    let f₂ := sliceDensity z₂ (fun q => z₂ q - x q 1) (fun q => x q 0 - z₂ q)
    let f₃ := sliceDensity z₃ (fun q => x q 0 - z₃ q) (fun q => z₃ q - x q 1)
    let k₄ (q : E 4) :=
      -(gaussFactor (v₄ q) (d q 0) (-d q 2) *
        gaussFactor (w₄ q) (-d q 1) (d q 3))
    let k₁ (q : E 4) :=
      -(gaussFactor (v₁ q) (d q 0) (-d q 1) *
        gaussFactor (w₁ q) (-d q 2) (v₁ q))
    let k₂ (q : E 4) :=
      -(gaussFactor (v₂ q) (d q 1) (-d q 2) *
        gaussFactor (w₂ q) (d q 0) (v₂ q))
    let k₃ (q : E 4) :=
      -(gaussFactor (v₃ q) (-d q 0) (d q 2) *
        gaussFactor (w₃ q) (-d q 1) (v₃ q))
    Set.EqOn f₄ k₄ quadruples ∧
      Set.EqOn f₁ k₁ (triplesWith (Set.Ioo 0 1)) ∧
      Set.EqOn f₂ k₂ (triplesWith (Set.Ioo 0 1)) ∧
      Set.EqOn f₃ k₃ (triplesWith (Set.Iio 0 ∪ Set.Ioi 1)) ∧
      configurationIntegral f₄ f₁ f₂ f₃ = configurationIntegral k₄ k₁ k₂ k₃ := by
  sorry

end OMA.S_mo_478013
