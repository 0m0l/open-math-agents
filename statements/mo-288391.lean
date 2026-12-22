import Mathlib

/-!
# How do I obtain the first fundamental form in terms of the arclength and unit normal of an arbitrary ray in the real plane?

Source: https://mathoverflow.net/questions/288391
Credit: @bufoproover

The question asks how to obtain the first fundamental form in ray coordinates
for the wave equation `u_xx + u_zz = (1 / V(x,z)^2) u_tt`, where `V` is given
in Cartesian coordinates. The ray `Ω` need not be straight. Write it as the
image of a unit-speed curve `γ` on a nondegenerate interval `I` of nonnegative
arclengths, with `s = 0` at the initial point at time `t = 0`. Derivatives in
`s` are taken within `I`, including at any endpoint in `I`.

Choose a differentiable unit normal field `N` perpendicular to the unit
tangent `T`. The offset `n` is a signed real distance in the direction `N(s)`,
and the map to Cartesian coordinates is `F(s,n) = γ(s) + n N(s)`. In the
terminology of the question, a point is irregular if two distinct pairs in
`I × ℝ` map to it, and the regularity region is the complement of those points.
The identity below is for the pointwise pullback by `F`; it does not assert
that `F` provides an inverse coordinate chart.

For every `s ∈ I` and every real `n`, `ds`, and `dn`, let `dr²` be the
squared Euclidean length of the differential of `F` applied to `(ds,dn)`.
For an arbitrary curve, the first fundamental form is
`dr² = (1 - n κ(s))² ds² + dn²`, where `κ(s)` is the inner product of
the arclength derivative of `T` with `N(s)`.

The formula quoted in the question is `dr² = h² ds² + dn²`, with
`h = 1 + (n / v) v_n`, `v = V(F(s,0))`, and `v_n` the derivative at
`a = 0` of `a ↦ V(F(s,a))`. This version is for a physical ray, not for
an arbitrary curve in an unrelated speed field. For this specialization,
assume that `V` is differentiable and nonzero at the ray point and that
Fermat's equation holds there: the arclength derivative of `T / v` is
the Cartesian gradient of `1 / V` at `γ(s)`.
-/

namespace OMA.S_mo_288391

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main :
    ∀ (I : Set ℝ) (γ N : ℝ → Plane),
      Convex ℝ I →
      (0 : ℝ) ∈ I →
      I ⊆ Set.Ici 0 →
      UniqueDiffOn ℝ I →
      DifferentiableOn ℝ γ I →
      DifferentiableOn ℝ (derivWithin γ I) I →
      DifferentiableOn ℝ N I →
      (∀ s ∈ I, ‖derivWithin γ I s‖ = 1) →
      (∀ s ∈ I, ‖N s‖ = 1) →
      (∀ s ∈ I, inner ℝ (derivWithin γ I s) (N s) = 0) →
      let T := derivWithin γ I
      let F := fun p : ℝ × ℝ => γ p.1 + p.2 • N p.1
      ∀ s ∈ I, ∀ n ds dn : ℝ,
        let κ := inner ℝ (derivWithin T I s) (N s)
        let dr2 := ‖fderivWithin ℝ F (Set.prod I (Set.univ : Set ℝ)) (s, n) (ds, dn)‖ ^ 2
        (dr2 = (1 - n * κ) ^ 2 * ds ^ 2 + dn ^ 2) ∧
          (∀ V : Plane → ℝ,
            let v := V (γ s)
            let vn := deriv (fun a : ℝ => V (F (s, a))) 0
            v ≠ 0 →
            DifferentiableAt ℝ V (γ s) →
            HasDerivWithinAt (fun u : ℝ => (V (γ u))⁻¹ • T u)
              (gradient (fun x : Plane => (V x)⁻¹) (γ s)) I s →
            dr2 = (1 + n / v * vn) ^ 2 * ds ^ 2 + dn ^ 2) := by
  sorry

end OMA.S_mo_288391
