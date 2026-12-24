import Mathlib

/-!
# Vanishing of a global sections space

Source: https://mathoverflow.net/questions/337274

Let X be an integral projective variety of degree δ in projective n-space over a field k.
Let x be a regular k-rational point, π the blow-up at x, E its exceptional divisor, and H
a hyperplane section. The question asks for a bound of order O_{δ,n}(d) above which
H⁰(Ẋ, dπ*H − mE) vanishes, for natural numbers d and m.

We use the equivalent description by sections of O_X(d) vanishing to order at least m at x.
For a regular point, the direct image of O(−mE) is the m-th power of the point ideal.
In dimension zero and for m > 0, both spaces are zero as well.

Here the projective variety is represented by the projective closure of its affine germ in
the completed local ring k[[T₁,…,Tᵣ]], where r = dim X. After a projective change of
coordinates, x = [1:0:…:0], and r of the affine coordinate functions can be chosen as
formal parameters. The tuple a gives the images of the normalized homogeneous coordinates
in this ring. Its homogeneous relations are exactly those of X, since the local ring
of the integral variety injects into its completion.

The affine coordinate chart where aᵢ is nonzero has coordinate ring
k[aⱼ/aᵢ : 0 ≤ j ≤ n]. A section represented by f in the trivialization at a₀ is
regular on this chart precisely when f/aᵢ^d belongs to that ring. This chart condition
includes all global sections, even when they are not restrictions of degree-d ambient
polynomials. Degree is expressed by the leading coefficient δ/r! of the Hilbert
polynomial of the global sections of O_X(t).
-/

namespace OMA.S_mo_337274

abbrev Series (k : Type) (r : ℕ) := MvPowerSeries (Fin r) k

noncomputable def chart {k : Type} [Field k] {n r : ℕ}
    (a : Fin (n + 1) → Series k r) (i : Fin (n + 1)) :
    Subalgebra k (FractionRing (Series k r)) :=
  Algebra.adjoin k (Set.range fun j =>
    algebraMap (Series k r) (FractionRing (Series k r)) (a j) /
    algebraMap (Series k r) (FractionRing (Series k r)) (a i))

noncomputable def sections {k : Type} [Field k] {n r : ℕ}
    (a : Fin (n + 1) → Series k r) (d : ℕ) : Submodule k (Series k r) where
  carrier := {f | ∀ i, a i ≠ 0 →
    algebraMap (Series k r) (FractionRing (Series k r)) f /
      algebraMap (Series k r) (FractionRing (Series k r)) (a i) ^ d ∈ chart a i}
  zero_mem' := by
    intro i _
    simp
  add_mem' := by
    intro f g hf hg i hi
    rw [map_add, add_div]
    exact (chart a i).add_mem (hf i hi) (hg i hi)
  smul_mem' := by
    intro c f hf i hi
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_div_assoc]
    exact (chart a i).mul_mem ((chart a i).algebraMap_mem c) (hf i hi)

def hasDegree {k : Type} [Field k] {n r : ℕ}
    (a : Fin (n + 1) → Series k r) (δ : ℕ) : Prop :=
  (∀ t, Module.Finite k (sections a t)) ∧
    Filter.Tendsto (fun t : ℕ =>
      (Module.finrank k (sections a t) : ℝ) / (t : ℝ) ^ r)
      Filter.atTop (nhds ((δ : ℝ) / (r.factorial : ℝ)))

/-- There is a constant depending only on the degree and ambient dimension such that
all sections vanish when the prescribed order exceeds that constant times d + 1. -/
theorem main :
    ∀ δ n : ℕ, ∃ C : ℕ, ∀ (k : Type) [Field k] (r : ℕ), r ≤ n →
      ∀ (a : Fin (n + 1) → Series k r), a 0 = 1 →
        (∀ i, i ≠ 0 → MvPowerSeries.constantCoeff (a i) = 0) →
        (∀ j : Fin r, ∃ i, a i = MvPowerSeries.X j) →
        hasDegree a δ →
        ∀ d m : ℕ, C * (d + 1) < m →
          ∀ f ∈ sections a d, (m : ℕ∞) ≤ f.order → f = 0 := by
  sorry

end OMA.S_mo_337274
