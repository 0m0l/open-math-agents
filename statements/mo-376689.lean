import Mathlib

/-!
# mo-376689: a topological invariant whose integrand is the symmetric strain

Source: https://mathoverflow.net/questions/376689

Question. Do there exist topological invariants whose integral representations are built
from something other than differential forms, for instance from the symmetric combinations
`∂_i u_j + ∂_j u_i` that appear in the elasticity type action of the post?

The post says itself that the question is vague, so we fix a precise criterion and answer YES
with an explicit invariant together with a proof of its invariance.

Our criterion.
* Objects: continuous self-maps of the flat 2-torus `T² = ℝ² / ℤ²`, described as usual by their
  lifts `u : ℝ² → ℝ²`; a continuous `u` is the lift of a torus map exactly when
  `u (x + k) - u x ∈ ℤ²` for every `x` and every `k ∈ ℤ²` (`IsTorusLift`). Two lifts describe the
  same torus map exactly when they differ by a constant vector of `ℤ²`. In the language of the
  post, `u` is a compact displacement field (defined modulo the lattice) on a periodic sample.
* Integrand: the symmetric strain tensor `ε_ij(u) = ∂_i u_j + ∂_j u_i` (`strain`), a symmetric
  2-tensor (a section of a symmetric power, not of an exterior power), exactly the combination of
  the post; no connection and no curvature enters.
* Invariant: `I_ij(u) = ∫_{[0,1]²} ε_ij(u)`, the integral of the strain over the unit square
  (a fundamental domain of the torus), defined for `C¹` lifts (`strainIntegral`).
* Topological invariance: `I_ij(u) = I_ij(v)` whenever the torus maps of `u` and `v` are
  homotopic through continuous torus maps (the homotopy itself need not be differentiable).
* Non-triviality: the invariant is integer valued and takes infinitely many values.

Why the integrand is not a differential form built from connections and curvatures: the field
`ε(u)` is the Lie derivative of the flat metric along `u` (the Killing operator of linear
elasticity), a symmetric tensor that is blind to the antisymmetric part (the curl, or
infinitesimal rotation) of `∇u`, which is the only part a Yang-Mills type field strength
`F = dA + [A, A]` would see. The question is an existence question, so one explicit invariant in
one dimension (here the 2-torus, the smallest dimension in which the symmetric combination
differs from the plain derivative) answers it.

The theorem `main` states:
1. homotopy invariance: if `H : [0,1] × ℝ² → ℝ²` is continuous, every `H t` is the lift of a torus
   map, `H 0 = u` and `H 1` is `v` up to a constant lattice vector, then `I(u) = I(v)`;
2. the value: for every `C¹` lift `u`, `I_ij(u)` equals the `j`-th component of `u (e_i) - u 0`
   plus the `i`-th component of `u (e_j) - u 0` (the symmetrised matrix of the map induced on
   `H_1(T²) = ℤ²`), in particular it is an integer;
3. non-triviality: for every integer `m` the map `x ↦ m x` is the lift of a torus map and
   `I_00` of it equals `2 m`, so `I` separates infinitely many homotopy classes.
-/

namespace OMA.S_mo_376689

open MeasureTheory Set

/-- The standard basis vector `e_i` of `ℝ²`, for `i : Fin 2`. -/
def basisVec (i : Fin 2) : ℝ × ℝ := if i = 0 then (1, 0) else (0, 1)

/-- The `j`-th coordinate of a point of `ℝ²`, for `j : Fin 2`. -/
def coord (j : Fin 2) (p : ℝ × ℝ) : ℝ := if j = 0 then p.1 else p.2

/-- The partial derivative `∂_i u_j` at `x`. -/
noncomputable def partialDeriv (u : ℝ × ℝ → ℝ × ℝ) (i j : Fin 2) (x : ℝ × ℝ) : ℝ :=
  coord j (fderiv ℝ u x (basisVec i))

/-- The symmetric strain `ε_ij(u) = ∂_i u_j + ∂_j u_i` at `x`. -/
noncomputable def strain (u : ℝ × ℝ → ℝ × ℝ) (i j : Fin 2) (x : ℝ × ℝ) : ℝ :=
  partialDeriv u i j x + partialDeriv u j i x

/-- `u : ℝ² → ℝ²` is the lift of a continuous self-map of the torus `ℝ² / ℤ²`. -/
def IsTorusLift (u : ℝ × ℝ → ℝ × ℝ) : Prop :=
  Continuous u ∧ ∀ (x : ℝ × ℝ) (k : ℤ × ℤ), ∃ m : ℤ × ℤ,
    u (x + ((k.1 : ℝ), (k.2 : ℝ))) = u x + ((m.1 : ℝ), (m.2 : ℝ))

/-- The strain integral `I_ij(u) = ∫_{[0,1]²} (∂_i u_j + ∂_j u_i)`. -/
noncomputable def strainIntegral (u : ℝ × ℝ → ℝ × ℝ) (i j : Fin 2) : ℝ :=
  ∫ x in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, strain u i j x

theorem main :
    -- 1. invariance under homotopies through continuous torus maps
    (∀ (u v : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ 1 u → ContDiff ℝ 1 v →
      ∀ H : ℝ → ℝ × ℝ → ℝ × ℝ,
        ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ × ℝ))) →
        (∀ t ∈ Icc (0 : ℝ) 1, IsTorusLift (H t)) →
        H 0 = u →
        (∃ c : ℤ × ℤ, ∀ x, H 1 x = v x + ((c.1 : ℝ), (c.2 : ℝ))) →
        ∀ i j : Fin 2, strainIntegral u i j = strainIntegral v i j) ∧
    -- 2. the value: the symmetrised action on the lattice, an integer
    (∀ u : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ 1 u → IsTorusLift u → ∀ i j : Fin 2,
      strainIntegral u i j = coord j (u (basisVec i) - u 0) + coord i (u (basisVec j) - u 0) ∧
      ∃ z : ℤ, strainIntegral u i j = z) ∧
    -- 3. non-triviality: infinitely many values
    (∀ m : ℤ, IsTorusLift (fun x => (m : ℝ) • x) ∧
      strainIntegral (fun x => (m : ℝ) • x) 0 0 = 2 * m) := by
  sorry

end OMA.S_mo_376689
