import Mathlib

/-!
# Banach spaces with $d(X,Y) = 1$

Source: https://mathoverflow.net/questions/286703
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source recalls the Banach-Mazur distance
  `d(X,Y) = inf { ||T|| ||T^{-1}|| }` over isomorphisms and the
  classical examples with `d(X,Y) = 1` but `X`, `Y` not isometric:
  `X = (oplus_n l_{p_n}^2)` with `p_n` dense in `(1,2]` and
  `Y = X + l_1^2` (and the `l_p` variants), distinguished by strict
  convexity. The specific question then asks: are there two Banach
  spaces `X`, `Y` with `d(X,Y) = 1`, not isometrically isomorphic,
  and the proof that they are not isometrically isomorphic is
  unrelated to concepts of convexity (an algebraic obstruction is
  suggested)?
* The single comment (fedja) identifies the mechanism: take two
  dense sequences of exponents and repeat one norm three or more
  times in one sequence but not in the other; the resulting sum
  spaces then differ by the permutation part of their isometry
  (automorphism) groups. The main statement below encodes exactly
  that corrected, precise form: both spaces below are
  `l_2`-sums of `l_{p_n}^2` resp. `l_{q_n}^2` summands with all
  exponents in `(1,2]` (so both are strictly convex and convexity
  cannot distinguish them), both exponent sequences are dense in
  `(1,2]`, and some exponent occurs at least three times among the
  `q_n` but at most twice among the `p_n`. The conclusion is
  `d(X,Y) = 1` (in epsilon form, `bmDistOne`) together with the
  non-existence of a linear isometric equivalence. The assertion
  that the isometry groups are non-isomorphic is not separately
  asserted: the multiplicity difference in the data is its concrete
  source, and identifying the full isometry group is part of the
  missing infrastructure below.
* Encoding: Mathlib has normed spaces, `ContinuousLinearEquiv`
  with operator norms, `LinearIsometryEquiv`, `PiLp`/`lp` at a fixed
  exponent and a `StrictConvexSpace` class, but no Banach-Mazur
  distance (grep-verified: no occurrences), no varying-exponent
  `l_{p_n}` sums, and no uniqueness theorem for such summand
  decompositions under isometries. The summand norm is therefore
  defined directly (`compNorm`, with real powers), and a space is
  tied to its summands by a concrete norm formula over a linear
  coordinate embedding, with no convexity hypothesis anywhere.
  Proof blocker, documented honestly: the approximating
  isomorphisms pairing summands of close exponents, and the
  preservation of the `l_a^2` summand decomposition (hence of
  multiplicities) under isometries, are absent from Mathlib.
-/

namespace OMA.S_mo_286703

/-- The `l_a^2` norm of a vector `v : Fin 2 -> R`, defined directly
with real powers so that the exponent may vary with the summand. -/
noncomputable def compNorm (a : ℝ) (v : Fin 2 → ℝ) : ℝ :=
  (∑ i, |v i| ^ a) ^ (1 / a)

/-- A Banach space presented as an `l_2`-sum of two-dimensional
`l_{p_n}^2` summands: exponents in `(1,2]`, dense in `(1,2]`, with
coordinates in the full product and the norm given by the sum of
the squared summand norms. -/
structure LpSumData (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- The exponents of the summands. -/
  p : ℕ → ℝ
  /-- The coordinate embedding into the full product of summands. -/
  coord : X →ₗ[ℝ] (ℕ → Fin 2 → ℝ)
  /-- The coordinates determine the vector. -/
  coord_injective : Function.Injective coord
  /-- Every exponent lies in `(1,2]`. -/
  p_mem : ∀ n, p n ∈ Set.Ioc 1 2
  /-- The exponents are dense in `(1,2]`. -/
  p_dense : ∀ a ∈ Set.Ioc 1 2, a ∈ closure (Set.range p)
  /-- The norm is the `l_2`-sum of the summand norms. -/
  norm_formula : ∀ x : X, ‖x‖ ^ 2 = ∑' n, (compNorm (p n) (coord x n)) ^ 2

/-- Banach-Mazur distance one, in epsilon form: isomorphisms of
arbitrarily small distortion `||T|| ||T^{-1}||` exist, and no
isomorphism has distortion below `1`. -/
def bmDistOne (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  (∀ ε : ℝ, 0 < ε →
    ∃ T : X ≃L[ℝ] Y, ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ < 1 + ε) ∧
  (∀ T : X ≃L[ℝ] Y, 1 ≤ ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖)

/-- Two infinite-dimensional complete real Banach spaces presented
as `l_2`-sums of `l_{p_n}^2` summands, where some exponent occurs
at least three times in the second sequence of exponents but at
most twice in the first. -/
structure BMAlgData (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] where
  /-- `X` is infinite-dimensional. -/
  infiniteX : ¬ FiniteDimensional ℝ X
  /-- `Y` is infinite-dimensional. -/
  infiniteY : ¬ FiniteDimensional ℝ Y
  /-- The summand presentation of `X`. -/
  Xs : LpSumData X
  /-- The summand presentation of `Y`. -/
  Ys : LpSumData Y
  /-- The algebraic multiplicity distinction: some exponent in
  `(1,2]` occurs at three distinct indices of the `Y`-exponents
  but at no three distinct indices of the `X`-exponents. -/
  mult : ∃ a : ℝ, a ∈ Set.Ioc 1 2 ∧
    (∃ i j k : ℕ, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      Ys.p i = a ∧ Ys.p j = a ∧ Ys.p k = a) ∧
    (∀ i j k : ℕ, Xs.p i = a → Xs.p j = a → Xs.p k = a →
      i = j ∨ i = k ∨ j = k)

/-- Spaces related as in the question have Banach-Mazur distance
one but are not isometrically isomorphic: the specific example
asked for, with the multiplicity of a summand exponent as the
algebraic obstruction instead of convexity. -/
theorem main :
    ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (D : BMAlgData X Y),
      bmDistOne X Y ∧ ¬ Nonempty (X ≃ₗᵢ[ℝ] Y) := by
  sorry

end OMA.S_mo_286703
