import Mathlib

/-!
# Local Lipschitz continuity of the signature map

Gaspar, MathOverflow. https://mathoverflow.net/questions/483957
Credit @evnsnclr.

For a fixed Euclidean path dimension and time interval, every positive bound on the
1-variation of two paths admits a Lipschitz constant for the distance between their
full signatures in the tensor Hilbert space.

The question's usual space of bounded variation paths on `[0,T]` consists here of
continuous paths on the closed interval, with `T ≥ 0` and arbitrary initial values.
The 1-variation in the displayed inequality is total variation of increments, using
the Euclidean norm on `ℝ^d`. The quantifier for `C(M,T)` is inside the fixed
dimension and interval and outside the quantifiers for the paths.

The question specifies the full signature in the tensor algebra over `ℝ^d`.
Its degree-zero coefficient is one. Each positive-degree coefficient is the
iterated Stieltjes integral over chronologically ordered times of the indicated
spatial coordinates. Signed coordinate Stieltjes measures come from the path
extended constantly at both endpoints. Their product on the simplex is evaluated
by expanding the Jordan decompositions. The measures have no atoms, so the
simplex can include its right endpoint. The finite l₂-norm in the question uses
the orthonormal coordinate word basis across all degrees, with no degree weights.
The witnesses in `main` realize the two coefficient families in that Hilbert space.

Not stated here: the request for another reference and the question of how to get
the estimate from Lyons' extension theorem. The displayed estimate is the
mathematical claim.

Numerical controls used exact rational simplex masses for piecewise linear paths.
Degrees 0 through 4 matched the expected coefficients for constant paths, signed
straight lines and a one-dimensional out-and-back path. For increments `(2,0)`
then `(0,3)` the mixed degree-two coefficients were 6 and 0 and swapped when the
increments were reversed. For `X(t) = (1+δ)t` and `Y(t) = t` on `[0,1]`, the
degree-0-through-8 distance divided by the 1-variation of `X-Y` was approximately
1.653, 1.543 and 1.518 at `δ = 1/4, 1/16, 1/64`, respectively.
-/

namespace OMA.S_mo_483957

open Set MeasureTheory
open scoped BigOperators

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Path (d : ℕ) (T : ℝ) :=
  {X : C(Icc (0 : ℝ) T, Point d) // BoundedVariationOn X Set.univ}

noncomputable def variation {d : ℕ} {T : ℝ}
    (X : Icc (0 : ℝ) T → Point d) : ℝ :=
  (eVariationOn X Set.univ).toReal

noncomputable def coordinateMeasure {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (X : Path d T) (i : Fin d) : SignedMeasure ℝ :=
  let projection := EuclideanSpace.proj (𝕜 := ℝ) i
  let coordinate : ℝ → ℝ := fun t => projection (X.val (projIcc 0 T hT t))
  have hPath : BoundedVariationOn (X.val ∘ projIcc 0 T hT) Set.univ := by
    exact ne_of_lt ((eVariationOn.comp_le_of_monotoneOn X.val (projIcc 0 T hT)
      ((monotone_projIcc hT).monotoneOn Set.univ) (mapsTo_univ _ _)).trans_lt X.property.lt_top)
  have hCoordinate : BoundedVariationOn coordinate Set.univ :=
    projection.lipschitz.comp_boundedVariationOn hPath
  hCoordinate.vectorMeasure

noncomputable def signatureCoordinate {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (X : Path d T) : (n : ℕ) → (Fin n → Fin d) → ℝ
  | 0, _ => 1
  | n + 1, word =>
    let jordan := fun i => (coordinateMeasure hT X (word i)).toJordanDecomposition
    let simplex : Set (Fin (n + 1) → ℝ) :=
      {t | StrictMono t ∧ ∀ i, t i ∈ Ioc 0 T}
    ∑ negative : Fin (n + 1) → Bool,
      (∏ i, if negative i then (-1 : ℝ) else 1) *
        (Measure.pi fun i =>
          if negative i then (jordan i).negPart else (jordan i).posPart).real simplex

noncomputable abbrev SignatureHilbert (d : ℕ) :=
  lp (fun n : ℕ => EuclideanSpace ℝ (Fin n → Fin d)) 2

noncomputable def signature {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (X : Path d T)
    (n : ℕ) : EuclideanSpace ℝ (Fin n → Fin d) :=
  WithLp.toLp 2 (signatureCoordinate hT X n)

theorem main :
    ∀ (d : ℕ) (T : ℝ) (hT : 0 ≤ T) (M : ℝ), 0 < M → ∃ C : ℝ,
      ∀ X Y : Path d T, variation X.val ≤ M → variation Y.val ≤ M →
        ∃ (hX : Memℓp (signature hT X) 2) (hY : Memℓp (signature hT Y) 2),
          ‖(⟨signature hT X, hX⟩ : SignatureHilbert d) -
            (⟨signature hT Y, hY⟩ : SignatureHilbert d)‖ ≤
              C * variation (fun t => X.val t - Y.val t) := by
  sorry

end OMA.S_mo_483957
