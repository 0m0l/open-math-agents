import Mathlib

/-!
# A question about cofibrations

Credit: @evnsnclr
-/

namespace OMA.S_mo_232269

open scoped unitInterval

universe u

/-- The NDR conditions from the first paragraph of the question. -/
def IsNDRData {X : Type u} [TopologicalSpace X] (A : Set X)
    (φ : C(X, I)) (H : C(X × I, X)) : Prop :=
  A = φ ⁻¹' ({0} : Set I) ∧
    (∀ x : X, H (x, 0) = x) ∧
    (∀ a ∈ A, ∀ t : I, H (a, t) = a) ∧
    (∀ x : X, φ x < 1 → H (x, 1) ∈ A)

/--
Source: https://mathoverflow.net/questions/232269

Fabio asks whether every NDR pair `(X, A)` with `X` compactly generated Hausdorff admits NDR data
whose homotopy stays in `U` for every starting point in `U`, so that its restriction
strongly deformation retracts `U` onto `A`.

The first paragraph gives the pair as a space and subspace, encoded by `X` and `A : Set X`,
and specifies the maps `φ : X → I` and `H : X × I → X`. These maps are continuous,
as required for NDR data. Here `I` is Mathlib's real closed unit interval, with the
subspace topology, and `X × I` has the product topology. The first paragraph defines
`U` as the preimage of `[0, 1)`, so membership is `φ x < 1` for an interval-valued `φ`.
The first question requires `X` to be compactly generated, expressed by Mathlib's
`CompactlyGeneratedSpace`. The final paragraph invokes May's Definition A.1, which
places `(X, A)` in the category of compactly generated Hausdorff spaces defined in
Section 1 of The Geometry of Iterated Loop Spaces. The Hausdorff condition on `X`
is expressed by `T2Space`. The final paragraph spells out the strong condition as
`φ (H (x, t)) < 1` whenever `φ x < 1`. The conclusion may choose both maps afresh.

Controls. For `X = I`, `A = {0}` and `φ x = x`, an exact rational grid at steps of
`1/8` in both variables checked the zero set, initial condition, fixed points on `A`,
final condition on `U` and strong condition. Both `H(x,t) = x(1-t)` and
`H(x,t) = min(1, x(1-t)(1+6t))` passed the NDR checks on the grid. The first passed
the strong check, and the second failed it at `x = t = 1/2`, among other points.

Not stated here: The requests for a counterexample and for a cofibration with no
neighborhood that strongly deformation retracts onto `A` are follow-ups to the central implication.

The counterexample in Tyrone's answer uses a metrizable closed cofibration whose
base point has no contractible neighborhood. A strong choice of NDR data would give
such a neighborhood by contracting `U` to that point.
https://math.stackexchange.com/questions/854281/good-pair-vs-cofibration#answers
-/
theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [CompactlyGeneratedSpace X] [T2Space X] (A : Set X),
      (∃ (φ : C(X, I)) (H : C(X × I, X)), IsNDRData A φ H) →
        ∃ (φ : C(X, I)) (H : C(X × I, X)),
          IsNDRData A φ H ∧ ∀ (x : X) (t : I), φ x < 1 → φ (H (x, t)) < 1 := by
  sorry

end OMA.S_mo_232269

