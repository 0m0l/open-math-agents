import Mathlib

/-!
# Chiral smoothings of knots

Source: https://arxiv.org/abs/1809.07619 (Charles Livingston, *Chiral smoothings of knots*,
Proc. Edinburgh Math. Soc. 63 (2020))
Credit: @myonlinecode1988

## The problem

Abstract: *Moore and Vasquez have shown that among torus knots of the form T(2,m), T(2,5) is the
only one which can be converted into its mirror image with a single smoothing, assuming that m
is square free. In this paper, Casson-Gordon theory is applied to extend the Moore-Vasquez
result to all torus knots T(2,m), with the exception of T(2,9), which remains an open case.*

Theorem 12 of the paper: *If the knot K = T(2,m), m > 1, admits a chiral smoothing, then
m = 5 or m = 9.* Section 5: *The case of T(2,9) is unknown.*

The open case is therefore: can the torus knot `T(2,9)` be converted into its mirror image
`T(2,-9)` by a single smoothing? The source does not predict the answer. As for other open
yes/no questions in this repository, `main` states the question in its affirmative polarity:
`T(2,9)` CAN be converted into `T(2,-9)` by a single smoothing. This is not claimed by the
source. A proof of `main` answers the question positively; a proof of its negation answers it
negatively (and completes the Moore–Vazquez uniqueness result: `T(2,5)` is then the only
`T(2,m)`, `m > 1`, with a chiral smoothing).

## Modelling choices

* Smoothings as band moves. The paper (Section 1): *Given a knot K in S^3, does it have a
  diagram for which smoothing a single crossing results in a diagram of its mirror image? The
  existence of such a smoothing is easily seen to be equivalent to the existence of a chiral
  band move.* We use the band-move form: a smooth band `b` (a smooth embedding of the closed
  unit square) meets the knot exactly in the two edges `[0,1] × {0, 1}`; the band move deletes
  these two edges from the knot and adds the other two edges `{0, 1} × [0,1]`. Since the
  result must be a knot (connected), the band is automatically the non-orientable one, i.e.
  the smoothing that produces a knot rather than a two-component link.
* The band may be attached to any smooth representative `K'` of the knot type of `T(2,9)`
  (any diagram of `K`), and the result is compared with `T(2,-9)` up to ambient isotopy.
  Smoothness of `K'` and of the band rules out wild behaviour; every crossing smoothing of a
  knot diagram is realised by such a smooth band on a smooth representative.
* Knots are unoriented subsets of `ℝ³` (the paper works in `S³`; for tame knots, ambient
  isotopy in `ℝ³` and in `S³` give the same knot types). Each homeomorphism `F s` of an
  ambient isotopy below is joined to the identity `F 0` by a path of homeomorphisms, so (its
  extension to the one-point compactification `S³`) has degree `+1`, the degree being
  constant along such a path: ambient isotopy as defined is automatically orientation
  preserving and distinguishes a chiral knot such as `T(2,9)` from its mirror image, with no
  separate orientation hypothesis needed.
* Knots here carry no string orientation. The paper's target `-K` is the mirror image with
  reversed string orientation; as an unoriented set this is just the mirror image
  `torusKnot (-9)`. Forgetting string orientations could only matter if `T(2,-9)` and its
  reverse were different oriented knots; torus knots are reversible, so they are not, and the
  unoriented question is the paper's question.
* `torusKnot m` is the image of `t ↦ ((2 + cos (m t)) cos (2 t), (2 + cos (m t)) sin (2 t),
  sin (m t))`, a curve on the standard torus of revolution winding twice around the `z`-axis
  and `m` times around the core circle; for odd `m` it is the torus knot `T(2,m)`.
  Replacing `m` by `-m` reflects it in the plane `z = 0`, so `torusKnot (-9)` is the mirror
  image of `torusKnot 9`. Which of the two is called right-handed is irrelevant: reflecting
  everything shows that `T(2,9)` converts into `T(2,-9)` by one smoothing iff `T(2,-9)`
  converts into `T(2,9)`.
-/

open scoped ContDiff

namespace OMA.S_arxiv_1809_07619

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The standard parametrisation of the torus knot `T(2,m)` (for odd `m`) on the torus of
revolution with core radius `2` and tube radius `1` around the `z`-axis. -/
noncomputable def torusKnotPoint (m : ℤ) (t : ℝ) : E3 :=
  !₂[(2 + Real.cos (m * t)) * Real.cos (2 * t),
     (2 + Real.cos (m * t)) * Real.sin (2 * t),
     Real.sin (m * t)]

/-- The torus knot `T(2,m)` as a subset of `ℝ³`. -/
def torusKnot (m : ℤ) : Set E3 := Set.range (torusKnotPoint m)

/-- `K` is a smooth knot: the image of a smooth embedding of the circle `ℝ / ℤ`. -/
def IsSmoothKnot (K : Set E3) : Prop :=
  ∃ γ : ℝ → E3, ContDiff ℝ ∞ γ ∧ Function.Periodic γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
    (∀ t, deriv γ t ≠ 0) ∧ Set.range γ = K

/-- `A` and `B` are ambient isotopic: a family of homeomorphisms of `ℝ³`, depending
continuously on the time `s ∈ [0,1]` (together with the inverses) and starting at the
identity, carries `A` onto `B` at time `1`. -/
def AmbientIsotopic (A B : Set E3) : Prop :=
  ∃ F : unitInterval → E3 ≃ₜ E3,
    Continuous (fun p : unitInterval × E3 => F p.1 p.2) ∧
    Continuous (fun p : unitInterval × E3 => (F p.1).symm p.2) ∧
    (∀ x, F 0 x = x) ∧ F 1 '' A = B

/-- The closed unit square, the model of a band. -/
def square : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- The two edges `[0,1] × {0, 1}` along which a band is attached to the knot. -/
def attachingEdges : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ {0, 1}

/-- The two other edges `{0, 1} × [0,1]` of the band. -/
def freeEdges : Set (ℝ × ℝ) := {0, 1} ×ˢ Set.Icc 0 1

/-- `b` is a band attached to `K`: a smooth embedding of the closed unit square (smooth,
injective, with injective derivative at every point of the square) meeting `K` exactly in
the image of the two attaching edges. -/
def IsBand (K : Set E3) (b : ℝ × ℝ → E3) : Prop :=
  ContDiff ℝ ∞ b ∧ Set.InjOn b square ∧
    (∀ p ∈ square, Function.Injective (fderiv ℝ b p)) ∧
    b '' square ∩ K = b '' attachingEdges

/-- The result of the band move along `b`: remove the attaching edges from `K` and add the
free edges of the band. -/
def bandMove (K : Set E3) (b : ℝ × ℝ → E3) : Set E3 :=
  (K \ b '' attachingEdges) ∪ b '' freeEdges

/-- A single smoothing (equivalently, a single band move) converts the knot `K` into the knot
`J`: some smooth representative `K'` of the knot type of `K` carries a band whose band move
is ambient isotopic to `J`. -/
def ConvertibleBySingleSmoothing (K J : Set E3) : Prop :=
  ∃ K' : Set E3, IsSmoothKnot K' ∧ AmbientIsotopic K K' ∧
    ∃ b : ℝ × ℝ → E3, IsBand K' b ∧ AmbientIsotopic (bandMove K' b) J

/-- The open case `T(2,9)` of arXiv:1809.07619, in affirmative polarity: the torus knot
`T(2,9)` can be converted into its mirror image `T(2,-9)` with a single smoothing (a chiral
band move). The source says this case is unknown; the negation is the other possible answer. -/
theorem main : ConvertibleBySingleSmoothing (torusKnot 9) (torusKnot (-9)) := by
  sorry

end OMA.S_arxiv_1809_07619
