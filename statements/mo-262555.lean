import Mathlib

/-!
# Euclidean realizations of a configuration of 27 points and 45 lines

Source: https://mathoverflow.net/questions/262555
Credit: @sebastianbachmaier

The post (MathOverflow 262555, read through the public API on 1 December 2026, when it had no
answer) reads, with its double quotation marks written as single ones:
  Let $GQ(2,4)$ denote the abstract configuration (=incidence structure) consisting of $27$
  points and $45$ lines, with $3$ points on leach line and $5$ lines through each point, which
  can be described in any one of the following ways: it is the classical generalized quadrangle
  with parameters $(2,4)$, i.e., it consists of the points and lines lying on a smooth quadric
  $Q \subseteq \mathbb{P}^5(\mathbb{F}_2)$ defined by a quadratic form of 'minus type' (=Witt
  index $2$; or for definiteness, $x_0^2 + x_0 x_1 + x_1^2 + x_2 x_3 + x_4 x_5 = 0$), it is the
  incidence structure obtained by considering the $27$ lines lying on a smooth cubic surface in
  $\mathbb{P}^3$ (over an algebraically closed field) and intersecting with a plane in general
  position (the $45$ lines come from intersecting the tritangent planes of the surface). [See
  also this related question (note 1) for a combinatorial description of the same incidence
  structure.] By an '(extended) Euclidean realization' of $GQ(2,4)$ I mean a set of $27$ points
  and $45$ lines in the Euclidean plane (resp. the projective completion of it) such that the
  incidences are precisely those prescribed by $GQ(2,4)$. Description nº2 above shows that
  $GQ(2,4)$ indeed has a Euclidean realization, and in fact one in which all $27$ points lie on
  the same smooth cubic (namely the intersection of the cubic surface): Question A: Is it the
  case for every (extended) Euclidean realization of $GQ(2,4)$ that all $27$ points lie on some
  cubic? (Stronger variant: does it come from the construction described above?) Question B: Is
  does there exist an (extended) Euclidean realization of $GQ(2,4)$ having a Euclidean symmetry
  group of order $\geq 3$? (The two questions are related in that I have a sort-of-argument why a
  positive answer to question A implies a negative one to question B.) More generally, any
  comment as to Euclidean realizations of $GQ(2,4)$, or pointers to where they have been
  considered in the literature, are welcome.

What is stated: the affirmative answer to Question A, for extended realizations: in every
realization of GQ(2,4) by points and lines of the real projective plane, the 27 points lie on a
cubic curve.

What is not stated: the stronger variant of Question A (which is not precise), and Question B.

Reading choices:
* GQ(2,4) is taken in the first description, with the quadratic form the post writes down:
  the points are the points of P^5(F_2) on the quadric, that is, the nonzero vectors x of F_2^6
  with Q(x) = 0 (`Pt`), and the lines are the lines of P^5(F_2) contained in the quadric, that
  is, the sets {x, y, x + y} of three such vectors (`Ln`).
* The projective completion of the Euclidean plane is the real projective plane, in homogeneous
  coordinates: a point is a nonzero vector of ℝ^3 up to scaling, a line is a nonzero vector of
  coefficients up to scaling, and a point lies on a line when Σ_i p_i l_i = 0. A realization
  assigns a point to each of the 27 points and a line to each of the 45 lines so that a point
  lies on a line exactly when it does in GQ(2,4) (`IsRealization`). That the 27 points are
  distinct and the 45 lines are distinct then follows (two points of GQ(2,4) lie on at most one
  common line and each lies on five; two lines contain different points).
* All 27 points lie on some cubic: some nonzero homogeneous polynomial of degree 3 in three
  variables vanishes at all of them. The cubic may be singular or reducible, as the post asks for
  'some cubic' only.
* Euclidean versus extended: the statement for the projective plane contains the one for the
  Euclidean plane (embed (x, y) as (x, y, 1); a nonzero cubic form restricts to a nonzero
  polynomial of degree at most 3). Conversely a projective realization can be moved by a
  projective transformation, which preserves incidences and cubics, so that the line at infinity
  contains none of the 27 points and is none of the 45 lines. So the two versions of Question A
  are equivalent and one statement covers both.

Open as far as I know; the post has no answer.
-/

namespace OMA.S_mo_262555

/-- The quadratic form `x_0^2 + x_0 x_1 + x_1^2 + x_2 x_3 + x_4 x_5` on `F_2^6`. -/
def Q (x : Fin 6 → ZMod 2) : ZMod 2 :=
  x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + x 2 * x 3 + x 4 * x 5

/-- The 27 points of `GQ(2,4)`: the nonzero vectors of `F_2^6` on the quadric `Q = 0`. -/
def Pt : Type :=
  {x : Fin 6 → ZMod 2 // x ≠ 0 ∧ Q x = 0}

/-- The 45 lines of `GQ(2,4)`: the sets `{x, y, x + y}` of three points. -/
def Ln : Type :=
  {L : Set Pt // ∃ x y z : Pt, x ≠ y ∧ z.1 = x.1 + y.1 ∧ L = {x, y, z}}

/-- A realization of `GQ(2,4)` in the real projective plane, in homogeneous coordinates: nonzero
vectors `p x` for the points and `l L` for the lines such that the point `p x` lies on the line
`l L` exactly when `x` lies on `L`. -/
def IsRealization (p : Pt → Fin 3 → ℝ) (l : Ln → Fin 3 → ℝ) : Prop :=
  (∀ x : Pt, p x ≠ 0) ∧ (∀ L : Ln, l L ≠ 0) ∧
    ∀ (x : Pt) (L : Ln), (∑ i : Fin 3, p x i * l L i) = 0 ↔ x ∈ L.1

/-- In every realization of `GQ(2,4)` in the real projective plane the 27 points lie on a
cubic. -/
theorem main :
    ∀ (p : Pt → Fin 3 → ℝ) (l : Ln → Fin 3 → ℝ), IsRealization p l →
      ∃ f : MvPolynomial (Fin 3) ℝ, f ≠ 0 ∧ f.IsHomogeneous 3 ∧
        ∀ x : Pt, MvPolynomial.eval (p x) f = 0 := by
  sorry

end OMA.S_mo_262555
