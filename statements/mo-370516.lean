import Mathlib

/-!
# Is Sydler's theorem concerning Dehn invariants constructive?

Source: https://mathoverflow.net/questions/370516
MathOverflow question 370516 (CC BY-SA 4.0).

Sydler proved (1965) that two Euclidean 3-polyhedra are scissors-congruent (can be cut into
finitely many pieces and reassembled by rigid motions) if and only if they have the same volume
and the same Dehn invariant. The question asks whether Sydler's theorem is constructive in the
sense that it yields an algorithm computing the finite decomposition and rigid motions.

Conventions:
* Input polyhedra are represented as finite lists of nondegenerate rational tetrahedra with
  pairwise disjoint interiors; rational numbers are encoded as pairs `(num, den) : ℤ × ℕ` denoting
  `num / (den + 1 : ℝ)`.
* Output scissors-congruence pieces and isometries in `O(3) ⋉ ℝ³` are encoded by real algebraic
  numbers represented via isolating intervals `(coeffs, lo, hi)` with a unique real root of the
  polynomial `coeffs` in `[lo, hi]`.
* The Dehn invariant lives in `ℝ ⊗[ℤ] (ℝ ⧸ ℤ·π)` and is computed by summing `ℓ · (θ mod π)` over
  all six edges of each tetrahedron (which cancels along interior edges by additivity).
* `main` asserts the existence of a computable algorithm producing a valid finite
  scissors-congruence certificate for any two valid rational 3-polyhedra with equal volume and
  equal Dehn invariant.
* The theorem body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_mo_370516

open scoped BigOperators TensorProduct

abbrev R3 := Fin 3 → ℝ
abbrev QEnc := ℤ × ℕ
abbrev QTet := Fin 4 → Fin 3 → QEnc
abbrev RTet := Fin 4 → R3

/-- Isolating-interval encoding `(coeffs, lo, hi)` of a real algebraic number. -/
abbrev AlgEnc := List ℤ × QEnc × QEnc
abbrev AlgTet := Fin 4 → Fin 3 → AlgEnc
abbrev AlgIso := (Fin 3 → Fin 3 → AlgEnc) × (Fin 3 → AlgEnc)

noncomputable def evalQ (q : QEnc) : ℝ :=
  (q.1 : ℝ) / ((q.2 : ℝ) + 1)

noncomputable def evalQTet (t : QTet) : RTet :=
  fun i j => evalQ (t i j)

/-- Evaluate an integer coefficient list `[a₀, a₁, …]` at `x`. -/
noncomputable def evalPoly (cs : List ℤ) (x : ℝ) : ℝ :=
  (cs.zipIdx.map fun p => (p.1 : ℝ) * x ^ p.2).sum

/-- `x` is the unique real root of the nonzero polynomial `a.1` in `[evalQ a.2.1, evalQ a.2.2]`. -/
def RepresentsAlg (a : AlgEnc) (x : ℝ) : Prop :=
  a.1.any (· ≠ 0) ∧
  evalQ a.2.1 < evalQ a.2.2 ∧
  x ∈ Set.Icc (evalQ a.2.1) (evalQ a.2.2) ∧
  evalPoly a.1 x = 0 ∧
  ∀ y ∈ Set.Icc (evalQ a.2.1) (evalQ a.2.2), evalPoly a.1 y = 0 → y = x

def tetDet (t : RTet) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin 3 => t i.succ j - t 0 j)

noncomputable def tetVol (t : RTet) : ℝ :=
  |tetDet t| / 6

def tetSet (t : RTet) : Set R3 :=
  convexHull ℝ (Set.range t)

def ValidPoly (P : List QTet) : Prop :=
  (∀ t ∈ P, tetDet (evalQTet t) ≠ 0) ∧
  P.Pairwise fun t₁ t₂ =>
    Disjoint (interior (tetSet (evalQTet t₁))) (interior (tetSet (evalQTet t₂)))

noncomputable def polyVol (P : List QTet) : ℝ :=
  (P.map fun t => tetVol (evalQTet t)).sum

def polyUnion (P : List QTet) : Set R3 :=
  ⋃ t ∈ P, tetSet (evalQTet t)

def sub3 (u v : R3) : R3 := fun k => u k - v k
def dot3 (u v : R3) : ℝ := ∑ k : Fin 3, u k * v k
noncomputable def norm3 (u : R3) : ℝ := Real.sqrt (dot3 u u)

def cross3 (u v : R3) : R3
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

noncomputable def inwardNormal (a b c d : R3) : R3 :=
  let n := cross3 (sub3 b a) (sub3 c a)
  if dot3 n (sub3 d a) < 0 then fun k => -n k else n

/-- The two vertex indices of `Fin 4` distinct from `i` and `j`. -/
def otherVertices (i j : Fin 4) : Fin 4 × Fin 4 :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => (2, 3)
  | 0, 2 | 2, 0 => (1, 3)
  | 0, 3 | 3, 0 => (1, 2)
  | 1, 2 | 2, 1 => (0, 3)
  | 1, 3 | 3, 1 => (0, 2)
  | _, _ => (0, 1)

/-- Interior dihedral angle along edge `(i, j)` of tetrahedron `t`. -/
noncomputable def dihedralAngle (t : RTet) (i j : Fin 4) : ℝ :=
  let (c, d) := otherVertices i j
  let u := inwardNormal (t i) (t j) (t c) (t d)
  let v := inwardNormal (t i) (t j) (t d) (t c)
  Real.arccos (-(dot3 u v) / (norm3 u * norm3 v))

abbrev AngleModPi := ℝ ⧸ AddSubgroup.zmultiples Real.pi
abbrev DehnSpace := TensorProduct ℤ ℝ AngleModPi

noncomputable def tetDehn (t : RTet) : DehnSpace :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    if i < j then
      TensorProduct.tmul ℤ (norm3 (sub3 (t j) (t i)))
        (QuotientAddGroup.mk (dihedralAngle t i j))
    else 0

noncomputable def polyDehn (P : List QTet) : DehnSpace :=
  (P.map fun t => tetDehn (evalQTet t)).sum

def IsOrthogonal (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  R.transpose * R = 1

def applyIso (R : Matrix (Fin 3) (Fin 3) ℝ) (b x : R3) : R3 :=
  fun i => (∑ j : Fin 3, R i j * x j) + b i

def ValidScissorsCert (P Q : List QTet) (cert : List (AlgTet × AlgIso)) : Prop :=
  ∃ pieces : List (RTet × Matrix (Fin 3) (Fin 3) ℝ × R3),
    List.Forall₂ (fun enc dec =>
      (∀ i j, RepresentsAlg (enc.1 i j) (dec.1 i j)) ∧
      (∀ i j, RepresentsAlg (enc.2.1 i j) (dec.2.1 i j)) ∧
      (∀ i, RepresentsAlg (enc.2.2 i) (dec.2.2 i))) cert pieces ∧
    (∀ p ∈ pieces, tetDet p.1 ≠ 0 ∧ IsOrthogonal p.2.1) ∧
    pieces.Pairwise (fun p₁ p₂ =>
      Disjoint (interior (tetSet p₁.1)) (interior (tetSet p₂.1))) ∧
    pieces.Pairwise (fun p₁ p₂ =>
      Disjoint
        (interior (applyIso p₁.2.1 p₁.2.2 '' tetSet p₁.1))
        (interior (applyIso p₂.2.1 p₂.2.2 '' tetSet p₂.1))) ∧
    (⋃ p ∈ pieces, tetSet p.1) = polyUnion P ∧
    (⋃ p ∈ pieces, applyIso p.2.1 p.2.2 '' tetSet p.1) = polyUnion Q

theorem main :
    ∃ f : List QTet × List QTet → List (AlgTet × AlgIso),
      Computable f ∧
      ∀ P Q : List QTet,
        ValidPoly P → ValidPoly Q →
        polyVol P = polyVol Q → polyDehn P = polyDehn Q →
        ValidScissorsCert P Q (f (P, Q)) := by
  sorry

end OMA.S_mo_370516
