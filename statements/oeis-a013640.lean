import Mathlib

/-!
# OEIS A013640: f-vector of a 20-dimensional simplicial polytope failing unimodality

Source: https://oeis.org/A013640 (G. M. Ziegler, *Lectures on Polytopes*, Springer 1995, p. 272;
after Björner 1981 and Lee 1981).

The OEIS entry A013640 (offset `-1`) lists the `f`-vector `(f_{-1}, f_0, f_1, ..., f_{19})` of a
20-dimensional simplicial convex polytope in `ℝ^20` providing a counterexample to the unimodality
conjecture for `f`-vectors of simplicial polytopes:

  `a(-1) = 1` (the unique empty face),
  `a(0)  = 4203045807626`, ...,
  `a(11) = 821976324224631043`,
  `a(12) = 821976324224611712`,
  `a(13) = 822000129478641948`, ...,
  `a(19) = 2345861773390998`.

Unimodality fails because `a(11) > a(12) < a(13)`.

Conventions:
- A convex polytope in `ℝ^d` (`Fin d → ℝ`) is the convex hull of a finite set of points.
- Faces of a polytope `P` are its exposed subsets (`IsExposed ℝ P F`), matching the standard
  supporting-hyperplane definition (Ziegler, Definition 2.1).
- The dimension of a nonempty face `F` is `Module.finrank ℝ (affineSpan ℝ F).direction`.
- A `d`-dimensional polytope is simplicial if it has affine dimension `d` and every proper face
  is a simplex (the convex hull of a finite affinely independent set of points).
- `HasFaceCount P k n` asserts that the set of `k`-dimensional faces of `P` is finite of
  cardinality `n`.
-/

namespace OMA.S_oeis_a013640

/-- The `f`-vector entries `a(0), ..., a(19)` of OEIS A013640 (`a(-1) = 1` counts the unique
empty face). -/
def a013640 (k : Fin 20) : ℕ :=
  match k.val with
  | 0  => 4203045807626
  | 1  => 84060916163336
  | 2  => 798578704207074
  | 3  => 4791472253296106
  | 4  => 20363758019368323
  | 5  => 65164051780016980
  | 6  => 162910744316489788
  | 7  => 325834059588060117
  | 8  => 529707205213463823
  | 9  => 709935971390166248
  | 10 => 805494832051588614
  | 11 => 821976324224631043
  | 12 => 821976324224611712
  | 13 => 822000129478641948
  | 14 => 747383755288236256
  | 15 => 546761228419958342
  | 16 => 293715859557026466
  | 17 => 106920718330384544
  | 18 => 23458617733909980
  | _  => 2345861773390998

/-- A convex polytope in `ℝ^d` is the convex hull of a finite set of points. -/
def IsPolytope (d : ℕ) (P : Set (Fin d → ℝ)) : Prop :=
  ∃ V : Finset (Fin d → ℝ), P = convexHull ℝ (V : Set (Fin d → ℝ))

/-- A simplex in `ℝ^d` is the convex hull of a finite affinely independent set of points. -/
def IsSimplex {d : ℕ} (S : Set (Fin d → ℝ)) : Prop :=
  ∃ V : Finset (Fin d → ℝ),
    AffineIndependent ℝ ((↑) : V → (Fin d → ℝ)) ∧ S = convexHull ℝ (V : Set (Fin d → ℝ))

/-- A `d`-dimensional simplicial polytope in `ℝ^d` is a nonempty convex polytope of affine
dimension `d` whose proper faces are all simplices. -/
def IsSimplicialPolytope (d : ℕ) (P : Set (Fin d → ℝ)) : Prop :=
  IsPolytope d P ∧
  P.Nonempty ∧
  Module.finrank ℝ (affineSpan ℝ P).direction = d ∧
  ∀ F : Set (Fin d → ℝ), IsExposed ℝ P F → F ≠ P → IsSimplex F

/-- The set of `k`-dimensional faces of a polytope `P`. -/
def kFaces {d : ℕ} (P : Set (Fin d → ℝ)) (k : ℕ) : Set (Set (Fin d → ℝ)) :=
  {F | IsExposed ℝ P F ∧ F.Nonempty ∧ Module.finrank ℝ (affineSpan ℝ F).direction = k}

/-- `P` has finitely many `k`-dimensional faces, and their number is `n`. -/
def HasFaceCount {d : ℕ} (P : Set (Fin d → ℝ)) (k n : ℕ) : Prop :=
  ∃ S : Finset (Set (Fin d → ℝ)), (S : Set (Set (Fin d → ℝ))) = kFaces P k ∧ S.card = n

theorem main :
    ∃ (P : Set (Fin 20 → ℝ)) (f : Fin 20 → ℕ),
      IsSimplicialPolytope 20 P ∧
      (∀ k : Fin 20, HasFaceCount P k.val (f k)) ∧
      f = a013640 ∧
      f 11 > f 12 ∧ f 12 < f 13 := by
  sorry

end OMA.S_oeis_a013640
