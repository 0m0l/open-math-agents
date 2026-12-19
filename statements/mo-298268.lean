import Mathlib

/-!
# General hypersurfaces containing a general member of HilbP^n

Source: https://mathoverflow.net/questions/298268
Asked by ivainsencher.
Credit: @evnsnclr

For all sufficiently large degrees, a general hypersurface containing the subscheme
parametrized by a general point of W contains no other subscheme parametrized by W.

* The opening sentence takes W to be a subvariety of a Hilbert scheme of projective
  n-space, with n at least 3. We use the usual algebraically closed ground field
  convention for varieties and take subvariety to mean irreducible and locally closed.
  The closed points of the Hilbert scheme with a fixed Hilbert polynomial are
  represented by saturated homogeneous ideals. We use the degree-m Grassmannian
  embeddings for sufficiently large m to specify the subvariety and its Zariski topology.
* The assumption that the general member is pure positive dimensional is read as
  saying that the irreducible components of its support have the same positive
  dimension. This permits embedded associated points, as in Jason Starr's answer
  at https://mathoverflow.net/a/298315. The question permits nonreduced subschemes.
* The last paragraph and Jason Starr's first comment describe general closed points
  of W and general members of the linear series of hypersurfaces containing each
  such subscheme. Here general means on a dense Zariski open set. A hypersurface is
  a nonzero degree-d form modulo scalar, and containment is membership of its
  equation in the saturated homogeneous ideal, as in the comment's linear series.

Controls: over the two-element field, counted degree pieces for the square of a
line ideal in projective 3-space in degrees 2 through 5, and for a line ideal in
projective 4-space in degrees 1 through 5. In each case we imposed one condition
at a fixed point of the line on the three-dimensional quotient of the ideal by
its product with the point ideal in that degree. The resulting Hilbert functions
were 3d + 2 and d + 2, respectively, independently of the condition. Enumeration
of the seven possible hyperplanes in the quotient gave three containing each
nonzero vector and seven containing zero. This checks the containment and common
Hilbert polynomial in small cases of the construction in Starr's answer.
-/

namespace OMA.S_mo_298268

universe u v

abbrev CoordinateRing (k : Type u) [Field k] (n : ℕ) :=
  MvPolynomial (Fin (n + 1)) k

abbrev grading (k : Type u) [Field k] (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

noncomputable instance (k : Type u) [Field k] (n : ℕ) : GradedAlgebra (grading k n) :=
  MvPolynomial.gradedAlgebra

abbrev ProjectiveIdeal (k : Type u) [Field k] (n : ℕ) :=
  HomogeneousIdeal (grading k n)

def IsSaturated {k : Type u} [Field k] {n : ℕ} (I : ProjectiveIdeal k n) : Prop :=
  ∀ f : CoordinateRing k n,
    (∃ m : ℕ, ∀ g ∈ (HomogeneousIdeal.irrelevant (grading k n)).toIdeal ^ m,
      g * f ∈ I) → f ∈ I

noncomputable def idealPiece {k : Type u} [Field k] {n : ℕ} (I : ProjectiveIdeal k n) (d : ℕ) :
    Submodule k (grading k n d) :=
  (I.toIdeal.restrictScalars k).comap (grading k n d).subtype

def HasHilbertPolynomial {k : Type u} [Field k] {n : ℕ}
    (I : ProjectiveIdeal k n) (P : Polynomial ℚ) : Prop :=
  ∃ N : ℕ, ∀ d ≥ N,
    (Module.finrank k ((grading k n d) ⧸ idealPiece I d) : ℚ) = P.eval (d : ℚ)

/-- The relevant minimal primes are the irreducible components of the projective
support. Their affine cones have dimension one more than the components. -/
def IsPurePositiveDimensional {k : Type u} [Field k] {n : ℕ}
    (I : ProjectiveIdeal k n) : Prop :=
  let components := {p ∈ I.toIdeal.minimalPrimes |
    ¬ (HomogeneousIdeal.irrelevant (grading k n)).toIdeal ≤ p}
  components.Nonempty ∧
    ∃ r : ℕ, 0 < r ∧ ∀ p ∈ components,
      ringKrullDim (CoordinateRing k n ⧸ p) = ((r + 1 : ℕ) : WithBot ℕ∞)

/-- Affine Zariski topology using linear functionals as polynomial coordinates. -/
abbrev affineZariski (k : Type u) [Field k] (E : Type v) [AddCommGroup E] [Module k E] :
    TopologicalSpace E :=
  TopologicalSpace.generateFrom
    {U | ∃ p : MvPolynomial (E →ₗ[k] k) k,
      U = {x | MvPolynomial.eval (fun ℓ => ℓ x) p ≠ 0}}

/-- The topology on rank-r subspaces is the quotient topology from ordered frames.
The same formula on all subspaces induces the Grassmannian topology on that rank locus. -/
abbrev grassmannZariski (k : Type u) [Field k] (E : Type v) [AddCommGroup E] [Module k E]
    (r : ℕ) : TopologicalSpace (Submodule k E) :=
  TopologicalSpace.coinduced
    (fun b : {b : Fin r → E // LinearIndependent k b} => Submodule.span k (Set.range b.val))
    (TopologicalSpace.induced Subtype.val (affineZariski k (Fin r → E)))

abbrev projectiveZariski (k : Type u) [Field k] (E : Type v) [AddCommGroup E] [Module k E] :
    TopologicalSpace (Projectivization k E) :=
  TopologicalSpace.coinduced (Projectivization.mk' k)
    (TopologicalSpace.induced Subtype.val (affineZariski k E))

def Generally {X : Type*} [TopologicalSpace X] (P : X → Prop) : Prop :=
  ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, P x

def IsHilbertSubvarietyAt {k : Type u} [Field k] {n : ℕ}
    (W : Set (ProjectiveIdeal k n)) (m r : ℕ) : Prop :=
  letI := grassmannZariski k (grading k n m) r
  (∀ I ∈ W, Module.finrank k (idealPiece I m) = r) ∧
    Set.InjOn (fun I => idealPiece I m) W ∧
    IsLocallyClosed ((fun I => idealPiece I m) '' W) ∧
    IsIrreducible ((fun I => idealPiece I m) '' W)

def GenerallyOnHilbertSubvariety {k : Type u} [Field k] {n : ℕ}
    (W : Set (ProjectiveIdeal k n)) (P : W → Prop) : Prop :=
  ∃ M : ℕ, ∀ m ≥ M, ∃ r : ℕ,
    IsHilbertSubvarietyAt W m r ∧
    (letI := TopologicalSpace.induced (fun I : W => idealPiece I.val m)
      (grassmannZariski k (grading k n m) r)
     Generally P)

def GenerallyContaining {k : Type u} [Field k] {n : ℕ}
    (I : ProjectiveIdeal k n) (d : ℕ) (P : Projectivization k (idealPiece I d) → Prop) :
    Prop :=
  letI := projectiveZariski k (idealPiece I d)
  Generally P

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ), 3 ≤ n →
    ∀ (P : Polynomial ℚ) (W : Set (ProjectiveIdeal k n)),
      (∀ I ∈ W, IsSaturated I ∧ HasHilbertPolynomial I P) →
      GenerallyOnHilbertSubvariety W (fun I => IsPurePositiveDimensional I.val) →
      ∃ D : ℕ, ∀ d ≥ D, GenerallyOnHilbertSubvariety W (fun I =>
        GenerallyContaining I.val d (fun F =>
          ∀ J : W, F.submodule.map (idealPiece I.val d).subtype ≤ idealPiece J.val d → J = I)) := by
  sorry

end OMA.S_mo_298268
