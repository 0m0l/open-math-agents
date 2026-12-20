import Mathlib

/-!
# Generalization of the Castelnuovo–Severi inequality

Source: https://mathoverflow.net/questions/426576

Let X be a smooth projective geometrically integral curve over a perfect field k, with three
nonconstant k-morphisms to smooth projective geometrically integral curves. Suppose every pair
factors jointly through no morphism X → X' of degree greater than one, so that
Castelnuovo–Severi applies to every pair. Does there always exist an upper bound on the genus of
X strictly smaller than the smallest of the three pairwise Castelnuovo–Severi bounds?

We use the equivalent function-field data. A curve field is a finite extension of k(t) with
k algebraically closed in that extension. A morphism acts by an embedding in the reverse
direction. Its degree is the index of its image. A pair has no common intermediate cover
of degree greater than one exactly when the two images generate the source function field.
We compute the genus as the dimension of the first Čech cohomology of the structure sheaf
for a cover by two affine opens. Normal finitely generated subalgebras with fraction field K
are the rings of nonempty affine opens of the smooth projective model. Such opens cover if
each valuation ring over k contains one of their rings. The intersection has ring generated
by the products of the two rings, by separatedness. Its quotient by the sum of the two
rings computes the first cohomology. Every such cover gives the same dimension, and two
affine opens suffice. Nonconstant morphisms include degree-one morphisms.
-/

namespace OMA.S_mo_426576

/-- The function field of a smooth projective geometrically integral curve over a perfect field. -/
def IsCurveField (k K : Type*) [Field k] [Field K] [Algebra k K] : Prop :=
  (∃ t : K, Transcendental k t ∧ 0 < Module.finrank (IntermediateField.adjoin k {t}) K) ∧
    ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K)

/-- A coordinate ring of a nonempty affine open in the smooth projective model. -/
def IsChart {k K : Type*} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) : Prop :=
  Algebra.FiniteType k A ∧ IsIntegrallyClosed A ∧
    IntermediateField.adjoin k (A : Set K) = ⊤

/-- Each point of the smooth projective model belongs to one of the two affine opens. -/
def IsCover {k K : Type*} [Field k] [Field K] [Algebra k K] (A B : Subalgebra k K) : Prop :=
  IsChart A ∧ IsChart B ∧
    ∀ V : Subalgebra k K, (∀ x : K, x ∈ V ∨ x⁻¹ ∈ V) → A ≤ V ∨ B ≤ V

/-- Sections over the intersection of the affine opens. -/
def overlap {k K : Type*} [Field k] [Field K] [Algebra k K] (A B : Subalgebra k K) :
    Submodule k K :=
  Submodule.span k {x | ∃ a : A, ∃ b : B, x = (a : K) * (b : K)}

/-- The dimension of first Čech cohomology for this cover. -/
noncomputable def coverGenus {k K : Type*} [Field k] [Field K] [Algebra k K]
    (A B : Subalgebra k K) : ℕ :=
  Module.finrank k
    (overlap A B ⧸ (A.toSubmodule ⊔ B.toSubmodule).comap (overlap A B).subtype)

/-- The genus of the smooth projective model. -/
noncomputable def genus (k K : Type*) [Field k] [Field K] [Algebra k K] : ℕ :=
  sInf {n | ∃ A B : Subalgebra k K, IsCover A B ∧ coverGenus A B = n}

/-- The degree of the curve morphism inducing this embedding. -/
noncomputable def degree {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] (f : L →ₐ[k] K) : ℕ :=
  Module.finrank f.fieldRange K

/-- The Castelnuovo–Severi upper bound for two maps. -/
def pairBound (d e g h : ℕ) : ℕ :=
  d * g + e * h + (d - 1) * (e - 1)

universe u

theorem main :
    ∀ (k K L M N : Type u) [Field k] [PerfectField k]
      [Field K] [Field L] [Field M] [Field N]
      [Algebra k K] [Algebra k L] [Algebra k M] [Algebra k N],
    IsCurveField k K → IsCurveField k L → IsCurveField k M → IsCurveField k N →
    ∀ (f : L →ₐ[k] K) (g : M →ₐ[k] K) (h : N →ₐ[k] K),
    0 < degree f → 0 < degree g → 0 < degree h →
    f.fieldRange ⊔ g.fieldRange = ⊤ →
    f.fieldRange ⊔ h.fieldRange = ⊤ →
    g.fieldRange ⊔ h.fieldRange = ⊤ →
    ∃ B : ℕ, genus k K ≤ B ∧
      B < pairBound (degree f) (degree g) (genus k L) (genus k M) ∧
      B < pairBound (degree f) (degree h) (genus k L) (genus k N) ∧
      B < pairBound (degree g) (degree h) (genus k M) (genus k N) := by sorry

end OMA.S_mo_426576
