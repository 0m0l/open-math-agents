import Mathlib

/-!
# When does the natural simplicial enrichment of the category of cdgas compute the derived mapping space?

Source: https://mathoverflow.net/questions/247953
Asked by David Carchedi. Credit: @evnsnclr.

The final sentence asks whether every CDGA map that is, on underlying graded algebras,
the inclusion into a tensor product with an acyclic factor induces a trivial Kan
fibration on simplicial mapping spaces into every CDGA.

The opening sentence specifies a characteristic-zero field and leaves the grading
unrestricted. We use integer grading and the degree-one differential of the
algebraic forms in the second sentence. The tensor inclusion in the final sentence
uses unital algebras and the signed graded tensor product. In that sentence we read
acyclic as having the cohomology of the field via the unit, in keeping with the
preceding discussion of trivial cofibrations. The inclusion of the factor into
the underlying graded algebra need only be a graded algebra morphism.

The formula for the enrichment uses algebraic forms on each simplex. We specify
the tensor with these forms by its universal property over the target CDGA: a
morphism out of it is determined by a morphism out of the target and the images
of the degree-zero barycentric coordinates, whose sum is one. The images of the
differentials of the coordinates follow by compatibility with the differential.
For the trivial Kan fibration in the final sentence, we express the right lifting
property against every simplex boundary, using compatible restrictions to all its
proper faces. Dimension zero is included, with empty boundary.

Controls checked with exact arithmetic. In boundary dimensions zero through four,
for simplices of dimensions zero through five, we compared membership in the
boundary with factorization through the unique proper face given by the image.
For pairs of faces we compared pullback by the composite with successive
coordinate pullbacks on rational coordinate tuples.

For a degree-one obstruction, consider the factor ℚ[x,x⁻¹,z] with an exterior
generator η in degree one and differential d(x) = xη, d(z) = η, d(η) = 0.
For Laurent exponents from −3 to 3 and target z-degree at most six, we checked
that the differential on each Laurent component has full row rank and has the
expected kernel, with constants in the exponent-zero component. The two vertices
into ℚ given by x = 1 and x = 2, both with z = 0, would require a polynomial path
of units with distinct endpoint values.

Not stated here: The background assertion about derived mapping spaces and the
broader request for other classes of maps. The final sentence gives the specific
class for which the question asks for a yes or no answer.
-/

namespace OMA.S_mo_247953

open scoped BigOperators TensorProduct

universe u v

structure GradedCommAlg (k : Type u) [Field k] where
  carrier : Type v
  [ring : Ring carrier]
  [algebra : Algebra k carrier]
  grade : ℤ → Submodule k carrier
  [grading : GradedAlgebra grade]
  gradedComm : ∀ (i j : ℤ) (x y : carrier), x ∈ grade i → y ∈ grade j →
    x * y = (-1 : k) ^ (i * j) • (y * x)

variable {k : Type u} [Field k]

instance : CoeSort (GradedCommAlg.{u,v} k) (Type v) := ⟨GradedCommAlg.carrier⟩

instance (A : GradedCommAlg.{u,v} k) : Ring A := A.ring

instance (A : GradedCommAlg.{u,v} k) : Algebra k A := A.algebra

instance (A : GradedCommAlg.{u,v} k) : GradedAlgebra A.grade := A.grading

structure CDGA (k : Type u) [Field k] where
  graded : GradedCommAlg.{u,v} k
  d : graded →ₗ[k] graded
  d_mem : ∀ (i : ℤ) (x : graded), x ∈ graded.grade i → d x ∈ graded.grade (i + 1)
  d_sq : ∀ x : graded, d (d x) = 0
  leibniz : ∀ (i : ℤ) (x y : graded), x ∈ graded.grade i →
    d (x * y) = d x * y + (-1 : k) ^ i • (x * d y)

instance : CoeSort (CDGA.{u,v} k) (Type v) := ⟨fun A => A.graded.carrier⟩

instance (A : CDGA.{u,v} k) : Ring A := A.graded.ring

instance (A : CDGA.{u,v} k) : Algebra k A := A.graded.algebra

abbrev Hom (A B : CDGA.{u,v} k) :=
  { f : GradedAlgHom k A.graded.grade B.graded.grade // ∀ x : A, f (A.d x) = B.d (f x) }

def Hom.comp {A B C : CDGA.{u,v} k} (g : Hom B C) (f : Hom A B) : Hom A C :=
  ⟨g.val.comp f.val, fun x => by
    change g.val (f.val (A.d x)) = C.d (g.val (f.val x))
    rw [f.property, g.property]⟩

/-- The unit induces an isomorphism on cohomology. -/
def Acyclic (K : CDGA.{u,v} k) : Prop :=
  (∀ x : K, x ∈ K.graded.grade 0 → K.d x = 0 →
    ∃ (r : k) (y : K), y ∈ K.graded.grade (-1) ∧ x = algebraMap k K r + K.d y) ∧
  (∀ (r : k) (y : K), y ∈ K.graded.grade (-1) → algebraMap k K r = K.d y → r = 0) ∧
  (∀ (i : ℤ), i ≠ 0 → ∀ x : K, x ∈ K.graded.grade i → K.d x = 0 →
    ∃ y : K, y ∈ K.graded.grade (i - 1) ∧ x = K.d y)

/-- Multiplication of the two graded images identifies the signed tensor product
with the underlying graded algebra of C. -/
def IsGradedTensorInclusion {A C : CDGA.{u,v} k} (f : Hom A C) (K : CDGA.{u,v} k) : Prop :=
  ∃ g : GradedAlgHom k K.graded.grade C.graded.grade,
    Function.Bijective
      ((TensorProduct.lift (LinearMap.mul k C)).comp
        (TensorProduct.map f.val.toAlgHom.toLinearMap g.toAlgHom.toLinearMap))

/-- A presentation of the tensor of B with the algebraic forms on the n-simplex. -/
structure SimplexForms (B : CDGA.{u,v} k) (n : ℕ) where
  obj : CDGA.{u,v} k
  incl : Hom B obj
  coord : Fin (n + 1) → obj
  coord_mem : ∀ i, coord i ∈ obj.graded.grade 0
  sum_coord : ∑ i, coord i = 1
  universal : ∀ (D : CDGA.{u,v} k) (g : Hom B D) (t : Fin (n + 1) → D),
    (∀ i, t i ∈ D.graded.grade 0) → (∑ i, t i = 1) →
    ∃! f : Hom obj D, f.comp incl = g ∧ ∀ i, f.val (coord i) = t i

/-- Pullback along a face, given on each coordinate by summing over its preimage. -/
noncomputable def SimplexForms.pullback {B : CDGA.{u,v} k} {m n : ℕ}
    (X : SimplexForms B n) (Y : SimplexForms B m)
    (p : Fin (m + 1) ↪o Fin (n + 1)) : Hom X.obj Y.obj :=
  Classical.choose (X.universal Y.obj Y.incl
    (fun i => ∑ j, if p j = i then Y.coord j else 0)
    (by
      intro i
      exact Submodule.sum_mem _ fun j _ => by
        split
        · exact Y.coord_mem j
        · exact Submodule.zero_mem _)
    (by
      rw [Finset.sum_comm]
      simpa using Y.sum_coord)).exists

/-- The boundary lifting criterion for precomposition by f. -/
def IsTrivialKanFibration {A C : CDGA.{u,v} k} (f : Hom A C) (B : CDGA.{u,v} k) : Prop :=
  ∀ (n : ℕ) (X : (m : ℕ) → m ≤ n → SimplexForms B m)
    (b : Hom A (X n le_rfl).obj)
    (c : (m : ℕ) → (hm : m < n) → (Fin (m + 1) ↪o Fin (n + 1)) → Hom C (X m hm.le).obj),
    (∀ (m : ℕ) (hm : m < n) (p : Fin (m + 1) ↪o Fin (n + 1)),
      (c m hm p).comp f = ((X n le_rfl).pullback (X m hm.le) p).comp b) →
    (∀ (l m : ℕ) (hl : l < n) (hm : m < n)
      (p : Fin (l + 1) ↪o Fin (m + 1)) (q : Fin (m + 1) ↪o Fin (n + 1)),
      ((X m hm.le).pullback (X l hl.le) p).comp (c m hm q) = c l hl (p.trans q)) →
    ∃ a : Hom C (X n le_rfl).obj, a.comp f = b ∧
      ∀ (m : ℕ) (hm : m < n) (p : Fin (m + 1) ↪o Fin (n + 1)),
        ((X n le_rfl).pullback (X m hm.le) p).comp a = c m hm p

theorem main :
    ∀ (k : Type u) [Field k] [CharZero k] (A B C K : CDGA.{u,v} k)
      (f : Hom A C), Acyclic K → IsGradedTensorInclusion f K → IsTrivialKanFibration f B := by
  sorry

end OMA.S_mo_247953
