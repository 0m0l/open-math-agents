import Mathlib

/-!
# Alexander–Whitney and Eilenberg–Zilber in monoidal abelian categories

Credit: @evnsnclr
-/

namespace OMA.S_mo_303851

open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped BigOperators

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

noncomputable abbrev normalized (A : SimplicialObject C) : ChainComplex C ℕ :=
  (normalizedMooreComplex C).obj A

/-- The front face of dimension i in the simplex of dimension n. -/
def front {n : ℕ} (i : Fin (n + 1)) : ⦋i.val⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun j => ⟨j.val, by
      have hj := j.isLt
      have hi := i.isLt
      simp only [SimplexCategory.len_mk] at hj ⊢
      omega⟩,
      fun _ _ h => h⟩

/-- The back face of dimension n - i in the simplex of dimension n. -/
def back {n : ℕ} (i : Fin (n + 1)) : ⦋n - i.val⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun j => ⟨i.val + j.val, by
      have hj := j.isLt
      have hi := i.isLt
      simp only [SimplexCategory.len_mk] at hj ⊢
      omega⟩,
      fun _ _ h => Nat.add_le_add_left h _⟩

/-- A shuffle is a monotone lattice path with one unit step at each stage. -/
noncomputable def shuffles (n : ℕ) (i : Fin (n + 1)) :
    Finset ((⦋n⦌ ⟶ ⦋i.val⦌) × (⦋n⦌ ⟶ ⦋n - i.val⦌)) := by
  classical
  letI := Fintype.ofFinite ((⦋n⦌ ⟶ ⦋i.val⦌) × (⦋n⦌ ⟶ ⦋n - i.val⦌))
  exact Finset.univ.filter fun s => ∀ k : Fin (n + 1),
    (s.1.toOrderHom k).val + (s.2.toOrderHom k).val = k.val

/-- Count the second-coordinate steps preceding each first-coordinate step. -/
def shuffleInversions {n p q : ℕ} (a : Fin (n + 1) →o Fin (p + 1))
    (b : Fin (n + 1) →o Fin (q + 1)) : ℕ :=
  ∑ k : Fin n, ((a k.succ).val - (a k.castSucc).val) * (b k.castSucc).val

/-- The Alexander–Whitney component in bidegree (i, n - i). -/
noncomputable def alexanderWhitney (A B : SimplicialObject C) (n : ℕ)
    (i : Fin (n + 1)) :
    (normalized (A ⊗ B)).X n ⟶ ((normalized A).X i.val ⊗ (normalized B).X (n - i.val)) :=
  (inclusionOfMooreComplexMap (A ⊗ B)).f n ≫
    (A.map (front i).op ⊗ₘ B.map (back i).op) ≫
    ((DoldKan.PInftyToNormalizedMooreComplex A).f i.val ⊗ₘ
      (DoldKan.PInftyToNormalizedMooreComplex B).f (n - i.val))

/-- The Eilenberg–Zilber component out of bidegree (i, n - i). -/
noncomputable def eilenbergZilber (A B : SimplicialObject C) (n : ℕ)
    (i : Fin (n + 1)) :
    ((normalized A).X i.val ⊗ (normalized B).X (n - i.val)) ⟶ (normalized (A ⊗ B)).X n :=
  ((inclusionOfMooreComplexMap A).f i.val ⊗ₘ
      (inclusionOfMooreComplexMap B).f (n - i.val)) ≫
    (∑ s ∈ shuffles n i, ((-1 : ℤ) ^ shuffleInversions s.1.toOrderHom s.2.toOrderHom) •
      (A.map s.1.op ⊗ₘ B.map s.2.op)) ≫
    (DoldKan.PInftyToNormalizedMooreComplex (A ⊗ B)).f n

/-- Multiply the bidegree components and sum over the finite tensor grading. -/
noncomputable def ezAfterAw (A B : SimplicialObject C) (n : ℕ) :
    (normalized (A ⊗ B)).X n ⟶ (normalized (A ⊗ B)).X n :=
  ∑ i : Fin (n + 1), alexanderWhitney A B n i ≫ eilenbergZilber A B n i

/--
Richard Hepworth, https://mathoverflow.net/questions/303851

For any two simplicial objects in a monoidal abelian category, applying Alexander–Whitney
and then Eilenberg–Zilber is chain homotopic to the identity of the normalized chains of
their degreewise tensor product.

The opening monoidal abelian category convention uses a tensor additive in each variable,
as in Charles Rezk's first comment and as needed for the signed formulas referenced in the
question. For the sentence introducing the normalized chain complex functor, we use the
Moore realization with Mathlib's inclusion and projection. The question cites May,
Definitions 29.7. We take front faces in the first factor, back faces in the second,
and the shuffle sign given by the parity of the permutation. The sum of composites implements composition through the finite direct
sum defining the tensor grading. The line defining the homotopy symbol is expressed by the
degree-zero and positive-degree equations for a degree-raising homotopy.

Controls in degrees 0 through 3 compared the signed lattice paths with permutation
shuffles and compared the Moore formulas with the quotient by degenerate simplices on
191 basis simplices in products of standard simplices of dimensions 0 through 2. The
composite commuted with the boundary on those simplices. On the simplicial square, the
homotopy equations held with the diagonal edge sent to the upper triangle and all other
basis simplices sent to zero.

Not stated here: the literature and proof request, which is bibliographic. The opposite
composite and the homology comparison are background given in the question.
-/
theorem main :
    ∀ {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
      [MonoidalPreadditive C] (A B : SimplicialObject C),
      let N := normalized (A ⊗ B)
      ∃ h : ∀ n : ℕ, N.X n ⟶ N.X (n + 1),
        ezAfterAw A B 0 = h 0 ≫ N.d 1 0 + 𝟙 (N.X 0) ∧
        ∀ n : ℕ, ezAfterAw A B (n + 1) =
          h (n + 1) ≫ N.d (n + 2) (n + 1) + N.d (n + 1) n ≫ h n + 𝟙 (N.X (n + 1)) := by
  sorry

end OMA.S_mo_303851
