import Mathlib

/-!
# Definition of homotopy limit of bisimplicial sets
Source: https://mathoverflow.net/questions/261579

The post asks if the proposed diagonal-simplex totalization computes the
homotopy limit for rowwise weak equivalences. It fails for the constant
walking-arrow diagram valued in the horizontally standard 1-simplex and
vertically discrete bisimplicial set.

A cosimplicial replacement factor in degree `n` is indexed by a map
`n ⟶ ⦋1⦌`, a chain in the walking arrow. In horizontal row zero the
proposed equalizer has an `r`-simplex for each compatible collection of
bisimplicial maps from the external product of the standard `n`-simplex
and the product of the standard `n`- and `r`-simplices. Here `value`
writes such maps in horizontal degree `a` and vertical degree `b`.
The three laws are naturality in the two simplex variables and the
cosimplicial compatibility in `n`.

The actual homotopy limit evaluates at the walking arrow's initial
object. Its row zero is therefore the discrete simplicial set of maps
`⦋0⦌ ⟶ ⦋1⦌`. The two rows have different sets of connected components.
The supplied page has no answer.
-/

namespace OMA.S_mo_261579

open CategoryTheory Opposite Simplicial

structure DiagonalSimplex (r : SimplexCategory) where
  value : ∀ {n a b : SimplexCategory},
    (n ⟶ ⦋1⦌) → (a ⟶ n) → (b ⟶ n) → (b ⟶ r) → (a ⟶ ⦋1⦌)
  horizontal : ∀ {n a a' b : SimplexCategory} (f : a' ⟶ a)
    (i : n ⟶ ⦋1⦌) (x : a ⟶ n) (y : b ⟶ n) (z : b ⟶ r),
    value i (f ≫ x) y z = f ≫ value i x y z
  vertical : ∀ {n a b b' : SimplexCategory} (f : b' ⟶ b)
    (i : n ⟶ ⦋1⦌) (x : a ⟶ n) (y : b ⟶ n) (z : b ⟶ r),
    value i x (f ≫ y) (f ≫ z) = value i x y z
  cosimplicial : ∀ {n m a b : SimplexCategory} (f : n ⟶ m)
    (i : m ⟶ ⦋1⦌) (x : a ⟶ n) (y : b ⟶ n) (z : b ⟶ r),
    value (f ≫ i) x y z = value i (x ≫ f) (y ≫ f) z

def DiagonalSimplex.pull {r s : SimplexCategory} (f : r ⟶ s)
    (x : DiagonalSimplex s) : DiagonalSimplex r where
  value i a b c := x.value i a b (c ≫ f)
  horizontal g i a b c := x.horizontal g i a b (c ≫ f)
  vertical g i a b c := by simpa only [Category.assoc] using x.vertical g i a b (c ≫ f)
  cosimplicial g i a b c := x.cosimplicial g i a b (c ≫ f)

def diagonalRow : SSet where
  obj r := DiagonalSimplex r.unop
  map f := ↾(DiagonalSimplex.pull f.unop)
  map_id r := by
    apply ConcreteCategory.hom_ext
    intro x
    change DiagonalSimplex.pull (𝟙 r.unop) x = x
    cases x
    simp [DiagonalSimplex.pull]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change DiagonalSimplex.pull (g.unop ≫ f.unop) x =
      DiagonalSimplex.pull g.unop (DiagonalSimplex.pull f.unop x)
    cases x
    simp [DiagonalSimplex.pull, Category.assoc]

def pointwiseRow : SSet :=
  (Functor.const _).obj (⦋0⦌ ⟶ ⦋1⦌)

theorem main : ¬ Nonempty (diagonalRow.π₀ ≃ pointwiseRow.π₀) := by
  sorry

end OMA.S_mo_261579
