import Mathlib

/-!
# Groups with exactly two non-real classes: the real part of a non-real character at an element of order 4

Source: https://mathoverflow.net/questions/479178
Credit: Sudharsan Rajendiran

Let `G` be a finite group with exactly two conjugacy classes that are not self-inverse (a class is
self-inverse if its elements are conjugate to their inverses). Let `x` lie in one of these two
classes and have order 4. By Brauer's permutation lemma `G` has exactly two non-real-valued
irreducible complex characters `χ` and its conjugate. Writing `χ(x) = a + i b`, question A of the
post asks whether `a = 0`. The asker notes that `a = 0` would follow from a more general
conjecture of theirs (for solvable groups whose real characters on self-inverse classes form a
non-singular matrix, every element of 2-power order is self-inverse), and gives examples where
it holds; we state `a = 0`, in the direction the asker expects.

Conventions: irreducible complex characters are characters of simple objects of `FDRep ℂ G`;
a character is non-real-valued if some value has nonzero imaginary part; a conjugacy class `c` is
not self-inverse if some (equivalently every) `y` with class `c` is not conjugate to `y⁻¹`.
-/

namespace OMA.S_mo_479178

/-- The set of conjugacy classes of `G` that are not self-inverse. -/
def nonRealClasses (G : Type) [Group G] : Set (ConjClasses G) :=
  {c | ∃ y : G, ConjClasses.mk y = c ∧ ¬ IsConj y y⁻¹}

theorem main :
    ∀ (G : Type) [Group G] [Fintype G], (nonRealClasses G).ncard = 2 →
      ∀ x : G, orderOf x = 4 → ¬ IsConj x x⁻¹ →
        ∀ V : FDRep ℂ G, CategoryTheory.Simple V →
          (∃ g : G, (V.character g).im ≠ 0) → (V.character x).re = 0 := by
  sorry

end OMA.S_mo_479178
