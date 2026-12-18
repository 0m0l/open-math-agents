import Mathlib

/-!
# Strictly positive definite kernels on the objects of a category
Source: https://mathoverflow.net/questions/352479

The asker wants positive definite kernels `K : Ob C x Ob C -> R` on (the objects of) a category,
i.e. every Gram matrix `K[I]` on a finite set of distinct objects is positive definite, and asks
whether such kernels are trivial or fail to exist for some classes of categories.

Claim formalized here: for every finite category `C` (finitely many objects, finite hom sets) in
which two objects joined by morphisms in both directions are equal (skeletal and without
nontrivial cycles, e.g. every finite poset), the canonical hom-count kernel
`K(A, B) = sum over D of |Hom(D, A)| * |Hom(D, B)|` is symmetric and *strictly* positive definite
on every finite set of objects. So non-trivial (non-Kronecker) kernels exist and are built from
the morphism structure itself.
-/

namespace OMA.S_mo_352479

open CategoryTheory

theorem main : ∀ (C : Type) [Category C] [Fintype C] [∀ A B : C, Fintype (A ⟶ B)],
    (∀ A B : C, Nonempty (A ⟶ B) → Nonempty (B ⟶ A) → A = B) →
    (∀ A B : C, (∑ D : C, (Fintype.card (D ⟶ A) : ℝ) * (Fintype.card (D ⟶ B) : ℝ)) =
        ∑ D : C, (Fintype.card (D ⟶ B) : ℝ) * (Fintype.card (D ⟶ A) : ℝ)) ∧
    ∀ (S : Finset C) (v : C → ℝ), (∃ A ∈ S, v A ≠ 0) →
      0 < ∑ A ∈ S, ∑ B ∈ S, v A * v B *
        (∑ D : C, (Fintype.card (D ⟶ A) : ℝ) * (Fintype.card (D ⟶ B) : ℝ)) := by
  sorry

end OMA.S_mo_352479
