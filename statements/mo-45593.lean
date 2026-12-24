import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
Source: https://mathoverflow.net/questions/45593
Credit: @Kay0k1

The different-weight extension question in the last paragraph.
Work after applying the exact weight-graded functors to a short exact
sequence of realizations. S i is the resulting sequence at weight i.
Purity puts the two ends in distinct weights a and b. A P-structure
on a pure piece X is a pairing X to D X satisfying any condition P
stable under transport by isomorphisms (D may include a weight twist).

The middle has a unique graded P-structure inducing the specified
pairings: at a it restricts along the inclusion, at b it is pulled
back from the quotient. All other pieces are zero. No splitting of
the original extension is assumed. This isolates the categorical
argument, assuming exactness on graded pieces, and does not address
faithfulness on higher derived morphisms.
-/

namespace OMA.S_mo_45593

open CategoryTheory CategoryTheory.Limits Opposite

def pull {C : Type} [Category C] (D : Cᵒᵖ ⥤ C) {X Y : C}
    (f : X ⟶ Y) (q : Y ⟶ D.obj (op Y)) : X ⟶ D.obj (op X) :=
  f ≫ q ≫ D.map f.op

theorem main :
    ∀ (C : Type) [Category.{0} C] [Preadditive C] [Balanced C]
      (S : ℤ → ShortComplex C) (a b : ℤ), a ≠ b →
      (∀ i, (S i).ShortExact) →
      (∀ i, i ≠ a → IsZero (S i).X₁) →
      (∀ i, i ≠ b → IsZero (S i).X₃) →
      ∀ (D : ℤ → Cᵒᵖ ⥤ C) (P : ∀ i (X : C), (X ⟶ (D i).obj (op X)) → Prop),
      (∀ i (X Y : C) (f : X ⟶ Y) [IsIso f] q, P i Y q → P i X (pull (D i) f q)) →
      (∀ i (X : C), IsZero X → ∀ q, P i X q) →
      ∀ (u : (S a).X₁ ⟶ (D a).obj (op (S a).X₁))
        (v : (S b).X₃ ⟶ (D b).obj (op (S b).X₃)),
      P a _ u → P b _ v →
      ∃! w : ∀ i, (S i).X₂ ⟶ (D i).obj (op (S i).X₂),
        (∀ i, P i _ (w i)) ∧ pull (D a) (S a).f (w a) = u ∧
        w b = pull (D b) (S b).g v := by
  sorry

end OMA.S_mo_45593
