import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

/-!
Source: https://mathoverflow.net/questions/46344
Credit: @Kay0k1

A degree five to six torsion propagation test for two oriented strands.
Use the framed convention. L stacks one mixed chord on top, D sums over
deletions of one mixed chord. The input is a presentation by diagram
generators in degree five, with these additive operations on the quotients.
The deletion rule on a stacked generator distinguishes deleting the new
chord from deleting an old one. We assume this rule and descent through
relations; we do not construct the STU quotient or compute its Smith form.

If degree four has no two-torsion, the two-torsion in degree five splits
off in degree six via stacking. Even without that hypothesis, loss of an
order two class forces a specific order two predecessor. For the lifting
question we model realization by the symbol map to the associated graded
of the link filtration. If stacking intertwines realization, every mod two
functional factoring through realization kills the stacked image of a
class killed by realization. This is conditional, not a claim that the
degree six torsion is exhausted by this construction.
-/

namespace OMA.S_mo_46344

structure Tower (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] where
  diagram : Type
  cls : diagram → B
  generate : ∀ P : B → Prop, P 0 → (∀ d, P (cls d)) →
    (∀ x y, P x → P y → P (x + y)) → (∀ x, P x → P (-x)) → ∀ x, P x
  stack4 : A →+ B
  stack5 : B →+ C
  del5 : B →+ A
  del6 : C →+ B
  deleteTop : ∀ d, del6 (stack5 (cls d)) = cls d + stack4 (del5 (cls d))

def Two {A : Type} [AddCommGroup A] (x : A) : Prop := x + x = 0

theorem main :
    ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      (T : Tower A B C),
    ((∀ a : A, Two a → a = 0) →
      (∀ x : B, Two x → Two (T.stack5 x) ∧ T.del6 (T.stack5 x) = x) ∧
      (∀ x y : B, Two x → Two y → T.stack5 x = T.stack5 y → x = y)) ∧
    (∀ x : B, Two x → x ≠ 0 → T.stack5 x = 0 →
      ∃ a : A, Two a ∧ a ≠ 0 ∧ T.stack4 a = x) ∧
    (∀ (U V F : Type) [AddCommGroup U] [AddCommGroup V] [AddCommGroup F]
      (r : B →+ U) (s : C →+ V) (l : U →+ V),
      (∀ d, s (T.stack5 (T.cls d)) = l (r (T.cls d))) →
      ∀ x, r x = 0 → ∀ f : V →+ F, f (s (T.stack5 x)) = 0) := by
  sorry

end OMA.S_mo_46344
