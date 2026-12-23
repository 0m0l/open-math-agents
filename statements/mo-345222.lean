import Mathlib.Init

/-!
A formula with an extension term, requiring no normality of the
blowup. Put U = X minus Y = X' minus E, E the inverse image of Y.
Let A,B,C denote Pic(X), Pic(X'), Pic(U); D,D' the Cartier divisors
on X,X' supported on Y,E respectively. Write j,j' for restriction,
p for pullback, q for pullback of supported divisors, and c,c' for
passing to line bundles.

The sequence D → A ⊕ D' → B → Pic(U)/im(j) is exact at the two
middle terms. The arrows are d ↦ (c(d),q(d)), (a,e) ↦ p(a)−c'(e),
and restriction modulo im(j). The final image is im(j')/im(j).
Thus if every line bundle on U extends over X one obtains a quotient
presentation with no extension term. In general retain the last image.
Also p is injective by projection formula and π*O_{X'}=O_X
(direct image, using normality).

Inputs: the Cartier description of bundles trivialized on the open
(a chosen trivialization supplies a rational section), and that a
supported divisor giving the trivial bundle is principal, from a unit
on U. Such a unit is the same rational function on both models, and
its divisors pull back. No generation by prime exceptional components
or splitting is assumed.
-/
namespace OMA.S_mo_345222


theorem main :
    ∀ (A B C D E R : Type) (zB : B) (zC : C)
      (add : B → B → B) (neg : B → B)
      (j : A → C) (j' : B → C) (p : A → B)
      (c : D → A) (c' : E → B) (q : D → E)
      (unitD : R → D) (unitE : R → E)
      (subD : D → D → D) (subE : E → E → E),
    (∀ a, j' (p a) = j a) →
    (∀ a, j a = zC → ∃ d, c d = a) →
    (∀ b, j' b = zC → ∃ e, c' e = b) →
    (∀ e, j' (c' e) = zC) →
    (∀ a e, j' (add (p a) (c' e)) = j a) →
    (∀ a b, j' b = j a → j' (add b (neg (p a))) = zC) →
    (∀ b x, add x (add b (neg x)) = b) →
    (∀ b, add b (neg b) = zB) →
    (∀ b x, add b (neg x) = zB → b = x) →
    (∀ d, c' (q d) = p (c d)) →
    (∀ e, c' e = zB → ∃ r, e = unitE r) →
    (∀ r, q (unitD r) = unitE r) →
    (∀ d r, c (subD d (unitD r)) = c d) →
    (∀ d t, q (subD d t) = subE (q d) (q t)) →
    (∀ e t, c' (subE e t) = add (c' e) (neg (c' t))) →
    (∀ e t, subE e (subE e t) = t) →
    (∀ a e, add (p a) (neg (c' e)) = zB ↔ ∃ d, c d = a ∧ q d = e) ∧
    (∀ b, (∃ a, j' b = j a) ↔ ∃ a e, b = add (p a) (c' e)) := by
  sorry

end OMA.S_mo_345222
