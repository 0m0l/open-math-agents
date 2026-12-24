import Mathlib

/-!
# Duality of cyclic products in the square-zero polynomial quotient

Simon Cooper and Wushi Goldring, *Hodge-Chern classes and strata-effectivity in
tautological rings*, Lemma 4.5.3.
https://arxiv.org/abs/2404.05727

For equally sized subsets of the cyclic indices, the negative product for the
first subset pairs with the positive product for the complement of the second.
The pairing vanishes off the diagonal. On the diagonal only the two uniform
choices from the linear factors contribute to the top monomial.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2404_05727

noncomputable def squareIdeal (d : ℕ) : Ideal (MvPolynomial (ZMod d) ℚ) :=
  Ideal.span (Set.range fun i : ZMod d => (MvPolynomial.X i : MvPolynomial (ZMod d) ℚ) ^ 2)

abbrev R (d : ℕ) := MvPolynomial (ZMod d) ℚ ⧸ squareIdeal d

noncomputable def ell {d : ℕ} (i : ZMod d) : R d := Ideal.Quotient.mk _ (MvPolynomial.X i)

theorem main : ∀ (d p : ℕ) [NeZero d], p.Prime →
    ∀ (I J : Finset (ZMod d)), I.card = J.card →
    I.prod (fun i : ZMod d => (p : R d) * ell i - ell (i + 1)) *
      (Jᶜ : Finset (ZMod d)).prod (fun i : ZMod d => (p : R d) * ell i + ell (i + 1)) =
      if I = J then ((p : R d) ^ d + (-1 : R d) ^ I.card) * ∏ i : ZMod d, ell i else 0 := by
  sorry

end OMA.S_arxiv_2404_05727
