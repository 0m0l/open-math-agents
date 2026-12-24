import Mathlib

/-!
# The Frobenius-kernel factorization of an endomorphism

Vladimir Drinfeld, *On the Lau group scheme*, Lemma 5.2.1.
https://arxiv.org/abs/2307.06194

The exactness of Verschiebung followed by Frobenius is (3.2); the two
commuting squares express naturality under the endomorphism and its
Frobenius pullback. We state the argument in an abelian category, as for
the abelian sheaves represented by the groups in the paper.
-/

namespace OMA.S_arxiv_2307_06194

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∀ {C : Type*} [Category C] [Abelian C]
    {G H : C} (F : G ⟶ H) (V : H ⟶ G)
    (hVF : V ≫ F = 0) (hex : (ShortComplex.mk V F hVF).Exact)
    (f : G ⟶ G) (fTwist : H ⟶ H)
    (hF : f ≫ F = F ≫ fTwist) (hV : V ≫ f = fTwist ≫ V)
    (hfTwist : fTwist = 0),
    (∃ g : cokernel (kernel.ι F) ⟶ kernel F,
      cokernel.π (kernel.ι F) ≫ g ≫ kernel.ι F = f) ∧ f ≫ f = 0 := by
  sorry

end OMA.S_arxiv_2307_06194
