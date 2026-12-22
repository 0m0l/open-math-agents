import Mathlib

/-!
# Enough injectives in the mapping cylinder category

Source: https://mathoverflow.net/questions/99908

The question asks whether abelian categories with enough injectives give
enough injectives in the category of triples (M, N, φ : N ⟶ τ M) for a
left exact functor τ from A to B. The answer is yes.

Mathlib's comma category of the identity on B and τ is precisely the
category of these triples and commuting squares. Left exactness is
preservation of finite limits. The proof constructs injective triples
from injectives I in A and J in B using the first projection τ I × J ⟶ τ I.

The page discusses possible approaches in comments. The motivating
identification involving étale sheaves is outside the statement.
-/

namespace OMA.S_mo_99908

open CategoryTheory CategoryTheory.Limits

universe uA uB vA vB

theorem main :
    ∀ (A : Type uA) [Category.{vA} A] (B : Type uB) [Category.{vB} B]
      [Abelian A] [Abelian B] (τ : A ⥤ B) [PreservesFiniteLimits τ],
      EnoughInjectives A → EnoughInjectives B → EnoughInjectives (Comma (𝟭 B) τ) := by
  sorry

end OMA.S_mo_99908
