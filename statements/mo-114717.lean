import Mathlib

/-!
# An inner product splits a surjection canonically by the orthogonal complement

Source: https://mathoverflow.net/questions/114717 (Extending cohomology classes to
compactifications of Kuga varieties), the comments under the question. The first comment says
that the sequence `0 → ker h^* → H^b(Ã) → H̃^b(A) → 0` splits but not naturally, since taking an
orthogonal complement is only well defined in the presence of an inner product; the second
answers that with `Ã` projective the cohomology is polarized and one can take the orthogonal
complement with respect to the polarization.

Credit: @yhay81

Conventions. Only the linear algebra behind the comments is stated, for a real inner product:
`E` (playing `H^b(Ã)`) is a finite-dimensional real inner product space, `F` a real vector space,
and `h : E → F` a surjective linear map. Then:

1. `ker h` and its orthogonal complement `(ker h)ᗮ` are complementary subspaces of `E`;
2. `h` restricted to `(ker h)ᗮ` is a bijection onto `F`;
3. hence there is a linear section `s : F → E` of `h` (`h ∘ s = id`) whose image is exactly
   `(ker h)ᗮ`: the splitting determined by the inner product.

Not stated: the polarization of the cohomology of a projective variety, its compatibility with
Hodge structures, and Gordon's Lemma 3 that the question is about.
-/

namespace OMA.S_mo_114717

theorem main :
    ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [AddCommGroup F] [Module ℝ F] (h : E →ₗ[ℝ] F), Function.Surjective h →
      IsCompl (LinearMap.ker h) (LinearMap.ker h)ᗮ ∧
      Function.Bijective (h.domRestrict (LinearMap.ker h)ᗮ) ∧
      ∃ s : F →ₗ[ℝ] E, h ∘ₗ s = LinearMap.id ∧ LinearMap.range s = (LinearMap.ker h)ᗮ := by
  sorry

end OMA.S_mo_114717
