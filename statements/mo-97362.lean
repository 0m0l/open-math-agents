import Mathlib

/-!
# MathOverflow 97362: On small generators of an infinity category
Source: https://mathoverflow.net/questions/97362/on-small-generators-of-an-infinity-category
Credit: David Carchedi

The assertion is false already in the nerve of the ordinary category of
`𝔽₂`-vector spaces, with the full subcategory on the one-dimensional space.
For a vector space `V`, maps from the generator to `V` are indexed by their
values at 1. The displayed coproduct map sends the basis vector at `v` to `v`.
The first clause is the kernel-pair coequalizer universal property for that
map, for every `V`. In an ordinary category, the colimit of a Čech nerve is
the coequalizer of its two degree-one face maps: a degree-zero map
agreeing on those faces determines the map from every higher degree by
composition with any vertex projection. Limits and colimits of diagrams
in an ordinary category agree with those of the corresponding diagrams
in its nerve, as the mapping spaces are discrete.

In the second clause, for `V = 𝔽₂²`, a family of maps to `𝔽₂` compatible
with the comma diagram is specified by its values `q v` at 1. The relation
`q (a • v) = a • q v` describes every endomorphism of the generator over
`V`, since these are scalar multiplications. A factorization of this cocone
through the canonical one would be a linear map whose value at every `v`
is `q v`.
-/

namespace OMA.S_mo_97362

abbrev F := ZMod 2

noncomputable def cover (V : Type) [AddCommGroup V] [Module F V] :
    (V →₀ F) →ₗ[F] V :=
  Finsupp.linearCombination F id

theorem main :
    (∀ (V W : Type) [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
        (g : (V →₀ F) →ₗ[F] W),
      (∀ x y, cover V x = cover V y → g x = g y) →
        ∃! h : V →ₗ[F] W, h.comp (cover V) = g) ∧
    (∃ q : F × F → F,
      (∀ (a : F) (v : F × F), q (a • v) = a • q v) ∧
      ¬ ∃ h : (F × F) →ₗ[F] F, ∀ v, h v = q v) := by
  sorry

end OMA.S_mo_97362
