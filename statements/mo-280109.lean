import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# No section of `xy = t` through the node over a DVR

Source: https://mathoverflow.net/questions/280109, first comment, by Piotr Achinger (the
question has no answer). As a possible counterexample, the comment takes
`𝒳 = {xy = t} ⊆ 𝔸²_R` for a uniformizer `t` of the DVR `R`, with `0` the node of the special
fibre, and says that one checks easily that there is no section of `π` through `0`, while the
point `(√t, √t) ∈ 𝒳(R̄)` is such a section over `R̄`.
Credit: @yhay81

Conventions. `R` is a discrete valuation ring (`IsDiscreteValuationRing`) and `t` a uniformizer
(`Irreducible t`). A section of `𝒳 → Spec R` is an `R`-point, a pair `(a, b)` of elements of
`R` with `a b = t`; it passes through the node `(0, 0)` of the special fibre `xy = 0` when
`a` and `b` both lie in the maximal ideal. For the second part, `R̄` is replaced by any local
`R`-algebra `S` whose structure map is a local homomorphism (as the integral closure is when
it is local), with an element `s` such that `s² = t`.

Stated here: (1) for every `R`-point `(a, b)` of `xy = t`, exactly one of `a, b` is a unit;
in particular no `R`-point passes through the node; (2) if `s ∈ S` satisfies `s² = t`, then
`(s, s)` is an `S`-point of `xy = t` that passes through the node.

Not stated: the question (lifting coherent sheaves from `R̄` to `R`), the comment's
conclusion about the skyscraper sheaf at the node, and the later comments.
-/

namespace OMA.S_mo_280109

/-- Over a DVR with uniformizer `t`, every point of `xy = t` has exactly one unit coordinate
(so none passes through the node), while `(s, s)` with `s² = t` in a local extension does. -/
theorem main : ∀ (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (t : R),
    Irreducible t →
      (∀ a b : R, a * b = t → (IsUnit a ↔ ¬ IsUnit b)) ∧
      (¬ ∃ a b : R, a * b = t ∧ a ∈ IsLocalRing.maximalIdeal R ∧ b ∈ IsLocalRing.maximalIdeal R) ∧
      ∀ (S : Type*) [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
        (s : S), s ^ 2 = algebraMap R S t →
          s * s = algebraMap R S t ∧ s ∈ IsLocalRing.maximalIdeal S := by
  sorry

end OMA.S_mo_280109
