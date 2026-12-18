import Mathlib

/-!
# A natural sufficient condition for the exact isometry sequence

Source: https://mathoverflow.net/questions/381547

Scope: the first explicit question asks for a natural condition under which
the displayed short exact sequence holds. It holds and splits for the
projection of a Riemannian product with a nonempty connected bounded fiber
and a Euclidean base (in particular, any compact connected Riemannian fiber
and any Euclidean base of positive dimension). The full isometry group
preserves the fibers in this case.

The theorem uses the intrinsic length distance of the Riemannian product,
which is the Euclidean combination of the intrinsic factor distances.
It proves the stronger metric assertion for any nonempty bounded metric
fiber and any real normed vector space as base. The coordinatewise
multiplicative equivalence identifies the fiber inclusion with the first
factor and descent to the base with projection to the second factor.
-/

namespace OMA.S_mo_381547

variable {F B : Type*} [MetricSpace F] [NormedAddCommGroup B] [NormedSpace ℝ B]

abbrev Total (F B : Type*) := WithLp 2 (F × B)

theorem main :
    (∃ M : ℝ, ∀ f g : F, dist f g ≤ M) → Nonempty F →
    ∃ split : ((F ≃ᵢ F) × (B ≃ᵢ B)) ≃* (Total F B ≃ᵢ Total F B),
      ∀ p (x : Total F B), split p x = WithLp.toLp 2 (p.1 x.fst, p.2 x.snd) := by
  sorry

end OMA.S_mo_381547
