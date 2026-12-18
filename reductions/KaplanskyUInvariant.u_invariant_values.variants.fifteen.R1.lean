import FormalConjectures.Paper.KaplanskyUInvariant

/-!
Reduction for `KaplanskyUInvariant.u_invariant_values.variants.fifteen` (`R1`).
-/

-- Reduction KaplanskyUInvariant.u_invariant_values.variants.fifteen.R1
-- Credit: @webtrading111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R1

open QuadraticForm KaplanskyUInvariant

def H1 : Prop :=
  (∃ (F : Type) (_ : Field F) (_ : NeZero (2 : F)),
    15 ∈ anisotropicDims F ∧ 16 ∉ anisotropicDims F) →
  IsUInvariant 15

def H2 : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NeZero (2 : F)),
    15 ∈ anisotropicDims F ∧ 16 ∉ anisotropicDims F

theorem main : H1 → H2 → type_of% @KaplanskyUInvariant.u_invariant_values.variants.fifteen :=
  fun h1 h2 => h1 h2

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R1
