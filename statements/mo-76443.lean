import Mathlib
/-! # Enriched Categories: Ideals/Submodules and algebraic geometry
Source: https://mathoverflow.net/questions/76443

The enrichment is the residual of the ideal action on submodules. Its hom
ideal is also obtained by taking an annihilator after passage to a quotient:
it is the annihilator of the image of U in M/V. This gives the module-based
flattening underlying the construction.
-/
namespace OMA.S_mo_76443
 theorem main : ∀ (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M],
    (∀ I J K : Ideal A, I * J ≤ K ↔ I ≤ K.colon (J : Set A)) ∧
    (∀ (I : Ideal A) (U V : Submodule A M), I • U ≤ V ↔ I ≤ V.colon (U : Set M)) ∧
    (∀ U : Submodule A M, (1 : Ideal A) ≤ U.colon (U : Set M)) ∧
    (∀ U V W : Submodule A M,
      W.colon (V : Set M) * V.colon (U : Set M) ≤ W.colon (U : Set M)) ∧
    (∀ U V : Submodule A M,
      V.colon (U : Set M) = (U.map V.mkQ).annihilator) := by sorry
end OMA.S_mo_76443
