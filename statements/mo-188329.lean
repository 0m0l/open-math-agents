import Mathlib

/-!
# Finite limits in rings do not preserve finite generation or the Noetherian property
Source: https://mathoverflow.net/questions/188329

The asker computes that, for a Zariski cover, B is the limit (equalizer/pullback) of the localizations
and asks whether a general principle of the form "a finite limit of rings with property P again has
property P" could replace the case-by-case computation, for properties such as being a finitely
generated algebra or being Noetherian.

Precise claim: for every field k there are two k-algebra homomorphisms f, g from the finitely generated
k-algebra k[y][x] to the finitely generated k-algebra k[y] whose equalizer (a finite limit in the category
of rings, and in k-algebras) is neither a finitely generated k-algebra nor a Noetherian ring.
So no such general principle holds for these properties. (The equalizer is k + x k[x,y].)
-/

namespace OMA.S_mo_188329

theorem main : ∀ (k : Type) [Field k],
    ∃ f g : Polynomial (Polynomial k) →ₐ[k] Polynomial k,
      ¬ IsNoetherianRing (AlgHom.equalizer f g) ∧ ¬ (AlgHom.equalizer f g).FG := by
  sorry

end OMA.S_mo_188329
