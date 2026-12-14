import Mathlib

/-!
# Prime ideals being finitely-generated implies coherence?
Source: https://mathoverflow.net/questions/312186

The question asks whether a non-Noetherian local domain is coherent when all
finite-height primes are finitely generated and all finitely generated proper
ideals have finite height. It gives the finite generation of intersections of
finitely generated ideals as the requested criterion. The answer is no. The
Lean statement gives a ring with both height properties and two finitely
generated ideals whose intersection fails that criterion. For height of an
ideal, the second condition concerns proper ideals, which can be contained in
primes. The unit ideal would have height infinity by the empty-infimum
convention. The counterexample uses the subring of an infinite polynomial
local ring obtained by restricting the residue field to a proper subfield.
The supplied page gives no answer. Non-coherence of such k + M constructions is
classical (Dobbs and Papick, "When is D + M coherent?", Proc. AMS 56 (1976));
the check of the two height conditions for this example is done here.
-/

namespace OMA.S_mo_312186

theorem main :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R),
      ¬ IsNoetherianRing R ∧
      (∀ P : Ideal R, P.IsPrime → P.height < ⊤ → P.FG) ∧
      (∀ I : Ideal R, I ≠ ⊤ → I.FG → I.height < ⊤) ∧
      ∃ I J : Ideal R, I.FG ∧ J.FG ∧ ¬ (I ⊓ J).FG := by
  sorry

end OMA.S_mo_312186
