import Mathlib

/-!
# Patching: a module over a power series ring whose action factors through a complete local ring
Source: https://mathoverflow.net/questions/389735
In the patching argument of Calegari-Geraghty (Prop. 2.3) one has a power series ring
S = O[[y_1,...,y_g]], a complete Noetherian local O-algebra R, and a module X, finitely generated
over S, on which S and R both act (O-linearly, compatibly). The paper says the image of S in
End_O(X) lies in the image of R. The asker's Questions 2 and 3 ask why this makes X a finite
R-module (Q2) and why one can then choose an O-algebra homomorphism iota : S -> R through which
S acts on X (Q3).
The claim below proves both: under the hypothesis that every element of S acts on X as some
element of R, X is a finitely generated R-module, and there is an O-algebra homomorphism
iota : S -> R with s . x = iota(s) . x for all s and x.
-/

namespace OMA.S_mo_389735

theorem main : ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (R : Type) [CommRing R] [Algebra O R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsLocalHom (algebraMap O R)]
    (g : ℕ) (X : Type) [AddCommGroup X] [Module O X] [Module R X] [IsScalarTower O R X]
    [Module (MvPowerSeries (Fin g) O) X] [IsScalarTower O (MvPowerSeries (Fin g) O) X],
    Module.Finite (MvPowerSeries (Fin g) O) X →
    (∀ s : MvPowerSeries (Fin g) O, ∃ r : R, ∀ x : X, s • x = r • x) →
    Module.Finite R X ∧
      ∃ ι : MvPowerSeries (Fin g) O →ₐ[O] R, ∀ (s : MvPowerSeries (Fin g) O) (x : X),
        s • x = ι s • x := by
  sorry

end OMA.S_mo_389735
