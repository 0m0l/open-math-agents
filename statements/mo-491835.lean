import Mathlib

/-!
# Cartan decomposition over a local reduced ring, case SL_2
Source: https://mathoverflow.net/questions/491835
The asker works with a local reduced ring R, a split simply connected semisimple group G
and g in G(R[t,t^-1]) which lies fibrewise (at every point x of Spec R, over the residue field k(x))
in G(k(x)[t]) t^lambda G(k(x)[t]); he asks whether g lies in G(R[t]) t^lambda G(R[t]),
and remarks that even SL_2 is not clear.  The claim below settles the case G = SL_2,
lambda = n in Z_{>=0} (the dominant cocharacter t -> diag(t^n, t^-n)), for every local reduced ring R.
-/

open LaurentPolynomial Polynomial

namespace OMA.S_mo_491835

theorem main : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsReduced R] (n : ℕ)
    (g : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]), g.det = 1 →
    (∀ P : PrimeSpectrum R, ∃ A B : Matrix (Fin 2) (Fin 2) (P.asIdeal.ResidueField)[X],
      A.det = 1 ∧ B.det = 1 ∧
      g.map (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R P.asIdeal.ResidueField)) =
        A.map (toLaurent (R := P.asIdeal.ResidueField)) *
          !![(T (n : ℤ) : P.asIdeal.ResidueField[T;T⁻¹]), 0; 0, T (-(n : ℤ))] *
          B.map (toLaurent (R := P.asIdeal.ResidueField))) →
    ∃ A B : Matrix (Fin 2) (Fin 2) R[X], A.det = 1 ∧ B.det = 1 ∧
      g = A.map (toLaurent (R := R)) * !![(T (n : ℤ) : R[T;T⁻¹]), 0; 0, T (-(n : ℤ))] *
          B.map (toLaurent (R := R)) := by
  sorry

end OMA.S_mo_491835
