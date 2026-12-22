import Mathlib

/-!
# Intersection of localization with finitely generated subalgebra of fraction field
Source: https://mathoverflow.net/questions/133791

Can the intersection of a finite-type subalgebra of a fraction field with the
localization at a prime fail to be of finite type? Can its residue image fail as
well, even for an excellent base? Both can fail for a polynomial ring over ℚ.
The comap along the canonical embedding of the prime localization models the
intersection, and the residue map lands in Mathlib's fraction field of the
prime quotient. The question is already answered negatively on MathOverflow:
David E Speyer's answer settles all three parts using Nagata's example. The
example here is a different, simpler one over a polynomial ring in three variables.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_133791

def R := Polynomial (Polynomial (Polynomial ℚ))

noncomputable instance : CommRing R :=
  inferInstanceAs (CommRing (Polynomial (Polynomial (Polynomial ℚ))))

instance : IsDomain R := inferInstanceAs (IsDomain (Polynomial (Polynomial (Polynomial ℚ))))

noncomputable instance : Algebra ℚ R :=
  inferInstanceAs (Algebra ℚ (Polynomial (Polynomial (Polynomial ℚ))))

instance : IsNoetherianRing R :=
  inferInstanceAs (IsNoetherianRing (Polynomial (Polynomial (Polynomial ℚ))))

instance : Algebra.FiniteType ℚ R :=
  inferInstanceAs (Algebra.FiniteType ℚ (Polynomial (Polynomial (Polynomial ℚ))))

noncomputable def localEmbedding {A : Type*} [CommRing A] [IsDomain A]
    (I : Ideal A) [I.IsPrime] :
    Localization.AtPrime I →ₐ[A] FractionRing A :=
  Localization.mapToFractionRing (FractionRing A) I.primeCompl (Localization.AtPrime I)
    (fun _b hb => mem_nonZeroDivisors_iff_ne_zero.mpr fun h => hb (h ▸ I.zero_mem))

noncomputable def imageInResidue {A : Type*} [CommRing A] [IsDomain A]
    (I : Ideal A) [I.IsPrime]
    (T : Subalgebra A (Localization.AtPrime I)) : Subalgebra (A ⧸ I) I.ResidueField :=
  let res : Localization.AtPrime I →ₐ[A] I.ResidueField := IsScalarTower.toAlgHom A _ _
  { (T.map res).toSubring with
    algebraMap_mem' := by
      intro x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.algebraMap_quotient_residueField_mk]
      exact (T.map res).algebraMap_mem r }

def residueFG {A : Type*} [CommRing A] [IsDomain A]
    (I : Ideal A) [I.IsPrime] (T : Subalgebra A (Localization.AtPrime I)) : Prop :=
  (imageInResidue I T).FG

theorem main :
    IsNoetherianRing R ∧ Algebra.FiniteType ℚ R ∧
    ∃ (I : Ideal R) (hI : I.IsPrime) (S : Subalgebra R (FractionRing R)),
      letI := hI
      let T := S.comap (localEmbedding (A := R) I)
      S.FG ∧ ¬ T.FG ∧ ¬ residueFG (A := R) I T := by
  sorry

end OMA.S_mo_133791
