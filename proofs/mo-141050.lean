import OMAStatements.S_mo_141050
import Mathlib
-- Credit: @pankajarm

namespace OMA.X200w3H

theorem closed_of (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (R : Subring A)
    (hR : ∀ (c : A) (a b : R), (b : A) ≠ 0 → c * (b : A) = (a : A) → c ∈ R) :
    IsIntegrallyClosed R := by
  have hinj : Function.Injective ((algebraMap A (FractionRing A)).comp R.subtype) :=
    (IsFractionRing.injective A (FractionRing A)).comp Subtype.val_injective
  obtain ⟨φ, hφ⟩ : ∃ φ : FractionRing R →+* FractionRing A,
      ∀ r : R, φ (algebraMap R (FractionRing R) r) = algebraMap A (FractionRing A) (r : A) :=
    ⟨_, IsFractionRing.lift_algebraMap hinj⟩
  have hφc : φ.comp (algebraMap R (FractionRing R)) = (algebraMap A (FractionRing A)).comp R.subtype :=
    RingHom.ext hφ
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  obtain ⟨p, pm, hp⟩ := hx
  have hint : IsIntegral A (φ x) := by
    refine ⟨p.map R.subtype, pm.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← hφc, ← Polynomial.hom_eval₂, hp, map_zero]
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) x
  have hb0 : ((b : R) : A) ≠ 0 := by
    intro h
    exact nonZeroDivisors.coe_ne_zero b (Subtype.ext h)
  have key : c * ((b : R) : A) = (a : A) := by
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_mul, hc, ← hφ, ← hφ, ← map_mul]
    exact congrArg φ (IsLocalization.mk'_spec (FractionRing R) a b)
  refine ⟨⟨c, hR c a b hb0 key⟩, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul]
  congr 1
  exact Subtype.ext key

theorem fixed_closed (A G : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Group G] [MulSemiringAction G A] :
    IsIntegrallyClosed (FixedPoints.subring A G) := by
  apply closed_of
  intro c a b hb0 key g
  have hb : g • (b : A) = (b : A) := b.2 g
  have ha : g • (a : A) = (a : A) := a.2 g
  have : g • c * (b : A) = c * (b : A) := by
    rw [key, ← ha, ← key, smul_mul', hb]
  exact mul_right_cancel₀ hb0 this

end OMA.X200w3H

theorem OMA.solution : type_of% @OMA.S_mo_141050.main := by
  intro A G _ _ _ _ _
  exact OMA.X200w3H.fixed_closed A G
