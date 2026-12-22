import Mathlib

/-!
# Relative formal punctured disc and its étale covers

Source: https://mathoverflow.net/questions/292227

Let `A` be a reduced, finite-type `ℂ`-algebra. The question asks whether every `z`-adically
complete étale cover of `Spec (A((z)))` is of the form `Spec (B((z^{1/n})))` for an étale
`A`-algebra `B` and some positive integer `n`.

Formalization:
* `A((z))` is `LaurentSeries A` (`HahnSeries ℤ A`), with formal power series ring `PowerSeries A`
  (`A[[z]]`) and uniformizer `z = PowerSeries.X`.
* A `z`-adically complete finite étale cover of `Spec (A((z)))` is a finite, faithfully flat,
  étale `LaurentSeries A`-algebra `R` arising as the `z`-localization of a finite `PowerSeries A`-algebra
  `R₀` that is `(z)`-adically complete (`IsAdicComplete`).
* For an étale `A`-algebra `B` and `n > 0`, `B((z^{1/n}))` is `LaurentSeries B` endowed with the
  canonical `LaurentSeries A`-algebra structure sending `∑ a_k z^k ↦ ∑ (algebraMap A B a_k) w^{n k}`
  (where `w = z^{1/n}` is the Laurent series variable of `LaurentSeries B`).
* The statement formalized in `main` is the affirmative claim. In the companion proof file, it is
  refuted by taking `A = ℂ[x, x⁻¹]` and `R = A((z))[T] / (T^2 - x z)`.
-/

namespace OMA.S_mo_292227

open HahnSeries

/-- Canonical ring homomorphism `A((z)) →+* B((w))` sending `z ↦ w^n` and coefficients via
`algebraMap A B`, making `B((w)) = LaurentSeries B` model `B((z^{1/n}))` over `A((z))`. -/
noncomputable def laurentBaseChange (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (n : ℕ) (hn : 0 < n) : LaurentSeries A →+* LaurentSeries B :=
  let coeffMap : LaurentSeries A →+* LaurentSeries B :=
    { toFun := fun x => x.map (algebraMap A B)
      map_one' := HahnSeries.map_one (algebraMap A B).toMonoidWithZeroHom
      map_mul' := fun _ _ => HahnSeries.map_mul (algebraMap A B).toNonUnitalRingHom
      map_zero' := HahnSeries.map_zero (algebraMap A B).toMonoidWithZeroHom.toZeroHom
      map_add' := fun _ _ => HahnSeries.map_add (algebraMap A B).toAddMonoidHom }
  let powSub : LaurentSeries B →+* LaurentSeries B :=
    HahnSeries.embDomainRingHom
      (R := B) (AddMonoidHom.mulLeft (n : ℤ))
      (mul_right_injective₀ (by exact_mod_cast hn.ne'))
      (fun _ _ => mul_le_mul_iff_right₀ (by exact_mod_cast hn : (0 : ℤ) < n))
  powSub.comp coeffMap

theorem main :
    ∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsReduced A] [Algebra.FiniteType ℂ A]
      (R₀ : Type) [CommRing R₀] [Algebra (PowerSeries A) R₀]
      (R : Type) [CommRing R] [Algebra (LaurentSeries A) R] [Algebra R₀ R]
      [Algebra (PowerSeries A) R]
      [IsScalarTower (PowerSeries A) R₀ R]
      [IsScalarTower (PowerSeries A) (LaurentSeries A) R],
      Module.Finite (PowerSeries A) R₀ →
      IsAdicComplete (Ideal.span {algebraMap (PowerSeries A) R₀ PowerSeries.X}) R₀ →
      IsLocalization.Away (algebraMap (PowerSeries A) R₀ PowerSeries.X) R →
      Module.Finite (LaurentSeries A) R →
      Module.FaithfullyFlat (LaurentSeries A) R →
      Algebra.Etale (LaurentSeries A) R →
      ∃ (n : ℕ) (hn : 0 < n) (B : Type) (_ : CommRing B) (_ : Algebra A B),
        Algebra.Etale A B ∧
        Nonempty (letI : Algebra (LaurentSeries A) (LaurentSeries B) :=
          (laurentBaseChange A B n hn).toAlgebra
          R ≃ₐ[LaurentSeries A] LaurentSeries B) := by
  sorry

end OMA.S_mo_292227
