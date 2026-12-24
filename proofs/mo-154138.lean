import OMAStatements.S_mo_154138
import Mathlib
-- Credit: @pankajarm

namespace OMA.X240w2B

instance intJac : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm (fun x hx => ?_) bot_le
    rw [Ideal.mem_jacobson_bot] at hx
    have hu := hx x
    rw [Int.isUnit_iff] at hu
    rw [Ideal.mem_bot]
    rcases hu with hu | hu <;> nlinarith
  · have : P.IsMaximal := _root_.IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem fin_of_field (R : Type) [Field R] [Algebra.FiniteType ℤ R] : Finite R := by
  have hfin : Module.Finite ℤ R := finite_of_finite_type_of_isJacobsonRing ℤ R
  obtain ⟨p, hp⟩ := CharP.exists R
  rcases CharP.char_is_prime_or_zero R p with hpp | rfl
  · have := Fact.mk hpp
    let := ZMod.algebra R p
    have : Module.Finite (ZMod p) R := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) R
    exact Module.finite_of_finite (ZMod p)
  · exfalso
    have : CharZero R := CharP.charP_to_charZero R
    have hinj : Function.Injective (algebraMap ℤ R) := by
      intro a b h
      simpa using h
    exact Int.not_isField (isField_of_isIntegral_of_isField hinj (Field.toIsField R))

theorem part1 (R K : Type) [CommRing R] [IsDomain R] [Field K]
    [Algebra.FiniteType ℤ R] [Algebra R K] [IsFractionRing R K] :
    ringKrullDim R = 0 ↔ Finite K := by
  constructor
  · intro h
    have : Ring.KrullDimLE 0 R := (ringKrullDimZero_iff_ringKrullDim_eq_zero).mpr h
    have hF : IsField R := Ring.KrullDimLE.isField_of_isDomain
    have hsurj : Function.Surjective (algebraMap R K) :=
      (IsFractionRing.surjective_iff_isField (R := R) (K := K)).mpr hF
    let := hF.toField
    have : Finite R := fin_of_field R
    exact Finite.of_surjective _ hsurj
  · intro hK
    have : Finite R := Finite.of_injective _ (IsFractionRing.injective R K)
    have hF : IsField R := Finite.isDomain_to_isField R
    let := hF.toField
    exact ringKrullDim_eq_zero_of_field R

end OMA.X240w2B

open OMA.X240w2B in
theorem OMA.solution : type_of% @OMA.S_mo_154138.main := by
  refine ⟨fun R K _ _ _ _ _ _ => part1 R K, fun K _ hK => ⟨?_, inferInstance, ringKrullDim_eq_zero_of_field K⟩,
    ⟨inferInstance, inferInstance, IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField⟩⟩
  have : Module.Finite ℤ K := Module.Finite.of_finite
  infer_instance
