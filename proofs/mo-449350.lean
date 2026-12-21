import OMAStatements.S_mo_449350
import Mathlib
open OMA.S_mo_449350

theorem OMA.solution : type_of% @OMA.S_mo_449350.main := by
  intro I hI
  let f : TargetCoordinates →ₐ[ℂ] AlgebraicClosure (FractionRing (TargetCoordinates ⧸ I)) := (IsScalarTower.toAlgHom ℂ (TargetCoordinates ⧸ I) _).comp (Ideal.Quotient.mkₐ ℂ I)
  choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq (f (.X i) ^ 3 - f (.X i)) two_pos
  refine ⟨RingHom.ker (MvPolynomial.aeval (Sum.elim (fun i => f (.X i)) y)).toRingHom, RingHom.ker_isPrime _, fun i => by simp [weierstrass, hy], ?_⟩
  ext p
  simp [xPullback, MvPolynomial.aeval_rename, Function.comp_def]
  rw [show (MvPolynomial.aeval fun i => f (.X i)) = f from (MvPolynomial.aeval_unique f).symm]
  simp only [f, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, IsScalarTower.coe_toAlgHom']
  rw [IsScalarTower.algebraMap_apply _ (FractionRing (TargetCoordinates ⧸ I)), map_eq_zero, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
