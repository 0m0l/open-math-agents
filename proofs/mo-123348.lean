import OMAStatements.S_mo_123348
import Mathlib

namespace OMA.Aux_mo_123348
open Polynomial

noncomputable abbrev K := AlgebraicClosure ℚ

theorem key : ¬ (∀ (k : Type) [Field k] [IsAlgClosed k]
    (R : Type) [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    (I : Ideal R) [I.IsPrime]
    (A B C : Type)
    [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B]
    [AddCommGroup C] [Module R C] [Module (R ⧸ I) C] [IsScalarTower R (R ⧸ I) C]
    [Module.Finite (R ⧸ I) C] [Module.Projective (R ⧸ I) C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C),
    Function.Injective f → Function.Exact f g → Function.Surjective g →
    Function.Injective (f.rTensor (R ⧸ I))) := by
  intro h
  let R := K[X]
  let I : Ideal R := Ideal.span {(X : K[X])}
  haveI : I.IsPrime := (Ideal.span_singleton_prime (Polynomial.X_ne_zero)).2 Polynomial.prime_X
  let f : R →ₗ[R] R := LinearMap.mulLeft R (X : K[X])
  let g : R →ₗ[R] (R ⧸ I) := (Ideal.Quotient.mkₐ R I).toLinearMap
  have hf : Function.Injective f := by
    intro a b hab
    exact mul_left_cancel₀ Polynomial.X_ne_zero hab
  have hex : Function.Exact f g := by
    intro y
    simp only [g, f, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, LinearMap.mulLeft_apply, LinearMap.mem_range]
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by simpa [f, mul_comm] using ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by simpa [f, mul_comm] using ha⟩
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective
  have := h K R I R R (R ⧸ I) f g hf hex hg
  have h1 : f.rTensor (R ⧸ I) (1 ⊗ₜ[R] 1) = 0 := by
    simp only [LinearMap.rTensor_tmul, f, LinearMap.mulLeft_apply, mul_one]
    rw [← mul_one (X : K[X]), ← smul_eq_mul, TensorProduct.smul_tmul]
    have : (X : K[X]) • (1 : R ⧸ I) = 0 := by
      have hm : (Ideal.Quotient.mk I (X : K[X])) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span rfl)
      first
        | (rw [← mul_one ((X : K[X]) • (1 : R ⧸ I)), smul_mul_assoc, one_mul]; exact hm)
        | (show Ideal.Quotient.mk I (X : K[X]) * 1 = 0; rw [hm, zero_mul])
        | simpa [Algebra.smul_def] using hm
    rw [this]; simp
  have h2 := this (h1.trans (map_zero _).symm)
  have h3 := congrArg (TensorProduct.lid R (R ⧸ I)) h2
  simp at h3
end OMA.Aux_mo_123348

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123348.main) := OMA.Aux_mo_123348.key
