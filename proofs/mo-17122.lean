import OMAStatements.S_mo_17122
import Mathlib.LinearAlgebra.TensorProduct.Associator

open scoped TensorProduct
open OMA.S_mo_17122

theorem OMA.solution : type_of% @OMA.S_mo_17122.main := by
  intro A B _ _ _ s hs
  have eta (a : A) : Algebra.linearMap A B a = a • (1 : B) := by
    simp [Algebra.smul_def]
  have left : Function.LeftInverse s (Algebra.linearMap A B) := by
    intro a
    rw [eta, map_smul, hs, smul_eq_mul, mul_one]
  have D (x : B) : d0 A B x = (1 : B) ⊗ₜ[A] x - x ⊗ₜ[A] (1 : B) := rfl
  let h : B ⊗[A] B →ₗ[A] B :=
    (TensorProduct.lid A B).toLinearMap.comp (TensorProduct.map s LinearMap.id)
  have H (x y : B) : h (x ⊗ₜ[A] y) = s x • y := by
    simp [h]
  refine ⟨left.injective, ?_, ?_⟩
  · ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hx
      rw [D, sub_eq_zero] at hx
      have e := congrArg h hx
      rw [H, H, hs, one_smul] at e
      exact ⟨s x, (eta _).trans e.symm⟩
    · rintro ⟨a, rfl⟩
      rw [eta, map_smul, D, sub_self, smul_zero]
  · let k : (B ⊗[A] B) ⊗[A] B →ₗ[A] B ⊗[A] B :=
      TensorProduct.map h LinearMap.id
    have K (z : B ⊗[A] B) (y : B) : k (z ⊗ₜ[A] y) = h z ⊗ₜ[A] y := by
      simp [k]
    have E (x y : B) : d1 A B (x ⊗ₜ[A] y) =
        ((1 : B) ⊗ₜ[A] x) ⊗ₜ[A] y - (x ⊗ₜ[A] (1 : B)) ⊗ₜ[A] y +
          (x ⊗ₜ[A] y) ⊗ₜ[A] (1 : B) := by
      simp only [d1, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
    have hom (z : B ⊗[A] B) : k (d1 A B z) = z - d0 A B (h z) := by
      refine TensorProduct.induction_on z ?_ (fun x y => ?_) (fun x y hx hy => ?_)
      · simp
      · rw [E, map_add, map_sub, K, K, K, H, H, H, hs, one_smul, D,
          TensorProduct.smul_tmul (s x) (1 : B) y]
        abel
      · simp only [map_add, hx, hy]
        abel
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hz
      have e := hom z
      rw [hz, map_zero] at e
      exact ⟨h z, (sub_eq_zero.mp e.symm).symm⟩
    · rintro ⟨x, rfl⟩
      rw [D, map_sub, E, E]
      abel
