import OMAStatements.S_mo_307625
import Mathlib

open scoped TensorProduct

namespace Enriques

variable (V W : Type*) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

lemma leftNeg :
    TensorProduct.map (-LinearMap.id : V →ₗ[ℂ] V) (LinearMap.id : W →ₗ[ℂ] W) =
      -LinearMap.id := by
  ext x y
  simp [TensorProduct.neg_tmul]

lemma rightNeg :
    TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) (-LinearMap.id : W →ₗ[ℂ] W) =
      -LinearMap.id := by
  ext x y
  simp [TensorProduct.tmul_neg]

lemma bothNeg :
    TensorProduct.map (-LinearMap.id : V →ₗ[ℂ] V) (-LinearMap.id : W →ₗ[ℂ] W) =
      LinearMap.id := by
  ext x y
  simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]

lemma idKer :
    LinearMap.ker ((LinearMap.id : V →ₗ[ℂ] V) - LinearMap.id) = ⊤ := by
  ext x
  simp

lemma negKer :
    LinearMap.ker ((-LinearMap.id : V →ₗ[ℂ] V) - LinearMap.id) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.id_apply, sub_eq_zero] at hx
  have h : (2 : ℂ) • x = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact hx
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

end Enriques

open Enriques

theorem OMA.solution : type_of% @OMA.S_mo_307625.main := by
  constructor
  · intro K E i j hi hf hj
    constructor
    · rintro ⟨b, e⟩
      exact Prod.ext (hi b) (hj e)
    · intro p h
      exact hf p.1 (congrArg Prod.fst h)
  · intro B _ _ _ E _ _ _ b0 b1 b2 e0 e1 f g f0 f2 g0 g1
    intro d
    have hz (q : Fin 2) : d 1 q = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact (Submodule.finrank_le _).trans_eq (by
        rw [Module.finrank_tensorProduct, b1, zero_mul])
    simp only [hz, zero_add, add_zero]
    unfold d
    rw [f0, f2, g0, g1, TensorProduct.map_id, rightNeg, leftNeg, bothNeg]
    simp [negKer]
    constructor <;> rw [idKer, finrank_top, Module.finrank_tensorProduct] <;> first | rw [b0, e0] | rw [b2, e1]
