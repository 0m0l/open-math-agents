import OMAStatements.S_mo_307625
import Mathlib

-- Problem: mo-307625
-- Upstream: https://mathoverflow.net/questions/307625
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct


namespace OMA.Aux_mo_307625

lemma negKer (V : Type*) [AddCommGroup V] [Module ℂ V] :
    LinearMap.ker (-(LinearMap.id : V →ₗ[ℂ] V) - LinearMap.id) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.id_apply] at hx
  have h : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    exact neg_eq_zero.mp (by rw [neg_add, ← sub_eq_add_neg]; exact hx)
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

end OMA.Aux_mo_307625

open OMA.Aux_mo_307625

theorem OMA.solution : type_of% @OMA.S_mo_307625.main := by
  constructor
  · intro K E i j hi hf hj τ
    exact ⟨fun p => Prod.ext (hi p.1) (hj p.2), fun p h => hf p.1 (congrArg Prod.fst h)⟩
  intro B _ _ _ E _ _ _ b0 b1 b2 e0 e1 f g hf0 hf2 hg0 hg1 d
  have hz (q : Fin 2) : d 1 q = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold d
    exact (Submodule.finrank_le _).trans (by rw [Module.finrank_tensorProduct, b1, zero_mul])
  have h01 : TensorProduct.map (f 0) (g 1) = -LinearMap.id := by
    rw [hf0, hg1]
    ext x y
    simp [TensorProduct.tmul_neg]
  have h20 : TensorProduct.map (f 2) (g 0) = -LinearMap.id := by
    rw [hf2, hg0]
    ext x y
    simp [TensorProduct.neg_tmul]
  have h21 : TensorProduct.map (f 2) (g 1) = LinearMap.id := by
    rw [hf2, hg1]
    ext x y
    simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  rw [hz, hz]
  unfold d
  rw [h01, h20, h21, hf0, hg0, TensorProduct.map_id]
  rw [sub_self, sub_self, negKer, negKer, LinearMap.ker_zero, LinearMap.ker_zero,
    finrank_top, finrank_top, finrank_bot, finrank_bot, Module.finrank_tensorProduct,
    Module.finrank_tensorProduct, b0, b2, e0, e1]
  norm_num
