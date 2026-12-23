import OMAStatements.S_mo_241807
import Mathlib

-- Problem: mo-241807
-- Upstream: https://mathoverflow.net/questions/241807
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped TensorProduct
open OMA.S_mo_241807

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241807.main) := by
  intro h
  obtain ⟨μ, hm⟩ := h 1
  have hd : Module.finrank ℂ (DetLine (Fin 1)) = 1 := by
    simp [DetLine, exteriorPower.finrank_eq]
  obtain ⟨b⟩ := (finrank_eq_one_iff Unit).mp hd
  have gen (x : DetLine (Fin 1)) : ∃ c : ℂ, c • b () = x := by
    exact ⟨_, by simpa using b.sum_repr x⟩
  have fixed (z : DetLine (Fin 2 × Fin 1)) : detSwap 1 z = z := by
    obtain ⟨t, rfl⟩ := μ.surjective z
    induction t using TensorProduct.induction_on with
    | zero => rw [μ.map_zero, (detSwap 1).map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul x y =>
      obtain ⟨a, rfl⟩ := gen x
      obtain ⟨c, rfl⟩ := gen y
      rw [hm, TensorProduct.smul_tmul, TensorProduct.smul_tmul, smul_comm c a]
  let e : (Fin 2 × Fin 1) ≃ Fin 2 :=
    ⟨Prod.fst, fun i => (i, 0), fun p => Prod.ext rfl (Subsingleton.elim _ _), fun _ => rfl⟩
  let v := (Pi.basisFun ℂ (Fin 2 × Fin 1)).reindex e
  let f := LinearMap.funLeft ℂ ℂ (swapComponents 1)
  have hf : f ∘ v = v ∘ Equiv.swap 0 1 := by
    funext i p
    obtain ⟨j, k⟩ := p
    fin_cases k
    fin_cases i <;> fin_cases j <;>
      simp [v, e, Pi.basisFun_apply, f, LinearMap.funLeft,
        swapComponents, Equiv.swap_apply_def]
  have hw : exteriorPower.map 2 f (exteriorPower.ιMulti ℂ 2 v) =
      exteriorPower.ιMulti ℂ 2 v := by
    exact fixed (exteriorPower.ιMulti ℂ 2 v)
  rw [exteriorPower.map_apply_ιMulti, hf, AlternatingMap.map_swap _ _ (by decide : (0 : Fin 2) ≠ 1)] at hw
  have hc := congrArg (exteriorPower.alternatingMapLinearEquiv v.det) hw
  rw [map_neg, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, v.det_self] at hc
  norm_num at hc
