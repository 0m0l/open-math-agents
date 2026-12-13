import OMAStatements.S_mo_26365
import Mathlib

namespace OMA.W245_26365

def A0 : Matrix (Fin 3) (Fin 3) ℝ := !![1, -2, -2; -2, 1, 0; 2, 0, 1]
def b0 : Fin 3 → ℝ := ![-1, -2, 1]

lemma jac (x : Fin 3 → ℝ) : OMA.S_mo_26365.jacobi A0 b0 x = ![-1 + 2 * x 1 + 2 * x 2, -2 + 2 * x 0, 1 - 2 * x 0] := by
  funext i
  fin_cases i <;>
  simp [OMA.S_mo_26365.jacobi, A0, b0, Finset.sum_erase_eq_sub, Fin.sum_univ_three] <;> ring

lemma jac3 (x : Fin 3 → ℝ) : (OMA.S_mo_26365.jacobi A0 b0)^[3] x = ![-3, -8, 7] := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, jac]
  funext i
  fin_cases i <;> simp <;> ring

lemma pj4 : (OMA.S_mo_26365.projection ∘ OMA.S_mo_26365.jacobi A0 b0)^[4] 0 = 0 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, jac]
  funext i
  fin_cases i <;> simp [OMA.S_mo_26365.projection] <;> norm_num

lemma pj1 : (OMA.S_mo_26365.projection ∘ OMA.S_mo_26365.jacobi A0 b0)^[1] 0 = ![0, 0, 1] := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, jac]
  funext i
  fin_cases i <;> simp [OMA.S_mo_26365.projection]

end OMA.W245_26365

open Filter Topology OMA.W245_26365 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main) := by
  intro h
  have hd : ∀ i, A0 i i ≠ 0 := by intro i; fin_cases i <;> simp [A0]
  have hc : ∀ x, OMA.S_mo_26365.convergesFrom (OMA.S_mo_26365.jacobi A0 b0) x := by
    intro x
    refine ⟨![-3, -8, 7], tendsto_const_nhds.congr' ?_⟩
    rw [EventuallyEq, eventually_atTop]
    refine ⟨3, fun k hk => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Function.iterate_add_apply, jac3]
  obtain ⟨y, hy⟩ := h 3 A0 b0 hd hc 0 (fun _ => le_rfl)
  set g := OMA.S_mo_26365.projection ∘ OMA.S_mo_26365.jacobi A0 b0
  have h4 : ∀ k, g^[4 * k] 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [show 4 * (k + 1) = 4 + 4 * k by ring, Function.iterate_add_apply, ih, pj4]
  have h41 : ∀ k, g^[4 * k + 1] 0 = ![0, 0, 1] := by
    intro k
    rw [add_comm, Function.iterate_add_apply, h4, pj1]
  have t1 : Tendsto (fun k : ℕ => 4 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have t2 : Tendsto (fun k : ℕ => 4 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have e1 : Tendsto (fun k : ℕ => g^[4 * k] 0) atTop (𝓝 y) := hy.comp t1
  have e2 : Tendsto (fun k : ℕ => g^[4 * k + 1] 0) atTop (𝓝 y) := hy.comp t2
  simp only [h4] at e1
  simp only [h41] at e2
  have y0 := tendsto_nhds_unique tendsto_const_nhds e1
  have y1 := tendsto_nhds_unique tendsto_const_nhds e2
  have := congrFun (y0.trans y1.symm) 2
  simp at this

