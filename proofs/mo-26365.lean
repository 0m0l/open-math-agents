import OMAStatements.S_mo_26365
import Mathlib

open Filter Topology OMA.S_mo_26365

namespace OMA.S_mo_26365.H
noncomputable section

def A : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, -2; -1, 1, 0; 1/2, 0, 1]
def b : Fin 3 → ℝ := ![3, 3, 0]

theorem hJ (x : Fin 3 → ℝ) :
    jacobi A b x = ![3 + x 1 + 2 * x 2, 3 + x 0, -(x 0) / 2] := by
  funext i
  fin_cases i <;>
    simp [jacobi, A, b, Finset.sum_erase_eq_sub, Fin.sum_univ_three] <;> ring

def y0 : Fin 3 → ℝ := ![6, 9, -3]

theorem hfix : jacobi A b y0 = y0 := by
  rw [hJ]; funext i; fin_cases i <;> simp [y0] <;> norm_num

theorem h3 (x : Fin 3 → ℝ) : (jacobi A b)^[3] x = y0 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id]
  rw [hJ, hJ, hJ]
  funext i; fin_cases i <;> simp [y0] <;> try ring

theorem conv (x : Fin 3 → ℝ) : convergesFrom (jacobi A b) x := by
  refine ⟨y0, tendsto_atTop_of_eventually_const (i₀ := 3) ?_⟩
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply, h3]

theorem hT (x : Fin 3 → ℝ) (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1) (h2 : x 2 = 0) :
    (projection ∘ jacobi A b) x = ![x 1 + 3, x 0 + 3, 0] := by
  funext i
  simp only [Function.comp, projection, hJ]
  fin_cases i
  · simp [h2]; rw [max_eq_left (by linarith)]; ring
  · simp; rw [max_eq_left (by linarith)]; ring
  · simp; linarith

theorem iter (k : ℕ) : (projection ∘ jacobi A b)^[k] 0 = ![3 * (k : ℝ), 3 * k, 0] := by
  induction k with
  | zero => funext i; fin_cases i <;> simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    rw [hT]
    · funext i; fin_cases i <;> simp <;> push_cast <;> ring
    · simp
    · simp
    · simp

end
end OMA.S_mo_26365.H

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main) := by
  intro h
  obtain ⟨y, hy⟩ := h 3 OMA.S_mo_26365.H.A OMA.S_mo_26365.H.b
    (by intro i; fin_cases i <;> simp [OMA.S_mo_26365.H.A])
    OMA.S_mo_26365.H.conv 0 (fun i => le_refl _)
  have h0 := (continuous_apply 0).continuousAt.tendsto.comp hy
  have h0' : Tendsto (fun k : ℕ => 3 * (k : ℝ)) atTop (𝓝 (y 0)) := by
    refine h0.congr ?_
    intro k
    simp [OMA.S_mo_26365.H.iter]
  have h1 : Tendsto (fun k : ℕ => 3 * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  exact not_tendsto_nhds_of_tendsto_atTop h1 (y 0) h0'
