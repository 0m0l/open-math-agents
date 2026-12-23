import OMAStatements.S_mo_26365
import Mathlib

open Filter Topology OMA.S_mo_26365

def OMA.A0 : Matrix (Fin 3) (Fin 3) ℝ := !![1,-3,3; -3,1,-6; 1,2,1]

lemma OMA.jac (x : Fin 3 → ℝ) : jacobi OMA.A0 0 x
    = ![3 * x 1 - 3 * x 2, 3 * x 0 + 6 * x 2, - x 0 - 2 * x 1] := by
  ext i
  fin_cases i <;>
    simp [jacobi, OMA.A0, Finset.sum_erase_eq_sub, Fin.sum_univ_three] <;> ring

lemma OMA.jac3 (x : Fin 3 → ℝ) :
    jacobi OMA.A0 0 (jacobi OMA.A0 0 (jacobi OMA.A0 0 x)) = 0 := by
  rw [OMA.jac, OMA.jac, OMA.jac]
  ext i
  fin_cases i <;> simp <;> ring

lemma OMA.proj_iter (k : ℕ) :
    (projection ∘ jacobi OMA.A0 0)^[k] ![1,1,0] = ![3^k, 3^k, 0] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.comp_apply, OMA.jac]
    have h3 : (0:ℝ) < 3^k := by positivity
    ext i
    fin_cases i
    · simp only [projection]
      simp
      ring
    · simp only [projection]
      simp
      ring
    · simp only [projection]
      simp
      linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main) := by
  intro h
  have h1 := h 3 OMA.A0 0 (by intro i; fin_cases i <;> simp [OMA.A0]) (by
    intro x
    refine ⟨0, tendsto_atTop_of_eventually_const (i₀ := 3) ?_⟩
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Function.iterate_add_apply]
    exact OMA.jac3 _) ![1,1,0] (by intro i; fin_cases i <;> simp)
  obtain ⟨y, hy⟩ := h1
  have h2 := (tendsto_pi_nhds.mp hy) 0
  simp only [OMA.proj_iter] at h2
  have h4 : Tendsto (fun k : ℕ => (3:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact not_tendsto_nhds_of_tendsto_atTop h4 _ (by simpa using h2)
