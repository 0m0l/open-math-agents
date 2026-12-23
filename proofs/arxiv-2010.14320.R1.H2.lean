import OMAReductions.R_arxiv_2010_14320_R1
import Mathlib
open MeasureTheory Polynomial Finset

private theorem meas (w : ℂ) (s : Finset ℕ) (k : ℕ) :
    Measurable (fun z : ℕ → ℂ => (∏ i ∈ s, (X + C (w-z i))).coeff k) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp only [prod_empty]; exact measurable_const
  | @insert a s ha ih =>
    simp only [prod_insert ha, add_mul, coeff_add, coeff_C_mul]
    apply Measurable.add
    · cases k with
      | zero => simp only [coeff_X_mul_zero]; exact measurable_const
      | succ k => simp only [coeff_X_mul]; exact ih k
    · exact (measurable_const.sub (measurable_pi_apply a)).mul (ih k)

theorem OMA.solution : OMA.R_arxiv_2010_14320_R1.H2 := by
  intro n k w Q
  let A := fun i (z : ℕ → ℂ) => Q (Function.update z i 0)
  let B := fun i (z : ℕ → ℂ) => A i z - Q (Function.update z i 1)
  refine ⟨fun i z => A i z / B i z, ?_, ?_⟩
  · intro i
    exact ((meas w (range n) k).comp measurable_update_left).div
      (((meas w (range n) k).comp measurable_update_left).sub
        ((meas w (range n) k).comp measurable_update_left))
  intro i hi z h
  let p := ∏ j ∈ (range n).erase i, (X + C (w-z j))
  have upd (u : ℂ) : Q (Function.update z i u) =
      (X*p).coeff k + (w-u)*p.coeff k := by
    have eq : (∏ j ∈ (range n).erase i, (X + C (w-Function.update z i u j))) = p := by
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    unfold Q
    rw [← mul_prod_erase _ _ (mem_range.mpr hi), eq, Function.update_self,
      add_mul,coeff_add,coeff_C_mul]
  have lin : Q z = A i z - z i * B i z := by
    have hv := upd (z i)
    rw [Function.update_eq_self] at hv
    unfold B A
    rw [hv,upd,upd]
    ring
  change ‖Q z‖ < (n+1:ℝ)⁻¹ * ‖B i z‖ at h
  have ne : B i z ≠ 0 := by
    intro h0
    rw [h0,norm_zero,mul_zero] at h
    exact (norm_nonneg _).not_gt h
  change dist (z i) (A i (Function.update z i 0) / B i (Function.update z i 0)) < _
  have ea : A i (Function.update z i 0) = A i z := by simp [A]
  have eb : B i (Function.update z i 0) = B i z := by simp [A,B]
  rw [ea,eb,dist_comm,dist_eq_norm,div_sub' ne,mul_comm (B i z) (z i),← lin,norm_div]
  exact (div_lt_iff₀ (norm_pos_iff.mpr ne)).mpr h
