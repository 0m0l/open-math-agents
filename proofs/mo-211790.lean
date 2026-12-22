import OMAStatements.S_mo_211790
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_211790.main := by
  intro n w m i₀ hm hw0 hw
  refine ⟨fun x hx hs => ?_, ⟨Pi.single i₀ 1, fun i => ?_, ?_, ?_⟩⟩
  · have hxle : ∀ i, x i ^ 2 ≤ x i := by
      intro i
      have h1 : x i ^ 2 ≤ 1 := by
        rw [← hs]; exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      have hx1 : x i ≤ 1 := by nlinarith [hx i]
      nlinarith [hx i]
    have h1 : 1 ≤ ∑ i, x i := by rw [← hs]; exact Finset.sum_le_sum fun i _ => hxle i
    calc m ≤ m * ∑ i, x i := by nlinarith
      _ = ∑ i, m * x i := Finset.mul_sum _ _ _
      _ ≤ ∑ i, w i * x i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (hx i)
  · by_cases h : i = i₀ <;> simp [h]
  · simp [Pi.single_apply]
  · simp [Pi.single_apply, hw0]
