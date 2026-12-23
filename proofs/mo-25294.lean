import OMAStatements.S_mo_25294

namespace OMA.S_mo_25294

end OMA.S_mo_25294

open OMA.S_mo_25294

theorem OMA.solution : type_of% @OMA.S_mo_25294.main := by
  intro S _ _ site vol hv h _ U' endpoint w g
  have hw (i j : S) : 0 < w i j := mul_pos (hv j) (Real.exp_pos _)
  have pos (n : ℕ) (i : S) : 0 < back w g n i := by
    induction n generalizing i with
    | zero => exact Real.exp_pos _
    | succ n ih =>
      rw [back]
      exact Finset.sum_pos (fun j _ => mul_pos (hw i j) (ih j)) Finset.univ_nonempty
  have law (n : ℕ) (x : S) (f : List S → ℝ) :
      draw w g n x f = pathSum w g n x f / back w g n x := by
    induction n generalizing x f with
    | zero =>
      have hg : g x ≠ 0 := (pos 0 x).ne'
      rw [draw, pathSum, back]
      field_simp
    | succ n ih =>
      rw [draw, pathSum, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      rw [ih, kernelB]
      have hy := (pos n y).ne'
      have hx := (pos (n+1) x).ne'
      field_simp
  intro n x
  refine ⟨pos n x, fun y => div_pos (mul_pos (hw x y) (pos n y)) (pos (n+1) x), ?_, ?_, law n x⟩
  · unfold kernelB
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self (pos (n+1) x).ne'
  · induction n generalizing x with
    | zero => simp [pathSum, back]
    | succ n ih =>
      rw [pathSum, back]
      exact Finset.sum_congr rfl fun y _ => congrArg (fun z => w x y * z) (ih y)
