import OMAStatements.S_mo_270592
import Mathlib

open NormedSpace ContinuousLinearMap

private lemma hs {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E] (A : E) : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • A^n) (exp A) := by simpa only [expSeries_apply_eq] using (expSeries_hasSum_exp (𝕂 := ℝ) A)

theorem OMA.solution : type_of% @OMA.S_mo_270592.main := by
  intro E _ _ _ A B
  let L := ContinuousLinearMap.mul ℝ E A
  let R := (ContinuousLinearMap.mul ℝ E).flip A
  have hc : Commute R L := by ext x; exact mul_assoc _ _ _
  have pl (n : ℕ) (x : E) : (L^n) x = A^n * x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ' L, pow_succ' A, ContinuousLinearMap.mul_apply, ih, mul_assoc]; rfl
  have pr (n : ℕ) (x : E) : (R^n) x = x * A^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ' R, pow_succ A, ContinuousLinearMap.mul_apply, ih, ← mul_assoc]; rfl
  have el (x : E) : exp L x = exp A * x := by
    apply HasSum.unique ((ContinuousLinearMap.apply ℝ E x).hasSum (hs L))
    simpa [pl] using ((ContinuousLinearMap.mul ℝ E).flip x).hasSum (hs A)
  have er (x : E) : exp R x = x * exp A := by
    apply HasSum.unique ((ContinuousLinearMap.apply ℝ E x).hasSum (hs R))
    simpa [pr] using (ContinuousLinearMap.mul ℝ E x).hasSum (hs A)
  have h := (ContinuousLinearMap.apply ℝ E B).hasSum (hs (R+L))
  letI : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [exp_add_of_commute hc] at h
  simp only [apply_apply, mul_apply_eq_comp, er, el, map_smul] at h
  have hi (n : ℕ) (x : E) : ((R+L)^n) x = (fun y : E => y*A+A*y)^[n] x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, Function.iterate_succ_apply]; exact ih _
  simpa only [hi] using h
