import OMAStatements.S_mo_343532
import Mathlib
open MeasureTheory Set Filter Real OMA.S_mo_343532
open scoped Topology
private lemma rightInt (b c y : ℝ) : (∫ x in Ioi y, exp (x-b-exp (x-b)+c)) = exp (c-exp (y-b)) := by
  let g := fun s : ℝ => -exp (c-exp (s-b))
  have hd (t : ℝ) : HasDerivAt g (exp (t-b-exp (t-b)+c)) t := by
    have h := (((hasDerivAt_const t c).sub (((hasDerivAt_id t).sub (hasDerivAt_const t b)).exp)).exp).neg
    convert h using 1
    all_goals first | rfl | (dsimp; simp only [zero_sub, sub_zero, mul_one, mul_neg, neg_neg, ← Real.exp_add]; congr 1 <;> ring)
  have hl : Tendsto g atTop (𝓝 (- (0:ℝ))) := by
    apply Tendsto.neg
    apply tendsto_exp_atBot.comp
    apply tendsto_atBot.2
    intro z
    filter_upwards [eventually_ge_atTop (b + (c-z))] with s hs
    have h := Real.add_one_le_exp (s-b)
    grind
  simpa [g] using integral_Ioi_of_hasDerivAt_of_nonneg' (a := y) (fun x _ => hd x) (fun x _ => (exp_pos _).le) hl

theorem OMA.solution : type_of% @OMA.S_mo_343532.main := by
  intro u v a b _ _ huv
  refine ⟨fun x y => by unfold p; split <;> positivity, ?_, ?_⟩
  · intro x
    calc
      _ = ∫ t in Iic x, exp (a-t-exp (a-t)+exp (a-x)) := setIntegral_congr_fun measurableSet_Iic (fun t ht => if_pos ht)
      _ = ∫ t in Ioi (-x), exp (a-(-t)-exp (a-(-t))+exp (a-x)) := by
        simpa using (integral_comp_neg_Ioi (f := fun t : ℝ => exp (a-t-exp (a-t)+exp (a-x))) (c := -x)).symm
      _ = 1 := by
        convert rightInt (-a) (exp (a-x)) (-x) using 1 <;> simp [sub_neg_eq_add, add_comm] <;> ring
        norm_num
  · intro y
    let c := v*(a-b)+a-y-exp (a-y)
    calc
      _ = ∫ x in Ioi y, exp (x-b-exp (x-b)+c) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have h : y ≤ x := le_of_lt hx
        simp only [f12,p,if_pos h, ← Real.exp_add]; congr 1; dsimp [c]; rw [show u = v+1 by linarith]; ring
      _ = _ := by rw [rightInt]; unfold f21; congr 1; dsimp [c]; rw [show u = v+1 by linarith]; ring
