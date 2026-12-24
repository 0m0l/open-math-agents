import OMAStatements.S_mo_224470
import Mathlib

-- Problem: mo-224470
-- Upstream: https://mathoverflow.net/questions/224470
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_224470

lemma glue {g p n : ℝ → ℝ} {x d : ℝ}
    (hp : ∀ y, 0 ≤ y → g y = p y) (hn : ∀ y, y ≤ 0 → g y = n y)
    (dp : 0 ≤ x → HasDerivAt p d x) (dn : x ≤ 0 → HasDerivAt n d x) :
    HasDerivAt g d x := by
  rcases lt_trichotomy x 0 with h | h | h
  · apply (dn h.le).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy using hn y hy.le
  · subst x
    have a : HasDerivWithinAt g d (Set.Iic 0) 0 :=
      (dn le_rfl).hasDerivWithinAt.congr hn (hn 0 le_rfl)
    have b : HasDerivWithinAt g d (Set.Ici 0) 0 :=
      (dp le_rfl).hasDerivWithinAt.congr hp (hp 0 le_rfl)
    simpa [Set.Iic_union_Ici] using a.union b
  · apply (dp h.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy using hp y hy.le

end OMA.Aux_mo_224470

theorem OMA.solution : type_of% @OMA.S_mo_224470.main := by
  intro L f u v w hL cw du dv h0 h1 eq
  constructor
  · have cu := HasDerivAt.continuousOn du
    have cv := HasDerivAt.continuousOn dv
    have int {g : ℝ → ℝ} (h : ContinuousOn g (Set.Icc 0 L)) :
        IntervalIntegrable g MeasureTheory.volume 0 L :=
      h.intervalIntegrable_of_Icc hL.le
    have iw := int (g := fun x => w x ^ 2) (cw.pow 2)
    have iv := int (g := fun x => v x ^ 2) (cv.pow 2)
    have iu := int (g := fun x => u x ^ 2) (cu.pow 2)
    have ip := int (g := fun x => w x * u x + v x * v x) ((cw.mul cu).add (cv.mul cv))
    have z : (∫ x in (0 : ℝ)..L, w x * u x + v x * v x) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => v x * u x) _ ip]
      · simp [h0, h1]
      · rw [Set.uIcc_of_le hL.le]
        exact fun x hx => (dv x hx).mul (du x hx)
    calc
      _ = ∫ x in (0 : ℝ)..L, (w x ^ 2 + 2 * v x ^ 2 + u x ^ 2) -
            2 * (w x * u x + v x * v x) := by
        rw [intervalIntegral.integral_sub ((iw.add (iv.const_mul 2)).add iu) (ip.const_mul 2),
          intervalIntegral.integral_add (iw.add (iv.const_mul 2)) iu,
          intervalIntegral.integral_add iw (iv.const_mul 2),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, z]
        ring
      _ = _ := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hL.le]
        intro x hx
        dsimp only
        rw [← eq x hx]
        ring
  · intro e o x hx
    have ha : |x| ∈ Set.Icc (0 : ℝ) L := ⟨abs_nonneg _, (abs_lt.mpr hx).le⟩
    have a := du _ ha
    have b := dv _ ha
    have op : ∀ y, 0 ≤ y → o y = v y := fun y h => if_pos h
    have on : ∀ y, y ≤ 0 → o y = -v (-y) := by
      intro y h
      rcases h.eq_or_lt with rfl | hl
      · simp [o, h0]
      · exact if_neg hl.not_ge
    refine ⟨?_, ?_, eq _ ha⟩
    · apply OMA.Aux_mo_224470.glue (p := u) (n := fun y => u (-y))
        (fun y h => congrArg u (abs_of_nonneg h))
        (fun y h => congrArg u (abs_of_nonpos h))
      · intro h
        rw [op x h]
        rwa [abs_of_nonneg h] at a
      · intro h
        rw [on x h]
        rw [abs_of_nonpos h] at a
        simpa [Function.comp_def] using a.comp x (hasDerivAt_id' x).neg
    · apply OMA.Aux_mo_224470.glue (p := v) (n := fun y => -v (-y)) op on
      · intro h
        rw [abs_of_nonneg h] at b ⊢
        exact b
      · intro h
        rw [abs_of_nonpos h] at b ⊢
        simpa [Function.comp_def] using! (b.comp x (hasDerivAt_id' x).neg).neg
