import OMAStatements.S_mo_495185

open OMA.S_mo_495185 Real

namespace SineCurvePair

lemma d {a : ℝ × ℝ} (h : a ∈ X) : 0 < max (1-a.1) a.2 := by
  rcases h with h | h
  · exact (sub_pos.mpr h.2.1).trans_le (le_max_left _ _)
  · obtain rfl : a = (1,1) := h
    norm_num

lemma m {t : ℝ} (u : 1 ≤ t) : r t ∈ X := by
  left
  have o : 0 < t := by linarith
  change 0 ≤ 1-t⁻¹ ∧ 1-t⁻¹ < 1 ∧ sin (π*t) = sin (π/(1-(1-t⁻¹)))
  refine ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ u), by linarith [inv_pos.mpr o], ?_⟩
  simp [div_eq_mul_inv]

lemma c {t : ℝ} (ht : t ≠ 0) : ContinuousAt r t :=
  ((continuousAt_const.sub (continuousAt_id.inv₀ ht)).prodMk
    (continuous_sin.continuousAt.comp (continuousAt_const.mul continuousAt_id)))

lemma k {a : ℝ × ℝ} (h : a ∈ X) : ContinuousAt g a :=
  ((continuousAt_const.sub continuous_fst.continuousAt).max
    continuous_snd.continuousAt).inv₀ (d h).ne'

lemma v {t : ℝ} (ht : 0 < t) (hs : sin (π*t) ≤ 0) : g (r t) = t := by
  simp [r,g,max_eq_left (hs.trans (inv_pos.mpr ht).le)]

end SineCurvePair

open SineCurvePair in
theorem OMA.solution : type_of% @OMA.S_mo_495185.main := by
  have p {a : ℝ × ℝ} (h : a ∈ X) : 0 < g a := inv_pos.mpr (d h)
  constructor
  · intro z w
    exact ⟨m (by linarith [p w.1,p w.2]),m (by linarith [p w.1,p w.2])⟩
  constructor
  · intro z w
    let t := fun y : (ℝ × ℝ) × (ℝ × ℝ) => 1+g y.1+g y.2
    have a : ContinuousAt t z := (continuousAt_const.add
      ((k w.1).comp continuous_fst.continuousAt)).add ((k w.2).comp continuous_snd.continuousAt)
    have u : 0 < t z := by dsimp [t]; linarith [p w.1,p w.2]
    have b : ContinuousAt (fun y => t y+1) z := a.add continuousAt_const
    have o : ContinuousAt r ((fun y => t y+1) z) := c (by dsimp; linarith)
    exact ((c u.ne').comp a |>.prodMk (ContinuousAt.comp (f := fun y => t y+1) o b)).continuousWithinAt
  · intro z w he
    let t := 1+g z.1+g z.2
    have u : 0 < t := by dsimp [t]; linarith [p w.1,p w.2]
    have c1 : r t = z.1 := congrArg Prod.fst he
    have d1 : r (t+1) = z.2 := congrArg Prod.snd he
    by_cases hs : sin (π*t) ≤ 0
    · have h := v u hs
      rw [c1] at h
      dsimp [t] at h
      linarith [p w.2]
    · have e : sin (π*(t+1)) ≤ 0 := by
        rw [mul_add,mul_one,sin_add_pi]; linarith
      have h := v (by linarith : 0 < t+1) e
      rw [d1] at h
      dsimp [t] at h
      linarith [p w.1]
