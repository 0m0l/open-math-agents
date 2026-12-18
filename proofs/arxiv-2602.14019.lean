import OMAStatements.S_arxiv_2602_14019
import Mathlib

open Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_14019.main := by
  intro μ A B C D f hμ0 hμ1 hA hB hC hD hfc hf0 hineq T hT
  set p : ℝ := 1 / 2 - μ with hpdef
  set q : ℝ := μ + 1 / 2 with hqdef
  have hp : 0 < p := by rw [hpdef]; linarith
  have hq : 0 < q := by rw [hqdef]; linarith
  have hqp : q - 1 = -p := by rw [hpdef, hqdef]; ring
  have hpow_pos : ∀ s : ℝ, 0 ≤ s → 0 < (1 + s) ^ p := fun s hs =>
    Real.rpow_pos_of_pos (by linarith) p
  set g : ℝ → ℝ := fun s => f s / (1 + s) ^ p with hgdef
  have hgc : ContinuousOn g (Ici 0) := by
    refine hfc.div ?_ (fun s hs => (hpow_pos s hs).ne')
    exact ((continuous_const.add continuous_id).rpow_const
      (fun x => Or.inr hp.le)).continuousOn
  set G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s with hGdef
  have hsub : ∀ t : ℝ, 0 ≤ t → uIcc 0 t ⊆ Ici (0 : ℝ) := by
    intro t ht x hx
    rw [uIcc_of_le ht] at hx
    exact hx.1
  have hGd : ∀ t ∈ Ioo 0 T, HasDerivAt G (g t) t := by
    intro t ht
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hgc.mono (hsub t ht.1.le)).intervalIntegrable
    · exact (hgc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht.1
    · exact hgc.continuousAt (Ici_mem_nhds ht.1)
  have hGc : ContinuousOn G (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (f := g) ((hgc.mono (hsub T hT)).integrableOn_compact isCompact_uIcc)
    rwa [uIcc_of_le hT] at this
  set a : ℝ := A + C * (1 + T) ^ D with hadef
  have ha : 0 ≤ a := by
    have : 0 ≤ (1 + T) ^ D := Real.rpow_nonneg (by linarith) D
    rw [hadef]; positivity
  set W : ℝ → ℝ := fun t => B / q * (1 + t) ^ q with hWdef
  set H : ℝ → ℝ := fun t => (a + B * G t) * Real.exp (-W t) with hHdef
  have hWd : ∀ t, 0 ≤ t → HasDerivAt W (B / q * (1 * q * (1 + t) ^ (q - 1))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := (hasDerivAt_id t).const_add 1
    exact (h1.rpow_const (Or.inl (by linarith))).const_mul (B / q)
  have hHd : ∀ t ∈ Ioo 0 T, HasDerivAt H
      ((B * g t) * Real.exp (-W t) +
        (a + B * G t) * (Real.exp (-W t) * -(B / q * (1 * q * (1 + t) ^ (q - 1))))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => a + B * G t) (B * g t) t :=
      ((hGd t ht).const_mul B).const_add a
    have h2 : HasDerivAt (fun t => Real.exp (-W t))
        (Real.exp (-W t) * -(B / q * (1 * q * (1 + t) ^ (q - 1)))) t :=
      (hWd t ht.1.le).neg.exp
    exact h1.mul h2
  have hanti : AntitoneOn H (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    · refine ContinuousOn.mul (continuousOn_const.add (continuousOn_const.mul hGc)) ?_
      refine Real.continuous_exp.comp_continuousOn ?_
      refine ContinuousOn.neg ?_
      intro t ht
      exact (hWd t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hHd t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have hft : f t ≤ a + B * G t := by
        have h := hineq t ht0
        have hmono : C * (1 + t) ^ D ≤ C * (1 + T) ^ D :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith [ht.2]) hD) hC
        show f t ≤ A + C * (1 + T) ^ D + B * (∫ s in (0 : ℝ)..t, f s / (1 + s) ^ p)
        linarith
      have hP := hpow_pos t ht0
      have e1 : (1 + t) ^ (q - 1) = ((1 + t) ^ p)⁻¹ := by
        rw [hqp, Real.rpow_neg (by linarith)]
      have hE := Real.exp_pos (-W t)
      have e2 : (B * g t) * Real.exp (-W t) +
          (a + B * G t) * (Real.exp (-W t) * -(B / q * (1 * q * (1 + t) ^ (q - 1)))) =
          Real.exp (-W t) * B * ((1 + t) ^ p)⁻¹ * (f t - (a + B * G t)) := by
        rw [e1]
        simp only [hgdef]
        field_simp
        ring
      rw [e2]
      apply mul_nonpos_of_nonneg_of_nonpos
      · have : 0 ≤ ((1 + t) ^ p)⁻¹ := (inv_pos.2 hP).le
        positivity
      · linarith
  have hHT := hanti (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  have hG0 : G 0 = 0 := by simp [hGdef]
  simp only [hHdef, hG0, mul_zero, add_zero] at hHT
  have hW0 : 0 ≤ W 0 := by
    simp only [hWdef]
    have : 0 ≤ (1 + (0 : ℝ)) ^ q := Real.rpow_nonneg (by norm_num) q
    positivity
  have hfT : f T ≤ a + B * G T := by
    have h := hineq T hT
    show f T ≤ A + C * (1 + T) ^ D + B * (∫ s in (0 : ℝ)..T, f s / (1 + s) ^ p)
    linarith
  have hET := Real.exp_pos (-W T)
  have key : a + B * G T ≤ a * Real.exp (W T) := by
    have h1 : (a + B * G T) * Real.exp (-W T) * Real.exp (W T) ≤
        a * Real.exp (-W 0) * Real.exp (W T) :=
      mul_le_mul_of_nonneg_right hHT (Real.exp_pos _).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
    have h2 : Real.exp (-W 0) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    have h3 : a * Real.exp (-W 0) * Real.exp (W T) ≤ a * Real.exp (W T) := by
      have := Real.exp_pos (W T)
      have : a * Real.exp (-W 0) ≤ a := by nlinarith
      nlinarith
    linarith
  show f T ≤ Real.exp (B / q * (1 + T) ^ q) * a
  have : Real.exp (W T) = Real.exp (B / q * (1 + T) ^ q) := rfl
  linarith
