import OMAStatements.S_arxiv_2306_10633
import Mathlib

open Real OMA.S_arxiv_2306_10633

private lemma deriv_F (s : ℝ) : HasDerivAt F (arctan s / (1 + s ^ 2) ^ ((3 : ℝ) / 2)) s := by
  have hw : 0 < 1 + s ^ 2 := by positivity
  have hq : √(1 + s ^ 2) ≠ 0 := (sqrt_pos.2 hw).ne'
  have hN : HasDerivAt (fun x => 1 + x * arctan x) (1 * arctan s + s * (1 / (1 + s ^ 2))) s :=
    ((hasDerivAt_id s).mul (hasDerivAt_arctan s)).const_add 1
  have hD : HasDerivAt (fun x => √(1 + x ^ 2)) ((2 * s) / (2 * √(1 + s ^ 2))) s := by
    have h1 : HasDerivAt (fun x => 1 + x ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_id s).pow 2).const_add 1
    exact h1.sqrt hw.ne'
  have h := hN.div hD hq
  have e : (1 + s ^ 2) ^ ((3 : ℝ) / 2) = (1 + s ^ 2) * √(1 + s ^ 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add hw, rpow_one, sqrt_eq_rpow]
  rw [e]
  refine h.congr_deriv ?_
  have hq2 : √(1 + s ^ 2) ^ 2 = 1 + s ^ 2 := sq_sqrt hw.le
  generalize √(1 + s ^ 2) = q at hq hq2 ⊢
  field_simp
  linear_combination (arctan s * s ^ 2 + s) * hq2

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_10633.main := by
  have hcont : Continuous F := by
    unfold F
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
    exact (sqrt_pos.2 (by positivity)).ne'
  have hpos : ∀ s : ℝ, 0 < (1 + s ^ 2) ^ ((3 : ℝ) / 2) := fun s => rpow_pos_of_pos (by positivity) _
  have anti : StrictAntiOn F (Set.Iic 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic 0) hcont.continuousOn fun x hx => ?_
    rw [interior_Iic, Set.mem_Iio] at hx
    rw [(deriv_F x).deriv]
    exact div_neg_of_neg_of_pos (arctan_lt_zero.2 hx) (hpos x)
  have mono : StrictMonoOn F (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun x hx => ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(deriv_F x).deriv]
    exact div_pos (arctan_pos.2 hx) (hpos x)
  have F0 : F 0 = 1 := by simp [F]
  refine ⟨deriv_F, anti, mono, fun s => ⟨?_, ?_⟩⟩
  · rcases le_total s 0 with hs | hs
    · rw [← F0]; exact anti.antitoneOn hs (le_refl (0 : ℝ)) hs
    · rw [← F0]; exact mono.monotoneOn (le_refl (0 : ℝ)) hs hs
  · -- F s = cos t + t sin t with t = arctan s
    have hF : F s = cos (arctan s) + arctan s * sin (arctan s) := by
      have hq : √(1 + s ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
      rw [F, cos_arctan, sin_arctan]
      field_simp
    rw [hF]
    set t := arctan s
    have ht1 := neg_pi_div_two_lt_arctan s
    have ht2 := arctan_lt_pi_div_two s
    rcases le_total 0 t with ht | ht
    · have h1 : cos t ≤ π / 2 - t := by
        rw [← sin_pi_div_two_sub]; exact sin_le (by linarith)
      have h2 : t * sin t ≤ t := by nlinarith [sin_le_one t]
      linarith
    · have h1 : cos t ≤ π / 2 + t := by
        rw [← cos_neg, ← sin_pi_div_two_sub]
        have := sin_le (show 0 ≤ π / 2 - -t by linarith)
        linarith
      have h2 : t * sin t ≤ -t := by nlinarith [neg_one_le_sin t]
      linarith
