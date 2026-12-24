import OMAReductions.R_arxiv_2106_03174_R2
import Mathlib

open Filter

private theorem pairBound {C : ℝ} {h b : ℝ → ℝ} (hc : 1 ≤ C)
    (hb : AntitoneOn b (Set.Ioc 0 2))
    (hf : (∀ x ∈ Set.Ioc (0:ℝ) 2, 0 < h x ∧ 1 ≤ b x ∧
       (x ≤ 1 → h x ≤ C * h (2*x)) ∧
       ∃ d e : ℝ, HasDerivAt (fun t => 1 / h t ^ 2) d x ∧ HasDerivAt b e x ∧
       x^7 ≤ C * b x ^ 8 * d ∧ e^4 * b x ^ 12 ≤ C * (x^4 * h x)^3)) (x : ℝ) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    x^4 * h x ≤ C^2 * b x ^ 4 := by
  let f (z : ℝ) := 1 / h z ^ 2
  have hx0 := hx.1
  have hc0 : 0 < C := by linarith
  have sub : Set.Icc x (2*x) ⊆ Set.Ioc (0:ℝ) 2 :=
    fun z hz => ⟨hx0.trans_le hz.1, by linarith [hz.2,hx.2]⟩
  have hdiff : DifferentiableOn ℝ f (Set.Icc x (2*x)) := by
    intro z hz
    obtain ⟨_,_,_,d,_,hd,_⟩ := hf z (sub hz)
    exact hd.differentiableAt.differentiableWithinAt
  have hxx : x < 2*x := by linarith
  obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_slope f hxx hdiff.continuousOn
    (hdiff.mono Set.Ioo_subset_Icc_self)
  have hz2 := sub (Set.Ioo_subset_Icc_self hz)
  have hx2 := sub (Set.left_mem_Icc.mpr hxx.le)
  obtain ⟨hxpos,hbpos,hscale,_⟩ := hf x hx2
  obtain ⟨hzpos,hbz,_,d,e,hd,_,hde,_⟩ := hf z hz2
  have hd0 : 0 ≤ d := by
    by_contra! h
    have := mul_neg_of_pos_of_neg (show 0 < C * b z ^ 8 by positivity) h
    linarith [show 0 ≤ z^7 by have := hz2.1; positivity]
  have hdx : d * x = f (2*x) - f x := by
    have ed : deriv f z = d := hd.deriv
    rw [ed,show 2*x-x=x by ring] at hz'
    exact (eq_div_iff hx0.ne').mp hz'
  have hu : x^7 ≤ C * b x ^ 8 * d :=
    (pow_le_pow_left₀ hx0.le hz.1.le 7).trans (hde.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by linarith : 0 ≤ b z) (hb hx2 hz2 hz.1.le) 8) hc0.le) hd0))
  have hs : (x^4 * h (2*x))^2 ≤ (C * b x^4)^2 := by
    have ht : 0 < h (2*x) := (hf _ (sub (Set.right_mem_Icc.mpr hxx.le))).1
    have hf0 : 0 ≤ f x := by unfold f; positivity
    have hh : x^8 ≤ (C*b x^8)/h (2*x)^2 := by
      calc
        x^8 = x^7 * x := by ring
        _ ≤ C * b x ^ 8 * d * x := mul_le_mul_of_nonneg_right hu hx0.le
        _ = C * b x ^ 8 * (f (2*x) - f x) := by rw [mul_assoc,hdx]
        _ ≤ C * b x ^ 8 * f (2*x) := mul_le_mul_of_nonneg_left
          (sub_le_self _ hf0) (by positivity)
        _ = _ := by unfold f; ring
    have hmul := (le_div_iff₀ (by positivity : 0 < h (2*x)^2)).mp hh
    calc
      _ = x^8 * h (2*x)^2 := by ring
      _ ≤ C * b x^8 := hmul
      _ ≤ C^2 * b x^8 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ x^4 * (C * h (2*x)) := mul_le_mul_of_nonneg_left (hscale hx.2) (by positivity)
    _ = C * (x^4 * h (2*x)) := by ring
    _ ≤ C * (C * b x^4) := mul_le_mul_of_nonneg_left (le_of_sq_le_sq hs (by positivity)) hc0.le
    _ = _ := by ring

theorem OMA.solution : OMA.R_arxiv_2106_03174_R2.H1 := by
  intro C h b hc hb hf
  have hc0 : 0 < C := by linarith
  have hb1 := (hf 1 (by norm_num)).2.1
  have hb0 : 0 < b 1 := by linarith
  have bound : ∀ x ∈ Set.Ioc (0:ℝ) 1, b x ≤ b 1 + C^2 := by
    intro x hx
    rcases hx.2.eq_or_lt with he|hl
    · rw [he]; linarith [sq_nonneg C]
    have sub : Set.Icc x 1 ⊆ Set.Ioc (0:ℝ) 2 :=
      fun z hz => ⟨hx.1.trans_le hz.1,by linarith [hz.2]⟩
    have hdiff : DifferentiableOn ℝ b (Set.Icc x 1) := by
      intro z hz
      obtain ⟨_,_,_,_,_,_,hd,_⟩ := hf z (sub hz)
      exact hd.differentiableAt.differentiableWithinAt
    obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_slope b hl hdiff.continuousOn
      (hdiff.mono Set.Ioo_subset_Icc_self)
    have hzi := sub (Set.Ioo_subset_Icc_self hz)
    obtain ⟨hzpos,hbz,_,_,e,_,he,_,hde⟩ := hf z hzi
    have hz0 := hzi.1
    have hbg : 0 < b z := by linarith
    have hs := pairBound hc hb hf z ⟨hz0,hz.2.le⟩
    have hu : -e ≤ C^2 := by
      apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
      apply (mul_le_mul_iff_left₀ (show 0 < b z ^ 12 by positivity)).mp
      calc
        (-e)^4 * b z^12 = e^4 * b z^12 := by ring
        _ ≤ C * (z^4*h z)^3 := hde
        _ ≤ C * (C^2 * b z^4)^3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 3) hc0.le
        _ = C^7 * b z^12 := by ring
        _ ≤ C^8 * b z^12 := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hc (by decide : 7 ≤ 8)) (by positivity)
        _ = _ := by ring
    rw [he.deriv] at hz'
    have hm := (eq_div_iff (sub_pos.mpr hl).ne').mp hz'
    nlinarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hl.le),
      mul_nonneg (sq_nonneg C) hx.1.le]
  exact ⟨C^2 * (b 1 + C^2)^4,by positivity,fun x hx =>
    (pairBound hc hb hf x hx).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [(hf x ⟨hx.1, by linarith [hx.2]⟩).2.1])
        (bound x hx) 4) (sq_nonneg C))⟩
