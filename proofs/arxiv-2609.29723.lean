import OMAStatements.S_arxiv_2609_29723

open OMA.S_arxiv_2609_29723
open Complex MeasureTheory
open scoped ComplexConjugate

private theorem pow_deriv (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((s : ℂ) + I) ^ c)
      (c * ((t : ℂ) + I) ^ (c - 1)) t := by
  have hz : (t : ℂ) + I ∈ slitPlane := by simp [mem_slitPlane_iff]
  have h := (hasStrictDerivAt_cpow_const (c := c) hz).hasDerivAt
  exact (h.comp_add_const (t : ℂ) I).comp_ofReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_29723.main := by
  intro a ha ha1
  have h₁ (t : ℝ) : HasDerivAt (beta a)
      (a * ((t : ℂ) + I) ^ ((a : ℂ) - 1)) t := pow_deriv a t
  have h₂ (t : ℝ) : HasDerivAt (fun s : ℝ => (a : ℂ) * ((s : ℂ) + I) ^ ((a : ℂ) - 1))
      (a * (a - 1) * ((t : ℂ) + I) ^ ((a : ℂ) - 2)) t := by
    simpa only [mul_assoc, show (a : ℂ) - 1 - 1 = (a : ℂ) - 2 by ring] using
      (pow_deriv ((a : ℂ) - 1) t).const_mul (a : ℂ)
  have hd : deriv (beta a) = fun t : ℝ => (a : ℂ) * ((t : ℂ) + I) ^ ((a : ℂ) - 1) :=
    funext fun t => (h₁ t).deriv
  have hc (t : ℝ) : curv a t = (1 - a) / ((1 + t ^ 2) * ‖deriv (beta a) t‖) ∧
      ‖deriv (beta a) t‖ = a * (1 + t ^ 2) ^ ((a - 1) / 2) := by
    let z : ℂ := (t : ℂ) + I
    let w : ℂ := (a : ℂ) * z ^ ((a : ℂ) - 1)
    have hz : z ≠ 0 := by
      exact slitPlane_ne_zero (by simp [z, mem_slitPlane_iff])
    have hzi : z.im = 1 := by simp [z]
    have hq : normSq z = 1 + t ^ 2 := by
      simp [z, normSq_apply]
      ring
    have hqpos : 0 < 1 + t ^ 2 := by positivity
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hn : ‖w‖ = a * (1 + t ^ 2) ^ ((a - 1) / 2) := by
      have hs : ‖z‖ ^ (2 : ℕ) = 1 + t ^ 2 := (normSq_eq_norm_sq z).symm.trans hq
      rw [← hs, ← Real.rpow_natCast_mul hnz.le, show (2 : ℕ) * ((a - 1) / 2) = a - 1 by norm_num; ring]
      simp only [w, norm_mul, ← ofReal_one, ← ofReal_sub, norm_cpow_real,
        Complex.norm_of_nonneg ha.le]
    have hwpos : 0 < ‖w‖ := by rw [hn]; positivity
    have hsder : deriv (deriv (beta a)) t = w * ((a : ℂ) - 1) * z⁻¹ := by
      rw [hd, (h₂ t).deriv]
      change (a : ℂ) * (a - 1) * z ^ ((a : ℂ) - 2) = _
      rw [show (a : ℂ) - 2 = ((a : ℂ) - 1) + (-1) by ring,
        cpow_add _ _ hz, cpow_neg_one]
      unfold w
      ring
    have hnum : (conj w * (w * ((a : ℂ) - 1) * z⁻¹)).im =
        ‖w‖ ^ 2 * (1 - a) / (1 + t ^ 2) := by
      rw [show conj w * (w * ((a : ℂ) - 1) * z⁻¹) =
          (conj w * w) * ((a : ℂ) - 1) * z⁻¹ by ring,
        ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, ← ofReal_one, ← ofReal_sub,
        ← ofReal_mul]
      simp only [mul_im, mul_re, ofReal_re, ofReal_im, inv_im, hzi, hq, zero_mul, mul_zero, add_zero, zero_add, sub_zero] <;> ring
    have hdw : deriv (beta a) t = w := congrFun hd t
    refine ⟨?_, by rw [hdw]; exact hn⟩
    rw [curv, hsder, hdw, hnum]
    field_simp [ne_of_gt hwpos, ne_of_gt hqpos]
    <;> ring
  refine ⟨h₁, h₂, fun t => ?_, ?_⟩
  · obtain ⟨hc₁, hc₂⟩ := hc t
    have hq : 0 < 1 + t ^ 2 := by positivity
    have hp : (1 + t ^ 2) * (1 + t ^ 2) ^ ((a - 1) / 2) =
        (1 + t ^ 2) ^ ((a + 1) / 2) := by
      conv_lhs => congr; rw [← Real.rpow_one (1 + t ^ 2)]
      rw [← Real.rpow_add hq]
      congr 1
      ring
    have he : curv a t = (1 - a) / a * (1 + t ^ 2) ^ (-(a + 1) / 2) := by
      rw [hc₁, hc₂, show (1 + t ^ 2) * (a * (1 + t ^ 2) ^ ((a - 1) / 2)) =
        a * ((1 + t ^ 2) * (1 + t ^ 2) ^ ((a - 1) / 2)) by ring, hp,
        show -(a + 1) / 2 = -((a + 1) / 2) by ring, Real.rpow_neg hq.le]
      ring
    exact ⟨he, by rw [he]; positivity⟩
  · have he (t : ℝ) : curv a t * ‖deriv (beta a) t‖ =
        (1 - a) * (1 + t ^ 2)⁻¹ := by
      obtain ⟨hc₁, hc₂⟩ := hc t
      rw [hc₁, hc₂]
      have hq : 0 < 1 + t ^ 2 := by positivity
      have hp : 0 < (1 + t ^ 2) ^ ((a - 1) / 2) := by positivity
      field_simp [ne_of_gt ha, ne_of_gt hq, ne_of_gt hp]
    simp_rw [he]
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
