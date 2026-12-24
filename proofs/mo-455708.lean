import OMAStatements.S_mo_455708

open OMA.S_mo_455708
open Complex Set

namespace MO455708

variable {σ ω : ℝ}

private theorem analytic (hσ : σ ≠ 1) (t : ℝ) :
    AnalyticAt ℂ riemannZeta (point σ t) := by
  apply differentiableOn_riemannZeta.analyticOnNhd isClosed_singleton.isOpen_compl
  change point σ t ≠ 1
  intro he
  exact hσ (by simpa [point] using congrArg Complex.re he)

private theorem line (σ t : ℝ) : HasDerivAt (point σ) I t := by
  have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  simpa only [one_mul] using! (h.mul_const I).const_add (σ : ℂ)

private theorem dF (hσ : σ ≠ 1) (t : ℝ) :
    HasDerivAt (F σ) (-G σ t * I) t := by
  simp only [G, neg_neg]
  exact (analytic hσ t).differentiableAt.hasDerivAt.comp t (line σ t)

private theorem dG (hσ : σ ≠ 1) (t : ℝ) :
    HasDerivAt (G σ) (-(H σ t * I)) t :=
  ((analytic hσ t).deriv.differentiableAt.hasDerivAt.comp t (line σ t)).neg

private theorem dR (ω t : ℝ) :
    HasDerivAt (rotation ω) (rotation ω t * (ω * I)) t := by
  have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  simpa only [one_mul] using! (h.mul_const (ω * I)).cexp

private theorem first (hσ : σ ≠ 1) (c ω t : ℝ) :
    deriv (wave σ c ω) t =
      I * rotation ω t * (ω * (F σ t - c) - G σ t) := by
  unfold wave
  refine Eq.trans ((dR ω t).mul ((dF hσ t).sub_const (c : ℂ))).deriv ?_
  ring

private theorem second (hσ : σ ≠ 1) (c ω t : ℝ) :
    deriv (deriv (wave σ c ω)) t =
      rotation ω t * (2 * ω * G σ t - (ω : ℂ) ^ 2 * (F σ t - c) - H σ t) := by
  rw [funext (first hσ c ω)]
  have hd := ((dR ω t).const_mul I).mul
    ((((dF hσ t).sub_const (c : ℂ)).const_mul (ω : ℂ)).sub (dG hσ t))
  refine Eq.trans hd.deriv ?_
  simp only [Pi.sub_apply]
  ring_nf
  rw [I_sq]
  ring

private theorem normR (ω t : ℝ) : ‖rotation ω t‖ = 1 := by
  simp [rotation, norm_exp]

private theorem boundG (hσ : σ ≠ 1) (c ω t : ℝ) :
    |(G σ t).im - ω * (F σ t).im| ≤ ‖deriv (wave σ c ω) t‖ := by
  rw [first hσ, norm_mul, norm_mul, normR, norm_I, one_mul, one_mul, abs_sub_comm]
  simpa [mul_im] using abs_im_le_norm ((ω : ℂ) * (F σ t - c) - G σ t)

private theorem boundH (hσ : σ ≠ 1) (hω : 0 < ω) (c t : ℝ) :
    |(H σ t).im - ω ^ 2 * (F σ t).im| ≤ error σ c ω t := by
  have hb :
      |2 * ω * (G σ t).im - ω ^ 2 * (F σ t).im - (H σ t).im| ≤
        ‖deriv (deriv (wave σ c ω)) t‖ := by
    rw [second hσ, norm_mul, normR, one_mul, ← ofReal_pow]
    simpa [mul_im, ← ofReal_pow] using abs_im_le_norm
      (2 * (ω : ℂ) * G σ t - ((ω ^ 2 : ℝ) : ℂ) * (F σ t - c) - H σ t)
  have ha := abs_le.mp (boundG hσ c ω t)
  have hp : 0 ≤ 2 * ω := mul_nonneg (by norm_num) hω.le
  unfold error
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp hb).2, mul_le_mul_of_nonneg_left ha.1 hp]
  · linarith only [(abs_le.mp hb).1, mul_le_mul_of_nonneg_left ha.2 hp]

/-- A common error after multiplying the first derivative by ω. -/
private theorem scaled (hσ : σ ≠ 1) (hω : 0 < ω) (c t : ℝ) :
    |ω * (G σ t).im - ω ^ 2 * (F σ t).im| ≤ error σ c ω t := by
  rw [show ω * (G σ t).im - ω ^ 2 * (F σ t).im =
        ω * ((G σ t).im - ω * (F σ t).im) by ring, abs_mul, abs_of_pos hω]
  refine (mul_le_mul_of_nonneg_left (boundG hσ c ω t) hω.le).trans ?_
  unfold error
  linarith only [mul_nonneg hω.le (norm_nonneg (deriv (wave σ c ω) t)),
    norm_nonneg (deriv (deriv (wave σ c ω)) t)]

private theorem crossing {f : ℝ → ℝ} {a b u v : ℝ} (hf : Continuous f) (hab : a ≤ b)
    (hs : u * v ≤ 0) (ha : |f a - u| ≤ |u|) (hb : |f b - v| ≤ |v|) :
    ∃ t ∈ Icc a b, f t = 0 := by
  rcases mul_nonpos_iff.mp hs with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [abs_of_nonneg hu, abs_le] at ha
    rw [abs_of_nonpos hv, abs_le] at hb
    exact intermediate_value_Icc' hab hf.continuousOn (show 0 ∈ Icc (f b) (f a) from
      ⟨by linarith, by linarith⟩)
  · rw [abs_of_nonpos hu, abs_le] at ha
    rw [abs_of_nonneg hv, abs_le] at hb
    exact intermediate_value_Icc hab hf.continuousOn (show 0 ∈ Icc (f a) (f b) from
      ⟨by linarith, by linarith⟩)

private theorem grouped (hσ : σ ≠ 1) (hω : 0 < ω) (c a b : ℝ) (hab : a ≤ b)
    (hs : (F σ a).im * (F σ b).im ≤ 0)
    (ha : error σ c ω a ≤ ω ^ 2 * |(F σ a).im|)
    (hb : error σ c ω b ≤ ω ^ 2 * |(F σ b).im|) :
    (∃ x ∈ Icc a b, (F σ x).im = 0) ∧
    (∃ y ∈ Icc a b, (G σ y).im = 0) ∧
    (∃ z ∈ Icc a b, (H σ z).im = 0) := by
  have hf : Continuous (F σ) := continuous_iff_continuousAt.mpr
    fun t => (dF hσ t).continuousAt
  have hg : Continuous (G σ) := continuous_iff_continuousAt.mpr
    fun t => (dG hσ t).continuousAt
  have hh : Continuous (H σ) := continuous_iff_continuousAt.mpr fun t =>
    (analytic hσ t).deriv.deriv.continuousAt.comp (line σ t).continuousAt
  have hs' : (ω ^ 2 * (F σ a).im) * (ω ^ 2 * (F σ b).im) ≤ 0 := by
    rw [mul_mul_mul_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg ω) (sq_nonneg ω)) hs
  rw [← abs_of_nonneg (sq_nonneg ω), ← abs_mul] at ha hb
  refine ⟨crossing (continuous_im.comp hf) hab hs (by simp) (by simp), ?_,
    crossing (continuous_im.comp hh) hab hs'
      ((boundH hσ hω c a).trans ha) ((boundH hσ hω c b).trans hb)⟩
  have hmg : Continuous (fun t => ω * (G σ t).im) := continuous_const.mul (continuous_im.comp hg)
  obtain ⟨t, ht, he⟩ := crossing hmg hab hs' ((scaled hσ hω c a).trans ha) ((scaled hσ hω c b).trans hb)
  exact ⟨t, ht, (mul_eq_zero.mp he).resolve_left hω.ne'⟩

/-- The mean value theorem, allowing either ordering of the endpoints. -/
private theorem transverse {f g : ℝ → ℝ} (hf : ∀ u, HasDerivAt f (g u) u)
    {x t m : ℝ} (hm : ∀ u ∈ uIcc x t, m ≤ |g u|) :
    m * |t - x| ≤ |f t - f x| := by
  have lower {a b : ℝ} (hab : a < b) (hb : ∀ u ∈ Icc a b, m ≤ |g u|) :
      m * |b - a| ≤ |f b - f a| := by
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun u => (hf u).continuousAt
    obtain ⟨y, hy, hy'⟩ := exists_hasDerivAt_eq_slope f g hab hc.continuousOn fun u _ => hf u
    rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp hy', abs_mul]
    exact mul_le_mul_of_nonneg_right (hb y (Ioo_subset_Icc_self hy)) (abs_nonneg _)
  rcases lt_trichotomy x t with h | h | h
  · rw [uIcc_of_le h.le] at hm
    exact lower h hm
  · simp [h]
  · rw [uIcc_comm, uIcc_of_le h.le] at hm
    rw [abs_sub_comm, abs_sub_comm (f t)]
    exact lower h hm

private theorem shift (hσ : σ ≠ 1) (hω : 0 < ω) (c x t m : ℝ)
    (hx : (F σ x).im = 0) (ht : (G σ t).im = 0 ∨ (H σ t).im = 0)
    (hm : ∀ u ∈ uIcc x t, m ≤ |(deriv riemannZeta (point σ u)).re|) :
    ω ^ 2 * m * |t - x| ≤ error σ c ω t := by
  have hv (u : ℝ) : HasDerivAt (fun s => (F σ s).im) (deriv riemannZeta (point σ u)).re u := by
    simpa [G, mul_im] using! imCLM.hasFDerivAt.comp_hasDerivAt u (dF hσ u)
  have hb := transverse hv hm
  rw [hx, sub_zero] at hb
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg ω)).trans ?_
  rcases ht with hy | hz
  · simpa only [hy, mul_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ω)]
      using scaled hσ hω c t
  · simpa only [hz, zero_sub, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ω)]
      using boundH hσ hω c t

end MO455708

open MO455708

theorem OMA.solution : type_of% @OMA.S_mo_455708.main := by
  intro σ c ω hσ hω
  refine ⟨fun t => ⟨first hσ c ω t, second hσ c ω t, boundG hσ c ω t, boundH hσ hω c t⟩,
    grouped hσ hω c, fun x t m _ => shift hσ hω c x t m⟩
