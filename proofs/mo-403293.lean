import OMAStatements.S_mo_403293

open OMA.S_mo_403293
open Set Real Filter
open scoped Topology

namespace OMA.P_mo_403293

lemma second_nonneg {f : ℝ → ℝ} {x : ℝ} (hm : IsLocalMin f x)
    (hd : Differentiable ℝ f) : 0 ≤ deriv (deriv f) x := by
  by_contra! hn
  have hs := deriv_neg_right_of_sign_deriv
    (f := f) (x₀ := x) (nhdsWithin_le_nhds
      (eventually_nhdsWithin_sign_eq_of_deriv_neg hn hm.deriv_eq_zero))
  obtain ⟨s, hsN, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hsN (show {y | f x ≤ f y} ∈ 𝓝 x from hm))
  let y := x + δ / 2
  have hxy : x < y := by dsimp [y]; linarith
  have hnear : ∀ z ∈ Icc x y, z ∈ s ∩ {z | f x ≤ f z} := by
    intro z hz
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
    dsimp [y] at hz
    linarith [hz.2]
  obtain ⟨z, hz, heq⟩ := exists_deriv_eq_slope f hxy hd.continuous.continuousOn
    hd.differentiableOn
  have hzneg := hsub ⟨(hnear z ⟨hz.1.le, hz.2.le⟩).1, hz.1⟩
  have hynonneg : 0 ≤ (f y - f x) / (y - x) :=
    div_nonneg (sub_nonneg.mpr (hnear y ⟨hxy.le, le_rfl⟩).2) (sub_nonneg.mpr hxy.le)
  exact (not_lt_of_ge (heq ▸ hynonneg)) hzneg

end OMA.P_mo_403293

open OMA.P_mo_403293

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_403293.main := by
  intro γ hγ ε hε hu
  obtain ⟨u, hc, hn, _, hbdy, hdiff⟩ := hu
  let a : ℝ := 1 / (16 * (1 + γ + ε))
  have ha₀ : 0 < a := by dsimp [a]; positivity
  have ha₈ : a ≤ 1 / 8 := by
    dsimp [a]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have haeq : a * (16 * (1 + γ + ε)) = 1 :=
    div_mul_cancel₀ _ (by positivity)
  have hcπ : ContinuousWithinAt (fun r => u r π + (1 - r) / 4) (Ioc 0 1) 1 := by
    have hpair : Continuous (fun r : ℝ => (r, π)) := continuous_id.prodMk continuous_const
    exact ((hc.comp hpair.continuousOn (fun r hr => ⟨hr, trivial⟩)).continuousWithinAt
      (by norm_num)).add (by fun_prop)
  have hsmall : ∀ᶠ r in 𝓝[<] (1 : ℝ), u r π + (1 - r) / 4 < a / 2 := by
    have hs : Ioc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
        self_mem_nhdsWithin] with r hr hr'
      exact ⟨hr, le_of_lt hr'⟩
    have hval : u 1 π + (1 - 1) / 4 < a / 2 := by rw [hbdy]; linarith
    exact (hcπ.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr hs))).eventually (eventually_lt_nhds hval)
  obtain ⟨b, hbl, hbu, hbs⟩ : ∃ b : ℝ, 1 / 2 < b ∧ b < 1 ∧
      u b π + (1 - b) / 4 < a / 2 := by
    apply Filter.Eventually.exists (f := 𝓝[<] (1 : ℝ))
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
      self_mem_nhdsWithin, hsmall] with r h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  let d := 1 - (1 - b) / 4
  let c := a * ((1 - b) / 4)
  have hbd : b < d := by dsimp [d]; linarith
  have hd₁ : d < 1 := by dsimp [d]; linarith
  have hc₀ : 0 < c := by dsimp [c]; positivity
  let K := Icc (1 / 2) d ×ˢ Icc (π - 1) (π + 1)
  let F := fun p : ℝ × ℝ => u p.1 p.2 + a * (p.2 - π)^2 +
    (1 - p.1) / 4 + c / (1 - p.1)
  have hbK : (b, π) ∈ K := ⟨⟨hbl.le, hbd.le⟩, by constructor <;> linarith⟩
  have hFK : ContinuousOn F K := by
    have hbase := hc.mono (show K ⊆ Ioc 0 1 ×ˢ univ from fun p hp =>
      ⟨⟨by linarith [hp.1.1], (hp.1.2.trans hd₁.le)⟩, trivial⟩)
    exact (hbase.add (by fun_prop) |>.add (by fun_prop)).add
      (continuousOn_const.div (by fun_prop) (fun p hp =>
        sub_ne_zero.mpr (ne_of_gt (hp.1.2.trans_lt hd₁))))
  obtain ⟨⟨r, ψ⟩, hK, hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨_, hbK⟩ hFK
  have hbF : F (b, π) < a := by
    have hq : c / (1 - b) = a / 4 := by
      dsimp [c]
      rw [show a * ((1 - b) / 4) = (a / 4) * (1 - b) by ring]
      exact mul_div_cancel_right₀ _ (sub_ne_zero.mpr hbu.ne')
    dsimp [F]
    rw [hq, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    linarith
  have hmF := (hm hbK).trans_lt hbF
  obtain ⟨hr, hψ⟩ := hK
  have hr₁ := hr.2.trans_lt hd₁
  have hnu := hn r ⟨by linarith [hr.1], hr₁.le⟩ ψ
  have hp₀ : 0 ≤ c / (1 - r) := by positivity
  have haψ : 0 ≤ a * (ψ - π)^2 := by positivity
  change u r ψ + a * (ψ - π)^2 + (1 - r) / 4 + c / (1 - r) < a at hmF
  have hrl : 1 / 2 < r := by linarith [hr.1]
  have hru : r < d := by
    by_contra! h
    have he : r = d := hr.2.antisymm h
    have hq : c / (1 - r) = a := by
      rw [he]
      dsimp [c, d]
      have he' : 1 - (1 - (1 - b) / 4) = (1 - b) / 4 := by ring
      rw [he']
      exact mul_div_cancel_right₀ _ (by positivity)
    rw [hq] at hmF
    linarith
  have hψl : π - 1 < ψ := by
    by_contra! h
    have he : ψ - π = -1 := by linarith [hψ.1]
    rw [he] at hmF
    linarith
  have hψu : ψ < π + 1 := by
    by_contra! h
    have he : ψ - π = 1 := by linarith [hψ.2]
    rw [he] at hmF
    linarith
  have hrr : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hr₁⟩
  obtain ⟨hdr, hdψ, hd₂, heq⟩ := hdiff r hrr ψ
  let f := fun s => u s ψ + a * (ψ - π)^2 + (1 - s) / 4 + c / (1 - s)
  have hfr : IsMinOn f (Icc (1 / 2) d) r := by
    intro s hs
    exact hm (show (s, ψ) ∈ K from ⟨hs, hψ⟩)
  have hmr := hfr.isLocalMin (mem_of_superset (Ioo_mem_nhds hrl hru) Ioo_subset_Icc_self)
  let g := fun t => u r t + a * (t - π)^2
  have hgψ : IsMinOn g (Icc (π - 1) (π + 1)) ψ := by
    intro t ht
    have h : F (r, ψ) ≤ F (r, t) := hm (show (r, t) ∈ K from ⟨hr, ht⟩)
    change g ψ + (1 - r) / 4 + c / (1 - r) ≤
      g t + (1 - r) / 4 + c / (1 - r) at h
    exact le_of_add_le_add_right (le_of_add_le_add_right h)
  have hmg := hgψ.isLocalMin (mem_of_superset (Ioo_mem_nhds hψl hψu) Ioo_subset_Icc_self)
  have hsub := (hasDerivAt_id r).const_sub (1 : ℝ)
  have hrad := ((hdr.hasDerivAt.add_const (a * (ψ - π)^2)).add
    (hsub.div_const 4)).add ((hsub.inv (sub_ne_zero.mpr hr₁.ne')).const_mul c)
  have hrzero := hmr.hasDerivAt_eq_zero hrad
  have hrbound : deriv (fun s => u s ψ) r ≤ 1 / 4 := by
    change _ + (-1) / 4 + c * (-(-1) / (1 - r)^2) = 0 at hrzero
    have hp : 0 ≤ c * (-(-1) / (1 - r)^2) := by positivity
    linarith
  have hdg (t : ℝ) : HasDerivAt g (deriv (u r) t + a * (2 * (t - π))) t := by
    have hpow : HasDerivAt (fun x => (x - π)^2) (2 * (t - π)^(2 - 1) * 1) t :=
      ((hasDerivAt_id t).sub_const π).pow 2
    have hder := (hdiff r hrr t).2.1.hasDerivAt.add (hpow.const_mul a)
    simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, mul_one] at hder
    exact hder
  have hgzero := hmg.hasDerivAt_eq_zero (hdg ψ)
  have hsecond : ε * deriv (deriv (u r)) ψ ≥ -(2 * a * ε) := by
    rcases hε.eq_or_lt with h | h
    · simp [← h]
    have hfun : deriv g = fun t => deriv (u r) t + a * (2 * (t - π)) :=
      funext fun t => (hdg t).deriv
    have hgg : HasDerivAt (fun t => deriv (u r) t + a * (2 * (t - π)))
        (deriv (deriv (u r)) ψ + a * (2 * 1)) ψ :=
      (hd₂ h).hasDerivAt.add
        ((((hasDerivAt_id ψ).sub_const π).const_mul 2).const_mul a)
    have hh := second_nonneg hmg (fun t => (hdg t).differentiableAt)
    rw [hfun, hgg.deriv] at hh
    nlinarith only [mul_nonneg h.le hh]
  have hcos := cos_nonpos_of_pi_div_two_le_of_le (x := ψ)
    (by linarith [pi_gt_three]) (by linarith [pi_gt_three])
  have hcosr : -(1 / 4) ≤ cos ψ * deriv (fun s => u s ψ) r := by
    nlinarith only [neg_one_le_cos ψ, mul_nonneg (neg_nonneg.mpr hcos) (sub_nonneg.mpr hrbound)]
  have hγr₀ : 0 ≤ γ / r := by positivity
  have hγr : γ / r ≤ 2 * γ := by
    apply (div_le_iff₀ hrr.1).2
    nlinarith only [mul_nonneg hγ.le (sub_nonneg.mpr hrl.le)]
  have ht : |deriv (u r) ψ| ≤ 2 * a := by
    rw [abs_le]
    constructor <;> nlinarith only [hgzero, mul_nonneg ha₀.le (show 0 ≤ 1 + (ψ - π) by linarith),
      mul_nonneg ha₀.le (show 0 ≤ 1 - (ψ - π) by linarith)]
  have hst : |sin ψ * deriv (u r) ψ| ≤ 2 * a := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_sin_le_one ψ) ht (abs_nonneg _) zero_le_one
  have hterm : -(4 * γ * a) ≤ γ / r * sin ψ * deriv (u r) ψ := by
    rw [mul_assoc]
    nlinarith only [mul_nonneg hγr₀ (show 0 ≤ sin ψ * deriv (u r) ψ + 2 * a by
      linarith only [(abs_le.mp hst).1]), mul_nonneg ha₀.le (sub_nonneg.mpr hγr)]
  nlinarith only [heq, hcosr, hterm, hsecond, haeq, ha₀, mul_nonneg ha₀.le hε]
