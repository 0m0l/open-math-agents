import OMAStatements.S_mo_300299
import Mathlib

open Filter
open scoped Topology

namespace P300299

lemma sep (lam : ℂ) (h : lam.arg ≠ 0) : ∃ δ > 0, ∀ x : ℝ, 0 ≤ x → δ ≤ ‖(x : ℂ) - lam‖ := by
  by_cases him : lam.im = 0
  · have hre : lam.re < 0 := by
      by_contra hc
      push Not at hc
      apply h
      rw [Complex.arg_eq_zero_iff]
      exact ⟨hc, him⟩
    refine ⟨-lam.re, by linarith, fun x hx => ?_⟩
    calc -lam.re ≤ ((x : ℂ) - lam).re := by simp; linarith
      _ ≤ |((x : ℂ) - lam).re| := le_abs_self _
      _ ≤ ‖(x : ℂ) - lam‖ := Complex.abs_re_le_norm _
  · refine ⟨|lam.im|, abs_pos.2 him, fun x _ => ?_⟩
    calc |lam.im| = |((x : ℂ) - lam).im| := by simp
      _ ≤ ‖(x : ℂ) - lam‖ := Complex.abs_im_le_norm _

end P300299

theorem OMA.solution : type_of% @OMA.S_mo_300299.main := by
  intro lam α hα hαle t ht ⟨z, hz⟩
  have harg : lam.arg ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hαle
    linarith
  have hlam : lam ≠ 0 := by
    intro h0
    apply harg
    rw [h0]
    simp
  obtain ⟨δ, hδ, hsep⟩ := P300299.sep lam harg
  have hden : ∀ s : ℝ, ((Real.exp s : ℂ) - lam) ≠ 0 := by
    intro s h0
    have := hsep (Real.exp s) (Real.exp_pos s).le
    rw [h0, norm_zero] at this
    linarith
  set f := OMA.S_mo_300299.integrand lam t with hf
  have hfc : Continuous f := by
    have : f = fun s : ℝ => Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) / ((Real.exp s : ℂ) - lam) := by
      funext s
      simp only [hf, OMA.S_mo_300299.integrand]
    rw [this]
    exact Continuous.div (by fun_prop) (by fun_prop) hden
  set e : ℝ → ℂ := fun s => Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) with he
  have hec : Continuous e := by fun_prop
  obtain ⟨L, hL, k, hk, hK⟩ : ∃ L > 0, ∃ k > 0, ∀ a : ℝ, ‖∫ s in (a - L)..a, e s‖ = k := by
    rcases eq_or_lt_of_le ht with h0 | hpos
    · subst h0
      refine ⟨1, one_pos, 1, one_pos, fun a => ?_⟩
      simp [he]
    · refine ⟨Real.pi / t, by positivity, 2 / t, by positivity, fun a => ?_⟩
      have hc : ((t : ℂ) * Complex.I) ≠ 0 := by
        simp [Complex.I_ne_zero, hpos.ne']
      have hint := integral_exp_mul_complex (a := a - Real.pi / t) (b := a) hc
      simp only [he]
      rw [hint]
      have h1 : ((t : ℂ) * Complex.I) * ((a - Real.pi / t : ℝ) : ℂ) =
          ((t : ℂ) * Complex.I) * (a : ℂ) - Real.pi * Complex.I := by
        have : (t : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        push_cast
        field_simp
      rw [h1, Complex.exp_sub, Complex.exp_pi_mul_I]
      have h2 : Complex.exp ((t : ℂ) * Complex.I * (a : ℂ)) -
          Complex.exp ((t : ℂ) * Complex.I * (a : ℂ)) / -1 =
          2 * Complex.exp ((t : ℂ) * Complex.I * (a : ℂ)) := by ring
      rw [h2, norm_div, norm_mul]
      have hE : ‖Complex.exp ((t : ℂ) * Complex.I * (a : ℂ))‖ = 1 := by
        simp [Complex.norm_exp]
      rw [hE]
      have hn : ‖(t : ℂ) * Complex.I‖ = t := by
        simp [abs_of_pos hpos]
      rw [hn]
      norm_num
  have hrem : ∀ a : ℝ, ‖∫ s in (a - L)..a, (f s + e s / lam)‖ ≤ Real.exp a / (‖lam‖ * δ) * L := by
    intro a
    have hb : ∀ s ∈ Set.uIoc (a - L) a, ‖f s + e s / lam‖ ≤ Real.exp a / (‖lam‖ * δ) := by
      intro s hs
      rw [Set.uIoc_of_le (by linarith)] at hs
      have hsa : s ≤ a := hs.2
      have hE := hden s
      have hid : f s + e s / lam = e s * (Real.exp s : ℂ) / (lam * ((Real.exp s : ℂ) - lam)) := by
        simp only [hf, OMA.S_mo_300299.integrand, he]
        field_simp
        ring
      rw [hid, norm_div, norm_mul, norm_mul]
      have he1 : ‖e s‖ = 1 := by simp [he, Complex.norm_exp]
      have hEs : ‖((Real.exp s : ℝ) : ℂ)‖ = Real.exp s := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
      rw [he1, hEs, one_mul]
      have hlampos : 0 < ‖lam‖ := norm_pos_iff.2 hlam
      have hsep' := hsep (Real.exp s) (Real.exp_pos s).le
      have hpos2 : 0 < ‖((Real.exp s : ℝ) : ℂ) - lam‖ := norm_pos_iff.2 hE
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hexp : Real.exp s ≤ Real.exp a := Real.exp_le_exp.2 hsa
      calc Real.exp s * (‖lam‖ * δ) ≤ Real.exp a * (‖lam‖ * δ) :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
        _ ≤ Real.exp a * (‖lam‖ * ‖((Real.exp s : ℝ) : ℂ) - lam‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsep' hlampos.le)
              (Real.exp_pos a).le
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rwa [show |a - (a - L)| = L by rw [sub_sub_cancel, abs_of_pos hL]] at this
  -- the window integrals tend to zero
  have hshift : Tendsto (fun a : ℝ => a - L) atBot atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-L) tendsto_id
  have hD : Tendsto (fun a : ℝ => (∫ s in (a - L)..0, f s) - ∫ s in a..0, f s) atBot (𝓝 (z - z)) :=
    (hz.comp hshift).sub hz
  rw [sub_self] at hD
  have hDeq : ∀ a : ℝ, (∫ s in (a - L)..0, f s) - (∫ s in a..0, f s) = ∫ s in (a - L)..a, f s := by
    intro a
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable (a - L) a)
      (hfc.intervalIntegrable a 0)]
    ring
  simp only [hDeq] at hD
  have hlampos : 0 < ‖lam‖ := norm_pos_iff.2 hlam
  have hthird : 0 < k / (3 * ‖lam‖) := by positivity
  have ev1 : ∀ᶠ a in atBot, ‖∫ s in (a - L)..a, f s‖ < k / (3 * ‖lam‖) := by
    have := hD.norm
    rw [norm_zero] at this
    exact this.eventually_lt_const hthird
  have ev2 : ∀ᶠ a in atBot, Real.exp a / (‖lam‖ * δ) * L < k / (3 * ‖lam‖) := by
    have : Tendsto (fun a : ℝ => Real.exp a / (‖lam‖ * δ) * L) atBot (𝓝 (0 / (‖lam‖ * δ) * L)) :=
      (Real.tendsto_exp_atBot.div_const _).mul_const _
    rw [zero_div, zero_mul] at this
    exact this.eventually_lt_const hthird
  obtain ⟨a, ha1, ha2⟩ := (ev1.and ev2).exists
  have hsplit : (∫ s in (a - L)..a, (f s + e s / lam)) =
      (∫ s in (a - L)..a, f s) + (∫ s in (a - L)..a, e s) / lam := by
    rw [intervalIntegral.integral_add (hfc.intervalIntegrable _ _)
      ((hec.div_const lam).intervalIntegrable _ _), intervalIntegral.integral_div]
  have hKl : ‖(∫ s in (a - L)..a, e s) / lam‖ = k / ‖lam‖ := by
    rw [norm_div, hK a]
  have htri : ‖(∫ s in (a - L)..a, e s) / lam‖ ≤
      ‖∫ s in (a - L)..a, (f s + e s / lam)‖ + ‖∫ s in (a - L)..a, f s‖ := by
    rw [hsplit]
    calc ‖(∫ s in (a - L)..a, e s) / lam‖
        = ‖((∫ s in (a - L)..a, f s) + (∫ s in (a - L)..a, e s) / lam) - ∫ s in (a - L)..a, f s‖ := by
          congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have hr := hrem a
  rw [hKl] at htri
  have : k / ‖lam‖ = 3 * (k / (3 * ‖lam‖)) := by field_simp
  linarith
