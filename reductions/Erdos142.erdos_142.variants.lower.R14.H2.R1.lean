import OMAReductions.R_Erdos142_erdos_142_variants_lower_R14

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R14_H2_R1

open Filter

def H1 : Prop :=
  ∀ k m : ℕ, 2 ≤ k → 0 < m → ∀ E : Finset (ZMod m),
    (∀ a d : ZMod m, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod m) * d ∉ E) →
    E.card ≤ Erdos142.r k m

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

/-- The extra power of t eventually absorbs both a linear term and a fixed offset. -/
lemma eventually_exponent_le {A c : ℝ} (hA : 1 < A) (hc : 0 < c) (b : ℝ) :
    ∀ᶠ t : ℝ in atTop, -c * t ^ A ≤ b - t := by
  have hgrowth := tendsto_rpow_atTop (sub_pos.mpr hA)
  filter_upwards [hgrowth.eventually_ge_atTop (2 / c), eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (-b)] with t hpow ht hb
  have hcoeff : 2 ≤ t ^ (A - 1) * c := (div_le_iff₀ hc).mp hpow
  have hfactor : t ^ A = t ^ (A - 1) * t := by
    simpa only [sub_add_cancel] using Real.rpow_add_one ht.ne' (A - 1)
  rw [hfactor]
  linarith [mul_le_mul_of_nonneg_right hcoeff ht.le]

lemma eventually_exp_le_div_log {A c ε : ℝ} (hA : 1 < A) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) ≤ ε / Real.log (N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hloglog.eventually (eventually_exponent_le hA hc (Real.log ε)),
    hlog.eventually_gt_atTop 0] with N hb hpos
  calc
    _ ≤ Real.exp (Real.log ε - Real.log (Real.log (N : ℝ))) := Real.exp_le_exp.mpr hb
    _ = _ := by rw [Real.exp_sub, Real.exp_log hε, Real.exp_log hpos]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R14.H2 := by
  intro h₁ h₂ k hk ε hε
  obtain ⟨A, c, hA, hc, hr⟩ := h₂ k hk
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp (hr.and (eventually_exp_le_div_log hA hc hε))
  refine ⟨P₀, ?_⟩
  intro p hp hlarge E hE
  obtain ⟨hrp, hexp⟩ := hP₀ p hlarge
  calc
    (E.card : ℝ) ≤ (Erdos142.r k p : ℝ) := by exact_mod_cast h₁ k p (by omega) hp.pos E hE
    _ ≤ _ := hrp
    _ ≤ (p : ℝ) * (ε / Real.log (p : ℝ)) := mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg p)
    _ = ε * ((p : ℝ) / Real.log (p : ℝ)) := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R14_H2_R1
