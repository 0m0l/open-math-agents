import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1

-- Step ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2.R1
-- Credit: @eraZnus
-- H1 := (∀ {V : Type} (G : SimpleGraph V) (ω d : ℕ),     G.ecliqueNum = ω → G.emaxDegree = d → ω < d →     G.Colorable ((ω + d + 2) / 2)) →   (∀ {V : Type} (G : SimpleGraph V), G.ecliqueNum < G.emaxDegree →     2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2)

/-! If `Δ = ⊤` the right side is `⊤`. Otherwise `ω < Δ` makes both finite, say `ω = w` and
`Δ = d`; the hypothesis gives a `(w + d + 2) / 2`-colouring, so
`2 χ ≤ 2 ((w + d + 2) / 2) ≤ w + d + 2`. -/

theorem OMA.solution :
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1.H1 := by
  intro h V G hlt
  by_cases hΔ : G.emaxDegree = ⊤
  · rw [hΔ]
    simp
  · obtain ⟨w, hw⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 hΔ
    rw [← hw, ← hd] at hlt ⊢
    have hwd : w < d := by exact_mod_cast hlt
    have hχ := (h G w d hw.symm hd.symm hwd).chromaticNumber_le
    calc 2 * G.chromaticNumber ≤ 2 * (((w + d + 2) / 2 : ℕ) : ℕ∞) := by gcongr
      _ ≤ (w : ℕ∞) + (d : ℕ∞) + 2 := by
        have h2 : 2 * ((w + d + 2) / 2) ≤ w + d + 2 := by omega
        exact_mod_cast h2
