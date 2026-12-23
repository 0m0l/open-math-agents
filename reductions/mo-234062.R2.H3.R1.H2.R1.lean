import OMAReductions.R_mo_234062_R2_H3_R1

/-!
# mo-234062.R2.H3.R1.H2 (the Huber lemma) ⇐ R1 (a ≤ 49/100) | band A | band B | R2 (a ≥ 889/1000)

H2 of mo-234062.R2.H3.R1: for `m ≥ 30`, `a > 0` in the outer regime `208 ≤ 2025 a⁴ m³`, the outer profile
`g(t) = (√(1+a²) − √(a²+t²))(1 + a²/(2m(a²+t²)))`, every level `z ∈ (0, g(0)]` and every real `ξ`:
`∫₀¹ (1 − (m/(m+1)) t) h_z(g(t)) cos(ξt) dt ≥ 0`, `h_z(y) = y²/2` (`y ≤ z`), `z y − z²/2` (`y > z`).

Split (the same as wDH's Huber certificates): END 1 (`0 ≤ ξ ≤ 157/50 < π`, every `a > 0`) is PROVED in this file
(`F = (1 − βt) h_z(g)` is continuous, nonnegative and decreasing on `[0,1]` ⇒ `∫F cos ξt ≥ ∫F cos πt ≥ 0` by reflection);
negative `ξ` by evenness; for `ξ ≥ 157/50` the `a`-axis is split into
H1 `0 < a ≤ 49/100` (outer regime, wDH hubR1), H2 band A `49/100 ≤ a ≤ 31/50`, H3 band B `31/50 ≤ a ≤ 889/1000`
(wDG quadrature leaves, port of wDH10.7), H4 `a ≥ 889/1000` (wDH hubR2, `b = 1/a`). For `a ≥ 49/100` the outer-regime
condition is automatic and is not repeated. wDG run 13, 8 Dec 2026 (draft, scratch only).
-/

namespace OMA.R_mo_234062_R2_H3_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → a ≤ 49 / 100 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 49 / 100 ≤ a → a ≤ 31 / 50 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

def H3 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 31 / 50 ≤ a → a ≤ 889 / 1000 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

def H4 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 889 / 1000 ≤ a →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

/-- END 1, generic: `F` continuous, `≥ 0` and decreasing on `[0,1]`, `0 ≤ ξ ≤ 157/50 (< π)` ⇒ `∫₀¹ F cos ξt ≥ 0`
(`cos ξt ≥ cos πt` on `[0,1]`, then `∫₀¹ F cos πt = ∫₀^{1/2} (F t − F (1−t)) cos πt ≥ 0`; wDG run 8 `lemmaC_end1_proof`, generalised) -/
lemma end1_gen (F : ℝ → ℝ) (hc : Continuous F) (hF0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ F t)
    (hdec : ∀ s u : ℝ, 0 ≤ s → s ≤ u → u ≤ 1 → F u ≤ F s) (ξ : ℝ) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 157 / 50) :
    0 ≤ ∫ t in (0 : ℝ)..1, F t * Real.cos (ξ * t) := by
  have hpi : (157 / 50 : ℝ) < Real.pi := by have := Real.pi_gt_d2; norm_num at this ⊢; linarith
  have hξpi : ξ ≤ Real.pi := by linarith
  have hint : ∀ (c x y : ℝ), IntervalIntegrable (fun t => F t * Real.cos (c * t)) MeasureTheory.volume x y :=
    fun c x y => (hc.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable x y
  have step1 : ∫ t in (0 : ℝ)..1, F t * Real.cos (Real.pi * t) ≤ ∫ t in (0 : ℝ)..1, F t * Real.cos (ξ * t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hint _ _ _) (hint _ _ _)
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (hF0 t ht)
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg hξ0 ht.1
    · nlinarith [ht.2, Real.pi_pos]
    · nlinarith [ht.1]
  have hGc : Continuous (fun t => F t * Real.cos (Real.pi * t)) :=
    hc.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hsplit : ∫ t in (0 : ℝ)..1, F t * Real.cos (Real.pi * t) =
      (∫ t in (0 : ℝ)..(1 / 2), F t * Real.cos (Real.pi * t)) + ∫ t in (1 / 2 : ℝ)..1, F t * Real.cos (Real.pi * t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hGc.intervalIntegrable _ _) (hGc.intervalIntegrable _ _)).symm
  have hrefl : ∫ t in (1 / 2 : ℝ)..1, F t * Real.cos (Real.pi * t) =
      ∫ t in (0 : ℝ)..(1 / 2), F (1 - t) * Real.cos (Real.pi * (1 - t)) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => F t * Real.cos (Real.pi * t)) (1 : ℝ)]
    norm_num
  have hsum : (∫ t in (0 : ℝ)..(1 / 2), F t * Real.cos (Real.pi * t)) +
      ∫ t in (0 : ℝ)..(1 / 2), F (1 - t) * Real.cos (Real.pi * (1 - t)) =
      ∫ t in (0 : ℝ)..(1 / 2), (F t * Real.cos (Real.pi * t) + F (1 - t) * Real.cos (Real.pi * (1 - t))) :=
    (intervalIntegral.integral_add (hGc.intervalIntegrable _ _)
      ((hGc.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)).symm
  have step2 : 0 ≤ ∫ t in (0 : ℝ)..1, F t * Real.cos (Real.pi * t) := by
    rw [hsplit, hrefl, hsum]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    have hrw : F t * Real.cos (Real.pi * t) + F (1 - t) * Real.cos (Real.pi * (1 - t)) =
        (F t - F (1 - t)) * Real.cos (Real.pi * t) := by
      rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.cos_pi_sub]
      ring
    rw [hrw]
    apply mul_nonneg
    · have := hdec t (1 - t) ht.1 (by linarith [ht.2]) (by linarith [ht.1])
      linarith
    · apply Real.cos_nonneg_of_mem_Icc
      constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
  exact le_trans step2 step1

/-- END 1 for a Huber profile: `g` continuous, `≥ 0` and decreasing on `[0,1]`, `0 ≤ b ≤ 1`, `z > 0` -/
lemma end1_hub (g : ℝ → ℝ) (hgc : Continuous g) (hg0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t)
    (hgdec : ∀ s u : ℝ, 0 ≤ s → s ≤ u → u ≤ 1 → g u ≤ g s) (b z ξ : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hz : 0 < z)
    (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 157 / 50) :
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - b * t) * (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t) := by
  -- the Huber function: nonnegative and nondecreasing on `y ≥ 0`
  have hmono : ∀ y1 y2 : ℝ, 0 ≤ y1 → y1 ≤ y2 →
      (if y1 ≤ z then y1 ^ 2 / 2 else z * y1 - z ^ 2 / 2) ≤ (if y2 ≤ z then y2 ^ 2 / 2 else z * y2 - z ^ 2 / 2) := by
    intro y1 y2 h1 h12
    split_ifs with c1 c2 c2
    · nlinarith
    · nlinarith
    · linarith
    · nlinarith
  have hnn : ∀ y : ℝ, 0 ≤ y → 0 ≤ (if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2) := by
    intro y hy
    split_ifs with c
    · positivity
    · nlinarith
  have hcont : Continuous (fun t => (1 - b * t) * (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2)) := by
    have hrw : (fun t => (1 - b * t) * (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2)) =
        (fun t => (1 - b * t) * (g t ^ 2 / 2 - (max (g t - z) 0) ^ 2 / 2)) := by
      funext t
      split_ifs with c
      · rw [max_eq_right (by linarith)]; ring
      · rw [max_eq_left (by linarith)]; ring
    rw [hrw]
    fun_prop
  apply end1_gen (fun t => (1 - b * t) * (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2)) hcont _ _ ξ hξ0 hξ
  · intro t ht
    have hbt : 0 ≤ 1 - b * t := by nlinarith [ht.1, ht.2]
    exact mul_nonneg hbt (hnn _ (hg0 t ht))
  · intro s u hs hsu hu
    have hbu : 0 ≤ 1 - b * u := by nlinarith
    have hbsu : 1 - b * u ≤ 1 - b * s := by nlinarith
    have hgu := hg0 u ⟨by linarith, hu⟩
    have hgsu := hgdec s u hs hsu hu
    exact mul_le_mul hbsu (hmono _ _ hgu hgsu) (hnn _ hgu) (by linarith)

/-- the outer profile is continuous, `≥ 0` and decreasing on `[0,1]` -/
lemma gprof_facts (m : ℕ) (hm : 30 ≤ m) (a : ℝ) (ha : 0 < a) :
    Continuous (fun t : ℝ => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) *
      (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ∧
    ∀ s u : ℝ, 0 ≤ s → s ≤ u → u ≤ 1 →
      0 ≤ (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + u ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + u ^ 2))) ∧
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + u ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + u ^ 2))) ≤
        (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + s ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + s ^ 2))) := by
  have hmR : (0 : ℝ) < m := by
    have : (30 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hden : ∀ t : ℝ, 2 * (m : ℝ) * (a ^ 2 + t ^ 2) ≠ 0 := fun t => by positivity
  refine ⟨Continuous.mul (by fun_prop) (Continuous.add continuous_const (Continuous.div continuous_const (by fun_prop) hden)), ?_⟩
  intro s u hs hsu hu
  have hsq : s ^ 2 ≤ u ^ 2 := by nlinarith
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hU1 : Real.sqrt (a ^ 2 + s ^ 2) ≤ Real.sqrt (a ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hU2 : Real.sqrt (a ^ 2 + u ^ 2) ≤ Real.sqrt (1 + a ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hUu : 0 ≤ Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + u ^ 2) := by linarith
  have hUle : Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + u ^ 2) ≤ Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + s ^ 2) := by
    linarith
  have hs0 : 0 < a ^ 2 + s ^ 2 := by positivity
  have hVle : a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + u ^ 2)) ≤ a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + s ^ 2)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hVu : 0 ≤ 1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + u ^ 2)) := by positivity
  refine ⟨mul_nonneg hUu hVu, ?_⟩
  exact mul_le_mul hUle (by linarith) hVu (by linarith)

/-- END 1 for the Huber inequality of `mo-234062.R2.H3.R1.H2`: `0 ≤ ξ ≤ 157/50`, every `a > 0`, every level `z > 0` -/
theorem huber_end1 (m : ℕ) (hm : 30 ≤ m) (a : ℝ) (ha : 0 < a) (z : ℝ) (hz : 0 < z) (ξ : ℝ) (hξ0 : 0 ≤ ξ)
    (hξ : ξ ≤ 157 / 50) :
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      (if (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))) ≤ z
        then ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2 / 2
        else z * ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))))
          - z ^ 2 / 2) * Real.cos (ξ * t) := by
  obtain ⟨hc, hfacts⟩ := gprof_facts m hm a ha
  have hmR : (0 : ℝ) < m := by
    have : (30 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hb0 : 0 ≤ (m : ℝ) / ((m : ℝ) + 1) := by positivity
  have hb1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  exact end1_hub (fun t => (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) *
      (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) hc
    (fun t ht => (hfacts t t ht.1 le_rfl ht.2).1) (fun s u hs hsu hu => (hfacts s u hs hsu hu).2)
    _ z ξ hb0 hb1 hz hξ0 hξ

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_234062_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4 m hm a ha hL g z hz hzg ξ
  have key : ∀ x : ℝ, 0 ≤ x → 0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (x * t) := by
    intro x hx
    rcases le_or_gt x (157 / 50) with hx1 | hx1
    · exact huber_end1 m hm a ha z hz x hx hx1
    · rcases le_or_gt a (49 / 100) with ha1 | ha1
      · exact h1 m hm a ha ha1 hL z hz hzg x hx1.le
      · rcases le_or_gt a (31 / 50) with ha2 | ha2
        · exact h2 m hm a ha1.le ha2 z hz hzg x hx1.le
        · rcases le_or_gt a (889 / 1000) with ha3 | ha3
          · exact h3 m hm a ha2.le ha3 z hz hzg x hx1.le
          · exact h4 m hm a ha3.le z hz hzg x hx1.le
  rcases le_or_gt 0 ξ with hξ | hξ
  · exact key ξ hξ
  · have h := key (-ξ) (by linarith)
    simp only [neg_mul, Real.cos_neg] at h
    exact h

end OMA.R_mo_234062_R2_H3_R1_H2_R1
