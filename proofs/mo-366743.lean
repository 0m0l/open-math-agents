import OMAStatements.S_mo_366743
import Mathlib

open MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_366743.main := by
  intro G _ _ h μ _ S T hT
  have hle : ∀ f ∈ S, ∫⁻ y, edist (T y) f ∂(OMA.S_mo_366743.obs h μ f) ≤
      OMA.S_mo_366743.risk h μ S T := fun f hf =>
    le_iSup (fun f : S => ∫⁻ y, edist (T y) f.1 ∂(OMA.S_mo_366743.obs h μ f.1)) ⟨f, hf⟩
  refine ⟨fun f hf g hg ρ p q hp hq hpf hqg => ?_, fun ⟨v, hv0, hbv, hS⟩ => ?_⟩
  · have m1 : Measurable fun y => edist (T y) f := hT.edist measurable_const
    have m2 : Measurable fun y => edist (T y) g := hT.edist measurable_const
    have r1 := hle f hf
    have r2 := hle g hg
    rw [hpf, lintegral_withDensity_eq_lintegral_mul _ hp m1] at r1
    rw [hqg, lintegral_withDensity_eq_lintegral_mul _ hq m2] at r2
    calc edist f g * ∫⁻ y, min (p y) (q y) ∂ρ
        = ∫⁻ y, edist f g * min (p y) (q y) ∂ρ :=
          (lintegral_const_mul _ (hp.min hq)).symm
      _ ≤ ∫⁻ y, ((p * fun y => edist (T y) f) y + (q * fun y => edist (T y) g) y) ∂ρ := by
          apply lintegral_mono
          intro y
          simp only [Pi.mul_apply]
          calc edist f g * min (p y) (q y)
              ≤ (edist (T y) f + edist (T y) g) * min (p y) (q y) := by
                gcongr
                exact edist_triangle_left _ _ _
            _ = edist (T y) f * min (p y) (q y) + edist (T y) g * min (p y) (q y) := add_mul _ _ _
            _ ≤ p y * edist (T y) f + q y * edist (T y) g := by
                rw [mul_comm (edist (T y) f), mul_comm (edist (T y) g)]
                gcongr
                · exact min_le_left _ _
                · exact min_le_right _ _
      _ = (∫⁻ y, (p * fun y => edist (T y) f) y ∂ρ) +
            ∫⁻ y, (q * fun y => edist (T y) g) y ∂ρ :=
          lintegral_add_left (hp.mul m1) _
      _ ≤ OMA.S_mo_366743.risk h μ S T + OMA.S_mo_366743.risk h μ S T := add_le_add r1 r2
      _ = 2 * OMA.S_mo_366743.risk h μ S T := (two_mul _).symm
  · have h1 : ∀ p, ∑ q, v q * h (p - q) = 0 := fun p => by
      have := congrArg (fun w => w p) hbv
      simpa [OMA.S_mo_366743.blur] using this
    have hb : ∀ a : ℝ, OMA.S_mo_366743.blur h (a • v) = 0 := by
      intro a
      ext p
      simp [OMA.S_mo_366743.blur, mul_assoc, ← Finset.mul_sum, h1]
    have hobs : ∀ a : ℝ, OMA.S_mo_366743.obs h μ (a • v) = μ := by
      intro a
      simp [OMA.S_mo_366743.obs, hb]
    have key : ∀ a : ℝ, ENNReal.ofReal (2 * a * ‖v‖) ≤ 2 * OMA.S_mo_366743.risk h μ S T := by
      intro a
      have i1 := hle _ (hS a)
      have i2 := hle _ (hS (-a))
      rw [hobs] at i1 i2
      have m1 : Measurable fun y => edist (T y) (a • v) := hT.edist measurable_const
      have hc : ∫⁻ _y, edist (a • v) ((-a) • v) ∂μ ≤
          ∫⁻ y, (edist (T y) (a • v) + edist (T y) ((-a) • v)) ∂μ :=
        lintegral_mono (fun y => edist_triangle_left _ _ _)
      rw [lintegral_add_left m1, lintegral_const, measure_univ, mul_one] at hc
      have hd : ENNReal.ofReal (2 * a * ‖v‖) ≤ edist (a • v) ((-a) • v) := by
        rw [edist_dist, dist_eq_norm, ← sub_smul, norm_smul]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.norm_eq_abs]
        have : a - -a = 2 * a := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      calc ENNReal.ofReal (2 * a * ‖v‖) ≤ _ := hd
        _ ≤ _ := hc
        _ ≤ _ := add_le_add i1 i2
        _ = _ := (two_mul _).symm
    by_contra hne
    have hlt : OMA.S_mo_366743.risk h μ S T < ⊤ := lt_top_iff_ne_top.2 hne
    set R := OMA.S_mo_366743.risk h μ S T with hR
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have := key ((R.toReal + 1) / ‖v‖)
    have e : 2 * ((R.toReal + 1) / ‖v‖) * ‖v‖ = 2 * (R.toReal + 1) := by
      field_simp
    rw [e] at this
    have h2 : 2 * R = ENNReal.ofReal (2 * R.toReal) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hne]
      simp
    rw [h2, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    linarith
