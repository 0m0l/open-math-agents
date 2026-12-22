import OMAStatements.S_mo_446152
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_446152.main := by
  classical
  intro α _ μ t ht f hf
  unfold OMA.S_mo_446152.K
  apply le_antisymm
  · refine le_iInf fun M => ?_
    by_cases hM : M = ⊤
    · subst M
      simp [ht.ne']
    let m : ℝ := M.toReal
    let g : α → ℝ := fun x => max (-m) (min m (f x))
    have hm : 0 ≤ m := ENNReal.toReal_nonneg
    have hMm : ENNReal.ofReal m = M := by
      simpa [m] using ENNReal.ofReal_toReal hM
    have hc : Continuous (fun y : ℝ => max (-m) (min m y)) := by
      fun_prop
    have hg := hc.measurable.comp_aemeasurable hf
    refine iInf_le_of_le ⟨g, hg⟩ ?_
    have hW : OMA.S_mo_446152.weakL1Norm μ (f - g) ≤
        ⨆ s : ENNReal, ⨆ (_ : 0 < s),
          s * OMA.S_mo_446152.distribution μ f (s + M) := by
      refine iSup_le fun s => ?_
      refine iSup_le fun hs => ?_
      have h_point (x : α)
          (hx : s < ENNReal.ofReal |f x - g x|) :
          s + M < ENNReal.ofReal |f x| := by
        by_cases hfx : |f x| ≤ m
        · have hb := abs_le.mp hfx
          have hgx : g x = f x := by
            dsimp [g]
            rw [min_eq_right hb.2, max_eq_right hb.1]
          rw [hgx, sub_self, abs_zero, ENNReal.ofReal_zero] at hx
          exact (not_lt_of_ge (show 0 ≤ s from bot_le) hx).elim
        · have hlt : m < |f x| := lt_of_not_ge hfx
          by_cases hf0 : 0 ≤ f x
          · have habs : |f x| = f x := abs_of_nonneg hf0
            rw [habs] at hlt
            have hgx : g x = m := by
              dsimp [g]
              rw [min_eq_left hlt.le, max_eq_right (neg_le_self hm)]
            have hres : |f x - m| = f x - m :=
              abs_of_nonneg (sub_nonneg.mpr hlt.le)
            rw [hgx, hres] at hx
            have hsum : ENNReal.ofReal (f x - m) + ENNReal.ofReal m =
                ENNReal.ofReal |f x| := by
              rw [← ENNReal.ofReal_add (sub_nonneg.mpr hlt.le) hm]
              apply congrArg ENNReal.ofReal
              rw [habs]
              ring
            calc
              s + M = s + ENNReal.ofReal m := by rw [hMm]
              _ < ENNReal.ofReal (f x - m) + ENNReal.ofReal m :=
                ENNReal.add_lt_add_right (by simp) hx
              _ = ENNReal.ofReal |f x| := hsum
          · have hfneg : f x < 0 := lt_of_not_ge hf0
            have habs : |f x| = -f x := abs_of_neg hfneg
            rw [habs] at hlt
            have hgx : g x = -m := by
              dsimp [g]
              rw [min_eq_right (show f x ≤ m by linarith),
                max_eq_left (show f x ≤ -m by linarith)]
            have hres : |f x - -m| = -f x - m := by
              rw [show f x - -m = f x + m by ring]
              rw [abs_of_neg (show f x + m < 0 by linarith)]
              ring
            rw [hgx, hres] at hx
            have hres_nonneg : 0 ≤ -f x - m := by linarith
            have hsum : ENNReal.ofReal (-f x - m) + ENNReal.ofReal m =
                ENNReal.ofReal |f x| := by
              rw [← ENNReal.ofReal_add hres_nonneg hm]
              apply congrArg ENNReal.ofReal
              rw [habs]
              ring
            calc
              s + M = s + ENNReal.ofReal m := by rw [hMm]
              _ < ENNReal.ofReal (-f x - m) + ENNReal.ofReal m :=
                ENNReal.add_lt_add_right (by simp) hx
              _ = ENNReal.ofReal |f x| := hsum
      have hdist : OMA.S_mo_446152.distribution μ (f - g) s ≤
          OMA.S_mo_446152.distribution μ f (s + M) := by
        apply MeasureTheory.measure_mono
        intro x hx
        exact h_point x hx
      calc
        s * OMA.S_mo_446152.distribution μ (f - g) s ≤
            s * OMA.S_mo_446152.distribution μ f (s + M) := by
          gcongr
        _ ≤ ⨆ r : ENNReal, ⨆ (_ : 0 < r),
            r * OMA.S_mo_446152.distribution μ f (r + M) :=
          le_iSup_of_le s (le_iSup_of_le hs (le_refl _))
    have hgb (x : α) : |g x| ≤ m := by
      apply abs_le.mpr
      constructor
      · exact le_max_left _ _
      · exact max_le (neg_le_self hm) (min_le_left _ _)
    have hg_norm : MeasureTheory.eLpNorm g ⊤ μ ≤ M := by
      rw [MeasureTheory.eLpNorm_exponent_top]
      calc
        MeasureTheory.eLpNormEssSup g μ ≤ ENNReal.ofReal m := by
          apply MeasureTheory.eLpNormEssSup_le_of_ae_bound
          exact Filter.Eventually.of_forall fun x => by
            simpa only [Real.norm_eq_abs] using hgb x
        _ = M := hMm
    calc
      OMA.S_mo_446152.weakL1Norm μ (f - g) + t * MeasureTheory.eLpNorm g ⊤ μ ≤
          (⨆ s : ENNReal, ⨆ (_ : 0 < s),
            s * OMA.S_mo_446152.distribution μ f (s + M)) + t * M :=
        add_le_add hW (by gcongr)
      _ = t * M + ⨆ s : ENNReal, ⨆ (_ : 0 < s),
          s * OMA.S_mo_446152.distribution μ f (s + M) := add_comm _ _
  · refine le_iInf fun g => ?_
    by_cases hM : MeasureTheory.eLpNorm g.1 ⊤ μ = ⊤
    · simp [hM, ht.ne']
    let M : ENNReal := MeasureTheory.eLpNorm g.1 ⊤ μ
    have hnn : ∀ᵐ x ∂μ, (‖g.1 x‖₊ : ENNReal) ≤ M := by
      change ∀ᵐ x ∂μ, (‖g.1 x‖₊ : ENNReal) ≤ MeasureTheory.eLpNorm g.1 ⊤ μ
      rw [MeasureTheory.eLpNorm_exponent_top]
      exact MeasureTheory.ae_le_eLpNormEssSup
    have hreal : ∀ᵐ x ∂μ, |g.1 x| ≤ M.toReal := hnn.mono fun x hx => by
      have hxr := ENNReal.toReal_mono hM hx
      simpa only [ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs] using hxr
    have hdist (s : ENNReal) :
        OMA.S_mo_446152.distribution μ f (s + M) ≤
          OMA.S_mo_446152.distribution μ (f - g.1) s := by
      apply MeasureTheory.measure_mono_ae
      filter_upwards [hreal] with x hx
      intro hxf
      change s + M < ENNReal.ofReal |f x| at hxf
      change s < ENNReal.ofReal |f x - g.1 x|
      have htri : |f x| ≤ |f x - g.1 x| + M.toReal := by
        calc
          |f x| = |(f x - g.1 x) + g.1 x| := by
            congr 1
            ring
          _ ≤ |f x - g.1 x| + |g.1 x| := abs_add_le _ _
          _ ≤ |f x - g.1 x| + M.toReal := add_le_add (le_refl _) hx
      have henn : ENNReal.ofReal |f x| ≤
          ENNReal.ofReal |f x - g.1 x| + M := by
        calc
          ENNReal.ofReal |f x| ≤
              ENNReal.ofReal (|f x - g.1 x| + M.toReal) :=
            ENNReal.ofReal_le_ofReal htri
          _ = ENNReal.ofReal |f x - g.1 x| + ENNReal.ofReal M.toReal :=
            ENNReal.ofReal_add (abs_nonneg _) ENNReal.toReal_nonneg
          _ = ENNReal.ofReal |f x - g.1 x| + M := by
            rw [ENNReal.ofReal_toReal hM]
      exact (ENNReal.add_lt_add_iff_right hM).mp (hxf.trans_le henn)
    have hsup : (⨆ s : ENNReal, ⨆ (_ : 0 < s),
        s * OMA.S_mo_446152.distribution μ f (s + M)) ≤
        OMA.S_mo_446152.weakL1Norm μ (f - g.1) := by
      refine iSup_le fun s => ?_
      refine iSup_le fun hs => ?_
      calc
        s * OMA.S_mo_446152.distribution μ f (s + M) ≤
            s * OMA.S_mo_446152.distribution μ (f - g.1) s := by
          gcongr
          exact hdist s
        _ ≤ OMA.S_mo_446152.weakL1Norm μ (f - g.1) :=
          le_iSup_of_le s (le_iSup_of_le hs (le_refl _))
    refine iInf_le_of_le M ?_
    calc
      t * M + (⨆ s : ENNReal, ⨆ (_ : 0 < s),
          s * OMA.S_mo_446152.distribution μ f (s + M)) ≤
          t * M + OMA.S_mo_446152.weakL1Norm μ (f - g.1) :=
        add_le_add (le_refl _) hsup
      _ = OMA.S_mo_446152.weakL1Norm μ (f - g.1) + t * M := add_comm _ _
