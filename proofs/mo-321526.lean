import OMAStatements.S_mo_321526

open Set intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_321526.main := by
  intro a b p _ hab hp u u' hderiv hcont hua hub
  have hab_le : a ≤ b := hab.le
  have hL : 0 < b - a := sub_pos.mpr hab
  have hp1 : 0 < p + 1 := by linarith
  have hcont_abs : ContinuousOn (fun s => |u' s|) (Icc a b) := hcont.abs
  have hcont_sq : ContinuousOn (fun s => |u' s| ^ 2) (Icc a b) := hcont_abs.pow 2
  have hu_cont : ContinuousOn u (Icc a b) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  have hint_u' : IntervalIntegrable u' MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab_le
  have hint_abs : IntervalIntegrable (fun s => |u' s|) MeasureTheory.volume a b :=
    hcont_abs.intervalIntegrable_of_Icc hab_le
  have hint_sq : IntervalIntegrable (fun s => |u' s| ^ 2) MeasureTheory.volume a b :=
    hcont_sq.intervalIntegrable_of_Icc hab_le
  set I : ℝ := ∫ s in a..b, |u' s|
  set J : ℝ := ∫ s in a..b, |u' s| ^ 2
  have hJ_nonneg : 0 ≤ J :=
    integral_nonneg hab_le (fun s _ => sq_nonneg |u' s|)
  have hI_nonneg : 0 ≤ I :=
    integral_nonneg hab_le (fun s _ => abs_nonneg (u' s))
  -- Cauchy-Schwarz: I^2 ≤ (b - a) * J
  have hCS : I ^ 2 ≤ (b - a) * J := by
    set c : ℝ := I / (b - a)
    have hnonneg : 0 ≤ ∫ s in a..b, (|u' s| - c) ^ 2 :=
      integral_nonneg hab_le (fun s _ => sq_nonneg _)
    have hexpand :
        (∫ s in a..b, (|u' s| - c) ^ 2) =
          J - 2 * c * I + c ^ 2 * (b - a) := by
      have h1 : ∀ s, (|u' s| - c) ^ 2 = |u' s| ^ 2 - 2 * c * |u' s| + c ^ 2 := by
        intro s; ring
      simp_rw [h1]
      have h_sub : IntervalIntegrable (fun s => |u' s| ^ 2 - 2 * c * |u' s|)
          MeasureTheory.volume a b :=
        hint_sq.sub (hint_abs.const_mul (2 * c))
      rw [integral_add h_sub intervalIntegrable_const,
          integral_sub hint_sq (hint_abs.const_mul (2 * c)),
          integral_const_mul, integral_const, smul_eq_mul]
      ring
    rw [hexpand] at hnonneg
    have hcalc : J - 2 * c * I + c ^ 2 * (b - a) = J - I ^ 2 / (b - a) := by
      simp only [c]
      field_simp
      ring
    rw [hcalc] at hnonneg
    have hdiv : I ^ 2 / (b - a) ≤ J := by linarith
    have hmul : I ^ 2 ≤ J * (b - a) := (div_le_iff₀ hL).mp hdiv
    linarith
  have hI_bound : I ≤ Real.sqrt (b - a) * Real.sqrt J := by
    rw [← Real.sqrt_mul hL.le]
    exact Real.le_sqrt_of_sq_le hCS
  -- Pointwise bound on |u t| for t ∈ [a, b]
  have hu_bound : ∀ t ∈ Icc a b, |u t| ≤ (Real.sqrt (b - a) / 2) * Real.sqrt J := by
    intro t ht
    have hat : a ≤ t := ht.1
    have htb : t ≤ b := ht.2
    have h1 : |u t| ≤ ∫ s in a..t, |u' s| := by
      have hftc : ∫ s in a..t, u' s = u t - u a := by
        apply integral_eq_sub_of_hasDerivAt
        · intro x hx
          rw [uIcc_of_le hat] at hx
          exact hderiv x ⟨hx.1, hx.2.trans htb⟩
        · exact (hcont.mono (fun x hx => ⟨hx.1, hx.2.trans htb⟩)).intervalIntegrable_of_Icc hat
      rw [hua, sub_zero] at hftc
      rw [← hftc]
      exact abs_integral_le_integral_abs hat
    have h2 : |u t| ≤ ∫ s in t..b, |u' s| := by
      have hftc : ∫ s in t..b, u' s = u b - u t := by
        apply integral_eq_sub_of_hasDerivAt
        · intro x hx
          rw [uIcc_of_le htb] at hx
          exact hderiv x ⟨hat.trans hx.1, hx.2⟩
        · exact (hcont.mono (fun x hx => ⟨hat.trans hx.1, hx.2⟩)).intervalIntegrable_of_Icc htb
      rw [hub, zero_sub] at hftc
      have habs : |u t| = |∫ s in t..b, u' s| := by
        rw [hftc, abs_neg]
      rw [habs]
      exact abs_integral_le_integral_abs htb
    have hsum : (∫ s in a..t, |u' s|) + (∫ s in t..b, |u' s|) = I := by
      exact integral_add_adjacent_intervals
        ((hcont_abs.mono (fun x hx => ⟨hx.1, hx.2.trans htb⟩)).intervalIntegrable_of_Icc hat)
        ((hcont_abs.mono (fun x hx => ⟨hat.trans hx.1, hx.2⟩)).intervalIntegrable_of_Icc htb)
    linarith
  -- Raise pointwise bound to power p + 1 and integrate
  have hbound_nonneg : 0 ≤ (Real.sqrt (b - a) / 2) * Real.sqrt J := by positivity
  have hrhs_eq :
      ((Real.sqrt (b - a) / 2) * Real.sqrt J) ^ (p + 1) =
        (Real.sqrt (b - a) / 2) ^ (p + 1) * J ^ ((p + 1) / 2) := by
    rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg J)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hJ_nonneg]
    congr 1
    ring
  have hint_lhs : IntervalIntegrable (fun t => |u t| ^ (p + 1)) MeasureTheory.volume a b := by
    have hcont_pow : ContinuousOn (fun t => |u t| ^ (p + 1)) (Icc a b) :=
      hu_cont.abs.rpow_const (fun _ _ => Or.inr hp1.le)
    exact hcont_pow.intervalIntegrable_of_Icc hab_le
  have hstep :
      ∫ t in a..b, |u t| ^ (p + 1) ≤
        ∫ _ in a..b, ((Real.sqrt (b - a) / 2) ^ (p + 1) * J ^ ((p + 1) / 2)) := by
    apply integral_mono_on hab_le hint_lhs intervalIntegrable_const
    intro t ht
    rw [← hrhs_eq]
    exact Real.rpow_le_rpow (abs_nonneg (u t)) (hu_bound t ht) hp1.le
  rw [integral_const, smul_eq_mul] at hstep
  linarith
