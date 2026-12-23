import OMAStatements.S_mo_365763

open MeasureTheory Set OMA.S_mo_365763
open scoped NNReal

namespace Mo365763

private lemma supNorm_nonneg {F : Type} [NormedAddCommGroup F] (f : ℝ → F) (S : Set ℝ) :
    0 ≤ supNorm f S := ENNReal.toReal_nonneg

/-- An `L^∞` function is bounded by its `L^∞` norm almost everywhere. -/
private lemma ae_bound {F : Type} [NormedAddCommGroup F] {f : ℝ → F} {S : Set ℝ}
    (hS : MeasurableSet S) (hf : eLpNorm f ⊤ (volume.restrict S) ≠ ⊤) :
    ∀ᵐ r, r ∈ S → ‖f r‖ ≤ supNorm f S := by
  rw [← ae_restrict_iff' hS]
  rw [eLpNorm_exponent_top] at hf
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict S)] with r hr
  have := (ENNReal.toReal_le_toReal enorm_ne_top hf).2 hr
  simpa [supNorm] using this

private lemma deriv_eq {d : ℕ} {L : ℝ≥0} {σ : V d → V d} {K : ℝ → V d →L[ℝ] V d}
    {b X : ℝ → V d} (h : Hyp d L σ K b X) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    derivWithin X (Icc 0 1) r = σ (K r (X r) + b r) :=
  (h.2.2.2 r hr).derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)

/-- `X` is continuous on `[0,1]`, hence its `L^∞([0,s])` norms are uniformly bounded. -/
private lemma X_bdd {d : ℕ} {L : ℝ≥0} {σ : V d → V d} {K : ℝ → V d →L[ℝ] V d}
    {b X : ℝ → V d} (h : Hyp d L σ K b X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      eLpNorm X ⊤ (volume.restrict (Icc 0 s)) ≤ ENNReal.ofReal C := by
  have hc : ContinuousOn X (Icc 0 1) := fun t ht => (h.2.2.2 t ht).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  rw [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_bound ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun r hr => ?_)
  exact (hC r ⟨hr.1, hr.2.trans hs.2⟩).trans (le_max_left _ _)

/-- The asker's chain of estimates, for a single `s`. -/
private lemma key {d : ℕ} {L : ℝ≥0} {σ : V d → V d} {K : ℝ → V d →L[ℝ] V d}
    {b X : ℝ → V d} (h : Hyp d L σ K b X) (h0 : σ 0 = 0) (x : V d) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖(∫ r in (0 : ℝ)..s, derivWithin X (Icc 0 1) r) + x‖
      ≤ L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1) + L * s * supNorm b (Icc 0 1)
        + ‖x‖ := by
  obtain ⟨C, -, hC⟩ := X_bdd h
  have hX := ae_bound (f := X) (measurableSet_Icc (a := (0 : ℝ)) (b := s))
    ((hC s hs).trans_lt ENNReal.ofReal_lt_top).ne
  have hK := ae_bound (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) h.2.1.eLpNorm_ne_top
  have hb := ae_bound (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) h.2.2.1.eLpNorm_ne_top
  have hint : ‖∫ r in (0 : ℝ)..s, derivWithin X (Icc 0 1) r‖
      ≤ L * (supNorm K (Icc 0 1) * supNorm X (Icc 0 s) + supNorm b (Icc 0 1)) * |s - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    filter_upwards [hX, hK, hb] with r h1 h2 h3 hr
    rw [uIoc_of_le hs.1] at hr
    have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hs.2⟩
    rw [deriv_eq h hr1]
    have hσ : ‖σ (K r (X r) + b r)‖ ≤ L * ‖K r (X r) + b r‖ := by
      simpa [h0, dist_eq_norm] using h.1.dist_le_mul (K r (X r) + b r) 0
    refine hσ.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      (((K r).le_opNorm _).trans (mul_le_mul (h2 hr1) (h1 ⟨hr.1.le, hr.2⟩) (norm_nonneg _)
        (supNorm_nonneg _ _))) (h3 hr1))) L.coe_nonneg)
  rw [sub_zero, abs_of_nonneg hs.1] at hint
  have e : L * (supNorm K (Icc 0 1) * supNorm X (Icc 0 s) + supNorm b (Icc 0 1)) * s
      = L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1) + L * s * supNorm b (Icc 0 1) := by
    ring
  linarith [norm_add_le (∫ r in (0 : ℝ)..s, derivWithin X (Icc 0 1) r) x]

end Mo365763

open Mo365763 in
theorem OMA.solution : type_of% @OMA.S_mo_365763.main := by
  refine ⟨fun d L σ K b X h h0 x t ht => ?_, fun L => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := X_bdd h
    have hne : (Icc (0 : ℝ) t).Nonempty := ⟨0, le_rfl, ht.1⟩
    have hkK := supNorm_nonneg K (Icc 0 1)
    have hkb := supNorm_nonneg b (Icc 0 1)
    -- `s ≤ 1`: this is where the factor `s` in front of `‖b‖` disappears.
    have hB : ∀ s ∈ Icc (0 : ℝ) t, L * s * supNorm b (Icc 0 1) ≤ L * supNorm b (Icc 0 1) :=
      fun s hs => mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right L.coe_nonneg (hs.2.trans ht.2)) hkb
    have hA : ∀ s ∈ Icc (0 : ℝ) t,
        L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1) ≤ L * C * supNorm K (Icc 0 1) :=
      fun s hs => mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_of_le_one_right L.coe_nonneg (hs.2.trans ht.2))
        (ENNReal.toReal_le_of_le_ofReal hC0 (hC s ⟨hs.1, hs.2.trans ht.2⟩))
        (supNorm_nonneg _ _) L.coe_nonneg) hkK
    have bddA : BddAbove ((fun s : ℝ => L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1))
        '' Icc 0 t) := ⟨_, by rintro _ ⟨s, hs, rfl⟩; exact hA s hs⟩
    have bddS : BddAbove ((fun s : ℝ => L * s * supNorm X (Icc 0 s) * supNorm K (Icc 0 1)
        + L * s * supNorm b (Icc 0 1)) '' Icc 0 t) :=
      ⟨_, by rintro _ ⟨s, hs, rfl⟩; exact add_le_add (hA s hs) (hB s hs)⟩
    unfold lhs rhsSharp rhsPaper
    constructor
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact (key h h0 x ⟨hs.1, hs.2.trans ht.2⟩).trans
        (add_le_add (le_csSup bddS (mem_image_of_mem _ hs)) le_rfl)
    · refine add_le_add (csSup_le (hne.image _) ?_) le_rfl
      rintro _ ⟨s, hs, rfl⟩
      exact add_le_add (le_csSup bddA (mem_image_of_mem _ hs)) (hB s hs)
  · -- Constant `σ = v` with `‖v‖ = 1`, `K = 0`, `b = 0`, `X(r) = r v`.
    let v : V 1 := EuclideanSpace.single 0 1
    have hv : ‖v‖ = 1 := by simp [v]
    have hyp : Hyp 1 L (fun _ => v) (fun _ => 0) (fun _ => 0) (fun r => r • v) :=
      ⟨(LipschitzWith.const v).weaken zero_le, memLp_top_const 0, memLp_top_const 0, fun t _ => by
        simpa using ((hasDerivAt_id t).smul_const v).hasDerivWithinAt⟩
    refine ⟨_, _, _, _, hyp, ?_⟩
    have hf : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(∫ r in (0 : ℝ)..s, derivWithin (fun r : ℝ => r • v) (Icc 0 1) r) + 0‖ = s :=
      fun s hs => by
        rw [intervalIntegral.integral_congr (g := fun _ => v) fun r hr => deriv_eq hyp
          ((uIcc_of_le hs.1 ▸ hr : r ∈ Icc (0 : ℝ) s) |> fun h => ⟨h.1, h.2.trans hs.2⟩)]
        simp [norm_smul, hv, abs_of_nonneg hs.1]
    have hl : lhs (fun r : ℝ => r • v) 0 1 = 1 := by
      rw [lhs, image_congr hf, image_id', csSup_Icc zero_le_one]
    have hr : rhsPaper L (fun _ => (0 : V 1 →L[ℝ] V 1)) (fun _ => 0) (fun r : ℝ => r • v) 0 1
        = 0 := by
      have z : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
      have hz : ∀ (F : Type) [NormedAddCommGroup F],
          supNorm (fun _ : ℝ => (0 : F)) (Icc 0 1) = 0 := fun F _ => by
        unfold supNorm
        rw [show (fun _ : ℝ => (0 : F)) = 0 from rfl, eLpNorm_zero, ENNReal.toReal_zero]
      simp [rhsPaper, hz, z.image_const]
    rw [hl, hr]; exact zero_lt_one
