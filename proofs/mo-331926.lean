import OMAStatements.S_mo_331926

open MeasureTheory Filter Topology
open OMA.S_mo_331926

namespace OMA.P_mo_331926

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Measurable and volume-preserving equivalence between `ℝ² = EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
private noncomputable def toProd : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

private noncomputable def fromProd (p : ℝ × ℝ) : E2 :=
  toProd.symm p

private lemma toProd_apply (x : E2) : toProd x = (x 0, x 1) := rfl

private lemma fromProd_apply_zero (a b : ℝ) : fromProd (a, b) 0 = a := by
  simp [fromProd, toProd, MeasurableEquiv.finTwoArrow]

private lemma fromProd_apply_one (a b : ℝ) : fromProd (a, b) 1 = b := by
  simp [fromProd, toProd, MeasurableEquiv.finTwoArrow]

private lemma fromProd_eq_linComb (p : ℝ × ℝ) :
    fromProd p =
      p.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      p.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  rcases p with ⟨a, b⟩
  ext i
  fin_cases i
  · simp [fromProd_apply_zero]
  · simp [fromProd_apply_one]

private lemma continuous_fromProd : Continuous fromProd := by
  have hL : fromProd = fun p : ℝ × ℝ =>
      p.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      p.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := funext fromProd_eq_linComb
  rw [hL]; fun_prop

private lemma continuous_toProd : Continuous toProd := by
  have h : (toProd : E2 → ℝ × ℝ) = fun x => (x 0, x 1) := funext toProd_apply
  rw [h]
  exact ((EuclideanSpace.proj 0).continuous).prodMk ((EuclideanSpace.proj 1).continuous)

private lemma measurePreserving_toProd : MeasurePreserving toProd volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (PiLp.volume_preserving_ofLp (Fin 2))

private lemma measurePreserving_fromProd : MeasurePreserving fromProd volume volume :=
  measurePreserving_toProd.symm

private lemma integral_E2_eq_prod (F : E2 → ℝ) :
    (∫ x : E2, F x) = ∫ p : ℝ × ℝ, F (fromProd p) :=
  (measurePreserving_fromProd.integral_comp' (f := toProd.symm) (g := F)).symm

private lemma hasDerivAt_fromProd_fst (b t : ℝ) :
    HasDerivAt (fun s => fromProd (s, b)) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
  have hL : (fun s : ℝ => fromProd (s, b)) =
      fun s => s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
               b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext fun s => fromProd_eq_linComb (s, b)
  rw [hL]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
    (b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private lemma hasDerivAt_fromProd_snd (a t : ℝ) :
    HasDerivAt (fun s => fromProd (a, s)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
  have hL : (fun s : ℝ => fromProd (a, s)) =
      fun s => a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
               s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext fun s => fromProd_eq_linComb (a, s)
  rw [hL]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
    (a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

/-- Divergence of `φ : E2 → E2`. -/
private noncomputable def divE2 (φ : E2 → E2) (x : E2) : ℝ :=
  ∑ k : Fin 2, fderiv ℝ (fun y => φ y k) x (EuclideanSpace.single k 1)

private lemma contDiff_coord {φ : E2 → E2} (hφ : ContDiff ℝ 1 φ) (k : Fin 2) :
    ContDiff ℝ 1 (fun y : E2 => φ y k) := by
  simpa [Function.comp_def] using (EuclideanSpace.proj k).contDiff.comp hφ

private lemma divE2_continuous {φ : E2 → E2} (hφ : ContDiff ℝ 1 φ) : Continuous (divE2 φ) := by
  unfold divE2
  refine continuous_finsetSum _ fun k _ => ?_
  exact ((contDiff_coord hφ k).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma hasCompactSupport_divE2 {φ : E2 → E2} (hsupp : HasCompactSupport φ) :
    HasCompactSupport (divE2 φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp ?_
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  apply hx
  have hev0 : φ =ᶠ[nhds x] fun _ => (0 : E2) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hderiv0 : ∀ k : Fin 2, fderiv ℝ (fun y : E2 => φ y k) x = 0 := by
    intro k
    have hevk : (fun y : E2 => φ y k) =ᶠ[nhds x] fun _ : E2 => (0 : ℝ) :=
      hev0.mono fun y hy => by simp [hy]
    rw [hevk.fderiv_eq]; simp
  simp [divE2, hderiv0]

private lemma divE2_bounded {φ : E2 → E2} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E2, |divE2 φ x| ≤ M := by
  have hcont : Continuous (fun x : E2 => |divE2 φ x|) := continuous_abs.comp (divE2_continuous hφ)
  have htsupp : IsCompact (tsupport (divE2 φ)) := hasCompactSupport_divE2 hsupp
  by_cases hne : (tsupport (divE2 φ)).Nonempty
  · obtain ⟨x₀, _, hx₀⟩ := htsupp.exists_isMaxOn hne hcont.continuousOn
    refine ⟨|divE2 φ x₀|, abs_nonneg _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport (divE2 φ)
    · exact hx₀ hx
    · have hz : divE2 φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hz, abs_zero]
      exact abs_nonneg _
  · refine ⟨0, le_rfl, fun x => ?_⟩
    have hx : x ∉ tsupport (divE2 φ) := fun h => hne ⟨x, h⟩
    have hz : divE2 φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hz, abs_zero]

private lemma abs_coord_le_norm (v : E2) (k : Fin 2) : |v k| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k

/-- Core 1D-FTC + Fubini bound: for any rectangle `[a,b] × [c,d]` with `a ≤ b, c ≤ d`
and any `C¹` compactly supported `φ` with `‖φ‖ ≤ 1`,
`|∫ x ∈ R, div φ x| ≤ 2*(d - c) + 2*(b - a)`. -/
private lemma abs_integral_rect_div_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {φ : E2 → E2} (hφ : ContDiff ℝ 1 φ) (hnorm : ∀ x, ‖φ x‖ ≤ 1) :
    |∫ x : E2,
      (Set.indicator {x : E2 | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d} (fun _ => (1 : ℝ)) x) *
      divE2 φ x| ≤ 2 * (d - c) + 2 * (b - a) := by
  let R : Set E2 := {x : E2 | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d}
  let S : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc c d
  have hprod : (∫ x : E2, R.indicator (fun _ => (1 : ℝ)) x * divE2 φ x) =
      ∫ p : ℝ × ℝ, S.indicator (fun q => divE2 φ (fromProd q)) p := by
    rw [integral_E2_eq_prod]
    congr 1; ext ⟨u, v⟩
    by_cases h : (u, v) ∈ S
    · have hR : fromProd (u, v) ∈ R := by
        exact ⟨by rw [fromProd_apply_zero]; exact h.1, by rw [fromProd_apply_one]; exact h.2⟩
      rw [Set.indicator_of_mem hR, one_mul, Set.indicator_of_mem h]
    · have hR : fromProd (u, v) ∉ R := fun h' => h ⟨by simpa [fromProd_apply_zero] using h'.1,
        by simpa [fromProd_apply_one] using h'.2⟩
      rw [Set.indicator_of_notMem hR, zero_mul, Set.indicator_of_notMem h]
  rw [hprod]
  let g0 : ℝ × ℝ → ℝ := fun p => fderiv ℝ (fun y => φ y 0) (fromProd p) (EuclideanSpace.single 0 1)
  let g1 : ℝ × ℝ → ℝ := fun p => fderiv ℝ (fun y => φ y 1) (fromProd p) (EuclideanSpace.single 1 1)
  have hdiv : ∀ p, divE2 φ (fromProd p) = g0 p + g1 p := fun p => by
    simp [divE2, Fin.sum_univ_two, g0, g1]
  have hg0_cont : Continuous g0 :=
    (((contDiff_coord hφ 0).continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      continuous_fromProd
  have hg1_cont : Continuous g1 :=
    (((contDiff_coord hφ 1).continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      continuous_fromProd
  have hrect_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hrect_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hg0_int : Integrable (S.indicator g0) volume :=
    (hg0_cont.continuousOn.integrableOn_compact hrect_compact).integrable_indicator hrect_meas
  have hg1_int : Integrable (S.indicator g1) volume :=
    (hg1_cont.continuousOn.integrableOn_compact hrect_compact).integrable_indicator hrect_meas
  have hsplit : (∫ p : ℝ × ℝ, S.indicator (fun q => divE2 φ (fromProd q)) p) =
      (∫ p : ℝ × ℝ, S.indicator g0 p) + (∫ p : ℝ × ℝ, S.indicator g1 p) := by
    rw [← integral_add hg0_int hg1_int]
    congr 1; ext p
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hp, hdiv]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, add_zero]
  rw [hsplit]
  have hbound0 : |∫ p : ℝ × ℝ, S.indicator g0 p| ≤ 2 * (d - c) := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
    have hinner : ∀ v : ℝ, (∫ u : ℝ, S.indicator g0 (u, v)) =
        (Set.Icc c d).indicator (fun v => φ (fromProd (b, v)) 0 - φ (fromProd (a, v)) 0) v := by
      intro v
      by_cases hv : v ∈ Set.Icc c d
      · rw [Set.indicator_of_mem hv]
        have heq : (fun u => S.indicator g0 (u, v)) = (Set.Icc a b).indicator (fun u => g0 (u, v)) := by
          ext u
          by_cases hu : u ∈ Set.Icc a b
          · rw [Set.indicator_of_mem (show (u, v) ∈ S from ⟨hu, hv⟩), Set.indicator_of_mem hu]
          · rw [Set.indicator_of_notMem (fun h => hu h.1), Set.indicator_of_notMem hu]
        rw [heq, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hab]
        have hderiv : ∀ u ∈ Set.uIcc a b,
            HasDerivAt (fun s => φ (fromProd (s, v)) 0) (g0 (u, v)) u := by
          intro u _
          have hf : HasFDerivAt (fun y : E2 => φ y 0)
              (fderiv ℝ (fun y : E2 => φ y 0) (fromProd (u, v))) (fromProd (u, v)) :=
            ((contDiff_coord hφ 0).differentiable one_ne_zero (fromProd (u, v))).hasFDerivAt
          exact hf.comp_hasDerivAt u (hasDerivAt_fromProd_fst v u)
        have hint : IntervalIntegrable (fun u => g0 (u, v)) volume a b :=
          (hg0_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      · rw [Set.indicator_of_notMem hv]
        have heq : (fun u => S.indicator g0 (u, v)) = fun _ => 0 := by
          ext u; exact Set.indicator_of_notMem (fun h => hv h.2) _
        rw [heq, integral_zero]
    simp_rw [hinner]
    rw [integral_indicator measurableSet_Icc]
    have hcont_f : Continuous (fun v : ℝ => φ (fromProd (b, v)) 0 - φ (fromProd (a, v)) 0) :=
      ((contDiff_coord hφ 0).continuous.comp (continuous_fromProd.comp (continuous_const.prodMk continuous_id))).sub
        ((contDiff_coord hφ 0).continuous.comp (continuous_fromProd.comp (continuous_const.prodMk continuous_id)))
    have hint_abs : IntegrableOn (fun v : ℝ => |φ (fromProd (b, v)) 0 - φ (fromProd (a, v)) 0|)
        (Set.Icc c d) volume :=
      (continuous_abs.comp hcont_f).continuousOn.integrableOn_compact isCompact_Icc
    have hint_const : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Set.Icc c d) volume :=
      continuousOn_const.integrableOn_compact isCompact_Icc
    calc |∫ v in Set.Icc c d, (φ (fromProd (b, v)) 0 - φ (fromProd (a, v)) 0)|
        ≤ ∫ v in Set.Icc c d, |φ (fromProd (b, v)) 0 - φ (fromProd (a, v)) 0| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Set.Icc c d, (2 : ℝ) := by
          apply setIntegral_mono_on hint_abs hint_const measurableSet_Icc
          intro v _
          have h1 := abs_coord_le_norm (φ (fromProd (b, v))) 0
          have h2 := abs_coord_le_norm (φ (fromProd (a, v))) 0
          have h3 := hnorm (fromProd (b, v))
          have h4 := hnorm (fromProd (a, v))
          calc |φ (fromProd (b, v)) 0 - φ (fromProd (a, v)) 0|
              ≤ |φ (fromProd (b, v)) 0| + |φ (fromProd (a, v)) 0| := abs_sub _ _
            _ ≤ 1 + 1 := by linarith
            _ = 2 := by norm_num
      _ = 2 * (d - c) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith)]
          ring
  have hbound1 : |∫ p : ℝ × ℝ, S.indicator g1 p| ≤ 2 * (b - a) := by
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    have hinner : ∀ u : ℝ, (∫ v : ℝ, S.indicator g1 (u, v)) =
        (Set.Icc a b).indicator (fun u => φ (fromProd (u, d)) 1 - φ (fromProd (u, c)) 1) u := by
      intro u
      by_cases hu : u ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hu]
        have heq : (fun v => S.indicator g1 (u, v)) = (Set.Icc c d).indicator (fun v => g1 (u, v)) := by
          ext v
          by_cases hv : v ∈ Set.Icc c d
          · rw [Set.indicator_of_mem (show (u, v) ∈ S from ⟨hu, hv⟩), Set.indicator_of_mem hv]
          · rw [Set.indicator_of_notMem (fun h => hv h.2), Set.indicator_of_notMem hv]
        rw [heq, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hcd]
        have hderiv : ∀ v ∈ Set.uIcc c d,
            HasDerivAt (fun s => φ (fromProd (u, s)) 1) (g1 (u, v)) v := by
          intro v _
          have hf : HasFDerivAt (fun y : E2 => φ y 1)
              (fderiv ℝ (fun y : E2 => φ y 1) (fromProd (u, v))) (fromProd (u, v)) :=
            ((contDiff_coord hφ 1).differentiable one_ne_zero (fromProd (u, v))).hasFDerivAt
          exact hf.comp_hasDerivAt v (hasDerivAt_fromProd_snd u v)
        have hint : IntervalIntegrable (fun v => g1 (u, v)) volume c d :=
          (hg1_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      · rw [Set.indicator_of_notMem hu]
        have heq : (fun v => S.indicator g1 (u, v)) = fun _ => 0 := by
          ext v; exact Set.indicator_of_notMem (fun h => hu h.1) _
        rw [heq, integral_zero]
    simp_rw [hinner]
    rw [integral_indicator measurableSet_Icc]
    have hcont_f : Continuous (fun u : ℝ => φ (fromProd (u, d)) 1 - φ (fromProd (u, c)) 1) :=
      ((contDiff_coord hφ 1).continuous.comp (continuous_fromProd.comp (continuous_id.prodMk continuous_const))).sub
        ((contDiff_coord hφ 1).continuous.comp (continuous_fromProd.comp (continuous_id.prodMk continuous_const)))
    have hint_abs : IntegrableOn (fun u : ℝ => |φ (fromProd (u, d)) 1 - φ (fromProd (u, c)) 1|)
        (Set.Icc a b) volume :=
      (continuous_abs.comp hcont_f).continuousOn.integrableOn_compact isCompact_Icc
    have hint_const : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Set.Icc a b) volume :=
      continuousOn_const.integrableOn_compact isCompact_Icc
    calc |∫ u in Set.Icc a b, (φ (fromProd (u, d)) 1 - φ (fromProd (u, c)) 1)|
        ≤ ∫ u in Set.Icc a b, |φ (fromProd (u, d)) 1 - φ (fromProd (u, c)) 1| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Set.Icc a b, (2 : ℝ) := by
          apply setIntegral_mono_on hint_abs hint_const measurableSet_Icc
          intro u _
          have h1 := abs_coord_le_norm (φ (fromProd (u, d))) 1
          have h2 := abs_coord_le_norm (φ (fromProd (u, c))) 1
          have h3 := hnorm (fromProd (u, d))
          have h4 := hnorm (fromProd (u, c))
          calc |φ (fromProd (u, d)) 1 - φ (fromProd (u, c)) 1|
              ≤ |φ (fromProd (u, d)) 1| + |φ (fromProd (u, c)) 1| := abs_sub _ _
            _ ≤ 1 + 1 := by linarith
            _ = 2 := by norm_num
      _ = 2 * (b - a) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith)]
          ring
  exact le_trans (abs_add_le _ _) (add_le_add hbound0 hbound1)

/-! ### Part 1: Dense sequence `qSeq : ℕ → E2` visiting every rational point infinitely often -/

private noncomputable def enumQ : ℕ → ℚ × ℚ :=
  Classical.choose (exists_surjective_nat (ℚ × ℚ))

private lemma enumQ_surjective : Function.Surjective enumQ :=
  Classical.choose_spec (exists_surjective_nat (ℚ × ℚ))

private noncomputable def qSeq (k : ℕ) : E2 :=
  let p := enumQ (Nat.unpair k).1
  fromProd ((p.1 : ℝ), (p.2 : ℝ))

private lemma exists_qSeq_in_ball (K : ℕ) (x : E2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k ≥ K, qSeq k ∈ Metric.ball x δ := by
  have h0 : ∃ r0 : ℚ, |x 0 - (r0 : ℝ)| < δ / 2 := by
    obtain ⟨r0, hr0⟩ := exists_rat_btwn (show x 0 - δ / 2 < x 0 + δ / 2 by linarith)
    exact ⟨r0, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have h1 : ∃ r1 : ℚ, |x 1 - (r1 : ℝ)| < δ / 2 := by
    obtain ⟨r1, hr1⟩ := exists_rat_btwn (show x 1 - δ / 2 < x 1 + δ / 2 by linarith)
    exact ⟨r1, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  rcases h0 with ⟨r0, hr0⟩
  rcases h1 with ⟨r1, hr1⟩
  obtain ⟨m, hm⟩ := enumQ_surjective (r0, r1)
  refine ⟨Nat.pair m K, Nat.right_le_pair m K, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hq : qSeq (Nat.pair m K) = fromProd ((r0 : ℝ), (r1 : ℝ)) := by
    simp [qSeq, Nat.unpair_pair, hm]
  rw [hq]
  have hsq : ‖fromProd ((r0 : ℝ), (r1 : ℝ)) - x‖ ^ 2 < δ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, fromProd_apply_zero, fromProd_apply_one, Real.norm_eq_abs, sq_abs]
    have ha : ((r0 : ℝ) - x 0) ^ 2 < (δ / 2) ^ 2 := by
      have : |(r0 : ℝ) - x 0| < δ / 2 := by rwa [abs_sub_comm]
      nlinarith [sq_abs ((r0 : ℝ) - x 0), abs_nonneg ((r0 : ℝ) - x 0)]
    have hb : ((r1 : ℝ) - x 1) ^ 2 < (δ / 2) ^ 2 := by
      have : |(r1 : ℝ) - x 1| < δ / 2 := by rwa [abs_sub_comm]
      nlinarith [sq_abs ((r1 : ℝ) - x 1), abs_nonneg ((r1 : ℝ) - x 1)]
    nlinarith
  nlinarith [norm_nonneg (fromProd ((r0 : ℝ), (r1 : ℝ)) - x)]

/-! ### Part 2: `fBV ∈ BV(ℝ²)` that is essentially unbounded on every open ball -/

private noncomputable def rad (k : ℕ) : ℝ := (4 : ℝ)⁻¹ ^ k

private lemma rad_pos (k : ℕ) : 0 < rad k := by
  unfold rad; positivity

private def sqSet (k : ℕ) : Set E2 :=
  {x : E2 | x 0 ∈ Set.Icc (qSeq k 0 - rad k) (qSeq k 0 + rad k) ∧
            x 1 ∈ Set.Icc (qSeq k 1 - rad k) (qSeq k 1 + rad k)}

private lemma sqSet_measurable (k : ℕ) : MeasurableSet (sqSet k) := by
  have h0 : Measurable (fun x : E2 => x 0) := (EuclideanSpace.proj 0).continuous.measurable
  have h1 : Measurable (fun x : E2 => x 1) := (EuclideanSpace.proj 1).continuous.measurable
  exact (measurableSet_Icc.preimage h0).inter (measurableSet_Icc.preimage h1)

private lemma volume_sqSet (k : ℕ) : volume (sqSet k) = ENNReal.ofReal (4 * (rad k) ^ 2) := by
  let S : Set (ℝ × ℝ) := Set.Icc (qSeq k 0 - rad k) (qSeq k 0 + rad k) ×ˢ
                         Set.Icc (qSeq k 1 - rad k) (qSeq k 1 + rad k)
  have hpre : toProd ⁻¹' S = sqSet k := by
    ext x
    change (x 0 ∈ Set.Icc _ _ ∧ x 1 ∈ Set.Icc _ _) ↔ (x 0 ∈ Set.Icc _ _ ∧ x 1 ∈ Set.Icc _ _)
    rfl
  rw [← hpre, measurePreserving_toProd.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have hr : 0 < rad k := rad_pos k
  rw [← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

private lemma sqSet_subset_ball {k : ℕ} {x : E2} {d : ℝ}
    (hq : qSeq k ∈ Metric.ball x (d / 2)) (hr : 2 * rad k < d / 2) :
    sqSet k ⊆ Metric.ball x d := by
  intro y hy
  rw [Metric.mem_ball] at hq ⊢
  have hdyq : dist y (qSeq k) < d / 2 := by
    rw [dist_eq_norm]
    have hsq : ‖y - qSeq k‖ ^ 2 < (2 * rad k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h0 : |y 0 - qSeq k 0| ≤ rad k := abs_le.mpr ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
      have h1 : |y 1 - qSeq k 1| ≤ rad k := abs_le.mpr ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
      have ha : (y 0 - qSeq k 0) ^ 2 ≤ (rad k) ^ 2 := by
        nlinarith [sq_abs (y 0 - qSeq k 0), abs_nonneg (y 0 - qSeq k 0)]
      have hb : (y 1 - qSeq k 1) ^ 2 ≤ (rad k) ^ 2 := by
        nlinarith [sq_abs (y 1 - qSeq k 1), abs_nonneg (y 1 - qSeq k 1)]
      nlinarith [rad_pos k]
    have hlt : ‖y - qSeq k‖ < 2 * rad k := by
      nlinarith [norm_nonneg (y - qSeq k), rad_pos k]
    linarith
  linarith [dist_triangle y (qSeq k) x]

private noncomputable def fTerm (k : ℕ) (x : E2) : ℝ :=
  (2 : ℝ) ^ k * (sqSet k).indicator (fun _ => (1 : ℝ)) x

private noncomputable def fBVE (x : E2) : ENNReal :=
  ∑' k : ℕ, ENNReal.ofReal (fTerm k x)

private noncomputable def fBV (x : E2) : ℝ :=
  (fBVE x).toReal

private lemma fTerm_nonneg (k : ℕ) (x : E2) : 0 ≤ fTerm k x := by
  unfold fTerm
  apply mul_nonneg (by positivity)
  by_cases hx : x ∈ sqSet k <;> simp [hx]

private lemma fTerm_measurable (k : ℕ) : Measurable (fTerm k) :=
  measurable_const.mul (measurable_const.indicator (sqSet_measurable k))

private lemma fBVE_measurable : Measurable fBVE :=
  Measurable.tsum fun k => (fTerm_measurable k).ennreal_ofReal

private lemma fBV_measurable : Measurable fBV :=
  fBVE_measurable.ennreal_toReal

private lemma fBV_nonneg (x : E2) : 0 ≤ fBV x := ENNReal.toReal_nonneg

private lemma lintegral_fTerm (k : ℕ) :
    (∫⁻ x : E2, ENNReal.ofReal (fTerm k x)) = ENNReal.ofReal (4 * (8 : ℝ)⁻¹ ^ k) := by
  have heq : (fun x : E2 => ENNReal.ofReal (fTerm k x)) =
      (sqSet k).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ k)) := by
    ext x
    by_cases hx : x ∈ sqSet k
    · simp [fTerm, hx]
    · simp [fTerm, hx]
  rw [heq, lintegral_indicator (sqSet_measurable k), setLIntegral_const, volume_sqSet k]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold rad
  have hpow : (2 : ℝ) ^ k * (4 * ((4 : ℝ)⁻¹ ^ k) ^ 2) = 4 * ((2 : ℝ) * (4 : ℝ)⁻¹ ^ 2) ^ k := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, ← mul_assoc, mul_comm ((2 : ℝ) ^ k) 4, mul_assoc]
  rw [hpow]; congr 1; congr 1; norm_num

private lemma lintegral_fBVE_lt_top : (∫⁻ x : E2, fBVE x) < ⊤ := by
  unfold fBVE
  rw [lintegral_tsum fun k => ((fTerm_measurable k).ennreal_ofReal).aemeasurable]
  simp_rw [lintegral_fTerm]
  have hsum : Summable (fun k : ℕ => (4 : ℝ) * (8 : ℝ)⁻¹ ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 4
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
  exact ENNReal.ofReal_lt_top

private lemma ae_fBVE_ne_top : ∀ᵐ x : E2, fBVE x ≠ ⊤ :=
  (ae_lt_top fBVE_measurable lintegral_fBVE_lt_top.ne).mono fun _ h => h.ne

private lemma fBV_integrable : Integrable fBV volume := by
  refine ⟨fBV_measurable.aestronglyMeasurable, ?_⟩
  have hle : (∫⁻ x : E2, ‖fBV x‖ₑ) ≤ ∫⁻ x : E2, fBVE x := by
    apply lintegral_mono
    intro x
    dsimp only
    rw [Real.enorm_eq_ofReal (fBV_nonneg x)]
    exact ENNReal.ofReal_toReal_le
  exact lt_of_le_of_lt hle lintegral_fBVE_lt_top

private lemma fBV_div_bound {φ : E2 → E2} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) (hnorm : ∀ x, ‖φ x‖ ≤ 1) :
    |∫ x : E2, fBV x * divE2 φ x| ≤ 16 := by
  obtain ⟨Mφ, hMφ_nn, hMφ⟩ := divE2_bounded hφ hsupp
  let S : ℕ → E2 → ℝ := fun N x => ∑ k ∈ Finset.range N, fTerm k x
  have hS_tend : ∀ᵐ x : E2, Tendsto (fun N => S N x * divE2 φ x) atTop (nhds (fBV x * divE2 φ x)) := by
    filter_upwards [ae_fBVE_ne_top] with x hx
    have h1 : Tendsto (fun N => ∑ k ∈ Finset.range N, ENNReal.ofReal (fTerm k x)) atTop (nhds (fBVE x)) :=
      ENNReal.tendsto_nat_tsum fun k => ENNReal.ofReal (fTerm k x)
    have h2 : Tendsto (fun N => (∑ k ∈ Finset.range N, ENNReal.ofReal (fTerm k x)).toReal)
        atTop (nhds (fBVE x).toReal) :=
      (ENNReal.tendsto_toReal hx).comp h1
    have h3 : (fun N => (∑ k ∈ Finset.range N, ENNReal.ofReal (fTerm k x)).toReal) =
        fun N => S N x := by
      ext N
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => fTerm_nonneg k x),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => fTerm_nonneg k x)]
    rw [h3] at h2
    exact h2.mul_const (divE2 φ x)
  have hS_bound : ∀ N, ∀ᵐ x : E2, ‖S N x * divE2 φ x‖ ≤ Mφ * fBV x := by
    intro N
    filter_upwards [ae_fBVE_ne_top] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hS_nn : 0 ≤ S N x := Finset.sum_nonneg fun k _ => fTerm_nonneg k x
    have hS_le : S N x ≤ fBV x := by
      have hle : ENNReal.ofReal (S N x) ≤ fBVE x := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => fTerm_nonneg k x)]
        exact ENNReal.sum_le_tsum (Finset.range N)
      have htr := ENNReal.toReal_mono hx hle
      rwa [ENNReal.toReal_ofReal hS_nn] at htr
    rw [abs_of_nonneg hS_nn]
    calc S N x * |divE2 φ x| ≤ fBV x * Mφ :=
          mul_le_mul hS_le (hMφ x) (abs_nonneg _) (fBV_nonneg x)
      _ = Mφ * fBV x := mul_comm _ _
  have hS_meas : ∀ N, AEStronglyMeasurable (fun x : E2 => S N x * divE2 φ x) volume := fun N =>
    ((Finset.measurable_sum _ fun k _ => fTerm_measurable k).mul (divE2_continuous hφ).measurable).aestronglyMeasurable
  have hlim : Tendsto (fun N => ∫ x : E2, S N x * divE2 φ x) atTop (nhds (∫ x : E2, fBV x * divE2 φ x)) :=
    tendsto_integral_of_dominated_convergence (fun x => Mφ * fBV x) hS_meas
      (fBV_integrable.const_mul Mφ) hS_bound hS_tend
  have hterm_int : ∀ k : ℕ, Integrable (fun x : E2 => fTerm k x * divE2 φ x) volume := by
    intro k
    have hmeas : AEStronglyMeasurable (fun x : E2 => fTerm k x * divE2 φ x) volume :=
      ((fTerm_measurable k).mul (divE2_continuous hφ).measurable).aestronglyMeasurable
    have hle : ∀ᵐ x : E2, ‖fTerm k x * divE2 φ x‖ ≤ Mφ * fBV x := by
      filter_upwards [ae_fBVE_ne_top] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fTerm_nonneg k x)]
      have hkle : fTerm k x ≤ fBV x := by
        have h1 : ENNReal.ofReal (fTerm k x) ≤ fBVE x := ENNReal.le_tsum k
        have h2 := ENNReal.toReal_mono hx h1
        rwa [ENNReal.toReal_ofReal (fTerm_nonneg k x)] at h2
      calc fTerm k x * |divE2 φ x| ≤ fBV x * Mφ :=
            mul_le_mul hkle (hMφ x) (abs_nonneg _) (fBV_nonneg x)
        _ = Mφ * fBV x := mul_comm _ _
    exact (fBV_integrable.const_mul Mφ).mono' hmeas hle
  have hN_bound : ∀ N : ℕ, |∫ x : E2, S N x * divE2 φ x| ≤ 16 := by
    intro N
    have hsum_eq : (∫ x : E2, S N x * divE2 φ x) =
        ∑ k ∈ Finset.range N, ∫ x : E2, fTerm k x * divE2 φ x := by
      have : (fun x : E2 => S N x * divE2 φ x) =
          fun x => ∑ k ∈ Finset.range N, (fTerm k x * divE2 φ x) := by
        ext x; simp [S, Finset.sum_mul]
      rw [this, integral_finsetSum _ fun k _ => hterm_int k]
    rw [hsum_eq]
    calc |∑ k ∈ Finset.range N, ∫ x : E2, fTerm k x * divE2 φ x|
        ≤ ∑ k ∈ Finset.range N, |∫ x : E2, fTerm k x * divE2 φ x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, (8 : ℝ) * (2 : ℝ)⁻¹ ^ k := by
          apply Finset.sum_le_sum
          intro k _
          have hr : 0 < rad k := rad_pos k
          have h1 : (∫ x : E2, fTerm k x * divE2 φ x) =
              (2 : ℝ) ^ k * ∫ x : E2, (sqSet k).indicator (fun _ => (1 : ℝ)) x * divE2 φ x := by
            rw [← integral_const_mul]
            congr 1; ext x; unfold fTerm; ring
          rw [h1, abs_mul, abs_of_nonneg (by positivity)]
          have hrect := abs_integral_rect_div_le (a := qSeq k 0 - rad k) (b := qSeq k 0 + rad k)
            (c := qSeq k 1 - rad k) (d := qSeq k 1 + rad k) (by linarith) (by linarith) hφ hnorm
          have hrect' : |∫ x : E2, (sqSet k).indicator (fun _ => (1 : ℝ)) x * divE2 φ x| ≤ 8 * rad k := by
            calc _ ≤ 2 * (qSeq k 1 + rad k - (qSeq k 1 - rad k)) +
                     2 * (qSeq k 0 + rad k - (qSeq k 0 - rad k)) := hrect
              _ = 8 * rad k := by ring
          have hmul : (2 : ℝ) ^ k * (8 * rad k) = 8 * (2 : ℝ)⁻¹ ^ k := by
            unfold rad
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ k) 8, mul_assoc, ← mul_pow]
            congr 1; congr 1; norm_num
          calc (2 : ℝ) ^ k * |∫ x : E2, (sqSet k).indicator (fun _ => (1 : ℝ)) x * divE2 φ x|
              ≤ (2 : ℝ) ^ k * (8 * rad k) := mul_le_mul_of_nonneg_left hrect' (by positivity)
            _ = 8 * (2 : ℝ)⁻¹ ^ k := hmul
      _ ≤ ∑' k : ℕ, (8 : ℝ) * (2 : ℝ)⁻¹ ^ k :=
          Summable.sum_le_tsum (Finset.range N) (fun k _ => by positivity)
            ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 8)
      _ = 16 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
          norm_num
  exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hlim) (Eventually.of_forall hN_bound)

private lemma fBV_bv : HasBoundedVariation fBV :=
  ⟨fBV_integrable.locallyIntegrable, 16, fun _ hφ hsupp hnorm => fBV_div_bound hφ hsupp hnorm⟩

/-- Any function `F ≥ fBV` everywhere has `essModulus F x e = 0` at every `(x, e)` with `0 < e`. -/
private lemma essModulus_eq_zero_of_ge_fBV {F : E2 → ℝ} (hF : ∀ x, fBV x ≤ F x)
    (x : E2) {e : ℝ} (_he : 0 < e) : essModulus F x e = 0 := by
  unfold essModulus
  refine le_antisymm ?_ bot_le
  refine iSup_le fun d => iSup_le fun hd => iSup_le fun ⟨A, hA0, hA⟩ => ?_
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp
  · exfalso
    obtain ⟨K1, hK1⟩ := exists_nat_gt (|F x| + e)
    obtain ⟨K2, hK2⟩ := exists_nat_gt (4 / d)
    set K := max K1 K2
    have h2K : |F x| + e < (2 : ℝ) ^ K := by
      have hK1_le : (K1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left K1 K2
      have hlin : (K : ℝ) < (2 : ℝ) ^ K := by
        have hnat : K < 2 ^ K := Nat.lt_two_pow_self
        exact_mod_cast hnat
      linarith
    have hradK : 2 * rad K < d / 2 := by
      have hK2_le : (K2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right K1 K2
      have h4d : 4 / d < (K : ℝ) := lt_of_lt_of_le hK2 hK2_le
      have hpow : (K : ℝ) < (4 : ℝ) ^ K := by
        have : K < 2 ^ K := Nat.lt_two_pow_self
        have h24 : 2 ^ K ≤ 4 ^ K := Nat.pow_le_pow_left (by norm_num) K
        exact_mod_cast lt_of_lt_of_le this h24
      have h4K_pos : (0 : ℝ) < (4 : ℝ) ^ K := by positivity
      have hlt : 4 / d < (4 : ℝ) ^ K := lt_trans h4d hpow
      unfold rad
      rw [inv_pow]
      have hmul : 4 < (4 : ℝ) ^ K * d := (div_lt_iff₀ hd_pos).mp hlt
      have hdiv : 2 * ((4 : ℝ) ^ K)⁻¹ < d / 2 := by
        rw [show 2 * ((4 : ℝ) ^ K)⁻¹ = 2 / (4 : ℝ) ^ K by ring, div_lt_div_iff₀ h4K_pos (by norm_num)]
        linarith
      exact hdiv
    obtain ⟨k, hk_ge, hqk⟩ := exists_qSeq_in_ball K x (half_pos hd_pos)
    have hradk : 2 * rad k < d / 2 := by
      have hle : rad k ≤ rad K := by
        unfold rad
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) hk_ge
      linarith
    have hsub : sqSet k ⊆ Metric.ball x d := sqSet_subset_ball hqk hradk
    let N : Set E2 := {y : E2 | fBVE y = ⊤}
    have hN0 : volume N = 0 := by
      have h := ae_fBVE_ne_top
      rw [ae_iff] at h
      simpa [N] using h
    have hvol_pos : 0 < volume (sqSet k \ (A ∪ N)) := by
      have hAN0 : volume (A ∪ N) = 0 := measure_union_null hA0 hN0
      rw [measure_sdiff_null hAN0, volume_sqSet k]
      have hrk : 0 < rad k := rad_pos k
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have hne : (sqSet k \ (A ∪ N)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, measure_empty] at hvol_pos
      exact lt_irrefl 0 hvol_pos
    rcases hne with ⟨y, hy_sq, hy_notAN⟩
    have hy_notA : y ∉ A := fun h => hy_notAN (Or.inl h)
    have hy_notN : fBVE y ≠ ⊤ := fun h => hy_notAN (Or.inr h)
    have hy_ball : y ∈ Metric.ball x d \ A := ⟨hsub hy_sq, hy_notA⟩
    have hy_Icc := hA y hy_ball
    have hf_ge : (2 : ℝ) ^ k ≤ fBV y := by
      have hterm : fTerm k y = (2 : ℝ) ^ k := by simp [fTerm, hy_sq]
      have hle : ENNReal.ofReal (fTerm k y) ≤ fBVE y := ENNReal.le_tsum k
      have htr := ENNReal.toReal_mono hy_notN hle
      rw [hterm, ENNReal.toReal_ofReal (by positivity)] at htr
      exact htr
    have hpow_ge : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hk_ge
    have hFy_ge : (2 : ℝ) ^ K ≤ F y := le_trans hpow_ge (le_trans hf_ge (hF y))
    have hFx_le : F x ≤ |F x| := le_abs_self (F x)
    linarith [hy_Icc.2]

/-! ### Part 3: Polynomial `C¹` bump `eta`, non-BV perturbation `hNonBV`, and test fields `phiN` -/

private def eta (u : ℝ) : ℝ := (max 0 (1 - u ^ 2)) ^ 2
private def etaDeriv (u : ℝ) : ℝ := -4 * u * max 0 (1 - u ^ 2)

private lemma eta_nonneg (u : ℝ) : 0 ≤ eta u := sq_nonneg _

private lemma eta_le_one (u : ℝ) : eta u ≤ 1 := by
  unfold eta
  have h0 : 0 ≤ max (0 : ℝ) (1 - u ^ 2) := le_max_left _ _
  have h1 : max (0 : ℝ) (1 - u ^ 2) ≤ 1 := max_le (by norm_num) (by nlinarith [sq_nonneg u])
  nlinarith

private lemma eta_eq_zero_of_one_le_abs {u : ℝ} (hu : 1 ≤ |u|) : eta u = 0 := by
  unfold eta
  have h1 : 1 - u ^ 2 ≤ 0 := by nlinarith [sq_abs u, abs_nonneg u]
  rw [max_eq_left h1]; norm_num

private lemma hasDerivAt_eta (u : ℝ) : HasDerivAt eta (etaDeriv u) u := by
  rcases lt_trichotomy |u| 1 with hlt | heq | hgt
  · have hpos : 0 < 1 - u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
    have hev : eta =ᶠ[nhds u] fun t => (1 - t ^ 2) ^ 2 := by
      have hopen : IsOpen {t : ℝ | 0 < 1 - t ^ 2} :=
        isOpen_lt continuous_const (continuous_const.sub (continuous_pow 2))
      filter_upwards [hopen.mem_nhds hpos] with t ht
      simp [eta, max_eq_right (le_of_lt ht)]
    have hd : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ 2) (-4 * u * (1 - u ^ 2)) u := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - ((2 : ℕ) : ℝ) * u ^ (2 - 1) * 1) u :=
        (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).pow 2)
      have h2 := h1.pow 2
      have hfun : ((fun t : ℝ => 1 - t ^ 2) ^ 2) = fun t : ℝ => (1 - t ^ 2) ^ 2 := rfl
      have hval : ((2 : ℕ) : ℝ) * (1 - u ^ 2) ^ (2 - 1) * (0 - ((2 : ℕ) : ℝ) * u ^ (2 - 1) * 1) =
          -4 * u * (1 - u ^ 2) := by push_cast; ring
      rw [hfun, hval] at h2
      exact h2
    rw [show etaDeriv u = -4 * u * (1 - u ^ 2) by simp [etaDeriv, max_eq_right (le_of_lt hpos)]]
    exact hd.congr_of_eventuallyEq hev
  · have hzero : 1 - u ^ 2 = 0 := by nlinarith [sq_abs u, abs_nonneg u]
    have hderiv0 : etaDeriv u = 0 := by simp [etaDeriv, hzero]
    have heta0 : eta u = 0 := by simp [eta, hzero]
    rw [hderiv0, hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ t : ℝ, ‖t⁻¹ • (eta (u + t) - eta u)‖ ≤ |t| * (2 * |u| + |t|) ^ 2 := by
      intro t
      rw [heta0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases ht : t = 0
      · subst ht; simp [eta, hzero]
      · have hm : max (0 : ℝ) (1 - (u + t) ^ 2) ≤ |t| * (2 * |u| + |t|) := by
          refine max_le (by positivity) ?_
          have hsub : 1 - (u + t) ^ 2 = -(2 * u * t + t ^ 2) := by linarith [hzero]
          rw [hsub]
          have h1 : -(2 * u * t + t ^ 2) ≤ |2 * u * t + t ^ 2| := neg_le_abs _
          have h2 : |2 * u * t + t ^ 2| ≤ 2 * |u| * |t| + |t| ^ 2 := by
            calc |2 * u * t + t ^ 2| ≤ |2 * u * t| + |t ^ 2| := abs_add_le _ _
              _ = 2 * |u| * |t| + |t| ^ 2 := by simp [abs_mul, sq_abs]
          nlinarith
        have heta_le : |eta (u + t)| ≤ (|t| * (2 * |u| + |t|)) ^ 2 := by
          rw [abs_of_nonneg (eta_nonneg _)]
          unfold eta
          exact pow_le_pow_left₀ (le_max_left _ _) hm 2
        have htpos : 0 < |t| := abs_pos.mpr ht
        calc |t|⁻¹ * |eta (u + t)|
            ≤ |t|⁻¹ * (|t| * (2 * |u| + |t|)) ^ 2 :=
              mul_le_mul_of_nonneg_left heta_le (inv_nonneg.mpr (le_of_lt htpos))
          _ = |t| * (2 * |u| + |t|) ^ 2 := by field_simp [ne_of_gt htpos]
    have htend0 : Tendsto (fun t : ℝ => |t| * (2 * |u| + |t|) ^ 2) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hc : Continuous (fun t : ℝ => |t| * (2 * |u| + |t|) ^ 2) := by fun_prop
      have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      simpa using ht
    exact squeeze_zero_norm (fun t => hbound t) htend0
  · have hneg : 1 - u ^ 2 < 0 := by nlinarith [sq_abs u, abs_nonneg u]
    have hev : eta =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {t : ℝ | 1 - t ^ 2 < 0} :=
        isOpen_lt (continuous_const.sub (continuous_pow 2)) continuous_const
      filter_upwards [hopen.mem_nhds hneg] with t ht
      simp [eta, max_eq_left (le_of_lt ht)]
    rw [show etaDeriv u = 0 by simp [etaDeriv, max_eq_left (le_of_lt hneg)]]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

private lemma contDiff_eta : ContDiff ℝ 1 eta := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (hasDerivAt_eta u).differentiableAt, ?_⟩
  have heq : deriv eta = etaDeriv := funext fun u => (hasDerivAt_eta u).deriv
  rw [heq]; unfold etaDeriv; fun_prop

private def sigma (u : ℝ) : ℝ := eta (2 * u - 1)
private def sigmaDeriv (u : ℝ) : ℝ := 2 * etaDeriv (2 * u - 1)

private lemma sigma_nonneg (u : ℝ) : 0 ≤ sigma u := eta_nonneg _
private lemma sigma_le_one (u : ℝ) : sigma u ≤ 1 := eta_le_one _

private lemma sigma_eq_zero_of_not_mem_Icc {u : ℝ} (hu : u ∉ Set.Icc (0 : ℝ) 1) : sigma u = 0 := by
  apply eta_eq_zero_of_one_le_abs
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

private lemma sigma_zero : sigma 0 = 0 := by
  unfold sigma; apply eta_eq_zero_of_one_le_abs; norm_num

private lemma sigma_one : sigma 1 = 0 := by
  unfold sigma; apply eta_eq_zero_of_one_le_abs; norm_num

private lemma hasDerivAt_sigma (u : ℝ) : HasDerivAt sigma (sigmaDeriv u) u := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).sub_const 1
  have hmul : etaDeriv (2 * u - 1) * 2 = sigmaDeriv u := by unfold sigmaDeriv; ring
  rw [← hmul]
  exact (hasDerivAt_eta (2 * u - 1)).comp u h1

private lemma contDiff_sigma : ContDiff ℝ 1 sigma :=
  contDiff_eta.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma sigmaDeriv_eq_zero_of_not_mem_Icc {u : ℝ} (hu : u ∉ Set.Icc (0 : ℝ) 1) :
    sigmaDeriv u = 0 := by
  unfold sigmaDeriv etaDeriv
  have hge : 1 ≤ |2 * u - 1| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have h1 : 1 - (2 * u - 1) ^ 2 ≤ 0 := by nlinarith [sq_abs (2 * u - 1), abs_nonneg (2 * u - 1)]
  rw [max_eq_left h1]; ring

private noncomputable def hTerm (m : ℕ) (x : E2) : ℝ :=
  eta ((2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ))) * eta (x 1)

private noncomputable def hNonBV (x : E2) : ℝ :=
  (∑' m : ℕ, ENNReal.ofReal (hTerm m x)).toReal

private lemma hTerm_nonneg (m : ℕ) (x : E2) : 0 ≤ hTerm m x :=
  mul_nonneg (eta_nonneg _) (eta_nonneg _)

private lemma hTerm_measurable (m : ℕ) : Measurable (hTerm m) := by
  have hc : Continuous (hTerm m) := by
    unfold hTerm
    have h0 : Continuous (fun x : E2 => x 0) := (EuclideanSpace.proj 0).continuous
    have h1 : Continuous (fun x : E2 => x 1) := (EuclideanSpace.proj 1).continuous
    exact (contDiff_eta.continuous.comp (continuous_const.mul (h0.sub continuous_const))).mul
      (contDiff_eta.continuous.comp h1)
  exact hc.measurable

private lemma hNonBV_measurable : Measurable hNonBV :=
  (Measurable.tsum fun m => (hTerm_measurable m).ennreal_ofReal).ennreal_toReal

private lemma hNonBV_nonneg (x : E2) : 0 ≤ hNonBV x := ENNReal.toReal_nonneg

private lemma hTerm_eq_zero_of_ne {m m' : ℕ} (hne : m' ≠ m) {s : ℝ}
    (hs : s ∈ Set.Icc (3 * (m : ℝ) - 1) (3 * (m : ℝ) + 1)) :
    eta ((2 : ℝ) ^ m' * (s - 3 * (m' : ℝ))) = 0 := by
  apply eta_eq_zero_of_one_le_abs
  have hdiff : 3 ≤ |(3 : ℝ) * (m : ℝ) - 3 * (m' : ℝ)| := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (m' : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · have h1 : (m : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast hgt
      rw [abs_of_neg (by linarith)]; linarith
  have hs1 : |s - 3 * (m : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdist : 2 ≤ |s - 3 * (m' : ℝ)| := by
    have htri : |(3 : ℝ) * (m : ℝ) - 3 * (m' : ℝ)| ≤ |s - 3 * (m : ℝ)| + |s - 3 * (m' : ℝ)| := by
      have : (3 : ℝ) * (m : ℝ) - 3 * (m' : ℝ) = (s - 3 * (m' : ℝ)) - (s - 3 * (m : ℝ)) := by ring
      rw [this]
      calc |(s - 3 * (m' : ℝ)) - (s - 3 * (m : ℝ))|
          ≤ |s - 3 * (m' : ℝ)| + |s - 3 * (m : ℝ)| := abs_sub _ _
        _ = |s - 3 * (m : ℝ)| + |s - 3 * (m' : ℝ)| := add_comm _ _
    linarith
  have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ m' := one_le_pow₀ (by norm_num)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  nlinarith

private lemma hNonBV_eq_hTerm {m : ℕ} {x : E2}
    (hx : x 0 ∈ Set.Icc (3 * (m : ℝ) - 1) (3 * (m : ℝ) + 1)) :
    hNonBV x = hTerm m x := by
  unfold hNonBV
  rw [tsum_eq_single m]
  · exact ENNReal.toReal_ofReal (hTerm_nonneg m x)
  · intro m' hne
    have hz : hTerm m' x = 0 := by
      unfold hTerm; rw [hTerm_eq_zero_of_ne hne hx, zero_mul]
    rw [hz, ENNReal.ofReal_zero]

private noncomputable def phiN (N : ℕ) (x : E2) : E2 :=
  ((∑ m ∈ Finset.range N, sigma ((2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ)))) * eta (x 1)) •
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private lemma contDiff_phiN (N : ℕ) : ContDiff ℝ 1 (phiN N) := by
  unfold phiN
  have h0 : ContDiff ℝ 1 (fun x : E2 => x 0) := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ 1 (fun x : E2 => x 1) := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hsum : ContDiff ℝ 1 (fun x : E2 => ∑ m ∈ Finset.range N, sigma ((2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ)))) :=
    ContDiff.sum fun m _ =>
      contDiff_sigma.comp (contDiff_const.mul (h0.sub contDiff_const))
  exact (hsum.mul (contDiff_eta.comp h1)).smul contDiff_const

private lemma hasCompactSupport_phiN (N : ℕ) : HasCompactSupport (phiN N) := by
  let K : Set E2 := toProd ⁻¹' (Set.Icc (-1 : ℝ) (3 * (N : ℝ) + 1) ×ˢ Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := by
    have heq : K = fromProd '' (Set.Icc (-1 : ℝ) (3 * (N : ℝ) + 1) ×ˢ Set.Icc (-1 : ℝ) 1) := by
      ext x
      constructor
      · intro hx; exact ⟨toProd x, hx, by simp [fromProd]⟩
      · rintro ⟨p, hp, rfl⟩; simpa [K, fromProd] using hp
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image continuous_fromProd
  refine HasCompactSupport.of_support_subset_isCompact hK ?_
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  apply hx
  unfold phiN
  by_cases hy : x 1 ∈ Set.Icc (-1 : ℝ) 1
  · have hx0 : x 0 ∉ Set.Icc (-1 : ℝ) (3 * (N : ℝ) + 1) := fun h => hnot ⟨h, hy⟩
    have hzero : ∑ m ∈ Finset.range N, sigma ((2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ))) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      rw [Finset.mem_range] at hm
      apply sigma_eq_zero_of_not_mem_Icc
      intro hmem
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hlo : 3 * (m : ℝ) ≤ x 0 := by nlinarith [hmem.1]
      have hhi : x 0 ≤ 3 * (m : ℝ) + 1 := by nlinarith [hmem.2]
      have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt hm
      exact hx0 ⟨by linarith, by linarith⟩
    rw [hzero, zero_mul, zero_smul]
  · have hge : 1 ≤ |x 1| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    rw [eta_eq_zero_of_one_le_abs hge, mul_zero, zero_smul]

private lemma norm_phiN_le_one (N : ℕ) (x : E2) : ‖phiN N x‖ ≤ 1 := by
  unfold phiN
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N, sigma ((2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ))) :=
    Finset.sum_nonneg fun m _ => sigma_nonneg _
  have hsum_le : ∑ m ∈ Finset.range N, sigma ((2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ))) ≤ 1 := by
    by_cases hex : ∃ m ∈ Finset.range N, (2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ)) ∈ Set.Icc (0 : ℝ) 1
    · rcases hex with ⟨m, hm, hmem⟩
      rw [Finset.sum_eq_single m]
      · exact sigma_le_one _
      · intro m' _ hne
        apply sigma_eq_zero_of_not_mem_Icc
        intro hmem'
        have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have h2ge' : (1 : ℝ) ≤ (2 : ℝ) ^ m' := one_le_pow₀ (by norm_num)
        have hlo : 3 * (m : ℝ) ≤ x 0 := by nlinarith [hmem.1]
        have hhi : x 0 ≤ 3 * (m : ℝ) + 1 := by nlinarith [hmem.2]
        have hlo' : 3 * (m' : ℝ) ≤ x 0 := by nlinarith [hmem'.1]
        have hhi' : x 0 ≤ 3 * (m' : ℝ) + 1 := by nlinarith [hmem'.2]
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have : (m' : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
          linarith
        · have : (m : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast hgt
          linarith
      · intro hnot; exact (hnot hm).elim
    · push Not at hex
      have hz : ∑ m ∈ Finset.range N, sigma ((2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ))) = 0 :=
        Finset.sum_eq_zero fun m hm => sigma_eq_zero_of_not_mem_Icc (hex m hm)
      linarith
  rw [abs_of_nonneg (mul_nonneg hsum_nn (eta_nonneg _))]
  calc (∑ m ∈ Finset.range N, sigma ((2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ)))) * eta (x 1)
      ≤ 1 * 1 := mul_le_mul hsum_le (eta_le_one _) (eta_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma divE2_phiN (N : ℕ) (x : E2) :
    divE2 (phiN N) x =
      (∑ m ∈ Finset.range N, (2 : ℝ) ^ m * sigmaDeriv ((2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ)))) * eta (x 1) := by
  unfold divE2
  rw [Fin.sum_univ_two]
  have h1zero : (fun y : E2 => phiN N y 1) = fun _ => (0 : ℝ) := by
    ext y; simp [phiN]
  have hd1 : fderiv ℝ (fun y : E2 => phiN N y 1) x (EuclideanSpace.single 1 1) = 0 := by
    rw [h1zero]; simp
  rw [hd1, add_zero]
  have hf0 : HasFDerivAt (fun y : E2 => phiN N y 0)
      (fderiv ℝ (fun y : E2 => phiN N y 0) x) x :=
    ((contDiff_coord (contDiff_phiN N) 0).differentiable one_ne_zero x).hasFDerivAt
  have hpath : HasDerivAt (fun s : ℝ => fromProd (s, x 1))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (x 0) :=
    hasDerivAt_fromProd_fst (x 1) (x 0)
  have hpt : fromProd (x 0, x 1) = x := by
    ext i; fin_cases i
    · exact fromProd_apply_zero _ _
    · exact fromProd_apply_one _ _
  have hcomp1 : HasDerivAt (fun s : ℝ => phiN N (fromProd (s, x 1)) 0)
      (fderiv ℝ (fun y : E2 => phiN N y 0) x (EuclideanSpace.single 0 1)) (x 0) := by
    have hf0' : HasFDerivAt (fun y : E2 => phiN N y 0)
        (fderiv ℝ (fun y : E2 => phiN N y 0) x) (fromProd (x 0, x 1)) := by
      rwa [hpt]
    exact hf0'.comp_hasDerivAt (x 0) hpath
  have hfun : (fun s : ℝ => phiN N (fromProd (s, x 1)) 0) =
      fun s => (∑ m ∈ Finset.range N, sigma ((2 : ℝ) ^ m * (s - 3 * (m : ℝ)))) * eta (x 1) := by
    ext s; simp [phiN, fromProd_apply_zero, fromProd_apply_one]
  have hcomp2 : HasDerivAt (fun s : ℝ => phiN N (fromProd (s, x 1)) 0)
      ((∑ m ∈ Finset.range N, (2 : ℝ) ^ m * sigmaDeriv ((2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ)))) * eta (x 1))
      (x 0) := by
    rw [hfun]
    have hsum : HasDerivAt (fun s : ℝ => ∑ m ∈ Finset.range N, sigma ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))))
        (∑ m ∈ Finset.range N, (2 : ℝ) ^ m * sigmaDeriv ((2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ)))) (x 0) := by
      apply HasDerivAt.fun_sum
      intro m _
      have ha : HasDerivAt (fun s : ℝ => (2 : ℝ) ^ m * (s - 3 * (m : ℝ))) ((2 : ℝ) ^ m) (x 0) := by
        simpa using ((hasDerivAt_id (x 0)).sub_const (3 * (m : ℝ))).const_mul ((2 : ℝ) ^ m)
      have hb : HasDerivAt (sigma ∘ fun s : ℝ => (2 : ℝ) ^ m * (s - 3 * (m : ℝ)))
          (sigmaDeriv ((2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ))) * (2 : ℝ) ^ m) (x 0) :=
        HasDerivAt.comp (x 0) (hasDerivAt_sigma ((2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ)))) ha
      have hmul : sigmaDeriv ((2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ))) * (2 : ℝ) ^ m =
          (2 : ℝ) ^ m * sigmaDeriv ((2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ))) := mul_comm _ _
      rwa [hmul] at hb
    exact hsum.mul_const (eta (x 1))
  exact hcomp1.unique hcomp2

private noncomputable def constC1 : ℝ := ∫ u in (0 : ℝ)..1, (-etaDeriv u) * sigma u
private noncomputable def constC2 : ℝ := ∫ y in (-1 : ℝ)..1, (eta y) ^ 2

private lemma constC1_pos : 0 < constC1 := by
  unfold constC1
  apply intervalIntegral.integral_pos (by norm_num)
  · exact ((show Continuous (fun u => -etaDeriv u) by unfold etaDeriv; fun_prop).mul
      contDiff_sigma.continuous).continuousOn
  · intro u hu
    have h1 : 0 ≤ -etaDeriv u := by
      unfold etaDeriv
      have hmax : 0 ≤ max (0 : ℝ) (1 - u ^ 2) := le_max_left _ _
      nlinarith [hu.1]
    exact mul_nonneg h1 (sigma_nonneg u)
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    unfold etaDeriv sigma eta
    norm_num

private lemma constC2_pos : 0 < constC2 := by
  unfold constC2
  apply intervalIntegral.integral_pos (by norm_num)
  · exact (contDiff_eta.continuous.pow 2).continuousOn
  · intro y _; exact sq_nonneg _
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    unfold eta; norm_num

private lemma integral_hNonBV_div_phiN (N : ℕ) :
    (∫ x : E2, hNonBV x * divE2 (phiN N) x) = (N : ℝ) * (constC1 * constC2) := by
  rw [integral_E2_eq_prod]
  let term : ℕ → ℝ × ℝ → ℝ := fun m p =>
    (eta ((2 : ℝ) ^ m * (p.1 - 3 * (m : ℝ))) *
      ((2 : ℝ) ^ m * sigmaDeriv ((2 : ℝ) ^ m * (p.1 - 3 * (m : ℝ))))) *
    (eta p.2) ^ 2
  have hpoint : ∀ p : ℝ × ℝ,
      hNonBV (fromProd p) * divE2 (phiN N) (fromProd p) =
        ∑ m ∈ Finset.range N, term m p := by
    intro ⟨s, y⟩
    rw [divE2_phiN, fromProd_apply_zero, fromProd_apply_one, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hs : (2 : ℝ) ^ m * (s - 3 * (m : ℝ)) ∈ Set.Icc (0 : ℝ) 1
    · have hs_in : (fromProd (s, y)) 0 ∈ Set.Icc (3 * (m : ℝ) - 1) (3 * (m : ℝ) + 1) := by
        rw [fromProd_apply_zero]
        have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      rw [hNonBV_eq_hTerm hs_in]
      unfold hTerm term
      rw [fromProd_apply_zero, fromProd_apply_one]
      ring
    · dsimp only [term]
      rw [sigmaDeriv_eq_zero_of_not_mem_Icc hs]
      ring
  simp_rw [hpoint]
  have hterm_int : ∀ m : ℕ, Integrable (term m) volume := by
    intro m
    let fx : ℝ → ℝ := fun s =>
      eta ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))) *
        ((2 : ℝ) ^ m * sigmaDeriv ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))))
    let fy : ℝ → ℝ := fun y => (eta y) ^ 2
    have hfx_cont : Continuous fx := by
      unfold fx sigmaDeriv etaDeriv
      exact (contDiff_eta.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
        (by fun_prop)
    have hfx_supp : HasCompactSupport fx := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := 3 * (m : ℝ)) (b := 3 * (m : ℝ) + (2 : ℝ)⁻¹ ^ m)) ?_
      intro s hs
      rw [Function.mem_support] at hs
      by_contra hnot
      apply hs
      have hnot01 : (2 : ℝ) ^ m * (s - 3 * (m : ℝ)) ∉ Set.Icc (0 : ℝ) 1 := by
        intro hmem
        apply hnot
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hlo : 3 * (m : ℝ) ≤ s := by nlinarith [hmem.1]
        have hhi : s ≤ 3 * (m : ℝ) + (2 : ℝ)⁻¹ ^ m := by
          rw [inv_pow]
          have hdiv : s - 3 * (m : ℝ) ≤ 1 / (2 : ℝ) ^ m := (le_div_iff₀' h2pos).mpr hmem.2
          linarith [show (1 : ℝ) / (2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ by ring]
        exact ⟨hlo, hhi⟩
      simp [fx, sigmaDeriv_eq_zero_of_not_mem_Icc hnot01]
    have hfy_cont : Continuous fy := contDiff_eta.continuous.pow 2
    have hfy_supp : HasCompactSupport fy := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
      intro y hy
      rw [Function.mem_support] at hy
      by_contra hnot
      apply hy
      have hge : 1 ≤ |y| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      simp [fy, eta_eq_zero_of_one_le_abs hge]
    rw [Measure.volume_eq_prod]
    exact (hfx_cont.integrable_of_hasCompactSupport hfx_supp).mul_prod
      (hfy_cont.integrable_of_hasCompactSupport hfy_supp)
  rw [integral_finsetSum _ fun m _ => hterm_int m]
  have heach : ∀ m : ℕ, (∫ p : ℝ × ℝ, term m p) = constC1 * constC2 := by
    intro m
    dsimp only [term]
    rw [Measure.volume_eq_prod,
        integral_prod_mul
          (f := fun s : ℝ => eta ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))) *
            ((2 : ℝ) ^ m * sigmaDeriv ((2 : ℝ) ^ m * (s - 3 * (m : ℝ)))))
          (g := fun y : ℝ => (eta y) ^ 2)]
    congr 1
    · let a0 : ℝ := 3 * (m : ℝ)
      let b0 : ℝ := 3 * (m : ℝ) + (2 : ℝ)⁻¹ ^ m
      have hab : a0 ≤ b0 := by dsimp [a0, b0]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ m by positivity]
      have hsupp_eq : (fun s : ℝ => eta ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))) *
          ((2 : ℝ) ^ m * sigmaDeriv ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))))) =
          (Set.Icc a0 b0).indicator (fun s => eta ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))) *
            ((2 : ℝ) ^ m * sigmaDeriv ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))))) := by
        ext s
        by_cases hs : s ∈ Set.Icc a0 b0
        · rw [Set.indicator_of_mem hs]
        · rw [Set.indicator_of_notMem hs]
          have hnot01 : (2 : ℝ) ^ m * (s - 3 * (m : ℝ)) ∉ Set.Icc (0 : ℝ) 1 := by
            intro hmem
            apply hs
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
            have hlo : a0 ≤ s := by dsimp [a0]; nlinarith [hmem.1]
            have hhi : s ≤ b0 := by
              dsimp [b0]; rw [inv_pow]
              have hdiv : s - 3 * (m : ℝ) ≤ 1 / (2 : ℝ) ^ m := (le_div_iff₀' h2pos).mpr hmem.2
              linarith [show (1 : ℝ) / (2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ by ring]
            exact ⟨hlo, hhi⟩
          rw [sigmaDeriv_eq_zero_of_not_mem_Icc hnot01, mul_zero, mul_zero]
      rw [hsupp_eq, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hab]
      have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun s : ℝ => eta ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))))
        (v := fun s : ℝ => sigma ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))))
        (u' := fun s : ℝ => (2 : ℝ) ^ m * etaDeriv ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))))
        (v' := fun s : ℝ => (2 : ℝ) ^ m * sigmaDeriv ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))))
        (a := a0) (b := b0)
        (fun s _ => by
          have ha : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ m * (t - 3 * (m : ℝ))) ((2 : ℝ) ^ m) s := by
            simpa using ((hasDerivAt_id s).sub_const (3 * (m : ℝ))).const_mul ((2 : ℝ) ^ m)
          have hmul : etaDeriv ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))) * (2 : ℝ) ^ m =
              (2 : ℝ) ^ m * etaDeriv ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))) := mul_comm _ _
          rw [← hmul]
          exact (hasDerivAt_eta ((2 : ℝ) ^ m * (s - 3 * (m : ℝ)))).comp s ha)
        (fun s _ => by
          have ha : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ m * (t - 3 * (m : ℝ))) ((2 : ℝ) ^ m) s := by
            simpa using ((hasDerivAt_id s).sub_const (3 * (m : ℝ))).const_mul ((2 : ℝ) ^ m)
          have hb : HasDerivAt (sigma ∘ fun t : ℝ => (2 : ℝ) ^ m * (t - 3 * (m : ℝ)))
              (sigmaDeriv ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))) * (2 : ℝ) ^ m) s :=
            HasDerivAt.comp s (hasDerivAt_sigma ((2 : ℝ) ^ m * (s - 3 * (m : ℝ)))) ha
          have hmul : sigmaDeriv ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))) * (2 : ℝ) ^ m =
              (2 : ℝ) ^ m * sigmaDeriv ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))) := mul_comm _ _
          rwa [hmul] at hb)
        ((by unfold etaDeriv; fun_prop : Continuous fun s : ℝ =>
          (2 : ℝ) ^ m * etaDeriv ((2 : ℝ) ^ m * (s - 3 * (m : ℝ)))).intervalIntegrable a0 b0)
        ((by unfold sigmaDeriv etaDeriv; fun_prop : Continuous fun s : ℝ =>
          (2 : ℝ) ^ m * sigmaDeriv ((2 : ℝ) ^ m * (s - 3 * (m : ℝ)))).intervalIntegrable a0 b0)
      have hb_val : (2 : ℝ) ^ m * (b0 - 3 * (m : ℝ)) = 1 := by
        dsimp [b0]; rw [add_sub_cancel_left, inv_pow, mul_inv_cancel₀ (by positivity)]
      have ha_val : (2 : ℝ) ^ m * (a0 - 3 * (m : ℝ)) = 0 := by dsimp [a0]; ring
      rw [hIBP, hb_val, ha_val, sigma_one, sigma_zero, mul_zero, mul_zero, sub_zero, zero_sub]
      have hsub := intervalIntegral.integral_comp_mul_sub
        (f := fun u : ℝ => etaDeriv u * sigma u) (a := a0) (b := b0)
        (c := (2 : ℝ) ^ m) (d := (2 : ℝ) ^ m * (3 * (m : ℝ))) (by positivity)
      have hlin : (fun s : ℝ => (2 : ℝ) ^ m * etaDeriv ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))) *
          sigma ((2 : ℝ) ^ m * (s - 3 * (m : ℝ)))) =
          fun s => (2 : ℝ) ^ m * (etaDeriv ((2 : ℝ) ^ m * s - (2 : ℝ) ^ m * (3 * (m : ℝ))) *
            sigma ((2 : ℝ) ^ m * s - (2 : ℝ) ^ m * (3 * (m : ℝ)))) := by
        ext s; rw [mul_sub, mul_assoc]
      have hsub' : (∫ s in a0..b0, (2 : ℝ) ^ m * etaDeriv ((2 : ℝ) ^ m * (s - 3 * (m : ℝ))) *
          sigma ((2 : ℝ) ^ m * (s - 3 * (m : ℝ)))) =
          ∫ u in (0 : ℝ)..1, etaDeriv u * sigma u := by
        rw [hlin, intervalIntegral.integral_const_mul]
        have h1 : (2 : ℝ) ^ m * a0 - (2 : ℝ) ^ m * (3 * (m : ℝ)) = 0 := by dsimp [a0]; ring
        have h2 : (2 : ℝ) ^ m * b0 - (2 : ℝ) ^ m * (3 * (m : ℝ)) = 1 := by
          dsimp [b0]; rw [mul_add, add_sub_cancel_left, inv_pow, mul_inv_cancel₀ (by positivity)]
        rw [hsub, h1, h2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      rw [hsub', ← intervalIntegral.integral_neg]
      unfold constC1
      congr 1; ext u; ring
    · have hsupp_eq : (fun y : ℝ => (eta y) ^ 2) = (Set.Icc (-1 : ℝ) 1).indicator (fun y => (eta y) ^ 2) := by
        ext y
        by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy]
          have hge : 1 ≤ |y| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
            rcases hy with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith)]; linarith
          rw [eta_eq_zero_of_one_le_abs hge]; norm_num
      rw [hsupp_eq, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      rfl
  simp_rw [heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private noncomputable def gNonBV (x : E2) : ℝ := fBV x + hNonBV x

private lemma gNonBV_measurable : Measurable gNonBV :=
  fBV_measurable.add hNonBV_measurable

private lemma gNonBV_not_bv : ¬ HasBoundedVariation gNonBV := by
  rintro ⟨_, C, hC⟩
  have hc_pos : 0 < constC1 * constC2 := mul_pos constC1_pos constC2_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((C + 16) / (constC1 * constC2))
  have h1 : C + 16 < (N : ℝ) * (constC1 * constC2) := (div_lt_iff₀ hc_pos).mp hN
  have hf_bound : |∫ x : E2, fBV x * divE2 (phiN N) x| ≤ 16 :=
    fBV_div_bound (contDiff_phiN N) (hasCompactSupport_phiN N) (norm_phiN_le_one N)
  have hf_int : Integrable (fun x : E2 => fBV x * divE2 (phiN N) x) volume := by
    obtain ⟨Mφ, _, hMφ⟩ := divE2_bounded (contDiff_phiN N) (hasCompactSupport_phiN N)
    exact (fBV_integrable.const_mul Mφ).mono'
      (fBV_measurable.mul (divE2_continuous (contDiff_phiN N)).measurable).aestronglyMeasurable
      (MeasureTheory.ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fBV_nonneg x)]
        calc fBV x * |divE2 (phiN N) x| ≤ fBV x * Mφ :=
              mul_le_mul_of_nonneg_left (hMφ x) (fBV_nonneg x)
          _ = Mφ * fBV x := mul_comm _ _)
  have hh_int : Integrable (fun x : E2 => hNonBV x * divE2 (phiN N) x) volume := by
    have hcont : Continuous (divE2 (phiN N)) := divE2_continuous (contDiff_phiN N)
    have hint_div : Integrable (divE2 (phiN N)) volume :=
      hcont.integrable_of_hasCompactSupport (hasCompactSupport_divE2 (hasCompactSupport_phiN N))
    refine hint_div.norm.mono'
      (hNonBV_measurable.mul hcont.measurable).aestronglyMeasurable
      (MeasureTheory.ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hNonBV_nonneg x)]
    have hle1 : hNonBV x ≤ 1 := by
      by_cases hex : ∃ m : ℕ, x 0 ∈ Set.Icc (3 * (m : ℝ) - 1) (3 * (m : ℝ) + 1)
      · rcases hex with ⟨m, hm⟩
        rw [hNonBV_eq_hTerm hm]
        unfold hTerm
        exact mul_le_one₀ (eta_le_one _) (eta_nonneg _) (eta_le_one _)
      · push Not at hex
        have hz : hNonBV x = 0 := by
          unfold hNonBV
          have h0 : ∀ m : ℕ, hTerm m x = 0 := fun m => by
            unfold hTerm
            have hge : 1 ≤ |(2 : ℝ) ^ m * (x 0 - 3 * (m : ℝ))| := by
              have hnot := hex m
              have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
              rw [abs_mul, abs_of_nonneg (by positivity)]
              rcases hnot with h | h
              · rw [abs_of_neg (by linarith)]; nlinarith
              · rw [abs_of_nonneg (by linarith)]; nlinarith
            rw [eta_eq_zero_of_one_le_abs hge, zero_mul]
          simp [h0]
        linarith
    calc hNonBV x * |divE2 (phiN N) x| ≤ 1 * |divE2 (phiN N) x| :=
          mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
      _ = |divE2 (phiN N) x| := one_mul _
  have hadd : (∫ x : E2, gNonBV x * divE2 (phiN N) x) =
      (∫ x : E2, fBV x * divE2 (phiN N) x) + (∫ x : E2, hNonBV x * divE2 (phiN N) x) := by
    rw [← integral_add hf_int hh_int]
    congr 1; ext x; unfold gNonBV; ring
  have hg_bound := hC (phiN N) (contDiff_phiN N) (hasCompactSupport_phiN N) (norm_phiN_le_one N)
  change |∫ x : E2, gNonBV x * divE2 (phiN N) x| ≤ C at hg_bound
  rw [hadd, integral_hNonBV_div_phiN N] at hg_bound
  have htri : (N : ℝ) * (constC1 * constC2) - |∫ x : E2, fBV x * divE2 (phiN N) x| ≤
      |(∫ x : E2, fBV x * divE2 (phiN N) x) + (N : ℝ) * (constC1 * constC2)| := by
    have hnn : 0 ≤ (N : ℝ) * (constC1 * constC2) := mul_nonneg (Nat.cast_nonneg N) (le_of_lt hc_pos)
    have h1 := abs_add_le ((∫ x : E2, fBV x * divE2 (phiN N) x) + (N : ℝ) * (constC1 * constC2))
      (-(∫ x : E2, fBV x * divE2 (phiN N) x))
    simp only [add_neg_cancel_comm, abs_neg, abs_of_nonneg hnn] at h1
    linarith
  linarith

private theorem main_disproof : ¬ (type_of% @OMA.S_mo_331926.main) := by
  intro hmain
  obtain ⟨V, hV⟩ := hmain 2 (by norm_num)
  have hf_mod : (fun p : E2 × {e : ℝ // 0 < e} => essModulus fBV p.1 p.2.1) = fun _ => 0 := by
    ext ⟨x, ⟨e, he⟩⟩
    exact essModulus_eq_zero_of_ge_fBV (fun _ => le_rfl) x he
  have hg_mod : (fun p : E2 × {e : ℝ // 0 < e} => essModulus gNonBV p.1 p.2.1) = fun _ => 0 := by
    ext ⟨x, ⟨e, he⟩⟩
    exact essModulus_eq_zero_of_ge_fBV (fun y => by unfold gNonBV; linarith [hNonBV_nonneg y]) x he
  have hzero_in : (fun _ : E2 × {e : ℝ // 0 < e} => (0 : ENNReal)) ∈ V := by
    rw [← hf_mod]
    exact (hV fBV fBV_measurable).mp fBV_bv
  have hg_bv : HasBoundedVariation gNonBV := by
    apply (hV gNonBV gNonBV_measurable).mpr
    rwa [hg_mod]
  exact gNonBV_not_bv hg_bv

end OMA.P_mo_331926

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331926.main) :=
  OMA.P_mo_331926.main_disproof
