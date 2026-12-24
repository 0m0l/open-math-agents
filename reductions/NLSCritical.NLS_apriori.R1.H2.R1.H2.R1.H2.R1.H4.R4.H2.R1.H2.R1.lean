import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R4_H2_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H2.R1.H4.R4.H2.R1.H2.R1` of `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H2.R1.H4.R4.H2.R1.H2` into four independent leaves (each 280–380 KiB ≪ 512 KiB):
- `H1`: Homogeneous `(10/3, 10/3)` Strichartz + `grad_duhamel_construct` (`(∞, 2)`, `(8, 12/5)`, `(10/3, 10/3)` + weak pairing).
- `H2`: Small-`L^{10}` gradient Strichartz + Fatou bootstrap (`L^8 L^{12/5}` and `L^∞ L^2`) from weak difference-quotient Duhamel.
- `H3`: Weak difference-quotient Duhamel identity for `Sc u` (from `WeakDuhamel`, no Strichartz proof needed).
- `H4`: Free-wave `B8` interpolation (Gaussian shells + `(20/3, 5/2)` Strichartz) and energy conservation.
Credit: @ssydyc2
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R4_H2_R1_H2_R1

open MeasureTheory Set Filter Real FourierTransform NLSCritical Complex Function EuclideanSpace EuclideanGeometry
open scoped Laplacian ContDiff ENNReal

private lemma lintegral_Icc_split {G : ℝ → ℝ≥0∞} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∫⁻ t in Icc a c, G t = (∫⁻ t in Icc a b, G t) + ∫⁻ t in Icc b c, G t := by
  have hun : Icc a c = Icc a b ∪ Ioc b c := (Icc_union_Ioc_eq_Icc hab hbc).symm
  have hdisj : Disjoint (Icc a b) (Ioc b c) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
  rw [hun, lintegral_union measurableSet_Ioc hdisj, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma lintegral_Icc_self_zero (G : ℝ → ℝ≥0∞) (a : ℝ) :
    ∫⁻ t in Icc a a, G t = 0 := by
  rw [Set.Icc_self, Measure.restrict_eq_zero.mpr (by simp [Real.volume_singleton]), lintegral_zero_measure]

private lemma continuousOn_lintegral_toReal {a b : ℝ} {G : ℝ → ℝ≥0∞}
    (hG : AEMeasurable G (volume.restrict (Icc a b)))
    (hab : a ≤ b) (hfin : ∫⁻ t in Icc a b, G t ≠ ⊤) :
    ContinuousOn (fun t => (∫⁻ r in Icc a t, G r).toReal) (Icc a b) := by
  let Gm : ℝ → ℝ≥0∞ := hG.mk G
  have hGm_m : Measurable Gm := hG.measurable_mk
  have hGm_ae : G =ᵐ[volume.restrict (Icc a b)] Gm := hG.ae_eq_mk
  have hfin_m : ∫⁻ t in Icc a b, Gm t ≠ ⊤ := by rwa [← lintegral_congr_ae hGm_ae]
  let f : ℝ → ℝ := (Icc a b).indicator (fun r => (Gm r).toReal)
  have hf_int : Integrable f volume := by
    refine ⟨(hGm_m.ennreal_toReal.indicator measurableSet_Icc).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun r => by
      dsimp only [f]; by_cases h : r ∈ Icc a b <;> simp [h, ENNReal.toReal_nonneg])]
    have hle : ∫⁻ r, ENNReal.ofReal (f r) ≤ ∫⁻ r in Icc a b, Gm r := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun r => ?_
      dsimp only [f]
      by_cases h : r ∈ Icc a b
      · simp [h, ENNReal.ofReal_toReal_le]
      · simp [h]
    exact lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hfin_m)
  have hcont : ContinuousOn (fun t => ∫ r in a..t, f r) (Icc a b) :=
    (intervalIntegral.continuous_primitive (fun _ _ => hf_int.intervalIntegrable) a).continuousOn
  refine hcont.congr fun t ht => ?_
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have ht_fin : ∫⁻ r in Icc a t, Gm r ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono_set hsub) (lt_top_iff_ne_top.mpr hfin_m)).ne
  have hae_lt : ∀ᵐ r ∂(volume.restrict (Icc a b)), Gm r ≠ ⊤ := ae_lt_top hGm_m hfin_m |>.mono fun _ hr => hr.ne
  have hsub_ae : G =ᵐ[volume.restrict (Icc a t)] Gm := ae_restrict_of_ae_restrict_of_subset hsub hGm_ae
  rw [lintegral_congr_ae hsub_ae]
  have h1 : ∫ r in a..t, f r = ∫ r in Ioc a t, (Gm r).toReal := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr => Set.indicator_of_mem (show r ∈ Icc a b from ⟨hr.1.le, hr.2.trans ht.2⟩) _
  dsimp only
  rw [h1, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      hGm_m.ennreal_toReal.aestronglyMeasurable]
  congr 1
  refine (lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub hae_lt).mono fun r hr => ENNReal.ofReal_toReal hr)).symm

private lemma chop_Icc_lintegral {a b : ℝ} {G : ℝ → ℝ≥0∞}
    (hG : AEMeasurable G (volume.restrict (Icc a b))) {η : ℝ} (hη : 0 < η) :
    ∀ (n : ℕ) (c d : ℝ), a ≤ c → c ≤ d → d ≤ b →
      ∫⁻ r in Icc c d, G r ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * η) →
      ∃ t : Fin (n + 2) → ℝ,
        t 0 = c ∧ t ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = d ∧
        (∀ k : Fin (n + 1), t k.castSucc ≤ t k.succ) ∧
        (∀ k : Fin (n + 1), ∫⁻ r in Icc (t k.castSucc) (t k.succ), G r ≤ ENNReal.ofReal η) := by
  intro n
  induction n with
  | zero =>
    intro c d _ hcd _ hle
    refine ⟨Fin.cons c (fun _ => d), rfl, rfl, fun k => ?_, fun k => ?_⟩
    · fin_cases k; exact hcd
    · fin_cases k; simpa using hle
  | succ m ih =>
    intro c d hac hcd hdb hle
    by_cases hsmall : ∫⁻ r in Icc c d, G r ≤ ENNReal.ofReal η
    · refine ⟨Fin.cons c (fun _ => d), rfl, rfl, fun k => ?_, fun k => ?_⟩
      · refine Fin.cases ?_ (fun _ => le_rfl) k; exact hcd
      · refine Fin.cases ?_ (fun _ => by simp [lintegral_Icc_self_zero]) k; exact hsmall
    · push Not at hsmall
      have hfin : ∫⁻ r in Icc c d, G r ≠ ⊤ := (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
      have hG_cd : AEMeasurable G (volume.restrict (Icc c d)) :=
        hG.mono_measure (Measure.restrict_mono (Icc_subset_Icc hac hdb) le_rfl)
      let F : ℝ → ℝ := fun t => (∫⁻ r in Icc c t, G r).toReal
      have hF_cont : ContinuousOn F (Icc c d) := continuousOn_lintegral_toReal hG_cd hcd hfin
      have hFc : F c = 0 := by simp [F, lintegral_Icc_self_zero]
      have hFd : η < F d := by
        have hlt := ENNReal.toReal_strict_mono hfin hsmall
        rwa [ENNReal.toReal_ofReal hη.le] at hlt
      obtain ⟨e, he, hFe⟩ := intermediate_value_Icc hcd hF_cont ⟨by linarith, hFd.le⟩
      have hce_fin : ∫⁻ r in Icc c e, G r ≠ ⊤ :=
        (lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc_right he.2)) (lt_top_iff_ne_top.mpr hfin)).ne
      have hce_eq : ∫⁻ r in Icc c e, G r = ENNReal.ofReal η := by
        rw [← hFe, ENNReal.ofReal_toReal hce_fin]
      have hed_le : ∫⁻ r in Icc e d, G r ≤ ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * η) := by
        have hsp := lintegral_Icc_split (G := G) he.1 he.2
        rw [hce_eq] at hsp
        have hsum : ENNReal.ofReal η + ∫⁻ r in Icc e d, G r ≤
            ENNReal.ofReal η + ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * η) := by
          rw [← hsp, ← ENNReal.ofReal_add hη.le (by positivity)]
          refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
          push_cast; ring_nf; exact le_rfl
        exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum
      obtain ⟨t', ht'0, ht'last, ht'mono, ht'int⟩ := ih e d (hac.trans he.1) he.2 hdb hed_le
      refine ⟨Fin.cons c t', rfl, ht'last, fun k => ?_, fun k => ?_⟩
      · refine Fin.cases ?_ (fun j => by simpa using ht'mono j) k; simpa [ht'0] using he.1
      · refine Fin.cases ?_ (fun j => by simpa using ht'int j) k; simpa [ht'0, hce_eq]

private lemma fin3_sum_rpow_le (a : Fin 3 → ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) :
    (∑ k : Fin 3, a k) ^ p ≤ ENNReal.ofReal ((3 : ℝ) ^ p) * ∑ k : Fin 3, (a k) ^ p := by
  set M : ℝ≥0∞ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ a
  have hsum_le : ∑ k : Fin 3, a k ≤ ENNReal.ofReal 3 * M := by
    calc ∑ k : Fin 3, a k ≤ ∑ _k : Fin 3, M := Finset.sum_le_sum fun k _ => Finset.le_sup' a (Finset.mem_univ k)
      _ = 3 * M := by simp
      _ = ENNReal.ofReal 3 * M := by rw [ENNReal.ofReal_ofNat]
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ 0⟩ a
  have hM_le : M ^ p ≤ ∑ k : Fin 3, (a k) ^ p := by
    dsimp only [M]; rw [hk₀]
    exact Finset.single_le_sum (f := fun k : Fin 3 => (a k) ^ p) (fun _ _ => zero_le) (Finset.mem_univ k₀)
  calc (∑ k : Fin 3, a k) ^ p ≤ (ENNReal.ofReal 3 * M) ^ p := ENNReal.rpow_le_rpow hsum_le hp
    _ = ENNReal.ofReal ((3 : ℝ) ^ p) * M ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp]
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ p) * ∑ k : Fin 3, (a k) ^ p := mul_le_mul' le_rfl hM_le

private lemma laplacian_eq_sum_second_coord_deriv {u : ℝ^3 → ℂ} (hu : ContDiff ℝ 2 u) (x : ℝ^3) :
    Δ u x = ∑ j : Fin 3,
      deriv (fun s : ℝ => deriv (fun r : ℝ => u ((x + s • single j (1 : ℝ)) +
        r • single j (1 : ℝ))) 0) 0 := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [hlap]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.basisFun_apply]; set v : ℝ^3 := single j (1 : ℝ); rw [iteratedFDeriv_two_apply]
  have h1 : ∀ y : ℝ^3, deriv (fun r : ℝ => u (y + r • v)) 0 = fderiv ℝ u y v := fun y => by
    have hline : HasDerivAt (fun r : ℝ => y + r • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add y
    have hfd : HasFDerivAt u (fderiv ℝ u y) (y + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact (hu.differentiable (by norm_num) y).hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hline).deriv
  simp_rw [h1]
  have hfd_u : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
  have hfd2 : HasFDerivAt (fun y : ℝ^3 => fderiv ℝ u y v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ u) x)) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x (hfd_u.differentiable (by simp) x).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • v) v) (fderiv ℝ (fderiv ℝ u) x v v) 0 := by
    simpa [Function.comp_def] using hfd2.comp_hasDerivAt 0 hline
  exact hcomp.deriv.symm

private lemma contDiff_laplacian_uncurry {u : ℝ → ℝ^3 → ℂ} (hu : ContDiff ℝ ∞ (uncurry u)) :
    ContDiff ℝ ∞ (uncurry fun t x => Δ (u t) x) := by
  have heq : (uncurry fun t x => Δ (u t) x) =
      fun p : ℝ × ℝ^3 => ∑ j : Fin 3,
        fderiv ℝ (fun q : ℝ × ℝ^3 => fderiv ℝ (uncurry u) q ((0 : ℝ), single j (1 : ℝ))) p ((0 : ℝ), single j (1 : ℝ)) := by
    ext ⟨t, x⟩; dsimp only [uncurry]
    have hu_t : ContDiff ℝ 2 (u t) := (hu.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)
    rw [laplacian_eq_sum_second_coord_deriv hu_t x]; refine Finset.sum_congr rfl fun j _ => ?_
    set v : ℝ^3 := single j (1 : ℝ)
    have hd1 : ∀ y : ℝ^3, deriv (fun b : ℝ => u t (y + b • v)) 0 = fderiv ℝ (uncurry u) (t, y) ((0 : ℝ), v) := fun y => by
      have hline : HasDerivAt (fun b : ℝ => (t, y + b • v)) ((0 : ℝ), v) 0 :=
        (hasDerivAt_const (0 : ℝ) t).prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y)
      have hfd : HasFDerivAt (uncurry u) (fderiv ℝ (uncurry u) (t, y)) (t, y + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]; exact (hu.differentiable (by simp) (t, y)).hasFDerivAt
      exact (hfd.comp_hasDerivAt 0 hline).deriv
    simp_rw [hd1]
    have hcd1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ^3 => fderiv ℝ (uncurry u) q ((0 : ℝ), v)) :=
      (hu.fderiv_right (by simp)).clm_apply contDiff_const
    have hline : HasDerivAt (fun a : ℝ => (t, x + a • v)) ((0 : ℝ), v) 0 :=
      (hasDerivAt_const (0 : ℝ) t).prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    have hfd : HasFDerivAt (fun q : ℝ × ℝ^3 => fderiv ℝ (uncurry u) q ((0 : ℝ), v))
        (fderiv ℝ (fun q : ℝ × ℝ^3 => fderiv ℝ (uncurry u) q ((0 : ℝ), v)) (t, x)) (t, x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact (hcd1.differentiable (by simp) (t, x)).hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hline).deriv
  rw [heq]; refine ContDiff.sum fun j _ => ?_
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ^3 => fderiv ℝ (uncurry u) q ((0 : ℝ), single j (1 : ℝ))) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  exact (h1.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_res_of_smooth {u : ℝ → ℝ^3 → ℂ} (hu : ContDiff ℝ ∞ (uncurry u)) :
    ContDiff ℝ ∞ (uncurry fun t z =>
      I * deriv (fun r => u r z) t + Δ (u t) z - ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z) := by
  have hdt : (uncurry fun t z => deriv (fun r => u r z) t) =
      fun p : ℝ × ℝ^3 => fderiv ℝ (uncurry u) p ((1 : ℝ), (0 : ℝ^3)) := by
    ext ⟨t, z⟩
    have hline : HasDerivAt (fun r : ℝ => (r, z)) ((1 : ℝ), (0 : ℝ^3)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    exact ((hu.differentiable (by simp) (t, z)).hasFDerivAt.comp_hasDerivAt t hline).deriv
  have hcd_dt : ContDiff ℝ ∞ (uncurry fun t z => deriv (fun r => u r z) t) := by
    rw [hdt]; exact (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hcd_nl : ContDiff ℝ ∞ (uncurry fun t z => ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z) := by
    have heq : (uncurry fun t z => ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z) =
        fun p : ℝ × ℝ^3 => (uncurry u p) ^ 3 * (starRingEnd ℂ (uncurry u p)) ^ 2 := by
      ext ⟨t, z⟩; dsimp only [uncurry]
      have h1 : ((‖u t z‖ ^ 2 : ℝ) : ℂ) = u t z * starRingEnd ℂ (u t z) := by
        rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      calc ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z = (((‖u t z‖ ^ 2 : ℝ) : ℂ) ^ 2) * u t z := by push_cast; ring
        _ = (u t z * starRingEnd ℂ (u t z)) ^ 2 * u t z := by rw [h1]
        _ = u t z ^ 3 * starRingEnd ℂ (u t z) ^ 2 := by ring
    rw [heq]; exact (hu.pow 3).mul ((Complex.conjCLE.contDiff.comp hu).pow 2)
  exact ((contDiff_const.mul hcd_dt).add (contDiff_laplacian_uncurry hu)).sub hcd_nl

private lemma continuous_grad_res_of_smooth {u : ℝ → ℝ^3 → ℂ} (hu : ContDiff ℝ ∞ (uncurry u)) (k : Fin 3) :
    Continuous (uncurry (fun t y => fderiv ℝ (fun z =>
      I * deriv (fun r => u r z) t + Δ (u t) z - ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z) y (single k (1 : ℝ)))) := by
  let Res : ℝ → ℝ^3 → ℂ := fun t z =>
    I * deriv (fun r => u r z) t + Δ (u t) z - ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z
  have hcd : ContDiff ℝ ∞ (uncurry Res) := contDiff_res_of_smooth hu
  have heq : (uncurry fun t y => fderiv ℝ (Res t) y (single k (1 : ℝ))) =
      fun p : ℝ × ℝ^3 => fderiv ℝ (uncurry Res) p ((0 : ℝ), single k (1 : ℝ)) := by
    ext ⟨t, y⟩; dsimp only [uncurry]
    have hline : HasDerivAt (fun a : ℝ => (t, y + a • single k (1 : ℝ))) ((0 : ℝ), single k (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) t).prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add y)
    have hfd1 : HasFDerivAt (uncurry Res) (fderiv ℝ (uncurry Res) (t, y)) (t, y + (0 : ℝ) • single k (1 : ℝ)) := by
      rw [zero_smul, add_zero]; exact (hcd.differentiable (by simp) (t, y)).hasFDerivAt
    have h1 := (hfd1.comp_hasDerivAt (0 : ℝ) hline).deriv
    have hcd_t : ContDiff ℝ ∞ (Res t) := hcd.comp (contDiff_const.prodMk contDiff_id)
    have hline2 : HasDerivAt (fun a : ℝ => y + a • single k (1 : ℝ)) (single k (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add y
    have hfd2 : HasFDerivAt (Res t) (fderiv ℝ (Res t) y) (y + (0 : ℝ) • single k (1 : ℝ)) := by
      rw [zero_smul, add_zero]; exact (hcd_t.differentiable (by simp) y).hasFDerivAt
    have h2 := (hfd2.comp_hasDerivAt (0 : ℝ) hline2).deriv
    rw [← h2, ← h1]; rfl
  rw [heq]; exact ((hcd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous

/-- Homogeneous `(10/3, 10/3)` Strichartz and gradient Duhamel construction `(∞,2)`, `(8,12/5)`, `(10/3,10/3)`. -/
def H1 : Prop :=
  let S := SchwartzMap (ℝ^3) ℂ; let o := ENNReal.ofReal
  let U (t : ℝ) (g : ℝ^3 → ℂ) := fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
  ∃ C > (0 : ℝ),
    (∀ T > 0, ∀ ψ : S, (∫⁻ t in Icc (-T) T, ∫⁻ x, o (‖U t ψ x‖ ^ (10 / 3 : ℝ))) ^ (3 / 10 : ℝ) ≤ o C * (∫⁻ x, o (‖ψ x‖ ^ 2)) ^ (1 / 2 : ℝ)) ∧
    (∀ a b t₁, a ≤ b → t₁ ∈ Icc a b → ∀ G : ℝ → ℝ^3 → ℂ, ContinuousOn (uncurry G) (Icc a b ×ˢ univ) →
      let MG := (∫⁻ τ in Icc a b, ∫⁻ x, o (‖G τ x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)
      MG ≠ ⊤ → ∃ D : ℝ → ℝ^3 → ℂ,
        (∀ t ∈ Icc a b, Measurable (D t) ∧ MemLp (D t) 2 volume) ∧
        AEMeasurable (fun t => ∫⁻ x, o (‖D t x‖ ^ (12 / 5 : ℝ))) (volume.restrict (Icc a b)) ∧
        AEMeasurable (fun t => ∫⁻ x, o (‖D t x‖ ^ (10 / 3 : ℝ))) (volume.restrict (Icc a b)) ∧
        (∀ t ∈ Icc a b, (∫⁻ x, o (‖D t x‖ ^ 2)) ^ (1 / 2 : ℝ) ≤ o C * MG) ∧
        (∫⁻ t in Icc a b, (∫⁻ x, o (‖D t x‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ)) ^ (1 / 8 : ℝ) ≤ o C * MG ∧
        (∫⁻ t in Icc a b, ∫⁻ x, o (‖D t x‖ ^ (10 / 3 : ℝ))) ^ (3 / 10 : ℝ) ≤ o C * MG ∧
        (∀ (ψ : S) (v : ℝ^3), ∀ t ∈ Icc a b, ∫ x, star (ψ x) * D t (x + v) = ∫ τ in t₁..t, ∫ x, star (U (τ - t) ψ x) * G τ (x + v)))

/-- Small-`L^{10}` gradient Strichartz + Fatou bootstrap `(8, 12/5)` and `(∞, 2)` from weak difference-quotient Duhamel. -/
def H2 : Prop :=
  let S := SchwartzMap (ℝ^3) ℂ; let o := ENNReal.ofReal
  let U (t : ℝ) (g : ℝ^3 → ℂ) := fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
  let NL (u : ℝ → ℝ^3 → ℂ) τ x := ((‖u τ x‖ ^ 4 : ℝ) : ℂ) * u τ x
  let d (f : ℝ^3 → ℂ) j x := fderiv ℝ f x (single j 1)
  let q (f : ℝ^3 → ℂ) (j : Fin 3) (h : ℝ) x := ((h⁻¹ : ℝ) : ℂ) * (f (x + h • single j 1) - f x)
  ∃ η₀ C_g C_k : ℝ, 0 < η₀ ∧ 0 < C_g ∧ 0 < C_k ∧
    ∀ a b t₁, a ≤ b → let J := Icc a b; t₁ ∈ J → ∀ u : ℝ → ℝ^3 → ℂ,
      ContinuousOn (uncurry u) (J ×ˢ univ) → (∀ t ∈ J, ∃ f : S, u t = f) →
      (∃ M ≥ (0 : ℝ), ∀ (j : Fin 3), ∀ t ∈ J, ∫ x, ‖d (u t) j x‖ ^ 2 ≤ M) →
      ∫⁻ t in J, ∫⁻ x, o (‖u t x‖ ^ 10) ≤ o η₀ →
      ∀ (D : Fin 3 → ℝ → ℝ^3 → ℂ) (Md : ℝ≥0∞), Md ≠ ⊤ →
        let μ := volume.restrict J
        (∀ j, ∀ t ∈ J, Measurable (D j t) ∧ MemLp (D j t) 2 volume) →
        (∀ j, AEMeasurable (fun t => ∫⁻ x, o (‖D j t x‖ ^ (12 / 5 : ℝ))) μ) →
        (∀ j, AEMeasurable (fun t => ∫⁻ x, o (‖D j t x‖ ^ (10 / 3 : ℝ))) μ) →
        (∀ j, ∀ t ∈ J, (∫⁻ x, o (‖D j t x‖ ^ 2)) ^ (1 / 2 : ℝ) ≤ Md) →
        (∀ j, (∫⁻ t in J, (∫⁻ x, o (‖D j t x‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ)) ^ (1 / 8 : ℝ) ≤ Md) →
        (∀ j, (∫⁻ t in J, ∫⁻ x, o (‖D j t x‖ ^ (10 / 3 : ℝ))) ^ (3 / 10 : ℝ) ≤ Md) →
        (∀ (j : Fin 3) (h : ℝ), 0 < h → ∀ t ∈ J, ∀ ψ : S,
          ∫ x, star (ψ x) * q (u t) j h x =
            (∫ x, star (U (t₁ - t) ψ x) * q (u t₁) j h x) -
            I * (∫ τ in t₁..t, ∫ x, star (U (τ - t) ψ x) * q (NL u τ) j h x) -
            I * (∫ θ in (0 : ℝ)..1, ∫ x, star (ψ x) * D j t (x + (θ * h) • single j 1))) →
        ∀ j : Fin 3,
          ((∫⁻ t in J, (∫⁻ x, o (‖d (u t) j x‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ)) ^ (1 / 8 : ℝ) ≤
            o C_g * (o (∫ x, ‖d (u t₁) j x‖ ^ 2) ^ (1 / 2 : ℝ) + Md) + Md) ∧
          (∀ t ∈ J, o (∫ x, ‖d (u t) j x‖ ^ 2) ^ (1 / 2 : ℝ) ≤
            o C_k * (o (∫ x, ‖d (u t₁) j x‖ ^ 2) ^ (1 / 2 : ℝ) + Md) + Md)

/-- Weak difference-quotient Duhamel identity for smooth Schwartz functions with residual gradient `D`. -/
def H3 : Prop :=
  let S := SchwartzMap (ℝ^3) ℂ; let o := ENNReal.ofReal
  let U (t : ℝ) (g : ℝ^3 → ℂ) := fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
  let NL (u : ℝ → ℝ^3 → ℂ) τ x := ((‖u τ x‖ ^ 4 : ℝ) : ℂ) * u τ x
  let Res (u : ℝ → ℝ^3 → ℂ) t z := I * deriv (fun r => u r z) t + Δ (u t) z - NL u t z
  (∃ C > (0 : ℝ), ∀ f : S, ∫⁻ y, o (‖f y‖ ^ 6) ≤ o C * (o (∑ j : Fin 3, ∫ y, ‖fderiv ℝ f y (single j 1)‖ ^ 2)) ^ (3 : ℝ)) →
  (∃ C > (0 : ℝ), ∀ T > 0, ∀ ψ : S, (∫⁻ t in Icc (-T) T, ∫⁻ x, o (‖U t ψ x‖ ^ (10 / 3 : ℝ))) ^ (3 / 10 : ℝ) ≤ o C * (∫⁻ x, o (‖ψ x‖ ^ 2)) ^ (1 / 2 : ℝ)) →
  ∀ u : ℝ → ℝ^3 → ℂ, ContDiff ℝ ∞ (uncurry u) → (∀ t, ∃ h : S, u t = h) →
    (∃ w : C(ℝ, ℝ^3 →₂[volume] ℝ^3 →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (u t) y = w t y) →
    ∀ a b t₁, a ≤ b → t₁ ∈ Icc a b →
    ∫⁻ t in Icc a b, ∫⁻ x, o (‖u t x‖ ^ 10) ≠ ⊤ →
    let G k τ y := fderiv ℝ (Res u τ) y (single k 1)
    (∑ k : Fin 3, ∫⁻ t in Icc a b, ∫⁻ y, o (‖G k t y‖ ^ (10 / 7 : ℝ))) ≠ ⊤ →
    ∀ D : Fin 3 → ℝ → ℝ^3 → ℂ,
      (∀ k, ∀ t ∈ Icc a b, Measurable (D k t) ∧ MemLp (D k t) 2 volume) →
      (∀ k (ψ : S) v, ∀ t ∈ Icc a b, ∫ x, star (ψ x) * D k t (x + v) = ∫ τ in t₁..t, ∫ x, star (U (τ - t) ψ x) * G k τ (x + v)) →
      ∀ (j : Fin 3) (h : ℝ), 0 < h → ∀ t ∈ Icc a b, ∀ ψ : S,
        let e := single j (1 : ℝ)
        ∫ x, star (ψ x) * (((h⁻¹ : ℝ) : ℂ) * (u t (x + h • e) - u t x)) =
          (∫ x, star (U (t₁ - t) ψ x) * (((h⁻¹ : ℝ) : ℂ) * (u t₁ (x + h • e) - u t₁ x))) -
          I * (∫ τ in t₁..t, ∫ x, star (U (τ - t) ψ x) * (((h⁻¹ : ℝ) : ℂ) * (NL u τ (x + h • e) - NL u τ x))) -
          I * (∫ θ in (0 : ℝ)..1, ∫ x, star (ψ x) * D j t (x + (θ * h) • e))

/-- Free-wave `B8` interpolation and energy conservation for exact `LocalSchwartzSolution`. -/
def H4 : Prop :=
  let S := SchwartzMap (ℝ^3) ℂ; let o := ENNReal.ofReal
  let U (t : ℝ) (g : ℝ^3 → ℂ) := fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
  let B8s (f : ℝ^3 → ℂ) := ∫⁻ h : ℝ^3, o (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : ℝ^3, o (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)
  (∃ C > (0 : ℝ), ∀ f : S, ∫⁻ y, o (‖f y‖ ^ 6) ≤ o C * (o (∑ j : Fin 3, ∫ y, ‖fderiv ℝ f y (single j 1)‖ ^ 2)) ^ (3 : ℝ)) →
  (∀ E₀ > (0 : ℝ), ∃ C_u > (0 : ℝ), ∀ l > 0, ∀ t₀ ∈ Icc (-l) l, ∀ f₁ f₂ g₁ g₂ : S,
    (∀ y, f₁ y - f₂ y = g₁ y + g₂ y) → energy f₁ ≤ E₀ → energy f₂ ≤ 2 * E₀ →
    ∫⁻ t in Icc (-l) l, B8s (U (t - t₀) (fun z => g₁ z + g₂ z)) ≤
      o (C_u * ((∫ t : ℝ, ∫ y, ‖U t g₁ y‖ ^ 10) + (∫ t : ℝ, ∫ y, ‖U t g₂ y‖ ^ 10)) ^ (2 / 5 : ℝ))) ∧
  (∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ t₁ t₂, t₁ ∈ Icc (-l) l → t₂ ∈ Icc (-l) l → energy (s.u t₁) = energy (s.u t₂))

section Main

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R4_H2_R1.H2 := by
  intro h1 h2 h3 h4 ⟨C_emb, hCemb, hsob, hpoinc⟩ E₀ L₀ hE₀ hL₀
  obtain ⟨C_d, hCd, hh10, hgrad⟩ := h1
  obtain ⟨η₀, C_g, C_k, hη₀, hCg, hCk, hboot⟩ := h2
  have hduh_gen := h3 ⟨C_emb, hCemb, hsob⟩ ⟨C_d, hCd, hh10⟩
  obtain ⟨hfree_all, henergy_cons⟩ := h4 ⟨C_emb, hCemb, hsob⟩
  obtain ⟨C_u, hCu, hfree⟩ := hfree_all E₀ hE₀
  obtain ⟨N0, hN0⟩ := exists_nat_ge (2 * L₀ / η₀)
  let K_seq : ℕ → ℝ := Nat.rec (4 * E₀) (fun _ K => (2 * C_k ^ 2 + 1) * K + 2 * ((C_k + 1) * C_d) ^ 2 + 1)
  have hK_mono : ∀ m, 0 ≤ K_seq m ∧ K_seq m ≤ K_seq (m + 1) := by
    intro m; induction m with
    | zero =>
      refine ⟨by dsimp [K_seq]; linarith, ?_⟩
      dsimp [K_seq]
      nlinarith [sq_nonneg C_k, sq_nonneg ((C_k + 1) * C_d), hE₀]
    | succ k ih =>
      have hk1 : 0 ≤ K_seq (k + 1) := ih.1.trans ih.2
      refine ⟨hk1, ?_⟩
      dsimp [K_seq]
      nlinarith [sq_nonneg C_k, sq_nonneg ((C_k + 1) * C_d), hk1]
  have hK_le : ∀ {m₁ m₂}, m₁ ≤ m₂ → K_seq m₁ ≤ K_seq m₂ := by
    intro m₁ m₂ h; induction h with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hK_mono _).2
  set K_max : ℝ := K_seq (N0 + 1)
  have hKmax_pos : 0 < K_max := by
    have h0 : 0 < K_seq 0 := by dsimp [K_seq]; linarith
    exact lt_of_lt_of_le h0 (hK_le (Nat.zero_le (N0 + 1)))
  set B_step : ℝ := 3 ^ 13 * C_emb * (C_g * (Real.sqrt K_max + C_d) + C_d) ^ 8
  have hBstep_nn : 0 ≤ B_step := by positivity
  set M₆ : ℝ := max ((3 / 2) * K_max) (2 * ((N0 + 1 : ℕ) : ℝ) * B_step) + 1
  have hM6_pos : 0 < M₆ := by dsimp only [M₆]; positivity
  refine ⟨M₆, hM6_pos, C_u, hCu, ?_, hfree, henergy_cons⟩
  intro l hl u0 ⟨hu0_cd, hu0_s, ⟨wC0, hwC0⟩⟩ t₀ ht₀ hE_t0 hL10_u0 hEres_u0
  let R3 := EuclideanSpace ℝ (Fin 3)
  let Res : ℝ → R3 → ℂ := fun t z => I * deriv (fun r => u0 r z) t + Δ (u0 t) z - ((‖u0 t z‖ ^ 4 : ℝ) : ℂ) * u0 t z
  let G : Fin 3 → ℝ → R3 → ℂ := fun k τ y => fderiv ℝ (Res τ) y (single k 1)
  let B8s : (R3 → ℂ) → ℝ≥0∞ := fun f =>
    ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)
  -- Uniform gradient L^2 bound on [-l, l] from wC0 (qualitative Mgrad for H2)
  have hw_cont : Continuous (fun t : ℝ => ‖wC0 t‖ ^ 2) := (wC0.continuous.norm).pow 2
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-l) l) hw_cont.continuousOn
  set Mgrad : ℝ := max M0 0
  have hMgrad : ∀ (j : Fin 3) (t : ℝ), t ∈ Icc (-l) l → ∫ x : R3, ‖fderiv ℝ (u0 t) x (single j 1)‖ ^ 2 ≤ Mgrad := by
    intro j t ht
    obtain ⟨f, hf⟩ := hu0_s t
    have h1 : Integrable (fun x : R3 => ‖fderiv ℝ (u0 t) x (single j 1)‖ ^ 2) volume := by
      rw [hf]; exact ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).memLp 2 volume).norm.integrable_sq
    have h2 : Integrable (fun x : R3 => ‖(wC0 t : R3 → R3 →L[ℝ] ℂ) x‖ ^ 2) volume := (Lp.memLp (wC0 t)).norm.integrable_sq
    have hae : ∀ᵐ x ∂volume, ‖fderiv ℝ (u0 t) x (single j 1)‖ ^ 2 ≤ ‖(wC0 t : R3 → R3 →L[ℝ] ℂ) x‖ ^ 2 := by
      filter_upwards [hwC0 t] with x hx
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2; rw [hx]
      simpa [EuclideanSpace.norm_single] using ContinuousLinearMap.le_opNorm ((wC0 t : R3 → R3 →L[ℝ] ℂ) x) (single j 1)
    have hsq : ∫ x : R3, ‖(wC0 t : R3 → R3 →L[ℝ] ℂ) x‖ ^ 2 = ‖wC0 t‖ ^ 2 := by
      have he : eLpNorm (wC0 t : R3 → R3 →L[ℝ] ℂ) 2 volume =
          (∫⁻ x : R3, ENNReal.ofReal (‖(wC0 t : R3 → R3 →L[ℝ] ℂ) x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        congr 1; refine lintegral_congr fun x => by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
      rw [Lp.norm_def, ← ENNReal.toReal_pow, he, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
        ← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun _ => sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    have hle1 : ∫ x : R3, ‖fderiv ℝ (u0 t) x (single j 1)‖ ^ 2 ≤ ‖wC0 t‖ ^ 2 := by rw [← hsq]; exact integral_mono_ae h1 h2 hae
    have hb' := hM0 t ht; rw [Real.norm_of_nonneg (sq_nonneg _)] at hb'
    exact hle1.trans (hb'.trans (le_max_left _ _))
  -- Residual bound on [-l, l]: each MG k ≤ 1!
  have hsum_le1 : ∑ k : Fin 3, ∫⁻ t in Icc (-l) l, ∫⁻ y : R3, ENNReal.ofReal (‖G k t y‖ ^ (10 / 7 : ℝ)) ≤ 1 := by
    have hp := ENNReal.rpow_le_rpow hEres_u0 (by norm_num : (0 : ℝ) ≤ 5 / 28)
    rw [← ENNReal.rpow_mul, show (28 / 5 : ℝ) * (5 / 28) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_one, ENNReal.one_rpow] at hp
    exact hp
  -- Initial bound at t₀: ∀ j, ∫ x, ‖∂_j (u0 t₀) x‖^2 ≤ 4 * E₀ = K_seq 0!
  have hkin_t0 : ∀ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u0 t₀) x (single j 1)‖ ^ 2 ≤ K_seq 0 := by
    intro j
    obtain ⟨f, hf⟩ := hu0_s t₀
    have hkin_int : Integrable (fun y : R3 => (1 / 2 : ℝ) * ∑ k : Fin 3, ‖fderiv ℝ (u0 t₀) y (single k 1)‖ ^ 2) volume := by
      rw [hf]
      refine Integrable.const_mul (integrable_finsetSum _ fun k _ => ?_) (1 / 2)
      exact ((SchwartzMap.evalCLM ℝ R3 ℂ (single k 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).memLp 2 volume).norm.integrable_sq
    have h6_int : Integrable (fun y : R3 => (1 / 6 : ℝ) * ‖u0 t₀ y‖ ^ 6) volume := by
      rw [hf]; exact (by simpa [Real.rpow_ofNat] using (f.memLp 6 volume).integrable_norm_rpow (by norm_num) (by norm_num) : Integrable (fun y : R3 => ‖f y‖ ^ 6) volume).const_mul (1 / 6)
    have hle_E : (1 / 2 : ℝ) * ∑ k : Fin 3, ∫ y : R3, ‖fderiv ℝ (u0 t₀) y (single k 1)‖ ^ 2 ≤ energy (u0 t₀) := by
      unfold energy
      rw [integral_add hkin_int h6_int, integral_const_mul (1 / 2),
        integral_finsetSum _ fun k _ => by
          rw [hf]; exact ((SchwartzMap.evalCLM ℝ R3 ℂ (single k 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).memLp 2 volume).norm.integrable_sq]
      linarith [integral_nonneg (μ := volume) (f := fun y : R3 => (1 / 6 : ℝ) * ‖u0 t₀ y‖ ^ 6) fun _ => by positivity]
    have hsingle : ∫ y : R3, ‖fderiv ℝ (u0 t₀) y (single j 1)‖ ^ 2 ≤ ∑ k : Fin 3, ∫ y : R3, ‖fderiv ℝ (u0 t₀) y (single k 1)‖ ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin 3 => ∫ y : R3, ‖fderiv ℝ (u0 t₀) y (single k 1)‖ ^ 2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)
    dsimp [K_seq]; linarith
  -- One-step lemma on any subinterval [c, d] ⊆ [-l, l] with L10 c d u0 ≤ ofR η₀ and t₁ ∈ [c, d]!
  have hstep : ∀ (c d t₁ : ℝ) (m : ℕ), -l ≤ c → c ≤ d → d ≤ l → t₁ ∈ Icc c d → m ≤ N0 →
      ∫⁻ t in Icc c d, ∫⁻ y : R3, ENNReal.ofReal (‖u0 t y‖ ^ 10) ≤ ENNReal.ofReal η₀ →
      (∀ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u0 t₁) x (single j 1)‖ ^ 2 ≤ K_seq m) →
      (∀ t ∈ Icc c d, ∀ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u0 t) x (single j 1)‖ ^ 2 ≤ K_seq (m + 1)) ∧
      ∫⁻ t in Icc c d, B8s (u0 t) ≤ ENNReal.ofReal B_step := by
    intro c d t₁ m hc hcd hd ht₁ hm hL10_cd hK_t1
    have hsub : Icc c d ⊆ Icc (-l) l := Icc_subset_Icc hc hd
    have hsum_cd : ∑ k : Fin 3, ∫⁻ t in Icc c d, ∫⁻ y : R3, ENNReal.ofReal (‖G k t y‖ ^ (10 / 7 : ℝ)) ≤ 1 :=
      (Finset.sum_le_sum fun k _ => lintegral_mono_set hsub).trans hsum_le1
    have hMG_le1 : ∀ k : Fin 3, (∫⁻ τ in Icc c d, ∫⁻ y : R3, ENNReal.ofReal (‖G k τ y‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ) ≤ 1 := fun k => by
      have hk : ∫⁻ τ in Icc c d, ∫⁻ y : R3, ENNReal.ofReal (‖G k τ y‖ ^ (10 / 7 : ℝ)) ≤ 1 :=
        (Finset.single_le_sum (f := fun j : Fin 3 => ∫⁻ τ in Icc c d, ∫⁻ y : R3, ENNReal.ofReal (‖G j τ y‖ ^ (10 / 7 : ℝ)))
          (fun _ _ => zero_le) (Finset.mem_univ k)).trans hsum_cd
      exact (ENNReal.rpow_le_rpow hk (by norm_num)).trans (le_of_eq (ENNReal.one_rpow (7 / 10 : ℝ)))
    choose D hD_mm hD_am12 hD_am10 hD_L2 hD_ret8 hD_ret10 hD_weak using fun k : Fin 3 =>
      hgrad c d t₁ hcd ht₁ (G k) (continuous_grad_res_of_smooth hu0_cd k).continuousOn
        (lt_of_le_of_lt (hMG_le1 k) ENNReal.one_lt_top).ne
    have hduh := hduh_gen u0 hu0_cd hu0_s ⟨wC0, hwC0⟩ c d t₁ hcd ht₁
      (lt_of_le_of_lt hL10_cd ENNReal.ofReal_lt_top).ne
      (lt_of_le_of_lt hsum_cd ENNReal.one_lt_top).ne D hD_mm hD_weak
    have hbd := hboot c d t₁ hcd ht₁ u0 hu0_cd.continuous.continuousOn (fun t _ => hu0_s t)
      ⟨Mgrad, le_max_right _ _, fun j t ht => hMgrad j t (hsub ht)⟩ hL10_cd
      D (ENNReal.ofReal C_d) ENNReal.ofReal_ne_top
      hD_mm hD_am12 hD_am10
      (fun k t ht => (hD_L2 k t ht).trans ((mul_le_mul' le_rfl (hMG_le1 k)).trans (mul_one _).le))
      (fun k => (hD_ret8 k).trans ((mul_le_mul' le_rfl (hMG_le1 k)).trans (mul_one _).le))
      (fun k => (hD_ret10 k).trans ((mul_le_mul' le_rfl (hMG_le1 k)).trans (mul_one _).le))
      hduh
    have hKm_nn : 0 ≤ K_seq m := (hK_mono m).1
    constructor
    · intro t ht j
      have h1 := (hbd j).2 t ht
      have hB0 : ENNReal.ofReal (∫ x : R3, ‖fderiv ℝ (u0 t₁) x (single j 1)‖ ^ 2) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (Real.sqrt (K_seq m)) := by
        rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hKm_nn (by norm_num)]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hK_t1 j)) (by norm_num)
      have hle_e : ENNReal.ofReal (∫ x : R3, ‖fderiv ℝ (u0 t) x (single j 1)‖ ^ 2) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C_k * Real.sqrt (K_seq m) + (C_k + 1) * C_d) := by
        refine h1.trans ((add_le_add (mul_le_mul' le_rfl (add_le_add hB0 le_rfl)) le_rfl).trans (le_of_eq ?_))
        rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) hCd.le, ← ENNReal.ofReal_mul hCk.le,
          ← ENNReal.ofReal_add (by positivity) hCd.le]; congr 1; ring
      have hsq := ENNReal.rpow_le_rpow hle_e (by norm_num : (0 : ℝ) ≤ 2)
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two] at hsq
      have hr := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsq
      have h2 : (C_k * Real.sqrt (K_seq m) + (C_k + 1) * C_d) ^ 2 ≤ K_seq (m + 1) := by
        have hsq_k : (Real.sqrt (K_seq m)) ^ 2 = K_seq m := Real.sq_sqrt hKm_nn
        dsimp [K_seq]
        nlinarith [sq_nonneg (C_k * Real.sqrt (K_seq m) - (C_k + 1) * C_d), hKm_nn]
      exact hr.trans h2
    · -- B8 c d u0 ≤ ofR B_step via FTC + hpoinc + (hbd j).1!
      have hB8s_pt : ∀ t ∈ Icc c d, B8s (u0 t) ≤ ENNReal.ofReal (3 ^ 12 * C_emb) *
          ∑ k : Fin 3, (∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single k 1)‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ) := fun t _ => by
        obtain ⟨f, hf⟩ := hu0_s t
        let G0 : R3 → ℝ≥0∞ := fun y => ∑ k : Fin 3, ENNReal.ofReal ‖fderiv ℝ (u0 t) y (single k 1)‖
        have hfm : Measurable (u0 t) := by rw [hf]; exact f.continuous.measurable
        have hGm : Measurable G0 := Finset.measurable_sum _ fun k _ => by
          rw [hf]; exact ((((f.smooth ⊤).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.norm).measurable.ennreal_ofReal
        have hftc : ∀ h : R3, ∀ᵐ y ∂volume, ENNReal.ofReal ‖u0 t (y + h) - u0 t y‖ ≤
            ENNReal.ofReal ‖h‖ * ∫⁻ θ in Icc (0 : ℝ) 1, G0 (y + θ • h) := fun h => Eventually.of_forall fun y => by
          have hder : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun r : ℝ => u0 t (y + r • h)) (∑ k : Fin 3, ((h k : ℝ) : ℂ) * fderiv ℝ (u0 t) (y + θ • h) (single k 1)) θ := fun θ _ => by
            have hl : HasDerivAt (fun r : ℝ => y + r • h) h θ := by simpa using ((hasDerivAt_id θ).smul_const h).const_add y
            have h1 := (by rw [hf]; exact ((f.smooth ⊤).differentiable (by simp) (y + θ • h)).hasFDerivAt : HasFDerivAt (u0 t) (fderiv ℝ (u0 t) (y + θ • h)) (y + θ • h)).comp_hasDerivAt θ hl
            have hh_sum : h = ∑ k : Fin 3, h k • single k (1 : ℝ) := by
              rw [Fin.sum_univ_three]; ext i; fin_cases i <;> simp [EuclideanSpace.single_apply]
            have hfd : fderiv ℝ (u0 t) (y + θ • h) h = ∑ k : Fin 3, ((h k : ℝ) : ℂ) * fderiv ℝ (u0 t) (y + θ • h) (single k 1) := by
              conv_lhs => arg 2; rw [hh_sum]
              rw [map_sum]; refine Finset.sum_congr rfl fun k _ => by rw [map_smul, Complex.real_smul]
            rwa [hfd] at h1
          have hcont_d : Continuous (fun θ : ℝ => ∑ k : Fin 3, ((h k : ℝ) : ℂ) * fderiv ℝ (u0 t) (y + θ • h) (single k 1)) := by
            rw [hf]
            exact continuous_finset_sum _ fun k _ => continuous_const.mul
              ((((((f.smooth ⊤).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous).comp
                (continuous_const.add ((continuous_id.smul continuous_const) : Continuous (fun θ : ℝ => θ • h)))))
          have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont_d.intervalIntegrable 0 1)
          simp only [one_smul, zero_smul, add_zero] at hi
          rw [← hi, intervalIntegral.integral_of_le zero_le_one]
          have hint_r : IntegrableOn (fun θ : ℝ => ‖h‖ * ∑ k : Fin 3, ‖fderiv ℝ (u0 t) (y + θ • h) (single k 1)‖) (Ioc (0 : ℝ) 1) volume := by
            have hc : Continuous (fun θ : ℝ => ‖h‖ * ∑ k : Fin 3, ‖fderiv ℝ (u0 t) (y + θ • h) (single k 1)‖) := by
              rw [hf]
              exact continuous_const.mul (continuous_finset_sum _ fun k _ =>
                ((((((f.smooth ⊤).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous).comp
                  (continuous_const.add ((continuous_id.smul continuous_const) : Continuous (fun θ : ℝ => θ • h)))).norm))
            exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
          have hnorm_le : ‖∫ θ in Ioc (0 : ℝ) 1, ∑ k : Fin 3, ((h k : ℝ) : ℂ) * fderiv ℝ (u0 t) (y + θ • h) (single k 1)‖ ≤
              ∫ θ in Ioc (0 : ℝ) 1, ‖h‖ * ∑ k : Fin 3, ‖fderiv ℝ (u0 t) (y + θ • h) (single k 1)‖ := by
            refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_r (Eventually.of_forall fun θ => ?_))
            dsimp only; refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) h k) (norm_nonneg _)
          refine (ENNReal.ofReal_le_ofReal hnorm_le).trans ?_
          rw [ofReal_integral_eq_lintegral_ofReal hint_r (Eventually.of_forall fun _ => by positivity), Measure.restrict_congr_set Ioc_ae_eq_Icc]
          have hfn : (fun θ : ℝ => ENNReal.ofReal (‖h‖ * ∑ k : Fin 3, ‖fderiv ℝ (u0 t) (y + θ • h) (single k 1)‖)) =
              fun θ : ℝ => ENNReal.ofReal ‖h‖ * G0 (y + θ • h) := by
            ext θ; dsimp only [G0]; rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
          rw [hfn, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (hpoinc (u0 t) G0 hfm hGm hftc).trans ?_
        have hpt_y : ∀ y : R3, (G0 y) ^ (12 / 5 : ℝ) ≤
            ENNReal.ofReal ((3 : ℝ) ^ (12 / 5 : ℝ)) * ∑ k : Fin 3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single k 1)‖ ^ (12 / 5 : ℝ)) := fun y => by
          refine (fin3_sum_rpow_le (fun k => ENNReal.ofReal ‖fderiv ℝ (u0 t) y (single k 1)‖) (by norm_num)).trans (le_of_eq ?_)
          congr 1; exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
        have hint_y : ∫⁻ y : R3, (G0 y) ^ (12 / 5 : ℝ) ≤
            ENNReal.ofReal ((3 : ℝ) ^ (12 / 5 : ℝ)) * ∑ k : Fin 3, ∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single k 1)‖ ^ (12 / 5 : ℝ)) := by
          refine (lintegral_mono hpt_y).trans ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun k _ => by
            rw [hf]; exact ((((((f.smooth ⊤).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.norm).rpow_const fun _ => Or.inr (by norm_num)).measurable.ennreal_ofReal)]
        have hp := ENNReal.rpow_le_rpow hint_y (by norm_num : (0 : ℝ) ≤ 10 / 3)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← rpow_mul (by norm_num), show (12 / 5 : ℝ) * (10 / 3) = 8 by norm_num, Real.rpow_ofNat] at hp
        have h3 := fin3_sum_rpow_le (fun k => ∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single k 1)‖ ^ (12 / 5 : ℝ))) (by norm_num : (0 : ℝ) ≤ 10 / 3)
        have h3_12 : (3 : ℝ) ^ 8 * (3 : ℝ) ^ (10 / 3 : ℝ) ≤ (3 : ℝ) ^ 12 := by
          calc (3 : ℝ) ^ 8 * (3 : ℝ) ^ (10 / 3 : ℝ) ≤ (3 : ℝ) ^ 8 * (3 : ℝ) ^ (4 : ℝ) :=
                mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity)
            _ = (3 : ℝ) ^ 12 := by rw [rpow_ofNat]; norm_num
        have hstep3 : ENNReal.ofReal ((3 : ℝ) ^ 8) * (ENNReal.ofReal ((3 : ℝ) ^ (10 / 3 : ℝ)) *
            ∑ k : Fin 3, (∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single k 1)‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ)) ≤
            ENNReal.ofReal ((3 : ℝ) ^ 12) * ∑ k : Fin 3, (∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single k 1)‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; exact mul_le_mul' (ENNReal.ofReal_le_ofReal h3_12) le_rfl
        refine (mul_le_mul' le_rfl (hp.trans ((mul_le_mul' le_rfl h3).trans hstep3))).trans (le_of_eq ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_mul hCemb.le, mul_comm C_emb]
      have hgj_am : ∀ k : Fin 3, AEMeasurable (fun t : ℝ =>
          (∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single k 1)‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ)) (volume.restrict (Icc c d)) := fun k => by
        have hfd_c : Continuous (fun p : ℝ × R3 => fderiv ℝ (uncurry u0) p ((0 : ℝ), single k 1)) :=
          ((hu0_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
        have heq_fd : ∀ (t : ℝ) (y : R3), fderiv ℝ (u0 t) y (single k 1) = fderiv ℝ (uncurry u0) (t, y) ((0 : ℝ), single k 1) := fun t y => by
          have hl : HasDerivAt (fun a : ℝ => (t, y + a • single k (1 : ℝ))) ((0 : ℝ), single k 1) 0 :=
            (hasDerivAt_const (0 : ℝ) t).prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add y)
          have hf1 : HasFDerivAt (uncurry u0) (fderiv ℝ (uncurry u0) (t, y)) ((fun a : ℝ => (t, y + a • single k (1 : ℝ))) 0) := by
            simpa [zero_smul, add_zero] using (hu0_cd.differentiable (by simp) (t, y)).hasFDerivAt
          have h1 := (hf1.comp_hasDerivAt (0 : ℝ) hl).deriv
          have hcd_t : ContDiff ℝ ∞ (u0 t) := hu0_cd.comp (contDiff_const.prodMk contDiff_id)
          have hl2 : HasDerivAt (fun a : ℝ => y + a • single k (1 : ℝ)) (single k 1) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add y
          have hf2 : HasFDerivAt (u0 t) (fderiv ℝ (u0 t) y) ((fun a : ℝ => y + a • single k (1 : ℝ)) 0) := by
            simpa [zero_smul, add_zero] using (hcd_t.differentiable (by simp) y).hasFDerivAt
          have h2 := (hf2.comp_hasDerivAt (0 : ℝ) hl2).deriv
          rw [← h2, ← h1]; rfl
        have hm : Measurable (fun t : ℝ => (∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (uncurry u0) (t, y) ((0 : ℝ), single k 1)‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ)) :=
          ((hfd_c.norm.rpow_const (p := (12 / 5 : ℝ)) fun _ => Or.inr (by norm_num)).measurable.ennreal_ofReal.lintegral_prod_right' (ν := volume)).pow_const (10 / 3 : ℝ)
        exact hm.aemeasurable.congr (Eventually.of_forall fun t => by dsimp only; simp_rw [← heq_fd])
      refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hB8s_pt)).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun k _ => hgj_am k]
      have hterm : ∀ k : Fin 3, ∫⁻ t in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single k 1)‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ) ≤
          ENNReal.ofReal ((C_g * (Real.sqrt K_max + C_d) + C_d) ^ 8) := fun k => by
        have h1 := (hbd k).1
        have hKm_le : K_seq m ≤ K_max := hK_le (Nat.le_succ_of_le hm)
        have hB0 : ENNReal.ofReal (∫ x : R3, ‖fderiv ℝ (u0 t₁) x (single k 1)‖ ^ 2) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt K_max) := by
          rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hKmax_pos.le (by norm_num)]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ((hK_t1 k).trans hKm_le)) (by norm_num)
        have hle1 : (∫⁻ t in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (u0 t) y (single k 1)‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ)) ^ (1 / 8 : ℝ) ≤
            ENNReal.ofReal (C_g * (Real.sqrt K_max + C_d) + C_d) := by
          refine h1.trans ((add_le_add (mul_le_mul' le_rfl (add_le_add hB0 le_rfl)) le_rfl).trans (le_of_eq ?_))
          rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) hCd.le, ← ENNReal.ofReal_mul hCg.le,
            ← ENNReal.ofReal_add (by positivity) hCd.le]
        have hp8 := ENNReal.rpow_le_rpow hle1 (by norm_num : (0 : ℝ) ≤ 8)
        rwa [← ENNReal.rpow_mul, show (1 / 8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_ofNat] at hp8
      refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => hterm k)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [B_step]; ring
  -- AEMeasurable of t ↦ ∫⁻ y, ofR (‖u0 t y‖^10) on [-l, l]
  have hL10_am : AEMeasurable (fun t : ℝ => ∫⁻ y : R3, ENNReal.ofReal (‖u0 t y‖ ^ 10)) (volume.restrict (Icc (-l) l)) :=
    ((hu0_cd.continuous.norm.pow 10).measurable.ennreal_ofReal.lintegral_prod_right').aemeasurable.mono_measure Measure.restrict_le_self
  have h2L0_le : ENNReal.ofReal (2 * L₀) ≤ ENNReal.ofReal (((N0 + 1 : ℕ) : ℝ) * η₀) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 2 * L₀ ≤ (N0 : ℝ) * η₀ := (div_le_iff₀ hη₀).mp hN0
    push_cast; nlinarith
  -- Forward chop on [t₀, l]
  obtain ⟨tf, htf0, htfl, htf_mono, htf_int⟩ := chop_Icc_lintegral hL10_am hη₀ N0 t₀ l ht₀.1 ht₀.2 le_rfl
    ((lintegral_mono_set (Icc_subset_Icc ht₀.1 le_rfl)).trans (hL10_u0.trans h2L0_le))
  have htf_mem : ∀ k : Fin (N0 + 2), tf k ∈ Icc (-l) l := by
    have hge : ∀ k : Fin (N0 + 2), t₀ ≤ tf k := fun k => by
      obtain ⟨m, hm⟩ := k
      induction m with
      | zero => exact htf0.symm.le
      | succ r ih => exact (ih (Nat.lt_of_succ_lt hm)).trans (htf_mono ⟨r, Nat.lt_of_succ_lt_succ hm⟩)
    have hle : ∀ k : Fin (N0 + 2), tf k ≤ l := by
      have hrev : ∀ q : ℕ, (hq : q ≤ N0 + 1) → tf ⟨N0 + 1 - q, by omega⟩ ≤ l := fun q => by
        induction q with
        | zero => intro _; exact htfl.le
        | succ s ihs =>
          intro hs
          have h1 := htf_mono ⟨N0 - s, by omega⟩
          have h2 : (⟨N0 - s, by omega⟩ : Fin (N0 + 1)).succ = ⟨N0 + 1 - s, by omega⟩ := by ext; dsimp; omega
          have h3 : (⟨N0 - s, by omega⟩ : Fin (N0 + 1)).castSucc = ⟨N0 + 1 - (s + 1), by omega⟩ := by ext; dsimp; omega
          rw [h2, h3] at h1
          exact h1.trans (ihs (Nat.le_of_succ_le hs))
      intro ⟨m, hm⟩
      have h1 := hrev (N0 + 1 - m) (by omega)
      have heq : (⟨N0 + 1 - (N0 + 1 - m), by omega⟩ : Fin (N0 + 2)) = ⟨m, hm⟩ := by ext; dsimp; omega
      rwa [heq] at h1
    exact fun k => ⟨ht₀.1.trans (hge k), hle k⟩
  have hfwd : ∀ m : ℕ, (hm : m ≤ N0 + 1) →
      (∀ t ∈ Icc t₀ (tf ⟨m, Nat.lt_succ_of_le hm⟩), ∀ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u0 t) x (single j 1)‖ ^ 2 ≤ K_seq m) ∧
      ∫⁻ t in Icc t₀ (tf ⟨m, Nat.lt_succ_of_le hm⟩), B8s (u0 t) ≤ ENNReal.ofReal ((m : ℝ) * B_step) := by
    intro m; induction m with
    | zero =>
      intro _
      rw [show tf ⟨0, _⟩ = t₀ from htf0]
      refine ⟨fun t ht j => ?_, by rw [lintegral_Icc_self_zero]; simp⟩
      have heq : t = t₀ := le_antisymm ht.2 ht.1; subst heq; exact hkin_t0 j
    | succ r ih =>
      intro hr
      have hr0 : r ≤ N0 := Nat.le_of_succ_le_succ hr
      obtain ⟨ihK, ihB⟩ := ih (Nat.le_of_succ_le hr)
      set k1 : Fin (N0 + 2) := ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩
      set k2 : Fin (N0 + 2) := ⟨r + 1, Nat.lt_succ_of_le hr⟩
      have hle1 : t₀ ≤ tf k1 := by
        have h0 := htf_mem k1
        have hrec : ∀ p : ℕ, (hp : p ≤ N0 + 1) → t₀ ≤ tf ⟨p, Nat.lt_succ_of_le hp⟩ := fun p => by
          induction p with
          | zero => intro _; exact htf0.symm.le
          | succ q ihq => intro hq; exact (ihq (Nat.le_of_succ_le hq)).trans (htf_mono ⟨q, Nat.lt_of_succ_lt_succ (Nat.lt_succ_of_le hq)⟩)
        exact hrec r (Nat.le_of_succ_le hr)
      have hle2 : tf k1 ≤ tf k2 := htf_mono ⟨r, Nat.lt_succ_of_le hr0⟩
      obtain ⟨hK_step, hB_step⟩ := hstep (tf k1) (tf k2) (tf k1) r (htf_mem k1).1 hle2 (htf_mem k2).2 ⟨le_rfl, hle2⟩ hr0
        (htf_int ⟨r, Nat.lt_succ_of_le hr0⟩) (ihK (tf k1) ⟨hle1, le_rfl⟩)
      refine ⟨fun t ht j => ?_, ?_⟩
      · by_cases htr : t ≤ tf k1
        · exact (ihK t ⟨ht.1, htr⟩ j).trans (hK_mono r).2
        · exact hK_step t ⟨le_of_not_ge htr, ht.2⟩ j
      · rw [lintegral_Icc_split hle1 hle2]
        refine (add_le_add ihB hB_step).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_add (by positivity) hBstep_nn]; congr 1; push_cast; ring
  -- Backward chop on [-l, t₀]
  obtain ⟨tb, htb0, htbl, htb_mono, htb_int⟩ := chop_Icc_lintegral hL10_am hη₀ N0 (-l) t₀ le_rfl ht₀.1 ht₀.2
    ((lintegral_mono_set (Icc_subset_Icc le_rfl ht₀.2)).trans (hL10_u0.trans h2L0_le))
  have htb_mem : ∀ k : Fin (N0 + 2), tb k ∈ Icc (-l) l := by
    have hge : ∀ k : Fin (N0 + 2), -l ≤ tb k := fun k => by
      obtain ⟨m, hm⟩ := k
      induction m with
      | zero => exact htb0.symm.le
      | succ r ih => exact (ih (Nat.lt_of_succ_lt hm)).trans (htb_mono ⟨r, Nat.lt_of_succ_lt_succ hm⟩)
    have hle : ∀ k : Fin (N0 + 2), tb k ≤ t₀ := by
      have hrev : ∀ q : ℕ, (hq : q ≤ N0 + 1) → tb ⟨N0 + 1 - q, by omega⟩ ≤ t₀ := fun q => by
        induction q with
        | zero => intro _; exact htbl.le
        | succ s ihs =>
          intro hs
          have h1 := htb_mono ⟨N0 - s, by omega⟩
          have h2 : (⟨N0 - s, by omega⟩ : Fin (N0 + 1)).succ = ⟨N0 + 1 - s, by omega⟩ := by ext; dsimp; omega
          have h3 : (⟨N0 - s, by omega⟩ : Fin (N0 + 1)).castSucc = ⟨N0 + 1 - (s + 1), by omega⟩ := by ext; dsimp; omega
          rw [h2, h3] at h1
          exact h1.trans (ihs (Nat.le_of_succ_le hs))
      intro ⟨m, hm⟩
      have h1 := hrev (N0 + 1 - m) (by omega)
      have heq : (⟨N0 + 1 - (N0 + 1 - m), by omega⟩ : Fin (N0 + 2)) = ⟨m, hm⟩ := by ext; dsimp; omega
      rwa [heq] at h1
    exact fun k => ⟨hge k, (hle k).trans ht₀.2⟩
  have hbwd : ∀ m : ℕ, (hm : m ≤ N0 + 1) →
      (∀ t ∈ Icc (tb ⟨N0 + 1 - m, by omega⟩) t₀, ∀ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u0 t) x (single j 1)‖ ^ 2 ≤ K_seq m) ∧
      ∫⁻ t in Icc (tb ⟨N0 + 1 - m, by omega⟩) t₀, B8s (u0 t) ≤ ENNReal.ofReal ((m : ℝ) * B_step) := by
    intro m; induction m with
    | zero =>
      intro _
      have hlast : tb ⟨N0 + 1 - 0, by omega⟩ = t₀ := htbl
      rw [hlast]
      refine ⟨fun t ht j => ?_, by rw [lintegral_Icc_self_zero]; simp⟩
      have heq : t = t₀ := le_antisymm ht.2 ht.1; subst heq; exact hkin_t0 j
    | succ r ih =>
      intro hr
      have hr0 : r ≤ N0 := Nat.le_of_succ_le_succ hr
      obtain ⟨ihK, ihB⟩ := ih (Nat.le_of_succ_le hr)
      set k1 : Fin (N0 + 2) := ⟨N0 - r, by omega⟩
      set k2 : Fin (N0 + 2) := ⟨N0 + 1 - r, by omega⟩
      have hk1_eq : (⟨N0 + 1 - (r + 1), by omega⟩ : Fin (N0 + 2)) = k1 := by ext; dsimp [k1]; omega
      have hle1 : tb k1 ≤ tb k2 := by
        have hstep_i := htb_mono ⟨N0 - r, by omega⟩
        have hsucc_eq : (⟨N0 - r, by omega⟩ : Fin (N0 + 1)).succ = k2 := by ext; dsimp [k2]; omega
        rwa [hsucc_eq] at hstep_i
      have hle2 : tb k2 ≤ t₀ := by
        have hrev : ∀ q : ℕ, (hq : q ≤ N0 + 1) → tb ⟨N0 + 1 - q, by omega⟩ ≤ t₀ := fun q => by
          induction q with
          | zero => intro _; exact htbl.le
          | succ s ihs =>
            intro hs
            have h1 := htb_mono ⟨N0 - s, by omega⟩
            have h2 : (⟨N0 - s, by omega⟩ : Fin (N0 + 1)).succ = ⟨N0 + 1 - s, by omega⟩ := by ext; dsimp; omega
            have h3 : (⟨N0 - s, by omega⟩ : Fin (N0 + 1)).castSucc = ⟨N0 + 1 - (s + 1), by omega⟩ := by ext; dsimp; omega
            rw [h2, h3] at h1
            exact h1.trans (ihs (Nat.le_of_succ_le hs))
        exact hrev r (Nat.le_of_succ_le hr)
      have hint_k : ∫⁻ t in Icc (tb k1) (tb k2), ∫⁻ y : R3, ENNReal.ofReal (‖u0 t y‖ ^ 10) ≤ ENNReal.ofReal η₀ := by
        have h1 := htb_int ⟨N0 - r, by omega⟩
        have h2 : (⟨N0 - r, by omega⟩ : Fin (N0 + 1)).succ = k2 := by ext; dsimp [k2]; omega
        rwa [h2] at h1
      obtain ⟨hK_step, hB_step⟩ := hstep (tb k1) (tb k2) (tb k2) r (htb_mem k1).1 hle1 (htb_mem k2).2 ⟨hle1, le_rfl⟩ hr0
        hint_k (ihK (tb k2) ⟨le_rfl, hle2⟩)
      rw [hk1_eq]
      refine ⟨fun t ht j => ?_, ?_⟩
      · by_cases htr : t ≤ tb k2
        · exact hK_step t ⟨ht.1, htr⟩ j
        · exact (ihK t ⟨le_of_not_ge htr, ht.2⟩ j).trans (hK_mono r).2
      · rw [lintegral_Icc_split hle1 hle2]
        refine (add_le_add hB_step ihB).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_add hBstep_nn (by positivity)]; congr 1; push_cast; ring
  -- Combine forward [t₀, l] and backward [-l, t₀]!
  obtain ⟨hfwdK, hfwdB⟩ := hfwd (N0 + 1) le_rfl
  obtain ⟨hbwdK, hbwdB⟩ := hbwd (N0 + 1) le_rfl
  rw [htfl] at hfwdK hfwdB
  have htb_zero : (⟨N0 + 1 - (N0 + 1), by omega⟩ : Fin (N0 + 2)) = 0 := by ext; simp
  rw [htb_zero, htb0] at hbwdK hbwdB
  constructor
  · intro t ht
    have hall : ∀ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u0 t) x (single j 1)‖ ^ 2 ≤ K_max := fun j => by
      by_cases hle : t ≤ t₀
      · exact hbwdK t ⟨ht.1, hle⟩ j
      · exact hfwdK t ⟨le_of_not_ge hle, ht.2⟩ j
    have hsum : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u0 t) x (single j 1)‖ ^ 2 ≤ 3 * K_max := by
      calc ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u0 t) x (single j 1)‖ ^ 2 ≤ ∑ _j : Fin 3, K_max :=
            Finset.sum_le_sum fun j _ => hall j
        _ = 3 * K_max := by simp
    have hkin_le : (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u0 t) x (single j 1)‖ ^ 2 ≤ M₆ := by
      dsimp only [M₆]; linarith [le_max_left ((3 / 2) * K_max) (2 * ((N0 + 1 : ℕ) : ℝ) * B_step)]
    exact hkin_le
  · dsimp only
    rw [lintegral_Icc_split ht₀.1 ht₀.2]
    refine (add_le_add hbwdB hfwdB).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [M₆]; linarith [le_max_right ((3 / 2) * K_max) (2 * ((N0 + 1 : ℕ) : ℝ) * B_step)]

end Main

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R4_H2_R1_H2_R1
