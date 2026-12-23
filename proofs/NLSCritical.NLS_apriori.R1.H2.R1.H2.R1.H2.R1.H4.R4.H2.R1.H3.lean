import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R4_H2_R1

namespace BesovHLSLib

open MeasureTheory Set Filter Real Complex Function EuclideanSpace
open scoped ENNReal ContDiff

abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. General Minkowski integral inequality in `ℝ≥0∞` (`1 < r`) -/

open Classical in
lemma lintegral_minkowski_rpow {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) {r : ℝ} (hr : 1 < r) :
    (∫⁻ x, (∫⁻ y, F x y ∂ν) ^ r ∂μ) ^ (1 / r) ≤
      ∫⁻ y, (∫⁻ x, (F x y) ^ r ∂μ) ^ (1 / r) ∂ν := by
  have hr_pos : 0 < r := by linarith
  have h1r_pos : 0 < 1 / r := by positivity
  let A : ℕ → Set α := spanningSets μ
  let B : ℕ → Set β := spanningSets ν
  let Fn : ℕ → α → β → ℝ≥0∞ := fun n x y =>
    if x ∈ A n ∧ y ∈ B n then min (F x y) (n : ℝ≥0∞) else 0
  have hFn_m : ∀ n, Measurable (Function.uncurry (Fn n)) := fun n => by
    have hset : MeasurableSet {p : α × β | p.1 ∈ A n ∧ p.2 ∈ B n} :=
      (measurableSet_spanningSets μ n |>.preimage measurable_fst).inter
        (measurableSet_spanningSets ν n |>.preimage measurable_snd)
    exact (hF.min measurable_const).ite hset measurable_const
  have hFn_mono : ∀ x y, Monotone (fun n => Fn n x y) := fun x y m n hmn => by
    dsimp only [Fn]
    by_cases hm : x ∈ A m ∧ y ∈ B m
    · have hn : x ∈ A n ∧ y ∈ B n :=
        ⟨monotone_spanningSets μ hmn hm.1, monotone_spanningSets ν hmn hm.2⟩
      rw [if_pos hm, if_pos hn]
      exact min_le_min le_rfl (Nat.cast_le.mpr hmn)
    · rw [if_neg hm]; exact zero_le
  have hFn_iSup : ∀ x y, ⨆ n, Fn n x y = F x y := fun x y => by
    refine le_antisymm (iSup_le fun n => by
      dsimp only [Fn]; by_cases h : x ∈ A n ∧ y ∈ B n
      · rw [if_pos h]; exact min_le_left _ _
      · rw [if_neg h]; exact zero_le) ?_
    obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp ((iUnion_spanningSets μ).symm ▸ mem_univ x)
    obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp ((iUnion_spanningSets ν).symm ▸ mem_univ y)
    have hge : ∀ k : ℕ, min (F x y) (k : ℝ≥0∞) ≤ ⨆ n, Fn n x y := fun k => by
      let m := max (max n₁ n₂) k
      have hm1 : x ∈ A m := monotone_spanningSets μ (le_trans (le_max_left _ _) (le_max_left _ _)) hn₁
      have hm2 : y ∈ B m := monotone_spanningSets ν (le_trans (le_max_right _ _) (le_max_left _ _)) hn₂
      refine le_trans (min_le_min le_rfl (Nat.cast_le.mpr (le_max_right (max n₁ n₂) k))) ?_
      exact le_iSup_of_le m (by dsimp only [Fn]; rw [if_pos ⟨hm1, hm2⟩])
    calc F x y = ⨆ k : ℕ, min (F x y) (k : ℝ≥0∞) := by
          refine le_antisymm ?_ (iSup_le fun _ => min_le_left _ _)
          rcases eq_or_ne (F x y) ⊤ with htop | hne
          · rw [htop]; simp only [min_eq_right le_top]
            exact le_of_eq ENNReal.iSup_natCast.symm
          · obtain ⟨k, hk⟩ := exists_nat_gt (F x y).toReal
            refine le_iSup_of_le k ?_
            rw [min_eq_left]
            rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hk.le
      _ ≤ ⨆ n, Fn n x y := iSup_le hge
  have hstep : ∀ n : ℕ,
      (∫⁻ x, (∫⁻ y, Fn n x y ∂ν) ^ r ∂μ) ^ (1 / r) ≤
        ∫⁻ y, (∫⁻ x, (Fn n x y) ^ r ∂μ) ^ (1 / r) ∂ν := by
    intro n
    let S : α → ℝ≥0∞ := fun x => ∫⁻ y, Fn n x y ∂ν
    have hS_m : Measurable S := (hFn_m n).lintegral_prod_right'
    let I : ℝ≥0∞ := ∫⁻ x, (S x) ^ r ∂μ
    by_cases hI0 : I = 0
    · change I ^ (1 / r) ≤ _; rw [hI0, ENNReal.zero_rpow_of_pos h1r_pos]; exact zero_le
    have hI_lt : I < ⊤ := by
      have hS_le : ∀ x, S x ≤ (A n).indicator (fun _ => (n : ℝ≥0∞) * ν (B n)) x := fun x => by
        dsimp only [S]
        by_cases hx : x ∈ A n
        · rw [Set.indicator_of_mem hx]
          have h1 : ∀ y, Fn n x y ≤ (B n).indicator (fun _ => (n : ℝ≥0∞)) y := fun y => by
            dsimp only [Fn]
            by_cases hy : y ∈ B n
            · rw [if_pos ⟨hx, hy⟩, Set.indicator_of_mem hy]; exact min_le_right _ _
            · rw [if_neg (fun h => hy h.2), Set.indicator_of_notMem hy]
          exact (lintegral_mono h1).trans (by rw [lintegral_indicator (measurableSet_spanningSets ν n), setLIntegral_const])
        · rw [Set.indicator_of_notMem hx]
          have h1 : ∀ y, Fn n x y = 0 := fun y => by simp [Fn, hx]
          simp [h1]
      have hSr : ∀ x, (S x) ^ r ≤ (A n).indicator (fun _ => ((n : ℝ≥0∞) * ν (B n)) ^ r) x := fun x => by
        refine (ENNReal.rpow_le_rpow (hS_le x) hr_pos.le).trans ?_
        by_cases hx : x ∈ A n
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hr_pos]
      refine lt_of_le_of_lt (lintegral_mono hSr) ?_
      rw [lintegral_indicator (measurableSet_spanningSets μ n), setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hr_pos.le
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_spanningSets_lt_top ν n).ne))
        (measure_spanningSets_lt_top μ n)
    have hr_conj : r.HolderConjugate (r / (r - 1)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨hr, ?_⟩
      field_simp [show r ≠ 0 by linarith, show r - 1 ≠ 0 by linarith]; ring
    set r' : ℝ := r / (r - 1)
    have hr'_pos : 0 < r' := by dsimp only [r']; positivity
    have hI_eq : I = ∫⁻ y, ∫⁻ x, Fn n x y * (S x) ^ (r - 1) ∂μ ∂ν := by
      have hpt : ∀ x, (S x) ^ r = S x * (S x) ^ (r - 1) := fun x => by
        calc (S x) ^ r = (S x) ^ ((1 : ℝ) + (r - 1)) := by ring_nf
          _ = (S x) ^ (1 : ℝ) * (S x) ^ (r - 1) := ENNReal.rpow_add_of_nonneg (x := S x) (1 : ℝ) (r - 1) zero_le_one (by linarith)
          _ = S x * (S x) ^ (r - 1) := by rw [ENNReal.rpow_one]
      have h1 : I = ∫⁻ x, ∫⁻ y, Fn n x y * (S x) ^ (r - 1) ∂ν ∂μ := by
        dsimp only [I]
        refine lintegral_congr fun x => ?_
        rw [hpt x]
        exact (lintegral_mul_const _ ((hFn_m n).comp (measurable_const.prodMk measurable_id))).symm
      rw [h1, lintegral_lintegral_swap ((hFn_m n).mul ((hS_m.pow_const (r - 1)).comp measurable_fst)).aemeasurable]
    have hI_le : I ≤ (∫⁻ y, (∫⁻ x, (Fn n x y) ^ r ∂μ) ^ (1 / r) ∂ν) * I ^ (1 / r') := by
      have hm_y : Measurable (fun y => (∫⁻ x, (Fn n x y) ^ r ∂μ) ^ (1 / r)) :=
        (((hFn_m n).pow_const r).lintegral_prod_left').pow_const (1 / r)
      conv_lhs => rw [hI_eq]
      rw [← lintegral_mul_const _ hm_y]
      refine lintegral_mono fun y => ?_
      have hfy : AEMeasurable (fun x => Fn n x y) μ :=
        ((hFn_m n).comp (measurable_id.prodMk measurable_const)).aemeasurable
      have hgy : AEMeasurable (fun x => (S x) ^ (r - 1)) μ := (hS_m.pow_const (r - 1)).aemeasurable
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hr_conj hfy hgy
      refine hh.trans (mul_le_mul' le_rfl (le_of_eq ?_))
      congr 1; refine lintegral_congr fun x => ?_
      rw [← ENNReal.rpow_mul]; congr 1; dsimp only [r']; field_simp [show r - 1 ≠ 0 by linarith]
    have hI_split : I = I ^ (1 / r) * I ^ (1 / r') := by
      calc I = I ^ (1 : ℝ) := (ENNReal.rpow_one I).symm
        _ = I ^ (1 / r + 1 / r') := by rw [one_div, one_div, hr_conj.inv_add_inv_eq_one]
        _ = I ^ (1 / r) * I ^ (1 / r') := ENNReal.rpow_add_of_nonneg (x := I) (1 / r) (1 / r') h1r_pos.le (by positivity)
    conv_lhs at hI_le => rw [hI_split]
    have hIr'_ne0 : I ^ (1 / r') ≠ 0 := by
      intro h0
      exact hI0 ((ENNReal.rpow_eq_zero_iff.mp h0).elim (fun h => h.1) (fun h => by linarith [h.2, show (0 : ℝ) < 1 / r' by positivity]))
    have hIr'_top : I ^ (1 / r') ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hI_lt.ne).ne
    exact (ENNReal.mul_le_mul_iff_left hIr'_ne0 hIr'_top).mp hI_le
  have hS_iSup : ∀ x, (∫⁻ y, F x y ∂ν) ^ r = ⨆ n, (∫⁻ y, Fn n x y ∂ν) ^ r := fun x => by
    have h1 : ∫⁻ y, F x y ∂ν = ⨆ n, ∫⁻ y, Fn n x y ∂ν := by
      have hm_y : ∀ n, Measurable (fun y => Fn n x y) := fun n =>
        (hFn_m n).comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_iSup hm_y (fun m n hmn y => hFn_mono x y hmn)]
      exact lintegral_congr fun y => (hFn_iSup x y).symm
    rw [h1]
    exact (ENNReal.orderIsoRpow r hr_pos).map_iSup _
  have hL_iSup : (∫⁻ x, (∫⁻ y, F x y ∂ν) ^ r ∂μ) ^ (1 / r) =
      ⨆ n, (∫⁻ x, (∫⁻ y, Fn n x y ∂ν) ^ r ∂μ) ^ (1 / r) := by
    have h1 : ∫⁻ x, (∫⁻ y, F x y ∂ν) ^ r ∂μ = ⨆ n, ∫⁻ x, (∫⁻ y, Fn n x y ∂ν) ^ r ∂μ := by
      have hm_x : ∀ n, Measurable (fun x => (∫⁻ y, Fn n x y ∂ν) ^ r) := fun n =>
        ((hFn_m n).lintegral_prod_right').pow_const r
      rw [← lintegral_iSup hm_x
        (fun m n hmn x => ENNReal.rpow_le_rpow (lintegral_mono fun y => hFn_mono x y hmn) hr_pos.le)]
      exact lintegral_congr hS_iSup
    rw [h1]
    exact (ENNReal.orderIsoRpow (1 / r) h1r_pos).map_iSup _
  rw [hL_iSup]
  refine iSup_le fun n => (hstep n).trans (lintegral_mono fun y => ENNReal.rpow_le_rpow
    (lintegral_mono fun x => ENNReal.rpow_le_rpow
      (le_trans (le_iSup (fun k => Fn k x y) n) (le_of_eq (hFn_iSup x y))) hr_pos.le) h1r_pos.le)


/-- 1D Riesz potential in `ℝ≥0∞` for `α ∈ (0, 1)`. -/
noncomputable def riesz1D (α : ℝ) (g : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (|t - s| ^ (-α)) * g s

lemma measurable_riesz1D (α : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (riesz1D α g) := by
  unfold riesz1D
  have h1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (|p.1 - p.2| ^ (-α)) * g p.2) :=
    ((((measurable_fst.sub measurable_snd).abs.pow_const (-α)).ennreal_ofReal).mul
      (hg.comp measurable_snd))
  exact h1.lintegral_prod_right'

/-- Local kernel integral: `∫⁻ u in |u| ≤ R, |u|^{-α} = 2 / (1 - α) * R ^ (1 - α)`. -/
lemma lintegral_abs_rpow_le {α R : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∫⁻ u : ℝ, (if |u| ≤ R then ENNReal.ofReal (|u| ^ (-α)) else 0) =
      ENNReal.ofReal (2 / (1 - α) * R ^ (1 - α)) := by
  have hsub : ∀ u : ℝ, (if |u| ≤ R then ENNReal.ofReal (|u| ^ (-α)) else 0) =
      (Icc (-R) R).indicator (fun u => ENNReal.ofReal (|u| ^ (-α))) u := fun u => by
    simp [Set.indicator, abs_le]
  simp_rw [hsub]
  rw [lintegral_indicator measurableSet_Icc]
  have hsplit : ∫⁻ u in Icc (-R) R, ENNReal.ofReal (|u| ^ (-α)) =
      (∫⁻ u in Ioc (-R) 0, ENNReal.ofReal (|u| ^ (-α))) +
      (∫⁻ u in Ioc 0 R, ENNReal.ofReal (|u| ^ (-α))) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr hR.le) hR.le]
  rw [hsplit]
  have hpos_int : ∫⁻ u in Ioc (0 : ℝ) R, ENNReal.ofReal (|u| ^ (-α)) =
      ENNReal.ofReal (R ^ (1 - α) / (1 - α)) := by
    have hcongr : ∫⁻ u in Ioc (0 : ℝ) R, ENNReal.ofReal (|u| ^ (-α)) =
        ∫⁻ u in Ioc (0 : ℝ) R, ENNReal.ofReal (u ^ (-α)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [abs_of_pos hu.1]
    rw [hcongr]
    have hint : IntervalIntegrable (fun u : ℝ => u ^ (-α)) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => rpow_nonneg hu.1.le _)]
    congr 1
    rw [← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl (by linarith))]
    rw [show -α + 1 = 1 - α by ring, Real.zero_rpow (by linarith), sub_zero]
  have hneg_int : ∫⁻ u in Ioc (-R) 0, ENNReal.ofReal (|u| ^ (-α)) =
      ∫⁻ u in Ioc (0 : ℝ) R, ENNReal.ofReal (|u| ^ (-α)) := by
    have h1 : ∫⁻ u in Ioc (-R) 0, ENNReal.ofReal (|u| ^ (-α)) =
        ∫⁻ u in Ioo (-R) 0, ENNReal.ofReal (|u| ^ (-α)) := by
      rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))).symm]
    have h2 : ∫⁻ u in Ioc (0 : ℝ) R, ENNReal.ofReal (|u| ^ (-α)) =
        ∫⁻ u in Ioo (0 : ℝ) R, ENNReal.ofReal (|u| ^ (-α)) := by
      rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))).symm]
    rw [h1, h2, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_neg_eq_self]
    refine lintegral_congr fun u => ?_
    simp only [Set.indicator, Set.mem_Ioo, abs_neg]
    by_cases h : 0 < u ∧ u < R
    · rw [if_pos ⟨by linarith, by linarith⟩, if_pos h]
    · have h' : ¬(-R < -u ∧ -u < 0) := fun ⟨ha, hb⟩ => h ⟨by linarith, by linarith⟩
      rw [if_neg h', if_neg h]
  rw [hneg_int, hpos_int, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- Outer kernel integral: `∫⁻ u in |u| > R, |u| ^ (-β) = 2 / (β - 1) * R ^ (1 - β)` for `β > 1`. -/
lemma lintegral_abs_rpow_gt {β R : ℝ} (hβ : 1 < β) (hR : 0 < R) :
    ∫⁻ u : ℝ, (if R < |u| then ENNReal.ofReal (|u| ^ (-β)) else 0) =
      ENNReal.ofReal (2 / (β - 1) * R ^ (1 - β)) := by
  have hsub : ∀ u : ℝ, (if R < |u| then ENNReal.ofReal (|u| ^ (-β)) else 0) =
      (Iio (-R) ∪ Ioi R).indicator (fun u => ENNReal.ofReal (|u| ^ (-β))) u := fun u => by
    simp only [Set.indicator, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    by_cases h : R < u ∨ R < -u
    · have h' : u < -R ∨ R < u := by rcases h with h1 | h2; exact Or.inr h1; exact Or.inl (by linarith)
      rw [if_pos h, if_pos h']
    · have h' : ¬(u < -R ∨ R < u) := by
        rintro (h1 | h2)
        · exact h (Or.inr (by linarith))
        · exact h (Or.inl h2)
      rw [if_neg h, if_neg h']
  simp_rw [hsub]
  rw [lintegral_indicator (measurableSet_Iio.union measurableSet_Ioi),
    lintegral_union measurableSet_Ioi (Set.disjoint_left.mpr fun u hu1 hu2 => by
      simp only [Set.mem_Iio, Set.mem_Ioi] at hu1 hu2; linarith)]
  have hpos : ∫⁻ u in Ioi R, ENNReal.ofReal (|u| ^ (-β)) =
      ENNReal.ofReal (R ^ (1 - β) / (β - 1)) := by
    have hcongr : ∫⁻ u in Ioi R, ENNReal.ofReal (|u| ^ (-β)) =
        ∫⁻ u in Ioi R, ENNReal.ofReal (u ^ (-β)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [abs_of_pos (hR.trans hu)]
    rw [hcongr]
    have hint : IntegrableOn (fun u : ℝ => u ^ (-β)) (Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hR
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => rpow_nonneg (hR.trans hu).le _)]
    congr 1
    rw [integral_Ioi_rpow_of_lt (by linarith) hR]
    rw [show -β + 1 = 1 - β by ring]
    field_simp [show β - 1 ≠ 0 by linarith, show 1 - β ≠ 0 by linarith]
    ring
  have hneg : ∫⁻ u in Iio (-R), ENNReal.ofReal (|u| ^ (-β)) =
      ∫⁻ u in Ioi R, ENNReal.ofReal (|u| ^ (-β)) := by
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_neg_eq_self]
    refine lintegral_congr fun u => ?_
    simp only [Set.indicator, Set.mem_Iio, Set.mem_Ioi, abs_neg]
    by_cases h : R < u
    · rw [if_pos (by linarith), if_pos h]
    · rw [if_neg (by linarith), if_neg h]
  rw [hneg, hpos, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- Young's convolution inequality `L¹ * L^p → L^p` in `ℝ≥0∞` for `1 ≤ p`. -/
lemma young_L1_Lp_ennreal {K g : ℝ → ℝ≥0∞} (hK : Measurable K) (hg : Measurable g)
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ t, (∫⁻ s, K (t - s) * g s) ^ p ≤ (∫⁻ u, K u) ^ p * ∫⁻ s, (g s) ^ p := by
  by_cases hp1 : p = 1
  · subst hp1
    simp only [ENNReal.rpow_one]
    have hm : Measurable (fun p : ℝ × ℝ => K (p.1 - p.2) * g p.2) :=
      (hK.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have hshift : ∀ s : ℝ, ∫⁻ t, K (t - s) * g s = (∫⁻ u, K u) * g s := fun s => by
      have hm_s : Measurable (fun t : ℝ => K (t - s)) := hK.comp (measurable_id.sub measurable_const)
      rw [lintegral_mul_const _ hm_s, lintegral_sub_right_eq_self K s]
    simp_rw [hshift]
    rw [lintegral_const_mul _ hg]
  have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
  set p' : ℝ := p / (p - 1)
  have hp_conj : p.HolderConjugate p' := Real.holderConjugate_iff.mpr ⟨hp_gt1, by
    dsimp only [p']; field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
  have hpoint : ∀ t : ℝ,
      (∫⁻ s, K (t - s) * g s) ^ p ≤
        (∫⁻ u, K u) ^ (p - 1) * ∫⁻ s, K (t - s) * (g s) ^ p := by
    intro t
    have hsplit : ∀ s : ℝ, K (t - s) * g s =
        (K (t - s) ^ (1 / p')) * (K (t - s) ^ (1 / p) * g s) := fun s => by
      rw [← mul_assoc]
      congr 1
      have hp'_pos : 0 < p' := hp_conj.symm.pos
      have hadd : K (t - s) ^ (1 / p' + 1 / p) = K (t - s) ^ (1 / p') * K (t - s) ^ (1 / p) :=
        ENNReal.rpow_add_of_nonneg (x := K (t - s)) (1 / p') (1 / p) (by positivity) (by positivity)
      rw [← hadd, show 1 / p' + 1 / p = 1 by
          rw [add_comm, one_div, one_div]; exact hp_conj.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    simp_rw [hsplit]
    have hm1 : AEMeasurable (fun s => K (t - s) ^ (1 / p')) volume :=
      ((hK.comp (measurable_const.sub measurable_id)).pow_const _).aemeasurable
    have hm2 : AEMeasurable (fun s => K (t - s) ^ (1 / p) * g s) volume :=
      (((hK.comp (measurable_const.sub measurable_id)).pow_const _).mul hg).aemeasurable
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp_conj.symm hm1 hm2
    have hH' := ENNReal.rpow_le_rpow hH (by linarith : 0 ≤ p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)] at hH'
    have h1 : ((∫⁻ s, (K (t - s) ^ (1 / p')) ^ p') ^ (1 / p')) ^ p =
        (∫⁻ u, K u) ^ (p - 1) := by
      have hp'_pos : 0 < p' := hp_conj.symm.pos
      have hp'_ne : p' ≠ 0 := hp'_pos.ne'
      have hpow : ∀ s, (K (t - s) ^ (1 / p')) ^ p' = K (t - s) := fun s => by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp'_ne, ENNReal.rpow_one]
      simp_rw [hpow]
      rw [lintegral_sub_left_eq_self K t, ← ENNReal.rpow_mul]
      congr 1
      dsimp only [p']; field_simp [show p - 1 ≠ 0 by linarith, show p ≠ 0 by linarith]
    have h2 : ((∫⁻ s, (K (t - s) ^ (1 / p) * g s) ^ p) ^ (1 / p)) ^ p =
        ∫⁻ s, K (t - s) * (g s) ^ p := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
      refine lintegral_congr fun s => ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul,
        one_div_mul_cancel (by linarith), ENNReal.rpow_one]
    rw [h1, h2] at hH'
    exact hH'
  calc ∫⁻ t, (∫⁻ s, K (t - s) * g s) ^ p
      ≤ ∫⁻ t, (∫⁻ u, K u) ^ (p - 1) * ∫⁻ s, K (t - s) * (g s) ^ p := lintegral_mono hpoint
    _ = (∫⁻ u, K u) ^ (p - 1) * ∫⁻ t, ∫⁻ s, K (t - s) * (g s) ^ p := by
        rw [lintegral_const_mul _]
        exact ((hK.comp (measurable_fst.sub measurable_snd)).mul
          ((hg.pow_const p).comp measurable_snd)).lintegral_prod_right'
    _ = (∫⁻ u, K u) ^ (p - 1) * ((∫⁻ u, K u) * ∫⁻ s, (g s) ^ p) := by
        congr 1
        have hm : Measurable (fun q : ℝ × ℝ => K (q.1 - q.2) * (g q.2) ^ p) :=
          (hK.comp (measurable_fst.sub measurable_snd)).mul ((hg.pow_const p).comp measurable_snd)
        rw [lintegral_lintegral_swap hm.aemeasurable]
        have hshift : ∀ s : ℝ, ∫⁻ t, K (t - s) * (g s) ^ p = (∫⁻ u, K u) * (g s) ^ p := fun s => by
          have hm_s : Measurable (fun t : ℝ => K (t - s)) := hK.comp (measurable_id.sub measurable_const)
          rw [lintegral_mul_const _ hm_s, lintegral_sub_right_eq_self K s]
        simp_rw [hshift]
        rw [lintegral_const_mul _ (hg.pow_const p)]
    _ = (∫⁻ u, K u) ^ p * ∫⁻ s, (g s) ^ p := by
        rw [← mul_assoc]
        congr 1
        have hadd : (∫⁻ u, K u) ^ ((p - 1) + 1) = (∫⁻ u, K u) ^ (p - 1) * (∫⁻ u, K u) ^ (1 : ℝ) :=
          ENNReal.rpow_add_of_nonneg (x := ∫⁻ u, K u) (p - 1) 1 (by linarith) zero_le_one
        rw [show (∫⁻ u, K u) ^ p = (∫⁻ u, K u) ^ ((p - 1) + 1) by rw [sub_add_cancel],
          hadd, ENNReal.rpow_one]

/-- Layer-cake formula directly in `ℝ≥0∞` for `q > 0`. -/
lemma lintegral_rpow_eq_lintegral_meas_lt_ennreal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {F : α → ℝ≥0∞} (hF : Measurable F) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, (F x) ^ q ∂μ =
      ∫⁻ lam in Ioi (0 : ℝ), μ {x | ENNReal.ofReal lam < F x} *
        ENNReal.ofReal (q * lam ^ (q - 1)) := by
  have hpoint : ∀ y : ℝ≥0∞,
      y ^ q = ∫⁻ lam in Ioi (0 : ℝ),
        (if ENNReal.ofReal lam < y then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) := by
    intro y
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · rw [ENNReal.top_rpow_of_pos hq]
      have hall : ∀ lam ∈ Ioi (0 : ℝ),
          (if ENNReal.ofReal lam < (⊤ : ℝ≥0∞) then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) =
          ENNReal.ofReal (q * lam ^ (q - 1)) := fun lam _ => if_pos ENNReal.ofReal_lt_top
      rw [setLIntegral_congr_fun measurableSet_Ioi hall]
      symm; rw [eq_top_iff]
      refine le_of_forall_lt fun c hc => ?_
      rcases lt_or_ge c ⊤ with hc_top | _
      · set B : ℝ := (c.toReal + 1) ^ (1 / q) + 1
        have hB_pos : 0 < B := by positivity
        have hle : ∫⁻ lam in Ioc (0 : ℝ) B, ENNReal.ofReal (q * lam ^ (q - 1)) ≤
            ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (q * lam ^ (q - 1)) :=
          lintegral_mono_set Ioc_subset_Ioi_self
        have hint : IntervalIntegrable (fun s : ℝ => q * s ^ (q - 1)) volume 0 B :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul q
        have hval : ∫⁻ lam in Ioc (0 : ℝ) B, ENNReal.ofReal (q * lam ^ (q - 1)) =
            ENNReal.ofReal (B ^ q) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint.1
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
              mul_nonneg hq.le (rpow_nonneg hs.1.le _))]
          congr 1
          rw [← intervalIntegral.integral_of_le hB_pos.le, intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]
          field_simp [hq.ne']
        have hlt : c < ENNReal.ofReal (B ^ q) := by
          rw [← ENNReal.ofReal_toReal hc_top.ne]
          apply ENNReal.ofReal_lt_ofReal_iff (rpow_pos_of_pos hB_pos q) |>.mpr
          have h1 : (c.toReal + 1) ^ (1 / q) < B := by dsimp [B]; linarith
          have h2 : c.toReal + 1 < B ^ q := by
            calc c.toReal + 1 = ((c.toReal + 1) ^ (1 / q)) ^ q := by
                  rw [← rpow_mul (by positivity), one_div_mul_cancel hq.ne', rpow_one]
              _ < B ^ q := rpow_lt_rpow (by positivity) h1 hq
          linarith
        exact hlt.trans_le (hval ▸ hle)
      · exact False.elim (not_lt.mpr (le_refl ⊤) (lt_of_le_of_lt (by assumption) hc))
    · set a : ℝ := y.toReal
      have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
      have hy_eq : y = ENNReal.ofReal a := (ENNReal.ofReal_toReal hy_top).symm
      rw [hy_eq, ENNReal.ofReal_rpow_of_nonneg ha_nn hq.le]
      have hsub : ∀ lam ∈ Ioi (0 : ℝ),
          (if ENNReal.ofReal lam < ENNReal.ofReal a then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) =
          (Iio a).indicator (fun lam => ENNReal.ofReal (q * lam ^ (q - 1))) lam := fun lam hlam => by
        simp only [Set.indicator, Set.mem_Iio]
        have hiff : ENNReal.ofReal lam < ENNReal.ofReal a ↔ lam < a := by
          constructor
          · intro h
            by_contra hge
            push Not at hge
            exact not_le.mpr h (ENNReal.ofReal_le_ofReal hge)
          · intro h
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hlam h)).mpr h
        simp only [hiff]
      rw [setLIntegral_congr_fun measurableSet_Ioi hsub,
        lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
      have hinter : Iio a ∩ Ioi (0 : ℝ) = Ioo 0 a := Set.inter_comm _ _
      rw [hinter, Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
      have hint : IntervalIntegrable (fun s : ℝ => q * s ^ (q - 1)) volume 0 a :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul q
      rw [← ofReal_integral_eq_lintegral_ofReal hint.1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
          mul_nonneg hq.le (rpow_nonneg hs.1.le _))]
      congr 1
      rw [← intervalIntegral.integral_of_le ha_nn, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]
      field_simp [hq.ne']
  have hmeas_prod : Measurable (fun p : α × ℝ =>
      if ENNReal.ofReal p.2 < F p.1 then ENNReal.ofReal (q * p.2 ^ (q - 1)) else 0) := by
    have hset : MeasurableSet {p : α × ℝ | ENNReal.ofReal p.2 < F p.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hF.comp measurable_fst)
    have hval : Measurable (fun p : α × ℝ => ENNReal.ofReal (q * p.2 ^ (q - 1))) :=
      ((measurable_const.mul (measurable_snd.pow_const (q - 1))).ennreal_ofReal)
    exact hval.ite hset measurable_const
  calc ∫⁻ x, (F x) ^ q ∂μ
      = ∫⁻ x, (∫⁻ lam in Ioi (0 : ℝ),
          if ENNReal.ofReal lam < F x then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) ∂μ :=
          lintegral_congr fun x => hpoint (F x)
    _ = ∫⁻ lam in Ioi (0 : ℝ), (∫⁻ x,
          (if ENNReal.ofReal lam < F x then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) ∂μ) :=
          lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ))) hmeas_prod.aemeasurable
    _ = ∫⁻ lam in Ioi (0 : ℝ), μ {x | ENNReal.ofReal lam < F x} *
          ENNReal.ofReal (q * lam ^ (q - 1)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun lam _ => ?_
          have hmset : MeasurableSet {x : α | ENNReal.ofReal lam < F x} :=
            measurableSet_lt measurable_const hF
          have hind : ∀ x : α,
              (if ENNReal.ofReal lam < F x then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) =
              {x : α | ENNReal.ofReal lam < F x}.indicator
                (fun _ => ENNReal.ofReal (q * lam ^ (q - 1))) x := fun x => by
            simp [Set.indicator]
          simp_rw [hind]
          rw [lintegral_indicator hmset, setLIntegral_const, mul_comm]


noncomputable def equivR3Prod : R3 ≃ᵐ ℝ × ℝ × ℝ :=
  (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ))))

lemma measurePreserving_equivR3Prod :
    MeasurePreserving equivR3Prod (volume : Measure R3)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  unfold equivR3Prod
  refine MeasurePreserving.trans ?_ ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

lemma equivR3Prod_symm_apply (a b c : ℝ) :
    equivR3Prod.symm (a, b, c) = WithLp.toLp 2 ![a, b, c] := by
  ext i
  fin_cases i <;> rfl

lemma lintegral_R3_eq_iterated {f : R3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : R3, f x = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, f (WithLp.toLp 2 ![a, b, c]) := by
  have h1 := measurePreserving_equivR3Prod.symm.lintegral_comp_emb equivR3Prod.symm.measurableEmbedding f
  rw [← h1]
  have hm : Measurable (fun p : ℝ × ℝ × ℝ => f (equivR3Prod.symm p)) :=
    hf.comp equivR3Prod.symm.measurable
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun a => ?_
  have hma : Measurable (fun q : ℝ × ℝ => f (equivR3Prod.symm (a, q))) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hma.aemeasurable]
  refine lintegral_congr fun b => lintegral_congr fun c => ?_
  rw [equivR3Prod_symm_apply]

/- 3D Loomis-Whitney inequality in `ℝ≥0∞` -/


/-! ### 2. General 1D HLS `riesz1D_strong_gen` (`0 < α < 1`, `1 / α < q`) -/

lemma lintegral_Ioo_rpow {β B : ℝ} (hβ : 0 < β) (hB : 0 < B) :
    ∫⁻ x in Ioo (0 : ℝ) B, ENNReal.ofReal (x ^ (β - 1)) = ENNReal.ofReal (B ^ β / β) := by
  have hint : IntervalIntegrable (fun x : ℝ => x ^ (β - 1)) volume 0 B :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hion : IntegrableOn (fun x : ℝ => x ^ (β - 1)) (Ioc 0 B) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).mp hint
  have hion' : IntegrableOn (fun x : ℝ => x ^ (β - 1)) (Ioo 0 B) volume :=
    hion.mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hion'
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => rpow_nonneg hx.1.le _),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hB.le,
    integral_rpow (Or.inl (by linarith))]
  simp only [sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero]

lemma lintegral_Ioi_rpow_neg {β B : ℝ} (hβ : 0 < β) (hB : 0 < B) :
    ∫⁻ x in Ioi B, ENNReal.ofReal (x ^ (-1 - β)) = ENNReal.ofReal (B ^ (-β) / β) := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (-1 - β)) (Ioi B) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hB
  rw [← ofReal_integral_eq_lintegral_ofReal h1
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => rpow_nonneg (hB.trans hx).le _),
    integral_Ioi_rpow_of_lt (by linarith) hB]
  congr 1
  have h2 : -1 - β + 1 = -β := by ring
  rw [h2]; field_simp [hβ.ne']

lemma riesz1D_weak_one_gen {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {M : ℝ} (hM : 0 < M) (hg1 : ∫⁻ s, g s ≤ ENNReal.ofReal M) {lam : ℝ} (hlam : 0 < lam) :
    volume {t : ℝ | ENNReal.ofReal lam < riesz1D α g t} ≤
      ENNReal.ofReal (4 * 2 ^ (1 / α - 1) / (1 - α) * (M / lam) ^ (1 / α)) := by
  set R : ℝ := (2 * M / lam) ^ (1 / α) with hR_def
  have hR_pos : 0 < R := by positivity
  let K₁ : ℝ → ℝ≥0∞ := fun u => if |u| ≤ R then ENNReal.ofReal (|u| ^ (-α)) else 0
  let K₂ : ℝ → ℝ≥0∞ := fun u => if R < |u| then ENNReal.ofReal (|u| ^ (-α)) else 0
  have hK₁_m : Measurable K₁ :=
    (measurable_id.abs.pow_const (-α) |>.ennreal_ofReal).ite
      (measurableSet_le measurable_id.abs measurable_const) measurable_const
  have hsplit : ∀ t : ℝ, riesz1D α g t = (∫⁻ s, K₁ (t - s) * g s) + (∫⁻ s, K₂ (t - s) * g s) := by
    intro t
    have hm1 : Measurable (fun s : ℝ => K₁ (t - s) * g s) :=
      (hK₁_m.comp (measurable_const.sub measurable_id)).mul hg
    rw [riesz1D, ← lintegral_add_left hm1]
    refine lintegral_congr fun s => ?_
    simp only [K₁, K₂]
    by_cases hle : |t - s| ≤ R
    · rw [if_pos hle, if_neg (not_lt.mpr hle), zero_mul, add_zero]
    · rw [if_neg hle, if_pos (lt_of_not_ge hle), zero_mul, zero_add]
  have houter : ∀ t : ℝ, ∫⁻ s, K₂ (t - s) * g s ≤ ENNReal.ofReal (lam / 2) := by
    intro t
    have hK₂_le : ∀ s, K₂ (t - s) ≤ ENNReal.ofReal (R ^ (-α)) := fun s => by
      simp only [K₂]; split_ifs with hgt
      · exact ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_nonpos hR_pos hgt.le (by linarith))
      · exact bot_le
    calc ∫⁻ s, K₂ (t - s) * g s
        ≤ ∫⁻ s, ENNReal.ofReal (R ^ (-α)) * g s := lintegral_mono fun s => mul_le_mul' (hK₂_le s) le_rfl
      _ = ENNReal.ofReal (R ^ (-α)) * ∫⁻ s, g s := lintegral_const_mul _ hg
      _ ≤ ENNReal.ofReal (R ^ (-α)) * ENNReal.ofReal M := mul_le_mul' le_rfl hg1
      _ = ENNReal.ofReal (R ^ (-α) * M) := (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (lam / 2) := by
          congr 1; rw [hR_def, ← rpow_mul (by positivity)]
          have hexp : 1 / α * (-α) = -1 := by field_simp [hα0.ne']
          rw [hexp, rpow_neg_one, inv_div]; field_simp [hM.ne', hlam.ne']
  have hsub_set : {t : ℝ | ENNReal.ofReal lam < riesz1D α g t} ⊆
      {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    rw [hsplit t] at ht
    by_contra hlt; push Not at hlt
    have hsum : (∫⁻ s, K₁ (t - s) * g s) + (∫⁻ s, K₂ (t - s) * g s) ≤
        ENNReal.ofReal (lam / 2) + ENNReal.ofReal (lam / 2) := add_le_add hlt.le (houter t)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
    exact not_le.mpr ht hsum
  have hm_conv : Measurable (fun t => ∫⁻ s, K₁ (t - s) * g s) :=
    ((hK₁_m.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)).lintegral_prod_right'
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := volume) hm_conv.aemeasurable (ENNReal.ofReal (lam / 2))
  have hyoung := young_L1_Lp_ennreal hK₁_m hg le_rfl
  simp only [ENNReal.rpow_one] at hyoung
  have hK₁_int : ∫⁻ u, K₁ u = ENNReal.ofReal (2 / (1 - α) * R ^ (1 - α)) :=
    lintegral_abs_rpow_le hα0 hα1 hR_pos
  have hinv : ENNReal.ofReal (2 / lam) * ENNReal.ofReal (lam / 2) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), show 2 / lam * (lam / 2) = 1 by field_simp [hlam.ne'],
      ENNReal.ofReal_one]
  calc volume {t : ℝ | ENNReal.ofReal lam < riesz1D α g t}
      ≤ volume {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} := measure_mono hsub_set
    _ = ENNReal.ofReal (2 / lam) * (ENNReal.ofReal (lam / 2) *
          volume {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s}) := by
          rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (2 / lam) * ∫⁻ t, ∫⁻ s, K₁ (t - s) * g s := mul_le_mul' le_rfl hmarkov
    _ ≤ ENNReal.ofReal (2 / lam) * ((∫⁻ u, K₁ u) * ∫⁻ s, g s) := mul_le_mul' le_rfl hyoung
    _ ≤ ENNReal.ofReal (2 / lam) * (ENNReal.ofReal (2 / (1 - α) * R ^ (1 - α)) * ENNReal.ofReal M) := by
          rw [hK₁_int]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hg1)
    _ = ENNReal.ofReal (4 * 2 ^ (1 / α - 1) / (1 - α) * (M / lam) ^ (1 / α)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [hR_def, ← rpow_mul (by positivity)]
          have hexp : 1 / α * (1 - α) = 1 / α - 1 := by field_simp [hα0.ne']
          rw [hexp, mul_div_assoc, mul_rpow (by norm_num) (by positivity)]
          have hpow : (M / lam) ^ (1 / α - 1) * (M / lam) = (M / lam) ^ (1 / α) := by
            calc (M / lam) ^ (1 / α - 1) * (M / lam)
                = (M / lam) ^ (1 / α - 1) * (M / lam) ^ (1 : ℝ) := by rw [rpow_one]
              _ = (M / lam) ^ (1 / α) := by rw [← rpow_add (by positivity), sub_add_cancel]
          calc 2 / lam * (2 / (1 - α) * (2 ^ (1 / α - 1) * (M / lam) ^ (1 / α - 1)) * M)
              = 4 * 2 ^ (1 / α - 1) / (1 - α) * ((M / lam) ^ (1 / α - 1) * (M / lam)) := by ring
            _ = 4 * 2 ^ (1 / α - 1) / (1 - α) * (M / lam) ^ (1 / α) := by rw [hpow]

lemma riesz1D_weak_p1_gen {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 1 / α < q) :
    let p₁ : ℝ := (1 - α + 1 / (2 * q))⁻¹
    ∃ Cw : ℝ, 0 < Cw ∧ ∀ (g : ℝ → ℝ≥0∞), Measurable g →
      ∀ (M : ℝ), 0 < M → ∫⁻ s, (g s) ^ p₁ ≤ ENNReal.ofReal M →
      ∀ (lam : ℝ), 0 < lam →
        volume {t : ℝ | ENNReal.ofReal lam < riesz1D α g t} ≤
          ENNReal.ofReal (Cw * M ^ (2 * q / p₁) / lam ^ (2 * q)) := by
  have hq_pos : 0 < q := lt_trans (by positivity) hq
  have h1q_lt_α : 1 / q < α := by
    have h1 := (div_lt_iff₀ hα0).mp hq
    exact (div_lt_iff₀ hq_pos).mpr (by linarith)
  have hα_sub_pos : 0 < α - 1 / (2 * q) := by
    have : 1 / (2 * q) < 1 / q := by rw [div_lt_div_iff₀ (by positivity) hq_pos]; linarith
    linarith
  set p₁ : ℝ := (1 - α + 1 / (2 * q))⁻¹ with hp₁_def
  set p₁' : ℝ := (α - 1 / (2 * q))⁻¹ with hp₁'_def
  have hp₁_inv : p₁⁻¹ = 1 - α + 1 / (2 * q) := inv_inv _
  have hp₁'_inv : p₁'⁻¹ = α - 1 / (2 * q) := inv_inv _
  have hp₁_pos : 0 < p₁ := by dsimp only [p₁]; positivity
  have hp₁'_pos : 0 < p₁' := by dsimp only [p₁']; positivity
  have hp₁_gt1 : 1 < p₁ := by
    rw [hp₁_def, one_lt_inv₀ (show 0 < 1 - α + 1 / (2 * q) by linarith [show (0 : ℝ) < 1 / (2 * q) by positivity])]
    linarith
  have hp₁_conj : p₁.HolderConjugate p₁' := Real.holderConjugate_iff.mpr ⟨hp₁_gt1, by
    rw [hp₁_inv, hp₁'_inv]; ring⟩
  have hαp₁'_gt1 : 1 < α * p₁' := by
    have h1 : p₁'⁻¹ < α := by rw [hp₁'_inv]; linarith [show (0 : ℝ) < 1 / (2 * q) by positivity]
    calc (1 : ℝ) = p₁'⁻¹ * p₁' := (inv_mul_cancel₀ hp₁'_pos.ne').symm
      _ < α * p₁' := mul_lt_mul_of_pos_right h1 hp₁'_pos
  set B : ℝ := (2 / (α * p₁' - 1)) ^ (1 / p₁') with hB_def
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  set Cw : ℝ := (2 / (1 - α)) ^ p₁ * B ^ (2 * q * (1 - α) * p₁) * 2 ^ (2 * q) with hCw_def
  have hCw_pos : 0 < Cw := by dsimp only [Cw]; positivity
  refine ⟨Cw, hCw_pos, fun g hg M hM hgp lam hlam => ?_⟩
  set N : ℝ := M ^ (1 / p₁) with hN_def
  have hN_pos : 0 < N := by positivity
  set R : ℝ := (B * (2 * N / lam)) ^ (2 * q) with hR_def
  have hR_pos : 0 < R := by positivity
  let K₁ : ℝ → ℝ≥0∞ := fun u => if |u| ≤ R then ENNReal.ofReal (|u| ^ (-α)) else 0
  let K₂ : ℝ → ℝ≥0∞ := fun u => if R < |u| then ENNReal.ofReal (|u| ^ (-α)) else 0
  have hK₁_m : Measurable K₁ :=
    (measurable_id.abs.pow_const (-α) |>.ennreal_ofReal).ite
      (measurableSet_le measurable_id.abs measurable_const) measurable_const
  have hK₂_m : Measurable K₂ :=
    (measurable_id.abs.pow_const (-α) |>.ennreal_ofReal).ite
      (measurableSet_lt measurable_const measurable_id.abs) measurable_const
  have hsplit : ∀ t : ℝ, riesz1D α g t = (∫⁻ s, K₁ (t - s) * g s) + (∫⁻ s, K₂ (t - s) * g s) := by
    intro t
    have hm1 : Measurable (fun s : ℝ => K₁ (t - s) * g s) :=
      (hK₁_m.comp (measurable_const.sub measurable_id)).mul hg
    rw [riesz1D, ← lintegral_add_left hm1]
    refine lintegral_congr fun s => ?_
    simp only [K₁, K₂]
    by_cases hle : |t - s| ≤ R
    · rw [if_pos hle, if_neg (not_lt.mpr hle), zero_mul, add_zero]
    · rw [if_neg hle, if_pos (lt_of_not_ge hle), zero_mul, zero_add]
  have houter : ∀ t : ℝ, ∫⁻ s, K₂ (t - s) * g s ≤ ENNReal.ofReal (lam / 2) := by
    intro t
    have hK₂_sub_m : Measurable (fun s : ℝ => K₂ (t - s)) :=
      hK₂_m.comp (measurable_const.sub measurable_id)
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp₁_conj.symm
      hK₂_sub_m.aemeasurable hg.aemeasurable
    have hK₂_pow : ∫⁻ s, (K₂ (t - s)) ^ p₁' =
        ENNReal.ofReal (2 / (α * p₁' - 1) * R ^ (1 - α * p₁')) := by
      have htr : ∫⁻ s, (K₂ (t - s)) ^ p₁' = ∫⁻ u, (K₂ u) ^ p₁' := by
        have h1 := lintegral_sub_left_eq_self (fun u => (K₂ u) ^ p₁') (μ := volume) t
        exact h1
      rw [htr]
      have hpt : (fun u : ℝ => (K₂ u) ^ p₁') =
          fun u => if R < |u| then ENNReal.ofReal (|u| ^ (-(α * p₁'))) else 0 := by
        ext u; simp only [K₂]
        split_ifs with hgt
        · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₁'_pos.le,
            ← rpow_mul (abs_nonneg u)]; ring_nf
        · exact ENNReal.zero_rpow_of_pos hp₁'_pos
      rw [hpt]; exact lintegral_abs_rpow_gt hαp₁'_gt1 hR_pos
    have hK₂_norm : (∫⁻ s, (K₂ (t - s)) ^ p₁') ^ (1 / p₁') =
        ENNReal.ofReal (B * R ^ (-(1 / (2 * q)))) := by
      rw [hK₂_pow, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      congr 1
      rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hR_pos.le]
      congr 1; congr 1
      have h1 : (1 - α * p₁') * (1 / p₁') = p₁'⁻¹ - α := by field_simp [hp₁'_pos.ne']
      rw [h1, hp₁'_inv]; ring
    have hg_norm : (∫⁻ s, (g s) ^ p₁) ^ (1 / p₁) ≤ ENNReal.ofReal N := by
      refine (ENNReal.rpow_le_rpow hgp (by positivity)).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg hM.le (by positivity)]
    refine hh.trans ?_
    rw [hK₂_norm]
    refine (mul_le_mul' le_rfl hg_norm).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hR_def, ← rpow_mul (by positivity),
      show 2 * q * -(1 / (2 * q)) = -1 by field_simp [hq_pos.ne'],
      rpow_neg_one, mul_inv, inv_div]
    field_simp [hB_pos.ne', hN_pos.ne', hlam.ne']
  have hsub_set : {t : ℝ | ENNReal.ofReal lam < riesz1D α g t} ⊆
      {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    rw [hsplit t] at ht
    by_contra hlt; push Not at hlt
    have hsum := add_le_add hlt.le (houter t)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
    exact not_le.mpr ht hsum
  have hm_conv : Measurable (fun t => ∫⁻ s, K₁ (t - s) * g s) :=
    ((hK₁_m.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)).lintegral_prod_right'
  have hmarkov : ENNReal.ofReal ((lam / 2) ^ p₁) *
      volume {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} ≤
      ∫⁻ t, (∫⁻ s, K₁ (t - s) * g s) ^ p₁ := by
    have hset : {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} ⊆
        {t : ℝ | ENNReal.ofReal ((lam / 2) ^ p₁) ≤ (∫⁻ s, K₁ (t - s) * g s) ^ p₁} := fun t ht => by
      simp only [Set.mem_ofPred_eq] at ht ⊢
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₁_pos.le]
      exact ENNReal.rpow_le_rpow ht hp₁_pos.le
    exact (mul_le_mul' le_rfl (measure_mono hset)).trans
      (mul_meas_ge_le_lintegral₀ (μ := volume) (hm_conv.pow_const p₁).aemeasurable _)
  have hyoung := young_L1_Lp_ennreal hK₁_m hg hp₁_gt1.le
  have hK₁_int : ∫⁻ u, K₁ u = ENNReal.ofReal (2 / (1 - α) * R ^ (1 - α)) :=
    lintegral_abs_rpow_le hα0 hα1 hR_pos
  have hinv : ENNReal.ofReal ((2 / lam) ^ p₁) * ENNReal.ofReal ((lam / 2) ^ p₁) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_rpow (by positivity) (by positivity),
      show 2 / lam * (lam / 2) = 1 by field_simp [hlam.ne'], one_rpow, ENNReal.ofReal_one]
  calc volume {t : ℝ | ENNReal.ofReal lam < riesz1D α g t}
      ≤ volume {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} := measure_mono hsub_set
    _ = ENNReal.ofReal ((2 / lam) ^ p₁) * (ENNReal.ofReal ((lam / 2) ^ p₁) *
          volume {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s}) := by
          rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal ((2 / lam) ^ p₁) * ∫⁻ t, (∫⁻ s, K₁ (t - s) * g s) ^ p₁ :=
          mul_le_mul' le_rfl hmarkov
    _ ≤ ENNReal.ofReal ((2 / lam) ^ p₁) * ((∫⁻ u, K₁ u) ^ p₁ * ∫⁻ s, (g s) ^ p₁) :=
          mul_le_mul' le_rfl hyoung
    _ ≤ ENNReal.ofReal ((2 / lam) ^ p₁) *
          (ENNReal.ofReal ((2 / (1 - α) * R ^ (1 - α)) ^ p₁) * ENNReal.ofReal M) := by
          rw [hK₁_int, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₁_pos.le]
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hgp)
    _ = ENNReal.ofReal (Cw * M ^ (2 * q / p₁) / lam ^ (2 * q)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hexp_sum : 2 * q * (1 - α) + 1 = 2 * q / p₁ := by
            have h1 : 2 * q / p₁ = 2 * q * p₁⁻¹ := div_eq_mul_inv _ _
            rw [h1, hp₁_inv]; field_simp [hq_pos.ne']
          have hexp_lam : 2 * q * (1 - α) * p₁ + p₁ = 2 * q := by
            calc 2 * q * (1 - α) * p₁ + p₁ = (2 * q * (1 - α) + 1) * p₁ := by ring
              _ = (2 * q / p₁) * p₁ := by rw [hexp_sum]
              _ = 2 * q := div_mul_cancel₀ _ hp₁_pos.ne'
          rw [div_rpow (by norm_num : (0 : ℝ) ≤ 2) hlam.le,
            mul_rpow (by positivity) (by positivity), ← rpow_mul hR_pos.le,
            hR_def, ← rpow_mul (by positivity),
            show 2 * q * ((1 - α) * p₁) = 2 * q * (1 - α) * p₁ by ring,
            mul_rpow hB_pos.le (by positivity),
            div_rpow (by positivity : (0 : ℝ) ≤ 2 * N) hlam.le,
            mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hN_pos.le,
            hN_def, ← rpow_mul hM.le]
          have hM_exp : 1 / p₁ * (2 * q * (1 - α) * p₁) = 2 * q * (1 - α) := by
            field_simp [hp₁_pos.ne']
          rw [hM_exp]
          have hM_comb : M ^ (2 * q * (1 - α)) * M = M ^ (2 * q / p₁) := by
            calc M ^ (2 * q * (1 - α)) * M = M ^ (2 * q * (1 - α)) * M ^ (1 : ℝ) := by rw [rpow_one]
              _ = M ^ (2 * q * (1 - α) + 1) := (rpow_add hM _ _).symm
              _ = M ^ (2 * q / p₁) := by rw [hexp_sum]
          have h2_comb : (2 : ℝ) ^ p₁ * (2 : ℝ) ^ (2 * q * (1 - α) * p₁) = (2 : ℝ) ^ (2 * q) := by
            rw [← rpow_add (by norm_num : (0 : ℝ) < 2), add_comm, hexp_lam]
          have hlam_comb : lam ^ p₁ * lam ^ (2 * q * (1 - α) * p₁) = lam ^ (2 * q) := by
            rw [← rpow_add hlam, add_comm, hexp_lam]
          dsimp only [Cw]
          calc 2 ^ p₁ / lam ^ p₁ *
                ((2 / (1 - α)) ^ p₁ * (B ^ (2 * q * (1 - α) * p₁) *
                  (2 ^ (2 * q * (1 - α) * p₁) * M ^ (2 * q * (1 - α)) / lam ^ (2 * q * (1 - α) * p₁))) * M)
              = (2 / (1 - α)) ^ p₁ * B ^ (2 * q * (1 - α) * p₁) *
                (2 ^ p₁ * 2 ^ (2 * q * (1 - α) * p₁)) *
                (M ^ (2 * q * (1 - α)) * M) /
                (lam ^ p₁ * lam ^ (2 * q * (1 - α) * p₁)) := by ring
            _ = (2 / (1 - α)) ^ p₁ * B ^ (2 * q * (1 - α) * p₁) * 2 ^ (2 * q) *
                M ^ (2 * q / p₁) / lam ^ (2 * q) := by rw [h2_comb, hM_comb, hlam_comb]

lemma riesz1D_strong_gen {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 1 / α < q) :
    let p : ℝ := (1 - α + 1 / q)⁻¹
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℝ → ℝ≥0∞), Measurable g →
      (∫⁻ t, (riesz1D α g t) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal C * (∫⁻ s, (g s) ^ p) ^ (1 / p) := by
  have hq_pos : 0 < q := lt_trans (by positivity) hq
  have hαq_gt1 : 1 < α * q := by
    have h1 := (div_lt_iff₀ hα0).mp hq
    linarith
  set p : ℝ := (1 - α + 1 / q)⁻¹ with hp_def
  set p₁ : ℝ := (1 - α + 1 / (2 * q))⁻¹ with hp₁_def
  have hp_inv : p⁻¹ = 1 - α + 1 / q := inv_inv _
  have hp₁_inv : p₁⁻¹ = 1 - α + 1 / (2 * q) := inv_inv _
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp₁_pos : 0 < p₁ := by dsimp only [p₁]; positivity
  have hp_gt1 : 1 < p := by
    rw [hp_def, one_lt_inv₀ (by positivity)]
    have : 1 / q < α := (div_lt_iff₀ hq_pos).mpr (by linarith)
    linarith
  have hp₁_gt_p : p < p₁ := by
    rw [hp_def, hp₁_def, inv_lt_inv₀ (by positivity) (by positivity)]
    have : 1 / (2 * q) < 1 / q := by rw [div_lt_div_iff₀ (by positivity) hq_pos]; linarith
    linarith
  have h2q_p1_gt1 : 1 < 2 * q / p₁ := by
    rw [one_lt_div hp₁_pos]
    have h1 : 1 < 2 * q * (1 - α) + 1 := by linarith [show (0 : ℝ) < 2 * q * (1 - α) by positivity]
    have h2 : p₁ < 2 * q := by
      have : p₁⁻¹ > (2 * q)⁻¹ := by rw [hp₁_inv, one_div]; linarith [show (0 : ℝ) < 1 - α by linarith]
      exact (inv_lt_inv₀ (by positivity) hp₁_pos).mp this
    exact h2
  obtain ⟨Cw, hCw_pos, hwk_p1⟩ := riesz1D_weak_p1_gen hα0 hα1 hq
  set K1 : ℝ := 4 * 2 ^ (1 / α - 1) / (1 - α) * 2 ^ (1 / α) with hK1_def
  set K2 : ℝ := Cw * 2 ^ (2 * q) with hK2_def
  have hK1_pos : 0 < K1 := by dsimp only [K1]; positivity
  have hK2_pos : 0 < K2 := by dsimp only [K2]; positivity
  have hp1p_sub : 0 < p₁ / p - 1 := by rw [sub_pos, one_lt_div hp_pos]; exact hp₁_gt_p
  set C0 : ℝ := q * K1 / (α * q - 1) + K2 / (p₁ / p - 1) with hC0_def
  have hC0_pos : 0 < C0 := by
    dsimp only [C0]
    have h1 : 0 < α * q - 1 := by linarith
    positivity
  -- First prove for real nonnegative g with ∫ g^p = 1
  have hnorm : ∀ (g : ℝ → ℝ), Measurable g → (∀ s, 0 ≤ g s) →
      ∫⁻ s, ENNReal.ofReal ((g s) ^ p) = 1 →
      ∫⁻ t, (riesz1D α (fun s => ENNReal.ofReal (g s)) t) ^ q ≤ ENNReal.ofReal C0 := by
    intro g hg hg_nn hg1
    have hG_m : Measurable (fun s => ENNReal.ofReal (g s)) := ENNReal.measurable_ofReal.comp hg
    rw [lintegral_rpow_eq_lintegral_meas_lt_ennreal volume (measurable_riesz1D α hG_m) hq_pos]
    set a1 : ℝ := α * q - 1 with ha1_def
    set a2 : ℝ := q * (p₁ / p - 1) with ha2_def
    have ha1_pos : 0 < a1 := by linarith
    have ha2_pos : 0 < a2 := by
      dsimp only [a2]; have : 1 < p₁ / p := (one_lt_div hp_pos).mpr hp₁_gt_p; positivity
    have htail : ∀ lam ∈ Ioi (0 : ℝ),
        volume {t : ℝ | ENNReal.ofReal lam < riesz1D α (fun s => ENNReal.ofReal (g s)) t} ≤
          (ENNReal.ofReal (K1 * lam ^ (a1 - q)) *
            ∫⁻ s, (if lam ^ (q / p) < g s then ENNReal.ofReal (g s) else 0)) +
          (ENNReal.ofReal (K2 * lam ^ (-a2 - q)) *
            ∫⁻ s, (if g s ≤ lam ^ (q / p) then ENNReal.ofReal ((g s) ^ p₁) else 0)) := by
      intro lam hlam
      have hlam_pos : 0 < lam := hlam
      set c : ℝ := lam ^ (q / p) with hc_def
      have hc_pos : 0 < c := rpow_pos_of_pos hlam_pos _
      let g₁ : ℝ → ℝ≥0∞ := fun s => if c < g s then ENNReal.ofReal (g s) else 0
      let g₂ : ℝ → ℝ≥0∞ := fun s => if c < g s then 0 else ENNReal.ofReal (g s)
      have hg₁_m : Measurable g₁ :=
        hG_m.ite (measurableSet_lt measurable_const hg) measurable_const
      have hg₂_m : Measurable g₂ :=
        measurable_const.ite (measurableSet_lt measurable_const hg) hG_m
      have hsplit_r : ∀ t, riesz1D α (fun s => ENNReal.ofReal (g s)) t =
          riesz1D α g₁ t + riesz1D α g₂ t := fun t => by
        have hm1 : Measurable (fun s => ENNReal.ofReal (|t - s| ^ (-α)) * g₁ s) :=
          (((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul hg₁_m
        rw [riesz1D, riesz1D, riesz1D, ← lintegral_add_left hm1]
        refine lintegral_congr fun s => ?_
        simp only [g₁, g₂]; split_ifs <;> simp
      have hmeas_add : volume {t : ℝ | ENNReal.ofReal lam < riesz1D α (fun s => ENNReal.ofReal (g s)) t} ≤
          volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₁ t} +
          volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₂ t} := by
        refine (measure_mono fun t ht => ?_).trans (measure_union_le _ _)
        simp only [Set.mem_union, Set.mem_ofPred_eq] at ht ⊢
        rw [hsplit_r t] at ht
        by_contra hnot; push Not at hnot
        have hsum := add_le_add hnot.1 hnot.2
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
        exact not_le.mpr ht hsum
      -- Term 1
      have hc_1p : c ^ (1 - p) = lam ^ (-a1) := by
        rw [hc_def, ← rpow_mul hlam_pos.le]; congr 1
        have h1 : q / p * (1 - p) = q * (p⁻¹ - 1) := by field_simp [hp_pos.ne']
        rw [h1, hp_inv, ha1_def]; field_simp [hq_pos.ne']; ring
      have hI1_le : ∫⁻ s, g₁ s ≤ ENNReal.ofReal (lam ^ (-a1)) := by
        have hdom : ∀ s, g₁ s ≤ ENNReal.ofReal (c ^ (1 - p) * (g s) ^ p) := fun s => by
          simp only [g₁]; split_ifs with hgt
          · apply ENNReal.ofReal_le_ofReal
            have hgs_pos : 0 < g s := hc_pos.trans hgt
            have h1 : 1 ≤ (g s / c) ^ (p - 1) :=
              one_le_rpow (by rw [one_le_div hc_pos]; exact hgt.le) (by linarith)
            rw [div_rpow hgs_pos.le hc_pos.le, one_le_div (rpow_pos_of_pos hc_pos _)] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 (rpow_nonneg hc_pos.le (1 - p))
            rw [← rpow_add hc_pos, show (1 - p) + (p - 1) = 0 by ring, rpow_zero] at h2
            have h3 := mul_le_mul_of_nonneg_left h2 hgs_pos.le
            rw [mul_one] at h3
            calc g s ≤ g s * (c ^ (1 - p) * (g s) ^ (p - 1)) := h3
              _ = c ^ (1 - p) * ((g s) ^ (1 : ℝ) * (g s) ^ (p - 1)) := by rw [rpow_one]; ring
              _ = c ^ (1 - p) * (g s) ^ p := by rw [← rpow_add hgs_pos, show (1 : ℝ) + (p - 1) = p by ring]
          · exact bot_le
        calc ∫⁻ s, g₁ s ≤ ∫⁻ s, ENNReal.ofReal (c ^ (1 - p) * (g s) ^ p) := lintegral_mono hdom
          _ = ENNReal.ofReal (c ^ (1 - p)) * ∫⁻ s, ENNReal.ofReal ((g s) ^ p) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact lintegral_congr fun s => ENNReal.ofReal_mul (by positivity)
          _ = ENNReal.ofReal (lam ^ (-a1)) := by rw [hc_1p, hg1, mul_one]
      have hterm1 : volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₁ t} ≤
          ENNReal.ofReal (K1 * lam ^ (a1 - q)) *
            ∫⁻ s, (if c < g s then ENNReal.ofReal (g s) else 0) := by
        set M1 : ℝ := (∫⁻ s, g₁ s).toReal with hM1_def
        have hI1_ne : ∫⁻ s, g₁ s ≠ ⊤ := (hI1_le.trans_lt ENNReal.ofReal_lt_top).ne
        have hM1_le : M1 ≤ lam ^ (-a1) := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI1_le
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
        by_cases hM1_0 : M1 = 0
        · have hg1_zero : ∫⁻ s, g₁ s = 0 := by
            rw [← ENNReal.ofReal_toReal hI1_ne, ← hM1_def, hM1_0, ENNReal.ofReal_zero]
          have hg1_ae0 : g₁ =ᵐ[volume] 0 := (lintegral_eq_zero_iff hg₁_m).mp hg1_zero
          have hr_zero : ∀ t, riesz1D α g₁ t = 0 := fun t => by
            rw [riesz1D]
            refine (lintegral_eq_zero_iff' ?_).mpr ?_
            · exact ((((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul hg₁_m).aemeasurable
            · filter_upwards [hg1_ae0] with s hs; simp [hs]
          have hempty : {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₁ t} = ∅ := by
            ext t; simp [hr_zero t]
          rw [hempty, measure_empty]; exact bot_le
        have hM1_pos : 0 < M1 := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hM1_0)
        have hwk1 := riesz1D_weak_one_gen hα0 hα1 hg₁_m hM1_pos
          (le_of_eq (ENNReal.ofReal_toReal hI1_ne).symm) (by positivity : 0 < lam / 2)
        refine hwk1.trans ?_
        rw [show (∫⁻ s, if c < g s then ENNReal.ofReal (g s) else 0) = ENNReal.ofReal M1 from
          (ENNReal.ofReal_toReal hI1_ne).symm, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hdiv : M1 / (lam / 2) = 2 * (M1 / lam) := by ring
        rw [hdiv, mul_rpow (by norm_num) (by positivity), div_rpow hM1_pos.le hlam_pos.le]
        have h1α_gt1 : 1 < 1 / α := (one_lt_div hα0).mpr hα1
        have hM1_pow : M1 ^ (1 / α) ≤ (lam ^ (-a1)) ^ (1 / α - 1) * M1 := by
          calc M1 ^ (1 / α) = M1 ^ (1 / α - 1) * M1 := by
                conv_lhs => rw [show 1 / α = (1 / α - 1) + 1 by ring]
                rw [rpow_add hM1_pos, rpow_one]
            _ ≤ (lam ^ (-a1)) ^ (1 / α - 1) * M1 :=
                mul_le_mul_of_nonneg_right (rpow_le_rpow hM1_pos.le hM1_le (by linarith)) hM1_pos.le
        have hlam_comb : (lam ^ (-a1)) ^ (1 / α - 1) / lam ^ (1 / α) = lam ^ (a1 - q) := by
          rw [← rpow_mul hlam_pos.le, ← rpow_sub hlam_pos]
          congr 1; rw [ha1_def]; field_simp [hα0.ne']; ring
        calc 4 * 2 ^ (1 / α - 1) / (1 - α) * (2 ^ (1 / α) * (M1 ^ (1 / α) / lam ^ (1 / α)))
            = K1 * (M1 ^ (1 / α) / lam ^ (1 / α)) := by dsimp only [K1]; ring
          _ ≤ K1 * ((lam ^ (-a1)) ^ (1 / α - 1) * M1 / lam ^ (1 / α)) := by gcongr
          _ = K1 * (((lam ^ (-a1)) ^ (1 / α - 1) / lam ^ (1 / α)) * M1) := by ring
          _ = K1 * lam ^ (a1 - q) * M1 := by rw [hlam_comb]; ring
      -- Term 2
      have hc_p1p : c ^ (p₁ - p) = lam ^ a2 := by
        rw [hc_def, ← rpow_mul hlam_pos.le]; congr 1
        dsimp only [a2]; field_simp [hp_pos.ne']
      have hI2_le : ∫⁻ s, (g₂ s) ^ p₁ ≤ ENNReal.ofReal (lam ^ a2) := by
        have hdom : ∀ s, (g₂ s) ^ p₁ ≤ ENNReal.ofReal (c ^ (p₁ - p) * (g s) ^ p) := fun s => by
          simp only [g₂]; split_ifs with hgt
          · rw [ENNReal.zero_rpow_of_pos hp₁_pos]; exact bot_le
          · push Not at hgt
            rw [ENNReal.ofReal_rpow_of_nonneg (hg_nn s) hp₁_pos.le]
            apply ENNReal.ofReal_le_ofReal
            by_cases hgs0 : g s = 0
            · rw [hgs0, Real.zero_rpow hp₁_pos.ne', Real.zero_rpow hp_pos.ne', mul_zero]
            · have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
              calc (g s) ^ p₁ = (g s) ^ (p₁ - p) * (g s) ^ p := by rw [← rpow_add hgs_pos, sub_add_cancel]
                _ ≤ c ^ (p₁ - p) * (g s) ^ p :=
                    mul_le_mul_of_nonneg_right (rpow_le_rpow hgs_pos.le hgt (by linarith)) (by positivity)
        calc ∫⁻ s, (g₂ s) ^ p₁ ≤ ∫⁻ s, ENNReal.ofReal (c ^ (p₁ - p) * (g s) ^ p) := lintegral_mono hdom
          _ = ENNReal.ofReal (c ^ (p₁ - p)) * ∫⁻ s, ENNReal.ofReal ((g s) ^ p) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact lintegral_congr fun s => ENNReal.ofReal_mul (by positivity)
          _ = ENNReal.ofReal (lam ^ a2) := by rw [hc_p1p, hg1, mul_one]
      have hterm2 : volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₂ t} ≤
          ENNReal.ofReal (K2 * lam ^ (-a2 - q)) *
            ∫⁻ s, (if g s ≤ c then ENNReal.ofReal ((g s) ^ p₁) else 0) := by
        set M2 : ℝ := (∫⁻ s, (g₂ s) ^ p₁).toReal with hM2_def
        have hI2_ne : ∫⁻ s, (g₂ s) ^ p₁ ≠ ⊤ := (hI2_le.trans_lt ENNReal.ofReal_lt_top).ne
        have hM2_le : M2 ≤ lam ^ a2 := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI2_le
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
        have hI2_eq : (∫⁻ s, if g s ≤ c then ENNReal.ofReal ((g s) ^ p₁) else 0) = ENNReal.ofReal M2 := by
          rw [hM2_def, ENNReal.ofReal_toReal hI2_ne]
          refine lintegral_congr fun s => ?_
          simp only [g₂]
          by_cases hle : g s ≤ c
          · rw [if_pos hle, if_neg (not_lt.mpr hle), ENNReal.ofReal_rpow_of_nonneg (hg_nn s) hp₁_pos.le]
          · rw [if_neg hle, if_pos (lt_of_not_ge hle), ENNReal.zero_rpow_of_pos hp₁_pos]
        by_cases hM2_0 : M2 = 0
        · have hg2_zero : ∫⁻ s, (g₂ s) ^ p₁ = 0 := by
            rw [← ENNReal.ofReal_toReal hI2_ne, ← hM2_def, hM2_0, ENNReal.ofReal_zero]
          have hg2_ae0 : (fun s => (g₂ s) ^ p₁) =ᵐ[volume] 0 :=
            (lintegral_eq_zero_iff (hg₂_m.pow_const p₁)).mp hg2_zero
          have hg2_ae0' : g₂ =ᵐ[volume] 0 := by
            filter_upwards [hg2_ae0] with s hs
            simp only [Pi.zero_apply] at hs ⊢
            exact (ENNReal.rpow_eq_zero_iff.mp hs).elim (fun h => h.1) (fun h => by linarith [h.2])
          have hr_zero : ∀ t, riesz1D α g₂ t = 0 := fun t => by
            rw [riesz1D]
            refine (lintegral_eq_zero_iff' ?_).mpr ?_
            · exact ((((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul hg₂_m).aemeasurable
            · filter_upwards [hg2_ae0'] with s hs; simp [hs]
          have hempty : {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₂ t} = ∅ := by
            ext t; simp [hr_zero t]
          rw [hempty, measure_empty]; exact bot_le
        have hM2_pos : 0 < M2 := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hM2_0)
        have hwk2 := hwk_p1 g₂ hg₂_m M2 hM2_pos
          (le_of_eq (ENNReal.ofReal_toReal hI2_ne).symm) (lam / 2) (by positivity)
        refine hwk2.trans ?_
        rw [hI2_eq, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hdiv : (lam / 2) ^ (2 * q) = lam ^ (2 * q) / 2 ^ (2 * q) :=
          div_rpow hlam_pos.le (by norm_num) (2 * q)
        rw [hdiv, div_div_eq_mul_div]
        have hM2_pow : M2 ^ (2 * q / p₁) ≤ (lam ^ a2) ^ (2 * q / p₁ - 1) * M2 := by
          calc M2 ^ (2 * q / p₁) = M2 ^ (2 * q / p₁ - 1) * M2 := by
                conv_lhs => rw [show 2 * q / p₁ = (2 * q / p₁ - 1) + 1 by ring]
                rw [rpow_add hM2_pos, rpow_one]
            _ ≤ (lam ^ a2) ^ (2 * q / p₁ - 1) * M2 :=
                mul_le_mul_of_nonneg_right (rpow_le_rpow hM2_pos.le hM2_le (by linarith)) hM2_pos.le
        have hlam_comb : (lam ^ a2) ^ (2 * q / p₁ - 1) / lam ^ (2 * q) = lam ^ (-a2 - q) := by
          rw [← rpow_mul hlam_pos.le, ← rpow_sub hlam_pos]
          congr 1
          have hdiff : p⁻¹ - p₁⁻¹ = 1 / (2 * q) := by rw [hp_inv, hp₁_inv]; field_simp [hq_pos.ne']; ring
          have hkey : a2 * (2 * q / p₁) = q := by
            have h1 : a2 * (2 * q / p₁) = 2 * q * q * (p⁻¹ - p₁⁻¹) := by
              dsimp only [a2]; field_simp [hp_pos.ne', hp₁_pos.ne']
            rw [h1, hdiff]; field_simp [hq_pos.ne']
          linarith
        calc Cw * M2 ^ (2 * q / p₁) * 2 ^ (2 * q) / lam ^ (2 * q)
            = K2 * (M2 ^ (2 * q / p₁) / lam ^ (2 * q)) := by dsimp only [K2]; ring
          _ ≤ K2 * ((lam ^ a2) ^ (2 * q / p₁ - 1) * M2 / lam ^ (2 * q)) := by gcongr
          _ = K2 * (((lam ^ a2) ^ (2 * q / p₁ - 1) / lam ^ (2 * q)) * M2) := by ring
          _ = K2 * lam ^ (-a2 - q) * M2 := by rw [hlam_comb]; ring
      exact hmeas_add.trans (add_le_add hterm1 hterm2)
    -- Integrate over lam ∈ Ioi 0
    have hstep : ∫⁻ lam in Ioi (0 : ℝ),
          volume {t : ℝ | ENNReal.ofReal lam < riesz1D α (fun s => ENNReal.ofReal (g s)) t} *
          ENNReal.ofReal (q * lam ^ (q - 1)) ≤
        (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
          (if lam ^ (q / p) < g s then ENNReal.ofReal (q * K1 * lam ^ (a1 - 1) * g s) else 0)) +
        (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
          (if g s ≤ lam ^ (q / p) then
            ENNReal.ofReal (q * K2 * lam ^ (-1 - a2) * (g s) ^ p₁) else 0)) := by
      have hm_part1 : Measurable (fun lam : ℝ => ∫⁻ s,
          if lam ^ (q / p) < g s then ENNReal.ofReal (q * K1 * lam ^ (a1 - 1) * g s) else 0) := by
        have hprod : Measurable (fun u : ℝ × ℝ =>
            if u.1 ^ (q / p) < g u.2 then ENNReal.ofReal (q * K1 * u.1 ^ (a1 - 1) * g u.2) else 0) :=
          (((measurable_const.mul (measurable_fst.pow_const (a1 - 1))).mul (hg.comp measurable_snd)).ennreal_ofReal).ite
            (measurableSet_lt (measurable_fst.pow_const (q / p)) (hg.comp measurable_snd))
            measurable_const
        exact hprod.lintegral_prod_right'
      rw [← lintegral_add_left hm_part1]
      refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun lam hlam => ?_)
      have hlam_pos : 0 < lam := hlam
      have ht := mul_le_mul' (htail lam hlam) (le_refl (ENNReal.ofReal (q * lam ^ (q - 1))))
      refine ht.trans_eq ?_
      rw [add_mul]; congr 1
      · rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun s => ?_
        split_ifs
        · rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hpow : lam ^ (a1 - q) * lam ^ (q - 1) = lam ^ (a1 - 1) := by
            rw [← rpow_add hlam_pos]; congr 1; ring
          calc K1 * lam ^ (a1 - q) * (q * lam ^ (q - 1)) * g s
              = q * K1 * (lam ^ (a1 - q) * lam ^ (q - 1)) * g s := by ring
            _ = q * K1 * lam ^ (a1 - 1) * g s := by rw [hpow]
        · simp
      · rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun s => ?_
        split_ifs
        · rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hpow : lam ^ (-a2 - q) * lam ^ (q - 1) = lam ^ (-1 - a2) := by
            rw [← rpow_add hlam_pos]; congr 1; ring
          calc K2 * lam ^ (-a2 - q) * (q * lam ^ (q - 1)) * (g s) ^ p₁
              = q * K2 * (lam ^ (-a2 - q) * lam ^ (q - 1)) * (g s) ^ p₁ := by ring
            _ = q * K2 * lam ^ (-1 - a2) * (g s) ^ p₁ := by rw [hpow]
        · simp
    refine hstep.trans ?_
    have hP1 : (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
          if lam ^ (q / p) < g s then ENNReal.ofReal (q * K1 * lam ^ (a1 - 1) * g s) else 0) =
        ENNReal.ofReal (q * K1 / a1) := by
      have hm1 : Measurable (fun u : ℝ × ℝ =>
          if u.1 ^ (q / p) < g u.2 then ENNReal.ofReal (q * K1 * u.1 ^ (a1 - 1) * g u.2) else 0) :=
        (((measurable_const.mul (measurable_fst.pow_const (a1 - 1))).mul (hg.comp measurable_snd)).ennreal_ofReal).ite
          (measurableSet_lt (measurable_fst.pow_const (q / p)) (hg.comp measurable_snd))
          measurable_const
      rw [lintegral_lintegral_swap hm1.aemeasurable]
      have hinner : ∀ s, (∫⁻ lam in Ioi (0 : ℝ),
            if lam ^ (q / p) < g s then ENNReal.ofReal (q * K1 * lam ^ (a1 - 1) * g s) else 0) =
          ENNReal.ofReal (q * K1 / a1) * ENNReal.ofReal ((g s) ^ p) := by
        intro s
        by_cases hgs0 : g s = 0
        · have hzero : ∀ lam ∈ Ioi (0 : ℝ), ¬(lam ^ (q / p) < g s) := fun lam hlam => by
            rw [hgs0]; exact not_lt.mpr (rpow_nonneg (le_of_lt hlam) _)
          rw [setLIntegral_congr_fun measurableSet_Ioi (fun lam hlam => if_neg (hzero lam hlam)),
            lintegral_zero, hgs0, Real.zero_rpow hp_pos.ne', ENNReal.ofReal_zero, mul_zero]
        have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
        set B : ℝ := (g s) ^ (p / q)
        have hB_pos : 0 < B := by positivity
        have hiff : ∀ lam ∈ Ioi (0 : ℝ), (lam ^ (q / p) < g s ↔ lam < B) := fun lam hlam => by
          have hlam_pos : 0 < lam := hlam
          constructor
          · intro hlt
            have h1 := rpow_lt_rpow (rpow_nonneg hlam_pos.le _) hlt (by positivity : 0 < p / q)
            rwa [← rpow_mul hlam_pos.le, show q / p * (p / q) = 1 by field_simp [hp_pos.ne', hq_pos.ne'], rpow_one] at h1
          · intro hlt
            have h1 := rpow_lt_rpow hlam_pos.le hlt (by positivity : 0 < q / p)
            rwa [← rpow_mul hgs_pos.le, show p / q * (q / p) = 1 by field_simp [hp_pos.ne', hq_pos.ne'], rpow_one] at h1
        have hind : ∀ lam ∈ Ioi (0 : ℝ),
            (if lam ^ (q / p) < g s then ENNReal.ofReal (q * K1 * lam ^ (a1 - 1) * g s) else 0) =
            (Iio B).indicator (fun lam => ENNReal.ofReal (q * K1 * g s) * ENNReal.ofReal (lam ^ (a1 - 1))) lam :=
          fun lam hlam => by
            simp only [hiff lam hlam, Set.indicator, Set.mem_Iio]
            split_ifs
            · rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
            · rfl
        rw [setLIntegral_congr_fun measurableSet_Ioi hind,
          lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          show Iio B ∩ Ioi (0 : ℝ) = Ioo 0 B from Set.inter_comm _ _,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_Ioo_rpow ha1_pos hB_pos,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [B]; rw [← rpow_mul hgs_pos.le]
        have hexp : 1 + p / q * a1 = p := by
          have h1 : p / q * a1 = p * (α - 1 / q) := by rw [ha1_def]; field_simp [hq_pos.ne']
          have h2 : α - 1 / q = 1 - p⁻¹ := by rw [hp_inv]; ring
          rw [h1, h2, mul_sub, mul_one, mul_inv_cancel₀ hp_pos.ne']; ring
        calc q * K1 * g s * ((g s) ^ (p / q * a1) / a1)
            = q * K1 / a1 * ((g s) ^ (1 : ℝ) * (g s) ^ (p / q * a1)) := by rw [rpow_one]; ring
          _ = q * K1 / a1 * (g s) ^ p := by rw [← rpow_add hgs_pos, hexp]
      simp_rw [hinner]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hg1, mul_one]
    have hP2 : (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
          if g s ≤ lam ^ (q / p) then ENNReal.ofReal (q * K2 * lam ^ (-1 - a2) * (g s) ^ p₁) else 0) =
        ENNReal.ofReal (K2 / (p₁ / p - 1)) := by
      have hm2 : Measurable (fun u : ℝ × ℝ =>
          if g u.2 ≤ u.1 ^ (q / p) then ENNReal.ofReal (q * K2 * u.1 ^ (-1 - a2) * (g u.2) ^ p₁) else 0) :=
        (((measurable_const.mul (measurable_fst.pow_const (-1 - a2))).mul
          ((hg.comp measurable_snd).pow_const p₁)).ennreal_ofReal).ite
          (measurableSet_le (hg.comp measurable_snd) (measurable_fst.pow_const (q / p)))
          measurable_const
      rw [lintegral_lintegral_swap hm2.aemeasurable]
      have hinner : ∀ s, (∫⁻ lam in Ioi (0 : ℝ),
            if g s ≤ lam ^ (q / p) then ENNReal.ofReal (q * K2 * lam ^ (-1 - a2) * (g s) ^ p₁) else 0) =
          ENNReal.ofReal (K2 / (p₁ / p - 1)) * ENNReal.ofReal ((g s) ^ p) := by
        intro s
        by_cases hgs0 : g s = 0
        · simp [hgs0, Real.zero_rpow hp₁_pos.ne', Real.zero_rpow hp_pos.ne']
        have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
        set B : ℝ := (g s) ^ (p / q)
        have hB_pos : 0 < B := by positivity
        have hiff : ∀ lam ∈ Ioi (0 : ℝ), (g s ≤ lam ^ (q / p) ↔ B ≤ lam) := fun lam hlam => by
          have hlam_pos : 0 < lam := hlam
          constructor
          · intro hle
            have h1 := rpow_le_rpow hgs_pos.le hle (by positivity : 0 ≤ p / q)
            rwa [← rpow_mul hlam_pos.le, show q / p * (p / q) = 1 by field_simp [hp_pos.ne', hq_pos.ne'], rpow_one] at h1
          · intro hle
            have h1 := rpow_le_rpow hB_pos.le hle (by positivity : 0 ≤ q / p)
            rwa [← rpow_mul hgs_pos.le, show p / q * (q / p) = 1 by field_simp [hp_pos.ne', hq_pos.ne'], rpow_one] at h1
        have hind : ∀ lam ∈ Ioi (0 : ℝ),
            (if g s ≤ lam ^ (q / p) then ENNReal.ofReal (q * K2 * lam ^ (-1 - a2) * (g s) ^ p₁) else 0) =
            (Ici B).indicator (fun lam => ENNReal.ofReal (q * K2 * (g s) ^ p₁) * ENNReal.ofReal (lam ^ (-1 - a2))) lam :=
          fun lam hlam => by
            simp only [hiff lam hlam, Set.indicator, Set.mem_Ici]
            split_ifs
            · rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
            · rfl
        rw [setLIntegral_congr_fun measurableSet_Ioi hind,
          lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          show Ici B ∩ Ioi (0 : ℝ) = Ici B from Set.inter_eq_left.mpr fun x hx => lt_of_lt_of_le hB_pos hx,
          Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_Ioi_rpow_neg ha2_pos hB_pos,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [B]; rw [← rpow_mul hgs_pos.le]
        have hexp : p₁ + p / q * (-a2) = p := by
          dsimp only [a2]; field_simp [hp_pos.ne', hq_pos.ne']; ring
        have hcoef : q * K2 / a2 = K2 / (p₁ / p - 1) := by
          dsimp only [a2]; field_simp [hq_pos.ne', hp1p_sub.ne']
        calc q * K2 * (g s) ^ p₁ * ((g s) ^ (p / q * -a2) / a2)
            = (q * K2 / a2) * ((g s) ^ p₁ * (g s) ^ (p / q * -a2)) := by ring
          _ = K2 / (p₁ / p - 1) * (g s) ^ p := by rw [hcoef, ← rpow_add hgs_pos, hexp]
      simp_rw [hinner]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hg1, mul_one]
    rw [hP1, hP2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  -- General ENNReal g by scaling
  refine ⟨C0 ^ (1 / q), by positivity, fun g hg => ?_⟩
  set Np : ℝ≥0∞ := ∫⁻ s, (g s) ^ p
  rcases eq_or_ne Np ⊤ with htop | hne_top
  · rw [htop, ENNReal.top_rpow_of_pos (by positivity : 0 < 1 / p),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  rcases eq_or_ne Np 0 with h0 | hne0
  · have hgp0 : (fun s => (g s) ^ p) =ᵐ[volume] 0 := (lintegral_eq_zero_iff (hg.pow_const p)).mp h0
    have hg0 : g =ᵐ[volume] 0 := by
      filter_upwards [hgp0] with s hs
      simp only [Pi.zero_apply] at hs ⊢
      exact (ENNReal.rpow_eq_zero_iff.mp hs).elim (fun h => h.1) (fun h => by linarith [h.2])
    have hr0 : ∀ t, riesz1D α g t = 0 := fun t => by
      rw [riesz1D]
      refine (lintegral_eq_zero_iff' ?_).mpr ?_
      · exact ((((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul hg).aemeasurable
      · filter_upwards [hg0] with s hs; simp [hs]
    simp_rw [hr0]
    rw [lintegral_congr (fun _ => ENNReal.zero_rpow_of_pos hq_pos), lintegral_zero,
      ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / q)]
    exact zero_le
  set M : ℝ := Np.toReal
  have hM_pos : 0 < M := ENNReal.toReal_pos hne0 hne_top
  set lam0 : ℝ := M ^ (1 / p)
  have hlam0_pos : 0 < lam0 := by positivity
  let gn : ℝ → ℝ := fun s => (g s).toReal / lam0
  have hgn_m : Measurable gn := hg.ennreal_toReal.div_const lam0
  have hgn_nn : ∀ s, 0 ≤ gn s := fun s => div_nonneg ENNReal.toReal_nonneg hlam0_pos.le
  have hae_fin : ∀ᵐ s ∂volume, g s ≠ ⊤ := by
    have hlt := ae_lt_top (hg.pow_const p) hne_top
    filter_upwards [hlt] with s hs htop
    rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hs
    exact lt_irrefl ⊤ hs
  have hgn_ae : ∀ᵐ s ∂volume, g s = ENNReal.ofReal lam0 * ENNReal.ofReal (gn s) := by
    filter_upwards [hae_fin] with s hs
    rw [← ENNReal.ofReal_mul hlam0_pos.le, mul_div_cancel₀ _ hlam0_pos.ne', ENNReal.ofReal_toReal hs]
  have hgn1 : ∫⁻ s, ENNReal.ofReal ((gn s) ^ p) = 1 := by
    have hpt : ∀ᵐ s ∂volume, ENNReal.ofReal ((gn s) ^ p) = ENNReal.ofReal (M⁻¹) * (g s) ^ p := by
      filter_upwards [hae_fin] with s hs
      dsimp only [gn]
      rw [div_rpow ENNReal.toReal_nonneg hlam0_pos.le, div_eq_inv_mul,
        ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
        ENNReal.ofReal_toReal hs]
      congr 2; dsimp only [lam0]; rw [← rpow_mul hM_pos.le, one_div_mul_cancel hp_pos.ne', rpow_one]
    rw [lintegral_congr_ae hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change ENNReal.ofReal M⁻¹ * Np = 1
    rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ hM_pos.ne', ENNReal.ofReal_one]
  have hbound := hnorm gn hgn_m hgn_nn hgn1
  have hr_scale : ∀ t, riesz1D α g t = ENNReal.ofReal lam0 * riesz1D α (fun s => ENNReal.ofReal (gn s)) t := fun t => by
    rw [riesz1D, riesz1D, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hgn_ae] with s hs
    rw [hs]; ring
  have htot : ∫⁻ t, (riesz1D α g t) ^ q ≤ ENNReal.ofReal (lam0 ^ q * C0) := by
    have hpt : (fun t => (riesz1D α g t) ^ q) =
        fun t => ENNReal.ofReal (lam0 ^ q) * (riesz1D α (fun s => ENNReal.ofReal (gn s)) t) ^ q := by
      ext t; rw [hr_scale t, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
        ENNReal.ofReal_rpow_of_nonneg hlam0_pos.le hq_pos.le]
    rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl hbound
  refine (ENNReal.rpow_le_rpow htot (by positivity : 0 ≤ 1 / q)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    mul_rpow (by positivity) hC0_pos.le, ← rpow_mul hlam0_pos.le,
    mul_one_div_cancel hq_pos.ne', rpow_one, mul_comm,
    ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl (le_of_eq ?_)
  change ENNReal.ofReal (Np.toReal ^ (1 / p)) = Np ^ (1 / p)
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hne_top]

/-! ### 3. 3D Hardy-Littlewood-Sobolev `riesz3D_strong` from 3× `riesz1D_strong_gen` -/

lemma amgm_3d_norm (w : R3) :
    3 * (|w 0| * |w 1| * |w 2|) ^ (2 / 3 : ℝ) ≤ ‖w‖ ^ 2 := by
  have hnorm : ‖w‖ ^ 2 = |w 0| ^ 2 + |w 1| ^ 2 + |w 2| ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
  rw [hnorm]
  set a : ℝ := |w 0| ^ 2; set b : ℝ := |w 1| ^ 2; set c : ℝ := |w 2| ^ 2
  have ha : 0 ≤ a := sq_nonneg _; have hb : 0 ≤ b := sq_nonneg _; have hc : 0 ≤ c := sq_nonneg _
  have hcube : (|w 0| * |w 1| * |w 2|) ^ (2 / 3 : ℝ) = (a * b * c) ^ (1 / 3 : ℝ) := by
    rw [show a * b * c = (|w 0| * |w 1| * |w 2|) ^ (2 : ℝ) by
      dsimp only [a, b, c]; rw [Real.rpow_two]; ring]
    rw [← rpow_mul (by positivity)]; norm_num
  rw [hcube]
  have hge := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1/3) (w₂ := 1/3) (w₃ := 1/3)
    (by norm_num) (by norm_num) (by norm_num) ha hb hc (by norm_num)
  rw [mul_rpow (mul_nonneg ha hb) hc, mul_rpow ha hb]
  linarith

lemma riesz1D_prod_bound {β : Type*} [MeasurableSpace β] {ν : Measure β} [SigmaFinite ν]
    {α q C1 : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 1 / α < q) (hC1 : 0 < C1)
    (h1d : ∀ (g : ℝ → ℝ≥0∞), Measurable g →
      (∫⁻ t, (riesz1D α g t) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal C1 * (∫⁻ s, (g s) ^ ((1 - α + 1 / q)⁻¹)) ^ (1 / (1 - α + 1 / q)⁻¹))
    {F : β → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ y : β, ∫⁻ t : ℝ, (riesz1D α (F y) t) ^ q ∂volume ∂ν) ^ (1 / q) ≤
      ENNReal.ofReal C1 * (∫⁻ s : ℝ, (∫⁻ y : β, (F y s) ^ q ∂ν) ^ ((1 - α + 1 / q)⁻¹ / q)) ^ (1 / (1 - α + 1 / q)⁻¹) := by
  have hq_pos : 0 < q := lt_trans (by positivity) hq
  set p : ℝ := (1 - α + 1 / q)⁻¹ with hp_def
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_lt_q : p < q := by
    have h1 : q⁻¹ < p⁻¹ := by rw [hp_def, inv_inv, one_div]; linarith [show (0 : ℝ) < 1 - α by linarith]
    exact (inv_lt_inv₀ hq_pos hp_pos).mp h1
  have hqp_gt1 : 1 < q / p := (one_lt_div hp_pos).mpr hp_lt_q
  have hinner : ∀ y : β, ∫⁻ t : ℝ, (riesz1D α (F y) t) ^ q ≤
      ENNReal.ofReal (C1 ^ q) * (∫⁻ s : ℝ, (F y s) ^ p) ^ (q / p) := fun y => by
    have hb := h1d (F y) (hF.comp (measurable_const.prodMk measurable_id))
    have hpow := ENNReal.rpow_le_rpow hb hq_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ENNReal.ofReal_rpow_of_nonneg hC1.le hq_pos.le,
      ← ENNReal.rpow_mul, one_div_mul_eq_div] at hpow
    exact hpow
  have hle : ∫⁻ y : β, ∫⁻ t : ℝ, (riesz1D α (F y) t) ^ q ∂volume ∂ν ≤
      ENNReal.ofReal (C1 ^ q) * ∫⁻ y : β, (∫⁻ s : ℝ, (F y s) ^ p) ^ (q / p) ∂ν := by
    calc ∫⁻ y : β, ∫⁻ t : ℝ, (riesz1D α (F y) t) ^ q ∂volume ∂ν
        ≤ ∫⁻ y : β, ENNReal.ofReal (C1 ^ q) * (∫⁻ s : ℝ, (F y s) ^ p) ^ (q / p) ∂ν :=
          lintegral_mono hinner
      _ = ENNReal.ofReal (C1 ^ q) * ∫⁻ y : β, (∫⁻ s : ℝ, (F y s) ^ p) ^ (q / p) ∂ν :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hmink := lintegral_minkowski_rpow (μ := ν) (ν := volume)
    (F := fun y s => (F y s) ^ p) (hF.pow_const p) hqp_gt1
  refine (ENNReal.rpow_le_rpow hle (by positivity)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← rpow_mul hC1.le, mul_one_div_cancel hq_pos.ne', rpow_one]
  refine mul_le_mul' le_rfl ?_
  have h1q : 1 / q = (1 / (q / p)) * (1 / p) := by field_simp [hq_pos.ne', hp_pos.ne']
  rw [h1q, ENNReal.rpow_mul]
  refine ENNReal.rpow_le_rpow (hmink.trans (lintegral_mono fun s => ?_)) (by positivity)
  rw [one_div_div]
  refine ENNReal.rpow_le_rpow (le_of_eq (lintegral_congr fun y => ?_)) (by positivity)
  rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp_pos.ne']

noncomputable def riesz3D_R2 (α : ℝ) (G : ℝ × ℝ × ℝ → ℝ≥0∞) (a b x2 : ℝ) : ℝ≥0∞ :=
  riesz1D α (fun u2 => G (a, b, u2)) x2

noncomputable def riesz3D_R1 (α : ℝ) (G : ℝ × ℝ × ℝ → ℝ≥0∞) (a x1 x2 : ℝ) : ℝ≥0∞ :=
  riesz1D α (fun u1 => riesz3D_R2 α G a u1 x2) x1

noncomputable def riesz3D_R0 (α : ℝ) (G : ℝ × ℝ × ℝ → ℝ≥0∞) (x0 x1 x2 : ℝ) : ℝ≥0∞ :=
  riesz1D α (fun u0 => riesz3D_R1 α G u0 x1 x2) x0

lemma riesz3D_strong {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 1 / α < q) :
    let p : ℝ := (1 - α + 1 / q)⁻¹
    ∃ C : ℝ, 0 < C ∧ ∀ (g : R3 → ℝ≥0∞), Measurable g →
      (∫⁻ x : R3, (∫⁻ w : R3, ENNReal.ofReal (‖w‖ ^ (-(3 * α))) * g (x + w)) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal C * (∫⁻ x : R3, (g x) ^ p) ^ (1 / p) := by
  have hq_pos : 0 < q := lt_trans (by positivity) hq
  set p : ℝ := (1 - α + 1 / q)⁻¹ with hp_def
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  obtain ⟨C1, hC1_pos, h1d⟩ := riesz1D_strong_gen hα0 hα1 hq
  set K0 : ℝ := 3 ^ (-(3 * α / 2)) with hK0_def
  have hK0_pos : 0 < K0 := by positivity
  refine ⟨K0 * C1 ^ 3, by positivity, fun g hg => ?_⟩
  let G : ℝ × ℝ × ℝ → ℝ≥0∞ := fun t => g (equivR3Prod.symm t)
  have hG_m : Measurable G := hg.comp equivR3Prod.symm.measurable
  have hR2_m : Measurable (fun t : ℝ × ℝ × ℝ => riesz3D_R2 α G t.1 t.2.1 t.2.2) := by
    have hkern : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ =>
        ENNReal.ofReal (|p.1.2.2 - p.2| ^ (-α)) * G (p.1.1, p.1.2.1, p.2)) :=
      ((((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub measurable_snd).abs.pow_const (-α)).ennreal_ofReal).mul
        (hG_m.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
    exact hkern.lintegral_prod_right'
  have hR1_m : Measurable (fun t : ℝ × ℝ × ℝ => riesz3D_R1 α G t.1 t.2.1 t.2.2) := by
    have hkern : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ =>
        ENNReal.ofReal (|p.1.2.1 - p.2| ^ (-α)) * riesz3D_R2 α G p.1.1 p.2 p.1.2.2) :=
      ((((measurable_fst.comp (measurable_snd.comp measurable_fst)).sub measurable_snd).abs.pow_const (-α)).ennreal_ofReal).mul
        (hR2_m.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
    exact hkern.lintegral_prod_right'
  have hR0_m : Measurable (fun t : ℝ × ℝ × ℝ => riesz3D_R0 α G t.1 t.2.1 t.2.2) := by
    have hkern : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ =>
        ENNReal.ofReal (|p.1.1 - p.2| ^ (-α)) * riesz3D_R1 α G p.2 p.1.2.1 p.1.2.2) :=
      ((((measurable_fst.comp measurable_fst).sub measurable_snd).abs.pow_const (-α)).ennreal_ofReal).mul
        (hR1_m.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact hkern.lintegral_prod_right'
  have hpt : ∀ x : R3, ∫⁻ w : R3, ENNReal.ofReal (‖w‖ ^ (-(3 * α))) * g (x + w) ≤
      ENNReal.ofReal K0 * riesz3D_R0 α G (x 0) (x 1) (x 2) := by
    intro x
    have htr : ∫⁻ w : R3, ENNReal.ofReal (‖w‖ ^ (-(3 * α))) * g (x + w) =
        ∫⁻ u : R3, ENNReal.ofReal (‖u - x‖ ^ (-(3 * α))) * g u := by
      have h1 := lintegral_add_left_eq_self (fun u : R3 => ENNReal.ofReal (‖u - x‖ ^ (-(3 * α))) * g u) (μ := volume) x
      rw [← h1]
      exact lintegral_congr fun w => by rw [add_sub_cancel_left]
    rw [htr]
    have hmeas_int : Measurable (fun u : R3 => ENNReal.ofReal (‖u - x‖ ^ (-(3 * α))) * g u) :=
      (((measurable_id.sub measurable_const).norm.pow_const (-(3 * α))).ennreal_ofReal).mul hg
    rw [lintegral_R3_eq_iterated hmeas_int]
    have hR0_eq : ENNReal.ofReal K0 * riesz3D_R0 α G (x 0) (x 1) (x 2) =
        ∫⁻ u0 : ℝ, ∫⁻ u1 : ℝ, ∫⁻ u2 : ℝ,
          ENNReal.ofReal K0 * (ENNReal.ofReal (|x 0 - u0| ^ (-α)) *
            (ENNReal.ofReal (|x 1 - u1| ^ (-α)) * (ENNReal.ofReal (|x 2 - u2| ^ (-α)) * G (u0, u1, u2)))) := by
      dsimp only [riesz3D_R0, riesz3D_R1, riesz3D_R2, riesz1D]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun u0 => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun u1 => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hR0_eq]
    have hae_ne : ∀ c : ℝ, ∀ᵐ t : ℝ ∂volume, t ≠ c := fun c => by
      rw [ae_iff]; simp [Real.volume_singleton]
    refine lintegral_mono_ae ((hae_ne (x 0)).mono fun u0 hu0 => ?_)
    refine lintegral_mono_ae ((hae_ne (x 1)).mono fun u1 hu1 => ?_)
    refine lintegral_mono_ae ((hae_ne (x 2)).mono fun u2 hu2 => ?_)
    set u : R3 := WithLp.toLp 2 ![u0, u1, u2]
    have hu_eq : equivR3Prod.symm (u0, u1, u2) = u := equivR3Prod_symm_apply u0 u1 u2
    have h0 : (u - x) 0 = u0 - x 0 := rfl
    have h1 : (u - x) 1 = u1 - x 1 := rfl
    have h2 : (u - x) 2 = u2 - x 2 := rfl
    have ha0 : 0 < |x 0 - u0| := abs_pos.mpr (sub_ne_zero.mpr hu0.symm)
    have ha1 : 0 < |x 1 - u1| := abs_pos.mpr (sub_ne_zero.mpr hu1.symm)
    have ha2 : 0 < |x 2 - u2| := abs_pos.mpr (sub_ne_zero.mpr hu2.symm)
    have ham := amgm_3d_norm (u - x)
    rw [h0, h1, h2, abs_sub_comm u0, abs_sub_comm u1, abs_sub_comm u2] at ham
    have hprod_pos : 0 < 3 * (|x 0 - u0| * |x 1 - u1| * |x 2 - u2|) ^ (2 / 3 : ℝ) := by positivity
    have hpow := rpow_le_rpow_of_nonpos hprod_pos ham (by linarith : -(3 * α / 2) ≤ 0)
    have hnorm_eq : (‖u - x‖ ^ 2) ^ (-(3 * α / 2)) = ‖u - x‖ ^ (-(3 * α)) := by
      rw [← rpow_natCast ‖u - x‖ 2, ← rpow_mul (norm_nonneg _)]; congr 1; ring
    have hrhs_eq : (3 * (|x 0 - u0| * |x 1 - u1| * |x 2 - u2|) ^ (2 / 3 : ℝ)) ^ (-(3 * α / 2)) =
        K0 * (|x 0 - u0| ^ (-α) * (|x 1 - u1| ^ (-α) * |x 2 - u2| ^ (-α))) := by
      rw [mul_rpow (by norm_num) (by positivity), ← rpow_mul (by positivity),
        show (2 / 3 : ℝ) * -(3 * α / 2) = -α by ring,
        mul_rpow (mul_nonneg ha0.le ha1.le) ha2.le, mul_rpow ha0.le ha1.le, hK0_def, mul_assoc]
    rw [hnorm_eq, hrhs_eq] at hpow
    dsimp only [G]; rw [hu_eq]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hK0_pos.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  have h1 : (∫⁻ x : R3, (∫⁻ w : R3, ENNReal.ofReal (‖w‖ ^ (-(3 * α))) * g (x + w)) ^ q) ^ (1 / q) ≤
      ENNReal.ofReal K0 * (∫⁻ x0 : ℝ, ∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ, (riesz3D_R0 α G x0 x1 x2) ^ q) ^ (1 / q) := by
    have hle : ∫⁻ x : R3, (∫⁻ w : R3, ENNReal.ofReal (‖w‖ ^ (-(3 * α))) * g (x + w)) ^ q ≤
        ENNReal.ofReal (K0 ^ q) * ∫⁻ x0 : ℝ, ∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ, (riesz3D_R0 α G x0 x1 x2) ^ q := by
      calc ∫⁻ x : R3, (∫⁻ w : R3, ENNReal.ofReal (‖w‖ ^ (-(3 * α))) * g (x + w)) ^ q
          ≤ ∫⁻ x : R3, (ENNReal.ofReal K0 * riesz3D_R0 α G (x 0) (x 1) (x 2)) ^ q :=
            lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) hq_pos.le
        _ = ∫⁻ x : R3, ENNReal.ofReal (K0 ^ q) * (riesz3D_R0 α G (x 0) (x 1) (x 2)) ^ q := by
            refine lintegral_congr fun x => ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ENNReal.ofReal_rpow_of_nonneg hK0_pos.le hq_pos.le]
        _ = ENNReal.ofReal (K0 ^ q) * ∫⁻ x : R3, (riesz3D_R0 α G (x 0) (x 1) (x 2)) ^ q :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (K0 ^ q) * ∫⁻ x0 : ℝ, ∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ, (riesz3D_R0 α G x0 x1 x2) ^ q := by
            congr 1
            have hm : Measurable (fun x : R3 => (riesz3D_R0 α G (x 0) (x 1) (x 2)) ^ q) :=
              (hR0_m.comp equivR3Prod.measurable).pow_const q
            rw [lintegral_R3_eq_iterated hm]; rfl
    refine (ENNReal.rpow_le_rpow hle (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← rpow_mul hK0_pos.le, mul_one_div_cancel hq_pos.ne', rpow_one]
  have hstep0 : (∫⁻ x0 : ℝ, ∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ, (riesz3D_R0 α G x0 x1 x2) ^ q) ^ (1 / q) ≤
      ENNReal.ofReal C1 * (∫⁻ u0 : ℝ, (∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ, (riesz3D_R1 α G u0 x1 x2) ^ q) ^ (p / q)) ^ (1 / p) := by
    have hsw : ∫⁻ x0 : ℝ, ∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ, (riesz3D_R0 α G x0 x1 x2) ^ q =
        ∫⁻ y : ℝ × ℝ, ∫⁻ x0 : ℝ, (riesz1D α (fun u0 => riesz3D_R1 α G u0 y.1 y.2) x0) ^ q ∂volume ∂((volume : Measure ℝ).prod volume) := by
      have hm_y : Measurable (fun y : ℝ × ℝ => ∫⁻ x0 : ℝ, (riesz3D_R0 α G x0 y.1 y.2) ^ q) :=
        ((hR0_m.comp (measurable_snd.prodMk measurable_fst)).pow_const q).lintegral_prod_right'
      rw [show (∫⁻ y : ℝ × ℝ, ∫⁻ x0 : ℝ, (riesz1D α (fun u0 => riesz3D_R1 α G u0 y.1 y.2) x0) ^ q ∂volume ∂((volume : Measure ℝ).prod volume)) =
          ∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ, ∫⁻ x0 : ℝ, (riesz3D_R0 α G x0 x1 x2) ^ q from lintegral_prod _ hm_y.aemeasurable]
      have hm1 : Measurable (fun p : ℝ × ℝ => ∫⁻ x2 : ℝ, (riesz3D_R0 α G p.1 p.2 x2) ^ q) :=
        ((hR0_m.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).pow_const q).lintegral_prod_right'
      rw [lintegral_lintegral_swap hm1.aemeasurable]
      refine lintegral_congr fun x1 => ?_
      exact lintegral_lintegral_swap ((hR0_m.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).pow_const q).aemeasurable
    rw [hsw]
    have hF1_m : Measurable (Function.uncurry (fun (y : ℝ × ℝ) u0 => riesz3D_R1 α G u0 y.1 y.2)) := by
      have hm := hR1_m.comp (measurable_snd.prodMk measurable_fst : Measurable (fun p : (ℝ × ℝ) × ℝ => (p.2, p.1)))
      exact hm
    have hb := riesz1D_prod_bound (ν := (volume : Measure ℝ).prod volume) hα0 hα1 hq hC1_pos h1d hF1_m
    refine hb.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (lintegral_mono fun u0 =>
      ENNReal.rpow_le_rpow (le_of_eq ?_) (by positivity)) (by positivity)))
    exact lintegral_prod _ ((hR1_m.comp (measurable_const.prodMk measurable_id)).pow_const q).aemeasurable
  have hstep1 : ∀ u0 : ℝ, (∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ, (riesz3D_R1 α G u0 x1 x2) ^ q) ^ (1 / q) ≤
      ENNReal.ofReal (C1 ^ 2) * (∫⁻ u1 : ℝ, ∫⁻ u2 : ℝ, (G (u0, u1, u2)) ^ p) ^ (1 / p) := by
    intro u0
    have hsw : ∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ, (riesz3D_R1 α G u0 x1 x2) ^ q =
        ∫⁻ x2 : ℝ, ∫⁻ x1 : ℝ, (riesz1D α (fun u1 => riesz3D_R2 α G u0 u1 x2) x1) ^ q :=
      lintegral_lintegral_swap ((hR1_m.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).pow_const q).aemeasurable
    rw [hsw]
    have hF2_m : Measurable (Function.uncurry (fun x2 u1 => riesz3D_R2 α G u0 u1 x2)) := by
      have hm := hR2_m.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst) :
        Measurable (fun p : ℝ × ℝ => (u0, p.2, p.1)))
      exact hm
    have hb := riesz1D_prod_bound (ν := volume) hα0 hα1 hq hC1_pos h1d hF2_m
    refine hb.trans ?_
    have h2 : ∀ u1 : ℝ, (∫⁻ x2 : ℝ, (riesz3D_R2 α G u0 u1 x2) ^ q) ^ (p / q) ≤
        ENNReal.ofReal (C1 ^ p) * ∫⁻ u2 : ℝ, (G (u0, u1, u2)) ^ p := fun u1 => by
      have h1' := h1d (fun u2 => G (u0, u1, u2))
        (hG_m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      have hp' := ENNReal.rpow_le_rpow h1' hp_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_eq_div, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg hC1_pos.le hp_pos.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hp'
      exact hp'
    have hfin1 : (∫⁻ u1 : ℝ, (∫⁻ x2 : ℝ, (riesz3D_R2 α G u0 u1 x2) ^ q) ^ (p / q)) ^ (1 / p) ≤
        ENNReal.ofReal C1 * (∫⁻ u1 : ℝ, ∫⁻ u2 : ℝ, (G (u0, u1, u2)) ^ p) ^ (1 / p) := by
      have hsub := (lintegral_mono (μ := volume) h2).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      refine (ENNReal.rpow_le_rpow hsub (by positivity)).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← rpow_mul hC1_pos.le, mul_one_div_cancel hp_pos.ne', rpow_one]
    refine (mul_le_mul' le_rfl hfin1).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC1_pos.le, sq]
  refine h1.trans ((mul_le_mul' le_rfl hstep0).trans ?_)
  have h3p : ∀ u0 : ℝ, (∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ, (riesz3D_R1 α G u0 x1 x2) ^ q) ^ (p / q) ≤
      ENNReal.ofReal ((C1 ^ 2) ^ p) * ∫⁻ u1 : ℝ, ∫⁻ u2 : ℝ, (G (u0, u1, u2)) ^ p := fun u0 => by
    have hp' := ENNReal.rpow_le_rpow (hstep1 u0) hp_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hp'
    exact hp'
  have hfin : (∫⁻ u0 : ℝ, (∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ, (riesz3D_R1 α G u0 x1 x2) ^ q) ^ (p / q)) ^ (1 / p) ≤
      ENNReal.ofReal (C1 ^ 2) * (∫⁻ x : R3, (g x) ^ p) ^ (1 / p) := by
    have hsub := (lintegral_mono (μ := volume) h3p).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    refine (ENNReal.rpow_le_rpow hsub (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', rpow_one]
    refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (le_of_eq ?_) (by positivity))
    rw [lintegral_R3_eq_iterated (hg.pow_const p)]
    refine lintegral_congr fun u0 => lintegral_congr fun u1 => lintegral_congr fun u2 => ?_
    dsimp only [G]; rw [equivR3Prod_symm_apply]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hfin)).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hK0_pos.le, ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)) le_rfl

/-! ### 4. Scaling, Ball-Average Poincaré, Sobolev `L^6`, `W^{1, 12/5} ↪ B^{1/2}_{4,8}`, and `B^{1/2}_{4,8} ↪ L^{12}` -/

lemma lintegral_comp_smul_R3 (f : R3 → ℝ≥0∞) {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ y : R3, f (lam • y) = ENNReal.ofReal (lam ^ 3)⁻¹ * ∫⁻ z : R3, f z := by
  let e : R3 ≃ᵐ R3 := (Homeomorph.smul (isUnit_iff_ne_zero.2 hlam.ne').unit).toMeasurableEquiv
  have h1 : (∫⁻ y : R3, f (lam • y)) = ∫⁻ z : R3, f z ∂Measure.map (fun y : R3 => lam • y) volume :=
    (lintegral_map_equiv f e).symm
  have hfr : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  rw [h1, Measure.map_addHaar_smul (volume : Measure R3) hlam.ne', lintegral_smul_measure, smul_eq_mul,
    hfr, abs_of_pos (inv_pos.mpr (pow_pos hlam 3))]

open scoped Pointwise in
lemma volume_closedBall_R3 {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall (0 : R3) r) = ENNReal.ofReal (r ^ 3) * volume (Metric.closedBall (0 : R3) 1) := by
  have hsmul : Metric.closedBall (0 : R3) r = r • Metric.closedBall (0 : R3) 1 := by
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
    constructor
    · intro hx
      refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact (inv_mul_le_iff₀ hr).mpr (by simpa using hx)
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith
  have hfr : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  rw [hsmul, Measure.addHaar_smul volume r (Metric.closedBall (0 : R3) 1), hfr,
    abs_of_pos (pow_pos hr 3)]

lemma volume_closedBall_one_pos : 0 < (volume (Metric.closedBall (0 : R3) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0 : R3) zero_lt_one).ne'
    measure_closedBall_lt_top.ne

lemma lintegral_outer_rpow_neg7 :
    ∃ C7 : ℝ, 0 < C7 ∧ ∀ {R : ℝ}, 0 < R →
      ∫⁻ h in {h : R3 | R ≤ ‖h‖}, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) ≤ ENNReal.ofReal (C7 * R ^ (-(4 : ℝ))) := by
  set V1 : ℝ := (volume (Metric.closedBall (0 : R3) 1)).toReal
  have hV1 : 0 < V1 := volume_closedBall_one_pos
  have h1 : ∫⁻ u in {u : R3 | (1 : ℝ) ≤ ‖u‖}, ENNReal.ofReal (‖u‖ ^ (-(7 : ℝ))) ≤
      ENNReal.ofReal (16 * V1) := by
    let shell : ℕ → Set R3 := fun k => {u : R3 | (2 : ℝ) ^ k ≤ ‖u‖ ∧ ‖u‖ < (2 : ℝ) ^ (k + 1)}
    have hcov : {u : R3 | (1 : ℝ) ≤ ‖u‖} ⊆ ⋃ k : ℕ, shell k := by
      intro u hu
      obtain ⟨k, hk⟩ := exists_nat_gt (Real.logb 2 ‖u‖)
      have h1u : (1 : ℝ) ≤ ‖u‖ := hu
      have hpos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one h1u
      set m : ℕ := Nat.floor (Real.logb 2 ‖u‖)
      refine Set.mem_iUnion.mpr ⟨m, ?_, ?_⟩
      · have hm : (m : ℝ) ≤ Real.logb 2 ‖u‖ := Nat.floor_le (Real.logb_nonneg (by norm_num) h1u)
        have h2 := Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2) |>.mpr hm
        rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hpos] at h2
      · have hm : Real.logb 2 ‖u‖ < ((m + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
        have h2 := Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2) |>.mpr hm
        rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hpos] at h2
    have hterm : ∀ k : ℕ, ∫⁻ u in shell k, ENNReal.ofReal (‖u‖ ^ (-(7 : ℝ))) ≤
        ENNReal.ofReal (8 * V1 * ((1 / 16 : ℝ) ^ k)) := fun k => by
      have hsub : shell k ⊆ Metric.closedBall (0 : R3) ((2 : ℝ) ^ (k + 1)) := fun u hu => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hu.2.le
      have hbd : ∀ u ∈ shell k, ENNReal.ofReal (‖u‖ ^ (-(7 : ℝ))) ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-(7 : ℝ))) :=
        fun u hu => ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_nonpos (by positivity) hu.1 (by norm_num))
      refine (setLIntegral_mono_ae' (measurableSet_le measurable_const continuous_norm.measurable |>.inter
        (measurableSet_lt continuous_norm.measurable measurable_const)) (Eventually.of_forall hbd)).trans ?_
      rw [setLIntegral_const]
      refine (mul_le_mul' le_rfl (measure_mono hsub)).trans ?_
      rw [volume_closedBall_R3 (by positivity), ← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      change ((2 : ℝ) ^ k) ^ (-(7 : ℝ)) * (((2 : ℝ) ^ (k + 1)) ^ 3 * V1) = 8 * V1 * (1 / 16 : ℝ) ^ k
      rw [← rpow_natCast (2 : ℝ) k, ← rpow_mul (by norm_num),
        show ((2 : ℝ) ^ (k + 1)) ^ 3 = 8 * (2 : ℝ) ^ (3 * k) by ring,
        ← rpow_natCast (2 : ℝ) (3 * k)]
      have hmul : (2 : ℝ) ^ ((k : ℝ) * -7) * (2 : ℝ) ^ ((3 * k : ℕ) : ℝ) = (1 / 16 : ℝ) ^ k := by
        rw [← rpow_add (by norm_num), show (k : ℝ) * -7 + ((3 * k : ℕ) : ℝ) = (-4 : ℝ) * (k : ℝ) by push_cast; ring,
          rpow_mul (by norm_num), show (2 : ℝ) ^ (-4 : ℝ) = (1 / 16 : ℝ) by norm_num, rpow_natCast]
      calc (2 : ℝ) ^ ((k : ℝ) * -7) * (8 * (2 : ℝ) ^ ((3 * k : ℕ) : ℝ) * V1)
          = 8 * V1 * ((2 : ℝ) ^ ((k : ℝ) * -7) * (2 : ℝ) ^ ((3 * k : ℕ) : ℝ)) := by ring
        _ = 8 * V1 * (1 / 16 : ℝ) ^ k := by rw [hmul]
    calc ∫⁻ u in {u : R3 | (1 : ℝ) ≤ ‖u‖}, ENNReal.ofReal (‖u‖ ^ (-(7 : ℝ)))
        ≤ ∫⁻ u in ⋃ k : ℕ, shell k, ENNReal.ofReal (‖u‖ ^ (-(7 : ℝ))) := lintegral_mono_set hcov
      _ ≤ ∑' k : ℕ, ∫⁻ u in shell k, ENNReal.ofReal (‖u‖ ^ (-(7 : ℝ))) := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (8 * V1 * (1 / 16 : ℝ) ^ k) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' k : ℕ, 8 * V1 * (1 / 16 : ℝ) ^ k) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
      _ = ENNReal.ofReal (8 * V1 * (1 - 1 / 16 : ℝ)⁻¹) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ ≤ ENNReal.ofReal (16 * V1) := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨16 * V1, by positivity, fun {R} hR => ?_⟩
  have hsc : ∫⁻ h in {h : R3 | R ≤ ‖h‖}, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) =
      ENNReal.ofReal (R ^ (-(4 : ℝ))) * ∫⁻ u in {u : R3 | (1 : ℝ) ≤ ‖u‖}, ENNReal.ofReal (‖u‖ ^ (-(7 : ℝ))) := by
    have hms1 : MeasurableSet {h : R3 | R ≤ ‖h‖} := measurableSet_le measurable_const continuous_norm.measurable
    have hms2 : MeasurableSet {u : R3 | (1 : ℝ) ≤ ‖u‖} := measurableSet_le measurable_const continuous_norm.measurable
    rw [← lintegral_indicator hms1, ← lintegral_indicator hms2]
    have hcomp := lintegral_comp_smul_R3 (fun h : R3 => {h : R3 | R ≤ ‖h‖}.indicator (fun h => ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ)))) h) hR
    have hpt : (fun u : R3 => {h : R3 | R ≤ ‖h‖}.indicator (fun h => ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ)))) (R • u)) =
        fun u => ENNReal.ofReal (R ^ (-(7 : ℝ))) * {u : R3 | (1 : ℝ) ≤ ‖u‖}.indicator (fun u => ENNReal.ofReal (‖u‖ ^ (-(7 : ℝ)))) u := by
      ext u; simp only [Set.indicator, Set.mem_setOf_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      have hiff : R ≤ R * ‖u‖ ↔ 1 ≤ ‖u‖ := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      by_cases hu : 1 ≤ ‖u‖
      · rw [if_pos (hiff.mpr hu), if_pos hu, mul_rpow hR.le (norm_nonneg u), ENNReal.ofReal_mul (by positivity)]
      · rw [if_neg (fun h => hu (hiff.mp h)), if_neg hu, mul_zero]
    rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hcomp
    have hmul : ENNReal.ofReal (R ^ 3) * (ENNReal.ofReal (R ^ (-(7 : ℝ))) *
        ∫⁻ u, {u : R3 | (1 : ℝ) ≤ ‖u‖}.indicator (fun u => ENNReal.ofReal (‖u‖ ^ (-(7 : ℝ)))) u) =
        ENNReal.ofReal (R ^ 3) * (ENNReal.ofReal (R ^ 3)⁻¹ *
        ∫⁻ h, {h : R3 | R ≤ ‖h‖}.indicator (fun h => ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ)))) h) := by
      rw [hcomp]
    rw [← mul_assoc (ENNReal.ofReal (R ^ 3)) (ENNReal.ofReal (R ^ 3)⁻¹),
      ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_pos hR 3).ne',
      ENNReal.ofReal_one, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hmul
    rw [← hmul]
    congr 2
    rw [← rpow_natCast R 3, ← rpow_add hR]; norm_num
  rw [hsc]
  refine (mul_le_mul' le_rfl h1).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- Ball-average Poincaré inequality: if `‖f(y + z) - f(y)‖ ≤ ‖z‖ ∫_0^1 G(y + θ z) dθ` a.e. in `z`,
then `V_r⁻¹ ∫_{B_r} ‖f(y+z) - f(y)‖ ≤ C ∫_{B_r} ‖w‖^(-2) G(y + w) dw`. -/
lemma poincare_ball_avg_le {G : R3 → ℝ≥0∞} (hG : Measurable G) {f : R3 → ℂ} {y : R3}
    (hftc : ∀ᵐ z : R3 ∂volume, ENNReal.ofReal ‖f (y + z) - f y‖ ≤
      ENNReal.ofReal ‖z‖ * ∫⁻ θ in Ioo (0 : ℝ) 1, G (y + θ • z))
    {r : ℝ} (hr : 0 < r) :
    (volume (Metric.closedBall (0 : R3) r))⁻¹ *
      ∫⁻ z in Metric.closedBall (0 : R3) r, ENNReal.ofReal ‖f (y + z) - f y‖ ≤
      ENNReal.ofReal (1 / (3 * (volume (Metric.closedBall (0 : R3) 1)).toReal)) *
        ∫⁻ w in Metric.closedBall (0 : R3) r, ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ))) * G (y + w) := by
  set V1 : ℝ := (volume (Metric.closedBall (0 : R3) 1)).toReal
  have hV1 : 0 < V1 := volume_closedBall_one_pos
  have h1 : ∫⁻ z in Metric.closedBall (0 : R3) r, ENNReal.ofReal ‖f (y + z) - f y‖ ≤
      ∫⁻ θ in Ioo (0 : ℝ) 1, ∫⁻ z in Metric.closedBall (0 : R3) r,
        ENNReal.ofReal ‖z‖ * G (y + θ • z) := by
    have hae : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : R3) r)),
        ENNReal.ofReal ‖f (y + z) - f y‖ ≤ ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖z‖ * G (y + θ • z) := by
      refine (ae_restrict_of_ae hftc).mono fun z hz => hz.trans (le_of_eq ?_)
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    refine (lintegral_mono_ae hae).trans (le_of_eq ?_)
    have hm : Measurable (fun p : R3 × ℝ => ENNReal.ofReal ‖p.1‖ * G (y + p.2 • p.1)) :=
      (continuous_fst.norm.measurable.ennreal_ofReal).mul
        (hG.comp (measurable_const.add (continuous_snd.smul continuous_fst).measurable))
    exact lintegral_lintegral_swap hm.aemeasurable
  have h2 : ∀ θ ∈ Ioo (0 : ℝ) 1,
      ∫⁻ z in Metric.closedBall (0 : R3) r, ENNReal.ofReal ‖z‖ * G (y + θ • z) =
        ENNReal.ofReal (θ ^ (-(4 : ℝ))) *
          ∫⁻ w in Metric.closedBall (0 : R3) r,
            if ‖w‖ ≤ θ * r then ENNReal.ofReal ‖w‖ * G (y + w) else 0 := by
    intro θ hθ
    have hθ0 : 0 < θ := hθ.1
    rw [← lintegral_indicator measurableSet_closedBall, ← lintegral_indicator measurableSet_closedBall]
    have hpt : (fun z : R3 => (Metric.closedBall (0 : R3) r).indicator (fun z => ENNReal.ofReal ‖z‖ * G (y + θ • z)) z) =
        fun z => ENNReal.ofReal (θ⁻¹) * (fun w : R3 => (Metric.closedBall (0 : R3) r).indicator
          (fun w => if ‖w‖ ≤ θ * r then ENNReal.ofReal ‖w‖ * G (y + w) else 0) w) (θ • z) := by
      ext z
      simp only [Set.indicator, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hθ0]
      by_cases hz : ‖z‖ ≤ r
      · have hw1 : θ * ‖z‖ ≤ r := by nlinarith [hθ.2, norm_nonneg z]
        have hw2 : θ * ‖z‖ ≤ θ * r := by nlinarith
        rw [if_pos hz, if_pos hw1, if_pos hw2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel_left₀ hθ0.ne']
      · by_cases hw1 : θ * ‖z‖ ≤ r
        · have hw2 : ¬ (θ * ‖z‖ ≤ θ * r) := by intro h; exact hz (le_of_mul_le_mul_left h hθ0)
          rw [if_neg hz, if_pos hw1, if_neg hw2, mul_zero]
        · rw [if_neg hz, if_neg hw1, mul_zero]
    rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_comp_smul_R3 _ hθ0,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [← rpow_neg_one θ, ← rpow_natCast θ 3, ← rpow_neg hθ0.le, ← rpow_add hθ0]; norm_num
  have h3 : ∫⁻ θ in Ioo (0 : ℝ) 1, ∫⁻ z in Metric.closedBall (0 : R3) r, ENNReal.ofReal ‖z‖ * G (y + θ • z) ≤
      ENNReal.ofReal (r ^ 3 / 3) * ∫⁻ w in Metric.closedBall (0 : R3) r,
        ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ))) * G (y + w) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo h2]
    have hm : Measurable (fun p : ℝ × R3 =>
        ENNReal.ofReal (p.1 ^ (-(4 : ℝ))) *
          if ‖p.2‖ ≤ p.1 * r then ENNReal.ofReal ‖p.2‖ * G (y + p.2) else 0) :=
      ((measurable_fst.pow_const (-(4 : ℝ))).ennreal_ofReal).mul
        (((continuous_snd.norm.measurable.ennreal_ofReal).mul (hG.comp (measurable_const.add measurable_snd))).ite
          (measurableSet_le continuous_snd.norm.measurable (measurable_fst.mul measurable_const))
          measurable_const)
    have hsw : ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (θ ^ (-(4 : ℝ))) *
          ∫⁻ w in Metric.closedBall (0 : R3) r, (if ‖w‖ ≤ θ * r then ENNReal.ofReal ‖w‖ * G (y + w) else 0) =
        ∫⁻ w in Metric.closedBall (0 : R3) r,
          (∫⁻ θ in Ioo (0 : ℝ) 1, if ‖w‖ ≤ θ * r then ENNReal.ofReal (θ ^ (-(4 : ℝ))) else 0) *
            (ENNReal.ofReal ‖w‖ * G (y + w)) := by
      have hpull : ∀ θ, ENNReal.ofReal (θ ^ (-(4 : ℝ))) *
          ∫⁻ w in Metric.closedBall (0 : R3) r, (if ‖w‖ ≤ θ * r then ENNReal.ofReal ‖w‖ * G (y + w) else 0) =
          ∫⁻ w in Metric.closedBall (0 : R3) r, ENNReal.ofReal (θ ^ (-(4 : ℝ))) *
            (if ‖w‖ ≤ θ * r then ENNReal.ofReal ‖w‖ * G (y + w) else 0) :=
        fun _ => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      simp_rw [hpull]
      rw [lintegral_lintegral_swap hm.aemeasurable]
      refine lintegral_congr fun w => ?_
      have hmθ : Measurable (fun θ : ℝ => if ‖w‖ ≤ θ * r then ENNReal.ofReal (θ ^ (-(4 : ℝ))) else 0) :=
        ((measurable_id.pow_const (-(4 : ℝ))).ennreal_ofReal).ite
          (measurableSet_le measurable_const (measurable_id.mul measurable_const)) measurable_const
      symm
      rw [← lintegral_mul_const _ hmθ]
      refine lintegral_congr fun θ => ?_
      split_ifs <;> simp
    rw [hsw, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hae0 : ∀ᵐ w : R3 ∂(volume.restrict (Metric.closedBall (0 : R3) r)), w ≠ 0 := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]; simp
    refine lintegral_mono_ae (hae0.mono fun w hw => ?_)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hθ_bd : ∫⁻ θ in Ioo (0 : ℝ) 1, (if ‖w‖ ≤ θ * r then ENNReal.ofReal (θ ^ (-(4 : ℝ))) else 0) ≤
        ENNReal.ofReal (r ^ 3 / 3 * ‖w‖ ^ (-(3 : ℝ))) := by
      have hsub : ∀ θ ∈ Ioo (0 : ℝ) 1,
          (if ‖w‖ ≤ θ * r then ENNReal.ofReal (θ ^ (-(4 : ℝ))) else 0) ≤
          (Ici (‖w‖ / r)).indicator (fun θ => ENNReal.ofReal (θ ^ (-(4 : ℝ)))) θ := fun θ _ => by
        simp only [Set.indicator, Set.mem_Ici]
        by_cases h : ‖w‖ ≤ θ * r
        · rw [if_pos h, if_pos ((div_le_iff₀ hr).mpr h)]
        · rw [if_neg h]; exact zero_le
      calc ∫⁻ θ in Ioo (0 : ℝ) 1, (if ‖w‖ ≤ θ * r then ENNReal.ofReal (θ ^ (-(4 : ℝ))) else 0)
          ≤ ∫⁻ θ in Ioo (0 : ℝ) 1, (Ici (‖w‖ / r)).indicator (fun θ => ENNReal.ofReal (θ ^ (-(4 : ℝ)))) θ :=
            setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hsub)
        _ ≤ ∫⁻ θ : ℝ, (Ici (‖w‖ / r)).indicator (fun θ => ENNReal.ofReal (θ ^ (-(4 : ℝ)))) θ :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ θ in Ioi (‖w‖ / r), ENNReal.ofReal (θ ^ (-(4 : ℝ))) := by
            rw [lintegral_indicator measurableSet_Ici, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
        _ = ENNReal.ofReal ((‖w‖ / r) ^ (-(3 : ℝ)) / 3) := by
            simpa [show (-1 - 3 : ℝ) = -4 by norm_num] using lintegral_Ioi_rpow_neg (by norm_num : (0 : ℝ) < 3) (by positivity : 0 < ‖w‖ / r)
        _ = ENNReal.ofReal (r ^ 3 / 3 * ‖w‖ ^ (-(3 : ℝ))) := by
            congr 1; rw [div_rpow hw_pos.le hr.le, rpow_neg hr.le, div_inv_eq_mul, rpow_ofNat]; ring
    refine (mul_le_mul' hθ_bd le_rfl).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_rfl
    calc r ^ 3 / 3 * ‖w‖ ^ (-(3 : ℝ)) * ‖w‖ = r ^ 3 / 3 * (‖w‖ ^ (-(3 : ℝ)) * ‖w‖ ^ (1 : ℝ)) := by rw [rpow_one]; ring
      _ = r ^ 3 / 3 * ‖w‖ ^ (-(2 : ℝ)) := by rw [← rpow_add hw_pos]; norm_num
  have hVr : (volume (Metric.closedBall (0 : R3) r))⁻¹ = ENNReal.ofReal ((r ^ 3 * V1)⁻¹) := by
    rw [volume_closedBall_R3 hr, ← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [hVr]
  refine (mul_le_mul' le_rfl (h1.trans h3)).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_rfl
  field_simp [hr.ne', hV1.ne']

/-- 3D Sobolev `W^{1,2} ↪ L^6` for Schwartz functions via ball-average Poincaré + 3D HLS (`α = 2/3, q = 6`). -/
lemma sobolev_3d_L6_schwartz :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap R3 ℂ,
      ∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 6) ≤
        ENNReal.ofReal C * (∑ k : Fin 3, ∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (f : R3 → ℂ) y (single k 1)‖ ^ 2)) ^ (3 : ℝ) := by
  obtain ⟨C3, hC3_pos, h3d⟩ := riesz3D_strong (α := 2 / 3) (q := 6) (by norm_num) (by norm_num) (by norm_num)
  set V1 : ℝ := (volume (Metric.closedBall (0 : R3) 1)).toReal
  have hV1 : 0 < V1 := volume_closedBall_one_pos
  set cP : ℝ := 1 / (3 * V1)
  have hcP : 0 < cP := by positivity
  refine ⟨(cP * C3) ^ 6 * 3 ^ 3, by positivity, fun f => ?_⟩
  let G : R3 → ℝ≥0∞ := fun x => ENNReal.ofReal (∑ k : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) x (single k 1)‖)
  have hG_m : Measurable G := by
    refine (Finset.measurable_sum _ fun k _ => ?_).ennreal_ofReal
    exact (SchwartzMap.evalCLM ℝ R3 ℂ (single k 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).continuous.norm.measurable
  -- Segment FTC bound for Schwartz f
  have hftc : ∀ y z : R3, ENNReal.ofReal ‖(f : R3 → ℂ) (y + z) - f y‖ ≤
      ENNReal.ofReal ‖z‖ * ∫⁻ θ in Ioo (0 : ℝ) 1, G (y + θ • z) := by
    intro y z
    let γ : ℝ → ℂ := fun θ => f (y + θ • z)
    have hγ_d : ∀ θ : ℝ, HasDerivAt γ (fderiv ℝ (f : R3 → ℂ) (y + θ • z) z) θ := fun θ => by
      have hlin : HasDerivAt (fun t : ℝ => y + t • z) z θ := by
        simpa using (hasDerivAt_id θ).smul_const z |>.const_add y
      exact (f.differentiableAt.hasFDerivAt).comp_hasDerivAt θ hlin
    have hγ'_cont : Continuous (fun θ : ℝ => fderiv ℝ (f : R3 → ℂ) (y + θ • z) z) := by
      have hfd_cont : Continuous (fun x : R3 => fderiv ℝ (f : R3 → ℂ) x) :=
        (f.smooth 1).continuous_fderiv (by simp)
      exact (hfd_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
    have hftc_eq : f (y + z) - f y = ∫ θ in (0 : ℝ)..1, fderiv ℝ (f : R3 → ℂ) (y + θ • z) z := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hγ_d θ) (hγ'_cont.intervalIntegrable 0 1)
      simpa [γ] using h.symm
    have hnorm_le : ‖f (y + z) - f y‖ ≤ ‖z‖ * ∫ θ in Ioo (0 : ℝ) 1, ∑ k : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) (y + θ • z) (single k 1)‖ := by
      rw [hftc_eq, intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ?_ (Eventually.of_forall fun θ => ?_)
      · have hc : Continuous (fun θ : ℝ => ‖z‖ * ∑ k : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) (y + θ • z) (single k 1)‖) :=
          continuous_const.mul (continuous_finset_sum _ fun k _ =>
            ((SchwartzMap.evalCLM ℝ R3 ℂ (single k 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).continuous.comp
              (continuous_const.add (continuous_id.smul continuous_const))).norm)
        exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      · have hz_eq : z = ∑ k : Fin 3, (z k) • single k (1 : ℝ) := by
          ext j; rw [Fin.sum_univ_three]; fin_cases j <;> simp [EuclideanSpace.single_apply]
        have hlin : fderiv ℝ (f : R3 → ℂ) (y + θ • z) z =
            ∑ k : Fin 3, (z k) • fderiv ℝ (f : R3 → ℂ) (y + θ • z) (single k 1) := by
          calc fderiv ℝ (f : R3 → ℂ) (y + θ • z) z
              = fderiv ℝ (f : R3 → ℂ) (y + θ • z) (∑ k : Fin 3, (z k) • single k (1 : ℝ)) := by rw [← hz_eq]
            _ = ∑ k : Fin 3, fderiv ℝ (f : R3 → ℂ) (y + θ • z) ((z k) • single k (1 : ℝ)) := map_sum _ _ _
            _ = ∑ k : Fin 3, (z k) • fderiv ℝ (f : R3 → ℂ) (y + θ • z) (single k 1) := by simp_rw [map_smul]
        calc ‖fderiv ℝ (f : R3 → ℂ) (y + θ • z) z‖
            = ‖∑ k : Fin 3, (z k) • fderiv ℝ (f : R3 → ℂ) (y + θ • z) (single k 1)‖ := by rw [hlin]
          _ ≤ ∑ k : Fin 3, ‖(z k) • fderiv ℝ (f : R3 → ℂ) (y + θ • z) (single k 1)‖ := norm_sum_le _ _
          _ ≤ ∑ k : Fin 3, ‖z‖ * ‖fderiv ℝ (f : R3 → ℂ) (y + θ • z) (single k 1)‖ := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le z k) (norm_nonneg _)
          _ = ‖z‖ * ∑ k : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) (y + θ • z) (single k 1)‖ := (Finset.mul_sum _ _ _).symm
    refine (ENNReal.ofReal_le_ofReal hnorm_le).trans ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _)]
    refine mul_le_mul' le_rfl ?_
    have hc : Continuous (fun θ : ℝ => ∑ k : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) (y + θ • z) (single k 1)‖) :=
      continuous_finset_sum _ fun k _ =>
        ((SchwartzMap.evalCLM ℝ R3 ℂ (single k 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))).norm
    have hi : IntegrableOn (fun θ : ℝ => ∑ k : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) (y + θ • z) (single k 1)‖) (Ioo 0 1) volume :=
      hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  -- Pointwise Riesz potential bound by letting r → ∞
  have hpt : ∀ y : R3, ENNReal.ofReal ‖f y‖ ≤
      ENNReal.ofReal cP * ∫⁻ w : R3, ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ))) * G (y + w) := by
    intro y
    set I_riesz : ℝ≥0∞ := ENNReal.ofReal cP * ∫⁻ w : R3, ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ))) * G (y + w)
    have hball : ∀ r : ℝ, 0 < r → ENNReal.ofReal ‖f y‖ ≤
        (volume (Metric.closedBall (0 : R3) r))⁻¹ * (∫⁻ u : R3, ENNReal.ofReal ‖f u‖) + I_riesz := by
      intro r hr
      have hVr_pos : volume (Metric.closedBall (0 : R3) r) ≠ 0 :=
        (Metric.measure_closedBall_pos volume (0 : R3) hr).ne'
      have hVr_top : volume (Metric.closedBall (0 : R3) r) ≠ ⊤ := measure_closedBall_lt_top.ne
      have htri : ∀ z : R3, ENNReal.ofReal ‖f y‖ ≤ ENNReal.ofReal ‖f (y + z)‖ + ENNReal.ofReal ‖f (y + z) - f y‖ := fun z => by
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by have := norm_sub_le (f (y + z)) (f (y + z) - f y); simpa using this)
      have hint_tri : ∫⁻ z in Metric.closedBall (0 : R3) r, ENNReal.ofReal ‖f y‖ ≤
          ∫⁻ z in Metric.closedBall (0 : R3) r, (ENNReal.ofReal ‖f (y + z)‖ + ENNReal.ofReal ‖f (y + z) - f y‖) :=
        setLIntegral_mono_ae' measurableSet_closedBall (Eventually.of_forall fun z _ => htri z)
      have hm_fy : Measurable (fun z : R3 => ENNReal.ofReal ‖f (y + z)‖) :=
        (f.continuous.comp (continuous_const.add continuous_id)).norm.measurable.ennreal_ofReal
      rw [setLIntegral_const, lintegral_add_left hm_fy] at hint_tri
      have hmul := mul_le_mul' (le_refl (volume (Metric.closedBall (0 : R3) r))⁻¹) hint_tri
      rw [mul_left_comm, ENNReal.inv_mul_cancel hVr_pos hVr_top, mul_one, mul_add] at hmul
      refine hmul.trans (add_le_add ?_ ?_)
      · refine mul_le_mul' le_rfl ?_
        calc ∫⁻ z in Metric.closedBall (0 : R3) r, ENNReal.ofReal ‖f (y + z)‖
            ≤ ∫⁻ z : R3, ENNReal.ofReal ‖f (y + z)‖ := setLIntegral_le_lintegral _ _
          _ = ∫⁻ u : R3, ENNReal.ofReal ‖f u‖ := lintegral_add_left_eq_self (fun u => ENNReal.ofReal ‖f u‖) y
      · refine (poincare_ball_avg_le hG_m (Eventually.of_forall (hftc y)) hr).trans ?_
        exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
    -- Let r → ∞: (volume B_r)⁻¹ * ‖f‖_{L^1} → 0 since f ∈ L^1
    have hf_L1 : ∫⁻ u : R3, ENNReal.ofReal ‖f u‖ ≠ ⊤ := by
      have hi := f.integrable (μ := volume)
      have hlt := hi.2
      exact (lt_of_le_of_lt (lintegral_mono fun u => by rw [ofReal_norm]) hlt).ne
    have hlim : Tendsto (fun n : ℕ => (volume (Metric.closedBall (0 : R3) ((n : ℝ) + 1)))⁻¹ *
        (∫⁻ u : R3, ENNReal.ofReal ‖f u‖) + I_riesz) atTop (nhds (0 + I_riesz)) := by
      refine Tendsto.add ?_ tendsto_const_nhds
      have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal ((((n : ℝ) + 1) ^ 3 * V1)⁻¹)) atTop (nhds 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have hinf : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 3 * V1) atTop atTop :=
          ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_mul_const hV1
        exact tendsto_inv_atTop_zero.comp hinf
      have heq : ∀ n : ℕ, (volume (Metric.closedBall (0 : R3) ((n : ℝ) + 1)))⁻¹ =
          ENNReal.ofReal ((((n : ℝ) + 1) ^ 3 * V1)⁻¹) := fun n => by
        rw [volume_closedBall_R3 (by positivity), ← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
          ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
      simp_rw [heq]
      simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hf_L1)
    rw [zero_add] at hlim
    exact ge_of_tendsto' hlim fun n => hball ((n : ℝ) + 1) (by positivity)
  -- Apply 3D HLS (α = 2/3, q = 6, p = 2)
  have hL6 : (∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 6)) ^ (1 / 6 : ℝ) ≤
      ENNReal.ofReal (cP * C3) * (∫⁻ y : R3, (G y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have hle : ∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 6) ≤
        ENNReal.ofReal (cP ^ 6) * ∫⁻ y : R3, (∫⁻ w : R3, ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ))) * G (y + w)) ^ (6 : ℝ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      have hp := ENNReal.rpow_le_rpow (hpt y) (by norm_num : (0 : ℝ) ≤ 6)
      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_ofNat,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg hcP.le (by norm_num),
        Real.rpow_ofNat] at hp
      exact hp
    refine (ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← rpow_natCast cP 6, ← rpow_mul hcP.le, show ((6 : ℕ) : ℝ) * (1 / 6) = 1 by norm_num, rpow_one]
    have h3 := h3d G hG_m
    have h3a : -(3 * (2 / 3 : ℝ)) = -(2 : ℝ) := by norm_num
    have h3b : (1 - (2 / 3 : ℝ) + 1 / 6)⁻¹ = 2 := by norm_num
    rw [h3a, h3b] at h3
    refine (mul_le_mul' le_rfl h3).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hcP.le]
  have hpow6 := ENNReal.rpow_le_rpow hL6 (by norm_num : (0 : ℝ) ≤ 6)
  rw [← ENNReal.rpow_mul, show (1 / 6 : ℝ) * 6 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    Real.rpow_ofNat, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 6 = 3 by norm_num] at hpow6
  refine hpow6.trans ?_
  have hG2 : ∫⁻ y : R3, (G y) ^ (2 : ℝ) ≤
      ENNReal.ofReal 3 * ∑ k : Fin 3, ∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ (f : R3 → ℂ) y (single k 1)‖ ^ 2) := by
    have hm_k : ∀ k : Fin 3, Measurable (fun y : R3 => ENNReal.ofReal (‖fderiv ℝ (f : R3 → ℂ) y (single k 1)‖ ^ 2)) := fun k =>
      ((SchwartzMap.evalCLM ℝ R3 ℂ (single k 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).continuous.norm.measurable.pow_const 2).ennreal_ofReal
    rw [← lintegral_finset_sum _ (fun k _ => hm_k k), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    dsimp only [G]
    rw [ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num),
      Real.rpow_two, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    nlinarith [sq_nonneg (‖fderiv ℝ (f : R3 → ℂ) y (single 0 1)‖ - ‖fderiv ℝ (f : R3 → ℂ) y (single 1 1)‖),
      sq_nonneg (‖fderiv ℝ (f : R3 → ℂ) y (single 1 1)‖ - ‖fderiv ℝ (f : R3 → ℂ) y (single 2 1)‖),
      sq_nonneg (‖fderiv ℝ (f : R3 → ℂ) y (single 2 1)‖ - ‖fderiv ℝ (f : R3 → ℂ) y (single 0 1)‖)]
  refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hG2 (by norm_num))).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
    Real.rpow_ofNat, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- `W^{1, 12/5} ↪ B^{1/2}_{4, 8}` via ball-average Poincaré + Minkowski + 3D HLS (`α = 5/6, q = 4`).
Works for ANY measurable `f` and `G` satisfying the segment FTC bound a.e. -/
lemma poincare_besov_W1_12_5 :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : R3 → ℂ) (G : R3 → ℝ≥0∞), Measurable f → Measurable G →
      (∀ᵐ y : R3 ∂volume, ∀ᵐ z : R3 ∂volume,
        ENNReal.ofReal ‖f (y + z) - f y‖ ≤ ENNReal.ofReal ‖z‖ * ∫⁻ θ in Ioo (0 : ℝ) 1, G (y + θ • z)) →
      ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
          (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ) ≤
        ENNReal.ofReal C * (∫⁻ y : R3, (G y) ^ (12 / 5 : ℝ)) ^ (10 / 3 : ℝ) := by
  obtain ⟨C3, hC3_pos, h3d⟩ := riesz3D_strong (α := 5 / 6) (q := 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C7, hC7_pos, h7⟩ := lintegral_outer_rpow_neg7
  set V1 : ℝ := (volume (Metric.closedBall (0 : R3) 1)).toReal
  have hV1 : 0 < V1 := volume_closedBall_one_pos
  set cP : ℝ := 1 / (3 * V1)
  have hcP : 0 < cP := by positivity
  set K_const : ℝ := (9 * cP) ^ 8 * 32 ^ 2 * (C7 * 16) * C3 ^ 8
  refine ⟨K_const, by positivity, fun f G hf hG hftc => ?_⟩
  let J : ℝ → R3 → ℝ≥0∞ := fun R y =>
    ∫⁻ w in Metric.closedBall (0 : R3) R, ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ))) * G (y + w)
  have hstep1 : ∀ h : R3, h ≠ 0 →
      (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ) ≤
        ENNReal.ofReal ((9 * cP) ^ 8 * 32 ^ 2) * (∫⁻ y : R3, (J (2 * ‖h‖) y) ^ (4 : ℝ)) ^ (2 : ℝ) := by
    intro h hh
    have hr : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have hftc_h : ∀ᵐ y : R3 ∂volume, ∀ᵐ z : R3 ∂volume,
        ENNReal.ofReal ‖f ((y + h) + z) - f (y + h)‖ ≤ ENNReal.ofReal ‖z‖ * ∫⁻ θ in Ioo (0 : ℝ) 1, G ((y + h) + θ • z) :=
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hftc
    have hpt_y : ∀ᵐ y : R3 ∂volume, ENNReal.ofReal ‖f (y + h) - f y‖ ≤
        ENNReal.ofReal (9 * cP) * (J (2 * ‖h‖) y + J (2 * ‖h‖) (y + h)) := by
      filter_upwards [hftc, hftc_h] with y hy hyh
      have hVr_pos : volume (Metric.closedBall (0 : R3) ‖h‖) ≠ 0 :=
        (Metric.measure_closedBall_pos volume (0 : R3) hr).ne'
      have hVr_top : volume (Metric.closedBall (0 : R3) ‖h‖) ≠ ⊤ := measure_closedBall_lt_top.ne
      have htri : ∀ z : R3, ENNReal.ofReal ‖f (y + h) - f y‖ ≤
          ENNReal.ofReal ‖f (y + z) - f y‖ + ENNReal.ofReal ‖f (y + z) - f (y + h)‖ := fun z => by
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by
          have := norm_add_le (f (y + z) - f y) (f (y + h) - f (y + z))
          rw [norm_sub_rev (f (y + h)) (f (y + z))] at this
          simpa using this)
      have hint_tri : ∫⁻ z in Metric.closedBall (0 : R3) ‖h‖, ENNReal.ofReal ‖f (y + h) - f y‖ ≤
          ∫⁻ z in Metric.closedBall (0 : R3) ‖h‖, (ENNReal.ofReal ‖f (y + z) - f y‖ + ENNReal.ofReal ‖f (y + z) - f (y + h)‖) :=
        setLIntegral_mono_ae' measurableSet_closedBall (Eventually.of_forall fun z _ => htri z)
      have hm1 : Measurable (fun z : R3 => ENNReal.ofReal ‖f (y + z) - f y‖) :=
        ((hf.comp (measurable_const.add measurable_id)).sub measurable_const).norm.ennreal_ofReal
      rw [setLIntegral_const, lintegral_add_left hm1] at hint_tri
      have hmul := mul_le_mul' (le_refl (volume (Metric.closedBall (0 : R3) ‖h‖))⁻¹) hint_tri
      rw [mul_left_comm, ENNReal.inv_mul_cancel hVr_pos hVr_top, mul_one, mul_add] at hmul
      have hb1 : (volume (Metric.closedBall (0 : R3) ‖h‖))⁻¹ *
          ∫⁻ z in Metric.closedBall (0 : R3) ‖h‖, ENNReal.ofReal ‖f (y + z) - f y‖ ≤
          ENNReal.ofReal cP * J (2 * ‖h‖) y :=
        (poincare_ball_avg_le hG hy hr).trans
          (mul_le_mul' le_rfl (lintegral_mono_set (Metric.closedBall_subset_closedBall (by linarith))))
      have hb2 : (volume (Metric.closedBall (0 : R3) ‖h‖))⁻¹ *
          ∫⁻ z in Metric.closedBall (0 : R3) ‖h‖, ENNReal.ofReal ‖f (y + z) - f (y + h)‖ ≤
          ENNReal.ofReal (8 * cP) * J (2 * ‖h‖) (y + h) := by
        have hvol8 : (volume (Metric.closedBall (0 : R3) ‖h‖))⁻¹ =
            ENNReal.ofReal 8 * (volume (Metric.closedBall (0 : R3) (2 * ‖h‖)))⁻¹ := by
          have hv1 := volume_closedBall_R3 hr
          have hv2 := volume_closedBall_R3 (r := 2 * ‖h‖) (by positivity)
          rw [hv1, hv2, ← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; field_simp [hr.ne', hV1.ne']; ring
        have hch : ∫⁻ z in Metric.closedBall (0 : R3) ‖h‖, ENNReal.ofReal ‖f (y + z) - f (y + h)‖ ≤
            ∫⁻ u in Metric.closedBall (0 : R3) (2 * ‖h‖), ENNReal.ofReal ‖f ((y + h) + u) - f (y + h)‖ := by
          rw [← lintegral_indicator measurableSet_closedBall, ← lintegral_indicator measurableSet_closedBall]
          have htr := (lintegral_sub_right_eq_self (μ := volume) (fun u : R3 =>
            (Metric.closedBall (0 : R3) ‖h‖).indicator (fun z => ENNReal.ofReal ‖f (y + z) - f (y + h)‖) (u + h)) h).symm
          have heq1 : (fun z : R3 => (Metric.closedBall (0 : R3) ‖h‖).indicator (fun z => ENNReal.ofReal ‖f (y + z) - f (y + h)‖) z) =
              fun z => (Metric.closedBall (0 : R3) ‖h‖).indicator (fun z => ENNReal.ofReal ‖f (y + z) - f (y + h)‖) ((z - h) + h) := by
            ext z; rw [sub_add_cancel]
          rw [heq1, ← htr]
          refine lintegral_mono fun u => ?_
          simp only [Set.indicator, Metric.mem_closedBall, dist_zero_right]
          by_cases hu : ‖u + h‖ ≤ ‖h‖
          · have hu2 : ‖u‖ ≤ 2 * ‖h‖ := by
              have := norm_sub_le (u + h) h; rw [add_sub_cancel_right] at this; linarith
            rw [if_pos hu, if_pos hu2, show (y + h) + u = y + (u + h) by abel]
          · rw [if_neg hu]; exact zero_le
        rw [hvol8, mul_assoc]
        refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hch)).trans ?_
        refine (mul_le_mul' le_rfl (poincare_ball_avg_le hG hyh (by positivity))).trans ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      refine hmul.trans ((add_le_add hb1 hb2).trans ?_)
      rw [mul_add]
      exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
    have hL4 : ∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4) ≤
        ENNReal.ofReal ((9 * cP) ^ 4 * 32) * ∫⁻ y : R3, (J (2 * ‖h‖) y) ^ (4 : ℝ) := by
      have hJ_m : Measurable (fun y : R3 => (J (2 * ‖h‖) y) ^ (4 : ℝ)) := by
        have hkern : Measurable (fun p : R3 × R3 => ENNReal.ofReal (‖p.2‖ ^ (-(2 : ℝ))) * G (p.1 + p.2)) :=
          ((continuous_snd.norm.measurable.pow_const (-(2 : ℝ))).ennreal_ofReal).mul (hG.comp (measurable_fst.add measurable_snd))
        exact (hkern.lintegral_prod_right' (ν := volume.restrict (Metric.closedBall (0 : R3) (2 * ‖h‖)))).pow_const 4
      have h4_le : ∀ a b : ℝ≥0∞, (a + b) ^ (4 : ℝ) ≤ ENNReal.ofReal 16 * (a ^ (4 : ℝ) + b ^ (4 : ℝ)) := fun a b => by
        rcases le_total a b with hab | hba
        · calc (a + b) ^ (4 : ℝ) ≤ (b + b) ^ (4 : ℝ) := ENNReal.rpow_le_rpow (add_le_add hab le_rfl) (by norm_num)
            _ = (ENNReal.ofReal 2 * b) ^ (4 : ℝ) := by rw [ENNReal.ofReal_ofNat, two_mul]
            _ = ENNReal.ofReal 16 * b ^ (4 : ℝ) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]; norm_num
            _ ≤ ENNReal.ofReal 16 * (a ^ (4 : ℝ) + b ^ (4 : ℝ)) := mul_le_mul' le_rfl le_add_self
        · calc (a + b) ^ (4 : ℝ) ≤ (a + a) ^ (4 : ℝ) := ENNReal.rpow_le_rpow (add_le_add le_rfl hba) (by norm_num)
            _ = (ENNReal.ofReal 2 * a) ^ (4 : ℝ) := by rw [ENNReal.ofReal_ofNat, two_mul]
            _ = ENNReal.ofReal 16 * a ^ (4 : ℝ) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]; norm_num
            _ ≤ ENNReal.ofReal 16 * (a ^ (4 : ℝ) + b ^ (4 : ℝ)) := mul_le_mul' le_rfl le_self_add
      have hpt4 : ∀ᵐ y : R3 ∂volume, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4) ≤
          ENNReal.ofReal ((9 * cP) ^ 4 * 16) * ((J (2 * ‖h‖) y) ^ (4 : ℝ) + (J (2 * ‖h‖) (y + h)) ^ (4 : ℝ)) := by
        filter_upwards [hpt_y] with y hy
        have hp := ENNReal.rpow_le_rpow hy (by norm_num : (0 : ℝ) ≤ 4)
        rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_ofNat,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          Real.rpow_ofNat] at hp
        refine hp.trans ((mul_le_mul' le_rfl (h4_le _ _)).trans ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine (lintegral_mono_ae hpt4).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hJ_m,
        lintegral_add_right_eq_self (fun y => (J (2 * ‖h‖) y) ^ (4 : ℝ)) h, ← two_mul,
        ← mul_assoc, show ENNReal.ofReal ((9 * cP) ^ 4 * 16) * 2 = ENNReal.ofReal ((9 * cP) ^ 4 * 32) by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]; ring_nf]
    have hsq := ENNReal.rpow_le_rpow hL4 (by norm_num : (0 : ℝ) ≤ 2)
    refine hsq.trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.rpow_two]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))) le_rfl
  -- Step 2: Integrate in h with weight ‖h‖^(-7), apply Minkowski (r=2) to swap h and y
  have hstep2 : ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
        (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ) ≤
      ENNReal.ofReal ((9 * cP) ^ 8 * 32 ^ 2) *
        (∫⁻ y : R3, (∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (J (2 * ‖h‖) y) ^ (8 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
    have hae0 : ∀ᵐ h : R3 ∂volume, h ≠ 0 := by rw [ae_iff]; simp
    have hle1 : ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
          (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ) ≤
        ENNReal.ofReal ((9 * cP) ^ 8 * 32 ^ 2) *
          ∫⁻ h : R3, (∫⁻ y : R3, ENNReal.ofReal (‖h‖ ^ (-(7 / 2 : ℝ))) * (J (2 * ‖h‖) y) ^ (4 : ℝ)) ^ (2 : ℝ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (hae0.mono fun h hh => ?_)
      refine (mul_le_mul' le_rfl (hstep1 h hh)).trans ?_
      rw [mul_left_comm]
      refine mul_le_mul' le_rfl (le_of_eq ?_)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← rpow_mul (norm_nonneg h)]
      norm_num
    refine hle1.trans (mul_le_mul' le_rfl ?_)
    have hJ_joint : Measurable (fun p : R3 × R3 => J (2 * ‖p.1‖) p.2) := by
      have hkern : Measurable (fun q : (R3 × R3) × R3 =>
          if ‖q.2‖ ≤ 2 * ‖q.1.1‖ then ENNReal.ofReal (‖q.2‖ ^ (-(2 : ℝ))) * G (q.1.2 + q.2) else 0) :=
        (((continuous_snd.norm.measurable.pow_const (-(2 : ℝ))).ennreal_ofReal).mul
          (hG.comp ((measurable_snd.comp measurable_fst).add measurable_snd))).ite
          (measurableSet_le continuous_snd.norm.measurable (measurable_const.mul (continuous_fst.comp continuous_fst).norm.measurable))
          measurable_const
      have heq : (fun p : R3 × R3 => J (2 * ‖p.1‖) p.2) =
          fun p => ∫⁻ w : R3, if ‖w‖ ≤ 2 * ‖p.1‖ then ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ))) * G (p.2 + w) else 0 := by
        ext ⟨h, y⟩; dsimp only [J]; rw [← lintegral_indicator measurableSet_closedBall]
        refine lintegral_congr fun w => ?_; simp [Set.indicator, Metric.mem_closedBall, dist_zero_right]
      rw [heq]; exact hkern.lintegral_prod_right'
    have hF_m : Measurable (Function.uncurry fun h y : R3 => ENNReal.ofReal (‖h‖ ^ (-(7 / 2 : ℝ))) * (J (2 * ‖h‖) y) ^ (4 : ℝ)) :=
      ((continuous_fst.norm.measurable.pow_const (-(7 / 2 : ℝ))).ennreal_ofReal).mul (hJ_joint.pow_const 4)
    have hmink := lintegral_minkowski_rpow (μ := volume) (ν := volume) hF_m (by norm_num : (1 : ℝ) < 2)
    have hsq := ENNReal.rpow_le_rpow hmink (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
    refine hsq.trans (ENNReal.rpow_le_rpow (lintegral_mono fun y => ENNReal.rpow_le_rpow (lintegral_mono fun h => le_of_eq ?_) (by norm_num)) (by norm_num))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← rpow_mul (norm_nonneg h), ← ENNReal.rpow_mul]; norm_num
  -- Step 3: For each y, Minkowski (r=8) swaps h and w, giving (C7 * 16)^(1/8) * I_{1/2} G y
  have hstep3 : ∀ y : R3,
      (∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (J (2 * ‖h‖) y) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤
        ENNReal.ofReal ((C7 * 16) ^ (1 / 8 : ℝ)) *
          ∫⁻ w : R3, ENNReal.ofReal (‖w‖ ^ (-(5 / 2 : ℝ))) * G (y + w) := by
    intro y
    have heq : ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (J (2 * ‖h‖) y) ^ (8 : ℝ) =
        ∫⁻ h : R3, (∫⁻ w : R3, if ‖w‖ ≤ 2 * ‖h‖ then
          ENNReal.ofReal (‖h‖ ^ (-(7 / 8 : ℝ))) * (ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ))) * G (y + w)) else 0) ^ (8 : ℝ) := by
      refine lintegral_congr fun h => ?_
      have hpull : (∫⁻ w : R3, if ‖w‖ ≤ 2 * ‖h‖ then
            ENNReal.ofReal (‖h‖ ^ (-(7 / 8 : ℝ))) * (ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ))) * G (y + w)) else 0) =
          ENNReal.ofReal (‖h‖ ^ (-(7 / 8 : ℝ))) * J (2 * ‖h‖) y := by
        dsimp only [J]; rw [← lintegral_indicator measurableSet_closedBall, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun w => ?_
        simp only [Set.indicator, Metric.mem_closedBall, dist_zero_right]; split_ifs <;> simp
      rw [hpull, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← rpow_mul (norm_nonneg h)]
      norm_num
    rw [heq]
    have hK_m : Measurable (Function.uncurry fun h w : R3 =>
        if ‖w‖ ≤ 2 * ‖h‖ then ENNReal.ofReal (‖h‖ ^ (-(7 / 8 : ℝ))) * (ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ))) * G (y + w)) else 0) :=
      (((continuous_fst.norm.measurable.pow_const (-(7 / 8 : ℝ))).ennreal_ofReal).mul
        (((continuous_snd.norm.measurable.pow_const (-(2 : ℝ))).ennreal_ofReal).mul
          (hG.comp (measurable_const.add measurable_snd)))).ite
        (measurableSet_le continuous_snd.norm.measurable (measurable_const.mul continuous_fst.norm.measurable))
        measurable_const
    have hmink := lintegral_minkowski_rpow (μ := volume) (ν := volume) hK_m (by norm_num : (1 : ℝ) < 8)
    refine hmink.trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hae0 : ∀ᵐ w : R3 ∂volume, w ≠ 0 := by rw [ae_iff]; simp
    refine lintegral_mono_ae (hae0.mono fun w hw => ?_)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hinner : ∫⁻ h : R3, (if ‖w‖ ≤ 2 * ‖h‖ then
          ENNReal.ofReal (‖h‖ ^ (-(7 / 8 : ℝ))) * (ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ))) * G (y + w)) else 0) ^ (8 : ℝ) =
        (∫⁻ h in {h : R3 | ‖w‖ / 2 ≤ ‖h‖}, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ)))) *
          (ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ))) * G (y + w)) ^ (8 : ℝ) := by
      have hms : MeasurableSet {h : R3 | ‖w‖ / 2 ≤ ‖h‖} := measurableSet_le measurable_const continuous_norm.measurable
      rw [← lintegral_indicator hms, ← lintegral_mul_const _ ((continuous_norm.measurable.pow_const (-(7 : ℝ))).ennreal_ofReal.indicator hms)]
      refine lintegral_congr fun h => ?_
      simp only [Set.indicator, Set.mem_setOf_eq]
      have hiff : ‖w‖ ≤ 2 * ‖h‖ ↔ ‖w‖ / 2 ≤ ‖h‖ := ⟨fun a => by linarith, fun a => by linarith⟩
      by_cases hcond : ‖w‖ / 2 ≤ ‖h‖
      · rw [if_pos (hiff.mpr hcond), if_pos hcond, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← rpow_mul (norm_nonneg h)]
        norm_num
      · rw [if_neg (fun a => hcond (hiff.mp a)), if_neg hcond, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
    rw [hinner, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (8 : ℝ) * (1 / 8) = 1 by norm_num, ENNReal.rpow_one]
    have h7w := h7 (by positivity : 0 < ‖w‖ / 2)
    have h7w' : (∫⁻ h in {h : R3 | ‖w‖ / 2 ≤ ‖h‖}, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ)))) ^ (1 / 8 : ℝ) ≤
        ENNReal.ofReal ((C7 * 16) ^ (1 / 8 : ℝ) * ‖w‖ ^ (-(1 / 2 : ℝ))) := by
      refine (ENNReal.rpow_le_rpow h7w (by norm_num)).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [div_rpow hw_pos.le (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 by norm_num,
        div_eq_mul_inv, one_div, inv_inv, show C7 * (‖w‖ ^ (-(4 : ℝ)) * 16) = (C7 * 16) * ‖w‖ ^ (-(4 : ℝ)) by ring,
        mul_rpow (by positivity) (by positivity), ← rpow_mul hw_pos.le]
      norm_num
    refine (mul_le_mul' h7w' le_rfl).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have heqw : (C7 * 16) ^ (1 / 8 : ℝ) * ‖w‖ ^ (-(1 / 2 : ℝ)) * ‖w‖ ^ (-(2 : ℝ)) =
        (C7 * 16) ^ (1 / 8 : ℝ) * ‖w‖ ^ (-(5 / 2 : ℝ)) := by
      rw [mul_assoc, ← rpow_add hw_pos]; norm_num
    rw [heqw, ENNReal.ofReal_mul (by positivity), mul_assoc]
  -- Step 4: Combine Step 2, Step 3, and 3D HLS (α = 5/6, q = 4, p = 12/5)
  refine hstep2.trans ?_
  have h4_le : (∫⁻ y : R3, (∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (J (2 * ‖h‖) y) ^ (8 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤
      ENNReal.ofReal (C7 * 16 * C3 ^ 8) * (∫⁻ y : R3, (G y) ^ (12 / 5 : ℝ)) ^ (10 / 3 : ℝ) := by
    have hpt4 : ∀ y : R3, (∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (J (2 * ‖h‖) y) ^ (8 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((C7 * 16) ^ (1 / 2 : ℝ)) * (∫⁻ w : R3, ENNReal.ofReal (‖w‖ ^ (-(5 / 2 : ℝ))) * G (y + w)) ^ (4 : ℝ) := fun y => by
      have hp := ENNReal.rpow_le_rpow (hstep3 y) (by norm_num : (0 : ℝ) ≤ 4)
      rw [← ENNReal.rpow_mul, show (1 / 8 : ℝ) * 4 = 1 / 2 by norm_num,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← rpow_mul (by positivity), show (1 / 8 : ℝ) * 4 = 1 / 2 by norm_num] at hp
      exact hp
    have h3 := h3d G hG
    have h3_pow : (∫⁻ y : R3, (∫⁻ w : R3, ENNReal.ofReal (‖w‖ ^ (-(5 / 2 : ℝ))) * G (y + w)) ^ (4 : ℝ)) ^ (2 : ℝ) ≤
        ENNReal.ofReal (C3 ^ 8) * (∫⁻ y : R3, (G y) ^ (12 / 5 : ℝ)) ^ (10 / 3 : ℝ) := by
      have hp := ENNReal.rpow_le_rpow h3 (by norm_num : (0 : ℝ) ≤ 8)
      rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg hC3_pos.le (by norm_num), Real.rpow_ofNat, ← ENNReal.rpow_mul] at hp
      have ha : -(3 * (5 / 6 : ℝ)) = -(5 / 2 : ℝ) := by norm_num
      have hb : (1 / 4 : ℝ) * 8 = 2 := by norm_num
      have hc : (1 - (5 / 6 : ℝ) + 1 / 4)⁻¹ = 12 / 5 := by norm_num
      have hd : 1 / (12 / 5 : ℝ) * 8 = 10 / 3 := by norm_num
      rwa [ha, hb, hc, hd] at hp
    have hcomb : ∫⁻ y : R3, (∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (J (2 * ‖h‖) y) ^ (8 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((C7 * 16) ^ (1 / 2 : ℝ)) *
          ∫⁻ y : R3, (∫⁻ w : R3, ENNReal.ofReal (‖w‖ ^ (-(5 / 2 : ℝ))) * G (y + w)) ^ (4 : ℝ) :=
      (lintegral_mono hpt4).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    refine (ENNReal.rpow_le_rpow hcomb (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← rpow_mul (by positivity), show (1 / 2 : ℝ) * 2 = 1 by norm_num, rpow_one]
    refine (mul_le_mul' le_rfl h3_pow).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul' le_rfl h4_le).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_rfl
  dsimp only [K_const]; ring


/-! ### 5. Besov-to-`L^{12}` embedding `besov_B8_L12_bound` (`B^{1/2}_{4, 8}(ℝ^3) ↪ L^{12}(ℝ^3)`) -/

lemma tsum_jensen_rpow8 {w a : ℕ → ℝ≥0∞} (hw : ∑' j : ℕ, w j = 1) :
    (∑' j : ℕ, w j * a j) ^ (8 : ℝ) ≤ ∑' j : ℕ, w j * (a j) ^ (8 : ℝ) := by
  have hconj : ((8 / 7 : ℝ)).HolderConjugate 8 := by rw [Real.holderConjugate_iff]; norm_num
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hconj
    (f := fun j : ℕ => (w j) ^ (7 / 8 : ℝ)) (g := fun j : ℕ => (w j) ^ (1 / 8 : ℝ) * a j)
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
  simp only [lintegral_count, Pi.mul_apply] at h1
  have hlhs : ∑' j : ℕ, (w j) ^ (7 / 8 : ℝ) * ((w j) ^ (1 / 8 : ℝ) * a j) = ∑' j : ℕ, w j * a j := by
    refine tsum_congr fun j => ?_
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (x := w j) (7 / 8 : ℝ) (1 / 8 : ℝ) (by norm_num) (by norm_num),
      show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, ENNReal.rpow_one]
  have hr1 : ∑' j : ℕ, ((w j) ^ (7 / 8 : ℝ)) ^ (8 / 7 : ℝ) = 1 := by
    simpa [← ENNReal.rpow_mul, show (7 / 8 : ℝ) * (8 / 7) = 1 by norm_num] using hw
  have hr2 : ∑' j : ℕ, ((w j) ^ (1 / 8 : ℝ) * a j) ^ (8 : ℝ) = ∑' j : ℕ, w j * (a j) ^ (8 : ℝ) := by
    refine tsum_congr fun j => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (1 / 8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one]
  rw [hlhs, hr1, ENNReal.one_rpow, one_mul, hr2] at h1
  have h8 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 8)
  rwa [← ENNReal.rpow_mul, show (1 / 8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one] at h8

lemma lintegral_finset_sum_rpow8_le {ι : Type*} (s : Finset ι) {F : ι → R3 → ℝ≥0∞}
    (hF : ∀ i ∈ s, Measurable (F i)) :
    (∫⁻ x : R3, (∑ i ∈ s, F i x) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤
      ∑ i ∈ s, (∫⁻ x : R3, (F i x) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 8),
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    have hFa : Measurable (F a) := hF a (Finset.mem_insert_self a t)
    have hFt : Measurable (fun x : R3 => ∑ i ∈ t, F i x) :=
      Finset.measurable_sum t fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hadd := ENNReal.lintegral_Lp_add_le (μ := volume) hFa.aemeasurable hFt.aemeasurable (by norm_num : (1 : ℝ) ≤ 8)
    simp_rw [Finset.sum_insert hat]
    exact hadd.trans (add_le_add le_rfl (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)))


noncomputable def besov_V1 : ℝ := (volume (Metric.closedBall (0 : R3) 1)).toReal
lemma besov_V1_pos : 0 < besov_V1 := volume_closedBall_one_pos
noncomputable abbrev besov_r (k : ℤ) : ℝ := (2 : ℝ) ^ k
lemma besov_r_pos (k : ℤ) : 0 < besov_r k := zpow_pos (by norm_num) k
abbrev besov_Bk (k : ℤ) : Set R3 := Metric.closedBall (0 : R3) (besov_r k)
noncomputable abbrev besov_Vk (k : ℤ) : ℝ := besov_V1 * (besov_r k) ^ 3
lemma besov_Vk_pos (k : ℤ) : 0 < besov_Vk k := mul_pos besov_V1_pos (pow_pos (besov_r_pos k) 3)
lemma besov_vol_Bk (k : ℤ) : volume (besov_Bk k) = ENNReal.ofReal (besov_Vk k) := by
  dsimp only [besov_Bk, besov_Vk]
  rw [volume_closedBall_R3 (besov_r_pos k), ENNReal.ofReal_mul besov_V1_pos.le,
    show ENNReal.ofReal besov_V1 = volume (Metric.closedBall (0 : R3) 1) from
      ENNReal.ofReal_toReal measure_closedBall_lt_top.ne, mul_comm]
noncomputable def besov_A (k : ℤ) (φ : R3 → ℂ) (x : R3) : ℂ :=
  (besov_Vk k)⁻¹ • ∫ u in besov_Bk k, φ (x + u)
noncomputable def besov_D (f : SchwartzMap R3 ℂ) (k : ℤ) : R3 → ℂ := besov_A k (besov_A k f)
noncomputable def besov_δ (f : SchwartzMap R3 ℂ) (k : ℤ) (x : R3) : ℂ := besov_A k f x - besov_A (k + 1) f x
noncomputable def besov_g (f : SchwartzMap R3 ℂ) (k : ℤ) (x : R3) : ℂ := besov_D f k x - besov_D f (k + 1) x
def besov_Sk (k : ℤ) : Set R3 := {h : R3 | 2 * besov_r k ≤ ‖h‖ ∧ ‖h‖ ≤ 10 * besov_r k}
noncomputable def besov_β (f : SchwartzMap R3 ℂ) (k : ℤ) : ℝ≥0∞ :=
  (∫⁻ h in besov_Sk k, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
    (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)) ^ (1 / 8 : ℝ)

set_option maxHeartbeats 800000 in
lemma besov_step13_aux (f : SchwartzMap R3 ℂ) :
    let c_δ : ℝ := 2 / (448 * besov_V1) * (1000 * besov_V1) ^ (7 / 8 : ℝ) * 10 ^ (7 / 8 : ℝ)
    (∀ (k : ℤ) (φ : R3 → ℂ), Continuous φ → Continuous (besov_A k φ)) ∧
    (∀ k : ℤ, Continuous (besov_δ f k)) ∧
    (∀ k : ℤ, Continuous (besov_g f k)) ∧
    (∀ (k : ℤ) (x : R3), besov_g f k x = besov_A k (besov_δ f k) x + besov_A (k + 1) (besov_δ f k) x) ∧
    (∀ (k : ℤ) (φ : R3 → ℂ), Continuous φ →
      (∫⁻ x : R3, ENNReal.ofReal (‖besov_A k φ x‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
        (∫⁻ x : R3, ENNReal.ofReal (‖φ x‖ ^ 4)) ^ (1 / 4 : ℝ)) ∧
    (∀ (k : ℤ) (φ : R3 → ℂ) (x : R3), Continuous φ →
      ENNReal.ofReal ‖besov_A k φ x‖ ≤ ENNReal.ofReal ((besov_Vk k) ^ (-(1 / 4 : ℝ))) *
        (∫⁻ y : R3, ENNReal.ofReal (‖φ y‖ ^ 4)) ^ (1 / 4 : ℝ)) ∧
    (∀ k : ℤ, (∫⁻ x : R3, ENNReal.ofReal (‖besov_δ f k x‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (c_δ * (besov_r k) ^ (1 / 2 : ℝ)) * besov_β f k) := by
  dsimp only
  have hV1 : 0 < besov_V1 := besov_V1_pos
  have hr_pos : ∀ k : ℤ, 0 < besov_r k := besov_r_pos
  have hVk_pos : ∀ k : ℤ, 0 < besov_Vk k := besov_Vk_pos
  set c_δ : ℝ := 2 / (448 * besov_V1) * (1000 * besov_V1) ^ (7 / 8 : ℝ) * 10 ^ (7 / 8 : ℝ)
  have hA_cont : ∀ (k : ℤ) (φ : R3 → ℂ), Continuous φ → Continuous (besov_A k φ) := fun k φ hφ => by
    have hci : Continuous (fun x : R3 => ∫ u in besov_Bk k, φ (x + u)) := by
      refine continuous_iff_continuousAt.mpr fun x₀ => ?_
      have hcomp : IsCompact (Metric.closedBall x₀ 1 ×ˢ besov_Bk k) :=
        (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
      obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
        (hφ.comp (continuous_fst.add continuous_snd)).continuousOn
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun x => (hφ.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      · filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
        exact ae_restrict_of_forall_mem measurableSet_closedBall fun u hu =>
          (hM (x, u) ⟨hx, hu⟩).trans (le_max_left _ _)
      · exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
      · exact Eventually.of_forall fun u => (hφ.comp (continuous_id.add continuous_const)).continuousAt
    exact hci.const_smul (besov_Vk k)⁻¹
  have hδ_cont : ∀ k : ℤ, Continuous ((besov_δ f) k) := fun k => (hA_cont k f f.continuous).sub (hA_cont (k + 1) f f.continuous)
  have hg_cont : ∀ k : ℤ, Continuous ((besov_g f) k) := fun k =>
    (hA_cont k _ (hA_cont k f f.continuous)).sub (hA_cont (k + 1) _ (hA_cont (k + 1) f f.continuous))
  -- Step 1: Commutativity besov_A k (besov_A (k+1) f) = besov_A (k+1) (besov_A k f), so (besov_g f) k = besov_A k ((besov_δ f) k) + besov_A (k+1) ((besov_δ f) k)
  have hcomm : ∀ (k : ℤ) (x : R3), besov_A k (besov_A (k + 1) f) x = besov_A (k + 1) (besov_A k f) x := by
    intro k x
    dsimp only [besov_A]
    simp_rw [integral_smul, smul_smul]
    rw [mul_comm (besov_Vk k)⁻¹ (besov_Vk (k + 1))⁻¹]
    congr 1
    have hint : Integrable (Function.uncurry fun u v : R3 => (f : R3 → ℂ) (x + u + v))
        ((volume.restrict (besov_Bk k)).prod (volume.restrict (besov_Bk (k + 1)))) := by
      have hcomp : IsCompact (besov_Bk k ×ˢ besov_Bk (k + 1)) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
      have hfin : ((volume.restrict (besov_Bk k)).prod (volume.restrict (besov_Bk (k + 1)))) Set.univ < ⊤ := by
        rw [← Set.univ_prod_univ, Measure.prod_prod]
        simp only [Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
      have hc : Continuous (Function.uncurry fun u v : R3 => (f : R3 → ℂ) (x + u + v)) :=
        f.continuous.comp ((continuous_const.add continuous_fst).add continuous_snd)
      obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
      haveI : IsFiniteMeasure ((volume.restrict (besov_Bk k)).prod (volume.restrict (besov_Bk (k + 1)))) := ⟨hfin⟩
      refine Integrable.of_bound hc.aestronglyMeasurable (max M 0) ?_
      rw [ae_iff]
      have hsub : {p : R3 × R3 | ¬ ‖f (x + p.1 + p.2)‖ ≤ max M 0} ⊆ ((besov_Bk k)ᶜ ×ˢ univ) ∪ (univ ×ˢ (besov_Bk (k + 1))ᶜ) := fun p hp => by
        by_cases h1 : p.1 ∈ besov_Bk k
        · exact Or.inr ⟨trivial, fun h2 => hp ((hM p ⟨h1, h2⟩).trans (le_max_left _ _))⟩
        · exact Or.inl ⟨h1, trivial⟩
      have h1 : ((volume.restrict (besov_Bk k)).prod (volume.restrict (besov_Bk (k + 1)))) ((besov_Bk k)ᶜ ×ˢ univ) = 0 := by
        dsimp only [besov_Bk]; rw [Measure.prod_prod, Measure.restrict_apply measurableSet_closedBall.compl, Set.compl_inter_self, measure_empty, zero_mul]
      have h2 : ((volume.restrict (besov_Bk k)).prod (volume.restrict (besov_Bk (k + 1)))) (univ ×ˢ (besov_Bk (k + 1))ᶜ) = 0 := by
        dsimp only [besov_Bk]; rw [Measure.prod_prod, Measure.restrict_apply measurableSet_closedBall.compl, Set.compl_inter_self, measure_empty, mul_zero]
      exact measure_mono_null hsub (measure_union_null h1 h2)
    rw [integral_integral_swap hint]
    refine integral_congr_ae (Eventually.of_forall fun v => integral_congr_ae (Eventually.of_forall fun u => ?_))
    dsimp only; rw [add_right_comm]
  have hg_eq : ∀ (k : ℤ) (x : R3), (besov_g f) k x = besov_A k ((besov_δ f) k) x + besov_A (k + 1) ((besov_δ f) k) x := fun k x => by
    have hlin : ∀ (m : ℤ) (φ₁ φ₂ : R3 → ℂ), Continuous φ₁ → Continuous φ₂ →
        besov_A m (fun y => φ₁ y - φ₂ y) x = besov_A m φ₁ x - besov_A m φ₂ x := fun m φ₁ φ₂ h1 h2 => by
      dsimp only [besov_A]
      have hi1 : IntegrableOn (fun u : R3 => φ₁ (x + u)) (besov_Bk m) volume :=
        ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _) (h1.comp (continuous_const.add continuous_id)).continuousOn
      have hi2 : IntegrableOn (fun u : R3 => φ₂ (x + u)) (besov_Bk m) volume :=
        ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _) (h2.comp (continuous_const.add continuous_id)).continuousOn
      rw [integral_sub hi1 hi2, smul_sub]
    change besov_A k (besov_A k f) x - besov_A (k + 1) (besov_A (k + 1) f) x =
      besov_A k (fun y => besov_A k f y - besov_A (k + 1) f y) x +
      besov_A (k + 1) (fun y => besov_A k f y - besov_A (k + 1) f y) x
    rw [hlin k _ _ (hA_cont k f f.continuous) (hA_cont (k + 1) f f.continuous),
      hlin (k + 1) _ _ (hA_cont k f f.continuous) (hA_cont (k + 1) f f.continuous), hcomm k x]
    abel
  -- Step 2: Operator norms of A_k: ‖A_k φ‖_{L^4} ≤ ‖φ‖_{L^4} and ‖A_k φ(x)‖ ≤ V_k^(-1/4) ‖φ‖_{L^4}
  have hA_L4 : ∀ (k : ℤ) (φ : R3 → ℂ), Continuous φ →
      (∫⁻ x : R3, ENNReal.ofReal (‖besov_A k φ x‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
        (∫⁻ x : R3, ENNReal.ofReal (‖φ x‖ ^ 4)) ^ (1 / 4 : ℝ) := by
    intro k φ hφ
    have hpt : ∀ x : R3, ENNReal.ofReal ‖besov_A k φ x‖ ≤
        ENNReal.ofReal (besov_Vk k)⁻¹ * ∫⁻ u in besov_Bk k, ENNReal.ofReal ‖φ (x + u)‖ := fun x => by
      dsimp only [besov_A]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (besov_Vk_pos k)), ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' le_rfl ?_
      have hi : IntegrableOn (fun u : R3 => ‖φ (x + u)‖) (besov_Bk k) volume :=
        (hφ.comp (continuous_const.add continuous_id)).norm.continuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _)
      refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => norm_nonneg _)]
    have h4 : ∫⁻ x : R3, ENNReal.ofReal (‖besov_A k φ x‖ ^ 4) ≤
        ENNReal.ofReal ((besov_Vk k)⁻¹ ^ 4) * ∫⁻ x : R3, (∫⁻ u in besov_Bk k, ENNReal.ofReal ‖φ (x + u)‖) ^ (4 : ℝ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      have hp := ENNReal.rpow_le_rpow (hpt x) (by norm_num : (0 : ℝ) ≤ 4)
      rwa [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_ofNat,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        Real.rpow_ofNat] at hp
    refine (ENNReal.rpow_le_rpow h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← rpow_natCast (besov_Vk k)⁻¹ 4, ← rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, rpow_one]
    have hm : Measurable (Function.uncurry fun x u : R3 => ENNReal.ofReal ‖φ (x + u)‖) :=
      (hφ.comp (continuous_fst.add continuous_snd)).norm.measurable.ennreal_ofReal
    have hmink := lintegral_minkowski_rpow (μ := volume) (ν := volume.restrict (besov_Bk k)) hm (by norm_num : (1 : ℝ) < 4)
    refine (mul_le_mul' le_rfl hmink).trans ?_
    have htr : ∀ u : R3, (∫⁻ x : R3, (ENNReal.ofReal ‖φ (x + u)‖) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) =
        (∫⁻ x : R3, ENNReal.ofReal (‖φ x‖ ^ 4)) ^ (1 / 4 : ℝ) := fun u => by
      congr 1
      have h1 : (fun x : R3 => (ENNReal.ofReal ‖φ (x + u)‖) ^ (4 : ℝ)) =
          fun x => ENNReal.ofReal (‖φ (x + u)‖ ^ 4) := by
        ext x; rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_ofNat]
      rw [h1]
      exact lintegral_add_right_eq_self (fun x => ENNReal.ofReal (‖φ x‖ ^ 4)) u
    simp_rw [htr, setLIntegral_const, besov_vol_Bk k]
    rw [mul_comm _ (ENNReal.ofReal (besov_Vk k)), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (besov_Vk_pos k).ne', ENNReal.ofReal_one, one_mul]
  have hA_Linf : ∀ (k : ℤ) (φ : R3 → ℂ) (x : R3), Continuous φ →
      ENNReal.ofReal ‖besov_A k φ x‖ ≤ ENNReal.ofReal ((besov_Vk k) ^ (-(1 / 4 : ℝ))) *
        (∫⁻ y : R3, ENNReal.ofReal (‖φ y‖ ^ 4)) ^ (1 / 4 : ℝ) := by
    intro k φ x hφ
    have hpt : ENNReal.ofReal ‖besov_A k φ x‖ ≤ ENNReal.ofReal (besov_Vk k)⁻¹ * ∫⁻ u in besov_Bk k, ENNReal.ofReal ‖φ (x + u)‖ := by
      dsimp only [besov_A]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (besov_Vk_pos k)), ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' le_rfl ?_
      have hi : IntegrableOn (fun u : R3 => ‖φ (x + u)‖) (besov_Bk k) volume :=
        (hφ.comp (continuous_const.add continuous_id)).norm.continuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _)
      refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => norm_nonneg _)]
    have hconj : ((4 : ℝ)).HolderConjugate (4 / 3 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (besov_Bk k)) hconj
      (f := fun u : R3 => ENNReal.ofReal ‖φ (x + u)‖) (g := fun _ : R3 => (1 : ℝ≥0∞))
      (hφ.comp (continuous_const.add continuous_id)).norm.measurable.ennreal_ofReal.aemeasurable
      measurable_const.aemeasurable
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_const, one_mul, besov_vol_Bk k] at hh
    rw [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num] at hh
    have hle : ∫⁻ u in besov_Bk k, (ENNReal.ofReal ‖φ (x + u)‖) ^ (4 : ℝ) ≤ ∫⁻ y : R3, ENNReal.ofReal (‖φ y‖ ^ 4) := by
      calc ∫⁻ u in besov_Bk k, (ENNReal.ofReal ‖φ (x + u)‖) ^ (4 : ℝ)
          ≤ ∫⁻ u : R3, (ENNReal.ofReal ‖φ (x + u)‖) ^ (4 : ℝ) := setLIntegral_le_lintegral _ _
        _ = ∫⁻ u : R3, ENNReal.ofReal (‖φ (x + u)‖ ^ 4) :=
            lintegral_congr fun u => by rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_ofNat]
        _ = ∫⁻ y : R3, ENNReal.ofReal (‖φ y‖ ^ 4) := lintegral_add_left_eq_self (μ := volume) (fun y => ENNReal.ofReal (‖φ y‖ ^ 4)) x
    refine hpt.trans ((mul_le_mul' le_rfl (hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow hle (by norm_num)) le_rfl))).trans ?_)
    rw [mul_comm ((∫⁻ y, _) ^ (1 / 4 : ℝ)), ← mul_assoc,
      ENNReal.ofReal_rpow_of_nonneg (besov_Vk_pos k).le (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_rfl
    rw [← rpow_neg_one (besov_Vk k), ← rpow_add (besov_Vk_pos k)]; norm_num
  -- Step 3: Annulus bound on ‖δ_k‖_{L^4} ≤ c_δ * (besov_r k)^(1/2) * (besov_β f) k
  have hδ_L4 : ∀ k : ℤ, (∫⁻ x : R3, ENNReal.ofReal (‖(besov_δ f) k x‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (c_δ * (besov_r k) ^ (1 / 2 : ℝ)) * (besov_β f) k := by
    intro k
    let Ek : Set R3 := Metric.closedBall (0 : R3) (8 * besov_r k) \ Metric.closedBall (0 : R3) (4 * besov_r k)
    have hEk_m : MeasurableSet Ek := measurableSet_closedBall.diff measurableSet_closedBall
    have hEk_vol : volume Ek = ENNReal.ofReal (448 * besov_Vk k) := by
      dsimp only [Ek]
      have hv8 := volume_closedBall_R3 (r := 8 * besov_r k) (by positivity)
      have hv4 := volume_closedBall_R3 (r := 4 * besov_r k) (by positivity)
      have hV1_eq : volume (Metric.closedBall (0 : R3) 1) = ENNReal.ofReal besov_V1 :=
        (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
      rw [measure_sdiff (Metric.closedBall_subset_closedBall (by linarith [besov_r_pos k])) measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne,
        hv8, hv4, hV1_eq,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1; dsimp only [besov_Vk]; ring
    have hδ_pt : ∀ x : R3, ENNReal.ofReal ‖(besov_δ f) k x‖ ≤
        ENNReal.ofReal (448 * besov_Vk k)⁻¹ *
          ((ENNReal.ofReal (besov_Vk k)⁻¹ * ∫⁻ u in besov_Bk k, ∫⁻ z in Ek, ENNReal.ofReal ‖f (x + u) - f (x + z)‖) +
           (ENNReal.ofReal (besov_Vk (k + 1))⁻¹ * ∫⁻ v in besov_Bk (k + 1), ∫⁻ z in Ek, ENNReal.ofReal ‖f (x + v) - f (x + z)‖)) := by
      intro x
      -- Express (besov_δ f) k x as triple average over besov_Bk k × besov_Bk (k+1) × Ek
      have havg : ∀ (m : ℤ), ((besov_Vk m)⁻¹ • ∫ u in besov_Bk m, (f : R3 → ℂ) (x + u)) -
          ((448 * besov_Vk k)⁻¹ • ∫ z in Ek, (f : R3 → ℂ) (x + z)) =
          (448 * besov_Vk k)⁻¹ • (besov_Vk m)⁻¹ • ∫ u in besov_Bk m, ∫ z in Ek, ((f : R3 → ℂ) (x + u) - f (x + z)) := fun m => by
        have h1 : ∀ u : R3, ∫ z in Ek, ((f : R3 → ℂ) (x + u) - f (x + z)) =
            (448 * besov_Vk k) • (f : R3 → ℂ) (x + u) - ∫ z in Ek, (f : R3 → ℂ) (x + z) := fun u => by
          have hi1 : IntegrableOn (fun _ : R3 => (f : R3 → ℂ) (x + u)) Ek volume :=
            integrableOn_const (hs := by rw [hEk_vol]; exact ENNReal.ofReal_ne_top)
          have hi2 : IntegrableOn (fun z : R3 => (f : R3 → ℂ) (x + z)) Ek volume :=
            (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _) ((f.continuous.comp (continuous_const.add continuous_id)).continuousOn)).mono_set sdiff_subset
          rw [integral_sub hi1 hi2, setIntegral_const, Measure.real, hEk_vol, ENNReal.toReal_ofReal (by positivity)]
        simp_rw [h1]
        have hi_u : IntegrableOn (fun u : R3 => (448 * besov_Vk k) • (f : R3 → ℂ) (x + u)) (besov_Bk m) volume :=
          (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _)
            (f.continuous.comp (continuous_const.add continuous_id)).continuousOn).smul (448 * besov_Vk k)
        have hi_c : IntegrableOn (fun _ : R3 => ∫ z in Ek, (f : R3 → ℂ) (x + z)) (besov_Bk m) volume :=
          integrableOn_const (hs := measure_closedBall_lt_top.ne)
        rw [integral_sub hi_u hi_c, integral_smul, setIntegral_const, Measure.real, besov_vol_Bk m,
          ENNReal.toReal_ofReal (besov_Vk_pos m).le, smul_sub, smul_sub, smul_smul, smul_smul,
          smul_smul, smul_smul]
        congr 1
        · congr 1; field_simp [(besov_Vk_pos k).ne', (besov_Vk_pos m).ne']
        · congr 1; field_simp [(besov_Vk_pos k).ne', (besov_Vk_pos m).ne']
      have hsub_eq : (besov_δ f) k x =
          ((448 * besov_Vk k)⁻¹ • (besov_Vk k)⁻¹ • ∫ u in besov_Bk k, ∫ z in Ek, ((f : R3 → ℂ) (x + u) - f (x + z))) -
          ((448 * besov_Vk k)⁻¹ • (besov_Vk (k + 1))⁻¹ • ∫ v in besov_Bk (k + 1), ∫ z in Ek, ((f : R3 → ℂ) (x + v) - f (x + z))) := by
        dsimp only [besov_δ, besov_A]
        rw [← havg k, ← havg (k + 1)]
        abel
      have hterm_bd : ∀ m : ℤ, ENNReal.ofReal ‖(besov_Vk m)⁻¹ • ∫ u in besov_Bk m, ∫ z in Ek, ((f : R3 → ℂ) (x + u) - f (x + z))‖ ≤
          ENNReal.ofReal (besov_Vk m)⁻¹ * ∫⁻ u in besov_Bk m, ∫⁻ z in Ek, ENNReal.ofReal ‖f (x + u) - f (x + z)‖ := fun m => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (besov_Vk_pos m)), ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul' le_rfl ?_
        have hbd1 : ‖∫ u in besov_Bk m, ∫ z in Ek, ((f : R3 → ℂ) (x + u) - f (x + z))‖ ≤
            ∫ u in besov_Bk m, ∫ z in Ek, ‖(f : R3 → ℂ) (x + u) - f (x + z)‖ := by
          refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ?_
            (Eventually.of_forall fun u => norm_integral_le_integral_norm _))
          have hci : Continuous (fun u : R3 => ∫ z in Ek, ‖(f : R3 → ℂ) (x + u) - f (x + z)‖) := by
            refine continuous_iff_continuousAt.mpr fun u₀ => ?_
            have hcomp : IsCompact (Metric.closedBall u₀ 1 ×ˢ Metric.closedBall (0 : R3) (8 * besov_r k)) :=
              (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
            have hc : Continuous (fun p : R3 × R3 => ‖(f : R3 → ℂ) (x + p.1) - f (x + p.2)‖) :=
              ((f.continuous.comp (continuous_const.add continuous_fst)).sub
                (f.continuous.comp (continuous_const.add continuous_snd))).norm
            obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
            refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => max M 0)
              (Eventually.of_forall fun u => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
              (integrableOn_const (hs := by rw [hEk_vol]; exact ENNReal.ofReal_ne_top))
              (Eventually.of_forall fun z => (hc.comp (continuous_id.prodMk continuous_const)).continuousAt)
            filter_upwards [Metric.closedBall_mem_nhds u₀ zero_lt_one] with u hu
            exact ae_restrict_of_forall_mem hEk_m fun z hz => (hM (u, z) ⟨hu, hz.1⟩).trans (le_max_left _ _)
          exact ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _) hci.continuousOn
        refine (ENNReal.ofReal_le_ofReal hbd1).trans ?_
        have hci : IntegrableOn (fun u : R3 => ∫ z in Ek, ‖(f : R3 → ℂ) (x + u) - f (x + z)‖) (besov_Bk m) volume := by
          have hc : Continuous (fun u : R3 => ∫ z in Ek, ‖(f : R3 → ℂ) (x + u) - f (x + z)‖) := by
            refine continuous_iff_continuousAt.mpr fun u₀ => ?_
            have hcomp : IsCompact (Metric.closedBall u₀ 1 ×ˢ Metric.closedBall (0 : R3) (8 * besov_r k)) :=
              (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
            have hc' : Continuous (fun p : R3 × R3 => ‖(f : R3 → ℂ) (x + p.1) - f (x + p.2)‖) :=
              ((f.continuous.comp (continuous_const.add continuous_fst)).sub
                (f.continuous.comp (continuous_const.add continuous_snd))).norm
            obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hc'.continuousOn
            refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => max M 0)
              (Eventually.of_forall fun u => (hc'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
              (integrableOn_const (hs := by rw [hEk_vol]; exact ENNReal.ofReal_ne_top))
              (Eventually.of_forall fun z => (hc'.comp (continuous_id.prodMk continuous_const)).continuousAt)
            filter_upwards [Metric.closedBall_mem_nhds u₀ zero_lt_one] with u hu
            exact ae_restrict_of_forall_mem hEk_m fun z hz => (hM (u, z) ⟨hu, hz.1⟩).trans (le_max_left _ _)
          exact ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _) hc.continuousOn
        rw [ofReal_integral_eq_lintegral_ofReal hci (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)]
        refine lintegral_mono fun u => ?_
        have hi2 : IntegrableOn (fun z : R3 => ‖(f : R3 → ℂ) (x + u) - f (x + z)‖) Ek volume :=
          (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _) (((continuous_const.sub (f.continuous.comp (continuous_const.add continuous_id))).norm).continuousOn)).mono_set sdiff_subset
        rw [ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun _ => norm_nonneg _)]
      rw [hsub_eq]
      have htri := norm_sub_le ((448 * besov_Vk k)⁻¹ • (besov_Vk k)⁻¹ • ∫ u in besov_Bk k, ∫ z in Ek, ((f : R3 → ℂ) (x + u) - f (x + z)))
        ((448 * besov_Vk k)⁻¹ • (besov_Vk (k + 1))⁻¹ • ∫ v in besov_Bk (k + 1), ∫ z in Ek, ((f : R3 → ℂ) (x + v) - f (x + z)))
      refine (ENNReal.ofReal_le_ofReal htri).trans ?_
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), norm_smul (448 * besov_Vk k)⁻¹, norm_smul (448 * besov_Vk k)⁻¹,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity : 0 < 448 * besov_Vk k)),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ← mul_add]
      exact mul_le_mul' le_rfl (add_le_add (hterm_bd k) (hterm_bd (k + 1)))
    -- Bound each of the two terms in L^4_x by (448 * besov_Vk k)⁻¹ * ∫_{h ∈ besov_Sk k} ‖Δ_h f‖_{L^4}
    have hterm_L4 : ∀ m : ℤ, (m = k ∨ m = k + 1) →
        (∫⁻ x : R3, (ENNReal.ofReal (besov_Vk m)⁻¹ * ∫⁻ u in besov_Bk m, ∫⁻ z in Ek, ENNReal.ofReal ‖f (x + u) - f (x + z)‖) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤
          ∫⁻ h in besov_Sk k, (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (1 / 4 : ℝ) := by
      intro m hm
      have hrm_le : besov_r m ≤ 2 * besov_r k := by
        rcases hm with hmk | hmk
        · rw [hmk]; linarith [besov_r_pos k]
        · rw [hmk]; dsimp only [besov_r]; rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; linarith
      have hm_cont : Measurable (Function.uncurry fun (x : R3) (p : R3 × R3) => ENNReal.ofReal ‖f (x + p.1) - f (x + p.2)‖) :=
        ((f.continuous.comp (continuous_fst.add (continuous_fst.comp continuous_snd))).sub
          (f.continuous.comp (continuous_fst.add (continuous_snd.comp continuous_snd)))).norm.measurable.ennreal_ofReal
      have hpull : (∫⁻ x : R3, (ENNReal.ofReal (besov_Vk m)⁻¹ * ∫⁻ u in besov_Bk m, ∫⁻ z in Ek, ENNReal.ofReal ‖f (x + u) - f (x + z)‖) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) =
          ENNReal.ofReal (besov_Vk m)⁻¹ * (∫⁻ x : R3, (∫⁻ p : R3 × R3, ENNReal.ofReal ‖f (x + p.1) - f (x + p.2)‖ ∂((volume.restrict (besov_Bk m)).prod (volume.restrict Ek))) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
        have h1 : ∀ x : R3, (ENNReal.ofReal (besov_Vk m)⁻¹ * ∫⁻ u in besov_Bk m, ∫⁻ z in Ek, ENNReal.ofReal ‖f (x + u) - f (x + z)‖) ^ (4 : ℝ) =
            ENNReal.ofReal ((besov_Vk m)⁻¹ ^ 4) * (∫⁻ p : R3 × R3, ENNReal.ofReal ‖f (x + p.1) - f (x + p.2)‖ ∂((volume.restrict (besov_Bk m)).prod (volume.restrict Ek))) ^ (4 : ℝ) := fun x => by
          have hpm : Measurable (fun p : R3 × R3 => ENNReal.ofReal ‖f (x + p.1) - f (x + p.2)‖) :=
            ((f.continuous.comp (continuous_const.add continuous_fst)).sub
              (f.continuous.comp (continuous_const.add continuous_snd))).norm.measurable.ennreal_ofReal
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            Real.rpow_ofNat, lintegral_prod _ hpm.aemeasurable]
        simp_rw [h1]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← rpow_natCast (besov_Vk m)⁻¹ 4, ← rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, rpow_one]
      rw [hpull]
      have hmink := lintegral_minkowski_rpow (μ := volume) (ν := (volume.restrict (besov_Bk m)).prod (volume.restrict Ek))
        hm_cont (by norm_num : (1 : ℝ) < 4)
      refine (mul_le_mul' le_rfl hmink).trans ?_
      have hprod_eq : ∫⁻ p : R3 × R3, (∫⁻ x : R3, (ENNReal.ofReal ‖f (x + p.1) - f (x + p.2)‖) ^ (4 : ℝ)) ^ (1 / 4 : ℝ)
            ∂((volume.restrict (besov_Bk m)).prod (volume.restrict Ek)) =
          ∫⁻ u in besov_Bk m, ∫⁻ z in Ek, (∫⁻ y : R3, ENNReal.ofReal (‖f (y + (u - z)) - f y‖ ^ 4)) ^ (1 / 4 : ℝ) := by
        have hm2 : Measurable (fun p : R3 × R3 => (∫⁻ x : R3, (ENNReal.ofReal ‖f (x + p.1) - f (x + p.2)‖) ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) :=
          ((hm_cont.pow_const 4).lintegral_prod_left').pow_const (1 / 4)
        rw [lintegral_prod _ hm2.aemeasurable]
        refine lintegral_congr fun u => lintegral_congr fun z => ?_
        congr 1
        have h1 : (fun x : R3 => (ENNReal.ofReal ‖f (x + u) - f (x + z)‖) ^ (4 : ℝ)) =
            fun x => ENNReal.ofReal (‖f ((x + z) + (u - z)) - f (x + z)‖ ^ 4) := by
          ext x
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_ofNat,
            show (x + z) + (u - z) = x + u by abel]
        rw [h1]
        exact lintegral_add_right_eq_self (fun y => ENNReal.ofReal (‖f (y + (u - z)) - f y‖ ^ 4)) z
      rw [hprod_eq]
      have hinner : ∀ u ∈ besov_Bk m, ∫⁻ z in Ek, (∫⁻ y : R3, ENNReal.ofReal (‖f (y + (u - z)) - f y‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
          ∫⁻ h in besov_Sk k, (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (1 / 4 : ℝ) := by
        intro u hu
        have hu_le : ‖u‖ ≤ 2 * besov_r k := (by simpa [besov_Bk, Metric.mem_closedBall, dist_zero_right] using hu : ‖u‖ ≤ besov_r m).trans hrm_le
        have hms_Sk : MeasurableSet (besov_Sk k) :=
          (measurableSet_le measurable_const continuous_norm.measurable).inter
            (measurableSet_le continuous_norm.measurable measurable_const)
        rw [← lintegral_indicator hEk_m, ← lintegral_indicator hms_Sk]
        have hch : ∫⁻ z : R3, Ek.indicator (fun z => (∫⁻ y : R3, ENNReal.ofReal (‖f (y + (u - z)) - f y‖ ^ 4)) ^ (1 / 4 : ℝ)) z =
            ∫⁻ h : R3, Ek.indicator (fun z => (∫⁻ y : R3, ENNReal.ofReal (‖f (y + (u - z)) - f y‖ ^ 4)) ^ (1 / 4 : ℝ)) (u - h) :=
          (lintegral_sub_left_eq_self _ u).symm
        rw [hch]
        refine lintegral_mono fun h => ?_
        simp only [Set.indicator]
        by_cases hz : u - h ∈ Ek
        · have hz1 : ‖u - h‖ ≤ 8 * besov_r k := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
          have hz2 : 4 * besov_r k < ‖u - h‖ := by
            have := hz.2; simp only [Metric.mem_closedBall, dist_zero_right, not_le] at this; exact this
          have hh_mem : h ∈ besov_Sk k := by
            refine ⟨?_, ?_⟩
            · have := norm_sub_le u h; linarith
            · have := norm_sub_le (u - h) u; rw [sub_sub_cancel_left, norm_neg] at this; linarith
          rw [if_pos hz, if_pos hh_mem, sub_sub_cancel]
        · rw [if_neg hz]; exact zero_le
      refine (mul_le_mul' le_rfl (setLIntegral_mono_ae' measurableSet_closedBall (Eventually.of_forall hinner))).trans ?_
      rw [setLIntegral_const, besov_vol_Bk m, mul_comm _ (ENNReal.ofReal (besov_Vk m)), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (besov_Vk_pos m).ne', ENNReal.ofReal_one, one_mul]
    -- Combine the two terms and apply Hölder (8, 8/7) on besov_Sk k
    have hL4_step : (∫⁻ x : R3, ENNReal.ofReal (‖(besov_δ f) k x‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
        ENNReal.ofReal (2 / (448 * besov_Vk k)) * ∫⁻ h in besov_Sk k, (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (1 / 4 : ℝ) := by
      let F1 : R3 → ℝ≥0∞ := fun x => ENNReal.ofReal (besov_Vk k)⁻¹ * ∫⁻ u in besov_Bk k, ∫⁻ z in Ek, ENNReal.ofReal ‖f (x + u) - f (x + z)‖
      let F2 : R3 → ℝ≥0∞ := fun x => ENNReal.ofReal (besov_Vk (k + 1))⁻¹ * ∫⁻ v in besov_Bk (k + 1), ∫⁻ z in Ek, ENNReal.ofReal ‖f (x + v) - f (x + z)‖
      have hF1_m : Measurable F1 := by
        have hm : Measurable (Function.uncurry fun (x : R3) (p : R3 × R3) => ENNReal.ofReal ‖f (x + p.1) - f (x + p.2)‖) :=
          ((f.continuous.comp (continuous_fst.add (continuous_fst.comp continuous_snd))).sub
            (f.continuous.comp (continuous_fst.add (continuous_snd.comp continuous_snd)))).norm.measurable.ennreal_ofReal
        have heq : F1 = fun x => ENNReal.ofReal (besov_Vk k)⁻¹ *
            ∫⁻ p : R3 × R3, ENNReal.ofReal ‖f (x + p.1) - f (x + p.2)‖ ∂((volume.restrict (besov_Bk k)).prod (volume.restrict Ek)) := by
          ext x; dsimp only [F1]
          have hpm : Measurable (fun p : R3 × R3 => ENNReal.ofReal ‖f (x + p.1) - f (x + p.2)‖) :=
            ((f.continuous.comp (continuous_const.add continuous_fst)).sub
              (f.continuous.comp (continuous_const.add continuous_snd))).norm.measurable.ennreal_ofReal
          rw [lintegral_prod _ hpm.aemeasurable]
        rw [heq]; exact measurable_const.mul hm.lintegral_prod_right'
      have hF2_m : Measurable F2 := by
        have hm : Measurable (Function.uncurry fun (x : R3) (p : R3 × R3) => ENNReal.ofReal ‖f (x + p.1) - f (x + p.2)‖) :=
          ((f.continuous.comp (continuous_fst.add (continuous_fst.comp continuous_snd))).sub
            (f.continuous.comp (continuous_fst.add (continuous_snd.comp continuous_snd)))).norm.measurable.ennreal_ofReal
        have heq : F2 = fun x => ENNReal.ofReal (besov_Vk (k + 1))⁻¹ *
            ∫⁻ p : R3 × R3, ENNReal.ofReal ‖f (x + p.1) - f (x + p.2)‖ ∂((volume.restrict (besov_Bk (k + 1))).prod (volume.restrict Ek)) := by
          ext x; dsimp only [F2]
          have hpm : Measurable (fun p : R3 × R3 => ENNReal.ofReal ‖f (x + p.1) - f (x + p.2)‖) :=
            ((f.continuous.comp (continuous_const.add continuous_fst)).sub
              (f.continuous.comp (continuous_const.add continuous_snd))).norm.measurable.ennreal_ofReal
          rw [lintegral_prod _ hpm.aemeasurable]
        rw [heq]; exact measurable_const.mul hm.lintegral_prod_right'
      have hle4 : ∫⁻ x : R3, ENNReal.ofReal (‖(besov_δ f) k x‖ ^ 4) ≤
          ENNReal.ofReal ((448 * besov_Vk k)⁻¹ ^ 4) * ∫⁻ x : R3, (F1 x + F2 x) ^ (4 : ℝ) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x => ?_
        have hp := ENNReal.rpow_le_rpow (hδ_pt x) (by norm_num : (0 : ℝ) ≤ 4)
        rwa [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_ofNat,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          Real.rpow_ofNat] at hp
      refine (ENNReal.rpow_le_rpow hle4 (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← rpow_natCast (448 * besov_Vk k)⁻¹ 4, ← rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, rpow_one]
      have hadd := ENNReal.lintegral_Lp_add_le (μ := volume) hF1_m.aemeasurable hF2_m.aemeasurable (by norm_num : (1 : ℝ) ≤ 4)
      refine (mul_le_mul' le_rfl (hadd.trans (add_le_add (hterm_L4 k (Or.inl rfl)) (hterm_L4 (k + 1) (Or.inr rfl))))).trans ?_
      rw [← two_mul, ← mul_assoc, show ENNReal.ofReal (448 * besov_Vk k)⁻¹ * (2 : ℝ≥0∞) =
          ENNReal.ofReal (2 / (448 * besov_Vk k)) by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by simp,
          ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring]
    -- Apply Hölder (8, 8/7) in h ∈ besov_Sk k
    refine hL4_step.trans ?_
    have hconj : ((8 : ℝ)).HolderConjugate (8 / 7 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
    have hm_dh : Measurable (fun h : R3 => (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (1 / 4 : ℝ)) :=
      ((((f.continuous.comp (continuous_snd.add continuous_fst)).sub
        (f.continuous.comp continuous_snd)).norm.pow 4).measurable.ennreal_ofReal.lintegral_prod_right').pow_const (1 / 4)
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (besov_Sk k)) hconj
      hm_dh.aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_const, one_mul] at hh
    rw [show (1 : ℝ) / (8 / 7) = 7 / 8 by norm_num] at hh
    have hvol_Sk : volume (besov_Sk k) ≤ ENNReal.ofReal (1000 * besov_Vk k) := by
      have hsub : besov_Sk k ⊆ Metric.closedBall (0 : R3) (10 * besov_r k) := fun h hh => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hh.2
      refine (measure_mono hsub).trans (le_of_eq ?_)
      have hV1_eq : volume (Metric.closedBall (0 : R3) 1) = ENNReal.ofReal besov_V1 :=
        (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
      rw [volume_closedBall_R3 (by positivity), hV1_eq, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [besov_Vk]; ring
    have hpow8 : ∫⁻ h in besov_Sk k, ((∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (1 / 4 : ℝ)) ^ (8 : ℝ) ≤
        ENNReal.ofReal ((10 * besov_r k) ^ 7) * ((besov_β f) k) ^ (8 : ℝ) := by
      have hms_Sk : MeasurableSet (besov_Sk k) :=
        (measurableSet_le measurable_const continuous_norm.measurable).inter
          (measurableSet_le continuous_norm.measurable measurable_const)
      have hβ8 : ((besov_β f) k) ^ (8 : ℝ) = ∫⁻ h in besov_Sk k, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
          (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ) := by
        dsimp only [besov_β]; rw [← ENNReal.rpow_mul, show (1 / 8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one]
      rw [hβ8, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' hms_Sk (Eventually.of_forall fun h hmem => ?_)
      rw [← ENNReal.rpow_mul, show (1 / 4 : ℝ) * 8 = 2 by norm_num, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      refine le_mul_of_one_le_left zero_le ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hh_pos : 0 < ‖h‖ := lt_of_lt_of_le (by positivity) hmem.1
      have hle : ‖h‖ ^ (7 : ℝ) ≤ (10 * besov_r k) ^ (7 : ℝ) := rpow_le_rpow hh_pos.le hmem.2 (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hle (rpow_nonneg hh_pos.le (-(7 : ℝ)))
      rw [← rpow_add hh_pos, show (7 : ℝ) + (-(7 : ℝ)) = 0 by norm_num, rpow_zero, rpow_ofNat] at hmul
      exact hmul
    refine (mul_le_mul' le_rfl (hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow hpow8 (by norm_num))
      (ENNReal.rpow_le_rpow hvol_Sk (by norm_num))))).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (8 : ℝ) * (1 / 8) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    have hrearr : ENNReal.ofReal (2 / (448 * besov_Vk k)) *
        (ENNReal.ofReal (((10 * besov_r k) ^ 7) ^ (1 / 8 : ℝ)) * (besov_β f) k * ENNReal.ofReal ((1000 * besov_Vk k) ^ (7 / 8 : ℝ))) =
        ENNReal.ofReal (2 / (448 * besov_Vk k) * (1000 * besov_Vk k) ^ (7 / 8 : ℝ) * ((10 * besov_r k) ^ 7) ^ (1 / 8 : ℝ)) * (besov_β f) k := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; ring
    rw [hrearr]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_rfl
    dsimp only [c_δ, besov_Vk]
    have h1 : (1000 * (besov_V1 * besov_r k ^ 3)) ^ (7 / 8 : ℝ) = (1000 * besov_V1) ^ (7 / 8 : ℝ) * (besov_r k) ^ (21 / 8 : ℝ) := by
      rw [show 1000 * (besov_V1 * besov_r k ^ 3) = (1000 * besov_V1) * (besov_r k ^ 3) by ring,
        mul_rpow (by positivity) (by positivity), ← rpow_natCast (besov_r k) 3, ← rpow_mul (besov_r_pos k).le]
      norm_num
    have h2 : ((10 * besov_r k) ^ 7) ^ (1 / 8 : ℝ) = 10 ^ (7 / 8 : ℝ) * (besov_r k) ^ (7 / 8 : ℝ) := by
      rw [← rpow_natCast (10 * besov_r k) 7, ← rpow_mul (by positivity), mul_rpow (by norm_num) (besov_r_pos k).le]
      norm_num
    rw [h1, h2]
    have hr_comb : (besov_r k ^ 3)⁻¹ * ((besov_r k) ^ (21 / 8 : ℝ) * (besov_r k) ^ (7 / 8 : ℝ)) = (besov_r k) ^ (1 / 2 : ℝ) := by
      rw [← rpow_natCast (besov_r k) 3, ← rpow_neg (besov_r_pos k).le, ← rpow_add (besov_r_pos k), ← rpow_add (besov_r_pos k)]
      norm_num
    have hdiv : 2 / (448 * (besov_V1 * besov_r k ^ 3)) = 2 / (448 * besov_V1) * (besov_r k ^ 3)⁻¹ := by
      rw [← mul_assoc, div_mul_eq_div_div, div_eq_mul_inv (2 / (448 * besov_V1))]
    rw [hdiv]
    calc 2 / (448 * besov_V1) * (besov_r k ^ 3)⁻¹ * ((1000 * besov_V1) ^ (7 / 8 : ℝ) * besov_r k ^ (21 / 8 : ℝ)) *
          (10 ^ (7 / 8 : ℝ) * besov_r k ^ (7 / 8 : ℝ))
        = (2 / (448 * besov_V1) * (1000 * besov_V1) ^ (7 / 8 : ℝ) * 10 ^ (7 / 8 : ℝ)) *
          ((besov_r k ^ 3)⁻¹ * (besov_r k ^ (21 / 8 : ℝ) * besov_r k ^ (7 / 8 : ℝ))) := by ring
      _ = (2 / (448 * besov_V1) * (1000 * besov_V1) ^ (7 / 8 : ℝ) * 10 ^ (7 / 8 : ℝ)) * besov_r k ^ (1 / 2 : ℝ) := by rw [hr_comb]
  exact ⟨hA_cont, hδ_cont, hg_cont, hg_eq, hA_L4, hA_Linf, hδ_L4⟩

set_option maxHeartbeats 400000 in
lemma besov_tel_lim_aux (f : SchwartzMap R3 ℂ)
    (hA_cont : ∀ (k : ℤ) (φ : R3 → ℂ), Continuous φ → Continuous (besov_A k φ)) :
    ∀ x : R3, Tendsto (fun M : ℕ => besov_D f (-(M : ℤ)) x - besov_D f (M : ℤ) x) atTop (nhds (f x)) := by
  have hV1 : 0 < besov_V1 := besov_V1_pos
  have hr_pos : ∀ k : ℤ, 0 < besov_r k := besov_r_pos
  have hVk_pos : ∀ k : ℤ, 0 < besov_Vk k := besov_Vk_pos
  have htel_lim : ∀ x : R3, Tendsto (fun M : ℕ => (besov_D f) (-(M : ℤ)) x - (besov_D f) (M : ℤ) x) atTop (nhds (f x)) := by
    intro x
    have hD_neg : Tendsto (fun M : ℕ => (besov_D f) (-(M : ℤ)) x) atTop (nhds (f x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ0, hδ0, hcont⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := x)) (ε / 2) (by positivity)
      obtain ⟨M0, hM0⟩ := exists_nat_gt (2 / δ0)
      refine ⟨M0, fun M hM => ?_⟩
      rw [dist_eq_norm]
      have hr_sm : 2 * besov_r (-(M : ℤ)) < δ0 := by
        have h2M : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
        have hM_gt : 2 / δ0 < (2 : ℝ) ^ M := lt_trans (lt_of_lt_of_le hM0 (Nat.cast_le.mpr hM)) h2M
        dsimp only [besov_r]; rw [zpow_neg, zpow_natCast]
        have : 2 < (2 : ℝ) ^ M * δ0 := (div_lt_iff₀ hδ0).mp hM_gt
        rw [mul_inv_lt_iff₀ (by positivity)]; linarith
      set k : ℤ := -(M : ℤ)
      have hA_diff : ∀ y : R3, ‖y - x‖ ≤ besov_r k → ‖besov_A k f y - f x‖ ≤ ε / 2 := fun y hy => by
        have hconst : f x = (besov_Vk k)⁻¹ • ∫ _u in besov_Bk k, (f x : ℂ) := by
          rw [setIntegral_const, Measure.real, besov_vol_Bk k, ENNReal.toReal_ofReal (besov_Vk_pos k).le,
            smul_smul, inv_mul_cancel₀ (besov_Vk_pos k).ne', one_smul]
        have hsub : besov_A k f y - f x = (besov_Vk k)⁻¹ • ∫ u in besov_Bk k, ((f : R3 → ℂ) (y + u) - f x) := by
          conv_lhs => rw [hconst]
          dsimp only [besov_A]
          have hi1 : IntegrableOn (fun u : R3 => (f : R3 → ℂ) (y + u)) (besov_Bk k) volume :=
            ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _)
              (f.continuous.comp (continuous_const.add continuous_id)).continuousOn
          have hi2 : IntegrableOn (fun _ : R3 => (f x : ℂ)) (besov_Bk k) volume :=
            integrableOn_const (hs := measure_closedBall_lt_top.ne)
          rw [← smul_sub, ← integral_sub hi1 hi2]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (besov_Vk_pos k))]
        have hpt_u : ∀ u ∈ besov_Bk k, ‖(f : R3 → ℂ) (y + u) - f x‖ ≤ ε / 2 := fun u hu => by
          have hu' : ‖u‖ ≤ besov_r k := by simpa [besov_Bk, Metric.mem_closedBall, dist_zero_right] using hu
          have hd : dist (y + u) x < δ0 := by
            rw [dist_eq_norm, show y + u - x = (y - x) + u by abel]
            exact (norm_add_le (y - x) u).trans_lt (by linarith)
          simpa [dist_eq_norm] using (hcont hd).le
        have hint : ‖∫ u in besov_Bk k, ((f : R3 → ℂ) (y + u) - f x)‖ ≤ (ε / 2) * besov_Vk k := by
          refine (norm_integral_le_integral_norm _).trans ?_
          have h1 : ∫ u in besov_Bk k, ‖(f : R3 → ℂ) (y + u) - f x‖ ≤ ∫ _u in besov_Bk k, (ε / 2 : ℝ) :=
            setIntegral_mono_on (((f.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).norm.continuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _))
              (integrableOn_const (C := ε / 2) (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall hpt_u
          refine h1.trans (le_of_eq ?_)
          rw [setIntegral_const, Measure.real, besov_vol_Bk k, ENNReal.toReal_ofReal (besov_Vk_pos k).le, smul_eq_mul, mul_comm]
        calc (besov_Vk k)⁻¹ * ‖∫ u in besov_Bk k, ((f : R3 → ℂ) (y + u) - f x)‖
            ≤ (besov_Vk k)⁻¹ * ((ε / 2) * besov_Vk k) := mul_le_mul_of_nonneg_left hint (by positivity)
          _ = ε / 2 := by field_simp [(besov_Vk_pos k).ne']
      have hconst : f x = (besov_Vk k)⁻¹ • ∫ _u in besov_Bk k, (f x : ℂ) := by
        rw [setIntegral_const, Measure.real, besov_vol_Bk k, ENNReal.toReal_ofReal (besov_Vk_pos k).le,
          smul_smul, inv_mul_cancel₀ (besov_Vk_pos k).ne', one_smul]
      have hD_sub : (besov_D f) k x - f x = (besov_Vk k)⁻¹ • ∫ u in besov_Bk k, (besov_A k f (x + u) - f x) := by
        conv_lhs => rw [hconst]
        change ((besov_Vk k)⁻¹ • ∫ u in besov_Bk k, besov_A k f (x + u)) - ((besov_Vk k)⁻¹ • ∫ _u in besov_Bk k, (f x : ℂ)) = _
        have hi1 : IntegrableOn (fun u : R3 => besov_A k f (x + u)) (besov_Bk k) volume :=
          ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _)
            ((hA_cont k f f.continuous).comp (continuous_const.add continuous_id)).continuousOn
        have hi2 : IntegrableOn (fun _ : R3 => (f x : ℂ)) (besov_Bk k) volume :=
          integrableOn_const (hs := measure_closedBall_lt_top.ne)
        rw [← smul_sub, ← integral_sub hi1 hi2]
      rw [hD_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (besov_Vk_pos k))]
      have hint : ‖∫ u in besov_Bk k, (besov_A k f (x + u) - f x)‖ ≤ (ε / 2) * besov_Vk k := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have h1 : ∫ u in besov_Bk k, ‖besov_A k f (x + u) - f x‖ ≤ ∫ _u in besov_Bk k, (ε / 2 : ℝ) :=
          setIntegral_mono_on ((((hA_cont k f f.continuous).comp (continuous_const.add continuous_id)).sub continuous_const).norm.continuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _))
            (integrableOn_const (C := ε / 2) (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall
            (fun u hu => hA_diff (x + u) (by simpa [besov_Bk, Metric.mem_closedBall, dist_zero_right] using hu))
        refine h1.trans (le_of_eq ?_)
        rw [setIntegral_const, Measure.real, besov_vol_Bk k, ENNReal.toReal_ofReal (besov_Vk_pos k).le, smul_eq_mul, mul_comm]
      calc (besov_Vk k)⁻¹ * ‖∫ u in besov_Bk k, (besov_A k f (x + u) - f x)‖
          ≤ (besov_Vk k)⁻¹ * ((ε / 2) * besov_Vk k) := mul_le_mul_of_nonneg_left hint (by positivity)
        _ = ε / 2 := by field_simp [(besov_Vk_pos k).ne']
        _ < ε := by linarith
    have hD_pos : Tendsto (fun M : ℕ => (besov_D f) (M : ℤ) x) atTop (nhds 0) := by
      have hf1 : Integrable (fun u : R3 => ‖f u‖) volume := (f.integrable (μ := volume)).norm
      set L1 : ℝ := ∫ u : R3, ‖f u‖
      have hL1_nn : 0 ≤ L1 := integral_nonneg fun _ => norm_nonneg _
      have hbd : ∀ M : ℕ, ‖(besov_D f) (M : ℤ) x‖ ≤ (besov_Vk (M : ℤ))⁻¹ * L1 := fun M => by
        have hA_unif : ∀ y : R3, ‖besov_A (M : ℤ) f y‖ ≤ (besov_Vk (M : ℤ))⁻¹ * L1 := fun y => by
          dsimp only [besov_A]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (besov_Vk_pos _))]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (norm_integral_le_integral_norm _).trans ?_
          calc ∫ u in besov_Bk (M : ℤ), ‖f (y + u)‖
              ≤ ∫ u : R3, ‖f (y + u)‖ :=
                setIntegral_le_integral (hf1.comp_add_left y) (Eventually.of_forall fun _ => norm_nonneg _)
            _ = L1 := integral_add_left_eq_self (fun u => ‖f u‖) y
        change ‖(besov_Vk (M : ℤ))⁻¹ • ∫ u in besov_Bk (M : ℤ), besov_A (M : ℤ) f (x + u)‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (besov_Vk_pos _))]
        have h1 : ‖∫ u in besov_Bk (M : ℤ), besov_A (M : ℤ) f (x + u)‖ ≤ ((besov_Vk (M : ℤ))⁻¹ * L1) * besov_Vk (M : ℤ) := by
          refine (norm_integral_le_integral_norm _).trans ?_
          have h2 : ∫ u in besov_Bk (M : ℤ), ‖besov_A (M : ℤ) f (x + u)‖ ≤ ∫ _u in besov_Bk (M : ℤ), ((besov_Vk (M : ℤ))⁻¹ * L1) :=
            setIntegral_mono_on (((hA_cont (M : ℤ) f f.continuous).comp (continuous_const.add continuous_id)).norm.continuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _))
              (integrableOn_const (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall (fun u _ => hA_unif (x + u))
          refine h2.trans (le_of_eq ?_)
          rw [setIntegral_const, Measure.real, besov_vol_Bk _, ENNReal.toReal_ofReal (besov_Vk_pos _).le, smul_eq_mul, mul_comm]
        calc (besov_Vk (M : ℤ))⁻¹ * ‖∫ u in besov_Bk (M : ℤ), besov_A (M : ℤ) f (x + u)‖
            ≤ (besov_Vk (M : ℤ))⁻¹ * (((besov_Vk (M : ℤ))⁻¹ * L1) * besov_Vk (M : ℤ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (besov_Vk (M : ℤ))⁻¹ * L1 := by field_simp [(besov_Vk_pos (M : ℤ)).ne']
      refine squeeze_zero_norm hbd ?_
      have hVk_inf : Tendsto (fun M : ℕ => besov_Vk (M : ℤ)) atTop atTop := by
        have h1 : (fun M : ℕ => besov_Vk (M : ℤ)) = fun M => besov_V1 * ((8 : ℝ) ^ M) := by
          ext M; dsimp only [besov_Vk, besov_r]; rw [zpow_natCast, ← pow_mul, mul_comm M 3, pow_mul]; norm_num
        rw [h1]
        exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 8)).const_mul_atTop besov_V1_pos
      simpa using (tendsto_inv_atTop_zero.comp hVk_inf).mul_const L1
    simpa using hD_neg.sub hD_pos
  exact htel_lim

set_option maxHeartbeats 800000 in
lemma besov_dyadic_decomp_aux :
    ∃ c_inf c_8 : ℝ, 0 < c_inf ∧ 0 < c_8 ∧
      ∀ (f : SchwartzMap R3 ℂ),
        let B8f : ℝ≥0∞ := ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
          (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)
        ∃ (D g : ℤ → R3 → ℂ) (β : ℤ → ℝ≥0∞),
          (∀ k, Continuous (D k)) ∧
          (∀ k, Continuous (g k)) ∧
          (∀ k x, ENNReal.ofReal ‖g k x‖ ≤ ENNReal.ofReal (c_inf * ((2 : ℝ) ^ k) ^ (-(1 / 4 : ℝ))) * β k) ∧
          (∀ k, (∫⁻ x : R3, ENNReal.ofReal (‖g k x‖ ^ 8)) ^ (1 / 8 : ℝ) ≤
            ENNReal.ofReal (c_8 * ((2 : ℝ) ^ k) ^ (1 / 8 : ℝ)) * β k) ∧
          (∀ k, β k ≤ B8f ^ (1 / 8 : ℝ)) ∧
          (∑' k : ℤ, (β k) ^ (8 : ℝ) ≤ ENNReal.ofReal 4 * B8f) ∧
          (∀ (M : ℕ) (x : R3), ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g k x = D (-(M : ℤ)) x - D (M : ℤ) x) ∧
          (∀ x : R3, Tendsto (fun M : ℕ => D (-(M : ℤ)) x - D (M : ℤ) x) atTop (nhds (f x))) := by
  have hV1 : 0 < besov_V1 := besov_V1_pos
  have hr_pos : ∀ k : ℤ, 0 < besov_r k := besov_r_pos
  have hVk_pos : ∀ k : ℤ, 0 < besov_Vk k := besov_Vk_pos
  set c_δ : ℝ := 2 / (448 * besov_V1) * (1000 * besov_V1) ^ (7 / 8 : ℝ) * 10 ^ (7 / 8 : ℝ)
  have hcδ_pos : 0 < c_δ := by positivity
  set c_4 : ℝ := 2 * c_δ
  set c_inf : ℝ := 2 * besov_V1 ^ (-(1 / 4 : ℝ)) * c_δ
  set c_8 : ℝ := (c_4 * c_inf) ^ (1 / 2 : ℝ)
  have hc4_pos : 0 < c_4 := by positivity
  have hcinf_pos : 0 < c_inf := by positivity
  have hc8_pos : 0 < c_8 := by positivity
  refine ⟨c_inf, c_8, hcinf_pos, hc8_pos, fun f => ?_⟩
  dsimp only
  let B8f : ℝ≥0∞ := ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
    (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)
  obtain ⟨hA_cont, hδ_cont, hg_cont, hg_eq, hA_L4, hA_Linf, hδ_L4⟩ := besov_step13_aux f
  -- Step 4: L^4, L^∞, L^8 bounds on (besov_g f) k
  have hg_L4 : ∀ k : ℤ, (∫⁻ x : R3, ENNReal.ofReal (‖(besov_g f) k x‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (c_4 * (besov_r k) ^ (1 / 2 : ℝ)) * (besov_β f) k := fun k => by
    have hpt : ∀ x : R3, ENNReal.ofReal ‖(besov_g f) k x‖ ≤ ENNReal.ofReal ‖besov_A k ((besov_δ f) k) x‖ + ENNReal.ofReal ‖besov_A (k + 1) ((besov_δ f) k) x‖ := fun x => by
      rw [hg_eq k x, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    have hle4 : (∫⁻ x : R3, ENNReal.ofReal (‖(besov_g f) k x‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
        (∫⁻ x : R3, (ENNReal.ofReal ‖besov_A k ((besov_δ f) k) x‖ + ENNReal.ofReal ‖besov_A (k + 1) ((besov_δ f) k) x‖) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
      refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
      have hp := ENNReal.rpow_le_rpow (hpt x) (by norm_num : (0 : ℝ) ≤ 4)
      rwa [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_ofNat] at hp
    have hadd := ENNReal.lintegral_Lp_add_le (μ := volume)
      (hA_cont k _ (hδ_cont k)).norm.measurable.ennreal_ofReal.aemeasurable
      (hA_cont (k + 1) _ (hδ_cont k)).norm.measurable.ennreal_ofReal.aemeasurable (by norm_num : (1 : ℝ) ≤ 4)
    have hrew : ∀ (φ : R3 → ℂ), (∫⁻ x : R3, (ENNReal.ofReal ‖φ x‖) ^ (4 : ℝ)) = ∫⁻ x : R3, ENNReal.ofReal (‖φ x‖ ^ 4) := fun φ =>
      lintegral_congr fun x => by rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_ofNat]
    rw [hrew, hrew] at hadd
    refine (hle4.trans hadd).trans ((add_le_add ((hA_L4 k _ (hδ_cont k)).trans (hδ_L4 k))
      ((hA_L4 (k + 1) _ (hδ_cont k)).trans (hδ_L4 k))).trans ?_)
    rw [← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_rfl
    dsimp only [c_4]; ring
  have hg_Linf : ∀ (k : ℤ) (x : R3), ENNReal.ofReal ‖(besov_g f) k x‖ ≤
      ENNReal.ofReal (c_inf * (besov_r k) ^ (-(1 / 4 : ℝ))) * (besov_β f) k := fun k x => by
    have htri : ENNReal.ofReal ‖(besov_g f) k x‖ ≤ ENNReal.ofReal ‖besov_A k ((besov_δ f) k) x‖ + ENNReal.ofReal ‖besov_A (k + 1) ((besov_δ f) k) x‖ := by
      rw [hg_eq k x, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    have hV_le : (besov_Vk (k + 1)) ^ (-(1 / 4 : ℝ)) ≤ (besov_Vk k) ^ (-(1 / 4 : ℝ)) := by
      refine rpow_le_rpow_of_nonpos (besov_Vk_pos k) ?_ (by norm_num)
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
      dsimp only [besov_Vk, besov_r]; rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      nlinarith [besov_V1_pos, pow_pos h2k 3]
    have h1 := (hA_Linf k _ x (hδ_cont k)).trans (mul_le_mul' le_rfl (hδ_L4 k))
    have h2 := (hA_Linf (k + 1) _ x (hδ_cont k)).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hV_le) (hδ_L4 k))
    refine htri.trans ((add_le_add h1 h2).trans ?_)
    rw [← two_mul, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_rfl
    dsimp only [c_inf, besov_Vk]
    rw [mul_rpow besov_V1_pos.le (by positivity), ← rpow_natCast (besov_r k) 3, ← rpow_mul (besov_r_pos k).le]
    have hr_comb : (besov_r k) ^ ((3 : ℝ) * -(1 / 4)) * (besov_r k) ^ (1 / 2 : ℝ) = (besov_r k) ^ (-(1 / 4 : ℝ)) := by
      rw [← rpow_add (besov_r_pos k)]; norm_num
    calc 2 * (besov_V1 ^ (-(1 / 4 : ℝ)) * besov_r k ^ ((3 : ℝ) * -(1 / 4))) * (c_δ * besov_r k ^ (1 / 2 : ℝ))
        = (2 * besov_V1 ^ (-(1 / 4 : ℝ)) * c_δ) * (besov_r k ^ ((3 : ℝ) * -(1 / 4)) * besov_r k ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * besov_V1 ^ (-(1 / 4 : ℝ)) * c_δ * besov_r k ^ (-(1 / 4 : ℝ)) := by rw [hr_comb]
  have hg_L8 : ∀ k : ℤ, (∫⁻ x : R3, ENNReal.ofReal (‖(besov_g f) k x‖ ^ 8)) ^ (1 / 8 : ℝ) ≤
      ENNReal.ofReal (c_8 * (besov_r k) ^ (1 / 8 : ℝ)) * (besov_β f) k := fun k => by
    have hpt8 : ∀ x : R3, ENNReal.ofReal (‖(besov_g f) k x‖ ^ 8) ≤
        (ENNReal.ofReal (c_inf * (besov_r k) ^ (-(1 / 4 : ℝ))) * (besov_β f) k) ^ (4 : ℝ) * ENNReal.ofReal (‖(besov_g f) k x‖ ^ 4) := fun x => by
      have h1 : ENNReal.ofReal (‖(besov_g f) k x‖ ^ 8) = (ENNReal.ofReal ‖(besov_g f) k x‖) ^ (4 : ℝ) * ENNReal.ofReal (‖(besov_g f) k x‖ ^ 4) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_ofNat,
          ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      rw [h1]
      exact mul_le_mul' (ENNReal.rpow_le_rpow (hg_Linf k x) (by norm_num)) le_rfl
    have h4pow : ∫⁻ x : R3, ENNReal.ofReal (‖(besov_g f) k x‖ ^ 4) ≤ (ENNReal.ofReal (c_4 * (besov_r k) ^ (1 / 2 : ℝ)) * (besov_β f) k) ^ (4 : ℝ) := by
      have hp := ENNReal.rpow_le_rpow (hg_L4 k) (by norm_num : (0 : ℝ) ≤ 4)
      rwa [← ENNReal.rpow_mul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, ENNReal.rpow_one] at hp
    have h8_le : ∫⁻ x : R3, ENNReal.ofReal (‖(besov_g f) k x‖ ^ 8) ≤
        (ENNReal.ofReal (c_inf * (besov_r k) ^ (-(1 / 4 : ℝ))) * (besov_β f) k) ^ (4 : ℝ) *
        (ENNReal.ofReal (c_4 * (besov_r k) ^ (1 / 2 : ℝ)) * (besov_β f) k) ^ (4 : ℝ) := by
      refine (lintegral_mono hpt8).trans ?_
      rw [lintegral_const_mul _ ((hg_cont k).norm.measurable.pow_const 4).ennreal_ofReal]
      exact mul_le_mul' le_rfl h4pow
    refine (ENNReal.rpow_le_rpow h8_le (by norm_num : (0 : ℝ) ≤ 1 / 8)).trans ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), ← ENNReal.rpow_mul,
      show (4 : ℝ) * (1 / 8) = 1 / 2 by norm_num,
      mul_mul_mul_comm, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      show ((besov_β f) k * (besov_β f) k) ^ (1 / 2 : ℝ) = (besov_β f) k by
        rw [← sq, ← ENNReal.rpow_natCast ((besov_β f) k) 2, ← ENNReal.rpow_mul]; norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_rfl
    dsimp only [c_8]
    have hr_comb : (besov_r k) ^ (-(1 / 4 : ℝ)) * (besov_r k) ^ (1 / 2 : ℝ) = (besov_r k) ^ (1 / 4 : ℝ) := by
      rw [← rpow_add (besov_r_pos k)]; norm_num
    calc (c_inf * besov_r k ^ (-(1 / 4 : ℝ)) * (c_4 * besov_r k ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ)
        = ((c_4 * c_inf) * (besov_r k ^ (-(1 / 4 : ℝ)) * besov_r k ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) := by ring_nf
      _ = ((c_4 * c_inf) * besov_r k ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by rw [hr_comb]
      _ = (c_4 * c_inf) ^ (1 / 2 : ℝ) * besov_r k ^ (1 / 8 : ℝ) := by
          rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (besov_r_pos k).le]; norm_num
  -- Step 5: Annulus overlap: ∑' k : ℤ, ((besov_β f) k)^8 ≤ 4 * B8f
  have hβ_sum : ∑' k : ℤ, ((besov_β f) k) ^ (8 : ℝ) ≤ ENNReal.ofReal 4 * B8f := by
    let Fh : R3 → ℝ≥0∞ := fun h => ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
      (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)
    have hFh_m : Measurable Fh :=
      ((continuous_norm.measurable.pow_const (-(7 : ℝ))).ennreal_ofReal).mul
        ((((f.continuous.comp (continuous_snd.add continuous_fst)).sub
          (f.continuous.comp continuous_snd)).norm.pow 4).measurable.ennreal_ofReal.lintegral_prod_right' |>.pow_const 2)
    have hms_Sk : ∀ k : ℤ, MeasurableSet (besov_Sk k) := fun k =>
      (measurableSet_le measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hβ8_eq : ∀ k : ℤ, ((besov_β f) k) ^ (8 : ℝ) = ∫⁻ h : R3, (besov_Sk k).indicator Fh h := fun k => by
      dsimp only [besov_β, Fh]
      rw [← ENNReal.rpow_mul, show (1 / 8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one, lintegral_indicator (hms_Sk k)]
    simp_rw [hβ8_eq]
    rw [← lintegral_tsum (fun k => (hFh_m.indicator (hms_Sk k)).aemeasurable),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hae0 : ∀ᵐ h : R3 ∂volume, h ≠ 0 := by rw [ae_iff]; simp
    refine lintegral_mono_ae (hae0.mono fun h hh => ?_)
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    set lo : ℤ := Int.floor (Real.logb 2 (‖h‖ / 10))
    set hi : ℤ := Int.floor (Real.logb 2 (‖h‖ / 2))
    have hsub : ∀ k : ℤ, h ∈ besov_Sk k → k ∈ Finset.Icc lo hi := fun k hk => by
      rw [Finset.mem_Icc]
      have hk1 : 2 * (2 : ℝ) ^ k ≤ ‖h‖ := hk.1
      have hk2 : ‖h‖ ≤ 10 * (2 : ℝ) ^ k := hk.2
      have h1 : (2 : ℝ) ^ (k : ℝ) ≤ ‖h‖ / 2 := by
        rw [rpow_intCast]; linarith
      have h2 : ‖h‖ / 10 ≤ (2 : ℝ) ^ (k : ℝ) := by
        rw [rpow_intCast]; linarith
      have hlog1 : (k : ℝ) ≤ Real.logb 2 (‖h‖ / 2) := by
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
      have hlog2 : Real.logb 2 (‖h‖ / 10) ≤ (k : ℝ) := by
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
      exact ⟨Int.floor_le_iff.mpr (by linarith [Int.floor_le (Real.logb 2 (‖h‖ / 10))]), Int.le_floor.mpr hlog1⟩
    have htsum_eq : ∑' k : ℤ, (besov_Sk k).indicator Fh h = ∑ k ∈ Finset.Icc lo hi, (besov_Sk k).indicator Fh h := by
      refine tsum_eq_sum fun k hk => ?_
      rw [Set.indicator_of_notMem (fun hmem => hk (hsub k hmem))]
    rw [htsum_eq]
    have hcard : (Finset.Icc lo hi).card ≤ 4 := by
      have hdiff : Real.logb 2 (‖h‖ / 2) - Real.logb 2 (‖h‖ / 10) < 3 := by
        rw [← Real.logb_div (by positivity) (by positivity),
          show (‖h‖ / 2) / (‖h‖ / 10) = 5 by field_simp [hh_pos.ne']; ring]
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
      have hhi_lt : (hi : ℝ) < (lo : ℝ) + 4 := by
        have h1 : (hi : ℝ) ≤ Real.logb 2 (‖h‖ / 2) := Int.floor_le _
        have h2 : Real.logb 2 (‖h‖ / 10) < (lo : ℝ) + 1 := Int.lt_floor_add_one _
        linarith
      have hhi_le : hi ≤ lo + 3 := by
        have : hi < lo + 4 := by exact_mod_cast hhi_lt
        omega
      rw [Int.card_Icc]; omega
    calc ∑ k ∈ Finset.Icc lo hi, (besov_Sk k).indicator Fh h
        ≤ ∑ _k ∈ Finset.Icc lo hi, Fh h := Finset.sum_le_sum fun k _ => Set.indicator_le_self' (fun _ _ => zero_le) h
      _ = ((Finset.Icc lo hi).card : ℝ≥0∞) * Fh h := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal 4 * Fh h := by
          refine mul_le_mul' ?_ le_rfl
          rw [ENNReal.ofReal_ofNat]; exact_mod_cast hcard
  -- Step 6: Telescoping convergence: for every x, ∑_{k ∈ Ico (-M) M} (besov_g f) k x = (besov_D f) (-M) x - (besov_D f) M x → f x as M → ∞
  have htel_eq : ∀ (M : ℕ) (x : R3), ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), (besov_g f) k x = (besov_D f) (-(M : ℤ)) x - (besov_D f) (M : ℤ) x := by
    intro M x
    induction M with
    | zero => simp
    | succ m ih =>
      have hsub : Finset.Ico (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert (-((m + 1 : ℕ) : ℤ)) (insert (m : ℤ) (Finset.Ico (-(m : ℤ)) (m : ℤ))) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hne1 : (-((m + 1 : ℕ) : ℤ)) ∉ insert (m : ℤ) (Finset.Ico (-(m : ℤ)) (m : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hne2 : (m : ℤ) ∉ Finset.Ico (-(m : ℤ)) (m : ℤ) := by
        simp only [Finset.mem_Ico]; omega
      rw [hsub, Finset.sum_insert hne1, Finset.sum_insert hne2, ih]
      dsimp only [besov_g]
      have h1 : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
      have h2 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h2]; ring
  have htel_lim := besov_tel_lim_aux f hA_cont
  exact ⟨besov_D f, besov_g f, besov_β f, fun k => hA_cont k _ (hA_cont k f f.continuous), hg_cont, hg_Linf, hg_L8,
    fun k => ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num),
    hβ_sum, htel_eq, htel_lim⟩

set_option maxHeartbeats 400000 in
lemma besov_L12_pt12_aux {c_inf q4 c_tail B : ℝ} (hcinf_pos : 0 < c_inf)
    (hq4_def : q4 = (2 : ℝ) ^ (-(1 / 4 : ℝ))) (hq4_pos : 0 < q4) (hq4_lt1 : q4 < 1)
    (hctail_def : c_tail = c_inf * q4 / (1 - q4)) (hctail_pos : 0 < c_tail) (hB_gt0 : 0 < B)
    {D g : ℤ → R3 → ℂ} {β : ℤ → ℝ≥0∞}
    (hg_Linf : ∀ k x, ENNReal.ofReal ‖g k x‖ ≤ ENNReal.ofReal (c_inf * ((2 : ℝ) ^ k) ^ (-(1 / 4 : ℝ))) * β k)
    (hβ_le_B : ∀ k, β k ≤ ENNReal.ofReal B)
    (htel_eq : ∀ (M : ℕ) (x : R3), ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g k x = D (-(M : ℤ)) x - D (M : ℤ) x)
    (M : ℕ) (x : R3) :
    ENNReal.ofReal (‖D (-(M : ℤ)) x - D (M : ℤ) x‖ ^ 12) ≤
      ENNReal.ofReal ((2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * 2 ^ 8 * B ^ 4) *
        ∑' N : ℤ, ENNReal.ofReal (((2 : ℝ) ^ N)⁻¹) *
          (∑ k ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => k ≤ N), ENNReal.ofReal ‖g k x‖) ^ (8 : ℝ) := by
  let r : ℤ → ℝ := fun k => (2 : ℝ) ^ k
  have hr_pos : ∀ k : ℤ, 0 < r k := fun k => zpow_pos (by norm_num) k
  let fM : R3 → ℂ := fun y => D (-(M : ℤ)) y - D (M : ℤ) y
  -- Tail bound: for every N : ℤ and x : R3, ∑_{k ∈ Ico (max (N+1) (-M)) M} ‖g k x‖ ≤ c_tail * (r N)^(-1/4) * B
  have htail : ∀ (N : ℤ) (x : R3),
      ∑ k ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => N < k), ‖g k x‖ ≤
        c_tail * (r N) ^ (-(1 / 4 : ℝ)) * B := fun N x => by
    have hterm : ∀ k : ℤ, N < k → ‖g k x‖ ≤ c_inf * (r N) ^ (-(1 / 4 : ℝ)) * B * q4 ^ (Int.toNat (k - N)) := fun k hk => by
      have h1 := (hg_Linf k x).trans (mul_le_mul' le_rfl (hβ_le_B k))
      rw [← ENNReal.ofReal_mul (by positivity)] at h1
      have h2 := ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ c_inf * (r k) ^ (-(1 / 4 : ℝ)) * B) |>.mp h1
      refine h2.trans (le_of_eq ?_)
      have hkN : k = N + ((Int.toNat (k - N) : ℕ) : ℤ) := by omega
      have hr_eq : (r k) ^ (-(1 / 4 : ℝ)) = (r N) ^ (-(1 / 4 : ℝ)) * q4 ^ (Int.toNat (k - N)) := by
        dsimp only [r]; rw [hq4_def]
        rw [← rpow_intCast (2 : ℝ) k, ← rpow_intCast (2 : ℝ) N, ← rpow_mul (by norm_num),
          ← rpow_mul (by norm_num), ← rpow_natCast ((2 : ℝ) ^ (-(1 / 4 : ℝ))),
          ← rpow_mul (by norm_num), ← rpow_add (by norm_num)]
        congr 1
        have : (k : ℝ) = (N : ℝ) + ((Int.toNat (k - N) : ℕ) : ℝ) := by exact_mod_cast hkN
        rw [this]; ring
      rw [hr_eq]; ring
    let S := (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => N < k)
    calc ∑ k ∈ S, ‖g k x‖
        ≤ ∑ k ∈ S, c_inf * (r N) ^ (-(1 / 4 : ℝ)) * B * q4 ^ (Int.toNat (k - N)) :=
          Finset.sum_le_sum fun k hk => hterm k (Finset.mem_filter.mp hk).2
      _ = c_inf * (r N) ^ (-(1 / 4 : ℝ)) * B * ∑ k ∈ S, q4 ^ (Int.toNat (k - N)) := (Finset.mul_sum _ _ _).symm
      _ ≤ c_inf * (r N) ^ (-(1 / 4 : ℝ)) * B * (q4 / (1 - q4)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hinj : ∀ k₁ ∈ S, ∀ k₂ ∈ S, Int.toNat (k₁ - N) - 1 = Int.toNat (k₂ - N) - 1 → k₁ = k₂ := by
            intro k₁ h1 k₂ h2 heq
            have h1' : N < k₁ := (Finset.mem_filter.mp h1).2
            have h2' : N < k₂ := (Finset.mem_filter.mp h2).2
            omega
          have hsum_eq : ∑ k ∈ S, q4 ^ (Int.toNat (k - N)) =
              q4 * ∑ k ∈ S, q4 ^ (Int.toNat (k - N) - 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' : N < k := (Finset.mem_filter.mp hk).2
            have hpos : 1 ≤ Int.toNat (k - N) := by omega
            conv_lhs => rw [show Int.toNat (k - N) = (Int.toNat (k - N) - 1) + 1 by omega, pow_succ']
          rw [hsum_eq, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ hq4_pos.le
          have himg : ∑ k ∈ S, q4 ^ (Int.toNat (k - N) - 1) =
              ∑ j ∈ S.image (fun k => Int.toNat (k - N) - 1), q4 ^ j :=
            (Finset.sum_image hinj).symm
          rw [himg, ← tsum_geometric_of_lt_one hq4_pos.le hq4_lt1]
          exact Summable.sum_le_tsum _ (fun _ _ => pow_nonneg hq4_pos.le _)
            (summable_geometric_of_lt_one hq4_pos.le hq4_lt1)
      _ = c_tail * (r N) ^ (-(1 / 4 : ℝ)) * B := by rw [hctail_def]; ring
  -- Pointwise ∃ N : ℤ bound
  have hpt12 : ∀ x : R3, ENNReal.ofReal (‖fM x‖ ^ 12) ≤
      ENNReal.ofReal ((2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * 2 ^ 8 * B ^ 4) *
        ∑' N : ℤ, ENNReal.ofReal ((r N)⁻¹) *
          (∑ k ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => k ≤ N), ENNReal.ofReal ‖g k x‖) ^ (8 : ℝ) := by
    intro x
    by_cases hfx : ‖fM x‖ = 0
    · rw [hfx, zero_pow (by norm_num), ENNReal.ofReal_zero]; exact zero_le
    have hfx_pos : 0 < ‖fM x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx)
    -- Choose N : ℤ such that c_tail * 2^(-N/4) * B ≤ ‖fM x‖ / 2 < c_tail * 2^(-(N-1)/4) * B
    set t : ℝ := 4 * Real.logb 2 (2 * c_tail * B / ‖fM x‖)
    set N : ℤ := Int.ceil t
    have hN_ge : t ≤ (N : ℝ) := Int.le_ceil t
    have hN_lt : (N : ℝ) < t + 1 := Int.ceil_lt_add_one t
    have hrN_le : c_tail * (r N) ^ (-(1 / 4 : ℝ)) * B ≤ ‖fM x‖ / 2 := by
      have h1 : Real.logb 2 (2 * c_tail * B / ‖fM x‖) ≤ (N : ℝ) / 4 := by dsimp only [t] at hN_ge; linarith
      have h2 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr h1
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h2
      have h3 : (r N) ^ (-(1 / 4 : ℝ)) = ((2 : ℝ) ^ ((N : ℝ) / 4))⁻¹ := by
        dsimp only [r]; rw [← rpow_intCast (2 : ℝ) N, ← rpow_mul (by norm_num),
          show (N : ℝ) * -(1 / 4) = -((N : ℝ) / 4) by ring, rpow_neg (by norm_num)]
      rw [h3]
      have h4 : 2 * c_tail * B ≤ ‖fM x‖ * (2 : ℝ) ^ ((N : ℝ) / 4) := by linarith [(div_le_iff₀ hfx_pos).mp h2]
      calc c_tail * ((2 : ℝ) ^ ((N : ℝ) / 4))⁻¹ * B = (2 * c_tail * B) / (2 * (2 : ℝ) ^ ((N : ℝ) / 4)) := by field_simp
        _ ≤ (‖fM x‖ * (2 : ℝ) ^ ((N : ℝ) / 4)) / (2 * (2 : ℝ) ^ ((N : ℝ) / 4)) := by gcongr
        _ = ‖fM x‖ / 2 := by field_simp
    have hfx_le : ‖fM x‖ ≤ 2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ) * (r N) ^ (-(1 / 4 : ℝ)) * B := by
      have h1 : (N : ℝ) / 4 - 1 / 4 < Real.logb 2 (2 * c_tail * B / ‖fM x‖) := by dsimp only [t] at hN_lt; linarith
      have h2 := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr h1
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h2
      have h3 : (2 : ℝ) ^ ((N : ℝ) / 4 - 1 / 4) = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ ((N : ℝ) / 4) := by
        rw [← rpow_add (by norm_num)]; congr 1; ring
      have h4 : (r N) ^ (-(1 / 4 : ℝ)) = ((2 : ℝ) ^ ((N : ℝ) / 4))⁻¹ := by
        dsimp only [r]; rw [← rpow_intCast (2 : ℝ) N, ← rpow_mul (by norm_num),
          show (N : ℝ) * -(1 / 4) = -((N : ℝ) / 4) by ring, rpow_neg (by norm_num)]
      rw [h3, lt_div_iff₀ hfx_pos] at h2
      rw [h4]
      have h5 : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
        rw [← rpow_add (by norm_num)]; norm_num
      have h6 : ‖fM x‖ * (2 : ℝ) ^ ((N : ℝ) / 4) ≤ 2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ) * B := by
        have := mul_le_mul_of_nonneg_left h2.le (by positivity : 0 ≤ (2 : ℝ) ^ (1 / 4 : ℝ))
        calc ‖fM x‖ * (2 : ℝ) ^ ((N : ℝ) / 4)
            = (2 : ℝ) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ ((N : ℝ) / 4) * ‖fM x‖) := by
              rw [← mul_assoc, ← mul_assoc, h5]; ring
          _ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (2 * c_tail * B) := this
          _ = 2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ) * B := by ring
      calc ‖fM x‖ = (‖fM x‖ * (2 : ℝ) ^ ((N : ℝ) / 4)) * ((2 : ℝ) ^ ((N : ℝ) / 4))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
        _ ≤ (2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ) * B) * ((2 : ℝ) ^ ((N : ℝ) / 4))⁻¹ :=
            mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = 2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ ((N : ℝ) / 4))⁻¹ * B := by ring
    have hlow_ge : ‖fM x‖ / 2 ≤ ∑ k ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => k ≤ N), ‖g k x‖ := by
      have hsplit : ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g k x =
          (∑ k ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => k ≤ N), g k x) +
          (∑ k ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => N < k), g k x) := by
        have hnot : (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => ¬ k ≤ N) =
            (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => N < k) := by
          ext k; simp only [Finset.mem_filter, not_le]
        rw [← hnot]
        exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hnorm : ‖fM x‖ ≤
          (∑ k ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => k ≤ N), ‖g k x‖) +
          (∑ k ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => N < k), ‖g k x‖) := by
        dsimp only [fM]; rw [← htel_eq M x, hsplit]
        exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
      linarith [htail N x]
    have h12_real : ‖fM x‖ ^ 12 ≤
        ((2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * 2 ^ 8 * B ^ 4) *
          ((r N)⁻¹ * (∑ k ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => k ≤ N), ‖g k x‖) ^ 8) := by
      have hp4 : ‖fM x‖ ^ 4 ≤ (2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * B ^ 4 * (r N)⁻¹ := by
        have h1 := pow_le_pow_left₀ hfx_pos.le hfx_le 4
        have hr4 : ((r N) ^ (-(1 / 4 : ℝ))) ^ 4 = (r N)⁻¹ := by
          rw [← rpow_natCast _ 4, ← rpow_mul (hr_pos N).le, show -(1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -1 by norm_num, rpow_neg_one]
        calc ‖fM x‖ ^ 4 ≤ (2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ) * (r N) ^ (-(1 / 4 : ℝ)) * B) ^ 4 := h1
          _ = (2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * B ^ 4 * ((r N) ^ (-(1 / 4 : ℝ))) ^ 4 := by ring
          _ = (2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * B ^ 4 * (r N)⁻¹ := by rw [hr4]
      have hp8 : ‖fM x‖ ^ 8 ≤ 2 ^ 8 * (∑ k ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => k ≤ N), ‖g k x‖) ^ 8 := by
        have h1 := pow_le_pow_left₀ hfx_pos.le (show ‖fM x‖ ≤ 2 * ∑ k ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => k ≤ N), ‖g k x‖ by linarith) 8
        rwa [mul_pow] at h1
      calc ‖fM x‖ ^ 12 = ‖fM x‖ ^ 4 * ‖fM x‖ ^ 8 := by ring
        _ ≤ ((2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * B ^ 4 * (r N)⁻¹) *
            (2 ^ 8 * (∑ k ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => k ≤ N), ‖g k x‖) ^ 8) :=
            mul_le_mul hp4 hp8 (by positivity) (by positivity)
        _ = ((2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * 2 ^ 8 * B ^ 4) *
            ((r N)⁻¹ * (∑ k ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => k ≤ N), ‖g k x‖) ^ 8) := by ring
    refine (ENNReal.ofReal_le_ofReal h12_real).trans ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * 2 ^ 8 * B ^ 4),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (r N)⁻¹),
      ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ => norm_nonneg _) 8,
      ← ENNReal.rpow_natCast, Nat.cast_ofNat,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    exact mul_le_mul' le_rfl (ENNReal.le_tsum N)
  exact hpt12 x

set_option maxHeartbeats 800000 in
lemma besov_B8_L12_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : SchwartzMap R3 ℂ),
      ∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 12) ≤
        ENNReal.ofReal C *
          (∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
            (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)) ^ (3 / 2 : ℝ) := by
  obtain ⟨c_inf, c_8, hcinf_pos, hc8_pos, hdecomp⟩ := besov_dyadic_decomp_aux
  obtain ⟨q4, hq4_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := ⟨_, rfl⟩
  have hq4_lt1 : q4 < 1 := by rw [hq4_def]; exact rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hq4_pos : 0 < q4 := by rw [hq4_def]; exact rpow_pos_of_pos (by norm_num) _
  obtain ⟨c_tail, hctail_def⟩ : ∃ x : ℝ, x = c_inf * q4 / (1 - q4) := ⟨_, rfl⟩
  have hctail_pos : 0 < c_tail := by rw [hctail_def]; exact div_pos (mul_pos hcinf_pos hq4_pos) (by linarith)
  obtain ⟨q8, hq8_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (-(1 / 8 : ℝ)) := ⟨_, rfl⟩
  have hq8_lt1 : q8 < 1 := by rw [hq8_def]; exact rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hq8_pos : 0 < q8 := by rw [hq8_def]; exact rpow_pos_of_pos (by norm_num) _
  obtain ⟨c_low, hclow_def⟩ : ∃ x : ℝ, x = (1 - q8)⁻¹ := ⟨_, rfl⟩
  have hclow_pos : 0 < c_low := by rw [hclow_def]; exact inv_pos.mpr (by linarith)
  obtain ⟨C_final, hCfin_def⟩ : ∃ x : ℝ, x = (2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * 2 ^ 8 * c_8 ^ 8 * c_low ^ 8 * 4 := ⟨_, rfl⟩
  have hCfin_pos : 0 < C_final := by rw [hCfin_def]; positivity
  refine ⟨C_final, hCfin_pos, fun f => ?_⟩
  let B8f : ℝ≥0∞ := ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
    (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)
  rcases eq_or_ne B8f ⊤ with htop | hB_fin
  · change _ ≤ ENNReal.ofReal C_final * B8f ^ (3 / 2 : ℝ)
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  obtain ⟨D, g, β, hD_cont, hg_cont, hg_Linf, hg_L8, hβ_le_B8, hβ_sum, htel_eq, htel_lim⟩ := hdecomp f
  let r : ℤ → ℝ := fun k => (2 : ℝ) ^ k
  have hr_pos : ∀ k : ℤ, 0 < r k := fun k => zpow_pos (by norm_num) k
  -- Handle B8f = 0 vs 0 < B8f < ⊤
  rcases eq_or_ne B8f 0 with hB0 | hB_pos
  · have hβ0 : ∀ k : ℤ, β k = 0 := fun k => by
      have hle := (le_trans (ENNReal.le_tsum k) hβ_sum)
      change _ ≤ ENNReal.ofReal 4 * B8f at hle
      rw [hB0, mul_zero] at hle
      exact (ENNReal.rpow_eq_zero_iff.mp (le_antisymm hle zero_le)).elim (fun h => h.1) (fun h => by norm_num at h)
    have hg0 : ∀ (k : ℤ) (x : R3), g k x = 0 := fun k x => by
      have h := hg_Linf k x; rw [hβ0 k, mul_zero] at h
      have h0 : ENNReal.ofReal ‖g k x‖ = 0 := le_antisymm h zero_le
      exact norm_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp h0) (norm_nonneg _))
    have hf0 : ∀ x : R3, f x = 0 := fun x => by
      have hlim := htel_lim x
      have h0 : ∀ M : ℕ, D (-(M : ℤ)) x - D (M : ℤ) x = 0 := fun M => by
        rw [← htel_eq M x]; exact Finset.sum_eq_zero fun k _ => hg0 k x
      simp_rw [h0] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    simp [hf0]
  -- Step 7: Main case 0 < B8f < ⊤
  obtain ⟨B, hB_def⟩ : ∃ x : ℝ, x = (B8f ^ (1 / 8 : ℝ)).toReal := ⟨_, rfl⟩
  have hB_rpow_ne0 : B8f ^ (1 / 8 : ℝ) ≠ 0 := fun h => hB_pos
    ((ENNReal.rpow_eq_zero_iff.mp h).elim (fun h1 => h1.1) (fun h1 => by norm_num at h1))
  have hB_rpow_top : B8f ^ (1 / 8 : ℝ) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB_fin).ne
  have hB_gt0 : 0 < B := by rw [hB_def]; exact ENNReal.toReal_pos hB_rpow_ne0 hB_rpow_top
  have hB_ofR : ENNReal.ofReal B = B8f ^ (1 / 8 : ℝ) := by rw [hB_def]; exact ENNReal.ofReal_toReal hB_rpow_top
  have hβ_le_B : ∀ k : ℤ, β k ≤ ENNReal.ofReal B := fun k => by
    rw [hB_ofR]; exact hβ_le_B8 k
  -- Uniform bound for each finite cutoff M: ∫ ‖f_M‖^12 ≤ C_final * B^12
  have hM_bound : ∀ M : ℕ, ∫⁻ x : R3, ENNReal.ofReal (‖D (-(M : ℤ)) x - D (M : ℤ) x‖ ^ 12) ≤
      ENNReal.ofReal C_final * B8f ^ (3 / 2 : ℝ) := by
    intro M
    let fM : R3 → ℂ := fun x => D (-(M : ℤ)) x - D (M : ℤ) x
    have hpt12 : ∀ x : R3, ENNReal.ofReal (‖fM x‖ ^ 12) ≤
        ENNReal.ofReal ((2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * 2 ^ 8 * B ^ 4) *
          ∑' N : ℤ, ENNReal.ofReal ((r N)⁻¹) *
            (∑ k ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => k ≤ N), ENNReal.ofReal ‖g k x‖) ^ (8 : ℝ) :=
      fun x => besov_L12_pt12_aux hcinf_pos hq4_def hq4_pos hq4_lt1 hctail_def hctail_pos hB_gt0 hg_Linf hβ_le_B htel_eq M x
    -- Integrate over x via Tonelli + L^8 triangle inequality + geometric-weight Jensen
    refine (lintegral_mono hpt12).trans ?_
    have hmN : ∀ N : ℤ, Measurable (fun x : R3 => ENNReal.ofReal (r N)⁻¹ *
        (∑ k ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => k ≤ N), ENNReal.ofReal ‖g k x‖) ^ (8 : ℝ)) := fun N =>
      measurable_const.mul ((Finset.measurable_sum _ fun k _ => (hg_cont k).norm.measurable.ennreal_ofReal).pow_const 8)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum (fun N => (hmN N).aemeasurable)]
    -- Bound each N term using L^8 triangle inequality + geometric-weight Jensen
    let w : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal ((1 - q8) * q8 ^ j)
    have hw_sum : ∑' j : ℕ, w j = 1 := by
      dsimp only [w]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_of_lt_one hq8_pos.le hq8_lt1).mul_left _),
        tsum_mul_left, tsum_geometric_of_lt_one hq8_pos.le hq8_lt1,
        mul_inv_cancel₀ (by linarith : 1 - q8 ≠ 0), ENNReal.ofReal_one]
    have hN_term : ∀ N : ℤ,
        ∫⁻ x : R3, ENNReal.ofReal (r N)⁻¹ *
          (∑ k ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => k ≤ N), ENNReal.ofReal ‖g k x‖) ^ (8 : ℝ) ≤
        ENNReal.ofReal (c_8 ^ 8 * c_low ^ 8) * ∑' j : ℕ, w j * (β (N - (j : ℤ))) ^ (8 : ℝ) := by
      intro N
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      let SN := (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (fun k => k ≤ N)
      have htri := lintegral_finset_sum_rpow8_le SN (F := fun k x => ENNReal.ofReal ‖g k x‖)
        (fun k _ => (hg_cont k).norm.measurable.ennreal_ofReal)
      have htri8 := ENNReal.rpow_le_rpow htri (by norm_num : (0 : ℝ) ≤ 8)
      rw [← ENNReal.rpow_mul, show (1 / 8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one] at htri8
      have hsum_le : ∑ k ∈ SN, (∫⁻ x : R3, (ENNReal.ofReal ‖g k x‖) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤
          ENNReal.ofReal (c_8 * c_low * (r N) ^ (1 / 8 : ℝ)) * ∑' j : ℕ, w j * β (N - (j : ℤ)) := by
        have hterm : ∀ k ∈ SN, (∫⁻ x : R3, (ENNReal.ofReal ‖g k x‖) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤
            ENNReal.ofReal (c_8 * c_low * (r N) ^ (1 / 8 : ℝ)) * (w (Int.toNat (N - k)) * β (N - ((Int.toNat (N - k) : ℕ) : ℤ))) := by
          intro k hk
          have hkN : k ≤ N := (Finset.mem_filter.mp hk).2
          have hrew : (∫⁻ x : R3, (ENNReal.ofReal ‖g k x‖) ^ (8 : ℝ)) = ∫⁻ x : R3, ENNReal.ofReal (‖g k x‖ ^ 8) :=
            lintegral_congr fun x => by rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_ofNat]
          rw [hrew]
          refine (hg_L8 k).trans (le_of_eq ?_)
          have hNk : N - ((Int.toNat (N - k) : ℕ) : ℤ) = k := by omega
          rw [hNk, ← mul_assoc]; congr 1
          dsimp only [w]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hr_eq : (r k) ^ (1 / 8 : ℝ) = (r N) ^ (1 / 8 : ℝ) * q8 ^ (Int.toNat (N - k)) := by
            dsimp only [r]; rw [hq8_def]
            have hk_eq : (k : ℝ) = (N : ℝ) - ((Int.toNat (N - k) : ℕ) : ℝ) := by
              exact_mod_cast (show k = N - ((Int.toNat (N - k) : ℕ) : ℤ) by omega)
            rw [← rpow_intCast (2 : ℝ) k, ← rpow_intCast (2 : ℝ) N, ← rpow_mul (by norm_num),
              ← rpow_mul (by norm_num), ← rpow_natCast ((2 : ℝ) ^ (-(1 / 8 : ℝ))),
              ← rpow_mul (by norm_num), ← rpow_add (by norm_num)]
            congr 1; rw [hk_eq]; ring
          rw [hr_eq]
          have hc1 : c_low * (1 - q8) = 1 := by rw [hclow_def]; exact inv_mul_cancel₀ (by linarith)
          calc c_8 * (r N ^ (1 / 8 : ℝ) * q8 ^ Int.toNat (N - k))
              = c_8 * (c_low * (1 - q8)) * r N ^ (1 / 8 : ℝ) * q8 ^ Int.toNat (N - k) := by rw [hc1, mul_one]; ring
            _ = c_8 * c_low * r N ^ (1 / 8 : ℝ) * ((1 - q8) * q8 ^ Int.toNat (N - k)) := by ring
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul' le_rfl ?_
        have hinj : ∀ k₁ ∈ SN, ∀ k₂ ∈ SN, Int.toNat (N - k₁) = Int.toNat (N - k₂) → k₁ = k₂ := by
          intro k₁ h1 k₂ h2 heq
          have h1' : k₁ ≤ N := (Finset.mem_filter.mp h1).2
          have h2' : k₂ ≤ N := (Finset.mem_filter.mp h2).2
          omega
        have himg : ∑ k ∈ SN, w (Int.toNat (N - k)) * β (N - ((Int.toNat (N - k) : ℕ) : ℤ)) =
            ∑ j ∈ SN.image (fun k => Int.toNat (N - k)), w j * β (N - (j : ℤ)) :=
          (Finset.sum_image (f := fun j : ℕ => w j * β (N - (j : ℤ))) hinj).symm
        rw [himg]
        exact ENNReal.sum_le_tsum _
      have h8 : ∫⁻ x : R3, (∑ k ∈ SN, ENNReal.ofReal ‖g k x‖) ^ (8 : ℝ) ≤
          ENNReal.ofReal ((c_8 * c_low * (r N) ^ (1 / 8 : ℝ)) ^ 8) * ∑' j : ℕ, w j * (β (N - (j : ℤ))) ^ (8 : ℝ) := by
        refine (htri8.trans (ENNReal.rpow_le_rpow hsum_le (by norm_num))).trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_ofNat]
        exact mul_le_mul' le_rfl (tsum_jensen_rpow8 hw_sum)
      refine (mul_le_mul' le_rfl h8).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_rfl
      have hr8 : ((r N) ^ (1 / 8 : ℝ)) ^ 8 = r N := by
        rw [← rpow_natCast _ 8, ← rpow_mul (hr_pos N).le, show (1 / 8 : ℝ) * ((8 : ℕ) : ℝ) = 1 by norm_num, rpow_one]
      calc (r N)⁻¹ * (c_8 * c_low * r N ^ (1 / 8 : ℝ)) ^ 8
          = (r N)⁻¹ * (c_8 ^ 8 * c_low ^ 8 * ((r N) ^ (1 / 8 : ℝ)) ^ 8) := by ring
        _ = (r N)⁻¹ * (c_8 ^ 8 * c_low ^ 8 * r N) := by rw [hr8]
        _ = c_8 ^ 8 * c_low ^ 8 := by field_simp [(hr_pos N).ne']
    refine (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hN_term)).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    have hshift : ∀ j : ℕ, ∑' N : ℤ, w j * (β (N - (j : ℤ))) ^ (8 : ℝ) = w j * ∑' k : ℤ, (β k) ^ (8 : ℝ) := fun j => by
      rw [ENNReal.tsum_mul_left]
      congr 1
      exact (Equiv.subRight (j : ℤ)).tsum_eq (fun k => (β k) ^ (8 : ℝ))
    simp_rw [hshift]
    rw [ENNReal.tsum_mul_right, hw_sum, one_mul]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hβ_sum)).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have hB4 : ENNReal.ofReal (((2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * 2 ^ 8 * B ^ 4) * (c_8 ^ 8 * c_low ^ 8) * 4) * B8f =
        ENNReal.ofReal C_final * B8f ^ (3 / 2 : ℝ) := by
      rw [show ((2 * c_tail * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * 2 ^ 8 * B ^ 4) * (c_8 ^ 8 * c_low ^ 8) * 4 =
          C_final * B ^ 4 by rw [hCfin_def]; ring,
        ENNReal.ofReal_mul (by positivity), mul_assoc]
      congr 1
      have hB4_eq : ENNReal.ofReal (B ^ 4) = B8f ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_pow hB_gt0.le 4, ← ENNReal.rpow_natCast, Nat.cast_ofNat,
          hB_ofR, ← ENNReal.rpow_mul]; norm_num
      rw [hB4_eq]
      calc B8f ^ (1 / 2 : ℝ) * B8f = B8f ^ (1 / 2 : ℝ) * B8f ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        _ = B8f ^ ((1 / 2 : ℝ) + 1) := (ENNReal.rpow_add_of_nonneg (x := B8f) (1 / 2 : ℝ) 1 (by norm_num) zero_le_one).symm
        _ = B8f ^ (3 / 2 : ℝ) := by norm_num
    exact le_of_eq hB4
  -- Step 8: Pass M → ∞ via Fatou's lemma!
  have hlim_pt : ∀ x : R3,
      ENNReal.ofReal (‖f x‖ ^ 12) =
        liminf (fun M : ℕ => ENNReal.ofReal (‖D (-(M : ℤ)) x - D (M : ℤ) x‖ ^ 12)) atTop := fun x => by
    have hcont : Tendsto (fun M : ℕ => ENNReal.ofReal (‖D (-(M : ℤ)) x - D (M : ℤ) x‖ ^ 12)) atTop
        (nhds (ENNReal.ofReal (‖f x‖ ^ 12))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((htel_lim x).norm).pow 12)
    exact hcont.liminf_eq.symm
  calc ∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 12)
      = ∫⁻ x : R3, liminf (fun M : ℕ => ENNReal.ofReal (‖D (-(M : ℤ)) x - D (M : ℤ) x‖ ^ 12)) atTop :=
        lintegral_congr hlim_pt
    _ ≤ liminf (fun M : ℕ => ∫⁻ x : R3, ENNReal.ofReal (‖D (-(M : ℤ)) x - D (M : ℤ) x‖ ^ 12)) atTop :=
        lintegral_liminf_le fun M =>
          (((hD_cont (-(M : ℤ))).sub (hD_cont (M : ℤ))).norm.pow 12).measurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal C_final * B8f ^ (3 / 2 : ℝ) :=
        liminf_le_of_le ⟨0, eventually_map.mpr (Eventually.of_forall fun _ => zero_le)⟩
          (fun b hb => by obtain ⟨M, hM⟩ := hb.exists; exact le_trans hM (hM_bound M))


end BesovHLSLib


section Solution

open MeasureTheory Set Filter Real Complex Function EuclideanSpace
open scoped ENNReal

private lemma integrable_fderiv_single_sq (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) (k : Fin 3) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 3) => ‖fderiv ℝ (f : EuclideanSpace ℝ (Fin 3) → ℂ) y (single k 1)‖ ^ 2) volume := by
  let g : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ :=
    SchwartzMap.evalCLM ℂ (EuclideanSpace ℝ (Fin 3)) ℂ (single k (1 : ℝ)) (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 3)) ℂ f)
  have hg_eq : ∀ y, (g : EuclideanSpace ℝ (Fin 3) → ℂ) y = fderiv ℝ (f : EuclideanSpace ℝ (Fin 3) → ℂ) y (single k 1) :=
    fun _ => rfl
  have hmem : MemLp (g : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume := g.memLp 2 volume
  exact hmem.norm.integrable_sq.congr (Eventually.of_forall fun y => by simp [hg_eq])

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R4_H2_R1.H3 := by
  obtain ⟨C1, hC1, hsob⟩ := BesovHLSLib.sobolev_3d_L6_schwartz
  obtain ⟨C2, hC2, hB12⟩ := BesovHLSLib.besov_B8_L12_bound
  obtain ⟨C3, hC3, hpoinc⟩ := BesovHLSLib.poincare_besov_W1_12_5
  set C : ℝ := max C1 (max C2 C3)
  have hC1_le : C1 ≤ C := le_max_left _ _
  have hC2_le : C2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC3_le : C3 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le hC1 hC1_le
  refine ⟨C, hC_pos, ?_, ?_, ?_⟩
  · intro f
    refine (hsob f).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hC1_le) (ENNReal.rpow_le_rpow (le_of_eq ?_) (by norm_num)))
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => integral_nonneg fun _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_fderiv_single_sq f k) (Eventually.of_forall fun _ => sq_nonneg _)).symm
  · intro f
    exact (hB12 f).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hC2_le) le_rfl)
  · intro f G hf hG hftc
    have hftc_ioo : ∀ᵐ h : EuclideanSpace ℝ (Fin 3) ∂volume, ∀ᵐ y : EuclideanSpace ℝ (Fin 3) ∂volume,
        ENNReal.ofReal ‖f (y + h) - f y‖ ≤ ENNReal.ofReal ‖h‖ * ∫⁻ θ in Ioo (0 : ℝ) 1, G (y + θ • h) :=
      Eventually.of_forall fun h => (hftc h).mono fun y hy => by
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hm_set : MeasurableSet {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
        ENNReal.ofReal ‖f (p.2 + p.1) - f p.2‖ ≤ ENNReal.ofReal ‖p.1‖ * ∫⁻ θ in Ioo (0 : ℝ) 1, G (p.2 + θ • p.1)} := by
      have hmL : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
          ENNReal.ofReal ‖f (p.2 + p.1) - f p.2‖) :=
        ((hf.comp (measurable_snd.add measurable_fst)).sub (hf.comp measurable_snd)).norm.ennreal_ofReal
      have hmK : Measurable (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ =>
          G (q.1.2 + q.2 • q.1.1)) :=
        hG.comp ((measurable_snd.comp measurable_fst).add (measurable_snd.smul (measurable_fst.comp measurable_fst)))
      have hmR : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
          ENNReal.ofReal ‖p.1‖ * ∫⁻ θ in Ioo (0 : ℝ) 1, G (p.2 + θ • p.1)) :=
        continuous_fst.norm.measurable.ennreal_ofReal.mul (hmK.lintegral_prod_right' (ν := volume.restrict (Ioo (0 : ℝ) 1)))
      exact measurableSet_le hmL hmR
    have hcomm : ∀ᵐ y : EuclideanSpace ℝ (Fin 3) ∂volume, ∀ᵐ z : EuclideanSpace ℝ (Fin 3) ∂volume,
        ENNReal.ofReal ‖f (y + z) - f y‖ ≤ ENNReal.ofReal ‖z‖ * ∫⁻ θ in Ioo (0 : ℝ) 1, G (y + θ • z) :=
      Measure.ae_ae_comm (μ := volume) (ν := volume) hm_set |>.mp hftc_ioo
    exact (hpoinc f G hf hG hcomm).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hC3_le) le_rfl)

end Solution
