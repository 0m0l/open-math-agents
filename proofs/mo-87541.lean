import OMAStatements.S_mo_87541

open OMA.S_mo_87541
open MeasureTheory Set Filter
open scoped SchwartzMap FourierTransform Topology ENNReal

namespace OMA.P_mo_87541

noncomputable def lat (a b : ℝ) (n : ℤ) : ℝ := a * (n + b)

lemma lat_inj {a : ℝ} (ha : 0 < a) (b : ℝ) : Function.Injective (lat a b) := by
  intro m n h
  apply Int.cast_injective (α := ℝ)
  have hh : (m : ℝ) + b = (n : ℝ) + b := mul_left_cancel₀ ha.ne' h
  linarith

lemma lat_inter {a : ℝ} (ha : 0 < a) (b R : ℝ) :
    range (lat a b) ∩ Icc (-R) R =
      lat a b '' Icc ⌈-R/a-b⌉ ⌊R/a-b⌋ := by
  ext x
  constructor
  · rintro ⟨⟨n, rfl⟩, hn⟩
    refine ⟨n, ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩, rfl⟩
    · have := hn.1
      dsimp [lat] at this
      rw [sub_le_iff_le_add, div_le_iff₀ ha]
      linarith
    · have := hn.2
      dsimp [lat] at this
      rw [le_sub_iff_add_le, le_div_iff₀ ha]
      linarith
  · rintro ⟨n, hn, rfl⟩
    refine ⟨mem_range_self _, ⟨?_, ?_⟩⟩
    · have := Int.ceil_le.mp hn.1
      rw [sub_le_iff_le_add, div_le_iff₀ ha] at this
      simpa [lat, mul_comm] using this
    · have := Int.le_floor.mp hn.2
      rw [le_sub_iff_add_le, le_div_iff₀ ha] at this
      simpa [lat, mul_comm] using this

lemma lat_finite {a : ℝ} (ha : 0 < a) (b R : ℝ) :
    (range (lat a b) ∩ Icc (-R) R).Finite := by
  rw [lat_inter ha]
  exact (finite_Icc _ _).image _

lemma lat_density {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun R : ℝ => ((range (lat a b) ∩ Icc (-R) R).ncard : ℝ) / (2 * R))
      atTop (𝓝 a⁻¹) := by
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun R : ℝ => a⁻¹ - R⁻¹) (h := fun R : ℝ => a⁻¹ + R⁻¹)
    (by simpa using tendsto_const_nhds.sub hi) (by simpa using tendsto_const_nhds.add hi)
  · filter_upwards [eventually_ge_atTop (max a 1)] with R hR
    have hr : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right a 1).trans hR)
    have hra : a ≤ R := (le_max_left a 1).trans hR
    rw [lat_inter ha, (lat_inj ha b).injOn.ncard_image, ← Finset.coe_Icc, ncard_coe_finset]
    have h := Int.ceil_lt_add_one (-R/a-b)
    rw [neg_div] at h
    have h' := Int.sub_one_lt_floor (R/a-b)
    have hle : ⌈-R/a-b⌉ ≤ ⌊R/a-b⌋ + 1 := by
      have : 1 ≤ R/a := (le_div_iff₀ ha).mpr (by simpa using hra)
      exact_mod_cast (show (⌈-R/a-b⌉ : ℝ) ≤ (⌊R/a-b⌋ : ℝ) + 1 by rw [neg_div]; linarith)
    have hc := Int.card_Icc_of_le _ _ hle
    have hc' : ((Finset.Icc ⌈-R/a-b⌉ ⌊R/a-b⌋).card : ℝ) =
        (⌊R/a-b⌋ : ℝ) + 1 - (⌈-R/a-b⌉ : ℝ) := by exact_mod_cast hc
    rw [hc', le_div_iff₀ (by positivity)]
    rw [show (a⁻¹ - R⁻¹) * (2*R) = 2*(R/a)-2 by field_simp <;> ring, neg_div]
    linarith
  · filter_upwards [eventually_ge_atTop (max a 1)] with R hR
    have hr : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right a 1).trans hR)
    have hra : a ≤ R := (le_max_left a 1).trans hR
    rw [lat_inter ha, (lat_inj ha b).injOn.ncard_image, ← Finset.coe_Icc, ncard_coe_finset]
    have h := Int.ceil_lt_add_one (-R/a-b)
    rw [neg_div] at h
    have h' := Int.sub_one_lt_floor (R/a-b)
    have hle : ⌈-R/a-b⌉ ≤ ⌊R/a-b⌋ + 1 := by
      have : 1 ≤ R/a := (le_div_iff₀ ha).mpr (by simpa using hra)
      exact_mod_cast (show (⌈-R/a-b⌉ : ℝ) ≤ (⌊R/a-b⌋ : ℝ) + 1 by rw [neg_div]; linarith)
    have hc := Int.card_Icc_of_le _ _ hle
    have hc' : ((Finset.Icc ⌈-R/a-b⌉ ⌊R/a-b⌋).card : ℝ) =
        (⌊R/a-b⌋ : ℝ) + 1 - (⌈-R/a-b⌉ : ℝ) := by exact_mod_cast hc
    rw [hc', div_le_iff₀ (by positivity)]
    have h₁ := Int.floor_le (R/a-b)
    have h₂ := Int.le_ceil (-R/a-b)
    rw [show (a⁻¹ + R⁻¹) * (2*R) = 2*(R/a)+2 by field_simp <;> ring, neg_div]
    rw [neg_div] at h₂
    linarith

lemma lat_integrable {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(2 : ℝ)))
      (Measure.sum fun n : ℤ => Measure.dirac (lat a b n)) := by
  have h := (Real.summable_one_div_int_add_rpow (1/2) 2).2 (by norm_num)
  have hs : Summable (fun n : ℤ => ‖(1 + ‖lat a b n‖) ^ (-(2 : ℝ))‖) := by
    apply h.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (by positivity), ← one_div]
    have hn : 0 < |(n : ℝ) + 1/2| := by
      rw [abs_pos]
      intro he
      have : (2*n : ℤ) = -1 := by exact_mod_cast (show 2*(n : ℝ) = -1 by linarith)
      omega
    gcongr
    rw [Real.norm_eq_abs, lat, abs_mul, abs_of_pos (by linarith : 0 < a)]
    have h₂ := abs_add_le ((n : ℝ) + b) (1/2-b)
    rw [show (n : ℝ) + b + (1/2-b) = n+1/2 by ring, abs_of_nonneg (by linarith : 0 ≤ 1/2-b)] at h₂
    nlinarith [abs_nonneg ((n : ℝ) + b)]
  simpa using (integrable_sum_dirac (c := fun _ : ℤ => 1) (by simp) (by simpa using hs))

lemma lat_gap {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 2)
    (f : 𝓢(ℝ, ℂ)) (hf : Function.support (f : ℝ → ℂ) ⊆ Ioo 0 (1/2)) :
    (∑' n : ℤ, (𝓕 f) (lat a b n)) = 0 := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 a⁻¹ (inv_ne_zero ha.ne'))
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
  have hg (x : ℝ) : g x = f (x/a) := by
    change f (a⁻¹ * x) = _
    congr 1
    ring
  have hF (w : ℝ) : (𝓕 g) w = a • (𝓕 f) (a*w) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq]
    rw [← abs_of_pos ha, ← Measure.integral_comp_div]
    apply integral_congr_ae
    filter_upwards with x
    rw [hg]
    congr 2
    rw [abs_of_pos ha]
    field_simp
  have hz (n : ℤ) : g (-n) = 0 := by
    rw [hg]
    by_contra h
    have hm := hf h
    have hp : 0 < -(n : ℝ) := (div_pos_iff_of_pos_right ha).mp hm.1
    have hn : n < 0 := by exact_mod_cast (show (n : ℝ) < 0 by linarith)
    have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have := (div_lt_iff₀ ha).mp hm.2
    linarith
  have h := (𝓕 g).tsum_eq_tsum_fourier b
  have hFF (n : ℤ) : (𝓕 (𝓕 g)) n = g (-n) := by
    have he : 𝓕⁻ (𝓕 g : 𝓢(ℝ, ℂ)) = g := FourierTransform.fourierInv_fourier_eq g
    have hh := congrArg (fun u : 𝓢(ℝ, ℂ) => u (- (n : ℝ))) he
    change (𝓕 (𝓕 g)) (- - (n : ℝ)) = g (- (n : ℝ)) at hh
    simpa only [neg_neg] using hh
  simp_rw [hFF, hz, zero_mul, tsum_zero, hF, add_comm b] at h
  change (∑' n : ℤ, a • (𝓕 f) (lat a b n)) = 0 at h
  rw [tsum_const_smul''] at h
  exact (smul_eq_zero.mp h).resolve_left ha.ne'

end OMA.P_mo_87541

open OMA.P_mo_87541
theorem OMA.solution : type_of% @OMA.S_mo_87541.main := by
  classical
  obtain ⟨a, hai, ha, ha'⟩ := exists_irrational_btwn (show (1 : ℝ) < 2 by norm_num)
  have ha0 : 0 < a := by linarith
  let A := range (lat 1 0)
  let B := range (lat a (1/2))
  have hA (n : ℤ) : lat 1 0 n = n := by simp [lat]
  have hB (n : ℤ) : Irrational (lat a (1/2) n) := by
    have hn : (2*n+1 : ℤ) ≠ 0 := by omega
    have h := (irrational_mul_intCast_iff.mpr ⟨hn, hai⟩)
    have h' := irrational_div_natCast_iff.mpr ⟨show (2 : ℕ) ≠ 0 by decide, h⟩
    convert h' using 1
    push_cast
    simp [lat]
    ring
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro x ⟨m, rfl⟩ ⟨n, hn⟩
    exact (hB n).ne_int m (hn.trans (hA m))
  have hfin (R : ℝ) : (A ∩ Icc (-R) R).Finite ∧ (B ∩ Icc (-R) R).Finite :=
    ⟨lat_finite (by norm_num) 0 R, lat_finite ha0 _ R⟩
  refine ⟨A ∪ B, (infinite_range_of_injective (lat_inj (by norm_num) 0)).mono subset_union_left,
    fun R => ?_, ⟨1 + a⁻¹, by positivity, ?_⟩, ?_, ?_⟩
  · rw [union_inter_distrib_right]
    exact (hfin R).1.union (hfin R).2
  · have h := (lat_density (show (0 : ℝ) < 1 by norm_num) 0).add (lat_density ha0 (1/2))
    apply (show Tendsto _ atTop (𝓝 (1+a⁻¹)) by simpa using h).congr
    intro R
    rw [union_inter_distrib_right, ncard_union_eq (hd.mono inter_subset_left inter_subset_left)
      (hfin R).1 (hfin R).2, Nat.cast_add, add_div]
    simp [A, B, one_div]
  · let s : ℤ → ℝ := fun n => lat a (1/2) n - ⌊lat a (1/2) n⌋
    have hsi : Function.Injective s := by
      intro m n h
      by_contra hmn
      have hi := irrational_mul_intCast_iff.mpr ⟨sub_ne_zero.mpr hmn, hai⟩
      apply hi.ne_int (⌊lat a (1/2) m⌋ - ⌊lat a (1/2) n⌋)
      push_cast
      change a * ((m : ℝ) + 1/2) - ↑⌊lat a (1/2) m⌋ =
        a * ((n : ℝ) + 1/2) - ↑⌊lat a (1/2) n⌋ at h
      nlinarith
    apply (infinite_range_of_injective hsi).mono
    rintro d ⟨n, rfl⟩
    let y := lat a (1/2) n
    have hfy := Int.floor_le y
    have hfy' := Int.lt_floor_add_one y
    have hlt : (⌊y⌋ : ℝ) < y := lt_of_le_of_ne hfy (Ne.symm ((hB n).ne_int _))
    refine ⟨⌊y⌋, Or.inl ⟨⌊y⌋, hA _⟩, y, Or.inr (mem_range_self _), hlt, rfl, ?_⟩
    rw [Set.disjoint_left]
    rintro z (⟨m, rfl⟩ | ⟨m, rfl⟩) hz
    · rw [hA] at hz
      have hm : ⌊y⌋ < m := by exact_mod_cast hz.1
      have hm' : (⌊y⌋ : ℝ) + 1 ≤ m := by exact_mod_cast (show ⌊y⌋+1 ≤ m by omega)
      linarith [hz.2]
    · have hm : m < n := by
        by_contra hn
        have : (n : ℝ) ≤ m := by exact_mod_cast (not_lt.mp hn)
        dsimp [y, lat] at hz
        nlinarith [hz.2]
      have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
      dsimp [y, lat] at hz hfy'
      nlinarith [hz.1]
  · let μ := Measure.sum fun n : ℤ => Measure.dirac (lat 1 0 n)
    let ν := Measure.sum fun n : ℤ => Measure.dirac (lat a (1/2) n)
    let e := (Equiv.sumCongr (Equiv.ofInjective (lat 1 0) (lat_inj (by norm_num) 0))
      (Equiv.ofInjective (lat a (1/2)) (lat_inj ha0 _))).trans (Equiv.Set.union hd).symm
    have he : comb (A ∪ B) = μ + ν := by
      rw [comb, ← Measure.sum_comp_equiv e]
      have heq : ((fun x : ↥(A ∪ B) => Measure.dirac (x : ℝ)) ∘ e) =
          Sum.elim (fun n : ℤ => Measure.dirac (lat 1 0 n)) (fun n : ℤ => Measure.dirac (lat a (1/2) n)) := by
        funext i
        cases i <;> rfl
      rw [heq]
      ext t ht
      simp only [μ, ν, Measure.sum_apply _ ht, Measure.add_apply]
      exact (HasSum.sum ENNReal.summable.hasSum ENNReal.summable.hasSum).tsum_eq
    have hμ := lat_integrable (a := 1) (b := 0) (by norm_num) (by norm_num) (by norm_num)
    have hν := lat_integrable ha.le (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1/2)
    haveI : μ.HasTemperateGrowth := ⟨⟨2, by simpa [μ] using hμ⟩⟩
    haveI : ν.HasTemperateGrowth := ⟨⟨2, by simpa [ν] using hν⟩⟩
    refine ⟨⟨⟨2, ?_⟩⟩, ?_⟩
    · rw [he, integrable_add_measure]
      simpa [μ, ν] using And.intro hμ hν
    · refine ⟨1/2, by norm_num, fun f hf => ?_⟩
      change (∫ x, (𝓕 f) x ∂comb (A ∪ B)) = 0
      rw [he]
      rw [integral_add_measure (𝓕 f).integrable (𝓕 f).integrable]
      have hsum (k l : ℝ) : (∫ x, (𝓕 f) x ∂Measure.sum (fun n : ℤ => Measure.dirac (lat k l n))) =
          ∑' n : ℤ, (𝓕 f) (lat k l n) := by
        simpa using (integral_sum_dirac (f := (𝓕 f : 𝓢(ℝ, ℂ))) (x := lat k l) (c := fun _ => 1) (by simp))
      change (∫ x, (𝓕 f) x ∂Measure.sum (fun n : ℤ => Measure.dirac (lat 1 0 n))) +
        (∫ x, (𝓕 f) x ∂Measure.sum (fun n : ℤ => Measure.dirac (lat a (1/2) n))) = 0
      rw [hsum, hsum, lat_gap (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2) f hf,
        lat_gap ha0 ha'.le f hf, add_zero]
