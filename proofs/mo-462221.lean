import OMAStatements.S_mo_462221

open OMA.S_mo_462221
open MeasureTheory Real Filter Topology

namespace OMA.P_mo_462221

private lemma exp_le_quad_plus_cube (t : ℝ) :
    exp t ≤ 1 + t + t ^ 2 / 2 + |t| ^ 3 * exp |t| := by
  by_cases ht : |t| ≤ 1
  · have hb := Real.exp_bound ht (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      pow_zero, pow_one, div_one] at hb
    have hcoeff : ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * 3)) ≤ 1 := by
      norm_num [Nat.factorial]
    have h1 : exp t - (1 + t + t ^ 2 / 2) ≤ |t| ^ 3 := by
      calc exp t - (1 + t + t ^ 2 / 2)
          ≤ |exp t - (1 + t + t ^ 2 / 2)| := le_abs_self _
        _ ≤ |t| ^ 3 * ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * 3)) := hb
        _ ≤ |t| ^ 3 * 1 := by gcongr
        _ = |t| ^ 3 := mul_one _
    have h2 : |t| ^ 3 ≤ |t| ^ 3 * exp |t| :=
      le_mul_of_one_le_right (by positivity) (one_le_exp (abs_nonneg t))
    linarith
  · push_neg at ht
    have h1 : 1 ≤ |t| ^ 3 := one_le_pow₀ ht.le
    have h2 : exp t ≤ |t| ^ 3 * exp |t| :=
      (exp_le_exp.mpr (le_abs_self t)).trans (le_mul_of_one_le_left (exp_pos _).le h1)
    have h3 : 0 ≤ 1 + t + t ^ 2 / 2 := by nlinarith [sq_nonneg (t + 1)]
    linarith

private lemma cube_mul_exp_half_le (w : ℝ) (hw : 0 ≤ w) :
    w ^ 3 * exp (w / 2) ≤ 48 * exp w := by
  have h := Real.pow_div_factorial_le_exp (w / 2) (by positivity) 3
  have h' : w ^ 3 ≤ 48 * exp (w / 2) := by
    norm_num [Nat.factorial] at h
    linarith
  calc w ^ 3 * exp (w / 2)
      ≤ (48 * exp (w / 2)) * exp (w / 2) := by gcongr
    _ = 48 * (exp (w / 2) * exp (w / 2)) := by ring
    _ = 48 * exp (w / 2 + w / 2) := by rw [← Real.exp_add]
    _ = 48 * exp w := by ring_nf

end OMA.P_mo_462221

theorem OMA.solution : type_of% @OMA.S_mo_462221.main := by
  intro M E _ μ _ _ _ _ U k l L hk hl gap hi hz hs hp he S v hv hn F hF hFv
  have hL : 0 < L := by nlinarith
  have hlk : 0 < l / k := div_pos hl hk
  have hF0 : F 0 = 0 := by
    simp [F, meanEnergy]
  have hcontF : Continuous F := hF.continuous
  have hphi_cont : Continuous (fun x : E => l / k * log (∫ p, exp (k * U x p) ∂μ)) := by
    have h_eq : (fun x : E => l / k * log (∫ p, exp (k * U x p) ∂μ)) =
        fun x => ‖x‖ ^ 2 / 2 - F x := by
      ext x; simp [F, meanEnergy]
    rw [h_eq]
    exact ((continuous_norm.pow 2).div_const 2).sub hcontF
  have hphi0 : l / k * log (∫ p, exp (k * U 0 p) ∂μ) = 0 := by simp
  have hmem : ∀ᶠ x in 𝓝 (0 : E), l / k * log (∫ p, exp (k * U x p) ∂μ) < l / k := by
    have ht := hphi_cont.continuousAt (x := (0 : E))
    rw [ContinuousAt, hphi0] at ht
    exact ht.eventually (gt_mem_nhds hlk)
  rcases Metric.eventually_nhds_iff.mp hmem with ⟨δ₀, hδ₀_pos, hδ₀⟩
  let δ := δ₀ / 2
  have hδ_pos : 0 < δ := by positivity
  have hint_bound : ∀ y : E, ‖y‖ = δ → ∫ p, exp (k * U y p) ∂μ ≤ exp 1 := by
    intro y hy
    have hy_lt : dist y 0 < δ₀ := by
      rw [dist_zero_right, hy]
      dsimp only [δ]
      linarith
    have hle : l / k * log (∫ p, exp (k * U y p) ∂μ) ≤ l / k := (hδ₀ hy_lt).le
    have hlog : log (∫ p, exp (k * U y p) ∂μ) ≤ 1 := by
      nlinarith
    have hpos : 0 < ∫ p, exp (k * U y p) ∂μ := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun p => (exp_pos _).le) (he y)]
      have : Function.support (fun p => exp (k * U y p)) = Set.univ := by
        ext p; simp [(exp_pos _).ne']
      rw [this, measure_univ]
      exact one_pos
    calc ∫ p, exp (k * U y p) ∂μ
        = exp (log (∫ p, exp (k * U y p) ∂μ)) := (exp_log hpos).symm
      _ ≤ exp 1 := exp_le_exp.mpr hlog
  have h_abs_int : ∀ y : E, Integrable (fun p => exp (k * |U y p|)) μ := by
    intro y
    refine Integrable.mono' ((he y).add (he (-y))) ?_ ?_
    · exact Real.continuous_exp.comp_aestronglyMeasurable
        ((hi y).aestronglyMeasurable.norm.const_mul k)
    · filter_upwards with p
      rw [Real.norm_of_nonneg (exp_pos _).le]
      simp only [Pi.add_apply, map_neg, Pi.neg_apply, mul_neg]
      rcases le_total 0 (U y p) with h | h
      · rw [abs_of_nonneg h]
        linarith [exp_pos (-(k * U y p))]
      · rw [abs_of_nonpos h, mul_neg]
        linarith [exp_pos (k * U y p)]
  have h_abs_bound : ∀ y : E, ‖y‖ = δ → ∫ p, exp (k * |U y p|) ∂μ ≤ 2 * exp 1 := by
    intro y hy
    have h1 : ∀ p, exp (k * |U y p|) ≤ exp (k * U y p) + exp (k * U (-y) p) := by
      intro p
      simp only [map_neg, Pi.neg_apply, mul_neg]
      rcases le_total 0 (U y p) with h | h
      · rw [abs_of_nonneg h]
        linarith [exp_pos (-(k * U y p))]
      · rw [abs_of_nonpos h, mul_neg]
        linarith [exp_pos (k * U y p)]
    calc ∫ p, exp (k * |U y p|) ∂μ
        ≤ ∫ p, (exp (k * U y p) + exp (k * U (-y) p)) ∂μ :=
          integral_mono (h_abs_int y) ((he y).add (he (-y))) h1
      _ = (∫ p, exp (k * U y p) ∂μ) + (∫ p, exp (k * U (-y) p) ∂μ) :=
          integral_add (he y) (he (-y))
      _ ≤ exp 1 + exp 1 := add_le_add (hint_bound y hy) (hint_bound (-y) (by simpa using hy))
      _ = 2 * exp 1 := by ring
  let C₁ : ℝ := 96 * l * exp 1 / (k * δ ^ 3)
  let c : ℝ := (1 - k * l / L) / 2
  have hC₁_pos : 0 < C₁ := by positivity
  have hc_pos : 0 < c := by
    have : k * l / L < 1 := (div_lt_one hL).mpr gap
    dsimp only [c]
    linarith
  let r : ℝ := min (1 / 2) (min (δ / 2) (c / (2 * C₁)))
  have hr_pos : 0 < r := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_δ : r ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_C : r ≤ c / (2 * C₁) := (min_le_right _ _).trans (min_le_right _ _)
  let a : ℝ := r ^ 2 * (c / 2)
  have ha_pos : 0 < a := by positivity
  have h_sphere : ∀ x : E, ‖x‖ = r → a ≤ F x := by
    intro x hx
    let y : E := (δ / r) • x
    have hy_norm : ‖y‖ = δ := by
      simp [y, norm_smul, Real.norm_of_nonneg (div_pos hδ_pos hr_pos).le, hx,
        div_mul_cancel₀ _ hr_pos.ne']
    have hUxy : ∀ p, U x p = (r / δ) * U y p := by
      intro p
      have : x = (r / δ) • y := by
        simp only [y, smul_smul]
        rw [show r / δ * (δ / r) = 1 by field_simp [hr_pos.ne', hδ_pos.ne'], one_smul]
      rw [this, map_smul, Pi.smul_apply, smul_eq_mul]
    have hpt : ∀ p, exp (k * U x p) ≤
        1 + k * U x p + (k ^ 2 / 2) * U x p ^ 2 + 48 * (r / δ) ^ 3 * exp (k * |U y p|) := by
      intro p
      have h1 := OMA.P_mo_462221.exp_le_quad_plus_cube (k * U x p)
      have habs : |k * U x p| = (r / δ) * (k * |U y p|) := by
        rw [hUxy p, abs_mul, abs_of_pos hk, abs_mul, abs_of_pos (div_pos hr_pos hδ_pos)]
        ring
      have hrδ_le : r / δ ≤ 1 / 2 := by
        rw [div_le_iff₀ hδ_pos]; linarith
      have hw_nn : 0 ≤ k * |U y p| := by positivity
      have htail : |k * U x p| ^ 3 * exp |k * U x p| ≤
          48 * (r / δ) ^ 3 * exp (k * |U y p|) := by
        rw [habs]
        calc ((r / δ) * (k * |U y p|)) ^ 3 * exp ((r / δ) * (k * |U y p|))
            = (r / δ) ^ 3 * ((k * |U y p|) ^ 3 * exp ((r / δ) * (k * |U y p|))) := by ring
          _ ≤ (r / δ) ^ 3 * ((k * |U y p|) ^ 3 * exp ((k * |U y p|) / 2)) := by
              gcongr
              nlinarith
          _ ≤ (r / δ) ^ 3 * (48 * exp (k * |U y p|)) :=
              mul_le_mul_of_nonneg_left
                (OMA.P_mo_462221.cube_mul_exp_half_le (k * |U y p|) hw_nn) (by positivity)
          _ = 48 * (r / δ) ^ 3 * exp (k * |U y p|) := by ring
      calc exp (k * U x p)
          ≤ 1 + k * U x p + (k * U x p) ^ 2 / 2 + |k * U x p| ^ 3 * exp |k * U x p| := h1
        _ ≤ 1 + k * U x p + (k * U x p) ^ 2 / 2 + 48 * (r / δ) ^ 3 * exp (k * |U y p|) := by
            linarith
        _ = 1 + k * U x p + (k ^ 2 / 2) * U x p ^ 2 + 48 * (r / δ) ^ 3 * exp (k * |U y p|) := by
            ring
    have h_rhs_int : Integrable (fun p =>
        1 + k * U x p + (k ^ 2 / 2) * U x p ^ 2 + 48 * (r / δ) ^ 3 * exp (k * |U y p|)) μ :=
      (((integrable_const (1 : ℝ)).add ((hi x).const_mul k)).add
        ((hs x).const_mul (k ^ 2 / 2))).add ((h_abs_int y).const_mul _)
    have hint_le : ∫ p, exp (k * U x p) ∂μ ≤
        1 + k ^ 2 * r ^ 2 / (2 * L) + 96 * exp 1 * (r / δ) ^ 3 := by
      have hm := integral_mono (he x) h_rhs_int hpt
      have hcalc : ∫ p, (1 + k * U x p + (k ^ 2 / 2) * U x p ^ 2 +
          48 * (r / δ) ^ 3 * exp (k * |U y p|)) ∂μ =
          1 + k * (∫ p, U x p ∂μ) + (k ^ 2 / 2) * (∫ p, U x p ^ 2 ∂μ) +
          48 * (r / δ) ^ 3 * (∫ p, exp (k * |U y p|) ∂μ) := by
        have i1 : Integrable (fun _ : M => (1 : ℝ)) μ := integrable_const 1
        have i2 : Integrable (fun p => k * U x p) μ := (hi x).const_mul k
        have i3 : Integrable (fun p => (k ^ 2 / 2) * U x p ^ 2) μ := (hs x).const_mul (k ^ 2 / 2)
        have i4 : Integrable (fun p => 48 * (r / δ) ^ 3 * exp (k * |U y p|)) μ :=
          (h_abs_int y).const_mul _
        have s1 : ∫ p, (1 + k * U x p + (k ^ 2 / 2) * U x p ^ 2 +
            48 * (r / δ) ^ 3 * exp (k * |U y p|)) ∂μ =
            (∫ p, (1 + k * U x p + (k ^ 2 / 2) * U x p ^ 2) ∂μ) +
            (∫ p, 48 * (r / δ) ^ 3 * exp (k * |U y p|) ∂μ) :=
          integral_add ((i1.add i2).add i3) i4
        have s2 : ∫ p, (1 + k * U x p + (k ^ 2 / 2) * U x p ^ 2) ∂μ =
            (∫ p, (1 + k * U x p) ∂μ) + (∫ p, (k ^ 2 / 2) * U x p ^ 2 ∂μ) :=
          integral_add (i1.add i2) i3
        have s3 : ∫ p, (1 + k * U x p) ∂μ =
            (∫ _ : M, (1 : ℝ) ∂μ) + (∫ p, k * U x p ∂μ) :=
          integral_add i1 i2
        rw [s1, s2, s3, integral_const, smul_eq_mul,
            show μ.real Set.univ = 1 by simp [Measure.real], one_mul,
            integral_const_mul, integral_const_mul, integral_const_mul]
      rw [hcalc, hz x, mul_zero, add_zero] at hm
      have hsq : ∫ p, U x p ^ 2 ∂μ ≤ r ^ 2 / L := by
        rw [le_div_iff₀ hL]
        have := hp x
        rw [hx] at this
        linarith
      have habs_le := h_abs_bound y hy_norm
      have hm2 : (k ^ 2 / 2) * (∫ p, U x p ^ 2 ∂μ) ≤ k ^ 2 * r ^ 2 / (2 * L) := by
        calc (k ^ 2 / 2) * (∫ p, U x p ^ 2 ∂μ)
            ≤ (k ^ 2 / 2) * (r ^ 2 / L) := by gcongr
          _ = k ^ 2 * r ^ 2 / (2 * L) := by ring
      have hm3 : 48 * (r / δ) ^ 3 * (∫ p, exp (k * |U y p|) ∂μ) ≤
          96 * exp 1 * (r / δ) ^ 3 := by
        calc 48 * (r / δ) ^ 3 * (∫ p, exp (k * |U y p|) ∂μ)
            ≤ 48 * (r / δ) ^ 3 * (2 * exp 1) := by gcongr
          _ = 96 * exp 1 * (r / δ) ^ 3 := by ring
      linarith
    have hpos : 0 < ∫ p, exp (k * U x p) ∂μ := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun p => (exp_pos _).le) (he x)]
      have : Function.support (fun p => exp (k * U x p)) = Set.univ := by
        ext p; simp [(exp_pos _).ne']
      rw [this, measure_univ]
      exact one_pos
    have hlog_le : log (∫ p, exp (k * U x p) ∂μ) ≤
        k ^ 2 * r ^ 2 / (2 * L) + 96 * exp 1 * (r / δ) ^ 3 := by
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    have hphi_le : l / k * log (∫ p, exp (k * U x p) ∂μ) ≤
        k * l / (2 * L) * r ^ 2 + C₁ * r ^ 3 := by
      calc l / k * log (∫ p, exp (k * U x p) ∂μ)
          ≤ l / k * (k ^ 2 * r ^ 2 / (2 * L) + 96 * exp 1 * (r / δ) ^ 3) := by gcongr
        _ = k * l / (2 * L) * r ^ 2 + C₁ * r ^ 3 := by
            simp only [C₁]; field_simp [hk.ne', hL.ne', hδ_pos.ne']
    have hCr : C₁ * r ≤ c / 2 := by
      have := mul_le_mul_of_nonneg_left hr_C hC₁_pos.le
      calc C₁ * r ≤ C₁ * (c / (2 * C₁)) := this
        _ = c / 2 := by field_simp [hC₁_pos.ne']
    change a ≤ ‖x‖ ^ 2 / 2 - l / k * log (∫ p, exp (k * U x p) ∂μ)
    rw [hx]
    have hdiff : r ^ 2 / 2 - (k * l / (2 * L) * r ^ 2 + C₁ * r ^ 3) =
        r ^ 2 * (c - C₁ * r) := by
      simp only [c]; ring
    have ha_eq : a = r ^ 2 * (c / 2) := rfl
    nlinarith [sq_nonneg r]
  have hr_lt_v : r < ‖v‖ := by linarith
  have hpass_ge : a ≤ passLevel F S v := by
    let B : Set ℝ := {b : ℝ | ∃ γ : Path (0 : E) v, (∀ t, γ t ∈ S) ∧
      b = sSup (Set.range (fun t => F (γ t)))}
    change a ≤ sInf B
    have hB_ne : B.Nonempty := by
      let γ : Path (0 : E) v := {
        toFun := fun t => (t : ℝ) • v
        continuous_toFun := continuous_subtype_val.smul continuous_const
        source' := by simp
        target' := by simp
      }
      refine ⟨sSup (Set.range (fun t => F (γ t))), γ, ?_, rfl⟩
      intro t
      exact S.smul_mem _ hv
    refine le_csInf hB_ne ?_
    rintro b ⟨γ, _, rfl⟩
    have hgn : Continuous (fun t : unitInterval => ‖γ t‖) := γ.continuous.norm
    have h0 : (0 : ℝ) ∈ (fun t : unitInterval => ‖γ t‖) '' Set.univ :=
      ⟨0, Set.mem_univ _, by simp [γ.source]⟩
    have h1 : ‖v‖ ∈ (fun t : unitInterval => ‖γ t‖) '' Set.univ :=
      ⟨1, Set.mem_univ _, by simp [γ.target]⟩
    have hconn : IsPreconnected ((fun t : unitInterval => ‖γ t‖) '' Set.univ) :=
      isPreconnected_univ.image _ hgn.continuousOn
    have hmem_r : r ∈ (fun t : unitInterval => ‖γ t‖) '' Set.univ :=
      hconn.Icc_subset h0 h1 ⟨hr_pos.le, hr_lt_v.le⟩
    rcases hmem_r with ⟨t₀, _, ht₀⟩
    have hbdd : BddAbove (Set.range (fun t : unitInterval => F (γ t))) := by
      have hc : IsCompact (Set.range (fun t : unitInterval => F (γ t))) := by
        rw [← Set.image_univ]
        exact isCompact_univ.image (hcontF.comp γ.continuous)
      exact hc.bddAbove
    exact (h_sphere (γ t₀) ht₀).trans (le_csSup hbdd ⟨t₀, rfl⟩)
  refine ⟨hF0, r, a, hr_pos, ha_pos, h_sphere, hr_lt_v, hFv.le, hpass_ge, ?_⟩
  intro w u hw hFw hdw
  have hFu : F u = passLevel F S v :=
    tendsto_nhds_unique (hcontF.continuousAt.tendsto.comp hw) hFw
  have hdu : fderiv ℝ F u = 0 :=
    tendsto_nhds_unique ((hF.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp hw) hdw
  have hu_ne : u ≠ 0 := by
    intro hu0
    subst hu0
    linarith [hF0, hFu, hpass_ge, ha_pos]
  exact ⟨hu_ne, hFu, hdu⟩
