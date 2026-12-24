import OMAStatements.S_mo_284024

open MeasureTheory Set Filter Topology

namespace OMA_mo284024

private lemma gamma_add_nat_ge (r : ℝ) (hr : 1 ≤ r) (m : ℕ) :
    (m.factorial : ℝ) * Real.Gamma r ≤ Real.Gamma (r + (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrm_pos : 0 < r + (m : ℝ) := by positivity
    have hG_eq : Real.Gamma (r + ((m + 1 : ℕ) : ℝ)) = (r + (m : ℝ)) * Real.Gamma (r + (m : ℝ)) := by
      have : r + ((m + 1 : ℕ) : ℝ) = (r + (m : ℝ)) + 1 := by push_cast; ring
      rw [this, Real.Gamma_add_one hrm_pos.ne']
    rw [hG_eq, Nat.factorial_succ]
    push_cast
    have h1 : (m : ℝ) + 1 ≤ r + (m : ℝ) := by linarith
    have hG_pos : 0 ≤ Real.Gamma (r + (m : ℝ)) := (Real.Gamma_pos_of_pos hrm_pos).le
    have hG_r_pos : 0 ≤ Real.Gamma r := (Real.Gamma_pos_of_pos (by linarith)).le
    calc
      ((m : ℝ) + 1) * (m.factorial : ℝ) * Real.Gamma r
          = ((m : ℝ) + 1) * ((m.factorial : ℝ) * Real.Gamma r) := by ring
      _ ≤ (r + (m : ℝ)) * Real.Gamma (r + (m : ℝ)) :=
          mul_le_mul h1 ih (mul_nonneg (Nat.cast_nonneg _) hG_r_pos) hrm_pos.le

private lemma exists_gamma_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Set.Icc (1 : ℝ) 2, c ≤ Real.Gamma r := by
  have hcont : ContinuousOn Real.Gamma (Set.Icc (1 : ℝ) 2) := by
    intro r hr
    apply (Real.differentiableAt_Gamma ?_).continuousAt.continuousWithinAt
    intro m hm
    have : (1 : ℝ) ≤ -(m : ℝ) := by linarith [hr.1]
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  obtain ⟨r₀, hr₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hcont
  refine ⟨Real.Gamma r₀, Real.Gamma_pos_of_pos (by linarith [hr₀.1]), ?_⟩
  intro r hr
  exact hmin hr

private lemma summable_mittagLeffler (α : ℝ) (hα0 : 0 < α) (β : ℝ) (hβ : 0 < β) (z : ℝ) :
    Summable (fun n : ℕ => z ^ n / Real.Gamma (α * (n : ℝ) + β)) := by
  obtain ⟨c, hc_pos, hc_min⟩ := exists_gamma_lower_bound
  set K : ℕ := ⌈2 / α⌉₊ with hK_def
  have hKα : 2 ≤ (K : ℝ) * α := by
    have := Nat.le_ceil (2 / α)
    rw [div_le_iff₀ hα0] at this
    linarith
  set A : ℝ := 2 * (|z| + 1)
  have hA1 : 1 ≤ A := by
    have : 0 ≤ |z| := abs_nonneg z
    linarith
  set M : ℝ := A ^ K
  have hM_tendsto : Tendsto (fun m : ℕ => M ^ m / (m.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial M).tendsto_atTop_zero
  have hM_ev : ∀ᶠ m : ℕ in atTop, M ^ m / (m.factorial : ℝ) < c :=
    hM_tendsto.eventually (gt_mem_nhds hc_pos)
  rw [Filter.eventually_atTop] at hM_ev
  obtain ⟨m₀, hm₀⟩ := hM_ev
  set N : ℕ := max (2 * K) ⌈((m₀ : ℝ) + 2) / α⌉₊
  apply Summable.of_norm_bounded_eventually (g := fun n : ℕ => (1 / 2 : ℝ) ^ n)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hn_2K : (2 * K : ℝ) ≤ (n : ℝ) := by
    have : 2 * K ≤ n := (le_max_left _ _).trans hn
    exact_mod_cast this
  have hn_m0 : (m₀ : ℝ) + 2 ≤ α * (n : ℝ) := by
    have h1 : ⌈((m₀ : ℝ) + 2) / α⌉₊ ≤ n := (le_max_right _ _).trans hn
    have h2 : ((m₀ : ℝ) + 2) / α ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ hα0] at h2
    linarith
  set x : ℝ := α * (n : ℝ) + β
  have hx_ge : (m₀ : ℝ) + 2 ≤ x := by linarith
  set k : ℕ := ⌊x⌋₊
  have hk_ge : m₀ + 2 ≤ k := Nat.le_floor (by push_cast; linarith)
  have hk_pos : 1 ≤ k := by omega
  set m : ℕ := k - 1
  have hm_ge : m₀ ≤ m := by omega
  have hm_eq : (m : ℝ) = (k : ℝ) - 1 := by
    have : k = m + 1 := by omega
    rw [this]; push_cast; ring
  set r : ℝ := x - (m : ℝ)
  have hx_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hk_le : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hr_mem : r ∈ Set.Icc (1 : ℝ) 2 := by
    constructor <;> linarith
  have hG_lb : M ^ m ≤ Real.Gamma x := by
    have h1 : M ^ m ≤ c * (m.factorial : ℝ) := by
      have hlt := hm₀ m hm_ge
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hlt
      exact hlt.le
    have h2 : c * (m.factorial : ℝ) ≤ (m.factorial : ℝ) * Real.Gamma r := by
      have := hc_min r hr_mem
      nlinarith [Nat.cast_nonneg (α := ℝ) m.factorial]
    have h3 : (m.factorial : ℝ) * Real.Gamma r ≤ Real.Gamma (r + (m : ℝ)) :=
      gamma_add_nat_ge r hr_mem.1 m
    have hrx : r + (m : ℝ) = x := by simp [r]
    rw [hrx] at h3
    linarith
  have hn_le_Km : n ≤ K * m := by
    have hm_gt : x - 2 < (m : ℝ) := by linarith
    have : (n : ℝ) ≤ (K : ℝ) * (m : ℝ) := by
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hstep : (K : ℝ) * (x - 2) ≤ (K : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_gt.le hK_nn
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    exact_mod_cast this
  have hA_le_G : A ^ n ≤ Real.Gamma x := by
    calc
      A ^ n ≤ A ^ (K * m) := pow_le_pow_right₀ hA1 hn_le_Km
      _ = M ^ m := by rw [pow_mul]
      _ ≤ Real.Gamma x := hG_lb
  have hG_pos : 0 < Real.Gamma x := lt_of_lt_of_le (by positivity) hA_le_G
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hG_pos]
  calc
    |z| ^ n / Real.Gamma x ≤ (|z| + 1) ^ n / A ^ n := by
      apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg z) (by linarith) n)
        (by positivity) hA_le_G
    _ = (1 / 2 : ℝ) ^ n := by
      simp only [A, mul_pow]
      have hpos : (|z| + 1) ^ n ≠ 0 := by positivity
      rw [one_div, inv_pow, div_eq_mul_inv, mul_inv]
      field_simp [hpos]

private lemma integrableOn_and_integral_exp_neg_mul_rpow
    (ξ s : ℝ) (hξ : 0 < ξ) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-(ξ * t)) * t ^ (s - 1)) (Set.Ioi 0) volume ∧
      (∫ t : ℝ in Set.Ioi 0, Real.exp (-(ξ * t)) * t ^ (s - 1)) = Real.Gamma s * ξ ^ (-s) := by
  have h_eq : Set.EqOn
      (fun t : ℝ => Real.exp (-(ξ * t)) * t ^ (s - 1))
      (fun t : ℝ => ξ ^ (1 - s) * (Real.exp (-(ξ * t)) * (ξ * t) ^ (s - 1)))
      (Set.Ioi 0) := by
    intro t ht
    have ht_pos : 0 < t := ht
    dsimp only
    rw [Real.mul_rpow hξ.le ht_pos.le]
    have hpow : ξ ^ (1 - s) * ξ ^ (s - 1) = 1 := by
      rw [← Real.rpow_add hξ]
      have : (1 - s) + (s - 1) = 0 := by ring
      rw [this, Real.rpow_zero]
    calc
      Real.exp (-(ξ * t)) * t ^ (s - 1)
          = 1 * (Real.exp (-(ξ * t)) * t ^ (s - 1)) := by ring
      _ = (ξ ^ (1 - s) * ξ ^ (s - 1)) * (Real.exp (-(ξ * t)) * t ^ (s - 1)) := by rw [hpow]
      _ = ξ ^ (1 - s) * (Real.exp (-(ξ * t)) * (ξ ^ (s - 1) * t ^ (s - 1))) := by ring
  have hg_int : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (s - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent hs
  have hcomp_int :
      IntegrableOn (fun t : ℝ => Real.exp (-(ξ * t)) * (ξ * t) ^ (s - 1)) (Set.Ioi 0) volume := by
    have h := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (f := fun u : ℝ => Real.exp (-u) * u ^ (s - 1)) (c := (0 : ℝ)) hξ).mpr
    simp only [mul_zero] at h
    exact h hg_int
  have h_int : IntegrableOn (fun t : ℝ => Real.exp (-(ξ * t)) * t ^ (s - 1)) (Set.Ioi 0) volume :=
    IntegrableOn.congr_fun (hcomp_int.const_mul (ξ ^ (1 - s))) h_eq.symm measurableSet_Ioi
  refine ⟨h_int, ?_⟩
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_eq, MeasureTheory.integral_const_mul]
  have hcov : ∫ t : ℝ in Set.Ioi 0, Real.exp (-(ξ * t)) * (ξ * t) ^ (s - 1) =
      ξ⁻¹ * ∫ u : ℝ in Set.Ioi 0, Real.exp (-u) * u ^ (s - 1) := by
    have h := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => Real.exp (-u) * u ^ (s - 1)) (0 : ℝ) hξ
    simpa [mul_zero] using h
  rw [hcov, ← Real.Gamma_eq_integral hs]
  have hξ_pow : ξ ^ (1 - s) * ξ⁻¹ = ξ ^ (-s) := by
    rw [← Real.rpow_neg_one ξ, ← Real.rpow_add hξ]
    congr 1; ring
  calc
    ξ ^ (1 - s) * (ξ⁻¹ * Real.Gamma s) = Real.Gamma s * (ξ ^ (1 - s) * ξ⁻¹) := by ring
    _ = Real.Gamma s * ξ ^ (-s) := by rw [hξ_pow]

private lemma mittagLeffler_laplace
    (α β ξ lam : ℝ) (hα0 : 0 < α) (hβ0 : 0 < β) (hξ : 0 < ξ) (hlam0 : 0 < lam)
    (hlam : lam < ξ ^ α) :
    let Eβ : ℝ → ℝ := fun z => ∑' n : ℕ, z ^ n / Real.Gamma (α * (n : ℝ) + β)
    IntegrableOn (fun t : ℝ => Real.exp (-(ξ * t)) * (t ^ (β - 1) * Eβ (-(lam * t ^ α))))
      (Set.Ioi 0) volume ∧
      (∫ t : ℝ in Set.Ioi 0, Real.exp (-(ξ * t)) * (t ^ (β - 1) * Eβ (-(lam * t ^ α)))) =
        ξ ^ (α - β) / (ξ ^ α + lam) := by
  intro Eβ
  set μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  set f : ℕ → ℝ → ℝ := fun n t =>
    ((-lam) ^ n / Real.Gamma (α * (n : ℝ) + β)) *
      (Real.exp (-(ξ * t)) * t ^ (α * (n : ℝ) + β - 1))
  have hs_pos : ∀ n : ℕ, 0 < α * (n : ℝ) + β := fun n => by positivity
  have hG_pos : ∀ n : ℕ, 0 < Real.Gamma (α * (n : ℝ) + β) := fun n =>
    Real.Gamma_pos_of_pos (hs_pos n)
  have hf_int : ∀ n : ℕ, Integrable (f n) μ := fun n =>
    ((integrableOn_and_integral_exp_neg_mul_rpow ξ (α * (n : ℝ) + β) hξ (hs_pos n)).1).const_mul _
  have hξα_pos : 0 < ξ ^ α := Real.rpow_pos_of_pos hξ α
  have hr_nonneg : 0 ≤ lam / ξ ^ α := by positivity
  have hr_lt : lam / ξ ^ α < 1 := (div_lt_one hξα_pos).mpr hlam
  have hpow_split : ∀ n : ℕ, ξ ^ (-(α * (n : ℝ) + β)) = ξ ^ (-β) * ((ξ ^ α)⁻¹) ^ n := by
    intro n
    rw [← Real.rpow_neg hξ.le α, ← Real.rpow_natCast (ξ ^ (-α)) n,
      ← Real.rpow_mul hξ.le (-α) (n : ℝ), ← Real.rpow_add hξ]
    congr 1; ring
  have hf_norm_int : ∀ n : ℕ, ∫ t : ℝ, ‖f n t‖ ∂μ = ξ ^ (-β) * (lam / ξ ^ α) ^ n := by
    intro n
    have h_eq_norm : Set.EqOn (fun t : ℝ => ‖f n t‖)
        (fun t : ℝ => (lam ^ n / Real.Gamma (α * (n : ℝ) + β)) *
          (Real.exp (-(ξ * t)) * t ^ (α * (n : ℝ) + β - 1))) (Set.Ioi 0) := by
      intro t ht
      have ht_pos : 0 < t := ht
      simp only [f, norm_mul, norm_div, norm_pow, norm_neg, Real.norm_eq_abs,
        abs_of_pos hlam0, abs_of_pos (hG_pos n), abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_eq_norm,
      MeasureTheory.integral_const_mul,
      (integrableOn_and_integral_exp_neg_mul_rpow ξ (α * (n : ℝ) + β) hξ (hs_pos n)).2,
      hpow_split n]
    have hG_ne : Real.Gamma (α * (n : ℝ) + β) ≠ 0 := (hG_pos n).ne'
    rw [div_eq_mul_inv (lam : ℝ) (ξ ^ α), mul_pow]
    field_simp [hG_ne]
  have hsum_norm : Summable (fun n : ℕ => ∫ t : ℝ, ‖f n t‖ ∂μ) := by
    simp_rw [hf_norm_int]
    exact (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
  have htsum_lint_ne_top : (∑' n : ℕ, ∫⁻ t : ℝ, ‖f n t‖ₑ ∂μ) ≠ ⊤ := by
    have hconv : ∀ n : ℕ, ∫⁻ t : ℝ, ‖f n t‖ₑ ∂μ = ENNReal.ofReal (∫ t : ℝ, ‖f n t‖ ∂μ) := by
      intro n
      exact (MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm (hf_int n)).symm
    simp_rw [hconv]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (fun t => norm_nonneg _)) hsum_norm]
    exact ENNReal.ofReal_ne_top
  have h_eq_sum : Set.EqOn
      (fun t : ℝ => ∑' n : ℕ, f n t)
      (fun t : ℝ => Real.exp (-(ξ * t)) * (t ^ (β - 1) * Eβ (-(lam * t ^ α))))
      (Set.Ioi 0) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hterm : ∀ n : ℕ, f n t =
        (Real.exp (-(ξ * t)) * t ^ (β - 1)) * ((-(lam * t ^ α)) ^ n / Real.Gamma (α * (n : ℝ) + β)) := by
      intro n
      simp only [f]
      have h1 : (-(lam * t ^ α)) ^ n = (-lam) ^ n * (t ^ α) ^ n := by
        rw [show -(lam * t ^ α) = (-lam) * t ^ α by ring, mul_pow]
      have h2 : (t ^ α) ^ n = t ^ (α * (n : ℝ)) := by
        rw [← Real.rpow_natCast (t ^ α) n, ← Real.rpow_mul ht_pos.le]
      have h3 : t ^ (α * (n : ℝ) + β - 1) = t ^ (β - 1) * t ^ (α * (n : ℝ)) := by
        rw [← Real.rpow_add ht_pos]
        congr 1; ring
      rw [h1, h2, h3]
      ring
    simp_rw [hterm]
    rw [tsum_mul_left]
    simp only [Eβ]
    ring
  have hsum_meas : AEStronglyMeasurable (fun t : ℝ => ∑' n : ℕ, f n t) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (f := fun N t => ∑ n ∈ Finset.range N, f n t) atTop ?_ ?_
    · intro N
      exact Finset.aestronglyMeasurable_fun_sum _ (fun n _ => (hf_int n).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      have hs : Summable (fun n : ℕ => f n t) := by
        have hterm : ∀ n : ℕ, f n t =
            (Real.exp (-(ξ * t)) * t ^ (β - 1)) *
              ((-(lam * t ^ α)) ^ n / Real.Gamma (α * (n : ℝ) + β)) := by
          intro n
          simp only [f]
          have h1 : (-(lam * t ^ α)) ^ n = (-lam) ^ n * (t ^ α) ^ n := by
            rw [show -(lam * t ^ α) = (-lam) * t ^ α by ring, mul_pow]
          have h2 : (t ^ α) ^ n = t ^ (α * (n : ℝ)) := by
            rw [← Real.rpow_natCast (t ^ α) n, ← Real.rpow_mul ht_pos.le]
          have h3 : t ^ (α * (n : ℝ) + β - 1) = t ^ (β - 1) * t ^ (α * (n : ℝ)) := by
            rw [← Real.rpow_add ht_pos]
            congr 1; ring
          rw [h1, h2, h3]
          ring
        simp_rw [hterm]
        exact (summable_mittagLeffler α hα0 β hβ0 (-(lam * t ^ α))).mul_left _
      exact hs.hasSum.tendsto_sum_nat
  have hsum_int : Integrable (fun t : ℝ => ∑' n : ℕ, f n t) μ := by
    refine ⟨hsum_meas, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ t : ℝ, ‖∑' n : ℕ, f n t‖ₑ ∂μ
        ≤ ∫⁻ t : ℝ, ∑' n : ℕ, ‖f n t‖ₑ ∂μ := lintegral_mono (fun t => enorm_tsum_le_tsum_enorm)
      _ = ∑' n : ℕ, ∫⁻ t : ℝ, ‖f n t‖ₑ ∂μ :=
          lintegral_tsum (fun n => (hf_int n).aestronglyMeasurable.enorm)
      _ < ⊤ := htsum_lint_ne_top.lt_top
  have htarget_int : IntegrableOn
      (fun t : ℝ => Real.exp (-(ξ * t)) * (t ^ (β - 1) * Eβ (-(lam * t ^ α))))
      (Set.Ioi 0) volume :=
    IntegrableOn.congr_fun hsum_int h_eq_sum measurableSet_Ioi
  refine ⟨htarget_int, ?_⟩
  rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_eq_sum]
  change ∫ t : ℝ, ∑' n : ℕ, f n t ∂μ = _
  rw [MeasureTheory.integral_tsum (fun n => (hf_int n).aestronglyMeasurable) htsum_lint_ne_top]
  have hf_int_val : ∀ n : ℕ, ∫ t : ℝ, f n t ∂μ = ξ ^ (-β) * (-(lam / ξ ^ α)) ^ n := by
    intro n
    change ∫ t : ℝ in Set.Ioi 0,
      ((-lam) ^ n / Real.Gamma (α * (n : ℝ) + β)) *
        (Real.exp (-(ξ * t)) * t ^ (α * (n : ℝ) + β - 1)) = _
    rw [MeasureTheory.integral_const_mul,
      (integrableOn_and_integral_exp_neg_mul_rpow ξ (α * (n : ℝ) + β) hξ (hs_pos n)).2,
      hpow_split n]
    have hG_ne : Real.Gamma (α * (n : ℝ) + β) ≠ 0 := (hG_pos n).ne'
    have : -(lam / ξ ^ α) = (-lam) * (ξ ^ α)⁻¹ := by ring
    rw [this, mul_pow]
    field_simp [hG_ne]
  simp_rw [hf_int_val]
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one (by rw [abs_neg, abs_of_nonneg hr_nonneg]; exact hr_lt)]
  have hsum_pos : 0 < ξ ^ α + lam := by linarith
  have hξ_αβ : ξ ^ (α - β) = ξ ^ (-β) * ξ ^ α := by
    rw [← Real.rpow_add hξ]
    congr 1; ring
  rw [hξ_αβ]
  field_simp [hξα_pos.ne', hsum_pos.ne']
  ring

end OMA_mo284024

open OMA_mo284024 in
theorem OMA.solution : type_of% @OMA.S_mo_284024.main := by
  intro α ξ hα0 hα1 hξ lam hlam E
  have hlam0 : 0 < lam := div_pos hα0 (sub_pos.mpr hα1)
  have hξα_pos : 0 < ξ ^ α := Real.rpow_pos_of_pos hξ α
  have hsum_pos : 0 < ξ ^ α + lam := by linarith
  have h1 := mittagLeffler_laplace α 1 ξ lam hα0 one_pos hξ hlam0 hlam
  have hα := mittagLeffler_laplace α α ξ lam hα0 hα0 hξ hlam0 hlam
  have h1_eq : (fun t : ℝ => Real.exp (-(ξ * t)) * E 1 (-(lam * t ^ α))) =
      (fun t : ℝ => Real.exp (-(ξ * t)) * (t ^ ((1 : ℝ) - 1) * E 1 (-(lam * t ^ α)))) := by
    funext t
    simp [sub_self, Real.rpow_zero]
  have hint1 : MeasureTheory.IntegrableOn
      (fun t : ℝ => Real.exp (-(ξ * t)) * E 1 (-(lam * t ^ α)))
      (Set.Ioi 0) MeasureTheory.volume := by
    rw [h1_eq]; exact h1.1
  have hval1 : (∫ t : ℝ in Set.Ioi 0, Real.exp (-(ξ * t)) * E 1 (-(lam * t ^ α))) =
      ξ ^ (α - 1) / (ξ ^ α + lam) := by
    rw [h1_eq]; exact h1.2
  have hξ_mul : ξ * (ξ ^ (α - 1) / (ξ ^ α + lam)) = ξ ^ α / (ξ ^ α + lam) := by
    have : ξ * ξ ^ (α - 1) = ξ ^ α := by
      nth_rw 1 [← Real.rpow_one ξ]
      rw [← Real.rpow_add hξ]
      congr 1; ring
    rw [mul_div_assoc', this]
  refine ⟨?_, hint1, hval1, ?_, ?_, ?_, hα.1, ?_, ?_⟩
  · intro β hβ z
    exact summable_mittagLeffler α hα0 β hβ z
  · rw [hval1, hξ_mul]
  · rw [div_eq_mul_inv, add_comm]
  · field_simp [hsum_pos.ne']
    ring
  · simpa [sub_self, Real.rpow_zero] using hα.2
  · intro T hT
    have hsub : MeasureTheory.IntegrableOn
        (fun t : ℝ => Real.exp (-(ξ * t)) * (t ^ (α - 1) * E α (-(lam * t ^ α))))
        (Set.Ioc 0 T) MeasureTheory.volume :=
      hα.1.mono_set (fun t ht => ht.1)
    have hbdd : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 T)),
        ‖Real.exp (ξ * t)‖ ≤ Real.exp (ξ * T) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hξ.le)
    have hprod := hsub.bdd_mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable hbdd
    refine IntegrableOn.congr_fun hprod ?_ measurableSet_Ioc
    intro t _
    dsimp only
    simp only [Function.comp_apply, Pi.mul_apply, id_eq]
    rw [← mul_assoc, ← Real.exp_add]
    simp
