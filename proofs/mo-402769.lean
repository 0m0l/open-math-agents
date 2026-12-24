import OMAStatements.S_mo_402769
import Mathlib

private lemma abs_log_norm_one_sub_le {z : ℂ} (hz : ‖z‖ ≤ (1 / 2 : ℝ)) :
    |Real.log ‖1 - z‖| ≤ 2 * ‖z‖ := by
  have hlow : 1 - ‖z‖ ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    rwa [norm_one] at this
  have hup : ‖1 - z‖ ≤ 1 + ‖z‖ := by
    have := norm_sub_le (1 : ℂ) z
    rwa [norm_one] at this
  have h1m_pos : 0 < 1 - ‖z‖ := by linarith
  have hn_pos : 0 < ‖1 - z‖ := lt_of_lt_of_le h1m_pos hlow
  have hlog_up : Real.log ‖1 - z‖ ≤ ‖z‖ := by
    calc Real.log ‖1 - z‖ ≤ Real.log (1 + ‖z‖) := Real.log_le_log hn_pos hup
      _ ≤ (1 + ‖z‖) - 1 := Real.log_le_sub_one_of_pos (by linarith [norm_nonneg z])
      _ = ‖z‖ := by ring
  have hlog_low : -2 * ‖z‖ ≤ Real.log ‖1 - z‖ := by
    have hinv : Real.log (1 - ‖z‖)⁻¹ ≤ (1 - ‖z‖)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1m_pos)
    rw [Real.log_inv] at hinv
    have hfrac : (1 - ‖z‖)⁻¹ - 1 ≤ 2 * ‖z‖ := by
      rw [inv_eq_one_div, sub_le_iff_le_add]
      rw [div_le_iff₀ h1m_pos]
      nlinarith [norm_nonneg z]
    have hmono : Real.log (1 - ‖z‖) ≤ Real.log ‖1 - z‖ := Real.log_le_log h1m_pos hlow
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith [norm_nonneg z]⟩

private lemma inner_log_bound {w : ℂ} (hw : ‖w‖ ≤ (1 / 2 : ℝ)) :
    (∑' m : ℕ, |Real.log ‖1 - w ^ (m + 2)‖|) ≤ 4 * ‖w‖ ^ 2 := by
  have hstep : ∀ m : ℕ, |Real.log ‖1 - w ^ (m + 2)‖| ≤ 2 * ‖w‖ ^ 2 * ‖w‖ ^ m := fun m ↦ by
    have hnm : ‖w ^ (m + 2)‖ ≤ (1 / 2 : ℝ) := by
      rw [norm_pow]
      have h1 : ‖w‖ ^ (m + 2) ≤ ‖w‖ ^ 1 :=
        pow_le_pow_of_le_one (norm_nonneg w) (by linarith) (by omega)
      linarith [pow_one ‖w‖]
    have h0 := abs_log_norm_one_sub_le hnm
    rw [norm_pow] at h0
    have hp : ‖w‖ ^ (m + 2) = ‖w‖ ^ 2 * ‖w‖ ^ m := by rw [pow_add]; ring
    rw [hp] at h0
    linarith
  have hg : Summable (fun m : ℕ ↦ 2 * ‖w‖ ^ 2 * ‖w‖ ^ m) :=
    (summable_geometric_of_lt_one (norm_nonneg w) (by linarith)).mul_left (2 * ‖w‖ ^ 2)
  have hs : Summable (fun m : ℕ ↦ |Real.log ‖1 - w ^ (m + 2)‖|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hstep hg
  calc ∑' m : ℕ, |Real.log ‖1 - w ^ (m + 2)‖|
      ≤ ∑' m : ℕ, 2 * ‖w‖ ^ 2 * ‖w‖ ^ m := Summable.tsum_le_tsum hstep hs hg
    _ = 2 * ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) (by linarith)]
    _ ≤ 2 * ‖w‖ ^ 2 * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
    _ = 4 * ‖w‖ ^ 2 := by ring

private lemma inner_log_summable {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun m : ℕ ↦ |Real.log ‖1 - w ^ (m + 2)‖|) := by
  have ht : Filter.Tendsto (fun m : ℕ ↦ ‖w ^ (m + 2)‖) Filter.atTop (nhds 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg w) hw
    exact (this.comp (Filter.tendsto_add_atTop_nat 2)).congr fun m ↦ (norm_pow w (m + 2)).symm
  have hev : ∀ᶠ m : ℕ in Filter.cofinite, ‖w ^ (m + 2)‖ ≤ (1 / 2 : ℝ) := by
    rw [Nat.cofinite_eq_atTop]
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hg : Summable (fun m : ℕ ↦ 2 * ‖w‖ ^ (m + 2)) :=
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).comp_injective
      (fun a b h ↦ by omega)).mul_left 2
  refine Summable.of_norm_bounded_eventually hg ?_
  filter_upwards [hev] with m hm
  rw [Real.norm_eq_abs, abs_abs]
  simpa [norm_pow] using abs_log_norm_one_sub_le hm

private lemma norm_one_sub_pow_pos {w : ℂ} (hw : ‖w‖ < 1) (m : ℕ) :
    0 < ‖1 - w ^ (m + 2)‖ := by
  apply norm_pos_iff.mpr
  intro h0
  have heq : w ^ (m + 2) = 1 := (sub_eq_zero.mp h0).symm
  have hlt : ‖w ^ (m + 2)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg w) hw (by omega)
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma trace_expansion_single {w : ℂ} (hw : ‖w‖ < 1) :
    (∑' m : ℕ, -Real.log ‖1 - w ^ (m + 2)‖) =
      ∑' k : ℕ, (w ^ (2 * (k + 1)) / (((k + 1 : ℕ) : ℂ) * (1 - w ^ (k + 1)))).re := by
  let f : ℕ × ℕ → ℝ := fun mk ↦
    ((w ^ (mk.1 + 2)) ^ (mk.2 + 1) / ((mk.2 + 1 : ℕ) : ℂ)).re
  have hsum_f : Summable f := by
    have hg : Summable (fun mk : ℕ × ℕ ↦ ‖w‖ ^ (mk.1 + 1) * ‖w‖ ^ (mk.2 + 1)) := by
      have h1 : Summable (fun m : ℕ ↦ ‖w‖ ^ (m + 1)) :=
        ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left ‖w‖).congr fun m ↦ by rw [pow_succ']
      exact (summable_prod_of_nonneg (fun mk : ℕ × ℕ ↦
        mul_nonneg (pow_nonneg (norm_nonneg w) (mk.1 + 1)) (pow_nonneg (norm_nonneg w) (mk.2 + 1)))).mpr
        ⟨fun m ↦ h1.mul_left (‖w‖ ^ (m + 1)),
         (h1.mul_right (∑' k : ℕ, ‖w‖ ^ (k + 1))).congr fun m ↦ (tsum_mul_left).symm⟩
    refine Summable.of_norm_bounded hg fun mk ↦ ?_
    rw [Real.norm_eq_abs]
    calc |((w ^ (mk.1 + 2)) ^ (mk.2 + 1) / ((mk.2 + 1 : ℕ) : ℂ)).re|
        ≤ ‖(w ^ (mk.1 + 2)) ^ (mk.2 + 1) / ((mk.2 + 1 : ℕ) : ℂ)‖ := Complex.abs_re_le_norm _
      _ = ‖w‖ ^ ((mk.1 + 2) * (mk.2 + 1)) / ((mk.2 + 1 : ℕ) : ℝ) := by
          rw [norm_div, norm_pow, norm_pow, ← pow_mul, Complex.norm_natCast]
      _ ≤ ‖w‖ ^ ((mk.1 + 2) * (mk.2 + 1)) := by
          exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos mk.2)
      _ ≤ ‖w‖ ^ ((mk.1 + 1) + (mk.2 + 1)) := by
          apply pow_le_pow_of_le_one (norm_nonneg w) (le_of_lt hw)
          nlinarith
      _ = ‖w‖ ^ (mk.1 + 1) * ‖w‖ ^ (mk.2 + 1) := pow_add _ _ _
  have hrow : ∀ m : ℕ, (∑' k : ℕ, f (m, k)) = -Real.log ‖1 - w ^ (m + 2)‖ := fun m ↦ by
    have hwm : ‖w ^ (m + 2)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg w) hw (by omega)
    have hhs := Complex.hasSum_taylorSeries_neg_log' hwm
    have hre := Complex.reCLM.hasSum hhs
    simp only [Complex.reCLM_apply] at hre
    have hval : (-Complex.log (1 - w ^ (m + 2))).re = -Real.log ‖1 - w ^ (m + 2)‖ := by
      rw [Complex.neg_re, Complex.log_re]
    rw [hval] at hre
    exact (hre.congr_fun fun k ↦ by simp [f, Nat.cast_add_one]).tsum_eq
  have hcol : ∀ k : ℕ, (∑' m : ℕ, f (m, k)) =
      (w ^ (2 * (k + 1)) / (((k + 1 : ℕ) : ℂ) * (1 - w ^ (k + 1)))).re := fun k ↦ by
    have hwk : ‖w ^ (k + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg w) hw (Nat.succ_ne_zero k)
    have hgeom : HasSum (fun m : ℕ ↦ (w ^ (k + 1)) ^ m) (1 - w ^ (k + 1))⁻¹ :=
      hasSum_geometric_of_norm_lt_one hwk
    have hmul := hgeom.mul_left (w ^ (2 * (k + 1)) / ((k + 1 : ℕ) : ℂ))
    have hre := Complex.reCLM.hasSum hmul
    simp only [Complex.reCLM_apply] at hre
    have hcongr : ∀ m : ℕ,
        ((w ^ (2 * (k + 1)) / ((k + 1 : ℕ) : ℂ)) * (w ^ (k + 1)) ^ m).re = f (m, k) := fun m ↦ by
      simp only [f]
      congr 1
      have hpow : (w ^ (m + 2)) ^ (k + 1) = w ^ (2 * (k + 1)) * (w ^ (k + 1)) ^ m := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
      rw [hpow, div_mul_eq_mul_div]
    have hval : ((w ^ (2 * (k + 1)) / ((k + 1 : ℕ) : ℂ)) * (1 - w ^ (k + 1))⁻¹).re =
        (w ^ (2 * (k + 1)) / (((k + 1 : ℕ) : ℂ) * (1 - w ^ (k + 1)))).re := by
      congr 1
      rw [div_mul_eq_div_mul_one_div, one_div]
    rw [hval] at hre
    exact (hre.congr_fun fun m ↦ (hcongr m).symm).tsum_eq
  calc (∑' m : ℕ, -Real.log ‖1 - w ^ (m + 2)‖)
      = ∑' m : ℕ, ∑' k : ℕ, f (m, k) := tsum_congr fun m ↦ (hrow m).symm
    _ = ∑' k : ℕ, ∑' m : ℕ, f (m, k) := (Summable.tsum_comm (f := fun m k ↦ f (m, k)) hsum_f).symm
    _ = ∑' k : ℕ, (w ^ (2 * (k + 1)) / (((k + 1 : ℕ) : ℂ) * (1 - w ^ (k + 1)))).re :=
        tsum_congr hcol

theorem OMA.solution : type_of% @OMA.S_mo_402769.main := by
  intro P q hq hsum2
  have hsingle_sum : ∀ γ : P, Summable (fun m : ℕ ↦ |Real.log ‖1 - q γ ^ (m + 2)‖|) :=
    fun γ ↦ inner_log_summable (hq γ)
  have hsingle_prod : ∀ γ : P,
      HasProd (fun m : ℕ ↦ ‖1 - q γ ^ (m + 2)‖⁻¹)
        (Real.exp (∑' m : ℕ, -Real.log ‖1 - q γ ^ (m + 2)‖)) := fun γ ↦ by
    refine Real.hasProd_of_hasSum_log (fun m ↦ inv_pos.mpr (norm_one_sub_pow_pos (hq γ) m)) ?_
    have hs : Summable (fun m : ℕ ↦ -Real.log ‖1 - q γ ^ (m + 2)‖) :=
      (Summable.of_norm ((hsingle_sum γ).congr fun m ↦ (Real.norm_eq_abs _).symm)).neg
    refine hs.hasSum.congr_fun fun m ↦ ?_
    rw [Real.log_inv]
  have htrace : ∀ γ : P, (∑' m : ℕ, -Real.log ‖1 - q γ ^ (m + 2)‖) =
      ∑' k : ℕ, (q γ ^ (2 * (k + 1)) / (((k + 1 : ℕ) : ℂ) * (1 - q γ ^ (k + 1)))).re :=
    fun γ ↦ trace_expansion_single (hq γ)
  have houter_abs : Summable (fun γ : P ↦ ∑' m : ℕ, |Real.log ‖1 - q γ ^ (m + 2)‖|) := by
    have hF_fin : {γ : P | (1 / 2 : ℝ) < ‖q γ‖}.Finite := by
      have ht := hsum2.tendsto_cofinite_zero
      have hev : ∀ᶠ γ : P in Filter.cofinite, ‖q γ‖ ^ 2 ≤ (1 / 4 : ℝ) :=
        ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
      rw [Filter.eventually_cofinite] at hev
      refine hev.subset fun γ hγ ↦ ?_
      change ¬ ‖q γ‖ ^ 2 ≤ (1 / 4 : ℝ)
      have hgt : (1 / 2 : ℝ) < ‖q γ‖ := hγ
      nlinarith
    have hev : ∀ᶠ γ : P in Filter.cofinite,
        (∑' m : ℕ, |Real.log ‖1 - q γ ^ (m + 2)‖|) ≤ 4 * ‖q γ‖ ^ 2 := by
      rw [Filter.eventually_cofinite]
      refine hF_fin.subset fun γ hγ ↦ ?_
      change (1 / 2 : ℝ) < ‖q γ‖
      by_contra hle
      exact hγ (inner_log_bound (le_of_not_gt hle))
    refine Summable.of_norm_bounded_eventually (hsum2.mul_left 4) ?_
    filter_upwards [hev] with γ hγ
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)]
    exact hγ
  have hdouble : Summable (fun pm : P × ℕ ↦ |Real.log ‖1 - q pm.1 ^ (pm.2 + 2)‖|) :=
    (summable_prod_of_nonneg (fun pm : P × ℕ ↦ abs_nonneg (Real.log ‖1 - q pm.1 ^ (pm.2 + 2)‖))).mpr
      ⟨hsingle_sum, houter_abs⟩

  have houter_log : Summable (fun γ : P ↦ ∑' m : ℕ, -Real.log ‖1 - q γ ^ (m + 2)‖) := by
    refine Summable.of_norm_bounded houter_abs fun γ ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 := norm_tsum_le_tsum_norm (show Summable (fun m : ℕ ↦ ‖-Real.log ‖1 - q γ ^ (m + 2)‖‖) from
      (hsingle_sum γ).congr fun m ↦ by simp [Real.norm_eq_abs])
    simpa [Real.norm_eq_abs] using h1
  have hexp : Real.exp (∑' γ : P, ∑' m : ℕ, -Real.log ‖1 - q γ ^ (m + 2)‖) =
      ∏' γ : P, ∏' m : ℕ, ‖1 - q γ ^ (m + 2)‖⁻¹ := by
    have hpos_prod : ∀ γ : P, 0 < ∏' m : ℕ, ‖1 - q γ ^ (m + 2)‖⁻¹ := fun γ ↦ by
      rw [(hsingle_prod γ).tprod_eq]
      exact Real.exp_pos _
    have hlog_eq : ∀ γ : P, Real.log (∏' m : ℕ, ‖1 - q γ ^ (m + 2)‖⁻¹) =
        ∑' m : ℕ, -Real.log ‖1 - q γ ^ (m + 2)‖ := fun γ ↦ by
      rw [(hsingle_prod γ).tprod_eq, Real.log_exp]
    have hhp := Real.hasProd_of_hasSum_log hpos_prod (houter_log.hasSum.congr_fun fun γ ↦ hlog_eq γ)
    exact hhp.tprod_eq.symm
  exact ⟨fun γ ↦ ⟨hsingle_sum γ, (hsingle_prod γ).multipliable, htrace γ⟩, hdouble, hexp⟩
