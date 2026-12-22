import OMAStatements.S_mo_216323
import Mathlib

namespace OMA.S_mo_216323

open scoped BigOperators Complex

/-! ## Piece A: Complex logarithmic power series on the open unit disk -/

private lemma summable_logSeries {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun k : ℕ => w ^ (k + 1) / ((k : ℂ) + 1)) := by
  have hgeom : Summable (fun k : ℕ => ‖w‖ ^ k) := summable_geometric_of_lt_one (norm_nonneg w) hw
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom
  rw [norm_div, norm_pow]
  have hk1 : (1 : ℝ) ≤ ‖((k : ℂ) + 1)‖ := by
    have : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact_mod_cast Nat.succ_pos k
  calc
    ‖w‖ ^ (k + 1) / ‖((k : ℂ) + 1)‖ ≤ ‖w‖ ^ (k + 1) / 1 :=
      div_le_div_of_nonneg_left (by positivity) zero_lt_one hk1
    _ = ‖w‖ ^ (k + 1) := div_one _
    _ = ‖w‖ ^ k * ‖w‖ := pow_succ _ _
    _ ≤ ‖w‖ ^ k * 1 := mul_le_mul_of_nonneg_left hw.le (by positivity)
    _ = ‖w‖ ^ k := mul_one _

private lemma exp_neg_logSeries_eq {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.exp (-∑' k : ℕ, w ^ (k + 1) / ((k : ℂ) + 1)) = 1 - w := by
  let f : ℂ → ℂ := fun z => ∑' k : ℕ, z ^ (k + 1) / ((k : ℂ) + 1)
  let g : ℂ → ℂ := fun z => (1 - z) * Complex.exp (f z)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    obtain ⟨r, hzr, hr1⟩ := exists_between hz
    have hu : Summable (fun k : ℕ => r ^ (k + 1)) := by
      have h0 : 0 ≤ r := le_trans (norm_nonneg z) hzr.le
      simpa [pow_succ] using (summable_geometric_of_lt_one h0 hr1).mul_right r
    have htu : TendstoUniformlyOn
        (fun (s : Finset ℕ) (x : ℂ) => ∑ k ∈ s, x ^ (k + 1) / ((k : ℂ) + 1))
        f Filter.atTop (Metric.closedBall (0 : ℂ) r) := by
      refine tendstoUniformlyOn_tsum hu fun k x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [norm_div, norm_pow]
      have hk1 : (1 : ℝ) ≤ ‖((k : ℂ) + 1)‖ := by
        have : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact_mod_cast Nat.succ_pos k
      calc
        ‖x‖ ^ (k + 1) / ‖((k : ℂ) + 1)‖ ≤ ‖x‖ ^ (k + 1) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hk1
        _ = ‖x‖ ^ (k + 1) := div_one _
        _ ≤ r ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg x) hx _
    have htlu : TendstoLocallyUniformlyOn
        (fun (s : Finset ℕ) (x : ℂ) => ∑ k ∈ s, x ^ (k + 1) / ((k : ℂ) + 1))
        f Filter.atTop (Metric.ball (0 : ℂ) r) :=
      (htu.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
    have hdiff_r : DifferentiableOn ℂ f (Metric.ball 0 r) := by
      refine htlu.differentiableOn ?_ Metric.isOpen_ball
      refine Filter.Eventually.of_forall fun s x _ => ?_
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.fun_sum fun k _ => ?_
      exact ((differentiableAt_id : DifferentiableAt ℂ id x).pow (k + 1)).div_const _
    exact (hdiff_r.differentiableAt (Metric.isOpen_ball.mem_nhds
      (by simpa [dist_zero_right] using hzr))).differentiableWithinAt
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 1) :=
    hf_diff.analyticOnNhd Metric.isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 1) :=
    (analyticOnNhd_const.sub analyticOnNhd_id).mul hf_an.cexp
  let seq : ℕ → ℂ := fun n => (((1 : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, g z = (1 : ℂ) := by
    have hlim : Filter.Tendsto seq Filter.atTop (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp h0
      · refine Filter.Eventually.of_forall fun n => ?_
        simp only [seq, Set.mem_compl_iff, Set.mem_singleton_iff]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hfa : ∀ n : ℕ, g (seq n) = (1 : ℂ) := by
      intro n
      let x : ℝ := 1 / ((n : ℝ) + 2)
      have hx_pos : 0 < x := by positivity
      have hx_lt : |x| < 1 := by
        rw [abs_of_pos hx_pos, div_lt_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1x_pos : 0 < 1 - x := sub_pos.mpr (by linarith [abs_lt.mp hx_lt])
      have hreal : HasSum (fun k : ℕ => x ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log (1 - x)) :=
        Real.hasSum_pow_div_log_of_abs_lt_one hx_lt
      have hcomp : HasSum (fun k : ℕ => (x : ℂ) ^ (k + 1) / ((k : ℂ) + 1))
          ((-Real.log (1 - x) : ℝ) : ℂ) := by
        refine (hreal.map Complex.ofRealHom Complex.continuous_ofReal).congr_fun fun k => ?_
        dsimp only [Function.comp_apply]
        simp
      have hf_eq : f (seq n) = ((-Real.log (1 - x) : ℝ) : ℂ) := hcomp.tsum_eq
      dsimp [g]
      rw [hf_eq]
      have hseq : seq n = (x : ℂ) := rfl
      rw [hseq, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log h1x_pos]
      norm_cast
      field_simp [h1x_pos.ne']
    exact hlim.frequently (Filter.Eventually.of_forall hfa).frequently
  have heq : Set.EqOn g (fun _ => (1 : ℂ)) (Metric.ball 0 1) :=
    hg_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hfreq
  have hg1 : g w = 1 := heq (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  dsimp [g, f] at hg1
  rw [Complex.exp_neg]
  have hexp_ne : Complex.exp (∑' k : ℕ, w ^ (k + 1) / ((k : ℂ) + 1)) ≠ 0 := Complex.exp_ne_zero _
  calc
    (Complex.exp (∑' k : ℕ, w ^ (k + 1) / ((k : ℂ) + 1)))⁻¹
        = ((1 - w) * Complex.exp (∑' k : ℕ, w ^ (k + 1) / ((k : ℂ) + 1))) *
            (Complex.exp (∑' k : ℕ, w ^ (k + 1) / ((k : ℂ) + 1)))⁻¹ := by
          rw [hg1, one_mul]
    _ = 1 - w := by
          rw [mul_assoc, mul_inv_cancel₀ hexp_ne, mul_one]

private lemma exp_altLogSeries_eq {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.exp (∑' k : ℕ, (-1 : ℂ) ^ k * w ^ (k + 1) / ((k : ℂ) + 1)) = 1 + w := by
  have hnw : ‖-w‖ < 1 := by simpa using hw
  have h := exp_neg_logSeries_eq hnw
  have hrew : -∑' k : ℕ, (-w) ^ (k + 1) / ((k : ℂ) + 1) =
      ∑' k : ℕ, (-1 : ℂ) ^ k * w ^ (k + 1) / ((k : ℂ) + 1) := by
    rw [← tsum_neg]
    congr 1
    ext k
    rw [neg_pow, pow_succ]
    ring
  rw [hrew] at h
  simpa [sub_neg_eq_add] using h

/-! ## Piece B: Mobius inversion for c_m(z) and logH(N, z, w) remainder bound -/

private lemma sum_divisors_mul_c {r : ℕ} (hr : 0 < r) (z : ℂ) :
    ∑ m ∈ r.divisors, (m : ℂ) * c m z = (-1 : ℂ) ^ (r + 1) * z ^ r := by
  have hiff := (@ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq ℂ _
    (fun m => (m : ℂ) * c m z) (fun n => (-1 : ℂ) ^ (n + 1) * z ^ n)).mpr
  refine hiff (fun n hn => ?_) r hr
  dsimp [c]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private lemma divisorsAntidiagonal_card_le (m : ℕ) (hm : 1 ≤ m) :
    m.divisorsAntidiagonal.card ≤ m := by
  have h1 : m.divisorsAntidiagonal.card ≤ (Finset.Icc 1 m).card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro x hx
      have hxprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hx1_pos : 0 < x.1 := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hxprod; omega
      have hx1_dvd : x.1 ∣ m := ⟨x.2, hxprod.symm⟩
      exact Finset.mem_Icc.mpr ⟨hx1_pos, Nat.le_of_dvd hm hx1_dvd⟩
    · intro x hx y hy hxy
      have hxprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hyprod := (Nat.mem_divisorsAntidiagonal.mp hy).1
      have hx1_pos : 0 < x.1 := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hxprod; omega
      have h2 : x.2 = y.2 := mul_left_cancel₀ hx1_pos.ne' (by simpa [hxy] using hxprod.trans hyprod.symm)
      exact Prod.ext hxy h2
  simpa [Nat.card_Icc] using h1

private lemma norm_c_le (m : ℕ) (hm : 1 ≤ m) (z : ℂ) :
    ‖c m z‖ ≤ (max ‖z‖ 1) ^ m := by
  dsimp [c]
  have hm0 : (0 : ℝ) < m := by positivity
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (m : ℝ)⁻¹ * ‖∑ x ∈ m.divisorsAntidiagonal,
        (ArithmeticFunction.moebius x.1 : ℂ) * (-1 : ℂ) ^ (x.2 + 1) * z ^ x.2‖
        ≤ (m : ℝ)⁻¹ * ∑ x ∈ m.divisorsAntidiagonal,
            ‖(ArithmeticFunction.moebius x.1 : ℂ) * (-1 : ℂ) ^ (x.2 + 1) * z ^ x.2‖ := by
          gcongr
          exact norm_sum_le _ _
    _ ≤ (m : ℝ)⁻¹ * ∑ _x ∈ m.divisorsAntidiagonal, (max ‖z‖ 1) ^ m := by
          gcongr with x hx
          have hxprod : x.1 * x.2 = m := (Nat.mem_divisorsAntidiagonal.mp hx).1
          have hx2_le : x.2 ≤ m := Nat.le_of_dvd hm ⟨x.1, by rw [mul_comm]; exact hxprod.symm⟩
          have hmob : ‖(ArithmeticFunction.moebius x.1 : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            have hle : |ArithmeticFunction.moebius x.1| ≤ 1 := by
              by_cases hsf : Squarefree x.1
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
                simp
              · have h0 : ArithmeticFunction.moebius x.1 = 0 := by
                  by_contra hne
                  exact hsf (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)
                simp [h0]
            exact_mod_cast hle
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
          have hone : ‖(-1 : ℂ)‖ = 1 := by simp
          rw [hone, one_pow, mul_one]
          calc
            ‖(ArithmeticFunction.moebius x.1 : ℂ)‖ * ‖z‖ ^ x.2
                ≤ 1 * (max ‖z‖ 1) ^ x.2 := by
                  gcongr
                  exact le_max_left _ _
            _ = (max ‖z‖ 1) ^ x.2 := one_mul _
            _ ≤ (max ‖z‖ 1) ^ m := pow_le_pow_right₀ (le_max_right _ _) hx2_le
    _ = (m : ℝ)⁻¹ * ((m.divisorsAntidiagonal.card : ℝ) * (max ‖z‖ 1) ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (max ‖z‖ 1) ^ m) := by
          gcongr
          exact_mod_cast divisorsAntidiagonal_card_le m hm
    _ = (max ‖z‖ 1) ^ m := by
          rw [← mul_assoc, inv_mul_cancel₀ hm0.ne', one_mul]

private noncomputable def logH (N : ℕ) (z w : ℂ) : ℂ :=
  (∑' r : ℕ, (-1 : ℂ) ^ r * (z * w) ^ (r + 1) / ((r : ℂ) + 1)) -
    ∑ m ∈ Finset.Icc 1 N, c m z * ∑' k : ℕ, w ^ (m * (k + 1)) / ((k : ℂ) + 1)

private lemma exp_logH_eq {N : ℕ} {z w : ℂ} (hzw : ‖z * w‖ < 1) :
    Complex.exp (logH N z w) = (1 + z * w) *
      ∏ m ∈ Finset.Icc 1 N, Complex.exp (-c m z * ∑' k : ℕ, w ^ (m * (k + 1)) / ((k : ℂ) + 1)) := by
  dsimp [logH]
  rw [Complex.exp_sub, exp_altLogSeries_eq hzw, div_eq_mul_inv, Complex.exp_sum, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [← Complex.exp_neg, neg_mul]

private noncomputable def logH_coeff (N : ℕ) (z : ℂ) (r : ℕ) : ℂ :=
  ((-1 : ℂ) ^ (r + 1) * z ^ r - ∑ m ∈ (Finset.Icc 1 N).filter (· ∣ r), (m : ℂ) * c m z) / (r : ℂ)

private lemma logH_coeff_eq_zero {N : ℕ} (z : ℂ) {r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    logH_coeff N z r = 0 := by
  dsimp [logH_coeff]
  have hfilt : (Finset.Icc 1 N).filter (· ∣ r) = r.divisors := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hd⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hr1, le_trans (Nat.le_of_dvd hr1 hd) hrN⟩, hd⟩
  rw [hfilt, sum_divisors_mul_c hr1 z, sub_self, zero_div]

private lemma norm_logH_coeff_le {N : ℕ} (z : ℂ) {r : ℕ} (hr1 : 1 ≤ r) :
    ‖logH_coeff N z r‖ ≤ (N + 1 : ℝ) * (max ‖z‖ 1) ^ r := by
  dsimp [logH_coeff]
  have hrpos : (0 : ℝ) < r := by positivity
  have hM1 : 1 ≤ max ‖z‖ 1 := le_max_right _ _
  rw [norm_div, Complex.norm_natCast]
  calc
    ‖(-1 : ℂ) ^ (r + 1) * z ^ r - ∑ m ∈ (Finset.Icc 1 N).filter (· ∣ r), (m : ℂ) * c m z‖ / (r : ℝ)
        ≤ (‖(-1 : ℂ) ^ (r + 1) * z ^ r‖ +
            ‖∑ m ∈ (Finset.Icc 1 N).filter (· ∣ r), (m : ℂ) * c m z‖) / (r : ℝ) := by
          gcongr
          exact norm_sub_le _ _
    _ ≤ (‖(-1 : ℂ) ^ (r + 1) * z ^ r‖ +
            ∑ m ∈ (Finset.Icc 1 N).filter (· ∣ r), ‖(m : ℂ) * c m z‖) / (r : ℝ) := by
          gcongr
          exact norm_sum_le _ _
    _ ≤ ((max ‖z‖ 1) ^ r +
            ∑ _m ∈ (Finset.Icc 1 N).filter (· ∣ r), (r : ℝ) * (max ‖z‖ 1) ^ r) / (r : ℝ) := by
          gcongr with m hm
          · rw [norm_mul, norm_pow, norm_pow]
            have hone : ‖(-1 : ℂ)‖ = 1 := by simp
            rw [hone, one_pow, one_mul]
            exact pow_le_pow_left₀ (norm_nonneg z) (le_max_left _ _) _
          · simp only [Finset.mem_filter, Finset.mem_Icc] at hm
            have hm_le : m ≤ r := Nat.le_of_dvd hr1 hm.2
            rw [norm_mul, Complex.norm_natCast]
            calc
              (m : ℝ) * ‖c m z‖ ≤ (r : ℝ) * (max ‖z‖ 1) ^ m := by
                gcongr
                exact norm_c_le m hm.1.1 z
              _ ≤ (r : ℝ) * (max ‖z‖ 1) ^ r :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hm_le) (by positivity)
    _ = ((max ‖z‖ 1) ^ r + (((Finset.Icc 1 N).filter (· ∣ r)).card : ℝ) * ((r : ℝ) * (max ‖z‖ 1) ^ r)) / (r : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((r : ℝ) * (max ‖z‖ 1) ^ r + (N : ℝ) * ((r : ℝ) * (max ‖z‖ 1) ^ r)) / (r : ℝ) := by
          gcongr
          · exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hr1)
          · have hcard : ((Finset.Icc 1 N).filter (· ∣ r)).card ≤ N := by
              calc ((Finset.Icc 1 N).filter (· ∣ r)).card ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
              _ = N := by simp [Nat.card_Icc]
            exact_mod_cast hcard
    _ = (N + 1 : ℝ) * (max ‖z‖ 1) ^ r := by
          field_simp [hrpos.ne']
          ring

private lemma hasSum_logH {N : ℕ} {z w : ℂ} (hw : ‖w‖ < (2 * max ‖z‖ 1)⁻¹) :
    HasSum (fun r : ℕ => logH_coeff N z (r + 1) * w ^ (r + 1)) (logH N z w) := by
  have hM1 : 1 ≤ max ‖z‖ 1 := le_max_right _ _
  have hw1 : ‖w‖ < 1 := by
    refine lt_of_lt_of_le hw ?_
    rw [inv_le_one_iff₀]
    right
    linarith
  have hzw1 : ‖z * w‖ < 1 := by
    rw [norm_mul]
    calc
      ‖z‖ * ‖w‖ ≤ max ‖z‖ 1 * ‖w‖ := by gcongr; exact le_max_left _ _
      _ < max ‖z‖ 1 * (2 * max ‖z‖ 1)⁻¹ :=
        mul_lt_mul_of_pos_left hw (lt_of_lt_of_le zero_lt_one hM1)
      _ = 1 / 2 := by field_simp [(lt_of_lt_of_le zero_lt_one hM1).ne']
      _ < 1 := by norm_num
  have hnw : ‖-(z * w)‖ < 1 := by simpa using hzw1
  have hsum_alt : HasSum (fun r : ℕ => ((-1 : ℂ) ^ (r + 2) * z ^ (r + 1) / ((r : ℂ) + 1)) * w ^ (r + 1))
      (∑' r : ℕ, (-1 : ℂ) ^ r * (z * w) ^ (r + 1) / ((r : ℂ) + 1)) := by
    have h := (summable_logSeries hnw).hasSum.neg
    have hts : -(∑' k : ℕ, (-(z * w)) ^ (k + 1) / ((k : ℂ) + 1)) =
        ∑' r : ℕ, (-1 : ℂ) ^ r * (z * w) ^ (r + 1) / ((r : ℂ) + 1) := by
      rw [← tsum_neg]
      congr 1
      ext r
      have hpow_neg : (-(z * w)) ^ (r + 1) = (-1 : ℂ) ^ (r + 1) * z ^ (r + 1) * w ^ (r + 1) := by
        rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
        ring
      rw [hpow_neg, mul_pow, pow_succ (-1 : ℂ) r]
      ring
    rw [hts] at h
    refine h.congr_fun fun r => ?_
    have hpow_neg : (-(z * w)) ^ (r + 1) = (-1 : ℂ) ^ (r + 1) * z ^ (r + 1) * w ^ (r + 1) := by
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
      ring
    rw [hpow_neg, pow_add (-1 : ℂ) r 2]
    ring
  have hsum_m : ∀ m ∈ Finset.Icc 1 N,
      HasSum (fun r : ℕ => (if m ∣ r + 1 then (m : ℂ) * c m z / ((r : ℂ) + 1) else 0) * w ^ (r + 1))
        (c m z * ∑' k : ℕ, w ^ (m * (k + 1)) / ((k : ℂ) + 1)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hwm : ‖w ^ m‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg w) hw1 (by omega)
    have hsk : HasSum (fun k : ℕ => c m z * ((w ^ m) ^ (k + 1) / ((k : ℂ) + 1)))
        (c m z * ∑' k : ℕ, w ^ (m * (k + 1)) / ((k : ℂ) + 1)) := by
      have h := (summable_logSeries hwm).hasSum.mul_left (c m z)
      have hts : (∑' k : ℕ, (w ^ m) ^ (k + 1) / ((k : ℂ) + 1)) =
          ∑' k : ℕ, w ^ (m * (k + 1)) / ((k : ℂ) + 1) :=
        tsum_congr fun k => by rw [← pow_mul]
      rwa [hts] at h
    let φ : ℕ → ℕ := fun k => m * (k + 1) - 1
    have hinj : Function.Injective φ := by
      intro k₁ k₂ hk
      have h1 : 1 ≤ m * (k₁ + 1) := Nat.mul_pos hm1 (Nat.succ_pos k₁)
      have h2 : 1 ≤ m * (k₂ + 1) := Nat.mul_pos hm1 (Nat.succ_pos k₂)
      dsimp [φ] at hk
      have : m * (k₁ + 1) = m * (k₂ + 1) := by omega
      have := mul_left_cancel₀ (by omega : m ≠ 0) this
      omega
    rw [← hinj.hasSum_iff]
    · refine hsk.congr_fun fun k => ?_
      dsimp only [Function.comp_apply]
      have h1 : 1 ≤ m * (k + 1) := Nat.mul_pos hm1 (Nat.succ_pos k)
      have hφ1 : φ k + 1 = m * (k + 1) := by dsimp [φ]; omega
      have hdvd : m ∣ φ k + 1 := ⟨k + 1, hφ1⟩
      rw [if_pos hdvd, hφ1, ← pow_mul]
      have hφ1c : ((φ k : ℂ) + 1) = (m : ℂ) * ((k : ℂ) + 1) := by
        have h' : ((φ k + 1 : ℕ) : ℂ) = ((m * (k + 1) : ℕ) : ℂ) := by rw [hφ1]
        push_cast at h'
        exact h'
      rw [hφ1c]
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk0 : ((k : ℂ) + 1) ≠ 0 := by
        have : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [this]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      field_simp [hm0, hk0]
    · intro r hr
      by_cases hdvd : m ∣ r + 1
      · exfalso
        rcases hdvd with ⟨q, hq⟩
        have hq0 : q ≠ 0 := fun h => by rw [h, mul_zero] at hq; omega
        refine hr ⟨q - 1, ?_⟩
        dsimp [φ]
        have : m * (q - 1 + 1) = r + 1 := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0)]; exact hq.symm
        omega
      · simp [hdvd]
  have hsum_fin := hasSum_sum hsum_m
  have hsub := hsum_alt.sub hsum_fin
  refine hsub.congr_fun fun r => ?_
  dsimp [logH_coeff]
  have hfilt : ∑ m ∈ (Finset.Icc 1 N).filter (· ∣ r + 1), (m : ℂ) * c m z =
      ∑ m ∈ Finset.Icc 1 N, if m ∣ r + 1 then (m : ℂ) * c m z else 0 := Finset.sum_filter _ _
  have hfilt2 : ∑ m ∈ Finset.Icc 1 N, (if m ∣ r + 1 then (m : ℂ) * c m z / ((r : ℂ) + 1) else 0) =
      (∑ m ∈ Finset.Icc 1 N, if m ∣ r + 1 then (m : ℂ) * c m z else 0) / ((r : ℂ) + 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  rw [← Finset.sum_mul, hfilt2, ← hfilt]
  push_cast
  ring

private lemma norm_logH_le {N : ℕ} {z w : ℂ} (hw : ‖w‖ < (2 * max ‖z‖ 1)⁻¹) :
    ‖logH N z w‖ ≤ 2 * (N + 1 : ℝ) * (max ‖z‖ 1) ^ (N + 1) * ‖w‖ ^ (N + 1) := by
  have hM1 : 1 ≤ max ‖z‖ 1 := le_max_right _ _
  have hM_pos : 0 < max ‖z‖ 1 := lt_of_lt_of_le zero_lt_one hM1
  have hs := hasSum_logH (N := N) hw
  have heq : logH N z w = ∑' j : ℕ, logH_coeff N z (N + 1 + j) * w ^ (N + 1 + j) := by
    have h0 : logH N z w = ∑' r : ℕ, logH_coeff N z (r + 1) * w ^ (r + 1) := hs.tsum_eq.symm
    rw [h0]
    have hrew : (fun r : ℕ => logH_coeff N z (r + 1) * w ^ (r + 1)) =
        fun r : ℕ => if r < N then 0 else logH_coeff N z (r + 1) * w ^ (r + 1) := by
      ext r
      split_ifs with hr
      · rw [logH_coeff_eq_zero z (Nat.succ_pos r) hr, zero_mul]
      · rfl
    rw [hrew]
    have hs_tail : Summable (fun j : ℕ => logH_coeff N z (N + 1 + j) * w ^ (N + 1 + j)) := by
      have hs0 := hs.summable.comp_injective (add_left_injective N)
      refine hs0.congr fun j => ?_
      dsimp only [Function.comp_apply]
      have h1 : j + N + 1 = N + 1 + j := by omega
      rw [h1]
    have hshift : HasSum (fun r : ℕ => if r < N then 0 else logH_coeff N z (r + 1) * w ^ (r + 1))
        (∑' j : ℕ, logH_coeff N z (N + 1 + j) * w ^ (N + 1 + j)) := by
      rw [← Function.Injective.hasSum_iff (add_left_injective N)]
      · refine hs_tail.hasSum.congr_fun fun j => ?_
        dsimp only [Function.comp_apply]
        rw [if_neg (by omega)]
        have h1 : j + N + 1 = N + 1 + j := by omega
        rw [h1]
      · intro r hr
        split_ifs with hlt
        · rfl
        · exfalso; apply hr; refine ⟨r - N, ?_⟩; dsimp only; omega
    exact hshift.tsum_eq
  rw [heq]
  have hgeom_sum : HasSum (fun j : ℕ => (2⁻¹ : ℝ) ^ j) 2 := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
    have h2 : (1 - (2⁻¹ : ℝ))⁻¹ = 2 := by norm_num
    rwa [h2] at hg
  have hbound_sum : Summable (fun j : ℕ =>
      ((N + 1 : ℝ) * (max ‖z‖ 1) ^ (N + 1) * ‖w‖ ^ (N + 1)) * (2⁻¹ : ℝ) ^ j) :=
    hgeom_sum.summable.mul_left _
  have hnorm_sum : Summable (fun j : ℕ => ‖logH_coeff N z (N + 1 + j) * w ^ (N + 1 + j)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hbound_sum
    rw [norm_mul, norm_pow]
    calc
      ‖logH_coeff N z (N + 1 + j)‖ * ‖w‖ ^ (N + 1 + j)
          ≤ ((N + 1 : ℝ) * (max ‖z‖ 1) ^ (N + 1 + j)) * ‖w‖ ^ (N + 1 + j) := by
            gcongr
            exact norm_logH_coeff_le z (by omega)
      _ = ((N + 1 : ℝ) * (max ‖z‖ 1) ^ (N + 1) * ‖w‖ ^ (N + 1)) * (max ‖z‖ 1 * ‖w‖) ^ j := by
            rw [pow_add, pow_add, mul_pow]; ring
      _ ≤ ((N + 1 : ℝ) * (max ‖z‖ 1) ^ (N + 1) * ‖w‖ ^ (N + 1)) * (2⁻¹ : ℝ) ^ j := by
            gcongr
            calc
              max ‖z‖ 1 * ‖w‖ ≤ max ‖z‖ 1 * (2 * max ‖z‖ 1)⁻¹ := mul_le_mul_of_nonneg_left hw.le hM_pos.le
              _ = 2⁻¹ := by field_simp [hM_pos.ne']
  calc
    ‖∑' j : ℕ, logH_coeff N z (N + 1 + j) * w ^ (N + 1 + j)‖
        ≤ ∑' j : ℕ, ‖logH_coeff N z (N + 1 + j) * w ^ (N + 1 + j)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j : ℕ, ((N + 1 : ℝ) * (max ‖z‖ 1) ^ (N + 1) * ‖w‖ ^ (N + 1)) * (2⁻¹ : ℝ) ^ j := by
          refine hnorm_sum.tsum_le_tsum (fun j => ?_) hbound_sum
          rw [norm_mul, norm_pow]
          calc
            ‖logH_coeff N z (N + 1 + j)‖ * ‖w‖ ^ (N + 1 + j)
                ≤ ((N + 1 : ℝ) * (max ‖z‖ 1) ^ (N + 1 + j)) * ‖w‖ ^ (N + 1 + j) := by
                  gcongr
                  exact norm_logH_coeff_le z (by omega)
            _ = ((N + 1 : ℝ) * (max ‖z‖ 1) ^ (N + 1) * ‖w‖ ^ (N + 1)) * (max ‖z‖ 1 * ‖w‖) ^ j := by
                  rw [pow_add, pow_add, mul_pow]; ring
            _ ≤ ((N + 1 : ℝ) * (max ‖z‖ 1) ^ (N + 1) * ‖w‖ ^ (N + 1)) * (2⁻¹ : ℝ) ^ j := by
                  gcongr
                  calc
                    max ‖z‖ 1 * ‖w‖ ≤ max ‖z‖ 1 * (2 * max ‖z‖ 1)⁻¹ := mul_le_mul_of_nonneg_left hw.le hM_pos.le
                    _ = 2⁻¹ := by field_simp [hM_pos.ne']
    _ = 2 * (N + 1 : ℝ) * (max ‖z‖ 1) ^ (N + 1) * ‖w‖ ^ (N + 1) := by
          rw [tsum_mul_left, hgeom_sum.tsum_eq]
          ring

/-! ## Piece C: F_z Dirichlet series, Euler product, and holomorphicity on Re(s) > 1 -/

private lemma F_term_zero (z s : ℂ) : F_term z s 0 = 0 := if_pos rfl

private lemma F_term_one (z s : ℂ) : F_term z s 1 = 1 := by
  dsimp only [F_term]
  rw [if_neg one_ne_zero]
  have hm : ArithmeticFunction.moebius 1 = 1 := ArithmeticFunction.isMultiplicative_moebius.map_one
  rw [hm, Int.natAbs_one, Nat.cast_one, ArithmeticFunction.cardDistinctFactors_one,
    pow_zero, one_mul, one_mul, Complex.one_cpow]

private lemma F_term_mul_coprime (z s : ℂ) {m n : ℕ} (hcop : m.Coprime n) :
    F_term z s (m * n) = F_term z s m * F_term z s n := by
  by_cases hm : m = 0
  · subst hm; simp [F_term]
  by_cases hn : n = 0
  · subst hn; simp [F_term]
  have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm hn
  simp only [F_term, if_neg hm, if_neg hn, if_neg hmn]
  have hmob : ((ArithmeticFunction.moebius (m * n)).natAbs : ℂ) =
      ((ArithmeticFunction.moebius m).natAbs : ℂ) * ((ArithmeticFunction.moebius n).natAbs : ℂ) := by
    have hmul := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    rw [hmul, Int.natAbs_mul]
    push_cast
    rfl
  have hcard : ArithmeticFunction.cardDistinctFactors (m * n) =
      ArithmeticFunction.cardDistinctFactors m + ArithmeticFunction.cardDistinctFactors n :=
    ArithmeticFunction.cardDistinctFactors_mul hcop
  have hpow : ((m * n : ℕ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
    rw [Nat.cast_mul]
    exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) (-s)
  rw [hmob, hcard, pow_add, hpow]
  ring

private lemma summable_norm_F_term (z : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ‖F_term z (σ : ℂ) n‖) := by
  have hsum_zeta : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
    have h := Real.summable_nat_rpow_inv.mpr hσ
    refine h.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have hbound : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, ‖F_term z (σ : ℂ) n‖ ≤ Real.exp (‖z‖ * ∑' n : ℕ, (n : ℝ) ^ (-σ)) := by
    intro M
    let S : Finset ℕ := M.primesBelow
    let S₁ : Finset ℕ := (Finset.range M).filter (fun n => 0 < n ∧ Squarefree n)
    have hsf_eq : ∀ n ∈ S₁,
        ‖F_term z (σ : ℂ) n‖ = ∏ p ∈ n.primeFactors, (‖z‖ * (p : ℝ) ^ (-σ)) := by
      intro n hn
      simp only [S₁, Finset.mem_filter, Finset.mem_range] at hn
      have hn0 : n ≠ 0 := hn.2.1.ne'
      have hsf : Squarefree n := hn.2.2
      simp only [F_term, if_neg hn0, norm_mul, norm_pow, Complex.norm_natCast]
      have hmob1 : (ArithmeticFunction.moebius n).natAbs = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
        simp
      have hcard : ArithmeticFunction.cardDistinctFactors n = n.primeFactors.card := by
        rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
      have hnpow : ‖(n : ℂ) ^ (-(σ : ℂ))‖ = (n : ℝ) ^ (-σ) := by
        rw [Complex.norm_natCast_cpow_of_pos hn.2.1, Complex.neg_re, Complex.ofReal_re]
      have hnprod : n = ∏ p ∈ n.primeFactors, p := by
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hle : n.factorization p ≤ 1 := hsf.natFactorization_le_one p
        have hpos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd
          (Nat.prime_of_mem_primeFactors hp) hn0 (Nat.dvd_of_mem_primeFactors hp)
        have : n.factorization p = 1 := by omega
        rw [this, pow_one]
      have hprpow : (n : ℝ) ^ (-σ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (-σ) := by
        conv_lhs => rw [hnprod]
        push_cast
        exact (Real.finsetProd_rpow n.primeFactors (fun p => (p : ℝ))
          (fun p _ => Nat.cast_nonneg p) (-σ)).symm
      rw [hmob1, Nat.cast_one, one_mul, hcard, hnpow, hprpow, Finset.prod_mul_distrib, Finset.prod_const]
    have hsplit : ∑ n ∈ Finset.range M, ‖F_term z (σ : ℂ) n‖ =
        ∑ n ∈ S₁, ‖F_term z (σ : ℂ) n‖ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs with hn
      · rfl
      · by_cases hn0 : n = 0
        · simp [hn0, F_term]
        · have hnsf : ¬ Squarefree n := fun h => hn ⟨Nat.pos_of_ne_zero hn0, h⟩
          have hmob0 : ArithmeticFunction.moebius n = 0 := by
            by_contra hne
            exact hnsf (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)
          simp [F_term, hn0, hmob0]
    rw [hsplit]
    have hsum_eq_img : ∑ n ∈ S₁, ‖F_term z (σ : ℂ) n‖ =
        ∑ t ∈ S₁.image Nat.primeFactors, ∏ p ∈ t, (‖z‖ * (p : ℝ) ^ (-σ)) := by
      have heq1 : ∑ n ∈ S₁, ‖F_term z (σ : ℂ) n‖ =
          ∑ n ∈ S₁, ∏ p ∈ n.primeFactors, (‖z‖ * (p : ℝ) ^ (-σ)) :=
        Finset.sum_congr rfl hsf_eq
      rw [heq1, Finset.sum_image]
      intro n₁ hn₁ n₂ hn₂ hpf
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
      have hnprod : ∀ n, 0 < n → Squarefree n → n = ∏ p ∈ n.primeFactors, p := fun n hpos hsf => by
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hpos.ne']
        refine Finset.prod_congr rfl fun p hp => ?_
        have hle := hsf.natFactorization_le_one p
        have hppos := Nat.Prime.factorization_pos_of_dvd
          (Nat.prime_of_mem_primeFactors hp) hpos.ne' (Nat.dvd_of_mem_primeFactors hp)
        have : n.factorization p = 1 := by omega
        rw [this, pow_one]
      rw [hnprod n₁ hn₁.2.1 hn₁.2.2, hnprod n₂ hn₂.2.1 hn₂.2.2, hpf]
    have hsub_pow : S₁.image Nat.primeFactors ⊆ S.powerset := by
      intro t ht
      rw [Finset.mem_image] at ht
      rcases ht with ⟨n, hn, rfl⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_powerset]
      intro p hp
      rw [Nat.mem_primesBelow]
      exact ⟨lt_of_le_of_lt (Nat.le_of_mem_primeFactors hp) hn.1, Nat.prime_of_mem_primeFactors hp⟩
    calc
      ∑ n ∈ S₁, ‖F_term z (σ : ℂ) n‖
          = ∑ t ∈ S₁.image Nat.primeFactors, ∏ p ∈ t, (‖z‖ * (p : ℝ) ^ (-σ)) := hsum_eq_img
      _ ≤ ∑ t ∈ S.powerset, ∏ p ∈ t, (‖z‖ * (p : ℝ) ^ (-σ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_pow fun _ _ _ =>
              Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ p ∈ S, (1 + ‖z‖ * (p : ℝ) ^ (-σ)) := (Finset.prod_one_add _).symm
      _ ≤ ∏ p ∈ S, Real.exp (‖z‖ * (p : ℝ) ^ (-σ)) := by
            refine Finset.prod_le_prod (fun _ _ => by positivity) fun p _ => ?_
            linarith [Real.add_one_le_exp (‖z‖ * (p : ℝ) ^ (-σ))]
      _ = Real.exp (∑ p ∈ S, ‖z‖ * (p : ℝ) ^ (-σ)) := (Real.exp_sum S _).symm
      _ ≤ Real.exp (‖z‖ * ∑' n : ℕ, (n : ℝ) ^ (-σ)) := by
            apply Real.exp_le_exp.mpr
            rw [← Finset.mul_sum]
            gcongr
            exact hsum_zeta.sum_le_tsum S (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact summable_of_sum_range_le (fun _ => norm_nonneg _) hbound

private lemma norm_F_term_eq (z s : ℂ) (n : ℕ) :
    ‖F_term z s n‖ = ‖F_term z (s.re : ℂ) n‖ := by
  by_cases hn : n = 0
  · subst hn; dsimp only [F_term]; rw [if_pos rfl, if_pos rfl, norm_zero]
  · simp only [F_term, if_neg hn, norm_mul, norm_pow]
    congr 1
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.neg_re, Complex.neg_re, Complex.ofReal_re]

private lemma summable_F_term (z s : ℂ) (hs : 1 < s.re) : Summable (F_term z s) := by
  refine Summable.of_norm ?_
  exact (summable_norm_F_term z hs).congr fun n => (norm_F_term_eq z s n).symm

private lemma tsum_F_term_prime_pow (z s : ℂ) (p : ℕ) (hp : Nat.Prime p) :
    (∑' e : ℕ, F_term z s (p ^ e)) = 1 + z * (p : ℂ) ^ (-s) := by
  have h1 : ∀ e : ℕ, 2 ≤ e → F_term z s (p ^ e) = 0 := by
    intro e he
    have hp0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
    have hnsf : ¬ Squarefree (p ^ e) := by
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
      intro h; omega
    have hmob0 : ArithmeticFunction.moebius (p ^ e) = 0 := by
      by_contra hne
      exact hnsf (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)
    dsimp only [F_term]
    rw [if_neg hp0, hmob0, Int.natAbs_zero, Nat.cast_zero, zero_mul, zero_mul]
  have hs0 : HasSum (fun e : ℕ => F_term z s (p ^ e)) (F_term z s 1 + F_term z s p) := by
    have hfin : (∑ e ∈ Finset.range 2, F_term z s (p ^ e)) = F_term z s 1 + F_term z s p := by
      simp [Finset.sum_range_succ]
    rw [← hfin]
    refine hasSum_sum_of_ne_finset_zero fun e he => ?_
    simp only [Finset.mem_range, not_lt] at he
    exact h1 e he
  rw [hs0.tsum_eq, F_term_one]
  congr 1
  dsimp only [F_term]
  rw [if_neg hp.ne_zero]
  have hmobp : ((ArithmeticFunction.moebius p).natAbs : ℂ) = 1 := by
    rw [ArithmeticFunction.moebius_apply_prime hp]; norm_num
  have hcardp : ArithmeticFunction.cardDistinctFactors p = 1 := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactorsList_prime hp]
    simp only [List.dedup_cons_of_notMem, List.not_mem_nil, List.dedup_nil, List.length_singleton,
      not_false_eq_true]
  rw [hmobp, hcardp, one_mul, pow_one]

private lemma tendsto_F_primesBelow (z s : ℂ) (hs : 1 < s.re) :
    Filter.Tendsto (fun n : ℕ => ∏ p ∈ n.primesBelow, (1 + z * (p : ℂ) ^ (-s)))
      Filter.atTop (nhds (F z s)) := by
  have hnorm : Summable (fun n => ‖F_term z s n‖) :=
    (summable_norm_F_term z hs).congr fun n => (norm_F_term_eq z s n).symm
  have h := EulerProduct.eulerProduct (F_term_one z s) (fun hcop => F_term_mul_coprime z s hcop)
    hnorm (F_term_zero z s)
  refine h.congr fun n => ?_
  refine Finset.prod_congr rfl fun p hp => ?_
  exact tsum_F_term_prime_pow z s p (Nat.prime_of_mem_primesBelow hp)

private lemma hasProd_of_hasSum_cexp {ι : Type*} (g : ι → ℂ) (hg : Summable g) :
    HasProd (fun i => Complex.exp (g i)) (Complex.exp (∑' i, g i)) := by
  change Filter.Tendsto (fun s : Finset ι => ∏ i ∈ s, Complex.exp (g i)) Filter.atTop
    (nhds (Complex.exp (∑' i, g i)))
  have heq : (fun s : Finset ι => ∏ i ∈ s, Complex.exp (g i)) =
      fun s : Finset ι => Complex.exp (∑ i ∈ s, g i) := by
    ext s; exact (Complex.exp_sum s g).symm
  rw [heq]
  exact Complex.continuous_exp.continuousAt.tendsto.comp hg.hasSum

private lemma hasProd_primes_of_tendsto_primesBelow {u : Nat.Primes → ℂ} {L : ℂ}
    (hu_sum : Summable (fun p : Nat.Primes => ‖u p‖))
    (h_tend : Filter.Tendsto (fun n : ℕ => ∏ p ∈ n.primesBelow,
        (if h : Nat.Prime p then 1 + u ⟨p, h⟩ else 1)) Filter.atTop (nhds L)) :
    HasProd (fun p : Nat.Primes => 1 + u p) L := by
  have h0 : Filter.Tendsto (fun p : Nat.Primes => ‖u p‖) Filter.cofinite (nhds 0) :=
    hu_sum.tendsto_cofinite_zero
  have hfin : {p : Nat.Primes | 2⁻¹ ≤ ‖u p‖}.Finite := by
    have hev : ∀ᶠ p : Nat.Primes in Filter.cofinite, ‖u p‖ < 2⁻¹ :=
      h0.eventually (gt_mem_nhds (by norm_num))
    simpa [Filter.eventually_cofinite, not_lt] using hev
  let S₀ : Finset Nat.Primes := hfin.toFinset
  let g : Nat.Primes → ℂ := fun p =>
    if p ∈ S₀ then 0 else ∑' k : ℕ, (-1 : ℂ) ^ k * (u p) ^ (k + 1) / ((k : ℂ) + 1)
  have hg_sum : Summable g := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (hu_sum.mul_left 2)
    dsimp [g]
    split_ifs with hp
    · rw [norm_zero]; positivity
    · have hp_lt : ‖u p‖ < 2⁻¹ := by
        by_contra hle
        exact hp (hfin.mem_toFinset.mpr (not_lt.mp hle))
      have hgeom : HasSum (fun k : ℕ => (2⁻¹ : ℝ) ^ k) 2 := by
        have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
        have h2 : (1 - (2⁻¹ : ℝ))⁻¹ = 2 := by norm_num
        rwa [h2] at hg
      have hser_bound : Summable (fun k : ℕ => ‖u p‖ * (2⁻¹ : ℝ) ^ k) :=
        hgeom.summable.mul_left _
      have hser_norm : Summable (fun k : ℕ => ‖(-1 : ℂ) ^ k * (u p) ^ (k + 1) / ((k : ℂ) + 1)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hser_bound
        rw [norm_div, norm_mul, norm_pow, norm_pow]
        have hone : ‖(-1 : ℂ)‖ = 1 := by simp
        rw [hone, one_pow, one_mul]
        have hk1 : (1 : ℝ) ≤ ‖((k : ℂ) + 1)‖ := by
          have : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact_mod_cast Nat.succ_pos k
        calc
          ‖u p‖ ^ (k + 1) / ‖((k : ℂ) + 1)‖ ≤ ‖u p‖ ^ (k + 1) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hk1
          _ = ‖u p‖ * ‖u p‖ ^ k := by rw [div_one, pow_succ']
          _ ≤ ‖u p‖ * (2⁻¹ : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp_lt.le k) (norm_nonneg _)
      calc
        ‖∑' k : ℕ, (-1 : ℂ) ^ k * (u p) ^ (k + 1) / ((k : ℂ) + 1)‖
            ≤ ∑' k : ℕ, ‖(-1 : ℂ) ^ k * (u p) ^ (k + 1) / ((k : ℂ) + 1)‖ := norm_tsum_le_tsum_norm hser_norm
        _ ≤ ∑' k : ℕ, ‖u p‖ * (2⁻¹ : ℝ) ^ k := by
              refine hser_norm.tsum_le_tsum (fun k => ?_) hser_bound
              rw [norm_div, norm_mul, norm_pow, norm_pow]
              have hone : ‖(-1 : ℂ)‖ = 1 := by simp
              rw [hone, one_pow, one_mul]
              have hk1 : (1 : ℝ) ≤ ‖((k : ℂ) + 1)‖ := by
                have : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
                rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
                exact_mod_cast Nat.succ_pos k
              calc
                ‖u p‖ ^ (k + 1) / ‖((k : ℂ) + 1)‖ ≤ ‖u p‖ ^ (k + 1) / 1 :=
                  div_le_div_of_nonneg_left (by positivity) zero_lt_one hk1
                _ = ‖u p‖ * ‖u p‖ ^ k := by rw [div_one, pow_succ']
                _ ≤ ‖u p‖ * (2⁻¹ : ℝ) ^ k :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp_lt.le k) (norm_nonneg _)
        _ = 2 * ‖u p‖ := by rw [tsum_mul_left, hgeom.tsum_eq]; ring
  have hp1 : HasProd (fun p : Nat.Primes => Complex.exp (g p)) (Complex.exp (∑' p, g p)) :=
    hasProd_of_hasSum_cexp g hg_sum
  let h : Nat.Primes → ℂ := fun p => if p ∈ S₀ then 1 + u p else 1
  have hp2 : HasProd h (∏ p ∈ S₀, (1 + u p)) := by
    change Filter.Tendsto (fun s : Finset Nat.Primes => ∏ p ∈ s, h p) Filter.atTop (nhds _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop S₀] with s hs
    rw [← Finset.prod_subset hs fun p _ hpnot => if_neg hpnot]
    exact Finset.prod_congr rfl fun p hp => (if_pos hp).symm
  have hprod_mul := hp1.mul hp2
  have hfun_eq : (fun p : Nat.Primes => Complex.exp (g p) * h p) = fun p : Nat.Primes => 1 + u p := by
    ext p
    dsimp [g, h]
    split_ifs with hp
    · simp
    · rw [mul_one]
      have hp_lt : ‖u p‖ < 1 := by
        have : ‖u p‖ < 2⁻¹ := by
          by_contra hle
          exact hp (hfin.mem_toFinset.mpr (not_lt.mp hle))
        linarith
      exact exp_altLogSeries_eq hp_lt
  rw [hfun_eq] at hprod_mul
  have h_tend2 : Filter.Tendsto (fun n : ℕ => ∏ p ∈ n.primesBelow,
      (if h : Nat.Prime p then 1 + u ⟨p, h⟩ else 1)) Filter.atTop
      (nhds (Complex.exp (∑' p, g p) * ∏ p ∈ S₀, (1 + u p))) := by
    let ψ : ℕ → Finset Nat.Primes := fun n =>
      n.primesBelow.attach.map
        ⟨fun (p : {x // x ∈ n.primesBelow}) => (⟨p.1, Nat.prime_of_mem_primesBelow p.2⟩ : Nat.Primes),
         fun p q hpq => Subtype.ext (congrArg (fun x : Nat.Primes => (x : ℕ)) hpq)⟩
    have hψ_tend : Filter.Tendsto ψ Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro s
      let M : ℕ := (s.sup (fun p => (p : ℕ))) + 1
      refine ⟨M, fun n hn p hp => ?_⟩
      simp only [ψ, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
      refine ⟨p.1, Nat.mem_primesBelow.mpr
        ⟨lt_of_le_of_lt (Finset.le_sup (f := fun p : Nat.Primes => (p : ℕ)) hp) hn, p.2⟩,
        Subtype.ext rfl⟩
    have hcomp := hprod_mul.comp hψ_tend
    refine hcomp.congr fun n => ?_
    dsimp only [Function.comp_apply, ψ]
    rw [Finset.prod_map]
    calc
      ∏ x ∈ n.primesBelow.attach, (1 + u ⟨x.1, Nat.prime_of_mem_primesBelow x.2⟩)
          = ∏ x ∈ n.primesBelow.attach, (if h : Nat.Prime x.1 then 1 + u ⟨x.1, h⟩ else 1) := by
            refine Finset.prod_congr rfl fun x _ => ?_
            rw [dif_pos (Nat.prime_of_mem_primesBelow x.2)]
      _ = ∏ p ∈ n.primesBelow, (if h : Nat.Prime p then 1 + u ⟨p, h⟩ else 1) :=
            Finset.prod_attach n.primesBelow (fun p => if h : Nat.Prime p then 1 + u ⟨p, h⟩ else 1)
  rw [tendsto_nhds_unique h_tend2 h_tend] at hprod_mul
  exact hprod_mul

private lemma hasProd_F (z s : ℂ) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => 1 + z * (p : ℂ) ^ (-s)) (F z s) := by
  refine hasProd_primes_of_tendsto_primesBelow (u := fun p : Nat.Primes => z * (p : ℂ) ^ (-s)) ?_ ?_
  · have hsum_zeta : Summable (fun n : ℕ => ‖z‖ * (n : ℝ) ^ (-s.re)) := by
      have h := (Real.summable_nat_rpow_inv.mpr hs).mul_left ‖z‖
      refine h.congr fun n => ?_
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
    have hinj : Function.Injective (fun p : Nat.Primes => (p : ℕ)) := Subtype.val_injective
    refine (hsum_zeta.comp_injective hinj).congr fun p => ?_
    dsimp only [Function.comp_apply]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.2.pos]
    simp
  · refine (tendsto_F_primesBelow z s hs).congr fun n => ?_
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [dif_pos (Nat.prime_of_mem_primesBelow hp)]

private lemma analyticOnNhd_F (z : ℂ) :
    AnalyticOnNhd ℂ (F z) {s : ℂ | 1 < s.re} := by
  have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro s hs
  obtain ⟨σ, h1σ, hσs⟩ := exists_between (show (1 : ℝ) < s.re from hs)
  let U : Set ℂ := {w : ℂ | σ < w.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hu : Summable (fun n : ℕ => ‖F_term z (σ : ℂ) n‖) := summable_norm_F_term z h1σ
  have htu : TendstoUniformlyOn (fun (t : Finset ℕ) (w : ℂ) => ∑ n ∈ t, F_term z w n) (F z) Filter.atTop
      {w : ℂ | σ ≤ w.re} := by
    refine tendstoUniformlyOn_tsum hu fun n w hw => ?_
    by_cases hn : n = 0
    · simp [F_term, hn]
    · simp only [F_term, if_neg hn, norm_mul, norm_pow]
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [Complex.norm_natCast_cpow_of_pos hpos, Complex.norm_natCast_cpow_of_pos hpos]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos : (1 : ℝ) ≤ (n : ℝ)) ?_
      rw [Complex.neg_re, Complex.neg_re, Complex.ofReal_re]
      linarith [show σ ≤ w.re from hw]
  have htlu : TendstoLocallyUniformlyOn (fun (t : Finset ℕ) (w : ℂ) => ∑ n ∈ t, F_term z w n) (F z) Filter.atTop U :=
    (htu.mono fun w (hw : σ < w.re) => show σ ≤ w.re from hw.le).tendstoLocallyUniformlyOn
  have hdiffU : DifferentiableOn ℂ (F z) U := by
    refine htlu.differentiableOn ?_ hUopen
    refine Filter.Eventually.of_forall fun t w _ => ?_
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.fun_sum fun n _ => ?_
    by_cases hn : n = 0
    · simp [F_term, hn]
    · simp only [F_term, if_neg hn]
      refine DifferentiableAt.const_mul ?_ _
      exact DifferentiableAt.const_cpow (differentiableAt_id : DifferentiableAt ℂ id w).neg
        (Or.inl (Nat.cast_ne_zero.mpr hn))
  exact (hdiffU.differentiableAt (hUopen.mem_nhds hσs)).differentiableWithinAt

/-! ## Piece D: H_{N,z}, zetaLog, Estermann-Dahlquist factorization, integer z, special values -/

private lemma summable_primes_rpow_neg {α : ℝ} (hα : 1 < α) :
    Summable (fun p : Nat.Primes => ((p : ℝ) ^ (-α))) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-α)) := by
    refine (Real.summable_nat_rpow_inv.mpr hα).congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  exact h.comp_injective Subtype.val_injective

private lemma logTerm_eq_logSeries (p : Nat.Primes) {m : ℕ} (_hm : 1 ≤ m) (s : ℂ) :
    logTerm p m s = ∑' k : ℕ, ((p : ℂ) ^ (-s)) ^ (m * (k + 1)) / ((k : ℂ) + 1) := by
  dsimp [logTerm]
  congr 1
  ext k
  congr 1
  rw [← Complex.cpow_nat_mul]
  congr 1
  push_cast
  ring

private lemma summable_logTerm (p : Nat.Primes) {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ => (p : ℂ) ^ (-((m : ℂ) * ((k : ℂ) + 1) * s)) / ((k : ℂ) + 1)) := by
  have hpw : ‖((p : ℂ) ^ (-s)) ^ m‖ < 1 := by
    rw [norm_pow, Complex.norm_natCast_cpow_of_pos p.2.pos]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.one_lt
    have hlt1 : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by simpa using hs)
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using pow_lt_one₀ (by positivity) hlt1 (by omega)
  have h := summable_logSeries hpw
  refine h.congr fun k => ?_
  congr 1
  rw [← pow_mul, ← Complex.cpow_nat_mul]
  congr 1
  push_cast
  ring

private lemma analyticOnNhd_logTerm (p : Nat.Primes) {m : ℕ} (hm : 1 ≤ m) :
    AnalyticOnNhd ℂ (logTerm p m) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | (0 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro s hs
  obtain ⟨σ, h0σ, hσs⟩ := exists_between (show (0 : ℝ) < s.re from hs)
  let U : Set ℂ := {w : ℂ | σ < w.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let q : ℝ := (p : ℝ) ^ (-(m : ℝ) * σ)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.one_lt
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by
    have : (0 : ℝ) < (m : ℝ) * σ := mul_pos (by exact_mod_cast hm) h0σ
    linarith)
  have hu : Summable (fun k : ℕ => q ^ (k + 1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_right q
  have htu : TendstoUniformlyOn
      (fun (t : Finset ℕ) (w : ℂ) =>
        ∑ k ∈ t, (p : ℂ) ^ (-((m : ℂ) * ((k : ℂ) + 1) * w)) / ((k : ℂ) + 1))
      (logTerm p m) Filter.atTop {w : ℂ | σ ≤ w.re} := by
    refine tendstoUniformlyOn_tsum hu fun k w hw => ?_
    rw [norm_div, Complex.norm_natCast_cpow_of_pos p.2.pos]
    have hre : (-((m : ℂ) * ((k : ℂ) + 1) * w)).re = -((m : ℝ) * ((k : ℝ) + 1) * w.re) := by
      have h1 : ((m : ℂ) * ((k : ℂ) + 1)) = (((m : ℝ) * ((k : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
      rw [neg_mul_eq_mul_neg, h1, Complex.re_ofReal_mul, Complex.neg_re]
      ring
    rw [hre]
    have hk1 : (1 : ℝ) ≤ ‖((k : ℂ) + 1)‖ := by
      have : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_pos k
    have hpow_le : (p : ℝ) ^ (-((m : ℝ) * ((k : ℝ) + 1) * w.re)) ≤ q ^ (k + 1) := by
      have hqpow : q ^ (k + 1) = (p : ℝ) ^ (-((m : ℝ) * ((k : ℝ) + 1) * σ)) := by
        dsimp [q]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        ring
      rw [hqpow]
      refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
      have hw' : σ ≤ w.re := hw
      have hm0 : (0 : ℝ) ≤ (m : ℝ) * ((k : ℝ) + 1) := by positivity
      nlinarith
    calc
      (p : ℝ) ^ (-((m : ℝ) * ((k : ℝ) + 1) * w.re)) / ‖((k : ℂ) + 1)‖
          ≤ (p : ℝ) ^ (-((m : ℝ) * ((k : ℝ) + 1) * w.re)) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hk1
      _ = (p : ℝ) ^ (-((m : ℝ) * ((k : ℝ) + 1) * w.re)) := div_one _
      _ ≤ q ^ (k + 1) := hpow_le
  have htlu := (htu.mono fun w (hw : σ < w.re) => show σ ≤ w.re from hw.le).tendstoLocallyUniformlyOn
  have hdiffU : DifferentiableOn ℂ (logTerm p m) U := by
    refine htlu.differentiableOn ?_ hUopen
    refine Filter.Eventually.of_forall fun t w _ => ?_
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.fun_sum fun k _ => ?_
    refine DifferentiableAt.div_const ?_ _
    refine DifferentiableAt.const_cpow ?_ (Or.inl (Nat.cast_ne_zero.mpr p.2.ne_zero))
    exact ((differentiableAt_id : DifferentiableAt ℂ id w).const_mul _).neg
  exact (hdiffU.differentiableAt (hUopen.mem_nhds hσs)).differentiableWithinAt

private lemma hasProd_and_eq_H_near {N : ℕ} (hN : 1 ≤ N) (z : ℂ) {σ₀ : ℝ}
    (hσ₀ : 1 / ((N : ℝ) + 1) < σ₀) :
    ∃ S₀ : Finset Nat.Primes,
      (∀ p : Nat.Primes, p ∉ S₀ → ∀ s : ℂ, σ₀ ≤ s.re →
        ‖(p : ℂ) ^ (-s)‖ < (2 * max ‖z‖ 1)⁻¹) ∧
      (∀ s : ℂ, σ₀ ≤ s.re →
        HasProd (H_factor N z s)
          ((∏ p ∈ S₀, H_factor N z s p) *
            Complex.exp (∑' p : Nat.Primes, if p ∈ S₀ then 0 else logH N z ((p : ℂ) ^ (-s))))) ∧
      DifferentiableOn ℂ (H N z) {s : ℂ | σ₀ < s.re} := by
  have hσ₀_pos : 0 < σ₀ := lt_trans (by positivity) hσ₀
  have hM1 : 1 ≤ max ‖z‖ 1 := le_max_right _ _
  have hM_pos : 0 < max ‖z‖ 1 := lt_of_lt_of_le zero_lt_one hM1
  have htend0 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-σ₀)) Filter.atTop (nhds 0) := by
    have h := tendsto_rpow_neg_atTop hσ₀_pos
    exact h.comp tendsto_natCast_atTop_atTop
  obtain ⟨P₀, hP₀⟩ := (htend0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2 * max ‖z‖ 1)⁻¹))).exists_forall_of_atTop
  -- Wait: `exists_forall_of_atTop` gives P₀ such that ∀ n ≥ P₀, (n : ℝ)^(-σ₀) < ...
  let S₀ : Finset Nat.Primes :=
    (P₀ + 2).primesBelow.attach.map
      ⟨fun (p : {x // x ∈ (P₀ + 2).primesBelow}) => (⟨p.1, Nat.prime_of_mem_primesBelow p.2⟩ : Nat.Primes),
       fun p q hpq => Subtype.ext (congrArg (fun x : Nat.Primes => (x : ℕ)) hpq)⟩
  have hp_mem : ∀ p : Nat.Primes, p ∉ S₀ → P₀ + 2 ≤ (p : ℕ) := by
    intro p hp
    by_contra hlt
    apply hp
    simp only [S₀, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨p.1, Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, p.2⟩, Subtype.ext rfl⟩
  have hsmall : ∀ p : Nat.Primes, p ∉ S₀ → ∀ s : ℂ, σ₀ ≤ s.re →
      ‖(p : ℂ) ^ (-s)‖ < (2 * max ‖z‖ 1)⁻¹ := by
    intro p hp s hs
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re]
    have hpP₀ : P₀ ≤ (p : ℕ) := by have := hp_mem p hp; omega
    calc
      (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-σ₀) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.one_lt.le) (by linarith)
      _ < (2 * max ‖z‖ 1)⁻¹ := hP₀ (p : ℕ) hpP₀
  let tail : ℂ → ℂ := fun s =>
    ∑' p : Nat.Primes, if p ∈ S₀ then 0 else logH N z ((p : ℂ) ^ (-s))
  have hprod_eq : ∀ s : ℂ, σ₀ ≤ s.re →
      HasProd (H_factor N z s) ((∏ p ∈ S₀, H_factor N z s p) * Complex.exp (tail s)) := by
    intro s hs
    have hα : 1 < ((N : ℝ) + 1) * σ₀ := by
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      calc (1 : ℝ) = ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) := by field_simp [hN1.ne']
      _ < ((N : ℝ) + 1) * σ₀ := mul_lt_mul_of_pos_left hσ₀ hN1
    let C : ℝ := 2 * (N + 1 : ℝ) * (max ‖z‖ 1) ^ (N + 1)
    have hsum_tail : Summable (fun p : Nat.Primes =>
        if p ∈ S₀ then (0 : ℂ) else logH N z ((p : ℂ) ^ (-s))) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
        ((summable_primes_rpow_neg hα).mul_left C)
      split_ifs with hp
      · rw [norm_zero]; positivity
      · have h1 := norm_logH_le (N := N) (hsmall p hp s hs)
        have hpow : ‖(p : ℂ) ^ (-s)‖ ^ (N + 1) ≤ (p : ℝ) ^ (-(((N : ℝ) + 1) * σ₀)) := by
          rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re,
            ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) (N + 1),
            ← Real.rpow_mul (Nat.cast_nonneg _)]
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.one_lt.le) ?_
          push_cast
          nlinarith
        calc
          ‖logH N z ((p : ℂ) ^ (-s))‖ ≤ C * ‖(p : ℂ) ^ (-s)‖ ^ (N + 1) := h1
          _ ≤ C * (p : ℝ) ^ (-(((N : ℝ) + 1) * σ₀)) := by gcongr
    have hp1 := hasProd_of_hasSum_cexp _ hsum_tail
    let hfin : Nat.Primes → ℂ := fun p => if p ∈ S₀ then H_factor N z s p else 1
    have hp2 : HasProd hfin (∏ p ∈ S₀, H_factor N z s p) := by
      change Filter.Tendsto (fun t : Finset Nat.Primes => ∏ p ∈ t, hfin p) Filter.atTop (nhds _)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop S₀] with t ht
      rw [← Finset.prod_subset ht fun p _ hpnot => if_neg hpnot]
      exact Finset.prod_congr rfl fun p hp => (if_pos hp).symm
    have hmul := hp2.mul hp1
    refine hmul.congr_fun fun p => ?_
    dsimp [hfin]
    split_ifs with hp
    · simp
    · rw [one_mul]
      have hpw := hsmall p hp s hs
      have hzw : ‖z * (p : ℂ) ^ (-s)‖ < 1 := by
        rw [norm_mul]
        calc
          ‖z‖ * ‖(p : ℂ) ^ (-s)‖ ≤ max ‖z‖ 1 * ‖(p : ℂ) ^ (-s)‖ := by gcongr; exact le_max_left _ _
          _ < max ‖z‖ 1 * (2 * max ‖z‖ 1)⁻¹ := by gcongr
          _ = 1 / 2 := by field_simp [hM_pos.ne']
          _ < 1 := by norm_num
      rw [exp_logH_eq (N := N) hzw]
      dsimp [H_factor]
      congr 1
      refine Finset.prod_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [logTerm_eq_logSeries p hm1 s]
  -- Prove DifferentiableOn ℂ (H N z) {s | σ₀ < s.re}
  let U : Set ℂ := {s : ℂ | σ₀ < s.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hlogH_diff : ∀ p : Nat.Primes, p ∉ S₀ →
      DifferentiableOn ℂ (fun s => logH N z ((p : ℂ) ^ (-s))) U := by
    intro p hp
    let q : ℝ := max ‖z‖ 1 * (p : ℝ) ^ (-σ₀)
    have hq_lt : q < 2⁻¹ := by
      have hp1 : ‖(p : ℂ) ^ (-(σ₀ : ℂ))‖ < (2 * max ‖z‖ 1)⁻¹ := hsmall p hp (σ₀ : ℂ) (by simp)
      rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re, Complex.ofReal_re] at hp1
      calc
        q = max ‖z‖ 1 * (p : ℝ) ^ (-σ₀) := rfl
        _ < max ‖z‖ 1 * (2 * max ‖z‖ 1)⁻¹ := by gcongr
        _ = 2⁻¹ := by field_simp [hM_pos.ne']
    have hu_r : Summable (fun r : ℕ => (N + 1 : ℝ) * q ^ (r + 1)) := by
      have hq_nonneg : 0 ≤ q := by positivity
      have hq1 : q < 1 := by linarith
      simpa [pow_succ] using ((summable_geometric_of_lt_one hq_nonneg hq1).mul_right q).mul_left (N + 1 : ℝ)
    have htu_r : TendstoUniformlyOn
        (fun (t : Finset ℕ) (s : ℂ) =>
          ∑ r ∈ t, logH_coeff N z (r + 1) * ((p : ℂ) ^ (-s)) ^ (r + 1))
        (fun s => logH N z ((p : ℂ) ^ (-s))) Filter.atTop {s : ℂ | σ₀ ≤ s.re} := by
      have h0 : TendstoUniformlyOn
          (fun (t : Finset ℕ) (s : ℂ) =>
            ∑ r ∈ t, logH_coeff N z (r + 1) * ((p : ℂ) ^ (-s)) ^ (r + 1))
          (fun s => ∑' r : ℕ, logH_coeff N z (r + 1) * ((p : ℂ) ^ (-s)) ^ (r + 1))
          Filter.atTop {s : ℂ | σ₀ ≤ s.re} := by
        refine tendstoUniformlyOn_tsum hu_r fun r s hs => ?_
        rw [norm_mul, norm_pow, Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re]
        have hpr : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-σ₀) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.one_lt.le) (by linarith [show σ₀ ≤ s.re from hs])
        calc
          ‖logH_coeff N z (r + 1)‖ * ((p : ℝ) ^ (-s.re)) ^ (r + 1)
              ≤ ((N + 1 : ℝ) * (max ‖z‖ 1) ^ (r + 1)) * ((p : ℝ) ^ (-σ₀)) ^ (r + 1) := by
                gcongr
                exact norm_logH_coeff_le z (Nat.succ_pos r)
          _ = (N + 1 : ℝ) * q ^ (r + 1) := by rw [mul_pow]; ring
      refine h0.congr_right fun s hs => ?_
      exact (hasSum_logH (N := N) (hsmall p hp s hs)).tsum_eq
    have htlu_r := (htu_r.mono fun s (hs : σ₀ < s.re) => show σ₀ ≤ s.re from hs.le).tendstoLocallyUniformlyOn
    refine htlu_r.differentiableOn ?_ hUopen
    refine Filter.Eventually.of_forall fun t s _ => ?_
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.fun_sum fun r _ => ?_
    refine DifferentiableAt.const_mul ?_ _
    refine (DifferentiableAt.const_cpow (differentiableAt_id : DifferentiableAt ℂ id s).neg
      (Or.inl (Nat.cast_ne_zero.mpr p.2.ne_zero))).pow _
  have htail_diff : DifferentiableOn ℂ tail U := by
    have hα : 1 < ((N : ℝ) + 1) * σ₀ := by
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      calc (1 : ℝ) = ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) := by field_simp [hN1.ne']
      _ < ((N : ℝ) + 1) * σ₀ := mul_lt_mul_of_pos_left hσ₀ hN1
    let C : ℝ := 2 * (N + 1 : ℝ) * (max ‖z‖ 1) ^ (N + 1)
    have htu : TendstoUniformlyOn
        (fun (t : Finset Nat.Primes) (s : ℂ) =>
          ∑ p ∈ t, if p ∈ S₀ then 0 else logH N z ((p : ℂ) ^ (-s)))
        tail Filter.atTop {s : ℂ | σ₀ ≤ s.re} := by
      refine tendstoUniformlyOn_tsum ((summable_primes_rpow_neg hα).mul_left C) fun p s hs => ?_
      split_ifs with hp
      · rw [norm_zero]; positivity
      · have h1 := norm_logH_le (N := N) (hsmall p hp s hs)
        have hpow : ‖(p : ℂ) ^ (-s)‖ ^ (N + 1) ≤ (p : ℝ) ^ (-(((N : ℝ) + 1) * σ₀)) := by
          rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re,
            ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) (N + 1),
            ← Real.rpow_mul (Nat.cast_nonneg _)]
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.one_lt.le) ?_
          push_cast
          nlinarith [show σ₀ ≤ s.re from hs]
        calc
          ‖logH N z ((p : ℂ) ^ (-s))‖ ≤ C * ‖(p : ℂ) ^ (-s)‖ ^ (N + 1) := h1
          _ ≤ C * (p : ℝ) ^ (-(((N : ℝ) + 1) * σ₀)) := by gcongr
    have htlu := (htu.mono fun s (hs : σ₀ < s.re) => show σ₀ ≤ s.re from hs.le).tendstoLocallyUniformlyOn
    refine htlu.differentiableOn ?_ hUopen
    refine Filter.Eventually.of_forall fun t s hs => ?_
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.fun_sum fun p _ => ?_
    split_ifs with hp
    · exact differentiableAt_const 0
    · exact (hlogH_diff p hp).differentiableAt (hUopen.mem_nhds hs)
  have hfac_diff : ∀ p : Nat.Primes, DifferentiableOn ℂ (fun s => H_factor N z s p) U := by
    intro p s hs
    have hs0 : s ∈ {w : ℂ | 0 < w.re} := lt_trans hσ₀_pos hs
    refine DifferentiableAt.differentiableWithinAt ?_
    have hd1 : DifferentiableAt ℂ (fun w => 1 + z * (p : ℂ) ^ (-w)) s := by
      refine (differentiableAt_const _).add ?_
      refine DifferentiableAt.const_mul ?_ _
      exact DifferentiableAt.const_cpow (differentiableAt_id : DifferentiableAt ℂ id s).neg
        (Or.inl (Nat.cast_ne_zero.mpr p.2.ne_zero))
    have hd2 : DifferentiableAt ℂ
        (fun w => ∏ m ∈ Finset.Icc 1 N, Complex.exp (-c m z * logTerm p m w)) s := by
      refine DifferentiableAt.fun_finsetProd fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      refine DifferentiableAt.cexp ?_
      refine DifferentiableAt.const_mul ?_ _
      exact (analyticOnNhd_logTerm p hm1 s hs0).differentiableAt
    exact hd1.mul hd2
  have hH_eq : Set.EqOn (H N z) (fun s => (∏ p ∈ S₀, H_factor N z s p) * Complex.exp (tail s)) U := by
    intro s hs
    exact (hprod_eq s (le_of_lt hs)).tprod_eq
  have hprod_diff : DifferentiableOn ℂ
      (fun s => (∏ p ∈ S₀, H_factor N z s p) * Complex.exp (tail s)) U := by
    intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    have h1 : DifferentiableAt ℂ (fun w => ∏ p ∈ S₀, H_factor N z w p) s := by
      refine DifferentiableAt.fun_finsetProd fun p _ => ?_
      exact (hfac_diff p).differentiableAt (hUopen.mem_nhds hs)
    have h2 : DifferentiableAt ℂ (fun w => Complex.exp (tail w)) s :=
      (htail_diff.differentiableAt (hUopen.mem_nhds hs)).cexp
    exact h1.mul h2
  refine ⟨S₀, hsmall, hprod_eq, hprod_diff.congr hH_eq⟩

private lemma hasProd_H {N : ℕ} (hN : 1 ≤ N) (z s : ℂ) (hs : (1 : ℝ) / ((N : ℝ) + 1) < s.re) :
    HasProd (H_factor N z s) (H N z s) := by
  obtain ⟨S₀, _, hprod_eq, _⟩ := hasProd_and_eq_H_near hN z hs
  have hp := hprod_eq s (le_refl _)
  simpa [H, hp.tprod_eq] using hp

private lemma analyticOnNhd_H {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    AnalyticOnNhd ℂ (H N z) {s : ℂ | (1 : ℝ) / ((N : ℝ) + 1) < s.re} := by
  have hopen : IsOpen {s : ℂ | (1 : ℝ) / ((N : ℝ) + 1) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro s hs
  obtain ⟨σ₀, h1σ₀, hσ₀s⟩ := exists_between (show (1 : ℝ) / ((N : ℝ) + 1) < s.re from hs)
  obtain ⟨_, _, _, hdiff⟩ := hasProd_and_eq_H_near hN z h1σ₀
  have hUopen : IsOpen {w : ℂ | σ₀ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (hdiff.differentiableAt (hUopen.mem_nhds hσ₀s)).differentiableWithinAt

private lemma summable_zetaLog_primes {w : ℂ} (hw : 1 < w.re) :
    Summable (fun p : Nat.Primes => logTerm p 1 w) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
    ((summable_primes_rpow_neg hw).mul_left 2)
  have h2_lt : (p : ℝ) ^ (-w.re) < 2⁻¹ := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
    have hpow_le : (p : ℝ) ^ (-w.re) ≤ (2 : ℝ) ^ (-w.re) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← one_div, ← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (Real.rpow_le_rpow (by positivity) hp2 (by linarith))
    calc
      (p : ℝ) ^ (-w.re) ≤ (2 : ℝ) ^ (-w.re) := hpow_le
      _ < (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 2⁻¹ := by norm_num
  have hgeom : HasSum (fun k : ℕ => (2⁻¹ : ℝ) ^ k) 2 := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
    have h2 : (1 - (2⁻¹ : ℝ))⁻¹ = 2 := by norm_num
    rwa [h2] at hg
  have hbound : Summable (fun k : ℕ => (p : ℝ) ^ (-w.re) * (2⁻¹ : ℝ) ^ k) :=
    hgeom.summable.mul_left _
  have hnorm : Summable (fun k : ℕ => ‖(p : ℂ) ^ (-(((1 : ℕ) : ℂ) * ((k : ℂ) + 1) * w)) / ((k : ℂ) + 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hbound
    rw [norm_div, Complex.norm_natCast_cpow_of_pos p.2.pos]
    have hre : (-(((1 : ℕ) : ℂ) * ((k : ℂ) + 1) * w)).re = -(((k : ℝ) + 1) * w.re) := by
      have h1 : ((1 : ℕ) : ℂ) * ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [neg_mul_eq_mul_neg, h1, Complex.re_ofReal_mul, Complex.neg_re]
      ring
    rw [hre]
    have hk1 : (1 : ℝ) ≤ ‖((k : ℂ) + 1)‖ := by
      have : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_pos k
    have hp_pow : (p : ℝ) ^ (-(((k : ℝ) + 1) * w.re)) = (p : ℝ) ^ (-w.re) * ((p : ℝ) ^ (-w.re)) ^ k := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (-w.re)) k, ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_add (by exact_mod_cast p.2.pos)]
      congr 1; ring
    calc
      (p : ℝ) ^ (-(((k : ℝ) + 1) * w.re)) / ‖((k : ℂ) + 1)‖
          ≤ (p : ℝ) ^ (-(((k : ℝ) + 1) * w.re)) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hk1
      _ = (p : ℝ) ^ (-w.re) * ((p : ℝ) ^ (-w.re)) ^ k := by rw [div_one, hp_pow]
      _ ≤ (p : ℝ) ^ (-w.re) * (2⁻¹ : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2_lt.le k) (by positivity)
  calc
    ‖logTerm p 1 w‖
        ≤ ∑' k : ℕ, ‖(p : ℂ) ^ (-(((1 : ℕ) : ℂ) * ((k : ℂ) + 1) * w)) / ((k : ℂ) + 1)‖ := by
          dsimp only [logTerm]
          exact norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, (p : ℝ) ^ (-w.re) * (2⁻¹ : ℝ) ^ k := by
          refine hnorm.tsum_le_tsum (fun k => ?_) hbound
          rw [norm_div, Complex.norm_natCast_cpow_of_pos p.2.pos]
          have hre : (-(((1 : ℕ) : ℂ) * ((k : ℂ) + 1) * w)).re = -(((k : ℝ) + 1) * w.re) := by
            have h1 : ((1 : ℕ) : ℂ) * ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
            rw [neg_mul_eq_mul_neg, h1, Complex.re_ofReal_mul, Complex.neg_re]
            ring
          rw [hre]
          have hk1 : (1 : ℝ) ≤ ‖((k : ℂ) + 1)‖ := by
            have : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
            rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            exact_mod_cast Nat.succ_pos k
          have hp_pow : (p : ℝ) ^ (-(((k : ℝ) + 1) * w.re)) = (p : ℝ) ^ (-w.re) * ((p : ℝ) ^ (-w.re)) ^ k := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ (-w.re)) k, ← Real.rpow_mul (Nat.cast_nonneg _),
              ← Real.rpow_add (by exact_mod_cast p.2.pos)]
            congr 1; ring
          calc
            (p : ℝ) ^ (-(((k : ℝ) + 1) * w.re)) / ‖((k : ℂ) + 1)‖
                ≤ (p : ℝ) ^ (-(((k : ℝ) + 1) * w.re)) / 1 :=
                  div_le_div_of_nonneg_left (by positivity) zero_lt_one hk1
            _ = (p : ℝ) ^ (-w.re) * ((p : ℝ) ^ (-w.re)) ^ k := by rw [div_one, hp_pow]
            _ ≤ (p : ℝ) ^ (-w.re) * (2⁻¹ : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2_lt.le k) (by positivity)
    _ = 2 * (p : ℝ) ^ (-w.re) := by rw [tsum_mul_left, hgeom.tsum_eq]; ring

private lemma zetaLog_eq_tsum_logTerm (w : ℂ) :
    zetaLog w = ∑' p : Nat.Primes, logTerm p 1 w := by
  dsimp [zetaLog, logTerm]
  congr 1; ext p; congr 1; ext k; congr 2; simp

private lemma analyticOnNhd_zetaLog :
    AnalyticOnNhd ℂ zetaLog {w : ℂ | 1 < w.re} := by
  have hopen : IsOpen {w : ℂ | (1 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro w hw
  obtain ⟨σ, h1σ, hσw⟩ := exists_between (show (1 : ℝ) < w.re from hw)
  let U : Set ℂ := {s : ℂ | σ < s.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have htu : TendstoUniformlyOn
      (fun (t : Finset Nat.Primes) (s : ℂ) => ∑ p ∈ t, logTerm p 1 s)
      zetaLog Filter.atTop {s : ℂ | σ ≤ s.re} := by
    have h0 : TendstoUniformlyOn
        (fun (t : Finset Nat.Primes) (s : ℂ) => ∑ p ∈ t, logTerm p 1 s)
        (fun s => ∑' p : Nat.Primes, logTerm p 1 s) Filter.atTop {s : ℂ | σ ≤ s.re} := by
      refine tendstoUniformlyOn_tsum ((summable_primes_rpow_neg h1σ).mul_left 2) fun p s hs => ?_
      have h1 : 1 < s.re := lt_of_lt_of_le h1σ hs
      have hle := summable_zetaLog_primes (w := s) h1
      -- Wait: bound ‖logTerm p 1 s‖ ≤ 2 * (p : ℝ)^(-σ) directly!
      have h2_lt : (p : ℝ) ^ (-σ) < 2⁻¹ := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
        have hpow_le : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← one_div, ← one_div]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity)
            (Real.rpow_le_rpow (by positivity) hp2 (by linarith))
        calc (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) := hpow_le
        _ < (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 2⁻¹ := by norm_num
      have hgeom : HasSum (fun k : ℕ => (2⁻¹ : ℝ) ^ k) 2 := by
        have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
        have h2 : (1 - (2⁻¹ : ℝ))⁻¹ = 2 := by norm_num
        rwa [h2] at hg
      have hbound : Summable (fun k : ℕ => (p : ℝ) ^ (-σ) * (2⁻¹ : ℝ) ^ k) :=
        hgeom.summable.mul_left _
      have hnorm : Summable (fun k : ℕ => ‖(p : ℂ) ^ (-(((1 : ℕ) : ℂ) * ((k : ℂ) + 1) * s)) / ((k : ℂ) + 1)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hbound
        rw [norm_div, Complex.norm_natCast_cpow_of_pos p.2.pos]
        have hre : (-(((1 : ℕ) : ℂ) * ((k : ℂ) + 1) * s)).re = -(((k : ℝ) + 1) * s.re) := by
          have h1 : ((1 : ℕ) : ℂ) * ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
          rw [neg_mul_eq_mul_neg, h1, Complex.re_ofReal_mul, Complex.neg_re]
          ring
        rw [hre]
        have hk1 : (1 : ℝ) ≤ ‖((k : ℂ) + 1)‖ := by
          have : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact_mod_cast Nat.succ_pos k
        have hle_exp : (p : ℝ) ^ (-(((k : ℝ) + 1) * s.re)) ≤ (p : ℝ) ^ (-(((k : ℝ) + 1) * σ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.one_lt.le) ?_
          have hs' : σ ≤ s.re := hs
          nlinarith
        have hp_pow : (p : ℝ) ^ (-(((k : ℝ) + 1) * σ)) = (p : ℝ) ^ (-σ) * ((p : ℝ) ^ (-σ)) ^ k := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ (-σ)) k, ← Real.rpow_mul (Nat.cast_nonneg _),
            ← Real.rpow_add (by exact_mod_cast p.2.pos)]
          congr 1; ring
        calc
          (p : ℝ) ^ (-(((k : ℝ) + 1) * s.re)) / ‖((k : ℂ) + 1)‖
              ≤ (p : ℝ) ^ (-(((k : ℝ) + 1) * s.re)) / 1 :=
                div_le_div_of_nonneg_left (by positivity) zero_lt_one hk1
          _ ≤ (p : ℝ) ^ (-σ) * ((p : ℝ) ^ (-σ)) ^ k := by rw [div_one, ← hp_pow]; exact hle_exp
          _ ≤ (p : ℝ) ^ (-σ) * (2⁻¹ : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2_lt.le k) (by positivity)
      calc
        ‖logTerm p 1 s‖
            ≤ ∑' k : ℕ, ‖(p : ℂ) ^ (-(((1 : ℕ) : ℂ) * ((k : ℂ) + 1) * s)) / ((k : ℂ) + 1)‖ := by
              dsimp only [logTerm]
              exact norm_tsum_le_tsum_norm hnorm
        _ ≤ ∑' k : ℕ, (p : ℝ) ^ (-σ) * (2⁻¹ : ℝ) ^ k := by
              refine hnorm.tsum_le_tsum (fun k => ?_) hbound
              rw [norm_div, Complex.norm_natCast_cpow_of_pos p.2.pos]
              have hre : (-(((1 : ℕ) : ℂ) * ((k : ℂ) + 1) * s)).re = -(((k : ℝ) + 1) * s.re) := by
                have h1 : ((1 : ℕ) : ℂ) * ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
                rw [neg_mul_eq_mul_neg, h1, Complex.re_ofReal_mul, Complex.neg_re]
                ring
              rw [hre]
              have hk1 : (1 : ℝ) ≤ ‖((k : ℂ) + 1)‖ := by
                have : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
                rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
                exact_mod_cast Nat.succ_pos k
              have hle_exp : (p : ℝ) ^ (-(((k : ℝ) + 1) * s.re)) ≤ (p : ℝ) ^ (-(((k : ℝ) + 1) * σ)) := by
                refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.one_lt.le) ?_
                have hs' : σ ≤ s.re := hs
                nlinarith
              have hp_pow : (p : ℝ) ^ (-(((k : ℝ) + 1) * σ)) = (p : ℝ) ^ (-σ) * ((p : ℝ) ^ (-σ)) ^ k := by
                rw [← Real.rpow_natCast ((p : ℝ) ^ (-σ)) k, ← Real.rpow_mul (Nat.cast_nonneg _),
                  ← Real.rpow_add (by exact_mod_cast p.2.pos)]
                congr 1; ring
              calc
                (p : ℝ) ^ (-(((k : ℝ) + 1) * s.re)) / ‖((k : ℂ) + 1)‖
                    ≤ (p : ℝ) ^ (-(((k : ℝ) + 1) * s.re)) / 1 :=
                      div_le_div_of_nonneg_left (by positivity) zero_lt_one hk1
                _ ≤ (p : ℝ) ^ (-σ) * ((p : ℝ) ^ (-σ)) ^ k := by rw [div_one, ← hp_pow]; exact hle_exp
                _ ≤ (p : ℝ) ^ (-σ) * (2⁻¹ : ℝ) ^ k :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2_lt.le k) (by positivity)
        _ = 2 * (p : ℝ) ^ (-σ) := by rw [tsum_mul_left, hgeom.tsum_eq]; ring
    refine h0.congr_right fun s _ => (zetaLog_eq_tsum_logTerm s).symm
  have htlu := (htu.mono fun s (hs : σ < s.re) => show σ ≤ s.re from hs.le).tendstoLocallyUniformlyOn
  have hdiffU : DifferentiableOn ℂ zetaLog U := by
    refine htlu.differentiableOn ?_ hUopen
    refine Filter.Eventually.of_forall fun t s hs => ?_
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.fun_sum fun p _ => ?_
    exact (analyticOnNhd_logTerm p (le_refl 1) s (lt_trans (by linarith : (0 : ℝ) < σ) (show σ < s.re from hs))).differentiableAt
  exact (hdiffU.differentiableAt (hUopen.mem_nhds hσw)).differentiableWithinAt

private lemma exp_zetaLog_eq {w : ℂ} (hw : 1 < w.re) :
    Complex.exp (zetaLog w) = riemannZeta w := by
  rw [zetaLog_eq_tsum_logTerm]
  have hp1 := hasProd_of_hasSum_cexp _ (summable_zetaLog_primes hw)
  have hfun : (fun p : Nat.Primes => Complex.exp (logTerm p 1 w)) =
      fun p : Nat.Primes => (1 - (p : ℂ) ^ (-w))⁻¹ := by
    ext p
    have hpw : ‖(p : ℂ) ^ (-w)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
    have hneg := exp_neg_logSeries_eq hpw
    have hlog : logTerm p 1 w = ∑' k : ℕ, ((p : ℂ) ^ (-w)) ^ (k + 1) / ((k : ℂ) + 1) := by
      rw [logTerm_eq_logSeries p (le_refl 1) w]
      simp
    rw [hlog]
    have hne : Complex.exp (∑' k : ℕ, ((p : ℂ) ^ (-w)) ^ (k + 1) / ((k : ℂ) + 1)) ≠ 0 :=
      Complex.exp_ne_zero _
    rw [Complex.exp_neg] at hneg
    rw [← hneg, inv_inv]
  rw [hfun] at hp1
  exact hp1.unique (riemannZeta_eulerProduct_hasProd hw)

private lemma hasProd_finset_prod {ι κ : Type*} (s : Finset κ) (f : κ → ι → ℂ) (a : κ → ℂ)
    (hf : ∀ k ∈ s, HasProd (f k) (a k)) :
    HasProd (fun i => ∏ k ∈ s, f k i) (∏ k ∈ s, a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasProd_one]
  | insert k s hk ih =>
      rw [Finset.prod_insert hk]
      have hf' := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hmul := (hf k (Finset.mem_insert_self k s)).mul hf'
      refine hmul.congr_fun fun i => ?_
      rw [Finset.prod_insert hk]

private lemma factorization_F {N : ℕ} (hN : 1 ≤ N) (z s : ℂ) (hs : 1 < s.re) :
    F z s = H N z s * ∏ m ∈ Finset.Icc 1 N, Complex.exp (c m z * zetaLog ((m : ℂ) * s)) := by
  have hH := hasProd_H hN z s (lt_trans (by
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith) hs)
  have hm_prod : HasProd (fun p : Nat.Primes => ∏ m ∈ Finset.Icc 1 N, Complex.exp (c m z * logTerm p m s))
      (∏ m ∈ Finset.Icc 1 N, Complex.exp (c m z * zetaLog ((m : ℂ) * s))) := by
    refine hasProd_finset_prod _ _ _ fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hms : 1 < ((m : ℂ) * s).re := by
      have : ((m : ℂ) * s).re = (m : ℝ) * s.re := by
        rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      rw [this]
      have hm_le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith
    have hlog : ∀ p : Nat.Primes, logTerm p m s = logTerm p 1 ((m : ℂ) * s) := by
      intro p
      dsimp [logTerm]
      congr 1; ext k; congr 2; ring
    have hsum : Summable (fun p : Nat.Primes => c m z * logTerm p m s) := by
      refine (summable_zetaLog_primes hms).mul_left (c m z) |>.congr fun p => ?_
      rw [hlog p]
    have hp := hasProd_of_hasSum_cexp _ hsum
    have hts : (∑' p : Nat.Primes, c m z * logTerm p m s) = c m z * zetaLog ((m : ℂ) * s) := by
      rw [tsum_mul_left, zetaLog_eq_tsum_logTerm]
      congr 1; exact tsum_congr hlog
    rwa [hts] at hp
  have hmul := hH.mul hm_prod
  have hfun : (fun p : Nat.Primes => H_factor N z s p *
      ∏ m ∈ Finset.Icc 1 N, Complex.exp (c m z * logTerm p m s)) =
      fun p : Nat.Primes => 1 + z * (p : ℂ) ^ (-s) := by
    ext p
    dsimp [H_factor]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : (∏ m ∈ Finset.Icc 1 N,
        Complex.exp (-c m z * logTerm p m s) * Complex.exp (c m z * logTerm p m s)) = 1 := by
      refine Finset.prod_eq_one fun m _ => ?_
      rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    rw [h1, mul_one]
  rw [hfun] at hmul
  exact (hasProd_F z s hs).unique hmul

/-! ## Integer z integrality and special values -/

private lemma two_pow_pred_ge (e : ℕ) (he : 1 ≤ e) : e ≤ 2 ^ (e - 1) := by
  induction e with
  | zero => omega
  | succ e ih =>
      rcases e with _ | e
      · norm_num
      · have h := ih (by omega)
        simp only [Nat.add_sub_cancel] at h
        calc
          e + 1 + 1 ≤ 2 ^ e + 2 ^ e := by
            have : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by norm_num)
            omega
          _ = 2 ^ (e + 1) := by ring

private lemma prime_pow_dvd_pow_sub_pow (a : ℤ) {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    ((p ^ e : ℕ) : ℤ) ∣ a ^ (p ^ e) - a ^ (p ^ (e - 1)) := by
  by_cases hdvd : (p : ℤ) ∣ a
  · rcases hdvd with ⟨b, rfl⟩
    have hle : e ≤ p ^ (e - 1) := le_trans (two_pow_pred_ge e he)
      (Nat.pow_le_pow_left hp.two_le (e - 1))
    have h1 : ((p ^ e : ℕ) : ℤ) ∣ ((p : ℤ) * b) ^ (p ^ (e - 1)) := by
      rw [mul_pow]
      refine dvd_mul_of_dvd_left ?_ _
      exact_mod_cast Nat.pow_dvd_pow p hle
    have hle2 : e ≤ p ^ e := le_trans hle (Nat.pow_le_pow_right hp.pos (by omega))
    have h2 : ((p ^ e : ℕ) : ℤ) ∣ ((p : ℤ) * b) ^ (p ^ e) := by
      rw [mul_pow]
      refine dvd_mul_of_dvd_left ?_ _
      exact_mod_cast Nat.pow_dvd_pow p hle2
    exact dvd_sub h2 h1
  · have hcop_p : IsCoprime a (p : ℤ) :=
      (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hdvd |>.symm
    have hcop_pe : IsCoprime a ((p ^ e : ℕ) : ℤ) := by
      simpa using hcop_p.pow_right (n := e)
    have hcop_nat : Nat.Coprime a.natAbs (p ^ e) := by
      have := Int.isCoprime_iff_nat_coprime.mp hcop_pe
      simpa using this
    have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    have hunit : IsUnit (a : ZMod (p ^ e)) := by
      rcases hcop_pe with ⟨x, y, hxy⟩
      have hax : (a : ZMod (p ^ e)) * (x : ZMod (p ^ e)) = 1 := by
        have h1 := congrArg (Int.cast : ℤ → ZMod (p ^ e)) hxy
        rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_self, mul_zero, add_zero, Int.cast_one] at h1
        rw [mul_comm] at h1
        exact h1
      exact ⟨⟨(a : ZMod (p ^ e)), (x : ZMod (p ^ e)), hax,
        mul_comm (x : ZMod (p ^ e)) (a : ZMod (p ^ e)) ▸ hax⟩, rfl⟩
    rcases hunit with ⟨u, hu⟩
    have htot : (p ^ e).totient = p ^ e - p ^ (e - 1) := by
      rw [Nat.totient_prime_pow hp he]
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ, Nat.sub_add_cancel he]
    have hpow1 : (a : ZMod (p ^ e)) ^ (p ^ e - p ^ (e - 1)) = 1 := by
      rw [← htot, ← hu, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one]
    have hpow_eq : (a : ZMod (p ^ e)) ^ (p ^ e) = (a : ZMod (p ^ e)) ^ (p ^ (e - 1)) := by
      have hadd : p ^ (e - 1) + (p ^ e - p ^ (e - 1)) = p ^ e :=
        Nat.add_sub_of_le (Nat.pow_le_pow_right hp.pos (by omega))
      have hpow_add : (a : ZMod (p ^ e)) ^ (p ^ e) =
          (a : ZMod (p ^ e)) ^ (p ^ (e - 1) + (p ^ e - p ^ (e - 1))) := by
        rw [hadd]
      rw [hpow_add, pow_add, hpow1, mul_one]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hpow_eq, sub_self]

private lemma dvd_sum_c_int (k : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    (m : ℤ) ∣ ∑ x ∈ m.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * (-1 : ℤ) ^ (x.2 + 1) * k ^ x.2 := by
  let S : ℤ := ∑ x ∈ m.divisorsAntidiagonal,
    ArithmeticFunction.moebius x.1 * (-1 : ℤ) ^ (x.2 + 1) * k ^ x.2
  have hS_div : S = -∑ d ∈ m.divisors, ArithmeticFunction.moebius d * (-k) ^ (m / d) := by
    dsimp [S]
    rw [Nat.sum_divisorsAntidiagonal (fun d q => ArithmeticFunction.moebius d * (-1 : ℤ) ^ (q + 1) * k ^ q),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [neg_eq_neg_one_mul k, mul_pow, pow_succ]
    ring
  -- Show every prime power p^(m.factorization p) divides S!
  have hpp : ∀ p ∈ m.primeFactors, ((p ^ (m.factorization p) : ℕ) : ℤ) ∣ S := by
    intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    let e : ℕ := m.factorization p
    have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hprime (by omega)
      (Nat.dvd_of_mem_primeFactors hp)
    let b : ℕ := m / p ^ e
    have hm_eq : m = p ^ e * b := (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
    have hcop_pb : p.Coprime b := by
      rw [Nat.Prime.coprime_iff_not_dvd hprime]
      exact Nat.not_dvd_ordCompl hprime (by omega)
    have hsplit : ∑ d ∈ m.divisors, ArithmeticFunction.moebius d * (-k) ^ (m / d) =
        ∑ u ∈ b.divisors, ArithmeticFunction.moebius u *
          ((-k) ^ (p ^ e * (b / u)) - (-k) ^ (p ^ (e - 1) * (b / u))) := by
      -- Only squarefree d with d ∣ m contribute, and for each u ∣ b we pair u and p * u!
      have hpair : ∑ d ∈ m.divisors, ArithmeticFunction.moebius d * (-k) ^ (m / d) =
          ∑ d ∈ m.divisors.filter (fun d => ¬ p ^ 2 ∣ d),
            ArithmeticFunction.moebius d * (-k) ^ (m / d) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : p ^ 2 ∣ d
        · have hnsf : ¬ Squarefree d := fun hsf => hprime.ne_one (Nat.isUnit_iff.mp (hsf p (by rwa [← sq])))
          have hmob0 : ArithmeticFunction.moebius d = 0 := by
            by_contra hne
            exact hnsf (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)
          rw [if_neg (not_not.mpr hd), hmob0, zero_mul]
        · rw [if_pos hd]
      rw [hpair]
      have hsplit_p : m.divisors.filter (fun d => ¬ p ^ 2 ∣ d) =
          b.divisors ∪ b.divisors.image (fun u => p * u) := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
        have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hm_eq; omega
        constructor
        · rintro ⟨⟨hdm, _⟩, hnp2⟩
          by_cases hpd : p ∣ d
          · right
            rcases hpd with ⟨u, rfl⟩
            have hpu : ¬ p ∣ u := fun h => hnp2 (by rw [sq]; exact mul_dvd_mul_left p h)
            have hudvd : p * u ∣ p ^ e * b := hm_eq ▸ hdm
            have hucop : Nat.Coprime u (p ^ e) :=
              (hprime.coprime_iff_not_dvd.mpr hpu).symm.pow_right e
            have hub : u ∣ b := by
              have h1 : u ∣ p ^ e * b := dvd_trans (dvd_mul_left u p) hudvd
              exact hucop.dvd_of_dvd_mul_left h1
            exact ⟨u, ⟨hub, hb0⟩, rfl⟩
          · left
            have hcop_d : Nat.Coprime d (p ^ e) :=
              (hprime.coprime_iff_not_dvd.mpr hpd).symm.pow_right e
            exact ⟨hcop_d.dvd_of_dvd_mul_left (hm_eq ▸ hdm), hb0⟩
        · rintro (⟨hub, _⟩ | ⟨u, ⟨hub, _⟩, rfl⟩)
          · refine ⟨⟨hm_eq ▸ dvd_mul_of_dvd_right hub _, by omega⟩, ?_⟩
            intro hp2
            exact (hprime.coprime_iff_not_dvd.mp hcop_pb) (dvd_trans (dvd_trans (dvd_pow_self p (by norm_num)) hp2) hub)
          · have hpu_not : ¬ p ∣ u := fun h => (hprime.coprime_iff_not_dvd.mp hcop_pb) (dvd_trans h hub)
            refine ⟨⟨?_, by omega⟩, ?_⟩
            · rw [hm_eq]
              have hpe : p ∣ p ^ e := dvd_pow_self p (by omega)
              exact mul_dvd_mul hpe hub
            · intro hp2
              rw [sq] at hp2
              exact hpu_not ((mul_dvd_mul_iff_left hprime.ne_zero).mp hp2)
      have hdisj : Disjoint b.divisors (b.divisors.image (fun u => p * u)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        rw [Finset.mem_image] at hd2
        rcases hd2 with ⟨u, _, rfl⟩
        have hdb := (Nat.mem_divisors.mp hd1).1
        exact (hprime.coprime_iff_not_dvd.mp hcop_pb) (dvd_trans (dvd_mul_right p u) hdb)
      rw [hsplit_p, Finset.sum_union hdisj, Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hub := (Nat.mem_divisors.mp hu).1
        have hpu_cop : p.Coprime u := hcop_pb.coprime_dvd_right hub
        have hmob_pu : ArithmeticFunction.moebius (p * u) = -ArithmeticFunction.moebius u := by
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpu_cop,
            ArithmeticFunction.moebius_apply_prime hprime]
          ring
        have hm_div_u : m / u = p ^ e * (b / u) := by
          have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hub (Nat.pos_of_ne_zero fun h => by
            rw [h, mul_zero] at hm_eq; omega)
          rw [hm_eq, Nat.mul_div_assoc _ hub]
        have hm_div_pu : m / (p * u) = p ^ (e - 1) * (b / u) := by
          have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hub (Nat.pos_of_ne_zero fun h => by
            rw [h, mul_zero] at hm_eq; omega)
          have h1 : p ^ e = p * p ^ (e - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel he]
          rw [hm_eq, h1, mul_assoc, Nat.mul_div_mul_left _ _ hprime.pos, Nat.mul_div_assoc _ hub]
        rw [hmob_pu, hm_div_u, hm_div_pu]
        ring
      · intro u₁ _ u₂ _ hu
        exact mul_left_cancel₀ hprime.ne_zero hu
    rw [hS_div, hsplit]
    refine dvd_neg.mpr (Finset.dvd_sum fun u _ => ?_)
    refine dvd_mul_of_dvd_right ?_ _
    rw [mul_comm (p ^ e) _, mul_comm (p ^ (e - 1)) _, pow_mul, pow_mul]
    exact prime_pow_dvd_pow_sub_pow ((-k) ^ (b / u)) hprime he
  -- Combine prime powers into m!
  have hm_prod : (m : ℤ) = ∏ p ∈ m.primeFactors, ((p ^ (m.factorization p) : ℕ) : ℤ) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)]
    push_cast
    rfl
  rw [hm_prod]
  refine Finset.prod_dvd_of_coprime ?_ hpp
  intro p hp q hq hpq
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hq' := Nat.prime_of_mem_primeFactors hq
  have hcop_pq : Nat.Coprime p q :=
    hp'.coprime_iff_not_dvd.mpr fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp' hq').mp h)
  have hnat : Nat.Coprime (p ^ m.factorization p) (q ^ m.factorization q) := hcop_pq.pow _ _
  exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using hnat)

/-! ## Piece E: Integer z meromorphic continuation, special values, pathwise continuation, monodromy -/

private lemma c_int_eq_intCast (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ d : ℤ, c m (k : ℂ) = (d : ℂ) := by
  obtain ⟨d, hd⟩ := dvd_sum_c_int k m hm
  refine ⟨d, ?_⟩
  dsimp [c]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (∑ x ∈ m.divisorsAntidiagonal,
      (ArithmeticFunction.moebius x.1 : ℂ) * (-1 : ℂ) ^ (x.2 + 1) * (k : ℂ) ^ x.2) =
      ((∑ x ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (-1 : ℤ) ^ (x.2 + 1) * k ^ x.2 : ℤ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, hd, Int.cast_mul, Int.cast_natCast, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul]

private lemma analyticAt_riemannZeta_of_ne_one {w : ℂ} (hw : w ≠ 1) :
    AnalyticAt ℂ riemannZeta w := by
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hdiff : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
  exact hdiff.analyticOnNhd hopen w hw

private lemma differentiableAt_log_comp {f : ℂ → ℂ} {s : ℂ}
    (hf : DifferentiableAt ℂ f s) (hfs : f s ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun w => Complex.log (f w)) s :=
  (Complex.differentiableAt_log hfs).comp s hf

private lemma eventually_all_finset {ι α : Type*} {F : Filter α} (s : Finset ι) (P : ι → α → Prop)
    (h : ∀ i ∈ s, ∀ᶠ a in F, P i a) : ∀ᶠ a in F, ∀ i ∈ s, P i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ hi => absurd hi (Finset.notMem_empty _)
  | insert i s _ ih =>
      have h1 := h i (Finset.mem_insert_self i s)
      have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
      filter_upwards [h1, h2] with a ha1 ha2 j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact ha1
      · exact ha2 j hjs

private lemma complex_sum_im {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Complex.add_im, ih]

private lemma isOpen_int_meromorphic_set (N : ℕ) (k : ℤ) :
    IsOpen {s : ℂ | (1 : ℝ) / ((N : ℝ) + 1) < s.re ∧
      ∀ m ∈ Finset.Icc 1 N, c m (k : ℂ) ≠ 0 →
        (m : ℂ) * s ≠ 1 ∧ riemannZeta ((m : ℂ) * s) ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro s hs
  have h1 : ∀ᶠ w in nhds s, (1 : ℝ) / ((N : ℝ) + 1) < w.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs.1)
  have h2 : ∀ᶠ w in nhds s,
      ∀ m ∈ Finset.Icc 1 N, c m (k : ℂ) ≠ 0 →
        (m : ℂ) * w ≠ 1 ∧ riemannZeta ((m : ℂ) * w) ≠ 0 := by
    refine eventually_all_finset (Finset.Icc 1 N) _ fun m hm => ?_
    by_cases hcm : c m (k : ℂ) = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hcm h
    · obtain ⟨hm1, hmz⟩ := hs.2 m hm hcm
      have hne1 : ∀ᶠ w in nhds s, (m : ℂ) * w ≠ 1 :=
        (continuous_const.mul continuous_id).continuousAt.eventually (isOpen_ne.mem_nhds hm1)
      have hnez : ∀ᶠ w in nhds s, riemannZeta ((m : ℂ) * w) ≠ 0 :=
        ((analyticAt_riemannZeta_of_ne_one hm1).comp
          (analyticAt_const.mul analyticAt_id)).continuousAt.eventually (isOpen_ne.mem_nhds hmz)
      filter_upwards [hne1, hnez] with w hw1 hw2 _
      exact ⟨hw1, hw2⟩
  filter_upwards [h1, h2] with w hw1 hw2
  exact ⟨hw1, hw2⟩

private lemma int_meromorphic_F (k : ℤ) :
    (∀ m : ℕ, 1 ≤ m → ∃ d : ℤ, c m (k : ℂ) = (d : ℂ)) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ d : ℕ → ℤ,
      (∀ m ∈ Finset.Icc 1 N, c m (k : ℂ) = (d m : ℂ)) →
      AnalyticOnNhd ℂ
        (fun s => H N (k : ℂ) s * ∏ m ∈ Finset.Icc 1 N, riemannZeta ((m : ℂ) * s) ^ (d m))
        {s : ℂ | (1 : ℝ) / ((N : ℝ) + 1) < s.re ∧
          ∀ m ∈ Finset.Icc 1 N, c m (k : ℂ) ≠ 0 →
            (m : ℂ) * s ≠ 1 ∧ riemannZeta ((m : ℂ) * s) ≠ 0} ∧
      ∀ s : ℂ, 1 < s.re →
        F (k : ℂ) s =
          H N (k : ℂ) s * ∏ m ∈ Finset.Icc 1 N, riemannZeta ((m : ℂ) * s) ^ (d m)) := by
  refine ⟨fun m hm => c_int_eq_intCast k hm, fun N hN d hd => ⟨?_, ?_⟩⟩
  · refine DifferentiableOn.analyticOnNhd (fun s hs => DifferentiableAt.differentiableWithinAt ?_)
      (isOpen_int_meromorphic_set N k)
    refine (analyticOnNhd_H hN (k : ℂ) s hs.1).differentiableAt.fun_mul ?_
    refine DifferentiableAt.fun_finsetProd fun m hm => ?_
    by_cases hdm : d m = 0
    · have heq : (fun w => riemannZeta ((m : ℂ) * w) ^ (d m)) = fun _ => (1 : ℂ) := by
        ext w; rw [hdm, zpow_zero]
      rw [heq]
      exact differentiableAt_const _
    · have hcm : c m (k : ℂ) ≠ 0 := by
        rw [hd m hm]
        exact Int.cast_ne_zero.mpr hdm
      obtain ⟨hm1, hmz⟩ := hs.2 m hm hcm
      have hcomp : DifferentiableAt ℂ (fun w => riemannZeta ((m : ℂ) * w)) s :=
        (differentiableAt_riemannZeta hm1).comp s
          ((differentiableAt_const _).fun_mul differentiableAt_id)
      cases hdn : d m with
      | ofNat n =>
          simpa only [hdn, Int.ofNat_eq_natCast, zpow_natCast] using hcomp.fun_pow n
      | negSucc n =>
          simpa only [hdn, zpow_negSucc] using
            (hcomp.fun_pow (n + 1)).fun_inv (pow_ne_zero (n + 1) hmz)
  · intro s hs
    rw [factorization_F hN (k : ℂ) s hs]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hms : 1 < ((m : ℂ) * s).re := by
      have : ((m : ℂ) * s).re = (m : ℝ) * s.re := by
        rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      rw [this]
      have hm_le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith
    rw [hd m hm, Complex.exp_int_mul, exp_zetaLog_eq hms]

private lemma special_values_F (s : ℂ) (hs : 1 < s.re) :
    F 1 s = riemannZeta s / riemannZeta (2 * s) ∧
    F 0 s = 1 ∧
    F (-1) s = (riemannZeta s)⁻¹ := by
  have hz1 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have h2s : 1 < (2 * s).re := by
    have : (2 * s).re = 2 * s.re := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    linarith
  have hz2 : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h2s.le
  have heul1 := riemannZeta_eulerProduct_hasProd hs
  have heul2 := riemannZeta_eulerProduct_hasProd h2s
  have heul1_inv : HasProd (fun p : Nat.Primes => 1 - (p : ℂ) ^ (-s)) (riemannZeta s)⁻¹ := by
    change Filter.Tendsto (fun t : Finset Nat.Primes => ∏ p ∈ t, (1 - (p : ℂ) ^ (-s))) Filter.atTop
      (nhds (riemannZeta s)⁻¹)
    have ht := (tendsto_inv₀ hz1).comp heul1
    refine ht.congr fun t => ?_
    dsimp only [Function.comp_apply]
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ => inv_inv _
  have heul2_inv : HasProd (fun p : Nat.Primes => 1 - (p : ℂ) ^ (-(2 * s))) (riemannZeta (2 * s))⁻¹ := by
    change Filter.Tendsto (fun t : Finset Nat.Primes => ∏ p ∈ t, (1 - (p : ℂ) ^ (-(2 * s)))) Filter.atTop
      (nhds (riemannZeta (2 * s))⁻¹)
    have ht := (tendsto_inv₀ hz2).comp heul2
    refine ht.congr fun t => ?_
    dsimp only [Function.comp_apply]
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ => inv_inv _
  refine ⟨?_, ?_, ?_⟩
  · have hmul := heul1.mul heul2_inv
    have hfun : (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-s))⁻¹ * (1 - (p : ℂ) ^ (-(2 * s)))) =
        fun p : Nat.Primes => 1 + (1 : ℂ) * (p : ℂ) ^ (-s) := by
      ext p
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
      have hsq : (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2 := by
        rw [sq, ← Complex.cpow_add _ _ hp0]
        congr 1; ring
      have hlt1 : ‖(p : ℂ) ^ (-s)‖ < 1 := by
        rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
      have hne : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
        intro h0
        have heq : (p : ℂ) ^ (-s) = 1 := by linear_combination -h0
        rw [heq, norm_one] at hlt1
        linarith
      rw [hsq, show 1 - ((p : ℂ) ^ (-s)) ^ 2 = (1 - (p : ℂ) ^ (-s)) * (1 + (p : ℂ) ^ (-s)) by ring,
        ← mul_assoc, inv_mul_cancel₀ hne, one_mul, one_mul]
    rw [hfun] at hmul
    rw [div_eq_mul_inv]
    exact (hasProd_F 1 s hs).unique hmul
  · have h1 : HasProd (fun p : Nat.Primes => 1 + (0 : ℂ) * (p : ℂ) ^ (-s)) 1 := by
      simp [hasProd_one]
    exact (hasProd_F 0 s hs).unique h1
  · have hfun : (fun p : Nat.Primes => 1 - (p : ℂ) ^ (-s)) =
        fun p : Nat.Primes => 1 + (-1 : ℂ) * (p : ℂ) ^ (-s) := by
      ext p; ring
    rw [hfun] at heul1_inv
    exact (hasProd_F (-1) s hs).unique heul1_inv

private lemma eventually_eq_zero_of_exp_eq_one {f : ℂ → ℂ} {a : ℂ}
    (hcont : ContinuousAt f a) (ha : f a = 0)
    (hexp : ∀ᶠ s in nhds a, Complex.exp (f s) = 1) :
    ∀ᶠ s in nhds a, f s = 0 := by
  have hev := Metric.tendsto_nhds.mp hcont.tendsto (2 * Real.pi) (by positivity)
  filter_upwards [hexp, hev] with s h1 h2
  rw [ha, dist_zero_right] at h2
  rw [Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨n, hn⟩
  have hnorm : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
    rw [norm_mul, Complex.norm_intCast, Complex.norm_mul, Complex.norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one]
  rw [hn, hnorm] at h2
  have hn1 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hnz : n = 0 := by
    rcases le_or_gt (1 : ℤ) n with h | h
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      linarith [le_abs_self (n : ℝ)]
    · rcases le_or_gt n (-1 : ℤ) with h' | h'
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast h'
        linarith [neg_le_abs (n : ℝ)]
      · omega
  rw [hn, hnz, Int.cast_zero, zero_mul]

private lemma mem_slitPlane_of_norm_sub_one_lt_one {w : ℂ} (hw : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : (1 - w).re ≤ ‖1 - w‖ := Complex.re_le_norm _
  have hnorm : ‖1 - w‖ < 1 := by simpa [norm_sub_rev] using hw
  have h1 : 1 - w.re = (1 - w).re := by simp
  linarith

private lemma continuous_finset_sup' {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (g : ι → ℝ → ℝ) (hg : ∀ a ∈ S, Continuous (g a)) :
    Continuous (fun u => S.sup' hS (fun a => g a u)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s ha ih =>
      by_cases hs : s.Nonempty
      · have heq : (fun u => (insert a s).sup' hS (fun b => g b u)) =
            fun u => max (g a u) (s.sup' hs (fun b => g b u)) := by
          ext u
          exact Finset.sup'_insert (s := s) (b := a) (f := fun b => g b u) hs
        rw [heq]
        exact (hg a (Finset.mem_insert_self a s)).max
          (ih hs fun b hb => hg b (Finset.mem_insert_of_mem hb))
      · have hsempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hsempty
        have heq : (fun u => (insert a (∅ : Finset ι)).sup' hS (fun b => g b u)) = fun u => g a u := by
          ext u
          exact Finset.sup'_singleton (fun b => g b u)
        rw [heq]
        exact hg a (Finset.mem_singleton_self a)

private noncomputable def bBranch (z : ℂ) (γ : ℝ → ℂ) (k : ℕ) (hk1 : 1 ≤ k)
    (t : Fin (k + 1) → ℝ) (c_pts : Fin k → ℝ) : ℕ → ℕ → ℂ
  | 0, m =>
      if c m z = 0 then 0 else
        zetaLog ((m : ℂ) * γ 0) -
          Complex.log (riemannZeta ((m : ℂ) * γ 0) / riemannZeta ((m : ℂ) * γ (c_pts ⟨0, hk1⟩)))
  | i + 1, m =>
      if hi : i + 1 < k then
        let i0 : Fin k := ⟨i, Nat.lt_of_succ_lt hi⟩
        let i1 : Fin k := ⟨i + 1, hi⟩
        let p : ℂ := γ (t ⟨i + 1, by omega⟩)
        (bBranch z γ k hk1 t c_pts i m +
          Complex.log (riemannZeta ((m : ℂ) * p) / riemannZeta ((m : ℂ) * γ (c_pts i0)))) -
          Complex.log (riemannZeta ((m : ℂ) * p) / riemannZeta ((m : ℂ) * γ (c_pts i1)))
      else bBranch z γ k hk1 t c_pts i m

private lemma c_one_eq (z : ℂ) : c 1 z = z := by
  dsimp [c]
  have hdiv : (1 : ℕ).divisorsAntidiagonal = {(1, 1)} := by decide
  rw [hdiv, Finset.sum_singleton]
  simp

private lemma pathwise_continuation_F (z : ℂ) (γ : ℝ → ℂ)
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (h0re : 1 < (γ 0).re)
    (hγ : ∀ t ∈ Set.Icc 0 1, 0 < (γ t).re ∧
      ∀ m : ℕ, 1 ≤ m → c m z ≠ 0 → (m : ℂ) * γ t ≠ 1 ∧ riemannZeta ((m : ℂ) * γ t) ≠ 0) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (t : Fin (k + 1) → ℝ) (U : Fin k → Set ℂ) (g : Fin k → ℂ → ℂ),
      t 0 = 0 ∧ t ⟨k, Nat.lt_succ_self k⟩ = 1 ∧ StrictMono t ∧
      (∀ i : Fin k, IsOpen (U i) ∧
        γ '' Set.Icc (t i.castSucc) (t i.succ) ⊆ U i ∧
        AnalyticOnNhd ℂ (g i) (U i)) ∧
      (∀ᶠ s in nhds (γ 0), g ⟨0, by omega⟩ s = F z s) ∧
      (∀ (i : ℕ) (hi : i + 1 < k),
        ∀ᶠ s in nhds (γ (t ⟨i + 1, by omega⟩)),
          g ⟨i, by omega⟩ s = g ⟨i + 1, hi⟩ s) := by
  have hIcc_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  have hre_cont : ContinuousOn (fun τ : ℝ => (γ τ).re) (Set.Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn hcont
  obtain ⟨tmin, htmin, hmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hre_cont
  have hσ_pos : 0 < (γ tmin).re := (hγ tmin htmin).1
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hσ_pos
  let N : ℕ := max N₀ 1
  have hN : 1 ≤ N := le_max_right _ _
  have hN_lt : (1 : ℝ) / ((N : ℝ) + 1) < (γ tmin).re := by
    refine lt_of_le_of_lt ?_ hN₀
    gcongr
    exact le_max_left _ _
  let W : Set ℂ := {s : ℂ | (1 : ℝ) / ((N : ℝ) + 1) < s.re ∧
    ∀ m ∈ Finset.Icc 1 N, c m z ≠ 0 → (m : ℂ) * s ≠ 1 ∧ riemannZeta ((m : ℂ) * s) ≠ 0}
  have hW_mem : ∀ τ ∈ Set.Icc 0 1, γ τ ∈ W := fun τ hτ =>
    ⟨lt_of_lt_of_le hN_lt (hmin hτ), fun m hm hcm => (hγ τ hτ).2 m (Finset.mem_Icc.mp hm).1 hcm⟩
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have h1 : ∀ᶠ w in nhds s, (1 : ℝ) / ((N : ℝ) + 1) < w.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs.1)
    have h2 : ∀ᶠ w in nhds s,
        ∀ m ∈ Finset.Icc 1 N, c m z ≠ 0 → (m : ℂ) * w ≠ 1 ∧ riemannZeta ((m : ℂ) * w) ≠ 0 := by
      refine eventually_all_finset (Finset.Icc 1 N) _ fun m hm => ?_
      by_cases hcm : c m z = 0
      · exact Filter.Eventually.of_forall fun _ h => absurd hcm h
      · obtain ⟨hm1, hmz⟩ := hs.2 m hm hcm
        have hcont_m : ContinuousAt (fun w => (m : ℂ) * w) s :=
          (continuous_const.mul continuous_id).continuousAt
        have hne1 : ∀ᶠ w in nhds s, (m : ℂ) * w ≠ 1 :=
          hcont_m.eventually (isOpen_ne.mem_nhds hm1)
        have hcont_z : ContinuousAt (fun w => riemannZeta ((m : ℂ) * w)) s :=
          ((analyticAt_riemannZeta_of_ne_one hm1).comp (analyticAt_const.mul analyticAt_id)).continuousAt
        have hnez : ∀ᶠ w in nhds s, riemannZeta ((m : ℂ) * w) ≠ 0 :=
          hcont_z.eventually (isOpen_ne.mem_nhds hmz)
        filter_upwards [hne1, hnez] with w hw1 hw2 _
        exact ⟨hw1, hw2⟩
    filter_upwards [h1, h2] with w hw1 hw2
    exact ⟨hw1, hw2⟩
  have hlocal : ∀ τ : Set.Icc (0 : ℝ) 1, ∃ ρ > 0,
      Metric.ball (γ τ.1) ρ ⊆ W ∧
      ∀ m ∈ Finset.Icc 1 N, c m z ≠ 0 → ∀ s ∈ Metric.ball (γ τ.1) ρ,
        ‖riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ τ.1) - 1‖ < 1 / 2 := by
    intro τ
    have hτW : γ τ.1 ∈ W := hW_mem τ.1 τ.2
    have hball_W : ∀ᶠ s in nhds (γ τ.1), s ∈ W := hW_open.mem_nhds hτW
    have hratio : ∀ᶠ s in nhds (γ τ.1),
        ∀ m ∈ Finset.Icc 1 N, c m z ≠ 0 →
          ‖riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ τ.1) - 1‖ < 1 / 2 := by
      refine eventually_all_finset (Finset.Icc 1 N) _ fun m hm => ?_
      by_cases hcm : c m z = 0
      · exact Filter.Eventually.of_forall fun _ h => absurd hcm h
      · obtain ⟨hm1, hmz⟩ := hτW.2 m hm hcm
        have hcz : ContinuousAt (fun s => riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ τ.1))
            (γ τ.1) :=
          ((differentiableAt_riemannZeta hm1).comp (γ τ.1)
            ((differentiableAt_const _).fun_mul differentiableAt_id)).continuousAt.div_const _
        have hc := hcz.eventually
          (Metric.ball_mem_nhds (riemannZeta ((m : ℂ) * γ τ.1) / riemannZeta ((m : ℂ) * γ τ.1))
            (by norm_num : (0 : ℝ) < 1 / 2))
        filter_upwards [hc] with s hs _
        rw [div_self hmz] at hs
        simpa [dist_eq_norm] using hs
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp (hball_W.and hratio)
    exact ⟨ρ, hρ_pos, fun s hs => (hρ (by simpa [dist_eq_norm] using hs)).1,
      fun m hm hcm s hs => (hρ (by simpa [dist_eq_norm] using hs)).2 m hm hcm⟩
  choose ρ hρ_pos hρ_W hρ_ratio using hlocal
  have hcont_sub : ∀ τ : Set.Icc (0 : ℝ) 1, ∃ η > 0,
      ∀ u ∈ Set.Icc (0 : ℝ) 1, dist u τ.1 < η → dist (γ u) (γ τ.1) < ρ τ := by
    intro τ
    exact Metric.tendsto_nhdsWithin_nhds.mp (hcont τ.1 τ.2).tendsto (ρ τ) (hρ_pos τ)
  choose η hη_pos hη_dist using hcont_sub
  obtain ⟨S, hS_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun τ : Set.Icc (0 : ℝ) 1 => Metric.ball τ.1 (η τ))
    (fun _ => Metric.isOpen_ball)
    (fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hη_pos ⟨u, hu⟩)⟩)
  have hS_ne : S.Nonempty := by
    have h0mem : (0 : ℝ) ∈ ⋃ τ ∈ S, Metric.ball τ.1 (η τ) := hS_cov ⟨by norm_num, by norm_num⟩
    rcases Set.mem_iUnion₂.mp h0mem with ⟨τ, hτS, _⟩
    exact ⟨τ, hτS⟩
  let δ : ℝ → ℝ := fun u => S.sup' hS_ne fun τ => η τ - dist u τ.1
  have hδ_cont : Continuous δ :=
    continuous_finset_sup' S hS_ne (fun τ u => η τ - dist u τ.1) fun τ _ =>
      continuous_const.sub (continuous_id.dist continuous_const)
  have hδ_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < δ u := by
    intro u hu
    rcases Set.mem_iUnion₂.mp (hS_cov hu) with ⟨τ, hτS, hball⟩
    have hpos : 0 < η τ - dist u τ.1 := sub_pos.mpr (Metric.mem_ball.mp hball)
    exact lt_of_lt_of_le hpos (Finset.le_sup' (fun τ => η τ - dist u τ.1) hτS)
  obtain ⟨u₀, hu₀, hmin_δ⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hδ_cont.continuousOn
  have hδmin_pos : 0 < δ u₀ := hδ_pos u₀ hu₀
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hδmin_pos
  let k : ℕ := max (k₀ + 1) 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hk_lt : (1 : ℝ) / (k : ℝ) < δ u₀ := by
    refine lt_of_le_of_lt ?_ hk₀
    gcongr
    have : k₀ + 1 ≤ k := le_max_left _ _
    exact_mod_cast this
  let t : Fin (k + 1) → ℝ := fun i => (i.1 : ℝ) / (k : ℝ)
  have ht0 : t 0 = 0 := by simp [t]
  have htk : t ⟨k, Nat.lt_succ_self k⟩ = 1 := by
    dsimp [t]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    exact div_self hk0
  have ht_mono : StrictMono t := by
    intro i j hij
    dsimp [t]
    have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
    exact div_lt_div_of_pos_right (by exact_mod_cast hij) hk0
  have ht_mem : ∀ i : Fin (k + 1), t i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    dsimp [t]
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      exact_mod_cast Nat.le_of_lt_succ i.2
  have hτ_choice : ∀ i : Fin k, ∃ τ ∈ S,
      γ '' Set.Icc (t i.castSucc) (t i.succ) ⊆ Metric.ball (γ τ.1) (ρ τ) := by
    intro i
    have hi_mem : t i.castSucc ∈ Set.Icc (0 : ℝ) 1 := ht_mem i.castSucc
    obtain ⟨τ, hτS, hτeq⟩ := Finset.exists_mem_eq_sup' hS_ne (fun τ => η τ - dist (t i.castSucc) τ.1)
    refine ⟨τ, hτS, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hdiff : dist s (t i.castSucc) ≤ (1 : ℝ) / (k : ℝ) := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have hsub : t i.succ - t i.castSucc = (1 : ℝ) / (k : ℝ) := by
        dsimp [t]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      linarith [hs.2]
    have hdist_u : dist s τ.1 < η τ := by
      have hge : δ u₀ ≤ η τ - dist (t i.castSucc) τ.1 := by
        rw [← hτeq]
        exact hmin_δ hi_mem
      calc
        dist s τ.1 ≤ dist s (t i.castSucc) + dist (t i.castSucc) τ.1 := dist_triangle _ _ _
        _ ≤ (1 : ℝ) / (k : ℝ) + dist (t i.castSucc) τ.1 := by gcongr
        _ < δ u₀ + dist (t i.castSucc) τ.1 := by gcongr
        _ ≤ η τ := by linarith
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans (ht_mem i.castSucc).1 hs.1, le_trans hs.2 (ht_mem i.succ).2⟩
    exact Metric.mem_ball.mpr (hη_dist τ s hs_mem hdist_u)
  choose τ hτS hU_cov using hτ_choice
  let U : Fin k → Set ℂ := fun i => Metric.ball (γ (τ i).1) (ρ (τ i))
  let c_pts : Fin k → ℝ := fun i => (τ i).1
  let b_nat : ℕ → ℕ → ℂ := bBranch z γ k hk1 t c_pts
  have hb_exp : ∀ (i : ℕ) (hi : i < k) (m : ℕ), m ∈ Finset.Icc 1 N → c m z ≠ 0 →
      Complex.exp (b_nat i m) = riemannZeta ((m : ℂ) * γ (c_pts ⟨i, hi⟩)) := by
    intro i
    induction i with
    | zero =>
        intro hi m hm hcm
        dsimp only [b_nat, bBranch]
        rw [if_neg hcm, Complex.exp_sub]
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hms0 : 1 < ((m : ℂ) * γ 0).re := by
          have : ((m : ℂ) * γ 0).re = (m : ℝ) * (γ 0).re := by
            rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
          rw [this]
          have hm_le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          nlinarith
        have h0_mem : γ 0 ∈ U ⟨0, hi⟩ := by
          have h0_sub : t (Fin.castSucc ⟨0, hi⟩) = 0 := ht0
          exact hU_cov ⟨0, hi⟩ ⟨0, ⟨h0_sub.le,
            h0_sub ▸ (ht_mono (Fin.castSucc_lt_succ (i := (⟨0, hi⟩ : Fin k)))).le⟩, rfl⟩
        have hnorm : ‖riemannZeta ((m : ℂ) * γ 0) / riemannZeta ((m : ℂ) * γ (c_pts ⟨0, hi⟩)) - 1‖ < 1 / 2 :=
          hρ_ratio (τ ⟨0, hi⟩) m hm hcm (γ 0) h0_mem
        have hslit := mem_slitPlane_of_norm_sub_one_lt_one (by linarith)
        have hne_q : riemannZeta ((m : ℂ) * γ 0) / riemannZeta ((m : ℂ) * γ (c_pts ⟨0, hi⟩)) ≠ 0 :=
          Complex.slitPlane_ne_zero hslit
        have hne_z0 : riemannZeta ((m : ℂ) * γ 0) ≠ 0 :=
          (hγ 0 ⟨le_refl _, by norm_num⟩).2 m hm1 hcm |>.2
        rw [exp_zetaLog_eq hms0, Complex.exp_log hne_q]
        have hzc0 : riemannZeta ((m : ℂ) * γ (c_pts ⟨0, hi⟩)) ≠ 0 :=
          (hγ _ (τ ⟨0, hi⟩).2).2 m hm1 hcm |>.2
        field_simp [hne_z0, hzc0]
    | succ i ih =>
        intro hi m hm hcm
        have hi0 : i < k := Nat.lt_of_succ_lt hi
        have i_rec := ih hi0 m hm hcm
        dsimp only [b_nat, bBranch]
        rw [dif_pos hi]
        have hp_mem0 : γ (t ⟨i + 1, by omega⟩) ∈ U ⟨i, hi0⟩ := by
          refine hU_cov ⟨i, hi0⟩ ⟨t ⟨i + 1, by omega⟩, ⟨?_, le_refl _⟩, rfl⟩
          exact (ht_mono (Fin.castSucc_lt_succ (i := (⟨i, hi0⟩ : Fin k)))).le
        have hp_mem1 : γ (t ⟨i + 1, by omega⟩) ∈ U ⟨i + 1, hi⟩ := by
          refine hU_cov ⟨i + 1, hi⟩ ⟨t ⟨i + 1, by omega⟩, ⟨le_refl _, ?_⟩, rfl⟩
          exact (ht_mono (Fin.castSucc_lt_succ (i := (⟨i + 1, hi⟩ : Fin k)))).le
        have hn0 := hρ_ratio (τ ⟨i, hi0⟩) m hm hcm _ hp_mem0
        have hneq0 : riemannZeta ((m : ℂ) * γ (t ⟨i + 1, by omega⟩)) /
            riemannZeta ((m : ℂ) * γ (c_pts ⟨i, hi0⟩)) ≠ 0 :=
          Complex.slitPlane_ne_zero (mem_slitPlane_of_norm_sub_one_lt_one (by linarith))
        have hn1 := hρ_ratio (τ ⟨i + 1, hi⟩) m hm hcm _ hp_mem1
        have hneq1 : riemannZeta ((m : ℂ) * γ (t ⟨i + 1, by omega⟩)) /
            riemannZeta ((m : ℂ) * γ (c_pts ⟨i + 1, hi⟩)) ≠ 0 :=
          Complex.slitPlane_ne_zero (mem_slitPlane_of_norm_sub_one_lt_one (by linarith))
        have hzp : riemannZeta ((m : ℂ) * γ (t ⟨i + 1, by omega⟩)) ≠ 0 :=
          (hγ _ (ht_mem ⟨i + 1, by omega⟩)).2 m (Finset.mem_Icc.mp hm).1 hcm |>.2
        have hzc0 : riemannZeta ((m : ℂ) * γ (c_pts ⟨i, hi0⟩)) ≠ 0 :=
          (hγ _ (τ ⟨i, hi0⟩).2).2 m (Finset.mem_Icc.mp hm).1 hcm |>.2
        have hzc1 : riemannZeta ((m : ℂ) * γ (c_pts ⟨i + 1, hi⟩)) ≠ 0 :=
          (hγ _ (τ ⟨i + 1, hi⟩).2).2 m (Finset.mem_Icc.mp hm).1 hcm |>.2
        rw [Complex.exp_sub, Complex.exp_add, i_rec, Complex.exp_log hneq0, Complex.exp_log hneq1]
        field_simp [hzp, hzc0, hzc1]
  let g : Fin k → ℂ → ℂ := fun i s =>
    H N z s * ∏ m ∈ Finset.Icc 1 N,
      Complex.exp (c m z * (if c m z = 0 then 0 else
        b_nat i.1 m + Complex.log (riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (c_pts i)))))
  refine ⟨k, hk1, t, U, g, ht0, htk, ht_mono, ?_, ?_, ?_⟩
  · intro i
    refine ⟨Metric.isOpen_ball, hU_cov i, ?_⟩
    refine DifferentiableOn.analyticOnNhd (fun s hs => DifferentiableAt.differentiableWithinAt ?_)
      Metric.isOpen_ball
    have hsW : s ∈ W := hρ_W (τ i) hs
    refine (analyticOnNhd_H hN z s hsW.1).differentiableAt.fun_mul ?_
    refine DifferentiableAt.fun_finsetProd fun m hm => ?_
    by_cases hcm : c m z = 0
    · have heq : (fun w => Complex.exp (c m z * (if c m z = 0 then 0 else
          b_nat i.1 m + Complex.log (riemannZeta ((m : ℂ) * w) / riemannZeta ((m : ℂ) * γ (c_pts i)))))) =
          fun _ => (1 : ℂ) := by
        ext w; rw [hcm, zero_mul, Complex.exp_zero]
      rw [heq]
      exact differentiableAt_const _
    · have hnorm := hρ_ratio (τ i) m hm hcm s hs
      have hslit : riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (c_pts i)) ∈ Complex.slitPlane :=
        mem_slitPlane_of_norm_sub_one_lt_one (by linarith)
      obtain ⟨hm1, _⟩ := hsW.2 m hm hcm
      have hz_diff : DifferentiableAt ℂ
          (fun w => riemannZeta ((m : ℂ) * w) / riemannZeta ((m : ℂ) * γ (c_pts i))) s :=
        ((differentiableAt_riemannZeta hm1).comp s
          ((differentiableAt_const _).fun_mul differentiableAt_id)).div_const _
      have hlog_diff : DifferentiableAt ℂ (fun w =>
          b_nat i.1 m + Complex.log (riemannZeta ((m : ℂ) * w) / riemannZeta ((m : ℂ) * γ (c_pts i)))) s :=
        (differentiableAt_const _).fun_add (differentiableAt_log_comp hz_diff hslit)
      have hsub_diff : DifferentiableAt ℂ (fun w => Complex.exp (c m z * (if c m z = 0 then 0 else
          b_nat i.1 m + Complex.log (riemannZeta ((m : ℂ) * w) / riemannZeta ((m : ℂ) * γ (c_pts i)))))) s := by
        simpa only [if_neg hcm] using (hlog_diff.const_mul (c m z)).cexp
      exact hsub_diff
  · have h0_mem : γ 0 ∈ U ⟨0, hk1⟩ := by
      have h0_sub : t (Fin.castSucc ⟨0, hk1⟩) = 0 := ht0
      exact hU_cov ⟨0, hk1⟩ ⟨0, ⟨h0_sub.le,
        h0_sub ▸ (ht_mono (Fin.castSucc_lt_succ (i := (⟨0, hk1⟩ : Fin k)))).le⟩, rfl⟩
    have hre1 : ∀ᶠ s in nhds (γ 0), (1 : ℝ) < s.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h0re)
    have hm_all : ∀ m ∈ Finset.Icc 1 N, ∀ᶠ s in nhds (γ 0),
        Complex.exp (c m z * (if c m z = 0 then 0 else
          b_nat 0 m + Complex.log (riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (c_pts ⟨0, hk1⟩))))) =
        Complex.exp (c m z * zetaLog ((m : ℂ) * s)) := by
      intro m hm
      by_cases hcm : c m z = 0
      · exact Filter.Eventually.of_forall fun s => by simp [hcm]
      · let d : ℂ → ℂ := fun s =>
          (b_nat 0 m + Complex.log (riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (c_pts ⟨0, hk1⟩)))) -
          zetaLog ((m : ℂ) * s)
        have hda : d (γ 0) = 0 := by
          dsimp [d, b_nat, bBranch]
          rw [if_neg hcm]
          ring
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have h0W := hρ_W (τ ⟨0, hk1⟩) h0_mem
        obtain ⟨hm1_ne, _⟩ := h0W.2 m hm hcm
        have hms0 : 1 < ((m : ℂ) * γ 0).re := by
          have : ((m : ℂ) * γ 0).re = (m : ℝ) * (γ 0).re := by
            rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
          rw [this]
          have hm_le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          nlinarith
        have hcont_d : ContinuousAt d (γ 0) := by
          have hnorm := hρ_ratio (τ ⟨0, hk1⟩) m hm hcm (γ 0) h0_mem
          have hslit := mem_slitPlane_of_norm_sub_one_lt_one (by linarith)
          have hz_diff : DifferentiableAt ℂ
              (fun w => riemannZeta ((m : ℂ) * w) / riemannZeta ((m : ℂ) * γ (c_pts ⟨0, hk1⟩))) (γ 0) :=
            ((differentiableAt_riemannZeta hm1_ne).comp (γ 0)
              ((differentiableAt_const _).fun_mul differentiableAt_id)).div_const _
          have hlog_an : ContinuousAt (fun w => b_nat 0 m + Complex.log (riemannZeta ((m : ℂ) * w) / riemannZeta ((m : ℂ) * γ (c_pts ⟨0, hk1⟩)))) (γ 0) :=
            continuousAt_const.add (differentiableAt_log_comp hz_diff hslit).continuousAt
          have hzl_an : ContinuousAt (fun w => zetaLog ((m : ℂ) * w)) (γ 0) :=
            ((analyticOnNhd_zetaLog _ hms0).differentiableAt.comp (γ 0)
              ((differentiableAt_const _).fun_mul differentiableAt_id)).continuousAt
          exact hlog_an.sub hzl_an
        have hexp_d : ∀ᶠ s in nhds (γ 0), Complex.exp (d s) = 1 := by
          have hU0 : ∀ᶠ s in nhds (γ 0), s ∈ U ⟨0, hk1⟩ := Metric.isOpen_ball.mem_nhds h0_mem
          filter_upwards [hU0, hre1] with s hsU hs1
          dsimp [d]
          rw [Complex.exp_sub, Complex.exp_add, hb_exp 0 hk1 m hm hcm]
          have hnorm := hρ_ratio (τ ⟨0, hk1⟩) m hm hcm s hsU
          have hne_q : riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (c_pts ⟨0, hk1⟩)) ≠ 0 :=
            Complex.slitPlane_ne_zero (mem_slitPlane_of_norm_sub_one_lt_one (by linarith))
          have hms : 1 < ((m : ℂ) * s).re := by
            have : ((m : ℂ) * s).re = (m : ℝ) * s.re := by
              rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
            rw [this]
            have hm_le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            nlinarith
          have hsW := hρ_W (τ ⟨0, hk1⟩) hsU
          have hzc0 : riemannZeta ((m : ℂ) * γ (c_pts ⟨0, hk1⟩)) ≠ 0 :=
            (hγ (τ ⟨0, hk1⟩).1 (τ ⟨0, hk1⟩).2).2 m hm1 hcm |>.2
          have hzs : riemannZeta ((m : ℂ) * s) ≠ 0 := (hsW.2 m hm hcm).2
          rw [Complex.exp_log hne_q, exp_zetaLog_eq hms]
          field_simp [hzc0, hzs]
        filter_upwards [eventually_eq_zero_of_exp_eq_one hcont_d hda hexp_d] with s hs0
        rw [if_neg hcm]
        have heq : b_nat 0 m + Complex.log (riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (c_pts ⟨0, hk1⟩))) =
            zetaLog ((m : ℂ) * s) := sub_eq_zero.mp hs0
        rw [heq]
    have hm_all' : ∀ᶠ s in nhds (γ 0), ∀ m ∈ Finset.Icc 1 N,
        Complex.exp (c m z * (if c m z = 0 then 0 else
          b_nat 0 m + Complex.log (riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (c_pts ⟨0, hk1⟩))))) =
        Complex.exp (c m z * zetaLog ((m : ℂ) * s)) :=
      eventually_all_finset (Finset.Icc 1 N) _ hm_all
    filter_upwards [hre1, hm_all'] with s hs1 hm_eq
    dsimp [g]
    rw [Finset.prod_congr rfl hm_eq, ← factorization_F hN z s hs1]
  · intro i hi
    let p : ℂ := γ (t ⟨i + 1, by omega⟩)
    have hp_mem0 : p ∈ U ⟨i, by omega⟩ := by
      refine hU_cov ⟨i, by omega⟩ ⟨t ⟨i + 1, by omega⟩, ⟨?_, le_refl _⟩, rfl⟩
      exact (ht_mono (Fin.castSucc_lt_succ (i := (⟨i, by omega⟩ : Fin k)))).le
    have hp_mem1 : p ∈ U ⟨i + 1, hi⟩ := by
      refine hU_cov ⟨i + 1, hi⟩ ⟨t ⟨i + 1, by omega⟩, ⟨le_refl _, ?_⟩, rfl⟩
      exact (ht_mono (Fin.castSucc_lt_succ (i := (⟨i + 1, hi⟩ : Fin k)))).le
    have hm_all : ∀ m ∈ Finset.Icc 1 N, ∀ᶠ s in nhds p,
        Complex.exp (c m z * (if c m z = 0 then 0 else
          b_nat i m + Complex.log (riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (c_pts ⟨i, by omega⟩))))) =
        Complex.exp (c m z * (if c m z = 0 then 0 else
          b_nat (i + 1) m + Complex.log (riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (c_pts ⟨i + 1, hi⟩))))) := by
      intro m hm
      by_cases hcm : c m z = 0
      · exact Filter.Eventually.of_forall fun s => by simp [hcm]
      · let d : ℂ → ℂ := fun s =>
          (b_nat i m + Complex.log (riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (c_pts ⟨i, by omega⟩)))) -
          (b_nat (i + 1) m + Complex.log (riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (c_pts ⟨i + 1, hi⟩))))
        have hda : d p = 0 := by
          dsimp [d, b_nat, bBranch]
          rw [dif_pos hi]
          ring
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hpW := hρ_W (τ ⟨i, by omega⟩) hp_mem0
        obtain ⟨hm1_ne, _⟩ := hpW.2 m hm hcm
        have hcont_d : ContinuousAt d p := by
          have hnorm0 := hρ_ratio (τ ⟨i, by omega⟩) m hm hcm p hp_mem0
          have hslit0 := mem_slitPlane_of_norm_sub_one_lt_one (by linarith)
          have hnorm1 := hρ_ratio (τ ⟨i + 1, hi⟩) m hm hcm p hp_mem1
          have hslit1 := mem_slitPlane_of_norm_sub_one_lt_one (by linarith)
          have hz_diff0 : DifferentiableAt ℂ
              (fun w => riemannZeta ((m : ℂ) * w) / riemannZeta ((m : ℂ) * γ (c_pts ⟨i, by omega⟩))) p :=
            ((differentiableAt_riemannZeta hm1_ne).comp p
              ((differentiableAt_const _).fun_mul differentiableAt_id)).div_const _
          have hz_diff1 : DifferentiableAt ℂ
              (fun w => riemannZeta ((m : ℂ) * w) / riemannZeta ((m : ℂ) * γ (c_pts ⟨i + 1, hi⟩))) p :=
            ((differentiableAt_riemannZeta hm1_ne).comp p
              ((differentiableAt_const _).fun_mul differentiableAt_id)).div_const _
          have hz_an0 : ContinuousAt (fun w => b_nat i m + Complex.log (riemannZeta ((m : ℂ) * w) / riemannZeta ((m : ℂ) * γ (c_pts ⟨i, by omega⟩)))) p :=
            continuousAt_const.add (differentiableAt_log_comp hz_diff0 hslit0).continuousAt
          have hz_an1 : ContinuousAt (fun w => b_nat (i + 1) m + Complex.log (riemannZeta ((m : ℂ) * w) / riemannZeta ((m : ℂ) * γ (c_pts ⟨i + 1, hi⟩)))) p :=
            continuousAt_const.add (differentiableAt_log_comp hz_diff1 hslit1).continuousAt
          exact hz_an0.sub hz_an1
        have hexp_d : ∀ᶠ s in nhds p, Complex.exp (d s) = 1 := by
          have hU0 : ∀ᶠ s in nhds p, s ∈ U ⟨i, by omega⟩ := Metric.isOpen_ball.mem_nhds hp_mem0
          have hU1 : ∀ᶠ s in nhds p, s ∈ U ⟨i + 1, hi⟩ := Metric.isOpen_ball.mem_nhds hp_mem1
          filter_upwards [hU0, hU1] with s hs0 hs1
          dsimp [d]
          rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add,
            hb_exp i (by omega) m hm hcm, hb_exp (i + 1) hi m hm hcm]
          have hnorm0 := hρ_ratio (τ ⟨i, by omega⟩) m hm hcm s hs0
          have hnorm1 := hρ_ratio (τ ⟨i + 1, hi⟩) m hm hcm s hs1
          have hneq0 : riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (c_pts ⟨i, by omega⟩)) ≠ 0 :=
            Complex.slitPlane_ne_zero (mem_slitPlane_of_norm_sub_one_lt_one (by linarith))
          have hneq1 : riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (c_pts ⟨i + 1, hi⟩)) ≠ 0 :=
            Complex.slitPlane_ne_zero (mem_slitPlane_of_norm_sub_one_lt_one (by linarith))
          have hsW := hρ_W (τ ⟨i, by omega⟩) hs0
          have hzs : riemannZeta ((m : ℂ) * s) ≠ 0 := (hsW.2 m hm hcm).2
          have hzc0 : riemannZeta ((m : ℂ) * γ (c_pts ⟨i, by omega⟩)) ≠ 0 :=
            (hγ _ (τ ⟨i, by omega⟩).2).2 m hm1 hcm |>.2
          have hzc1 : riemannZeta ((m : ℂ) * γ (c_pts ⟨i + 1, hi⟩)) ≠ 0 :=
            (hγ _ (τ ⟨i + 1, hi⟩).2).2 m hm1 hcm |>.2
          rw [Complex.exp_log hneq0, Complex.exp_log hneq1]
          field_simp [hzc0, hzc1, hzs]
        filter_upwards [eventually_eq_zero_of_exp_eq_one hcont_d hda hexp_d] with s hs0
        rw [if_neg hcm, if_neg hcm, sub_eq_zero.mp hs0]
    have hm_all' : ∀ᶠ s in nhds p, ∀ m ∈ Finset.Icc 1 N,
        Complex.exp (c m z * (if c m z = 0 then 0 else
          b_nat i m + Complex.log (riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (c_pts ⟨i, by omega⟩))))) =
        Complex.exp (c m z * (if c m z = 0 then 0 else
          b_nat (i + 1) m + Complex.log (riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (c_pts ⟨i + 1, hi⟩))))) :=
      eventually_all_finset (Finset.Icc 1 N) _ hm_all
    filter_upwards [hm_all'] with s hs_eq
    dsimp [g]
    rw [Finset.prod_congr rfl hs_eq]

private lemma norm_exp_real_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have heq : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I) := by
    have hcos : Real.cos θ - 1 = -2 * (Real.sin (θ / 2)) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      have hc := Real.sin_sq_add_cos_sq (θ / 2)
      have : 2 * (θ / 2) = θ := by ring
      rw [this] at h
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      have : 2 * (θ / 2) = θ := by ring
      rwa [this] at h
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
        Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [hcos]; ring
    · simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [hsin]; ring
  rw [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul, abs_two]
  have hsin_le : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have habs_div : |θ / 2| = |θ| / 2 := by rw [abs_div, abs_two]
  linarith

private lemma zetaLog_ofReal_im_eq_zero {x : ℝ} (hx : 1 < x) :
    (zetaLog (x : ℂ)).im = 0 := by
  rw [zetaLog_eq_tsum_logTerm]
  have hsum : Summable (fun p : Nat.Primes => logTerm p 1 (x : ℂ)) :=
    summable_zetaLog_primes (by simpa using hx)
  have h_im_p : ∀ p : Nat.Primes, (logTerm p 1 (x : ℂ)).im = 0 := by
    intro p
    dsimp [logTerm]
    have hksum : Summable (fun k : ℕ =>
        (p : ℂ) ^ (-(((1 : ℕ) : ℂ) * ((k : ℂ) + 1) * (x : ℂ))) / ((k : ℂ) + 1)) :=
      summable_logTerm p (le_refl 1) (by simpa using lt_trans zero_lt_one hx)
    have him0 : ∀ k : ℕ, ((p : ℂ) ^ (-(((1 : ℕ) : ℂ) * ((k : ℂ) + 1) * (x : ℂ))) / ((k : ℂ) + 1)).im = 0 := by
      intro k
      have hterm : (p : ℂ) ^ (-(((1 : ℕ) : ℂ) * ((k : ℂ) + 1) * (x : ℂ))) / ((k : ℂ) + 1) =
          (((p : ℝ) ^ (-(((k : ℝ) + 1) * x)) / ((k : ℝ) + 1) : ℝ) : ℂ) := by
        have hp_eq : (p : ℂ) = ((p : ℝ) : ℂ) := (Complex.ofReal_natCast p).symm
        have hexp_eq : -(((1 : ℕ) : ℂ) * ((k : ℂ) + 1) * (x : ℂ)) =
            ((-(((k : ℝ) + 1) * x) : ℝ) : ℂ) := by push_cast; ring
        have hden_eq : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [hp_eq, hexp_eq, hden_eq, ← Complex.ofReal_cpow (Nat.cast_nonneg _), ← Complex.ofReal_div]
      rw [hterm, Complex.ofReal_im]
    have ht : Filter.Tendsto (fun s : Finset ℕ =>
        ∑ k ∈ s, ((p : ℂ) ^ (-(((1 : ℕ) : ℂ) * ((k : ℂ) + 1) * (x : ℂ))) / ((k : ℂ) + 1)).im)
        Filter.atTop
        (nhds (∑' k : ℕ, (p : ℂ) ^ (-(((1 : ℕ) : ℂ) * ((k : ℂ) + 1) * (x : ℂ))) / ((k : ℂ) + 1)).im) := by
      refine (Complex.continuous_im.continuousAt.tendsto.comp hksum.hasSum).congr fun s => ?_
      exact complex_sum_im s _
    have hz : Filter.Tendsto (fun s : Finset ℕ =>
        ∑ k ∈ s, ((p : ℂ) ^ (-(((1 : ℕ) : ℂ) * ((k : ℂ) + 1) * (x : ℂ))) / ((k : ℂ) + 1)).im)
        Filter.atTop (nhds 0) := by
      simpa only [him0, Finset.sum_const_zero] using tendsto_const_nhds
    exact tendsto_nhds_unique ht hz
  have ht : Filter.Tendsto (fun s : Finset Nat.Primes => ∑ p ∈ s, (logTerm p 1 (x : ℂ)).im)
      Filter.atTop (nhds (∑' p : Nat.Primes, logTerm p 1 (x : ℂ)).im) := by
    refine (Complex.continuous_im.continuousAt.tendsto.comp hsum.hasSum).congr fun s => ?_
    exact complex_sum_im s _
  have hz : Filter.Tendsto (fun s : Finset Nat.Primes => ∑ p ∈ s, (logTerm p 1 (x : ℂ)).im)
      Filter.atTop (nhds 0) := by
    simpa only [h_im_p, Finset.sum_const_zero] using tendsto_const_nhds
  exact tendsto_nhds_unique ht hz

private lemma monodromy_F (z : ℂ) (hz : z ∉ Set.range (Int.cast : ℤ → ℂ)) :
    ∃ (δ : ℝ) (G : ℂ → ℂ), 0 < δ ∧ δ < 1 / 2 ∧
      AnalyticOnNhd ℂ G (Metric.ball 1 δ) ∧ G 1 ≠ 0 ∧
      (∀ s ∈ Metric.ball 1 δ, 1 < s.re → F z s = (s - 1) ^ (-z) * G s) ∧
      let r : ℝ := δ / 2
      let γ : ℝ → ℂ := fun t => 1 + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
      ∃ (k : ℕ) (hk : 1 ≤ k) (t : Fin (k + 1) → ℝ) (U : Fin k → Set ℂ) (g : Fin k → ℂ → ℂ),
        t 0 = 0 ∧ t ⟨k, Nat.lt_succ_self k⟩ = 1 ∧ StrictMono t ∧
        (∀ i : Fin k, IsOpen (U i) ∧
          γ '' Set.Icc (t i.castSucc) (t i.succ) ⊆ U i ∧
          AnalyticOnNhd ℂ (g i) (U i)) ∧
        (∀ᶠ s in nhds (γ 0), g ⟨0, by omega⟩ s = F z s) ∧
        (∀ (i : ℕ) (hi : i + 1 < k),
          ∀ᶠ s in nhds (γ (t ⟨i + 1, by omega⟩)),
            g ⟨i, by omega⟩ s = g ⟨i + 1, hi⟩ s) ∧
        (∀ᶠ s in nhds (γ 0),
          g ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ s =
            Complex.exp (-2 * Real.pi * Complex.I * z) * F z s) ∧
        Complex.exp (-2 * Real.pi * Complex.I * z) ≠ 1 := by
  let φ : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
  have hφ1 : φ 1 = 1 := Function.update_self 1 1 _
  have hφ_ne : ∀ {s : ℂ}, s ≠ 1 → φ s = (s - 1) * riemannZeta s := fun hs =>
    Function.update_of_ne hs 1 _
  have hφ_cont1 : ContinuousAt φ 1 := by
    rw [ContinuousAt, hφ1, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp riemannZeta_residue_one ε hε
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨Metric.ball 1 δ₀, Metric.ball_mem_nhds 1 hδ₀_pos, fun s hs => ?_⟩
    by_cases hs1 : s = 1
    · simpa [hs1, hφ1] using hε
    · rw [hφ_ne hs1]
      exact hδ₀ hs1 (Metric.mem_ball.mp hs)
  have hφ_an : AnalyticOnNhd ℂ φ Set.univ := by
    have hdiff_compl : DifferentiableOn ℂ φ {(1 : ℂ)}ᶜ := by
      intro w hw
      have hd := (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw)
      have hcon : φ =ᶠ[nhds w] fun u => (u - 1) * riemannZeta u :=
        Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hw) fun u hu => hφ_ne hu
      exact (hd.congr_of_eventuallyEq hcon).differentiableWithinAt
    have h_an_compl := hdiff_compl.analyticOnNhd isOpen_compl_singleton
    intro s _
    by_cases hs1 : s = 1
    · subst hs1
      have hdiff_punct : ∀ᶠ w in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, DifferentiableAt ℂ φ w := by
        refine eventually_nhdsWithin_of_forall fun w hw => ?_
        exact (h_an_compl w hw).differentiableAt
      exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff_punct hφ_cont1
    · exact h_an_compl s hs1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hφ_cont1.tendsto (1 / 2) (by norm_num))
  let δ : ℝ := min δ₁ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by norm_num)
  have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hφ_ball : ∀ s ∈ Metric.ball 1 δ, ‖φ s - 1‖ < 1 / 2 := by
    intro s hs
    have hlt1 : dist s 1 < δ₁ :=
      lt_of_lt_of_le (show dist s 1 < min δ₁ (1 / 4) from Metric.mem_ball.mp hs) (min_le_left δ₁ (1 / 4))
    simpa only [hφ1, dist_eq_norm] using hδ₁ hlt1
  have hball_re : ∀ s ∈ Metric.ball (1 : ℂ) δ, (1 : ℝ) / 2 < s.re := by
    intro s hs
    have hmem : ‖s - 1‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hnorm : ‖s - 1‖ < 1 / 4 := lt_of_lt_of_le hmem (min_le_right _ _)
    have hre : 1 - s.re ≤ ‖1 - s‖ := by
      have : 1 - s.re = (1 - s).re := by simp
      rw [this]; exact Complex.re_le_norm _
    rw [norm_sub_rev] at hnorm
    linarith
  let G : ℂ → ℂ := fun s => H 1 z s * Complex.exp (z * Complex.log (φ s))
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball 1 δ) := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => DifferentiableAt.differentiableWithinAt ?_)
      Metric.isOpen_ball
    have hH_diff := (analyticOnNhd_H (le_refl 1) z s (lt_of_eq_of_lt (by norm_num) (hball_re s hs))).differentiableAt
    have hslit : φ s ∈ Complex.slitPlane := mem_slitPlane_of_norm_sub_one_lt_one (by linarith [hφ_ball s hs])
    have hlog_diff : DifferentiableAt ℂ (fun w => Complex.log (φ w)) s :=
      (Complex.differentiableAt_log hslit).comp s (hφ_an s (Set.mem_univ _)).differentiableAt
    exact hH_diff.fun_mul (hlog_diff.const_mul z).cexp
  have hH1_ne : H 1 z 1 ≠ 0 := by
    obtain ⟨S₀, _, hprod, _⟩ := hasProd_and_eq_H_near (le_refl 1) z (by norm_num : (1 : ℝ) / (((1 : ℕ) : ℝ) + 1) < (3 / 4 : ℝ))
    have hp1 := hprod 1 (by norm_num)
    have hp2 := hasProd_H (le_refl 1) z 1 (by norm_num)
    rw [hp2.unique hp1]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p _ => ?_) (Complex.exp_ne_zero _)
    dsimp [H_factor]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun m _ => Complex.exp_ne_zero _)
    intro h0
    apply hz
    refine ⟨-(p.1 : ℤ), ?_⟩
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
    have hpow : (p : ℂ) ^ (-1 : ℂ) = (p : ℂ)⁻¹ := by
      rw [show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast, pow_one]
    rw [hpow] at h0
    have hmul : (p : ℂ) * (1 + z * (p : ℂ)⁻¹) = (p : ℂ) * 0 := congrArg ((p : ℂ) * ·) h0
    rw [mul_add, mul_one, mul_zero, ← mul_assoc, mul_comm (p : ℂ) z, mul_assoc,
      mul_inv_cancel₀ hp0, mul_one] at hmul
    push_cast
    linear_combination -hmul
  have hG1_ne : G 1 ≠ 0 := by
    dsimp [G]
    rw [hφ1, Complex.log_one, mul_zero, Complex.exp_zero, mul_one]
    exact hH1_ne
  have hF_eq_ball : ∀ s ∈ Metric.ball (1 : ℂ) δ, 1 < s.re → F z s = (s - 1) ^ (-z) * G s := by
    let U₁ : Set ℂ := Metric.ball 1 δ ∩ {s : ℂ | 1 < s.re}
    have hU₁_open : IsOpen U₁ :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hU₁_conv : Convex ℝ U₁ := by
      refine (convex_ball (1 : ℂ) δ).inter fun x hx y hy a b ha hb hab => ?_
      change 1 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      have hx' : (1 : ℝ) < x.re := hx
      have hy' : (1 : ℝ) < y.re := hy
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1, zero_mul, one_mul, zero_add]
        exact hy'
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    have hU₁_pre : IsPreconnected U₁ := hU₁_conv.isPreconnected
    let s₀ : ℂ := ((1 + δ / 2 : ℝ) : ℂ)
    have hs₀_mem : s₀ ∈ U₁ := by
      refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
      · dsimp only [s₀]
        have heq : ((1 + δ / 2 : ℝ) : ℂ) - 1 = ((δ / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [dist_eq_norm, heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      · show (1 : ℝ) < s₀.re
        simp [s₀]
        exact hδ_pos
    let diff : ℂ → ℂ := fun s => zetaLog s - (Complex.log (φ s) - Complex.log (s - 1))
    have hdiff_exp : ∀ s ∈ U₁, Complex.exp (diff s) = 1 := by
      intro s hs
      dsimp [diff]
      have hs1 : s ≠ 1 := fun h => by have := hs.2; rw [h] at this; simp at this
      have hslit_s1 : s - 1 ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; left
        have hsre : (1 : ℝ) < s.re := hs.2
        simpa using sub_pos.mpr hsre
      have hslit_phi : φ s ∈ Complex.slitPlane :=
        mem_slitPlane_of_norm_sub_one_lt_one (by linarith [hφ_ball s hs.1])
      have hne_phi : φ s ≠ 0 := Complex.slitPlane_ne_zero hslit_phi
      have hne_s1 : s - 1 ≠ 0 := Complex.slitPlane_ne_zero hslit_s1
      have hne_z : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (le_of_lt hs.2)
      rw [Complex.exp_sub, Complex.exp_sub, exp_zetaLog_eq hs.2, Complex.exp_log hne_phi,
        Complex.exp_log hne_s1, hφ_ne hs1]
      field_simp [hne_s1, hne_z]
    have hdiff_s₀ : diff s₀ = 0 := by
      have him_zl : (zetaLog s₀).im = 0 := zetaLog_ofReal_im_eq_zero (by linarith)
      have hphi_pos : ∃ r_p : ℝ, 0 < r_p ∧ φ s₀ = (r_p : ℂ) := by
        have hs₀1 : s₀ ≠ 1 := fun h => by have := hs₀_mem.2; rw [h] at this; simp at this
        rw [hφ_ne hs₀1]
        have hexp_pos : riemannZeta s₀ = ((Real.exp (zetaLog s₀).re : ℝ) : ℂ) := by
          rw [← exp_zetaLog_eq hs₀_mem.2]
          have hre : zetaLog s₀ = ((zetaLog s₀).re : ℂ) := Complex.ext rfl (by simp [him_zl])
          conv_lhs => rw [hre, ← Complex.ofReal_exp]
        refine ⟨(δ / 2) * Real.exp (zetaLog s₀).re, mul_pos (by positivity) (Real.exp_pos _), ?_⟩
        rw [hexp_pos]
        dsimp [s₀]
        push_cast; ring
      rcases hphi_pos with ⟨r_p, hr_p_pos, hr_p⟩
      have him_phi : (Complex.log (φ s₀)).im = 0 := by
        rw [hr_p, Complex.log_im, Complex.arg_ofReal_of_nonneg hr_p_pos.le]
      have him_s1 : (Complex.log (s₀ - 1)).im = 0 := by
        have hs1_eq : s₀ - 1 = ((δ / 2 : ℝ) : ℂ) := by dsimp [s₀]; push_cast; ring
        rw [hs1_eq, Complex.log_im, Complex.arg_ofReal_of_nonneg (by positivity)]
      have him_diff : (diff s₀).im = 0 := by
        dsimp [diff]
        simp [him_zl, him_phi, him_s1]
      have hexp1 := hdiff_exp s₀ hs₀_mem
      have hre_exp : Real.exp (diff s₀).re = 1 := by
        have hre : diff s₀ = ((diff s₀).re : ℂ) := Complex.ext rfl (by simp [him_diff])
        rw [hre, ← Complex.ofReal_exp] at hexp1
        exact Complex.ofReal_inj.mp hexp1
      have hre0 : (diff s₀).re = 0 := by
        simpa [Real.log_exp, Real.log_one] using congrArg Real.log hre_exp
      exact Complex.ext hre0 him_diff
    have hdiff_cont : ContinuousOn diff U₁ := by
      intro s hs
      have h1 : ContinuousAt zetaLog s := (analyticOnNhd_zetaLog s hs.2).continuousAt
      have h2 : ContinuousAt (fun w => Complex.log (φ w)) s := by
        have hslit : φ s ∈ Complex.slitPlane := mem_slitPlane_of_norm_sub_one_lt_one (by linarith [hφ_ball s hs.1])
        exact ((Complex.differentiableAt_log hslit).comp s (hφ_an s (Set.mem_univ _)).differentiableAt).continuousAt
      have h3 : ContinuousAt (fun w => Complex.log (w - 1)) s := by
        have hslit : s - 1 ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; left
          have : (1 : ℝ) < s.re := hs.2
          simpa using sub_pos.mpr this
        exact (differentiableAt_log_comp (differentiableAt_id.sub_const (1 : ℂ)) hslit).continuousAt
      exact ((h1.sub (h2.sub h3))).continuousWithinAt
    let A : Set ℂ := {s : ℂ | s ∈ U₁ ∧ diff s = 0}
    let B : Set ℂ := {s : ℂ | s ∈ U₁ ∧ diff s ≠ 0}
    have hloc_const : ∀ a ∈ U₁, ∀ᶠ s in nhds a, diff s = diff a := by
      intro a ha
      have hcont_a : ContinuousAt (fun s => diff s - diff a) a :=
        (hdiff_cont.continuousAt (hU₁_open.mem_nhds ha)).sub continuousAt_const
      have hexp_a : ∀ᶠ s in nhds a, Complex.exp (diff s - diff a) = 1 := by
        filter_upwards [hU₁_open.mem_nhds ha] with s hs
        rw [Complex.exp_sub, hdiff_exp s hs, hdiff_exp a ha, div_one]
      filter_upwards [eventually_eq_zero_of_exp_eq_one hcont_a (sub_self _) hexp_a] with s hs0
      exact sub_eq_zero.mp hs0
    have hA_open : IsOpen A := by
      rw [isOpen_iff_mem_nhds]
      intro a ha
      filter_upwards [hU₁_open.mem_nhds ha.1, hloc_const a ha.1] with s hs1 hs2
      exact ⟨hs1, hs2.trans ha.2⟩
    have hB_open : IsOpen B := by
      rw [isOpen_iff_mem_nhds]
      intro a ha
      filter_upwards [hU₁_open.mem_nhds ha.1, hloc_const a ha.1] with s hs1 hs2
      exact ⟨hs1, fun h => ha.2 (hs2.symm.trans h)⟩
    have hU₁_sub_A : U₁ ⊆ A := by
      refine hU₁_pre.subset_left_of_subset_union hA_open hB_open ?_ ?_ ⟨s₀, hs₀_mem, ⟨hs₀_mem, hdiff_s₀⟩⟩
      · exact Set.disjoint_left.mpr fun s hsA hsB => hsB.2 hsA.2
      · intro s hs
        by_cases h0 : diff s = 0
        · exact Or.inl ⟨hs, h0⟩
        · exact Or.inr ⟨hs, h0⟩
    intro s hs1 hs_re
    have hdiff0 : diff s = 0 := (hU₁_sub_A ⟨hs1, hs_re⟩).2
    have hzl_eq : zetaLog s = Complex.log (φ s) - Complex.log (s - 1) := sub_eq_zero.mp hdiff0
    have hF1 := factorization_F (le_refl 1) z s hs_re
    have hprod1 : (∏ m ∈ Finset.Icc 1 1, Complex.exp (c m z * zetaLog ((m : ℂ) * s))) =
        Complex.exp (z * zetaLog s) := by
      simp only [Finset.Icc_self, Finset.prod_singleton, Nat.cast_one, one_mul, c_one_eq]
    have hs1_ne : s - 1 ≠ 0 := by intro h; have : s = 1 := sub_eq_zero.mp h; rw [this] at hs_re; simp at hs_re
    rw [hF1, hprod1, hzl_eq, Complex.cpow_def_of_ne_zero hs1_ne]
    dsimp [G]
    rw [mul_comm (Complex.exp (Complex.log (s - 1) * -z)) _, mul_assoc, ← Complex.exp_add]
    congr 1
    congr 1
    ring
  refine ⟨δ, G, hδ_pos, hδ_lt, hG_an, hG1_ne, hF_eq_ball, ?_⟩
  let r : ℝ := δ / 2
  let γ : ℝ → ℂ := fun t => 1 + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
  have hr_pos : 0 < r := by positivity
  let k : ℕ := 16
  have hk1 : 1 ≤ k := by decide
  let t : Fin (k + 1) → ℝ := fun i => (i.1 : ℝ) / (k : ℝ)
  have ht0 : t 0 = 0 := by simp [t]
  have htk : t ⟨k, Nat.lt_succ_self k⟩ = 1 := by simp [t, k]
  have ht_mono : StrictMono t := fun i j hij =>
    div_lt_div_of_pos_right (by exact_mod_cast hij) (by norm_num : (0 : ℝ) < (k : ℝ))
  let U : Fin k → Set ℂ := fun i => Metric.ball (γ (t i.castSucc)) r
  have hU_sub : ∀ i : Fin k, U i ⊆ Metric.ball 1 δ := by
    intro i s hs
    rw [Metric.mem_ball, dist_eq_norm] at hs ⊢
    have hnorm_c : ‖γ (t i.castSucc) - 1‖ = r := by
      dsimp [γ]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        show (2 * Real.pi * Complex.I * (t i.castSucc : ℂ)) =
          ((2 * Real.pi * t i.castSucc : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    calc
      ‖s - 1‖ = ‖(s - γ (t i.castSucc)) + (γ (t i.castSucc) - 1)‖ := by ring_nf
      _ ≤ ‖s - γ (t i.castSucc)‖ + ‖γ (t i.castSucc) - 1‖ := norm_add_le _ _
      _ < r + r := by rw [hnorm_c]; linarith
      _ = δ := by dsimp [r]; ring
  have hU_cov : ∀ i : Fin k, γ '' Set.Icc (t i.castSucc) (t i.succ) ⊆ U i := by
    rintro i _ ⟨s, hs, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : 0 ≤ s - t i.castSucc ∧ s - t i.castSucc ≤ 1 / 16 := by
      have hlen : t i.succ - t i.castSucc = 1 / 16 := by
        dsimp [t, k]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      exact ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
    have hdiff : γ s - γ (t i.castSucc) =
        (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t i.castSucc : ℂ)) *
          (Complex.exp (((2 * Real.pi * (s - t i.castSucc) : ℝ) : ℂ) * Complex.I) - 1) := by
      dsimp [γ]
      have hexp_eq : 2 * Real.pi * Complex.I * (s : ℂ) =
          2 * Real.pi * Complex.I * (t i.castSucc : ℂ) +
            ((2 * Real.pi * (s - t i.castSucc) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp_eq, Complex.exp_add]
      ring
    rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      show (2 * Real.pi * Complex.I * (t i.castSucc : ℂ)) =
        ((2 * Real.pi * t i.castSucc : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hθ_le : |2 * Real.pi * (s - t i.castSucc)| < 1 / 2 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) hsub.1)]
      calc
        2 * Real.pi * (s - t i.castSucc) ≤ 2 * Real.pi * (1 / 16) := by
          gcongr; exact hsub.2
        _ < 2 * 4 * (1 / 16) := by
          gcongr; exact Real.pi_lt_four
        _ = 1 / 2 := by norm_num
    calc
      r * ‖Complex.exp (((2 * Real.pi * (s - t i.castSucc) : ℝ) : ℂ) * Complex.I) - 1‖
          ≤ r * |2 * Real.pi * (s - t i.castSucc)| := by
            gcongr; exact norm_exp_real_I_sub_one_le _
      _ < r * (1 / 2) := by gcongr
      _ < r := by linarith
  have hU_slit : ∀ (i : Fin k) (s : ℂ), s ∈ U i →
      ‖(s - 1) / (γ (t i.castSucc) - 1) - 1‖ < 1 := by
    intro i s hs
    have hc_ne : γ (t i.castSucc) - 1 ≠ 0 := by
      dsimp [γ]
      rw [add_sub_cancel_left]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
    have hnorm_c : ‖γ (t i.castSucc) - 1‖ = r := by
      dsimp [γ]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        show (2 * Real.pi * Complex.I * (t i.castSucc : ℂ)) =
          ((2 * Real.pi * t i.castSucc : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hfrac : (s - 1) / (γ (t i.castSucc) - 1) - 1 = (s - γ (t i.castSucc)) / (γ (t i.castSucc) - 1) := by
      field_simp [hc_ne]
      ring
    rw [hfrac, norm_div, hnorm_c, div_lt_one hr_pos]
    dsimp only [U] at hs
    simpa [Metric.mem_ball, dist_eq_norm] using hs
  let g : Fin k → ℂ → ℂ := fun i s =>
    G s * Complex.exp (-z * ((Real.log r : ℂ) + 2 * Real.pi * Complex.I * (t i.castSucc : ℂ) +
      Complex.log ((s - 1) / (γ (t i.castSucc) - 1))))
  refine ⟨k, hk1, t, U, g, ht0, htk, ht_mono, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨Metric.isOpen_ball, hU_cov i, ?_⟩
    refine DifferentiableOn.analyticOnNhd (fun s hs => DifferentiableAt.differentiableWithinAt ?_)
      Metric.isOpen_ball
    refine (hG_an s (hU_sub i hs)).differentiableAt.fun_mul ?_
    have hslit := mem_slitPlane_of_norm_sub_one_lt_one (hU_slit i s hs)
    have hdiv : DifferentiableAt ℂ (fun w : ℂ => (w - 1) / (γ (t i.castSucc) - 1)) s :=
      (differentiableAt_id.sub_const (1 : ℂ)).div_const _
    have hlog_diff : DifferentiableAt ℂ (fun w => Complex.log ((w - 1) / (γ (t i.castSucc) - 1))) s :=
      differentiableAt_log_comp hdiv hslit
    exact (((differentiableAt_const _).fun_add hlog_diff).const_mul (-z)).cexp
  · have h0_mem : γ 0 ∈ U ⟨0, hk1⟩ := by
      rw [← ht0]
      exact Metric.mem_ball_self hr_pos
    have hγ0_val : γ 0 = 1 + (r : ℂ) := by simp [γ]
    have hre1 : ∀ᶠ s in nhds (γ 0), (1 : ℝ) < s.re := by
      refine Complex.continuous_re.continuousAt.eventually (lt_mem_nhds ?_)
      rw [hγ0_val]; simp; exact hr_pos
    let d : ℂ → ℂ := fun s =>
      ((Real.log r : ℂ) + 2 * Real.pi * Complex.I * (t 0 : ℂ) +
        Complex.log ((s - 1) / (γ (t 0) - 1))) - Complex.log (s - 1)
    have hda : d (γ 0) = 0 := by
      dsimp [d]
      rw [ht0, hγ0_val, add_sub_cancel_left, div_self (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
        Complex.log_one, Complex.ofReal_zero, mul_zero, add_zero, add_zero,
        ← Complex.ofReal_log hr_pos.le, sub_self]
    have hcont_d : ContinuousAt d (γ 0) := by
      have hslit1 := mem_slitPlane_of_norm_sub_one_lt_one (hU_slit ⟨0, hk1⟩ (γ 0) h0_mem)
      have hslit2 : γ 0 - 1 ∈ Complex.slitPlane := by
        rw [hγ0_val, add_sub_cancel_left, Complex.mem_slitPlane_iff]
        left; simpa using hr_pos
      have hc1 : ContinuousAt (fun w => Complex.log ((w - 1) / (γ (t 0) - 1))) (γ 0) :=
        (differentiableAt_log_comp ((differentiableAt_id.sub_const (1 : ℂ)).div_const _) hslit1).continuousAt
      have hc2 : ContinuousAt (fun w => Complex.log (w - 1)) (γ 0) :=
        (differentiableAt_log_comp (differentiableAt_id.sub_const (1 : ℂ)) hslit2).continuousAt
      exact (continuousAt_const.add hc1).sub hc2
    have hexp_d : ∀ᶠ s in nhds (γ 0), Complex.exp (d s) = 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_mem, hre1] with s hsU hs1
      dsimp [d]
      have hne_q : (s - 1) / (γ (t 0) - 1) ≠ 0 :=
        Complex.slitPlane_ne_zero (mem_slitPlane_of_norm_sub_one_lt_one (hU_slit ⟨0, hk1⟩ s hsU))
      have hne_s1 : s - 1 ≠ 0 := by intro h; have : s = 1 := sub_eq_zero.mp h; rw [this] at hs1; simp at hs1
      have hγt0 : γ (t 0) - 1 = (r : ℂ) := by
        rw [ht0]; simp [γ]
      rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_log hne_q,
        Complex.exp_log hne_s1, hγt0, ht0, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, ← Complex.ofReal_exp, Real.exp_log hr_pos]
      field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne', hne_s1]
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_mem, hre1,
      eventually_eq_zero_of_exp_eq_one hcont_d hda hexp_d] with s hsU hs1 hs0
    have heq_log : (Real.log r : ℂ) + 2 * Real.pi * Complex.I * (t 0 : ℂ) +
        Complex.log ((s - 1) / (γ (t 0) - 1)) = Complex.log (s - 1) :=
      sub_eq_zero.mp hs0
    have hs1_ne : s - 1 ≠ 0 := by intro h; have : s = 1 := sub_eq_zero.mp h; rw [this] at hs1; simp at hs1
    dsimp [g]
    rw [heq_log, hF_eq_ball s (hU_sub ⟨0, hk1⟩ hsU) hs1, Complex.cpow_def_of_ne_zero hs1_ne]
    dsimp [G]
    ring
  · intro i hi
    let p : ℂ := γ (t ⟨i + 1, by omega⟩)
    have hp_mem0 : p ∈ U ⟨i, by omega⟩ := by
      refine hU_cov ⟨i, by omega⟩ ⟨t ⟨i + 1, by omega⟩, ⟨?_, le_refl _⟩, rfl⟩
      exact (ht_mono (Fin.castSucc_lt_succ (i := (⟨i, by omega⟩ : Fin k)))).le
    have hp_mem1 : p ∈ U ⟨i + 1, hi⟩ := Metric.mem_ball_self hr_pos
    let d : ℂ → ℂ := fun s =>
      ((Real.log r : ℂ) + 2 * Real.pi * Complex.I * (t ⟨i, by omega⟩ : ℂ) +
        Complex.log ((s - 1) / (γ (t ⟨i, by omega⟩) - 1))) -
      ((Real.log r : ℂ) + 2 * Real.pi * Complex.I * (t ⟨i + 1, by omega⟩ : ℂ) +
        Complex.log ((s - 1) / (γ (t ⟨i + 1, by omega⟩) - 1)))
    have hda : d p = 0 := by
      dsimp [d, p]
      rw [div_self (by
        dsimp [γ]; rw [add_sub_cancel_left]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)),
        Complex.log_one, add_zero]
      have hratio : (γ (t ⟨i + 1, by omega⟩) - 1) / (γ (t ⟨i, by omega⟩) - 1) =
          Complex.exp (((2 * Real.pi / 16 : ℝ) : ℂ) * Complex.I) := by
        dsimp [γ, t, k]
        rw [add_sub_cancel_left, add_sub_cancel_left]
        have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        rw [mul_div_mul_left _ _ hr0, ← Complex.exp_sub]
        congr 1
        push_cast; ring
      have him_range : -Real.pi < (((2 * Real.pi / 16 : ℝ) : ℂ) * Complex.I).im ∧
          (((2 * Real.pi / 16 : ℝ) : ℂ) * Complex.I).im ≤ Real.pi := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, zero_mul, add_zero]
        constructor <;> linarith [Real.pi_pos]
      rw [hratio, Complex.log_exp him_range.1 him_range.2]
      dsimp [t, k]
      push_cast; ring
    have hcont_d : ContinuousAt d p := by
      have hslit0 := mem_slitPlane_of_norm_sub_one_lt_one (hU_slit ⟨i, by omega⟩ p hp_mem0)
      have hslit1 := mem_slitPlane_of_norm_sub_one_lt_one (hU_slit ⟨i + 1, hi⟩ p hp_mem1)
      have hc0 : ContinuousAt (fun w => Complex.log ((w - 1) / (γ (t ⟨i, by omega⟩) - 1))) p :=
        (differentiableAt_log_comp ((differentiableAt_id.sub_const (1 : ℂ)).div_const _) hslit0).continuousAt
      have hc1 : ContinuousAt (fun w => Complex.log ((w - 1) / (γ (t ⟨i + 1, by omega⟩) - 1))) p :=
        (differentiableAt_log_comp ((differentiableAt_id.sub_const (1 : ℂ)).div_const _) hslit1).continuousAt
      exact (continuousAt_const.add hc0).sub (continuousAt_const.add hc1)
    have hexp_d : ∀ᶠ s in nhds p, Complex.exp (d s) = 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hp_mem0, Metric.isOpen_ball.mem_nhds hp_mem1] with s hs0 hs1
      dsimp [d]
      have hne0 : (s - 1) / (γ (t ⟨i, by omega⟩) - 1) ≠ 0 :=
        Complex.slitPlane_ne_zero (mem_slitPlane_of_norm_sub_one_lt_one (hU_slit ⟨i, by omega⟩ s hs0))
      have hne1 : (s - 1) / (γ (t ⟨i + 1, by omega⟩) - 1) ≠ 0 :=
        Complex.slitPlane_ne_zero (mem_slitPlane_of_norm_sub_one_lt_one (hU_slit ⟨i + 1, hi⟩ s hs1))
      have hs1' : s - 1 ≠ 0 := fun h => hne0 (by simp [h])
      have hc0 : γ (t ⟨i, by omega⟩) - 1 =
          (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t ⟨i, by omega⟩ : ℂ)) := by
        dsimp [γ]; ring
      have hc1 : γ (t ⟨i + 1, by omega⟩) - 1 =
          (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t ⟨i + 1, by omega⟩ : ℂ)) := by
        dsimp [γ]; ring
      have h_lhs : Complex.exp ((Real.log r : ℂ) + 2 * Real.pi * Complex.I * (t ⟨i, by omega⟩ : ℂ) +
          Complex.log ((s - 1) / (γ (t ⟨i, by omega⟩) - 1))) = s - 1 := by
        rw [Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_pos,
          Complex.exp_log hne0]
        have hne_c0 : γ (t ⟨i, by omega⟩) - 1 ≠ 0 := by
          rw [hc0]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
        rw [← hc0]
        exact mul_div_cancel₀ _ hne_c0
      have h_rhs : Complex.exp ((Real.log r : ℂ) + 2 * Real.pi * Complex.I * (t ⟨i + 1, by omega⟩ : ℂ) +
          Complex.log ((s - 1) / (γ (t ⟨i + 1, by omega⟩) - 1))) = s - 1 := by
        rw [Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_pos,
          Complex.exp_log hne1]
        have hne_c1 : γ (t ⟨i + 1, by omega⟩) - 1 ≠ 0 := by
          rw [hc1]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
        rw [← hc1]
        exact mul_div_cancel₀ _ hne_c1
      rw [Complex.exp_sub, h_lhs, h_rhs]
      exact div_self hs1'
    filter_upwards [eventually_eq_zero_of_exp_eq_one hcont_d hda hexp_d] with s hs_eq
    dsimp [g]
    have heq : (Real.log r : ℂ) + 2 * Real.pi * Complex.I * (t ⟨i, by omega⟩ : ℂ) +
        Complex.log ((s - 1) / (γ (t ⟨i, by omega⟩) - 1)) =
        (Real.log r : ℂ) + 2 * Real.pi * Complex.I * (t ⟨i + 1, by omega⟩ : ℂ) +
        Complex.log ((s - 1) / (γ (t ⟨i + 1, by omega⟩) - 1)) := sub_eq_zero.mp hs_eq
    change G s * Complex.exp (-z * ((Real.log r : ℂ) + 2 * Real.pi * Complex.I * (t ⟨i, by omega⟩ : ℂ) +
        Complex.log ((s - 1) / (γ (t ⟨i, by omega⟩) - 1)))) =
      G s * Complex.exp (-z * ((Real.log r : ℂ) + 2 * Real.pi * Complex.I * (t ⟨i + 1, by omega⟩ : ℂ) +
        Complex.log ((s - 1) / (γ (t ⟨i + 1, by omega⟩) - 1))))
    rw [heq]
  · have h15_mem : γ 0 ∈ U ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ := by
      have hγ1 : γ 1 = γ 0 := by
        dsimp [γ]
        simp [Complex.exp_two_pi_mul_I]
      rw [← hγ1]
      refine hU_cov ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩
        ⟨t ⟨k, Nat.lt_succ_self k⟩, ⟨?_, le_refl _⟩, by rw [htk]⟩
      dsimp [t, k]; norm_num
    have hγ0_val : γ 0 = 1 + (r : ℂ) := by simp [γ]
    have hre1 : ∀ᶠ s in nhds (γ 0), (1 : ℝ) < s.re := by
      refine Complex.continuous_re.continuousAt.eventually (lt_mem_nhds ?_)
      rw [hγ0_val]; simp; exact hr_pos
    let d : ℂ → ℂ := fun s =>
      ((Real.log r : ℂ) + 2 * Real.pi * Complex.I * (t ⟨k - 1, by omega⟩ : ℂ) +
        Complex.log ((s - 1) / (γ (t ⟨k - 1, by omega⟩) - 1))) -
      (Complex.log (s - 1) + 2 * Real.pi * Complex.I)
    have hda : d (γ 0) = 0 := by
      dsimp [d]
      have hratio : (γ 0 - 1) / (γ (t ⟨k - 1, by omega⟩) - 1) =
          Complex.exp (((2 * Real.pi / 16 : ℝ) : ℂ) * Complex.I) := by
        have hγ1 : γ 0 = γ 1 := by dsimp [γ]; simp [Complex.exp_two_pi_mul_I]
        rw [hγ1]
        dsimp [γ, t, k]
        rw [add_sub_cancel_left, add_sub_cancel_left]
        have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        rw [mul_div_mul_left _ _ hr0, ← Complex.exp_sub]
        congr 1
        push_cast; ring
      have him_range : -Real.pi < (((2 * Real.pi / 16 : ℝ) : ℂ) * Complex.I).im ∧
          (((2 * Real.pi / 16 : ℝ) : ℂ) * Complex.I).im ≤ Real.pi := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, zero_mul, add_zero]
        constructor <;> linarith [Real.pi_pos]
      rw [hratio, Complex.log_exp him_range.1 him_range.2, hγ0_val, add_sub_cancel_left,
        ← Complex.ofReal_log hr_pos.le]
      dsimp [t, k]
      push_cast; ring
    have hcont_d : ContinuousAt d (γ 0) := by
      have hslit1 := mem_slitPlane_of_norm_sub_one_lt_one (hU_slit ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ (γ 0) h15_mem)
      have hslit2 : γ 0 - 1 ∈ Complex.slitPlane := by
        rw [hγ0_val, add_sub_cancel_left, Complex.mem_slitPlane_iff]
        left; simpa using hr_pos
      have hc1 : ContinuousAt (fun w => Complex.log ((w - 1) / (γ (t ⟨k - 1, by omega⟩) - 1))) (γ 0) :=
        (differentiableAt_log_comp ((differentiableAt_id.sub_const (1 : ℂ)).div_const _) hslit1).continuousAt
      have hc2 : ContinuousAt (fun w => Complex.log (w - 1)) (γ 0) :=
        (differentiableAt_log_comp (differentiableAt_id.sub_const (1 : ℂ)) hslit2).continuousAt
      exact (continuousAt_const.add hc1).sub (hc2.add continuousAt_const)
    have hexp_d : ∀ᶠ s in nhds (γ 0), Complex.exp (d s) = 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h15_mem, hre1] with s hsU hs1
      dsimp [d]
      have hne_q : (s - 1) / (γ (t ⟨k - 1, by omega⟩) - 1) ≠ 0 :=
        Complex.slitPlane_ne_zero (mem_slitPlane_of_norm_sub_one_lt_one
          (hU_slit ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ s hsU))
      have hne_s1 : s - 1 ≠ 0 := by intro h; have : s = 1 := sub_eq_zero.mp h; rw [this] at hs1; simp at hs1
      have hc15 : γ (t ⟨k - 1, by omega⟩) - 1 =
          (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t ⟨k - 1, by omega⟩ : ℂ)) := by
        dsimp [γ]; ring
      have hne_c15 : γ (t ⟨k - 1, by omega⟩) - 1 ≠ 0 := by
        rw [hc15]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
      rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_add,
        ← Complex.ofReal_exp, Real.exp_log hr_pos, Complex.exp_log hne_q,
        Complex.exp_log hne_s1, Complex.exp_two_pi_mul_I, mul_one, ← hc15,
        mul_div_cancel₀ _ hne_c15, div_self hne_s1]
    filter_upwards [Metric.isOpen_ball.mem_nhds h15_mem, hre1,
      eventually_eq_zero_of_exp_eq_one hcont_d hda hexp_d] with s hsU hs1 hs0
    have heq_log : (Real.log r : ℂ) + 2 * Real.pi * Complex.I * (t ⟨k - 1, by omega⟩ : ℂ) +
        Complex.log ((s - 1) / (γ (t ⟨k - 1, by omega⟩) - 1)) = Complex.log (s - 1) + 2 * Real.pi * Complex.I :=
      sub_eq_zero.mp hs0
    have hs1_ne : s - 1 ≠ 0 := by intro h; have : s = 1 := sub_eq_zero.mp h; rw [this] at hs1; simp at hs1
    dsimp [g]
    change G s * Complex.exp (-z * ((Real.log r : ℂ) + 2 * Real.pi * Complex.I * (t ⟨k - 1, by omega⟩ : ℂ) +
        Complex.log ((s - 1) / (γ (t ⟨k - 1, by omega⟩) - 1)))) =
      Complex.exp (-2 * Real.pi * Complex.I * z) * F z s
    rw [heq_log, hF_eq_ball s (hU_sub ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ hsU) hs1,
      Complex.cpow_def_of_ne_zero hs1_ne]
    dsimp [G]
    rw [mul_add, Complex.exp_add]
    ring
  · intro heq1
    rw [Complex.exp_eq_one_iff] at heq1
    rcases heq1 with ⟨m, hm⟩
    apply hz
    refine ⟨-m, ?_⟩
    have hpi_i : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have h1 : (-z) * (2 * Real.pi * Complex.I) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination hm
    have h2 : -z = (m : ℂ) := mul_right_cancel₀ hpi_i h1
    push_cast
    rw [← h2]
    ring

private theorem solved : type_of% @OMA.S_mo_216323.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact ⟨analyticOnNhd_F z, fun s hs => ⟨summable_F_term z s hs, hasProd_F z s hs⟩⟩
  · intro N hN z
    exact ⟨analyticOnNhd_H hN z, fun s hs => hasProd_H hN z s hs,
      fun s hs => factorization_F hN z s hs⟩
  · exact ⟨analyticOnNhd_zetaLog, fun w hw => exp_zetaLog_eq hw⟩
  · exact fun k => int_meromorphic_F k
  · exact fun s hs => special_values_F s hs
  · exact fun z γ hcont h0re hγ => pathwise_continuation_F z γ hcont h0re hγ
  · exact fun z hz => monodromy_F z hz

end OMA.S_mo_216323

theorem OMA.solution : type_of% @OMA.S_mo_216323.main := @OMA.S_mo_216323.solved
