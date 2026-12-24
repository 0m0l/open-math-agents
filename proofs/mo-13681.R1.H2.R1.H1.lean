import OMAReductions.R_mo_13681_R1_H2_R1
import Mathlib

open Filter PeriodPair
open scoped Topology Nat

namespace OMA.Mo13681R1H2R1H1

private noncomputable def omega : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  apply Complex.ext
  · simp only [pow_two, omega, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp only [pow_two, omega, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
    ring

private lemma omega_pow_three : omega ^ 3 = 1 := by
  linear_combination (omega - 1) * omega_sq_add_omega_add_one

private lemma omega_pow_four : omega ^ 4 = omega := by
  linear_combination omega * omega_pow_three

private lemma omega_pow_six : omega ^ 6 = 1 := by
  linear_combination (omega ^ 3 + 1) * omega_pow_three

private lemma omega_ne_zero : omega ≠ 0 := by
  intro h
  have h3 := omega_pow_three
  simp [h] at h3

private lemma norm_omega : ‖omega‖ = 1 := by
  have h3 : ‖omega‖ ^ 3 = 1 := by
    rw [← norm_pow, omega_pow_three, norm_one]
  have hpos : (0 : ℝ) < ‖omega‖ ^ 2 + ‖omega‖ + 1 := by positivity
  have hfact : (‖omega‖ - 1) * (‖omega‖ ^ 2 + ‖omega‖ + 1) = 0 := by
    linear_combination h3
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hpos.ne')

private lemma omega_pow_of_mod_six_eq_four {n : ℕ} (hn : n % 6 = 4) : omega ^ n = omega := by
  have h : n = 6 * (n / 6) + 4 := by omega
  rw [h, pow_add, pow_mul, omega_pow_six, one_pow, one_mul, omega_pow_four]

private lemma omega_not_mem_range_intCast : omega ∉ Set.range (Int.cast : ℤ → ℂ) := by
  rintro ⟨m, hm⟩
  have him : (0 : ℝ) = Real.sqrt 3 / 2 := by
    simpa [omega] using congrArg Complex.im hm
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma iteratedDeriv_sq_mul {h : ℂ → ℂ} {k : ℕ} (hh : ContDiffAt ℂ k h 0) :
    iteratedDeriv k (fun z : ℂ => z ^ 2 * h z) 0 =
      if k < 2 then 0 else (k : ℂ) * ((k : ℂ) - 1) * iteratedDeriv (k - 2) h 0 := by
  have hsq : ContDiffAt ℂ k (fun z : ℂ => z ^ 2) 0 := contDiffAt_id.pow 2
  rw [iteratedDeriv_fun_mul hsq hh]
  simp only [iteratedDeriv_fun_pow_zero]
  by_cases hk : k < 2
  · rw [if_pos hk]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≠ 2 := by
      have := Finset.mem_range.mp hi
      omega
    simp [hi']
  · rw [if_neg hk, Finset.sum_eq_single 2]
    · simp only [↓reduceIte, Nat.factorial_two, Nat.cast_ofNat]
      have hnat : k.choose 2 * 2 = k * (k - 1) := by
        rw [Nat.choose_two_right, Nat.div_mul_cancel]
        exact (Nat.even_mul_pred_self k).two_dvd
      have hch : (k.choose 2 : ℂ) * 2 = (k : ℂ) * ((k : ℂ) - 1) := by
        have hcast : ((k.choose 2 * 2 : ℕ) : ℂ) = ((k * (k - 1) : ℕ) : ℂ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega),
          Nat.cast_one] at hcast
        exact hcast
      rw [hch]
    · intro i _ hi2
      simp [hi2]
    · intro h2
      exact absurd (Finset.mem_range.mpr (by omega)) h2

private lemma weierstrassPExcept_ode (L : PeriodPair) (hg₂ : L.g₂ = 0) :
    (fun z : ℂ => z ^ 2 * deriv (deriv ℘[L - (0 : ℂ)]) z - 12 * ℘[L - (0 : ℂ)] z) =ᶠ[𝓝 0]
      (fun z : ℂ => 6 * (z ^ 2 * (℘[L - (0 : ℂ)] z * ℘[L - (0 : ℂ)] z))) := by
  let g : ℂ → ℂ := ℘[L - (0 : ℂ)]
  let D : ℂ → ℂ := fun z => z ^ 2 * deriv (deriv g) z - 12 * g z - 6 * (z ^ 2 * (g z * g z))
  have hg : AnalyticAt ℂ g 0 := L.analyticAt_weierstrassPExcept 0
  have hD_cont : ContinuousAt D 0 := by
    have h1 : AnalyticAt ℂ (deriv (deriv g)) 0 := hg.deriv.deriv
    have h2 : AnalyticAt ℂ D 0 :=
      (((analyticAt_id.pow 2).mul h1).sub (analyticAt_const.mul hg)).sub
        (analyticAt_const.mul ((analyticAt_id.pow 2).mul (hg.mul hg)))
    exact h2.continuousAt
  have hne : ∀ᶠ z : ℂ in 𝓝 0, z ^ 3 * ℘'[L - (0 : ℂ)] z - 2 ≠ 0 := by
    have hc : ContinuousAt (fun z : ℂ => z ^ 3 * ℘'[L - (0 : ℂ)] z - 2) 0 :=
      (((continuousAt_id.pow 3).mul (L.analyticAt_derivWeierstrassPExcept 0).continuousAt).sub
        continuousAt_const)
    exact hc.eventually_ne (by norm_num)
  have hD_punct : ∀ᶠ z : ℂ in 𝓝[≠] 0, D z = 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      mem_nhdsWithin_of_mem_nhds hne] with z hz0 hz_sdiff hnz
    have hz : z ∉ L.lattice := fun h => hz_sdiff ⟨h, hz0⟩
    have hdp_eq_sub : ℘'[L] z = ℘'[L - (0 : ℂ)] z - 2 / z ^ 3 := by
      simpa [ZeroMemClass.coe_zero, sub_zero] using (L.derivWeierstrassPExcept_sub 0 z).symm
    have hdp_ne : ℘'[L] z ≠ 0 := by
      rw [hdp_eq_sub]
      intro h0
      apply hnz
      have hmul : z ^ 3 * (℘'[L - (0 : ℂ)] z - 2 / z ^ 3) = 0 := by rw [h0, mul_zero]
      have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz0
      calc z ^ 3 * ℘'[L - (0 : ℂ)] z - 2
          = z ^ 3 * (℘'[L - (0 : ℂ)] z - 2 / z ^ 3) := by rw [mul_sub, mul_div_cancel₀ _ hz3]
        _ = 0 := hmul
    have hp_eq_add : ℘[L] z = g z + 1 / z ^ 2 := by
      simpa [g, ZeroMemClass.coe_zero, sub_zero] using (L.weierstrassPExcept_add 0 z).symm
    have heq_sq : (fun w : ℂ => ℘'[L] w ^ 2) =ᶠ[𝓝 z] (fun w : ℂ => 4 * ℘[L] w ^ 3 - L.g₃) := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      rw [L.derivWeierstrassP_sq w hw, hg₂, zero_mul, sub_zero]
    have hdp_hd : HasDerivAt ℘'[L] (deriv ℘'[L] z) z :=
      (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
    have hp_hd : HasDerivAt ℘[L] (℘'[L] z) z := by
      rw [← L.deriv_weierstrassP]
      exact (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
    have hlhs : HasDerivAt (fun w : ℂ => ℘'[L] w ^ 2) (2 * ℘'[L] z * deriv ℘'[L] z) z := by
      have h := hdp_hd.pow 2
      have heq : ((2 : ℕ) : ℂ) * ℘'[L] z ^ (2 - 1) * deriv ℘'[L] z = 2 * ℘'[L] z * deriv ℘'[L] z := by
        norm_num
      rwa [heq] at h
    have hrhs : HasDerivAt (fun w : ℂ => 4 * ℘[L] w ^ 3 - L.g₃)
        (12 * ℘[L] z ^ 2 * ℘'[L] z) z := by
      have h := ((hp_hd.pow 3).const_mul 4).sub_const L.g₃
      have heq : 4 * (((3 : ℕ) : ℂ) * ℘[L] z ^ (3 - 1) * ℘'[L] z) = 12 * ℘[L] z ^ 2 * ℘'[L] z := by
        norm_num; ring
      rwa [heq] at h
    have hdeq : 2 * ℘'[L] z * deriv ℘'[L] z = 12 * ℘[L] z ^ 2 * ℘'[L] z :=
      hlhs.unique (hrhs.congr_of_eventuallyEq heq_sq)
    have hsec : deriv ℘'[L] z = 6 * ℘[L] z ^ 2 := by
      have hmul : 2 * ℘'[L] z * (deriv ℘'[L] z - 6 * ℘[L] z ^ 2) = 0 := by
        linear_combination hdeq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hdp_ne))
    have hdg_eq : deriv (deriv g) z = deriv ℘'[L - (0 : ℂ)] z := by
      have hev : deriv g =ᶠ[𝓝 z] ℘'[L - (0 : ℂ)] :=
        eventually_of_mem (L.isOpen_compl_lattice_sdiff.mem_nhds hz_sdiff)
          (L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0)
      exact hev.deriv_eq
    have hderiv_dp : deriv ℘'[L] z = deriv ℘'[L - (0 : ℂ)] z + 6 / z ^ 4 := by
      have heq_dp : ℘'[L] = fun w : ℂ => ℘'[L - (0 : ℂ)] w + (-2 * (w ^ 3)⁻¹) := by
        ext w
        have hw := (L.derivWeierstrassPExcept_sub 0 w).symm
        simp only [ZeroMemClass.coe_zero, sub_zero] at hw
        rw [hw]
        ring
      have ha : HasDerivAt ℘'[L - (0 : ℂ)] (deriv ℘'[L - (0 : ℂ)] z) z :=
        (L.analyticOnNhd_derivWeierstrassPExcept 0 z hz_sdiff).differentiableAt.hasDerivAt
      have hb : HasDerivAt (fun w : ℂ => -2 * (w ^ 3)⁻¹) (6 / z ^ 4) z := by
        have hp3 : HasDerivAt (fun w : ℂ => w ^ 3) (3 * z ^ 2) z := by
          simpa using hasDerivAt_pow 3 z
        have hz_ne : z ≠ 0 := hz0
        refine ((hp3.inv (pow_ne_zero 3 hz_ne)).const_mul (-2)).congr_deriv ?_
        field_simp [hz_ne]; ring
      rw [heq_dp]
      exact (ha.add hb).deriv
    dsimp [D]
    rw [hdg_eq]
    rw [hderiv_dp, hp_eq_add] at hsec
    have hsec2 : z ^ 4 * (deriv ℘'[L - (0 : ℂ)] z + 6 / z ^ 4) =
        z ^ 4 * (6 * (g z + 1 / z ^ 2) ^ 2) := congrArg (fun t => z ^ 4 * t) hsec
    have h4 : z ^ 4 * deriv ℘'[L - (0 : ℂ)] z + 6 = 6 * (z ^ 2 * g z + 1) ^ 2 := by
      have hz_ne : z ≠ 0 := hz0
      field_simp [hz_ne] at hsec2 ⊢
      linear_combination hsec2
    have hmul : z ^ 2 * (z ^ 2 * deriv ℘'[L - (0 : ℂ)] z - 12 * g z - 6 * (z ^ 2 * (g z * g z))) = 0 := by
      linear_combination h4
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hz0)
  have hD_zero : D 0 = 0 :=
    tendsto_nhds_unique (hD_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hD_punct.mono fun _ h => h.symm))
  have hD_ev : ∀ᶠ z : ℂ in 𝓝 0, D z = 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp hD_punct] with z hz
    by_cases hz0 : z = 0
    · simpa [hz0] using hD_zero
    · exact hz hz0
  exact hD_ev.mono fun z hz => sub_eq_zero.mp hz

private lemma iteratedDeriv_weierstrassPExcept_eq_zero (L : PeriodPair) (hg₂ : L.g₂ = 0) :
    ∀ k : ℕ, k % 6 ≠ 4 → iteratedDeriv k ℘[L - (0 : ℂ)] 0 = 0 := by
  have hg : AnalyticAt ℂ ℘[L - (0 : ℂ)] 0 := L.analyticAt_weierstrassPExcept 0
  have hode := weierstrassPExcept_ode L hg₂
  have hG4 : L.G 4 = 0 := by
    have : (60 : ℂ) * L.G 4 = 0 := hg₂
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases h0 : k = 0
    · simp [h0]
    by_cases h1 : k = 1
    · subst h1
      rw [L.iteratedDeriv_weierstrassPExcept_self 0 (n := 1), L.sumInvPow_zero]
      simp [L.G_eq_zero_of_odd 3 (by decide)]
    by_cases h2 : k = 2
    · subst h2
      rw [L.iteratedDeriv_weierstrassPExcept_self 0 (n := 2), L.sumInvPow_zero]
      simp [hG4]
    by_cases h3 : k = 3
    · subst h3
      rw [L.iteratedDeriv_weierstrassPExcept_self 0 (n := 3), L.sumInvPow_zero]
      simp [L.G_eq_zero_of_odd 5 (by decide)]
    have hk5 : 5 ≤ k := by omega
    let m : ℕ := k - 2
    have hkm : k = m + 2 := by omega
    have hdeq :
        iteratedDeriv k (fun z : ℂ => z ^ 2 * deriv (deriv ℘[L - (0 : ℂ)]) z -
          12 * ℘[L - (0 : ℂ)] z) 0 =
        iteratedDeriv k (fun z : ℂ => 6 * (z ^ 2 * (℘[L - (0 : ℂ)] z * ℘[L - (0 : ℂ)] z))) 0 :=
      hode.iteratedDeriv_eq k
    have hdg_cd : ContDiffAt ℂ k (deriv (deriv ℘[L - (0 : ℂ)])) 0 := hg.deriv.deriv.contDiffAt
    have hsq_cd : ContDiffAt ℂ k (fun z : ℂ => z ^ 2) 0 := contDiffAt_id.pow 2
    have hg_cd : ContDiffAt ℂ k ℘[L - (0 : ℂ)] 0 := hg.contDiffAt
    have hg_cd_m : ContDiffAt ℂ m ℘[L - (0 : ℂ)] 0 := hg.contDiffAt
    have hlhs :
        iteratedDeriv k (fun z : ℂ => z ^ 2 * deriv (deriv ℘[L - (0 : ℂ)]) z -
          12 * ℘[L - (0 : ℂ)] z) 0 =
        ((k : ℂ) - 4) * ((k : ℂ) + 3) * iteratedDeriv k ℘[L - (0 : ℂ)] 0 := by
      rw [iteratedDeriv_fun_sub (hsq_cd.mul hdg_cd) (contDiffAt_const.mul hg_cd),
        iteratedDeriv_sq_mul hdg_cd, if_neg (by omega),
        iteratedDeriv_const_mul_field]
      have hshift : iteratedDeriv m (deriv (deriv ℘[L - (0 : ℂ)])) 0 =
          iteratedDeriv k ℘[L - (0 : ℂ)] 0 := by
        rw [hkm, iteratedDeriv_succ', iteratedDeriv_succ']
      rw [show k - 2 = m from rfl, hshift]
      ring
    have hrhs :
        iteratedDeriv k (fun z : ℂ => 6 * (z ^ 2 * (℘[L - (0 : ℂ)] z * ℘[L - (0 : ℂ)] z))) 0 = 0 := by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_sq_mul (hg_cd.mul hg_cd), if_neg (by omega),
        show k - 2 = m from rfl, iteratedDeriv_fun_mul hg_cd_m hg_cd_m]
      have hsum : ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℂ) * iteratedDeriv i ℘[L - (0 : ℂ)] 0 *
            iteratedDeriv (m - i) ℘[L - (0 : ℂ)] 0 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have him : i ≤ m := by
          have := Finset.mem_range.mp hi
          omega
        by_cases hi4 : i % 6 = 4
        · have hmi : (m - i) % 6 ≠ 4 := by omega
          simp [ih (m - i) (by omega) hmi]
        · simp [ih i (by omega) hi4]
      rw [hsum, mul_zero, mul_zero]
    rw [hlhs, hrhs] at hdeq
    have h4 : (k : ℂ) - 4 ≠ 0 := by
      intro h
      have : (k : ℂ) = (4 : ℕ) := by simpa using sub_eq_zero.mp h
      have : k = 4 := by exact_mod_cast this
      omega
    have h3 : (k : ℂ) + 3 ≠ 0 := by
      intro h
      have : ((k + 3 : ℕ) : ℂ) = 0 := by push_cast; exact h
      have : k + 3 = 0 := by exact_mod_cast this
      omega
    exact (mul_eq_zero.mp hdeq).resolve_left (mul_ne_zero h4 h3)

private lemma coeff_weierstrassPExceptSeries_eq_zero (L : PeriodPair) (hg₂ : L.g₂ = 0)
    {k : ℕ} (hk : k % 6 ≠ 4) : (L.weierstrassPExceptSeries 0 0).coeff k = 0 := by
  by_cases h0 : k = 0
  · subst h0
    simp [weierstrassPExceptSeries, FormalMultilinearSeries.coeff_ofScalars]
  · have hit := iteratedDeriv_weierstrassPExcept_eq_zero L hg₂ k hk
    rw [L.iteratedDeriv_weierstrassPExcept_self 0 (n := k), if_neg h0, L.sumInvPow_zero] at hit
    have hG : L.G (k + 2) = 0 :=
      (mul_eq_zero.mp hit).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    simp [weierstrassPExceptSeries, FormalMultilinearSeries.coeff_ofScalars, h0,
      L.sumInvPow_zero, hG]

private lemma exists_ball_compl_lattice_sdiff_zero (L : PeriodPair) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ℂ) r ⊆ (L.lattice \ {(0 : ℂ)})ᶜ :=
  Metric.isOpen_iff.mp L.isOpen_compl_lattice_sdiff 0 (by simp)

private lemma weierstrassP_omega_mul_eq (L : PeriodPair) (hg₂ : L.g₂ = 0)
    {z : ℂ} (hz : z ∉ L.lattice) (hωz : omega * z ∉ L.lattice) :
    ℘[L] (omega * z) = omega * ℘[L] z := by
  obtain ⟨r, hr_pos, hr_sub⟩ := exists_ball_compl_lattice_sdiff_zero L
  have hlocal : ∀ w ∈ Metric.ball (0 : ℂ) r, w ≠ 0 →
      ℘[L] (omega * w) = omega * ℘[L] w := by
    intro w hw hw0
    have hw_lt : ∀ l : L.lattice, l.1 ≠ (0 : ℂ) → ‖w - 0‖ < ‖l.1 - 0‖ := by
      intro l hl0
      have hnot : l.1 ∉ Metric.ball (0 : ℂ) r := fun hmem => hr_sub hmem ⟨l.2, hl0⟩
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot
      rw [Metric.mem_ball, dist_zero_right] at hw
      simpa [sub_zero] using hw.trans_le hnot
    have hωw_lt : ∀ l : L.lattice, l.1 ≠ (0 : ℂ) → ‖omega * w - 0‖ < ‖l.1 - 0‖ := by
      intro l hl0
      simpa [norm_mul, norm_omega, sub_zero] using hw_lt l hl0
    have hs1 := (L.weierstrassPExceptSeries_hasSum 0 w 0 hw_lt).mul_left omega
    have hs2 := L.weierstrassPExceptSeries_hasSum 0 (omega * w) 0 hωw_lt
    have hg_eq : ℘[L - (0 : ℂ)] (omega * w) = omega * ℘[L - (0 : ℂ)] w := by
      refine hs2.unique (hs1.congr_fun fun i => ?_)
      simp only [sub_zero]
      by_cases hi : i % 6 = 4
      · rw [mul_pow, omega_pow_of_mod_six_eq_four hi]
        ring
      · rw [coeff_weierstrassPExceptSeries_eq_zero L hg₂ hi]
        ring
    have hp1 : ℘[L] w = ℘[L - (0 : ℂ)] w + 1 / w ^ 2 := by
      simpa [ZeroMemClass.coe_zero, sub_zero] using (L.weierstrassPExcept_add 0 w).symm
    have hp2 : ℘[L] (omega * w) = ℘[L - (0 : ℂ)] (omega * w) + 1 / (omega * w) ^ 2 := by
      simpa [ZeroMemClass.coe_zero, sub_zero] using (L.weierstrassPExcept_add 0 (omega * w)).symm
    have hinv : 1 / (omega * w) ^ 2 = omega * (1 / w ^ 2) := by
      have hω2 : omega * omega ^ 2 = 1 := by linear_combination omega_pow_three
      rw [mul_pow, one_div, mul_inv, one_div]
      calc (omega ^ 2)⁻¹ * (w ^ 2)⁻¹
          = (omega * omega ^ 2 * (omega ^ 2)⁻¹) * (w ^ 2)⁻¹ := by rw [hω2, one_mul]
        _ = omega * (w ^ 2)⁻¹ := by rw [mul_inv_cancel_right₀ (pow_ne_zero 2 omega_ne_zero)]
    rw [hp2, hp1, hg_eq, hinv]
    ring
  let U : Set ℂ := ((L.lattice : Set ℂ) ∪ (fun x : ℂ => omega⁻¹ * x) '' (L.lattice : Set ℂ))ᶜ
  have hmemU : ∀ x : ℂ, x ∈ U ↔ x ∉ L.lattice ∧ omega * x ∉ L.lattice := by
    intro x
    constructor
    · intro hx
      refine ⟨fun h => hx (Or.inl h), fun h => hx (Or.inr ⟨omega * x, h, ?_⟩)⟩
      field_simp [omega_ne_zero]
    · rintro ⟨hx1, hx2⟩ (h | ⟨l, hl, heq⟩)
      · exact hx1 h
      · apply hx2
        have hx_eq : omega * x = l := by
          rw [← heq]
          field_simp [omega_ne_zero]
        simpa [hx_eq] using hl
  have hU_conn : IsPreconnected U := by
    have hL_count : (L.lattice : Set ℂ).Countable :=
      Set.countable_coe_iff.mpr (countable_of_Lindelof_of_discrete (X := L.lattice))
    exact (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (hL_count.union (hL_count.image fun x : ℂ => omega⁻¹ * x))).2
  have hf1 : AnalyticOnNhd ℂ (fun x : ℂ => ℘[L] (omega * x)) U := by
    intro x hx
    exact (L.analyticOnNhd_weierstrassP (omega * x) ((hmemU x).mp hx).2).comp
      (analyticAt_const.mul analyticAt_id)
  have hf2 : AnalyticOnNhd ℂ (fun x : ℂ => omega * ℘[L] x) U := by
    intro x hx
    exact analyticAt_const.mul (L.analyticOnNhd_weierstrassP x ((hmemU x).mp hx).1)
  let z₀ : ℂ := ((r / 2 : ℝ) : ℂ)
  have hz₀_norm : ‖z₀‖ = r / 2 := by
    simp [z₀]
    exact hr_pos.le
  have hz₀_ne : z₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz₀_norm
    linarith
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, hz₀_norm]
    linarith
  have hz₀_U : z₀ ∈ U := by
    rw [hmemU]
    refine ⟨fun h => hr_sub hz₀_ball ⟨h, hz₀_ne⟩, fun h => ?_⟩
    have hωz₀_ball : omega * z₀ ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_omega, one_mul, hz₀_norm]
      linarith
    exact hr_sub hωz₀_ball ⟨h, mul_ne_zero omega_ne_zero hz₀_ne⟩
  have hev : (fun x : ℂ => ℘[L] (omega * x)) =ᶠ[𝓝 z₀] (fun x : ℂ => omega * ℘[L] x) := by
    have hopen : IsOpen (Metric.ball (0 : ℂ) r \ {(0 : ℂ)}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    exact eventually_of_mem (hopen.mem_nhds ⟨hz₀_ball, hz₀_ne⟩) fun w hw => hlocal w hw.1 hw.2
  exact hf1.eqOn_of_preconnected_of_eventuallyEq hf2 hU_conn hz₀_U hev ((hmemU z).mpr ⟨hz, hωz⟩)

private lemma omega_mul_mem_lattice (L : PeriodPair) (hg₂ : L.g₂ = 0)
    {l : ℂ} (hl : l ∈ L.lattice) : omega * l ∈ L.lattice := by
  by_contra hnl
  obtain ⟨r, hr_pos, hr_sub⟩ := exists_ball_compl_lattice_sdiff_zero L
  have h1 : ∀ᶠ w : ℂ in 𝓝 0, omega * (l + w) ∉ L.lattice := by
    have hc : ContinuousAt (fun w : ℂ => omega * (l + w)) 0 :=
      (continuous_const.mul (continuous_const.add continuous_id)).continuousAt
    exact hc.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using hnl))
  have h2 : ∀ᶠ w : ℂ in 𝓝 0, ‖℘[L] (omega * (l + w))‖ ≤ ‖℘[L] (omega * l)‖ + 1 := by
    have hc1 : ContinuousAt (fun w : ℂ => omega * (l + w)) 0 :=
      (continuous_const.mul (continuous_const.add continuous_id)).continuousAt
    have hc2 : ContinuousAt ℘[L] (omega * l) :=
      (L.analyticOnNhd_weierstrassP (omega * l) hnl).continuousAt
    have hct : ContinuousAt (fun w : ℂ => ‖℘[L] (omega * (l + w))‖) 0 :=
      (hc2.comp_of_eq hc1 (by simp)).norm
    exact hct.eventually (Iic_mem_nhds (by simpa using lt_add_one ‖℘[L] (omega * l)‖))
  have h3 : ∀ᶠ w : ℂ in 𝓝 0, ‖℘[L - (0 : ℂ)] w‖ ≤ 1 := by
    have hct : ContinuousAt (fun w : ℂ => ‖℘[L - (0 : ℂ)] w‖) 0 :=
      (L.analyticAt_weierstrassPExcept 0).continuousAt.norm
    exact hct.eventually (Iic_mem_nhds (by simp))
  have h4 : ∀ᶠ w : ℂ in 𝓝 0, w ∈ Metric.ball (0 : ℂ) r :=
    Metric.ball_mem_nhds 0 hr_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and (h3.and h4)))
  let M : ℝ := ‖℘[L] (omega * l)‖ + 2
  have hM2 : (2 : ℝ) ≤ M := by
    have : (0 : ℝ) ≤ ‖℘[L] (omega * l)‖ := norm_nonneg _
    dsimp [M]
    linarith
  have hM_pos : (0 : ℝ) < M := by linarith
  let t : ℝ := min (δ / 2) (1 / M)
  have ht_pos : (0 : ℝ) < t := lt_min (half_pos hδ_pos) (one_div_pos.mpr hM_pos)
  have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have ht_le_invM : t ≤ 1 / M := min_le_right _ _
  let w : ℂ := (t : ℂ)
  have hw_norm : ‖w‖ = t := by simp [w, abs_of_pos ht_pos]
  have hw_ne : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw_norm
    linarith
  have hw_dist : dist w 0 < δ := by
    rw [dist_zero_right, hw_norm]
    exact ht_lt_δ
  obtain ⟨hw_ω, hw_p_bound, hw_g_bound, hw_ball⟩ := hδ hw_dist
  have hw_not_L : w ∉ L.lattice := fun h => hr_sub hw_ball ⟨h, hw_ne⟩
  have hlw_not_L : l + w ∉ L.lattice := by
    intro h
    apply hw_not_L
    simpa using sub_mem h hl
  have hrel : ℘[L] (omega * (l + w)) = omega * ℘[L] w := by
    rw [weierstrassP_omega_mul_eq L hg₂ hlw_not_L hw_ω, add_comm l w,
      L.weierstrassP_add_coe w ⟨l, hl⟩]
  have hp_bound : ‖℘[L] w‖ ≤ M - 1 := by
    have hnorm := congrArg norm hrel
    rw [norm_mul, norm_omega, one_mul] at hnorm
    rw [← hnorm]
    dsimp [M]
    linarith
  have hp_decomp : 1 / w ^ 2 = ℘[L] w - ℘[L - (0 : ℂ)] w := by
    have hp : ℘[L] w = ℘[L - (0 : ℂ)] w + 1 / w ^ 2 := by
      simpa [ZeroMemClass.coe_zero, sub_zero] using (L.weierstrassPExcept_add 0 w).symm
    linear_combination -hp
  have hinv_le : 1 / t ^ 2 ≤ M := by
    have hnorm : ‖1 / w ^ 2‖ = 1 / t ^ 2 := by
      simp [norm_div, norm_pow, hw_norm]
    rw [← hnorm, hp_decomp]
    exact (norm_sub_le _ _).trans (by linarith)
  have ht2_le : t ^ 2 ≤ 1 / M ^ 2 := by
    have : t ^ 2 ≤ (1 / M) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le_invM 2
    simpa [div_pow] using this
  have hM2_le : M ^ 2 ≤ 1 / t ^ 2 := by
    rw [le_div_iff₀ (pow_pos ht_pos 2)]
    have := mul_le_mul_of_nonneg_left ht2_le (sq_nonneg M)
    field_simp [hM_pos.ne'] at this
    linarith
  nlinarith

end OMA.Mo13681R1H2R1H1

theorem OMA.solution : OMA.R_mo_13681_R1_H2_R1.H1 := by
  intro _K _hK L _hg₃ hg₂ _hg₃K _hsplit
  exact ⟨OMA.Mo13681R1H2R1H1.omega, OMA.Mo13681R1H2R1H1.omega_not_mem_range_intCast,
    fun _ hl => OMA.Mo13681R1H2R1H1.omega_mul_mem_lattice L hg₂ hl⟩
