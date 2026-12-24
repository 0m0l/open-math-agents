import OMAStatements.S_oeis_a055615
import Mathlib

-- Problem: A055615: a(n) = n * mu(n), where mu is the Möbius function A008683.
-- Upstream: formal-conjectures statements/oeis-a055615.lean:0 (declaration OMA.S_oeis_a055615.main)
-- Credit: @tmarkovich (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- REFUTATION: a finite Abel limit would make Gamma(s)/zeta(s-1) analytic on Re s > 0, but zeta has nontrivial zeros.

open Complex Set Filter MeasureTheory HurwitzZeta Topology

namespace OMA.Z55615

lemma fmod (t : ℝ) (ht : 0 < t) : ∃ r : ℝ, 0 ≤ r ∧ (hurwitzEvenFEPair 0).f_modif t = (r : ℂ) := by
  have hk : ∀ x : ℝ, 0 < x → 1 ≤ evenKernel 0 x := by
    intro x hx
    have h := hasSum_int_evenKernel 0 hx
    have := le_hasSum h 0 (fun j _ => (Real.exp_pos _).le)
    simpa using this
  rcases lt_trichotomy t 1 with h | rfl | h
  · refine ⟨evenKernel 0 t - t ^ (-(1 / 2) : ℝ), ?_, ?_⟩
    · rw [evenKernel_functional_equation, ← evenKernel_eq_cosKernel_of_zero, Real.rpow_neg ht.le, one_div (t ^ _)]
      have := hk (1 / t) (by positivity)
      have h2 : (0 : ℝ) < (t ^ (1 / 2 : ℝ))⁻¹ := by positivity
      nlinarith
    · rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_notMem (by simp [h.le]), indicator_of_mem (by simp [ht, h])]
      simp [hurwitzEvenFEPair]
  · exact ⟨0, le_rfl, by simp [WeakFEPair.f_modif]⟩
  · refine ⟨evenKernel 0 t - 1, by linarith [hk t ht], ?_⟩
    rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (by simpa using h), indicator_of_notMem (by simp [h.le])]
    simp [hurwitzEvenFEPair]

noncomputable def K (x : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (x - 1) * ‖(hurwitzEvenFEPair 0).f_modif t‖

lemma conv (s : ℂ) : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (hurwitzEvenFEPair 0).f_modif t) (Ioi 0) :=
  ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin s).1

lemma K_int (x : ℝ) : IntegrableOn (fun t : ℝ => t ^ (x - 1) * ‖(hurwitzEvenFEPair 0).f_modif t‖) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ ((x : ℂ) - 1) • (hurwitzEvenFEPair 0).f_modif t‖) (Ioi 0) := (conv x).norm
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [norm_smul]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp

lemma L_le (s : ℂ) : ‖(hurwitzEvenFEPair 0).Λ₀ s‖ ≤ K s.re := by
  rw [WeakFEPair.Λ₀, mellin, K]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [norm_smul]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp

lemma L_real (x : ℝ) : (hurwitzEvenFEPair 0).Λ₀ (x : ℂ) = (K x : ℂ) := by
  rw [WeakFEPair.Λ₀, mellin, K, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  obtain ⟨r, hr, h⟩ := fmod t ht
  simp only [h]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, smul_eq_mul, ofReal_mul, ofReal_cpow (le_of_lt ht)]
  push_cast; rfl

lemma K_nonneg (x : ℝ) : 0 ≤ K x :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (norm_nonneg _)

lemma K_conv (a b x : ℝ) (h1 : a ≤ x) (h2 : x ≤ b) : K x ≤ K a + K b := by
  rw [K, K, K, ← integral_add (K_int a) (K_int b)]
  refine setIntegral_mono_on (K_int x) ((K_int a).add (K_int b)) measurableSet_Ioi fun t ht => ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have ht' : (0 : ℝ) < t := ht
  rcases le_total t 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge ht' h (by linarith : a - 1 ≤ x - 1)
    linarith [Real.rpow_nonneg ht'.le (b - 1)]
  · have := Real.rpow_le_rpow_of_exponent_le h (by linarith : x - 1 ≤ b - 1)
    linarith [Real.rpow_nonneg ht'.le (a - 1)]

lemma L0_real (x : ℝ) : completedRiemannZeta₀ (x : ℂ) = ((K (x / 2) / 2 : ℝ) : ℂ) := by
  rw [completedRiemannZeta₀, completedHurwitzZetaEven₀, show ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) by push_cast; rfl, L_real]
  push_cast; rfl

lemma L0_le (k : ℕ) (s : ℂ) (h1 : 1 - 2 * (k : ℝ) ≤ s.re) (h2 : s.re ≤ 2 * k) :
    ‖completedRiemannZeta₀ s‖ ≤ 2 * ‖completedRiemannZeta₀ ((2 * k : ℝ) : ℂ)‖ := by
  have e1 : ‖completedRiemannZeta₀ s‖ ≤ K (s.re / 2) / 2 := by
    rw [completedRiemannZeta₀, completedHurwitzZetaEven₀, norm_div, Complex.norm_ofNat]
    have := L_le (s / 2)
    rw [show (s / 2).re = s.re / 2 by simp] at this
    linarith
  have e2 := K_conv ((1 - 2 * (k : ℝ)) / 2) (2 * k / 2) (s.re / 2) (by linarith) (by linarith)
  have e3 : K ((1 - 2 * (k : ℝ)) / 2) = K (2 * k / 2) := by
    have a := L0_real (1 - 2 * (k : ℝ))
    have b := L0_real (2 * (k : ℝ))
    rw [show ((1 - 2 * (k : ℝ) : ℝ) : ℂ) = 1 - ((2 * (k : ℝ) : ℝ) : ℂ) by push_cast; ring,
      completedRiemannZeta₀_one_sub, b] at a
    have := ofReal_injective a
    linarith
  rw [L0_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [K_nonneg (2 * (k : ℝ) / 2)])]
  linarith

lemma zeta_le (k : ℕ) (hk : 1 ≤ k) : ‖riemannZeta ((2 * k : ℕ) : ℂ)‖ ≤ 2 := by
  rw [zeta_nat_eq_tsum_of_gt_one (by omega)]
  have hb : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  refine (tsum_of_norm_bounded hb fun n => ?_).trans ?_
  · rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : 2 * k ≠ 0 := by omega
      simp [this]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ this (by omega)
  · nlinarith [Real.pi_lt_d2, Real.pi_pos]

lemma L0_even (k : ℕ) (hk : 1 ≤ k) : ‖completedRiemannZeta₀ ((2 * k : ℝ) : ℂ)‖ ≤ 4 * (k : ℝ) ^ k := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hne : ((2 * k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * (k : ℝ)) ≠ 0)
  have hGne : Gammaℝ ((2 * k : ℝ) : ℂ) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [ofReal_re]; positivity)
  have hz : completedRiemannZeta ((2 * k : ℝ) : ℂ) = riemannZeta ((2 * k : ℝ) : ℂ) * Gammaℝ ((2 * k : ℝ) : ℂ) := by
    rw [riemannZeta_def_of_ne_zero hne, div_mul_cancel₀ _ hGne]
  have hG : ‖Gammaℝ ((2 * k : ℝ) : ℂ)‖ ≤ (k - 1).factorial := by
    rw [Gammaℝ_def, norm_mul]
    have e1 : ‖(Real.pi : ℂ) ^ (-((2 * k : ℝ) : ℂ) / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
      simp
      linarith
    have e2 : Complex.Gamma (((2 * k : ℝ) : ℂ) / 2) = ((k - 1).factorial : ℂ) := by
      rw [← Complex.Gamma_nat_eq_factorial]
      congr 1
      rw [Nat.cast_sub hk]; push_cast; ring
    rw [e2, Complex.norm_natCast]
    have : (0 : ℝ) ≤ ((k - 1).factorial : ℝ) := by positivity
    nlinarith
  have hzl := zeta_le k hk
  rw [show (((2 * k : ℕ) : ℂ)) = ((2 * k : ℝ) : ℂ) by push_cast; ring] at hzl
  have hfac : ((k - 1).factorial : ℝ) ≤ (k : ℝ) ^ k := by
    have : (k - 1).factorial ≤ k ^ k := (Nat.factorial_le (by omega)).trans (Nat.factorial_le_pow k)
    exact_mod_cast this
  have h1k : (1 : ℝ) ≤ (k : ℝ) ^ k := one_le_pow₀ hkr
  have e0 := completedRiemannZeta_eq ((2 * k : ℝ) : ℂ)
  have e0' : completedRiemannZeta₀ ((2 * k : ℝ) : ℂ) =
      riemannZeta ((2 * k : ℝ) : ℂ) * Gammaℝ ((2 * k : ℝ) : ℂ) + ((1 / (2 * k) + 1 / (1 - 2 * k) : ℝ) : ℂ) := by
    rw [← hz, e0]; push_cast; ring
  rw [e0']
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hab : |(1 / (2 * k) + 1 / (1 - 2 * k) : ℝ)| ≤ 2 := by
    have a1 : (0 : ℝ) ≤ 1 / (2 * k) := by positivity
    have a2 : (1 : ℝ) / (2 * k) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have a3 : (1 : ℝ) / (1 - 2 * k) = -(1 / (2 * k - 1)) := by rw [← neg_sub, div_neg]
    have a4 : (0 : ℝ) ≤ 1 / (2 * k - 1) := div_nonneg zero_le_one (by linarith)
    have a5 : (1 : ℝ) / (2 * k - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    rw [a3, abs_le]; constructor <;> linarith
  have : ‖riemannZeta ((2 * k : ℝ) : ℂ)‖ * ‖Gammaℝ ((2 * k : ℝ) : ℂ)‖ ≤ 2 * (k : ℝ) ^ k :=
    mul_le_mul hzl (hG.trans hfac) (norm_nonneg _) (by norm_num)
  linarith

noncomputable def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma xi_diff : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

lemma xi_symm (s : ℂ) : xi (1 - s) = xi s := by
  rw [xi, xi, completedRiemannZeta₀_one_sub]; ring

lemma xi_eq (s : ℂ) (hs : s ≠ 0) (hs1 : s ≠ 1) : xi s = s * (s - 1) * completedRiemannZeta s := by
  rw [xi, completedRiemannZeta_eq]
  have : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp; ring

lemma xi_two : xi 2 = Real.pi / 3 := by
  rw [xi_eq 2 (by norm_num) (by norm_num)]
  have hG : Gammaℝ 2 ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hz : completedRiemannZeta 2 = riemannZeta 2 * Gammaℝ 2 := by
    rw [riemannZeta_def_of_ne_zero (by norm_num), div_mul_cancel₀ _ hG]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hz, riemannZeta_two, Gammaℝ_def, show (-2 / 2 : ℂ) = -1 by norm_num, show (2 / 2 : ℂ) = 1 by norm_num,
    Complex.Gamma_one, Complex.cpow_neg_one]
  field_simp; norm_num

lemma xi_bound (N : ℕ) (hN : 1 ≤ N) (z : ℂ) (hz : ‖z‖ ≤ N) : ‖xi (1 / 2 + z)‖ ≤ 40 * (N : ℝ) ^ (N + 2) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have hr : (1 / 2 + z).re = 1 / 2 + z.re := by simp
  have h0 := L0_le N (1 / 2 + z) (by rw [hr]; linarith [hre.1]) (by rw [hr]; linarith [hre.2])
  have h1 := L0_even N hN
  have a1 : ‖(1 / 2 + z : ℂ)‖ ≤ 2 * N := by
    have := norm_add_le (1 / 2 : ℂ) z
    norm_num at this ⊢; linarith
  have a2 : ‖(1 / 2 + z - 1 : ℂ)‖ ≤ 2 * N := by
    have := norm_add_le (-(1 / 2) : ℂ) z
    rw [show (1 / 2 + z - 1 : ℂ) = -(1 / 2) + z by ring]
    norm_num at this ⊢; linarith
  have hp : (1 : ℝ) ≤ (N : ℝ) ^ (N + 2) := one_le_pow₀ hNr
  rw [xi]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_one]
  have : ‖(1 / 2 + z : ℂ)‖ * ‖(1 / 2 + z - 1 : ℂ)‖ * ‖completedRiemannZeta₀ (1 / 2 + z)‖ ≤
      2 * N * (2 * N) * (8 * (N : ℝ) ^ N) := by
    gcongr
    linarith
  have e : 2 * N * (2 * N) * (8 * (N : ℝ) ^ N) = 32 * (N : ℝ) ^ (N + 2) := by ring
  linarith

lemma xi_zero : ∃ s : ℂ, xi s = 0 := by
  by_contra hno
  push Not at hno
  set X : ℂ → ℂ := fun z => xi (1 / 2 + z) with hX
  have hXd : Differentiable ℂ X := xi_diff.comp (differentiable_id.const_add _)
  have hXn : ∀ z, X z ≠ 0 := fun z => hno _
  set L : ℂ → ℂ := fun z => deriv X z / X z with hL
  have hXd' : Differentiable ℂ (deriv X) := fun z => (hXd.analyticAt z).deriv.differentiableAt
  have hLd : Differentiable ℂ L := fun z => (hXd' z).div (hXd z) (hXn z)
  set c0 : ℝ := Real.log ‖X 0‖
  have key : ∀ z₀ : ℂ, ∀ N : ℕ, 1 ≤ N → ‖z₀‖ ≤ N / 4 →
      ‖deriv L z₀‖ ≤ 64 * (|c0| + 4 + (N + 2) * Real.log N) / (N : ℝ) ^ 2 := by
    intro z₀ N hN hz₀
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    obtain ⟨h, h0, hh⟩ := (hLd.differentiableOn (s := Metric.ball 0 (N : ℝ))).isExactOn_ball.with_val_at 0 0
    have hexp : ∀ z ∈ Metric.ball (0 : ℂ) N, X z = X 0 * Complex.exp (h z) := by
      have hd : ∀ z ∈ Metric.ball (0 : ℂ) N, HasDerivAt (fun z => X z * Complex.exp (-h z)) 0 z := by
        intro z hz
        have := (hXd z).hasDerivAt.mul ((hh z hz).neg.cexp)
        refine this.congr_deriv ?_
        simp only [hL]
        have := hXn z
        field_simp; ring
      intro z hz
      have hc := (convex_ball (0 : ℂ) (N : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (f := fun z => X z * Complex.exp (-h z))
        (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
          exact (hd w hw).hasFDerivAt.fderiv.trans (by ext; simp))
        hz (Metric.mem_ball_self (by linarith))
      simp only [h0, neg_zero, Complex.exp_zero, mul_one] at hc
      rw [← hc, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    set M : ℝ := |c0| + 4 + (N + 2) * Real.log N with hM
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hNr
    have hMp : 0 < M := by positivity
    have hre : MapsTo h (Metric.ball 0 (N : ℝ)) {z | z.re ≤ M} := by
      intro z hz
      have hz' : ‖z‖ ≤ N := (mem_ball_zero_iff.mp hz).le
      have b := xi_bound N hN z hz'
      have e : ‖X z‖ = ‖X 0‖ * Real.exp (h z).re := by
        rw [hexp z hz, norm_mul, Complex.norm_exp]
      have hpos : 0 < ‖X 0‖ := norm_pos_iff.mpr (hXn 0)
      have e2 : Real.log ‖X z‖ = c0 + (h z).re := by
        rw [e, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
      have e3 : Real.log ‖X z‖ ≤ Real.log (40 * (N : ℝ) ^ (N + 2)) :=
        Real.log_le_log (norm_pos_iff.mpr (hXn z)) b
      have e4 : Real.log (40 * (N : ℝ) ^ (N + 2)) = Real.log 40 + (N + 2) * Real.log N := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      have e5 : Real.log 40 ≤ 4 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        calc (40 : ℝ) ≤ 2.7 ^ 4 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
      show (h z).re ≤ M
      have := neg_abs_le c0
      rw [hM]; linarith
    have hdiff : DifferentiableOn ℂ h (Metric.ball 0 (N : ℝ)) := fun z hz =>
      (hh z hz).differentiableAt.differentiableWithinAt
    have hbd : ∀ z : ℂ, ‖z‖ ≤ N / 2 → ‖h z‖ ≤ 2 * M := by
      intro z hz
      have hzb : z ∈ Metric.ball (0 : ℂ) (N : ℝ) := by rw [mem_ball_zero_iff]; linarith
      refine (Complex.borelCaratheodory_zero hMp hdiff hre (by linarith) hzb h0).trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hsub : Metric.closedBall z₀ ((N : ℝ) / 4) ⊆ Metric.ball 0 (N : ℝ) := by
      intro w hw
      rw [mem_closedBall_iff_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_add_le (w - z₀) z₀
      rw [sub_add_cancel] at this; linarith
    have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := z₀) (R := (N : ℝ) / 4) (C := 2 * M)
      (f := h) 2 (by linarith)
      ((hdiff.mono hsub).diffContOnCl_ball subset_rfl)
      (fun z hz => hbd z (by
        rw [mem_sphere_iff_norm] at hz
        have := norm_add_le (z - z₀) z₀
        rw [sub_add_cancel] at this; linarith))
    have hz₀b : z₀ ∈ Metric.ball (0 : ℂ) (N : ℝ) := hsub (Metric.mem_closedBall_self (by linarith))
    have hd2 : iteratedDeriv 2 h z₀ = deriv L z₀ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Metric.isOpen_ball.mem_nhds hz₀b] with w hw
      exact (hh w hw).deriv
    rw [hd2] at hcau
    refine hcau.trans (le_of_eq ?_)
    norm_num; field_simp; ring
  have hL0 : ∀ z, deriv L z = 0 := by
    intro z
    have hlim : Tendsto (fun N : ℕ => 64 * (|c0| + 4 + ((N : ℝ) + 2) * Real.log N) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
      have t1 : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
      have t2 : Tendsto (fun N : ℕ => Real.log N / (N : ℝ)) atTop (𝓝 0) :=
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
      have t3 := ((t1.mul t1).const_mul (64 * (|c0| + 4))).add ((t2.const_mul 64).add ((t2.mul t1).const_mul 128))
      simp only [mul_zero, add_zero] at t3
      refine t3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp; ring
    have hle : ‖deriv L z‖ ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      obtain ⟨N0, hN0⟩ := exists_nat_ge (4 * ‖z‖)
      filter_upwards [eventually_ge_atTop (max N0 1)] with N hN
      refine key z N ((le_max_right _ _).trans hN) ?_
      have : (N0 : ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
      linarith
    exact norm_le_zero_iff.mp hle
  have hLc : ∀ z, L z = L 0 := fun z => is_const_of_deriv_eq_zero hLd hL0 z 0
  set b := L 0
  have hform : ∀ z, X z = X 0 * Complex.exp (b * z) := by
    have hd : ∀ z, HasDerivAt (fun z => X z * Complex.exp (-(b * z))) 0 z := by
      intro z
      have := (hXd z).hasDerivAt.mul (((hasDerivAt_id z).const_mul b).neg.cexp)
      refine this.congr_deriv ?_
      have hb : deriv X z = b * X z := by
        have := hLc z
        simp only [hL] at this
        rw [div_eq_iff (hXn z)] at this
        exact this
      simp only [hb, id]; ring
    intro z
    have hc := is_const_of_deriv_eq_zero (f := fun z => X z * Complex.exp (-(b * z)))
      (fun w => (hd w).differentiableAt) (fun w => (hd w).deriv) z 0
    simp only [mul_zero, neg_zero, Complex.exp_zero, mul_one] at hc
    rw [← hc, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have x1 : X (1 / 2) = 1 := by simp only [hX]; norm_num [xi]
  have x0 : X (-(1 / 2)) = 1 := by simp only [hX]; norm_num [xi]
  have x2 : X (3 / 2) = Real.pi / 3 := by simp only [hX]; rw [← xi_two]; norm_num
  rw [hform] at x1 x0 x2
  have hq : Complex.exp (b * (3 / 2)) = Complex.exp (b * (1 / 2)) * (Complex.exp (b * (1 / 2)) * Complex.exp (b * (1 / 2))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hq2 : Complex.exp (b * (1 / 2)) * Complex.exp (b * -(1 / 2)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hX0 := hXn 0
  have hsq : Complex.exp (b * (1 / 2)) * Complex.exp (b * (1 / 2)) = 1 := by
    have : X 0 * Complex.exp (b * (1 / 2)) = X 0 * Complex.exp (b * -(1 / 2)) := x1.trans x0.symm
    have := mul_left_cancel₀ hX0 this
    rw [← this] at hq2; exact hq2
  rw [hq, hsq, mul_one, x1] at x2
  have : (3 : ℝ) = Real.pi := by
    have h3 : ((3 : ℝ) : ℂ) = (Real.pi : ℂ) := by
      push_cast; linear_combination 3 * x2
    exact_mod_cast h3
  linarith [Real.pi_gt_three]


noncomputable def f (t : ℝ) : ℂ := ((∑' n : ℕ, ((n : ℝ) * (ArithmeticFunction.moebius n : ℝ)) * (Real.exp (-t)) ^ n : ℝ) : ℂ)

lemma mu_le (n : ℕ) : |((n : ℝ) * (ArithmeticFunction.moebius n : ℝ))| ≤ n := by
  rw [abs_mul, Nat.abs_cast]
  have : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma sumN (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
  have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by rwa [Real.norm_eq_abs, abs_of_nonneg h0])
  simpa using this

lemma term_le (r x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ r) (n : ℕ) :
    ‖((n : ℝ) * (ArithmeticFunction.moebius n : ℝ)) * x ^ n‖ ≤ (n : ℝ) * r ^ n := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0 n)]
  exact mul_le_mul (mu_le n) (pow_le_pow_left₀ hx0 hx n) (pow_nonneg hx0 n) (Nat.cast_nonneg n)

lemma f_hasSum (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => ((((n : ℝ) * (ArithmeticFunction.moebius n : ℝ)) : ℝ) : ℂ) * Real.exp (-(n : ℝ) * t)) (f t) := by
  have hlt : Real.exp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hs : Summable (fun n : ℕ => ((n : ℝ) * (ArithmeticFunction.moebius n : ℝ)) * (Real.exp (-t)) ^ n) :=
    Summable.of_norm_bounded (sumN _ (Real.exp_pos _).le hlt) (term_le _ _ (Real.exp_pos _).le le_rfl)
  have := (Complex.hasSum_ofReal (f := fun n : ℕ => ((n : ℝ) * (ArithmeticFunction.moebius n : ℝ)) * (Real.exp (-t)) ^ n)).mpr hs.hasSum
  rw [f]
  refine Eq.mpr (congrArg (fun g : ℕ → ℂ => HasSum g _) (funext fun n => ?_)) this
  rw [← Real.exp_nat_mul, ← Complex.ofReal_mul]
  congr 3; ring

lemma f_cont : ContinuousOn f (Ioi 0) := by
  intro t ht
  have ht' : (0 : ℝ) < t := ht
  have hr : Real.exp (-(t / 2)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hc : ContinuousOn (fun x : ℝ => ∑' n : ℕ, ((n : ℝ) * (ArithmeticFunction.moebius n : ℝ)) * (Real.exp (-x)) ^ n) (Ioi (t / 2)) := by
    refine continuousOn_tsum (u := fun n : ℕ => (n : ℝ) * (Real.exp (-(t / 2))) ^ n) (fun n => by fun_prop)
      (sumN _ (Real.exp_pos _).le hr) fun n x hx => ?_
    refine term_le _ _ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) n
    have : t / 2 < x := hx
    linarith
  have hca := hc.continuousAt (Ioi_mem_nhds (by linarith : t / 2 < t))
  exact (Complex.continuous_ofReal.continuousAt.comp hca).continuousWithinAt

lemma f_top : f =O[atTop] fun t : ℝ => Real.exp (-1 * t) := by
  have hs := sumN (Real.exp (-1)) (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; norm_num)
  set C : ℝ := ∑' n : ℕ, (n : ℝ) * (Real.exp (-1)) ^ n with hC
  refine Asymptotics.IsBigO.of_bound (C * Real.exp 1) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hb : ∀ n : ℕ, ‖((n : ℝ) * (ArithmeticFunction.moebius n : ℝ)) * (Real.exp (-t)) ^ n‖ ≤
      (Real.exp 1 * Real.exp (-t)) * ((n : ℝ) * (Real.exp (-1)) ^ n) := by
    intro n
    refine (term_le _ _ (Real.exp_pos _).le le_rfl n).trans ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg n)
      nlinarith
  have := tsum_of_norm_bounded (hs.hasSum.mul_left (Real.exp 1 * Real.exp (-t))) hb
  rw [f, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [neg_one_mul]; ring

lemma f_mellin (s : ℂ) (hs : 2 < s.re) : mellin f s * riemannZeta (s - 1) = Complex.Gamma s := by
  have h := hasSum_mellin (a := fun n : ℕ => ((((n : ℝ) * (ArithmeticFunction.moebius n : ℝ)) : ℝ) : ℂ))
    (p := fun n : ℕ => (n : ℝ)) (F := f) (s := s)
    (fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · left; simp
      · right; exact_mod_cast hn)
    (by linarith) (fun t ht => f_hasSum t ht)
    (by
      have hz : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (s.re - 1)) := Real.summable_one_div_nat_rpow.mpr (by linarith)
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hz
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
        positivity
      · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_sub_one hn'.ne', one_div_div]
        gcongr
        exact mu_le n)
  have hre : 1 < (s - 1).re := by simp; linarith
  have hL : LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (s - 1) * riemannZeta (s - 1) = 1 := by
    have := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hre
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hre] at this
    rw [mul_comm]; exact this
  have hm : mellin f s = Complex.Gamma s * LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (s - 1) := by
    rw [← h.tsum_eq, LSeries, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_sub _ _ hn', Complex.cpow_one]
      have hp : (n : ℂ) ^ s ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; tauto
      push_cast
      field_simp
  rw [hm, mul_assoc, hL, mul_one]

lemma xi_zeta (w : ℂ) (hw : 1 < w.re) :
    xi w = (w - 1) * (2 * ((Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2 + 1))) * riemannZeta w := by
  have h0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
  have h1 : w ≠ 1 := by rintro rfl; simp at hw
  have hG : Gammaℝ w ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hz : completedRiemannZeta w = riemannZeta w * Gammaℝ w := by
    rw [riemannZeta_def_of_ne_zero h0, div_mul_cancel₀ _ hG]
  rw [xi_eq w h0 h1, hz, Gammaℝ_def, Complex.Gamma_add_one _ (div_ne_zero h0 two_ne_zero)]
  ring

theorem no_limit (hlim : Tendsto f (𝓝[>] 0) (𝓝 (-12))) : False := by
  have hbot : f =O[𝓝[>] 0] fun t : ℝ => t ^ (-(0 : ℝ)) := by
    simp only [neg_zero, Real.rpow_zero]
    exact hlim.isBigO_one ℝ
  have hMd : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ (mellin f) s := fun s hs =>
    mellin_differentiableAt_of_isBigO_rpow_exp one_pos
      (f_cont.locallyIntegrableOn measurableSet_Ioi) f_top hbot hs
  set U : Set ℂ := {s : ℂ | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  set A : ℂ → ℂ := fun s => mellin f s * xi (s - 1) with hA
  set B : ℂ → ℂ := fun s => Complex.Gamma s * ((s - 2) * (2 * ((Real.pi : ℂ) ^ (-(s - 1) / 2) * Complex.Gamma ((s - 1) / 2 + 1)))) with hB
  have hGd : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ Complex.Gamma s := fun s hs =>
    Complex.differentiableAt_Gamma s fun m h => by
      rw [h] at hs; simp at hs
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hre2 : ∀ s : ℂ, 0 < s.re → 0 < ((s - 1) / 2 + 1).re := fun s hs => by
    have : ((s - 1) / 2 + 1).re = (s.re - 1) / 2 + 1 := by simp
    rw [this]; linarith
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hAd : DifferentiableOn ℂ A U := fun s hs => by
    have h : DifferentiableAt ℂ (fun s : ℂ => xi (s - 1)) s :=
      (xi_diff (s - 1)).comp s (f := fun s : ℂ => s - 1) (by fun_prop)
    exact ((hMd s hs).mul h).differentiableWithinAt
  have hBd : DifferentiableOn ℂ B U := fun s hs => by
    have h1 := hGd s hs
    have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma ((s - 1) / 2 + 1)) s :=
      (hGd _ (hre2 s hs)).comp s (f := fun s : ℂ => (s - 1) / 2 + 1) (by fun_prop)
    have h3 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-(s - 1) / 2)) s :=
      DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpi)
    exact (h1.mul ((differentiableAt_id.sub_const 2).mul ((h3.mul h2).const_mul 2))).differentiableWithinAt
  have hEq : EqOn A B U := by
    refine (hAd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq (hBd.analyticOnNhd hUo) hUc
      (z₀ := 3) (by simp [hU]) ?_
    have ho : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show (3 : ℂ) ∈ {s : ℂ | 2 < s.re} by simp; norm_num)] with s hs
    have hs' : 2 < s.re := hs
    have hm := f_mellin s hs'
    have hx := xi_zeta (s - 1) (by simp; linarith)
    simp only [hA, hB]
    rw [hx, ← hm]; ring
  obtain ⟨ρ, hρ, hρre⟩ : ∃ ρ : ℂ, xi ρ = 0 ∧ -1 < ρ.re := by
    obtain ⟨r, hr⟩ := xi_zero
    rcases lt_or_ge (-1) r.re with h | h
    · exact ⟨r, hr, h⟩
    · exact ⟨1 - r, by rw [xi_symm, hr], by simp; linarith⟩
  have hs : 0 < (ρ + 1).re := by simp; linarith
  have he := hEq hs
  simp only [hA, hB] at he
  rw [add_sub_cancel_right, hρ, mul_zero] at he
  have g1 : Complex.Gamma (ρ + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have g2 : Complex.Gamma (ρ / 2 + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    have := hre2 _ hs
    rwa [add_sub_cancel_right] at this)
  have g3 : (Real.pi : ℂ) ^ (-ρ / 2) ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have g4 : ρ + 1 - 2 = 0 := by
    by_contra h
    exact (mul_ne_zero g1 (mul_ne_zero h (mul_ne_zero two_ne_zero (mul_ne_zero g3 g2)))) he.symm
  have : ρ = 1 := by linear_combination g4
  rw [this, xi] at hρ
  norm_num at hρ

theorem refute (h : Tendsto (fun b : ℝ => ∑' n : ℕ, (((n : ℤ) * ArithmeticFunction.moebius n : ℤ) : ℝ) * b ^ n)
    (𝓝[<] 1) (𝓝 (-12))) : False := by
  apply no_limit
  have he : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : ContinuousAt (fun t : ℝ => Real.exp (-t)) 0 := by fun_prop
      have := this.tendsto
      rw [neg_zero, Real.exp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      exact Real.exp_lt_one_iff.mpr (by linarith)
  have h2 := (Complex.continuous_ofReal.tendsto (-12)).comp (h.comp he)
  refine (h2.congr fun t => ?_).trans (le_of_eq ?_)
  · simp only [Function.comp, f]
    push_cast; rfl
  · push_cast; rfl

end OMA.Z55615

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a055615.main) := by
  intro h
  exact OMA.Z55615.refute h.2
