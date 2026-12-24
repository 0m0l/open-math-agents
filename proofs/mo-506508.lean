import OMAStatements.S_mo_506508

open Complex Set Filter MeasureTheory
open scoped Topology Real ComplexConjugate

namespace OMA.P_mo_506508

open OMA.S_mo_506508

private noncomputable def zetaData : SelbergData where
  L := riemannZeta
  a := fun _ ↦ 1
  Q := Real.pi ^ (-1 / 2 : ℝ)
  gammaCount := 1
  lambda := fun _ ↦ 1 / 2
  shift := fun _ ↦ 0
  rootNumber := 1

private noncomputable def thetaPair := HurwitzZeta.hurwitzEvenFEPair 0

private lemma theta_conj (x : ℝ) :
    conj (thetaPair.f_modif x) = thetaPair.f_modif x := by
  classical
  by_cases hx : x ∈ Ioi (1 : ℝ) <;> by_cases hy : x ∈ Ioo (0 : ℝ) 1 <;>
    simp [thetaPair, WeakFEPair.f_modif, Pi.add_apply, hx, hy,
      HurwitzZeta.hurwitzEvenFEPair, smul_eq_mul]

private lemma completedZeta_conj (s : ℂ) :
    completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
  have h₀ : completedRiemannZeta₀ (conj s) = conj (completedRiemannZeta₀ s) := by
    change mellin thetaPair.f_modif (conj s / 2) / 2 =
      conj (mellin thetaPair.f_modif (s / 2) / 2)
    rw [map_div₀, map_ofNat, mellin, mellin, ← integral_conj]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ ?_)
    have hx' : 0 < x := hx
    simp only [smul_eq_mul, map_mul, theta_conj]
    have hp := cpow_conj (x : ℂ) (s / 2 - 1)
      (by rw [arg_ofReal_of_nonneg hx'.le]; exact Real.pi_ne_zero.symm)
    simp only [conj_ofReal, map_sub, map_div₀, map_ofNat, map_one] at hp
    rw [hp]
  simp only [completedRiemannZeta_eq, h₀, map_sub, map_div₀, map_one]

private lemma zetaData_completed (s : ℂ) (hs : 0 < s.re) :
    completed zetaData s = completedRiemannZeta s := by
  have hs₀ : s ≠ 0 := by
    intro he
    simp [he] at hs
  have hbase : (↑(Real.pi ^ (-1 / 2 : ℝ)) : ℂ) ^ s = (Real.pi : ℂ) ^ (-s / 2) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero),
      ← ofReal_log (Real.rpow_nonneg Real.pi_pos.le _), Real.log_rpow Real.pi_pos, ofReal_mul,
      ← ofReal_log Real.pi_pos.le]
    push_cast
    ring_nf
  have hlambda : (1 / 2 : ℂ) * s = s / 2 := by ring
  change (↑(Real.pi ^ (-1 / 2 : ℝ)) : ℂ) ^ s *
    (∏ _ : Fin 1, Gamma ((↑(1 / 2 : ℝ) : ℂ) * s + 0)) * riemannZeta s = _
  rw [Fin.prod_univ_one, add_zero, ofReal_div, ofReal_one, ofReal_ofNat, hlambda, hbase,
    ← Gammaℝ_def, mul_comm, ← eq_div_iff (Gammaℝ_ne_zero_of_re_pos hs)]
  exact riemannZeta_def_of_ne_zero hs₀

private noncomputable def logCoeffs (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)

private lemma norm_logCoeffs_le (n : ℕ) (hn : n ≠ 0) : ‖logCoeffs n‖ ≤ 1 := by
  rcases eq_or_ne n 1 with rfl | hn₁
  · simp [logCoeffs]
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  rw [logCoeffs, norm_div, Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Complex.norm_of_nonneg (Real.log_pos hn').le, div_le_iff₀ (Real.log_pos hn'), one_mul]
  exact ArithmeticFunction.vonMangoldt_le_log

private lemma zetaData_selberg
    (hg : ∃ (m : ℕ) (G : ℂ → ℂ), Differentiable ℂ G ∧
      (∀ s : ℂ, s ≠ 1 → G s = (s - 1) ^ m * riemannZeta s) ∧
      ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ s : ℂ, ‖G s‖ ≤ C * Real.exp (‖s‖ ^ A)) :
    IsSelberg zetaData := by
  refine ⟨rfl, Real.rpow_pos_of_pos Real.pi_pos _, norm_one, ?_, ?_, hg, ?_, ?_, ?_⟩
  · intro i
    change 0 < (1 / 2 : ℝ) ∧ 0 ≤ (0 : ℂ).re
    norm_num
  · intro s hs
    exact ⟨LSeriesSummable_one_iff.mpr hs, (LSeries_one_eq_riemannZeta hs).symm⟩
  · intro s hs ht
    have hr : 0 < (1 - conj s).re := by simp; linarith
    rw [zetaData_completed s hs, zetaData_completed _ hr]
    change completedRiemannZeta s = 1 * conj (completedRiemannZeta (1 - conj s))
    rw [one_mul, completedRiemannZeta_one_sub, completedZeta_conj, conj_conj]
  · intro ε hε
    refine ⟨1, one_pos, fun n hn ↦ ?_⟩
    simpa [zetaData] using Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n : ℝ)) hε.le
  · refine ⟨logCoeffs, 0, 1, by norm_num, one_pos, ?_, ?_, ?_⟩
    · intro n hn
      simp [logCoeffs, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
    · intro n hn
      simpa using norm_logCoeffs_le n (by omega)
    · intro s hs
      exact ⟨LSeriesSummable_of_bounded_of_one_lt_re norm_logCoeffs_le hs,
        (riemannZeta_eq_exp_LSeries hs).symm⟩

/-- A quadratic exponential bound outside a fixed disk. -/
private def Quad (S : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ S, 3 ≤ ‖s‖ → ‖f s‖ ≤ Real.exp (K * ‖s‖ ^ 2)

private lemma Quad.of_le {S : Set ℂ} {f g : ℂ → ℂ} (hg : Quad S g)
    (h : ∀ s ∈ S, 3 ≤ ‖s‖ → ‖f s‖ ≤ ‖g s‖) : Quad S f := by
  obtain ⟨K, hK, hf⟩ := hg
  exact ⟨K, hK, fun s hs ht ↦ (h s hs ht).trans (hf s hs ht)⟩

private lemma Quad.mul {S : Set ℂ} {f g : ℂ → ℂ} (hf : Quad S f) (hg : Quad S g) :
    Quad S (fun s ↦ f s * g s) := by
  obtain ⟨K, hK, hf⟩ := hf
  obtain ⟨L, hL, hg⟩ := hg
  refine ⟨K + L, add_nonneg hK hL, fun s hs ht ↦ ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (hf s hs ht) (hg s hs ht) (norm_nonneg _) (Real.exp_pos _).le

private lemma Quad.of_linear {S : Set ℂ} {f : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s ∈ S, 3 ≤ ‖s‖ → ‖f s‖ ≤ C * ‖s‖) : Quad S f := by
  refine ⟨C, hC, fun s hs hr ↦ (h s hs hr).trans ?_⟩
  have hh : ‖s‖ ≤ ‖s‖ ^ 2 := by nlinarith
  exact (mul_le_mul_of_nonneg_left hh hC).trans (by
    linarith [Real.add_one_le_exp (C * ‖s‖ ^ 2)])

private lemma Quad.of_const {S : Set ℂ} {f : ℂ → ℂ} {C : ℝ}
    (h : ∀ s ∈ S, 3 ≤ ‖s‖ → ‖f s‖ ≤ C) : Quad S f := by
  refine Quad.of_linear (C := max C 0) (le_max_right _ _) (fun s hs hr ↦ ?_)
  exact (h s hs hr).trans ((le_max_left _ _).trans
    (le_mul_of_one_le_right (le_max_right _ _) (by linarith)))

private lemma Quad.cpow {S : Set ℂ} {f : ℂ → ℂ} {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (h : ∀ s ∈ S, 3 ≤ ‖s‖ → ‖f s‖ ≤ C * ‖s‖) :
    Quad S (fun s ↦ (a : ℂ) ^ f s) := by
  refine ⟨C * |Real.log a|, by positivity, fun s hs hr ↦ ?_⟩
  rw [norm_cpow_eq_rpow_re_of_pos ha, Real.rpow_def_of_pos ha, Real.exp_le_exp]
  have hh : ‖s‖ ≤ ‖s‖ ^ 2 := by nlinarith [norm_nonneg s]
  calc
    Real.log a * (f s).re ≤ |Real.log a| * |(f s).re| := by
      simpa only [abs_mul] using le_abs_self (Real.log a * (f s).re)
    _ ≤ |Real.log a| * (C * ‖s‖ ^ 2) := mul_le_mul_of_nonneg_left
      ((abs_re_le_norm _).trans ((h s hs hr).trans (mul_le_mul_of_nonneg_left hh hC))) (abs_nonneg _)
    _ = _ := by ring

private lemma trig_exp (z : ℂ) : ‖sin z‖ ≤ Real.exp ‖z‖ ∧ ‖cos z‖ ≤ Real.exp ‖z‖ := by
  have hp : ‖exp (z * I)‖ ≤ Real.exp ‖z‖ := by
    rw [norm_exp, Real.exp_le_exp]
    simpa [mul_re] using (neg_le_abs z.im).trans (abs_im_le_norm z)
  have hn : ‖exp (-(z * I))‖ ≤ Real.exp ‖z‖ := by
    rw [norm_exp, Real.exp_le_exp]
    simpa [mul_re] using (le_abs_self z.im).trans (abs_im_le_norm z)
  rw [← neg_mul] at hn
  constructor
  · rw [Complex.sin, norm_div]
    have h := norm_sub_le (exp (-z * I)) (exp (z * I))
    simp only [norm_mul, norm_I, norm_ofNat, mul_one]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rw [Complex.cos, norm_div, norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h := norm_add_le (exp (z * I)) (exp (-z * I))
    linarith

private lemma Quad.of_exp_linear {S : Set ℂ} {f g : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ s ∈ S, 3 ≤ ‖s‖ → ‖f s‖ ≤ Real.exp ‖g s‖)
    (hg : ∀ s ∈ S, 3 ≤ ‖s‖ → ‖g s‖ ≤ C * ‖s‖) : Quad S f := by
  refine ⟨C, hC, fun s hs hr ↦ (hfg s hs hr).trans (Real.exp_le_exp.mpr ?_)⟩
  exact (hg s hs hr).trans (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg s]) hC)

/-- Euler's integral bounds Gamma in a right half-plane. -/
private lemma gamma_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, 1 / 4 ≤ z.re →
      ‖Gamma z‖ ≤ M * Real.exp (2 * ‖z‖ ^ 2) := by
  let w : ℝ → ℝ := fun x ↦ Real.exp (-(x * (1 / 2))) * x ^ (-3 / 4 : ℝ)
  have hw : IntegrableOn w (Ioi 0) := by
    have hh := (integrableOn_Ioi_comp_mul_right_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ ((1 / 4 : ℝ) - 1)) 0 (a := 1 / 2) (by norm_num)).mpr
      (by simpa only [zero_mul] using Real.GammaIntegral_convergent (s := 1 / 4) (by norm_num))
    have hh' := hh.const_mul ((1 / 2 : ℝ) ^ (3 / 4 : ℝ))
    refine (integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_Ioi).mp hh'
    have hx' : 0 < x := hx
    dsimp [w]
    rw [show (1 / 4 : ℝ) - 1 = -3 / 4 by norm_num,
      Real.mul_rpow hx'.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      _ = Real.exp (-(x * (1 / 2))) * (x ^ (-3 / 4 : ℝ) *
          ((1 / 2 : ℝ) ^ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (-3 / 4 : ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
        norm_num
  let M := ∫ x in Ioi (0 : ℝ), w x
  refine ⟨max 1 M, by positivity, fun z hz ↦ ?_⟩
  rw [Gamma_eq_integral (show 0 < z.re by linarith), GammaIntegral]
  calc
    _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (2 * ‖z‖ ^ 2) * w x := by
      apply norm_integral_le_of_norm_le (hw.const_mul _)
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_)
      have hx' : 0 < x := hx
      have hlog : Real.log x ≤ 2 * Real.sqrt x := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx')
        rw [Real.log_sqrt hx'.le] at h
        linarith
      have harg : (z.re - 1 / 4) * Real.log x ≤ x / 2 + 2 * ‖z‖ ^ 2 := by
        have h₁ := mul_le_mul_of_nonneg_left hlog (show 0 ≤ z.re - 1 / 4 by linarith)
        have h₂ := mul_le_mul_of_nonneg_right
          (show z.re - 1 / 4 ≤ ‖z‖ by linarith [re_le_norm z])
          (show 0 ≤ 2 * Real.sqrt x by positivity)
        nlinarith [Real.sq_sqrt hx'.le, sq_nonneg (Real.sqrt x - 2 * ‖z‖)]
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, norm_cpow_eq_rpow_re_of_pos hx',
        sub_re, one_re, show z.re - 1 = -3 / 4 + (z.re - 1 / 4) by ring,
        Real.rpow_add hx', Real.rpow_def_of_pos hx' (z.re - 1 / 4)]
      dsimp [w]
      calc
        _ = x ^ (-3 / 4 : ℝ) * Real.exp ((z.re - 1 / 4) * Real.log x - x) := by
          rw [show (z.re - 1 / 4) * Real.log x - x =
            Real.log x * (z.re - 1 / 4) + -x by ring, Real.exp_add]
          ring
        _ ≤ x ^ (-3 / 4 : ℝ) * Real.exp (2 * ‖z‖ ^ 2 - x / 2) := by
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
            (Real.rpow_nonneg hx'.le _)
        _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring_nf
    _ = Real.exp (2 * ‖z‖ ^ 2) * M := integral_const_mul _ _
    _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _

private lemma Quad.gamma {S : Set ℂ} {f : ℂ → ℂ} {C : ℝ}
    (hre : ∀ s ∈ S, 3 ≤ ‖s‖ → 1 / 4 ≤ (f s).re)
    (hn : ∀ s ∈ S, 3 ≤ ‖s‖ → ‖f s‖ ≤ C * ‖s‖) : Quad S (fun s ↦ Gamma (f s)) := by
  obtain ⟨M, hM, hΓ⟩ := gamma_bound
  refine ⟨M + 2 * C ^ 2, by positivity, fun s hs hr ↦ (hΓ _ (hre s hs hr)).trans ?_⟩
  rw [add_mul, Real.exp_add]
  apply mul_le_mul _ _ (Real.exp_pos _).le (Real.exp_pos _).le
  · have hsq : 1 ≤ ‖s‖ ^ 2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (show 1 ≤ ‖s‖ by linarith) 2
    exact (show M ≤ Real.exp M by linarith [Real.add_one_le_exp M]).trans
      (Real.exp_le_exp.mpr (le_mul_of_one_le_right hM.le hsq))
  · apply Real.exp_le_exp.mpr
    have h := pow_le_pow_left₀ (norm_nonneg _) (hn s hs hr) 2
    rw [mul_pow] at h
    linarith

private noncomputable def entireZeta : ℂ → ℂ := fun s ↦
  (s * (s - 1) * completedRiemannZeta₀ s - (s - 1) + s) *
    ((Real.pi : ℂ) ^ (-s / 2))⁻¹ * (Gamma (s / 2 + 1))⁻¹ / 2

private lemma differentiable_entireZeta : Differentiable ℂ entireZeta := by
  have hc : Differentiable ℂ completedRiemannZeta₀ := differentiable_completedZeta₀
  have hp : Differentiable ℂ (fun s : ℂ ↦ ((Real.pi : ℂ) ^ (-s / 2))⁻¹) := by
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    simp_rw [← cpow_neg, cpow_def_of_ne_zero hπ]
    fun_prop
  have hg : Differentiable ℂ (fun s : ℂ ↦ (Gamma (s / 2 + 1))⁻¹) :=
    differentiable_one_div_Gamma.comp (by fun_prop)
  unfold entireZeta
  fun_prop

private lemma entireZeta_eq {s : ℂ} (hs : s ≠ 1) :
    entireZeta s = (s - 1) * riemannZeta s := by
  rw [entireZeta, riemannZeta_eq_mul_completedRiemannZeta₀]
  have h : (s - 1) * (s * completedRiemannZeta₀ s - 1 - s / (1 - s)) =
      s * (s - 1) * completedRiemannZeta₀ s - (s - 1) + s := by
    field_simp [sub_ne_zero.mpr (Ne.symm hs)]
    ring
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [← h]
  ring

private lemma zeta_right_bound :
    ∃ C : ℝ, ∀ s : ℂ, 3 / 2 ≤ s.re → ‖riemannZeta s‖ ≤ C := by
  let t : ℂ := 3 / 2
  have ht : 1 < t.re := by norm_num [t, div_ofNat_re]
  have hb : Summable (fun n ↦ ‖LSeries.term 1 t n‖) :=
    (LSeriesSummable_one_iff.mpr ht).norm
  refine ⟨∑' n, ‖LSeries.term 1 t n‖, fun s hs ↦ ?_⟩
  have hs' : 1 < s.re := by linarith
  have hsumm := (LSeriesSummable_one_iff.mpr hs').norm
  rw [← LSeries_one_eq_riemannZeta hs', LSeries]
  apply (norm_tsum_le_tsum_norm hsumm).trans
  exact hsumm.tsum_le_tsum (LSeries.norm_term_le_of_re_le_re 1 (by simpa [t, div_ofNat_re] using hs)) hb

/-- On a vertical strip the Mellin integrands are bounded by those at the two real endpoints. -/
private lemma completed_strip_bound :
    ∃ C : ℝ, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 3 / 2 → ‖completedRiemannZeta₀ s‖ ≤ C := by
  let f := thetaPair.f_modif
  let lo : ℂ := -1 / 2
  let hi : ℂ := 3 / 4
  let w : ℂ → ℝ → ℝ := fun z x ↦ ‖(x : ℂ) ^ (z - 1) • f x‖
  have hw (z : ℂ) : IntegrableOn (w z) (Ioi 0) :=
    (thetaPair.isStrongFEPair_toStrongFEPair.hasMellin z).1.norm
  let C := (∫ x in Ioi (0 : ℝ), w lo x + w hi x) / 2
  refine ⟨C, fun s hlo hhi ↦ ?_⟩
  change ‖mellin f (s / 2) / 2‖ ≤ C
  rw [norm_div, norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply norm_integral_le_of_norm_le ((hw lo).add (hw hi))
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_)
  have hx' : 0 < x := hx
  change w (s / 2) x ≤ w lo x + w hi x
  have hnorm (z : ℂ) : w z x = x ^ (z.re - 1) * ‖f x‖ := by
    simp [w, norm_cpow_eq_rpow_re_of_pos hx']
  simp_rw [hnorm]
  have hl : lo.re ≤ (s / 2).re := by norm_num [lo, div_ofNat_re]; linarith
  have hh : (s / 2).re ≤ hi.re := by norm_num [hi, div_ofNat_re]; linarith
  by_cases hx₁ : x ≤ 1
  · have h := Real.rpow_le_rpow_of_exponent_ge hx' hx₁ (sub_le_sub_right hl 1)
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  · have h := Real.rpow_le_rpow_of_exponent_le (le_of_lt (not_le.mp hx₁)) (sub_le_sub_right hh 1)
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (le_add_of_nonneg_left (by positivity))

private lemma inv_gamma_reflection (z : ℂ) (hz : 0 < (1 - z).re) :
    (Gamma z)⁻¹ = Gamma (1 - z) * (sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) := by
  have hne := Gamma_ne_zero (s := 1 - z) fun n h ↦ by
    rw [h, neg_re, natCast_re] at hz
    exact (not_lt_of_ge (by positivity : 0 ≤ (n : ℝ))) (neg_pos.mp hz)
  have he := congrArg (fun w : ℂ ↦ w⁻¹) (Gamma_mul_Gamma_one_sub z)
  change (Gamma z * Gamma (1 - z))⁻¹ = (_ / _)⁻¹ at he
  rw [mul_inv_rev, inv_div] at he
  rw [← he, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

private lemma norm_one_sub_le (s : ℂ) (hs : 3 ≤ ‖s‖) : ‖1 - s‖ ≤ 2 * ‖s‖ := by
  have h := norm_sub_le (1 : ℂ) s
  rw [norm_one] at h
  linarith

/-- The functional equation bounds zeta on the left using the absolutely convergent series on the right. -/
private lemma left_zeta_quad : Quad {s : ℂ | s.re ≤ -1} riemannZeta := by
  let S : Set ℂ := {s : ℂ | s.re ≤ -1}
  obtain ⟨C, hC⟩ := zeta_right_bound
  have hz : Quad S (fun s ↦ riemannZeta (1 - s)) :=
    Quad.of_const fun s hs _ ↦ hC (1 - s) (by change s.re ≤ -1 at hs; simp; linarith)
  have hc : Quad S (fun s ↦ (2 : ℂ)) := Quad.of_const (fun _ _ _ ↦ le_rfl)
  have hp : Quad S (fun s ↦ ((2 * Real.pi : ℝ) : ℂ) ^ (-(1 - s))) :=
    Quad.cpow (by positivity) (C := 2) (by norm_num) fun s _ h ↦ by
      simpa only [norm_neg] using norm_one_sub_le s h
  have hg : Quad S (fun s ↦ Gamma (1 - s)) :=
    Quad.gamma (C := 2) (fun s hs _ ↦ by
      change s.re ≤ -1 at hs
      simp
      linarith) fun s _ ↦ norm_one_sub_le s
  have ht : Quad S (fun s ↦ cos ((Real.pi : ℂ) * (1 - s) / 2)) := by
    apply Quad.of_exp_linear (g := fun s ↦ (Real.pi : ℂ) * (1 - s) / 2)
      (C := Real.pi) Real.pi_pos.le (fun s _ _ ↦ (trig_exp _).2)
    intro s _ hs
    rw [norm_div, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le, norm_ofNat]
    have := mul_le_mul_of_nonneg_left (norm_one_sub_le s hs) Real.pi_pos.le
    linarith
  apply ((((hc.mul hp).mul hg).mul ht).mul hz).of_le
  intro s hs _
  change s.re ≤ -1 at hs
  have hne (n : ℕ) : 1 - s ≠ -(n : ℂ) := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : 1 - s ≠ 1 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    linarith
  have he := riemannZeta_one_sub hne h1
  rw [sub_sub_cancel] at he
  simp only [ofReal_mul, ofReal_ofNat, ← he, le_refl]

/-- Gamma reflection bounds the reciprocal gamma factor in the middle strip. -/
private lemma strip_zeta_quad : Quad {s : ℂ | -1 ≤ s.re ∧ s.re ≤ 3 / 2} riemannZeta := by
  let S : Set ℂ := {s : ℂ | -1 ≤ s.re ∧ s.re ≤ 3 / 2}
  obtain ⟨C, hC⟩ := completed_strip_bound
  have hcompl : Quad S completedRiemannZeta := by
    refine Quad.of_const (C := C + 2) (fun s hs hr ↦ ?_)
    have h₀ : ‖s‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hsub : ‖1 - s‖⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      have := norm_add_le (1 : ℂ) (s - 1)
      rw [show (1 : ℂ) + (s - 1) = s by ring, norm_one, norm_sub_rev] at this
      linarith
    have h := norm_sub_le (completedRiemannZeta₀ s - 1 / s) (1 / (1 - s))
    have h' := norm_sub_le (completedRiemannZeta₀ s) (1 / s)
    simp only [one_div, norm_inv] at h h'
    rw [completedRiemannZeta_eq]
    simp only [one_div]
    linarith [hC s hs.1 hs.2]
  have hp : Quad S (fun s ↦ (Real.pi : ℂ) ^ (s / 2)) :=
    Quad.cpow Real.pi_pos (C := 1) zero_le_one fun s _ _ ↦ by
      simp only [norm_div, norm_ofNat, one_mul]
      linarith [norm_nonneg s]
  have hg : Quad S (fun s ↦ Gamma (1 - s / 2)) :=
    Quad.gamma (C := 2) (fun s hs _ ↦ by
      have hh := hs.2
      simp [div_ofNat_re]
      linarith) (fun s _ hr ↦ by
      have h := norm_sub_le (1 : ℂ) (s / 2)
      simp only [norm_one, norm_div, norm_ofNat] at h
      linarith)
  have ht : Quad S (fun s ↦ sin ((Real.pi : ℂ) * (s / 2))) := by
    apply Quad.of_exp_linear (g := fun s ↦ (Real.pi : ℂ) * (s / 2))
      (C := Real.pi) Real.pi_pos.le (fun s _ _ ↦ (trig_exp _).1)
    intro s _ _
    rw [norm_mul, norm_div, norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le]
    nlinarith [mul_nonneg Real.pi_pos.le (norm_nonneg s)]
  have hc : Quad S (fun _ ↦ ((Real.pi : ℂ))⁻¹) := Quad.of_const (fun _ _ _ ↦ le_rfl)
  apply ((hcompl.mul hp).mul (hg.mul (ht.mul hc))).of_le
  intro s hs hr
  have hs₀ : s ≠ 0 := by intro he; norm_num [he] at hr
  have hpos : 0 < (1 - s / 2).re := by
    have hh := hs.2
    simp [div_ofNat_re]
    linarith
  rw [riemannZeta_def_of_ne_zero hs₀, Gammaℝ_def, div_eq_mul_inv, mul_inv_rev,
    ← cpow_neg, show -(-s / 2) = s / 2 by ring, inv_gamma_reflection _ hpos]
  simp only [div_eq_mul_inv]
  apply le_of_eq
  congr 1
  ac_rfl

private lemma zeta_quad : Quad univ riemannZeta := by
  obtain ⟨L, hL, hl⟩ := left_zeta_quad
  obtain ⟨M, hM, hm⟩ := strip_zeta_quad
  obtain ⟨C, hc⟩ := zeta_right_bound
  have hr : Quad {s : ℂ | 3 / 2 ≤ s.re} riemannZeta :=
    Quad.of_const fun s hs _ ↦ hc s hs
  obtain ⟨R, hR, hr⟩ := hr
  refine ⟨L + M + R, by positivity, fun s _ hn ↦ ?_⟩
  rcases le_or_gt s.re (-1) with hs | hs
  · exact (hl s hs hn).trans (Real.exp_le_exp.mpr (by gcongr; linarith))
  rcases le_or_gt s.re (3 / 2) with ht | ht
  · exact (hm s ⟨hs.le, ht⟩ hn).trans (Real.exp_le_exp.mpr (by gcongr; linarith))
  · exact (hr s ht.le hn).trans (Real.exp_le_exp.mpr (by gcongr; linarith))

private lemma zeta_growth :
    ∃ (m : ℕ) (G : ℂ → ℂ), Differentiable ℂ G ∧
      (∀ s : ℂ, s ≠ 1 → G s = (s - 1) ^ m * riemannZeta s) ∧
      ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ s : ℂ, ‖G s‖ ≤ C * Real.exp (‖s‖ ^ A) := by
  refine ⟨1, entireZeta, differentiable_entireZeta, fun s hs ↦ by
    simpa only [pow_one] using entireZeta_eq hs, ?_⟩
  have hl : Quad univ (fun s ↦ s - 1) := Quad.of_linear (C := 2) (by norm_num)
    (fun s _ hs ↦ by rw [norm_sub_rev]; exact norm_one_sub_le s hs)
  have hg : Quad univ entireZeta := (hl.mul zeta_quad).of_le (fun s _ hs ↦ by
    have hs₁ : s ≠ 1 := by intro he; simp [he] at hs
    rw [entireZeta_eq hs₁])
  obtain ⟨K, hK, hg⟩ := hg
  let R : ℝ := max 3 K
  have hcompact := (isCompact_closedBall (0 : ℂ) R).bddAbove_image
    differentiable_entireZeta.continuous.norm.continuousOn
  obtain ⟨M, hM⟩ := hcompact
  refine ⟨3, max 1 M, by norm_num, by positivity, fun s ↦ ?_⟩
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases le_or_gt ‖s‖ R with hs | hs
  · have hh := hM (mem_image_of_mem (fun z : ℂ ↦ ‖entireZeta z‖)
      (show s ∈ Metric.closedBall (0 : ℂ) R by simpa [Metric.mem_closedBall, dist_zero_right]))
    exact hh.trans ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity))))
  · have h₃ : 3 ≤ ‖s‖ := (le_max_left _ _).trans hs.le
    have hK' : K ≤ ‖s‖ := (le_max_right _ _).trans hs.le
    apply (hg s (mem_univ _) h₃).trans
    have hh : Real.exp (K * ‖s‖ ^ 2) ≤ Real.exp (‖s‖ ^ 3) := by
      rw [Real.exp_le_exp]
      calc
        _ ≤ ‖s‖ * ‖s‖ ^ 2 := mul_le_mul_of_nonneg_right hK' (by positivity)
        _ = _ := by ring
    exact hh.trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))

private def unitCoeffs (n : ℕ) : ℂ := if n = 1 then 1 else 0

private lemma unitSeries (s : ℂ) :
    LSeriesSummable unitCoeffs s ∧ LSeries unitCoeffs s = 1 := by
  have ht (n : ℕ) : LSeries.term unitCoeffs s n = unitCoeffs n := by
    by_cases hn : n = 1
    · subst n
      simp [LSeries.term, unitCoeffs]
    · simp [LSeries.term, unitCoeffs, hn]
  have h : HasSum unitCoeffs (unitCoeffs 1) :=
    hasSum_single 1 (fun n hn ↦ if_neg hn) _
  have he : LSeries.term unitCoeffs s = unitCoeffs := funext ht
  exact ⟨by simpa only [LSeriesSummable, he] using h.summable,
    by rw [LSeries, he, h.tsum_eq]; simp [unitCoeffs]⟩

private def unitData : SelbergData where
  L := fun _ ↦ 1
  a := unitCoeffs
  Q := 1
  gammaCount := 0
  lambda := Fin.elim0
  shift := Fin.elim0
  rootNumber := 1

private lemma unitData_selberg : IsSelberg unitData := by
  refine ⟨by simp [unitData, unitCoeffs], by norm_num [unitData], by simp [unitData],
    (fun i ↦ i.elim0), fun s _ ↦ ⟨(unitSeries s).1, (unitSeries s).2.symm⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, fun _ ↦ 1, differentiable_const _, by simp [unitData], 1, 1,
      one_pos, one_pos, fun s ↦ ?_⟩
    simp [Real.one_le_exp (norm_nonneg s)]
  · intro s _ _
    have hc (z : ℂ) : completed unitData z = 1 := by
      change (1 : ℂ) ^ z * (∏ i : Fin 0, Gamma (((Fin.elim0 i : ℝ) : ℂ) * z +
        Fin.elim0 i)) * 1 = 1
      simp
    rw [hc, hc]
    simp [unitData]
  · intro ε hε
    refine ⟨1, one_pos, fun n hn ↦ ?_⟩
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    by_cases h : n = 1
    · simp [unitData, unitCoeffs, h]
    · simp [unitData, unitCoeffs, h, Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ))]
  · refine ⟨0, 0, 1, by norm_num, one_pos, by simp, by simp,
      fun s _ ↦ ⟨LSeriesSummable_zero, by simp [unitData, LSeries_zero]⟩⟩

/-- The polynomial $1 + L(s) \frac{d}{ds}(1)$ has positive maximal rank and is identically one. -/
private lemma no_positive_count (h : type_of% @OMA.S_mo_506508.main)
    (Z : SelbergData) (hZ : IsSelberg Z) (hdeg : 0 < degree Z) : False := by
  let D : Fin 2 → SelbergData := ![Z, unitData]
  let e : Fin 2 → Fin 2 → Fin 2 → ℕ := ![![![1, 0], ![0, 1]], ![![0, 0], ![0, 0]]]
  let rank : Fin 2 → ℝ := fun j ↦ ∑ i, degree (D i) * (∑ l, (e j i l : ℝ))
  have hd : degree unitData = 0 := by
    unfold degree
    change 2 * (∑ i : Fin 0, (Fin.elim0 i : ℝ)) = 0
    simp
  have hr0 : rank 0 = degree Z := by simp [rank, D, e, Fin.sum_univ_two, hd]
  have hr1 : rank 1 = 0 := by simp [rank, D, e, Fin.sum_univ_two]
  have hr : ∀ j, j ≠ (0 : Fin 2) → rank j < rank 0 := by
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · rwa [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hr1, hr0]
  have hD (i) : IsSelberg (D i) := by
    fin_cases i
    · exact hZ
    · exact unitData_selberg
  let F : ℂ → ℂ := fun s ↦ ∑ j : Fin 2, (1 : ℂ) *
    ∏ i : Fin 2, ∏ l : Fin 2, (iteratedDeriv l.val (D i).L s) ^ e j i l
  have hF (s) : F s = 1 := by
    simp [F, D, e, Fin.sum_univ_two, Fin.prod_univ_two, unitData, iteratedDeriv_one]
  have hzero (S : Set ℂ) : countZeros F S = 0 := by simp [countZeros, hF]
  obtain ⟨A, B, H, C, _, _, hH, _, _, hbound, _⟩ :=
    h 2 2 1 D (fun _ ↦ 1) e 0 hD (fun _ ↦ one_ne_zero)
      (show 0 < rank 0 by rwa [hr0]) hr unitCoeffs 1 le_rfl (by simp [unitCoeffs])
      (fun n hn hlt ↦ (not_lt_of_ge hn hlt).elim)
      (show ∀ s : ℂ, 1 < s.re → LSeriesSummable unitCoeffs s ∧ F s = LSeries unitCoeffs s by
        intro s _
        exact ⟨(unitSeries s).1, (hF s).trans (unitSeries s).2.symm⟩)
  let α : ℝ := rank 0 / (2 * Real.pi)
  let β : ℝ := ((∑ i, logConductor (D i) * (∑ l, (e 0 i l : ℝ))) -
    rank 0 * Real.log (2 * Real.pi * Real.exp 1) - Real.log ((1 : ℕ) : ℝ)) / (2 * Real.pi)
  have hα : 0 < α := div_pos (hr0.symm ▸ hdeg) (by positivity)
  -- For large T the main term is at least (α/2) T log T.
  let T : ℝ := max (max H (Real.exp (max 1 (-2 * β / α)))) (2 * C / α + 1)
  have hHT : H ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hpT : 0 < T := by linarith
  have hlog : max 1 (-2 * β / α) ≤ Real.log T := by
    rw [← Real.log_exp (max 1 (-2 * β / α))]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans (le_max_left _ _))
  have hlogT : 0 < Real.log T := by
    linarith [(le_max_left 1 (-2 * β / α)).trans hlog]
  have hcoef : -(α * Real.log T) / 2 ≤ β := by
    have := (div_le_iff₀ hα).mp ((le_max_right 1 (-2 * β / α)).trans hlog)
    linarith
  have hcount := hbound T hHT
  change |(countZeros F {z | A < z.re ∧ z.re < B ∧ H < z.im ∧ z.im < T} : ℝ) -
    (α * T * Real.log T + β * T)| ≤ _ at hcount
  simp only [hzero, Nat.cast_zero, zero_sub, abs_neg] at hcount
  have hmain := (le_abs_self _).trans hcount
  have hTbound : α * T / 2 ≤ C := by
    apply le_of_mul_le_mul_right ?_ hlogT
    have := mul_le_mul_of_nonneg_right hcoef hpT.le
    linarith
  have hbig := mul_le_mul_of_nonneg_left (le_max_right (max H (Real.exp (max 1 (-2 * β / α))))
    (2 * C / α + 1)) hα.le
  change α * (2 * C / α + 1) ≤ α * T at hbig
  have halg : α * (2 * C / α + 1) = 2 * C + α := by field_simp
  rw [halg] at hbig
  linarith

end OMA.P_mo_506508

open OMA.P_mo_506508 OMA.S_mo_506508 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506508.main) := by
  intro h
  apply no_positive_count h zetaData (zetaData_selberg zeta_growth)
  change 0 < 2 * ∑ _ : Fin 1, (1 / 2 : ℝ)
  norm_num [Fin.sum_univ_one]
