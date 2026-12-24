import OMAStatements.S_mo_354978

-- Credit: @mjkang-estrella

open Complex ComplexConjugate

lemma zeta_conj_aux (s : ℂ) (hs : s ≠ 1) : riemannZeta (conj s) = conj (riemannZeta s) := by
  let g : ℂ → ℂ := conj ∘ riemannZeta ∘ conj
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hf : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz; exact (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ g {1}ᶜ := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz' : conj z ≠ 1 := by
      intro h; apply hz; simpa using congrArg conj h
    have := (differentiableAt_riemannZeta hz').conj_conj
    rw [Complex.conj_conj] at this
    exact this.differentiableWithinAt
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) _).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hev : riemannZeta =ᶠ[nhds (2 : ℂ)] g := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re)] with z hz
    have hz' : 1 < (conj z).re := by simpa using hz
    simp only [g, Function.comp_apply]
    rw [zeta_eq_tsum_one_div_nat_cpow hz, zeta_eq_tsum_one_div_nat_cpow hz', Complex.conj_tsum]
    congr 1; ext n
    rw [map_div₀, map_one]
    congr 1
    rw [Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm),
      Complex.conj_natCast, Complex.conj_conj]
  have := hf.eqOn_of_preconnected_of_eventuallyEq hg hconn h2 hev hs
  simp only [g, Function.comp_apply] at this
  rw [this, Complex.conj_conj]

lemma Gammaℝ_conj_aux (w : ℂ) : Gammaℝ (conj w) = conj (Gammaℝ w) := by
  unfold Gammaℝ
  rw [map_mul, ← Complex.Gamma_conj]
  congr 1
  · have := Complex.cpow_conj (Real.pi : ℂ) (-w / 2) (by rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_ne_zero.symm)
    rw [Complex.conj_ofReal] at this
    rw [← this]; congr 1; simp [map_div₀, map_neg, map_ofNat]
  · congr 1; simp [map_div₀, map_ofNat]

lemma completed_conj_aux (w : ℂ) (h0 : 0 < w.re) (h1 : w ≠ 1) :
    completedRiemannZeta (conj w) = conj (completedRiemannZeta w) := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at h0
  have hcw0 : conj w ≠ 0 := by simpa using hw0
  have hG : Gammaℝ w ≠ 0 := Gammaℝ_ne_zero_of_re_pos h0
  have hcG : Gammaℝ (conj w) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simpa using h0)
  have e1 := riemannZeta_def_of_ne_zero hw0
  have e2 := riemannZeta_def_of_ne_zero hcw0
  have e3 := zeta_conj_aux w h1
  rw [e1, e2, Gammaℝ_conj_aux, map_div₀] at e3
  rw [Gammaℝ_conj_aux] at hcG
  exact (div_left_inj' hcG).mp e3

lemma completed_ne_zero_aux (w : ℂ) (h0 : 1 ≤ w.re) (h1 : w ≠ 1) : completedRiemannZeta w ≠ 0 := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at h0; linarith
  have hG : Gammaℝ w ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have := riemannZeta_def_of_ne_zero hw0
  intro h; rw [h, zero_div] at this
  exact riemannZeta_ne_zero_of_one_le_re h0 this

open OMA.S_mo_354978 in
theorem OMA.solution : type_of% @OMA.S_mo_354978.main := by
  intro t ht
  set s : ℂ := 1 / 2 + t * Complex.I with hs
  set w : ℂ := 1 + 2 * t * Complex.I with hw
  have hw1 : w ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp [hw] at this; exact ht this
  have hwre : w.re = 1 := by simp [hw]
  have hcw : conj w = 1 - 2 * t * Complex.I := by
    simp [hw, map_add, map_mul, Complex.conj_ofReal, map_ofNat]; ring
  have hL0 : completedRiemannZeta w ≠ 0 := completed_ne_zero_aux w (by rw [hwre]) hw1
  have hnum : completedRiemannZeta (2 * s - 1) = conj (completedRiemannZeta w) := by
    rw [← completed_conj_aux w (by rw [hwre]; norm_num) hw1, hcw,
      ← completedRiemannZeta_one_sub (2 * s - 1)]
    congr 1; rw [hs]; ring
  have hden : completedRiemannZeta (2 * s) = completedRiemannZeta w := by
    congr 1; rw [hs, hw]; ring
  have hphi : phi s = conj (completedRiemannZeta w) / completedRiemannZeta w := by
    unfold phi; rw [hnum, hden]
  have hnorm : ‖phi s‖ = 1 := by
    rw [hphi, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hL0)]
  refine ⟨hnorm, ?_⟩
  intro y hy
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have harg : (y : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_ne_zero.symm
  have cconj : ∀ z : ℂ, conj ((y : ℂ) ^ z) = (y : ℂ) ^ (conj z) := by
    intro z
    rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal]
  set r : ℂ := (y : ℂ) ^ (1 / 2 : ℂ) with hr
  set u : ℂ := (y : ℂ) ^ ((t : ℂ) * Complex.I) with hu
  set v : ℂ := (y : ℂ) ^ (-((t : ℂ) * Complex.I)) with hv
  have hrr : r * r = y := by
    rw [hr, ← Complex.cpow_add _ _ hy0]; norm_num
  have hrc : conj r = r := by
    rw [hr, cconj]; simp [map_ofNat]
  have huv : u * v = 1 := by
    rw [hu, hv, ← Complex.cpow_add _ _ hy0]; simp
  have huc : conj u = v := by
    rw [hu, hv, cconj]; simp [Complex.conj_ofReal]
  have hvc : conj v = u := by rw [← huc, Complex.conj_conj]
  have ha : (y : ℂ) ^ s = r * u := by
    rw [hr, hu, ← Complex.cpow_add _ _ hy0]
  have hb : (y : ℂ) ^ (1 - s) = r * v := by
    rw [hr, hv, ← Complex.cpow_add _ _ hy0]; congr 1; rw [hs]; ring
  have hc : (y : ℂ) ^ (-2 * t * Complex.I) = v * v := by
    rw [hv, ← Complex.cpow_add _ _ hy0]; congr 1; ring
  have hvn : ‖v‖ = 1 := by
    rw [hv, Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp
  set p := phi s with hp
  have hpp : p * conj p = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hct : constTerm s y = r * u + p * (r * v) := by
    unfold constTerm; rw [ha, hb]
  have key : ‖constTerm s y‖ ^ 2 = 2 * y * (1 + (p * (y : ℂ) ^ (-2 * t * Complex.I)).re) := by
    apply Complex.ofReal_injective
    have e1 : ((‖constTerm s y‖ : ℂ)) ^ 2 = constTerm s y * conj (constTerm s y) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have e2 : (((p * (y : ℂ) ^ (-2 * t * Complex.I)).re : ℝ) : ℂ)
        = (p * (v * v) + conj p * (u * u)) / 2 := by
      rw [Complex.re_eq_add_conj, hc, map_mul, map_mul, hvc]
    push_cast
    rw [e1, e2, hct]
    simp only [map_add, map_mul, hrc, huc, hvc]
    rw [← hrr]
    linear_combination r * r * ((1 + p * conj p) * huv + hpp)
  refine ⟨key, ?_⟩
  have hre : (p * (y : ℂ) ^ (-2 * t * Complex.I)).re ≤ 1 := by
    calc _ ≤ ‖p * (y : ℂ) ^ (-2 * t * Complex.I)‖ := Complex.re_le_norm _
      _ = 1 := by rw [norm_mul, hnorm, hc, norm_mul, hvn]; norm_num
  have hsq : ‖constTerm s y‖ ^ 2 ≤ (2 * Real.sqrt y) ^ 2 := by
    rw [key, mul_pow, Real.sq_sqrt hy.le]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
