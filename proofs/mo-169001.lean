import OMAStatements.S_mo_169001
import Mathlib

open MeasureTheory
open scoped Topology Pointwise

private lemma hasDerivAt_re_pow_x (k : ℕ) (x y : ℝ) :
    HasDerivAt (fun s : ℝ => (((s : ℂ) + (y : ℂ) * Complex.I) ^ k).re)
      (((k : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k - 1)).re) x := by
  have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I) (1 : ℂ) x := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
    simpa using h1.add_const ((y : ℂ) * Complex.I)
  have hpow : HasDerivAt (fun s : ℝ => ((s : ℂ) + (y : ℂ) * Complex.I) ^ k)
      ((k : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k - 1) * 1) x := by
    exact hlin.pow k
  have hre : HasDerivAt (fun s : ℝ => (((s : ℂ) + (y : ℂ) * Complex.I) ^ k).re)
      (((k : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k - 1) * 1).re) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hpow
  simpa using hre

private lemma hasDerivAt_re_pow_y (k : ℕ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (((x : ℂ) + (t : ℂ) * Complex.I) ^ k).re)
      (((k : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k - 1) * Complex.I).re) y := by
  have hlin : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) y := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.mul_const Complex.I).const_add (x : ℂ)
  have hpow : HasDerivAt (fun t : ℝ => ((x : ℂ) + (t : ℂ) * Complex.I) ^ k)
      ((k : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k - 1) * Complex.I) y :=
    hlin.pow k
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hpow

theorem OMA.solution : type_of% @OMA.S_mo_169001.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Trivial monotonicity for α ≤ 0.
    intro E alpha halpha hnn hmono a ha b hb hab
    have h1 : a ^ (-alpha) ≤ b ^ (-alpha) :=
      Real.rpow_le_rpow (Set.mem_Ioi.mp ha).le hab (by linarith)
    have h2 : E a ≤ E b := hmono ha hb hab
    have ha_nn : 0 ≤ a ^ (-alpha) := Real.rpow_nonneg (Set.mem_Ioi.mp ha).le _
    exact mul_le_mul h1 h2 (hnn a ha) (ha_nn.trans h1)
  · -- 2. Exact differential criterion for r^{-α} ∫_0^r g(s) ds.
    intro g alpha r hg hr
    have hF : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, g s) (g r) r :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 r)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    have hpow : HasDerivAt (fun t : ℝ => t ^ (-alpha)) (-alpha * r ^ (-alpha - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hprod' : HasDerivAt (fun t => t ^ (-alpha) * ∫ s in (0 : ℝ)..t, g s)
        (r ^ (-alpha - 1) * (r * g r - alpha * ∫ s in (0 : ℝ)..r, g s)) r := by
      have hp := hpow.mul hF
      have hsplit : r ^ (-alpha) = r ^ (-alpha - 1) * r := by
        rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
      refine hp.congr_deriv ?_
      rw [hsplit]; ring
    refine ⟨hprod', ?_⟩
    have hpos : 0 < r ^ (-alpha - 1) := Real.rpow_pos_of_pos hr _
    constructor
    · intro h
      have h' : 0 ≤ r * g r - alpha * ∫ s in (0 : ℝ)..r, g s :=
        nonneg_of_mul_nonneg_right h hpos
      linarith
    · intro h
      exact mul_nonneg hpos.le (by linarith)
  · -- 3. Symmetric/skew decomposition and Frobenius orthogonality.
    intro n M
    let e := (1 / 2 : ℝ) • (M + M.transpose)
    let w := (1 / 2 : ℝ) • (M - M.transpose)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; simp [add_comm]; ring
    · ext i j; simp; ring
    · ext i j; simp; ring
    · simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    · simp_rw [← Finset.sum_add_distrib]
      have hdiff : ∀ i j : Fin n, M i j ^ 2 - (e i j ^ 2 + w i j ^ 2) =
          (1 / 2 : ℝ) * (M i j ^ 2 - M j i ^ 2) := by
        intro i j; simp only [e, w, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.transpose_apply, smul_eq_mul]; ring
      have hzero : ∑ i : Fin n, ∑ j : Fin n, (M i j ^ 2 - (e i j ^ 2 + w i j ^ 2)) = 0 := by
        simp_rw [hdiff, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hswap : (∑ i : Fin n, ∑ j : Fin n, M j i ^ 2) = ∑ i : Fin n, ∑ j : Fin n, M i j ^ 2 :=
          Finset.sum_comm
        rw [hswap, sub_self, mul_zero]
      have hsplit : ∑ i : Fin n, ∑ j : Fin n, (M i j ^ 2 - (e i j ^ 2 + w i j ^ 2)) =
          (∑ i : Fin n, ∑ j : Fin n, M i j ^ 2) -
            ((∑ i : Fin n, ∑ j : Fin n, e i j ^ 2) + (∑ i : Fin n, ∑ j : Fin n, w i j ^ 2)) := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hsum_add : (∑ i : Fin n, ∑ j : Fin n, (e i j ^ 2 + w i j ^ 2)) =
          (∑ i : Fin n, ∑ j : Fin n, e i j ^ 2) + (∑ i : Fin n, ∑ j : Fin n, w i j ^ 2) := by
        simp_rw [Finset.sum_add_distrib]
      linarith
    · intro hskew
      ext i j
      have hji : M j i = -M i j := by
        have := congrArg (fun N => N i j) hskew
        simpa using this
      simp [hji]
  · -- 4. Coercive linear energy positivity on symmetric gradient.
    intro n A lam M hlam hcoerc hzero
    let e := (1 / 2 : ℝ) • (M + M.transpose)
    have he_sym : e.transpose = e := by ext i j; simp [e, add_comm]
    have hbd := hcoerc e he_sym
    have hsq_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, e i j ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    refine ⟨(mul_nonneg hlam.le hsq_nn).trans hbd, ?_⟩
    constructor
    · intro hz
      have hsum0 : ∑ i : Fin n, ∑ j : Fin n, e i j ^ 2 = 0 := by
        have hle : lam * ∑ i : Fin n, ∑ j : Fin n, e i j ^ 2 ≤ 0 := by linarith
        exact le_antisymm (nonpos_of_mul_nonpos_right hle hlam) hsq_nn
      ext i j
      have hi : ∑ j' : Fin n, e i j' ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _)).mp
          hsum0 i (Finset.mem_univ i)
      have hij : e i j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hij
    · intro he0
      change ∑ i : Fin n, ∑ j : Fin n, A e i j * e i j = 0
      have hAe : A e = 0 := hzero e he0
      simp [hAe]
  · -- 5. Constant-density ball scaling.
    intro n c alpha r hr
    have hscale : ∀ t : ℝ, 0 < t →
        (∫ _x in Metric.ball (0 : Fin n → ℝ) t, c) =
          t ^ n * ∫ _y in Metric.ball (0 : Fin n → ℝ) 1, c := by
      intro t ht
      rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      congr 1
      have hball : Metric.ball (0 : Fin n → ℝ) t = t • Metric.ball (0 : Fin n → ℝ) 1 := by
        ext x
        simp only [Metric.mem_ball, dist_zero_right]
        constructor
        · intro hx
          refine ⟨t⁻¹ • x, ?_, by simp [smul_smul, ht.ne']⟩
          simp only [Metric.mem_ball, dist_zero_right]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
          exact (inv_mul_lt_iff₀ ht).mpr (by linarith)
        · rintro ⟨y, hy, rfl⟩
          simp only [Metric.mem_ball, dist_zero_right] at hy
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
          exact mul_lt_of_lt_one_right ht hy
      rw [hball, Measure.real, Measure.real, Measure.addHaar_smul volume t (Metric.ball (0 : Fin n → ℝ) 1)]
      simp only [Module.finrank_fin_fun, abs_of_pos (pow_pos ht n)]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le n)]
    have hvol_pos : 0 < volume.real (Metric.ball (0 : Fin n → ℝ) 1) := by
      rw [Measure.real]
      have hpos : 0 < volume (Metric.ball (0 : Fin n → ℝ) 1) :=
        Metric.measure_ball_pos volume 0 one_pos
      have hlt : volume (Metric.ball (0 : Fin n → ℝ) 1) < ⊤ :=
        measure_ball_lt_top
      exact ENNReal.toReal_pos hpos.ne' hlt.ne
    refine ⟨hscale r hr, ?_, ?_⟩
    · intro hc halpha a ha b hb hab
      dsimp only
      rw [hscale a ha, hscale b hb, ← mul_assoc, ← mul_assoc,
        ← Real.rpow_natCast a n, ← Real.rpow_natCast b n,
        ← Real.rpow_add ha, ← Real.rpow_add hb]
      have hI_nn : 0 ≤ ∫ _y in Metric.ball (0 : Fin n → ℝ) 1, c := by
        rw [setIntegral_const, smul_eq_mul]; exact mul_nonneg hvol_pos.le hc
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Set.mem_Ioi.mp ha).le hab (by linarith)) hI_nn
    · intro hn hc halpha a ha b hb hab
      dsimp only
      rw [hscale a ha, hscale b hb, ← mul_assoc, ← mul_assoc,
        ← Real.rpow_natCast a n, ← Real.rpow_natCast b n,
        ← Real.rpow_add ha, ← Real.rpow_add hb]
      have hI_pos : 0 < ∫ _y in Metric.ball (0 : Fin n → ℝ) 1, c := by
        rw [setIntegral_const, smul_eq_mul]; exact mul_pos hvol_pos hc
      have hlt : b ^ (-alpha + (n : ℝ)) < a ^ (-alpha + (n : ℝ)) :=
        Real.rpow_lt_rpow_of_neg ha hab (by linarith)
      exact mul_lt_mul_of_pos_right hlt hI_pos
  · -- 6. 1D harmonic function monotonicity.
    intro a b alpha r hr
    have hderiv_eq : deriv (fun t : ℝ => a * t + b) = fun _ => a := by
      ext x
      have h := (((hasDerivAt_id x).const_mul a).add_const b).congr_deriv (by ring)
      exact h.deriv
    have hval : ∀ t : ℝ, 0 < t →
        t ^ (-alpha) * (∫ x in (-t)..t, (deriv (fun s : ℝ => a * s + b) x) ^ 2) =
          2 * a ^ 2 * t ^ (1 - alpha) := by
      intro t ht
      rw [hderiv_eq, intervalIntegral.integral_const, smul_eq_mul]
      calc t ^ (-alpha) * ((t - -t) * a ^ 2)
          = 2 * a ^ 2 * (t ^ (-alpha) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * a ^ 2 * t ^ (1 - alpha) := by rw [← Real.rpow_add ht]; congr 2; ring
    refine ⟨hval r hr, fun halpha s hs t ht hst => ?_⟩
    dsimp only
    rw [hval s hs, hval t ht]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Set.mem_Ioi.mp hs).le hst (by linarith)) (by positivity)
  · -- 7. 2D harmonic monomials Re((x+iy)^k) and exact polar Dirichlet monotonicity.
    intro k alpha r hk hr
    have hval : ∀ t : ℝ, 0 < t →
        t ^ (-alpha) * (∫ s in (0 : ℝ)..t, ∫ _θ in (0 : ℝ)..(2 * Real.pi),
          ((k : ℝ) ^ 2 * s ^ (2 * k - 2)) * s) =
          Real.pi * (k : ℝ) * t ^ (2 * (k : ℝ) - alpha) := by
      intro t ht
      have hinner : ∀ s : ℝ,
          (∫ _θ in (0 : ℝ)..(2 * Real.pi), ((k : ℝ) ^ 2 * s ^ (2 * k - 2)) * s) =
            2 * Real.pi * (k : ℝ) ^ 2 * s ^ (2 * k - 1) := by
        intro s
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hpow : s ^ (2 * k - 2) * s = s ^ (2 * k - 1) := by
          conv_rhs => rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, pow_succ]
        rw [mul_assoc ((k : ℝ) ^ 2), hpow]; ring
      simp_rw [hinner, intervalIntegral.integral_const_mul]
      rw [integral_pow]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hexp : 2 * k - 1 + 1 = 2 * k := by omega
      rw [hexp, zero_pow (by omega), sub_zero]
      have ht_pow : t ^ (-alpha) * t ^ (2 * k) = t ^ (2 * (k : ℝ) - alpha) := by
        rw [← Real.rpow_natCast t (2 * k), ← Real.rpow_add ht]
        congr 1; push_cast; ring
      have hden_eq : ((2 * k - 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
      rw [hden_eq]
      calc t ^ (-alpha) * (2 * Real.pi * (k : ℝ) ^ 2 * (t ^ (2 * k) / (2 * (k : ℝ))))
          = Real.pi * (k : ℝ) * (t ^ (-alpha) * t ^ (2 * k)) := by
              field_simp [hk_pos.ne']
        _ = Real.pi * (k : ℝ) * t ^ (2 * (k : ℝ) - alpha) := by rw [ht_pow]
    refine ⟨?_, hval r hr, fun halpha s hs t ht hst => ?_⟩
    · intro x y
      have hdx_eq : deriv (fun s : ℝ => (((s : ℂ) + (y : ℂ) * Complex.I) ^ k).re) =
          fun s : ℝ => (((k : ℂ) * ((s : ℂ) + (y : ℂ) * Complex.I) ^ (k - 1)).re) := by
        ext s; exact (hasDerivAt_re_pow_x k s y).deriv
      have hdy_eq : deriv (fun t : ℝ => (((x : ℂ) + (t : ℂ) * Complex.I) ^ k).re) =
          fun t : ℝ => (((k : ℂ) * ((x : ℂ) + (t : ℂ) * Complex.I) ^ (k - 1) * Complex.I).re) := by
        ext t; exact (hasDerivAt_re_pow_y k x t).deriv
      rw [hdx_eq, hdy_eq]
      have hlin_x : HasDerivAt (fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I) (1 : ℂ) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
      have hlin_y : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
      have hdxx : HasDerivAt (fun s : ℝ => (((k : ℂ) * ((s : ℂ) + (y : ℂ) * Complex.I) ^ (k - 1)).re))
          (((k : ℂ) * (((k - 1 : ℕ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k - 2) * 1)).re) x :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((hlin_x.pow (k - 1)).const_mul (k : ℂ))
      have hdyy : HasDerivAt
          (fun t : ℝ => (((k : ℂ) * ((x : ℂ) + (t : ℂ) * Complex.I) ^ (k - 1) * Complex.I).re))
          (((k : ℂ) * (((k - 1 : ℕ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k - 2) * Complex.I) * Complex.I).re) y :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (((hlin_y.pow (k - 1)).const_mul (k : ℂ)).mul_const Complex.I)
      rw [hdxx.deriv, hdyy.deriv, ← Complex.add_re]
      have hzero :
          (k : ℂ) * (((k - 1 : ℕ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k - 2) * 1) +
          (k : ℂ) * (((k - 1 : ℕ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k - 2) * Complex.I) * Complex.I = 0 := by
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (k : ℂ) * ((k - 1 : ℕ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (k - 2) * hI
      rw [hzero, Complex.zero_re]
    · dsimp only
      rw [hval s hs, hval t ht]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      exact mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow (Set.mem_Ioi.mp hs).le hst (by linarith)) (by positivity)
  · -- 8. Radial power Dirichlet energy scaling.
    intro n gamma alpha r hden hr
    have hval : ∀ t : ℝ, 0 < t →
        t ^ (-alpha) * (∫ s in (0 : ℝ)..t, gamma ^ 2 * s ^ (2 * gamma + (n : ℝ) - 3)) =
          (gamma ^ 2 / (2 * gamma + (n : ℝ) - 2)) * t ^ (2 * gamma + (n : ℝ) - 2 - alpha) := by
      intro t ht
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < 2 * gamma + (n : ℝ) - 3))]
      have h1 : 2 * gamma + (n : ℝ) - 3 + 1 = 2 * gamma + (n : ℝ) - 2 := by ring
      rw [h1, Real.zero_rpow hden.ne', sub_zero]
      have h2 : t ^ (-alpha) * t ^ (2 * gamma + (n : ℝ) - 2) =
          t ^ (2 * gamma + (n : ℝ) - 2 - alpha) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      calc t ^ (-alpha) * (gamma ^ 2 * (t ^ (2 * gamma + (n : ℝ) - 2) / (2 * gamma + (n : ℝ) - 2)))
          = (gamma ^ 2 / (2 * gamma + (n : ℝ) - 2)) * (t ^ (-alpha) * t ^ (2 * gamma + (n : ℝ) - 2)) := by ring
        _ = _ := by rw [h2]
    refine ⟨hval r hr, fun hgam => ?_⟩
    have hc_pos : 0 < gamma ^ 2 / (2 * gamma + (n : ℝ) - 2) := by positivity
    constructor
    · intro hmono
      by_contra hgt
      push Not at hgt
      have h12 := hmono (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
        (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2)) (by norm_num : (1 : ℝ) ≤ 2)
      dsimp only at h12
      rw [hval 1 one_pos, hval 2 (by norm_num), Real.one_rpow, mul_one] at h12
      have hlt : (2 : ℝ) ^ (2 * gamma + (n : ℝ) - 2 - alpha) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      nlinarith
    · intro hle s hs t ht hst
      dsimp only
      rw [hval s hs, hval t ht]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Set.mem_Ioi.mp hs).le hst (by linarith)) hc_pos.le
