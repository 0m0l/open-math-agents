import OMAStatements.S_mo_161533
import Mathlib

open Filter OMA.S_mo_161533

private lemma hasDerivAt_inv_sqrt_comp {g : ℝ → ℝ} {g' r : ℝ} (hg : HasDerivAt g g' r)
    (hpos : 0 < g r) :
    HasDerivAt (fun s => 1 / (Real.pi * Real.sqrt (g s)))
      (-(g') / (2 * Real.pi * (g r) ^ ((3 : ℝ) / 2))) r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpow : (fun s => 1 / (Real.pi * Real.sqrt (g s))) =ᶠ[nhds r]
      fun s => Real.pi⁻¹ * (g s) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [hg.continuousAt.eventually (Ioi_mem_nhds hpos)] with s hs
    have hsp : 0 < g s := Set.mem_Ioi.mp hs
    rw [Real.sqrt_eq_rpow, one_div, mul_inv, ← Real.rpow_neg hsp.le]
  have hd : HasDerivAt (fun s => Real.pi⁻¹ * (g s) ^ (-(1 / 2 : ℝ)))
      (Real.pi⁻¹ * ((-(1 / 2 : ℝ)) * (g r) ^ (-(1 / 2 : ℝ) - 1) * g')) r :=
    ((hg.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).congr_deriv (by ring)).const_mul Real.pi⁻¹
  refine (hd.congr_of_eventuallyEq hpow).congr_deriv ?_
  have hneg : (g r) ^ (-(1 / 2 : ℝ) - 1) = ((g r) ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [show (-(1 / 2 : ℝ) - 1) = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg hpos.le]
  rw [hneg]; field_simp [hpi.ne', (Real.rpow_pos_of_pos hpos _).ne']

private lemma hasDerivAt_deriv_quad (a b c r : ℝ) (hpos : 0 < a * r ^ 2 + b) :
    HasDerivAt (fun s => 1 / (Real.pi * Real.sqrt (a * s ^ 2 + b)))
      (-(a * r) / (Real.pi * (a * r ^ 2 + b) ^ ((3 : ℝ) / 2))) r ∧
    deriv (deriv (fun s => 1 / (Real.pi * Real.sqrt (a * s ^ 2 + b)))) r =
      (2 * a ^ 2 * r ^ 2 - a * b) / (Real.pi * (a * r ^ 2 + b) ^ ((5 : ℝ) / 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd1_at : ∀ s : ℝ, 0 < a * s ^ 2 + b →
      HasDerivAt (fun z => 1 / (Real.pi * Real.sqrt (a * z ^ 2 + b)))
        (-(a * s) / (Real.pi * (a * s ^ 2 + b) ^ ((3 : ℝ) / 2))) s := fun s hs => by
    have hq : HasDerivAt (fun z : ℝ => a * z ^ 2 + b) (2 * a * s) s :=
      (((hasDerivAt_pow 2 s).const_mul a).add_const b).congr_deriv (by ring)
    exact (hasDerivAt_inv_sqrt_comp hq hs).congr_deriv (by ring)
  refine ⟨hd1_at r hpos, ?_⟩
  have hcont : Continuous (fun s : ℝ => a * s ^ 2 + b) :=
    (continuous_const.mul (continuous_pow 2)).add continuous_const
  have hev : deriv (fun z => 1 / (Real.pi * Real.sqrt (a * z ^ 2 + b))) =ᶠ[nhds r]
      fun s => -(a * s) / (Real.pi * (a * s ^ 2 + b) ^ ((3 : ℝ) / 2)) := by
    filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds hpos)] with s hs
    exact (hd1_at s (Set.mem_Ioi.mp hs)).deriv
  have hnum : HasDerivAt (fun s : ℝ => -(a * s)) (-a) r :=
    (((hasDerivAt_id' r).const_mul a).neg).congr_deriv (by ring)
  have hq : HasDerivAt (fun s : ℝ => a * s ^ 2 + b) (2 * a * r) r :=
    (((hasDerivAt_pow 2 r).const_mul a).add_const b).congr_deriv (by ring)
  have hden : HasDerivAt (fun s : ℝ => Real.pi * (a * s ^ 2 + b) ^ ((3 : ℝ) / 2))
      (Real.pi * ((3 : ℝ) / 2 * (a * r ^ 2 + b) ^ ((1 : ℝ) / 2) * (2 * a * r))) r :=
    ((hq.rpow_const (p := (3 : ℝ) / 2) (Or.inl hpos.ne')).congr_deriv (by
      rw [show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num]; ring)).const_mul Real.pi
  have hd2 := (hnum.div hden (mul_ne_zero hpi.ne' (Real.rpow_pos_of_pos hpos _).ne')).congr_of_eventuallyEq hev
  rw [hd2.deriv]
  set Q := a * r ^ 2 + b
  have hQ_pos : 0 < Q := hpos
  have hQ3 : Q ^ ((3 : ℝ) / 2) = Q * Q ^ ((1 : ℝ) / 2) := by
    conv_rhs => arg 1; rw [← Real.rpow_one Q]
    rw [← Real.rpow_add hQ_pos]; congr 1; norm_num
  have hQ5 : Q ^ ((5 : ℝ) / 2) = Q ^ 2 * Q ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast Q 2, ← Real.rpow_add hQ_pos]; congr 1; norm_num
  have hQhalf : 0 < Q ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hQ_pos _
  have hQ6 : (Q ^ ((3 : ℝ) / 2)) ^ 2 = Q ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hQ_pos.le,
      show (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hQhalf_sq : (Q ^ ((1 : ℝ) / 2)) ^ 2 = Q := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hQ_pos.le]; norm_num
  rw [mul_pow, hQ6, hQ3, hQ5]
  field_simp [hpi.ne', hQ_pos.ne', hQhalf.ne']; rw [hQhalf_sq]; dsimp only [Q]; ring

theorem OMA.solution : type_of% @OMA.S_mo_161533.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Exact 2D wave equation u_tt = (1/2) (u_xx + u_yy) and homogeneity
    intro x y t lam hlt
    dsimp only
    set Q := t ^ 2 - 2 * x ^ 2 - 2 * y ^ 2
    have hQ : 0 < Q := by dsimp only [Q]; linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpos : 0 < aztecU x y t := by
      unfold aztecU; exact div_pos one_pos (mul_pos hpi (Real.sqrt_pos.mpr hQ))
    have ht_fn : (fun s => aztecU x y s) =
        fun s => 1 / (Real.pi * Real.sqrt (1 * s ^ 2 + (-2 * x ^ 2 - 2 * y ^ 2))) := by
      ext s; unfold aztecU; congr 3; ring
    have hx_fn : (fun u => aztecU u y t) =
        fun u => 1 / (Real.pi * Real.sqrt ((-2) * u ^ 2 + (t ^ 2 - 2 * y ^ 2))) := by
      ext u; unfold aztecU; congr 3; ring
    have hy_fn : (fun v => aztecU x v t) =
        fun v => 1 / (Real.pi * Real.sqrt ((-2) * v ^ 2 + (t ^ 2 - 2 * x ^ 2))) := by
      ext v; unfold aztecU; congr 3; ring
    have hqt := hasDerivAt_deriv_quad 1 (-2 * x ^ 2 - 2 * y ^ 2) 0 t (by linarith)
    have hqx := hasDerivAt_deriv_quad (-2) (t ^ 2 - 2 * y ^ 2) 0 x (by linarith)
    have hqy := hasDerivAt_deriv_quad (-2) (t ^ 2 - 2 * x ^ 2) 0 y (by linarith)
    have hdt : deriv (fun s => aztecU x y s) t = -t / (Real.pi * Q ^ ((3 : ℝ) / 2)) := by
      rw [ht_fn, hqt.1.deriv]; congr 1
      · ring
      · congr 2; dsimp only [Q]; ring
    have hdtt : deriv (deriv (fun s => aztecU x y s)) t =
        (2 * t ^ 2 + 2 * x ^ 2 + 2 * y ^ 2) / (Real.pi * Q ^ ((5 : ℝ) / 2)) := by
      rw [ht_fn, hqt.2]; congr 1
      · ring
      · congr 2; dsimp only [Q]; ring
    have hdxx : deriv (deriv (fun u => aztecU u y t)) x =
        (2 * t ^ 2 + 8 * x ^ 2 - 4 * y ^ 2) / (Real.pi * Q ^ ((5 : ℝ) / 2)) := by
      rw [hx_fn, hqx.2]; congr 1
      · ring
      · congr 2; dsimp only [Q]; ring
    have hdyy : deriv (deriv (fun v => aztecU x v t)) y =
        (2 * t ^ 2 - 4 * x ^ 2 + 8 * y ^ 2) / (Real.pi * Q ^ ((5 : ℝ) / 2)) := by
      rw [hy_fn, hqy.2]; congr 1
      · ring
      · congr 2; dsimp only [Q]; ring
    have hwave : deriv (deriv (fun s => aztecU x y s)) t =
        (1 / 2 : ℝ) * (deriv (deriv (fun u => aztecU u y t)) x +
          deriv (deriv (fun v => aztecU x v t)) y) := by
      rw [hdtt, hdxx, hdyy]; ring
    have hhom : 0 < lam → aztecU (lam * x) (lam * y) (lam * t) = lam⁻¹ * aztecU x y t := fun hlam => by
      unfold aztecU
      have hsq : (lam * t) ^ 2 - 2 * (lam * x) ^ 2 - 2 * (lam * y) ^ 2 = lam ^ 2 * Q := by
        dsimp only [Q]; ring
      rw [hsq, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
      have hQ_ne : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
      field_simp [hpi.ne', hlam.ne', hQ_ne]
      exact (div_self hQ_ne).symm
    exact ⟨hpos, hdt, hdtt, hdxx, hdyy, hwave, hhom⟩
  · -- (2) Explicit refutation of heat-equation typo u_t = (1/2)(u_xx + u_yy) at (0, 0, 1)
    have hlt0 : 2 * (0 : ℝ) ^ 2 + 2 * (0 : ℝ) ^ 2 < (1 : ℝ) ^ 2 := by norm_num
    have hqt := hasDerivAt_deriv_quad 1 (-2 * (0 : ℝ) ^ 2 - 2 * (0 : ℝ) ^ 2) 0 1 (by norm_num)
    have hqx := hasDerivAt_deriv_quad (-2) ((1 : ℝ) ^ 2 - 2 * (0 : ℝ) ^ 2) 0 0 (by norm_num)
    have hqy := hasDerivAt_deriv_quad (-2) ((1 : ℝ) ^ 2 - 2 * (0 : ℝ) ^ 2) 0 0 (by norm_num)
    have ht_fn : (fun s => aztecU 0 0 s) =
        fun s => 1 / (Real.pi * Real.sqrt (1 * s ^ 2 + (-2 * (0 : ℝ) ^ 2 - 2 * (0 : ℝ) ^ 2))) := by
      ext s; unfold aztecU; congr 3; ring
    have hx_fn : (fun u => aztecU u 0 1) =
        fun u => 1 / (Real.pi * Real.sqrt ((-2) * u ^ 2 + ((1 : ℝ) ^ 2 - 2 * (0 : ℝ) ^ 2))) := by
      ext u; unfold aztecU; congr 3; ring
    have hy_fn : (fun v => aztecU 0 v 1) =
        fun v => 1 / (Real.pi * Real.sqrt ((-2) * v ^ 2 + ((1 : ℝ) ^ 2 - 2 * (0 : ℝ) ^ 2))) := by
      ext v; unfold aztecU; congr 3; ring
    have hdt0 : deriv (fun s => aztecU 0 0 s) 1 = -1 / Real.pi := by
      rw [ht_fn, hqt.1.deriv]; norm_num
    have hdxx0 : deriv (deriv (fun u => aztecU u 0 1)) 0 = 2 / Real.pi := by
      rw [hx_fn, hqx.2]; norm_num
    have hdyy0 : deriv (deriv (fun v => aztecU 0 v 1)) 0 = 2 / Real.pi := by
      rw [hy_fn, hqy.2]; norm_num
    have hrhs0 : (1 / 2 : ℝ) * (deriv (deriv (fun u => aztecU u 0 1)) 0 +
        deriv (deriv (fun v => aztecU 0 v 1)) 0) = 2 / Real.pi := by
      rw [hdxx0, hdyy0]; ring
    refine ⟨hdt0, hrhs0, ?_⟩
    rw [hdt0, hrhs0]
    intro h
    have : (-1 : ℝ) = 2 := by
      have := congrArg (· * Real.pi) h
      field_simp [Real.pi_pos.ne'] at this; linarith
    norm_num at this
  · -- (3) Exact rescaling identity for Hbar(x, y, t) = t * H(x / t, y / t)
    intro H x y t ht hlt
    dsimp only
    have hscale_d2 : ∀ (g : ℝ → ℝ) (z : ℝ),
        deriv (deriv (fun w => t * g (w / t))) z = t⁻¹ * deriv (deriv g) (z / t) := fun g z => by
      have hd1 : deriv (fun w => t * g (w / t)) = fun w => deriv g (w / t) := by
        ext w
        have heq : (fun u : ℝ => g (u / t)) = fun u => g (t⁻¹ * u) := by
          ext u; simp [div_eq_inv_mul]
        rw [deriv_const_mul_field t, heq,
          deriv_comp_mul_left t⁻¹ g w, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul,
          div_eq_inv_mul]
      rw [hd1]
      have heq2 : (fun w : ℝ => deriv g (w / t)) = fun w => deriv g (t⁻¹ * w) := by
        ext w; simp [div_eq_inv_mul]
      rw [heq2, deriv_comp_mul_left t⁻¹ (deriv g) z, smul_eq_mul, div_eq_inv_mul]
    have hresc : deriv (deriv (fun v => t * H (x / t) (v / t))) y -
        deriv (deriv (fun u => t * H (u / t) (y / t))) x =
        t⁻¹ * (deriv (deriv (fun v => H (x / t) v)) (y / t) -
          deriv (deriv (fun u => H u (y / t))) (x / t)) := by
      rw [hscale_d2 (fun v => H (x / t) v) y, hscale_d2 (fun u => H u (y / t)) x]; ring
    refine ⟨hresc, fun hcep => ?_⟩
    rw [hresc, hcep]
    have hsq : t ^ 2 - 2 * x ^ 2 - 2 * y ^ 2 =
        t ^ 2 * (1 - 2 * (x / t) ^ 2 - 2 * (y / t) ^ 2) := by
      field_simp [ht.ne']
    have hrad : 0 < 1 - 2 * (x / t) ^ 2 - 2 * (y / t) ^ 2 := by
      have hQ : 0 < t ^ 2 - 2 * x ^ 2 - 2 * y ^ 2 := by linarith
      rw [hsq] at hQ
      nlinarith [sq_pos_of_pos ht]
    unfold aztecU
    rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    field_simp [ht.ne', Real.pi_pos.ne', (Real.sqrt_pos.mpr hrad).ne']
