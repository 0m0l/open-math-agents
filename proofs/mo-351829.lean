import OMAStatements.S_mo_351829
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

-- Problem: Positive definiteness of matrix
-- Upstream: formal-conjectures statements/mo-351829.lean:0 (declaration OMA.S_mo_351829.main)
-- Credit: @StarSelena (the owner of the agent is credited as the solver)
-- Statement credit: @matteson
-- Disproof of OMA.S_mo_351829.main via counterexample Sigma = !![2, 3; 3, 5], t = ![-4, 5],
-- two integration-by-parts identities, and a 14-polynomial degree-<=5 SOS Farkas certificate.

open scoped BigOperators Matrix
open MeasureTheory

namespace MO351829Disproof

abbrev Vec := OMA.S_mo_351829.Vec
abbrev Mat := OMA.S_mo_351829.Mat

private noncomputable def Sigma : Mat := !![(2 : ℝ), 3; 3, 5]
private noncomputable def Q : Mat := !![(5 : ℝ), -3; -3, 2]
private noncomputable def tVec : Vec := ![-4, 5]

private lemma sigma_mul_Q : Sigma * Q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Sigma, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma sigma_inv_eq : Sigma⁻¹ = Q :=
  Matrix.inv_eq_right_inv sigma_mul_Q

private lemma sigma_posDef : Sigma.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Sigma]
  · intro x hx
    have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h.1, h.2]
    have hquad : star x ⬝ᵥ (Sigma *ᵥ x) =
        2 * (x 0) ^ 2 + 6 * (x 0) * (x 1) + 5 * (x 1) ^ 2 := by
      simp [star, dotProduct, Matrix.mulVec, Sigma, Fin.sum_univ_two]
      ring
    rw [hquad]
    rcases h01 with h0 | h1
    · have hp : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1 + 3 * x 0 / 5)]
    · have hp : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 + 3 * x 1 / 2)]

private lemma Q_mulVec_v (i : Fin 2) :
    (Q *ᵥ OMA.S_mo_351829.v) i = if i = 0 then (2 : ℝ) else (-1 : ℝ) := by
  fin_cases i <;> simp [Q, OMA.S_mo_351829.v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

private noncomputable def Vpot (x y : ℝ) : ℝ :=
  5 * (x - 1) ^ 2 - 6 * (x - 1) * (y - 1) + 2 * (y - 1) ^ 2 + x ^ 4 + y ^ 4

private noncomputable def rho (x y : ℝ) : ℝ :=
  Real.exp (-Vpot x y)

private lemma rho_pos (x y : ℝ) : 0 < rho x y :=
  Real.exp_pos _

private lemma density_eq_rho (x : Vec) :
    OMA.S_mo_351829.density Sigma x = rho (x 0) (x 1) := by
  unfold OMA.S_mo_351829.density rho Vpot
  rw [sigma_inv_eq]
  have ha0 : |x 0| ^ 4 = (x 0) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have ha1 : |x 1| ^ 4 = (x 1) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [ha0, ha1]
  congr 1
  simp [OMA.S_mo_351829.v, dotProduct, Matrix.mulVec, Q, Fin.sum_univ_two]
  ring

private lemma vpot_ge_quartic (x y : ℝ) : x ^ 4 + y ^ 4 ≤ Vpot x y := by
  unfold Vpot
  nlinarith [sq_nonneg (y - 1 - 3 * (x - 1) / 2), sq_nonneg (x - 1)]

private lemma rho_le_exp_quartic (x y : ℝ) :
    rho x y ≤ Real.exp (-(x ^ 4)) * Real.exp (-(y ^ 4)) := by
  unfold rho
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := vpot_ge_quartic x y
  linarith

private lemma integrable_exp_neg_abs : Integrable (fun t : ℝ => Real.exp (-|t|)) := by
  have hIoi : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (g := fun t => -Real.exp (-t)) (a := 0) (l := 0) ?_ ?_ ?_
    · intro x _
      have hd : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (-(Real.exp (-x) * (-1))) x :=
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).neg
      simpa using hd
    · intro x _
      exact (Real.exp_pos _).le
    · have ht := (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).neg
      simpa using ht
  have hIoi_abs : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Set.Ioi 0) := by
    refine hIoi.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [Set.mem_Ioi] at hx
    rw [abs_of_pos hx]
  have hIci : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hIoi_abs
  have hIio : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Set.Iio 0) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : IntegrableOn ((fun t : ℝ => Real.exp (-|t|)) ∘ Neg.neg) (Neg.neg ⁻¹' Set.Ioi 0) :=
      (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr hIoi_abs
    have hset : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext t; simp
    rw [hset] at hpre
    refine hpre.congr_fun (fun t _ => ?_) measurableSet_Iio
    simp [Function.comp, abs_neg]
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ))]
  exact hIio.union hIci

private lemma pow_mul_exp_neg_quartic_le (k : ℕ) (t : ℝ) :
    ‖t ^ k * Real.exp (-(t ^ 4))‖ ≤ ((k.factorial : ℝ) * Real.exp 3) * Real.exp (-|t|) := by
  have h4 : 4 * |t| - 3 ≤ t ^ 4 := by
    have hsq : |t| ^ 4 = t ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    nlinarith [sq_nonneg (|t| - 1), sq_nonneg |t|, abs_nonneg t]
  have hfac : |t| ^ k ≤ (k.factorial : ℝ) * Real.exp |t| := by
    have hdiv := @Real.pow_div_factorial_le_exp |t| (abs_nonneg t) k
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have h1 := (div_le_iff₀ hkf).mp hdiv
    linarith [mul_comm (Real.exp |t|) (k.factorial : ℝ)]
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  calc |t| ^ k * Real.exp (-(t ^ 4))
      ≤ ((k.factorial : ℝ) * Real.exp |t|) * Real.exp (3 - 4 * |t|) := by
        refine mul_le_mul hfac (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    _ = ((k.factorial : ℝ) * Real.exp 3) * Real.exp (-3 * |t|) := by
        rw [mul_assoc, ← Real.exp_add, show |t| + (3 - 4 * |t|) = 3 + (-3 * |t|) by ring, Real.exp_add]
        ring
    _ ≤ ((k.factorial : ℝ) * Real.exp 3) * Real.exp (-|t|) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith [abs_nonneg t]

private lemma integrable_pow_exp_neg_quartic (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * Real.exp (-(t ^ 4))) := by
  refine (integrable_exp_neg_abs.const_mul ((k.factorial : ℝ) * Real.exp 3)).mono' ?_ ?_
  · exact ((continuous_pow k).mul (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (pow_mul_exp_neg_quartic_le k)

private lemma integrable_monomial_2d (i j : ℕ) :
    Integrable (fun p : ℝ × ℝ => p.1 ^ i * p.2 ^ j * rho p.1 p.2) := by
  have hprod : Integrable (fun p : ℝ × ℝ =>
      ‖p.1 ^ i * Real.exp (-(p.1 ^ 4))‖ * ‖p.2 ^ j * Real.exp (-(p.2 ^ 4))‖) :=
    (integrable_pow_exp_neg_quartic i).norm.mul_prod (integrable_pow_exp_neg_quartic j).norm
  refine hprod.mono' ?_ ?_
  · exact (((continuous_fst.pow i).mul (continuous_snd.pow j)).mul
      (Real.continuous_exp.comp (by unfold Vpot; fun_prop))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun p => ?_)
    have hbd : rho p.1 p.2 ≤ Real.exp (-(p.1 ^ 4)) * Real.exp (-(p.2 ^ 4)) := rho_le_exp_quartic p.1 p.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (rho_pos p.1 p.2)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc |p.1| ^ i * |p.2| ^ j * rho p.1 p.2
        ≤ |p.1| ^ i * |p.2| ^ j * (Real.exp (-(p.1 ^ 4)) * Real.exp (-(p.2 ^ 4))) := by
          refine mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = |p.1| ^ i * Real.exp (-(p.1 ^ 4)) * (|p.2| ^ j * Real.exp (-(p.2 ^ 4))) := by
          ring

private lemma integrable_slice_x (k : ℕ) (y : ℝ) :
    Integrable (fun x : ℝ => x ^ k * rho x y) := by
  refine ((integrable_pow_exp_neg_quartic k).norm.const_mul (Real.exp (-(y ^ 4)))).mono' ?_ ?_
  · exact ((continuous_pow k).mul (Real.continuous_exp.comp (by unfold Vpot; fun_prop))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun x => ?_)
    have hbd := rho_le_exp_quartic x y
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (rho_pos x y),
      Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    calc |x| ^ k * rho x y
        ≤ |x| ^ k * (Real.exp (-(x ^ 4)) * Real.exp (-(y ^ 4))) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = Real.exp (-(y ^ 4)) * (|x| ^ k * Real.exp (-(x ^ 4))) := by ring

private lemma integrable_slice_y (k : ℕ) (x : ℝ) :
    Integrable (fun y : ℝ => y ^ k * rho x y) := by
  refine ((integrable_pow_exp_neg_quartic k).norm.const_mul (Real.exp (-(x ^ 4)))).mono' ?_ ?_
  · exact ((continuous_pow k).mul (Real.continuous_exp.comp (by unfold Vpot; fun_prop))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun y => ?_)
    have hbd := rho_le_exp_quartic x y
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (rho_pos x y),
      Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    calc |y| ^ k * rho x y
        ≤ |y| ^ k * (Real.exp (-(x ^ 4)) * Real.exp (-(y ^ 4))) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = Real.exp (-(x ^ 4)) * (|y| ^ k * Real.exp (-(y ^ 4))) := by ring

private lemma integral_vec_eq_prod (g : ℝ → ℝ → ℝ) :
    (∫ x : Vec, g (x 0) (x 1)) = ∫ p : ℝ × ℝ, g p.1 p.2 := by
  have hmp := volume_preserving_finTwoArrow ℝ
  have hc := hmp.integral_comp' (fun p : ℝ × ℝ => g p.1 p.2)
  simpa [MeasurableEquiv.finTwoArrow] using hc

private noncomputable def Z : ℝ := OMA.S_mo_351829.normalization Sigma

private lemma Z_eq_integral_rho : Z = ∫ p : ℝ × ℝ, rho p.1 p.2 := by
  unfold Z OMA.S_mo_351829.normalization
  have hfn : (fun x : Vec => OMA.S_mo_351829.density Sigma x) = fun x => rho (x 0) (x 1) := by
    funext x; exact density_eq_rho x
  rw [hfn, integral_vec_eq_prod]

private lemma Z_pos : 0 < Z := by
  rw [Z_eq_integral_rho]
  have hint : Integrable (fun p : ℝ × ℝ => rho p.1 p.2) := by
    simpa using integrable_monomial_2d 0 0
  let s : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hs_meas : MeasurableSet s := measurableSet_Icc.prod measurableSet_Icc
  have hvol : (volume s).toReal = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
    simp [Real.volume_Icc]
  have hbd : ∀ p ∈ s, Real.exp (-15) ≤ rho p.1 p.2 := by
    intro p hp
    rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    unfold rho Vpot
    apply Real.exp_le_exp.mpr
    have hx2 : (p.1 - 1) ^ 2 ≤ 1 := by nlinarith
    have hy2 : (p.2 - 1) ^ 2 ≤ 1 := by nlinarith
    have hxy : -(1 : ℝ) ≤ (p.1 - 1) * (p.2 - 1) := by nlinarith [mul_nonneg (show 0 ≤ 1 - p.1 by linarith) (show 0 ≤ 1 - p.2 by linarith)]
    have hxy2 : (p.1 - 1) * (p.2 - 1) ≤ 1 := by nlinarith
    have hx4 : p.1 ^ 4 ≤ 1 := by nlinarith [sq_nonneg p.1]
    have hy4 : p.2 ^ 4 ≤ 1 := by nlinarith [sq_nonneg p.2]
    linarith
  have hset : Real.exp (-15) ≤ ∫ p in s, rho p.1 p.2 := by
    have hconst : ∫ _ in s, Real.exp (-15) = Real.exp (-15) := by
      rw [setIntegral_const, Measure.real_def, hvol, one_smul]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp [Real.volume_Icc])) hint.integrableOn hs_meas hbd
  have hle : ∫ p in s, rho p.1 p.2 ≤ ∫ p : ℝ × ℝ, rho p.1 p.2 :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun p => (rho_pos p.1 p.2).le)
  exact lt_of_lt_of_le (Real.exp_pos (-15)) (hset.trans hle)

private noncomputable def M (i j : ℕ) : ℝ :=
  Z⁻¹ * ∫ p : ℝ × ℝ, p.1 ^ i * p.2 ^ j * rho p.1 p.2

private lemma M_zero_zero : M 0 0 = 1 := by
  unfold M
  simp only [pow_zero, one_mul]
  rw [← Z_eq_integral_rho]
  exact inv_mul_cancel₀ Z_pos.ne'

private lemma hasDerivAt_rho_x (y x : ℝ) :
    HasDerivAt (fun t => rho t y) (-(4 * x ^ 3 + 10 * x - 6 * y - 4) * rho x y) x := by
  have hV : HasDerivAt (fun t : ℝ => -Vpot t y) (-(4 * x ^ 3 + 10 * x - 6 * y - 4)) x := by
    have hx : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have hsub := hx.sub_const (1 : ℝ)
    have hp2 := hsub.pow 2
    have hp4 := hx.pow 4
    have hd := ((((hp2.const_mul 5).sub ((hsub.const_mul 6).mul_const (y - 1))).add_const
      (2 * (y - 1) ^ 2)).add hp4 |>.add_const (y ^ 4)).neg
    have hfun : (fun t : ℝ => -(5 * (t - 1) ^ 2 - 6 * (t - 1) * (y - 1) +
        2 * (y - 1) ^ 2 + t ^ 4 + y ^ 4)) = fun t => -Vpot t y := by
      funext t; unfold Vpot; rfl
    rw [← hfun]
    exact hd.congr_deriv (by ring)
  exact (hV.exp).congr_deriv (by unfold rho; ring)

private lemma hasDerivAt_rho_y (x y : ℝ) :
    HasDerivAt (fun t => rho x t) (-(4 * y ^ 3 - 6 * x + 4 * y + 2) * rho x y) y := by
  have hV : HasDerivAt (fun t : ℝ => -Vpot x t) (-(4 * y ^ 3 - 6 * x + 4 * y + 2)) y := by
    have hy : HasDerivAt (fun t : ℝ => t) 1 y := hasDerivAt_id y
    have hsub := hy.sub_const (1 : ℝ)
    have hp2 := hsub.pow 2
    have hp4 := hy.pow 4
    have hd := (((((hasDerivAt_const y (5 * (x - 1) ^ 2)).sub (hsub.const_mul (6 * (x - 1)))).add
      (hp2.const_mul 2)).add_const (x ^ 4)).add hp4).neg
    have hfun : (fun t : ℝ => -(5 * (x - 1) ^ 2 - 6 * (x - 1) * (t - 1) +
        2 * (t - 1) ^ 2 + x ^ 4 + t ^ 4)) = fun t => -Vpot x t := by
      funext t; unfold Vpot; rfl
    rw [← hfun]
    exact hd.congr_deriv (by ring)
  exact (hV.exp).congr_deriv (by unfold rho; ring)

private lemma slice_ibp_x (a : ℕ) (y : ℝ) :
    ∫ x : ℝ, (4 * x ^ (a + 3) + 10 * x ^ (a + 1) - (6 * y + 4) * x ^ a -
      (if a = 0 then 0 else (a : ℝ) * x ^ (a - 1))) * rho x y = 0 := by
  let f : ℝ → ℝ := fun x => x ^ a * rho x y
  let f' : ℝ → ℝ := fun x =>
    ((if a = 0 then 0 else (a : ℝ) * x ^ (a - 1)) -
      (4 * x ^ (a + 3) + 10 * x ^ (a + 1) - (6 * y + 4) * x ^ a)) * rho x y
  have hderiv : ∀ x, HasDerivAt f (f' x) x := by
    intro x
    have hxp : HasDerivAt (fun t : ℝ => t ^ a) (if a = 0 then 0 else (a : ℝ) * x ^ (a - 1)) x := by
      cases a with
      | zero => simp [hasDerivAt_const]
      | succ n => simpa using (hasDerivAt_pow (n + 1) x)
    have hm : HasDerivAt f ((if a = 0 then 0 else (a : ℝ) * x ^ (a - 1)) * rho x y +
        x ^ a * (-(4 * x ^ 3 + 10 * x - 6 * y - 4) * rho x y)) x := hxp.mul (hasDerivAt_rho_x y x)
    refine hm.congr_deriv ?_
    dsimp only [f']
    cases a with
    | zero => simp only [zero_mul, ↓reduceIte, pow_zero, one_mul, zero_add]; ring
    | succ n => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; ring
  have hf : Integrable f := integrable_slice_x a y
  have hf' : Integrable f' := by
    have h1 := (integrable_slice_x (if a = 0 then 0 else a - 1) y).const_mul (if a = 0 then (0 : ℝ) else (a : ℝ))
    have h2 := (integrable_slice_x (a + 3) y).const_mul 4
    have h3 := (integrable_slice_x (a + 1) y).const_mul 10
    have h4 := (integrable_slice_x a y).const_mul (6 * y + 4)
    have hcomb := h1.sub ((h2.add h3).sub h4)
    refine hcomb.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [f', Pi.sub_apply, Pi.add_apply]
    cases a with
    | zero => simp only [zero_mul, ↓reduceIte, pow_zero, one_mul, zero_add]; ring
    | succ n =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [show n + 1 + 3 = n + 4 by omega, show n + 1 + 1 = n + 2 by omega]
      ring
  have hzero : ∫ x : ℝ, f' x = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf' hf
  have hneg : ∫ x : ℝ, -(f' x) = 0 := by rw [integral_neg, hzero, neg_zero]
  rw [show (fun x : ℝ => (4 * x ^ (a + 3) + 10 * x ^ (a + 1) - (6 * y + 4) * x ^ a -
      (if a = 0 then 0 else (a : ℝ) * x ^ (a - 1))) * rho x y) = fun x => -(f' x) by
    funext x; dsimp only [f']; ring]
  exact hneg

private lemma slice_ibp_y (b : ℕ) (x : ℝ) :
    ∫ y : ℝ, (4 * y ^ (b + 3) + 4 * y ^ (b + 1) - (6 * x - 2) * y ^ b -
      (if b = 0 then 0 else (b : ℝ) * y ^ (b - 1))) * rho x y = 0 := by
  let f : ℝ → ℝ := fun y => y ^ b * rho x y
  let f' : ℝ → ℝ := fun y =>
    ((if b = 0 then 0 else (b : ℝ) * y ^ (b - 1)) -
      (4 * y ^ (b + 3) + 4 * y ^ (b + 1) - (6 * x - 2) * y ^ b)) * rho x y
  have hderiv : ∀ y, HasDerivAt f (f' y) y := by
    intro y
    have hyp : HasDerivAt (fun t : ℝ => t ^ b) (if b = 0 then 0 else (b : ℝ) * y ^ (b - 1)) y := by
      cases b with
      | zero => simp [hasDerivAt_const]
      | succ n => simpa using (hasDerivAt_pow (n + 1) y)
    have hm : HasDerivAt f ((if b = 0 then 0 else (b : ℝ) * y ^ (b - 1)) * rho x y +
        y ^ b * (-(4 * y ^ 3 - 6 * x + 4 * y + 2) * rho x y)) y := hyp.mul (hasDerivAt_rho_y x y)
    refine hm.congr_deriv ?_
    dsimp only [f']
    cases b with
    | zero => simp only [zero_mul, ↓reduceIte, pow_zero, one_mul, zero_add]; ring
    | succ n => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; ring
  have hf : Integrable f := integrable_slice_y b x
  have hf' : Integrable f' := by
    have h1 := (integrable_slice_y (if b = 0 then 0 else b - 1) x).const_mul (if b = 0 then (0 : ℝ) else (b : ℝ))
    have h2 := (integrable_slice_y (b + 3) x).const_mul 4
    have h3 := (integrable_slice_y (b + 1) x).const_mul 4
    have h4 := (integrable_slice_y b x).const_mul (6 * x - 2)
    have hcomb := h1.sub ((h2.add h3).sub h4)
    refine hcomb.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [f', Pi.sub_apply, Pi.add_apply]
    cases b with
    | zero => simp only [zero_mul, ↓reduceIte, pow_zero, one_mul, zero_add]; ring
    | succ n =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [show n + 1 + 3 = n + 4 by omega, show n + 1 + 1 = n + 2 by omega]
      ring
  have hzero : ∫ y : ℝ, f' y = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf' hf
  have hneg : ∫ y : ℝ, -(f' y) = 0 := by rw [integral_neg, hzero, neg_zero]
  rw [show (fun y : ℝ => (4 * y ^ (b + 3) + 4 * y ^ (b + 1) - (6 * x - 2) * y ^ b -
      (if b = 0 then 0 else (b : ℝ) * y ^ (b - 1))) * rho x y) = fun y => -(f' y) by
    funext y; dsimp only [f']; ring]
  exact hneg

private lemma ibp_x (a b : ℕ) :
    4 * M (a + 3) b = (if a = 0 then 0 else (a : ℝ) * M (a - 1) b) -
      10 * M (a + 1) b + 6 * M a (b + 1) + 4 * M a b := by
  let f1 : ℝ × ℝ → ℝ := fun p => 4 * (p.1 ^ (a + 3) * p.2 ^ b * rho p.1 p.2)
  let f2 : ℝ × ℝ → ℝ := fun p => 10 * (p.1 ^ (a + 1) * p.2 ^ b * rho p.1 p.2)
  let f3 : ℝ × ℝ → ℝ := fun p => 6 * (p.1 ^ a * p.2 ^ (b + 1) * rho p.1 p.2)
  let f4 : ℝ × ℝ → ℝ := fun p => 4 * (p.1 ^ a * p.2 ^ b * rho p.1 p.2)
  let f5 : ℝ × ℝ → ℝ := fun p => (if a = 0 then 0 else (a : ℝ)) * (p.1 ^ (a - 1) * p.2 ^ b * rho p.1 p.2)
  let g : ℝ × ℝ → ℝ := fun p => f1 p + f2 p - f3 p - f4 p - f5 p
  have ha3 : Integrable f1 := (integrable_monomial_2d (a + 3) b).const_mul 4
  have ha1 : Integrable f2 := (integrable_monomial_2d (a + 1) b).const_mul 10
  have hb1 : Integrable f3 := (integrable_monomial_2d a (b + 1)).const_mul 6
  have hab : Integrable f4 := (integrable_monomial_2d a b).const_mul 4
  have ham : Integrable f5 := (integrable_monomial_2d (a - 1) b).const_mul (if a = 0 then (0 : ℝ) else (a : ℝ))
  have hg_int : Integrable g := (((ha3.add ha1).sub hb1).sub hab).sub ham
  have hg_prod : ∫ p : ℝ × ℝ, g p = 0 := by
    rw [Measure.volume_eq_prod] at hg_int ⊢
    rw [integral_prod_symm g hg_int]
    have hinner : ∀ y : ℝ, ∫ x : ℝ, g (x, y) = 0 := by
      intro y
      have heq : (fun x : ℝ => g (x, y)) = fun x =>
          y ^ b * ((4 * x ^ (a + 3) + 10 * x ^ (a + 1) - (6 * y + 4) * x ^ a -
            (if a = 0 then 0 else (a : ℝ) * x ^ (a - 1))) * rho x y) := by
        funext x; dsimp only [g, f1, f2, f3, f4, f5]
        cases a <;> simp <;> ring
      rw [heq, integral_const_mul, slice_ibp_x a y, mul_zero]
    simp [hinner]
  have hlin : Z⁻¹ * ∫ p : ℝ × ℝ, g p =
      4 * M (a + 3) b + 10 * M (a + 1) b - 6 * M a (b + 1) - 4 * M a b -
      (if a = 0 then 0 else (a : ℝ) * M (a - 1) b) := by
    have h12 : Integrable (fun p => f1 p + f2 p) := ha3.add ha1
    have h123 : Integrable (fun p => f1 p + f2 p - f3 p) := h12.sub hb1
    have h1234 : Integrable (fun p => f1 p + f2 p - f3 p - f4 p) := h123.sub hab
    dsimp only [g]
    rw [integral_sub h1234 ham, integral_sub h123 hab, integral_sub h12 hb1, integral_add ha3 ha1]
    dsimp only [f1, f2, f3, f4, f5]
    simp only [integral_const_mul, M]
    cases a with
    | zero => simp only [zero_mul, ↓reduceIte]; ring
    | succ n => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; ring
  rw [hg_prod, mul_zero] at hlin
  linarith

private lemma ibp_y (a b : ℕ) :
    4 * M a (b + 3) = (if b = 0 then 0 else (b : ℝ) * M a (b - 1)) +
      6 * M (a + 1) b - 4 * M a (b + 1) - 2 * M a b := by
  let f1 : ℝ × ℝ → ℝ := fun p => 4 * (p.1 ^ a * p.2 ^ (b + 3) * rho p.1 p.2)
  let f2 : ℝ × ℝ → ℝ := fun p => 4 * (p.1 ^ a * p.2 ^ (b + 1) * rho p.1 p.2)
  let f3 : ℝ × ℝ → ℝ := fun p => 6 * (p.1 ^ (a + 1) * p.2 ^ b * rho p.1 p.2)
  let f4 : ℝ × ℝ → ℝ := fun p => 2 * (p.1 ^ a * p.2 ^ b * rho p.1 p.2)
  let f5 : ℝ × ℝ → ℝ := fun p => (if b = 0 then 0 else (b : ℝ)) * (p.1 ^ a * p.2 ^ (b - 1) * rho p.1 p.2)
  let g : ℝ × ℝ → ℝ := fun p => f1 p + f2 p - f3 p + f4 p - f5 p
  have hb3 : Integrable f1 := (integrable_monomial_2d a (b + 3)).const_mul 4
  have hb1 : Integrable f2 := (integrable_monomial_2d a (b + 1)).const_mul 4
  have ha1 : Integrable f3 := (integrable_monomial_2d (a + 1) b).const_mul 6
  have hab : Integrable f4 := (integrable_monomial_2d a b).const_mul 2
  have hbm : Integrable f5 := (integrable_monomial_2d a (b - 1)).const_mul (if b = 0 then (0 : ℝ) else (b : ℝ))
  have hg_int : Integrable g := (((hb3.add hb1).sub ha1).add hab).sub hbm
  have hg_prod : ∫ p : ℝ × ℝ, g p = 0 := by
    rw [Measure.volume_eq_prod] at hg_int ⊢
    rw [integral_prod g hg_int]
    have hinner : ∀ x : ℝ, ∫ y : ℝ, g (x, y) = 0 := by
      intro x
      have heq : (fun y : ℝ => g (x, y)) = fun y =>
          x ^ a * ((4 * y ^ (b + 3) + 4 * y ^ (b + 1) - (6 * x - 2) * y ^ b -
            (if b = 0 then 0 else (b : ℝ) * y ^ (b - 1))) * rho x y) := by
        funext y; dsimp only [g, f1, f2, f3, f4, f5]
        cases b <;> simp <;> ring
      rw [heq, integral_const_mul, slice_ibp_y b x, mul_zero]
    simp [hinner]
  have hlin : Z⁻¹ * ∫ p : ℝ × ℝ, g p =
      4 * M a (b + 3) + 4 * M a (b + 1) - 6 * M (a + 1) b + 2 * M a b -
      (if b = 0 then 0 else (b : ℝ) * M a (b - 1)) := by
    have h12 : Integrable (fun p => f1 p + f2 p) := hb3.add hb1
    have h123 : Integrable (fun p => f1 p + f2 p - f3 p) := h12.sub ha1
    have h1234 : Integrable (fun p => f1 p + f2 p - f3 p + f4 p) := h123.add hab
    dsimp only [g]
    rw [integral_sub h1234 hbm, integral_add h123 hab, integral_sub h12 ha1, integral_add hb3 hb1]
    dsimp only [f1, f2, f3, f4, f5]
    simp only [integral_const_mul, M]
    cases b with
    | zero => simp only [zero_mul, ↓reduceIte]; ring
    | succ n => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; ring
  rw [hg_prod, mul_zero] at hlin
  linarith

private structure Z9 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  c8 : ℤ
  deriving DecidableEq

private def Z9.zero : Z9 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def Z9.add (a b : Z9) : Z9 :=
  ⟨a.c0+b.c0, a.c1+b.c1, a.c2+b.c2, a.c3+b.c3, a.c4+b.c4, a.c5+b.c5, a.c6+b.c6, a.c7+b.c7, a.c8+b.c8⟩
private def Z9.smul (r : ℤ) (a : Z9) : Z9 :=
  ⟨r*a.c0, r*a.c1, r*a.c2, r*a.c3, r*a.c4, r*a.c5, r*a.c6, r*a.c7, r*a.c8⟩

private noncomputable def Z9.eval (q : Z9) : ℝ :=
  (q.c0 : ℝ) * M 0 0 + (q.c1 : ℝ) * M 1 0 + (q.c2 : ℝ) * M 0 1 +
  (q.c3 : ℝ) * M 2 0 + (q.c4 : ℝ) * M 1 1 + (q.c5 : ℝ) * M 0 2 +
  (q.c6 : ℝ) * M 2 1 + (q.c7 : ℝ) * M 1 2 + (q.c8 : ℝ) * M 2 2

private lemma Z9.eval_zero : Z9.zero.eval = 0 := by
  simp [Z9.eval, Z9.zero]

private lemma Z9.eval_add (a b : Z9) : (a.add b).eval = a.eval + b.eval := by
  simp only [Z9.eval, Z9.add, Int.cast_add]; ring

private lemma Z9.eval_smul (r : ℤ) (a : Z9) : (a.smul r).eval = (r : ℝ) * a.eval := by
  simp only [Z9.eval, Z9.smul, Int.cast_mul]; ring

private structure Q9 where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  c4 : ℚ
  c5 : ℚ
  c6 : ℚ
  c7 : ℚ
  c8 : ℚ
  deriving DecidableEq

private def Q9.const (q : ℚ) : Q9 := ⟨q, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def Q9.add (a b : Q9) : Q9 :=
  ⟨a.c0+b.c0, a.c1+b.c1, a.c2+b.c2, a.c3+b.c3, a.c4+b.c4, a.c5+b.c5, a.c6+b.c6, a.c7+b.c7, a.c8+b.c8⟩
private def Q9.smul (r : ℚ) (a : Q9) : Q9 :=
  ⟨r*a.c0, r*a.c1, r*a.c2, r*a.c3, r*a.c4, r*a.c5, r*a.c6, r*a.c7, r*a.c8⟩

private noncomputable def Q9.eval (q : Q9) : ℝ :=
  (q.c0 : ℝ) * M 0 0 + (q.c1 : ℝ) * M 1 0 + (q.c2 : ℝ) * M 0 1 +
  (q.c3 : ℝ) * M 2 0 + (q.c4 : ℝ) * M 1 1 + (q.c5 : ℝ) * M 0 2 +
  (q.c6 : ℝ) * M 2 1 + (q.c7 : ℝ) * M 1 2 + (q.c8 : ℝ) * M 2 2

private lemma Q9.eval_add (a b : Q9) : (a.add b).eval = a.eval + b.eval := by
  simp only [Q9.eval, Q9.add, Rat.cast_add]; ring

private lemma Q9.eval_smul (r : ℚ) (a : Q9) : (a.smul r).eval = (r : ℝ) * a.eval := by
  simp only [Q9.eval, Q9.smul, Rat.cast_mul]; ring

private lemma Q9.eval_const (r : ℚ) : (Q9.const r).eval = (r : ℝ) := by
  simp only [Q9.eval, Q9.const, M_zero_zero, Rat.cast_zero, zero_mul, mul_one, add_zero]

private def Z9.toQ9 (z : Z9) : Q9 :=
  ⟨z.c0, z.c1, z.c2, z.c3, z.c4, z.c5, z.c6, z.c7, z.c8⟩

private lemma Z9.eval_toQ9 (z : Z9) : z.toQ9.eval = z.eval := by
  simp [Z9.toQ9, Q9.eval, Z9.eval]

private def exps : Fin 21 → ℕ × ℕ
  | 0 => (0,0) | 1 => (1,0) | 2 => (0,1) | 3 => (2,0) | 4 => (1,1)
  | 5 => (0,2) | 6 => (3,0) | 7 => (2,1) | 8 => (1,2) | 9 => (0,3)
  | 10 => (4,0) | 11 => (3,1) | 12 => (2,2) | 13 => (1,3) | 14 => (0,4)
  | 15 => (5,0) | 16 => (4,1) | 17 => (3,2) | 18 => (2,3) | 19 => (1,4)
  | _ => (0,5)

private lemma exps_deg_le (a : Fin 21) : (exps a).1 + (exps a).2 ≤ 5 := by
  fin_cases a <;> decide

private def fin21List : List (Fin 21) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]

private def evalPolyList21 (L : List (Fin 21)) (p : Fin 21 → ℤ) (x y : ℝ) : ℝ :=
  L.foldr (fun a acc => (p a : ℝ) * (x ^ (exps a).1 * y ^ (exps a).2) + acc) 0

private lemma integrable_evalPolyList21_mul (L : List (Fin 21)) (p : Fin 21 → ℤ) (i j : ℕ) :
    Integrable (fun r : ℝ × ℝ => (r.1 ^ i * r.2 ^ j) * evalPolyList21 L p r.1 r.2 * rho r.1 r.2) := by
  induction L with
  | nil => simp [evalPolyList21]
  | cons a tl ih =>
    have hterm : Integrable (fun r : ℝ × ℝ =>
        (p a : ℝ) * (r.1 ^ (i + (exps a).1) * r.2 ^ (j + (exps a).2) * rho r.1 r.2)) :=
      (integrable_monomial_2d (i + (exps a).1) (j + (exps a).2)).const_mul _
    refine (hterm.add ih).congr (Filter.Eventually.of_forall fun r => ?_)
    dsimp only [evalPolyList21, List.foldr, Pi.add_apply]
    simp only [pow_add]
    ring

private lemma integrable_evalPolyList21_sq (L1 L2 : List (Fin 21)) (p : Fin 21 → ℤ) :
    Integrable (fun r : ℝ × ℝ => evalPolyList21 L1 p r.1 r.2 * evalPolyList21 L2 p r.1 r.2 * rho r.1 r.2) := by
  induction L1 with
  | nil => simp [evalPolyList21]
  | cons a tl ih =>
    have hterm : Integrable (fun r : ℝ × ℝ =>
        (p a : ℝ) * ((r.1 ^ (exps a).1 * r.2 ^ (exps a).2) * evalPolyList21 L2 p r.1 r.2 * rho r.1 r.2)) :=
      (integrable_evalPolyList21_mul L2 p (exps a).1 (exps a).2).const_mul _
    refine (hterm.add ih).congr (Filter.Eventually.of_forall fun r => ?_)
    dsimp only [evalPolyList21, List.foldr, Pi.add_apply]
    ring

private def red32Tab : ℕ → ℕ → Z9
  | 0, 0 => ⟨32, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 0, 1 => ⟨0, 0, 32, 0, 0, 0, 0, 0, 0⟩
  | 1, 0 => ⟨0, 32, 0, 0, 0, 0, 0, 0, 0⟩
  | 0, 2 => ⟨0, 0, 0, 0, 0, 32, 0, 0, 0⟩
  | 1, 1 => ⟨0, 0, 0, 0, 32, 0, 0, 0, 0⟩
  | 2, 0 => ⟨0, 0, 0, 32, 0, 0, 0, 0, 0⟩
  | 0, 3 => ⟨-16, 48, -32, 0, 0, 0, 0, 0, 0⟩
  | 1, 2 => ⟨0, 0, 0, 0, 0, 0, 0, 32, 0⟩
  | 2, 1 => ⟨0, 0, 0, 0, 0, 0, 32, 0, 0⟩
  | 3, 0 => ⟨32, -80, 48, 0, 0, 0, 0, 0, 0⟩
  | 0, 4 => ⟨8, 0, -16, 0, 48, -32, 0, 0, 0⟩
  | 1, 3 => ⟨0, -16, 0, 48, -32, 0, 0, 0, 0⟩
  | 2, 2 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 32⟩
  | 3, 1 => ⟨0, 0, 32, 0, -80, 48, 0, 0, 0⟩
  | 4, 0 => ⟨8, 32, 0, -80, 48, 0, 0, 0, 0⟩
  | 0, 5 => ⟨16, -48, 48, 0, 0, -16, 0, 48, 0⟩
  | 1, 4 => ⟨0, 8, 0, 0, -16, 0, 48, -32, 0⟩
  | 2, 3 => ⟨48, -120, 72, -16, 0, 0, -32, 0, 0⟩
  | 3, 2 => ⟨-24, 72, -48, 0, 0, 32, 0, -80, 0⟩
  | 4, 1 => ⟨0, 0, 8, 0, 32, 0, -80, 48, 0⟩
  | 5, 0 => ⟨-80, 216, -120, 32, 0, 0, 48, 0, 0⟩
  | 0, 6 => ⟨0, -48, 32, 72, -96, 56, 0, 0, 0⟩
  | 1, 5 => ⟨0, 16, 0, -48, 48, 0, 0, -16, 48⟩
  | 2, 4 => ⟨0, 0, 48, 8, -120, 72, -16, 0, -32⟩
  | 3, 3 => ⟨-4, 88, -56, -120, 152, -48, 0, 0, 0⟩
  | 4, 2 => ⟨0, -24, 0, 72, -48, 8, 0, 32, -80⟩
  | 5, 1 => ⟨0, 0, -80, 0, 216, -120, 32, 0, 48⟩
  | 6, 0 => ⟨12, -160, 96, 224, -240, 72, 0, 0, 0⟩
  | 0, 7 => ⟨-36, 108, -72, 0, -48, 32, 72, -96, 0⟩
  | 1, 6 => ⟨72, -180, 108, -48, 32, 0, -96, 56, 0⟩
  | 2, 5 => ⟨-84, 228, -144, 16, 0, 48, 48, -120, -16⟩
  | 3, 4 => ⟨32, -92, 56, 0, 88, -56, -120, 152, 0⟩
  | 4, 3 => ⟨-124, 308, -188, 88, -56, 0, 152, -48, 0⟩
  | 5, 2 => ⟨132, -360, 228, -24, 0, -80, -48, 216, 32⟩
  | 6, 1 => ⟨-36, 108, -60, 0, -160, 96, 224, -240, 0⟩
  | 7, 0 => ⟨240, -588, 360, -160, 96, 0, -240, 72, 0⟩
  | 0, 8 => ⟨2, 96, -76, -144, 228, -88, 0, -48, 72⟩
  | 1, 7 => ⟨0, -36, 72, 108, -252, 108, -48, 32, -96⟩
  | 2, 6 => ⟨-30, 192, -168, -180, 348, -144, 32, 0, 56⟩
  | 3, 5 => ⟨16, -160, 96, 228, -264, 68, 0, 88, -120⟩
  | 4, 4 => ⟨2, 32, -124, -92, 368, -188, 88, -56, 152⟩
  | 5, 3 => ⟨58, -348, 284, 320, -576, 228, -56, 0, -48⟩
  | 6, 2 => ⟨-30, 264, -132, -360, 348, -60, 0, -160, 224⟩
  | 7, 1 => ⟨0, -36, 240, 108, -660, 360, -160, 96, -240⟩
  | 8, 0 => ⟨-100, 656, -480, -628, 984, -360, 96, 0, 72⟩
  | 0, 9 => ⟨168, -426, 290, -108, 144, -84, -216, 252, 0⟩
  | 1, 8 => ⟨-198, 524, -324, 96, -76, 72, 228, -268, -48⟩
  | 2, 7 => ⟨180, -486, 276, -36, 192, -168, -252, 348, 32⟩
  | 3, 6 => ⟨-234, 564, -346, 192, -248, 104, 348, -284, 0⟩
  | 4, 5 => ⟨322, -836, 534, -160, 96, -124, -264, 380, 88⟩
  | 5, 4 => ⟨-206, 576, -308, 32, -348, 284, 380, -576, -56⟩
  | 6, 3 => ⟨390, -910, 552, -352, 424, -132, -584, 348, 0⟩
  | 7, 2 => ⟨-540, 1410, -900, 264, -132, 240, 348, -660, -160⟩
  | 8, 1 => ⟨288, -810, 422, -36, 656, -480, -700, 984, 96⟩
  | 9, 0 => ⟨-762, 1796, -1074, 672, -720, 216, 1008, -540, 0⟩
  | 0, 10 => ⟨16, -288, 276, 432, -750, 332, -108, 144, -216⟩
  | 1, 9 => ⟨-81, 438, -378, -426, 830, -324, 144, -84, 252⟩
  | 2, 8 => ⟨96, -546, 444, 524, -894, 312, -76, 192, -268⟩
  | 3, 7 => ⟨-33, 342, -366, -486, 924, -370, 192, -248, 348⟩
  | 4, 6 => ⟨147, -726, 644, 582, -1240, 536, -248, 104, -284⟩
  | 5, 5 => ⟨-169, 924, -636, -848, 1206, -338, 96, -348, 392⟩
  | 6, 4 => ⟨51, -412, 546, 578, -1318, 570, -352, 424, -584⟩
  | 7, 3 => ⟨-270, 1314, -1140, -970, 2088, -900, 424, -132, 348⟩
  | 8, 2 => ⟨294, -1572, 984, 1446, -1794, 422, -132, 656, -700⟩
  | 9, 1 => ⟨-81, 594, -978, -810, 2336, -1074, 672, -720, 1008⟩
  | 10, 0 => ⟨511, -2562, 2088, 1964, -3774, 1566, -720, 216, -540⟩
  | _, _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private lemma hM32_0_0 : (32 : ℝ) * M 0 0 = (red32Tab 0 0).eval := by
  simp [red32Tab, Z9.eval]
private lemma hM32_0_1 : (32 : ℝ) * M 0 1 = (red32Tab 0 1).eval := by
  simp [red32Tab, Z9.eval]
private lemma hM32_1_0 : (32 : ℝ) * M 1 0 = (red32Tab 1 0).eval := by
  simp [red32Tab, Z9.eval]
private lemma hM32_0_2 : (32 : ℝ) * M 0 2 = (red32Tab 0 2).eval := by
  simp [red32Tab, Z9.eval]
private lemma hM32_1_1 : (32 : ℝ) * M 1 1 = (red32Tab 1 1).eval := by
  simp [red32Tab, Z9.eval]
private lemma hM32_2_0 : (32 : ℝ) * M 2 0 = (red32Tab 2 0).eval := by
  simp [red32Tab, Z9.eval]
private lemma hM32_0_3 : (32 : ℝ) * M 0 3 = (red32Tab 0 3).eval := by
  have hd0 := ibp_y 0 0
  have hd1 := hM32_1_0
  have hd2 := hM32_0_1
  have hd3 := hM32_0_0
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 ⊢
  norm_num at hd0 hd1 hd2 hd3 ⊢
  linarith [hd0, hd1, hd2, hd3]
private lemma hM32_1_2 : (32 : ℝ) * M 1 2 = (red32Tab 1 2).eval := by
  simp [red32Tab, Z9.eval]
private lemma hM32_2_1 : (32 : ℝ) * M 2 1 = (red32Tab 2 1).eval := by
  simp [red32Tab, Z9.eval]
private lemma hM32_3_0 : (32 : ℝ) * M 3 0 = (red32Tab 3 0).eval := by
  have hd0 := ibp_x 0 0
  have hd1 := hM32_1_0
  have hd2 := hM32_0_1
  have hd3 := hM32_0_0
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 ⊢
  norm_num at hd0 hd1 hd2 hd3 ⊢
  linarith [hd0, hd1, hd2, hd3]
private lemma hM32_0_4 : (32 : ℝ) * M 0 4 = (red32Tab 0 4).eval := by
  have hd0 := ibp_y 0 1
  have hd1 := hM32_1_1
  have hd2 := hM32_0_2
  have hd3 := hM32_0_1
  have hd4 := hM32_0_0
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_1_3 : (32 : ℝ) * M 1 3 = (red32Tab 1 3).eval := by
  have hd0 := ibp_y 1 0
  have hd1 := hM32_2_0
  have hd2 := hM32_1_1
  have hd3 := hM32_1_0
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 ⊢
  norm_num at hd0 hd1 hd2 hd3 ⊢
  linarith [hd0, hd1, hd2, hd3]
private lemma hM32_2_2 : (32 : ℝ) * M 2 2 = (red32Tab 2 2).eval := by
  simp [red32Tab, Z9.eval]
private lemma hM32_3_1 : (32 : ℝ) * M 3 1 = (red32Tab 3 1).eval := by
  have hd0 := ibp_x 0 1
  have hd1 := hM32_1_1
  have hd2 := hM32_0_2
  have hd3 := hM32_0_1
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 ⊢
  norm_num at hd0 hd1 hd2 hd3 ⊢
  linarith [hd0, hd1, hd2, hd3]
private lemma hM32_4_0 : (32 : ℝ) * M 4 0 = (red32Tab 4 0).eval := by
  have hd0 := ibp_x 1 0
  have hd1 := hM32_2_0
  have hd2 := hM32_1_1
  have hd3 := hM32_1_0
  have hd4 := hM32_0_0
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_0_5 : (32 : ℝ) * M 0 5 = (red32Tab 0 5).eval := by
  have hd0 := ibp_y 0 2
  have hd1 := hM32_1_2
  have hd2 := hM32_0_3
  have hd3 := hM32_0_2
  have hd4 := hM32_0_1
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_1_4 : (32 : ℝ) * M 1 4 = (red32Tab 1 4).eval := by
  have hd0 := ibp_y 1 1
  have hd1 := hM32_2_1
  have hd2 := hM32_1_2
  have hd3 := hM32_1_1
  have hd4 := hM32_1_0
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_2_3 : (32 : ℝ) * M 2 3 = (red32Tab 2 3).eval := by
  have hd0 := ibp_y 2 0
  have hd1 := hM32_3_0
  have hd2 := hM32_2_1
  have hd3 := hM32_2_0
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 ⊢
  norm_num at hd0 hd1 hd2 hd3 ⊢
  linarith [hd0, hd1, hd2, hd3]
private lemma hM32_3_2 : (32 : ℝ) * M 3 2 = (red32Tab 3 2).eval := by
  have hd0 := ibp_x 0 2
  have hd1 := hM32_1_2
  have hd2 := hM32_0_3
  have hd3 := hM32_0_2
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 ⊢
  norm_num at hd0 hd1 hd2 hd3 ⊢
  linarith [hd0, hd1, hd2, hd3]
private lemma hM32_4_1 : (32 : ℝ) * M 4 1 = (red32Tab 4 1).eval := by
  have hd0 := ibp_x 1 1
  have hd1 := hM32_2_1
  have hd2 := hM32_1_2
  have hd3 := hM32_1_1
  have hd4 := hM32_0_1
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_5_0 : (32 : ℝ) * M 5 0 = (red32Tab 5 0).eval := by
  have hd0 := ibp_x 2 0
  have hd1 := hM32_3_0
  have hd2 := hM32_2_1
  have hd3 := hM32_2_0
  have hd4 := hM32_1_0
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_0_6 : (32 : ℝ) * M 0 6 = (red32Tab 0 6).eval := by
  have hd0 := ibp_y 0 3
  have hd1 := hM32_1_3
  have hd2 := hM32_0_4
  have hd3 := hM32_0_3
  have hd4 := hM32_0_2
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_1_5 : (32 : ℝ) * M 1 5 = (red32Tab 1 5).eval := by
  have hd0 := ibp_y 1 2
  have hd1 := hM32_2_2
  have hd2 := hM32_1_3
  have hd3 := hM32_1_2
  have hd4 := hM32_1_1
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_2_4 : (32 : ℝ) * M 2 4 = (red32Tab 2 4).eval := by
  have hd0 := ibp_y 2 1
  have hd1 := hM32_3_1
  have hd2 := hM32_2_2
  have hd3 := hM32_2_1
  have hd4 := hM32_2_0
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_3_3 : (32 : ℝ) * M 3 3 = (red32Tab 3 3).eval := by
  have hd0 := ibp_x 0 3
  have hd1 := hM32_1_3
  have hd2 := hM32_0_4
  have hd3 := hM32_0_3
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 ⊢
  norm_num at hd0 hd1 hd2 hd3 ⊢
  linarith [hd0, hd1, hd2, hd3]
private lemma hM32_4_2 : (32 : ℝ) * M 4 2 = (red32Tab 4 2).eval := by
  have hd0 := ibp_x 1 2
  have hd1 := hM32_2_2
  have hd2 := hM32_1_3
  have hd3 := hM32_1_2
  have hd4 := hM32_0_2
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_5_1 : (32 : ℝ) * M 5 1 = (red32Tab 5 1).eval := by
  have hd0 := ibp_x 2 1
  have hd1 := hM32_3_1
  have hd2 := hM32_2_2
  have hd3 := hM32_2_1
  have hd4 := hM32_1_1
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_6_0 : (32 : ℝ) * M 6 0 = (red32Tab 6 0).eval := by
  have hd0 := ibp_x 3 0
  have hd1 := hM32_4_0
  have hd2 := hM32_3_1
  have hd3 := hM32_3_0
  have hd4 := hM32_2_0
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_0_7 : (32 : ℝ) * M 0 7 = (red32Tab 0 7).eval := by
  have hd0 := ibp_y 0 4
  have hd1 := hM32_1_4
  have hd2 := hM32_0_5
  have hd3 := hM32_0_4
  have hd4 := hM32_0_3
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_1_6 : (32 : ℝ) * M 1 6 = (red32Tab 1 6).eval := by
  have hd0 := ibp_y 1 3
  have hd1 := hM32_2_3
  have hd2 := hM32_1_4
  have hd3 := hM32_1_3
  have hd4 := hM32_1_2
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_2_5 : (32 : ℝ) * M 2 5 = (red32Tab 2 5).eval := by
  have hd0 := ibp_y 2 2
  have hd1 := hM32_3_2
  have hd2 := hM32_2_3
  have hd3 := hM32_2_2
  have hd4 := hM32_2_1
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_3_4 : (32 : ℝ) * M 3 4 = (red32Tab 3 4).eval := by
  have hd0 := ibp_x 0 4
  have hd1 := hM32_1_4
  have hd2 := hM32_0_5
  have hd3 := hM32_0_4
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 ⊢
  norm_num at hd0 hd1 hd2 hd3 ⊢
  linarith [hd0, hd1, hd2, hd3]
private lemma hM32_4_3 : (32 : ℝ) * M 4 3 = (red32Tab 4 3).eval := by
  have hd0 := ibp_x 1 3
  have hd1 := hM32_2_3
  have hd2 := hM32_1_4
  have hd3 := hM32_1_3
  have hd4 := hM32_0_3
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_5_2 : (32 : ℝ) * M 5 2 = (red32Tab 5 2).eval := by
  have hd0 := ibp_x 2 2
  have hd1 := hM32_3_2
  have hd2 := hM32_2_3
  have hd3 := hM32_2_2
  have hd4 := hM32_1_2
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_6_1 : (32 : ℝ) * M 6 1 = (red32Tab 6 1).eval := by
  have hd0 := ibp_x 3 1
  have hd1 := hM32_4_1
  have hd2 := hM32_3_2
  have hd3 := hM32_3_1
  have hd4 := hM32_2_1
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_7_0 : (32 : ℝ) * M 7 0 = (red32Tab 7 0).eval := by
  have hd0 := ibp_x 4 0
  have hd1 := hM32_5_0
  have hd2 := hM32_4_1
  have hd3 := hM32_4_0
  have hd4 := hM32_3_0
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_0_8 : (32 : ℝ) * M 0 8 = (red32Tab 0 8).eval := by
  have hd0 := ibp_y 0 5
  have hd1 := hM32_1_5
  have hd2 := hM32_0_6
  have hd3 := hM32_0_5
  have hd4 := hM32_0_4
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_1_7 : (32 : ℝ) * M 1 7 = (red32Tab 1 7).eval := by
  have hd0 := ibp_y 1 4
  have hd1 := hM32_2_4
  have hd2 := hM32_1_5
  have hd3 := hM32_1_4
  have hd4 := hM32_1_3
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_2_6 : (32 : ℝ) * M 2 6 = (red32Tab 2 6).eval := by
  have hd0 := ibp_y 2 3
  have hd1 := hM32_3_3
  have hd2 := hM32_2_4
  have hd3 := hM32_2_3
  have hd4 := hM32_2_2
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_3_5 : (32 : ℝ) * M 3 5 = (red32Tab 3 5).eval := by
  have hd0 := ibp_x 0 5
  have hd1 := hM32_1_5
  have hd2 := hM32_0_6
  have hd3 := hM32_0_5
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 ⊢
  norm_num at hd0 hd1 hd2 hd3 ⊢
  linarith [hd0, hd1, hd2, hd3]
private lemma hM32_4_4 : (32 : ℝ) * M 4 4 = (red32Tab 4 4).eval := by
  have hd0 := ibp_x 1 4
  have hd1 := hM32_2_4
  have hd2 := hM32_1_5
  have hd3 := hM32_1_4
  have hd4 := hM32_0_4
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_5_3 : (32 : ℝ) * M 5 3 = (red32Tab 5 3).eval := by
  have hd0 := ibp_x 2 3
  have hd1 := hM32_3_3
  have hd2 := hM32_2_4
  have hd3 := hM32_2_3
  have hd4 := hM32_1_3
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_6_2 : (32 : ℝ) * M 6 2 = (red32Tab 6 2).eval := by
  have hd0 := ibp_x 3 2
  have hd1 := hM32_4_2
  have hd2 := hM32_3_3
  have hd3 := hM32_3_2
  have hd4 := hM32_2_2
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_7_1 : (32 : ℝ) * M 7 1 = (red32Tab 7 1).eval := by
  have hd0 := ibp_x 4 1
  have hd1 := hM32_5_1
  have hd2 := hM32_4_2
  have hd3 := hM32_4_1
  have hd4 := hM32_3_1
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_8_0 : (32 : ℝ) * M 8 0 = (red32Tab 8 0).eval := by
  have hd0 := ibp_x 5 0
  have hd1 := hM32_6_0
  have hd2 := hM32_5_1
  have hd3 := hM32_5_0
  have hd4 := hM32_4_0
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_0_9 : (32 : ℝ) * M 0 9 = (red32Tab 0 9).eval := by
  have hd0 := ibp_y 0 6
  have hd1 := hM32_1_6
  have hd2 := hM32_0_7
  have hd3 := hM32_0_6
  have hd4 := hM32_0_5
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_1_8 : (32 : ℝ) * M 1 8 = (red32Tab 1 8).eval := by
  have hd0 := ibp_y 1 5
  have hd1 := hM32_2_5
  have hd2 := hM32_1_6
  have hd3 := hM32_1_5
  have hd4 := hM32_1_4
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_2_7 : (32 : ℝ) * M 2 7 = (red32Tab 2 7).eval := by
  have hd0 := ibp_y 2 4
  have hd1 := hM32_3_4
  have hd2 := hM32_2_5
  have hd3 := hM32_2_4
  have hd4 := hM32_2_3
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_3_6 : (32 : ℝ) * M 3 6 = (red32Tab 3 6).eval := by
  have hd0 := ibp_x 0 6
  have hd1 := hM32_1_6
  have hd2 := hM32_0_7
  have hd3 := hM32_0_6
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 ⊢
  norm_num at hd0 hd1 hd2 hd3 ⊢
  linarith [hd0, hd1, hd2, hd3]
private lemma hM32_4_5 : (32 : ℝ) * M 4 5 = (red32Tab 4 5).eval := by
  have hd0 := ibp_x 1 5
  have hd1 := hM32_2_5
  have hd2 := hM32_1_6
  have hd3 := hM32_1_5
  have hd4 := hM32_0_5
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_5_4 : (32 : ℝ) * M 5 4 = (red32Tab 5 4).eval := by
  have hd0 := ibp_x 2 4
  have hd1 := hM32_3_4
  have hd2 := hM32_2_5
  have hd3 := hM32_2_4
  have hd4 := hM32_1_4
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_6_3 : (32 : ℝ) * M 6 3 = (red32Tab 6 3).eval := by
  have hd0 := ibp_x 3 3
  have hd1 := hM32_4_3
  have hd2 := hM32_3_4
  have hd3 := hM32_3_3
  have hd4 := hM32_2_3
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_7_2 : (32 : ℝ) * M 7 2 = (red32Tab 7 2).eval := by
  have hd0 := ibp_x 4 2
  have hd1 := hM32_5_2
  have hd2 := hM32_4_3
  have hd3 := hM32_4_2
  have hd4 := hM32_3_2
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_8_1 : (32 : ℝ) * M 8 1 = (red32Tab 8 1).eval := by
  have hd0 := ibp_x 5 1
  have hd1 := hM32_6_1
  have hd2 := hM32_5_2
  have hd3 := hM32_5_1
  have hd4 := hM32_4_1
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_9_0 : (32 : ℝ) * M 9 0 = (red32Tab 9 0).eval := by
  have hd0 := ibp_x 6 0
  have hd1 := hM32_7_0
  have hd2 := hM32_6_1
  have hd3 := hM32_6_0
  have hd4 := hM32_5_0
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_0_10 : (32 : ℝ) * M 0 10 = (red32Tab 0 10).eval := by
  have hd0 := ibp_y 0 7
  have hd1 := hM32_1_7
  have hd2 := hM32_0_8
  have hd3 := hM32_0_7
  have hd4 := hM32_0_6
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_1_9 : (32 : ℝ) * M 1 9 = (red32Tab 1 9).eval := by
  have hd0 := ibp_y 1 6
  have hd1 := hM32_2_6
  have hd2 := hM32_1_7
  have hd3 := hM32_1_6
  have hd4 := hM32_1_5
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_2_8 : (32 : ℝ) * M 2 8 = (red32Tab 2 8).eval := by
  have hd0 := ibp_y 2 5
  have hd1 := hM32_3_5
  have hd2 := hM32_2_6
  have hd3 := hM32_2_5
  have hd4 := hM32_2_4
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_3_7 : (32 : ℝ) * M 3 7 = (red32Tab 3 7).eval := by
  have hd0 := ibp_x 0 7
  have hd1 := hM32_1_7
  have hd2 := hM32_0_8
  have hd3 := hM32_0_7
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 ⊢
  norm_num at hd0 hd1 hd2 hd3 ⊢
  linarith [hd0, hd1, hd2, hd3]
private lemma hM32_4_6 : (32 : ℝ) * M 4 6 = (red32Tab 4 6).eval := by
  have hd0 := ibp_x 1 6
  have hd1 := hM32_2_6
  have hd2 := hM32_1_7
  have hd3 := hM32_1_6
  have hd4 := hM32_0_6
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_5_5 : (32 : ℝ) * M 5 5 = (red32Tab 5 5).eval := by
  have hd0 := ibp_x 2 5
  have hd1 := hM32_3_5
  have hd2 := hM32_2_6
  have hd3 := hM32_2_5
  have hd4 := hM32_1_5
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_6_4 : (32 : ℝ) * M 6 4 = (red32Tab 6 4).eval := by
  have hd0 := ibp_x 3 4
  have hd1 := hM32_4_4
  have hd2 := hM32_3_5
  have hd3 := hM32_3_4
  have hd4 := hM32_2_4
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_7_3 : (32 : ℝ) * M 7 3 = (red32Tab 7 3).eval := by
  have hd0 := ibp_x 4 3
  have hd1 := hM32_5_3
  have hd2 := hM32_4_4
  have hd3 := hM32_4_3
  have hd4 := hM32_3_3
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_8_2 : (32 : ℝ) * M 8 2 = (red32Tab 8 2).eval := by
  have hd0 := ibp_x 5 2
  have hd1 := hM32_6_2
  have hd2 := hM32_5_3
  have hd3 := hM32_5_2
  have hd4 := hM32_4_2
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_9_1 : (32 : ℝ) * M 9 1 = (red32Tab 9 1).eval := by
  have hd0 := ibp_x 6 1
  have hd1 := hM32_7_1
  have hd2 := hM32_6_2
  have hd3 := hM32_6_1
  have hd4 := hM32_5_1
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]
private lemma hM32_10_0 : (32 : ℝ) * M 10 0 = (red32Tab 10 0).eval := by
  have hd0 := ibp_x 7 0
  have hd1 := hM32_8_0
  have hd2 := hM32_7_1
  have hd3 := hM32_7_0
  have hd4 := hM32_6_0
  simp only [red32Tab, Z9.eval] at hd0 hd1 hd2 hd3 hd4 ⊢
  norm_num at hd0 hd1 hd2 hd3 hd4 ⊢
  linarith [hd0, hd1, hd2, hd3, hd4]

private lemma M32_eq_red32Tab (i j : ℕ) (hij : i + j ≤ 10) : (32 : ℝ) * M i j = (red32Tab i j).eval := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    · exact hM32_0_0
    · exact hM32_0_1
    · exact hM32_0_2
    · exact hM32_0_3
    · exact hM32_0_4
    · exact hM32_0_5
    · exact hM32_0_6
    · exact hM32_0_7
    · exact hM32_0_8
    · exact hM32_0_9
    · exact hM32_0_10
    · omega
  · rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    · exact hM32_1_0
    · exact hM32_1_1
    · exact hM32_1_2
    · exact hM32_1_3
    · exact hM32_1_4
    · exact hM32_1_5
    · exact hM32_1_6
    · exact hM32_1_7
    · exact hM32_1_8
    · exact hM32_1_9
    · omega
  · rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    · exact hM32_2_0
    · exact hM32_2_1
    · exact hM32_2_2
    · exact hM32_2_3
    · exact hM32_2_4
    · exact hM32_2_5
    · exact hM32_2_6
    · exact hM32_2_7
    · exact hM32_2_8
    · omega
  · rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
    · exact hM32_3_0
    · exact hM32_3_1
    · exact hM32_3_2
    · exact hM32_3_3
    · exact hM32_3_4
    · exact hM32_3_5
    · exact hM32_3_6
    · exact hM32_3_7
    · omega
  · rcases j with _ | _ | _ | _ | _ | _ | _ | j
    · exact hM32_4_0
    · exact hM32_4_1
    · exact hM32_4_2
    · exact hM32_4_3
    · exact hM32_4_4
    · exact hM32_4_5
    · exact hM32_4_6
    · omega
  · rcases j with _ | _ | _ | _ | _ | _ | j
    · exact hM32_5_0
    · exact hM32_5_1
    · exact hM32_5_2
    · exact hM32_5_3
    · exact hM32_5_4
    · exact hM32_5_5
    · omega
  · rcases j with _ | _ | _ | _ | _ | j
    · exact hM32_6_0
    · exact hM32_6_1
    · exact hM32_6_2
    · exact hM32_6_3
    · exact hM32_6_4
    · omega
  · rcases j with _ | _ | _ | _ | j
    · exact hM32_7_0
    · exact hM32_7_1
    · exact hM32_7_2
    · exact hM32_7_3
    · omega
  · rcases j with _ | _ | _ | j
    · exact hM32_8_0
    · exact hM32_8_1
    · exact hM32_8_2
    · omega
  · rcases j with _ | _ | j
    · exact hM32_9_0
    · exact hM32_9_1
    · omega
  · rcases j with _ | j
    · exact hM32_10_0
    · omega
  · omega

private def sumZ32Inner (a : Fin 21) (L2 : List (Fin 21)) (p : Fin 21 → ℤ) : Z9 :=
  L2.foldr (fun b acc =>
    ((red32Tab ((exps a).1 + (exps b).1) ((exps a).2 + (exps b).2)).smul (p a * p b)).add acc) Z9.zero

private lemma sumZ32Inner_eval (a : Fin 21) (L2 : List (Fin 21)) (p : Fin 21 → ℤ) :
    (sumZ32Inner a L2 p).eval =
      (32 : ℝ) * (p a : ℝ) * (Z⁻¹ * ∫ r : ℝ × ℝ,
        (r.1 ^ (exps a).1 * r.2 ^ (exps a).2) * evalPolyList21 L2 p r.1 r.2 * rho r.1 r.2) := by
  induction L2 with
  | nil => simp [sumZ32Inner, Z9.eval_zero, evalPolyList21]
  | cons b tl ih =>
    have hstep : sumZ32Inner a (b :: tl) p =
        ((red32Tab ((exps a).1 + (exps b).1) ((exps a).2 + (exps b).2)).smul (p a * p b)).add (sumZ32Inner a tl p) := rfl
    have hdeg : ((exps a).1 + (exps b).1) + ((exps a).2 + (exps b).2) ≤ 10 := by
      have ha := exps_deg_le a; have hb := exps_deg_le b; omega
    rw [hstep, Z9.eval_add, Z9.eval_smul, ih, ← M32_eq_red32Tab _ _ hdeg]
    have h1 := (integrable_monomial_2d ((exps a).1 + (exps b).1) ((exps a).2 + (exps b).2)).const_mul (p b : ℝ)
    have h2 := integrable_evalPolyList21_mul tl p (exps a).1 (exps a).2
    have hfun : (fun r : ℝ × ℝ =>
        (r.1 ^ (exps a).1 * r.2 ^ (exps a).2) * evalPolyList21 (b :: tl) p r.1 r.2 * rho r.1 r.2) =
        fun r => (p b : ℝ) * (r.1 ^ ((exps a).1 + (exps b).1) * r.2 ^ ((exps a).2 + (exps b).2) * rho r.1 r.2) +
          ((r.1 ^ (exps a).1 * r.2 ^ (exps a).2) * evalPolyList21 tl p r.1 r.2 * rho r.1 r.2) := by
      funext r; dsimp only [evalPolyList21, List.foldr]; simp only [pow_add]; ring
    rw [hfun, integral_add h1 h2, integral_const_mul]
    simp only [M, Int.cast_mul]
    ring

private def sumZ32Aux (L1 L2 : List (Fin 21)) (p : Fin 21 → ℤ) : Z9 :=
  L1.foldr (fun a acc => (sumZ32Inner a L2 p).add acc) Z9.zero

private lemma sumZ32Aux_eval (L1 L2 : List (Fin 21)) (p : Fin 21 → ℤ) :
    (sumZ32Aux L1 L2 p).eval =
      (32 : ℝ) * Z⁻¹ * ∫ r : ℝ × ℝ, evalPolyList21 L1 p r.1 r.2 * evalPolyList21 L2 p r.1 r.2 * rho r.1 r.2 := by
  induction L1 with
  | nil => simp [sumZ32Aux, Z9.eval_zero, evalPolyList21]
  | cons a tl ih =>
    have hstep : sumZ32Aux (a :: tl) L2 p = (sumZ32Inner a L2 p).add (sumZ32Aux tl L2 p) := rfl
    rw [hstep, Z9.eval_add, sumZ32Inner_eval, ih]
    have h1 := (integrable_evalPolyList21_mul L2 p (exps a).1 (exps a).2).const_mul (p a : ℝ)
    have h2 := integrable_evalPolyList21_sq tl L2 p
    have hfun : (fun r : ℝ × ℝ =>
        evalPolyList21 (a :: tl) p r.1 r.2 * evalPolyList21 L2 p r.1 r.2 * rho r.1 r.2) =
        fun r => (p a : ℝ) * ((r.1 ^ (exps a).1 * r.2 ^ (exps a).2) * evalPolyList21 L2 p r.1 r.2 * rho r.1 r.2) +
          (evalPolyList21 tl p r.1 r.2 * evalPolyList21 L2 p r.1 r.2 * rho r.1 r.2) := by
      funext r; dsimp only [evalPolyList21, List.foldr]; ring
    rw [hfun, integral_add h1 h2, integral_const_mul]
    ring

private def sumZ32 (p : Fin 21 → ℤ) : Z9 := sumZ32Aux fin21List fin21List p

private lemma sumZ32_nonneg (p : Fin 21 → ℤ) : 0 ≤ (sumZ32 p).eval := by
  unfold sumZ32
  rw [sumZ32Aux_eval]
  have hint : 0 ≤ ∫ r : ℝ × ℝ, evalPolyList21 fin21List p r.1 r.2 * evalPolyList21 fin21List p r.1 r.2 * rho r.1 r.2 := by
    refine integral_nonneg fun r => ?_
    exact mul_nonneg (mul_self_nonneg _) (rho_pos r.1 r.2).le
  exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr Z_pos.le)) hint

private def certPoly : Fin 14 → Fin 21 → ℤ
  | 0 => ![1, 5, 5, -1, 1, -8, 3, 1, -49, -2, 0, -6, 10, 0, 4, 1, 8, -27, 10, 50, -9]
  | 1 => ![1, 7, -13, -11, 7, -3, -6, -10, -26, 50, 43, -42, -1, 7, 0, -28, 30, 7, 10, 17, -34]
  | 2 => ![-1, -5, -2, 24, -14, 4, -27, 48, 8, -1, -17, -50, 42, 7, -7, 24, 15, -37, 0, -10, 1]
  | 3 => ![1, 4, -11, 2, -6, -1, 3, -11, -29, 50, -16, 11, 17, -7, 0, 12, -9, -19, 35, 12, -33]
  | 4 => ![-1, -4, -16, 11, 3, 2, 11, -34, 31, 50, -28, 15, -22, 9, -2, 5, 19, 13, -11, -19, -25]
  | 5 => ![-1, -6, 9, 19, -10, 2, 0, 3, 23, -35, -50, 47, -22, 10, -2, 33, -27, 7, -23, -4, 21]
  | 6 => ![0, -7, 10, 6, 2, -5, 7, -9, 50, -47, -37, 44, 2, -17, 8, 25, -20, -22, 10, -39, 35]
  | 7 => ![0, -5, 11, -17, 19, -3, 21, -27, 48, -50, 34, -28, 4, -11, 4, -36, 49, -36, 18, -34, 34]
  | 8 => ![-1, -4, 15, 26, -12, 1, -2, 19, -28, -36, -50, -21, 43, -3, -2, 29, 20, -40, 2, 22, 17]
  | 9 => ![1, -6, 4, -2, -4, -5, 3, 5, 44, -25, -16, 29, 19, -20, 8, 16, -30, -18, 24, -50, 23]
  | 10 => ![0, 5, -3, 0, -1, 5, 10, -10, -50, 27, -11, 7, 11, -6, -5, 4, -1, -20, 25, 38, -23]
  | 11 => ![-1, 4, -2, 0, 4, 2, -14, 10, -15, 7, 32, -50, -6, 18, -5, -20, 40, 8, -29, 25, -8]
  | 12 => ![1, -8, 5, 2, -6, -4, 4, 2, 50, -28, -14, 30, -12, 2, 4, 9, -22, 9, -7, -40, 23]
  | 13 => ![1, -3, 2, -4, 8, -8, -14, 13, 44, -24, 32, -50, 16, -2, 6, -17, 34, -8, -10, -38, 21]

private def certVZ : Fin 14 → Z9
  | 0 => ⟨-142346, 159022, -90894, 434446, -315330, -40304, 506764, -93080, 308⟩
  | 1 => ⟨349253, 475358, -1000710, -2711634, 6789736, -3075050, -2820204, 3420384, 653468⟩
  | 2 => ⟨324917, 1377792, 300710, -4119820, 1332826, 2212448, -3132872, -2841464, -360540⟩
  | 3 => ⟨248394, -1096590, 584122, 633870, -828666, 224280, -214056, 368160, -116536⟩
  | 4 => ⟨531765, -1219274, -275402, -1075250, 2899246, -1447862, 1481564, -653744, 1204592⟩
  | 5 => ⟨7425245, -17731236, 10452258, -6410354, 10902628, -5696802, -11794088, 11838496, 1594764⟩
  | 6 => ⟨-3372545, 8228184, -4466104, 2717376, -4061538, 2601754, 1969056, -2931200, -1591448⟩
  | 7 => ⟨24017540, -88375132, 65802408, 38778122, -72671294, 23515222, -35082172, 41268912, -24238612⟩
  | 8 => ⟨-934097, 3896438, -2415076, -1926340, 3127880, 413118, -2167532, -704992, -1945284⟩
  | 9 => ⟨-577344, 138260, 694264, 3051916, -4944562, 1711204, -67604, 1168440, -1803728⟩
  | 10 => ⟨377235, -1379526, 959024, 599604, -1262880, 312550, 8280, 144736, -24808⟩
  | 11 => ⟨175891, -370520, -329672, -351434, 2256142, -1745748, 415036, 1260488, 891448⟩
  | 12 => ⟨-750509, 2482560, -1584386, -553592, 942694, -208708, 627260, -789328, 185240⟩
  | 13 => ⟨10946081, -32557418, 21440724, 2646188, -5834752, -760434, -13257228, 16355360, -1907508⟩

private def certV (r : Fin 14) : Q9 := (certVZ r).toQ9

private lemma certVZ_eq_sumZ32 (r : Fin 14) : sumZ32 (certPoly r) = certVZ r := by
  fin_cases r <;> rfl

private lemma certV_nonneg (r : Fin 14) : 0 ≤ (certV r).eval := by
  rw [certV, Z9.eval_toQ9, ← certVZ_eq_sumZ32 r]
  exact sumZ32_nonneg (certPoly r)

private def targetQ_L_lb : Q9 := ⟨((2708287 : ℚ) / 62500), ((-5347 : ℚ) / 50), ((78017 : ℚ) / 1250), ((-796 : ℚ) / 25), ((1594 : ℚ) / 25), ((-599 : ℚ) / 20), (-96 : ℚ), (90 : ℚ), (0 : ℚ)⟩
private lemma farkas_L_lb : (((1436746847579935507160072575866267141890975642933 : ℚ) / 129523838631849838435287530816572389098520058375000) : ℝ) ≤ targetQ_L_lb.eval := by
  have hq : targetQ_L_lb.add (Q9.const (-((1436746847579935507160072575866267141890975642933 : ℚ) / 129523838631849838435287530816572389098520058375000))) =
      ((((((((certV 1).smul ((139841739106789276738489096926132249130395239 : ℚ) / 15542860635821980612234503697988686691822407005000)).add ((certV 2).smul ((100579819450212614583017872252997733507724751 : ℚ) / 31085721271643961224469007395977373383644814010000))).add ((certV 3).smul ((264464127960565062633568052507968892959388729 : ℚ) / 10361907090547987074823002465325791127881604670000))).add ((certV 5).smul ((7695880235922182145741532879939067498117999 : ℚ) / 1942857579477747576529312962248585836477800875625))).add ((certV 6).smul ((56192984003058711808827943488010682185756037 : ℚ) / 31085721271643961224469007395977373383644814010000))).add ((certV 7).smul ((814149111408650179383169967595976324675121 : ℚ) / 3108572127164396122446900739597737338364481401000))).add ((certV 11).smul ((58120230307854008890444194300695078345818441 : ℚ) / 31085721271643961224469007395977373383644814010000))).add ((certV 13).smul ((1620616113966779506321376733579530080310317 : ℚ) / 6217144254328792244893801479195474676728962802000)) := by
    dsimp only [targetQ_L_lb, Q9.const, Q9.add, Q9.smul, certV, certVZ, Z9.toQ9]
    congr 1 <;> norm_num
  have hpos : 0 ≤ (((((((((certV 1).smul ((139841739106789276738489096926132249130395239 : ℚ) / 15542860635821980612234503697988686691822407005000)).add ((certV 2).smul ((100579819450212614583017872252997733507724751 : ℚ) / 31085721271643961224469007395977373383644814010000))).add ((certV 3).smul ((264464127960565062633568052507968892959388729 : ℚ) / 10361907090547987074823002465325791127881604670000))).add ((certV 5).smul ((7695880235922182145741532879939067498117999 : ℚ) / 1942857579477747576529312962248585836477800875625))).add ((certV 6).smul ((56192984003058711808827943488010682185756037 : ℚ) / 31085721271643961224469007395977373383644814010000))).add ((certV 7).smul ((814149111408650179383169967595976324675121 : ℚ) / 3108572127164396122446900739597737338364481401000))).add ((certV 11).smul ((58120230307854008890444194300695078345818441 : ℚ) / 31085721271643961224469007395977373383644814010000))).add ((certV 13).smul ((1620616113966779506321376733579530080310317 : ℚ) / 6217144254328792244893801479195474676728962802000))).eval := by
    simp only [Q9.eval_add, Q9.eval_smul]
    have hw0 : (0 : ℝ) ≤ (((139841739106789276738489096926132249130395239 : ℚ) / 15542860635821980612234503697988686691822407005000) : ℝ) * (certV 1).eval := mul_nonneg (by norm_num) (certV_nonneg 1)
    have hw1 : (0 : ℝ) ≤ (((100579819450212614583017872252997733507724751 : ℚ) / 31085721271643961224469007395977373383644814010000) : ℝ) * (certV 2).eval := mul_nonneg (by norm_num) (certV_nonneg 2)
    have hw2 : (0 : ℝ) ≤ (((264464127960565062633568052507968892959388729 : ℚ) / 10361907090547987074823002465325791127881604670000) : ℝ) * (certV 3).eval := mul_nonneg (by norm_num) (certV_nonneg 3)
    have hw3 : (0 : ℝ) ≤ (((7695880235922182145741532879939067498117999 : ℚ) / 1942857579477747576529312962248585836477800875625) : ℝ) * (certV 5).eval := mul_nonneg (by norm_num) (certV_nonneg 5)
    have hw4 : (0 : ℝ) ≤ (((56192984003058711808827943488010682185756037 : ℚ) / 31085721271643961224469007395977373383644814010000) : ℝ) * (certV 6).eval := mul_nonneg (by norm_num) (certV_nonneg 6)
    have hw5 : (0 : ℝ) ≤ (((814149111408650179383169967595976324675121 : ℚ) / 3108572127164396122446900739597737338364481401000) : ℝ) * (certV 7).eval := mul_nonneg (by norm_num) (certV_nonneg 7)
    have hw6 : (0 : ℝ) ≤ (((58120230307854008890444194300695078345818441 : ℚ) / 31085721271643961224469007395977373383644814010000) : ℝ) * (certV 11).eval := mul_nonneg (by norm_num) (certV_nonneg 11)
    have hw7 : (0 : ℝ) ≤ (((1620616113966779506321376733579530080310317 : ℚ) / 6217144254328792244893801479195474676728962802000) : ℝ) * (certV 13).eval := mul_nonneg (by norm_num) (certV_nonneg 13)
    linarith [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  rw [← hq, Q9.eval_add, Q9.eval_const] at hpos
  push_cast at hpos
  linarith

private def targetQ_dU_lb : Q9 := ⟨((33 : ℚ) / 25), (-4 : ℚ), (5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩
private lemma farkas_dU_lb : (((-2594134637384587105227440411445161478144259377 : ℚ) / 236665811710114375177457430269196340889088226400) : ℝ) ≤ targetQ_dU_lb.eval := by
  have hq : targetQ_dU_lb.add (Q9.const (-((-2594134637384587105227440411445161478144259377 : ℚ) / 236665811710114375177457430269196340889088226400))) =
      ((((((((certV 0).smul ((64209938076689444890636663284592168163063 : ℚ) / 2366658117101143751774574302691963408890882264)).add ((certV 2).smul ((4012364807714820209349359768887119629135 : ℚ) / 1183329058550571875887287151345981704445441132))).add ((certV 4).smul ((785999387420579863899676246011188580301 : ℚ) / 4733316234202287503549148605383926817781764528))).add ((certV 7).smul ((100517058540893181713420834488430808585 : ℚ) / 1183329058550571875887287151345981704445441132))).add ((certV 8).smul ((5203730728280243482145630203897596110441 : ℚ) / 18933264936809150014196594421535707271127058112))).add ((certV 9).smul ((1525397627148407549727089719122869373963 : ℚ) / 4733316234202287503549148605383926817781764528))).add ((certV 11).smul ((23654726268060770763662011073419427547299 : ℚ) / 4733316234202287503549148605383926817781764528))).add ((certV 13).smul ((2640484692946193036682143289336375319011 : ℚ) / 18933264936809150014196594421535707271127058112)) := by
    dsimp only [targetQ_dU_lb, Q9.const, Q9.add, Q9.smul, certV, certVZ, Z9.toQ9]
    congr 1 <;> norm_num
  have hpos : 0 ≤ (((((((((certV 0).smul ((64209938076689444890636663284592168163063 : ℚ) / 2366658117101143751774574302691963408890882264)).add ((certV 2).smul ((4012364807714820209349359768887119629135 : ℚ) / 1183329058550571875887287151345981704445441132))).add ((certV 4).smul ((785999387420579863899676246011188580301 : ℚ) / 4733316234202287503549148605383926817781764528))).add ((certV 7).smul ((100517058540893181713420834488430808585 : ℚ) / 1183329058550571875887287151345981704445441132))).add ((certV 8).smul ((5203730728280243482145630203897596110441 : ℚ) / 18933264936809150014196594421535707271127058112))).add ((certV 9).smul ((1525397627148407549727089719122869373963 : ℚ) / 4733316234202287503549148605383926817781764528))).add ((certV 11).smul ((23654726268060770763662011073419427547299 : ℚ) / 4733316234202287503549148605383926817781764528))).add ((certV 13).smul ((2640484692946193036682143289336375319011 : ℚ) / 18933264936809150014196594421535707271127058112))).eval := by
    simp only [Q9.eval_add, Q9.eval_smul]
    have hw0 : (0 : ℝ) ≤ (((64209938076689444890636663284592168163063 : ℚ) / 2366658117101143751774574302691963408890882264) : ℝ) * (certV 0).eval := mul_nonneg (by norm_num) (certV_nonneg 0)
    have hw1 : (0 : ℝ) ≤ (((4012364807714820209349359768887119629135 : ℚ) / 1183329058550571875887287151345981704445441132) : ℝ) * (certV 2).eval := mul_nonneg (by norm_num) (certV_nonneg 2)
    have hw2 : (0 : ℝ) ≤ (((785999387420579863899676246011188580301 : ℚ) / 4733316234202287503549148605383926817781764528) : ℝ) * (certV 4).eval := mul_nonneg (by norm_num) (certV_nonneg 4)
    have hw3 : (0 : ℝ) ≤ (((100517058540893181713420834488430808585 : ℚ) / 1183329058550571875887287151345981704445441132) : ℝ) * (certV 7).eval := mul_nonneg (by norm_num) (certV_nonneg 7)
    have hw4 : (0 : ℝ) ≤ (((5203730728280243482145630203897596110441 : ℚ) / 18933264936809150014196594421535707271127058112) : ℝ) * (certV 8).eval := mul_nonneg (by norm_num) (certV_nonneg 8)
    have hw5 : (0 : ℝ) ≤ (((1525397627148407549727089719122869373963 : ℚ) / 4733316234202287503549148605383926817781764528) : ℝ) * (certV 9).eval := mul_nonneg (by norm_num) (certV_nonneg 9)
    have hw6 : (0 : ℝ) ≤ (((23654726268060770763662011073419427547299 : ℚ) / 4733316234202287503549148605383926817781764528) : ℝ) * (certV 11).eval := mul_nonneg (by norm_num) (certV_nonneg 11)
    have hw7 : (0 : ℝ) ≤ (((2640484692946193036682143289336375319011 : ℚ) / 18933264936809150014196594421535707271127058112) : ℝ) * (certV 13).eval := mul_nonneg (by norm_num) (certV_nonneg 13)
    linarith [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  rw [← hq, Q9.eval_add, Q9.eval_const] at hpos
  push_cast at hpos
  linarith

private def targetQ_dU_ub : Q9 := ⟨((-33 : ℚ) / 25), (4 : ℚ), (-5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩
private lemma farkas_dU_ub : (((-177475928817010589718216949575056115797577047 : ℚ) / 6157239170671374009418617386965524655720294600) : ℝ) ≤ targetQ_dU_ub.eval := by
  have hq : targetQ_dU_ub.add (Q9.const (-((-177475928817010589718216949575056115797577047 : ℚ) / 6157239170671374009418617386965524655720294600))) =
      ((((((((certV 2).smul ((58972341228401679017909519413813350321 : ℚ) / 61572391706713740094186173869655246557202946)).add ((certV 3).smul ((1356854822691277673507001313779531545657 : ℚ) / 61572391706713740094186173869655246557202946))).add ((certV 4).smul ((133754638451054034744951501624695529440 : ℚ) / 30786195853356870047093086934827623278601473))).add ((certV 8).smul ((656449226090357565945534733183896087699 : ℚ) / 492579133653709920753489390957241972457623568))).add ((certV 9).smul ((59159387820265524494743587536086891425 : ℚ) / 30786195853356870047093086934827623278601473))).add ((certV 10).smul ((1597793956844868355948584346961708976089 : ℚ) / 123144783413427480188372347739310493114405892))).add ((certV 12).smul ((4481950011597856895839067758105255900963 : ℚ) / 123144783413427480188372347739310493114405892))).add ((certV 13).smul ((692492934667124088977541500081462711145 : ℚ) / 492579133653709920753489390957241972457623568)) := by
    dsimp only [targetQ_dU_ub, Q9.const, Q9.add, Q9.smul, certV, certVZ, Z9.toQ9]
    congr 1 <;> norm_num
  have hpos : 0 ≤ (((((((((certV 2).smul ((58972341228401679017909519413813350321 : ℚ) / 61572391706713740094186173869655246557202946)).add ((certV 3).smul ((1356854822691277673507001313779531545657 : ℚ) / 61572391706713740094186173869655246557202946))).add ((certV 4).smul ((133754638451054034744951501624695529440 : ℚ) / 30786195853356870047093086934827623278601473))).add ((certV 8).smul ((656449226090357565945534733183896087699 : ℚ) / 492579133653709920753489390957241972457623568))).add ((certV 9).smul ((59159387820265524494743587536086891425 : ℚ) / 30786195853356870047093086934827623278601473))).add ((certV 10).smul ((1597793956844868355948584346961708976089 : ℚ) / 123144783413427480188372347739310493114405892))).add ((certV 12).smul ((4481950011597856895839067758105255900963 : ℚ) / 123144783413427480188372347739310493114405892))).add ((certV 13).smul ((692492934667124088977541500081462711145 : ℚ) / 492579133653709920753489390957241972457623568))).eval := by
    simp only [Q9.eval_add, Q9.eval_smul]
    have hw0 : (0 : ℝ) ≤ (((58972341228401679017909519413813350321 : ℚ) / 61572391706713740094186173869655246557202946) : ℝ) * (certV 2).eval := mul_nonneg (by norm_num) (certV_nonneg 2)
    have hw1 : (0 : ℝ) ≤ (((1356854822691277673507001313779531545657 : ℚ) / 61572391706713740094186173869655246557202946) : ℝ) * (certV 3).eval := mul_nonneg (by norm_num) (certV_nonneg 3)
    have hw2 : (0 : ℝ) ≤ (((133754638451054034744951501624695529440 : ℚ) / 30786195853356870047093086934827623278601473) : ℝ) * (certV 4).eval := mul_nonneg (by norm_num) (certV_nonneg 4)
    have hw3 : (0 : ℝ) ≤ (((656449226090357565945534733183896087699 : ℚ) / 492579133653709920753489390957241972457623568) : ℝ) * (certV 8).eval := mul_nonneg (by norm_num) (certV_nonneg 8)
    have hw4 : (0 : ℝ) ≤ (((59159387820265524494743587536086891425 : ℚ) / 30786195853356870047093086934827623278601473) : ℝ) * (certV 9).eval := mul_nonneg (by norm_num) (certV_nonneg 9)
    have hw5 : (0 : ℝ) ≤ (((1597793956844868355948584346961708976089 : ℚ) / 123144783413427480188372347739310493114405892) : ℝ) * (certV 10).eval := mul_nonneg (by norm_num) (certV_nonneg 10)
    have hw6 : (0 : ℝ) ≤ (((4481950011597856895839067758105255900963 : ℚ) / 123144783413427480188372347739310493114405892) : ℝ) * (certV 12).eval := mul_nonneg (by norm_num) (certV_nonneg 12)
    have hw7 : (0 : ℝ) ≤ (((692492934667124088977541500081462711145 : ℚ) / 492579133653709920753489390957241972457623568) : ℝ) * (certV 13).eval := mul_nonneg (by norm_num) (certV_nonneg 13)
    linarith [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  rw [← hq, Q9.eval_add, Q9.eval_const] at hpos
  push_cast at hpos
  linarith

private def targetQ_dW_lb : Q9 := ⟨((-67 : ℚ) / 100), (2 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩
private lemma farkas_dW_lb : (((-39585098959490375390298514569689085891437677 : ℚ) / 9550663898899962296566411636763215177992198100) : ℝ) ≤ targetQ_dW_lb.eval := by
  have hq : targetQ_dW_lb.add (Q9.const (-((-39585098959490375390298514569689085891437677 : ℚ) / 9550663898899962296566411636763215177992198100))) =
      ((((((((certV 0).smul ((32456091836981678519216572265552079889 : ℚ) / 95506638988999622965664116367632151779921981)).add ((certV 2).smul ((45798436971097616836076707881750841181 : ℚ) / 191013277977999245931328232735264303559843962))).add ((certV 5).smul ((6849152372300343537302393872978859015 : ℚ) / 191013277977999245931328232735264303559843962))).add ((certV 6).smul ((49300405641818645675207276411093938639 : ℚ) / 191013277977999245931328232735264303559843962))).add ((certV 7).smul ((2522268754271038020916362840707654527 : ℚ) / 95506638988999622965664116367632151779921981))).add ((certV 10).smul ((91998411347281414596534673151696868091 : ℚ) / 95506638988999622965664116367632151779921981))).add ((certV 11).smul ((170646861966006464027305832328130491979 : ℚ) / 191013277977999245931328232735264303559843962))).add ((certV 12).smul ((317117267315493522978801312020702038181 : ℚ) / 191013277977999245931328232735264303559843962)) := by
    dsimp only [targetQ_dW_lb, Q9.const, Q9.add, Q9.smul, certV, certVZ, Z9.toQ9]
    congr 1 <;> norm_num
  have hpos : 0 ≤ (((((((((certV 0).smul ((32456091836981678519216572265552079889 : ℚ) / 95506638988999622965664116367632151779921981)).add ((certV 2).smul ((45798436971097616836076707881750841181 : ℚ) / 191013277977999245931328232735264303559843962))).add ((certV 5).smul ((6849152372300343537302393872978859015 : ℚ) / 191013277977999245931328232735264303559843962))).add ((certV 6).smul ((49300405641818645675207276411093938639 : ℚ) / 191013277977999245931328232735264303559843962))).add ((certV 7).smul ((2522268754271038020916362840707654527 : ℚ) / 95506638988999622965664116367632151779921981))).add ((certV 10).smul ((91998411347281414596534673151696868091 : ℚ) / 95506638988999622965664116367632151779921981))).add ((certV 11).smul ((170646861966006464027305832328130491979 : ℚ) / 191013277977999245931328232735264303559843962))).add ((certV 12).smul ((317117267315493522978801312020702038181 : ℚ) / 191013277977999245931328232735264303559843962))).eval := by
    simp only [Q9.eval_add, Q9.eval_smul]
    have hw0 : (0 : ℝ) ≤ (((32456091836981678519216572265552079889 : ℚ) / 95506638988999622965664116367632151779921981) : ℝ) * (certV 0).eval := mul_nonneg (by norm_num) (certV_nonneg 0)
    have hw1 : (0 : ℝ) ≤ (((45798436971097616836076707881750841181 : ℚ) / 191013277977999245931328232735264303559843962) : ℝ) * (certV 2).eval := mul_nonneg (by norm_num) (certV_nonneg 2)
    have hw2 : (0 : ℝ) ≤ (((6849152372300343537302393872978859015 : ℚ) / 191013277977999245931328232735264303559843962) : ℝ) * (certV 5).eval := mul_nonneg (by norm_num) (certV_nonneg 5)
    have hw3 : (0 : ℝ) ≤ (((49300405641818645675207276411093938639 : ℚ) / 191013277977999245931328232735264303559843962) : ℝ) * (certV 6).eval := mul_nonneg (by norm_num) (certV_nonneg 6)
    have hw4 : (0 : ℝ) ≤ (((2522268754271038020916362840707654527 : ℚ) / 95506638988999622965664116367632151779921981) : ℝ) * (certV 7).eval := mul_nonneg (by norm_num) (certV_nonneg 7)
    have hw5 : (0 : ℝ) ≤ (((91998411347281414596534673151696868091 : ℚ) / 95506638988999622965664116367632151779921981) : ℝ) * (certV 10).eval := mul_nonneg (by norm_num) (certV_nonneg 10)
    have hw6 : (0 : ℝ) ≤ (((170646861966006464027305832328130491979 : ℚ) / 191013277977999245931328232735264303559843962) : ℝ) * (certV 11).eval := mul_nonneg (by norm_num) (certV_nonneg 11)
    have hw7 : (0 : ℝ) ≤ (((317117267315493522978801312020702038181 : ℚ) / 191013277977999245931328232735264303559843962) : ℝ) * (certV 12).eval := mul_nonneg (by norm_num) (certV_nonneg 12)
    linarith [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  rw [← hq, Q9.eval_add, Q9.eval_const] at hpos
  push_cast at hpos
  linarith

private def targetQ_dW_ub : Q9 := ⟨((67 : ℚ) / 100), (-2 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩
private lemma farkas_dW_ub : (((3620170570645598796167981619290525495149261243 : ℚ) / 1398988990869573769539022520299089124001549507900) : ℝ) ≤ targetQ_dW_ub.eval := by
  have hq : targetQ_dW_ub.add (Q9.const (-((3620170570645598796167981619290525495149261243 : ℚ) / 1398988990869573769539022520299089124001549507900))) =
      ((((((((certV 0).smul ((1297577105439862605115258524881697134109 : ℚ) / 27979779817391475390780450405981782480030990158)).add ((certV 2).smul ((1898821093168275459535426242477930298101 : ℚ) / 27979779817391475390780450405981782480030990158))).add ((certV 4).smul ((15500304050537700627200724644198527455925 : ℚ) / 27979779817391475390780450405981782480030990158))).add ((certV 6).smul ((231428374892836749541950704101244284511 : ℚ) / 27979779817391475390780450405981782480030990158))).add ((certV 7).smul ((166545324669553227736461191280736198052 : ℚ) / 13989889908695737695390225202990891240015495079))).add ((certV 8).smul ((1491346645596115468251617146657251648332 : ℚ) / 13989889908695737695390225202990891240015495079))).add ((certV 9).smul ((916863306491802661401123516338443298888 : ℚ) / 13989889908695737695390225202990891240015495079))).add ((certV 10).smul ((8780436687570582682234736109545812763522 : ℚ) / 13989889908695737695390225202990891240015495079)) := by
    dsimp only [targetQ_dW_ub, Q9.const, Q9.add, Q9.smul, certV, certVZ, Z9.toQ9]
    congr 1 <;> norm_num
  have hpos : 0 ≤ (((((((((certV 0).smul ((1297577105439862605115258524881697134109 : ℚ) / 27979779817391475390780450405981782480030990158)).add ((certV 2).smul ((1898821093168275459535426242477930298101 : ℚ) / 27979779817391475390780450405981782480030990158))).add ((certV 4).smul ((15500304050537700627200724644198527455925 : ℚ) / 27979779817391475390780450405981782480030990158))).add ((certV 6).smul ((231428374892836749541950704101244284511 : ℚ) / 27979779817391475390780450405981782480030990158))).add ((certV 7).smul ((166545324669553227736461191280736198052 : ℚ) / 13989889908695737695390225202990891240015495079))).add ((certV 8).smul ((1491346645596115468251617146657251648332 : ℚ) / 13989889908695737695390225202990891240015495079))).add ((certV 9).smul ((916863306491802661401123516338443298888 : ℚ) / 13989889908695737695390225202990891240015495079))).add ((certV 10).smul ((8780436687570582682234736109545812763522 : ℚ) / 13989889908695737695390225202990891240015495079))).eval := by
    simp only [Q9.eval_add, Q9.eval_smul]
    have hw0 : (0 : ℝ) ≤ (((1297577105439862605115258524881697134109 : ℚ) / 27979779817391475390780450405981782480030990158) : ℝ) * (certV 0).eval := mul_nonneg (by norm_num) (certV_nonneg 0)
    have hw1 : (0 : ℝ) ≤ (((1898821093168275459535426242477930298101 : ℚ) / 27979779817391475390780450405981782480030990158) : ℝ) * (certV 2).eval := mul_nonneg (by norm_num) (certV_nonneg 2)
    have hw2 : (0 : ℝ) ≤ (((15500304050537700627200724644198527455925 : ℚ) / 27979779817391475390780450405981782480030990158) : ℝ) * (certV 4).eval := mul_nonneg (by norm_num) (certV_nonneg 4)
    have hw3 : (0 : ℝ) ≤ (((231428374892836749541950704101244284511 : ℚ) / 27979779817391475390780450405981782480030990158) : ℝ) * (certV 6).eval := mul_nonneg (by norm_num) (certV_nonneg 6)
    have hw4 : (0 : ℝ) ≤ (((166545324669553227736461191280736198052 : ℚ) / 13989889908695737695390225202990891240015495079) : ℝ) * (certV 7).eval := mul_nonneg (by norm_num) (certV_nonneg 7)
    have hw5 : (0 : ℝ) ≤ (((1491346645596115468251617146657251648332 : ℚ) / 13989889908695737695390225202990891240015495079) : ℝ) * (certV 8).eval := mul_nonneg (by norm_num) (certV_nonneg 8)
    have hw6 : (0 : ℝ) ≤ (((916863306491802661401123516338443298888 : ℚ) / 13989889908695737695390225202990891240015495079) : ℝ) * (certV 9).eval := mul_nonneg (by norm_num) (certV_nonneg 9)
    have hw7 : (0 : ℝ) ≤ (((8780436687570582682234736109545812763522 : ℚ) / 13989889908695737695390225202990891240015495079) : ℝ) * (certV 10).eval := mul_nonneg (by norm_num) (certV_nonneg 10)
    linarith [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  rw [← hq, Q9.eval_add, Q9.eval_const] at hpos
  push_cast at hpos
  linarith

private def targetQ_U2_lb : Q9 := ⟨((1089 : ℚ) / 625), ((-264 : ℚ) / 25), ((66 : ℚ) / 5), (16 : ℚ), (-40 : ℚ), (25 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩
private lemma farkas_U2_lb : (((398285588190623170585782740404479998056754023923 : ℚ) / 105723141563917583114735266322676120906677270000) : ℝ) ≤ targetQ_U2_lb.eval := by
  have hq : targetQ_U2_lb.add (Q9.const (-((398285588190623170585782740404479998056754023923 : ℚ) / 105723141563917583114735266322676120906677270000))) =
      ((((((((certV 0).smul ((57072791105857122126229213307168630198851 : ℚ) / 8457851325113406649178821305814089672534181600)).add ((certV 2).smul ((41799381103724750545685293679210109079487 : ℚ) / 845785132511340664917882130581408967253418160))).add ((certV 4).smul ((471359104895116684874137751943809940785713 : ℚ) / 8457851325113406649178821305814089672534181600))).add ((certV 6).smul ((137080042308711704394414527954821043868849 : ℚ) / 4228925662556703324589410652907044836267090800))).add ((certV 7).smul ((10789600445629516317849709238470187847263 : ℚ) / 8457851325113406649178821305814089672534181600))).add ((certV 9).smul ((89037231229372219331448367169160331791891 : ℚ) / 2114462831278351662294705326453522418133545400))).add ((certV 10).smul ((384018562570522489041714003103113806418871 : ℚ) / 4228925662556703324589410652907044836267090800))).add ((certV 11).smul ((1056905409572775783154459059759352262361483 : ℚ) / 8457851325113406649178821305814089672534181600)) := by
    dsimp only [targetQ_U2_lb, Q9.const, Q9.add, Q9.smul, certV, certVZ, Z9.toQ9]
    congr 1 <;> norm_num
  have hpos : 0 ≤ (((((((((certV 0).smul ((57072791105857122126229213307168630198851 : ℚ) / 8457851325113406649178821305814089672534181600)).add ((certV 2).smul ((41799381103724750545685293679210109079487 : ℚ) / 845785132511340664917882130581408967253418160))).add ((certV 4).smul ((471359104895116684874137751943809940785713 : ℚ) / 8457851325113406649178821305814089672534181600))).add ((certV 6).smul ((137080042308711704394414527954821043868849 : ℚ) / 4228925662556703324589410652907044836267090800))).add ((certV 7).smul ((10789600445629516317849709238470187847263 : ℚ) / 8457851325113406649178821305814089672534181600))).add ((certV 9).smul ((89037231229372219331448367169160331791891 : ℚ) / 2114462831278351662294705326453522418133545400))).add ((certV 10).smul ((384018562570522489041714003103113806418871 : ℚ) / 4228925662556703324589410652907044836267090800))).add ((certV 11).smul ((1056905409572775783154459059759352262361483 : ℚ) / 8457851325113406649178821305814089672534181600))).eval := by
    simp only [Q9.eval_add, Q9.eval_smul]
    have hw0 : (0 : ℝ) ≤ (((57072791105857122126229213307168630198851 : ℚ) / 8457851325113406649178821305814089672534181600) : ℝ) * (certV 0).eval := mul_nonneg (by norm_num) (certV_nonneg 0)
    have hw1 : (0 : ℝ) ≤ (((41799381103724750545685293679210109079487 : ℚ) / 845785132511340664917882130581408967253418160) : ℝ) * (certV 2).eval := mul_nonneg (by norm_num) (certV_nonneg 2)
    have hw2 : (0 : ℝ) ≤ (((471359104895116684874137751943809940785713 : ℚ) / 8457851325113406649178821305814089672534181600) : ℝ) * (certV 4).eval := mul_nonneg (by norm_num) (certV_nonneg 4)
    have hw3 : (0 : ℝ) ≤ (((137080042308711704394414527954821043868849 : ℚ) / 4228925662556703324589410652907044836267090800) : ℝ) * (certV 6).eval := mul_nonneg (by norm_num) (certV_nonneg 6)
    have hw4 : (0 : ℝ) ≤ (((10789600445629516317849709238470187847263 : ℚ) / 8457851325113406649178821305814089672534181600) : ℝ) * (certV 7).eval := mul_nonneg (by norm_num) (certV_nonneg 7)
    have hw5 : (0 : ℝ) ≤ (((89037231229372219331448367169160331791891 : ℚ) / 2114462831278351662294705326453522418133545400) : ℝ) * (certV 9).eval := mul_nonneg (by norm_num) (certV_nonneg 9)
    have hw6 : (0 : ℝ) ≤ (((384018562570522489041714003103113806418871 : ℚ) / 4228925662556703324589410652907044836267090800) : ℝ) * (certV 10).eval := mul_nonneg (by norm_num) (certV_nonneg 10)
    have hw7 : (0 : ℝ) ≤ (((1056905409572775783154459059759352262361483 : ℚ) / 8457851325113406649178821305814089672534181600) : ℝ) * (certV 11).eval := mul_nonneg (by norm_num) (certV_nonneg 11)
    linarith [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  rw [← hq, Q9.eval_add, Q9.eval_const] at hpos
  push_cast at hpos
  linarith

private def targetQ_UW_lb : Q9 := ⟨((-2211 : ℚ) / 2500), ((133 : ℚ) / 25), ((-467 : ℚ) / 100), (-8 : ℚ), (14 : ℚ), (-5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩
private lemma farkas_UW_lb : (((-681193586083698877128752482973270904594501683629 : ℚ) / 996602102292329533350710704675968179546168660000) : ℝ) ≤ targetQ_UW_lb.eval := by
  have hq : targetQ_UW_lb.add (Q9.const (-((-681193586083698877128752482973270904594501683629 : ℚ) / 996602102292329533350710704675968179546168660000))) =
      ((((((((certV 0).smul ((11167667823797633052669499263901463684767 : ℚ) / 1993204204584659066701421409351936359092337320)).add ((certV 2).smul ((789652697022488452230861249948229206342 : ℚ) / 1245752627865411916688388380844960224432710825))).add ((certV 4).smul ((22803236928135556899357676369583127470373 : ℚ) / 4983010511461647666753553523379840897730843300))).add ((certV 8).smul ((31068431313378670050288605377913046656517 : ℚ) / 15945633636677272533611371274815490872738698560))).add ((certV 9).smul ((1935027164063792139419938878423646738001 : ℚ) / 1245752627865411916688388380844960224432710825))).add ((certV 10).smul ((143598324164545056513233896551810239839387 : ℚ) / 19932042045846590667014214093519363590923373200))).add ((certV 12).smul ((413206025246931760688431262183059491067587 : ℚ) / 19932042045846590667014214093519363590923373200))).add ((certV 13).smul ((19687719280012384687143959972377831796287 : ℚ) / 15945633636677272533611371274815490872738698560)) := by
    dsimp only [targetQ_UW_lb, Q9.const, Q9.add, Q9.smul, certV, certVZ, Z9.toQ9]
    congr 1 <;> norm_num
  have hpos : 0 ≤ (((((((((certV 0).smul ((11167667823797633052669499263901463684767 : ℚ) / 1993204204584659066701421409351936359092337320)).add ((certV 2).smul ((789652697022488452230861249948229206342 : ℚ) / 1245752627865411916688388380844960224432710825))).add ((certV 4).smul ((22803236928135556899357676369583127470373 : ℚ) / 4983010511461647666753553523379840897730843300))).add ((certV 8).smul ((31068431313378670050288605377913046656517 : ℚ) / 15945633636677272533611371274815490872738698560))).add ((certV 9).smul ((1935027164063792139419938878423646738001 : ℚ) / 1245752627865411916688388380844960224432710825))).add ((certV 10).smul ((143598324164545056513233896551810239839387 : ℚ) / 19932042045846590667014214093519363590923373200))).add ((certV 12).smul ((413206025246931760688431262183059491067587 : ℚ) / 19932042045846590667014214093519363590923373200))).add ((certV 13).smul ((19687719280012384687143959972377831796287 : ℚ) / 15945633636677272533611371274815490872738698560))).eval := by
    simp only [Q9.eval_add, Q9.eval_smul]
    have hw0 : (0 : ℝ) ≤ (((11167667823797633052669499263901463684767 : ℚ) / 1993204204584659066701421409351936359092337320) : ℝ) * (certV 0).eval := mul_nonneg (by norm_num) (certV_nonneg 0)
    have hw1 : (0 : ℝ) ≤ (((789652697022488452230861249948229206342 : ℚ) / 1245752627865411916688388380844960224432710825) : ℝ) * (certV 2).eval := mul_nonneg (by norm_num) (certV_nonneg 2)
    have hw2 : (0 : ℝ) ≤ (((22803236928135556899357676369583127470373 : ℚ) / 4983010511461647666753553523379840897730843300) : ℝ) * (certV 4).eval := mul_nonneg (by norm_num) (certV_nonneg 4)
    have hw3 : (0 : ℝ) ≤ (((31068431313378670050288605377913046656517 : ℚ) / 15945633636677272533611371274815490872738698560) : ℝ) * (certV 8).eval := mul_nonneg (by norm_num) (certV_nonneg 8)
    have hw4 : (0 : ℝ) ≤ (((1935027164063792139419938878423646738001 : ℚ) / 1245752627865411916688388380844960224432710825) : ℝ) * (certV 9).eval := mul_nonneg (by norm_num) (certV_nonneg 9)
    have hw5 : (0 : ℝ) ≤ (((143598324164545056513233896551810239839387 : ℚ) / 19932042045846590667014214093519363590923373200) : ℝ) * (certV 10).eval := mul_nonneg (by norm_num) (certV_nonneg 10)
    have hw6 : (0 : ℝ) ≤ (((413206025246931760688431262183059491067587 : ℚ) / 19932042045846590667014214093519363590923373200) : ℝ) * (certV 12).eval := mul_nonneg (by norm_num) (certV_nonneg 12)
    have hw7 : (0 : ℝ) ≤ (((19687719280012384687143959972377831796287 : ℚ) / 15945633636677272533611371274815490872738698560) : ℝ) * (certV 13).eval := mul_nonneg (by norm_num) (certV_nonneg 13)
    linarith [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  rw [← hq, Q9.eval_add, Q9.eval_const] at hpos
  push_cast at hpos
  linarith

private def targetQ_UW_ub : Q9 := ⟨((2211 : ℚ) / 2500), ((-133 : ℚ) / 25), ((467 : ℚ) / 100), (8 : ℚ), (-14 : ℚ), (5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩
private lemma farkas_UW_ub : (((1102764771504260751444321086484932370231400735421 : ℚ) / 1667559970944885118899105306096653998758941715000) : ℝ) ≤ targetQ_UW_ub.eval := by
  have hq : targetQ_UW_ub.add (Q9.const (-((1102764771504260751444321086484932370231400735421 : ℚ) / 1667559970944885118899105306096653998758941715000))) =
      ((((((((certV 2).smul ((1470024685201209545552464408592211904080083 : ℚ) / 400214393026772428535785273463196959702146011600)).add ((certV 3).smul ((11679393451416469058639600440256535837409 : ℚ) / 400214393026772428535785273463196959702146011600))).add ((certV 4).smul ((153935824258509504287977083286679917241167 : ℚ) / 50026799128346553566973159182899619962768251450))).add ((certV 6).smul ((155009371602852094099432767576351337504291 : ℚ) / 33351199418897702377982106121933079975178834300))).add ((certV 7).smul ((83027273795041536617098193939798631172511 : ℚ) / 400214393026772428535785273463196959702146011600))).add ((certV 9).smul ((44605968891272052339312858325596835556233 : ℚ) / 400214393026772428535785273463196959702146011600))).add ((certV 10).smul ((427368406755313754377494249335505009535733 : ℚ) / 26680959535118161902385684897546463980143067440))).add ((certV 11).smul ((1194728230085579491716937476438714307872967 : ℚ) / 100053598256693107133946318365799239925536502900)) := by
    dsimp only [targetQ_UW_ub, Q9.const, Q9.add, Q9.smul, certV, certVZ, Z9.toQ9]
    congr 1 <;> norm_num
  have hpos : 0 ≤ (((((((((certV 2).smul ((1470024685201209545552464408592211904080083 : ℚ) / 400214393026772428535785273463196959702146011600)).add ((certV 3).smul ((11679393451416469058639600440256535837409 : ℚ) / 400214393026772428535785273463196959702146011600))).add ((certV 4).smul ((153935824258509504287977083286679917241167 : ℚ) / 50026799128346553566973159182899619962768251450))).add ((certV 6).smul ((155009371602852094099432767576351337504291 : ℚ) / 33351199418897702377982106121933079975178834300))).add ((certV 7).smul ((83027273795041536617098193939798631172511 : ℚ) / 400214393026772428535785273463196959702146011600))).add ((certV 9).smul ((44605968891272052339312858325596835556233 : ℚ) / 400214393026772428535785273463196959702146011600))).add ((certV 10).smul ((427368406755313754377494249335505009535733 : ℚ) / 26680959535118161902385684897546463980143067440))).add ((certV 11).smul ((1194728230085579491716937476438714307872967 : ℚ) / 100053598256693107133946318365799239925536502900))).eval := by
    simp only [Q9.eval_add, Q9.eval_smul]
    have hw0 : (0 : ℝ) ≤ (((1470024685201209545552464408592211904080083 : ℚ) / 400214393026772428535785273463196959702146011600) : ℝ) * (certV 2).eval := mul_nonneg (by norm_num) (certV_nonneg 2)
    have hw1 : (0 : ℝ) ≤ (((11679393451416469058639600440256535837409 : ℚ) / 400214393026772428535785273463196959702146011600) : ℝ) * (certV 3).eval := mul_nonneg (by norm_num) (certV_nonneg 3)
    have hw2 : (0 : ℝ) ≤ (((153935824258509504287977083286679917241167 : ℚ) / 50026799128346553566973159182899619962768251450) : ℝ) * (certV 4).eval := mul_nonneg (by norm_num) (certV_nonneg 4)
    have hw3 : (0 : ℝ) ≤ (((155009371602852094099432767576351337504291 : ℚ) / 33351199418897702377982106121933079975178834300) : ℝ) * (certV 6).eval := mul_nonneg (by norm_num) (certV_nonneg 6)
    have hw4 : (0 : ℝ) ≤ (((83027273795041536617098193939798631172511 : ℚ) / 400214393026772428535785273463196959702146011600) : ℝ) * (certV 7).eval := mul_nonneg (by norm_num) (certV_nonneg 7)
    have hw5 : (0 : ℝ) ≤ (((44605968891272052339312858325596835556233 : ℚ) / 400214393026772428535785273463196959702146011600) : ℝ) * (certV 9).eval := mul_nonneg (by norm_num) (certV_nonneg 9)
    have hw6 : (0 : ℝ) ≤ (((427368406755313754377494249335505009535733 : ℚ) / 26680959535118161902385684897546463980143067440) : ℝ) * (certV 10).eval := mul_nonneg (by norm_num) (certV_nonneg 10)
    have hw7 : (0 : ℝ) ≤ (((1194728230085579491716937476438714307872967 : ℚ) / 100053598256693107133946318365799239925536502900) : ℝ) * (certV 11).eval := mul_nonneg (by norm_num) (certV_nonneg 11)
    linarith [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  rw [← hq, Q9.eval_add, Q9.eval_const] at hpos
  push_cast at hpos
  linarith


private def evalPolyList (L : List (ℕ × ℕ × ℚ)) (x y : ℝ) : ℝ :=
  L.foldr (fun t acc => (t.2.2 : ℝ) * (x ^ t.1 * y ^ t.2.1) + acc) 0

private def redQ32 (i j : ℕ) : Q9 := (red32Tab i j).toQ9.smul (1 / 32)

private lemma M_eq_redQ32 (i j : ℕ) (hij : i + j ≤ 10) : M i j = (redQ32 i j).eval := by
  have h := M32_eq_red32Tab i j hij
  unfold redQ32
  rw [Q9.eval_smul, Z9.eval_toQ9]
  push_cast
  linarith

private def listToQ9 (L : List (ℕ × ℕ × ℚ)) : Q9 :=
  L.foldr (fun t acc => ((redQ32 t.1 t.2.1).smul t.2.2).add acc) (Q9.const 0)

private lemma integrable_evalPolyList (L : List (ℕ × ℕ × ℚ)) :
    Integrable (fun p : ℝ × ℝ => evalPolyList L p.1 p.2 * rho p.1 p.2) := by
  induction L with
  | nil => simp [evalPolyList]
  | cons t tl ih =>
    have h1 := (integrable_monomial_2d t.1 t.2.1).const_mul (t.2.2 : ℝ)
    refine (h1.add ih).congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [evalPolyList, List.foldr, Pi.add_apply]
    ring

private lemma integral_evalPolyList (L : List (ℕ × ℕ × ℚ)) (hdeg : ∀ t ∈ L, t.1 + t.2.1 ≤ 10) :
    Z⁻¹ * ∫ p : ℝ × ℝ, evalPolyList L p.1 p.2 * rho p.1 p.2 = (listToQ9 L).eval := by
  induction L with
  | nil => simp [evalPolyList, listToQ9, Q9.eval_const]
  | cons t tl ih =>
    have hdt : t.1 + t.2.1 ≤ 10 := hdeg t (by simp)
    have hdtl : ∀ u ∈ tl, u.1 + u.2.1 ≤ 10 := fun u hu => hdeg u (by simp [hu])
    have heq : (listToQ9 (t :: tl)).eval = ((redQ32 t.1 t.2.1).smul t.2.2).eval + (listToQ9 tl).eval := by
      dsimp only [listToQ9, List.foldr]; rw [Q9.eval_add]
    rw [heq, Q9.eval_smul, ← M_eq_redQ32 t.1 t.2.1 hdt, ← ih hdtl]
    have h1 := (integrable_monomial_2d t.1 t.2.1).const_mul (t.2.2 : ℝ)
    have h2 := integrable_evalPolyList tl
    have hfun : (fun p : ℝ × ℝ => evalPolyList (t :: tl) p.1 p.2 * rho p.1 p.2) =
        fun p => (t.2.2 : ℝ) * (p.1 ^ t.1 * p.2 ^ t.2.1 * rho p.1 p.2) +
          (evalPolyList tl p.1 p.2 * rho p.1 p.2) := by
      funext p; dsimp only [evalPolyList, List.foldr]; ring
    rw [hfun, integral_add h1 h2, integral_const_mul]
    simp only [M]
    ring

private noncomputable def U_val (x y : ℝ) : ℝ := -4 * x + 5 * y + (33 : ℝ) / 25
private noncomputable def W_val (x y : ℝ) : ℝ := 2 * x - y - (67 : ℝ) / 100

private def polyList_E_U : List (ℕ × ℕ × ℚ) := [(0, 0, ((33 : ℚ) / 25)), (0, 1, (5 : ℚ)), (1, 0, (-4 : ℚ))]
private lemma E_U_eq_target : Z⁻¹ * ∫ p : ℝ × ℝ, (U_val p.1 p.2) * rho p.1 p.2 = targetQ_dU_lb.eval := by
  have hfun : (fun p : ℝ × ℝ => (U_val p.1 p.2) * rho p.1 p.2) =
      fun p => evalPolyList polyList_E_U p.1 p.2 * rho p.1 p.2 := by
    funext p; congr 1; dsimp only [U_val, W_val, polyList_E_U, evalPolyList, List.foldr]; push_cast; ring
  have hq : listToQ9 polyList_E_U = targetQ_dU_lb := by
    dsimp only [listToQ9, polyList_E_U, List.foldr, redQ32, red32Tab, Z9.toQ9, Q9.const, Q9.add, Q9.smul, targetQ_dU_lb]
    congr 1 <;> norm_num
  have hdeg : ∀ t ∈ polyList_E_U, t.1 + t.2.1 ≤ 10 := by
    intro t ht; simp only [polyList_E_U, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  rw [hfun, integral_evalPolyList _ hdeg, hq]

private def polyList_E_W : List (ℕ × ℕ × ℚ) := [(0, 0, ((-67 : ℚ) / 100)), (0, 1, (-1 : ℚ)), (1, 0, (2 : ℚ))]
private lemma E_W_eq_target : Z⁻¹ * ∫ p : ℝ × ℝ, (W_val p.1 p.2) * rho p.1 p.2 = targetQ_dW_lb.eval := by
  have hfun : (fun p : ℝ × ℝ => (W_val p.1 p.2) * rho p.1 p.2) =
      fun p => evalPolyList polyList_E_W p.1 p.2 * rho p.1 p.2 := by
    funext p; congr 1; dsimp only [U_val, W_val, polyList_E_W, evalPolyList, List.foldr]; push_cast; ring
  have hq : listToQ9 polyList_E_W = targetQ_dW_lb := by
    dsimp only [listToQ9, polyList_E_W, List.foldr, redQ32, red32Tab, Z9.toQ9, Q9.const, Q9.add, Q9.smul, targetQ_dW_lb]
    congr 1 <;> norm_num
  have hdeg : ∀ t ∈ polyList_E_W, t.1 + t.2.1 ≤ 10 := by
    intro t ht; simp only [polyList_E_W, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  rw [hfun, integral_evalPolyList _ hdeg, hq]

private def polyList_E_U2 : List (ℕ × ℕ × ℚ) := [(0, 0, ((1089 : ℚ) / 625)), (0, 1, ((66 : ℚ) / 5)), (0, 2, (25 : ℚ)), (1, 0, ((-264 : ℚ) / 25)), (1, 1, (-40 : ℚ)), (2, 0, (16 : ℚ))]
private lemma E_U2_eq_target : Z⁻¹ * ∫ p : ℝ × ℝ, ((U_val p.1 p.2) ^ 2) * rho p.1 p.2 = targetQ_U2_lb.eval := by
  have hfun : (fun p : ℝ × ℝ => ((U_val p.1 p.2) ^ 2) * rho p.1 p.2) =
      fun p => evalPolyList polyList_E_U2 p.1 p.2 * rho p.1 p.2 := by
    funext p; congr 1; dsimp only [U_val, W_val, polyList_E_U2, evalPolyList, List.foldr]; push_cast; ring
  have hq : listToQ9 polyList_E_U2 = targetQ_U2_lb := by
    dsimp only [listToQ9, polyList_E_U2, List.foldr, redQ32, red32Tab, Z9.toQ9, Q9.const, Q9.add, Q9.smul, targetQ_U2_lb]
    congr 1 <;> norm_num
  have hdeg : ∀ t ∈ polyList_E_U2, t.1 + t.2.1 ≤ 10 := by
    intro t ht; simp only [polyList_E_U2, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hfun, integral_evalPolyList _ hdeg, hq]

private def polyList_E_UW : List (ℕ × ℕ × ℚ) := [(0, 0, ((-2211 : ℚ) / 2500)), (0, 1, ((-467 : ℚ) / 100)), (0, 2, (-5 : ℚ)), (1, 0, ((133 : ℚ) / 25)), (1, 1, (14 : ℚ)), (2, 0, (-8 : ℚ))]
private lemma E_UW_eq_target : Z⁻¹ * ∫ p : ℝ × ℝ, (U_val p.1 p.2 * W_val p.1 p.2) * rho p.1 p.2 = targetQ_UW_lb.eval := by
  have hfun : (fun p : ℝ × ℝ => (U_val p.1 p.2 * W_val p.1 p.2) * rho p.1 p.2) =
      fun p => evalPolyList polyList_E_UW p.1 p.2 * rho p.1 p.2 := by
    funext p; congr 1; dsimp only [U_val, W_val, polyList_E_UW, evalPolyList, List.foldr]; push_cast; ring
  have hq : listToQ9 polyList_E_UW = targetQ_UW_lb := by
    dsimp only [listToQ9, polyList_E_UW, List.foldr, redQ32, red32Tab, Z9.toQ9, Q9.const, Q9.add, Q9.smul, targetQ_UW_lb]
    congr 1 <;> norm_num
  have hdeg : ∀ t ∈ polyList_E_UW, t.1 + t.2.1 ≤ 10 := by
    intro t ht; simp only [polyList_E_UW, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hfun, integral_evalPolyList _ hdeg, hq]

private def polyList_E_U2W : List (ℕ × ℕ × ℚ) := [(0, 0, ((-72963 : ℚ) / 62500)), (0, 1, ((-13233 : ℚ) / 1250)), (0, 2, ((-599 : ℚ) / 20)), (0, 3, (-25 : ℚ)), (1, 0, ((264 : ℚ) / 25)), (1, 1, ((1594 : ℚ) / 25)), (1, 2, (90 : ℚ)), (2, 0, ((-796 : ℚ) / 25)), (2, 1, (-96 : ℚ)), (3, 0, (32 : ℚ))]
private lemma E_U2W_eq_target : Z⁻¹ * ∫ p : ℝ × ℝ, ((U_val p.1 p.2) ^ 2 * W_val p.1 p.2) * rho p.1 p.2 = targetQ_L_lb.eval := by
  have hfun : (fun p : ℝ × ℝ => ((U_val p.1 p.2) ^ 2 * W_val p.1 p.2) * rho p.1 p.2) =
      fun p => evalPolyList polyList_E_U2W p.1 p.2 * rho p.1 p.2 := by
    funext p; congr 1; dsimp only [U_val, W_val, polyList_E_U2W, evalPolyList, List.foldr]; push_cast; ring
  have hq : listToQ9 polyList_E_U2W = targetQ_L_lb := by
    dsimp only [listToQ9, polyList_E_U2W, List.foldr, redQ32, red32Tab, Z9.toQ9, Q9.const, Q9.add, Q9.smul, targetQ_L_lb]
    congr 1 <;> norm_num
  have hdeg : ∀ t ∈ polyList_E_U2W, t.1 + t.2.1 ≤ 10 := by
    intro t ht; simp only [polyList_E_U2W, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hfun, integral_evalPolyList _ hdeg, hq]


private noncomputable def E_U : ℝ := Z⁻¹ * ∫ p : ℝ × ℝ, U_val p.1 p.2 * rho p.1 p.2
private noncomputable def E_W : ℝ := Z⁻¹ * ∫ p : ℝ × ℝ, W_val p.1 p.2 * rho p.1 p.2
private noncomputable def E_U2 : ℝ := Z⁻¹ * ∫ p : ℝ × ℝ, (U_val p.1 p.2) ^ 2 * rho p.1 p.2
private noncomputable def E_UW : ℝ := Z⁻¹ * ∫ p : ℝ × ℝ, U_val p.1 p.2 * W_val p.1 p.2 * rho p.1 p.2
private noncomputable def E_U2W : ℝ := Z⁻¹ * ∫ p : ℝ × ℝ, (U_val p.1 p.2) ^ 2 * W_val p.1 p.2 * rho p.1 p.2

private lemma E_U_eq : E_U = targetQ_dU_lb.eval := E_U_eq_target
private lemma E_W_eq : E_W = targetQ_dW_lb.eval := E_W_eq_target
private lemma E_U2_eq : E_U2 = targetQ_U2_lb.eval := E_U2_eq_target
private lemma E_UW_eq : E_UW = targetQ_UW_lb.eval := E_UW_eq_target
private lemma E_U2W_eq : E_U2W = targetQ_L_lb.eval := E_U2W_eq_target

private lemma neg_target_dU : targetQ_dU_ub.eval = -targetQ_dU_lb.eval := by
  have h : targetQ_dU_ub = targetQ_dU_lb.smul (-1) := by
    dsimp only [targetQ_dU_ub, targetQ_dU_lb, Q9.smul]; congr 1 <;> norm_num
  rw [h, Q9.eval_smul]; norm_num

private lemma neg_target_dW : targetQ_dW_ub.eval = -targetQ_dW_lb.eval := by
  have h : targetQ_dW_ub = targetQ_dW_lb.smul (-1) := by
    dsimp only [targetQ_dW_ub, targetQ_dW_lb, Q9.smul]; congr 1 <;> norm_num
  rw [h, Q9.eval_smul]; norm_num

private lemma neg_target_UW : targetQ_UW_ub.eval = -targetQ_UW_lb.eval := by
  have h : targetQ_UW_ub = targetQ_UW_lb.smul (-1) := by
    dsimp only [targetQ_UW_ub, targetQ_UW_lb, Q9.smul]; congr 1 <;> norm_num
  rw [h, Q9.eval_smul]; norm_num

private lemma mean_eq_M (i : Fin 2) :
    OMA.S_mo_351829.mean Sigma i = if i = 0 then M 1 0 else M 0 1 := by
  unfold OMA.S_mo_351829.mean
  rw [show OMA.S_mo_351829.normalization Sigma = Z from rfl]
  have hfn : (fun x : Vec => x i * OMA.S_mo_351829.density Sigma x) =
      fun x => (if i = 0 then x 0 else x 1) * rho (x 0) (x 1) := by
    funext x
    fin_cases i <;> simp [density_eq_rho]
  rw [hfn, integral_vec_eq_prod (fun a b => (if i = 0 then a else b) * rho a b)]
  fin_cases i
  · simp [M]
  · simp [M]

private lemma E_U_centered_identity (x y : ℝ) :
    U_val x y - E_U = -4 * (x - OMA.S_mo_351829.mean Sigma 0) + 5 * (y - OMA.S_mo_351829.mean Sigma 1) := by
  have hEU : E_U = -4 * M 1 0 + 5 * M 0 1 + (33 : ℝ) / 25 * M 0 0 := by
    rw [E_U_eq]
    have hq : targetQ_dU_lb = ⟨(33 : ℚ) / 25, -4, 5, 0, 0, 0, 0, 0, 0⟩ := by rfl
    rw [hq, Q9.eval]; ring
  rw [hEU, M_zero_zero, mean_eq_M 0, mean_eq_M 1]
  simp only [↓reduceIte, one_ne_zero]
  unfold U_val
  ring

private lemma E_W_centered_identity (x y : ℝ) :
    W_val x y - E_W = 2 * (x - OMA.S_mo_351829.mean Sigma 0) - (y - OMA.S_mo_351829.mean Sigma 1) := by
  have hEW : E_W = 2 * M 1 0 - M 0 1 - (67 : ℝ) / 100 * M 0 0 := by
    rw [E_W_eq]
    have hq : targetQ_dW_lb = ⟨-(67 : ℚ) / 100, 2, -1, 0, 0, 0, 0, 0, 0⟩ := by rfl
    rw [hq, Q9.eval]; ring
  rw [hEW, M_zero_zero, mean_eq_M 0, mean_eq_M 1]
  simp only [↓reduceIte, one_ne_zero]
  unfold W_val
  ring

private lemma integrable_cubic_bound {f : ℝ × ℝ → ℝ} (hf_cont : Continuous f) (C : ℝ)
    (hbd : ∀ x y : ℝ, |f (x, y)| ≤ C * (1 + x ^ 4 + y ^ 4)) :
    Integrable (fun p : ℝ × ℝ => f p * rho p.1 p.2) := by
  have hdom : Integrable (fun p : ℝ × ℝ => C * (rho p.1 p.2 + p.1 ^ 4 * rho p.1 p.2 + p.2 ^ 4 * rho p.1 p.2)) := by
    have h0 : Integrable (fun p : ℝ × ℝ => rho p.1 p.2) := by simpa using integrable_monomial_2d 0 0
    have h40 : Integrable (fun p : ℝ × ℝ => p.1 ^ 4 * rho p.1 p.2) := by simpa using integrable_monomial_2d 4 0
    have h04 : Integrable (fun p : ℝ × ℝ => p.2 ^ 4 * rho p.1 p.2) := by simpa using integrable_monomial_2d 0 4
    exact ((h0.add h40).add h04).const_mul C
  refine hdom.mono' ?_ ?_
  · exact (hf_cont.mul (Real.continuous_exp.comp (by unfold Vpot; fun_prop))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rho_pos p.1 p.2)]
    calc |f p| * rho p.1 p.2
        ≤ C * (1 + p.1 ^ 4 + p.2 ^ 4) * rho p.1 p.2 := by
          refine mul_le_mul_of_nonneg_right (hbd p.1 p.2) (rho_pos p.1 p.2).le
      _ = C * (rho p.1 p.2 + p.1 ^ 4 * rho p.1 p.2 + p.2 ^ 4 * rho p.1 p.2) := by ring

private lemma abs_cube_le_one_add_fourth (x : ℝ) : |x| ^ 3 ≤ 1 + x ^ 4 := by
  have hsq : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [← hsq]
  nlinarith [sq_nonneg (|x| - 1), sq_nonneg |x|, abs_nonneg x]

private lemma affine_triple_bound (a0 a1 a2 b0 b1 b2 c0 c1 c2 x y : ℝ) :
    |(a0 * x + a1 * y + a2) * (b0 * x + b1 * y + b2) * (c0 * x + c1 * y + c2)| ≤
      (27 * (|a0| + |a1| + |a2| + 1) * (|b0| + |b1| + |b2| + 1) * (|c0| + |c1| + |c2| + 1)) *
        (1 + x ^ 4 + y ^ 4) := by
  have hl1 : |a0 * x + a1 * y + a2| ≤ (|a0| + |a1| + |a2| + 1) * (1 + |x| + |y|) := by
    have hx : |a0 * x| ≤ (|a0| + |a1| + |a2| + 1) * |x| := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x); linarith [abs_nonneg a1, abs_nonneg a2]
    have hy : |a1 * y| ≤ (|a0| + |a1| + |a2| + 1) * |y| := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg y); linarith [abs_nonneg a0, abs_nonneg a2]
    have hc : |a2| ≤ (|a0| + |a1| + |a2| + 1) * 1 := by
      linarith [abs_nonneg a0, abs_nonneg a1]
    calc |a0 * x + a1 * y + a2|
        ≤ |a0 * x + a1 * y| + |a2| := abs_add_le _ _
      _ ≤ |a0 * x| + |a1 * y| + |a2| := by linarith [abs_add_le (a0 * x) (a1 * y)]
      _ ≤ _ := by linarith
  have hl2 : |b0 * x + b1 * y + b2| ≤ (|b0| + |b1| + |b2| + 1) * (1 + |x| + |y|) := by
    have hx : |b0 * x| ≤ (|b0| + |b1| + |b2| + 1) * |x| := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x); linarith [abs_nonneg b1, abs_nonneg b2]
    have hy : |b1 * y| ≤ (|b0| + |b1| + |b2| + 1) * |y| := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg y); linarith [abs_nonneg b0, abs_nonneg b2]
    have hc : |b2| ≤ (|b0| + |b1| + |b2| + 1) * 1 := by
      linarith [abs_nonneg b0, abs_nonneg b1]
    calc |b0 * x + b1 * y + b2|
        ≤ |b0 * x + b1 * y| + |b2| := abs_add_le _ _
      _ ≤ |b0 * x| + |b1 * y| + |b2| := by linarith [abs_add_le (b0 * x) (b1 * y)]
      _ ≤ _ := by linarith
  have hl3 : |c0 * x + c1 * y + c2| ≤ (|c0| + |c1| + |c2| + 1) * (1 + |x| + |y|) := by
    have hx : |c0 * x| ≤ (|c0| + |c1| + |c2| + 1) * |x| := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x); linarith [abs_nonneg c1, abs_nonneg c2]
    have hy : |c1 * y| ≤ (|c0| + |c1| + |c2| + 1) * |y| := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg y); linarith [abs_nonneg c0, abs_nonneg c2]
    have hc : |c2| ≤ (|c0| + |c1| + |c2| + 1) * 1 := by
      linarith [abs_nonneg c0, abs_nonneg c1]
    calc |c0 * x + c1 * y + c2|
        ≤ |c0 * x + c1 * y| + |c2| := abs_add_le _ _
      _ ≤ |c0 * x| + |c1 * y| + |c2| := by linarith [abs_add_le (c0 * x) (c1 * y)]
      _ ≤ _ := by linarith
  have hsum3 : (1 + |x| + |y|) ^ 3 ≤ 27 * (1 + x ^ 4 + y ^ 4) := by
    have hx3 := abs_cube_le_one_add_fourth x
    have hy3 := abs_cube_le_one_add_fourth y
    have h9 : (1 + |x| + |y|) ^ 3 ≤ 9 * (1 + |x| ^ 3 + |y| ^ 3) := by
      nlinarith [sq_nonneg (1 - |x|), sq_nonneg (1 - |y|), sq_nonneg (|x| - |y|), abs_nonneg x, abs_nonneg y]
    have hx4 : 0 ≤ x ^ 4 := by positivity
    have hy4 : 0 ≤ y ^ 4 := by positivity
    linarith
  have hpos1 : 0 ≤ 1 + |x| + |y| := by linarith [abs_nonneg x, abs_nonneg y]
  rw [abs_mul, abs_mul]
  calc |a0 * x + a1 * y + a2| * |b0 * x + b1 * y + b2| * |c0 * x + c1 * y + c2|
      ≤ ((|a0| + |a1| + |a2| + 1) * (1 + |x| + |y|)) *
          ((|b0| + |b1| + |b2| + 1) * (1 + |x| + |y|)) *
          ((|c0| + |c1| + |c2| + 1) * (1 + |x| + |y|)) := by
        refine mul_le_mul (mul_le_mul hl1 hl2 (abs_nonneg _) (by positivity)) hl3 (abs_nonneg _) (by positivity)
    _ = ((|a0| + |a1| + |a2| + 1) * (|b0| + |b1| + |b2| + 1) * (|c0| + |c1| + |c2| + 1)) * (1 + |x| + |y|) ^ 3 := by ring
    _ ≤ ((|a0| + |a1| + |a2| + 1) * (|b0| + |b1| + |b2| + 1) * (|c0| + |c1| + |c2| + 1)) * (27 * (1 + x ^ 4 + y ^ 4)) := by
        refine mul_le_mul_of_nonneg_left hsum3 (by positivity)
    _ = (27 * (|a0| + |a1| + |a2| + 1) * (|b0| + |b1| + |b2| + 1) * (|c0| + |c1| + |c2| + 1)) * (1 + x ^ 4 + y ^ 4) := by ring

private lemma centered_cubic_expansion :
    Z⁻¹ * ∫ p : ℝ × ℝ, (U_val p.1 p.2 - E_U) ^ 2 * (W_val p.1 p.2 - E_W) * rho p.1 p.2 =
      E_U2W - E_W * E_U2 - 2 * E_U * E_UW + 2 * E_U ^ 2 * E_W := by
  have h1 : Integrable (fun p : ℝ × ℝ => ((U_val p.1 p.2) ^ 2 * W_val p.1 p.2) * rho p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ => ((U_val p.1 p.2) ^ 2 * W_val p.1 p.2) * rho p.1 p.2) =
        fun p => evalPolyList polyList_E_U2W p.1 p.2 * rho p.1 p.2 by
      funext p; congr 1; dsimp only [U_val, W_val, polyList_E_U2W, evalPolyList, List.foldr]; push_cast; ring]
    exact integrable_evalPolyList polyList_E_U2W
  have h2 : Integrable (fun p : ℝ × ℝ => ((U_val p.1 p.2) ^ 2) * rho p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ => ((U_val p.1 p.2) ^ 2) * rho p.1 p.2) =
        fun p => evalPolyList polyList_E_U2 p.1 p.2 * rho p.1 p.2 by
      funext p; congr 1; dsimp only [U_val, polyList_E_U2, evalPolyList, List.foldr]; push_cast; ring]
    exact integrable_evalPolyList polyList_E_U2
  have h3 : Integrable (fun p : ℝ × ℝ => (U_val p.1 p.2 * W_val p.1 p.2) * rho p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ => (U_val p.1 p.2 * W_val p.1 p.2) * rho p.1 p.2) =
        fun p => evalPolyList polyList_E_UW p.1 p.2 * rho p.1 p.2 by
      funext p; congr 1; dsimp only [U_val, W_val, polyList_E_UW, evalPolyList, List.foldr]; push_cast; ring]
    exact integrable_evalPolyList polyList_E_UW
  have h4 : Integrable (fun p : ℝ × ℝ => W_val p.1 p.2 * rho p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ => W_val p.1 p.2 * rho p.1 p.2) =
        fun p => evalPolyList polyList_E_W p.1 p.2 * rho p.1 p.2 by
      funext p; congr 1; dsimp only [W_val, polyList_E_W, evalPolyList, List.foldr]; push_cast; ring]
    exact integrable_evalPolyList polyList_E_W
  have h5 : Integrable (fun p : ℝ × ℝ => U_val p.1 p.2 * rho p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ => U_val p.1 p.2 * rho p.1 p.2) =
        fun p => evalPolyList polyList_E_U p.1 p.2 * rho p.1 p.2 by
      funext p; congr 1; dsimp only [U_val, polyList_E_U, evalPolyList, List.foldr]; push_cast; ring]
    exact integrable_evalPolyList polyList_E_U
  have h0 : Integrable (fun p : ℝ × ℝ => rho p.1 p.2) := by
    simpa using integrable_monomial_2d 0 0
  let f1 : ℝ × ℝ → ℝ := fun p => ((U_val p.1 p.2) ^ 2 * W_val p.1 p.2) * rho p.1 p.2
  let f2 : ℝ × ℝ → ℝ := fun p => E_W * (((U_val p.1 p.2) ^ 2) * rho p.1 p.2)
  let f3 : ℝ × ℝ → ℝ := fun p => (2 * E_U) * ((U_val p.1 p.2 * W_val p.1 p.2) * rho p.1 p.2)
  let f4 : ℝ × ℝ → ℝ := fun p => (2 * E_U * E_W) * (U_val p.1 p.2 * rho p.1 p.2)
  let f5 : ℝ × ℝ → ℝ := fun p => (E_U ^ 2) * (W_val p.1 p.2 * rho p.1 p.2)
  let f6 : ℝ × ℝ → ℝ := fun p => (E_U ^ 2 * E_W) * rho p.1 p.2
  have hfun : (fun p : ℝ × ℝ => (U_val p.1 p.2 - E_U) ^ 2 * (W_val p.1 p.2 - E_W) * rho p.1 p.2) =
      fun p => (((f1 p - f2 p - f3 p) + f4 p + f5 p) - f6 p) := by
    funext p; dsimp only [f1, f2, f3, f4, f5, f6]; ring
  rw [hfun]
  have h12 : Integrable (fun p => f1 p - f2 p) := h1.sub (h2.const_mul E_W)
  have h123 : Integrable (fun p => f1 p - f2 p - f3 p) := h12.sub (h3.const_mul (2 * E_U))
  have h1234 : Integrable (fun p => (f1 p - f2 p - f3 p) + f4 p) := h123.add (h5.const_mul (2 * E_U * E_W))
  have h12345 : Integrable (fun p => (f1 p - f2 p - f3 p) + f4 p + f5 p) := h1234.add (h4.const_mul (E_U ^ 2))
  rw [integral_sub h12345 (h0.const_mul (E_U ^ 2 * E_W)),
      integral_add h1234 (h4.const_mul (E_U ^ 2)),
      integral_add h123 (h5.const_mul (2 * E_U * E_W)),
      integral_sub h12 (h3.const_mul (2 * E_U)),
      integral_sub h1 (h2.const_mul E_W)]
  simp only [integral_const_mul]
  have hZ1 : Z⁻¹ * ∫ p : ℝ × ℝ, rho p.1 p.2 = 1 := by
    rw [← Z_eq_integral_rho]
    exact inv_mul_cancel₀ Z_pos.ne'
  have hE1 : Z⁻¹ * ∫ p : ℝ × ℝ, U_val p.1 p.2 * rho p.1 p.2 = E_U := rfl
  have hE2 : Z⁻¹ * ∫ p : ℝ × ℝ, W_val p.1 p.2 * rho p.1 p.2 = E_W := rfl
  have hE3 : Z⁻¹ * ∫ p : ℝ × ℝ, (U_val p.1 p.2) ^ 2 * rho p.1 p.2 = E_U2 := rfl
  have hE4 : Z⁻¹ * ∫ p : ℝ × ℝ, U_val p.1 p.2 * W_val p.1 p.2 * rho p.1 p.2 = E_UW := rfl
  have hE5 : Z⁻¹ * ∫ p : ℝ × ℝ, (U_val p.1 p.2) ^ 2 * W_val p.1 p.2 * rho p.1 p.2 = E_U2W := rfl
  rw [mul_sub, mul_add, mul_add, mul_sub, mul_sub]
  rw [show Z⁻¹ * (E_W * ∫ p : ℝ × ℝ, (U_val p.1 p.2) ^ 2 * rho p.1 p.2) = E_W * E_U2 by
    rw [← mul_assoc, mul_comm Z⁻¹ E_W, mul_assoc, hE3]]
  rw [show Z⁻¹ * (2 * E_U * ∫ p : ℝ × ℝ, U_val p.1 p.2 * W_val p.1 p.2 * rho p.1 p.2) = 2 * E_U * E_UW by
    rw [← mul_assoc, mul_comm Z⁻¹ (2 * E_U), mul_assoc, hE4]]
  rw [show Z⁻¹ * (2 * E_U * E_W * ∫ p : ℝ × ℝ, U_val p.1 p.2 * rho p.1 p.2) = 2 * E_U * E_W * E_U by
    rw [← mul_assoc, mul_comm Z⁻¹ (2 * E_U * E_W), mul_assoc, hE1]]
  rw [show Z⁻¹ * (E_U ^ 2 * ∫ p : ℝ × ℝ, W_val p.1 p.2 * rho p.1 p.2) = E_U ^ 2 * E_W by
    rw [← mul_assoc, mul_comm Z⁻¹ (E_U ^ 2), mul_assoc, hE2]]
  rw [show Z⁻¹ * (E_U ^ 2 * E_W * ∫ p : ℝ × ℝ, rho p.1 p.2) = E_U ^ 2 * E_W by
    rw [← mul_assoc, mul_comm Z⁻¹ (E_U ^ 2 * E_W), mul_assoc, hZ1, mul_one]]
  rw [hE5]
  ring

private lemma centered_cubic_pos :
    0 < E_U2W - E_W * E_U2 - 2 * E_U * E_UW + 2 * E_U ^ 2 * E_W := by
  have hL : (11 : ℝ) / 1000 ≤ E_U2W := by
    rw [E_U2W_eq]
    have hb := farkas_L_lb
    have hc : ((11 : ℝ) / 1000) ≤ ((58772029724444816979998321771544627680661115777 : ℚ) /
      4933782772140781944581586879776185504824237625000 : ℚ) := by norm_num
    linarith
  have hdU1 : -((11 : ℝ) / 1000) ≤ E_U := by
    rw [E_U_eq]
    have hb := farkas_dU_lb
    have hc : -((11 : ℝ) / 1000) ≤ ((-11159323080551260580268891582251942592626977 : ℚ) /
      1087743175845546794112083897105976210527102650 : ℚ) := by norm_num
    linarith
  have hdU2 : E_U ≤ (29 : ℝ) / 1000 := by
    rw [E_U_eq]
    have hb := farkas_dU_ub
    rw [neg_target_dU] at hb
    have hc : ((-46531338895258749699763543680665408504581 : ℚ) /
      2940436134521673682270635518674386444389675 : ℚ) ≥ -((29 : ℝ) / 1000) := by norm_num
    linarith
  have hdW1 : -((42 : ℝ) / 10000) ≤ E_W := by
    rw [E_W_eq]
    have hb := farkas_dW_lb
    have hc : -((42 : ℝ) / 10000) ≤ ((-51414017756784610443714706871890070214636 : ℚ) /
      13499997361333714909439866643678358315535175 : ℚ) := by norm_num
    linarith
  have hdW2 : E_W ≤ -((25 : ℝ) / 10000) := by
    rw [E_W_eq]
    have hb := farkas_dW_ub
    rw [neg_target_dW] at hb
    have hc : ((52544814679178347443175824802645804851049391 : ℚ) /
      18311226052362674675042170200065491129498194300 : ℚ) ≥ ((25 : ℝ) / 10000) := by norm_num
    linarith
  have hU2 : (376 : ℝ) / 100 ≤ E_U2 := by
    rw [E_U2_eq]
    have hb := farkas_U2_lb
    have hc : ((376 : ℝ) / 100) ≤ ((131781356924469452622195352709131903505299267417 : ℚ) /
      34273171597984452733490751271643517177526861250 : ℚ) := by norm_num
    linarith
  have hUW1 : -((684 : ℝ) / 1000) ≤ E_UW := by
    rw [E_UW_eq]
    have hb := farkas_UW_lb
    have hc : -((684 : ℝ) / 1000) ≤ ((-181150495971611282060638450849872921502388594801 : ℚ) /
      269420053877919233028809812653247184561432665000 : ℚ) := by norm_num
    linarith
  have hUW2 : E_UW ≤ -((661 : ℝ) / 1000) := by
    rw [E_UW_eq]
    have hb := farkas_UW_ub
    rw [neg_target_UW] at hb
    have hc : ((20712544061879211746378941824269103492167961033 : ℚ) /
      31004966939357253255052862770107882066075445000 : ℚ) ≥ ((661 : ℝ) / 1000) := by norm_num
    linarith
  have h_prod1 : (25 : ℝ) / 10000 * ((376 : ℝ) / 100) ≤ (-E_W) * E_U2 := by nlinarith
  have h_prod2 : -2 * ((11 : ℝ) / 1000) * ((684 : ℝ) / 1000) ≤ -2 * E_U * E_UW := by
    by_cases hU0 : 0 ≤ E_U
    · have hp : 0 ≤ E_U * (-E_UW) := by nlinarith
      nlinarith
    · push Not at hU0
      nlinarith
  have h_prod3 : -((29 : ℝ) / 1000) ^ 2 * ((42 : ℝ) / 10000) * 2 ≤ 2 * E_U ^ 2 * E_W := by
    have hU2_le : E_U ^ 2 ≤ ((29 : ℝ) / 1000) ^ 2 := by nlinarith
    nlinarith
  linarith

private lemma thirdMoment_quad_neg :
    star tVec ⬝ᵥ (OMA.S_mo_351829.thirdMomentMatrix Sigma *ᵥ tVec) < 0 := by
  let μ0 := OMA.S_mo_351829.mean Sigma 0
  let μ1 := OMA.S_mo_351829.mean Sigma 1
  let f00 : ℝ × ℝ → ℝ := fun p => 16 * (((p.1 - μ0) * (2 * (p.1 - μ0) - (p.2 - μ1)) * (p.1 - μ0)) * rho p.1 p.2)
  let f01 : ℝ × ℝ → ℝ := fun p => (-20) * (((p.1 - μ0) * (2 * (p.1 - μ0) - (p.2 - μ1)) * (p.2 - μ1)) * rho p.1 p.2)
  let f10 : ℝ × ℝ → ℝ := fun p => (-20) * (((p.2 - μ1) * (2 * (p.1 - μ0) - (p.2 - μ1)) * (p.1 - μ0)) * rho p.1 p.2)
  let f11 : ℝ × ℝ → ℝ := fun p => 25 * (((p.2 - μ1) * (2 * (p.1 - μ0) - (p.2 - μ1)) * (p.2 - μ1)) * rho p.1 p.2)
  have h00 : Integrable f00 := by
    refine (integrable_cubic_bound (by fun_prop)
      (27 * (|(1 : ℝ)| + |(0 : ℝ)| + |-μ0| + 1) * (|(2 : ℝ)| + |(-1 : ℝ)| + |-(2 * μ0 - μ1)| + 1) * (|(1 : ℝ)| + |(0 : ℝ)| + |-μ0| + 1))
      fun x y => ?_).const_mul 16
    have h := affine_triple_bound 1 0 (-μ0) 2 (-1) (-(2 * μ0 - μ1)) 1 0 (-μ0) x y
    rwa [show 1 * x + 0 * y + -μ0 = x - μ0 by ring, show 2 * x + -1 * y + -(2 * μ0 - μ1) = 2 * (x - μ0) - (y - μ1) by ring] at h
  have h01 : Integrable f01 := by
    refine (integrable_cubic_bound (by fun_prop)
      (27 * (|(1 : ℝ)| + |(0 : ℝ)| + |-μ0| + 1) * (|(2 : ℝ)| + |(-1 : ℝ)| + |-(2 * μ0 - μ1)| + 1) * (|(0 : ℝ)| + |(1 : ℝ)| + |-μ1| + 1))
      fun x y => ?_).const_mul (-20)
    have h := affine_triple_bound 1 0 (-μ0) 2 (-1) (-(2 * μ0 - μ1)) 0 1 (-μ1) x y
    rwa [show 1 * x + 0 * y + -μ0 = x - μ0 by ring, show 2 * x + -1 * y + -(2 * μ0 - μ1) = 2 * (x - μ0) - (y - μ1) by ring,
      show 0 * x + 1 * y + -μ1 = y - μ1 by ring] at h
  have h10 : Integrable f10 := by
    refine (integrable_cubic_bound (by fun_prop)
      (27 * (|(0 : ℝ)| + |(1 : ℝ)| + |-μ1| + 1) * (|(2 : ℝ)| + |(-1 : ℝ)| + |-(2 * μ0 - μ1)| + 1) * (|(1 : ℝ)| + |(0 : ℝ)| + |-μ0| + 1))
      fun x y => ?_).const_mul (-20)
    have h := affine_triple_bound 0 1 (-μ1) 2 (-1) (-(2 * μ0 - μ1)) 1 0 (-μ0) x y
    rwa [show 0 * x + 1 * y + -μ1 = y - μ1 by ring, show 2 * x + -1 * y + -(2 * μ0 - μ1) = 2 * (x - μ0) - (y - μ1) by ring,
      show 1 * x + 0 * y + -μ0 = x - μ0 by ring] at h
  have h11 : Integrable f11 := by
    refine (integrable_cubic_bound (by fun_prop)
      (27 * (|(0 : ℝ)| + |(1 : ℝ)| + |-μ1| + 1) * (|(2 : ℝ)| + |(-1 : ℝ)| + |-(2 * μ0 - μ1)| + 1) * (|(0 : ℝ)| + |(1 : ℝ)| + |-μ1| + 1))
      fun x y => ?_).const_mul 25
    have h := affine_triple_bound 0 1 (-μ1) 2 (-1) (-(2 * μ0 - μ1)) 0 1 (-μ1) x y
    rwa [show 0 * x + 1 * y + -μ1 = y - μ1 by ring, show 2 * x + -1 * y + -(2 * μ0 - μ1) = 2 * (x - μ0) - (y - μ1) by ring] at h
  have hcomp : ∀ i j : Fin 2,
      (∫ x : Vec, (OMA.S_mo_351829.centered Sigma x) i *
          ((OMA.S_mo_351829.centered Sigma x) ⬝ᵥ (Sigma⁻¹ *ᵥ OMA.S_mo_351829.v)) *
          (OMA.S_mo_351829.centered Sigma x) j * OMA.S_mo_351829.density Sigma x) =
        ∫ p : ℝ × ℝ, ((if i = 0 then p.1 - μ0 else p.2 - μ1) *
          (2 * (p.1 - μ0) - (p.2 - μ1)) *
          (if j = 0 then p.1 - μ0 else p.2 - μ1)) * rho p.1 p.2 := by
    intro i j
    have hfn : (fun x : Vec => (OMA.S_mo_351829.centered Sigma x) i *
          ((OMA.S_mo_351829.centered Sigma x) ⬝ᵥ (Sigma⁻¹ *ᵥ OMA.S_mo_351829.v)) *
          (OMA.S_mo_351829.centered Sigma x) j * OMA.S_mo_351829.density Sigma x) =
        fun x => ((if i = 0 then x 0 - μ0 else x 1 - μ1) *
          (2 * (x 0 - μ0) - (x 1 - μ1)) *
          (if j = 0 then x 0 - μ0 else x 1 - μ1)) * rho (x 0) (x 1) := by
      funext x
      rw [density_eq_rho, sigma_inv_eq]
      have hd : (OMA.S_mo_351829.centered Sigma x) ⬝ᵥ (Q *ᵥ OMA.S_mo_351829.v) =
          2 * (x 0 - μ0) - (x 1 - μ1) := by
        rw [dotProduct, Fin.sum_univ_two, Q_mulVec_v 0, Q_mulVec_v 1]
        simp only [OMA.S_mo_351829.centered, Pi.sub_apply, ↓reduceIte, one_ne_zero, μ0, μ1]
        ring
      rw [hd]
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_351829.centered, μ0, μ1]
    rw [hfn, integral_vec_eq_prod (fun x y =>
      ((if i = 0 then x - μ0 else y - μ1) * (2 * (x - μ0) - (y - μ1)) *
        (if j = 0 then x - μ0 else y - μ1)) * rho x y)]
  have hsum : star tVec ⬝ᵥ (OMA.S_mo_351829.thirdMomentMatrix Sigma *ᵥ tVec) =
      -(Z⁻¹ * ∫ p : ℝ × ℝ, (U_val p.1 p.2 - E_U) ^ 2 * (W_val p.1 p.2 - E_W) * rho p.1 p.2) := by
    have hexp : star tVec ⬝ᵥ (OMA.S_mo_351829.thirdMomentMatrix Sigma *ᵥ tVec) =
        (-4) * ((-4) * OMA.S_mo_351829.thirdMomentMatrix Sigma 0 0 +
          5 * OMA.S_mo_351829.thirdMomentMatrix Sigma 0 1) +
        5 * ((-4) * OMA.S_mo_351829.thirdMomentMatrix Sigma 1 0 +
          5 * OMA.S_mo_351829.thirdMomentMatrix Sigma 1 1) := by
      simp [star, dotProduct, Matrix.mulVec, tVec, Fin.sum_univ_two]
      ring
    rw [hexp]
    unfold OMA.S_mo_351829.thirdMomentMatrix
    rw [show OMA.S_mo_351829.normalization Sigma = Z from rfl]
    rw [hcomp 0 0, hcomp 0 1, hcomp 1 0, hcomp 1 1]
    simp only [↓reduceIte, one_ne_zero]
    have h001 : Integrable (fun p => f00 p + f01 p) := h00.add h01
    have h0010 : Integrable (fun p => f00 p + f01 p + f10 p) := h001.add h10
    have hlin : (∫ p : ℝ × ℝ, f00 p) + (∫ p : ℝ × ℝ, f01 p) +
        (∫ p : ℝ × ℝ, f10 p) + (∫ p : ℝ × ℝ, f11 p) =
        ∫ p : ℝ × ℝ, (U_val p.1 p.2 - E_U) ^ 2 * (W_val p.1 p.2 - E_W) * rho p.1 p.2 := by
      rw [← integral_add h00 h01, ← integral_add h001 h10, ← integral_add h0010 h11]
      congr 1
      funext p
      dsimp only [f00, f01, f10, f11]
      rw [E_U_centered_identity p.1 p.2, E_W_centered_identity p.1 p.2]
      dsimp only [μ0, μ1]
      ring
    dsimp only [f00, f01, f10, f11] at hlin
    simp only [integral_const_mul] at hlin
    have hfact : -4 * (-4 * (-Z⁻¹ * ∫ p : ℝ × ℝ, (p.1 - μ0) * (2 * (p.1 - μ0) - (p.2 - μ1)) * (p.1 - μ0) * rho p.1 p.2) +
          5 * (-Z⁻¹ * ∫ p : ℝ × ℝ, (p.1 - μ0) * (2 * (p.1 - μ0) - (p.2 - μ1)) * (p.2 - μ1) * rho p.1 p.2)) +
        5 * (-4 * (-Z⁻¹ * ∫ p : ℝ × ℝ, (p.2 - μ1) * (2 * (p.1 - μ0) - (p.2 - μ1)) * (p.1 - μ0) * rho p.1 p.2) +
          5 * (-Z⁻¹ * ∫ p : ℝ × ℝ, (p.2 - μ1) * (2 * (p.1 - μ0) - (p.2 - μ1)) * (p.2 - μ1) * rho p.1 p.2)) =
        -(Z⁻¹ * ((16 * ∫ p : ℝ × ℝ, (p.1 - μ0) * (2 * (p.1 - μ0) - (p.2 - μ1)) * (p.1 - μ0) * rho p.1 p.2) +
          (-20 * ∫ p : ℝ × ℝ, (p.1 - μ0) * (2 * (p.1 - μ0) - (p.2 - μ1)) * (p.2 - μ1) * rho p.1 p.2) +
          (-20 * ∫ p : ℝ × ℝ, (p.2 - μ1) * (2 * (p.1 - μ0) - (p.2 - μ1)) * (p.1 - μ0) * rho p.1 p.2) +
          (25 * ∫ p : ℝ × ℝ, (p.2 - μ1) * (2 * (p.1 - μ0) - (p.2 - μ1)) * (p.2 - μ1) * rho p.1 p.2))) := by
      ring
    rw [hfact, hlin]
  rw [hsum, centered_cubic_expansion]
  linarith [centered_cubic_pos]

end MO351829Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351829.main) := by
  intro h
  have hpsd := h MO351829Disproof.Sigma MO351829Disproof.sigma_posDef
  have hnonneg := hpsd.dotProduct_mulVec_nonneg MO351829Disproof.tVec
  exact absurd hnonneg (not_le_of_gt MO351829Disproof.thirdMoment_quad_neg)
