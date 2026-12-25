-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_206131
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

open scoped BigOperators Interval
open Set OMA.S_mo_206131

namespace OMA.Disproof_mo_206131

/-! ### Part 1: Elementary 1D Sturm-Liouville solution with q(s) > 1 everywhere -/

noncomputable def se (s : ℝ) : ℝ := (Real.cosh s)⁻¹

noncomputable def th (s : ℝ) : ℝ := Real.sinh s / Real.cosh s

lemma cosh_ne_zero (s : ℝ) : Real.cosh s ≠ 0 := ne_of_gt (Real.cosh_pos s)

lemma one_le_cosh_val (s : ℝ) : 1 ≤ Real.cosh s := by
  have hsq := Real.cosh_sq_sub_sinh_sq s
  have hpos := Real.cosh_pos s
  nlinarith [sq_nonneg (Real.sinh s)]

lemma se_pos (s : ℝ) : 0 < se s := inv_pos.mpr (Real.cosh_pos s)

lemma se_ne_zero (s : ℝ) : se s ≠ 0 := ne_of_gt (se_pos s)

lemma se_le_one (s : ℝ) : se s ≤ 1 := inv_le_one_of_one_le₀ (one_le_cosh_val s)

lemma th_sq_add_se_sq (s : ℝ) : th s ^ 2 + se s ^ 2 = 1 := by
  have h := Real.cosh_sq_sub_sinh_sq s
  have hc := cosh_ne_zero s
  unfold th se
  field_simp
  linarith

lemma hasDerivAt_se (s : ℝ) : HasDerivAt se (-se s * th s) s := by
  refine ((Real.hasDerivAt_cosh s).fun_inv (cosh_ne_zero s)).congr_deriv ?_
  unfold se th
  have hc := cosh_ne_zero s
  field_simp

lemma hasDerivAt_th (s : ℝ) : HasDerivAt th (se s ^ 2) s := by
  refine ((Real.hasDerivAt_sinh s).fun_div (Real.hasDerivAt_cosh s) (cosh_ne_zero s)).congr_deriv ?_
  have hsq := Real.cosh_sq_sub_sinh_sq s
  have hc := cosh_ne_zero s
  unfold se
  field_simp
  linarith

lemma contDiff_cosh_val : ContDiff ℝ ⊤ Real.cosh := by
  have h : Real.cosh = fun x => (Real.exp x + Real.exp (-x)) / 2 := by
    ext x; exact Real.cosh_eq x
  rw [h]
  exact (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).div_const 2

lemma contDiff_sinh_val : ContDiff ℝ ⊤ Real.sinh := by
  have h : Real.sinh = fun x => (Real.exp x - Real.exp (-x)) / 2 := by
    ext x; exact Real.sinh_eq x
  rw [h]
  exact (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2

lemma contDiff_se : ContDiff ℝ ⊤ se :=
  contDiff_cosh_val.inv cosh_ne_zero

lemma contDiff_th : ContDiff ℝ ⊤ th :=
  contDiff_sinh_val.div contDiff_cosh_val cosh_ne_zero

noncomputable def w0 (s : ℝ) : ℝ :=
  se s * (1 + (1 / 50 : ℝ) * se s ^ 2)

noncomputable def w0' (s : ℝ) : ℝ :=
  -se s * th s * (1 + (3 / 50 : ℝ) * se s ^ 2)

noncomputable def G0 (s : ℝ) : ℝ :=
  th s + (1 / 25 : ℝ) * (th s - th s ^ 3 / 3) +
    (1 / 2500 : ℝ) * (th s - 2 * th s ^ 3 / 3 + th s ^ 5 / 5)

noncomputable def q0 (s : ℝ) : ℝ :=
  1 + (1 / 25 : ℝ) * se s ^ 4 * ((27 / 25 : ℝ) - (3 / 50 : ℝ) * se s ^ 2) /
    (1 + (1 / 50 : ℝ) * se s ^ 2) ^ 2

lemma w0_pos (s : ℝ) : 0 < w0 s := by
  unfold w0
  have hs := se_pos s
  positivity

lemma w0_ne_zero (s : ℝ) : w0 s ≠ 0 := ne_of_gt (w0_pos s)

lemma one_add_se_sq_pos (s : ℝ) : 0 < 1 + (1 / 50 : ℝ) * se s ^ 2 := by
  have hs := se_pos s
  positivity

lemma one_lt_q0 (s : ℝ) : 1 < q0 s := by
  unfold q0
  have hs : 0 < se s := se_pos s
  have hs1 : se s ≤ 1 := se_le_one s
  have hsq : se s ^ 2 ≤ 1 := by nlinarith
  have hnum : 0 < (27 / 25 : ℝ) - (3 / 50 : ℝ) * se s ^ 2 := by linarith
  have hden : 0 < (1 + (1 / 50 : ℝ) * se s ^ 2) ^ 2 := sq_pos_of_pos (one_add_se_sq_pos s)
  have hfrac : 0 < (1 / 25 : ℝ) * se s ^ 4 * ((27 / 25 : ℝ) - (3 / 50 : ℝ) * se s ^ 2) /
      (1 + (1 / 50 : ℝ) * se s ^ 2) ^ 2 := by positivity
  linarith

lemma hasDerivAt_w0 (s : ℝ) : HasDerivAt w0 (w0' s) s := by
  have hse := hasDerivAt_se s
  have hpow : HasDerivAt (fun x => se x ^ 2) (2 * se s ^ 1 * (-se s * th s)) s :=
    (hse.fun_pow 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x => 1 + (1 / 50 : ℝ) * se x ^ 2)
      ((1 / 50 : ℝ) * (2 * se s ^ 1 * (-se s * th s))) s :=
    ((hasDerivAt_const s (1 : ℝ)).fun_add (hpow.const_mul (1 / 50 : ℝ))).congr_deriv (by ring)
  refine (hse.fun_mul h2).congr_deriv ?_
  unfold w0'
  ring

lemma hasDerivAt_G0 (s : ℝ) : HasDerivAt G0 (w0 s ^ 2) s := by
  have hth := hasDerivAt_th s
  have h3 : HasDerivAt (fun x => th x ^ 3) (3 * th s ^ 2 * se s ^ 2) s :=
    (hth.fun_pow 3).congr_deriv (by ring)
  have h5 : HasDerivAt (fun x => th x ^ 5) (5 * th s ^ 4 * se s ^ 2) s :=
    (hth.fun_pow 5).congr_deriv (by ring)
  have hG : HasDerivAt G0
      (se s ^ 2 + (1 / 25 : ℝ) * (se s ^ 2 - 3 * th s ^ 2 * se s ^ 2 / 3) +
        (1 / 2500 : ℝ) * (se s ^ 2 - 2 * (3 * th s ^ 2 * se s ^ 2) / 3 +
          5 * th s ^ 4 * se s ^ 2 / 5)) s := by
    unfold G0
    exact ((hth.fun_add ((hth.fun_sub (h3.div_const 3)).const_mul (1 / 25 : ℝ))).fun_add
      (((hth.fun_sub ((h3.const_mul 2).div_const 3)).fun_add (h5.div_const 5)).const_mul
        (1 / 2500 : ℝ)))
  refine hG.congr_deriv ?_
  have hsq : th s ^ 2 = 1 - se s ^ 2 := by linarith [th_sq_add_se_sq s]
  have hth4 : th s ^ 4 = (1 - se s ^ 2) ^ 2 := by
    rw [show th s ^ 4 = (th s ^ 2) ^ 2 by ring, hsq]
  unfold w0
  rw [hth4, hsq]
  ring

lemma strictMono_G0 : StrictMono G0 :=
  strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_G0 s).deriv]
    exact sq_pos_of_pos (w0_pos s)

lemma contDiff_w0 : ContDiff ℝ ⊤ w0 :=
  contDiff_se.mul (contDiff_const.add (contDiff_const.mul (contDiff_se.pow 2)))

lemma contDiff_G0 : ContDiff ℝ ⊤ G0 := by
  unfold G0
  exact ((contDiff_th.add
    (contDiff_const.mul (contDiff_th.sub ((contDiff_th.pow 3).div_const 3)))).add
    (contDiff_const.mul
      ((contDiff_th.sub ((contDiff_const.mul (contDiff_th.pow 3)).div_const 3)).add
        ((contDiff_th.pow 5).div_const 5))))

lemma contDiff_q0 : ContDiff ℝ ⊤ q0 := by
  unfold q0
  refine contDiff_const.add ?_
  refine ((contDiff_const.mul (contDiff_se.pow 4)).mul
    (contDiff_const.sub (contDiff_const.mul (contDiff_se.pow 2)))).div ?_ ?_
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_se.pow 2))).pow 2
  · intro s
    exact ne_of_gt (sq_pos_of_pos (one_add_se_sq_pos s))

noncomputable def u1 (s : ℝ) : ℝ := (w0 s)⁻¹

noncomputable def u1' (s : ℝ) : ℝ := -w0' s / w0 s ^ 2

noncomputable def u2 (s : ℝ) : ℝ := G0 s / w0 s

noncomputable def u2' (s : ℝ) : ℝ := w0 s + G0 s * u1' s

lemma hasDerivAt_u1 (s : ℝ) : HasDerivAt u1 (u1' s) s := by
  refine ((hasDerivAt_w0 s).fun_inv (w0_ne_zero s)).congr_deriv ?_
  unfold u1'
  ring

lemma hasDerivAt_w0' (s : ℝ) :
    HasDerivAt w0'
      ((se s * th s ^ 2 - se s ^ 3) * (1 + (3 / 50 : ℝ) * se s ^ 2) +
        (3 / 25 : ℝ) * se s ^ 3 * th s ^ 2) s := by
  have hse := hasDerivAt_se s
  have hth := hasDerivAt_th s
  have h1 : HasDerivAt (fun x => -se x * th x)
      (-(-se s * th s) * th s + -se s * se s ^ 2) s :=
    hse.fun_neg.fun_mul hth
  have h2 : HasDerivAt (fun x => 1 + (3 / 50 : ℝ) * se x ^ 2)
      ((3 / 50 : ℝ) * (2 * se s ^ 1 * (-se s * th s))) s := by
    have hp : HasDerivAt (fun x => se x ^ 2) (2 * se s ^ 1 * (-se s * th s)) s :=
      (hse.fun_pow 2).congr_deriv (by ring)
    exact ((hasDerivAt_const s (1 : ℝ)).fun_add (hp.const_mul (3 / 50 : ℝ))).congr_deriv (by ring)
  refine (h1.fun_mul h2).congr_deriv ?_
  ring

lemma hasDerivAt_u1' (s : ℝ) : HasDerivAt u1' (q0 s * u1 s) s := by
  have hw := hasDerivAt_w0 s
  have hwp := hasDerivAt_w0' s
  have hsqw : HasDerivAt (fun x => w0 x ^ 2) (2 * w0 s ^ 1 * w0' s) s :=
    (hw.fun_pow 2).congr_deriv (by ring)
  have hd : HasDerivAt u1'
      ((-((se s * th s ^ 2 - se s ^ 3) * (1 + (3 / 50 : ℝ) * se s ^ 2) +
        (3 / 25 : ℝ) * se s ^ 3 * th s ^ 2) * w0 s ^ 2 -
        -w0' s * (2 * w0 s ^ 1 * w0' s)) / (w0 s ^ 2) ^ 2) s := by
    unfold u1'
    exact hwp.fun_neg.fun_div hsqw (ne_of_gt (sq_pos_of_pos (w0_pos s)))
  refine hd.congr_deriv ?_
  have hth2 : th s ^ 2 = 1 - se s ^ 2 := by linarith [th_sq_add_se_sq s]
  have hse : se s ≠ 0 := se_ne_zero s
  have h1 : 1 + (1 / 50 : ℝ) * se s ^ 2 ≠ 0 := ne_of_gt (one_add_se_sq_pos s)
  unfold q0 u1 w0 w0'
  field_simp
  rw [hth2]
  ring

lemma hasDerivAt_u2 (s : ℝ) : HasDerivAt u2 (u2' s) s := by
  refine ((hasDerivAt_G0 s).fun_div (hasDerivAt_w0 s) (w0_ne_zero s)).congr_deriv ?_
  unfold u2' u1'
  have hw := w0_ne_zero s
  field_simp
  ring

lemma hasDerivAt_u2' (s : ℝ) : HasDerivAt u2' (q0 s * u2 s) s := by
  have hw := hasDerivAt_w0 s
  have hG := hasDerivAt_G0 s
  have hu1' := hasDerivAt_u1' s
  have h : HasDerivAt u2' (w0' s + (w0 s ^ 2 * u1' s + G0 s * (q0 s * u1 s))) s := by
    unfold u2'
    exact hw.fun_add (hG.fun_mul hu1')
  refine h.congr_deriv ?_
  unfold u2 u1 u1'
  have hw0 := w0_ne_zero s
  field_simp
  ring

lemma wronskian (s : ℝ) : u1 s * u2' s - u1' s * u2 s = 1 := by
  unfold u1 u2 u2'
  have hw0 := w0_ne_zero s
  field_simp
  ring

lemma contDiff_u1 : ContDiff ℝ ⊤ u1 := contDiff_w0.inv w0_ne_zero

lemma contDiff_u2 : ContDiff ℝ ⊤ u2 := contDiff_G0.div contDiff_w0 w0_ne_zero

/-! ### Part 2: Shifted Jacobi field J and counterexample evaluation -/

noncomputable def s0 : ℝ := Real.log 5

noncomputable def Lval : ℝ := 2 * Real.log 5

noncomputable def q (s : ℝ) : ℝ := q0 (s - s0)

lemma one_lt_q (s : ℝ) : 1 < q s := one_lt_q0 (s - s0)

lemma contDiff_q : ContDiff ℝ ⊤ q :=
  contDiff_q0.comp (contDiff_id.sub contDiff_const)

noncomputable def y (r t : ℝ) : ℝ :=
  u1 (r - s0) * u2 (t - s0) - u2 (r - s0) * u1 (t - s0)

lemma y_eq_div (r t : ℝ) : y r t = (G0 (t - s0) - G0 (r - s0)) / (w0 (r - s0) * w0 (t - s0)) := by
  unfold y u1 u2
  have hr := w0_ne_zero (r - s0)
  have ht := w0_ne_zero (t - s0)
  field_simp

lemma y_pos {r t : ℝ} (hrt : r < t) : 0 < y r t := by
  rw [y_eq_div]
  have hG : G0 (r - s0) < G0 (t - s0) := strictMono_G0 (by linarith)
  have hr := w0_pos (r - s0)
  have ht := w0_pos (t - s0)
  exact div_pos (sub_pos.mpr hG) (mul_pos hr ht)

noncomputable def y_t (r t : ℝ) : ℝ :=
  u1 (r - s0) * u2' (t - s0) - u2 (r - s0) * u1' (t - s0)

noncomputable def y_r (r t : ℝ) : ℝ :=
  u1' (r - s0) * u2 (t - s0) - u2' (r - s0) * u1 (t - s0)

noncomputable def y_rt (r t : ℝ) : ℝ :=
  u1' (r - s0) * u2' (t - s0) - u2' (r - s0) * u1' (t - s0)

lemma hasDerivAt_sub_const_shift (c t : ℝ) : HasDerivAt (fun s : ℝ => s - c) 1 t :=
  ((hasDerivAt_id t).sub_const c)

lemma hasDerivAt_y_t (r t : ℝ) : HasDerivAt (fun s => y r s) (y_t r t) t := by
  have hsub := hasDerivAt_sub_const_shift s0 t
  have hu2 : HasDerivAt (fun s => u2 (s - s0)) (u2' (t - s0)) t := by
    have h := (hasDerivAt_u2 (t - s0)).comp t hsub
    exact h.congr_deriv (mul_one _)
  have hu1 : HasDerivAt (fun s => u1 (s - s0)) (u1' (t - s0)) t := by
    have h := (hasDerivAt_u1 (t - s0)).comp t hsub
    exact h.congr_deriv (mul_one _)
  unfold y y_t
  exact (hu2.const_mul _).fun_sub (hu1.const_mul _)

lemma hasDerivAt_y_tt (r t : ℝ) :
    HasDerivAt (fun s => deriv (fun u => y r u) s) (q t * y r t) t := by
  have heq : (fun s => deriv (fun u => y r u) s) = fun s => y_t r s := by
    ext s
    exact (hasDerivAt_y_t r s).deriv
  rw [heq]
  have hsub := hasDerivAt_sub_const_shift s0 t
  have hu2' : HasDerivAt (fun s => u2' (s - s0)) (q0 (t - s0) * u2 (t - s0)) t := by
    have h := (hasDerivAt_u2' (t - s0)).comp t hsub
    exact h.congr_deriv (mul_one _)
  have hu1' : HasDerivAt (fun s => u1' (s - s0)) (q0 (t - s0) * u1 (t - s0)) t := by
    have h := (hasDerivAt_u1' (t - s0)).comp t hsub
    exact h.congr_deriv (mul_one _)
  have h := (hu2'.const_mul (u1 (r - s0))).fun_sub (hu1'.const_mul (u2 (r - s0)))
  refine h.congr_deriv ?_
  unfold q y
  ring

lemma hasDerivAt_y_r (r t : ℝ) : HasDerivAt (fun p => y p t) (y_r r t) r := by
  have hsub := hasDerivAt_sub_const_shift s0 r
  have hu1 : HasDerivAt (fun p => u1 (p - s0)) (u1' (r - s0)) r := by
    have h := (hasDerivAt_u1 (r - s0)).comp r hsub
    exact h.congr_deriv (mul_one _)
  have hu2 : HasDerivAt (fun p => u2 (p - s0)) (u2' (r - s0)) r := by
    have h := (hasDerivAt_u2 (r - s0)).comp r hsub
    exact h.congr_deriv (mul_one _)
  unfold y y_r
  exact (hu1.mul_const _).fun_sub (hu2.mul_const _)

lemma hasDerivAt_y_rt (r t : ℝ) : HasDerivAt (fun p => y_t p t) (y_rt r t) r := by
  have hsub := hasDerivAt_sub_const_shift s0 r
  have hu1 : HasDerivAt (fun p => u1 (p - s0)) (u1' (r - s0)) r := by
    have h := (hasDerivAt_u1 (r - s0)).comp r hsub
    exact h.congr_deriv (mul_one _)
  have hu2 : HasDerivAt (fun p => u2 (p - s0)) (u2' (r - s0)) r := by
    have h := (hasDerivAt_u2 (r - s0)).comp r hsub
    exact h.congr_deriv (mul_one _)
  unfold y_t y_rt
  exact (hu1.mul_const _).fun_sub (hu2.mul_const _)

noncomputable def Jfield : JacobiField 3 :=
  fun r t => y r t • (1 : Matrix (Fin 3) (Fin 3) ℝ)

lemma candle_Jfield (r t : ℝ) : candle Jfield r t = y r t ^ 3 := by
  unfold candle Jfield
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

lemma diffExpr_cube (f : ℝ → ℝ → ℝ) (ft fr frt : ℝ → ℝ → ℝ) (r t : ℝ)
    (hft : ∀ p, HasDerivAt (fun s => f p s) (ft p t) t)
    (hfr : HasDerivAt (fun p => f p t) (fr r t) r)
    (hfrt : HasDerivAt (fun p => ft p t) (frt r t) r) :
    differentialExpression 3 (fun p s => f p s ^ 3) r t =
      -(6 * f r t * fr r t * ft r t + 3 * f r t ^ 2 * frt r t) -
        3 * (3 * f r t ^ 2 * ft r t) +
        3 * (3 * f r t ^ 2 * fr r t) +
        9 * f r t ^ 3 := by
  unfold differentialExpression
  have hd_t : ∀ p, deriv (fun s => f p s ^ 3) t = 3 * f p t ^ 2 * ft p t := fun p =>
    ((hft p).fun_pow 3).congr_deriv (by ring) |>.deriv
  have hd_r : deriv (fun p => f p t ^ 3) r = 3 * f r t ^ 2 * fr r t :=
    (hfr.fun_pow 3).congr_deriv (by ring) |>.deriv
  have hd_rt : deriv (fun p => deriv (fun s => f p s ^ 3) t) r =
      6 * f r t * fr r t * ft r t + 3 * f r t ^ 2 * frt r t := by
    have heq : (fun p => deriv (fun s => f p s ^ 3) t) = fun p => 3 * f p t ^ 2 * ft p t := by
      ext p; exact hd_t p
    rw [heq]
    have hsq : HasDerivAt (fun p => 3 * f p t ^ 2) (3 * (2 * f r t ^ 1 * fr r t)) r :=
      ((hfr.fun_pow 2).const_mul 3).congr_deriv (by ring)
    exact (hsq.fun_mul hfrt).congr_deriv (by ring) |>.deriv
  rw [hd_rt, hd_t r, hd_r]
  norm_num

lemma se_log5 : se (Real.log 5) = 5 / 13 := by
  unfold se
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
  norm_num

lemma th_log5 : th (Real.log 5) = 12 / 13 := by
  unfold th
  rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
  norm_num

lemma se_neg (s : ℝ) : se (-s) = se s := by
  unfold se; rw [Real.cosh_neg]

lemma th_neg (s : ℝ) : th (-s) = -th s := by
  unfold th; rw [Real.sinh_neg, Real.cosh_neg, neg_div]

lemma sinh_Lval : Real.sinh Lval = 312 / 25 := by
  unfold Lval
  rw [Real.sinh_eq, Real.exp_neg]
  have h1 : Real.exp (2 * Real.log 5) = 25 := by
    rw [show 2 * Real.log 5 = Real.log 5 + Real.log 5 by ring, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 5)]
    norm_num
  rw [h1]
  norm_num

lemma cosh_Lval : Real.cosh Lval = 313 / 25 := by
  unfold Lval
  rw [Real.cosh_eq, Real.exp_neg]
  have h1 : Real.exp (2 * Real.log 5) = 25 := by
    rw [show 2 * Real.log 5 = Real.log 5 + Real.log 5 by ring, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 5)]
    norm_num
  rw [h1]
  norm_num

lemma diffExpr_Jfield_lt_hyperbolic :
    differentialExpression 3 (candle Jfield) 0 Lval <
      differentialExpression 3 (hyperbolic 3) 0 Lval := by
  have hc_eq : candle Jfield = fun r t => y r t ^ 3 := by
    ext r t; exact candle_Jfield r t
  have hh_eq : hyperbolic 3 = fun r t => Real.sinh (t - r) ^ 3 := rfl
  rw [hc_eq, hh_eq]
  rw [diffExpr_cube y y_t y_r y_rt 0 Lval
    (fun p => hasDerivAt_y_t p Lval) (hasDerivAt_y_r 0 Lval) (hasDerivAt_y_rt 0 Lval)]
  have hs1 : ∀ p, HasDerivAt (fun s => Real.sinh (s - p)) (Real.cosh (Lval - p)) Lval := fun p => by
    have h := (Real.hasDerivAt_sinh (Lval - p)).comp Lval (hasDerivAt_sub_const_shift p Lval)
    exact h.congr_deriv (mul_one _)
  have hs2 : HasDerivAt (fun p => Real.sinh (Lval - p)) (-Real.cosh (Lval - 0)) 0 := by
    have hsub : HasDerivAt (fun p : ℝ => Lval - p) (-1) 0 :=
      ((hasDerivAt_const 0 Lval).fun_sub (hasDerivAt_id 0)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_sinh (Lval - 0)).comp 0 hsub).congr_deriv (by ring)
  have hs3 : HasDerivAt (fun p => Real.cosh (Lval - p)) (-Real.sinh (Lval - 0)) 0 := by
    have hsub : HasDerivAt (fun p : ℝ => Lval - p) (-1) 0 :=
      ((hasDerivAt_const 0 Lval).fun_sub (hasDerivAt_id 0)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_cosh (Lval - 0)).comp 0 hsub).congr_deriv (by ring)
  rw [diffExpr_cube (fun r t => Real.sinh (t - r))
    (fun r t => Real.cosh (t - r))
    (fun r t => -Real.cosh (t - r))
    (fun r t => -Real.sinh (t - r)) 0 Lval hs1 hs2 hs3]
  have h0s : (0 : ℝ) - s0 = -Real.log 5 := by unfold s0; ring
  have hLs : Lval - s0 = Real.log 5 := by unfold Lval s0; ring
  have hL0 : Lval - 0 = Lval := sub_zero Lval
  rw [hL0, sinh_Lval, cosh_Lval]
  unfold y y_t y_r y_rt
  rw [h0s, hLs]
  unfold u2' u1' u1 u2 w0 w0' G0
  rw [se_neg, th_neg, se_log5, th_log5]
  norm_num

/-! ### Part 3: Coordinate derivative calculus on Point 3 -/

lemma coordinateDeriv_const (i : Index 3) (c : ℝ) (x : Point 3) :
    coordinateDeriv i (fun _ => c) x = 0 := by
  simp [coordinateDeriv, fderiv_const_apply]

lemma coordinateDeriv_add (i : Index 3) {f₁ f₂ : Point 3 → ℝ} {x : Point 3}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    coordinateDeriv i (fun y => f₁ y + f₂ y) x =
      coordinateDeriv i f₁ x + coordinateDeriv i f₂ x := by
  unfold coordinateDeriv
  rw [fderiv_fun_add hf₁ hf₂]
  rfl

lemma coordinateDeriv_sub (i : Index 3) {f₁ f₂ : Point 3 → ℝ} {x : Point 3}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    coordinateDeriv i (fun y => f₁ y - f₂ y) x =
      coordinateDeriv i f₁ x - coordinateDeriv i f₂ x := by
  unfold coordinateDeriv
  rw [fderiv_fun_sub hf₁ hf₂]
  rfl

lemma coordinateDeriv_mul (i : Index 3) {f₁ f₂ : Point 3 → ℝ} {x : Point 3}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    coordinateDeriv i (fun y => f₁ y * f₂ y) x =
      coordinateDeriv i f₁ x * f₂ x + f₁ x * coordinateDeriv i f₂ x := by
  unfold coordinateDeriv
  rw [fderiv_fun_mul hf₁ hf₂]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma coordinateDeriv_const_mul (i : Index 3) (c : ℝ) {f : Point 3 → ℝ} {x : Point 3}
    (hf : DifferentiableAt ℝ f x) :
    coordinateDeriv i (fun y => c * f y) x = c * coordinateDeriv i f x := by
  rw [coordinateDeriv_mul i (differentiableAt_const c) hf, coordinateDeriv_const]
  ring

lemma coordinateDeriv_div_const (i : Index 3) (c : ℝ) {f : Point 3 → ℝ} {x : Point 3}
    (hf : DifferentiableAt ℝ f x) :
    coordinateDeriv i (fun y => f y / c) x = coordinateDeriv i f x / c := by
  have h : (fun y => f y / c) = fun y => c⁻¹ * f y := by ext y; ring
  rw [h, coordinateDeriv_const_mul i c⁻¹ hf]
  ring

lemma coordinateDeriv_proj (i j : Index 3) (x : Point 3) :
    coordinateDeriv i (fun y => y j) x = if i = j then 1 else 0 := by
  unfold coordinateDeriv
  let P : Point 3 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Index 3 => ℝ) j
  have h : HasFDerivAt (fun y : Point 3 => y j) P x := P.hasFDerivAt
  rw [h.fderiv]
  simp [P, Pi.single_apply, eq_comm]

lemma coordinateDeriv_sum {ι : Type*} (s : Finset ι) (i : Index 3)
    (F : ι → Point 3 → ℝ) (x : Point 3)
    (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) x) :
    coordinateDeriv i (fun y => ∑ a ∈ s, F a y) x =
      ∑ a ∈ s, coordinateDeriv i (F a) x := by
  unfold coordinateDeriv
  rw [fderiv_fun_sum hF]
  simp

lemma coordinateDeriv_comp_zero (i : Index 3) {h : ℝ → ℝ} {x : Point 3}
    (hh : DifferentiableAt ℝ h (x 0)) :
    coordinateDeriv i (fun y => h (y 0)) x = if i = 0 then deriv h (x 0) else 0 := by
  unfold coordinateDeriv
  let P : Point 3 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Index 3 => ℝ) (0 : Index 3)
  have h1 : HasFDerivAt (fun y : Point 3 => y 0) P x := P.hasFDerivAt
  have h2 : HasFDerivAt (fun y : Point 3 => h (y 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv h (x 0))).comp P) x :=
    hh.hasDerivAt.hasFDerivAt.comp x h1
  rw [h2.fderiv]
  simp [P, Pi.single_apply, eq_comm]

lemma contDiff_coordinateDeriv (i : Index 3) {f : Point 3 → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (coordinateDeriv i f) := by
  have hf' : ContDiff ℝ ⊤ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp hf'

lemma coordinateDeriv_comm (i j : Index 3) {f : Point 3 → ℝ} (hf : ContDiff ℝ ⊤ f) (x : Point 3) :
    coordinateDeriv i (coordinateDeriv j f) x = coordinateDeriv j (coordinateDeriv i f) x := by
  have hf2 : ContDiffAt ℝ 2 f x := (hf.of_le (by simp)).contDiffAt
  have hsymm := hf2.isSymmSndFDerivAt (by simp)
  have hfd : ContDiff ℝ ⊤ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := hfd.differentiable (by simp) x
  have hder : ∀ k : Index 3,
      HasFDerivAt (coordinateDeriv k f)
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ f) x)) x := fun k => by
    let E : (Point 3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))
    exact E.hasFDerivAt.comp x hd.hasFDerivAt
  change (fderiv ℝ (coordinateDeriv j f) x) (Pi.single i 1) =
    (fderiv ℝ (coordinateDeriv i f) x) (Pi.single j 1)
  rw [(hder j).fderiv, (hder i).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

/-! ### Part 4: The Fermi metric g, curvature tensor, and open neighborhood U -/

noncomputable def rSq (x : Point 3) : ℝ :=
  ∑ b : Fin 3, (x b.succ) ^ 2

noncomputable def diagFun (x : Point 3) (i : Index 3) : ℝ :=
  if i = 0 then 1 + q (x 0) * rSq x else 1 + rSq x

noncomputable def gMetric : MetricField 3 :=
  fun x => Matrix.diagonal (diagFun x)

lemma rSq_nonneg (x : Point 3) : 0 ≤ rSq x :=
  Finset.sum_nonneg fun b _ => sq_nonneg (x b.succ)

lemma rSq_axis (t : ℝ) : rSq (axis (k := 3) t) = 0 := by
  unfold rSq axis
  refine Finset.sum_eq_zero fun b _ => ?_
  have hne : b.succ ≠ (0 : Index 3) := Fin.succ_ne_zero b
  simp

lemma one_le_diagFun (x : Point 3) (i : Index 3) : 1 ≤ diagFun x i := by
  unfold diagFun
  split_ifs
  · have hq : 0 < q (x 0) := by linarith [one_lt_q (x 0)]
    have hr := rSq_nonneg x
    nlinarith
  · linarith [rSq_nonneg x]

lemma diagFun_pos (x : Point 3) (i : Index 3) : 0 < diagFun x i :=
  lt_of_lt_of_le zero_lt_one (one_le_diagFun x i)

lemma diagFun_ne_zero (x : Point 3) (i : Index 3) : diagFun x i ≠ 0 :=
  ne_of_gt (diagFun_pos x i)

lemma diagFun_axis (t : ℝ) (i : Index 3) : diagFun (axis (k := 3) t) i = 1 := by
  unfold diagFun
  rw [rSq_axis]
  split_ifs <;> ring

lemma gMetric_axis (t : ℝ) : gMetric (axis (k := 3) t) = 1 := by
  unfold gMetric
  have h : diagFun (axis (k := 3) t) = fun _ => 1 := funext (diagFun_axis t)
  rw [h, Matrix.diagonal_one]

lemma gMetric_inv (x : Point 3) :
    (gMetric x)⁻¹ = Matrix.diagonal (fun i => (diagFun x i)⁻¹) := by
  unfold gMetric
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  have h : (fun i => diagFun x i * (diagFun x i)⁻¹) = fun _ => 1 := by
    ext i; exact mul_inv_cancel₀ (diagFun_ne_zero x i)
  rw [h, Matrix.diagonal_one]

lemma contDiff_rSq : ContDiff ℝ ⊤ rSq := by
  unfold rSq
  exact ContDiff.sum fun b _ => (contDiff_apply ℝ ℝ b.succ).pow 2

lemma contDiff_diagFun (i : Index 3) : ContDiff ℝ ⊤ (fun x => diagFun x i) := by
  unfold diagFun
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    exact contDiff_const.add ((contDiff_q.comp (contDiff_apply ℝ ℝ 0)).mul contDiff_rSq)
  · simp only [hi, ↓reduceIte]
    exact contDiff_const.add contDiff_rSq

lemma contDiff_gMetric (i j : Index 3) : ContDiff ℝ ⊤ (fun x => gMetric x i j) := by
  unfold gMetric
  by_cases hij : i = j
  · subst hij
    simpa [Matrix.diagonal_apply_eq] using contDiff_diagFun i
  · have h : (fun x => Matrix.diagonal (diagFun x) i j) = fun _ => 0 := by
      ext x; exact Matrix.diagonal_apply_ne _ hij
    rw [h]
    exact contDiff_const

lemma gMetric_symm (x : Point 3) (i j : Index 3) : gMetric x i j = gMetric x j i := by
  unfold gMetric
  by_cases hij : i = j
  · subst hij; rfl
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]

lemma inner_gMetric (x u v : Point 3) :
    OMA.S_mo_206131.inner gMetric x u v = ∑ i : Index 3, diagFun x i * u i * v i := by
  unfold OMA.S_mo_206131.inner gMetric
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]; ring
  · intro j _ hji
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
    ring
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma gMetric_posDef (x : Point 3) (u : Point 3) (hu : u ≠ 0) :
    0 < OMA.S_mo_206131.inner gMetric x u u := by
  rw [inner_gMetric]
  have hex : ∃ i : Index 3, u i ≠ 0 := by
    by_contra h
    exact hu (funext fun i => Classical.byContradiction fun hi => h ⟨i, hi⟩)
  obtain ⟨i₀, hi₀⟩ := hex
  have hterm : 0 < diagFun x i₀ * u i₀ * u i₀ := by
    have hd := diagFun_pos x i₀
    have hsq : 0 < u i₀ * u i₀ := mul_self_pos.mpr hi₀
    nlinarith
  have hnn : ∀ i ∈ (Finset.univ : Finset (Index 3)), 0 ≤ diagFun x i * u i * u i := fun i _ => by
    have hd := diagFun_pos x i
    have hsq : 0 ≤ u i * u i := mul_self_nonneg (u i)
    nlinarith
  exact lt_of_lt_of_le hterm (Finset.single_le_sum hnn (Finset.mem_univ i₀))

/-! ### Part 5: Christoffel symbols and curvature symmetries for gMetric -/

noncomputable def dDiag (p a : Index 3) (x : Point 3) : ℝ :=
  coordinateDeriv p (fun y => diagFun y a) x

noncomputable def gammaLower (l i j : Index 3) (x : Point 3) : ℝ :=
  ((if j = l then dDiag i l x else 0) +
    (if i = l then dDiag j l x else 0) -
    (if i = j then dDiag l i x else 0)) / 2

lemma coordinateDeriv_gMetric (p a b : Index 3) (x : Point 3) :
    coordinateDeriv p (fun y => gMetric y a b) x =
      if a = b then dDiag p a x else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, dDiag, gMetric, Matrix.diagonal_apply_eq]
  · simp only [hab, ↓reduceIte]
    have h : (fun y => gMetric y a b) = fun _ => 0 := by
      ext y; exact Matrix.diagonal_apply_ne _ hab
    rw [h, coordinateDeriv_const]

lemma christoffel_gMetric (l i j : Index 3) (x : Point 3) :
    christoffel gMetric l i j x = (diagFun x l)⁻¹ * gammaLower l i j x := by
  unfold christoffel gammaLower
  rw [gMetric_inv]
  rw [Finset.sum_eq_single l]
  · simp only [Matrix.diagonal_apply_eq, coordinateDeriv_gMetric]
    split_ifs <;> subst_vars <;> ring
  · intro m _ hml
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hml)]
    ring
  · intro hl; exact absurd (Finset.mem_univ l) hl

lemma contDiff_dDiag (p a : Index 3) : ContDiff ℝ ⊤ (dDiag p a) :=
  contDiff_coordinateDeriv p (contDiff_diagFun a)

lemma contDiff_gammaLower (l i j : Index 3) : ContDiff ℝ ⊤ (gammaLower l i j) := by
  unfold gammaLower
  have h1 : ContDiff ℝ ⊤ (fun x => if j = l then dDiag i l x else 0) := by
    split_ifs
    · exact contDiff_dDiag i l
    · exact contDiff_const
  have h2 : ContDiff ℝ ⊤ (fun x => if i = l then dDiag j l x else 0) := by
    split_ifs
    · exact contDiff_dDiag j l
    · exact contDiff_const
  have h3 : ContDiff ℝ ⊤ (fun x => if i = j then dDiag l i x else 0) := by
    split_ifs
    · exact contDiff_dDiag l i
    · exact contDiff_const
  exact ((h1.add h2).sub h3).div_const 2

lemma contDiff_christoffel_gMetric (l i j : Index 3) :
    ContDiff ℝ ⊤ (christoffel gMetric l i j) := by
  have h : christoffel gMetric l i j = fun x => (diagFun x l)⁻¹ * gammaLower l i j x := by
    ext x; exact christoffel_gMetric l i j x
  rw [h]
  exact ((contDiff_diagFun l).inv (fun x => diagFun_ne_zero x l)).mul (contDiff_gammaLower l i j)

lemma continuous_curvature_gMetric (l h i j : Index 3) :
    Continuous (curvature gMetric l h i j) := by
  unfold curvature
  refine ((contDiff_coordinateDeriv i (contDiff_christoffel_gMetric l j h)).continuous.sub
    (contDiff_coordinateDeriv j (contDiff_christoffel_gMetric l i h)).continuous).add ?_
  refine continuous_finsetSum _ fun m _ => ?_
  exact ((contDiff_christoffel_gMetric l i m).continuous.mul
      (contDiff_christoffel_gMetric m j h).continuous).sub
    ((contDiff_christoffel_gMetric l j m).continuous.mul
      (contDiff_christoffel_gMetric m i h).continuous)

lemma gammaLower_add_symm (l h i : Index 3) (x : Point 3) :
    gammaLower l i h x + gammaLower h i l x =
      if l = h then dDiag i l x else 0 := by
  unfold gammaLower
  by_cases hlh : l = h
  · subst hlh
    simp only [↓reduceIte]
    by_cases hil : i = l
    · subst hil; simp
    · simp [hil]
  · simp only [hlh, ↓reduceIte, Ne.symm hlh]
    by_cases hil : i = l
    · subst hil; simp [hlh]; ring
    · by_cases hih : i = h
      · subst hih; simp [Ne.symm hlh]; ring
      · simp [hil, hih]

lemma curvature_antisymm_second (l h i j : Index 3) (x : Point 3) :
    curvature gMetric l h i j x = -curvature gMetric l h j i x := by
  unfold curvature
  have hsum : (∑ m : Index 3,
      (christoffel gMetric l i m x * christoffel gMetric m j h x -
        christoffel gMetric l j m x * christoffel gMetric m i h x)) =
      -(∑ m : Index 3,
        (christoffel gMetric l j m x * christoffel gMetric m i h x -
          christoffel gMetric l i m x * christoffel gMetric m j h x)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  linarith

lemma diagFun_mul_deriv_christoffel (l i j h : Index 3) (x : Point 3) :
    diagFun x l * coordinateDeriv i (christoffel gMetric l j h) x =
      coordinateDeriv i (gammaLower l j h) x -
        dDiag i l x * christoffel gMetric l j h x := by
  have heq : gammaLower l j h = fun y => diagFun y l * christoffel gMetric l j h y := by
    ext y
    rw [christoffel_gMetric]
    have hd := diagFun_ne_zero y l
    field_simp
  have hd1 : DifferentiableAt ℝ (fun y => diagFun y l) x :=
    (contDiff_diagFun l).differentiable (by simp) x
  have hd2 : DifferentiableAt ℝ (christoffel gMetric l j h) x :=
    (contDiff_christoffel_gMetric l j h).differentiable (by simp) x
  have hmul := coordinateDeriv_mul i hd1 hd2
  rw [← heq] at hmul
  change coordinateDeriv i (gammaLower l j h) x =
    dDiag i l x * christoffel gMetric l j h x +
      diagFun x l * coordinateDeriv i (christoffel gMetric l j h) x at hmul
  linarith

lemma curvature_antisymm_first (l h i j : Index 3) (x : Point 3) :
    diagFun x l * curvature gMetric l h i j x +
      diagFun x h * curvature gMetric h l i j x = 0 := by
  have hdl_i := diagFun_mul_deriv_christoffel l i j h x
  have hdl_j := diagFun_mul_deriv_christoffel l j i h x
  have hdh_i := diagFun_mul_deriv_christoffel h i j l x
  have hdh_j := diagFun_mul_deriv_christoffel h j i l x
  have hcomm :
      coordinateDeriv i (gammaLower l j h) x + coordinateDeriv i (gammaLower h j l) x -
        (coordinateDeriv j (gammaLower l i h) x + coordinateDeriv j (gammaLower h i l) x) = 0 := by
    have hi : coordinateDeriv i (gammaLower l j h) x + coordinateDeriv i (gammaLower h j l) x =
        coordinateDeriv i (fun y => gammaLower l j h y + gammaLower h j l y) x :=
      (coordinateDeriv_add i
        ((contDiff_gammaLower l j h).differentiable (by simp) x)
        ((contDiff_gammaLower h j l).differentiable (by simp) x)).symm
    have hj : coordinateDeriv j (gammaLower l i h) x + coordinateDeriv j (gammaLower h i l) x =
        coordinateDeriv j (fun y => gammaLower l i h y + gammaLower h i l y) x :=
      (coordinateDeriv_add j
        ((contDiff_gammaLower l i h).differentiable (by simp) x)
        ((contDiff_gammaLower h i l).differentiable (by simp) x)).symm
    rw [hi, hj]
    have hfun1 : (fun y => gammaLower l j h y + gammaLower h j l y) =
        fun y => if l = h then dDiag j l y else 0 := by
      ext y; exact gammaLower_add_symm l h j y
    have hfun2 : (fun y => gammaLower l i h y + gammaLower h i l y) =
        fun y => if l = h then dDiag i l y else 0 := by
      ext y; exact gammaLower_add_symm l h i y
    rw [hfun1, hfun2]
    by_cases hlh : l = h
    · simp only [hlh, ↓reduceIte]
      unfold dDiag
      rw [coordinateDeriv_comm i j (contDiff_diagFun h) x]
      ring
    · simp only [hlh, ↓reduceIte, coordinateDeriv_const, sub_self]
  have hquad : ∀ a b p q : Index 3,
      ∑ m : Index 3, diagFun x a * christoffel gMetric a p m x * christoffel gMetric m q b x =
        dDiag p a x * christoffel gMetric a q b x -
          ∑ m : Index 3, diagFun x m * christoffel gMetric m p a x * christoffel gMetric m q b x := by
    intro a b p q
    have h1 : ∀ m : Index 3,
        diagFun x a * christoffel gMetric a p m x = gammaLower a p m x := fun m => by
      rw [christoffel_gMetric]
      have hd := diagFun_ne_zero x a
      field_simp
    have h2 : ∀ m : Index 3,
        gammaLower a p m x = (if a = m then dDiag p a x else 0) - gammaLower m p a x := fun m => by
      linarith [gammaLower_add_symm a m p x]
    have h3 : ∀ m : Index 3,
        gammaLower m p a x = diagFun x m * christoffel gMetric m p a x := fun m => by
      rw [christoffel_gMetric]
      have hd := diagFun_ne_zero x m
      field_simp
    calc
      ∑ m : Index 3, diagFun x a * christoffel gMetric a p m x * christoffel gMetric m q b x
          = ∑ m : Index 3, ((if a = m then dDiag p a x else 0) -
              diagFun x m * christoffel gMetric m p a x) * christoffel gMetric m q b x := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [h1 m, h2 m, h3 m]
      _ = (∑ m : Index 3, (if a = m then dDiag p a x else 0) * christoffel gMetric m q b x) -
            ∑ m : Index 3, diagFun x m * christoffel gMetric m p a x * christoffel gMetric m q b x := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ => by ring
      _ = dDiag p a x * christoffel gMetric a q b x -
            ∑ m : Index 3, diagFun x m * christoffel gMetric m p a x * christoffel gMetric m q b x := by
            congr 1
            rw [Finset.sum_eq_single a]
            · simp
            · intro m _ hma; simp [Ne.symm hma]
            · intro ha; exact absurd (Finset.mem_univ a) ha
  have hexp :
      diagFun x l * curvature gMetric l h i j x +
        diagFun x h * curvature gMetric h l i j x =
      (coordinateDeriv i (gammaLower l j h) x + coordinateDeriv i (gammaLower h j l) x -
        (coordinateDeriv j (gammaLower l i h) x + coordinateDeriv j (gammaLower h i l) x)) +
      (∑ m : Index 3,
        (-diagFun x m * christoffel gMetric m i l x * christoffel gMetric m j h x +
          diagFun x m * christoffel gMetric m j l x * christoffel gMetric m i h x -
          diagFun x m * christoffel gMetric m i h x * christoffel gMetric m j l x +
          diagFun x m * christoffel gMetric m j h x * christoffel gMetric m i l x)) := by
    unfold curvature
    rw [mul_add, mul_sub, mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum]
    have hsplit : ∀ a b : Index 3,
        (∑ m : Index 3, diagFun x a *
          (christoffel gMetric a i m x * christoffel gMetric m j b x -
            christoffel gMetric a j m x * christoffel gMetric m i b x)) =
        (∑ m : Index 3, diagFun x a * christoffel gMetric a i m x * christoffel gMetric m j b x) -
        (∑ m : Index 3, diagFun x a * christoffel gMetric a j m x * christoffel gMetric m i b x) := by
      intro a b
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit l h, hsplit h l, hquad l h i j, hquad l h j i, hquad h l i j, hquad h l j i,
      hdl_i, hdl_j, hdh_i, hdh_j]
    have hcomb :
        (-(∑ m : Index 3, diagFun x m * christoffel gMetric m i l x * christoffel gMetric m j h x) +
          ∑ m : Index 3, diagFun x m * christoffel gMetric m j l x * christoffel gMetric m i h x -
          ∑ m : Index 3, diagFun x m * christoffel gMetric m i h x * christoffel gMetric m j l x +
          ∑ m : Index 3, diagFun x m * christoffel gMetric m j h x * christoffel gMetric m i l x) =
        ∑ m : Index 3,
          (-diagFun x m * christoffel gMetric m i l x * christoffel gMetric m j h x +
            diagFun x m * christoffel gMetric m j l x * christoffel gMetric m i h x -
            diagFun x m * christoffel gMetric m i h x * christoffel gMetric m j l x +
            diagFun x m * christoffel gMetric m j h x * christoffel gMetric m i l x) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, neg_mul]
    linarith
  rw [hexp, hcomm]
  have hzero : (∑ m : Index 3,
      (-diagFun x m * christoffel gMetric m i l x * christoffel gMetric m j h x +
        diagFun x m * christoffel gMetric m j l x * christoffel gMetric m i h x -
        diagFun x m * christoffel gMetric m i h x * christoffel gMetric m j l x +
        diagFun x m * christoffel gMetric m j h x * christoffel gMetric m i l x)) = 0 :=
    Finset.sum_eq_zero fun m _ => by ring
  linarith

/-! ### Part 6: Exact derivatives and curvature along the axis -/

lemma differentiableAt_proj (a : Index 3) (x : Point 3) :
    DifferentiableAt ℝ (fun y : Point 3 => y a) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Index 3 => ℝ) a).differentiableAt

lemma coordinateDeriv_rSq (i : Index 3) (x : Point 3) :
    coordinateDeriv i rSq x = if i = 0 then 0 else 2 * x i := by
  have hsum := coordinateDeriv_sum (Finset.univ : Finset (Fin 3)) i
    (fun b y => (y b.succ) ^ 2) x
    (fun b _ => (differentiableAt_proj b.succ x).pow 2)
  change coordinateDeriv i rSq x = ∑ b : Fin 3, coordinateDeriv i (fun y => (y b.succ) ^ 2) x at hsum
  rw [hsum]
  have hterm : ∀ b : Fin 3,
      coordinateDeriv i (fun y => (y b.succ) ^ 2) x =
        if i = b.succ then 2 * x b.succ else 0 := fun b => by
    have hsq : (fun y : Point 3 => (y b.succ) ^ 2) = fun y => y b.succ * y b.succ := by
      ext y; ring
    rw [hsq, coordinateDeriv_mul i (differentiableAt_proj b.succ x) (differentiableAt_proj b.succ x),
      coordinateDeriv_proj]
    split_ifs <;> ring
  simp_rw [hterm]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [(Fin.succ_ne_zero b).symm]
  · simp only [hi, ↓reduceIte]
    obtain ⟨b₀, rfl⟩ := Fin.exists_succ_eq.mpr hi
    rw [Finset.sum_eq_single b₀]
    · simp
    · intro b _ hbb₀
      have hne : b₀.succ ≠ b.succ := fun h => hbb₀ (Fin.succ_injective _ h).symm
      simp [hne]
    · intro hb; exact absurd (Finset.mem_univ b₀) hb

lemma dDiag_eq (i a : Index 3) (x : Point 3) :
    dDiag i a x =
      if a = 0 then
        (if i = 0 then deriv q (x 0) else 0) * rSq x +
          q (x 0) * (if i = 0 then 0 else 2 * x i)
      else
        if i = 0 then 0 else 2 * x i := by
  unfold dDiag diagFun
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte]
    have hq_diff : DifferentiableAt ℝ (fun y : Point 3 => q (y 0)) x :=
      (contDiff_q.comp (contDiff_apply ℝ ℝ 0)).differentiable (by simp) x
    have hr_diff : DifferentiableAt ℝ rSq x := contDiff_rSq.differentiable (by simp) x
    rw [coordinateDeriv_add i (differentiableAt_const 1) (hq_diff.fun_mul hr_diff),
      coordinateDeriv_const, zero_add,
      coordinateDeriv_mul i hq_diff hr_diff,
      coordinateDeriv_comp_zero i (contDiff_q.differentiable (by simp) (x 0)),
      coordinateDeriv_rSq]
  · simp only [ha, ↓reduceIte]
    rw [coordinateDeriv_add i (differentiableAt_const 1) (contDiff_rSq.differentiable (by simp) x),
      coordinateDeriv_const, zero_add, coordinateDeriv_rSq]

lemma axis_zero (t : ℝ) : axis (k := 3) t 0 = t := by
  simp [axis]

lemma axis_ne_zero {i : Index 3} (hi : i ≠ 0) (t : ℝ) : axis (k := 3) t i = 0 := by
  simp [axis, hi]

lemma dDiag_axis (i a : Index 3) (t : ℝ) :
    dDiag i a (axis (k := 3) t) = 0 := by
  rw [dDiag_eq, rSq_axis]
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi, axis_ne_zero hi t]

lemma coordinateDeriv_gMetric_axis (i j l : Index 3) (t : ℝ) :
    coordinateDeriv i (fun y => gMetric y j l) (axis (k := 3) t) = 0 := by
  rw [coordinateDeriv_gMetric, dDiag_axis]
  split_ifs <;> rfl

lemma gammaLower_axis (l i j : Index 3) (t : ℝ) :
    gammaLower l i j (axis (k := 3) t) = 0 := by
  unfold gammaLower
  simp [dDiag_axis]

lemma christoffel_gMetric_axis (l i j : Index 3) (t : ℝ) :
    christoffel gMetric l i j (axis (k := 3) t) = 0 := by
  rw [christoffel_gMetric, gammaLower_axis, mul_zero]

lemma secondDeriv_dDiag_axis (i j a : Index 3) (t : ℝ) :
    coordinateDeriv i (dDiag j a) (axis (k := 3) t) =
      if i = j ∧ i ≠ 0 then (if a = 0 then 2 * q t else 2) else 0 := by
  have hfun : dDiag j a = fun x =>
      if a = 0 then
        (if j = 0 then deriv q (x 0) else 0) * rSq x +
          q (x 0) * (if j = 0 then 0 else 2 * x j)
      else
        if j = 0 then 0 else 2 * x j := funext (dDiag_eq j a)
  rw [hfun]
  have hq_diff : DifferentiableAt ℝ (fun y : Point 3 => q (y 0)) (axis t) :=
    (contDiff_q.comp (contDiff_apply ℝ ℝ 0)).differentiable (by simp) (axis t)
  have hr_diff : DifferentiableAt ℝ rSq (axis t) :=
    contDiff_rSq.differentiable (by simp) (axis t)
  have hdr_ax : coordinateDeriv i rSq (axis t) = 0 := by
    rw [coordinateDeriv_rSq]
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, axis_ne_zero hi t]
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, mul_zero, add_zero]
    have hif : ¬(i = 0 ∧ i ≠ 0) := fun h => h.2 h.1
    simp only [hif, ↓reduceIte]
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte]
      have hdq_diff : DifferentiableAt ℝ (fun y : Point 3 => deriv q (y 0)) (axis t) := by
        have hcd : ContDiff ℝ ⊤ (deriv q) := by
          have heq : deriv q = fun s => (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ q s) := by
            ext s
            rw [((contDiff_q.differentiable (by simp) s).hasDerivAt.hasFDerivAt).fderiv]
            simp
          rw [heq]
          exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (contDiff_q.fderiv_right (by simp))
        exact (hcd.comp (contDiff_apply ℝ ℝ 0)).differentiable (by simp) (axis t)
      rw [coordinateDeriv_mul i hdq_diff hr_diff, rSq_axis, hdr_ax]
      ring
    · simp only [ha, ↓reduceIte, coordinateDeriv_const]
  · simp only [hj, ↓reduceIte, zero_mul, zero_add]
    have h2x_diff : DifferentiableAt ℝ (fun y : Point 3 => 2 * y j) (axis t) :=
      (differentiableAt_proj j (axis t)).const_mul 2
    have hd2x : coordinateDeriv i (fun y : Point 3 => 2 * y j) (axis t) =
        if i = j then 2 else 0 := by
      rw [coordinateDeriv_const_mul i 2 (differentiableAt_proj j (axis t)),
        coordinateDeriv_proj]
      split_ifs <;> ring
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte]
      rw [coordinateDeriv_mul i hq_diff h2x_diff, axis_ne_zero hj t, axis_zero t, hd2x]
      by_cases hij : i = j
      · subst hij; simp [hj]; ring
      · simp [hij]
    · simp only [ha, ↓reduceIte, hd2x]
      by_cases hij : i = j
      · subst hij; simp [hj]
      · simp [hij]

lemma half_secondDeriv_eq (p r a : Index 3) (t : ℝ) :
    coordinateDeriv p (dDiag r a) (axis (k := 3) t) / 2 =
      if p = r ∧ p ≠ 0 then (if a = 0 then q t else 1) else 0 := by
  rw [secondDeriv_dDiag_axis]
  split_ifs <;> ring

lemma curvature_gMetric_axis (l h i j : Index 3) (t : ℝ) :
    curvature gMetric l h i j (axis (k := 3) t) =
      (if j = l then (if i = h ∧ i ≠ 0 then (if l = 0 then q t else 1) else 0) else 0) -
      (if j = h then (if i = l ∧ i ≠ 0 then (if j = 0 then q t else 1) else 0) else 0) -
      (if i = l then (if j = h ∧ j ≠ 0 then (if l = 0 then q t else 1) else 0) else 0) +
      (if i = h then (if j = l ∧ j ≠ 0 then (if i = 0 then q t else 1) else 0) else 0) := by
  have hdc : ∀ p a b : Index 3,
      coordinateDeriv p (christoffel gMetric l a b) (axis (k := 3) t) =
        coordinateDeriv p (gammaLower l a b) (axis (k := 3) t) := fun p a b => by
    have h := diagFun_mul_deriv_christoffel l p a b (axis (k := 3) t)
    rw [diagFun_axis, one_mul, dDiag_axis, zero_mul, sub_zero] at h
    exact h
  have hdgl : ∀ p a b : Index 3,
      coordinateDeriv p (gammaLower l a b) (axis (k := 3) t) =
        (if b = l then coordinateDeriv p (dDiag a l) (axis t) / 2 else 0) +
        (if a = l then coordinateDeriv p (dDiag b l) (axis t) / 2 else 0) -
        (if a = b then coordinateDeriv p (dDiag l a) (axis t) / 2 else 0) := fun p a b => by
    unfold gammaLower
    have hd1 : DifferentiableAt ℝ (fun y => if b = l then dDiag a l y else 0) (axis t) := by
      split_ifs
      · exact (contDiff_dDiag a l).differentiable (by simp) _
      · exact differentiableAt_const 0
    have hd2 : DifferentiableAt ℝ (fun y => if a = l then dDiag b l y else 0) (axis t) := by
      split_ifs
      · exact (contDiff_dDiag b l).differentiable (by simp) _
      · exact differentiableAt_const 0
    have hd3 : DifferentiableAt ℝ (fun y => if a = b then dDiag l a y else 0) (axis t) := by
      split_ifs
      · exact (contDiff_dDiag l a).differentiable (by simp) _
      · exact differentiableAt_const 0
    rw [coordinateDeriv_div_const p 2 ((hd1.fun_add hd2).fun_sub hd3),
      coordinateDeriv_sub p (hd1.fun_add hd2) hd3,
      coordinateDeriv_add p hd1 hd2]
    have hc1 : coordinateDeriv p (fun y => if b = l then dDiag a l y else 0) (axis t) =
        if b = l then coordinateDeriv p (dDiag a l) (axis t) else 0 := by
      split_ifs
      · rfl
      · exact coordinateDeriv_const p 0 (axis t)
    have hc2 : coordinateDeriv p (fun y => if a = l then dDiag b l y else 0) (axis t) =
        if a = l then coordinateDeriv p (dDiag b l) (axis t) else 0 := by
      split_ifs
      · rfl
      · exact coordinateDeriv_const p 0 (axis t)
    have hc3 : coordinateDeriv p (fun y => if a = b then dDiag l a y else 0) (axis t) =
        if a = b then coordinateDeriv p (dDiag l a) (axis t) else 0 := by
      split_ifs
      · rfl
      · exact coordinateDeriv_const p 0 (axis t)
    rw [hc1, hc2, hc3]
    split_ifs <;> ring
  unfold curvature
  have hsum0 : (∑ m : Index 3,
      (christoffel gMetric l i m (axis t) * christoffel gMetric m j h (axis t) -
        christoffel gMetric l j m (axis t) * christoffel gMetric m i h (axis t))) = 0 :=
    Finset.sum_eq_zero fun m _ => by simp [christoffel_gMetric_axis]
  rw [hsum0, add_zero, hdc i j h, hdc j i h, hdgl i j h, hdgl j i h]
  have hcomm : coordinateDeriv i (dDiag j l) (axis (k := 3) t) =
      coordinateDeriv j (dDiag i l) (axis (k := 3) t) :=
    coordinateDeriv_comm i j (contDiff_diagFun l) (axis t)
  rw [hcomm]
  simp only [half_secondDeriv_eq]
  ring

lemma radialCurvature_gMetric (t : ℝ) (i j : Fin 3) :
    radialCurvature gMetric t i j = if i = j then -q t else 0 := by
  unfold radialCurvature
  rw [curvature_gMetric_axis]
  have hj : j.succ ≠ (0 : Index 3) := Fin.succ_ne_zero j
  by_cases hij : i = j
  · subst hij
    simp [hj]
  · have hij' : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
    simp [hj, hij, Ne.symm hij']

/-! ### Part 7: Bivector quadratic form, open set U, and FermiMetric -/

abbrev Pair := { p : Index 3 × Index 3 // p.1 < p.2 }

noncomputable def curvMatrix (x : Point 3) (α β : Pair) : ℝ :=
  diagFun x α.1.1 * curvature gMetric α.1.1 α.1.2 β.1.1 β.1.2 x +
    if α = β then diagFun x α.1.1 * diagFun x α.1.2 else 0

lemma continuous_curvMatrix (α β : Pair) : Continuous (fun x => curvMatrix x α β) := by
  unfold curvMatrix
  refine ((contDiff_diagFun α.1.1).continuous.mul
    (continuous_curvature_gMetric α.1.1 α.1.2 β.1.1 β.1.2)).add ?_
  split_ifs
  · exact (contDiff_diagFun α.1.1).continuous.mul (contDiff_diagFun α.1.2).continuous
  · exact continuous_const

lemma curvMatrix_axis (t : ℝ) (α β : Pair) :
    curvMatrix (axis (k := 3) t) α β =
      if α = β then (if α.1.1 = 0 then 1 - q t else -1) else 0 := by
  unfold curvMatrix
  rw [diagFun_axis, diagFun_axis, one_mul, one_mul, curvature_gMetric_axis]
  rcases α with ⟨⟨l, h⟩, hlh⟩
  rcases β with ⟨⟨i, j⟩, hij⟩
  dsimp only at hlh hij ⊢
  have hh0 : h ≠ 0 := by
    intro h0; subst h0; exact not_lt_zero hlh
  have hj0 : j ≠ 0 := by
    intro h0; subst h0; exact not_lt_zero hij
  have ht1 : (if j = l then (if i = h ∧ i ≠ 0 then (if l = 0 then q t else 1) else 0) else 0) = 0 := by
    by_cases hjl : j = l
    · by_cases hih : i = h
      · exfalso; subst hjl hih; exact lt_asymm hlh hij
      · simp [hjl, hih]
    · simp [hjl]
  have ht4 : (if i = h then (if j = l ∧ j ≠ 0 then (if i = 0 then q t else 1) else 0) else 0) = 0 := by
    by_cases hih : i = h
    · by_cases hjl : j = l
      · exfalso; subst hjl hih; exact lt_asymm hlh hij
      · simp [hih, hjl]
    · simp [hih]
  rw [ht1, ht4, zero_sub, add_zero]
  by_cases heq : (⟨(l, h), hlh⟩ : Pair) = ⟨(i, j), hij⟩
  · simp only [heq, ↓reduceIte]
    have hli : l = i := congrArg (fun p : Pair => p.1.1) heq
    have hhj : h = j := congrArg (fun p : Pair => p.1.2) heq
    subst hli hhj
    by_cases hl0 : l = 0
    · subst hl0; simp [hh0]; ring
    · simp [hl0, hh0]
  · simp only [heq, ↓reduceIte, add_zero]
    have hne : ¬(i = l ∧ j = h) := by
      rintro ⟨rfl, rfl⟩
      exact heq rfl
    by_cases hjh : j = h
    · have hil : i ≠ l := fun h1 => hne ⟨h1, hjh⟩
      simp [hjh, hil]
    · simp [hjh]

lemma sum_filter_lt_eq_sum_pair (G : Index 3 → Index 3 → ℝ) :
    (∑ p ∈ Finset.univ.filter fun p : Index 3 × Index 3 => p.1 < p.2, G p.1 p.2) =
      ∑ α : Pair, G α.1.1 α.1.2 := by
  symm
  refine Finset.sum_bij (fun α _ => α.1) ?_ ?_ ?_ ?_
  · intro α _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.2⟩
  · intro α₁ _ α₂ _ h
    exact Subtype.ext h
  · intro p hp
    exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

lemma sum_antisymm_eq_sum_pair (F : Index 3 → Index 3 → ℝ)
    (hanti : ∀ a b, F a b = -F b a) (u v : Point 3) :
    (∑ a : Index 3, ∑ b : Index 3, u a * v b * F a b) =
      ∑ α : Pair, (u α.1.1 * v α.1.2 - u α.1.2 * v α.1.1) * F α.1.1 α.1.2 := by
  have hdiag : ∀ a : Index 3, F a a = 0 := fun a => by linarith [hanti a a]
  rw [← Fintype.sum_prod_type']
  have hsplit : (Finset.univ : Finset (Index 3 × Index 3)) =
      (Finset.univ.filter fun p : Index 3 × Index 3 => p.1 < p.2) ∪
      ((Finset.univ.filter fun p : Index 3 × Index 3 => p.1 = p.2) ∪
       (Finset.univ.filter fun p : Index 3 × Index 3 => p.2 < p.1)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact lt_trichotomy a b
  have hd1 : Disjoint (Finset.univ.filter fun p : Index 3 × Index 3 => p.1 < p.2)
      ((Finset.univ.filter fun p : Index 3 × Index 3 => p.1 = p.2) ∪
       (Finset.univ.filter fun p : Index 3 × Index 3 => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp2 with h | h
    · exact ne_of_lt hp1 h
    · exact lt_asymm hp1 h
  have hd2 : Disjoint (Finset.univ.filter fun p : Index 3 × Index 3 => p.1 = p.2)
      (Finset.univ.filter fun p : Index 3 × Index 3 => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact ne_of_gt hp2 hp1
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
  have hzero : (∑ p ∈ Finset.univ.filter fun p : Index 3 × Index 3 => p.1 = p.2,
      u p.1 * v p.2 * F p.1 p.2) = 0 :=
    Finset.sum_eq_zero fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp, hdiag, mul_zero]
  have hswap : (∑ p ∈ Finset.univ.filter fun p : Index 3 × Index 3 => p.2 < p.1,
      u p.1 * v p.2 * F p.1 p.2) =
      ∑ p ∈ Finset.univ.filter fun p : Index 3 × Index 3 => p.1 < p.2,
        -(u p.2 * v p.1 * F p.1 p.2) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
      simp only [Prod.mk.injEq] at h
      ext <;> simp [h]
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p _
      rw [hanti p.1 p.2]
      ring
  rw [hzero, zero_add, hswap, ← Finset.sum_add_distrib]
  have hrw : (∑ p ∈ Finset.univ.filter fun p : Index 3 × Index 3 => p.1 < p.2,
      (u p.1 * v p.2 * F p.1 p.2 + -(u p.2 * v p.1 * F p.1 p.2))) =
      ∑ p ∈ Finset.univ.filter fun p : Index 3 × Index 3 => p.1 < p.2,
        (u p.1 * v p.2 - u p.2 * v p.1) * F p.1 p.2 :=
    Finset.sum_congr rfl fun p _ => by ring
  rw [hrw]
  exact sum_filter_lt_eq_sum_pair (fun a b => (u a * v b - u b * v a) * F a b)

lemma lagrange_identity (d u v : Index 3 → ℝ) :
    (∑ i : Index 3, d i * u i * u i) * (∑ j : Index 3, d j * v j * v j) -
      (∑ i : Index 3, d i * u i * v i) ^ 2 =
      ∑ α : Pair, (u α.1.1 * v α.1.2 - u α.1.2 * v α.1.1) ^ 2 * (d α.1.1 * d α.1.2) := by
  have h1 : (∑ i : Index 3, d i * u i * u i) * (∑ j : Index 3, d j * v j * v j) -
      (∑ i : Index 3, d i * u i * v i) ^ 2 =
      (∑ i : Index 3, ∑ j : Index 3, d i * d j * (u i * v j - u j * v i) ^ 2) / 2 := by
    have hsq : (∑ i : Index 3, d i * u i * v i) ^ 2 =
        (∑ i : Index 3, d i * u i * v i) * (∑ j : Index 3, d j * u j * v j) := sq _
    rw [hsq, Finset.sum_mul_sum, Finset.sum_mul_sum]
    have hsym : (∑ i : Index 3, ∑ j : Index 3, d i * d j * (u i * v j - u j * v i) ^ 2) =
        (∑ i : Index 3, ∑ j : Index 3, d i * u i * u i * (d j * v j * v j)) +
        (∑ i : Index 3, ∑ j : Index 3, d j * u j * u j * (d i * v i * v i)) -
        2 * (∑ i : Index 3, ∑ j : Index 3, d i * u i * v i * (d j * u j * v j)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hcomm : (∑ i : Index 3, ∑ j : Index 3, d j * u j * u j * (d i * v i * v i)) =
        ∑ i : Index 3, ∑ j : Index 3, d i * u i * u i * (d j * v j * v j) :=
      Finset.sum_comm
    rw [hsym, hcomm]
    ring
  rw [h1, ← Fintype.sum_prod_type']
  have hsplit : (Finset.univ : Finset (Index 3 × Index 3)) =
      (Finset.univ.filter fun p : Index 3 × Index 3 => p.1 < p.2) ∪
      ((Finset.univ.filter fun p : Index 3 × Index 3 => p.1 = p.2) ∪
       (Finset.univ.filter fun p : Index 3 × Index 3 => p.2 < p.1)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact lt_trichotomy a b
  have hd1 : Disjoint (Finset.univ.filter fun p : Index 3 × Index 3 => p.1 < p.2)
      ((Finset.univ.filter fun p : Index 3 × Index 3 => p.1 = p.2) ∪
       (Finset.univ.filter fun p : Index 3 × Index 3 => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp2 with h | h
    · exact ne_of_lt hp1 h
    · exact lt_asymm hp1 h
  have hd2 : Disjoint (Finset.univ.filter fun p : Index 3 × Index 3 => p.1 = p.2)
      (Finset.univ.filter fun p : Index 3 × Index 3 => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact ne_of_gt hp2 hp1
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
  have hzero : (∑ p ∈ Finset.univ.filter fun p : Index 3 × Index 3 => p.1 = p.2,
      d p.1 * d p.2 * (u p.1 * v p.2 - u p.2 * v p.1) ^ 2) = 0 :=
    Finset.sum_eq_zero fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp]; ring
  have hswap : (∑ p ∈ Finset.univ.filter fun p : Index 3 × Index 3 => p.2 < p.1,
      d p.1 * d p.2 * (u p.1 * v p.2 - u p.2 * v p.1) ^ 2) =
      ∑ p ∈ Finset.univ.filter fun p : Index 3 × Index 3 => p.1 < p.2,
        d p.1 * d p.2 * (u p.1 * v p.2 - u p.2 * v p.1) ^ 2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
      simp only [Prod.mk.injEq] at h
      ext <;> simp [h]
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p _; ring
  rw [hzero, zero_add, hswap]
  have hrw : (∑ p ∈ Finset.univ.filter fun p : Index 3 × Index 3 => p.1 < p.2,
      d p.1 * d p.2 * (u p.1 * v p.2 - u p.2 * v p.1) ^ 2) =
      ∑ p ∈ Finset.univ.filter fun p : Index 3 × Index 3 => p.1 < p.2,
        (u p.1 * v p.2 - u p.2 * v p.1) ^ 2 * (d p.1 * d p.2) :=
    Finset.sum_congr rfl fun p _ => by ring
  rw [hrw, sum_filter_lt_eq_sum_pair (fun a b => (u a * v b - u b * v a) ^ 2 * (d a * d b))]
  ring

lemma sec_bivector_eq (x u v : Point 3) :
    OMA.S_mo_206131.inner gMetric x (curvatureVector gMetric x u v v) u +
      (OMA.S_mo_206131.inner gMetric x u u * OMA.S_mo_206131.inner gMetric x v v -
        OMA.S_mo_206131.inner gMetric x u v ^ 2) =
      ∑ α : Pair, ∑ β : Pair,
        (u α.1.1 * v α.1.2 - u α.1.2 * v α.1.1) *
          (u β.1.1 * v β.1.2 - u β.1.2 * v β.1.1) * curvMatrix x α β := by
  have hcurv : OMA.S_mo_206131.inner gMetric x (curvatureVector gMetric x u v v) u =
      ∑ α : Pair, ∑ β : Pair,
        (u α.1.1 * v α.1.2 - u α.1.2 * v α.1.1) *
          (u β.1.1 * v β.1.2 - u β.1.2 * v β.1.1) *
          (diagFun x α.1.1 * curvature gMetric α.1.1 α.1.2 β.1.1 β.1.2 x) := by
    rw [inner_gMetric]
    unfold curvatureVector
    have h1 : (∑ l : Index 3, diagFun x l *
        (∑ i : Index 3, ∑ j : Index 3, ∑ h : Index 3,
          u i * v j * v h * curvature gMetric l h i j x) * u l) =
        ∑ l : Index 3, ∑ h : Index 3, u l * v h *
          (∑ i : Index 3, ∑ j : Index 3,
            u i * v j * (diagFun x l * curvature gMetric l h i j x)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      calc
        ∑ i : Index 3, ∑ j : Index 3, ∑ h : Index 3,
            diagFun x l * (u i * v j * v h * curvature gMetric l h i j x) * u l
            = ∑ i : Index 3, ∑ h : Index 3, ∑ j : Index 3,
                diagFun x l * (u i * v j * v h * curvature gMetric l h i j x) * u l :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ h : Index 3, ∑ i : Index 3, ∑ j : Index 3,
              diagFun x l * (u i * v j * v h * curvature gMetric l h i j x) * u l :=
              Finset.sum_comm
        _ = ∑ h : Index 3, ∑ i : Index 3, ∑ j : Index 3,
              u l * v h * (u i * v j * (diagFun x l * curvature gMetric l h i j x)) :=
              Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have h2 : ∀ l h : Index 3,
        (∑ i : Index 3, ∑ j : Index 3,
          u i * v j * (diagFun x l * curvature gMetric l h i j x)) =
        ∑ β : Pair, (u β.1.1 * v β.1.2 - u β.1.2 * v β.1.1) *
          (diagFun x l * curvature gMetric l h β.1.1 β.1.2 x) := fun l h =>
      sum_antisymm_eq_sum_pair
        (fun i j => diagFun x l * curvature gMetric l h i j x)
        (fun i j => by rw [curvature_antisymm_second l h i j x]; ring) u v
    simp_rw [h2]
    have h3 : (∑ l : Index 3, ∑ h : Index 3, u l * v h *
        ∑ β : Pair, (u β.1.1 * v β.1.2 - u β.1.2 * v β.1.1) *
          (diagFun x l * curvature gMetric l h β.1.1 β.1.2 x)) =
        ∑ β : Pair, (u β.1.1 * v β.1.2 - u β.1.2 * v β.1.1) *
          (∑ l : Index 3, ∑ h : Index 3, u l * v h *
            (diagFun x l * curvature gMetric l h β.1.1 β.1.2 x)) := by
      simp_rw [Finset.mul_sum]
      calc
        ∑ l : Index 3, ∑ h : Index 3, ∑ β : Pair,
            u l * v h * ((u β.1.1 * v β.1.2 - u β.1.2 * v β.1.1) *
              (diagFun x l * curvature gMetric l h β.1.1 β.1.2 x))
            = ∑ l : Index 3, ∑ β : Pair, ∑ h : Index 3,
                u l * v h * ((u β.1.1 * v β.1.2 - u β.1.2 * v β.1.1) *
                  (diagFun x l * curvature gMetric l h β.1.1 β.1.2 x)) :=
              Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ β : Pair, ∑ l : Index 3, ∑ h : Index 3,
              u l * v h * ((u β.1.1 * v β.1.2 - u β.1.2 * v β.1.1) *
                (diagFun x l * curvature gMetric l h β.1.1 β.1.2 x)) :=
              Finset.sum_comm
        _ = ∑ β : Pair, ∑ l : Index 3, ∑ h : Index 3,
              (u β.1.1 * v β.1.2 - u β.1.2 * v β.1.1) *
                (u l * v h * (diagFun x l * curvature gMetric l h β.1.1 β.1.2 x)) :=
              Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun h _ => by ring
    rw [h3]
    have h4 : ∀ β : Pair,
        (∑ l : Index 3, ∑ h : Index 3, u l * v h *
          (diagFun x l * curvature gMetric l h β.1.1 β.1.2 x)) =
        ∑ α : Pair, (u α.1.1 * v α.1.2 - u α.1.2 * v α.1.1) *
          (diagFun x α.1.1 * curvature gMetric α.1.1 α.1.2 β.1.1 β.1.2 x) := fun β =>
      sum_antisymm_eq_sum_pair
        (fun l h => diagFun x l * curvature gMetric l h β.1.1 β.1.2 x)
        (fun l h => by linarith [curvature_antisymm_first l h β.1.1 β.1.2 x]) u v
    simp_rw [h4, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have hlag : OMA.S_mo_206131.inner gMetric x u u * OMA.S_mo_206131.inner gMetric x v v -
      OMA.S_mo_206131.inner gMetric x u v ^ 2 =
      ∑ α : Pair, ∑ β : Pair,
        (u α.1.1 * v α.1.2 - u α.1.2 * v α.1.1) *
          (u β.1.1 * v β.1.2 - u β.1.2 * v β.1.1) *
          (if α = β then diagFun x α.1.1 * diagFun x α.1.2 else 0) := by
    rw [inner_gMetric, inner_gMetric, inner_gMetric, lagrange_identity]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single α]
    · simp only [↓reduceIte]; ring
    · intro β _ hβα; simp [Ne.symm hβα]
    · intro hα; exact absurd (Finset.mem_univ α) hα
  rw [hcurv, hlag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  unfold curvMatrix
  ring

noncomputable def Uset : Set (Point 3) :=
  { x | ∀ α : Pair,
      curvMatrix x α α +
        (∑ β ∈ Finset.univ.erase α, (|curvMatrix x α β| + |curvMatrix x β α|)) / 2 < 0 }

lemma isOpen_Uset : IsOpen Uset := by
  have h : Uset = ⋂ α : Pair,
      { x | curvMatrix x α α +
        (∑ β ∈ Finset.univ.erase α, (|curvMatrix x α β| + |curvMatrix x β α|)) / 2 < 0 } := by
    ext x; simp [Uset]
  rw [h]
  refine isOpen_iInter_of_finite fun α => ?_
  refine isOpen_lt ?_ continuous_const
  refine (continuous_curvMatrix α α).add ((continuous_finsetSum _ fun β _ => ?_).div_const 2)
  exact (continuous_curvMatrix α β).abs.add (continuous_curvMatrix β α).abs

lemma axis_mem_Uset (t : ℝ) : axis (k := 3) t ∈ Uset := by
  intro α
  have hsum : (∑ β ∈ Finset.univ.erase α,
      (|curvMatrix (axis t) α β| + |curvMatrix (axis t) β α|)) = 0 :=
    Finset.sum_eq_zero fun β hβ => by
      have hne : β ≠ α := Finset.ne_of_mem_erase hβ
      rw [curvMatrix_axis, curvMatrix_axis]
      simp [hne, Ne.symm hne]
  rw [hsum, zero_div, add_zero, curvMatrix_axis]
  simp only [↓reduceIte]
  split_ifs
  · linarith [one_lt_q t]
  · norm_num

lemma secAtMostNegOne_Uset : SecAtMostNegOne gMetric Uset := by
  intro x hx u v
  suffices h : OMA.S_mo_206131.inner gMetric x (curvatureVector gMetric x u v v) u +
      (OMA.S_mo_206131.inner gMetric x u u * OMA.S_mo_206131.inner gMetric x v v -
        OMA.S_mo_206131.inner gMetric x u v ^ 2) ≤ 0 by linarith
  rw [sec_bivector_eq]
  set W : Pair → ℝ := fun α => u α.1.1 * v α.1.2 - u α.1.2 * v α.1.1
  have h1 : (∑ α : Pair, ∑ β : Pair, W α * W β * curvMatrix x α β) =
      (∑ α : Pair, W α ^ 2 * curvMatrix x α α) +
      ∑ α : Pair, ∑ β ∈ Finset.univ.erase α, W α * W β * curvMatrix x α β := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
    ring
  have h2 : (∑ α : Pair, ∑ β ∈ Finset.univ.erase α, W α * W β * curvMatrix x α β) ≤
      ∑ α : Pair, ∑ β ∈ Finset.univ.erase α,
        |curvMatrix x α β| * (W α ^ 2 + W β ^ 2) / 2 := by
    refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
    have hab : W α * W β * curvMatrix x α β ≤ |W α * W β * curvMatrix x α β| := le_abs_self _
    have hmul : |W α * W β * curvMatrix x α β| = |W α| * |W β| * |curvMatrix x α β| := by
      rw [abs_mul, abs_mul]
    have hamgm : |W α| * |W β| ≤ (W α ^ 2 + W β ^ 2) / 2 := by
      have hsq : 0 ≤ (|W α| - |W β|) ^ 2 := sq_nonneg _
      have ha2 : |W α| ^ 2 = W α ^ 2 := sq_abs _
      have hb2 : |W β| ^ 2 = W β ^ 2 := sq_abs _
      nlinarith
    have hc : 0 ≤ |curvMatrix x α β| := abs_nonneg _
    nlinarith
  have h3 : (∑ α : Pair, ∑ β ∈ Finset.univ.erase α,
      |curvMatrix x α β| * (W α ^ 2 + W β ^ 2) / 2) =
      ∑ α : Pair, ((∑ β ∈ Finset.univ.erase α,
        (|curvMatrix x α β| + |curvMatrix x β α|)) / 2) * W α ^ 2 := by
    have hA : (∑ α : Pair, ∑ β ∈ Finset.univ.erase α,
        |curvMatrix x α β| * (W α ^ 2 + W β ^ 2) / 2) =
        (∑ α : Pair, ∑ β ∈ Finset.univ.erase α, |curvMatrix x α β| * W α ^ 2 / 2) +
        (∑ α : Pair, ∑ β ∈ Finset.univ.erase α, |curvMatrix x α β| * W β ^ 2 / 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => by ring
    have hswap : (∑ α : Pair, ∑ β ∈ Finset.univ.erase α, |curvMatrix x α β| * W β ^ 2 / 2) =
        ∑ α : Pair, ∑ β ∈ Finset.univ.erase α, |curvMatrix x β α| * W α ^ 2 / 2 := by
      have hite : ∀ f : Pair → Pair → ℝ,
          (∑ α : Pair, ∑ β ∈ Finset.univ.erase α, f α β) =
          ∑ α : Pair, ∑ β : Pair, if β = α then 0 else f α β := fun f =>
        Finset.sum_congr rfl fun α _ => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun β hβ => by
            simp [Finset.ne_of_mem_erase hβ]
      rw [hite, hite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
        by_cases hba : β = α
        · subst hba; simp
        · simp [hba, Ne.symm hba]
    rw [hA, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => by ring
  have h4 : (∑ α : Pair, W α ^ 2 * curvMatrix x α α) +
      (∑ α : Pair, ((∑ β ∈ Finset.univ.erase α,
        (|curvMatrix x α β| + |curvMatrix x β α|)) / 2) * W α ^ 2) =
      ∑ α : Pair, (curvMatrix x α α +
        (∑ β ∈ Finset.univ.erase α, (|curvMatrix x α β| + |curvMatrix x β α|)) / 2) * W α ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => by ring
  have h5 : (∑ α : Pair, (curvMatrix x α α +
      (∑ β ∈ Finset.univ.erase α, (|curvMatrix x α β| + |curvMatrix x β α|)) / 2) * W α ^ 2) ≤ 0 :=
    Finset.sum_nonpos fun α _ => mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hx α)) (sq_nonneg _)
  linarith

lemma fermiMetric_gMetric : FermiMetric gMetric Uset (Ioo (-1 : ℝ) (Lval + 1)) := by
  refine ⟨isOpen_Uset, fun i j => (contDiff_gMetric i j).contDiffOn,
    fun x _ => ⟨gMetric_symm x, gMetric_posDef x⟩, ?_, secAtMostNegOne_Uset⟩
  intro t _
  exact ⟨axis_mem_Uset t, gMetric_axis t, fun i j l => coordinateDeriv_gMetric_axis i j l t⟩

lemma isNormalJacobi_Jfield : IsNormalJacobi gMetric (Ioo (-1 : ℝ) (Lval + 1)) Jfield := by
  refine ⟨?_, ?_⟩
  · intro i j
    have hy_cd : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => y p.1 p.2) := by
      unfold y
      have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => p.1 - s0) := contDiff_fst.sub contDiff_const
      have h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => p.2 - s0) := contDiff_snd.sub contDiff_const
      exact ((contDiff_u1.comp h1).mul (contDiff_u2.comp h2)).sub
        ((contDiff_u2.comp h1).mul (contDiff_u1.comp h2))
    by_cases hij : i = j
    · subst hij
      have h : (fun p : ℝ × ℝ => Jfield p.1 p.2 i i) = fun p => y p.1 p.2 := by
        ext p; simp [Jfield]
      rw [h]
      exact (hy_cd.of_le (by simp)).contDiffOn
    · have h : (fun p : ℝ × ℝ => Jfield p.1 p.2 i j) = fun _ => 0 := by
        ext p; simp [Jfield, Matrix.one_apply_ne hij]
      rw [h]
      exact contDiffOn_const
  · intro r _
    refine ⟨?_, ?_, ?_⟩
    · unfold Jfield
      have hy0 : y r r = 0 := by unfold y; ring
      rw [hy0, zero_smul]
    · intro i j
      by_cases hij : i = j
      · subst hij
        have h : (fun t => Jfield r t i i) = fun t => y r t := by
          ext t; simp [Jfield]
        rw [h, (hasDerivAt_y_t r r).deriv, Matrix.one_apply_eq]
        unfold y_t
        linarith [wronskian (r - s0)]
      · have h : (fun t => Jfield r t i j) = fun _ => 0 := by
          ext t; simp [Jfield, Matrix.one_apply_ne hij]
        rw [h, deriv_const, Matrix.one_apply_ne hij]
    · intro t _ i j
      have hmul : (radialCurvature gMetric t * Jfield r t) i j =
          if i = j then -q t * y r t else 0 := by
        rw [Matrix.mul_apply]
        simp_rw [radialCurvature_gMetric]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, Jfield, Matrix.smul_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij; simp
          · simp [Matrix.one_apply_ne hij, hij]
        · intro m _ hmi
          simp [Ne.symm hmi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hmul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have h : (fun u => Jfield r u i i) = fun u => y r u := by
          ext u; simp [Jfield]
        rw [h, (hasDerivAt_y_tt r t).deriv]
        ring
      · simp only [hij, ↓reduceIte, add_zero]
        have h : (fun u => Jfield r u i j) = fun _ => 0 := by
          ext u; simp [Jfield, Matrix.one_apply_ne hij]
        rw [h]
        simp

end OMA.Disproof_mo_206131

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206131.main) := by
  intro hmain
  have hLpos : 0 < OMA.Disproof_mo_206131.Lval := by
    unfold OMA.Disproof_mo_206131.Lval
    have hlog : 0 < Real.log 5 := Real.log_pos (by norm_num)
    linarith
  have hres := hmain 3 (by norm_num) OMA.Disproof_mo_206131.Lval (-1)
    (OMA.Disproof_mo_206131.Lval + 1) hLpos (by norm_num) (by linarith)
    OMA.Disproof_mo_206131.Uset OMA.Disproof_mo_206131.gMetric OMA.Disproof_mo_206131.Jfield
    OMA.Disproof_mo_206131.fermiMetric_gMetric OMA.Disproof_mo_206131.isNormalJacobi_Jfield
    (fun r _ t _ hrt => by
      rw [OMA.Disproof_mo_206131.candle_Jfield]
      exact pow_ne_zero 3 (ne_of_gt (OMA.Disproof_mo_206131.y_pos hrt)))
  have hdiff := hres.2 0 ⟨le_refl 0, le_of_lt hLpos⟩
    OMA.Disproof_mo_206131.Lval ⟨le_of_lt hLpos, le_refl _⟩ hLpos
  linarith [OMA.Disproof_mo_206131.diffExpr_Jfield_lt_hyperbolic]
