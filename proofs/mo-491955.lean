import OMAStatements.S_mo_491955
import Mathlib

open Real MeasureTheory OMA.S_mo_491955

private lemma hasDerivAt_sq' (x : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x :=
  (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => sq s)).congr_deriv (by ring)

private lemma hasDerivAt_tanh' (u : ℝ) : HasDerivAt Real.tanh ((Real.cosh u ^ 2)⁻¹) u := by
  have hne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hne
  rw [show Real.tanh = fun s => Real.sinh s / Real.cosh s from funext Real.tanh_eq_sinh_div_cosh]
  exact h.congr_deriv (by field_simp [hne]; linarith [Real.cosh_sq_sub_sinh_sq u])

private lemma hasDerivAt_sech2 (u : ℝ) :
    HasDerivAt (fun s => (Real.cosh s ^ 2)⁻¹) (-2 * Real.tanh u * (Real.cosh u ^ 2)⁻¹) u := by
  have hcne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hc2 : HasDerivAt (fun s => Real.cosh s ^ 2) (2 * Real.cosh u * Real.sinh u) u :=
    (((Real.hasDerivAt_cosh u).mul (Real.hasDerivAt_cosh u)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => sq (Real.cosh s))).congr_deriv (by ring)
  refine (hc2.inv (pow_ne_zero 2 hcne)).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hcne]

private lemma pderiv_const_mul_log_quad_eq (c a b : ℝ) (y : Fin 2 → ℝ) (i : Fin 2)
    (hpos : 0 < a + b * ((y 0) ^ 2 + (y 1) ^ 2)) :
    pderiv i (fun z => c * Real.log (a + b * ((z 0) ^ 2 + (z 1) ^ 2))) y =
      2 * c * b * y i / (a + b * ((y 0) ^ 2 + (y 1) ^ 2)) := by
  fin_cases i
  · have hq : HasDerivAt (fun s : ℝ => a + b * (s ^ 2 + (y 1) ^ 2)) (2 * b * y 0) (y 0) :=
      (((hasDerivAt_sq' (y 0)).add_const ((y 1) ^ 2)).const_mul b |>.const_add a).congr_deriv
        (by ring)
    have hd := (hq.log hpos.ne').const_mul c
    have heq : (fun s : ℝ => c * Real.log (a + b * (Function.update y 0 s 0 ^ 2 +
        Function.update y 0 s 1 ^ 2))) = fun s => c * Real.log (a + b * (s ^ 2 + (y 1) ^ 2)) := by
      funext s; simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    change deriv (fun s : ℝ => c * Real.log (a + b * (Function.update y 0 s 0 ^ 2 +
        Function.update y 0 s 1 ^ 2))) (y 0) = _
    rw [heq, hd.deriv]; show c * (2 * b * y 0 / (a + b * (y 0 ^ 2 + y 1 ^ 2))) = 2 * c * b * y 0 / (a + b * (y 0 ^ 2 + y 1 ^ 2)); ring
  · have hq : HasDerivAt (fun s : ℝ => a + b * ((y 0) ^ 2 + s ^ 2)) (2 * b * y 1) (y 1) :=
      (((hasDerivAt_sq' (y 1)).const_add ((y 0) ^ 2)).const_mul b |>.const_add a).congr_deriv
        (by ring)
    have hd := (hq.log hpos.ne').const_mul c
    have heq : (fun s : ℝ => c * Real.log (a + b * (Function.update y 1 s 0 ^ 2 +
        Function.update y 1 s 1 ^ 2))) = fun s => c * Real.log (a + b * ((y 0) ^ 2 + s ^ 2)) := by
      funext s; simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    change deriv (fun s : ℝ => c * Real.log (a + b * (Function.update y 1 s 0 ^ 2 +
        Function.update y 1 s 1 ^ 2))) (y 1) = _
    rw [heq, hd.deriv]; show c * (2 * b * y 1 / (a + b * (y 0 ^ 2 + y 1 ^ 2))) = 2 * c * b * y 1 / (a + b * (y 0 ^ 2 + y 1 ^ 2)); ring

private lemma pderiv2_const_mul_log_quad_eq (c a b : ℝ) (x : Fin 2 → ℝ) (i j : Fin 2)
    (hpos : ∀ z : Fin 2 → ℝ, 0 < a + b * ((z 0) ^ 2 + (z 1) ^ 2)) :
    pderiv i (pderiv j (fun z => c * Real.log (a + b * ((z 0) ^ 2 + (z 1) ^ 2)))) x =
      c * (((if i = j then 2 * b * (a + b * ((x 0) ^ 2 + (x 1) ^ 2)) else 0) -
        4 * b ^ 2 * x i * x j) / (a + b * ((x 0) ^ 2 + (x 1) ^ 2)) ^ 2) := by
  rw [show pderiv j (fun z => c * Real.log (a + b * ((z 0) ^ 2 + (z 1) ^ 2))) =
      fun y => 2 * c * b * y j / (a + b * ((y 0) ^ 2 + (y 1) ^ 2)) from
    funext fun y => pderiv_const_mul_log_quad_eq c a b y j (hpos y)]
  set D := a + b * ((x 0) ^ 2 + (x 1) ^ 2)
  have hDne : D ≠ 0 := (hpos x).ne'
  have hden : HasDerivAt (fun s : ℝ => a + b * (Function.update x i s 0 ^ 2 +
      Function.update x i s 1 ^ 2)) (2 * b * x i) (x i) := by
    fin_cases i
    · have heq : (fun s : ℝ => a + b * (Function.update x 0 s 0 ^ 2 +
          Function.update x 0 s 1 ^ 2)) = fun s => a + b * (s ^ 2 + (x 1) ^ 2) := by
        funext s; simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      exact ((((hasDerivAt_sq' (x 0)).add_const ((x 1) ^ 2)).const_mul b |>.const_add a).congr_deriv
        (by change b * (2 * x 0) = 2 * b * x 0; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => congrFun heq s)
    · have heq : (fun s : ℝ => a + b * (Function.update x 1 s 0 ^ 2 +
          Function.update x 1 s 1 ^ 2)) = fun s => a + b * ((x 0) ^ 2 + s ^ 2) := by
        funext s; simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      exact ((((hasDerivAt_sq' (x 1)).const_add ((x 0) ^ 2)).const_mul b |>.const_add a).congr_deriv
        (by change b * (2 * x 1) = 2 * b * x 1; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => congrFun heq s)
  have hnum : HasDerivAt (fun s : ℝ => 2 * c * b * Function.update x i s j)
      (if i = j then 2 * c * b else 0) (x i) := by
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl]
      exact (((hasDerivAt_id' (x i)).const_mul (2 * c * b)).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp only [Function.update_self])
    · rw [if_neg hij]
      exact (hasDerivAt_const (x i) (2 * c * b * x j)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp only [Function.update_of_ne (Ne.symm hij)])
  have hq : HasDerivAt (fun s : ℝ => 2 * c * b * Function.update x i s j /
      (a + b * (Function.update x i s 0 ^ 2 + Function.update x i s 1 ^ 2)))
      (((if i = j then 2 * c * b else 0) * D - 2 * c * b * x j * (2 * b * x i)) / D ^ 2) (x i) :=
    (hnum.div hden (by rw [Function.update_eq_self]; exact hDne)).congr_deriv
      (by rw [Function.update_eq_self])
  change deriv (fun s : ℝ => 2 * c * b * Function.update x i s j /
      (a + b * (Function.update x i s 0 ^ 2 + Function.update x i s 1 ^ 2))) (x i) = _
  rw [hq.deriv]
  split_ifs <;> (field_simp [hDne]; ring)

theorem OMA.solution : type_of% @OMA.S_mo_491955.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Hamilton's steady cigar soliton on ℝ²
    intro x r2 u f
    have hpos : ∀ z : Fin 2 → ℝ, 0 < 1 + 1 * ((z 0) ^ 2 + (z 1) ^ 2) := fun z => by
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have hu_eq : u = fun z => (-(1 / 2 : ℝ)) * Real.log (1 + 1 * ((z 0) ^ 2 + (z 1) ^ 2)) := by
      funext z; dsimp only [u]; ring_nf
    have hf_eq : f = fun z => (-1 : ℝ) * Real.log (1 + 1 * ((z 0) ^ 2 + (z 1) ^ 2)) := by
      funext z; dsimp only [f]; ring_nf
    have hDpos : 0 < 1 + r2 := by dsimp only [r2]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hDne : 1 + r2 ≠ 0 := hDpos.ne'
    have hdu : ∀ i : Fin 2, pderiv i u x = -x i / (1 + r2) := fun i => by
      rw [hu_eq, pderiv_const_mul_log_quad_eq _ 1 1 x i (hpos x)]
      dsimp only [r2]; field_simp [hDne]
    have hdf : ∀ i : Fin 2, pderiv i f x = -2 * x i / (1 + r2) := fun i => by
      rw [hf_eq, pderiv_const_mul_log_quad_eq _ 1 1 x i (hpos x)]
      dsimp only [r2]; field_simp [hDne]
    have hd2u : ∀ i j : Fin 2, pderiv i (pderiv j u) x =
        ((if i = j then -(1 + r2) else 0) + 2 * x i * x j) / (1 + r2) ^ 2 := fun i j => by
      rw [hu_eq, pderiv2_const_mul_log_quad_eq _ 1 1 x i j hpos]
      dsimp only [r2]; split_ifs <;> (field_simp [hDne]; ring)
    have hd2f : ∀ i j : Fin 2, pderiv i (pderiv j f) x =
        ((if i = j then -2 * (1 + r2) else 0) + 4 * x i * x j) / (1 + r2) ^ 2 := fun i j => by
      rw [hf_eq, pderiv2_const_mul_log_quad_eq _ 1 1 x i j hpos]
      dsimp only [r2]; split_ifs <;> (field_simp [hDne]; ring)
    have hexp_pos : Real.exp (2 * u x) = (1 + r2)⁻¹ := by
      have : 2 * u x = -Real.log (1 + r2) := by dsimp only [u, r2]; ring_nf
      rw [this, Real.exp_neg, Real.exp_log hDpos]
    have hexp_neg : Real.exp (-2 * u x) = 1 + r2 := by
      have : -2 * u x = Real.log (1 + r2) := by dsimp only [u, r2]; ring_nf
      rw [this, Real.exp_log hDpos]
    have hK : confCurv u x = 2 / (1 + r2) := by
      simp only [confCurv, lapl2, hexp_neg, hd2u, if_true]
      dsimp only [r2] at hDne ⊢
      field_simp [hDne]; ring
    refine ⟨hK, ?_, ?_⟩
    · intro i j
      rw [hK, hexp_pos]
      simp only [confHess, Fin.sum_univ_two, confChristoffel, hdu, hdf, hd2f]
      fin_cases i <;> fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.ext_iff, Fin.val_zero, Fin.val_one,
           if_true, if_false]; norm_num;
         dsimp only [r2] at hDne ⊢; field_simp [hDne]; ring)
    · rw [hK, hexp_neg, hdf 0, hdf 1]
      dsimp only [r2] at hDne ⊢
      field_simp [hDne]; ring
  · -- (2) Round sphere S² in stereographic coordinates
    intro x uS
    have hpos : ∀ z : Fin 2 → ℝ, 0 < (1 / 2 : ℝ) + (1 / 2 : ℝ) * ((z 0) ^ 2 + (z 1) ^ 2) :=
      fun z => by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have hu_eq : uS = fun z => (-1 : ℝ) *
        Real.log ((1 / 2 : ℝ) + (1 / 2 : ℝ) * ((z 0) ^ 2 + (z 1) ^ 2)) := by
      funext z; dsimp only [uS]; ring_nf
    have hDpos : 0 < (1 + (x 0) ^ 2 + (x 1) ^ 2) / 2 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hDne : 1 + (x 0) ^ 2 + (x 1) ^ 2 ≠ 0 := by linarith
    have hexp_neg : Real.exp (-2 * uS x) = ((1 + (x 0) ^ 2 + (x 1) ^ 2) / 2) ^ 2 := by
      have : -2 * uS x = 2 * Real.log ((1 + (x 0) ^ 2 + (x 1) ^ 2) / 2) := by
        dsimp only [uS]; ring
      rw [this, show (2 : ℝ) * Real.log _ = Real.log (((1 + (x 0) ^ 2 + (x 1) ^ 2) / 2) ^ 2) by
        rw [Real.log_pow]; ring, Real.exp_log (pow_pos hDpos 2)]
    dsimp only [confCurv, lapl2]
    rw [hexp_neg, hu_eq, pderiv2_const_mul_log_quad_eq (-1) (1 / 2) (1 / 2) x 0 0 hpos,
        pderiv2_const_mul_log_quad_eq (-1) (1 / 2) (1 / 2) x 1 1 hpos]
    simp only [if_true]
    field_simp [hDne]; ring
  · -- (3) Hyperbolic plane in Poincaré disk
    intro x hlt uH
    have hDpos : 0 < (1 - (x 0) ^ 2 - (x 1) ^ 2) / 2 := by linarith
    have hDne : 1 - (x 0) ^ 2 - (x 1) ^ 2 ≠ 0 := by linarith
    have hopen : IsOpen {z : Fin 2 → ℝ | 0 < (1 - (z 0) ^ 2 - (z 1) ^ 2) / 2} :=
      isOpen_lt continuous_const (((continuous_const.sub ((continuous_apply 0).pow 2)).sub
        ((continuous_apply 1).pow 2)).div_const 2)
    have hdu_loc : ∀ (j : Fin 2) (y : Fin 2 → ℝ), 0 < (1 - (y 0) ^ 2 - (y 1) ^ 2) / 2 →
        pderiv j uH y = 2 * y j / (1 - (y 0) ^ 2 - (y 1) ^ 2) := by
      intro j y hy
      have hpos' : 1 - (y 0) ^ 2 - (y 1) ^ 2 ≠ 0 := by linarith
      fin_cases j
      · have hq : HasDerivAt (fun s : ℝ => (1 - s ^ 2 - (y 1) ^ 2) / 2) (-y 0) (y 0) :=
          (((hasDerivAt_const (y 0) 1).sub (hasDerivAt_sq' (y 0))).sub_const ((y 1) ^ 2)).div_const 2
            |>.congr_deriv (by ring)
        have hd : HasDerivAt (fun s : ℝ => -Real.log ((1 - s ^ 2 - (y 1) ^ 2) / 2))
            (2 * y 0 / (1 - (y 0) ^ 2 - (y 1) ^ 2)) (y 0) :=
          (hq.log hy.ne').neg.congr_deriv (by field_simp [hpos'])
        have heq : (fun s : ℝ => uH (Function.update y 0 s)) =
            fun s => -Real.log ((1 - s ^ 2 - (y 1) ^ 2) / 2) := by
          funext s; simp only [uH, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        change deriv (fun s : ℝ => uH (Function.update y 0 s)) (y 0) =
          2 * y 0 / (1 - (y 0) ^ 2 - (y 1) ^ 2)
        rw [heq]; exact hd.deriv
      · have hq : HasDerivAt (fun s : ℝ => (1 - (y 0) ^ 2 - s ^ 2) / 2) (-y 1) (y 1) :=
          (((hasDerivAt_const (y 1) (1 - (y 0) ^ 2)).sub (hasDerivAt_sq' (y 1)))).div_const 2
            |>.congr_deriv (by ring)
        have hd : HasDerivAt (fun s : ℝ => -Real.log ((1 - (y 0) ^ 2 - s ^ 2) / 2))
            (2 * y 1 / (1 - (y 0) ^ 2 - (y 1) ^ 2)) (y 1) :=
          (hq.log hy.ne').neg.congr_deriv (by field_simp [hpos'])
        have heq : (fun s : ℝ => uH (Function.update y 1 s)) =
            fun s => -Real.log ((1 - (y 0) ^ 2 - s ^ 2) / 2) := by
          funext s; simp only [uH, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        change deriv (fun s : ℝ => uH (Function.update y 1 s)) (y 1) =
          2 * y 1 / (1 - (y 0) ^ 2 - (y 1) ^ 2)
        rw [heq]; exact hd.deriv
    have hd2u : ∀ i : Fin 2, pderiv i (pderiv i uH) x =
        (2 * (1 - (x 0) ^ 2 - (x 1) ^ 2) + 4 * (x i) ^ 2) / (1 - (x 0) ^ 2 - (x 1) ^ 2) ^ 2 := by
      intro i
      have hcont : Continuous (fun s : ℝ => Function.update x i s) := by
        refine continuous_pi fun k => ?_
        by_cases hki : k = i
        · subst hki; simpa only [Function.update_self] using continuous_id'
        · simpa only [Function.update_of_ne hki] using continuous_const
      have hev : (fun s : ℝ => pderiv i uH (Function.update x i s)) =ᶠ[nhds (x i)]
          fun s : ℝ => 2 * s / (1 - (Function.update x i s 0) ^ 2 - (Function.update x i s 1) ^ 2) := by
        have hmem := hcont.continuousAt.preimage_mem_nhds
          (hopen.mem_nhds (by
            change 0 < (1 - Function.update x i (x i) 0 ^ 2 - Function.update x i (x i) 1 ^ 2) / 2
            rw [Function.update_eq_self]; exact hDpos))
        filter_upwards [hmem] with s hs
        rw [hdu_loc i _ hs, Function.update_self]
      change deriv (fun s : ℝ => pderiv i uH (Function.update x i s)) (x i) = _
      rw [hev.deriv_eq]
      fin_cases i
      · have heq : (fun s : ℝ => 2 * s / (1 - (Function.update x 0 s 0) ^ 2 -
            (Function.update x 0 s 1) ^ 2)) = fun s => 2 * s / (1 - s ^ 2 - (x 1) ^ 2) := by
          funext s; simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        have hnum : HasDerivAt (fun s : ℝ => 2 * s) 2 (x 0) :=
          ((hasDerivAt_id' (x 0)).const_mul 2).congr_deriv (by ring)
        have hden : HasDerivAt (fun s : ℝ => 1 - s ^ 2 - (x 1) ^ 2) (-2 * x 0) (x 0) :=
          (((hasDerivAt_const (x 0) 1).sub (hasDerivAt_sq' (x 0))).sub_const ((x 1) ^ 2)).congr_deriv
            (by ring)
        have hd : HasDerivAt (fun s : ℝ => 2 * s / (1 - s ^ 2 - (x 1) ^ 2))
            ((2 * (1 - (x 0) ^ 2 - (x 1) ^ 2) + 4 * (x 0) ^ 2) / (1 - (x 0) ^ 2 - (x 1) ^ 2) ^ 2) (x 0) :=
          (hnum.div hden hDne).congr_deriv (by field_simp [hDne]; ring)
        rw [show (Function.update x ⟨0, by decide⟩) = Function.update x 0 from rfl, heq]
        exact hd.deriv
      · have heq : (fun s : ℝ => 2 * s / (1 - (Function.update x 1 s 0) ^ 2 -
            (Function.update x 1 s 1) ^ 2)) = fun s => 2 * s / (1 - (x 0) ^ 2 - s ^ 2) := by
          funext s; simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        have hnum : HasDerivAt (fun s : ℝ => 2 * s) 2 (x 1) :=
          ((hasDerivAt_id' (x 1)).const_mul 2).congr_deriv (by ring)
        have hden : HasDerivAt (fun s : ℝ => 1 - (x 0) ^ 2 - s ^ 2) (-2 * x 1) (x 1) :=
          ((hasDerivAt_const (x 1) (1 - (x 0) ^ 2)).sub (hasDerivAt_sq' (x 1))).congr_deriv
            (by ring)
        have hd : HasDerivAt (fun s : ℝ => 2 * s / (1 - (x 0) ^ 2 - s ^ 2))
            ((2 * (1 - (x 0) ^ 2 - (x 1) ^ 2) + 4 * (x 1) ^ 2) / (1 - (x 0) ^ 2 - (x 1) ^ 2) ^ 2) (x 1) :=
          (hnum.div hden hDne).congr_deriv (by field_simp [hDne]; ring)
        rw [show (Function.update x ⟨1, by decide⟩) = Function.update x 1 from rfl, heq]
        exact hd.deriv
    have hexp_neg : Real.exp (-2 * uH x) = ((1 - (x 0) ^ 2 - (x 1) ^ 2) / 2) ^ 2 := by
      have : -2 * uH x = 2 * Real.log ((1 - (x 0) ^ 2 - (x 1) ^ 2) / 2) := by
        dsimp only [uH]; ring
      rw [this, show (2 : ℝ) * Real.log _ = Real.log (((1 - (x 0) ^ 2 - (x 1) ^ 2) / 2) ^ 2) by
        rw [Real.log_pow]; ring, Real.exp_log (pow_pos hDpos 2)]
    simp only [confCurv, lapl2, hexp_neg, hd2u]
    field_simp [hDne]; ring
  · -- (4) Hamilton's Bianchi/conservation law for warped-product 2D solitons
    intro h f lam s hh hf hhs K heq1 heq2
    have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
    have hdh2 : ContDiff ℝ 2 (deriv h) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) h from hh)).2.2
    have hdf2 : ContDiff ℝ 2 (deriv f) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) f from hf)).2.2
    have hdh1 : ContDiff ℝ 1 (deriv h) := hdh2.of_le (by norm_num)
    have hdf1 : ContDiff ℝ 1 (deriv f) := hdf2.of_le (by norm_num)
    have hpos_mem : ∀ᶠ r : ℝ in nhds s, 0 < h r :=
      (isOpen_lt continuous_const hh.continuous).mem_nhds hhs
    have hK_ev : K =ᶠ[nhds s] fun r => lam - deriv h r / h r * deriv f r := by
      filter_upwards [hpos_mem] with r hr
      linarith [heq2 r hr]
    have hK_d : HasDerivAt K (K s * deriv f s) s := by
      have hd_h : HasDerivAt h (deriv h s) s := (hh1.differentiable one_ne_zero s).hasDerivAt
      have hd_dh : HasDerivAt (deriv h) (deriv (deriv h) s) s :=
        (hdh1.differentiable one_ne_zero s).hasDerivAt
      have hd_df : HasDerivAt (deriv f) (deriv (deriv f) s) s :=
        (hdf1.differentiable one_ne_zero s).hasDerivAt
      have hquot : HasDerivAt (fun r => deriv h r / h r)
          ((deriv (deriv h) s * h s - deriv h s * deriv h s) / h s ^ 2) s :=
        hd_dh.div hd_h hhs.ne'
      have hprod := (hasDerivAt_const s lam).sub (hquot.mul hd_df)
      have heq_s1 := heq1 s hhs
      have heq_s2 := heq2 s hhs
      have hf2_eq : deriv (deriv f) s = deriv h s / h s * deriv f s := by linarith
      have hh2_eq : deriv (deriv h) s = -K s * h s := by
        dsimp only [K]; field_simp [hhs.ne']
      have hsimp : 0 - ((deriv (deriv h) s * h s - deriv h s * deriv h s) / h s ^ 2 * deriv f s +
          deriv h s / h s * deriv (deriv f) s) = K s * deriv f s := by
        rw [hh2_eq, hf2_eq]; field_simp [hhs.ne']; ring
      exact (hprod.congr_of_eventuallyEq hK_ev).congr_deriv hsimp
    refine ⟨hK_d.deriv, ?_⟩
    have hdf_d : HasDerivAt (deriv f) (deriv (deriv f) s) s :=
      (hdf1.differentiable one_ne_zero s).hasDerivAt
    have hf_d : HasDerivAt f (deriv f s) s :=
      (hf1.differentiable one_ne_zero s).hasDerivAt
    have htot := ((hK_d.const_mul 2).add (hdf_d.pow 2)).sub (hf_d.const_mul (2 * lam))
    refine (htot.congr_deriv ?_).deriv
    have := heq1 s hhs
    norm_num; linear_combination 2 * deriv f s * this
  · -- (5) Warped-product steady cigar soliton
    intro s hs h f K
    have hch : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
    have hth_pos : 0 < Real.tanh s := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hs) (Real.cosh_pos s)
    have hdh : deriv h = fun r => (Real.cosh r ^ 2)⁻¹ := funext fun r => (hasDerivAt_tanh' r).deriv
    have hdh2 : deriv (deriv h) s = -2 * Real.tanh s * (Real.cosh s ^ 2)⁻¹ := by
      rw [hdh]; exact (hasDerivAt_sech2 s).deriv
    have hK : K s = 2 / Real.cosh s ^ 2 := by
      dsimp only [K]; rw [hdh2]; change -(-2 * Real.tanh s * (Real.cosh s ^ 2)⁻¹) / Real.tanh s = _
      field_simp [hth_pos.ne', hch]
    have hdf : deriv f = fun r => -2 * Real.tanh r := by
      funext r
      have hl := ((Real.hasDerivAt_cosh r).log (Real.cosh_pos r).ne').const_mul (-2)
      exact (hl.congr_deriv (by rw [Real.tanh_eq_sinh_div_cosh])).deriv
    have hdf2 : deriv (deriv f) s = -2 / Real.cosh s ^ 2 := by
      rw [hdf]
      exact (((hasDerivAt_tanh' s).const_mul (-2)).congr_deriv (by ring)).deriv
    have hcosh_id : Real.tanh s ^ 2 + (Real.cosh s ^ 2)⁻¹ = 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hch]
      linarith [Real.cosh_sq_sub_sinh_sq s]
    refine ⟨hK, ?_, ?_, ?_⟩
    · rw [hdf2, hK]; ring
    · rw [hdh, hdf, hK]; change (Real.cosh s ^ 2)⁻¹ / Real.tanh s * (-2 * Real.tanh s) + _ = _
      field_simp [hth_pos.ne', hch]; ring
    · rw [hK, hdf]; field_simp [hch]
      have h1 : Real.cosh s ^ 2 * Real.tanh s ^ 2 = Real.sinh s ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hch]
      nlinarith [Real.cosh_sq_sub_sinh_sq s]
  · -- (6) Gaussian soliton
    intro lam s hs h f K
    have hdh : deriv h = fun _ => (1 : ℝ) := funext fun r => (hasDerivAt_id' r).deriv
    have hdh2 : deriv (deriv h) s = 0 := by rw [hdh]; exact deriv_const s 1
    have hK : K s = 0 := by dsimp only [K]; rw [hdh2]; simp
    have hdf : deriv f = fun r => lam * r := funext fun r =>
      (((hasDerivAt_sq' r).const_mul (lam / 2)).congr_deriv (by ring)).deriv
    have hdf2 : deriv (deriv f) s = lam := by
      rw [hdf]; exact (((hasDerivAt_id' s).const_mul lam).congr_deriv (by ring)).deriv
    refine ⟨hK, ?_, ?_, ?_⟩
    · rw [hdf2, hK, add_zero]
    · rw [hdh, hdf, hK]; dsimp only [h, id_eq]; field_simp [hs.ne']; ring
    · rw [hK, hdf]; dsimp only [f]; ring
  · -- (7) Compact 1D periodic average curvature identity
    intro L f K lam hL hf hKc _ hper' heq
    have hdf1 : ContDiff ℝ 1 (deriv f) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) f from hf)).2.2
    have hdf2_c : Continuous (deriv (deriv f)) := hdf1.continuous_deriv le_rfl
    have hint : ∫ s in (0 : ℝ)..L, (deriv (deriv f) s + K s) = ∫ _ in (0 : ℝ)..L, lam :=
      intervalIntegral.integral_congr fun s _ => heq s
    rw [intervalIntegral.integral_add (hdf2_c.intervalIntegrable 0 L) (hKc.intervalIntegrable 0 L),
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => (hdf1.differentiable one_ne_zero s).hasDerivAt)
          (hdf2_c.intervalIntegrable 0 L),
        hper', sub_self, zero_add, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    field_simp [hL.ne']; linarith
  · -- (8) Compact 1D constant-curvature rigidity
    intro L f K₀ lam hL hf hper hper' heq
    have hdf1 : ContDiff ℝ 1 (deriv f) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) f from hf)).2.2
    have hdf2_c : Continuous (deriv (deriv f)) := hdf1.continuous_deriv le_rfl
    have hint : ∫ s in (0 : ℝ)..L, (deriv (deriv f) s + K₀) = ∫ _ in (0 : ℝ)..L, lam :=
      intervalIntegral.integral_congr fun s _ => heq s
    rw [intervalIntegral.integral_add (hdf2_c.intervalIntegrable 0 L) intervalIntegrable_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => (hdf1.differentiable one_ne_zero s).hasDerivAt)
          (hdf2_c.intervalIntegrable 0 L),
        hper', sub_self, zero_add, intervalIntegral.integral_const, intervalIntegral.integral_const,
        smul_eq_mul, smul_eq_mul, sub_zero] at hint
    have hlam : lam = K₀ := by nlinarith
    have hdd0 : ∀ s, deriv (deriv f) s = 0 := fun s => by linarith [heq s]
    have hd_const : ∀ s, deriv f s = deriv f 0 :=
      fun s => is_const_of_deriv_eq_zero (hdf1.differentiable one_ne_zero) hdd0 s 0
    have hint1 : ∫ s in (0 : ℝ)..L, deriv f s = ∫ _ in (0 : ℝ)..L, deriv f 0 :=
      intervalIntegral.integral_congr fun s _ => hd_const s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => ((hf.of_le (by norm_num)).differentiable one_ne_zero s).hasDerivAt)
          ((hf.continuous_deriv (by norm_num)).intervalIntegrable 0 L),
        hper, sub_self, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint1
    have hd0 : deriv f 0 = 0 := by nlinarith
    refine ⟨hlam, fun s => ?_⟩
    exact is_const_of_deriv_eq_zero ((hf.of_le (by norm_num)).differentiable one_ne_zero)
      (fun r => by rw [hd_const r, hd0]) s 0
  · -- (9) Radial shrinking solitons on S² are constant (descend to ℝP²)
    intro f lam hf heq1 heq2
    have hdf1 : ContDiff ℝ 1 (deriv f) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) f from hf)).2.2
    have hsin_pos : ∀ s ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < Real.sin s := fun s hs =>
      Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
    have hq_d : ∀ s ∈ Set.Ioo (0 : ℝ) Real.pi,
        HasDerivAt (fun r => deriv f r / Real.sin r) 0 s := by
      intro s hs
      have hhd := (hdf1.differentiable one_ne_zero s).hasDerivAt.div
        (Real.hasDerivAt_sin s) (hsin_pos s hs).ne'
      refine hhd.congr_deriv ?_
      have h1 := heq1 s hs
      have h2 := heq2 s hs
      have hsne := (hsin_pos s hs).ne'
      have hrel : deriv (deriv f) s = Real.cos s / Real.sin s * deriv f s := by linarith
      rw [hrel]; field_simp [hsne]; ring
    have hconst : ∀ s ∈ Set.Ioo (0 : ℝ) Real.pi,
        deriv f s / Real.sin s = deriv f (Real.pi / 2) / Real.sin (Real.pi / 2) := by
      have hmid : Real.pi / 2 ∈ Set.Ioo (0 : ℝ) Real.pi :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      intro s hs
      exact Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo 0 Real.pi)
        (fun r hr => (hq_d r hr).differentiableAt.differentiableWithinAt)
        (fun r hr => by
          have hf0 := (hq_d r hr).hasFDerivAt.hasFDerivWithinAt (s := Set.Ioo 0 Real.pi)
          rw [hf0.fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hr)]
          ext v; simp)
        hs hmid
    set c := deriv f (Real.pi / 2)
    have hdf_eq : ∀ s ∈ Set.Ioo (0 : ℝ) Real.pi, deriv f s = c * Real.sin s := fun s hs => by
      have hc := hconst s hs
      rw [Real.sin_pi_div_two, div_one] at hc
      have hsne := (hsin_pos s hs).ne'
      field_simp [hsne] at hc ⊢; linarith
    have hcos_eq : ∀ s ∈ Set.Ioo (0 : ℝ) Real.pi, c * Real.cos s + 1 = lam := fun s hs => by
      have := heq2 s hs
      rw [hdf_eq s hs] at this
      have hsne := (hsin_pos s hs).ne'
      field_simp [hsne] at this; linarith
    have h1 := hcos_eq (Real.pi / 4) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h2 := hcos_eq (3 * Real.pi / 4) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcp : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hcm : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
    rw [hcp] at h1; rw [hcm] at h2
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hc0 : c = 0 := by nlinarith
    refine ⟨by linarith, fun s hs => by rw [hdf_eq s hs, hc0, zero_mul]⟩
