import OMAStatements.S_mo_323363
import Mathlib

namespace OMA.S_mo_323363.Sol

open Real Set Filter Function
open scoped ContDiff Topology

-- Basics

lemma T_pos : 0 < T := by
  unfold T
  apply Real.log_pos
  have h : (0:ℝ) ≤ √2 := Real.sqrt_nonneg 2
  linarith

lemma sq2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)

noncomputable def om : ℝ := 2 * π / T

lemma om_T : om * T = 2 * π := by
  have h := T_pos.ne'
  unfold om
  field_simp

noncomputable def cs (s : ℝ) : ℝ := cos (om * s)

lemma cs_contDiff : ContDiff ℝ ∞ cs := by
  show ContDiff ℝ ∞ (fun s : ℝ => cos (om * s))
  exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

lemma cs_periodic (s : ℝ) : cs (s + T) = cs s := by
  unfold cs
  rw [mul_add, om_T, Real.cos_add_two_pi]

lemma cs_zero : cs 0 = 1 := by
  unfold cs
  rw [mul_zero, Real.cos_zero]

lemma cs_half : cs (T / 2) = -1 := by
  unfold cs
  have h : om * (T / 2) = π := by linear_combination (1 / 2 : ℝ) * om_T
  rw [h, Real.cos_pi]

-- The step function hh

noncomputable def hh (s : ℝ) : ℝ := Real.smoothTransition (1 / 2 + 2 * cs s)
noncomputable def hd : ℝ → ℝ := deriv hh
noncomputable def hd2 : ℝ → ℝ := deriv hd

lemma hh_contDiff : ContDiff ℝ ∞ hh := by
  show ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (1 / 2 + 2 * cs s))
  exact Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul cs_contDiff))

lemma hd_contDiff : ContDiff ℝ ∞ hd := (contDiff_infty_iff_deriv.mp hh_contDiff).2

lemma hd2_contDiff : ContDiff ℝ ∞ hd2 := (contDiff_infty_iff_deriv.mp hd_contDiff).2

lemma hh_hasDerivAt (s : ℝ) : HasDerivAt hh (hd s) s :=
  ((contDiff_infty_iff_deriv.mp hh_contDiff).1 s).hasDerivAt

lemma hd_hasDerivAt (s : ℝ) : HasDerivAt hd (hd2 s) s :=
  ((contDiff_infty_iff_deriv.mp hd_contDiff).1 s).hasDerivAt

lemma hh_periodic (s : ℝ) : hh (s + T) = hh s := by
  unfold hh
  rw [cs_periodic]

lemma hd_periodic (s : ℝ) : hd (s + T) = hd s := by
  have h : (fun x => hh (x + T)) = hh := funext hh_periodic
  have h2 : deriv (fun x => hh (x + T)) s = deriv hh (s + T) := deriv_comp_add_const hh T s
  exact h2.symm.trans (congrArg (fun g : ℝ → ℝ => deriv g s) h)

lemma hh_zero_of {s : ℝ} (h : cs s ≤ -1 / 4) : hh s = 0 := by
  unfold hh
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma hh_one_of {s : ℝ} (h : 1 / 4 ≤ cs s) : hh s = 1 := by
  unfold hh
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma hd_zero_of_lt {s : ℝ} (h : cs s < -1 / 4) : hd s = 0 := by
  have hop : {x : ℝ | cs x < -1 / 4} ∈ 𝓝 s :=
    (isOpen_lt cs_contDiff.continuous continuous_const).mem_nhds h
  have hev : hh =ᶠ[𝓝 s] fun _ => (0:ℝ) := by
    filter_upwards [hop] with x hx
    exact hh_zero_of (le_of_lt hx)
  show deriv hh s = 0
  rw [hev.deriv_eq]
  exact deriv_const s 0

lemma hd_zero_of_gt {s : ℝ} (h : 1 / 4 < cs s) : hd s = 0 := by
  have hop : {x : ℝ | 1 / 4 < cs x} ∈ 𝓝 s :=
    (isOpen_lt continuous_const cs_contDiff.continuous).mem_nhds h
  have hev : hh =ᶠ[𝓝 s] fun _ => (1:ℝ) := by
    filter_upwards [hop] with x hx
    exact hh_one_of (le_of_lt hx)
  show deriv hh s = 0
  rw [hev.deriv_eq]
  exact deriv_const s 1

noncomputable def uu (s : ℝ) : ℝ := hh s + hd s

lemma uu_contDiff : ContDiff ℝ ∞ uu := hh_contDiff.add hd_contDiff

lemma uu_hasDerivAt (s : ℝ) : HasDerivAt uu (hd s + hd2 s) s :=
  (hh_hasDerivAt s).add (hd_hasDerivAt s)

lemma uu_periodic (s : ℝ) : uu (s + T) = uu s := by
  unfold uu
  rw [hh_periodic, hd_periodic]

-- Staircases

noncomputable def stI (β : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..T, β x
noncomputable def stair (β : ℝ → ℝ) (s : ℝ) : ℝ := T / stI β * ∫ x in (0:ℝ)..s, β x
noncomputable def rho (β : ℝ → ℝ) (s : ℝ) : ℝ := T / stI β * β s

lemma stair_hasDerivAt {β : ℝ → ℝ} (hβ : Continuous β) (s : ℝ) :
    HasDerivAt (stair β) (rho β s) s :=
  ((hβ.integral_hasStrictDerivAt 0 s).hasDerivAt).const_mul (T / stI β)

lemma stair_zero (β : ℝ → ℝ) : stair β 0 = 0 := by
  unfold stair
  rw [intervalIntegral.integral_same, mul_zero]

lemma stair_add {β : ℝ → ℝ} (hβ : Continuous β) (hper : ∀ x, β (x + T) = β x)
    (hI : stI β ≠ 0) (s : ℝ) : stair β (s + T) = stair β s + T := by
  have h1 : (∫ x in (0:ℝ)..s, β x) + (∫ x in s..(s + T), β x) = ∫ x in (0:ℝ)..(s + T), β x :=
    intervalIntegral.integral_add_adjacent_intervals (hβ.intervalIntegrable _ _)
      (hβ.intervalIntegrable _ _)
  have h2 : (∫ x in s..(s + T), β x) = stI β := by
    have h := Function.Periodic.intervalIntegral_add_eq (f := β) (T := T) hper s 0
    rw [zero_add] at h
    exact h
  have h3 : T / stI β * stI β = T := by field_simp
  unfold stair
  rw [← h1, h2, mul_add, h3]

lemma stair_contDiff {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (stair β) := by
  rw [contDiff_infty_iff_deriv]
  have hder : ∀ s, HasDerivAt (stair β) (rho β s) s := stair_hasDerivAt hβ.continuous
  refine ⟨fun s => (hder s).differentiableAt, ?_⟩
  have h : deriv (stair β) = rho β := funext fun s => (hder s).deriv
  rw [h]
  exact contDiff_const.mul hβ

noncomputable def be1 (s : ℝ) : ℝ := Real.smoothTransition (-4 * cs s - 2)
noncomputable def be2 (s : ℝ) : ℝ := Real.smoothTransition (4 * cs s - 2)

lemma be1_contDiff : ContDiff ℝ ∞ be1 := by
  show ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (-4 * cs s - 2))
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul cs_contDiff).sub contDiff_const)

lemma be2_contDiff : ContDiff ℝ ∞ be2 := by
  show ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (4 * cs s - 2))
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul cs_contDiff).sub contDiff_const)

lemma be1_periodic (s : ℝ) : be1 (s + T) = be1 s := by
  unfold be1
  rw [cs_periodic]

lemma be2_periodic (s : ℝ) : be2 (s + T) = be2 s := by
  unfold be2
  rw [cs_periodic]

lemma be1_zero_of {s : ℝ} (h : -1 / 2 ≤ cs s) : be1 s = 0 := by
  unfold be1
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma be2_zero_of {s : ℝ} (h : cs s ≤ 1 / 2) : be2 s = 0 := by
  unfold be2
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma stI_be1_pos : 0 < stI be1 := by
  have hT := T_pos
  have h1 : be1 (T / 2) = 1 := by
    unfold be1
    rw [cs_half]
    exact Real.smoothTransition.one_of_one_le (by norm_num)
  have hnn : ∀ x ∈ Ioc (0:ℝ) T, 0 ≤ be1 x := fun x _ => Real.smoothTransition.nonneg _
  have hex : ∃ c ∈ Icc (0:ℝ) T, 0 < be1 c :=
    ⟨T / 2, ⟨by linarith, by linarith⟩, by rw [h1]; exact one_pos⟩
  exact intervalIntegral.integral_pos hT be1_contDiff.continuous.continuousOn hnn hex

lemma stI_be2_pos : 0 < stI be2 := by
  have hT := T_pos
  have h1 : be2 0 = 1 := by
    unfold be2
    rw [cs_zero]
    exact Real.smoothTransition.one_of_one_le (by norm_num)
  have hnn : ∀ x ∈ Ioc (0:ℝ) T, 0 ≤ be2 x := fun x _ => Real.smoothTransition.nonneg _
  have hex : ∃ c ∈ Icc (0:ℝ) T, 0 < be2 c :=
    ⟨0, ⟨le_refl _, by linarith⟩, by rw [h1]; exact one_pos⟩
  exact intervalIntegral.integral_pos hT be2_contDiff.continuous.continuousOn hnn hex

noncomputable def S1 : ℝ → ℝ := stair be1
noncomputable def S2 : ℝ → ℝ := stair be2
noncomputable def r1 : ℝ → ℝ := rho be1
noncomputable def r2 : ℝ → ℝ := rho be2

lemma S1_hasDerivAt (s : ℝ) : HasDerivAt S1 (r1 s) s :=
  stair_hasDerivAt be1_contDiff.continuous s

lemma S2_hasDerivAt (s : ℝ) : HasDerivAt S2 (r2 s) s :=
  stair_hasDerivAt be2_contDiff.continuous s

lemma S1_contDiff : ContDiff ℝ ∞ S1 := stair_contDiff be1_contDiff

lemma S2_contDiff : ContDiff ℝ ∞ S2 := stair_contDiff be2_contDiff

lemma S1_zero : S1 0 = 0 := stair_zero be1

lemma S1_add (s : ℝ) : S1 (s + T) = S1 s + T :=
  stair_add be1_contDiff.continuous be1_periodic stI_be1_pos.ne' s

lemma S2_add (s : ℝ) : S2 (s + T) = S2 s + T :=
  stair_add be2_contDiff.continuous be2_periodic stI_be2_pos.ne' s

lemma r1_contDiff : ContDiff ℝ ∞ r1 := by
  show ContDiff ℝ ∞ (fun s : ℝ => T / stI be1 * be1 s)
  exact contDiff_const.mul be1_contDiff

lemma r2_contDiff : ContDiff ℝ ∞ r2 := by
  show ContDiff ℝ ∞ (fun s : ℝ => T / stI be2 * be2 s)
  exact contDiff_const.mul be2_contDiff

lemma r1_periodic (s : ℝ) : r1 (s + T) = r1 s := by
  show T / stI be1 * be1 (s + T) = T / stI be1 * be1 s
  rw [be1_periodic]

lemma r2_periodic (s : ℝ) : r2 (s + T) = r2 s := by
  show T / stI be2 * be2 (s + T) = T / stI be2 * be2 s
  rw [be2_periodic]

lemma r1_zero_of {s : ℝ} (h : -1 / 2 ≤ cs s) : r1 s = 0 := by
  show T / stI be1 * be1 s = 0
  rw [be1_zero_of h, mul_zero]

lemma r2_zero_of {s : ℝ} (h : cs s ≤ 1 / 2) : r2 s = 0 := by
  show T / stI be2 * be2 s = 0
  rw [be2_zero_of h, mul_zero]

lemma zone1 (s : ℝ) : r1 s * hh s = 0 ∧ r1 s * hd s = 0 := by
  by_cases h : -1 / 2 ≤ cs s
  · rw [r1_zero_of h]
    exact ⟨zero_mul _, zero_mul _⟩
  · have h := not_le.mp h
    have h1 : hh s = 0 := hh_zero_of (by linarith)
    have h2 : hd s = 0 := hd_zero_of_lt (by linarith)
    rw [h1, h2]
    exact ⟨mul_zero _, mul_zero _⟩

lemma zone2 (s : ℝ) : r2 s * (1 - hh s) = 0 ∧ r2 s * hd s = 0 := by
  by_cases h : cs s ≤ 1 / 2
  · rw [r2_zero_of h]
    exact ⟨zero_mul _, zero_mul _⟩
  · have h := not_le.mp h
    have h1 : hh s = 1 := hh_one_of (by linarith)
    have h2 : hd s = 0 := hd_zero_of_gt (by linarith)
    rw [h1, h2, sub_self]
    exact ⟨mul_zero _, mul_zero _⟩

-- The curve (fa, fb)

noncomputable def fa (s : ℝ) : ℝ := exp (3 * (s - S1 s)) * uu s
noncomputable def fb (s : ℝ) : ℝ := exp (3 * (s - S2 s)) * (1 - uu s)

lemma exp_split (s S : ℝ) : exp (3 * (s - S)) * exp (3 * S) = exp (3 * s) := by
  rw [← Real.exp_add]
  congr 1
  ring

lemma fa_fb_ident (s : ℝ) : fa s * exp (3 * S1 s) + fb s * exp (3 * S2 s) = exp (3 * s) := by
  unfold fa fb
  linear_combination (uu s) * exp_split s (S1 s) + (1 - uu s) * exp_split s (S2 s)

lemma fa_contDiff : ContDiff ℝ ∞ fa := by
  show ContDiff ℝ ∞ (fun s : ℝ => exp (3 * (s - S1 s)) * uu s)
  exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub S1_contDiff))).mul uu_contDiff

lemma fb_contDiff : ContDiff ℝ ∞ fb := by
  show ContDiff ℝ ∞ (fun s : ℝ => exp (3 * (s - S2 s)) * (1 - uu s))
  exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub S2_contDiff))).mul
    (contDiff_const.sub uu_contDiff)

lemma fa_periodic (s : ℝ) : fa (s + T) = fa s := by
  unfold fa
  rw [S1_add, uu_periodic]
  have h : 3 * (s + T - (S1 s + T)) = 3 * (s - S1 s) := by ring
  rw [h]

lemma fb_periodic (s : ℝ) : fb (s + T) = fb s := by
  unfold fb
  rw [S2_add, uu_periodic]
  have h : 3 * (s + T - (S2 s + T)) = 3 * (s - S2 s) := by ring
  rw [h]

lemma fa_fb_regular : Regular fa fb := by
  refine ⟨fa_contDiff, fb_contDiff, fa_periodic, fb_periodic, ?_⟩
  intro s
  by_cases h : uu s = 0
  · have hb : fb s = exp (3 * (s - S2 s)) := by
      unfold fb
      rw [h, sub_zero, mul_one]
    have h1 : 0 < fb s := by
      rw [hb]
      exact Real.exp_pos _
    have h2 : 0 < fb s ^ 2 := pow_pos h1 2
    have h3 := sq_nonneg (fa s)
    linarith
  · have hne : fa s ≠ 0 := mul_ne_zero (Real.exp_pos _).ne' h
    have h2 : 0 < fa s ^ 2 := lt_of_le_of_ne (sq_nonneg (fa s)) (Ne.symm (pow_ne_zero 2 hne))
    have h3 := sq_nonneg (fb s)
    linarith

lemma fa_hasDerivAt (s : ℝ) :
    HasDerivAt fa (exp (3 * (s - S1 s)) * (3 * (1 - r1 s)) * uu s
      + exp (3 * (s - S1 s)) * (hd s + hd2 s)) s := by
  have h1 : HasDerivAt (fun x : ℝ => 3 * (x - S1 x)) (3 * (1 - r1 s)) s :=
    ((hasDerivAt_id' s).sub (S1_hasDerivAt s)).const_mul 3
  have h2 : HasDerivAt (fun x : ℝ => exp (3 * (x - S1 x)))
      (exp (3 * (s - S1 s)) * (3 * (1 - r1 s))) s := h1.exp
  exact h2.mul (uu_hasDerivAt s)

lemma fb_hasDerivAt (s : ℝ) :
    HasDerivAt fb (exp (3 * (s - S2 s)) * (3 * (1 - r2 s)) * (1 - uu s)
      + exp (3 * (s - S2 s)) * (-(hd s + hd2 s))) s := by
  have h1 : HasDerivAt (fun x : ℝ => 3 * (x - S2 x)) (3 * (1 - r2 s)) s :=
    ((hasDerivAt_id' s).sub (S2_hasDerivAt s)).const_mul 3
  have h2 : HasDerivAt (fun x : ℝ => exp (3 * (x - S2 x)))
      (exp (3 * (s - S2 s)) * (3 * (1 - r2 s))) s := h1.exp
  have h3 : HasDerivAt (fun x : ℝ => 1 - uu x) (-(hd s + hd2 s)) s :=
    (uu_hasDerivAt s).const_sub 1
  exact h2.mul h3

-- The functions y1f, y2f and the winding lemma

noncomputable def y1f (s : ℝ) : ℝ := hh s * exp (s - 3 * S1 s)
noncomputable def y2f (s : ℝ) : ℝ := (1 - hh s) * exp (s - 3 * S2 s)

lemma y1f_hasDerivAt (s : ℝ) : HasDerivAt y1f (exp (-2 * s) * fa s) s := by
  have h1 : HasDerivAt (fun x : ℝ => x - 3 * S1 x) (1 - 3 * r1 s) s :=
    (hasDerivAt_id' s).sub ((S1_hasDerivAt s).const_mul 3)
  have h2 : HasDerivAt (fun x : ℝ => exp (x - 3 * S1 x))
      (exp (s - 3 * S1 s) * (1 - 3 * r1 s)) s := h1.exp
  have h3 : HasDerivAt y1f
      (hd s * exp (s - 3 * S1 s) + hh s * (exp (s - 3 * S1 s) * (1 - 3 * r1 s))) s :=
    (hh_hasDerivAt s).mul h2
  have hE : exp (-2 * s) * exp (3 * (s - S1 s)) = exp (s - 3 * S1 s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine h3.congr_deriv ?_
  unfold fa uu
  linear_combination (-(hh s + hd s)) * hE - 3 * exp (s - 3 * S1 s) * (zone1 s).1

lemma y2f_hasDerivAt (s : ℝ) : HasDerivAt y2f (exp (-2 * s) * fb s) s := by
  have h1 : HasDerivAt (fun x : ℝ => x - 3 * S2 x) (1 - 3 * r2 s) s :=
    (hasDerivAt_id' s).sub ((S2_hasDerivAt s).const_mul 3)
  have h2 : HasDerivAt (fun x : ℝ => exp (x - 3 * S2 x))
      (exp (s - 3 * S2 s) * (1 - 3 * r2 s)) s := h1.exp
  have h0 : HasDerivAt (fun x : ℝ => 1 - hh x) (-(hd s)) s := (hh_hasDerivAt s).const_sub 1
  have h3 : HasDerivAt y2f
      (-(hd s) * exp (s - 3 * S2 s) + (1 - hh s) * (exp (s - 3 * S2 s) * (1 - 3 * r2 s))) s :=
    h0.mul h2
  have hE : exp (-2 * s) * exp (3 * (s - S2 s)) = exp (s - 3 * S2 s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine h3.congr_deriv ?_
  unfold fb uu
  linear_combination (-(1 - (hh s + hd s))) * hE - 3 * exp (s - 3 * S2 s) * (zone2 s).1

lemma y1f_shift (s : ℝ) : y1f (s + T) = exp (-2 * T) * y1f s := by
  unfold y1f
  rw [hh_periodic, S1_add]
  have h : s + T - 3 * (S1 s + T) = -2 * T + (s - 3 * S1 s) := by ring
  rw [h, Real.exp_add]
  ring

lemma y2f_shift (s : ℝ) : y2f (s + T) = exp (-2 * T) * y2f s := by
  unfold y2f
  rw [hh_periodic, S2_add]
  have h : s + T - 3 * (S2 s + T) = -2 * T + (s - 3 * S2 s) := by ring
  rw [h, Real.exp_add]
  ring

lemma winding (C D : ℝ) (hCD : C ≠ 0 ∨ D ≠ 0) : ∃ s, 0 < C * fa s + D * fb s := by
  by_contra hcon
  have hcon : ∀ s, C * fa s + D * fb s ≤ 0 := fun s => not_lt.mp (fun h => hcon ⟨s, h⟩)
  have hY : ∀ s, HasDerivAt (fun x : ℝ => C * y1f x + D * y2f x)
      (exp (-2 * s) * (C * fa s + D * fb s)) s := by
    intro s
    have h := ((y1f_hasDerivAt s).const_mul C).add ((y2f_hasDerivAt s).const_mul D)
    exact h.congr_deriv (by ring)
  have hanti : Antitone (fun x : ℝ => C * y1f x + D * y2f x) := by
    apply antitone_of_deriv_nonpos (fun s => (hY s).differentiableAt)
    intro s
    rw [(hY s).deriv]
    have h1 := Real.exp_pos (-2 * s)
    have h2 := hcon s
    nlinarith [mul_nonneg h1.le (neg_nonneg.mpr h2)]
  have hnn : ∀ s, 0 ≤ C * y1f s + D * y2f s := by
    intro s
    have h1 : C * y1f (s + T) + D * y2f (s + T) ≤ C * y1f s + D * y2f s :=
      hanti (by linarith [T_pos])
    rw [y1f_shift, y2f_shift] at h1
    have h2 : exp (-2 * T) < 1 := by
      have h := Real.exp_lt_exp.mpr (show -2 * T < 0 by linarith [T_pos])
      rwa [Real.exp_zero] at h
    have h3 : exp (-2 * T) * (C * y1f s + D * y2f s) ≤ C * y1f s + D * y2f s := by linarith
    by_contra hneg
    have hneg := not_le.mp hneg
    nlinarith [mul_pos (sub_pos.mpr h2) (neg_pos.mpr hneg)]
  have h0 : hh 0 = 1 := hh_one_of (by rw [cs_zero]; norm_num)
  have hd0 : hd 0 = 0 := hd_zero_of_gt (by rw [cs_zero]; norm_num)
  have hT : hh (T / 2) = 0 := hh_zero_of (by rw [cs_half]; norm_num)
  have hdT : hd (T / 2) = 0 := hd_zero_of_lt (by rw [cs_half]; norm_num)
  have hC1 : 0 ≤ C := by
    have h := hnn 0
    unfold y1f y2f at h
    rw [h0, S1_zero] at h
    simpa using h
  have hD1 : 0 ≤ D := by
    have h := hnn (T / 2)
    unfold y1f y2f at h
    rw [hT] at h
    have e := Real.exp_pos (T / 2 - 3 * S2 (T / 2))
    by_contra hneg
    have hneg := not_le.mp hneg
    nlinarith [mul_pos (neg_pos.mpr hneg) e]
  have hC2 : C ≤ 0 := by
    have h := hcon 0
    unfold fa fb uu at h
    rw [h0, hd0, S1_zero] at h
    simpa using h
  have hD2 : D ≤ 0 := by
    have h := hcon (T / 2)
    unfold fa fb uu at h
    rw [hT, hdT] at h
    have e := Real.exp_pos (3 * (T / 2 - S2 (T / 2)))
    by_contra hneg
    have hneg := not_le.mp hneg
    nlinarith [mul_pos hneg e]
  rcases hCD with h | h
  · exact h (le_antisymm hC2 hC1)
  · exact h (le_antisymm hD2 hD1)

-- Completeness of the reduced system

lemma V_contDiff (A B C D : ℝ) : ContDiff ℝ ∞ (V fa fb A B C D) := by
  have e1 : ContDiff ℝ ∞ (fun s : ℝ => exp (-6 * s)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have e2 : ContDiff ℝ ∞ (fun s : ℝ => exp (8 * s)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have e3 : ContDiff ℝ ∞ (fun s : ℝ => exp (-s)) := Real.contDiff_exp.comp contDiff_id.neg
  show ContDiff ℝ ∞ (fun s : ℝ => exp (-6 * s) * A + exp (8 * s) * B + exp (-s) * (C * fa s + D * fb s))
  exact ((e1.mul contDiff_const).add (e2.mul contDiff_const)).add
    (e3.mul ((contDiff_const.mul fa_contDiff).add (contDiff_const.mul fb_contDiff)))

lemma cutoff_of_bump (c : ℝ × ℝ) (b : ContDiffBump c) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => b x) ∧ HasCompactSupport (fun x : ℝ × ℝ => b x) ∧
      (∀ x, 0 ≤ b x) ∧ (∀ x, b x ≤ 1) ∧ ∀ x ∈ Metric.closedBall c b.rIn, b x = 1 :=
  ⟨b.contDiff, b.hasCompactSupport, fun _ => b.nonneg, fun _ => b.le_one,
    fun _ hx => b.one_of_mem_closedBall hx⟩

lemma exists_cutoff (c : ℝ × ℝ) (R : ℝ) (hR : 0 < R) :
    ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
      ∀ x ∈ Metric.closedBall c R, χ x = 1 :=
  ⟨_, cutoff_of_bump c ⟨R, R + 1, hR, by linarith⟩⟩

noncomputable def Gf (χ : ℝ × ℝ → ℝ) (W : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ := χ x • (x.2, -W x.1)

lemma Gf_fst (χ : ℝ × ℝ → ℝ) (W : ℝ → ℝ) (x : ℝ × ℝ) : (Gf χ W x).1 = χ x * x.2 := rfl

lemma Gf_snd (χ : ℝ × ℝ → ℝ) (W : ℝ → ℝ) (x : ℝ × ℝ) : (Gf χ W x).2 = χ x * (-W x.1) := rfl

lemma complete_core (Vf : ℝ → ℝ) (hV : ContDiff ℝ ∞ Vf) (s₀ z₀ L : ℝ) (hL : 0 < L) (m : ℝ)
    (U : Set ℝ) (hU : ∀ s ∈ U, m ≤ Vf s)
    (hstay : ∀ σ ζ : ℝ → ℝ, σ 0 = s₀ → ContinuousOn σ (Icc (-1) (L + 1)) →
      (∀ t ∈ Icc (-1 : ℝ) (L + 1), ζ t * ζ t / 2 + Vf (σ t) = z₀ * z₀ / 2 + Vf s₀) →
      ∀ t ∈ Icc (-1 : ℝ) (L + 1), σ t ∈ U) :
    ∃ s z : ℝ → ℝ, s 0 = s₀ ∧ z 0 = z₀ ∧
      ∀ t ∈ Icc 0 L, HasDerivAt s (z t) t ∧ HasDerivAt z (-deriv Vf (s t)) t := by
  have hdV : ContDiff ℝ ∞ (deriv Vf) := (contDiff_infty_iff_deriv.mp hV).2
  have hVd : ∀ x, HasDerivAt Vf (deriv Vf x) x := fun x =>
    ((contDiff_infty_iff_deriv.mp hV).1 x).hasDerivAt
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = |2 * (z₀ * z₀ / 2 + Vf s₀ - m)| + 1 := ⟨_, rfl⟩
  have hZpos : 0 < Z := by
    have h := abs_nonneg (2 * (z₀ * z₀ / 2 + Vf s₀ - m))
    linarith
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = Z * (L + 2) + |z₀| + 1 := ⟨_, rfl⟩
  have hZL : 0 < Z * L := mul_pos hZpos hL
  have hRpos : 0 < R := by
    have h := abs_nonneg z₀
    linarith
  obtain ⟨χ, hχs, hχc, hχ0, hχ1, hχR⟩ := exists_cutoff ((s₀, z₀) : ℝ × ℝ) R hRpos
  have hGs : ContDiff ℝ ∞ (Gf χ (deriv Vf)) := by
    show ContDiff ℝ ∞ (fun x : ℝ × ℝ => χ x • (x.2, -deriv Vf x.1))
    exact hχs.smul (contDiff_snd.prodMk (hdV.comp contDiff_fst).neg)
  have hGc : HasCompactSupport (Gf χ (deriv Vf)) :=
    hχc.smul_right (f' := fun x : ℝ × ℝ => (x.2, -deriv Vf x.1))
  obtain ⟨C₀, hC₀⟩ := hGs.continuous.bounded_above_of_compact_support hGc
  obtain ⟨K, hK⟩ := hGs.lipschitzWith_of_hasCompactSupport hGc (by simp)
  have hC₀' : ∀ x, ‖Gf χ (deriv Vf) x‖ ≤ ((Real.toNNReal C₀ : NNReal) : ℝ) :=
    fun x => (hC₀ x).trans (Real.le_coe_toNNReal C₀)
  have hL1 : ((Real.toNNReal (L + 1) : NNReal) : ℝ) = L + 1 :=
    Real.coe_toNNReal _ (by linarith)
  have hPL : IsPicardLindelof (fun _ : ℝ => Gf χ (deriv Vf))
      (⟨0, ⟨by linarith, by linarith⟩⟩ : Icc (-1 : ℝ) (L + 1)) ((s₀, z₀) : ℝ × ℝ)
      (Real.toNNReal C₀ * Real.toNNReal (L + 1)) 0 (Real.toNNReal C₀) K :=
    IsPicardLindelof.of_time_independent (fun x _ => hC₀' x) hK.lipschitzOnWith (by
      have hmax : max (L + 1 - (0:ℝ)) ((0:ℝ) - (-1)) ≤ L + 1 :=
        max_le (by linarith) (by linarith)
      have h := mul_le_mul_of_nonneg_left hmax (NNReal.coe_nonneg (Real.toNNReal C₀))
      have e : ((Real.toNNReal C₀ * Real.toNNReal (L + 1) : NNReal) : ℝ) - ((0 : NNReal) : ℝ)
          = (Real.toNNReal C₀ : ℝ) * (L + 1) := by
        rw [NNReal.coe_mul, hL1, NNReal.coe_zero, sub_zero]
      exact h.trans (le_of_eq e.symm))
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα0' : α 0 = (s₀, z₀) := hα0
  have hα' : ∀ t ∈ Icc (-1 : ℝ) (L + 1),
      HasDerivWithinAt α (Gf χ (deriv Vf) (α t)) (Icc (-1) (L + 1)) t := hα
  have hσ : ∀ t ∈ Icc (-1 : ℝ) (L + 1),
      HasDerivWithinAt (fun t => (α t).1) (χ (α t) * (α t).2) (Icc (-1) (L + 1)) t := by
    intro t ht
    have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt (x := t) (hα' t ht)
    exact h
  have hζ : ∀ t ∈ Icc (-1 : ℝ) (L + 1),
      HasDerivWithinAt (fun t => (α t).2) (χ (α t) * (-deriv Vf (α t).1))
        (Icc (-1) (L + 1)) t := by
    intro t ht
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt (x := t) (hα' t ht)
    exact h
  have hEn : ∀ t ∈ Icc (-1 : ℝ) (L + 1),
      HasDerivWithinAt (fun t => (α t).2 * (α t).2 / 2 + Vf (α t).1) 0 (Icc (-1) (L + 1)) t := by
    intro t ht
    have h1 := hσ t ht
    have h2 := hζ t ht
    have h3 : HasDerivWithinAt (fun t => Vf (α t).1) (deriv Vf (α t).1 * (χ (α t) * (α t).2))
        (Icc (-1) (L + 1)) t := HasDerivAt.comp_hasDerivWithinAt (x := t) (hVd (α t).1) h1
    have h4 : HasDerivWithinAt (fun t => (α t).2 * (α t).2 / 2)
        ((χ (α t) * (-deriv Vf (α t).1) * (α t).2 + (α t).2 * (χ (α t) * (-deriv Vf (α t).1))) / 2)
        (Icc (-1) (L + 1)) t := (h2.mul h2).div_const 2
    exact (h4.add h3).congr_deriv (by ring)
  have hEc : ∀ t ∈ Icc (-1 : ℝ) (L + 1),
      (α t).2 * (α t).2 / 2 + Vf (α t).1 = z₀ * z₀ / 2 + Vf s₀ := by
    have hc := constant_of_derivWithin_zero
      (f := fun t => (α t).2 * (α t).2 / 2 + Vf (α t).1) (a := -1) (b := L + 1)
      (fun t ht => (hEn t ht).differentiableWithinAt)
      (fun t ht => (hEn t (Ico_subset_Icc_self ht)).derivWithin
        (uniqueDiffOn_Icc (by linarith) t (Ico_subset_Icc_self ht)))
    intro t ht
    have h0 : (α 0).2 * (α 0).2 / 2 + Vf (α 0).1 = (α (-1)).2 * (α (-1)).2 / 2 + Vf (α (-1)).1 :=
      hc 0 ⟨by linarith, by linarith⟩
    have h1 : (α t).2 * (α t).2 / 2 + Vf (α t).1 = (α (-1)).2 * (α (-1)).2 / 2 + Vf (α (-1)).1 :=
      hc t ht
    have h5 := h1.trans h0.symm
    rw [hα0'] at h5
    exact h5
  have hin : ∀ t ∈ Icc (-1 : ℝ) (L + 1), (α t).1 ∈ U :=
    hstay (fun t => (α t).1) (fun t => (α t).2) (by show (α 0).1 = s₀; rw [hα0'])
      (fun t ht => (hσ t ht).continuousWithinAt) hEc
  have hζb : ∀ t ∈ Icc (-1 : ℝ) (L + 1), |(α t).2| ≤ Z := by
    intro t ht
    have h1 := hU _ (hin t ht)
    have h2 := hEc t ht
    have h3 : 2 * (z₀ * z₀ / 2 + Vf s₀ - m) ≤ |2 * (z₀ * z₀ / 2 + Vf s₀ - m)| := le_abs_self _
    have h4 : (α t).2 ^ 2 ≤ Z ^ 2 := by nlinarith [sq_nonneg (Z - 1)]
    have h5 := sq_le_sq.mp h4
    rwa [abs_of_pos hZpos] at h5
  have hbd : ∀ x ∈ Icc (-1 : ℝ) (L + 1), ‖χ (α x) * (α x).2‖ ≤ Z := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ0 (α x))]
    have a1 := hχ1 (α x)
    have a2 := hζb x hx
    have a3 := abs_nonneg (α x).2
    nlinarith [mul_nonneg (sub_nonneg.mpr a1) a3]
  have hσb : ∀ t ∈ Icc (-1 : ℝ) (L + 1), |(α t).1 - s₀| ≤ Z * (L + 1) := by
    intro t ht
    have hmv : ‖(α t).1 - (α 0).1‖ ≤ Z * ‖t - 0‖ :=
      (convex_Icc (-1 : ℝ) (L + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => (α t).1) (f' := fun t => χ (α t) * (α t).2) hσ hbd
        (show (0:ℝ) ∈ Icc (-1 : ℝ) (L + 1) from ⟨by linarith, by linarith⟩) ht
    rw [hα0'] at hmv
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmv
    have ht1 : |t| ≤ L + 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have h6 : Z * |t| ≤ Z * (L + 1) := mul_le_mul_of_nonneg_left ht1 hZpos.le
    exact le_trans hmv h6
  have hχone : ∀ t ∈ Icc (-1 : ℝ) (L + 1), χ (α t) = 1 := by
    intro t ht
    apply hχR
    show dist (α t) ((s₀, z₀) : ℝ × ℝ) ≤ R
    rw [Prod.dist_eq, max_le_iff]
    show |(α t).1 - s₀| ≤ R ∧ |(α t).2 - z₀| ≤ R
    have b1 := hσb t ht
    have b2 := abs_le.mp (hζb t ht)
    have b3 := abs_nonneg z₀
    have b4 := le_abs_self z₀
    have b5 := neg_abs_le z₀
    constructor
    · linarith
    · rw [abs_le]
      constructor <;> linarith
  refine ⟨fun t => (α t).1, fun t => (α t).2, by show (α 0).1 = s₀; rw [hα0'],
    by show (α 0).2 = z₀; rw [hα0'], ?_⟩
  intro t ht
  have ht' : t ∈ Icc (-1 : ℝ) (L + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hn : Icc (-1 : ℝ) (L + 1) ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have e1 := (hσ t ht').hasDerivAt hn
  have e2 := (hζ t ht').hasDerivAt hn
  rw [hχone t ht', one_mul] at e1 e2
  exact ⟨e1, e2⟩

lemma bounded_per (g : ℝ → ℝ) (hg : Continuous g) (hper : ∀ x, g (x + T) = g x) :
    ∃ M, ∀ s, |g s| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc 0 T))
  refine ⟨M, fun s => ?_⟩
  obtain ⟨y, hy, hys⟩ := Function.Periodic.exists_mem_Ico₀ (f := g) (c := T) hper T_pos s
  rw [hys, ← Real.norm_eq_abs]
  exact hM y (Ico_subset_Icc_self hy)

lemma fa_fb_complete : Complete fa fb := by
  intro A B C D hA hB s₀ z₀ L hL
  have hV := V_contDiff A B C D
  by_cases hCD : C = 0 ∧ D = 0
  · obtain ⟨hC, hD⟩ := hCD
    refine complete_core (V fa fb A B C D) hV s₀ z₀ L hL 0 Set.univ ?_ ?_
    · intro s _
      show 0 ≤ exp (-6 * s) * A + exp (8 * s) * B + exp (-s) * (C * fa s + D * fb s)
      rw [hC, hD]
      have h1 := mul_nonneg (Real.exp_pos (-6 * s)).le hA
      have h2 := mul_nonneg (Real.exp_pos (8 * s)).le hB
      linarith
    · intro σ ζ _ _ _ t _
      exact Set.mem_univ _
  · have hCD' : C ≠ 0 ∨ D ≠ 0 := by
      by_contra h
      exact hCD ⟨not_not.mp (fun hc => h (Or.inl hc)), not_not.mp (fun hc => h (Or.inr hc))⟩
    obtain ⟨sst, hsst⟩ := winding C D hCD'
    have hgc : Continuous (fun s : ℝ => C * fa s + D * fb s) :=
      (continuous_const.mul fa_contDiff.continuous).add
        (continuous_const.mul fb_contDiff.continuous)
    have hgp : ∀ s : ℝ, (fun s : ℝ => C * fa s + D * fb s) (s + T)
        = (fun s : ℝ => C * fa s + D * fb s) s := by
      intro s
      show C * fa (s + T) + D * fb (s + T) = C * fa s + D * fb s
      rw [fa_periodic, fb_periodic]
    obtain ⟨M, hM⟩ := bounded_per _ hgc hgp
    have hM' : ∀ s, |C * fa s + D * fb s| ≤ M := hM
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
    obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ, E₀ = z₀ * z₀ / 2 + V fa fb A B C D s₀ := ⟨_, rfl⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = C * fa sst + D * fb sst := ⟨_, rfl⟩
    have hδpos : 0 < δ := by
      rw [hδ]
      exact hsst
    obtain ⟨n, hn⟩ := exists_nat_gt ((|E₀| / δ + |sst| + |s₀|) / T)
    rw [div_lt_iff₀ T_pos] at hn
    obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℝ, s₁ = sst - n * T := ⟨_, rfl⟩
    have hq : 0 ≤ |E₀| / δ := div_nonneg (abs_nonneg _) hδpos.le
    have hs₁lt : s₁ < s₀ := by
      have h1 := le_abs_self sst
      have h2 := neg_abs_le s₀
      linarith
    have hg1 : C * fa s₁ + D * fb s₁ = δ := by
      rw [hs₁, hδ]
      exact Function.Periodic.sub_nat_mul_eq (f := fun s : ℝ => C * fa s + D * fb s) hgp n
    have hVs₁ : E₀ < V fa fb A B C D s₁ := by
      show E₀ < exp (-6 * s₁) * A + exp (8 * s₁) * B + exp (-s₁) * (C * fa s₁ + D * fb s₁)
      rw [hg1]
      have h1 := mul_nonneg (Real.exp_pos (-6 * s₁)).le hA
      have h2 := mul_nonneg (Real.exp_pos (8 * s₁)).le hB
      have h3 : -s₁ + 1 ≤ exp (-s₁) := Real.add_one_le_exp _
      have hδne := hδpos.ne'
      have h4 : |E₀| / δ * δ = |E₀| := by field_simp
      have h5 := le_abs_self E₀
      have h6 := le_abs_self sst
      have h7 := abs_nonneg s₀
      have h8 : |E₀| / δ < -s₁ + 1 := by linarith
      have h9 : |E₀| / δ * δ < (-s₁ + 1) * δ := mul_lt_mul_of_pos_right h8 hδpos
      have h10 : (-s₁ + 1) * δ ≤ exp (-s₁) * δ := mul_le_mul_of_nonneg_right h3 hδpos.le
      linarith
    refine complete_core (V fa fb A B C D) hV s₀ z₀ L hL (-(M * exp (-s₁))) (Ioi s₁) ?_ ?_
    · intro s hs
      have hs' : s₁ < s := hs
      show -(M * exp (-s₁)) ≤ exp (-6 * s) * A + exp (8 * s) * B + exp (-s) * (C * fa s + D * fb s)
      have h1 := mul_nonneg (Real.exp_pos (-6 * s)).le hA
      have h2 := mul_nonneg (Real.exp_pos (8 * s)).le hB
      have h3 := abs_le.mp (hM' s)
      have h4 : exp (-s) ≤ exp (-s₁) := Real.exp_le_exp.mpr (by linarith)
      have h5 := Real.exp_pos (-s)
      have h6 : 0 ≤ exp (-s) * (C * fa s + D * fb s + M) :=
        mul_nonneg h5.le (by linarith [h3.1])
      have h7 : M * exp (-s) ≤ M * exp (-s₁) := mul_le_mul_of_nonneg_left h4 hM0
      linarith
    · intro σ ζ hσ0 hσc hen t ht
      show s₁ < σ t
      by_contra hcon
      have hcon := not_lt.mp hcon
      have h0I : (0:ℝ) ∈ Icc (-1 : ℝ) (L + 1) := ⟨by linarith, by linarith⟩
      have hsub : Set.uIcc 0 t ⊆ Icc (-1 : ℝ) (L + 1) := Set.uIcc_subset_Icc h0I ht
      have hmem : s₁ ∈ Set.uIcc (σ 0) (σ t) := by
        rw [Set.mem_uIcc, hσ0]
        exact Or.inr ⟨hcon, hs₁lt.le⟩
      obtain ⟨τ, hτ, hτs⟩ := intermediate_value_uIcc (hσc.mono hsub) hmem
      have h1 := hen τ (hsub hτ)
      rw [hτs] at h1
      have h2 := mul_self_nonneg (ζ τ)
      linarith

-- The conformal factors

noncomputable def EE : ℝ := exp (4 * T)

lemma EE_pos : 0 < EE := Real.exp_pos _

lemma EE_eq : EE = 577 + 408 * √2 := by
  have h1 : exp T = 3 + 2 * √2 := by
    unfold T
    exact Real.exp_log (by positivity)
  have h2 : exp (4 * T) = exp T * exp T * exp T * exp T := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold EE
  rw [h2, h1]
  linear_combination (16 * √2 * √2 + 96 * √2 + 248) * sq2

lemma EE_inv : EE⁻¹ = 577 - 408 * √2 := by
  rw [EE_eq]
  have h : (577 + 408 * √2) * (577 - 408 * √2) = 1 := by
    linear_combination (-166464 : ℝ) * sq2
  exact inv_eq_of_mul_eq_one_right h

lemma EE_lattice (k : ℤ) : ∃ M N : ℤ, EE ^ k = M + N * √2 ∧ (EE ^ k)⁻¹ = M - N * √2 := by
  have hE := EE_pos.ne'
  induction k using Int.induction_on with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨M, N, h1, h2⟩ := ih
    refine ⟨577 * M + 816 * N, 408 * M + 577 * N, ?_, ?_⟩
    · rw [zpow_add_one₀ hE, h1, EE_eq]
      push_cast
      linear_combination (408 * (N:ℝ)) * sq2
    · rw [zpow_add_one₀ hE, mul_inv, h2, EE_inv]
      push_cast
      linear_combination (408 * (N:ℝ)) * sq2
  | pred i ih =>
    obtain ⟨M, N, h1, h2⟩ := ih
    refine ⟨577 * M - 816 * N, 577 * N - 408 * M, ?_, ?_⟩
    · rw [zpow_sub_one₀ hE, h1, EE_inv]
      push_cast
      linear_combination (-408 * (N:ℝ)) * sq2
    · rw [zpow_sub_one₀ hE, mul_inv, inv_inv, h2, EE_eq]
      push_cast
      linear_combination (-408 * (N:ℝ)) * sq2

noncomputable def th (y q : ℝ) : ℝ :=
  (sin (π * (y + q)) + √2 * sin (π * (y - q) * (√2 / 2))) / (2 * π)

lemma th_zero : th 0 0 = 0 := by
  unfold th
  simp

lemma th_lattice (y q : ℝ) (m n : ℤ) :
    th (y + (m + n * √2)) (q + (m - n * √2)) = th y q := by
  unfold th
  have e1 : π * (y + (m + n * √2) + (q + (m - n * √2))) = π * (y + q) + m * (2 * π) := by ring
  have e2 : π * (y + (m + n * √2) - (q + (m - n * √2))) * (√2 / 2)
      = π * (y - q) * (√2 / 2) + n * (2 * π) := by
    linear_combination ((n : ℝ) * π) * sq2
  rw [e1, e2, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma th_deriv_y (c : ℝ) : HasDerivAt (fun v : ℝ => th (c * v) 0) c 0 := by
  have e1 : HasDerivAt (fun v : ℝ => π * (c * v + 0)) (π * (c * 1)) 0 :=
    (((hasDerivAt_id' (0:ℝ)).const_mul c).add_const 0).const_mul π
  have e2 : HasDerivAt (fun v : ℝ => π * (c * v - 0) * (√2 / 2)) (π * (c * 1) * (√2 / 2)) 0 :=
    ((((hasDerivAt_id' (0:ℝ)).const_mul c).sub_const 0).const_mul π).mul_const (√2 / 2)
  have e3 : HasDerivAt (fun v : ℝ => th (c * v) 0)
      ((cos (π * (c * 0 + 0)) * (π * (c * 1))
        + √2 * (cos (π * (c * 0 - 0) * (√2 / 2)) * (π * (c * 1) * (√2 / 2)))) / (2 * π)) 0 :=
    (e1.sin.add (e2.sin.const_mul √2)).div_const (2 * π)
  refine e3.congr_deriv ?_
  have hc1 : cos (π * (c * 0 + 0)) = 1 := by simp
  have hc2 : cos (π * (c * 0 - 0) * (√2 / 2)) = 1 := by simp
  have hπ : (2 * π) ≠ 0 := by positivity
  rw [hc1, hc2, div_eq_iff hπ]
  linear_combination (π * c / 2) * sq2

lemma th_deriv_q (c : ℝ) : HasDerivAt (fun v : ℝ => th 0 (c * v)) 0 0 := by
  have e1 : HasDerivAt (fun v : ℝ => π * (0 + c * v)) (π * (c * 1)) 0 :=
    (((hasDerivAt_id' (0:ℝ)).const_mul c).const_add 0).const_mul π
  have e2 : HasDerivAt (fun v : ℝ => π * (0 - c * v) * (√2 / 2))
      (π * (-(c * 1)) * (√2 / 2)) 0 :=
    ((((hasDerivAt_id' (0:ℝ)).const_mul c).const_sub 0).const_mul π).mul_const (√2 / 2)
  have e3 : HasDerivAt (fun v : ℝ => th 0 (c * v))
      ((cos (π * (0 + c * 0)) * (π * (c * 1))
        + √2 * (cos (π * (0 - c * 0) * (√2 / 2)) * (π * (-(c * 1)) * (√2 / 2)))) / (2 * π)) 0 :=
    (e1.sin.add (e2.sin.const_mul √2)).div_const (2 * π)
  refine e3.congr_deriv ?_
  have hc1 : cos (π * (0 + c * 0)) = 1 := by simp
  have hc2 : cos (π * (0 - c * 0) * (√2 / 2)) = 1 := by simp
  have hπ : (2 * π) ≠ 0 := by positivity
  rw [hc1, hc2, div_eq_iff hπ]
  linear_combination (-(π * c) / 2) * sq2

lemma th_contDiff (P Q : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => th (P * p.2.1) (Q * p.2.2)) := by
  have hy : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => P * p.2.1) :=
    contDiff_const.mul (contDiff_fst.comp contDiff_snd)
  have hq : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Q * p.2.2) :=
    contDiff_const.mul (contDiff_snd.comp contDiff_snd)
  show ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
    (sin (π * (P * p.2.1 + Q * p.2.2)) + √2 * sin (π * (P * p.2.1 - Q * p.2.2) * (√2 / 2)))
      / (2 * π))
  exact ((Real.contDiff_sin.comp (contDiff_const.mul (hy.add hq))).add
    (contDiff_const.mul
      (Real.contDiff_sin.comp ((contDiff_const.mul (hy.sub hq)).mul contDiff_const)))).div_const _

noncomputable def Phi (F : ℝ → ℝ) (δ : ℝ) : Phase := fun p =>
  F p.1 * (EE ^ ⌊(p.1 - δ) / T⌋)⁻¹ *
    th (EE ^ ⌊(p.1 - δ) / T⌋ * p.2.1) ((EE ^ ⌊(p.1 - δ) / T⌋)⁻¹ * p.2.2)

lemma Phi_zero (F : ℝ → ℝ) (δ : ℝ) (p : ℝ × ℝ × ℝ) (h : F p.1 = 0) : Phi F δ p = 0 := by
  show F p.1 * (EE ^ ⌊(p.1 - δ) / T⌋)⁻¹ *
    th (EE ^ ⌊(p.1 - δ) / T⌋ * p.2.1) ((EE ^ ⌊(p.1 - δ) / T⌋)⁻¹ * p.2.2) = 0
  rw [h, zero_mul, zero_mul]

lemma Phi_descends (F : ℝ → ℝ) (δ : ℝ) (hF : ContDiff ℝ ∞ F) (hFp : ∀ s, F (s + T) = EE * F s)
    (hz : ∀ s, -1 / 2 ≤ cos (om * (s - δ)) → F s = 0) : Descends (Phi F δ) := by
  have hE := EE_pos.ne'
  have hT := T_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : -1 / 2 < cos (om * (p.1 - δ))
    · have hcont : Continuous (fun x : ℝ × ℝ × ℝ => cos (om * (x.1 - δ))) :=
        Real.continuous_cos.comp (continuous_const.mul (continuous_fst.sub continuous_const))
      have hop : {x : ℝ × ℝ × ℝ | -1 / 2 < cos (om * (x.1 - δ))} ∈ 𝓝 p :=
        (isOpen_lt continuous_const hcont).mem_nhds hp
      have hev : Phi F δ =ᶠ[𝓝 p] fun _ => (0:ℝ) := by
        filter_upwards [hop] with x hx
        exact Phi_zero F δ x (hz x.1 (le_of_lt hx))
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hp := not_lt.mp hp
      obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌊(p.1 - δ) / T⌋ := ⟨_, rfl⟩
      have h1 : (k : ℝ) ≤ (p.1 - δ) / T := by
        rw [hk]
        exact Int.floor_le _
      have h2 : (p.1 - δ) / T < k + 1 := by
        rw [hk]
        exact Int.lt_floor_add_one _
      have h3 : (k : ℝ) ≠ (p.1 - δ) / T := by
        intro heq
        have h5 : p.1 - δ = k * T := by
          rw [heq]
          field_simp
        have h4 : om * (p.1 - δ) = k * (2 * π) := by
          rw [h5]
          linear_combination (k : ℝ) * om_T
        rw [h4, Real.cos_int_mul_two_pi] at hp
        norm_num at hp
      have h1' : (k : ℝ) < (p.1 - δ) / T := lt_of_le_of_ne h1 h3
      have hcont : Continuous (fun x : ℝ × ℝ × ℝ => (x.1 - δ) / T) :=
        (continuous_fst.sub continuous_const).div_const T
      have hop : {x : ℝ × ℝ × ℝ | (k : ℝ) < (x.1 - δ) / T} ∩
          {x : ℝ × ℝ × ℝ | (x.1 - δ) / T < k + 1} ∈ 𝓝 p :=
        ((isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)).mem_nhds
          ⟨h1', h2⟩
      have hev : Phi F δ =ᶠ[𝓝 p]
          fun x => F x.1 * (EE ^ k)⁻¹ * th (EE ^ k * x.2.1) ((EE ^ k)⁻¹ * x.2.2) := by
        filter_upwards [hop] with x hx
        have hfl : ⌊(x.1 - δ) / T⌋ = k := Int.floor_eq_iff.mpr ⟨le_of_lt hx.1, hx.2⟩
        show F x.1 * (EE ^ ⌊(x.1 - δ) / T⌋)⁻¹ *
          th (EE ^ ⌊(x.1 - δ) / T⌋ * x.2.1) ((EE ^ ⌊(x.1 - δ) / T⌋)⁻¹ * x.2.2)
          = F x.1 * (EE ^ k)⁻¹ * th (EE ^ k * x.2.1) ((EE ^ k)⁻¹ * x.2.2)
        rw [hfl]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact (((hF.comp contDiff_fst).mul contDiff_const).mul
        (th_contDiff (EE ^ k) ((EE ^ k)⁻¹))).contDiffAt
  · intro s y q
    have hfl : ⌊(s + T - δ) / T⌋ = ⌊(s - δ) / T⌋ + 1 := by
      have h : (s + T - δ) / T = (s - δ) / T + 1 := by
        rw [show s + T - δ = (s - δ) + T by ring, add_div, div_self hT]
      rw [h, Int.floor_add_one]
    have hEi : exp (-4 * T) = EE⁻¹ := by
      unfold EE
      rw [← Real.exp_neg]
      congr 1
      ring
    show F (s + T) * (EE ^ ⌊(s + T - δ) / T⌋)⁻¹ *
        th (EE ^ ⌊(s + T - δ) / T⌋ * (exp (-4 * T) * y))
          ((EE ^ ⌊(s + T - δ) / T⌋)⁻¹ * (EE * q))
      = F s * (EE ^ ⌊(s - δ) / T⌋)⁻¹ *
        th (EE ^ ⌊(s - δ) / T⌋ * y) ((EE ^ ⌊(s - δ) / T⌋)⁻¹ * q)
    rw [hfl, zpow_add_one₀ hE, hEi, hFp]
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = EE ^ ⌊(s - δ) / T⌋ := ⟨_, rfl⟩
    rw [← hP]
    have hEE : EE * EE⁻¹ = 1 := mul_inv_cancel₀ hE
    have a1 : P * EE * (EE⁻¹ * y) = P * y := by
      linear_combination (P * y) * hEE
    have a2 : (P * EE)⁻¹ * (EE * q) = P⁻¹ * q := by
      rw [mul_inv]
      linear_combination (P⁻¹ * q) * hEE
    have a3 : EE * F s * (P * EE)⁻¹ = F s * P⁻¹ := by
      rw [mul_inv]
      linear_combination (F s * P⁻¹) * hEE
    rw [a1, a2, a3]
  · intro s y q m n
    obtain ⟨M, N, hP, hPi⟩ := EE_lattice ⌊(s - δ) / T⌋
    show F s * (EE ^ ⌊(s - δ) / T⌋)⁻¹ *
        th (EE ^ ⌊(s - δ) / T⌋ * (y + (m + n * √2)))
          ((EE ^ ⌊(s - δ) / T⌋)⁻¹ * (q + (m - n * √2)))
      = F s * (EE ^ ⌊(s - δ) / T⌋)⁻¹ *
        th (EE ^ ⌊(s - δ) / T⌋ * y) ((EE ^ ⌊(s - δ) / T⌋)⁻¹ * q)
    have e1 : EE ^ ⌊(s - δ) / T⌋ * (y + (m + n * √2))
        = EE ^ ⌊(s - δ) / T⌋ * y
          + (((M * m + 2 * N * n : ℤ) : ℝ) + ((M * n + N * m : ℤ) : ℝ) * √2) := by
      push_cast
      rw [hP]
      linear_combination ((N : ℝ) * n) * sq2
    have e2 : (EE ^ ⌊(s - δ) / T⌋)⁻¹ * (q + (m - n * √2))
        = (EE ^ ⌊(s - δ) / T⌋)⁻¹ * q
          + (((M * m + 2 * N * n : ℤ) : ℝ) - ((M * n + N * m : ℤ) : ℝ) * √2) := by
      push_cast
      rw [hPi]
      linear_combination ((N : ℝ) * n) * sq2
    rw [e1, e2, th_lattice]

lemma Phi_force (F : ℝ → ℝ) (δ : ℝ) (hz : ∀ s, -1 / 2 ≤ cos (om * (s - δ)) → F s = 0)
    (s y : ℝ) (h : -1 / 2 < cos (om * (s - δ)) ∨ y = 0) : Force (Phi F δ) s y (F s) := by
  rcases h with h | h
  · have hFs : F s = 0 := hz s (le_of_lt h)
    have hcont : Continuous (fun x : ℝ => cos (om * (x - δ))) :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
    have hop : {x : ℝ | -1 / 2 < cos (om * (x - δ))} ∈ 𝓝 s :=
      (isOpen_lt continuous_const hcont).mem_nhds h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Phi_zero F δ (s, y, 0) hFs
    · have hev : (fun r : ℝ => Phi F δ (r, y, 0)) =ᶠ[𝓝 s] fun _ => (0:ℝ) := by
        filter_upwards [hop] with x hx
        exact Phi_zero F δ (x, y, 0) (hz x (le_of_lt hx))
      exact (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq hev
    · rw [hFs]
      have hev : (fun v : ℝ => Phi F δ (s, v, 0)) =ᶠ[𝓝 y] fun _ => (0:ℝ) :=
        Filter.Eventually.of_forall fun v => Phi_zero F δ (s, v, 0) hFs
      exact (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq hev
    · have hev : (fun q : ℝ => Phi F δ (s, y, q)) =ᶠ[𝓝 0] fun _ => (0:ℝ) :=
        Filter.Eventually.of_forall fun q => Phi_zero F δ (s, y, q) hFs
      exact (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hev
  · subst h
    have hP : EE ^ ⌊(s - δ) / T⌋ ≠ 0 := zpow_ne_zero _ EE_pos.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · show F s * (EE ^ ⌊(s - δ) / T⌋)⁻¹ *
        th (EE ^ ⌊(s - δ) / T⌋ * 0) ((EE ^ ⌊(s - δ) / T⌋)⁻¹ * 0) = 0
      simp only [mul_zero, th_zero]
    · have hev : (fun r : ℝ => Phi F δ (r, (0:ℝ), (0:ℝ))) =ᶠ[𝓝 s] fun _ => (0:ℝ) := by
        apply Filter.Eventually.of_forall
        intro r
        show F r * (EE ^ ⌊(r - δ) / T⌋)⁻¹ *
          th (EE ^ ⌊(r - δ) / T⌋ * 0) ((EE ^ ⌊(r - δ) / T⌋)⁻¹ * 0) = 0
        simp only [mul_zero, th_zero]
      exact (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq hev
    · show HasDerivAt (fun v : ℝ => F s * (EE ^ ⌊(s - δ) / T⌋)⁻¹ *
          th (EE ^ ⌊(s - δ) / T⌋ * v) ((EE ^ ⌊(s - δ) / T⌋)⁻¹ * 0)) (F s) 0
      rw [mul_zero]
      have h1 := (th_deriv_y (EE ^ ⌊(s - δ) / T⌋)).const_mul (F s * (EE ^ ⌊(s - δ) / T⌋)⁻¹)
      refine h1.congr_deriv ?_
      rw [mul_assoc, inv_mul_cancel₀ hP, mul_one]
    · show HasDerivAt (fun q : ℝ => F s * (EE ^ ⌊(s - δ) / T⌋)⁻¹ *
          th (EE ^ ⌊(s - δ) / T⌋ * 0) ((EE ^ ⌊(s - δ) / T⌋)⁻¹ * q)) 0 0
      rw [mul_zero]
      have h1 := (th_deriv_q ((EE ^ ⌊(s - δ) / T⌋)⁻¹)).const_mul (F s * (EE ^ ⌊(s - δ) / T⌋)⁻¹)
      refine h1.congr_deriv ?_
      rw [mul_zero]

noncomputable def F1 (s : ℝ) : ℝ := -(3 / 2) * exp s * r1 s * exp (3 * S1 s)
noncomputable def F2 (s : ℝ) : ℝ := -(3 / 2) * exp s * r2 s * exp (3 * S2 s)

lemma F1_contDiff : ContDiff ℝ ∞ F1 := by
  show ContDiff ℝ ∞ (fun s : ℝ => -(3 / 2) * exp s * r1 s * exp (3 * S1 s))
  exact ((contDiff_const.mul Real.contDiff_exp).mul r1_contDiff).mul
    (Real.contDiff_exp.comp (contDiff_const.mul S1_contDiff))

lemma F2_contDiff : ContDiff ℝ ∞ F2 := by
  show ContDiff ℝ ∞ (fun s : ℝ => -(3 / 2) * exp s * r2 s * exp (3 * S2 s))
  exact ((contDiff_const.mul Real.contDiff_exp).mul r2_contDiff).mul
    (Real.contDiff_exp.comp (contDiff_const.mul S2_contDiff))

lemma F1_shift (s : ℝ) : F1 (s + T) = EE * F1 s := by
  unfold F1 EE
  rw [r1_periodic, S1_add]
  have e1 : exp (s + T) = exp s * exp T := Real.exp_add s T
  have e2 : exp (3 * (S1 s + T)) = exp (3 * S1 s) * exp (3 * T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e3 : exp (4 * T) = exp T * exp (3 * T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e1, e2, e3]
  ring

lemma F2_shift (s : ℝ) : F2 (s + T) = EE * F2 s := by
  unfold F2 EE
  rw [r2_periodic, S2_add]
  have e1 : exp (s + T) = exp s * exp T := Real.exp_add s T
  have e2 : exp (3 * (S2 s + T)) = exp (3 * S2 s) * exp (3 * T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e3 : exp (4 * T) = exp T * exp (3 * T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e1, e2, e3]
  ring

lemma F1_zero (s : ℝ) (h : -1 / 2 ≤ cos (om * (s - 0))) : F1 s = 0 := by
  rw [sub_zero] at h
  have h' : -1 / 2 ≤ cs s := h
  unfold F1
  rw [r1_zero_of h']
  ring

lemma F2_zero (s : ℝ) (h : -1 / 2 ≤ cos (om * (s - T / 2))) : F2 s = 0 := by
  have e : om * (s - T / 2) = om * s - π := by linear_combination (-1 / 2 : ℝ) * om_T
  rw [e, Real.cos_sub_pi] at h
  have h' : cs s ≤ 1 / 2 := by
    show cos (om * s) ≤ 1 / 2
    linarith
  unfold F2
  rw [r2_zero_of h']
  ring

-- The escaping orbit

noncomputable def sc (t : ℝ) : ℝ := -log (1 - t)
noncomputable def zc (t : ℝ) : ℝ := (1 - t)⁻¹

lemma zc_eq {t : ℝ} (ht : t < 1) : zc t = exp (sc t) := by
  have h : (0:ℝ) < 1 - t := by linarith
  unfold zc sc
  rw [Real.exp_neg, Real.exp_log h]

lemma sc_hasDerivAt {t : ℝ} (ht : t < 1) : HasDerivAt sc (exp (sc t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := (hasDerivAt_id' t).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => log (1 - t)) (-1 / (1 - t)) t :=
    h1.log (sub_pos.mpr ht).ne'
  have h3 : HasDerivAt sc (-(-1 / (1 - t))) t := h2.neg
  refine h3.congr_deriv ?_
  rw [← zc_eq ht]
  unfold zc
  rw [neg_div, neg_neg, one_div]

lemma zc_hasDerivAt {t : ℝ} (ht : t < 1) : HasDerivAt zc (exp (sc t) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := (hasDerivAt_id' t).const_sub 1
  have h2 : HasDerivAt zc (-(-1) / (1 - t) ^ 2) t := h1.inv (sub_pos.mpr ht).ne'
  refine h2.congr_deriv ?_
  rw [← zc_eq ht]
  unfold zc
  rw [neg_neg, one_div, inv_pow]

lemma zc_tendsto : Tendsto zc (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun t ht => Set.mem_Ioi.mpr (sub_pos.mpr ht))
  show Tendsto (fun t : ℝ => (1 - t)⁻¹) (𝓝[<] 1) atTop
  exact tendsto_inv_nhdsGT_zero.comp h1

noncomputable def p1c (t : ℝ) : ℝ := -exp (3 * S1 (sc t)) / 2
noncomputable def p2c (t : ℝ) : ℝ := -exp (3 * S2 (sc t)) / 2
noncomputable def y1c (t : ℝ) : ℝ := y1f (sc t)
noncomputable def y2c (t : ℝ) : ℝ := y2f (sc t)
noncomputable def x1c (t : ℝ) : ℝ := -zc t / 2
noncomputable def Xi (u : ℝ) : ℝ :=
  exp (-u) * (exp (-u) * (-fb u * (-exp (3 * S1 u) / 2) + fa u * (-exp (3 * S2 u) / 2)))
noncomputable def Qf (σ : ℝ) : ℝ := ∫ u in (0:ℝ)..σ, Xi u
noncomputable def x2c (t : ℝ) : ℝ := Qf (sc t)
noncomputable def f1c (t : ℝ) : ℝ := F1 (sc t)
noncomputable def f2c (t : ℝ) : ℝ := F2 (sc t)

lemma k1 (x : ℝ) : exp (-x) * exp (3 * x) = exp x ^ 2 := by
  rw [← Real.exp_add, sq, ← Real.exp_add]
  congr 1
  ring

lemma k2 (x : ℝ) : exp (-x) * exp x = 1 := by
  have h : -x + x = 0 := by ring
  rw [← Real.exp_add, h, Real.exp_zero]

lemma k3 (x : ℝ) : exp (-2 * x) * exp x = exp (-x) := by
  rw [← Real.exp_add]
  congr 1
  ring

lemma energy_id (r : ℝ) :
    exp (-r) * (fa r * (-exp (3 * S1 r) / 2) + fb r * (-exp (3 * S2 r) / 2))
      = -(exp r ^ 2) / 2 := by
  linear_combination (-(exp (-r)) / 2) * fa_fb_ident r - (1 / 2 : ℝ) * k1 r

lemma esc1 {t : ℝ} (ht : t < 1) :
    zc t ^ 2 / 2 + exp (-sc t) * (fa (sc t) * p1c t + fb (sc t) * p2c t) = 0 := by
  rw [zc_eq ht]
  unfold p1c p2c
  linear_combination energy_id (sc t)

lemma esc3 {t : ℝ} (ht : t < 1) :
    HasDerivAt zc (-deriv (fun u => exp (-u) * (fa u * p1c t + fb u * p2c t)) (sc t)) t := by
  have h0 : HasDerivAt (fun u : ℝ => exp (-u)) (exp (-sc t) * (-1)) (sc t) :=
    (hasDerivAt_id' (sc t)).neg.exp
  have hD : HasDerivAt (fun u => exp (-u) * (fa u * p1c t + fb u * p2c t))
      (exp (-sc t) * (-1) * (fa (sc t) * p1c t + fb (sc t) * p2c t)
        + exp (-sc t) * ((exp (3 * (sc t - S1 (sc t))) * (3 * (1 - r1 (sc t))) * uu (sc t)
            + exp (3 * (sc t - S1 (sc t))) * (hd (sc t) + hd2 (sc t))) * p1c t
          + (exp (3 * (sc t - S2 (sc t))) * (3 * (1 - r2 (sc t))) * (1 - uu (sc t))
            + exp (3 * (sc t - S2 (sc t))) * (-(hd (sc t) + hd2 (sc t)))) * p2c t)) (sc t) :=
    h0.mul (((fa_hasDerivAt (sc t)).mul_const (p1c t)).add
      ((fb_hasDerivAt (sc t)).mul_const (p2c t)))
  rw [hD.deriv]
  refine (zc_hasDerivAt ht).congr_deriv ?_
  have R1 := exp_split (sc t) (S1 (sc t))
  have R2 := exp_split (sc t) (S2 (sc t))
  have R3 := k1 (sc t)
  have Z1 : r1 (sc t) * uu (sc t) = 0 := by
    unfold uu
    rw [mul_add, (zone1 (sc t)).1, (zone1 (sc t)).2, add_zero]
  have Z2 : r2 (sc t) * (1 - uu (sc t)) = 0 := by
    unfold uu
    linear_combination (zone2 (sc t)).1 - (zone2 (sc t)).2
  unfold fa fb p1c p2c
  linear_combination
    (exp (-sc t) / 2 * (-2 * uu (sc t) + 3 * r1 (sc t) * uu (sc t) - (hd (sc t) + hd2 (sc t)))) * R1
    + (exp (-sc t) / 2 * (-2 * (1 - uu (sc t)) + 3 * r2 (sc t) * (1 - uu (sc t))
        + (hd (sc t) + hd2 (sc t)))) * R2
    - R3 + (3 / 2 * exp (-sc t) * exp (3 * sc t)) * Z1
    + (3 / 2 * exp (-sc t) * exp (3 * sc t)) * Z2

lemma esc4 {t : ℝ} (ht : t < 1) :
    HasDerivAt x1c (exp (-sc t) * (fa (sc t) * p1c t + fb (sc t) * p2c t)) t := by
  have h : HasDerivAt x1c (-(exp (sc t) ^ 2) / 2) t := (zc_hasDerivAt ht).neg.div_const 2
  refine h.congr_deriv ?_
  unfold p1c p2c
  exact (energy_id (sc t)).symm

lemma Xi_continuous : Continuous Xi := by
  have e : Continuous (fun u : ℝ => exp (-u)) := Real.continuous_exp.comp continuous_neg
  have E1 : Continuous (fun u : ℝ => -exp (3 * S1 u) / 2) :=
    ((Real.continuous_exp.comp (continuous_const.mul S1_contDiff.continuous)).neg).div_const 2
  have E2 : Continuous (fun u : ℝ => -exp (3 * S2 u) / 2) :=
    ((Real.continuous_exp.comp (continuous_const.mul S2_contDiff.continuous)).neg).div_const 2
  show Continuous (fun u : ℝ =>
    exp (-u) * (exp (-u) * (-fb u * (-exp (3 * S1 u) / 2) + fa u * (-exp (3 * S2 u) / 2))))
  exact e.mul (e.mul ((fb_contDiff.continuous.neg.mul E1).add (fa_contDiff.continuous.mul E2)))

lemma Qf_hasDerivAt (σ : ℝ) : HasDerivAt Qf (Xi σ) σ :=
  (Xi_continuous.integral_hasStrictDerivAt 0 σ).hasDerivAt

lemma esc5 {t : ℝ} (ht : t < 1) :
    HasDerivAt x2c (exp (-sc t) * (-fb (sc t) * p1c t + fa (sc t) * p2c t)) t := by
  have h : HasDerivAt x2c (Xi (sc t) * exp (sc t)) t :=
    HasDerivAt.comp (x := t) (Qf_hasDerivAt (sc t)) (sc_hasDerivAt ht)
  refine h.congr_deriv ?_
  unfold Xi p1c p2c
  linear_combination (exp (-sc t) * (-fb (sc t) * (-exp (3 * S1 (sc t)) / 2)
    + fa (sc t) * (-exp (3 * S2 (sc t)) / 2))) * k2 (sc t)

lemma esc6 {t : ℝ} (ht : t < 1) : HasDerivAt y1c (exp (-sc t) * fa (sc t)) t := by
  have h : HasDerivAt y1c (exp (-2 * sc t) * fa (sc t) * exp (sc t)) t :=
    HasDerivAt.comp (x := t) (y1f_hasDerivAt (sc t)) (sc_hasDerivAt ht)
  refine h.congr_deriv ?_
  linear_combination (fa (sc t)) * k3 (sc t)

lemma esc7 {t : ℝ} (ht : t < 1) : HasDerivAt y2c (exp (-sc t) * fb (sc t)) t := by
  have h : HasDerivAt y2c (exp (-2 * sc t) * fb (sc t) * exp (sc t)) t :=
    HasDerivAt.comp (x := t) (y2f_hasDerivAt (sc t)) (sc_hasDerivAt ht)
  refine h.congr_deriv ?_
  linear_combination (fb (sc t)) * k3 (sc t)

lemma esc_p1 {t : ℝ} (ht : t < 1) : HasDerivAt p1c (f1c t) t := by
  have h1 : HasDerivAt (fun σ : ℝ => -exp (3 * S1 σ) / 2)
      (-(exp (3 * S1 (sc t)) * (3 * r1 (sc t))) / 2) (sc t) :=
    (((S1_hasDerivAt (sc t)).const_mul 3).exp.neg).div_const 2
  have h : HasDerivAt p1c (-(exp (3 * S1 (sc t)) * (3 * r1 (sc t))) / 2 * exp (sc t)) t :=
    HasDerivAt.comp (x := t) h1 (sc_hasDerivAt ht)
  refine h.congr_deriv ?_
  unfold f1c F1
  ring

lemma esc_p2 {t : ℝ} (ht : t < 1) : HasDerivAt p2c (f2c t) t := by
  have h1 : HasDerivAt (fun σ : ℝ => -exp (3 * S2 σ) / 2)
      (-(exp (3 * S2 (sc t)) * (3 * r2 (sc t))) / 2) (sc t) :=
    (((S2_hasDerivAt (sc t)).const_mul 3).exp.neg).div_const 2
  have h : HasDerivAt p2c (-(exp (3 * S2 (sc t)) * (3 * r2 (sc t))) / 2 * exp (sc t)) t :=
    HasDerivAt.comp (x := t) h1 (sc_hasDerivAt ht)
  refine h.congr_deriv ?_
  unfold f2c F2
  ring

lemma esc_force1 (t : ℝ) : Force (Phi F1 0) (sc t) (y1c t) (f1c t) := by
  refine Phi_force F1 0 F1_zero (sc t) (y1c t) ?_
  by_cases h : -1 / 2 < cs (sc t)
  · left
    rw [sub_zero]
    exact h
  · right
    have h := not_lt.mp h
    have h1 : hh (sc t) = 0 := hh_zero_of (by linarith)
    show hh (sc t) * exp (sc t - 3 * S1 (sc t)) = 0
    rw [h1, zero_mul]

lemma esc_force2 (t : ℝ) : Force (Phi F2 (T / 2)) (sc t) (y2c t) (f2c t) := by
  refine Phi_force F2 (T / 2) F2_zero (sc t) (y2c t) ?_
  have e : om * (sc t - T / 2) = om * sc t - π := by linear_combination (-1 / 2 : ℝ) * om_T
  by_cases h : cs (sc t) < 1 / 2
  · left
    rw [e, Real.cos_sub_pi]
    have h' : cos (om * sc t) < 1 / 2 := h
    linarith
  · right
    have h := not_lt.mp h
    have h1 : hh (sc t) = 1 := hh_one_of (by linarith)
    show (1 - hh (sc t)) * exp (sc t - 3 * S2 (sc t)) = 0
    rw [h1, sub_self, zero_mul]

lemma orbit_escapes : Escapes fa fb (Phi F1 0) (Phi F2 (T / 2)) := by
  refine ⟨sc, zc, x1c, x2c, y1c, y2c, p1c, p2c, f1c, f2c, zc_tendsto, ?_⟩
  intro t ht
  exact ⟨esc1 ht, (sc_hasDerivAt ht).congr_deriv (zc_eq ht).symm, esc3 ht, esc4 ht, esc5 ht,
    esc6 ht, esc7 ht, esc_force1 t, esc_force2 t, esc_p1 ht, esc_p2 ht⟩

theorem final_thm : ∃ (a b : Curve) (φ ψ : Phase),
    Regular a b ∧ Complete a b ∧ Descends φ ∧ Descends ψ ∧ Escapes a b φ ψ :=
  ⟨fa, fb, Phi F1 0, Phi F2 (T / 2), fa_fb_regular, fa_fb_complete,
    Phi_descends F1 0 F1_contDiff F1_shift F1_zero,
    Phi_descends F2 (T / 2) F2_contDiff F2_shift F2_zero, orbit_escapes⟩

end OMA.S_mo_323363.Sol

theorem OMA.solution : type_of% @OMA.S_mo_323363.main := OMA.S_mo_323363.Sol.final_thm
