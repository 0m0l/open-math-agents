import OMAStatements.S_mo_47078
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Set MeasureTheory Filter Topology OMA.S_mo_47078

namespace MO47078Proof

private lemma w_pde {v w a : Jet} {T A B C W : ℝ} (h : ClassicalDiffusion v w a T A B C W)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    w.dt t x = a.value t x * w.dxx t x + 2 * a.dx t x * w.dx t x + a.dxx t x * w.value t x := by
  have hdt_eq : v.dt t = fun y => a.value t y * w.value t y := by
    ext y
    rw [h.forward t ht y, h.curvature t y]
  have h_first : ∀ y, HasDerivAt (v.dt t) (a.dx t y * w.value t y + a.value t y * w.dx t y) y := by
    intro y
    rw [hdt_eq]
    exact (a.spaceDeriv t y).mul (w.spaceDeriv t y)
  have h_deriv_eq : deriv (v.dt t) = fun y => a.dx t y * w.value t y + a.value t y * w.dx t y := by
    ext y
    exact (h_first y).deriv
  have h_second : HasDerivAt (deriv (v.dt t))
      ((a.dxx t x * w.value t x + a.dx t x * w.dx t x) +
        (a.dx t x * w.dx t x + a.value t x * w.dxx t x)) x := by
    rw [h_deriv_eq]
    exact ((a.spaceDeriv2 t x).mul (w.spaceDeriv t x)).add ((a.spaceDeriv t x).mul (w.spaceDeriv2 t x))
  rw [h.mixed t ht x, h_second.deriv]
  ring

private lemma deriv_eq_zero_of_isLocalMin_of_twice {f f' f'' : ℝ → ℝ} {x₀ : ℝ}
    (hmin : IsLocalMin f x₀) (hf' : ∀ x, HasDerivAt f (f' x) x)
    (hf'' : HasDerivAt f' (f'' x₀) x₀) :
    0 ≤ f'' x₀ := by
  by_contra! hneg
  have hdf : deriv f = f' := by
    ext y
    exact (hf' y).deriv
  have hdd : deriv (deriv f) x₀ < 0 := by
    rwa [hdf, hf''.deriv]
  have hdx0 : deriv f x₀ = 0 := by
    rw [hdf]
    exact hmin.hasDerivAt_eq_zero (hf' x₀)
  have hc : ContinuousAt f x₀ := (hf' x₀).continuousAt
  have hmax : IsLocalMax f x₀ := isLocalMax_of_deriv_deriv_neg hdd hdx0 hc
  have hev : f =ᶠ[𝓝 x₀] fun _ => f x₀ := by
    filter_upwards [hmin, hmax] with y hy1 hy2
    exact le_antisymm hy2 hy1
  have hderiv_ev : deriv f =ᶠ[𝓝 x₀] fun _ => 0 := by
    rcases eventually_nhds_iff.mp hev with ⟨U, hU, hUopen, hxU⟩
    refine eventually_nhds_iff.mpr ⟨U, ?_, hUopen, hxU⟩
    intro y hy
    have hcy : f =ᶠ[𝓝 y] fun _ => f x₀ :=
      eventually_nhds_iff.mpr ⟨U, hU, hUopen, hy⟩
    rw [hcy.deriv_eq, deriv_const']
  have hdd0 : deriv (deriv f) x₀ = 0 := by
    rw [hderiv_ev.deriv_eq, deriv_const']
  linarith

private lemma w_nonneg {v w a : Jet} {T A B C W : ℝ} (h : ClassicalDiffusion v w a T A B C W)
    {t₁ x₁ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) :
    0 ≤ w.value t₁ x₁ := by
  let mu : ℝ := C + 1
  let lam : ℝ := 2 * A + B + 1
  have hmu_pos : 0 < mu := by linarith [h.nonnegC]
  have hlam_pos : 0 < lam := by linarith [h.nonnegA, h.nonnegB]
  have h_eps_nonneg : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      0 ≤ Real.exp (-mu * t) * w.value t x + ε * Real.exp (lam * t) * (1 + x ^ 2) := by
    intro ε hε t₂ ht₂ x₂
    by_contra! hneg
    let z : ℝ → ℝ → ℝ := fun t x =>
      Real.exp (-mu * t) * w.value t x + ε * Real.exp (lam * t) * (1 + x ^ 2)
    let R : ℝ := max (|x₂| + 1) (W / ε + 1)
    have hR1 : |x₂| < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hR2 : W / ε + 1 ≤ R := le_max_right _ _
    have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg x₂) hR1
    have hR_ge1 : 1 ≤ R := by
      have : 0 ≤ W / ε := div_nonneg h.nonnegW hε.le
      linarith
    have h_edge : ∀ t ∈ Icc 0 T, ∀ x : ℝ, R ≤ |x| → 0 < z t x := by
      intro t ht x hx
      have h_exp_neg : Real.exp (-mu * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [ht.1]
      have h_exp_pos : 0 < Real.exp (-mu * t) := Real.exp_pos _
      have h_w_bound : -W ≤ Real.exp (-mu * t) * w.value t x := by
        have hw := h.curvatureBound t ht x
        rcases le_total 0 (w.value t x) with hwp | hwn
        · have : 0 ≤ Real.exp (-mu * t) * w.value t x := mul_nonneg h_exp_pos.le hwp
          linarith [h.nonnegW]
        · nlinarith
      have h_lam_ge1 : 1 ≤ Real.exp (lam * t) := by
        rw [Real.one_le_exp_iff]
        nlinarith [ht.1]
      have hx2_gt : W / ε < 1 + x ^ 2 := by
        have hx_ge_R : R ^ 2 ≤ x ^ 2 := by
          rw [← sq_abs x]
          exact pow_le_pow_left₀ hR_pos.le hx 2
        have hR_sq : R ≤ R ^ 2 := by nlinarith
        linarith
      have h_term2 : W < ε * Real.exp (lam * t) * (1 + x ^ 2) := by
        have h1 : W < ε * (1 + x ^ 2) := (div_lt_iff₀' hε).mp hx2_gt
        have h2 : ε * (1 + x ^ 2) ≤ ε * Real.exp (lam * t) * (1 + x ^ 2) := by
          calc
            ε * (1 + x ^ 2) = ε * 1 * (1 + x ^ 2) := by ring
            _ ≤ ε * Real.exp (lam * t) * (1 + x ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_lam_ge1 hε.le) (by positivity)
        linarith
      dsimp [z]
      linarith
    let K : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc (-R) R
    have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hK_ne : K.Nonempty := ⟨(t₂, x₂), ht₂, abs_le.mp hR1.le⟩
    have hz_cont : Continuous (Function.uncurry z) := by
      have hc : Continuous (fun p : ℝ × ℝ =>
          Real.exp (-mu * p.1) * Function.uncurry w.value p +
            ε * Real.exp (lam * p.1) * (1 + p.2 ^ 2)) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul w.continuous).add
          ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
            (continuous_const.add (continuous_snd.pow 2)))
      exact hc
    obtain ⟨⟨t₀, x₀⟩, hmem, hmin⟩ := hK_cpt.exists_isMinOn hK_ne hz_cont.continuousOn
    have hmem₂ : (t₂, x₂) ∈ K := ⟨ht₂, abs_le.mp hR1.le⟩
    have hz0_lt : z t₀ x₀ < 0 := lt_of_le_of_lt (hmin hmem₂) hneg
    have ht₀_icc : t₀ ∈ Icc 0 T := hmem.1
    have hx₀_icc : x₀ ∈ Icc (-R) R := hmem.2
    have ht₀_ne0 : t₀ ≠ 0 := by
      intro ht0
      subst ht0
      have hw0 : 0 ≤ w.value 0 x₀ := by
        rw [h.curvature 0 x₀]
        exact h.initialCurvature x₀
      have hpos : 0 < z 0 x₀ := by
        dsimp [z]
        simp only [mul_zero, Real.exp_zero, one_mul]
        nlinarith [sq_nonneg x₀]
      linarith
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_icc.1 (Ne.symm ht₀_ne0)
    have hx₀_abs_lt : |x₀| < R := by
      by_contra! hge
      have hpos := h_edge t₀ ht₀_icc x₀ hge
      linarith
    have hx₀_ioo : x₀ ∈ Ioo (-R) R := abs_lt.mp hx₀_abs_lt
    have hmin_x : IsLocalMin (z t₀) x₀ := by
      refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx₀_ioo) ?_
      intro x hx
      have hkx : (t₀, x) ∈ K := ⟨ht₀_icc, Ioo_subset_Icc_self hx⟩
      exact hmin hkx
    let zx : ℝ := Real.exp (-mu * t₀) * w.dx t₀ x₀ + ε * Real.exp (lam * t₀) * (2 * x₀)
    let zxx : ℝ := Real.exp (-mu * t₀) * w.dxx t₀ x₀ + ε * Real.exp (lam * t₀) * 2
    have hzx_deriv : ∀ x, HasDerivAt (z t₀)
        (Real.exp (-mu * t₀) * w.dx t₀ x + ε * Real.exp (lam * t₀) * (2 * x)) x := by
      intro x
      have h1 : HasDerivAt (fun y => Real.exp (-mu * t₀) * w.value t₀ y)
          (Real.exp (-mu * t₀) * w.dx t₀ x) x :=
        (w.spaceDeriv t₀ x).const_mul (Real.exp (-mu * t₀))
      have hsq : (fun y : ℝ => ε * Real.exp (lam * t₀) * (1 + y ^ 2)) =
          fun y => ε * Real.exp (lam * t₀) * (1 + y * y) := by
        ext y
        ring
      have h2 : HasDerivAt (fun y => ε * Real.exp (lam * t₀) * (1 + y * y))
          (ε * Real.exp (lam * t₀) * (0 + (1 * x + x * 1))) x :=
        ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).mul (hasDerivAt_id x))).const_mul _
      have h2' : HasDerivAt (fun y => ε * Real.exp (lam * t₀) * (1 + y ^ 2))
          (ε * Real.exp (lam * t₀) * (2 * x)) x := by
        rw [hsq]
        convert h2 using 1
        ring
      exact h1.add h2'
    have hzxx_deriv : HasDerivAt
        (fun x => Real.exp (-mu * t₀) * w.dx t₀ x + ε * Real.exp (lam * t₀) * (2 * x))
        zxx x₀ := by
      have h1 : HasDerivAt (fun y => Real.exp (-mu * t₀) * w.dx t₀ y)
          (Real.exp (-mu * t₀) * w.dxx t₀ x₀) x₀ :=
        (w.spaceDeriv2 t₀ x₀).const_mul (Real.exp (-mu * t₀))
      have h2 : HasDerivAt (fun y => ε * Real.exp (lam * t₀) * (2 * y))
          (ε * Real.exp (lam * t₀) * 2) x₀ := by
        simpa [mul_assoc] using ((hasDerivAt_id x₀).const_mul (2 : ℝ)).const_mul (ε * Real.exp (lam * t₀))
      exact h1.add h2
    have hzx_zero : zx = 0 := hmin_x.hasDerivAt_eq_zero (hzx_deriv x₀)
    have hzxx_nonneg : 0 ≤ zxx :=
      deriv_eq_zero_of_isLocalMin_of_twice (f'' := fun _ => zxx) hmin_x hzx_deriv hzxx_deriv
    let zt : ℝ := Real.exp (-mu * t₀) * (w.dt t₀ x₀ - mu * w.value t₀ x₀) +
      ε * lam * Real.exp (lam * t₀) * (1 + x₀ ^ 2)
    have hzt_deriv : HasDerivAt (fun s => z s x₀) zt t₀ := by
      have he1 : HasDerivAt (fun s => Real.exp (-mu * s)) (-mu * Real.exp (-mu * t₀)) t₀ := by
        have hlin : HasDerivAt (fun s => -mu * s) (-mu) t₀ := by
          simpa using (hasDerivAt_id t₀).const_mul (-mu)
        convert hlin.exp using 1
        ring
      have hterm1 : HasDerivAt (fun s => Real.exp (-mu * s) * w.value s x₀)
          ((-mu * Real.exp (-mu * t₀)) * w.value t₀ x₀ + Real.exp (-mu * t₀) * w.dt t₀ x₀) t₀ :=
        he1.mul (w.timeDeriv t₀ x₀)
      have he2 : HasDerivAt (fun s => Real.exp (lam * s)) (lam * Real.exp (lam * t₀)) t₀ := by
        have hlin : HasDerivAt (fun s => lam * s) lam t₀ := by
          simpa using (hasDerivAt_id t₀).const_mul lam
        convert hlin.exp using 1
        ring
      have hterm2 : HasDerivAt (fun s => ε * Real.exp (lam * s) * (1 + x₀ ^ 2))
          ((ε * (lam * Real.exp (lam * t₀))) * (1 + x₀ ^ 2)) t₀ :=
        (he2.const_mul ε).mul_const (1 + x₀ ^ 2)
      have hterm12 : HasDerivAt (fun s => z s x₀)
          ((-mu * Real.exp (-mu * t₀)) * w.value t₀ x₀ + Real.exp (-mu * t₀) * w.dt t₀ x₀ +
            (ε * (lam * Real.exp (lam * t₀))) * (1 + x₀ ^ 2)) t₀ :=
        hterm1.add hterm2
      exact hterm12.congr_deriv (by dsimp [zt]; ring)
    have hzt_nonpos : zt ≤ 0 := by
      have h_tend := (hasDerivAt_iff_tendsto_slope.mp hzt_deriv).mono_left (nhdsLT_le_nhdsNE t₀)
      refine le_of_tendsto h_tend ?_
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs
      have hs_icc : s ∈ Icc 0 T := ⟨hs.1.le, le_trans hs.2.le ht₀_icc.2⟩
      have hks : (s, x₀) ∈ K := ⟨hs_icc, hx₀_icc⟩
      have hmin_s : z t₀ x₀ ≤ z s x₀ := hmin hks
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hmin_s) (sub_nonpos.mpr hs.2.le)
    have hpde := w_pde h ht₀_icc x₀
    have h_alg :
        zt - a.value t₀ x₀ * zxx - 2 * a.dx t₀ x₀ * zx - (a.dxx t₀ x₀ - mu) * z t₀ x₀ =
          ε * Real.exp (lam * t₀) *
            (lam * (1 + x₀ ^ 2) - 2 * a.value t₀ x₀ - 2 * a.dx t₀ x₀ * (2 * x₀) -
              (a.dxx t₀ x₀ - mu) * (1 + x₀ ^ 2)) := by
      dsimp [zt, zxx, zx, z]
      rw [hpde]
      ring
    have ha_le : a.value t₀ x₀ ≤ A := (h.diffusionBound t₀ x₀).2
    have ha_ge : 0 ≤ a.value t₀ x₀ := (h.diffusionBound t₀ x₀).1
    have hdx_bound : 2 * a.dx t₀ x₀ * (2 * x₀) ≤ B * (1 + x₀ ^ 2) := by
      have h1 : |2 * a.dx t₀ x₀| ≤ B := h.firstBound t₀ x₀
      have h2 : 2 * a.dx t₀ x₀ * (2 * x₀) ≤ |2 * a.dx t₀ x₀| * (2 * |x₀|) := by
        have hle := le_abs_self (2 * a.dx t₀ x₀ * (2 * x₀))
        rw [abs_mul (2 * a.dx t₀ x₀), abs_mul 2 x₀, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
        exact hle
      have h3 : 2 * |x₀| ≤ 1 + x₀ ^ 2 := by
        have : 0 ≤ (|x₀| - 1) ^ 2 := sq_nonneg _
        nlinarith [sq_abs x₀]
      have h4 : |2 * a.dx t₀ x₀| * (2 * |x₀|) ≤ B * (1 + x₀ ^ 2) :=
        mul_le_mul h1 h3 (by positivity) h.nonnegB
      linarith
    have hdxx_le : a.dxx t₀ x₀ - mu ≤ -1 := by
      dsimp [mu]
      linarith [h.secondBound t₀ x₀]
    have h_rhs_pos :
        0 < ε * Real.exp (lam * t₀) *
          (lam * (1 + x₀ ^ 2) - 2 * a.value t₀ x₀ - 2 * a.dx t₀ x₀ * (2 * x₀) -
            (a.dxx t₀ x₀ - mu) * (1 + x₀ ^ 2)) := by
      have h_brack : 0 < lam * (1 + x₀ ^ 2) - 2 * a.value t₀ x₀ - 2 * a.dx t₀ x₀ * (2 * x₀) -
          (a.dxx t₀ x₀ - mu) * (1 + x₀ ^ 2) := by
        have h_term_dxx : 1 + x₀ ^ 2 ≤ -(a.dxx t₀ x₀ - mu) * (1 + x₀ ^ 2) := by
          nlinarith [sq_nonneg x₀]
        have h_term_a : 2 * a.value t₀ x₀ ≤ 2 * A * (1 + x₀ ^ 2) := by
          nlinarith [sq_nonneg x₀]
        dsimp [lam] at *
        nlinarith [sq_nonneg x₀]
      exact mul_pos (mul_pos hε (Real.exp_pos _)) h_brack
    have h_lhs_neg :
        zt - a.value t₀ x₀ * zxx - 2 * a.dx t₀ x₀ * zx - (a.dxx t₀ x₀ - mu) * z t₀ x₀ < 0 := by
      rw [hzx_zero]
      have h1 : 0 ≤ a.value t₀ x₀ * zxx := mul_nonneg ha_ge hzxx_nonneg
      have h2 : 0 < (a.dxx t₀ x₀ - mu) * z t₀ x₀ := mul_pos_of_neg_of_neg (by linarith) hz0_lt
      linarith
    linarith
  by_contra! hw_neg
  let denom : ℝ := Real.exp (lam * t₁) * (1 + x₁ ^ 2)
  have hdenom_pos : 0 < denom := mul_pos (Real.exp_pos _) (by positivity)
  let ε : ℝ := -(Real.exp (-mu * t₁) * w.value t₁ x₁) / (2 * denom)
  have hε_pos : 0 < ε := by
    have hnum_neg : Real.exp (-mu * t₁) * w.value t₁ x₁ < 0 :=
      mul_neg_of_pos_of_neg (Real.exp_pos (-mu * t₁)) hw_neg
    exact div_pos (by linarith) (by positivity)
  have h_res := h_eps_nonneg ε hε_pos t₁ ht₁ x₁
  have h_calc : Real.exp (-mu * t₁) * w.value t₁ x₁ + ε * Real.exp (lam * t₁) * (1 + x₁ ^ 2) =
      (Real.exp (-mu * t₁) * w.value t₁ x₁) / 2 := by
    dsimp [ε, denom]
    field_simp [hdenom_pos.ne']
    ring
  rw [h_calc] at h_res
  have h_neg2 : Real.exp (-mu * t₁) * w.value t₁ x₁ < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos _) hw_neg
  linarith

private lemma part1 {v w a : Jet} {T A B C W : ℝ} (h : ClassicalDiffusion v w a T A B C W)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∀ x, 0 ≤ v.dxx t x) ∧ ConvexOn ℝ univ (v.value t) := by
  have hdxx : ∀ x, 0 ≤ v.dxx t x := by
    intro x
    rw [← h.curvature t x]
    exact w_nonneg h ht
  refine ⟨hdxx, ?_⟩
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := v.dx t) (f'' := v.dxx t) convex_univ ?_ ?_ ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun x => (v.spaceDeriv t x).continuousAt).continuousOn
  · intro x _
    exact (v.spaceDeriv t x).hasDerivWithinAt
  · intro x _
    exact (v.spaceDeriv2 t x).hasDerivWithinAt
  · intro x _
    exact hdxx x

end MO47078Proof

theorem OMA.solution : type_of% @OMA.S_mo_47078.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v w a T A B C W h t ht
    exact MO47078Proof.part1 h ht
  · intro Ω U P _ μ _ v w a T A B C W x₀ h variance best position action score p₀
      hbest hle hact hscore
    have hc1 : ∀ t ∈ Icc 0 T, ∀ x, IsGreatest (range fun u => variance u t x * v.dxx t x) (v.dt t x) := by
      intro t ht x
      have hdxx : 0 ≤ v.dxx t x := (MO47078Proof.part1 h ht).1 x
      refine ⟨⟨best t x, ?_⟩, ?_⟩
      · rw [h.forward t ht x, hbest t x]
      · rintro _ ⟨u, rfl⟩
        rw [h.forward t ht x]
        exact mul_le_mul_of_nonneg_right (hle u t x) hdxx
    have hscore_p₀ : score p₀ = v.value T x₀ := by
      rw [hscore p₀]
      have hres0 : ∀ t ∈ Icc 0 T, ∀ ω,
          calendarResidual v T t (position p₀ t ω) (variance (action p₀ t ω) (T - t) (position p₀ t ω)) = 0 := by
        intro t ht ω
        have ht' : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        dsimp [calendarResidual]
        rw [hact t ω, ← hbest (T - t) (position p₀ t ω), h.forward (T - t) ht' (position p₀ t ω)]
        ring
      have hint : ∫ t in Icc 0 T, ∫ ω,
          calendarResidual v T t (position p₀ t ω) (variance (action p₀ t ω) (T - t) (position p₀ t ω)) ∂μ = 0 := by
        rw [setIntegral_eq_zero_of_forall_eq_zero]
        intro t ht
        simp [hres0 t ht]
      rw [hint, add_zero]
    refine ⟨hc1, hscore_p₀, fun p => ?_⟩
    rw [hscore_p₀, hscore p]
    have h_inner_nonpos : ∀ t ∈ Icc 0 T, ∫ ω,
        calendarResidual v T t (position p t ω) (variance (action p t ω) (T - t) (position p t ω)) ∂μ ≤ 0 := by
      intro t ht
      refine integral_nonpos fun ω => ?_
      have ht' : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hdxx : 0 ≤ v.dxx (T - t) (position p t ω) := (MO47078Proof.part1 h ht').1 _
      dsimp [calendarResidual]
      rw [h.forward (T - t) ht' (position p t ω)]
      have hv := hle (action p t ω) (T - t) (position p t ω)
      nlinarith
    have h_outer_nonpos : ∫ t in Icc 0 T, ∫ ω,
        calendarResidual v T t (position p t ω) (variance (action p t ω) (T - t) (position p t ω)) ∂μ ≤ 0 := by
      refine setIntegral_nonpos measurableSet_Icc ?_
      intro t ht
      exact h_inner_nonpos t ht
    linarith
  · intro Ω _ μ _ Z t x u hZ hZ2 hE1 hE2
    have hpt : (fun ω => (x + exampleVol u * Z ω) ^ 2) =
        fun ω => (x ^ 2 + (2 * x * exampleVol u) * Z ω) + exampleVol u ^ 2 * Z ω ^ 2 := by
      ext ω
      ring
    have hi1 : Integrable (fun _ : Ω => x ^ 2) μ := integrable_const _
    have hi2 : Integrable (fun ω => (2 * x * exampleVol u) * Z ω) μ := hZ.const_mul _
    have hi3 : Integrable (fun ω => exampleVol u ^ 2 * Z ω ^ 2) μ := hZ2.const_mul _
    have hadd1 := integral_add (f := fun ω => x ^ 2 + (2 * x * exampleVol u) * Z ω)
      (g := fun ω => exampleVol u ^ 2 * Z ω ^ 2) (hi1.add hi2) hi3
    have hadd2 := integral_add (f := fun _ : Ω => x ^ 2)
      (g := fun ω => (2 * x * exampleVol u) * Z ω) hi1 hi2
    rw [hpt, hadd1, hadd2]
    rw [integral_const_mul, integral_const_mul, hE1, hE2, integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    dsimp [exampleValue]
    ring
  · intro t x ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      dsimp [exampleValue, exampleVol]
      have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      have h1 : (1 - u ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
      nlinarith
    · intro u hu
      dsimp [exampleValue, exampleVol]
      constructor
      · intro heq
        have hvol : (1 - u ^ 2) ^ 2 = 1 := by nlinarith [ht]
        have hu2_nonneg : 0 ≤ u ^ 2 := sq_nonneg u
        have hu2_le1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
        have hu2_zero : u ^ 2 = 0 := by nlinarith
        exact sq_eq_zero_iff.mp hu2_zero
      · intro hu0
        subst hu0
        ring
    · dsimp [exampleValue, exampleVol]
      ring
    · dsimp [exampleValue, exampleVol]
      ring
    · dsimp [exampleValue, exampleVol]
      ring
