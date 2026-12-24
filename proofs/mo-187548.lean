import OMAStatements.S_mo_187548
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Real.Pi.Bounds

namespace MO187548Proof

open MeasureTheory Set Filter Topology Real
open scoped ContDiff ENNReal Interval

noncomputable def laplacian (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  iteratedDeriv 2 (fun t : ℝ => f (z + (t : ℂ))) 0 +
    iteratedDeriv 2 (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0

lemma iteratedDeriv_two_eq_deriv_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

lemma iteratedDeriv_two_nonpos_of_isLocalMax {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hmax : IsLocalMax g 0) : iteratedDeriv 2 g 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have hd : deriv g 0 = 0 := hmax.deriv_eq_zero
  rw [iteratedDeriv_two_eq_deriv_deriv] at hlt
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos hlt hd
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hsign
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp hmax
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.eventually_nhds_iff.mp (hg.eventually (by simp))
  set δ := min (min r₁ r₂) r₃ / 2
  have hmin_pos : 0 < min (min r₁ r₂) r₃ := lt_min (lt_min hr₁_pos hr₂_pos) hr₃_pos
  have hδ : 0 < δ := half_pos hmin_pos
  have hδ_lt_min : δ < min (min r₁ r₂) r₃ := half_lt_self hmin_pos
  have hδ_lt1 : δ < r₁ := lt_of_lt_of_le hδ_lt_min (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ_lt2 : δ < r₂ := lt_of_lt_of_le hδ_lt_min (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδ_lt3 : δ < r₃ := lt_of_lt_of_le hδ_lt_min (min_le_right _ _)
  have hcd_ball : ContDiffOn ℝ 2 g (Metric.ball 0 r₃) := fun t ht =>
    (hr₃ ht).contDiffWithinAt
  have hIcc_sub : Icc (0 : ℝ) δ ⊆ Metric.ball (0 : ℝ) r₃ := fun t ht => by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg ht.1] using lt_of_le_of_lt ht.2 hδ_lt3
  have hcont : ContinuousOn g (Icc 0 δ) := (hcd_ball.continuousOn).mono hIcc_sub
  have hdiff : DifferentiableOn ℝ g (Ioo 0 δ) :=
    (hcd_ball.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans hIcc_sub)
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hδ hcont hdiff
  have hc1 : dist c 0 < r₁ := by
    simpa [Real.dist_eq, abs_of_pos hc.1] using lt_trans hc.2 hδ_lt1
  have hsc : SignType.sign (deriv g c) = SignType.sign (c - 0) := hr₁ hc1
  have hc_pos : SignType.sign (c - 0) = 1 := sign_pos (sub_pos.mpr hc.1)
  rw [hc_pos] at hsc
  have hdc_pos : 0 < deriv g c := sign_eq_one_iff.mp hsc
  have hδ_lt_r₂ : dist δ 0 < r₂ := by
    simpa [Real.dist_eq, abs_of_pos hδ] using hδ_lt2
  have hle : g δ ≤ g 0 := hr₂ hδ_lt_r₂
  have hnonpos : (g δ - g 0) / (δ - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
  linarith

lemma laplacian_nonpos_of_isLocalMax {f : ℂ → ℝ} {z₀ : ℂ}
    (hf : ContDiffAt ℝ 2 f z₀) (hmax : IsLocalMax f z₀) : laplacian f z₀ ≤ 0 := by
  have h1 : ContDiffAt ℝ 2 (fun t : ℝ => f (z₀ + (t : ℂ))) 0 := by
    refine ContDiffAt.comp (0 : ℝ) (by simpa using hf) ?_
    exact (contDiff_const.add Complex.ofRealCLM.contDiff).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun t : ℝ => f (z₀ + Complex.I * (t : ℂ))) 0 := by
    refine ContDiffAt.comp (0 : ℝ) (by simpa using hf) ?_
    exact (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffAt
  have hcont1 : Continuous (fun t : ℝ => z₀ + (t : ℂ)) := by fun_prop
  have hcont2 : Continuous (fun t : ℝ => z₀ + Complex.I * (t : ℂ)) := by fun_prop
  have hm1 : IsLocalMax (fun t : ℝ => f (z₀ + (t : ℂ))) 0 := by
    have ht1 : Tendsto (fun t : ℝ => z₀ + (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 z₀) := by
      simpa using hcont1.tendsto (0 : ℝ)
    exact Filter.Eventually.mono (ht1.eventually hmax) fun t ht => by simpa using ht
  have hm2 : IsLocalMax (fun t : ℝ => f (z₀ + Complex.I * (t : ℂ))) 0 := by
    have ht2 : Tendsto (fun t : ℝ => z₀ + Complex.I * (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 z₀) := by
      simpa using hcont2.tendsto (0 : ℝ)
    exact Filter.Eventually.mono (ht2.eventually hmax) fun t ht => by simpa using ht
  exact add_nonpos (iteratedDeriv_two_nonpos_of_isLocalMax h1 hm1)
    (iteratedDeriv_two_nonpos_of_isLocalMax h2 hm2)





lemma laplacian_sub {f g : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    laplacian (fun x => f x - g x) z = laplacian f z - laplacian g z := by
  have slice_sub (v : ℂ) :
      iteratedDeriv 2 (fun t : ℝ => f (z + (t : ℂ) * v) - g (z + (t : ℂ) * v)) 0 =
        iteratedDeriv 2 (fun t : ℝ => f (z + (t : ℂ) * v)) 0 -
          iteratedDeriv 2 (fun t : ℝ => g (z + (t : ℂ) * v)) 0 := by
    have hL : ContDiffAt ℝ 2 (fun t : ℝ => f (z + (t : ℂ) * v)) 0 :=
      ContDiffAt.comp (0 : ℝ) (by simpa using hf)
        ((contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffAt)
    have hR : ContDiffAt ℝ 2 (fun t : ℝ => g (z + (t : ℂ) * v)) 0 :=
      ContDiffAt.comp (0 : ℝ) (by simpa using hg)
        ((contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffAt)
    exact iteratedDeriv_sub hL hR
  have s1 := slice_sub 1
  have s2 := slice_sub Complex.I
  simp only [mul_one, mul_comm _ Complex.I] at s1 s2
  dsimp only [laplacian]
  linarith

lemma laplacian_add {f g : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    laplacian (fun x => f x + g x) z = laplacian f z + laplacian g z := by
  have slice_add (v : ℂ) :
      iteratedDeriv 2 (fun t : ℝ => f (z + (t : ℂ) * v) + g (z + (t : ℂ) * v)) 0 =
        iteratedDeriv 2 (fun t : ℝ => f (z + (t : ℂ) * v)) 0 +
          iteratedDeriv 2 (fun t : ℝ => g (z + (t : ℂ) * v)) 0 := by
    have hL : ContDiffAt ℝ 2 (fun t : ℝ => f (z + (t : ℂ) * v)) 0 :=
      ContDiffAt.comp (0 : ℝ) (by simpa using hf)
        ((contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffAt)
    have hR : ContDiffAt ℝ 2 (fun t : ℝ => g (z + (t : ℂ) * v)) 0 :=
      ContDiffAt.comp (0 : ℝ) (by simpa using hg)
        ((contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffAt)
    exact iteratedDeriv_add hL hR
  have s1 := slice_add 1
  have s2 := slice_add Complex.I
  simp only [mul_one, mul_comm _ Complex.I] at s1 s2
  dsimp only [laplacian]
  linarith

lemma laplacian_neg {f : ℂ → ℝ} {z : ℂ} :
    laplacian (fun x => -f x) z = -laplacian f z := by
  dsimp only [laplacian]
  have n1 : (fun t : ℝ => -f (z + (t : ℂ))) = -(fun t : ℝ => f (z + (t : ℂ))) := rfl
  have n2 : (fun t : ℝ => -f (z + Complex.I * (t : ℂ))) = -(fun t : ℝ => f (z + Complex.I * (t : ℂ))) := rfl
  rw [n1, n2, iteratedDeriv_neg, iteratedDeriv_neg]
  ring

lemma laplacian_comp_re {h : ℝ → ℝ} {z : ℂ} (hh : ContDiffAt ℝ 2 h z.re) :
    laplacian (fun x : ℂ => h x.re) z = iteratedDeriv 2 h z.re := by
  have h1 : (fun t : ℝ => h (z + (t : ℂ)).re) = fun t : ℝ => h (z.re + t) := by
    ext t; simp
  have h2 : (fun t : ℝ => h (z + Complex.I * (t : ℂ)).re) = fun _ : ℝ => h z.re := by
    ext t; simp
  have hadd : iteratedDeriv 2 (fun t : ℝ => h (z.re + t)) 0 = iteratedDeriv 2 h z.re := by
    have h_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 h (z.re + t) :=
      ((continuous_const.add continuous_id).tendsto 0).eventually (by simpa using hh.eventually (by simp))
    have hd_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
        deriv (fun s : ℝ => h (z.re + s)) t = deriv h (z.re + t) := by
      refine h_ev.mono fun t ht => ?_
      have hdt : HasDerivAt h (deriv h (z.re + t)) (z.re + t) :=
        (ht.differentiableAt (by norm_num)).hasDerivAt
      simpa [Function.comp_def] using (hdt.comp t ((hasDerivAt_id' t).const_add z.re)).deriv
    have h' : ContDiffAt ℝ 1 (deriv h) z.re := by
      change ContDiffAt ℝ 1 (fun x => fderiv ℝ h x 1) z.re
      exact (hh.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hd2 : HasDerivAt (fun t : ℝ => deriv h (z.re + t)) (deriv (deriv h) z.re) 0 := by
      have h0 : HasDerivAt (deriv h) (deriv (deriv h) z.re) (z.re + 0) := by
        simpa using (h'.differentiableAt (by norm_num)).hasDerivAt
      simpa [Function.comp_def] using h0.comp (0 : ℝ) ((hasDerivAt_id' 0).const_add z.re)
    rw [iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_two_eq_deriv_deriv,
      Filter.EventuallyEq.deriv_eq hd_ev, hd2.deriv]
  have hconst : iteratedDeriv 2 (fun _ : ℝ => h z.re) 0 = 0 := by
    rw [iteratedDeriv_two_eq_deriv_deriv]; simp
  dsimp only [laplacian]
  rw [h1, h2, hadd, hconst, add_zero]



lemma cmm_fin2_expand (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ) (a b : ℝ) :
    M (fun _ => a • (1 : ℂ) + b • Complex.I) +
      M (fun _ => (-b) • (1 : ℂ) + a • Complex.I) =
      (a ^ 2 + b ^ 2) * (M (fun _ => (1 : ℂ)) + M (fun _ => Complex.I)) := by
  have expand (x y : ℝ) :
      M (fun _ => x • (1 : ℂ) + y • Complex.I) =
        x * x * M ![1, 1] + x * y * M ![1, Complex.I] +
          y * x * M ![Complex.I, 1] + y * y * M ![Complex.I, Complex.I] := by
    have hf : (fun _ : Fin 2 => x • (1 : ℂ) + y • Complex.I) =
        Function.update (fun _ : Fin 2 => x • (1 : ℂ) + y • Complex.I) 0 (x • (1 : ℂ) + y • Complex.I) := by
      ext i; fin_cases i <;> rfl
    rw [hf, M.map_update_add, M.map_update_smul, M.map_update_smul]
    have h01 : Function.update (fun _ : Fin 2 => x • (1 : ℂ) + y • Complex.I) 0 (1 : ℂ) =
        Function.update ![(1 : ℂ), x • (1 : ℂ) + y • Complex.I] 1 (x • (1 : ℂ) + y • Complex.I) := by
      ext i; fin_cases i <;> rfl
    have h02 : Function.update (fun _ : Fin 2 => x • (1 : ℂ) + y • Complex.I) 0 Complex.I =
        Function.update ![Complex.I, x • (1 : ℂ) + y • Complex.I] 1 (x • (1 : ℂ) + y • Complex.I) := by
      ext i; fin_cases i <;> rfl
    rw [h01, h02, M.map_update_add, M.map_update_add, M.map_update_smul, M.map_update_smul,
      M.map_update_smul, M.map_update_smul]
    have eq1 : Function.update ![(1 : ℂ), x • 1 + y • Complex.I] 1 1 = ![1, 1] := by ext i; fin_cases i <;> rfl
    have eq2 : Function.update ![(1 : ℂ), x • 1 + y • Complex.I] 1 Complex.I = ![1, Complex.I] := by ext i; fin_cases i <;> rfl
    have eq3 : Function.update ![Complex.I, x • 1 + y • Complex.I] 1 1 = ![Complex.I, 1] := by ext i; fin_cases i <;> rfl
    have eq4 : Function.update ![Complex.I, x • 1 + y • Complex.I] 1 Complex.I = ![Complex.I, Complex.I] := by ext i; fin_cases i <;> rfl
    rw [eq1, eq2, eq3, eq4]
    simp only [smul_eq_mul]
    ring
  have e1 : (fun _ : Fin 2 => (1 : ℂ)) = ![1, 1] := by ext i; fin_cases i <;> rfl
  have e2 : (fun _ : Fin 2 => Complex.I) = ![Complex.I, Complex.I] := by ext i; fin_cases i <;> rfl
  rw [expand a b, expand (-b) a, e1, e2]
  ring

lemma iteratedDeriv_two_dir_eq {f : ℂ → ℝ} {z v : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    iteratedDeriv 2 (fun t : ℝ => f (z + (t : ℂ) * v)) 0 =
      iteratedFDeriv ℝ 2 f z (fun _ => v) := by
  let L : ℝ → ℂ := fun t => z + (t : ℂ) * v
  have hL_cd : ContDiff ℝ 2 L := contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hL_d : deriv L 0 = v := by
    have hd : HasDerivAt L v 0 := by
      simpa [L] using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const v).const_add z
    exact hd.deriv
  have hL_d2 : iteratedDeriv 2 L 0 = 0 := by
    have hL' : deriv L = fun _ : ℝ => v := by
      ext t
      simpa [L] using (((hasDerivAt_id' t).ofReal_comp.mul_const v).const_add z).deriv
    rw [iteratedDeriv_two_eq_deriv_deriv L, hL', deriv_const]
  have hf0 : ContDiffAt ℝ 2 f (L 0) := by simpa [L] using hf
  have h := iteratedDeriv_vcomp_two (hg := hf0) (hf := hL_cd.contDiffAt)
  simpa [Function.comp_def, L, hL_d, hL_d2] using h

lemma laplacian_comp_holomorphic {f : ℂ → ℝ} {g : ℂ → ℂ} {ζ : ℂ}
    (hf : ContDiffAt ℝ 2 f (g ζ)) (hg : ContDiffAt ℂ 2 g ζ) :
    laplacian (fun x => f (g x)) ζ = ‖deriv g ζ‖ ^ 2 * laplacian f (g ζ) := by
  have hgR : ContDiffAt ℝ 2 g ζ := hg.restrict_scalars ℝ
  have deriv_slice (v : ℂ) :
      deriv (fun t : ℝ => g (ζ + (t : ℂ) * v)) 0 = deriv g ζ * v ∧
        iteratedDeriv 2 (fun t : ℝ => g (ζ + (t : ℂ) * v)) 0 =
          deriv (deriv g) ζ * v * v := by
    let l : ℝ → ℂ := fun t => ζ + (t : ℂ) * v
    have hl : ∀ t : ℝ, HasDerivAt l v t := fun t => by
      simpa [l] using ((hasDerivAt_id' t).ofReal_comp.mul_const v).const_add ζ
    have hg_ev : ∀ᶠ y in 𝓝 ζ, ContDiffAt ℂ 2 g y := hg.eventually (by simp)
    have hl_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℂ 2 g (l t) :=
      ((hl 0).continuousAt).tendsto.eventually (by simpa [l] using hg_ev)
    have hd1 : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (fun s : ℝ => g (l s)) t = deriv g (l t) * v := by
      refine hl_ev.mono fun t ht => ?_
      have hgt : HasDerivAt g (deriv g (l t)) (l t) :=
        (ht.differentiableAt (by norm_num)).hasDerivAt
      exact (HasDerivAt.comp t hgt (hl t)).deriv
    have hg' : ContDiffAt ℂ 1 (deriv g) ζ := by
      change ContDiffAt ℂ 1 (fun x => fderiv ℂ g x 1) ζ
      exact (hg.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hg'd : HasDerivAt (deriv g) (deriv (deriv g) ζ) ζ :=
      (hg'.differentiableAt (by norm_num)).hasDerivAt
    have hcomp_d : HasDerivAt (fun t : ℝ => deriv g (l t) * v) (deriv (deriv g) ζ * v * v) 0 := by
      have h0 : HasDerivAt (deriv g) (deriv (deriv g) ζ) (l 0) := by
        simpa [l] using hg'd
      exact (h0.comp (0 : ℝ) (hl 0)).mul_const v
    constructor
    · simpa [l] using hd1.self_of_nhds
    · rw [iteratedDeriv_two_eq_deriv_deriv, Filter.EventuallyEq.deriv_eq hd1]
      exact hcomp_d.deriv
  have apply_vcomp (v : ℂ) :
      iteratedDeriv 2 (fun t : ℝ => f (g (ζ + (t : ℂ) * v))) 0 =
        iteratedFDeriv ℝ 2 f (g ζ) (fun _ => deriv g ζ * v) +
          fderiv ℝ f (g ζ) (deriv (deriv g) ζ * v * v) := by
    have hL : ContDiffAt ℝ 2 (fun t : ℝ => g (ζ + (t : ℂ) * v)) 0 :=
      ContDiffAt.comp (0 : ℝ) (by simpa using hgR)
        ((contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffAt)
    have hf0 : ContDiffAt ℝ 2 f (g (ζ + ((0 : ℝ) : ℂ) * v)) := by simpa using hf
    have h := iteratedDeriv_vcomp_two (hg := hf0) (hf := hL)
    rw [(deriv_slice v).1, (deriv_slice v).2] at h
    simpa [Function.comp_def] using h
  have s1 := apply_vcomp 1
  have s2 := apply_vcomp Complex.I
  simp only [mul_one] at s1
  have eq1 : deriv g ζ = (deriv g ζ).re • (1 : ℂ) + (deriv g ζ).im • Complex.I := by
    simp [Complex.re_add_im]
  have eq2 : Complex.I * deriv g ζ =
      (-(deriv g ζ).im) • (1 : ℂ) + (deriv g ζ).re • Complex.I := by
    apply Complex.ext <;> simp
  have lin0 : fderiv ℝ f (g ζ) (deriv (deriv g) ζ) +
      fderiv ℝ f (g ζ) (Complex.I * (Complex.I * deriv (deriv g) ζ)) = 0 := by
    have hzz : deriv (deriv g) ζ + Complex.I * (Complex.I * deriv (deriv g) ζ) = 0 := by
      calc deriv (deriv g) ζ + Complex.I * (Complex.I * deriv (deriv g) ζ)
          = deriv (deriv g) ζ + (Complex.I * Complex.I) * deriv (deriv g) ζ := by ring
        _ = 0 := by simp [Complex.I_mul_I]
    rw [← ContinuousLinearMap.map_add, hzz, map_zero]
  have hnorm : (deriv g ζ).re ^ 2 + (deriv g ζ).im ^ 2 = ‖deriv g ζ‖ ^ 2 := by
    calc (deriv g ζ).re ^ 2 + (deriv g ζ).im ^ 2
        = Complex.normSq (deriv g ζ) := by rw [Complex.normSq_apply]; ring
      _ = ‖deriv g ζ‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have hexp := cmm_fin2_expand (iteratedFDeriv ℝ 2 f (g ζ)) (deriv g ζ).re (deriv g ζ).im
  rw [← eq1, ← eq2, hnorm] at hexp
  have hl1 : iteratedFDeriv ℝ 2 f (g ζ) (fun _ => (1 : ℂ)) =
      iteratedDeriv 2 (fun t : ℝ => f (g ζ + (t : ℂ))) 0 := by
    simpa using (iteratedDeriv_two_dir_eq (f := f) (z := g ζ) (v := 1) hf).symm
  have hl2 : iteratedFDeriv ℝ 2 f (g ζ) (fun _ => Complex.I) =
      iteratedDeriv 2 (fun t : ℝ => f (g ζ + Complex.I * (t : ℂ))) 0 := by
    simpa [mul_comm] using (iteratedDeriv_two_dir_eq (f := f) (z := g ζ) (v := Complex.I) hf).symm
  have s2'' : (fun t : ℝ => f (g (ζ + Complex.I * (t : ℂ)))) =
      fun t : ℝ => f (g (ζ + (t : ℂ) * Complex.I)) := by
    ext t; simp [mul_comm]
  have s2' : deriv (deriv g) ζ * Complex.I * Complex.I = Complex.I * (Complex.I * deriv (deriv g) ζ) := by
    ring
  have hexp' : iteratedFDeriv ℝ 2 f (g ζ) (fun _ => deriv g ζ) +
      iteratedFDeriv ℝ 2 f (g ζ) (fun _ => Complex.I * deriv g ζ) =
      ‖deriv g ζ‖ ^ 2 * laplacian f (g ζ) := by
    dsimp only [laplacian]
    rw [← hl1, ← hl2]
    exact hexp
  dsimp only [laplacian] at hexp' ⊢
  rw [s2'', s1, s2, s2', mul_comm (deriv g ζ) Complex.I]
  linarith [hexp', lin0]

/-! ### Module 2: Logarithmic lift `w` and upper bound -/

section LogLift

open OMA.S_mo_187548

lemma isOpen_puncturedDisk (R : ℝ) : IsOpen (puncturedDisk R) := by
  have h1 : IsOpen ({z : ℂ | z ≠ 0}) := isOpen_ne
  have h2 : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
  convert h1.inter h2 using 1
  ext z
  simp [puncturedDisk, Metric.mem_ball]

noncomputable def logLift (R : ℝ) (u : ℂ → ℝ) (ζ : ℂ) : ℝ :=
  u ((R : ℂ) * Complex.exp (-ζ)) + Real.log R - ζ.re

lemma exp_neg_mem_puncturedDisk {R : ℝ} (hR : 0 < R) {ζ : ℂ} (hζ : 0 < ζ.re) :
    (R : ℂ) * Complex.exp (-ζ) ∈ puncturedDisk R := by
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _), ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_exp, Complex.neg_re]
  have hexp : Real.exp (-ζ.re) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hζ)
  nlinarith

lemma norm_mul_exp_neg {R : ℝ} (hR : 0 < R) (ζ : ℂ) :
    ‖(R : ℂ) * Complex.exp (-ζ)‖ = R * Real.exp (-ζ.re) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_exp, Complex.neg_re]

lemma exists_exp_neg_eq {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ puncturedDisk R) :
    ∃ ζ : ℂ, 0 < ζ.re ∧ (R : ℂ) * Complex.exp (-ζ) = z := by
  have hz0 : z ≠ 0 := hz.1
  have hzn : ‖z‖ < R := hz.2
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  refine ⟨(-Real.log (‖z‖ / R) : ℂ) - Complex.I * (Complex.arg z : ℂ), ?_, ?_⟩
  · simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, neg_pos]
    exact Real.log_neg (div_pos hnorm_pos hR) ((div_lt_one hR).mpr hzn)
  · have harg : (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z :=
      Complex.norm_mul_exp_arg_mul_I z
    have hneg : -((-Real.log (‖z‖ / R) : ℂ) - Complex.I * (Complex.arg z : ℂ)) =
        (Real.log (‖z‖ / R) : ℂ) + (Complex.arg z : ℂ) * Complex.I := by ring
    rw [hneg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (div_pos hnorm_pos hR)]
    calc (R : ℂ) * ((‖z‖ / R : ℝ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I))
        = ((R : ℂ) * ((‖z‖ : ℂ) / (R : ℂ))) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
            push_cast; ring
      _ = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
            have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
            rw [mul_div_cancel₀ _ hRc]
      _ = z := harg

lemma logLift_periodic (R : ℝ) (u : ℂ → ℝ) (ζ : ℂ) :
    logLift R u (ζ + (2 * Real.pi : ℝ) * Complex.I) = logLift R u ζ := by
  dsimp only [logLift]
  have h1 : -(ζ + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = (-ζ) + (-(2 * Real.pi * Complex.I)) := by
    push_cast; ring
  have h2 : Complex.exp ((-ζ) + (-(2 * Real.pi * Complex.I))) = Complex.exp (-ζ) := by
    simp [Complex.exp_add, Complex.exp_neg]
  have h3 : (ζ + ((2 * Real.pi : ℝ) : ℂ) * Complex.I).re = ζ.re := by simp
  rw [h1, h2, h3]

lemma exp_logLift_eq {R : ℝ} (hR : 0 < R) (u : ℂ → ℝ) (ζ : ℂ) :
    Real.exp (logLift R u ζ) =
      Real.exp (u ((R : ℂ) * Complex.exp (-ζ))) * ‖(R : ℂ) * Complex.exp (-ζ)‖ := by
  rw [logLift, norm_mul_exp_neg hR ζ, Real.exp_sub, Real.exp_add, Real.exp_log hR,
    Real.exp_neg]
  ring

lemma logLift_contDiffAt {R : ℝ} (hR : 0 < R) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ ∞ u (puncturedDisk R)) {ζ : ℂ} (hζ : 0 < ζ.re) :
    ContDiffAt ℝ 2 (logLift R u) ζ := by
  have hmem : (R : ℂ) * Complex.exp (-ζ) ∈ puncturedDisk R := exp_neg_mem_puncturedDisk hR hζ
  have hu_at : ContDiffAt ℝ 2 u ((R : ℂ) * Complex.exp (-ζ)) :=
    (hu.contDiffAt ((isOpen_puncturedDisk R).mem_nhds hmem)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hg : ContDiff ℂ 2 (fun x : ℂ => (R : ℂ) * Complex.exp (-x)) :=
    contDiff_const.mul (Complex.contDiff_exp.comp contDiff_neg)
  have hc1 : ContDiffAt ℝ 2 (fun x : ℂ => u ((R : ℂ) * Complex.exp (-x))) ζ :=
    hu_at.comp ζ (hg.restrict_scalars ℝ).contDiffAt
  have hc2 : ContDiffAt ℝ 2 (fun x : ℂ => Real.log R - x.re) ζ :=
    (contDiff_const.sub Complex.reCLM.contDiff).contDiffAt
  convert hc1.add hc2 using 1
  ext x; dsimp only [logLift]; ring

lemma laplacian_logLift {R : ℝ} (hR : 0 < R) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ ∞ u (puncturedDisk R)) {ζ : ℂ} (hζ : 0 < ζ.re) :
    laplacian (logLift R u) ζ =
      -conformalCurvature u ((R : ℂ) * Complex.exp (-ζ)) * Real.exp (2 * logLift R u ζ) := by
  have hmem : (R : ℂ) * Complex.exp (-ζ) ∈ puncturedDisk R := exp_neg_mem_puncturedDisk hR hζ
  have hu_at : ContDiffAt ℝ 2 u ((R : ℂ) * Complex.exp (-ζ)) :=
    (hu.contDiffAt ((isOpen_puncturedDisk R).mem_nhds hmem)).of_le (WithTop.coe_le_coe.mpr le_top)
  let g : ℂ → ℂ := fun x => (R : ℂ) * Complex.exp (-x)
  have hg : ContDiff ℂ 2 g := contDiff_const.mul (Complex.contDiff_exp.comp contDiff_neg)
  have hd_g : deriv g ζ = -(R : ℂ) * Complex.exp (-ζ) := by
    have h1 : HasDerivAt g (-(R : ℂ) * Complex.exp (-ζ)) ζ := by
      have hexp := (Complex.hasDerivAt_exp (-ζ)).comp ζ (hasDerivAt_neg ζ)
      simpa [g] using hexp.const_mul (R : ℂ)
    exact h1.deriv
  have hnorm_g : ‖deriv g ζ‖ = R * Real.exp (-ζ.re) := by
    rw [hd_g, neg_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Complex.norm_exp, Complex.neg_re]
  have hc1 : ContDiffAt ℝ 2 (fun x : ℂ => u (g x)) ζ :=
    hu_at.comp ζ (hg.restrict_scalars ℝ).contDiffAt
  have hc2 : ContDiffAt ℝ 2 (fun x : ℂ => Real.log R - x.re) ζ :=
    (contDiff_const.sub Complex.reCLM.contDiff).contDiffAt
  have hlin : laplacian (fun x : ℂ => Real.log R - x.re) ζ = 0 := by
    have hc_re : ContDiffAt ℝ 2 (fun t : ℝ => Real.log R - t) ζ.re :=
      (contDiff_const.sub contDiff_id).contDiffAt
    rw [laplacian_comp_re hc_re, iteratedDeriv_two_eq_deriv_deriv]
    have hd : deriv (fun t : ℝ => Real.log R - t) = fun _ => (-1 : ℝ) := by
      ext t; exact ((hasDerivAt_id' t).const_sub (Real.log R)).deriv
    rw [hd, deriv_const]
  have hadd := laplacian_add hc1 hc2
  have hhol := laplacian_comp_holomorphic (f := u) (g := g) hu_at hg.contDiffAt
  have hexp_eq : Real.exp (2 * logLift R u ζ) =
      Real.exp (2 * u (g ζ)) * ‖deriv g ζ‖ ^ 2 := by
    rw [show (2 : ℝ) * logLift R u ζ = logLift R u ζ + logLift R u ζ by ring, Real.exp_add,
      ← sq, exp_logLift_eq hR u ζ, mul_pow, show (2 : ℝ) * u (g ζ) = u (g ζ) + u (g ζ) by ring,
      Real.exp_add, ← sq, norm_mul_exp_neg hR, hnorm_g]
  have hlap : -conformalCurvature u (g ζ) =
      Real.exp (-2 * u (g ζ)) * laplacian u (g ζ) := by
    dsimp only [conformalCurvature, laplacian]
    ring
  calc laplacian (logLift R u) ζ
      = laplacian (fun x => u (g x) + (Real.log R - x.re)) ζ := by
          congr 1; ext x; dsimp only [logLift, g]; ring
    _ = laplacian (fun x => u (g x)) ζ + laplacian (fun x => Real.log R - x.re) ζ := hadd
    _ = ‖deriv g ζ‖ ^ 2 * laplacian u (g ζ) := by rw [hhol, hlin, add_zero]
    _ = ‖deriv g ζ‖ ^ 2 * (Real.exp (2 * u (g ζ)) * (Real.exp (-2 * u (g ζ)) * laplacian u (g ζ))) := by
          congr 1
          rw [← mul_assoc, ← Real.exp_add]
          simp
    _ = -conformalCurvature u (g ζ) * Real.exp (2 * logLift R u ζ) := by
          rw [← hlap, hexp_eq]; ring

noncomputable def annulusBarrier (t₁ t₂ a t : ℝ) : ℝ :=
  Real.log ((Real.pi / (a * (t₂ - t₁))) / Real.sin (Real.pi * (t - t₁) / (t₂ - t₁)))

lemma annulusBarrier_sin_pos {t₁ t₂ t : ℝ} (ht₁ : t₁ < t) (ht₂ : t < t₂) :
    0 < Real.sin (Real.pi * (t - t₁) / (t₂ - t₁)) := by
  have h1 : 0 < Real.pi * (t - t₁) / (t₂ - t₁) :=
    div_pos (mul_pos Real.pi_pos (sub_pos.mpr ht₁)) (sub_pos.mpr (ht₁.trans ht₂))
  have h2 : Real.pi * (t - t₁) / (t₂ - t₁) < Real.pi := by
    rw [div_lt_iff₀ (sub_pos.mpr (ht₁.trans ht₂))]
    nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi h1 h2

lemma annulusBarrier_contDiff_and_deriv2 {t₁ t₂ a t : ℝ} (ha : 0 < a)
    (ht₁ : t₁ < t) (ht₂ : t < t₂) :
    ContDiffAt ℝ 2 (annulusBarrier t₁ t₂ a) t ∧
      iteratedDeriv 2 (annulusBarrier t₁ t₂ a) t = a ^ 2 * Real.exp (2 * annulusBarrier t₁ t₂ a t) := by
  have hlen : 0 < t₂ - t₁ := sub_pos.mpr (ht₁.trans ht₂)
  set c : ℝ := Real.pi / (t₂ - t₁)
  have hc : 0 < c := div_pos Real.pi_pos hlen
  let θ : ℝ → ℝ := fun s => c * (s - t₁)
  have hθ_eq : ∀ s, Real.pi * (s - t₁) / (t₂ - t₁) = θ s := fun s => by
    dsimp [θ, c]; ring
  have hsin : 0 < Real.sin (θ t) := by
    rw [← hθ_eq]; exact annulusBarrier_sin_pos ht₁ ht₂
  have hnum_pos : 0 < Real.pi / (a * (t₂ - t₁)) :=
    div_pos Real.pi_pos (mul_pos ha hlen)
  have hcd_θ : ContDiff ℝ 2 θ := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hcd_sin : ContDiff ℝ 2 (fun s => Real.sin (θ s)) := Real.contDiff_sin.comp hcd_θ
  have hcd_ratio : ContDiffAt ℝ 2 (fun s => (Real.pi / (a * (t₂ - t₁))) / Real.sin (θ s)) t :=
    contDiffAt_const.div hcd_sin.contDiffAt hsin.ne'
  have hratio_pos : 0 < (Real.pi / (a * (t₂ - t₁))) / Real.sin (θ t) :=
    div_pos hnum_pos hsin
  have hcd_β : ContDiffAt ℝ 2 (annulusBarrier t₁ t₂ a) t := by
    have heq : annulusBarrier t₁ t₂ a = fun s => Real.log ((Real.pi / (a * (t₂ - t₁))) / Real.sin (θ s)) := by
      ext s; simp [annulusBarrier, hθ_eq]
    rw [heq]
    exact (Real.contDiffAt_log.mpr hratio_pos.ne').comp t hcd_ratio
  have hIoo_nhds : ∀ᶠ s in 𝓝 t, s ∈ Ioo t₁ t₂ :=
    isOpen_Ioo.mem_nhds ⟨ht₁, ht₂⟩
  have hderiv1 : ∀ᶠ s in 𝓝 t, deriv (annulusBarrier t₁ t₂ a) s = -c * Real.cos (θ s) / Real.sin (θ s) := by
    refine hIoo_nhds.mono fun s hs => ?_
    have hs_sin : 0 < Real.sin (θ s) := by rw [← hθ_eq]; exact annulusBarrier_sin_pos hs.1 hs.2
    have hd_θ : HasDerivAt θ c s := by
      simpa [θ] using ((hasDerivAt_id' s).sub_const t₁).const_mul c
    have hd_sin : HasDerivAt (fun x => Real.sin (θ x)) (Real.cos (θ s) * c) s :=
      (Real.hasDerivAt_sin (θ s)).comp s hd_θ
    have hd_c : HasDerivAt (fun _ : ℝ => Real.pi / (a * (t₂ - t₁))) 0 s := hasDerivAt_const s _
    have hd_ratio : HasDerivAt (fun x => (Real.pi / (a * (t₂ - t₁))) / Real.sin (θ x))
        (-(Real.pi / (a * (t₂ - t₁))) * (Real.cos (θ s) * c) / Real.sin (θ s) ^ 2) s :=
      (hd_c.div hd_sin hs_sin.ne').congr_deriv (by ring)
    have hval_pos : 0 < (Real.pi / (a * (t₂ - t₁))) / Real.sin (θ s) := div_pos hnum_pos hs_sin
    have hd_log := hd_ratio.log hval_pos.ne'
    have heq_f : annulusBarrier t₁ t₂ a = fun x => Real.log ((Real.pi / (a * (t₂ - t₁))) / Real.sin (θ x)) := by
      ext x; simp [annulusBarrier, hθ_eq]
    rw [heq_f, hd_log.deriv]
    field_simp [hnum_pos.ne', hs_sin.ne']
  have hd_θt : HasDerivAt θ c t := by
    simpa [θ] using ((hasDerivAt_id' t).sub_const t₁).const_mul c
  have hd_num : HasDerivAt (fun s => -c * Real.cos (θ s)) (c * c * Real.sin (θ t)) t := by
    have := ((Real.hasDerivAt_cos (θ t)).comp t hd_θt).const_mul (-c)
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  have hd_den : HasDerivAt (fun s => Real.sin (θ s)) (Real.cos (θ t) * c) t :=
    (Real.hasDerivAt_sin (θ t)).comp t hd_θt
  have hd_d1 : HasDerivAt (fun s => -c * Real.cos (θ s) / Real.sin (θ s))
      ((c * c * Real.sin (θ t) * Real.sin (θ t) - (-c * Real.cos (θ t)) * (Real.cos (θ t) * c)) /
        Real.sin (θ t) ^ 2) t :=
    hd_num.div hd_den hsin.ne'
  have hd2_val : deriv (deriv (annulusBarrier t₁ t₂ a)) t = c ^ 2 / Real.sin (θ t) ^ 2 := by
    rw [Filter.EventuallyEq.deriv_eq hderiv1, hd_d1.deriv]
    have hpyth := Real.sin_sq_add_cos_sq (θ t)
    calc (c * c * Real.sin (θ t) * Real.sin (θ t) - (-c * Real.cos (θ t)) * (Real.cos (θ t) * c)) / Real.sin (θ t) ^ 2
        = c ^ 2 * (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) / Real.sin (θ t) ^ 2 := by ring
      _ = c ^ 2 * 1 / Real.sin (θ t) ^ 2 := by rw [hpyth]
      _ = c ^ 2 / Real.sin (θ t) ^ 2 := by ring
  have hexp_val : a ^ 2 * Real.exp (2 * annulusBarrier t₁ t₂ a t) = c ^ 2 / Real.sin (θ t) ^ 2 := by
    rw [annulusBarrier, hθ_eq t, show (2 : ℝ) * Real.log ((Real.pi / (a * (t₂ - t₁))) / Real.sin (θ t)) =
      Real.log (((Real.pi / (a * (t₂ - t₁))) / Real.sin (θ t)) ^ 2) by
      rw [Real.log_pow]; ring]
    rw [Real.exp_log (sq_pos_of_pos hratio_pos)]
    dsimp only [c]
    field_simp [ha.ne', hlen.ne', hsin.ne']
  exact ⟨hcd_β, by rw [iteratedDeriv_two_eq_deriv_deriv, hd2_val, hexp_val]⟩

lemma logLift_le_annulusBarrier {R a : ℝ} (hR : 0 < R) (ha : 0 < a) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ ∞ u (puncturedDisk R))
    (hK : ∀ z ∈ puncturedDisk R, conformalCurvature u z ≤ -a ^ 2)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂)
    {ζ : ℂ} (hζ1 : t₁ < ζ.re) (hζ2 : ζ.re < t₂) :
    logLift R u ζ ≤ annulusBarrier t₁ t₂ a ζ.re := by
  have hlen : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
  let K0 : Set ℂ := {z : ℂ | z.re ∈ Icc t₁ t₂ ∧ z.im ∈ Icc 0 (2 * Real.pi)}
  have hK0_compact : IsCompact K0 := by
    have h_eq : K0 = Complex.equivRealProdCLM.symm '' (Icc t₁ t₂ ×ˢ Icc 0 (2 * Real.pi)) := by
      ext z
      simp only [K0, mem_image, mem_prod, Prod.exists]
      constructor
      · rintro h
        exact ⟨z.re, z.im, ⟨h.1, h.2⟩, Complex.ext rfl rfl⟩
      · rintro ⟨x, y, ⟨h1, h2⟩, rfl⟩
        exact ⟨h1, h2⟩
    rw [h_eq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hlog_cont : ContinuousOn (logLift R u) K0 := fun z hz =>
    ((logLift_contDiffAt hR hu (ht₁.trans_le hz.1.1)).continuousAt).continuousWithinAt
  have hK0_ne : K0.Nonempty := ⟨⟨t₁, 0⟩, ⟨left_mem_Icc.mpr ht₁₂.le, left_mem_Icc.mpr (by positivity)⟩⟩
  obtain ⟨zM, hzM_in, hzM_max⟩ := hK0_compact.exists_isMaxOn hK0_ne hlog_cont
  set M := logLift R u zM
  have hlog_bdd : ∀ z : ℂ, z.re ∈ Icc t₁ t₂ → logLift R u z ≤ M := by
    intro z hz
    have h2pi : 0 < 2 * Real.pi := by positivity
    set k : ℤ := ⌊z.im / (2 * Real.pi)⌋
    let z' : ℂ := z - (k : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)
    have hre' : z'.re = z.re := by simp [z']
    have him' : z'.im ∈ Icc 0 (2 * Real.pi) := by
      have hk_le : (k : ℝ) ≤ z.im / (2 * Real.pi) := Int.floor_le _
      have hk_lt : z.im / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hz_im : z'.im = z.im - (k : ℝ) * (2 * Real.pi) := by simp [z']
      rw [hz_im]
      constructor
      · have := mul_le_mul_of_nonneg_right hk_le h2pi.le
        rw [div_mul_cancel₀ _ h2pi.ne'] at this
        linarith
      · have := mul_lt_mul_of_pos_right hk_lt h2pi
        rw [div_mul_cancel₀ _ h2pi.ne'] at this
        linarith
    have hz'_in : z' ∈ K0 := ⟨hre' ▸ hz, him'⟩
    have hper : logLift R u z = logLift R u z' := by
      have hadd : ∀ (n : ℤ) (w : ℂ), logLift R u (w + (n : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)) = logLift R u w := by
        intro n
        induction n using Int.induction_on with
        | zero => intro w; simp
        | succ m ih =>
            intro w
            calc logLift R u (w + ((m + 1 : ℤ) : ℝ) * ((2 * Real.pi : ℝ) * Complex.I))
                = logLift R u ((w + (m : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)) + (2 * Real.pi : ℝ) * Complex.I) := by
                    push_cast; ring_nf
              _ = logLift R u (w + (m : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)) := logLift_periodic R u _
              _ = logLift R u w := ih w
        | pred m ih =>
            intro w
            have heq := logLift_periodic R u (w + ((-m - 1 : ℤ) : ℝ) * ((2 * Real.pi : ℝ) * Complex.I))
            have hadd2 : (w + ((-m - 1 : ℤ) : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)) + (2 * Real.pi : ℝ) * Complex.I =
                w + ((-m : ℤ) : ℝ) * ((2 * Real.pi : ℝ) * Complex.I) := by
              push_cast; ring
            rw [hadd2] at heq
            linarith [ih w]
      have hz_eq : z = z' + (k : ℝ) * ((2 * Real.pi : ℝ) * Complex.I) := by simp [z']
      rw [hz_eq]
      exact hadd k z'
    rw [hper]
    exact hzM_max hz'_in
  set c₀ := logLift R u ζ - annulusBarrier t₁ t₂ a ζ.re
  set target := M - c₀ + 1
  set d_min := min ((ζ.re - t₁) / 2) ((t₂ - ζ.re) / 2)
  set δ := min d_min (1 / (2 * a * Real.exp target))
  have hd_min : 0 < d_min := lt_min (half_pos (sub_pos.mpr hζ1)) (half_pos (sub_pos.mpr hζ2))
  have hδ : 0 < δ := lt_min hd_min (by positivity)
  have hδ1 : t₁ + δ < ζ.re := by linarith [min_le_left d_min (1 / (2 * a * Real.exp target)), min_le_left ((ζ.re - t₁) / 2) ((t₂ - ζ.re) / 2)]
  have hδ2 : ζ.re < t₂ - δ := by linarith [min_le_left d_min (1 / (2 * a * Real.exp target)), min_le_right ((ζ.re - t₁) / 2) ((t₂ - ζ.re) / 2)]
  have hbd_barrier : ∀ t ∈ Icc (t₁ + δ) (t₂ - δ), t = t₁ + δ ∨ t = t₂ - δ → target < annulusBarrier t₁ t₂ a t := by
    intro t ht hed
    have ht_gt : t₁ < t := by linarith [ht.1]
    have ht_lt : t < t₂ := by linarith [ht.2]
    have hsin_pos := annulusBarrier_sin_pos ht_gt ht_lt
    have harg_bd : 0 < Real.pi * (t - t₁) / (t₂ - t₁) :=
      div_pos (mul_pos Real.pi_pos (sub_pos.mpr ht_gt)) hlen
    have hsin_le_val : Real.sin (Real.pi * (t - t₁) / (t₂ - t₁)) ≤ Real.pi * δ / (t₂ - t₁) := by
      rcases hed with rfl | rfl
      · calc Real.sin (Real.pi * (t₁ + δ - t₁) / (t₂ - t₁))
            = Real.sin (Real.pi * δ / (t₂ - t₁)) := by ring_nf
          _ ≤ Real.pi * δ / (t₂ - t₁) := Real.sin_le (by positivity)
      · have hsym : Real.pi * (t₂ - δ - t₁) / (t₂ - t₁) = Real.pi - (Real.pi * δ / (t₂ - t₁)) := by
          field_simp [hlen.ne']; ring
        rw [hsym, Real.sin_pi_sub]
        exact Real.sin_le (by positivity)
    have hratio : (Real.pi / (a * (t₂ - t₁))) / Real.sin (Real.pi * (t - t₁) / (t₂ - t₁)) ≥
        1 / (a * δ) := by
      rw [ge_iff_le, div_le_div_iff₀ (mul_pos ha hδ) hsin_pos]
      calc 1 * Real.sin (Real.pi * (t - t₁) / (t₂ - t₁))
          ≤ Real.pi * δ / (t₂ - t₁) := by simpa using hsin_le_val
        _ = (Real.pi / (a * (t₂ - t₁))) * (a * δ) := by field_simp [ha.ne', hlen.ne']
    have hδ_le_exp : δ ≤ 1 / (2 * a * Real.exp target) := min_le_right _ _
    have h1_gt : Real.exp target < 1 / (a * δ) := by
      rw [lt_div_iff₀ (mul_pos ha hδ)]
      have hmul : a * δ ≤ 1 / (2 * Real.exp target) := by
        calc a * δ ≤ a * (1 / (2 * a * Real.exp target)) := mul_le_mul_of_nonneg_left hδ_le_exp ha.le
          _ = 1 / (2 * Real.exp target) := by field_simp [ha.ne']
      calc Real.exp target * (a * δ)
          ≤ Real.exp target * (1 / (2 * Real.exp target)) :=
              mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    rw [annulusBarrier, ← Real.log_exp target]
    exact Real.log_lt_log (Real.exp_pos _) (h1_gt.trans_le hratio)
  let Φ : ℂ → ℝ := fun z => logLift R u z - annulusBarrier t₁ t₂ a z.re
  let Kδ : Set ℂ := {z : ℂ | z.re ∈ Icc (t₁ + δ) (t₂ - δ) ∧ z.im ∈ Icc 0 (2 * Real.pi)}
  have hKδ_compact : IsCompact Kδ := by
    have h_eq : Kδ = Complex.equivRealProdCLM.symm '' (Icc (t₁ + δ) (t₂ - δ) ×ˢ Icc 0 (2 * Real.pi)) := by
      ext z
      simp only [Kδ, mem_image, mem_prod, Prod.exists]
      constructor
      · rintro h
        exact ⟨z.re, z.im, ⟨h.1, h.2⟩, Complex.ext rfl rfl⟩
      · rintro ⟨x, y, ⟨h1, h2⟩, rfl⟩
        exact ⟨h1, h2⟩
    rw [h_eq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hΦ_cont : ContinuousOn Φ Kδ := by
    intro z hz
    have hre1 : t₁ + δ ≤ z.re := hz.1.1
    have hre2 : z.re ≤ t₂ - δ := hz.1.2
    have hz1 : 0 < z.re := by linarith [ht₁, hre1, hδ]
    have hβ_at := (annulusBarrier_contDiff_and_deriv2 (t₁ := t₁) (t₂ := t₂) ha
      (by linarith [hre1, hδ]) (by linarith [hre2, hδ])).1
    have hc1 := (logLift_contDiffAt hR hu hz1).continuousAt
    have hc2 := (hβ_at.continuousAt).comp (Complex.continuous_re.continuousAt (x := z))
    exact (hc1.sub hc2).continuousWithinAt
  have hKδ_ne : Kδ.Nonempty := ⟨⟨ζ.re, 0⟩, ⟨⟨hδ1.le, hδ2.le⟩, left_mem_Icc.mpr (by positivity)⟩⟩
  obtain ⟨z₀, hz₀_in, hz₀_max⟩ := hKδ_compact.exists_isMaxOn hKδ_ne hΦ_cont
  have hΦ_per : ∀ z : ℂ, Φ (z + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = Φ z := fun z => by
    dsimp only [Φ]
    rw [logLift_periodic]
    simp
  have hΦ_strip : ∀ z : ℂ, z.re ∈ Icc (t₁ + δ) (t₂ - δ) → Φ z ≤ Φ z₀ := by
    intro z hz
    have h2pi : 0 < 2 * Real.pi := by positivity
    set k : ℤ := ⌊z.im / (2 * Real.pi)⌋
    let z' : ℂ := z - (k : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)
    have hre' : z'.re = z.re := by simp [z']
    have him' : z'.im ∈ Icc 0 (2 * Real.pi) := by
      have hk_le : (k : ℝ) ≤ z.im / (2 * Real.pi) := Int.floor_le _
      have hk_lt : z.im / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hz_im : z'.im = z.im - (k : ℝ) * (2 * Real.pi) := by simp [z']
      rw [hz_im]
      constructor
      · have := mul_le_mul_of_nonneg_right hk_le h2pi.le
        rw [div_mul_cancel₀ _ h2pi.ne'] at this
        linarith
      · have := mul_lt_mul_of_pos_right hk_lt h2pi
        rw [div_mul_cancel₀ _ h2pi.ne'] at this
        linarith
    have hz'_in : z' ∈ Kδ := ⟨hre' ▸ hz, him'⟩
    have hper : Φ z = Φ z' := by
      have hadd : ∀ (n : ℤ) (w : ℂ), Φ (w + (n : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)) = Φ w := by
        intro n
        induction n using Int.induction_on with
        | zero => intro w; simp
        | succ m ih =>
            intro w
            calc Φ (w + ((m + 1 : ℤ) : ℝ) * ((2 * Real.pi : ℝ) * Complex.I))
                = Φ ((w + (m : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)) + (2 * Real.pi : ℝ) * Complex.I) := by
                    push_cast; ring_nf
              _ = Φ (w + (m : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)) := hΦ_per _
              _ = Φ w := ih w
        | pred m ih =>
            intro w
            have heq := hΦ_per (w + ((-m - 1 : ℤ) : ℝ) * ((2 * Real.pi : ℝ) * Complex.I))
            have hadd2 : (w + ((-m - 1 : ℤ) : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)) + (2 * Real.pi : ℝ) * Complex.I =
                w + ((-m : ℤ) : ℝ) * ((2 * Real.pi : ℝ) * Complex.I) := by
              push_cast; ring
            rw [hadd2] at heq
            linarith [ih w]
      have hz_eq : z = z' + (k : ℝ) * ((2 * Real.pi : ℝ) * Complex.I) := by simp [z']
      rw [hz_eq]
      exact hadd k z'
    rw [hper]
    exact hz₀_max hz'_in
  have hc₀_le : c₀ ≤ Φ z₀ := hΦ_strip ζ ⟨hδ1.le, hδ2.le⟩
  have hz₀_int1 : t₁ + δ < z₀.re := by
    by_contra hle
    have heq : z₀.re = t₁ + δ := le_antisymm (not_lt.mp hle) hz₀_in.1.1
    have hlogM : logLift R u z₀ ≤ M := hlog_bdd z₀ ⟨by linarith [hz₀_in.1.1], by linarith [hz₀_in.1.2]⟩
    have hbar := hbd_barrier z₀.re hz₀_in.1 (Or.inl heq)
    dsimp only [Φ] at hc₀_le
    linarith
  have hz₀_int2 : z₀.re < t₂ - δ := by
    by_contra hle
    have heq : z₀.re = t₂ - δ := le_antisymm hz₀_in.1.2 (not_lt.mp hle)
    have hlogM : logLift R u z₀ ≤ M := hlog_bdd z₀ ⟨by linarith [hz₀_in.1.1], by linarith [hz₀_in.1.2]⟩
    have hbar := hbd_barrier z₀.re hz₀_in.1 (Or.inr heq)
    dsimp only [Φ] at hc₀_le
    linarith
  have hz₀_lmax : IsLocalMax Φ z₀ := by
    have hopen : IsOpen {z : ℂ | t₁ + δ < z.re ∧ z.re < t₂ - δ} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hmem : {z : ℂ | t₁ + δ < z.re ∧ z.re < t₂ - δ} ∈ 𝓝 z₀ :=
      hopen.mem_nhds ⟨hz₀_int1, hz₀_int2⟩
    exact Filter.Eventually.mono hmem fun z hz => hΦ_strip z ⟨hz.1.le, hz.2.le⟩
  have hz₀_re_pos : 0 < z₀.re := by linarith
  have hβ_z₀ := annulusBarrier_contDiff_and_deriv2 (t₁ := t₁) (t₂ := t₂) ha
    (by linarith [hz₀_int1, hδ]) (by linarith [hz₀_int2, hδ])
  have hlog_z₀ : ContDiffAt ℝ 2 (logLift R u) z₀ := logLift_contDiffAt hR hu hz₀_re_pos
  have hre_cd : ContDiffAt ℝ 2 Complex.re z₀ := Complex.reCLM.contDiff.contDiffAt
  have hβ_comp_z₀ : ContDiffAt ℝ 2 (fun z : ℂ => annulusBarrier t₁ t₂ a z.re) z₀ := by
    change ContDiffAt ℝ 2 ((annulusBarrier t₁ t₂ a) ∘ Complex.re) z₀
    exact hβ_z₀.1.comp z₀ hre_cd
  have hΦ_cd : ContDiffAt ℝ 2 Φ z₀ := hlog_z₀.sub hβ_comp_z₀
  have hlap_nonpos : laplacian Φ z₀ ≤ 0 := laplacian_nonpos_of_isLocalMax hΦ_cd hz₀_lmax
  have hlap_sub : laplacian Φ z₀ = laplacian (logLift R u) z₀ - iteratedDeriv 2 (annulusBarrier t₁ t₂ a) z₀.re := by
    rw [show Φ = fun z => logLift R u z - annulusBarrier t₁ t₂ a z.re from rfl,
      laplacian_sub hlog_z₀ hβ_comp_z₀, laplacian_comp_re hβ_z₀.1]
  have hlap_w := laplacian_logLift hR hu hz₀_re_pos
  have hK_z₀ := hK ((R : ℂ) * Complex.exp (-z₀)) (exp_neg_mem_puncturedDisk hR hz₀_re_pos)
  have hexp_diff : a ^ 2 * Real.exp (2 * logLift R u z₀) - a ^ 2 * Real.exp (2 * annulusBarrier t₁ t₂ a z₀.re) ≤ 0 := by
    have h1 : a ^ 2 ≤ -conformalCurvature u ((R : ℂ) * Complex.exp (-z₀)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * logLift R u z₀)).le
    linarith [hlap_nonpos, hlap_sub, hlap_w, hβ_z₀.2]
  have hexp_le : Real.exp (2 * logLift R u z₀) ≤ Real.exp (2 * annulusBarrier t₁ t₂ a z₀.re) := by
    nlinarith [sq_pos_of_pos ha]
  have hΦz₀_nonpos : Φ z₀ ≤ 0 := by
    have h2le : 2 * logLift R u z₀ ≤ 2 * annulusBarrier t₁ t₂ a z₀.re :=
      Real.exp_le_exp.mp hexp_le
    dsimp only [Φ]
    linarith
  have hc₀_nonpos : c₀ ≤ 0 := hc₀_le.trans hΦz₀_nonpos
  dsimp only [c₀] at hc₀_nonpos
  linarith

lemma logLift_upper_bound {R a : ℝ} (hR : 0 < R) (ha : 0 < a) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ ∞ u (puncturedDisk R))
    (hK : ∀ z ∈ puncturedDisk R, conformalCurvature u z ≤ -a ^ 2)
    {ζ : ℂ} (hζ : 0 < ζ.re) :
    ζ.re * Real.exp (logLift R u ζ) ≤ 1 / a := by
  by_contra hgt
  push Not at hgt
  set E := Real.exp (logLift R u ζ)
  have hE : 0 < E := Real.exp_pos _
  have hdiff : 0 < ζ.re * E - 1 / a := sub_pos.mpr hgt
  set t₁ := min (ζ.re / 2) ((ζ.re * E - 1 / a) / (2 * E))
  have ht₁_pos : 0 < t₁ := lt_min (half_pos hζ) (div_pos hdiff (by positivity))
  have ht₁_lt : t₁ < ζ.re := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hζ)
  set s := ζ.re - t₁
  have hs_pos : 0 < s := sub_pos.mpr ht₁_lt
  have hs_big : 1 / a < s * E := by
    have ht₁_le : t₁ ≤ (ζ.re * E - 1 / a) / (2 * E) := min_le_right _ _
    have hmul : t₁ * E ≤ (ζ.re * E - 1 / a) / 2 := by
      calc t₁ * E ≤ ((ζ.re * E - 1 / a) / (2 * E)) * E := mul_le_mul_of_nonneg_right ht₁_le hE.le
        _ = (ζ.re * E - 1 / a) / 2 := by field_simp [hE.ne']
    linarith [show s * E = ζ.re * E - t₁ * E by dsimp [s]; ring]
  have hgap : 0 < 1 - 1 / (a * s * E) := by
    have h_lt1 : 1 / (a * s * E) < 1 := by
      rw [div_lt_one (by positivity)]
      calc 1 = a * (1 / a) := by field_simp [ha.ne']
        _ < a * (s * E) := mul_lt_mul_of_pos_left hs_big ha
        _ = a * s * E := by ring
    linarith
  set η := min (1 : ℝ) (1 - 1 / (a * s * E))
  have hη : 0 < η := lt_min one_pos hgap
  set L := Real.pi * s / η + 1
  set t₂ := t₁ + L
  have hL_gt : s < L := by
    have hη_le : η ≤ 1 := min_le_left _ _
    have h1 : s ≤ Real.pi * s / 1 := by
      have : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
      nlinarith
    have h2 : Real.pi * s / 1 ≤ Real.pi * s / η :=
      div_le_div_of_nonneg_left (by positivity) hη hη_le
    linarith
  have ht₂_gt : ζ.re < t₂ := by dsimp [t₂]; linarith
  have ht₁₂ : t₁ < t₂ := by dsimp [t₂]; linarith
  have hle_bar := logLift_le_annulusBarrier hR ha hu hK ht₁_pos ht₁₂ ht₁_lt ht₂_gt
  have hexp_bar : E ≤ (Real.pi / (a * (t₂ - t₁))) / Real.sin (Real.pi * (ζ.re - t₁) / (t₂ - t₁)) := by
    have := Real.exp_le_exp.mpr hle_bar
    rwa [annulusBarrier, Real.exp_log (div_pos (div_pos Real.pi_pos (mul_pos ha (sub_pos.mpr ht₁₂)))
      (annulusBarrier_sin_pos ht₁_lt ht₂_gt))] at this
  set x := Real.pi * s / L
  have ht21 : t₂ - t₁ = L := by dsimp [t₂]; ring
  have hL_pos : 0 < L := by positivity
  have hx_pos : 0 < x := div_pos (mul_pos Real.pi_pos hs_pos) hL_pos
  have hx_lt : x < η := by
    dsimp [x]
    rw [div_lt_iff₀ hL_pos]
    calc Real.pi * s = η * (Real.pi * s / η) := by field_simp [hη.ne']
      _ < η * L := mul_lt_mul_of_pos_left (by dsimp [L]; linarith) hη
  have hx_le1 : x ≤ 1 := hx_lt.le.trans (min_le_left _ _)
  have hsin_lb : x * (1 - x ^ 2 / 6) ≤ Real.sin x := by
    have := Real.sin_gt_sub_cube hx_pos
    linarith [show x ^ 3 / 6 = x * (x ^ 2 / 6) by ring]
  have h1x_pos : 0 < 1 - x ^ 2 / 6 := by nlinarith
  have hsin_pos : 0 < Real.sin x := lt_of_lt_of_le (mul_pos hx_pos h1x_pos) hsin_lb
  have hexp_bar' : E ≤ (1 / (a * s)) / (1 - x ^ 2 / 6) := by
    rw [ht21] at hexp_bar
    have hxeq : Real.pi * (ζ.re - t₁) / L = x := by dsimp [x, s]
    rw [hxeq] at hexp_bar
    refine hexp_bar.trans ?_
    rw [div_le_div_iff₀ hsin_pos h1x_pos]
    calc (Real.pi / (a * L)) * (1 - x ^ 2 / 6)
        = (1 / (a * s)) * (x * (1 - x ^ 2 / 6)) := by
            dsimp [x]; field_simp [ha.ne', hs_pos.ne', hL_pos.ne']
      _ ≤ (1 / (a * s)) * Real.sin x := mul_le_mul_of_nonneg_left hsin_lb (by positivity)
  have hx_tight : 1 / (a * s * E) < 1 - x := by
    have h1 : x < 1 - 1 / (a * s * E) := hx_lt.trans_le (min_le_right _ _)
    linarith
  have hx2 : x ^ 2 / 6 ≤ x := by nlinarith
  have h_absurd : 1 / (a * s * E) < 1 - x ^ 2 / 6 := by linarith
  have hmul_lt : 1 / (a * s) < E * (1 - x ^ 2 / 6) := by
    have h_m := mul_lt_mul_of_pos_right h_absurd hE
    have h_eq : (1 / (a * s * E)) * E = 1 / (a * s) := by field_simp [ha.ne', hs_pos.ne', hE.ne']
    linarith [h_eq]
  have hmul_le : E * (1 - x ^ 2 / 6) ≤ 1 / (a * s) := (le_div_iff₀ h1x_pos).mp hexp_bar'
  linarith

lemma exp_u_mul_norm_mul_log_le {R a : ℝ} (hR : 0 < R) (ha : 0 < a) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ ∞ u (puncturedDisk R))
    (hK : ∀ z ∈ puncturedDisk R, conformalCurvature u z ≤ -a ^ 2)
    {z : ℂ} (hz : z ∈ puncturedDisk R) :
    Real.exp (u z) * ‖z‖ * Real.log (R / ‖z‖) ≤ 1 / a := by
  obtain ⟨ζ, hζ, hgz⟩ := exists_exp_neg_eq hR hz
  have hub := logLift_upper_bound hR ha hu hK hζ
  have hre : ζ.re = Real.log (R / ‖z‖) := by
    have hn : ‖z‖ = R * Real.exp (-ζ.re) := by rw [← hgz, norm_mul_exp_neg hR]
    rw [hn]
    have hdiv : R / (R * Real.exp (-ζ.re)) = Real.exp ζ.re := by
      rw [Real.exp_neg]; field_simp [hR.ne']
    rw [hdiv, Real.log_exp]
  have hexp : Real.exp (logLift R u ζ) = Real.exp (u z) * ‖z‖ := by
    rw [exp_logLift_eq hR u ζ, hgz]
  rw [hexp, hre] at hub
  linarith [hub]



end LogLift

/-! ### Module 3A: Completeness implies radial integral divergence -/

section Completeness

open OMA.S_mo_187548

noncomputable def τPath (t₀ T s : ℝ) : ℝ :=
  T + (1 - T) * Real.smoothTransition (3 * s) + (t₀ - 1) * Real.smoothTransition (3 * s - 2)

noncomputable def φPath (θ₀ s : ℝ) : ℝ :=
  θ₀ * Real.smoothTransition (3 * s - 1)

noncomputable def γPath (R t₀ θ₀ T s : ℝ) : ℂ :=
  (R : ℂ) * Complex.exp (-((τPath t₀ T s : ℂ)) + Complex.I * ((φPath θ₀ s : ℂ)))

lemma γPath_contDiff (R t₀ θ₀ T : ℝ) : ContDiff ℝ 1 (γPath R t₀ θ₀ T) := by
  have hτ : ContDiff ℝ 1 (τPath t₀ T) := by
    refine (contDiff_const.add (contDiff_const.mul ?_)).add (contDiff_const.mul ?_)
    · exact Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
    · exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hφ : ContDiff ℝ 1 (φPath θ₀) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hIφ : ContDiff ℝ 1 (fun s : ℝ => Complex.I * (φPath θ₀ s : ℂ)) := by
    simpa [smul_eq_mul] using (Complex.ofRealCLM.contDiff.comp hφ).const_smul Complex.I
  have hexp_arg : ContDiff ℝ 1 (fun s : ℝ => -((τPath t₀ T s : ℂ)) + Complex.I * (φPath θ₀ s : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp hτ).neg.add hIφ
  have hexp_c : ContDiff ℝ 1 (fun s : ℝ => Complex.exp (-((τPath t₀ T s : ℂ)) + Complex.I * (φPath θ₀ s : ℂ))) :=
    ((Complex.contDiff_exp : ContDiff ℂ 1 Complex.exp).restrict_scalars ℝ).comp hexp_arg
  have heq : γPath R t₀ θ₀ T = fun y => (R : ℂ) • Complex.exp (-((τPath t₀ T y : ℂ)) + Complex.I * ((φPath θ₀ y : ℂ))) := by
    ext y; simp [γPath, smul_eq_mul]
  rw [heq]
  exact hexp_c.const_smul (R : ℂ)

lemma τPath_pos {t₀ T s : ℝ} (ht₀ : 0 < t₀) (hT : 1 ≤ T) : 0 < τPath t₀ T s := by
  set α₁ := Real.smoothTransition (3 * s)
  set α₃ := Real.smoothTransition (3 * s - 2)
  have hα₁1 : α₁ ≤ 1 := Real.smoothTransition.le_one _
  have hα₃0 : 0 ≤ α₃ := Real.smoothTransition.nonneg _
  have hα₃1 : α₃ ≤ α₁ := Real.smoothTransition.monotone (by linarith)
  have hid : τPath t₀ T s = (1 - α₁) * T + (α₁ - α₃) * 1 + α₃ * t₀ := by
    dsimp [τPath, α₁, α₃]; ring
  have hge : min 1 t₀ ≤ (1 - α₁) * T + (α₁ - α₃) * 1 + α₃ * t₀ := by
    have h1 : (1 - α₁) * min 1 t₀ ≤ (1 - α₁) * T :=
      mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) hT) (sub_nonneg.mpr hα₁1)
    have h2 : (α₁ - α₃) * min 1 t₀ ≤ (α₁ - α₃) * 1 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hα₃1)
    have h3 : α₃ * min 1 t₀ ≤ α₃ * t₀ :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hα₃0
    linarith
  rw [hid]
  exact lt_of_lt_of_le (lt_min one_pos ht₀) hge

lemma γPath_mapsTo {R t₀ θ₀ T : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hT : 1 ≤ T) :
    MapsTo (γPath R t₀ θ₀ T) (Icc 0 1) (puncturedDisk R) := by
  intro s _
  dsimp [γPath]
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _), ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_exp]
  have hre : (-((τPath t₀ T s : ℂ)) + Complex.I * (φPath θ₀ s : ℂ)).re = -τPath t₀ T s := by simp
  rw [hre]
  have hexp : Real.exp (-τPath t₀ T s) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (τPath_pos ht₀ hT))
  nlinarith

lemma radial_integral_unbounded {R : ℝ} (hR : 0 < R) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ ∞ u (puncturedDisk R)) (hcomp : CompleteAtPuncture R u) :
    ∀ M : ℝ, ∃ T : ℝ, 1 ≤ T ∧ M ≤ ∫ t in (1 : ℝ)..T, Real.exp (logLift R u (t : ℂ)) := by
  obtain ⟨w₀, hw₀_disk, hw₀_comp⟩ := hcomp
  have hw₀_ne : w₀ ≠ 0 := hw₀_disk.1
  have hw₀_lt : ‖w₀‖ < R := hw₀_disk.2
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  set t₀ : ℝ := -Real.log (‖w₀‖ / R)
  have ht₀ : 0 < t₀ := neg_pos.mpr (Real.log_neg (div_pos hw₀_pos hR) ((div_lt_one hR).mpr hw₀_lt))
  set θ₀ : ℝ := Complex.arg w₀
  set C₀ : ℝ := ∫ s in (1 / 3 : ℝ)..1,
    Real.exp (u (γPath R t₀ θ₀ 1 s)) * ‖deriv (γPath R t₀ θ₀ 1) s‖
  intro M
  obtain ⟨δ, hδ_pos, _, hδ_dist⟩ := hw₀_comp (M + C₀)
  set T : ℝ := max 1 (-Real.log (δ / (2 * R)) + 1)
  have hT_ge1 : 1 ≤ T := le_max_left _ _
  have hT_exp : R * Real.exp (-T) < δ := by
    have hle : -Real.log (δ / (2 * R)) + 1 ≤ T := le_max_right _ _
    have hneg : -T ≤ Real.log (δ / (2 * R)) - 1 := by linarith
    have hexp : Real.exp (-T) ≤ Real.exp (Real.log (δ / (2 * R)) - 1) := Real.exp_le_exp.mpr hneg
    have hexp2 : Real.exp (Real.log (δ / (2 * R)) - 1) < Real.exp (Real.log (δ / (2 * R))) :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_log (by positivity)] at hexp2
    have hlt : Real.exp (-T) < δ / (2 * R) := hexp.trans_lt hexp2
    calc R * Real.exp (-T) < R * (δ / (2 * R)) := mul_lt_mul_of_pos_left hlt hR
      _ = δ / 2 := by field_simp [hR.ne']
      _ < δ := half_lt_self hδ_pos
  have hγ0 : γPath R t₀ θ₀ T 0 = (R * Real.exp (-T) : ℂ) := by
    dsimp [γPath, τPath, φPath]
    simp [Real.smoothTransition.zero_of_nonpos, Complex.ofReal_exp]
  have hγ1 : γPath R t₀ θ₀ T 1 = w₀ := by
    dsimp [γPath, τPath, φPath]
    have ha1 : Real.smoothTransition (3 * (1 : ℝ)) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have ha2 : Real.smoothTransition (3 * (1 : ℝ) - 1) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have ha3 : Real.smoothTransition (3 * (1 : ℝ) - 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    rw [ha1, ha2, ha3]
    have harg_eq : -((T + (1 - T) * 1 + (t₀ - 1) * 1 : ℝ) : ℂ) + Complex.I * ((θ₀ * 1 : ℝ) : ℂ) =
        ((-t₀ : ℝ) : ℂ) + (θ₀ : ℂ) * Complex.I := by
      push_cast; ring
    rw [mul_one, show -((T + (1 - T) + (t₀ - 1) * 1 : ℝ) : ℂ) + Complex.I * ((θ₀ * 1 : ℝ) : ℂ) =
      ((-t₀ : ℝ) : ℂ) + (θ₀ : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_add, ← Complex.ofReal_exp]
    dsimp only [t₀]
    rw [neg_neg, Real.exp_log (div_pos hw₀_pos hR)]
    calc (R : ℂ) * ((‖w₀‖ / R : ℝ) * Complex.exp ((θ₀ : ℂ) * Complex.I))
        = ((R : ℂ) * ((‖w₀‖ : ℂ) / (R : ℂ))) * Complex.exp ((θ₀ : ℂ) * Complex.I) := by
            push_cast; ring
      _ = (‖w₀‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) := by
            have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
            rw [mul_div_cancel₀ _ hRc]
      _ = w₀ := Complex.norm_mul_exp_arg_mul_I w₀
  have hγ0_in : γPath R t₀ θ₀ T 0 ∈ puncturedDisk δ := by
    rw [hγ0, ← Complex.ofReal_mul]
    refine ⟨Complex.ofReal_ne_zero.mpr (mul_pos hR (Real.exp_pos _)).ne', ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact hT_exp
  have hdist := hδ_dist _ hγ0_in
  have hcon_le : conformalDistance R u (γPath R t₀ θ₀ T 0) w₀ ≤
      ENNReal.ofReal (conformalPathLength u (γPath R t₀ θ₀ T)) := by
    refine iInf_le_of_le (γPath R t₀ θ₀ T) ?_
    exact iInf_le _ ⟨γPath_contDiff R t₀ θ₀ T, rfl, hγ1, γPath_mapsTo hR ht₀ hT_ge1⟩
  have hlen_ge : M + C₀ ≤ conformalPathLength u (γPath R t₀ θ₀ T) := by
    have hnonneg : 0 ≤ conformalPathLength u (γPath R t₀ θ₀ T) := by
      dsimp only [conformalPathLength]
      apply intervalIntegral.integral_nonneg zero_le_one
      intro s _; positivity
    exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp (hdist.trans hcon_le)
  have htail_eq :
      ∫ s in (1 / 3 : ℝ)..1, Real.exp (u (γPath R t₀ θ₀ T s)) * ‖deriv (γPath R t₀ θ₀ T) s‖ = C₀ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hIoc_eq : uIoc (1 / 3 : ℝ) 1 = Ioc (1 / 3 : ℝ) 1 := uIoc_of_le (by norm_num)
    rw [hIoc_eq]
    filter_upwards with s hs
    have h13 : 1 / 3 < s := hs.1
    have hs1 : ∀ᶠ y in 𝓝 s, γPath R t₀ θ₀ T y = γPath R t₀ θ₀ 1 y := by
      have hopen : IsOpen (Ioi (1 / 3 : ℝ)) := isOpen_Ioi
      refine Filter.Eventually.mono (hopen.mem_nhds h13) fun y hy => ?_
      have h3y : 1 ≤ 3 * y := by linarith
      have ha : Real.smoothTransition (3 * y) = 1 := Real.smoothTransition.one_of_one_le h3y
      dsimp [γPath, τPath, φPath]
      rw [ha]
      simp
    rw [hs1.self_of_nhds, Filter.EventuallyEq.deriv_eq hs1]
  have hhead_eq :
      ∫ s in (0 : ℝ)..(1 / 3 : ℝ), Real.exp (u (γPath R t₀ θ₀ T s)) * ‖deriv (γPath R t₀ θ₀ T) s‖ =
        ∫ t in (1 : ℝ)..T, Real.exp (logLift R u (t : ℂ)) := by
    let α₁ : ℝ → ℝ := fun s => Real.smoothTransition (3 * s)
    let τ_loc : ℝ → ℝ := fun s => T + (1 - T) * α₁ s
    have hα_mono : Monotone α₁ := Real.smoothTransition.monotone.comp (fun _ _ h => by linarith)
    have hτ_nonneg : ∀ s, 0 ≤ deriv α₁ s := fun s => hα_mono.deriv_nonneg (x := s)
    have hα_cd : ContDiff ℝ 1 α₁ := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
    have hτ_deriv : ∀ s, HasDerivAt τ_loc ((1 - T) * deriv α₁ s) s := fun s => by
      have hdα : HasDerivAt α₁ (deriv α₁ s) s := (hα_cd.differentiable one_ne_zero s).hasDerivAt
      simpa [τ_loc] using (hdα.const_mul (1 - T)).const_add T
    have hne : ∀ᵐ s ∂volume, s ≠ (1 / 3 : ℝ) := by
      simp only [ae_iff, not_not]
      exact measure_singleton (1 / 3 : ℝ)
    have h_ae :
        ∫ s in (0 : ℝ)..(1 / 3 : ℝ), Real.exp (u (γPath R t₀ θ₀ T s)) * ‖deriv (γPath R t₀ θ₀ T) s‖ =
          ∫ s in (0 : ℝ)..(1 / 3 : ℝ),
            Real.exp (logLift R u (τ_loc s : ℂ)) * (-((1 - T) * deriv α₁ s)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hIoc_eq : uIoc (0 : ℝ) (1 / 3 : ℝ) = Ioc (0 : ℝ) (1 / 3 : ℝ) := uIoc_of_le (by norm_num)
      rw [hIoc_eq]
      filter_upwards [hne] with s hns hs
      have hs_lt : s < 1 / 3 := lt_of_le_of_ne hs.2 hns
      have hs_nhds : ∀ᶠ y in 𝓝 s, y < 1 / 3 := isOpen_Iio.mem_nhds hs_lt
      have hloc : ∀ᶠ y in 𝓝 s, γPath R t₀ θ₀ T y = ((R * Real.exp (-τ_loc y) : ℝ) : ℂ) := by
        refine hs_nhds.mono fun y hy => ?_
        have h3y1 : 3 * y - 1 ≤ 0 := by linarith
        have h3y2 : 3 * y - 2 ≤ 0 := by linarith
        dsimp [γPath, τPath, φPath, τ_loc, α₁]
        rw [Real.smoothTransition.zero_of_nonpos h3y1, Real.smoothTransition.zero_of_nonpos h3y2]
        simp [Complex.ofReal_exp]
      have hd_real : HasDerivAt (fun y => R * Real.exp (-τ_loc y))
          (R * Real.exp (-τ_loc s) * (-((1 - T) * deriv α₁ s))) s := by
        have h1 := ((Real.hasDerivAt_exp (-τ_loc s)).comp s (hτ_deriv s).neg).const_mul R
        exact h1.congr_deriv (by ring)
      have hd_c : deriv (γPath R t₀ θ₀ T) s =
          ((R * Real.exp (-τ_loc s) * (-((1 - T) * deriv α₁ s)) : ℝ) : ℂ) := by
        rw [Filter.EventuallyEq.deriv_eq hloc]
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hd_real).deriv
      have hval : γPath R t₀ θ₀ T s = ((R * Real.exp (-τ_loc s) : ℝ) : ℂ) := hloc.self_of_nhds
      have hneg_nonneg : 0 ≤ -((1 - T) * deriv α₁ s) := by
        rw [← neg_mul]
        exact mul_nonneg (by linarith) (hτ_nonneg s)
      rw [hval, hd_c, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg hR.le (Real.exp_pos _).le) hneg_nonneg)]
      have hexp_lift : Real.exp (logLift R u (τ_loc s : ℂ)) =
          Real.exp (u ((R * Real.exp (-τ_loc s) : ℝ) : ℂ)) * (R * Real.exp (-τ_loc s)) := by
        rw [exp_logLift_eq hR u (τ_loc s : ℂ)]
        have hcz : (R : ℂ) * Complex.exp (-(τ_loc s : ℂ)) = ((R * Real.exp (-τ_loc s) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]; push_cast; rfl
        rw [hcz, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hR.le (Real.exp_pos _).le)]
      rw [hexp_lift]; ring
    have hτ_d_cont : ContinuousOn (fun s => (1 - T) * deriv α₁ s) (uIcc 0 (1 / 3)) :=
      (continuous_const.mul (hα_cd.continuous_deriv le_rfl)).continuousOn
    have hg_cont : ContinuousOn (fun t : ℝ => Real.exp (logLift R u (t : ℂ))) (τ_loc '' uIcc 0 (1 / 3)) := by
      intro t ht
      rcases ht with ⟨s, hs, rfl⟩
      rw [uIcc_of_le (by norm_num)] at hs
      have hτ_ge1 : 1 ≤ τ_loc s := by
        have ha0 : 0 ≤ α₁ s := Real.smoothTransition.nonneg _
        have ha1 : α₁ s ≤ 1 := Real.smoothTransition.le_one _
        dsimp [τ_loc]
        nlinarith
      have hpos : (0 : ℝ) < (τ_loc s : ℂ).re := by simpa using lt_of_lt_of_le zero_lt_one hτ_ge1
      have hcd : ContDiffAt ℝ 2 (logLift R u) (τ_loc s : ℂ) := logLift_contDiffAt hR hu hpos
      exact ((Real.continuous_exp.continuousAt.comp
        (hcd.continuousAt.comp Complex.continuous_ofReal.continuousAt))).continuousWithinAt
    have hsub := intervalIntegral.integral_comp_mul_deriv'
      (fun s _ => hτ_deriv s) hτ_d_cont hg_cont
    have hτ0 : τ_loc 0 = T := by
      dsimp [τ_loc, α₁]; simp [Real.smoothTransition.zero_of_nonpos]
    have hτ13 : τ_loc (1 / 3) = 1 := by
      dsimp [τ_loc, α₁]
      rw [show 3 * (1 / 3 : ℝ) = 1 by norm_num, Real.smoothTransition.one]
      ring
    rw [hτ0, hτ13] at hsub
    have hneg_eq :
        ∫ s in (0 : ℝ)..(1 / 3 : ℝ), Real.exp (logLift R u (τ_loc s : ℂ)) * (-((1 - T) * deriv α₁ s)) =
          -(∫ s in (0 : ℝ)..(1 / 3 : ℝ), Real.exp (logLift R u (τ_loc s : ℂ)) * ((1 - T) * deriv α₁ s)) := by
      simp_rw [mul_neg, intervalIntegral.integral_neg]
    dsimp only [Function.comp_def] at hsub
    rw [h_ae, hneg_eq, hsub, intervalIntegral.integral_symm, neg_neg]
  have hsplit : conformalPathLength u (γPath R t₀ θ₀ T) =
      (∫ s in (0 : ℝ)..(1 / 3 : ℝ), Real.exp (u (γPath R t₀ θ₀ T s)) * ‖deriv (γPath R t₀ θ₀ T) s‖) +
      (∫ s in (1 / 3 : ℝ)..1, Real.exp (u (γPath R t₀ θ₀ T s)) * ‖deriv (γPath R t₀ θ₀ T) s‖) := by
    have hint1 : IntervalIntegrable (fun s => Real.exp (u (γPath R t₀ θ₀ T s)) * ‖deriv (γPath R t₀ θ₀ T) s‖)
        volume 0 (1 / 3) := by
      refine ContinuousOn.intervalIntegrable ?_
      have hcont_γ : Continuous (γPath R t₀ θ₀ T) := (γPath_contDiff R t₀ θ₀ T).continuous
      have hcont_dγ : Continuous (deriv (γPath R t₀ θ₀ T)) :=
        (γPath_contDiff R t₀ θ₀ T).continuous_deriv le_rfl
      have hu_cont : ContinuousOn (fun s => u (γPath R t₀ θ₀ T s)) (uIcc 0 (1 / 3)) :=
        (hu.continuousOn).comp hcont_γ.continuousOn (fun s hs =>
          γPath_mapsTo hR ht₀ hT_ge1 (by rw [uIcc_of_le (by norm_num)] at hs; constructor <;> linarith [hs.1, hs.2]))
      exact (Real.continuous_exp.comp_continuousOn hu_cont).mul (hcont_dγ.norm.continuousOn)
    have hint2 : IntervalIntegrable (fun s => Real.exp (u (γPath R t₀ θ₀ T s)) * ‖deriv (γPath R t₀ θ₀ T) s‖)
        volume (1 / 3) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      have hcont_γ : Continuous (γPath R t₀ θ₀ T) := (γPath_contDiff R t₀ θ₀ T).continuous
      have hcont_dγ : Continuous (deriv (γPath R t₀ θ₀ T)) :=
        (γPath_contDiff R t₀ θ₀ T).continuous_deriv le_rfl
      have hu_cont : ContinuousOn (fun s => u (γPath R t₀ θ₀ T s)) (uIcc (1 / 3) 1) :=
        (hu.continuousOn).comp hcont_γ.continuousOn (fun s hs =>
          γPath_mapsTo hR ht₀ hT_ge1 (by rw [uIcc_of_le (by norm_num)] at hs; constructor <;> linarith [hs.1, hs.2]))
      exact (Real.continuous_exp.comp_continuousOn hu_cont).mul (hcont_dγ.norm.continuousOn)
    exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  refine ⟨T, hT_ge1, ?_⟩
  linarith [hlen_ge, hsplit, htail_eq, hhead_eq]

lemma exists_large_lower_point {R : ℝ} (hR : 0 < R) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ ∞ u (puncturedDisk R)) (hcomp : CompleteAtPuncture R u)
    {ε T₀ : ℝ} (hε : 0 < ε) (hT₀ : 1 ≤ T₀) :
    ∃ T : ℝ, T₀ ≤ T ∧ -(ε / 5) * T ≤ logLift R u (T : ℂ) := by
  set I₀ := ∫ t in (1 : ℝ)..T₀, Real.exp (logLift R u (t : ℂ))
  set M := I₀ + (5 / ε) * Real.exp (-(ε / 5) * T₀) + 1
  obtain ⟨T₁, hT₁_ge1, hT₁_int⟩ := radial_integral_unbounded hR hu hcomp M
  have hcont_w : ContinuousOn (fun t : ℝ => Real.exp (logLift R u (t : ℂ))) (Ici 1) := by
    intro t ht
    have hpos : (0 : ℝ) < (t : ℂ).re := by simpa using lt_of_lt_of_le zero_lt_one ht
    exact ((Real.continuous_exp.continuousAt.comp
      ((logLift_contDiffAt hR hu hpos).continuousAt.comp Complex.continuous_ofReal.continuousAt))).continuousWithinAt
  have hT₀_lt : T₀ < T₁ := by
    by_contra hle
    push Not at hle
    have hint1 : IntervalIntegrable (fun t : ℝ => Real.exp (logLift R u (t : ℂ))) volume 1 T₁ :=
      (hcont_w.mono (by rw [uIcc_of_le hT₁_ge1]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun t : ℝ => Real.exp (logLift R u (t : ℂ))) volume T₁ T₀ :=
      (hcont_w.mono (by rw [uIcc_of_le hle]; exact fun x hx => hT₁_ge1.trans hx.1)).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hnonneg : 0 ≤ ∫ t in T₁..T₀, Real.exp (logLift R u (t : ℂ)) :=
      intervalIntegral.integral_nonneg hle (fun _ _ => (Real.exp_pos _).le)
    have hpos_rem : 0 < (5 / ε) * Real.exp (-(ε / 5) * T₀) + 1 := by positivity
    linarith [hadd, hnonneg]
  by_contra hnone
  push Not at hnone
  have hint_a : IntervalIntegrable (fun t : ℝ => Real.exp (logLift R u (t : ℂ))) volume 1 T₀ :=
    (hcont_w.mono (by rw [uIcc_of_le hT₀]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hint_b : IntervalIntegrable (fun t : ℝ => Real.exp (logLift R u (t : ℂ))) volume T₀ T₁ :=
    (hcont_w.mono (by rw [uIcc_of_le hT₀_lt.le]; exact fun x hx => hT₀.trans hx.1)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_a hint_b
  have hint_exp : IntervalIntegrable (fun t : ℝ => Real.exp (-(ε / 5) * t)) volume T₀ T₁ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable
  have hle_exp : ∫ t in T₀..T₁, Real.exp (logLift R u (t : ℂ)) ≤
      ∫ t in T₀..T₁, Real.exp (-(ε / 5) * t) := by
    refine intervalIntegral.integral_mono_on hT₀_lt.le hint_b hint_exp (fun t ht => ?_)
    have hlt := hnone t ht.1
    exact (Real.exp_lt_exp.mpr hlt).le
  have hftc : ∫ t in T₀..T₁, Real.exp (-(ε / 5) * t) =
      (5 / ε) * Real.exp (-(ε / 5) * T₀) - (5 / ε) * Real.exp (-(ε / 5) * T₁) := by
    have hder : ∀ t ∈ uIcc T₀ T₁, HasDerivAt (fun s : ℝ => -(5 / ε) * Real.exp (-(ε / 5) * s))
        (Real.exp (-(ε / 5) * t)) t := fun t _ => by
      have h1 := ((Real.hasDerivAt_exp (-(ε / 5) * t)).comp t ((hasDerivAt_id' t).const_mul (-(ε / 5)))).const_mul (-(5 / ε))
      exact h1.congr_deriv (by field_simp [hε.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_exp]
    ring
  have hpos_tail : 0 < (5 / ε) * Real.exp (-(ε / 5) * T₁) := by positivity
  linarith [hT₁_int, hsplit, hle_exp, hftc]

end Completeness

/-! ### Module 3B: Polar mean-value calculus and volume-average Harnack -/

section PolarHarnack

lemma fderiv_fderiv_self_eq {v : ℂ → ℝ} {q w : ℂ} (hv : ContDiffAt ℝ 2 v q) :
    fderiv ℝ (fderiv ℝ v) q w w = iteratedFDeriv ℝ 2 v q (fun _ => w) := by
  rw [← iteratedDeriv_two_dir_eq hv, iteratedDeriv_two_eq_deriv_deriv]
  let l : ℝ → ℂ := fun t => q + (t : ℂ) * w
  have hl : ∀ t : ℝ, HasDerivAt l w t := fun t => by
    simpa [l] using ((hasDerivAt_id' t).ofReal_comp.mul_const w).const_add q
  have hv_ev : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ 2 v y := hv.eventually (by simp)
  have hl_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 v (l t) :=
    ((hl 0).continuousAt).tendsto.eventually (by simpa [l] using hv_ev)
  have hd1 : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (fun s : ℝ => v (l s)) t = fderiv ℝ v (l t) w := by
    refine hl_ev.mono fun t ht => ?_
    have hf : HasFDerivAt v (fderiv ℝ v (l t)) (l t) :=
      (ht.differentiableAt (by norm_num)).hasFDerivAt
    exact (hf.comp_hasDerivAt t (hl t)).deriv
  have hf_cd : ContDiffAt ℝ 1 (fderiv ℝ v) q := hv.fderiv_right (by norm_num)
  have hf_fder : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) q) q :=
    (hf_cd.differentiableAt (by norm_num)).hasFDerivAt
  have hf_d : HasDerivAt (fun t : ℝ => fderiv ℝ v (l t)) (fderiv ℝ (fderiv ℝ v) q w) 0 := by
    have h0 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) q) (l 0) := by simpa [l] using hf_fder
    exact h0.comp_hasDerivAt 0 (hl 0)
  have hclm : HasDerivAt (fun t : ℝ => fderiv ℝ v (l t) w) ((fderiv ℝ (fderiv ℝ v) q w) w) 0 := by
    have hc := hf_d.hasFDerivAt.clm_apply (hasFDerivAt_const w (0 : ℝ))
    simpa [ContinuousLinearMap.comp_apply] using hc.hasDerivAt
  rw [Filter.EventuallyEq.deriv_eq hd1]
  exact hclm.deriv.symm

lemma laplacian_rotate {v : ℂ → ℝ} {q : ℂ} (hv : ContDiffAt ℝ 2 v q) (θ : ℝ) :
    let eθ := Complex.exp ((θ : ℂ) * Complex.I)
    fderiv ℝ (fderiv ℝ v) q eθ eθ +
      fderiv ℝ (fderiv ℝ v) q (Complex.I * eθ) (Complex.I * eθ) = laplacian v q := by
  intro eθ
  rw [fderiv_fderiv_self_eq hv, fderiv_fderiv_self_eq hv,
    ← iteratedDeriv_two_dir_eq (v := eθ) hv,
    ← iteratedDeriv_two_dir_eq (v := Complex.I * eθ) hv]
  let g : ℂ → ℂ := fun z => q + eθ * z
  have hg : ContDiff ℂ 2 g := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hg0 : g 0 = q := by simp [g]
  have hd0 : deriv g 0 = eθ := by
    have h : HasDerivAt g eθ 0 := by
      simpa [g] using ((hasDerivAt_id' (0 : ℂ)).const_mul eθ).const_add q
    exact h.deriv
  have hnorm : ‖deriv g 0‖ = 1 := by
    rw [hd0]
    exact Complex.norm_exp_ofReal_mul_I θ
  have hhol := laplacian_comp_holomorphic (f := v) (g := g) (ζ := 0) (by simpa [hg0] using hv) hg.contDiffAt
  rw [hg0, hnorm, one_pow, one_mul] at hhol
  dsimp only [laplacian] at hhol
  have he1 : (fun t : ℝ => v (g (0 + (t : ℂ)))) = fun t : ℝ => v (q + (t : ℂ) * eθ) := by
    ext t; simp [g, mul_comm]
  have he2 : (fun t : ℝ => v (g (0 + Complex.I * (t : ℂ)))) =
      fun t : ℝ => v (q + (t : ℂ) * (Complex.I * eθ)) := by
    ext t; dsimp [g]; congr 1; ring
  rw [he1, he2] at hhol
  exact hhol

noncomputable def circleAvg (v : ℂ → ℝ) (p : ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, v (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

noncomputable def radFlux (v : ℂ → ℝ) (p : ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi,
    fderiv ℝ v (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp ((θ : ℂ) * Complex.I))

lemma ball_polar_mem {p : ℂ} {R₀ R_big : ℝ} (hR₀ : 0 < R₀) (hR_big : R₀ < R_big) :
    let δ₀ := min (R_big - R₀) R₀ / 2
    0 < δ₀ ∧ ∀ r ∈ Icc (-δ₀) (R₀ + δ₀), ∀ θ : ℝ,
      p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball p R_big := by
  intro δ₀
  have hmin : 0 < min (R_big - R₀) R₀ := lt_min (sub_pos.mpr hR_big) hR₀
  have hδ₀ : 0 < δ₀ := half_pos hmin
  have hδ₀_lt : δ₀ < min (R_big - R₀) R₀ := half_lt_self hmin
  have hδ₀_1 : δ₀ < R_big - R₀ := lt_of_lt_of_le hδ₀_lt (min_le_left _ _)
  have hδ₀_2 : δ₀ < R₀ := lt_of_lt_of_le hδ₀_lt (min_le_right _ _)
  refine ⟨hδ₀, fun r hr θ => ?_⟩
  rw [Metric.mem_ball, dist_self_add_left]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  have habs : |r| ≤ R₀ + δ₀ := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
  linarith

private lemma pi_neg_le_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
private lemma uIoc_neg_pi_pi : Ι (-Real.pi) Real.pi = Ioc (-Real.pi) Real.pi := uIoc_of_le pi_neg_le_pi
private lemma uIcc_neg_pi_pi : uIcc (-Real.pi) Real.pi = Icc (-Real.pi) Real.pi := uIcc_of_le pi_neg_le_pi

private lemma slice_continuousOn {a b : ℝ} {H : ℝ → ℝ → ℝ}
    (hH : ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2) (Icc a b ×ˢ Icc (-Real.pi) Real.pi))
    {ρ : ℝ} (hρ : ρ ∈ Icc a b) :
    ContinuousOn (H ρ) (Icc (-Real.pi) Real.pi) :=
  hH.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hθ => ⟨hρ, hθ⟩)

private lemma slice_intervalIntegrable {a b : ℝ} {H : ℝ → ℝ → ℝ}
    (hH : ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2) (Icc a b ×ˢ Icc (-Real.pi) Real.pi))
    {ρ : ℝ} (hρ : ρ ∈ Icc a b) :
    IntervalIntegrable (H ρ) volume (-Real.pi) Real.pi := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_neg_pi_pi]
  exact slice_continuousOn hH hρ

private lemma slice_aestronglyMeasurable {a b : ℝ} {H : ℝ → ℝ → ℝ}
    (hH : ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2) (Icc a b ×ˢ Icc (-Real.pi) Real.pi))
    {ρ : ℝ} (hρ : ρ ∈ Icc a b) :
    AEStronglyMeasurable (H ρ) (volume.restrict (Ι (-Real.pi) Real.pi)) := by
  have hc : ContinuousOn (H ρ) (Ι (-Real.pi) Real.pi) :=
    (slice_continuousOn hH hρ).mono (by rw [uIoc_neg_pi_pi]; exact Ioc_subset_Icc_self)
  exact hc.aestronglyMeasurable measurableSet_uIoc

private lemma parametric_intervalIntegral_continuousOn {a b : ℝ} {H : ℝ → ℝ → ℝ}
    (hH : ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2) (Icc a b ×ˢ Icc (-Real.pi) Real.pi)) :
    ContinuousOn (fun ρ => ∫ θ in (-Real.pi)..Real.pi, H ρ θ) (Icc a b) := by
  intro ρ₀ hρ₀
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ => M) ?_ ?_ intervalIntegrable_const ?_
  · exact eventually_nhdsWithin_of_forall fun ρ hρ => slice_aestronglyMeasurable hH hρ
  · refine eventually_nhdsWithin_of_forall fun ρ hρ => Filter.Eventually.of_forall fun θ hθ => ?_
    rw [uIoc_neg_pi_pi] at hθ
    exact hM (ρ, θ) ⟨hρ, Ioc_subset_Icc_self hθ⟩
  · refine Filter.Eventually.of_forall fun θ hθ => ?_
    rw [uIoc_neg_pi_pi] at hθ
    have hc : ContinuousOn (fun ρ => H ρ θ) (Icc a b) :=
      hH.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun ρ hρ => ⟨hρ, Ioc_subset_Icc_self hθ⟩)
    exact hc ρ₀ hρ₀

lemma hasDerivAt_circleAvg {v : ℂ → ℝ} {p : ℂ} {R₀ R_big : ℝ}
    (hR₀ : 0 < R₀) (hR_big : R₀ < R_big) (hv : ContDiffOn ℝ 2 v (Metric.ball p R_big)) :
    ∀ r ∈ Icc 0 R₀, HasDerivAt (circleAvg v p) (radFlux v p r) r := by
  intro r hr
  set δ₀ : ℝ := min (R_big - R₀) R₀ / 2
  have hpm := ball_polar_mem (p := p) hR₀ hR_big
  have hδ₀ : 0 < δ₀ := hpm.1
  have hmem : ∀ ρ ∈ Icc (-δ₀) (R₀ + δ₀), ∀ θ : ℝ,
      p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball p R_big := hpm.2
  let F : ℝ → ℝ → ℝ := fun ρ θ => v (p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  let F' : ℝ → ℝ → ℝ := fun ρ θ =>
    fderiv ℝ v (p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp ((θ : ℂ) * Complex.I))
  have hmap : Continuous (fun q : ℝ × ℝ => p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) := by
    fun_prop
  have hmap_sub : MapsTo (fun q : ℝ × ℝ => p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I))
      (Icc (-δ₀) (R₀ + δ₀) ×ˢ Icc (-Real.pi) Real.pi) (Metric.ball p R_big) :=
    fun q hq => hmem q.1 hq.1 q.2
  have hF_cont : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Icc (-δ₀) (R₀ + δ₀) ×ˢ Icc (-Real.pi) Real.pi) :=
    hv.continuousOn.comp hmap.continuousOn hmap_sub
  have hF'_cont : ContinuousOn (fun q : ℝ × ℝ => F' q.1 q.2) (Icc (-δ₀) (R₀ + δ₀) ×ˢ Icc (-Real.pi) Real.pi) := by
    have hf_cont : ContinuousOn (fderiv ℝ v) (Metric.ball p R_big) := fun x hx =>
      ((hv.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
    have hf_comp := hf_cont.comp hmap.continuousOn hmap_sub
    have he_cont : Continuous (fun q : ℝ × ℝ => Complex.exp ((q.2 : ℂ) * Complex.I)) := by fun_prop
    exact hf_comp.clm_apply he_cont.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  let s : Set ℝ := Ioo (-δ₀) (R₀ + δ₀)
  have hs : s ∈ 𝓝 r := isOpen_Ioo.mem_nhds ⟨by linarith [hr.1, hδ₀], by linarith [hr.2, hδ₀]⟩
  have hr_mem : r ∈ Icc (-δ₀) (R₀ + δ₀) := ⟨by linarith [hr.1, hδ₀], by linarith [hr.2, hδ₀]⟩
  have hF_meas : ∀ᶠ ρ in 𝓝 r, AEStronglyMeasurable (F ρ) (volume.restrict (Ι (-Real.pi) Real.pi)) :=
    Filter.Eventually.mono hs fun ρ hρ => slice_aestronglyMeasurable hF_cont ⟨hρ.1.le, hρ.2.le⟩
  have hF_int : IntervalIntegrable (F r) volume (-Real.pi) Real.pi :=
    slice_intervalIntegrable hF_cont hr_mem
  have hF'_meas : AEStronglyMeasurable (F' r) (volume.restrict (Ι (-Real.pi) Real.pi)) :=
    slice_aestronglyMeasurable hF'_cont hr_mem
  have hbound : ∀ᵐ θ ∂volume, θ ∈ Ι (-Real.pi) Real.pi → ∀ ρ ∈ s, ‖F' ρ θ‖ ≤ M := by
    filter_upwards with θ hθ ρ hρ
    rw [uIoc_neg_pi_pi] at hθ
    exact hM (ρ, θ) ⟨⟨hρ.1.le, hρ.2.le⟩, Ioc_subset_Icc_self hθ⟩
  have hdiff : ∀ᵐ θ ∂volume, θ ∈ Ι (-Real.pi) Real.pi → ∀ ρ ∈ s,
      HasDerivAt (fun x => F x θ) (F' ρ θ) ρ := by
    filter_upwards with θ _ ρ hρ
    have hm : p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball p R_big :=
      hmem ρ ⟨hρ.1.le, hρ.2.le⟩ θ
    have hvd := ((hv.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).differentiableAt (by norm_num)).hasFDerivAt
    have hpath : HasDerivAt (fun x : ℝ => p + (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I)) ρ := by
      simpa using ((hasDerivAt_id' ρ).ofReal_comp.mul_const (Complex.exp ((θ : ℂ) * Complex.I))).const_add p
    exact hvd.comp_hasDerivAt ρ hpath
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas hbound intervalIntegrable_const hdiff).2

private lemma hasDerivAt_radial_G {v : ℂ → ℝ} {p eθ : ℂ} {ρ : ℝ}
    (hv : ContDiffAt ℝ 2 v (p + (ρ : ℂ) * eθ)) :
    HasDerivAt (fun x : ℝ => x * fderiv ℝ v (p + (x : ℂ) * eθ) eθ)
      (fderiv ℝ v (p + (ρ : ℂ) * eθ) eθ +
        ρ * fderiv ℝ (fderiv ℝ v) (p + (ρ : ℂ) * eθ) eθ eθ) ρ := by
  have hf_cd : ContDiffAt ℝ 1 (fderiv ℝ v) (p + (ρ : ℂ) * eθ) :=
    hv.fderiv_right (m := 1) (by norm_num)
  have hf_d : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) (p + (ρ : ℂ) * eθ))
      (p + (ρ : ℂ) * eθ) :=
    (hf_cd.differentiableAt (by norm_num)).hasFDerivAt
  have hpath : HasDerivAt (fun x : ℝ => p + (x : ℂ) * eθ) eθ ρ := by
    simpa using ((hasDerivAt_id' ρ).ofReal_comp.mul_const eθ).const_add p
  have hd_clm : HasDerivAt (fun x : ℝ => fderiv ℝ v (p + (x : ℂ) * eθ) eθ)
      (fderiv ℝ (fderiv ℝ v) (p + (ρ : ℂ) * eθ) eθ eθ) ρ :=
    (ContinuousLinearMap.apply ℝ ℝ eθ).hasFDerivAt.comp_hasDerivAt ρ (hf_d.comp_hasDerivAt ρ hpath)
  have hmul := (hasDerivAt_id' ρ).mul hd_clm
  exact hmul.congr_deriv (by ring)

private lemma hasDerivAt_angular_B {v : ℂ → ℝ} {p : ℂ} {r θ : ℝ}
    (hv : ContDiffAt ℝ 2 v (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :
    HasDerivAt
      (fun t : ℝ => fderiv ℝ v (p + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)))
      (r * fderiv ℝ (fderiv ℝ v) (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) -
        fderiv ℝ v (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp ((θ : ℂ) * Complex.I))) θ := by
  have hf_cd : ContDiffAt ℝ 1 (fderiv ℝ v) (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    hv.fderiv_right (m := 1) (by norm_num)
  have hf_d : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    (hf_cd.differentiableAt (by norm_num)).hasFDerivAt
  have hd_exp : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
    have hl : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
      simpa using (hasDerivAt_id' θ).ofReal_comp.mul_const Complex.I
    have h2 := ((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hl
    exact h2.congr_deriv (by simp [smul_eq_mul, mul_comm])
  have hd_p : HasDerivAt (fun t : ℝ => p + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      ((r : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) θ :=
    (hd_exp.const_mul (r : ℂ)).const_add p
  have hd_f : HasDerivAt (fun t : ℝ => fderiv ℝ v (p + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
      (fderiv ℝ (fderiv ℝ v) (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        ((r : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))) θ :=
    hf_d.comp_hasDerivAt θ hd_p
  have hd_v : HasDerivAt (fun t : ℝ => Complex.I * Complex.exp ((t : ℂ) * Complex.I))
      (-(Complex.exp ((θ : ℂ) * Complex.I))) θ :=
    (hd_exp.const_mul Complex.I).congr_deriv (by
      calc Complex.I * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))
          = (Complex.I * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by ring
        _ = -Complex.exp ((θ : ℂ) * Complex.I) := by simp [Complex.I_mul_I])
  refine (hd_f.clm_apply hd_v).congr_deriv ?_
  have heq_s : (r : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) =
      r • (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by rw [Complex.real_smul]
  rw [heq_s, map_smul, smul_apply, smul_eq_mul, map_neg]
  ring

private lemma integral_angular_B_zero {v : ℂ → ℝ} {p : ℂ} {R₀ R_big r : ℝ}
    (hR₀ : 0 < R₀) (hR_big : R₀ < R_big) (hv : ContDiffOn ℝ 2 v (Metric.ball p R_big))
    (hr : r ∈ Icc 0 R₀) :
    ∫ θ in (-Real.pi)..Real.pi,
      (r * fderiv ℝ (fderiv ℝ v) (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) -
        fderiv ℝ v (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp ((θ : ℂ) * Complex.I))) = 0 := by
  set δ₀ : ℝ := min (R_big - R₀) R₀ / 2
  have hpm := ball_polar_mem (p := p) hR₀ hR_big
  have hδ₀ : 0 < δ₀ := hpm.1
  have hmem : ∀ ρ ∈ Icc (-δ₀) (R₀ + δ₀), ∀ θ : ℝ,
      p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball p R_big := hpm.2
  have hr_mem : r ∈ Icc (-δ₀) (R₀ + δ₀) := ⟨by linarith [hr.1, hδ₀], by linarith [hr.2, hδ₀]⟩
  have hf_cont : ContinuousOn (fderiv ℝ v) (Metric.ball p R_big) := fun x hx =>
    ((hv.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hf2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (Metric.ball p R_big) := fun x hx =>
    (((hv.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  let B : ℝ → ℝ := fun θ =>
    fderiv ℝ v (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))
  let B' : ℝ → ℝ := fun θ =>
    r * fderiv ℝ (fderiv ℝ v) (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) -
      fderiv ℝ v (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp ((θ : ℂ) * Complex.I))
  have hB_deriv : ∀ θ ∈ uIcc (-Real.pi) Real.pi, HasDerivAt B (B' θ) θ := fun θ _ =>
    hasDerivAt_angular_B (hv.contDiffAt (Metric.isOpen_ball.mem_nhds (hmem r hr_mem θ)))
  have hB'_int : IntervalIntegrable B' volume (-Real.pi) Real.pi := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_neg_pi_pi]
    have hpath_c : Continuous (fun θ : ℝ => p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
    have hm_set : MapsTo (fun θ : ℝ => p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Icc (-Real.pi) Real.pi) (Metric.ball p R_big) := fun θ _ =>
      hmem r hr_mem θ
    have hc1 := hf_cont.comp hpath_c.continuousOn hm_set
    have hc2 := hf2_cont.comp hpath_c.continuousOn hm_set
    have he1 : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
    have he2 : Continuous (fun θ : ℝ => Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
    exact (continuousOn_const.mul ((hc2.clm_apply he2.continuousOn).clm_apply he2.continuousOn)).sub
      (hc1.clm_apply he1.continuousOn)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv hB'_int]
  have hper : Complex.exp ((Real.pi : ℂ) * Complex.I) = Complex.exp ((-Real.pi : ℂ) * Complex.I) := by
    simp [Complex.exp_pi_mul_I, Complex.exp_neg_pi_mul_I]
  dsimp [B]
  rw [Complex.ofReal_neg, hper, sub_self]

lemma hasDerivAt_mul_radFlux {v : ℂ → ℝ} {p : ℂ} {R₀ R_big : ℝ}
    (hR₀ : 0 < R₀) (hR_big : R₀ < R_big) (hv : ContDiffOn ℝ 2 v (Metric.ball p R_big)) :
    ∀ r ∈ Icc 0 R₀,
      HasDerivAt (fun ρ => ρ * radFlux v p ρ)
        (r * ∫ θ in (-Real.pi)..Real.pi, laplacian v (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) r := by
  intro r hr
  set δ₀ : ℝ := min (R_big - R₀) R₀ / 2
  have hpm := ball_polar_mem (p := p) hR₀ hR_big
  have hδ₀ : 0 < δ₀ := hpm.1
  have hmem : ∀ ρ ∈ Icc (-δ₀) (R₀ + δ₀), ∀ θ : ℝ,
      p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball p R_big := hpm.2
  let G : ℝ → ℝ → ℝ := fun ρ θ =>
    ρ * fderiv ℝ v (p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp ((θ : ℂ) * Complex.I))
  let G' : ℝ → ℝ → ℝ := fun ρ θ =>
    fderiv ℝ v (p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp ((θ : ℂ) * Complex.I)) +
      ρ * fderiv ℝ (fderiv ℝ v) (p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp ((θ : ℂ) * Complex.I))
  have hmap_cont : Continuous (fun q : ℝ × ℝ => p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) := by
    fun_prop
  have hmap_sub : MapsTo (fun q : ℝ × ℝ => p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I))
      (Icc (-δ₀) (R₀ + δ₀) ×ˢ Icc (-Real.pi) Real.pi) (Metric.ball p R_big) :=
    fun q hq => hmem q.1 hq.1 q.2
  have hf_cont : ContinuousOn (fderiv ℝ v) (Metric.ball p R_big) := fun x hx =>
    ((hv.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hf2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (Metric.ball p R_big) := fun x hx =>
    (((hv.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hG_cont : ContinuousOn (fun q : ℝ × ℝ => G q.1 q.2) (Icc (-δ₀) (R₀ + δ₀) ×ˢ Icc (-Real.pi) Real.pi) := by
    have hc1 := hf_cont.comp hmap_cont.continuousOn hmap_sub
    have he : Continuous (fun q : ℝ × ℝ => Complex.exp ((q.2 : ℂ) * Complex.I)) := by fun_prop
    exact continuous_fst.continuousOn.mul (hc1.clm_apply he.continuousOn)
  have hG'_cont : ContinuousOn (fun q : ℝ × ℝ => G' q.1 q.2) (Icc (-δ₀) (R₀ + δ₀) ×ˢ Icc (-Real.pi) Real.pi) := by
    have hc1 := hf_cont.comp hmap_cont.continuousOn hmap_sub
    have hc2 := hf2_cont.comp hmap_cont.continuousOn hmap_sub
    have he : Continuous (fun q : ℝ × ℝ => Complex.exp ((q.2 : ℂ) * Complex.I)) := by fun_prop
    exact (hc1.clm_apply he.continuousOn).add
      (continuous_fst.continuousOn.mul ((hc2.clm_apply he.continuousOn).clm_apply he.continuousOn))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG'_cont
  let s : Set ℝ := Ioo (-δ₀) (R₀ + δ₀)
  have hs : s ∈ 𝓝 r := isOpen_Ioo.mem_nhds ⟨by linarith [hr.1, hδ₀], by linarith [hr.2, hδ₀]⟩
  have hr_mem : r ∈ Icc (-δ₀) (R₀ + δ₀) := ⟨by linarith [hr.1, hδ₀], by linarith [hr.2, hδ₀]⟩
  have hG_meas : ∀ᶠ ρ in 𝓝 r, AEStronglyMeasurable (G ρ) (volume.restrict (Ι (-Real.pi) Real.pi)) :=
    Filter.Eventually.mono hs fun ρ hρ => slice_aestronglyMeasurable hG_cont ⟨hρ.1.le, hρ.2.le⟩
  have hG_int : IntervalIntegrable (G r) volume (-Real.pi) Real.pi :=
    slice_intervalIntegrable hG_cont hr_mem
  have hG'_meas : AEStronglyMeasurable (G' r) (volume.restrict (Ι (-Real.pi) Real.pi)) :=
    slice_aestronglyMeasurable hG'_cont hr_mem
  have hbound : ∀ᵐ θ ∂volume, θ ∈ Ι (-Real.pi) Real.pi → ∀ ρ ∈ s, ‖G' ρ θ‖ ≤ M := by
    filter_upwards with θ hθ ρ hρ
    rw [uIoc_neg_pi_pi] at hθ
    exact hM (ρ, θ) ⟨⟨hρ.1.le, hρ.2.le⟩, Ioc_subset_Icc_self hθ⟩
  have hdiff : ∀ᵐ θ ∂volume, θ ∈ Ι (-Real.pi) Real.pi → ∀ ρ ∈ s,
      HasDerivAt (fun x => G x θ) (G' ρ θ) ρ := by
    filter_upwards with θ _ ρ hρ
    have hm : p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball p R_big :=
      hmem ρ ⟨hρ.1.le, hρ.2.le⟩ θ
    exact hasDerivAt_radial_G (hv.contDiffAt (Metric.isOpen_ball.mem_nhds hm))
  have hderiv_I := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hG_meas hG_int
    hG'_meas hbound intervalIntegrable_const hdiff
  have heq_fn : (fun ρ => ρ * radFlux v p ρ) = fun ρ => ∫ θ in (-Real.pi)..Real.pi, G ρ θ := by
    ext ρ; dsimp [radFlux, G]; rw [← intervalIntegral.integral_const_mul]
  let B' : ℝ → ℝ := fun θ =>
    r * fderiv ℝ (fderiv ℝ v) (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) -
      fderiv ℝ v (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp ((θ : ℂ) * Complex.I))
  have hB'_int : IntervalIntegrable B' volume (-Real.pi) Real.pi := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_neg_pi_pi]
    have hpath_c : Continuous (fun θ : ℝ => p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
    have hm_set : MapsTo (fun θ : ℝ => p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Icc (-Real.pi) Real.pi) (Metric.ball p R_big) := fun θ _ =>
      hmem r hr_mem θ
    have hc1 := hf_cont.comp hpath_c.continuousOn hm_set
    have hc2 := hf2_cont.comp hpath_c.continuousOn hm_set
    have he1 : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
    have he2 : Continuous (fun θ : ℝ => Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
    exact (continuousOn_const.mul ((hc2.clm_apply he2.continuousOn).clm_apply he2.continuousOn)).sub
      (hc1.clm_apply he1.continuousOn)
  have hB_zero : ∫ θ in (-Real.pi)..Real.pi, B' θ = 0 :=
    integral_angular_B_zero hR₀ hR_big hv hr
  have hsum : (∫ θ in (-Real.pi)..Real.pi, G' r θ) =
      r * ∫ θ in (-Real.pi)..Real.pi, laplacian v (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hadd := intervalIntegral.integral_add hderiv_I.1 hB'_int
    rw [hB_zero, add_zero] at hadd
    rw [← hadd, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with θ _
    have hm : p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball p R_big :=
      hmem r hr_mem θ
    have hrot := laplacian_rotate (hv.contDiffAt (Metric.isOpen_ball.mem_nhds hm)) θ
    dsimp only [G', B'] at *
    rw [← hrot]
    ring
  rw [heq_fn, ← hsum]
  exact hderiv_I.2

lemma circleAvg_zero (v : ℂ → ℝ) (p : ℂ) : circleAvg v p 0 = 2 * Real.pi * v p := by
  dsimp [circleAvg]
  simp only [zero_mul, add_zero, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma laplacian_continuousOn_ball {v : ℂ → ℝ} {p : ℂ} {R_big : ℝ}
    (hv : ContDiffOn ℝ 2 v (Metric.ball p R_big)) :
    ContinuousOn (laplacian v) (Metric.ball p R_big) := by
  have hf2 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (Metric.ball p R_big) := fun x hx =>
    (((hv.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hc_sum : ContinuousOn (fun q : ℂ =>
      fderiv ℝ (fderiv ℝ v) q 1 1 + fderiv ℝ (fderiv ℝ v) q Complex.I Complex.I)
      (Metric.ball p R_big) :=
    ((hf2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((hf2.clm_apply continuousOn_const).clm_apply continuousOn_const)
  refine hc_sum.congr (fun q hq => ?_)
  have hrot := laplacian_rotate (hv.contDiffAt (Metric.isOpen_ball.mem_nhds hq)) 0
  simpa using hrot.symm

lemma mul_radFlux_eq_integral {v : ℂ → ℝ} {p : ℂ} {R₀ R_big : ℝ}
    (hR₀ : 0 < R₀) (hR_big : R₀ < R_big) (hv : ContDiffOn ℝ 2 v (Metric.ball p R_big))
    {r : ℝ} (hr : r ∈ Icc 0 R₀) :
    r * radFlux v p r = ∫ ρ in (0 : ℝ)..r,
      ρ * ∫ θ in (-Real.pi)..Real.pi, laplacian v (p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  set δ₀ : ℝ := min (R_big - R₀) R₀ / 2
  have hpm := ball_polar_mem (p := p) hR₀ hR_big
  have hδ₀ : 0 < δ₀ := hpm.1
  have hmem : ∀ ρ ∈ Icc (-δ₀) (R₀ + δ₀), ∀ θ : ℝ,
      p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball p R_big := hpm.2
  have hlap_cont := laplacian_continuousOn_ball hv
  have hint : IntervalIntegrable (fun ρ => ρ * ∫ θ in (-Real.pi)..Real.pi,
      laplacian v (p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) volume 0 r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hr.1]
    refine continuousOn_id.mul ?_
    have hc_prod : ContinuousOn (fun q : ℝ × ℝ => laplacian v (p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)))
        (Icc 0 r ×ˢ Icc (-Real.pi) Real.pi) := by
      have hmap : Continuous (fun q : ℝ × ℝ => p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) := by fun_prop
      have hsub : MapsTo (fun q : ℝ × ℝ => p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I))
          (Icc 0 r ×ˢ Icc (-Real.pi) Real.pi) (Metric.ball p R_big) := fun q hq =>
        hmem q.1 ⟨by linarith [hq.1.1, hδ₀], by linarith [hq.1.2, hr.2, hδ₀]⟩ q.2
      exact hlap_cont.comp hmap.continuousOn hsub
    exact parametric_intervalIntegral_continuousOn hc_prod
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ρ hρ => hasDerivAt_mul_radFlux hR₀ hR_big hv ρ (by rw [uIcc_of_le hr.1] at hρ; exact ⟨hρ.1, hρ.2.trans hr.2⟩))
    hint
  simp only [zero_mul, sub_zero] at hftc
  exact hftc.symm

private lemma intervalIntegral_nonpos {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (h : ∀ x ∈ Icc a b, f x ≤ 0) :
    ∫ x in a..b, f x ≤ 0 := by
  have hle := intervalIntegral.integral_mono_on hab hf intervalIntegrable_const h
  simpa using hle

private lemma intervalIntegral_id_zero (b : ℝ) : ∫ x in (0 : ℝ)..b, x = b ^ 2 / 2 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) b, HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := fun x _ =>
    ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 b)
  simpa using hftc

private lemma intervalIntegral_cube_zero (b : ℝ) : ∫ x in (0 : ℝ)..b, x ^ 3 = b ^ 4 / 4 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) b, HasDerivAt (fun t : ℝ => t ^ 4 / 4) (x ^ 3) x := fun x _ =>
    ((hasDerivAt_pow 4 x).div_const 4).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow 3).intervalIntegrable 0 b)
  simpa using hftc

lemma circleAvg_continuousOn {v : ℂ → ℝ} {p : ℂ} {R₀ R_big : ℝ}
    (hR₀ : 0 < R₀) (hR_big : R₀ < R_big) (hv : ContDiffOn ℝ 2 v (Metric.ball p R_big)) :
    ContinuousOn (circleAvg v p) (Icc 0 R₀) := fun r hr =>
  (hasDerivAt_circleAvg hR₀ hR_big hv r hr).continuousAt.continuousWithinAt

lemma circleAvg_le_center {v : ℂ → ℝ} {p : ℂ} {R₀ R_big : ℝ}
    (hR₀ : 0 < R₀) (hR_big : R₀ < R_big) (hv : ContDiffOn ℝ 2 v (Metric.ball p R_big))
    (hlap : ∀ q ∈ Metric.ball p R_big, laplacian v q ≤ 0) :
    ∫ r in (0 : ℝ)..R₀, r * circleAvg v p r ≤ Real.pi * R₀ ^ 2 * v p := by
  have hpm := ball_polar_mem (p := p) hR₀ hR_big
  have hδ₀ : 0 < min (R_big - R₀) R₀ / 2 := hpm.1
  have hlap_cont := laplacian_continuousOn_ball hv
  have hflux_nonpos : ∀ r ∈ Icc 0 R₀, r * radFlux v p r ≤ 0 := by
    intro r hr
    rw [mul_radFlux_eq_integral hR₀ hR_big hv hr]
    have hc_prod : ContinuousOn (fun q : ℝ × ℝ => laplacian v (p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)))
        (Icc 0 r ×ˢ Icc (-Real.pi) Real.pi) := by
      have hmap : Continuous (fun q : ℝ × ℝ => p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) := by fun_prop
      exact hlap_cont.comp hmap.continuousOn fun q hq =>
        hpm.2 q.1 ⟨by linarith [hq.1.1, hδ₀], by linarith [hq.1.2, hr.2, hδ₀]⟩ q.2
    have hint_outer : IntervalIntegrable (fun ρ => ρ * ∫ θ in (-Real.pi)..Real.pi,
        laplacian v (p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) volume 0 r := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hr.1]
      exact continuousOn_id.mul (parametric_intervalIntegral_continuousOn hc_prod)
    refine intervalIntegral_nonpos hr.1 hint_outer fun ρ hρ => ?_
    refine mul_nonpos_of_nonneg_of_nonpos hρ.1 ?_
    exact intervalIntegral_nonpos pi_neg_le_pi
      (slice_intervalIntegrable (H := fun ρ θ => laplacian v (p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        hc_prod hρ)
      fun θ _ => hlap _ (hpm.2 ρ ⟨by linarith [hρ.1, hδ₀], by linarith [hρ.2, hr.2, hδ₀]⟩ θ)
  have havg_anti : AntitoneOn (circleAvg v p) (Icc 0 R₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := radFlux v p) (convex_Icc 0 R₀)
      (circleAvg_continuousOn hR₀ hR_big hv) ?_ ?_
    · rw [interior_Icc]
      exact fun r hr => (hasDerivAt_circleAvg hR₀ hR_big hv r ⟨hr.1.le, hr.2.le⟩).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun r hr => nonpos_of_mul_nonpos_right (hflux_nonpos r ⟨hr.1.le, hr.2.le⟩) hr.1
  have havg_le : ∀ r ∈ Icc 0 R₀, circleAvg v p r ≤ 2 * Real.pi * v p := fun r hr => by
    calc circleAvg v p r ≤ circleAvg v p 0 := havg_anti ⟨le_rfl, hR₀.le⟩ hr hr.1
      _ = 2 * Real.pi * v p := circleAvg_zero v p
  have hc_avg := circleAvg_continuousOn hR₀ hR_big hv
  have hint1 : IntervalIntegrable (fun r => r * circleAvg v p r) volume 0 R₀ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hR₀.le]
    exact continuousOn_id.mul hc_avg
  have hint2 : IntervalIntegrable (fun r => r * (2 * Real.pi * v p)) volume 0 R₀ :=
    (by fun_prop : Continuous fun r : ℝ => r * (2 * Real.pi * v p)).intervalIntegrable 0 R₀
  have hmono := intervalIntegral.integral_mono_on hR₀.le hint1 hint2
    fun r hr => mul_le_mul_of_nonneg_left (havg_le r hr) hr.1
  have hrhs : ∫ r in (0 : ℝ)..R₀, r * (2 * Real.pi * v p) = Real.pi * R₀ ^ 2 * v p := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral_id_zero]
    ring
  exact hmono.trans_eq hrhs

lemma center_le_circleAvg {v : ℂ → ℝ} {p : ℂ} {R₀ R_big A : ℝ}
    (hR₀ : 0 < R₀) (hR_big : R₀ < R_big) (hv : ContDiffOn ℝ 2 v (Metric.ball p R_big))
    (hlap : ∀ q ∈ Metric.ball p R_big, -A ≤ laplacian v q) :
    Real.pi * R₀ ^ 2 * v p - Real.pi * A / 8 * R₀ ^ 4 ≤ ∫ r in (0 : ℝ)..R₀, r * circleAvg v p r := by
  have hpm := ball_polar_mem (p := p) hR₀ hR_big
  have hδ₀ : 0 < min (R_big - R₀) R₀ / 2 := hpm.1
  have hlap_cont := laplacian_continuousOn_ball hv
  have hflux_lb : ∀ r ∈ Ioc 0 R₀, -(Real.pi * A * r) ≤ radFlux v p r := by
    intro r hr
    have hmul : -(Real.pi * A * r ^ 2) ≤ r * radFlux v p r := by
      rw [mul_radFlux_eq_integral hR₀ hR_big hv ⟨hr.1.le, hr.2⟩]
      have hconst : ∀ ρ ∈ Icc 0 r, -(2 * Real.pi * A) * ρ ≤
          ρ * ∫ θ in (-Real.pi)..Real.pi, laplacian v (p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        intro ρ hρ
        rw [mul_comm (-(2 * Real.pi * A)) ρ]
        refine mul_le_mul_of_nonneg_left ?_ hρ.1
        have hc_θ : ContinuousOn (fun θ : ℝ => laplacian v (p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            (uIcc (-Real.pi) Real.pi) := by
          rw [uIcc_neg_pi_pi]
          have hpath : Continuous (fun θ : ℝ => p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
          exact hlap_cont.comp hpath.continuousOn fun θ _ =>
            hpm.2 ρ ⟨by linarith [hρ.1, hδ₀], by linarith [hρ.2, hr.2, hδ₀]⟩ θ
        have hmθ := intervalIntegral.integral_mono_on pi_neg_le_pi
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => -A) volume (-Real.pi) Real.pi)
          hc_θ.intervalIntegrable
          fun θ _ => hlap _ (hpm.2 ρ ⟨by linarith [hρ.1, hδ₀], by linarith [hρ.2, hr.2, hδ₀]⟩ θ)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmθ
        linarith [hmθ]
      have hint_l : IntervalIntegrable (fun ρ => -(2 * Real.pi * A) * ρ) volume 0 r :=
        (by fun_prop : Continuous fun ρ : ℝ => -(2 * Real.pi * A) * ρ).intervalIntegrable 0 r
      have hint_r : IntervalIntegrable (fun ρ => ρ * ∫ θ in (-Real.pi)..Real.pi,
          laplacian v (p + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) volume 0 r := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hr.1.le]
        refine continuousOn_id.mul (parametric_intervalIntegral_continuousOn ?_)
        have hmap : Continuous (fun q : ℝ × ℝ => p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) := by fun_prop
        exact hlap_cont.comp hmap.continuousOn fun q hq =>
          hpm.2 q.1 ⟨by linarith [hq.1.1, hδ₀], by linarith [hq.1.2, hr.2, hδ₀]⟩ q.2
      have hmi := intervalIntegral.integral_mono_on hr.1.le hint_l hint_r hconst
      have hval : ∫ ρ in (0 : ℝ)..r, -(2 * Real.pi * A) * ρ = -(Real.pi * A * r ^ 2) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral_id_zero]
        ring
      linarith [hmi, hval]
    have hmul' : r * (-(Real.pi * A * r)) ≤ r * radFlux v p r := by linarith [hmul]
    exact le_of_mul_le_mul_left hmul' hr.1
  have havg_lb : ∀ r ∈ Icc 0 R₀, 2 * Real.pi * v p - Real.pi * A / 2 * r ^ 2 ≤ circleAvg v p r := by
    intro r hr
    have hint_l : IntervalIntegrable (fun ρ => -(Real.pi * A * ρ)) volume 0 r :=
      (by fun_prop : Continuous fun ρ : ℝ => -(Real.pi * A * ρ)).intervalIntegrable 0 r
    have hint_r : IntervalIntegrable (radFlux v p) volume 0 r := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hr.1]
      have hc : ContinuousOn (fun q : ℝ × ℝ =>
          fderiv ℝ v (p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) (Complex.exp ((q.2 : ℂ) * Complex.I)))
          (Icc 0 r ×ˢ Icc (-Real.pi) Real.pi) := by
        have hmap : Continuous (fun q : ℝ × ℝ => p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) := by fun_prop
        have hf_cont : ContinuousOn (fderiv ℝ v) (Metric.ball p R_big) := fun x hx =>
          ((hv.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
        have hsub : MapsTo (fun q : ℝ × ℝ => p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I))
            (Icc 0 r ×ˢ Icc (-Real.pi) Real.pi) (Metric.ball p R_big) := fun q hq =>
          hpm.2 q.1 ⟨by linarith [hq.1.1, hδ₀], by linarith [hq.1.2, hr.2, hδ₀]⟩ q.2
        have he : Continuous (fun q : ℝ × ℝ => Complex.exp ((q.2 : ℂ) * Complex.I)) := by fun_prop
        exact (hf_cont.comp hmap.continuousOn hsub).clm_apply he.continuousOn
      exact parametric_intervalIntegral_continuousOn hc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ρ hρ => hasDerivAt_circleAvg hR₀ hR_big hv ρ (by rw [uIcc_of_le hr.1] at hρ; exact ⟨hρ.1, hρ.2.trans hr.2⟩))
      hint_r
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hr.1 hint_l hint_r
      (fun ρ hρ => hflux_lb ρ ⟨hρ.1, (hρ.2.trans_le hr.2).le⟩)
    have hval : ∫ ρ in (0 : ℝ)..r, -(Real.pi * A * ρ) = -(Real.pi * A / 2 * r ^ 2) := by
      have : (fun ρ : ℝ => -(Real.pi * A * ρ)) = fun ρ => (-(Real.pi * A)) * ρ := by ext ρ; ring
      rw [this, intervalIntegral.integral_const_mul, intervalIntegral_id_zero]
      ring
    rw [circleAvg_zero] at hftc
    linarith [hmono, hval, hftc]
  have hint1 : IntervalIntegrable (fun r => r * (2 * Real.pi * v p - Real.pi * A / 2 * r ^ 2)) volume 0 R₀ :=
    (by fun_prop : Continuous fun r : ℝ => r * (2 * Real.pi * v p - Real.pi * A / 2 * r ^ 2)).intervalIntegrable 0 R₀
  have hint2 : IntervalIntegrable (fun r => r * circleAvg v p r) volume 0 R₀ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hR₀.le]
    exact continuousOn_id.mul (circleAvg_continuousOn hR₀ hR_big hv)
  have hmono := intervalIntegral.integral_mono_on hR₀.le hint1 hint2
    fun r hr => mul_le_mul_of_nonneg_left (havg_lb r hr) hr.1
  have hlhs : ∫ r in (0 : ℝ)..R₀, r * (2 * Real.pi * v p - Real.pi * A / 2 * r ^ 2) =
      Real.pi * R₀ ^ 2 * v p - Real.pi * A / 8 * R₀ ^ 4 := by
    have hsplit : (fun r : ℝ => r * (2 * Real.pi * v p - Real.pi * A / 2 * r ^ 2)) =
        fun r => (2 * Real.pi * v p) * r - (Real.pi * A / 2) * r ^ 3 := by ext r; ring
    have hint_a : IntervalIntegrable (fun r => (2 * Real.pi * v p) * r) volume 0 R₀ :=
      (by fun_prop : Continuous fun r : ℝ => (2 * Real.pi * v p) * r).intervalIntegrable 0 R₀
    have hint_b : IntervalIntegrable (fun r => (Real.pi * A / 2) * r ^ 3) volume 0 R₀ :=
      (by fun_prop : Continuous fun r : ℝ => (Real.pi * A / 2) * r ^ 3).intervalIntegrable 0 R₀
    rw [hsplit, intervalIntegral.integral_sub hint_a hint_b,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral_id_zero, intervalIntegral_cube_zero]
    ring
  linarith [hmono, hlhs]

lemma integral_ball_eq_polar {v : ℂ → ℝ} {p : ℂ} {R₀ R_big : ℝ}
    (hR₀ : 0 < R₀) (hR_big : R₀ < R_big) (hv : ContDiffOn ℝ 2 v (Metric.ball p R_big)) :
    ∫ z in Metric.ball p R₀, v z = ∫ r in (0 : ℝ)..R₀, r * circleAvg v p r := by
  have hshift : ∫ z in Metric.ball p R₀, v z = ∫ y in Metric.ball 0 R₀, v (p + y) := by
    rw [← MeasureTheory.integral_indicator measurableSet_ball, ← MeasureTheory.integral_indicator measurableSet_ball]
    rw [← integral_add_left_eq_self (fun z => (Metric.ball p R₀).indicator v z) (μ := volume) p]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hmem_iff : p + y ∈ Metric.ball p R₀ ↔ y ∈ Metric.ball 0 R₀ := by
      simp [Metric.mem_ball, dist_eq_norm]
    by_cases hy : y ∈ Metric.ball 0 R₀
    · simp [hy, hmem_iff.mpr hy]
    · have hp : p + y ∉ Metric.ball p R₀ := mt hmem_iff.mp hy
      simp [hy, hp]
  rw [hshift, ← MeasureTheory.integral_indicator measurableSet_ball]
  rw [← Complex.integral_comp_polarCoord_symm]
  have htarget_eq : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi :=
    polarCoord_target
  rw [htarget_eq]
  have hrewrite : ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      q.1 • (Metric.ball (0 : ℂ) R₀).indicator (fun w => v (p + w)) (Complex.polarCoord.symm q) =
      ∫ q in Ioo 0 R₀ ×ˢ Ioo (-Real.pi) Real.pi,
        q.1 * v (p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) := by
    calc ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          q.1 • (Metric.ball (0 : ℂ) R₀).indicator (fun w => v (p + w)) (Complex.polarCoord.symm q)
        = ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
            (Ioo 0 R₀ ×ˢ Ioo (-Real.pi) Real.pi).indicator
              (fun q' : ℝ × ℝ => q'.1 * v (p + (q'.1 : ℂ) * Complex.exp ((q'.2 : ℂ) * Complex.I))) q := by
            refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq => ?_
            rw [Complex.polarCoord_symm_apply, ← Complex.exp_ofReal_mul_I]
            have hnorm : ‖(q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)‖ = q.1 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            by_cases hq_lt : q.1 < R₀
            · have hmem1 : (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) R₀ := by
                rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hq_lt
              have hmem2 : q ∈ Ioo 0 R₀ ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hq.1, hq_lt⟩, hq.2⟩
              rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, smul_eq_mul]
            · have hmem1 : (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I) ∉ Metric.ball (0 : ℂ) R₀ := by
                rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hq_lt
              have hmem2 : q ∉ Ioo 0 R₀ ×ˢ Ioo (-Real.pi) Real.pi := fun h => hq_lt h.1.2
              rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2, smul_zero]
      _ = ∫ q in (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) ∩ (Ioo 0 R₀ ×ˢ Ioo (-Real.pi) Real.pi),
            q.1 * v (p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) := by
            rw [MeasureTheory.setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      _ = ∫ q in Ioo 0 R₀ ×ˢ Ioo (-Real.pi) Real.pi,
            q.1 * v (p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) := by
            have hinter : Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi ∩ Ioo 0 R₀ ×ˢ Ioo (-Real.pi) Real.pi =
                Ioo 0 R₀ ×ˢ Ioo (-Real.pi) Real.pi :=
              Set.inter_eq_right.mpr fun q hq => ⟨hq.1.1, hq.2⟩
            rw [hinter]
  rw [hrewrite]
  have hint_prod : IntegrableOn
      (fun q : ℝ × ℝ => q.1 * v (p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)))
      (Ioo 0 R₀ ×ˢ Ioo (-Real.pi) Real.pi) := by
    have hpm := ball_polar_mem (p := p) hR₀ hR_big
    have hδ₀ : 0 < min (R_big - R₀) R₀ / 2 := hpm.1
    have hc : ContinuousOn
        (fun q : ℝ × ℝ => q.1 * v (p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)))
        (Icc 0 R₀ ×ˢ Icc (-Real.pi) Real.pi) := by
      have hmap : Continuous (fun q : ℝ × ℝ => p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) := by fun_prop
      exact continuousOn_fst.mul (hv.continuousOn.comp hmap.continuousOn fun q hq =>
        hpm.2 q.1 ⟨by linarith [hq.1.1, hδ₀], by linarith [hq.1.2, hδ₀]⟩ q.2)
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  erw [MeasureTheory.setIntegral_prod _ hint_prod]
  have hθ_eq : ∀ r : ℝ, (∫ θ in Ioo (-Real.pi) Real.pi,
      r * v (p + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = r * circleAvg v p r := fun r => by
    rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le pi_neg_le_pi]
    rfl
  simp_rw [hθ_eq]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR₀.le]

lemma disk_harnack {v : ℂ → ℝ} {ζ₀ ζ₁ : ℂ} {A : ℝ}
    (hv : ContDiffOn ℝ 2 v (Metric.ball ζ₀ 14))
    (hv_nonneg : ∀ q ∈ Metric.ball ζ₀ 14, 0 ≤ v q)
    (hlap : ∀ q ∈ Metric.ball ζ₀ 14, -A ≤ laplacian v q ∧ laplacian v q ≤ 0)
    (hdist : ‖ζ₁ - ζ₀‖ ≤ 4) :
    v ζ₁ ≤ 4 * v ζ₀ + 7 * A := by
  have hsub8 : Metric.ball ζ₁ 8 ⊆ Metric.ball ζ₀ 14 := fun q hq => by
    rw [Metric.mem_ball, Complex.dist_eq] at hq ⊢
    calc ‖q - ζ₀‖ = ‖(q - ζ₁) + (ζ₁ - ζ₀)‖ := by ring_nf
      _ ≤ ‖q - ζ₁‖ + ‖ζ₁ - ζ₀‖ := norm_add_le _ _
      _ < 8 + 4 := add_lt_add_of_lt_of_le hq hdist
      _ < 14 := by norm_num
  have hsub7 : Metric.ball ζ₁ 7 ⊆ Metric.ball ζ₀ 13 := fun q hq => by
    rw [Metric.mem_ball, Complex.dist_eq] at hq ⊢
    calc ‖q - ζ₀‖ = ‖(q - ζ₁) + (ζ₁ - ζ₀)‖ := by ring_nf
      _ ≤ ‖q - ζ₁‖ + ‖ζ₁ - ζ₀‖ := norm_add_le _ _
      _ < 7 + 4 := add_lt_add_of_lt_of_le hq hdist
      _ < 13 := by norm_num
  have hsub13 : Metric.ball ζ₀ 13 ⊆ Metric.ball ζ₀ 14 :=
    Metric.ball_subset_ball (by norm_num)
  have hlb := center_le_circleAvg (v := v) (p := ζ₁) (R₀ := 7) (R_big := 8) (A := A)
    (by norm_num) (by norm_num) (hv.mono hsub8) (fun q hq => (hlap q (hsub8 hq)).1)
  rw [← integral_ball_eq_polar (by norm_num) (by norm_num) (hv.mono hsub8)] at hlb
  have hub := circleAvg_le_center (v := v) (p := ζ₀) (R₀ := 13) (R_big := 14)
    (by norm_num) (by norm_num) hv (fun q hq => (hlap q hq).2)
  rw [← integral_ball_eq_polar (by norm_num) (by norm_num) hv] at hub
  have hint13 : IntegrableOn v (Metric.ball ζ₀ 13) :=
    ((hv.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num))).integrableOn_compact
      (isCompact_closedBall ζ₀ 13)).mono_set Metric.ball_subset_closedBall
  have hnonneg13 : ∀ᵐ q ∂volume.restrict (Metric.ball ζ₀ 13), 0 ≤ v q := by
    refine (MeasureTheory.ae_restrict_iff' measurableSet_ball).mpr ?_
    exact Filter.Eventually.of_forall fun q hq => hv_nonneg q (hsub13 hq)
  have hset_mono : ∫ z in Metric.ball ζ₁ 7, v z ≤ ∫ z in Metric.ball ζ₀ 13, v z :=
    MeasureTheory.setIntegral_mono_set hint13 hnonneg13 hsub7.eventuallyLE
  have hA0 : 0 ≤ A := by
    have h0 := hlap ζ₀ (Metric.mem_ball_self (by norm_num))
    linarith [h0.1, h0.2]
  have hv0 : 0 ≤ v ζ₀ := hv_nonneg ζ₀ (Metric.mem_ball_self (by norm_num))
  have hineq : Real.pi * (7 : ℝ) ^ 2 * v ζ₁ - Real.pi * A / 8 * (7 : ℝ) ^ 4 ≤ Real.pi * (13 : ℝ) ^ 2 * v ζ₀ := by
    linarith [hlb, hset_mono, hub]
  have hpi : 0 < Real.pi * 49 := by positivity
  have hineq2 : Real.pi * 49 * v ζ₁ ≤ Real.pi * 49 * (4 * v ζ₀ + 7 * A) := by
    have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith [hineq]
  exact le_of_mul_le_mul_left hineq2 hpi

end PolarHarnack

/-! ### Module 4: Global Lower Barrier and Interior Harnack Argument -/

section LowerBound

open OMA.S_mo_187548

private lemma real_cosh_sq_sub_sinh_sq (x : ℝ) : (Real.cosh x) ^ 2 - (Real.sinh x) ^ 2 = 1 := by
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  have hne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  field_simp
  ring

private lemma real_one_le_cosh (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hep : 0 < Real.exp x := Real.exp_pos x
  have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ (by positivity)]
  calc 1 * 2 = 2 := by ring
    _ ≤ Real.exp x + (Real.exp x)⁻¹ := by
        have h : 2 * Real.exp x ≤ Real.exp x * Real.exp x + 1 := by nlinarith
        have hinv : Real.exp x * (Real.exp x)⁻¹ = 1 := mul_inv_cancel₀ hep.ne'
        nlinarith [mul_le_mul_of_nonneg_right h (inv_pos.mpr hep).le]

private lemma real_hasDerivAt_sinh (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have heq : Real.sinh = fun t => (Real.exp t - Real.exp (-t)) / 2 := by
    ext t; exact Real.sinh_eq t
  rw [heq, Real.cosh_eq]
  have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x :=
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
  exact ((h1.sub h2).div_const 2).congr_deriv (by ring)

private lemma real_hasDerivAt_cosh (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have heq : Real.cosh = fun t => (Real.exp t + Real.exp (-t)) / 2 := by
    ext t; exact Real.cosh_eq t
  rw [heq, Real.sinh_eq]
  have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x :=
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
  exact ((h1.add h2).div_const 2).congr_deriv (by ring)

private lemma real_sinh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have h2 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  linarith

private lemma real_sinh_ge_self {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hmono : Monotone (fun t : ℝ => Real.sinh t - t) := by
    refine monotone_of_deriv_nonneg (fun t => ((real_hasDerivAt_sinh t).sub (hasDerivAt_id' t)).differentiableAt) ?_
    intro t
    have hd : HasDerivAt (fun s : ℝ => Real.sinh s - s) (Real.cosh t - 1) t :=
      (real_hasDerivAt_sinh t).sub (hasDerivAt_id' t)
    rw [hd.deriv]
    linarith [real_one_le_cosh t]
  have h0 := hmono hx
  simp [Real.sinh_zero] at h0
  linarith

private lemma real_sinh_ge_quarter_exp {x : ℝ} (hx : 1 ≤ x) : Real.exp x / 4 ≤ Real.sinh x := by
  rw [Real.sinh_eq, Real.exp_neg]
  have hexp1 : 2 ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp : 2 ≤ Real.exp x := hexp1.trans (Real.exp_le_exp.mpr hx)
  have hinv : (Real.exp x)⁻¹ ≤ 1 / 2 := by
    have hp : (0 : ℝ) < 2 := by positivity
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le hp hexp
  have h2 : (Real.exp x)⁻¹ ≤ Real.exp x / 2 := by linarith
  linarith

noncomputable def lowerBarrier (b A₀ ε t : ℝ) : ℝ :=
  Real.log (ε / (b * Real.sinh (ε * (t + A₀))))

lemma lowerBarrier_contDiff_and_deriv2 {b A₀ ε t : ℝ}
    (hb : 0 < b) (_hA₀ : 0 < A₀) (hε : 0 < ε) (ht : -A₀ < t) :
    ContDiffAt ℝ 2 (lowerBarrier b A₀ ε) t ∧
      iteratedDeriv 2 (lowerBarrier b A₀ ε) t = b ^ 2 * Real.exp (2 * lowerBarrier b A₀ ε t) := by
  let y : ℝ → ℝ := fun s => ε * (s + A₀)
  have hy_pos : ∀ {s : ℝ}, -A₀ < s → 0 < y s := fun hs => mul_pos hε (by linarith)
  have hsinh_pos_at : 0 < Real.sinh (y t) := real_sinh_pos (hy_pos ht)
  have hden_pos_at : 0 < b * Real.sinh (y t) := mul_pos hb hsinh_pos_at
  have harg_pos_at : 0 < ε / (b * Real.sinh (y t)) := div_pos hε hden_pos_at
  have hcd_y : ContDiff ℝ 2 y := contDiff_const.mul (contDiff_id.add contDiff_const)
  have hcd_sinh : ContDiff ℝ 2 (fun s => Real.sinh (y s)) := by
    have heq : (fun s => Real.sinh (y s)) = fun s => (Real.exp (y s) - Real.exp (-y s)) / 2 := by
      ext s; exact Real.sinh_eq (y s)
    rw [heq]
    exact ((Real.contDiff_exp.comp hcd_y).sub (Real.contDiff_exp.comp hcd_y.neg)).div_const 2
  have hcd_arg : ContDiffAt ℝ 2 (fun s => ε / (b * Real.sinh (y s))) t :=
    contDiffAt_const.div (contDiffAt_const.mul hcd_sinh.contDiffAt) hden_pos_at.ne'
  have hcd_phi : ContDiffAt ℝ 2 (lowerBarrier b A₀ ε) t := by
    change ContDiffAt ℝ 2 (fun s => Real.log (ε / (b * Real.sinh (y s)))) t
    exact (Real.contDiffAt_log.mpr harg_pos_at.ne').comp t hcd_arg
  have hnhds : ∀ᶠ s in 𝓝 t, -A₀ < s := isOpen_Ioi.mem_nhds ht
  have hderiv1 : ∀ᶠ s in 𝓝 t, deriv (lowerBarrier b A₀ ε) s = -ε * Real.cosh (y s) / Real.sinh (y s) := by
    refine hnhds.mono fun s hs => ?_
    have hys := hy_pos hs
    have hss : 0 < Real.sinh (y s) := real_sinh_pos hys
    have hds : 0 < b * Real.sinh (y s) := mul_pos hb hss
    have has : 0 < ε / (b * Real.sinh (y s)) := div_pos hε hds
    have hdy : HasDerivAt y ε s := by
      simpa [y] using ((hasDerivAt_id' s).add_const A₀).const_mul ε
    have hdsinh : HasDerivAt (fun x => Real.sinh (y x)) (Real.cosh (y s) * ε) s :=
      (real_hasDerivAt_sinh (y s)).comp s hdy
    have hdc : HasDerivAt (fun _ : ℝ => ε) 0 s := hasDerivAt_const s _
    have hdden : HasDerivAt (fun x => b * Real.sinh (y x)) (b * (Real.cosh (y s) * ε)) s :=
      hdsinh.const_mul b
    have hdarg : HasDerivAt (fun x => ε / (b * Real.sinh (y x)))
        (-(ε * (b * (Real.cosh (y s) * ε))) / (b * Real.sinh (y s)) ^ 2) s :=
      (hdc.div hdden hds.ne').congr_deriv (by ring)
    have hdlog := hdarg.log has.ne'
    change deriv (fun x => Real.log (ε / (b * Real.sinh (y x)))) s = _
    rw [hdlog.deriv]
    field_simp [hb.ne', hε.ne', hss.ne']
  have hd_yt : HasDerivAt y ε t := by
    simpa [y] using ((hasDerivAt_id' t).add_const A₀).const_mul ε
  have hd_num : HasDerivAt (fun s => -ε * Real.cosh (y s)) (-ε * (Real.sinh (y t) * ε)) t :=
    ((real_hasDerivAt_cosh (y t)).comp t hd_yt).const_mul (-ε)
  have hd_den : HasDerivAt (fun s => Real.sinh (y s)) (Real.cosh (y t) * ε) t :=
    (real_hasDerivAt_sinh (y t)).comp t hd_yt
  have hd_d1 : HasDerivAt (fun s => -ε * Real.cosh (y s) / Real.sinh (y s))
      ((-ε * (Real.sinh (y t) * ε) * Real.sinh (y t) - (-ε * Real.cosh (y t)) * (Real.cosh (y t) * ε)) /
        Real.sinh (y t) ^ 2) t :=
    hd_num.div hd_den hsinh_pos_at.ne'
  have hd2_val : deriv (deriv (lowerBarrier b A₀ ε)) t = ε ^ 2 / Real.sinh (y t) ^ 2 := by
    rw [Filter.EventuallyEq.deriv_eq hderiv1, hd_d1.deriv]
    have hpyth := real_cosh_sq_sub_sinh_sq (y t)
    calc (-ε * (Real.sinh (y t) * ε) * Real.sinh (y t) - (-ε * Real.cosh (y t)) * (Real.cosh (y t) * ε)) /
          Real.sinh (y t) ^ 2
        = ε ^ 2 * ((Real.cosh (y t)) ^ 2 - (Real.sinh (y t)) ^ 2) / Real.sinh (y t) ^ 2 := by ring
      _ = ε ^ 2 * 1 / Real.sinh (y t) ^ 2 := by rw [hpyth]
      _ = ε ^ 2 / Real.sinh (y t) ^ 2 := by ring
  have hexp_val : b ^ 2 * Real.exp (2 * lowerBarrier b A₀ ε t) = ε ^ 2 / Real.sinh (y t) ^ 2 := by
    rw [lowerBarrier, show (2 : ℝ) * Real.log (ε / (b * Real.sinh (y t))) =
      Real.log ((ε / (b * Real.sinh (y t))) ^ 2) by rw [Real.log_pow]; ring]
    rw [Real.exp_log (sq_pos_of_pos harg_pos_at)]
    field_simp [hb.ne', hsinh_pos_at.ne']
  exact ⟨hcd_phi, by rw [iteratedDeriv_two_eq_deriv_deriv, hd2_val, hexp_val]⟩

private lemma logLift_periodic_int {R : ℝ} (u : ℂ → ℝ) (n : ℤ) (w : ℂ) :
    logLift R u (w + (n : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)) = logLift R u w := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
      calc logLift R u (w + ((m + 1 : ℤ) : ℝ) * ((2 * Real.pi : ℝ) * Complex.I))
          = logLift R u ((w + (m : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)) + (2 * Real.pi : ℝ) * Complex.I) := by
              push_cast; ring_nf
        _ = logLift R u (w + (m : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)) := logLift_periodic R u _
        _ = logLift R u w := ih
  | pred m ih =>
      have heq := logLift_periodic R u (w + ((-m - 1 : ℤ) : ℝ) * ((2 * Real.pi : ℝ) * Complex.I))
      have hadd2 : (w + ((-m - 1 : ℤ) : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)) + (2 * Real.pi : ℝ) * Complex.I =
          w + ((-m : ℤ) : ℝ) * ((2 * Real.pi : ℝ) * Complex.I) := by
        push_cast; ring
      rw [hadd2] at heq
      linarith [ih]

lemma exists_base_A0 {R b : ℝ} (hR : 0 < R) (hb : 0 < b) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ ∞ u (puncturedDisk R)) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ ε : ℝ, 0 < ε → ∀ θ : ℝ,
      lowerBarrier b A₀ ε 1 ≤ logLift R u (1 + (θ : ℂ) * Complex.I) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcont : ContinuousOn (fun θ : ℝ => logLift R u (1 + (θ : ℂ) * Complex.I)) (Icc 0 (2 * Real.pi)) := by
    intro θ _
    have hre : (1 + (θ : ℂ) * Complex.I).re = 1 := by simp
    have hpos : 0 < (1 + (θ : ℂ) * Complex.I).re := by linarith
    have hcd := (logLift_contDiffAt hR hu hpos).continuousAt
    let path : ℝ → ℂ := fun t => (1 : ℂ) + (t : ℂ) * Complex.I
    have hp : Continuous path := by fun_prop
    have hc : ContinuousAt ((logLift R u) ∘ path) θ :=
      ContinuousAt.comp (g := logLift R u) (f := path) hcd (hp.continuousAt (x := θ))
    exact hc.continuousWithinAt
  obtain ⟨θm, -, hθm⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr h2pi.le⟩ hcont
  set m := logLift R u (1 + (θm : ℂ) * Complex.I)
  have hm_all : ∀ θ : ℝ, m ≤ logLift R u (1 + (θ : ℂ) * Complex.I) := by
    intro θ
    set k : ℤ := ⌊θ / (2 * Real.pi)⌋
    set θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hθ' : θ' ∈ Icc 0 (2 * Real.pi) := by
      have hk1 : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
      have hk2 : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      constructor
      · have := mul_le_mul_of_nonneg_right hk1 h2pi.le
        rw [div_mul_cancel₀ _ h2pi.ne'] at this
        linarith [show θ' = θ - (k : ℝ) * (2 * Real.pi) from rfl]
      · have := mul_lt_mul_of_pos_right hk2 h2pi
        rw [div_mul_cancel₀ _ h2pi.ne'] at this
        linarith [show θ' = θ - (k : ℝ) * (2 * Real.pi) from rfl]
    have heq_w : (1 : ℂ) + (θ : ℂ) * Complex.I =
        ((1 : ℂ) + (θ' : ℂ) * Complex.I) + (k : ℝ) * ((2 * Real.pi : ℝ) * Complex.I) := by
      dsimp [θ']; push_cast; ring
    rw [heq_w, logLift_periodic_int]
    exact hθm hθ'
  refine ⟨max 1 (Real.exp (-m) / b + 1), le_max_left _ _, fun ε hε θ => ?_⟩
  set A₀ := max 1 (Real.exp (-m) / b + 1)
  have hA₀_ge1 : 1 ≤ A₀ := le_max_left _ _
  have hA₀_exp : Real.exp (-m) / b + 1 ≤ A₀ := le_max_right _ _
  have hsinh_lb : ε * (1 + A₀) ≤ Real.sinh (ε * (1 + A₀)) :=
    real_sinh_ge_self (by positivity)
  have hArg_le : ε / (b * Real.sinh (ε * (1 + A₀))) ≤ 1 / (b * (1 + A₀)) := by
    have hs_pos : 0 < Real.sinh (ε * (1 + A₀)) := real_sinh_pos (by positivity)
    rw [div_le_div_iff₀ (mul_pos hb hs_pos) (by positivity)]
    calc ε * (b * (1 + A₀)) = b * (ε * (1 + A₀)) := by ring
      _ ≤ b * Real.sinh (ε * (1 + A₀)) := mul_le_mul_of_nonneg_left hsinh_lb hb.le
      _ = 1 * (b * Real.sinh (ε * (1 + A₀))) := by ring
  have hlog1 : lowerBarrier b A₀ ε 1 ≤ Real.log (1 / (b * (1 + A₀))) := by
    refine Real.log_le_log (div_pos hε (mul_pos hb (real_sinh_pos (by positivity)))) hArg_le
  have hlog2 : Real.log (1 / (b * (1 + A₀))) ≤ m := by
    rw [one_div, Real.log_inv]
    have hb_ge : Real.exp (-m) ≤ b * (1 + A₀) := by
      have : Real.exp (-m) / b < A₀ + 1 := by linarith
      calc Real.exp (-m) = b * (Real.exp (-m) / b) := by field_simp [hb.ne']
        _ ≤ b * (1 + A₀) := mul_le_mul_of_nonneg_left (by linarith) hb.le
    have hl := Real.log_le_log (Real.exp_pos _) hb_ge
    rw [Real.log_exp] at hl
    linarith
  exact hlog1.trans (hlog2.trans (hm_all θ))

lemma phi_le_logLift_on_Icc {R b A₀ ε T : ℝ} (hR : 0 < R) (hb : 0 < b) (hA₀ : 0 < A₀) (hε : 0 < ε)
    (hT : 1 < T) {u : ℂ → ℝ} (hu : ContDiffOn ℝ ∞ u (puncturedDisk R))
    (hK_lb : ∀ z ∈ puncturedDisk R, -b ^ 2 ≤ conformalCurvature u z)
    (hbd1 : ∀ θ : ℝ, lowerBarrier b A₀ ε 1 ≤ logLift R u (1 + (θ : ℂ) * Complex.I))
    (hbdT : ∀ θ : ℝ, lowerBarrier b A₀ ε T ≤ logLift R u (T + (θ : ℂ) * Complex.I)) :
    ∀ ζ : ℂ, ζ.re ∈ Icc 1 T → lowerBarrier b A₀ ε ζ.re ≤ logLift R u ζ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨ζ, hζ_re, hζ_lt⟩ := hnot
  let Ψ : ℂ → ℝ := fun z => lowerBarrier b A₀ ε z.re - logLift R u z
  have hΨ_per : ∀ w : ℂ, Ψ (w + (2 * Real.pi : ℝ) * Complex.I) = Ψ w := fun w => by
    dsimp only [Ψ]
    rw [show (w + (2 * Real.pi : ℝ) * Complex.I).re = w.re by simp, logLift_periodic]
  have hΨ_per_int : ∀ (n : ℤ) (w : ℂ), Ψ (w + (n : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)) = Ψ w := fun n w => by
    dsimp only [Ψ]
    rw [show (w + (n : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)).re = w.re by simp, logLift_periodic_int]
  let K : Set ℂ := {z : ℂ | z.re ∈ Icc 1 T ∧ z.im ∈ Icc 0 (2 * Real.pi)}
  have hK_compact : IsCompact K := by
    have h_eq : K = Complex.equivRealProdCLM.symm '' (Icc 1 T ×ˢ Icc 0 (2 * Real.pi)) := by
      ext z
      simp only [K, mem_image, mem_prod, Prod.exists]
      constructor
      · intro h; exact ⟨z.re, z.im, ⟨h.1, h.2⟩, Complex.ext rfl rfl⟩
      · rintro ⟨x, y, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
    rw [h_eq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hΨ_cont : ContinuousOn Ψ K := fun z hz => by
    have hre_pos : 0 < z.re := by linarith [hz.1.1]
    have hneg_A₀ : -A₀ < z.re := by linarith [hz.1.1]
    have hcd_phi := (lowerBarrier_contDiff_and_deriv2 hb hA₀ hε hneg_A₀).1.continuousAt
    have hcd_log := (logLift_contDiffAt hR hu hre_pos).continuousAt
    exact ((hcd_phi.comp Complex.continuous_re.continuousAt).sub hcd_log).continuousWithinAt
  have hK_ne : K.Nonempty := ⟨⟨1, 0⟩, ⟨left_mem_Icc.mpr hT.le, left_mem_Icc.mpr (by positivity)⟩⟩
  obtain ⟨z₀, hz₀_in, hz₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hΨ_cont
  have hΨ_strip : ∀ z : ℂ, z.re ∈ Icc 1 T → Ψ z ≤ Ψ z₀ := by
    intro z hz
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    set k : ℤ := ⌊z.im / (2 * Real.pi)⌋
    let z' : ℂ := z - (k : ℝ) * ((2 * Real.pi : ℝ) * Complex.I)
    have hre' : z'.re = z.re := by simp [z']
    have him' : z'.im ∈ Icc 0 (2 * Real.pi) := by
      have hk1 : (k : ℝ) ≤ z.im / (2 * Real.pi) := Int.floor_le _
      have hk2 : z.im / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hzim : z'.im = z.im - (k : ℝ) * (2 * Real.pi) := by simp [z']
      rw [hzim]
      constructor
      · have := mul_le_mul_of_nonneg_right hk1 h2pi.le
        rw [div_mul_cancel₀ _ h2pi.ne'] at this
        linarith
      · have := mul_lt_mul_of_pos_right hk2 h2pi
        rw [div_mul_cancel₀ _ h2pi.ne'] at this
        linarith
    have hz'_in : z' ∈ K := ⟨hre' ▸ hz, him'⟩
    have hz_eq : z = z' + (k : ℝ) * ((2 * Real.pi : ℝ) * Complex.I) := by simp [z']
    rw [hz_eq, hΨ_per_int]
    exact hz₀_max hz'_in
  have hz₀_pos : 0 < Ψ z₀ := lt_of_lt_of_le (sub_pos.mpr hζ_lt) (hΨ_strip ζ hζ_re)
  have hz₀_gt1 : 1 < z₀.re := by
    by_contra hle
    have heq : z₀.re = 1 := le_antisymm (not_lt.mp hle) hz₀_in.1.1
    have hzeq : z₀ = 1 + (z₀.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [heq]
    have hb1 := hbd1 z₀.im
    rw [hzeq] at hz₀_pos
    dsimp [Ψ] at hz₀_pos
    simp only [Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hz₀_pos
    linarith
  have hz₀_ltT : z₀.re < T := by
    by_contra hle
    have heq : z₀.re = T := le_antisymm hz₀_in.1.2 (not_lt.mp hle)
    have hzeq : z₀ = (T : ℂ) + (z₀.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [heq]
    have hbT := hbdT z₀.im
    rw [hzeq] at hz₀_pos
    dsimp [Ψ] at hz₀_pos
    simp only [Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hz₀_pos
    linarith
  have hz₀_lmax : IsLocalMax Ψ z₀ := by
    have hopen : IsOpen {z : ℂ | 1 < z.re ∧ z.re < T} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    exact Filter.Eventually.mono (hopen.mem_nhds ⟨hz₀_gt1, hz₀_ltT⟩) fun z hz => hΨ_strip z ⟨hz.1.le, hz.2.le⟩
  have hz₀_re_pos : 0 < z₀.re := by linarith
  have hz₀_gt_negA₀ : -A₀ < z₀.re := by linarith
  have hphi_z₀ := lowerBarrier_contDiff_and_deriv2 hb hA₀ hε hz₀_gt_negA₀
  have hlog_z₀ : ContDiffAt ℝ 2 (logLift R u) z₀ := logLift_contDiffAt hR hu hz₀_re_pos
  have hre_cd : ContDiffAt ℝ 2 Complex.re z₀ := Complex.reCLM.contDiff.contDiffAt
  have hphi_comp : ContDiffAt ℝ 2 (fun z : ℂ => lowerBarrier b A₀ ε z.re) z₀ := by
    change ContDiffAt ℝ 2 ((lowerBarrier b A₀ ε) ∘ Complex.re) z₀
    exact hphi_z₀.1.comp z₀ hre_cd
  have hΨ_cd : ContDiffAt ℝ 2 Ψ z₀ := hphi_comp.sub hlog_z₀
  have hlap_nonpos : laplacian Ψ z₀ ≤ 0 := laplacian_nonpos_of_isLocalMax hΨ_cd hz₀_lmax
  have hlap_sub : laplacian Ψ z₀ = iteratedDeriv 2 (lowerBarrier b A₀ ε) z₀.re - laplacian (logLift R u) z₀ := by
    rw [show Ψ = fun z => lowerBarrier b A₀ ε z.re - logLift R u z from rfl,
      laplacian_sub hphi_comp hlog_z₀, laplacian_comp_re hphi_z₀.1]
  have hlap_w := laplacian_logLift hR hu hz₀_re_pos
  have hK_z₀ := hK_lb ((R : ℂ) * Complex.exp (-z₀)) (exp_neg_mem_puncturedDisk hR hz₀_re_pos)
  have hexp_diff : b ^ 2 * Real.exp (2 * lowerBarrier b A₀ ε z₀.re) - b ^ 2 * Real.exp (2 * logLift R u z₀) ≤ 0 := by
    have h1 : -conformalCurvature u ((R : ℂ) * Complex.exp (-z₀)) ≤ b ^ 2 := by linarith
    have h2 : -conformalCurvature u ((R : ℂ) * Complex.exp (-z₀)) * Real.exp (2 * logLift R u z₀) ≤
        b ^ 2 * Real.exp (2 * logLift R u z₀) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    linarith [hlap_nonpos, hlap_sub, hlap_w, hphi_z₀.2]
  have hexp_le : Real.exp (2 * lowerBarrier b A₀ ε z₀.re) ≤ Real.exp (2 * logLift R u z₀) := by
    nlinarith [sq_pos_of_pos hb]
  have h2le : 2 * lowerBarrier b A₀ ε z₀.re ≤ 2 * logLift R u z₀ := Real.exp_le_exp.mp hexp_le
  dsimp only [Ψ] at hz₀_pos
  linarith

lemma exists_good_T {R a b A₀ ε t_req : ℝ}
    (hR : 0 < R) (ha : 0 < a) (hab : a ≤ b) (hA₀ : 0 < A₀) (hε : 0 < ε) (_ht_req : 1 ≤ t_req)
    {u : ℂ → ℝ} (hu : ContDiffOn ℝ ∞ u (puncturedDisk R)) (hcomp : CompleteAtPuncture R u)
    (hK : ∀ z ∈ puncturedDisk R, -b ^ 2 ≤ conformalCurvature u z ∧ conformalCurvature u z ≤ -a ^ 2) :
    ∃ T : ℝ, max 28 t_req ≤ T ∧ ∀ θ : ℝ, lowerBarrier b A₀ ε T ≤ logLift R u (T + (θ : ℂ) * Complex.I) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set C_const := max 0 (-3 * Real.log (a / 2)) + max 0 (Real.log (4 * ε / b)) + 28 * b ^ 2 / a ^ 2
  have hC_nn : 0 ≤ C_const := by positivity
  set T₀ := max 28 (max t_req (max (1 / ε) ((15 / ε) * C_const)))
  have hT₀_ge28 : 28 ≤ T₀ := le_max_left _ _
  have hT₀_ge1 : 1 ≤ T₀ := by linarith
  obtain ⟨T, hT_ge_T₀, hT_pt⟩ := exists_large_lower_point hR hu hcomp hε hT₀_ge1
  have hT28 : 28 ≤ T := by linarith
  have hT_req : t_req ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT_ge_T₀
  have hεT_ge1 : 1 ≤ ε * T := by
    have hinv : 1 / ε ≤ T := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hT_ge_T₀
    calc 1 = ε * (1 / ε) := by field_simp [hε.ne']
      _ ≤ ε * T := mul_le_mul_of_nonneg_left hinv hε.le
  have hεT_C : 15 * C_const ≤ ε * T := by
    have hc : (15 / ε) * C_const ≤ T :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hT_ge_T₀
    calc 15 * C_const = ε * ((15 / ε) * C_const) := by field_simp [hε.ne']
      _ ≤ ε * T := mul_le_mul_of_nonneg_left hc hε.le
  have hbd_pi : ∀ θ ∈ Icc (-Real.pi) Real.pi, lowerBarrier b A₀ ε T ≤ logLift R u (T + (θ : ℂ) * Complex.I) := by
    intro θ hθ
    let ζ₀ : ℂ := (T : ℂ)
    let ζ₁ : ℂ := (T : ℂ) + (θ : ℂ) * Complex.I
    let A : ℝ := 4 * b ^ 2 / (a ^ 2 * T ^ 2)
    let v : ℂ → ℝ := fun q => -logLift R u q - Real.log (a * T / 2)
    have hball_re : ∀ q ∈ Metric.ball ζ₀ 14, T / 2 ≤ q.re := fun q hq => by
      rw [Metric.mem_ball, Complex.dist_eq] at hq
      have hre_dist : |(q - ζ₀).re| ≤ ‖q - ζ₀‖ := Complex.abs_re_le_norm _
      have hdiff : q.re - T ≥ -14 := by
        have h1 : -14 ≤ (q - ζ₀).re := by linarith [neg_abs_le (q - ζ₀).re]
        simpa [ζ₀] using h1
      linarith
    have hv_cd : ContDiffOn ℝ 2 v (Metric.ball ζ₀ 14) := fun q hq => by
      have hpos : 0 < q.re := by linarith [hball_re q hq]
      exact (((logLift_contDiffAt hR hu hpos).neg).sub contDiffAt_const).contDiffWithinAt
    have hexp_ub : ∀ q ∈ Metric.ball ζ₀ 14, Real.exp (logLift R u q) ≤ 2 / (a * T) := fun q hq => by
      have hq_re : T / 2 ≤ q.re := hball_re q hq
      have hpos : 0 < q.re := by linarith
      have hub := logLift_upper_bound hR ha hu (fun z hz => (hK z hz).2) hpos
      have hle1 : Real.exp (logLift R u q) ≤ 1 / (a * q.re) := by
        rw [le_div_iff₀ (mul_pos ha hpos)]
        calc Real.exp (logLift R u q) * (a * q.re) = a * (q.re * Real.exp (logLift R u q)) := by ring
          _ ≤ a * (1 / a) := mul_le_mul_of_nonneg_left hub ha.le
          _ = 1 := by field_simp [ha.ne']
      have hle2 : 1 / (a * q.re) ≤ 1 / (a * (T / 2)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hq_re ha.le)
      have heq : 1 / (a * (T / 2)) = 2 / (a * T) := by field_simp [ha.ne', show T ≠ 0 by linarith]
      linarith [hle1, hle2, heq]
    have hv_nonneg : ∀ q ∈ Metric.ball ζ₀ 14, 0 ≤ v q := fun q hq => by
      have hle : Real.exp (logLift R u q) ≤ (a * T / 2)⁻¹ := by
        have := hexp_ub q hq
        have heq : 2 / (a * T) = 1 / (a * T / 2) := by field_simp [ha.ne', show T ≠ 0 by linarith]
        rw [inv_eq_one_div]
        linarith
      have hl := Real.log_le_log (Real.exp_pos _) hle
      rw [Real.log_exp, Real.log_inv] at hl
      dsimp only [v]
      linarith
    have hlap : ∀ q ∈ Metric.ball ζ₀ 14, -A ≤ laplacian v q ∧ laplacian v q ≤ 0 := fun q hq => by
      have hpos : 0 < q.re := by linarith [hball_re q hq]
      have hcd_log := logLift_contDiffAt hR hu hpos
      have hlap_v : laplacian v q = -laplacian (logLift R u) q := by
        have hv_eq : v = fun z => -logLift R u z - Real.log (a * T / 2) := rfl
        rw [hv_eq, laplacian_sub hcd_log.neg contDiffAt_const]
        have hconst : laplacian (fun _ : ℂ => Real.log (a * T / 2)) q = 0 := by
          have := laplacian_comp_re (h := fun _ : ℝ => Real.log (a * T / 2)) (z := q) contDiffAt_const
          rw [this, iteratedDeriv_two_eq_deriv_deriv]
          simp
        rw [hconst, sub_zero, laplacian_neg]
      rw [hlap_v, laplacian_logLift hR hu hpos]
      have hKq := hK _ (exp_neg_mem_puncturedDisk hR hpos)
      have hexp2 : Real.exp (2 * logLift R u q) ≤ (2 / (a * T)) ^ 2 := by
        have := hexp_ub q hq
        rw [show 2 * logLift R u q = logLift R u q + logLift R u q by ring, Real.exp_add]
        nlinarith [Real.exp_pos (logLift R u q)]
      have hexp2_eq : (2 / (a * T)) ^ 2 = 4 / (a ^ 2 * T ^ 2) := by ring
      have hexp_pos : 0 ≤ Real.exp (2 * logLift R u q) := (Real.exp_pos _).le
      constructor
      · have h1 : -(b ^ 2 * (4 / (a ^ 2 * T ^ 2))) ≤ -(b ^ 2 * Real.exp (2 * logLift R u q)) := by
          nlinarith [sq_nonneg b]
        have h2 : -b ^ 2 * Real.exp (2 * logLift R u q) ≤ conformalCurvature u ((R : ℂ) * Complex.exp (-q)) *
            Real.exp (2 * logLift R u q) :=
          mul_le_mul_of_nonneg_right hKq.1 hexp_pos
        have h1eq : -(4 * b ^ 2 / (a ^ 2 * T ^ 2)) = -(b ^ 2 * (4 / (a ^ 2 * T ^ 2))) := by ring
        dsimp only [A]
        rw [h1eq]
        linarith
      · have hK_neg : conformalCurvature u ((R : ℂ) * Complex.exp (-q)) ≤ 0 := by
          linarith [hKq.2, sq_nonneg a]
        have hmul := mul_nonpos_of_nonpos_of_nonneg hK_neg hexp_pos
        linarith
    have hdist : ‖ζ₁ - ζ₀‖ ≤ 4 := by
      have heq : ζ₁ - ζ₀ = (θ : ℂ) * Complex.I := by simp [ζ₀, ζ₁]
      rw [heq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
      exact (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).trans hpi4
    have hharn := disk_harnack hv_cd hv_nonneg hlap hdist
    have hlog_sub_lb : -logLift R u ζ₁ ≤ (4 / 5) * ε * T - 3 * Real.log (a * T / 2) + 28 * b ^ 2 / (a ^ 2 * T ^ 2) := by
      have h28eq : 7 * (4 * b ^ 2 / (a ^ 2 * T ^ 2)) = 28 * b ^ 2 / (a ^ 2 * T ^ 2) := by ring
      dsimp only [v, ζ₀, A] at hharn
      rw [h28eq] at hharn
      linarith [hharn, hT_pt]
    have hlog_T_mono : Real.log (a / 2) ≤ Real.log (a * T / 2) := by
      refine Real.log_le_log (by positivity) ?_
      have : a / 2 * 1 ≤ a / 2 * T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h28_le : 28 * b ^ 2 / (a ^ 2 * T ^ 2) ≤ 28 * b ^ 2 / a ^ 2 := by
      refine div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha) ?_
      have hT2 : 1 ≤ T ^ 2 := by nlinarith
      exact le_mul_of_one_le_right (sq_nonneg a) hT2
    have hsinh_lb : Real.exp (ε * (T + A₀)) / 4 ≤ Real.sinh (ε * (T + A₀)) :=
      real_sinh_ge_quarter_exp (by nlinarith)
    have hphi_ub : lowerBarrier b A₀ ε T ≤ Real.log (4 * ε / b) - ε * T := by
      have harg_le : ε / (b * Real.sinh (ε * (T + A₀))) ≤ (4 * ε / b) * Real.exp (-(ε * (T + A₀))) := by
        have hs_pos : 0 < Real.sinh (ε * (T + A₀)) := real_sinh_pos (by nlinarith)
        rw [Real.exp_neg]
        calc ε / (b * Real.sinh (ε * (T + A₀)))
            ≤ ε / (b * (Real.exp (ε * (T + A₀)) / 4)) :=
              div_le_div_of_nonneg_left hε.le (by positivity) (mul_le_mul_of_nonneg_left hsinh_lb hb.le)
          _ = (4 * ε / b) * (Real.exp (ε * (T + A₀)))⁻¹ := by field_simp [hb.ne']
      have hl := Real.log_le_log (div_pos hε (mul_pos hb (real_sinh_pos (by nlinarith)))) harg_le
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hl
      have hA_nn : 0 ≤ ε * A₀ := by positivity
      dsimp only [lowerBarrier]
      linarith
    have hsum_le : lowerBarrier b A₀ ε T + (-logLift R u ζ₁) ≤ -(1 / 5) * ε * T + C_const := by
      have hm1 : -3 * Real.log (a / 2) ≤ max 0 (-3 * Real.log (a / 2)) := le_max_right _ _
      have hm2 : Real.log (4 * ε / b) ≤ max 0 (Real.log (4 * ε / b)) := le_max_right _ _
      dsimp only [C_const]
      linarith [hlog_sub_lb, hlog_T_mono, h28_le, hphi_ub]
    have hdiff_nonneg : 0 ≤ (1 / 5) * ε * T - C_const := by linarith [hεT_C, hC_nn]
    dsimp only [ζ₁] at hsum_le
    linarith [hsum_le, hdiff_nonneg]
  refine ⟨T, max_le hT28 hT_req, fun θ => ?_⟩
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  set θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ'_in : θ' ∈ Icc (-Real.pi) Real.pi := by
    have hk1 : (k : ℝ) ≤ (θ + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hk2 : (θ + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    constructor
    · have := mul_le_mul_of_nonneg_right hk1 h2pi.le
      rw [div_mul_cancel₀ _ h2pi.ne'] at this
      linarith [show θ' = θ - (k : ℝ) * (2 * Real.pi) from rfl]
    · have := mul_lt_mul_of_pos_right hk2 h2pi
      rw [div_mul_cancel₀ _ h2pi.ne'] at this
      linarith [show θ' = θ - (k : ℝ) * (2 * Real.pi) from rfl]
  have heq_w : (T : ℂ) + (θ : ℂ) * Complex.I =
      ((T : ℂ) + (θ' : ℂ) * Complex.I) + (k : ℝ) * ((2 * Real.pi : ℝ) * Complex.I) := by
    dsimp [θ']; push_cast; ring
  rw [heq_w, logLift_periodic_int]
  exact hbd_pi θ' hθ'_in

theorem main_solution :
    ∀ (R : ℝ), 0 < R → ∀ u : ℂ → ℝ,
      ContDiffOn ℝ ∞ u (puncturedDisk R) → CompleteAtPuncture R u →
      (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ z ∈ puncturedDisk R,
        -b ^ 2 ≤ conformalCurvature u z ∧ conformalCurvature u z ≤ -a ^ 2) →
      ∃ δ c C : ℝ, 0 < δ ∧ δ < R ∧ 0 < c ∧ 0 < C ∧
        ∀ z ∈ puncturedDisk δ,
          c ≤ Real.exp (u z) * ‖z‖ * Real.log (R / ‖z‖) ∧
          Real.exp (u z) * ‖z‖ * Real.log (R / ‖z‖) ≤ C := by
  intro R hR u hu hcomp ⟨a, b, ha, hab, hK⟩
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨A₀, hA₀_ge1, hbd1⟩ := exists_base_A0 hR hb hu
  have hA₀_pos : 0 < A₀ := by linarith
  set δ := R * Real.exp (-A₀)
  set c := 1 / (2 * b * Real.sinh 1)
  set C := 1 / a
  have hδ_pos : 0 < δ := mul_pos hR (Real.exp_pos _)
  have hδ_lt : δ < R := by
    have : Real.exp (-A₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have hsinh1 : 0 < Real.sinh 1 := real_sinh_pos one_pos
  have hc_pos : 0 < c := by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨δ, c, C, hδ_pos, hδ_lt, hc_pos, hC_pos, fun z hz => ?_⟩
  have hz_R : z ∈ puncturedDisk R := ⟨hz.1, hz.2.trans hδ_lt⟩
  refine ⟨?_, exp_u_mul_norm_mul_log_le hR ha hu (fun w hw => (hK w hw).2) hz_R⟩
  obtain ⟨ζ, hζ_pos, hgz⟩ := exists_exp_neg_eq hR hz_R
  have hnorm_z : ‖z‖ = R * Real.exp (-ζ.re) := by rw [← hgz, norm_mul_exp_neg hR]
  have hζ_gt_A₀ : A₀ < ζ.re := by
    have hz_lt_δ : R * Real.exp (-ζ.re) < R * Real.exp (-A₀) := by rw [← hnorm_z]; exact hz.2
    have hexp_lt : Real.exp (-ζ.re) < Real.exp (-A₀) := by nlinarith
    linarith [Real.exp_lt_exp.mp hexp_lt]
  have hζ_ge1 : 1 ≤ ζ.re := by linarith
  set ε := 1 / (ζ.re + A₀)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨T, hT_ge, hbdT⟩ := exists_good_T hR ha hab hA₀_pos hε_pos hζ_ge1 hu hcomp hK
  have hT_gt1 : 1 < T := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left 28 ζ.re) hT_ge)
  have hζ_le_T : ζ.re ≤ T := le_trans (le_max_right 28 ζ.re) hT_ge
  have hphi_le := phi_le_logLift_on_Icc hR hb hA₀_pos hε_pos hT_gt1 hu
    (fun w hw => (hK w hw).1) (hbd1 ε hε_pos) hbdT ζ ⟨hζ_ge1, hζ_le_T⟩
  have hexp_phi : Real.exp (lowerBarrier b A₀ ε ζ.re) = 1 / (b * Real.sinh 1 * (ζ.re + A₀)) := by
    dsimp [lowerBarrier]
    have hεy : ε * (ζ.re + A₀) = 1 := by dsimp [ε]; field_simp [show ζ.re + A₀ ≠ 0 by linarith]
    rw [hεy, Real.exp_log (div_pos hε_pos (mul_pos hb hsinh1))]
    dsimp [ε]
    field_simp [hb.ne', hsinh1.ne', show ζ.re + A₀ ≠ 0 by linarith]
  have hre_eq : ζ.re = Real.log (R / ‖z‖) := by
    rw [hnorm_z]
    have hdiv : R / (R * Real.exp (-ζ.re)) = Real.exp ζ.re := by
      rw [Real.exp_neg]; field_simp [hR.ne']
    rw [hdiv, Real.log_exp]
  have hexp_w : Real.exp (logLift R u ζ) = Real.exp (u z) * ‖z‖ := by
    rw [exp_logLift_eq hR u ζ, hgz]
  have hle_exp := Real.exp_le_exp.mpr hphi_le
  rw [hexp_phi, hexp_w] at hle_exp
  have hsum_le : ζ.re + A₀ ≤ 2 * ζ.re := by linarith
  have h_inv_le : 1 / (2 * b * Real.sinh 1 * ζ.re) ≤ 1 / (b * Real.sinh 1 * (ζ.re + A₀)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc b * Real.sinh 1 * (ζ.re + A₀) ≤ b * Real.sinh 1 * (2 * ζ.re) :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hb.le hsinh1.le)
      _ = 2 * b * Real.sinh 1 * ζ.re := by ring
  have h1 : 1 / (2 * b * Real.sinh 1 * ζ.re) ≤ Real.exp (u z) * ‖z‖ := h_inv_le.trans hle_exp
  have hmul := mul_le_mul_of_nonneg_right h1 hζ_pos.le
  have hleft : c = (1 / (2 * b * Real.sinh 1 * ζ.re)) * ζ.re := by
    dsimp [c]; field_simp [hb.ne', hsinh1.ne', hζ_pos.ne']
  rw [hre_eq] at hmul
  rw [hre_eq] at hleft
  linarith [hmul, hleft]

end LowerBound

end MO187548Proof



theorem OMA.solution : type_of% @OMA.S_mo_187548.main := MO187548Proof.main_solution
