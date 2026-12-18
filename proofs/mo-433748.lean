import OMAStatements.S_mo_433748
import Mathlib
open scoped Real Topology
open Set Filter Metric MeasureTheory Complex
namespace Mo433748Disproof
open Real (pi_pos pi_ne_zero pi_gt_three pi_lt_four exp_pos exp_le_exp exp_lt_exp log_pos one_lt_exp_iff one_le_exp add_one_le_exp norm_eq_abs norm_of_nonneg norm_of_nonpos cos_nonneg_of_mem_Icc cos_abs cos_le_one sin_le cosh_pos sinh_pos_iff one_le_cosh sqrt_pos sq_sqrt sqrt_nonneg sqrt_le_sqrt)
open intervalIntegral (integral_eq_sub_of_hasDerivAt integral_add_adjacent_intervals norm_integral_le_of_norm_le_const)
open ContinuousLinearMap (toSpanSingleton_apply)
open Int (fract fract_nonneg fract_lt_one)
open Function (Periodic comp_def)
open Bornology (IsBounded)

noncomputable def gCos (c : ℝ) : ℝ :=
 -(1 / 2 : ℝ) * expNegInvGlue (-4 * c) * (1 - Real.exp (-20000 * (1 + c)))
noncomputable def g (θ : ℝ) : ℝ := gCos (Real.cos θ)
noncomputable def rInCos (c : ℝ) : ℝ := Real.exp (gCos c)
noncomputable def rIn (θ : ℝ) : ℝ := Real.exp (g θ)
noncomputable def γIn (t : ℝ) : ℂ :=
 (rIn (2 * π * t) : ℂ) * exp (2 * π * I * t)
lemma contDiff_gCos : ContDiff ℝ (⊤ : ℕ∞) gCos := by
 unfold gCos
 have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun c : ℝ => expNegInvGlue (-4 * c)) :=
   expNegInvGlue.contDiff.comp (contDiff_const.mul contDiff_id)
 have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun c : ℝ => 1 - Real.exp (-20000 * (1 + c))) :=
   contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.add contDiff_id)))
 exact (contDiff_const.mul h1).mul h2
lemma contDiff_g : ContDiff ℝ (⊤ : ℕ∞) g :=
 contDiff_gCos.comp Real.contDiff_cos
lemma contDiff_rInCos : ContDiff ℝ (⊤ : ℕ∞) rInCos :=
 Real.contDiff_exp.comp contDiff_gCos
lemma contDiff_rIn : ContDiff ℝ (⊤ : ℕ∞) rIn :=
 Real.contDiff_exp.comp contDiff_g
lemma g_periodic : Periodic g (2 * π) := fun θ => by
 simp [g, Real.cos_add_two_pi]
lemma g_even (θ : ℝ) : g (-θ) = g θ := by
 simp [g, Real.cos_neg]
lemma g_eq_zero_of_cos_nonneg {θ : ℝ} (h : 0 ≤ Real.cos θ) : g θ = 0 := by
 simp only [g, gCos]
 rw [expNegInvGlue.zero_of_nonpos (by linarith)]
 ring
lemma g_pi : g π = 0 := by
 simp [g, gCos, Real.cos_pi]
lemma gCos_nonpos {c : ℝ} (hc : -1 ≤ c) : gCos c ≤ 0 := by
 unfold gCos
 have h1 : 0 ≤ expNegInvGlue (-4 * c) := expNegInvGlue.nonneg _
 have h2 : 0 ≤ 1 - Real.exp (-20000 * (1 + c)) := by
   have : -20000 * (1 + c) ≤ 0 := by linarith
   linarith [Real.exp_le_one_iff.mpr this]
 nlinarith
lemma neg_half_le_gCos {c : ℝ} (hc : -1 ≤ c) : -(1 / 2 : ℝ) ≤ gCos c := by
 unfold gCos
 have h1 : expNegInvGlue (-4 * c) ≤ 1 := by
   by_cases hpos : -4 * c ≤ 0
   · rw [expNegInvGlue.zero_of_nonpos hpos]; norm_num
   · have hgt : 0 < -4 * c := lt_of_not_ge hpos
     simp only [expNegInvGlue, not_le.mpr hgt, ↓reduceIte]
     exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr hgt.le))
 have h1' : 0 ≤ expNegInvGlue (-4 * c) := expNegInvGlue.nonneg _
 have h2 : 1 - Real.exp (-20000 * (1 + c)) ≤ 1 := by linarith [exp_pos (-20000 * (1 + c))]
 have h2' : 0 ≤ 1 - Real.exp (-20000 * (1 + c)) := by
   have : -20000 * (1 + c) ≤ 0 := by linarith
   linarith [Real.exp_le_one_iff.mpr this]
 nlinarith
lemma g_nonpos (θ : ℝ) : g θ ≤ 0 := gCos_nonpos (Real.neg_one_le_cos θ)
lemma neg_half_le_g (θ : ℝ) : -(1 / 2 : ℝ) ≤ g θ := neg_half_le_gCos (Real.neg_one_le_cos θ)
lemma rInCos_le_one {c : ℝ} (hc : -1 ≤ c) : rInCos c ≤ 1 :=
 Real.exp_le_one_iff.mpr (gCos_nonpos hc)
lemma half_le_rInCos {c : ℝ} (hc : -1 ≤ c) : (1 / 2 : ℝ) ≤ rInCos c := by
 unfold rInCos
 have h1 : -(1 / 2 : ℝ) ≤ gCos c := neg_half_le_gCos hc
 have h2 : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (gCos c) := exp_le_exp.mpr h1
 have h3 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
   rw [Real.exp_neg, one_div]
   refine inv_anti₀ (exp_pos _) ?_
   have he : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
   have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
     rw [sq, ← Real.exp_add]; norm_num
   nlinarith [exp_pos (1 / 2 : ℝ)]
 linarith
lemma rIn_le_one (θ : ℝ) : rIn θ ≤ 1 := rInCos_le_one (Real.neg_one_le_cos θ)
lemma half_le_rIn (θ : ℝ) : (1 / 2 : ℝ) ≤ rIn θ := half_le_rInCos (Real.neg_one_le_cos θ)
lemma rIn_pos (θ : ℝ) : 0 < rIn θ := by linarith [half_le_rIn θ]
lemma rIn_periodic : Periodic rIn (2 * π) := fun θ => by
 simp [rIn, g_periodic θ]
lemma rIn_even (θ : ℝ) : rIn (-θ) = rIn θ := by
 simp [rIn, g_even θ]
lemma g_le_neg_sq_near_pi {s : ℝ} (hs : |s| ≤ 1 / 200) : g (π - s) ≤ -500 * s ^ 2 := by
 have hs_le : |s| ≤ 1 := le_trans hs (by norm_num)
 have hcos_ge : 1 - s ^ 2 / 2 ≤ Real.cos s := Real.one_sub_sq_div_two_le_cos
 have hcos_le : Real.cos s ≤ 1 - s ^ 2 / 4 := by
   have h4 : Real.cos s ≤ 1 - s ^ 2 / 2 + s ^ 4 / 24 := by
     have h0 : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
       intro x hx
       have hsin : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
         intro t ht
         have hderiv : ∀ u ∈ Icc (0 : ℝ) t,
             HasDerivAt (fun y => Real.sin y - (y - y ^ 3 / 6)) (Real.cos u - (1 - u ^ 2 / 2)) u := by
           intro u _
           have hd1 := Real.hasDerivAt_sin u
           have hd2 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6) (1 - u ^ 2 / 2) u := by
             have hp : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (((3 : ℕ) * u ^ (3 - 1)) / 6) u :=
               (hasDerivAt_pow 3 u).div_const (6 : ℝ)
             have hpeq : (((3 : ℕ) * u ^ (3 - 1)) / 6 : ℝ) = u ^ 2 / 2 := by
               norm_num; ring
             rw [hpeq] at hp
             exact (hasDerivAt_id u).sub hp
           exact hd1.sub hd2
         have hmono : MonotoneOn (fun y => Real.sin y - (y - y ^ 3 / 6)) (Icc 0 t) := by
           apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
           · exact (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
           · intro u hu; exact (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
           · intro u hu
             rw [(hderiv u (interior_subset hu)).deriv]
             linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
         have hval := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
         simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at hval
         linarith
       have hderiv2 : ∀ u ∈ Icc (0 : ℝ) x,
           HasDerivAt (fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y)
             (Real.sin u - (u - u ^ 3 / 6)) u := by
         intro u _
         have hd1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24) (-u + u ^ 3 / 6) u := by
           have hp2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) u u := by
             have h := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
             have heq : (((2 : ℕ) * u ^ (2 - 1)) / 2 : ℝ) = u := by norm_num
             rwa [heq] at h
           have hp4 : HasDerivAt (fun y : ℝ => y ^ 4 / 24) (u ^ 3 / 6) u := by
             have h := (hasDerivAt_pow 4 u).div_const (24 : ℝ)
             have heq : (((4 : ℕ) * u ^ (4 - 1)) / 24 : ℝ) = u ^ 3 / 6 := by norm_num; ring
             rwa [heq] at h
           have h := ((hasDerivAt_const u (1 : ℝ)).sub hp2).add hp4
           have heq : (0 - u + u ^ 3 / 6 : ℝ) = -u + u ^ 3 / 6 := by ring
           rwa [heq] at h
         have h := hd1.sub (Real.hasDerivAt_cos u)
         have heq : (-u + u ^ 3 / 6 - -Real.sin u : ℝ) = Real.sin u - (u - u ^ 3 / 6) := by ring
         rwa [heq] at h
       have hmono2 : MonotoneOn (fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y) (Icc 0 x) := by
         apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
         · exact (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
             ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
         · intro u hu; exact (hderiv2 u (interior_subset hu)).differentiableAt.differentiableWithinAt
         · intro u hu
           rw [(hderiv2 u (interior_subset hu)).deriv]
           linarith [hsin u (interior_subset hu).1]
       have hval := hmono2 (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
       simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
         zero_div, sub_zero, add_zero, sub_self] at hval
       linarith
     rcases le_total 0 s with h | h
     · exact h0 s h
     · have hneg := h0 (-s) (by linarith)
       rw [Real.cos_neg] at hneg
       linarith [show (-s) ^ 2 = s ^ 2 by ring, show (-s) ^ 4 = s ^ 4 by ring]
   have hs2 : s ^ 2 ≤ 1 := by nlinarith [abs_le.mp hs_le]
   nlinarith [sq_nonneg s]
 have hcos_pi : Real.cos (π - s) = -Real.cos s := Real.cos_pi_sub s
 have hcs_pos : (1 / 2 : ℝ) ≤ Real.cos s := by
   have : s ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by nlinarith [abs_le.mp hs]
   linarith
 have h4c : 2 ≤ -4 * Real.cos (π - s) := by rw [hcos_pi]; linarith
 have hglue : (1 / 2 : ℝ) ≤ expNegInvGlue (-4 * Real.cos (π - s)) := by
   have hpos : 0 < -4 * Real.cos (π - s) := by linarith
   simp only [expNegInvGlue, not_le.mpr hpos, ↓reduceIte]
   have hinv : (-4 * Real.cos (π - s))⁻¹ ≤ (1 / 2 : ℝ) := by
     rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)]
     linarith
   have h1 : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(-4 * Real.cos (π - s))⁻¹) :=
     exp_le_exp.mpr (by linarith)
   have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
     rw [Real.exp_neg, one_div]
     refine inv_anti₀ (exp_pos _) ?_
     have he : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
     have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
       rw [sq, ← Real.exp_add]; norm_num
     nlinarith [exp_pos (1 / 2 : ℝ)]
   linarith
 set x : ℝ := 20000 * (1 + Real.cos (π - s))
 have hx_nonneg : 0 ≤ x := by
   simp only [x, hcos_pi]; linarith [cos_le_one s]
 have hx_le_one : x ≤ 1 := by
   simp only [x, hcos_pi]
   have hs2 : s ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by nlinarith [abs_le.mp hs]
   nlinarith
 have hx_ge : 5000 * s ^ 2 ≤ x := by
   simp only [x, hcos_pi]; linarith
 have hexp_le : Real.exp (-x) ≤ 1 - x / 2 := by
   rw [Real.exp_neg]
   have h1 : 1 + x ≤ Real.exp x := by linarith [add_one_le_exp x]
   have h2 : (Real.exp x)⁻¹ ≤ (1 + x)⁻¹ := inv_anti₀ (by linarith) h1
   have h3 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
     rw [inv_le_iff_one_le_mul₀ (by linarith)]
     nlinarith
   linarith
 have h1m : 2500 * s ^ 2 ≤ 1 - Real.exp (-20000 * (1 + Real.cos (π - s))) := by
   have hxeq : -20000 * (1 + Real.cos (π - s)) = -x := by simp only [x]; ring
   rw [hxeq]
   linarith
 unfold g gCos
 nlinarith [sq_nonneg s]
lemma contDiff_γIn : ContDiff ℝ (⊤ : ℕ∞) γIn := by
 unfold γIn
 have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (rIn (2 * π * t) : ℂ)) :=
   ofRealCLM.contDiff.comp (contDiff_rIn.comp (contDiff_const.mul contDiff_id))
 have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => exp (2 * π * I * t)) :=
   contDiff_exp.comp
     (contDiff_const.mul ofRealCLM.contDiff)
 exact h1.mul h2
lemma γIn_periodic : Periodic γIn 1 := fun t => by
 unfold γIn
 have h1 : rIn (2 * π * (t + 1)) = rIn (2 * π * t) := by
   have : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
   rw [this, rIn_periodic]
 have h2 : exp (2 * π * I * ↑(t + 1)) =
     exp (2 * π * I * ↑t) := by
   push_cast
   have : 2 * π * I * (t + 1) = 2 * π * I * t + 2 * π * I := by ring
   rw [this, exp_add, exp_two_pi_mul_I, mul_one]
 rw [h1, h2]
lemma γIn_neg (t : ℝ) : γIn (-t) = starRingEnd ℂ (γIn t) := by
 unfold γIn
 rw [map_mul, conj_ofReal, ← exp_conj]
 congr 1
 · congr 1
   have : 2 * π * (-t) = -(2 * π * t) := by ring
   rw [this, rIn_even]
 · congr 1
   simp only [map_mul, map_ofNat, conj_ofReal, conj_I, Complex.ofReal_neg]
   ring
lemma norm_γIn (t : ℝ) : ‖γIn t‖ = rIn (2 * π * t) := by
 unfold γIn
 rw [norm_mul, norm_real, norm_of_nonneg (rIn_pos _).le]
 have : ‖exp (2 * π * I * t)‖ = 1 := by
   have hre : (2 * π * I * (t : ℂ)).re = 0 := by simp
   rw [norm_exp, hre, Real.exp_zero]
 rw [this, mul_one]
lemma γIn_ne_zero (t : ℝ) : γIn t ≠ 0 := by
 intro h
 have := norm_γIn t
 rw [h, norm_zero] at this
 linarith [rIn_pos (2 * π * t)]
lemma γIn_zero : γIn 0 = 1 := by
 simp [γIn, rIn, g_eq_zero_of_cos_nonneg (by simp : (0 : ℝ) ≤ Real.cos 0)]
lemma γIn_half : γIn (1 / 2 : ℝ) = -1 := by
 unfold γIn
 have h1 : 2 * π * (1 / 2 : ℝ) = π := by ring
 rw [h1, show rIn π = 1 by simp [rIn, g_pi]]
 have h2 : (2 * π * I * ((1 / 2 : ℝ) : ℂ)) = π * I := by
   push_cast; ring
 rw [h2, exp_pi_mul_I]; norm_num
lemma γIn_injOn : InjOn γIn (Ico 0 1) := by
 intro t₁ ht₁ t₂ ht₂ h
 have hnorm : rIn (2 * π * t₁) = rIn (2 * π * t₂) := by
   rw [← norm_γIn t₁, ← norm_γIn t₂, h]
 have hexp : exp (2 * π * I * t₁) = exp (2 * π * I * t₂) := by
   have hne : (rIn (2 * π * t₁) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (rIn_pos _).ne'
   unfold γIn at h
   rw [← hnorm] at h
   exact mul_left_cancel₀ hne h
 rw [exp_eq_exp_iff_exists_int] at hexp
 rcases hexp with ⟨k, hk⟩
 have hpi : (2 * π * I : ℂ) ≠ 0 := by
   simp [pi_ne_zero, I_ne_zero]
 have hdiff : (t₁ : ℂ) - (t₂ : ℂ) = (k : ℂ) := by
   apply mul_left_cancel₀ hpi
   linear_combination hk
 have hreal : t₁ - t₂ = (k : ℝ) := by
   have := congrArg Complex.re hdiff
   simpa using this
 have hk0 : k = 0 := by
   have hlt1 : (k : ℝ) < 1 := by linarith [ht₁.2, ht₂.1]
   have hgt : (-1 : ℝ) < (k : ℝ) := by linarith [ht₁.1, ht₂.2]
   have h1 : k < 1 := by exact_mod_cast hlt1
   have h2 : -1 < k := by exact_mod_cast hgt
   omega
 subst hk0
 simp at hreal
 linarith
lemma deriv_γIn_ne_zero (t : ℝ) : deriv γIn t ≠ 0 := by
 have hd_r : HasDerivAt (fun s => rIn (2 * π * s))
     (deriv rIn (2 * π * t) * (2 * π)) t := by
   have h1 : DifferentiableAt ℝ rIn (2 * π * t) :=
     contDiff_rIn.differentiable (by simp) _
   have h2 : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
     simpa using (hasDerivAt_id t).const_mul (2 * π)
   exact h1.hasDerivAt.comp t h2
 have hd_rc : HasDerivAt (fun s : ℝ => (rIn (2 * π * s) : ℂ))
     ((deriv rIn (2 * π * t) * (2 * π) : ℝ) : ℂ) t :=
   hd_r.ofReal_comp
 have hd_exp : HasDerivAt (fun s : ℝ => exp (2 * π * I * s))
     (exp (2 * π * I * t) * (2 * π * I)) t := by
   have hlin : HasDerivAt (fun s : ℝ => (2 * π * I : ℂ) * (s : ℂ))
       (2 * π * I) t := by
     simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul (2 * π * I)
   exact hlin.cexp
 have hd : HasDerivAt γIn
     (((deriv rIn (2 * π * t) * (2 * π) : ℝ) : ℂ) *
       exp (2 * π * I * t) +
       (rIn (2 * π * t) : ℂ) *
       (exp (2 * π * I * t) * (2 * π * I))) t :=
   hd_rc.mul hd_exp
 rw [hd.deriv]
 intro hzero
 have hexp_ne : exp (2 * π * I * t) ≠ 0 := exp_ne_zero _
 have hfac : (((deriv rIn (2 * π * t) * (2 * π) : ℝ) : ℂ) +
     (rIn (2 * π * t) : ℂ) * (2 * π * I)) = 0 := by
   apply mul_right_cancel₀ hexp_ne
   linear_combination hzero
 have him := congrArg Complex.im hfac
 simp only [add_im, ofReal_im, zero_add, mul_im, ofReal_re,
   mul_zero, Complex.zero_im,
   show (2 * π * I : ℂ).im = 2 * π by simp,
   show (2 * π * I : ℂ).re = 0 by simp] at him
 have : 0 < rIn (2 * π * t) * (2 * π) := mul_pos (rIn_pos _) (by positivity)
 linarith
noncomputable def radBound (z : ℂ) : ℝ := rInCos (z.re / ‖z‖)
lemma radBound_eq_rIn_arg {z : ℂ} (hz : z ≠ 0) : radBound z = rIn (arg z) := by
 unfold radBound rInCos rIn g
 congr 2
 exact (cos_arg hz).symm
lemma radBound_smul {z : ℂ} {t : ℝ} (ht : 0 < t) : radBound (t • z) = radBound z := by
 unfold radBound
 congr 1
 simp only [real_smul, mul_re, ofReal_re, ofReal_im,
   zero_mul, sub_zero, norm_mul, norm_real, norm_of_nonneg ht.le]
 rw [mul_div_mul_left _ _ ht.ne']
lemma continuousOn_radBound : ContinuousOn radBound ({0}ᶜ : Set ℂ) := by
 unfold radBound
 refine contDiff_rInCos.continuous.comp_continuousOn ?_
 exact continuous_re.continuousOn.div continuous_norm.continuousOn
   (fun z hz => norm_ne_zero_iff.mpr hz)
lemma radBound_bounds {z : ℂ} (hz : z ≠ 0) : (1 / 2 : ℝ) ≤ radBound z ∧ radBound z ≤ 1 := by
 rw [radBound_eq_rIn_arg hz]
 exact ⟨half_le_rIn _, rIn_le_one _⟩
lemma mem_range_γIn_iff (z : ℂ) : z ∈ range γIn ↔ z ≠ 0 ∧ ‖z‖ = radBound z := by
 constructor
 · rintro ⟨t, rfl⟩
   refine ⟨γIn_ne_zero t, ?_⟩
   rw [norm_γIn, radBound_eq_rIn_arg (γIn_ne_zero t)]
   have hcos : Real.cos (arg (γIn t)) = Real.cos (2 * π * t) := by
     rw [cos_arg (γIn_ne_zero t), norm_γIn]
     unfold γIn
     have hexp : exp (2 * π * I * t) =
         Complex.cos ((2 * π * t : ℝ) : ℂ) + Complex.sin ((2 * π * t : ℝ) : ℂ) * I := by
       rw [show (2 * π * I * (t : ℂ)) = ((2 * π * t : ℝ) : ℂ) * I by
         push_cast; ring]
       exact exp_mul_I _
     rw [hexp]
     simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
       add_re, I_re, mul_zero, I_im, mul_one,
       cos_ofReal_re, sin_ofReal_im, sub_self, add_zero]
     rw [mul_div_cancel_left₀ _ (rIn_pos _).ne']
   simp only [rIn, g, hcos]
 · rintro ⟨hz, hnorm⟩
   refine ⟨arg z / (2 * π), ?_⟩
   unfold γIn
   have harg : 2 * π * (arg z / (2 * π)) = arg z := by
     field_simp [pi_ne_zero]
   rw [harg, ← radBound_eq_rIn_arg hz, ← hnorm]
   have h2 : (2 * π * I * ((arg z / (2 * π) : ℝ) : ℂ)) =
       (arg z : ℂ) * I := by
     push_cast; field_simp [pi_ne_zero]
   rw [h2]
   exact norm_mul_exp_arg_mul_I z
def DIn : Set ℂ := {z : ℂ | z = 0 ∨ ‖z‖ < radBound z}
def DOut : Set ℂ := {z : ℂ | z ≠ 0 ∧ radBound z < ‖z‖}
lemma isOpen_DIn : IsOpen DIn := by
 rw [Metric.isOpen_iff]
 intro z hz
 by_cases h0 : z = 0
 · subst h0
   refine ⟨1 / 2, by norm_num, fun w hw => ?_⟩
   by_cases hw0 : w = 0
   · exact Or.inl hw0
   · right
     have hwlt : ‖w‖ < 1 / 2 := by simpa [mem_ball, dist_zero_right] using hw
     exact lt_of_lt_of_le hwlt (radBound_bounds hw0).1
 · have hlt : ‖z‖ < radBound z := hz.resolve_left h0
   have hcont : ContinuousAt (fun w : ℂ => radBound w - ‖w‖) z :=
     (continuousOn_radBound.continuousAt (isOpen_ne.mem_nhds h0)).sub continuous_norm.continuousAt
   have hpos : 0 < radBound z - ‖z‖ := sub_pos.mpr hlt
   have hev : ∀ᶠ w in 𝓝 z, 0 < radBound w - ‖w‖ := hcont.eventually (Ioi_mem_nhds hpos)
   rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hball⟩
   refine ⟨ε, hε, fun w hw => ?_⟩
   by_cases hw0 : w = 0
   · exact Or.inl hw0
   · exact Or.inr (sub_pos.mp (hball hw))
lemma isOpen_DOut : IsOpen DOut := by
 have h1 : DOut = {0}ᶜ ∩ {z : ℂ | radBound z < ‖z‖} := by ext z; simp [DOut]
 rw [h1]
 have hcont : ContinuousOn (fun z : ℂ => ‖z‖ - radBound z) ({0}ᶜ : Set ℂ) :=
   continuous_norm.continuousOn.sub continuousOn_radBound
 have := hcont.isOpen_inter_preimage isOpen_ne (isOpen_Ioi (a := (0 : ℝ)))
 convert this using 1
 ext z; simp [sub_pos]
lemma isPreconnected_DIn : IsPreconnected DIn := by
 have h0 : (0 : ℂ) ∈ DIn := Or.inl rfl
 refine isPreconnected_of_forall_pair ?_
 intro x hx y hy
 have hseg : ∀ z ∈ DIn, ∃ s : Set ℂ, s ⊆ DIn ∧ IsPreconnected s ∧ (0 : ℂ) ∈ s ∧ z ∈ s := by
   intro z hz
   refine ⟨(fun t : ℝ => t • z) '' Icc (0 : ℝ) 1, ?_, ?_, ⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩⟩
   · rintro _ ⟨t, ht, rfl⟩
     rcases eq_or_lt_of_le ht.1 with rfl | htpos
     · exact Or.inl (by simp)
     · by_cases hz0 : z = 0
       · exact Or.inl (by simp [hz0])
       · right
         rw [radBound_smul htpos, norm_smul, norm_of_nonneg htpos.le]
         calc t * ‖z‖ ≤ 1 * ‖z‖ := by nlinarith [norm_nonneg z, ht.2]
           _ = ‖z‖ := one_mul _
           _ < radBound z := hz.resolve_left hz0
   · exact isPreconnected_Icc.image _ (continuous_id.smul continuous_const).continuousOn
 rcases hseg x hx with ⟨sx, hsx, hcx, h0x, hxx⟩
 rcases hseg y hy with ⟨sy, hsy, hcy, h0y, hyy⟩
 exact ⟨sx ∪ sy, Set.union_subset hsx hsy, Or.inl hxx, Or.inr hyy, hcx.union' ⟨0, h0x, h0y⟩ hcy⟩
lemma isPreconnected_DOut : IsPreconnected DOut := by
 have hbig : {w : ℂ | (2 : ℝ) < ‖w‖} ⊆ DOut := by
   intro w hw
   have hw2 : (2 : ℝ) < ‖w‖ := hw
   have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw2; norm_num at hw2
   exact ⟨hw0, lt_of_le_of_lt (radBound_bounds hw0).2 (by linarith)⟩
 have hbig_conn : IsPreconnected {w : ℂ | (2 : ℝ) < ‖w‖} := by
   have himg : (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) ''
       (Ioi (2 : ℝ) ×ˢ Set.univ) = {w : ℂ | (2 : ℝ) < ‖w‖} := by
     ext w
     constructor
     · rintro ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
       simp only [mem_Ioi] at hr
       change (2 : ℝ) < ‖(r : ℂ) * exp ((θ : ℂ) * I)‖
       rw [norm_mul, norm_real, norm_of_nonneg (by linarith : (0 : ℝ) ≤ r)]
       have : ‖exp ((θ : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I θ
       rw [this, mul_one]; exact hr
     · intro hw
       refine ⟨(‖w‖, arg w), ⟨hw, trivial⟩, ?_⟩
       exact norm_mul_exp_arg_mul_I w
   rw [← himg]
   refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ ?_
   exact ((ofRealCLM.continuous.comp continuous_fst).mul
     (continuous_exp.comp ((ofRealCLM.continuous.comp continuous_snd).mul
       continuous_const))).continuousOn
 refine isPreconnected_of_forall_pair ?_
 intro x hx y hy
 have hray : ∀ z ∈ DOut, ∃ s : Set ℂ, s ⊆ DOut ∧ IsPreconnected s ∧ z ∈ s ∧
     (s ∩ {w : ℂ | (2 : ℝ) < ‖w‖}).Nonempty := by
   intro z hz
   refine ⟨(fun t : ℝ => t • z) '' Ici (1 : ℝ), ?_, ?_, ⟨1, by simp, by simp⟩, ?_⟩
   · rintro _ ⟨t, ht, rfl⟩
     have htpos : 0 < t := by linarith [mem_Ici.mp ht]
     refine ⟨smul_ne_zero htpos.ne' hz.1, ?_⟩
     rw [radBound_smul htpos, norm_smul, norm_of_nonneg htpos.le]
     calc radBound z < ‖z‖ := hz.2
       _ = 1 * ‖z‖ := (one_mul _).symm
       _ ≤ t * ‖z‖ := by nlinarith [norm_nonneg z, mem_Ici.mp ht]
   · exact isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn
   · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
     set T : ℝ := max 1 (3 / ‖z‖)
     refine ⟨T • z, ⟨T, mem_Ici.mpr (le_max_left 1 (3 / ‖z‖)), rfl⟩, ?_⟩
     have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
     change (2 : ℝ) < ‖T • z‖
     rw [norm_smul, norm_of_nonneg hTpos.le]
     have h1 : 3 / ‖z‖ ≤ T := le_max_right _ _
     have h2 : 3 ≤ T * ‖z‖ := by rwa [div_le_iff₀ hzpos] at h1
     linarith
 rcases hray x hx with ⟨sx, hsx, hcx, hxx, hix⟩
 rcases hray y hy with ⟨sy, hsy, hcy, hyy, hiy⟩
 have h1 : IsPreconnected (sx ∪ {w : ℂ | (2 : ℝ) < ‖w‖}) := hcx.union' hix hbig_conn
 have h2 : IsPreconnected ((sx ∪ {w : ℂ | (2 : ℝ) < ‖w‖}) ∪ sy) := by
   refine h1.union' ?_ hcy
   rcases hiy with ⟨w, hw1, hw2⟩
   exact ⟨w, Or.inr hw2, hw1⟩
 exact ⟨(sx ∪ {w : ℂ | (2 : ℝ) < ‖w‖}) ∪ sy,
   Set.union_subset (Set.union_subset hsx hbig) hsy, Or.inl (Or.inl hxx), Or.inr hyy, h2⟩
lemma compl_range_γIn : (range γIn)ᶜ = DIn ∪ DOut := by
 ext z
 simp only [Set.mem_compl_iff, mem_range_γIn_iff, Set.mem_union, DIn, DOut, mem_ofPred_eq]
 by_cases hz : z = 0
 · simp [hz]
 · simp only [hz, false_or, ne_eq, not_false_eq_true, true_and]
   exact ne_iff_lt_or_gt (a := ‖z‖) (b := radBound z)
lemma disjoint_DIn_DOut : Disjoint DIn DOut := by
 rw [disjoint_left]
 intro z hz1 hz2
 rcases hz1 with rfl | hlt
 · exact hz2.1 rfl
 · linarith [hz2.2]
lemma isBounded_DIn : IsBounded DIn := by
 refine (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
 intro z hz
 rw [mem_ball, dist_zero_right]
 rcases hz with rfl | hlt
 · simp
 · by_cases hz0 : z = 0
   · simp [hz0]
   · exact lt_of_lt_of_le hlt (radBound_bounds hz0).2
lemma not_isBounded_DOut : ¬ IsBounded DOut := by
 intro hb
 rw [Metric.isBounded_iff_subset_ball (0 : ℂ)] at hb
 rcases hb with ⟨R, hR⟩
 set w : ℂ := ((max R 2 + 1 : ℝ) : ℂ)
 have hw_norm : ‖w‖ = max R 2 + 1 := by
   simp only [w, norm_real, norm_of_nonneg (by positivity : (0 : ℝ) ≤ max R 2 + 1)]
 have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw_norm; linarith [le_max_right R 2]
 have hw_mem : w ∈ DOut := ⟨hw0, lt_of_le_of_lt (radBound_bounds hw0).2 (by linarith [le_max_right R 2])⟩
 have := hR hw_mem
 rw [mem_ball, dist_zero_right, hw_norm] at this
 linarith [le_max_left R 2]
lemma connectedComponentIn_DIn {z : ℂ} (hz : z ∈ DIn) :
   connectedComponentIn (range γIn)ᶜ z = DIn := by
 have hsub : DIn ⊆ connectedComponentIn (range γIn)ᶜ z :=
   isPreconnected_DIn.subset_connectedComponentIn hz (by rw [compl_range_γIn]; exact Set.subset_union_left)
 refine Set.Subset.antisymm ?_ hsub
 intro w hw
 have hconn : IsPreconnected (connectedComponentIn (range γIn)ᶜ z) :=
   isPreconnected_connectedComponentIn
 have hcov : connectedComponentIn (range γIn)ᶜ z ⊆ DIn ∪ DOut := by
   rw [← compl_range_γIn]; exact connectedComponentIn_subset _ _
 by_contra hw_not
 have hw_out : w ∈ DOut := (hcov hw).resolve_left hw_not
 have hzmem : z ∈ connectedComponentIn (range γIn)ᶜ z :=
   mem_connectedComponentIn (by rw [compl_range_γIn]; exact Or.inl hz)
 rcases hconn DIn DOut isOpen_DIn isOpen_DOut hcov ⟨z, hzmem, hz⟩ ⟨w, hw, hw_out⟩ with ⟨u, _, hu1, hu2⟩
 exact disjoint_left.mp disjoint_DIn_DOut hu1 hu2
lemma connectedComponentIn_DOut {z : ℂ} (hz : z ∈ DOut) :
   connectedComponentIn (range γIn)ᶜ z = DOut := by
 have hsub : DOut ⊆ connectedComponentIn (range γIn)ᶜ z :=
   isPreconnected_DOut.subset_connectedComponentIn hz (by rw [compl_range_γIn]; exact Set.subset_union_right)
 refine Set.Subset.antisymm ?_ hsub
 intro w hw
 have hconn : IsPreconnected (connectedComponentIn (range γIn)ᶜ z) :=
   isPreconnected_connectedComponentIn
 have hcov : connectedComponentIn (range γIn)ᶜ z ⊆ DIn ∪ DOut := by
   rw [← compl_range_γIn]; exact connectedComponentIn_subset _ _
 by_contra hw_not
 have hw_in : w ∈ DIn := (hcov hw).resolve_right hw_not
 have hzmem : z ∈ connectedComponentIn (range γIn)ᶜ z :=
   mem_connectedComponentIn (by rw [compl_range_γIn]; exact Or.inr hz)
 rcases hconn DIn DOut isOpen_DIn isOpen_DOut hcov ⟨w, hw, hw_in⟩ ⟨z, hzmem, hz⟩ with ⟨u, _, hu1, hu2⟩
 exact disjoint_left.mp disjoint_DIn_DOut hu1 hu2
lemma enclosed_range_γIn : OMA.S_mo_433748.enclosed (range γIn) = range γIn ∪ DIn := by
 ext z
 simp only [OMA.S_mo_433748.enclosed, Set.mem_union, mem_ofPred_eq]
 constructor
 · rintro (h | ⟨hc, hb⟩)
   · exact Or.inl h
   · rw [compl_range_γIn] at hc
     rcases hc with h1 | h2
     · exact Or.inr h1
     · rw [connectedComponentIn_DOut h2] at hb
       exact absurd hb not_isBounded_DOut
 · rintro (h | h)
   · exact Or.inl h
   · right
     refine ⟨by rw [compl_range_γIn]; exact Or.inl h, ?_⟩
     rw [connectedComponentIn_DIn h]
     exact isBounded_DIn
lemma enclosed_range_γIn_subset_closedBall :
   OMA.S_mo_433748.enclosed (range γIn) ⊆ closedBall 0 1 := by
 rw [enclosed_range_γIn]
 intro z hz
 rw [mem_closedBall, dist_zero_right]
 rcases hz with ⟨t, rfl⟩ | (rfl | hlt)
 · rw [norm_γIn]; exact rIn_le_one _
 · simp
 · by_cases hz0 : z = 0
   · simp [hz0]
   · exact le_trans hlt.le (radBound_bounds hz0).2
lemma range_γIn_inter_sphere_nonempty : (range γIn ∩ sphere 0 1).Nonempty :=
 ⟨1, ⟨0, γIn_zero⟩, by simp⟩
lemma interior_enclosed_range_γIn :
   interior (OMA.S_mo_433748.enclosed (range γIn)) = DIn := by
 rw [enclosed_range_γIn]
 refine Set.Subset.antisymm ?_ (interior_maximal Set.subset_union_right isOpen_DIn)
 intro z hz
 have hmem := interior_subset hz
 rcases hmem with hrange | hdin
 · exfalso
   rw [mem_range_γIn_iff] at hrange
   rcases Metric.isOpen_iff.mp isOpen_interior z hz with ⟨ε, hε, hball⟩
   set t : ℝ := 1 + ε / (2 * ‖z‖)
   have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hrange.1
   have ht1 : 1 < t := by simp only [t]; linarith [div_pos hε (by positivity : 0 < 2 * ‖z‖)]
   have hdist : dist (t • z) z < ε := by
     rw [dist_eq_norm, show t • z - z = (t - 1) • z by rw [sub_smul, one_smul],
       norm_smul, norm_of_nonneg (by linarith), show t - 1 = ε / (2 * ‖z‖) by simp [t]]
     field_simp [hzpos.ne']
     linarith
   have hin : t • z ∈ range γIn ∪ DIn := interior_subset (hball hdist)
   have hout : t • z ∈ DOut := by
     refine ⟨smul_ne_zero (by linarith) hrange.1, ?_⟩
     rw [radBound_smul (by linarith), norm_smul, norm_of_nonneg (by linarith), hrange.2]
     have hrb : 0 < radBound z := by linarith [(radBound_bounds hrange.1).1]
     nlinarith
   rcases hin with h1 | h2
   · rw [mem_range_γIn_iff] at h1; linarith [h1.2, hout.2]
   · exact disjoint_left.mp disjoint_DIn_DOut h2 hout
 · exact hdin
lemma contDiff_deriv_infty {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
   ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
 have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
 have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (fderiv ℝ f x) 1) :=
   (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp h1
 exact h2
lemma periodic_deriv {f : ℝ → ℂ} {T : ℝ} (hf : Periodic f T) :
   Periodic (deriv f) T := fun x => by
 have h1 : deriv (fun y => f (y + T)) x = deriv f (x + T) := deriv_comp_add_const f T x
 have h2 : (fun y => f (y + T)) = f := funext hf
 rw [h2] at h1
 exact h1.symm
lemma contDiffAt_cdiv_real {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
   {f g : H → ℂ} {x : H}
   (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) (hgx : g x ≠ 0) :
   ContDiffAt ℝ (⊤ : ℕ∞) (fun y => f y / g y) x := by
 have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℂ => z⁻¹) (g x) :=
   (contDiffAt_inv ℂ hgx).restrict_scalars ℝ
 simpa [div_eq_mul_inv] using hf.mul (hinv.comp x hg)
lemma contDiff_cdiv_real {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
   {f g : H → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
   (hgne : ∀ x, g x ≠ 0) :
   ContDiff ℝ (⊤ : ℕ∞) (fun y => f y / g y) :=
 contDiff_iff_contDiffAt.mpr fun x => contDiffAt_cdiv_real hf.contDiffAt hg.contDiffAt (hgne x)
lemma contDiff_intervalIntegral_smul {H : Type}
   [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
   (n : ℕ) :
   ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
     {K : H × ℝ → E} {μ : ℝ → ℝ},
     ContDiff ℝ (⊤ : ℕ∞) K → Continuous μ →
     ContDiff ℝ (n : WithTop ℕ∞) (fun x : H => ∫ u in (0 : ℝ)..1, μ u • K (x, u)) := by
 induction n with
 | zero =>
   intro E _ _ _ K μ hK hμ
   rw [Nat.cast_zero, contDiff_zero]
   rw [continuous_iff_continuousAt]
   intro x₀
   have hcomp : IsCompact (closedBall x₀ 1 ×ˢ Icc (0 : ℝ) 1) :=
     (isCompact_closedBall x₀ 1).prod isCompact_Icc
   have hcont : Continuous (fun p : H × ℝ => μ p.2 • K p) :=
     (hμ.comp continuous_snd).smul hK.continuous
   rcases hcomp.exists_bound_of_continuousOn hcont.continuousOn with ⟨C, hC⟩
   have hbound : ∀ᶠ x in 𝓝 x₀, ∀ᵐ u ∂volume, u ∈ uIoc (0 : ℝ) 1 →
       ‖μ u • K (x, u)‖ ≤ C := by
     filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
     refine Eventually.of_forall fun u hu => ?_
     have hu' : u ∈ Icc (0 : ℝ) 1 := by
       rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
       exact ⟨hu.1.le, hu.2⟩
     exact hC (x, u) ⟨hx, hu'⟩
   have hmeas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun u => μ u • K (x, u))
       (volume.restrict (uIoc (0 : ℝ) 1)) :=
     Eventually.of_forall fun x =>
       (hμ.smul (hK.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
   have hlim : ∀ᵐ u ∂volume, u ∈ uIoc (0 : ℝ) 1 →
       Tendsto (fun x => μ u • K (x, u)) (𝓝 x₀) (𝓝 (μ u • K (x₀, u))) :=
     Eventually.of_forall fun u _ =>
       (continuous_const.smul (hK.continuous.comp (continuous_id.prodMk continuous_const))).continuousAt
   exact intervalIntegral.continuousAt_of_dominated_interval hmeas hbound
     intervalIntegrable_const hlim
 | succ n ih =>
   intro E _ _ _ K μ hK hμ
   let inlL : H →L[ℝ] H × ℝ := ContinuousLinearMap.inl ℝ H ℝ
   let K' : H × ℝ → (H →L[ℝ] E) := fun p => (fderiv ℝ K p).comp inlL
   have hK'_smooth : ContDiff ℝ (⊤ : ℕ∞) K' := by
     have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ K) := hK.fderiv_right (by simp)
     have hpost : ContDiff ℝ (⊤ : ℕ∞) (fun L : (H × ℝ) →L[ℝ] E => L.comp inlL) :=
       (ContinuousLinearMap.compL ℝ H (H × ℝ) E).flip inlL |>.contDiff
     exact hpost.comp hfd
   have hderiv : ∀ x : H, HasFDerivAt (fun y : H => ∫ u in (0 : ℝ)..1, μ u • K (y, u))
       (∫ u in (0 : ℝ)..1, μ u • K' (x, u)) x := by
     intro x₀
     have hcomp : IsCompact (closedBall x₀ 1 ×ˢ Icc (0 : ℝ) 1) :=
       (isCompact_closedBall x₀ 1).prod isCompact_Icc
     have hcont' : Continuous (fun p : H × ℝ => μ p.2 • K' p) :=
       (hμ.comp continuous_snd).smul hK'_smooth.continuous
     rcases hcomp.exists_bound_of_continuousOn hcont'.continuousOn with ⟨C, hC⟩
     refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
       (F := fun x u => μ u • K (x, u)) (F' := fun x u => μ u • K' (x, u))
       (bound := fun _ => C)
       (s := closedBall x₀ 1) (Metric.closedBall_mem_nhds x₀ zero_lt_one)
       (Eventually.of_forall fun x =>
         (hμ.smul (hK.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
       ((hμ.smul (hK.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1)
       ((hμ.smul (hK'_smooth.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
       ?_ intervalIntegrable_const ?_
     · refine (ae_restrict_mem measurableSet_uIoc).mono fun u hu x hx => ?_
       have hu' : u ∈ Icc (0 : ℝ) 1 := by
         rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
         exact ⟨hu.1.le, hu.2⟩
       exact hC (x, u) ⟨hx, hu'⟩
     · refine Eventually.of_forall fun u x _ => ?_
       have hdK : HasFDerivAt K (fderiv ℝ K (x, u)) (x, u) :=
         (hK.differentiable (by simp) (x, u)).hasFDerivAt
       have hdinl : HasFDerivAt (fun y : H => (y, u)) inlL x := by
         have h1 : HasFDerivAt (fun y : H => (y, u)) ((ContinuousLinearMap.id ℝ H).prod 0) x :=
           (hasFDerivAt_id x).prodMk (hasFDerivAt_const u x)
         have h2 : (ContinuousLinearMap.id ℝ H).prod (0 : H →L[ℝ] ℝ) = inlL := by
           ext v <;> rfl
         rwa [h2] at h1
       exact (hdK.comp x hdinl).const_smul (μ u)
   rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
   refine ⟨fun x => (hderiv x).differentiableAt, by simp, ?_⟩
   have hfeq : fderiv ℝ (fun x : H => ∫ u in (0 : ℝ)..1, μ u • K (x, u)) =
       fun x : H => ∫ u in (0 : ℝ)..1, μ u • K' (x, u) :=
     funext fun x => (hderiv x).fderiv
   rw [hfeq]
   exact ih hK'_smooth hμ
lemma contDiff_infty_intervalIntegral_smul {H E : Type}
   [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
   [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
   {K : H × ℝ → E} {μ : ℝ → ℝ}
   (hK : ContDiff ℝ (⊤ : ℕ∞) K) (hμ : Continuous μ) :
   ContDiff ℝ (⊤ : ℕ∞) (fun x : H => ∫ u in (0 : ℝ)..1, μ u • K (x, u)) :=
 contDiff_infty.mpr fun n => contDiff_intervalIntegral_smul n hK hμ
lemma contDiff_infty_intervalIntegral {H E : Type}
   [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
   [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
   {K : H × ℝ → E} (hK : ContDiff ℝ (⊤ : ℕ∞) K) :
   ContDiff ℝ (⊤ : ℕ∞) (fun x : H => ∫ u in (0 : ℝ)..1, K (x, u)) := by
 simpa using contDiff_infty_intervalIntegral_smul (μ := fun _ => (1 : ℝ)) hK continuous_const
noncomputable def γOut (r t : ℝ) : ℂ :=
 (r : ℂ) * exp (2 * π * I * t)
lemma contDiff_γOut (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (γOut r) :=
 contDiff_const.mul (contDiff_exp.comp (contDiff_const.mul ofRealCLM.contDiff))
lemma γOut_periodic (r : ℝ) : Periodic (γOut r) 1 := fun t => by
 unfold γOut
 congr 1
 push_cast
 have : 2 * π * I * (t + 1) = 2 * π * I * t + 2 * π * I := by ring
 rw [this, exp_add, exp_two_pi_mul_I, mul_one]
lemma deriv_γOut (r t : ℝ) : deriv (γOut r) t = (2 * π * I) * γOut r t := by
 have hd : HasDerivAt (γOut r) ((r : ℂ) * (exp (2 * π * I * t) *
     (2 * π * I))) t := by
   have hlin : HasDerivAt (fun s : ℝ => (2 * π * I : ℂ) * (s : ℂ))
       (2 * π * I) t := by
     simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul (2 * π * I)
   exact hlin.cexp.const_mul (r : ℂ)
 rw [hd.deriv]; unfold γOut; ring
lemma norm_γOut {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖γOut r t‖ = r := by
 unfold γOut
 rw [norm_mul, norm_real, norm_of_nonneg hr]
 have : ‖exp (2 * π * I * t)‖ = 1 := by
   have hre : (2 * π * I * (t : ℂ)).re = 0 := by simp
   rw [norm_exp, hre, Real.exp_zero]
 rw [this, mul_one]
lemma γOut_sub_γIn_ne_zero {r : ℝ} (hr : 1 < r) (s t : ℝ) : γOut r t - γIn s ≠ 0 := by
 intro h
 have heq : γOut r t = γIn s := sub_eq_zero.mp h
 have h1 := norm_γOut (by linarith) t
 rw [heq, norm_γIn] at h1
 linarith [rIn_le_one (2 * π * s)]
lemma γIn_sub_γOut_ne_zero {r : ℝ} (hr : 1 < r) (s t : ℝ) : γIn t - γOut r s ≠ 0 :=
 fun h => γOut_sub_γIn_ne_zero hr t s (by rw [← neg_sub, h, neg_zero])
noncomputable def KInIn (s t : ℝ) : ℝ :=
 if γIn t = γIn s then (deriv (deriv γIn) s / (2 * deriv γIn s)).im
 else (deriv γIn t / (γIn t - γIn s)).im
noncomputable def KInOut (r s t : ℝ) : ℝ :=
 (deriv (γOut r) t / (γOut r t - γIn s)).im
noncomputable def KOutIn (r s t : ℝ) : ℝ :=
 (deriv γIn t / (γIn t - γOut r s)).im
lemma circle_kernel_eq_pi {r : ℝ} (hr : 0 < r) {s t : ℝ} (hne : γOut r t ≠ γOut r s) :
   (deriv (γOut r) t / (γOut r t - γOut r s)).im = π := by
 rw [deriv_γOut]
 set w : ℂ := γOut r t / γOut r s
 have hs0 : γOut r s ≠ 0 := by
   intro h; have := norm_γOut hr.le s; rw [h, norm_zero] at this; linarith
 have hw_norm : ‖w‖ = 1 := by
   simp only [w, norm_div, norm_γOut hr.le]
   exact div_self hr.ne'
 have hw_ne1 : w ≠ 1 := by
   intro h; apply hne
   have := congrArg (· * γOut r s) h
   simp only [w, div_mul_cancel₀ _ hs0, one_mul] at this
   exact this
 have hfrac : (2 * π * I * γOut r t) / (γOut r t - γOut r s) =
     2 * π * I * (w / (w - 1)) := by
   have h1 : γOut r t = w * γOut r s := (div_mul_cancel₀ _ hs0).symm
   have h2 : γOut r t - γOut r s = (w - 1) * γOut r s := by rw [h1]; ring
   rw [h2, h1]
   field_simp [hs0, sub_ne_zero.mpr hw_ne1]
 rw [hfrac]
 have hre : (w / (w - 1)).re = 1 / 2 := by
   have hmul : w / (w - 1) = (w * (starRingEnd ℂ w - 1)) / ((w - 1) * (starRingEnd ℂ w - 1)) := by
     have hconj : starRingEnd ℂ w - 1 ≠ 0 := by
       intro hc
       have := congrArg (starRingEnd ℂ) hc
       simp only [map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply, map_one, map_zero] at this
       exact hw_ne1 (sub_eq_zero.mp this)
     field_simp [hconj]
   have hww : w * starRingEnd ℂ w = 1 := by
     rw [Complex.mul_conj, normSq_eq_norm_sq, hw_norm]; norm_num
   have hden : (w - 1) * (starRingEnd ℂ w - 1) = ((‖w - 1‖ ^ 2 : ℝ) : ℂ) := by
     rw [show starRingEnd ℂ w - 1 = starRingEnd ℂ (w - 1) by simp,
       Complex.mul_conj, normSq_eq_norm_sq]
   have hnum : w * (starRingEnd ℂ w - 1) = 1 - w := by
     rw [mul_sub, hww, mul_one]
   have hnum_re : (1 - w).re = ‖w - 1‖ ^ 2 / 2 := by
     have hsq : (‖w - 1‖ ^ 2 : ℝ) = Complex.normSq (w - 1) := (normSq_eq_norm_sq _).symm
     rw [hsq, Complex.normSq_apply]
     have hwsq : w.re * w.re + w.im * w.im = 1 := by
       have := normSq_eq_norm_sq w
       rw [hw_norm, one_pow, Complex.normSq_apply] at this
       linarith
     simp only [sub_re, one_re, sub_im, Complex.one_im, sub_zero]
     linarith
   rw [hmul, hnum, hden, div_ofReal_re, hnum_re]
   have hne0 : ‖w - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw_ne1)
   have hpos : (‖w - 1‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hne0
   field_simp [hpos, hne0]
 have him : (2 * π * I * (w / (w - 1))).im = 2 * π * (w / (w - 1)).re := by
   simp only [mul_im, show (2 * π * I : ℂ).re = 0 by simp,
     show (2 * π * I : ℂ).im = 2 * π by simp, zero_mul, zero_add]
 rw [him, hre]; ring
lemma contDiff_KInOut {r : ℝ} (hr : 1 < r) :
   ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => KInOut r p.1 p.2) := by
 unfold KInOut
 have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv (γOut r) p.2) :=
   (contDiff_deriv_infty (contDiff_γOut r)).comp contDiff_snd
 have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => γOut r p.2 - γIn p.1) :=
   ((contDiff_γOut r).comp contDiff_snd).sub (contDiff_γIn.comp contDiff_fst)
 exact imCLM.contDiff.comp (contDiff_cdiv_real h1 h2 fun p => γOut_sub_γIn_ne_zero hr p.1 p.2)
lemma contDiff_KOutIn {r : ℝ} (hr : 1 < r) :
   ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => KOutIn r p.1 p.2) := by
 unfold KOutIn
 have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv γIn p.2) :=
   (contDiff_deriv_infty contDiff_γIn).comp contDiff_snd
 have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => γIn p.2 - γOut r p.1) :=
   (contDiff_γIn.comp contDiff_snd).sub ((contDiff_γOut r).comp contDiff_fst)
 exact imCLM.contDiff.comp (contDiff_cdiv_real h1 h2 fun p => γIn_sub_γOut_ne_zero hr p.1 p.2)
lemma KInIn_periodic_left (t : ℝ) : Periodic (fun s => KInIn s t) 1 := fun s => by
 unfold KInIn
 have h1 : γIn (s + 1) = γIn s := γIn_periodic s
 have h2 : deriv γIn (s + 1) = deriv γIn s := periodic_deriv γIn_periodic s
 have h3 : deriv (deriv γIn) (s + 1) = deriv (deriv γIn) s := periodic_deriv (periodic_deriv γIn_periodic) s
 simp [h1, h2, h3]
lemma KInIn_periodic_right (s : ℝ) : Periodic (fun t => KInIn s t) 1 := fun t => by
 unfold KInIn
 have h1 : γIn (t + 1) = γIn t := γIn_periodic t
 have h2 : deriv γIn (t + 1) = deriv γIn t := periodic_deriv γIn_periodic t
 simp [h1, h2]
lemma KInOut_periodic_left (r t : ℝ) : Periodic (fun s => KInOut r s t) 1 := fun s => by
 simp [KInOut, γIn_periodic s]
lemma KInOut_periodic_right (r s : ℝ) : Periodic (fun t => KInOut r s t) 1 := fun t => by
 simp [KInOut, γOut_periodic r t, periodic_deriv (γOut_periodic r) t]
lemma KOutIn_periodic_left (r t : ℝ) : Periodic (fun s => KOutIn r s t) 1 := fun s => by
 simp [KOutIn, γOut_periodic r s]
lemma KOutIn_periodic_right (r s : ℝ) : Periodic (fun t => KOutIn r s t) 1 := fun t => by
 simp [KOutIn, γIn_periodic t, periodic_deriv γIn_periodic t]
lemma contDiff_KInIn : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => KInIn p.1 p.2) := by
 rw [contDiff_iff_contDiffAt]
 intro ⟨s₀, t₀⟩
 by_cases heq : γIn t₀ = γIn s₀
 ·
   have hshift : ∃ k : ℤ, t₀ = s₀ + k := by
     have ht := γIn_periodic.int_mul (⌊t₀⌋ : ℤ) (fract t₀)
     have hs := γIn_periodic.int_mul (⌊s₀⌋ : ℤ) (fract s₀)
     have h1 : γIn (fract t₀) = γIn (fract s₀) := by
       have ht' : fract t₀ + (⌊t₀⌋ : ℤ) * 1 = t₀ := by unfold fract; ring
       have hs' : fract s₀ + (⌊s₀⌋ : ℤ) * 1 = s₀ := by unfold fract; ring
       rw [← ht', ← hs'] at heq
       rw [ht, hs] at heq
       exact heq
     have h2 := γIn_injOn ⟨fract_nonneg t₀, fract_lt_one t₀⟩
       ⟨fract_nonneg s₀, fract_lt_one s₀⟩ h1
     refine ⟨⌊t₀⌋ - ⌊s₀⌋, ?_⟩
     simp only [fract] at h2
     push_cast; linarith
   rcases hshift with ⟨k, hk⟩
   let H : ℝ × ℝ → ℂ := fun p => ∫ u in (0 : ℝ)..1, deriv γIn (p.1 + u * (p.2 - k - p.1))
   let G : ℝ × ℝ → ℂ := fun p => ∫ u in (0 : ℝ)..1,
     ((1 - u : ℝ) : ℂ) * ∫ v in (0 : ℝ)..1,
       deriv (deriv γIn) (p.1 + (u + v * (1 - u)) * (p.2 - k - p.1))
   have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) H := by
     refine contDiff_infty_intervalIntegral (K := fun q : (ℝ × ℝ) × ℝ =>
       deriv γIn (q.1.1 + q.2 * (q.1.2 - k - q.1.1))) ?_
     exact (contDiff_deriv_infty contDiff_γIn).comp
       ((contDiff_fst.comp contDiff_fst).add
         (contDiff_snd.mul (((contDiff_snd.comp contDiff_fst).sub contDiff_const).sub
           (contDiff_fst.comp contDiff_fst))))
   have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G := by
     have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ =>
         ∫ v in (0 : ℝ)..1,
           deriv (deriv γIn) (q.1.1 + (q.2 + v * (1 - q.2)) * (q.1.2 - k - q.1.1))) := by
       refine contDiff_infty_intervalIntegral (H := (ℝ × ℝ) × ℝ)
         (K := fun w : ((ℝ × ℝ) × ℝ) × ℝ =>
           deriv (deriv γIn) (w.1.1.1 + (w.1.2 + w.2 * (1 - w.1.2)) * (w.1.1.2 - k - w.1.1.1))) ?_
       have hdd : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv γIn)) :=
         contDiff_deriv_infty (contDiff_deriv_infty contDiff_γIn)
       refine hdd.comp ?_
       exact ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).add
         (((contDiff_snd.comp contDiff_fst).add
           (contDiff_snd.mul (contDiff_const.sub (contDiff_snd.comp contDiff_fst)))).mul
           (((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).sub contDiff_const).sub
             (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)))))
     refine contDiff_infty_intervalIntegral (K := fun q : (ℝ × ℝ) × ℝ =>
       ((1 - q.2 : ℝ) : ℂ) * ∫ v in (0 : ℝ)..1,
         deriv (deriv γIn) (q.1.1 + (q.2 + v * (1 - q.2)) * (q.1.2 - k - q.1.1))) ?_
     exact (ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_snd)).mul hinner
   have hH0 : H (s₀, t₀) = deriv γIn s₀ := by
     simp only [H, hk, add_sub_cancel_right, sub_self, mul_zero, add_zero,
       intervalIntegral.integral_const, sub_zero, one_smul]
   have hH0_ne : H (s₀, t₀) ≠ 0 := by rw [hH0]; exact deriv_γIn_ne_zero s₀
   have hquot : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (G p / H p).im) (s₀, t₀) :=
     imCLM.contDiff.contDiffAt.comp _ (contDiffAt_cdiv_real hG_smooth.contDiffAt hH_smooth.contDiffAt hH0_ne)
   refine hquot.congr_of_eventuallyEq ?_
   have hopen : IsOpen {p : ℝ × ℝ | |p.2 - k - p.1| < 1 / 2 ∧ H p ≠ 0} :=
     (isOpen_lt (continuous_abs.comp (((continuous_snd.sub continuous_const).sub continuous_fst)))
       continuous_const).inter (isOpen_ne.preimage hH_smooth.continuous)
   have hmem : (s₀, t₀) ∈ {p : ℝ × ℝ | |p.2 - k - p.1| < 1 / 2 ∧ H p ≠ 0} := by
     refine ⟨?_, hH0_ne⟩
     simp [hk]
   filter_upwards [hopen.mem_nhds hmem] with ⟨s, t⟩ ⟨hdist, hHne⟩
   set τ : ℝ := t - k
   have hγτ : γIn τ = γIn t := by
     have := γIn_periodic.int_mul k τ
     have hadd : τ + k * 1 = t := by simp only [τ]; ring
     rw [hadd] at this
     exact this.symm
   have hdγτ : deriv γIn τ = deriv γIn t := by
     have := (periodic_deriv γIn_periodic).int_mul k τ
     have hadd : τ + k * 1 = t := by simp only [τ]; ring
     rw [hadd] at this
     exact this.symm
   have hftc1 : γIn τ - γIn s = ((τ - s : ℝ) : ℂ) * H (s, t) := by
     have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
         HasDerivAt (fun u : ℝ => γIn (s + u * (τ - s)))
           (((τ - s : ℝ) : ℂ) * deriv γIn (s + u * (τ - s))) u := by
       intro u _
       have h1 : HasDerivAt (fun u : ℝ => s + u * (τ - s)) (τ - s) u := by
         have := ((hasDerivAt_id u).mul_const (τ - s)).const_add s
         simpa using this
       have h2 := (contDiff_γIn.differentiable (by simp) (s + u * (τ - s))).hasDerivAt.scomp u h1
       exact h2.congr_deriv (by simp [real_smul])
     have hint : IntervalIntegrable (fun u : ℝ => ((τ - s : ℝ) : ℂ) * deriv γIn (s + u * (τ - s)))
         volume 0 1 :=
       (continuous_const.mul ((contDiff_deriv_infty contDiff_γIn).continuous.comp
         (continuous_const.add (continuous_id.mul continuous_const)))).intervalIntegrable 0 1
     have h := integral_eq_sub_of_hasDerivAt hderiv hint
     rw [intervalIntegral.integral_const_mul] at h
     simpa [H, τ] using h.symm
   have hftc2 : deriv γIn τ - H (s, t) = ((τ - s : ℝ) : ℂ) * G (s, t) := by
     have hinner_eq : ∀ u : ℝ, deriv γIn τ - deriv γIn (s + u * (τ - s)) =
         ((τ - s : ℝ) : ℂ) * (((1 - u : ℝ) : ℂ) *
           ∫ v in (0 : ℝ)..1, deriv (deriv γIn) (s + (u + v * (1 - u)) * (τ - s))) := by
       intro u
       have hderiv : ∀ v ∈ uIcc (0 : ℝ) 1,
           HasDerivAt (fun v : ℝ => deriv γIn (s + (u + v * (1 - u)) * (τ - s)))
             ((((1 - u) * (τ - s) : ℝ) : ℂ) *
               deriv (deriv γIn) (s + (u + v * (1 - u)) * (τ - s))) v := by
         intro v _
         have h1 : HasDerivAt (fun v : ℝ => s + (u + v * (1 - u)) * (τ - s))
             ((1 - u) * (τ - s)) v := by
           have := ((((hasDerivAt_id v).mul_const (1 - u)).const_add u).mul_const (τ - s)).const_add s
           simpa using this
         have h2 := ((contDiff_deriv_infty contDiff_γIn).differentiable (by simp)
           (s + (u + v * (1 - u)) * (τ - s))).hasDerivAt.scomp v h1
         exact h2.congr_deriv (by simp [real_smul])
       have hint : IntervalIntegrable (fun v : ℝ =>
           (((1 - u) * (τ - s) : ℝ) : ℂ) *
             deriv (deriv γIn) (s + (u + v * (1 - u)) * (τ - s))) volume 0 1 :=
         (continuous_const.mul ((contDiff_deriv_infty (contDiff_deriv_infty contDiff_γIn)).continuous.comp
           (continuous_const.add ((continuous_const.add (continuous_id.mul continuous_const)).mul
             continuous_const)))).intervalIntegrable 0 1
       have h := integral_eq_sub_of_hasDerivAt hderiv hint
       rw [intervalIntegral.integral_const_mul] at h
       have h1 : s + (u + 1 * (1 - u)) * (τ - s) = τ := by ring
       have h0 : s + (u + 0 * (1 - u)) * (τ - s) = s + u * (τ - s) := by ring
       rw [h1, h0] at h
       rw [← h]; push_cast; ring
     have h1 : deriv γIn τ - H (s, t) =
         ∫ u in (0 : ℝ)..1, (deriv γIn τ - deriv γIn (s + u * (τ - s))) := by
       have hintg : IntervalIntegrable (fun u : ℝ => deriv γIn (s + u * (τ - s))) volume 0 1 :=
         ((contDiff_deriv_infty contDiff_γIn).continuous.comp
           (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable 0 1
       rw [intervalIntegral.integral_sub (f := fun _ => deriv γIn τ)
         (g := fun u => deriv γIn (s + u * (τ - s))) intervalIntegrable_const hintg]
       simp [H, τ]
     rw [h1]
     simp_rw [hinner_eq]
     rw [intervalIntegral.integral_const_mul]
   by_cases hτs : τ = s
   ·
     have hγeq : γIn t = γIn s := by rw [← hγτ, hτs]
     simp only [KInIn, hγeq, ↓reduceIte]
     have hHval : H (s, t) = deriv γIn s := by
       simp only [H, show t - ↑k = τ from rfl, hτs, sub_self, mul_zero, add_zero,
         intervalIntegral.integral_const, sub_zero, one_smul]
     have hGval : G (s, t) = deriv (deriv γIn) s / 2 := by
       simp only [G, show t - ↑k = τ from rfl, hτs, sub_self, mul_zero, add_zero,
         intervalIntegral.integral_const, sub_zero, one_smul]
       rw [intervalIntegral.integral_mul_const]
       have hiu : (∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
         rw [intervalIntegral.integral_ofReal]
         congr 1
         have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u - u ^ 2 / 2) (1 - u) u := by
           intro u _
           have hp : HasDerivAt (fun u : ℝ => u ^ 2 / 2) u u := by
             have h := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
             have heq : (((2 : ℕ) * u ^ (2 - 1)) / 2 : ℝ) = u := by norm_num
             rwa [heq] at h
           exact (hasDerivAt_id u).sub hp
         have h := integral_eq_sub_of_hasDerivAt hderiv
           ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
         rw [h]; norm_num
       rw [hiu]; push_cast; ring
     rw [hHval, hGval]
     congr 1; ring
   ·
     have hγne : γIn t ≠ γIn s := by
       intro h
       rw [← hγτ] at h
       have hsub : ((τ - s : ℝ) : ℂ) * H (s, t) = 0 := by rw [← hftc1, h, sub_self]
       rcases mul_eq_zero.mp hsub with h0 | h0
       · exact hτs (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0))
       · exact hHne h0
     simp only [KInIn, hγne, ↓reduceIte]
     rw [← hγτ, ← hdγτ, hftc1]
     have hnum : deriv γIn τ = H (s, t) + ((τ - s : ℝ) : ℂ) * G (s, t) := by
       linear_combination hftc2
     rw [hnum]
     have hτsne : ((τ - s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_ne_zero.mpr hτs)
     have hsplit : (H (s, t) + ((τ - s : ℝ) : ℂ) * G (s, t)) / (((τ - s : ℝ) : ℂ) * H (s, t)) =
         ((τ - s : ℝ)⁻¹ : ℂ) + G (s, t) / H (s, t) := by
       field_simp [hτsne, hHne]
     rw [hsplit, add_im, ← Complex.ofReal_inv, ofReal_im, zero_add]
 ·
   have hopen : IsOpen {p : ℝ × ℝ | γIn p.2 ≠ γIn p.1} :=
     isOpen_ne_fun (contDiff_γIn.continuous.comp continuous_snd)
       (contDiff_γIn.continuous.comp continuous_fst)
   have hsmooth : ContDiffAt ℝ (⊤ : ℕ∞)
       (fun p : ℝ × ℝ => (deriv γIn p.2 / (γIn p.2 - γIn p.1)).im) (s₀, t₀) := by
     have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv γIn p.2) (s₀, t₀) :=
       ((contDiff_deriv_infty contDiff_γIn).comp contDiff_snd).contDiffAt
     have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => γIn p.2 - γIn p.1) (s₀, t₀) :=
       ((contDiff_γIn.comp contDiff_snd).sub (contDiff_γIn.comp contDiff_fst)).contDiffAt
     exact imCLM.contDiff.contDiffAt.comp _ (contDiffAt_cdiv_real h1 h2 (sub_ne_zero.mpr heq))
   refine hsmooth.congr_of_eventuallyEq ?_
   filter_upwards [hopen.mem_nhds heq] with ⟨s, t⟩ hne
   simp [KInIn, hne]
lemma norm_polar_sub_sq (r₁ r₂ θ₁ θ₂ : ℝ) :
   ‖(r₁ : ℂ) * exp ((θ₁ : ℂ) * I) -
     (r₂ : ℂ) * exp ((θ₂ : ℂ) * I)‖ ^ 2 =
   (r₁ - r₂) ^ 2 + 4 * r₁ * r₂ * (Real.sin ((θ₁ - θ₂) / 2)) ^ 2 := by
 have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
   rw [← normSq_eq_norm_sq, Complex.normSq_apply]; ring
 rw [hsq]
 have hre : ((r₁ : ℂ) * exp ((θ₁ : ℂ) * I) -
     (r₂ : ℂ) * exp ((θ₂ : ℂ) * I)).re =
     r₁ * Real.cos θ₁ - r₂ * Real.cos θ₂ := by
   simp [exp_mul_I, cos_ofReal_re, sin_ofReal_im]
 have him : ((r₁ : ℂ) * exp ((θ₁ : ℂ) * I) -
     (r₂ : ℂ) * exp ((θ₂ : ℂ) * I)).im =
     r₁ * Real.sin θ₁ - r₂ * Real.sin θ₂ := by
   simp [exp_mul_I, cos_ofReal_im, sin_ofReal_re]
 rw [hre, him]
 have hcos : Real.cos (θ₁ - θ₂) = Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ :=
   Real.cos_sub θ₁ θ₂
 have hsin2 : 2 * (Real.sin ((θ₁ - θ₂) / 2)) ^ 2 = 1 - Real.cos (θ₁ - θ₂) := by
   have := Real.cos_two_mul ((θ₁ - θ₂) / 2)
   have h2 : 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ := by ring
   rw [h2] at this
   nlinarith [Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)]
 have h1 : (r₁ * Real.cos θ₁ - r₂ * Real.cos θ₂) ^ 2 + (r₁ * Real.sin θ₁ - r₂ * Real.sin θ₂) ^ 2 =
     r₁ ^ 2 * (Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2) + r₂ ^ 2 * (Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2) -
     2 * r₁ * r₂ * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂) := by ring
 rw [h1, Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq, ← hcos]
 have h2 : 4 * r₁ * r₂ * Real.sin ((θ₁ - θ₂) / 2) ^ 2 = 2 * r₁ * r₂ * (1 - Real.cos (θ₁ - θ₂)) := by
   linear_combination 2 * r₁ * r₂ * hsin2
 linarith [h2]
lemma norm_polar_sub_ge {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (θ₁ θ₂ : ℝ) :
   2 * Real.sqrt (r₁ * r₂) * |Real.sin ((θ₁ - θ₂) / 2)| ≤
     ‖(r₁ : ℂ) * exp ((θ₁ : ℂ) * I) -
       (r₂ : ℂ) * exp ((θ₂ : ℂ) * I)‖ := by
 have hsq := norm_polar_sub_sq r₁ r₂ θ₁ θ₂
 have h0 : 0 ≤ 2 * Real.sqrt (r₁ * r₂) * |Real.sin ((θ₁ - θ₂) / 2)| := by positivity
 nlinarith [sq_sqrt (mul_nonneg h₁ h₂), sq_nonneg (r₁ - r₂), sq_abs (Real.sin ((θ₁ - θ₂) / 2)),
   norm_nonneg ((r₁ : ℂ) * exp ((θ₁ : ℂ) * I) -
     (r₂ : ℂ) * exp ((θ₂ : ℂ) * I))]
lemma deriv_γIn_neg (t : ℝ) : deriv γIn (-t) = -starRingEnd ℂ (deriv γIn t) := by
 have hd1 : HasDerivAt (fun s => γIn (-s)) (-deriv γIn (-t)) t := by
   have h := (contDiff_γIn.differentiable (by simp) (-t)).hasDerivAt.scomp t (hasDerivAt_neg t)
   exact h.congr_deriv (by simp)
 have hd2 : HasDerivAt (fun s => starRingEnd ℂ (γIn s)) (starRingEnd ℂ (deriv γIn t)) t := by
   have h := conjCLE.hasFDerivAt.comp_hasDerivAt t
     (contDiff_γIn.differentiable (by simp) t).hasDerivAt
   exact h.congr_deriv rfl
 have heq : (fun s => γIn (-s)) = (fun s => starRingEnd ℂ (γIn s)) := funext γIn_neg
 rw [heq] at hd1
 have := hd1.unique hd2
 linear_combination -this
lemma deriv2_γIn_neg (t : ℝ) : deriv (deriv γIn) (-t) = starRingEnd ℂ (deriv (deriv γIn) t) := by
 have hd1 : HasDerivAt (fun s => deriv γIn (-s)) (-deriv (deriv γIn) (-t)) t := by
   have h := ((contDiff_deriv_infty contDiff_γIn).differentiable (by simp) (-t)).hasDerivAt.scomp t
     (hasDerivAt_neg t)
   exact h.congr_deriv (by simp)
 have hd2 : HasDerivAt (fun s => -starRingEnd ℂ (deriv γIn s))
     (-starRingEnd ℂ (deriv (deriv γIn) t)) t := by
   have h := (conjCLE.hasFDerivAt.comp_hasDerivAt t
     ((contDiff_deriv_infty contDiff_γIn).differentiable (by simp) t).hasDerivAt).neg
   exact h.congr_deriv rfl
 have heq : (fun s => deriv γIn (-s)) = (fun s => -starRingEnd ℂ (deriv γIn s)) :=
   funext deriv_γIn_neg
 rw [heq] at hd1
 have := hd1.unique hd2
 linear_combination -this
lemma γOut_neg (r t : ℝ) : γOut r (-t) = starRingEnd ℂ (γOut r t) := by
 unfold γOut
 rw [map_mul, conj_ofReal, ← exp_conj]
 congr 1; congr 1
 simp only [map_mul, map_ofNat, conj_ofReal, conj_I, Complex.ofReal_neg]; ring
lemma deriv_γOut_neg (r t : ℝ) : deriv (γOut r) (-t) = -starRingEnd ℂ (deriv (γOut r) t) := by
 rw [deriv_γOut, deriv_γOut, γOut_neg]
 simp only [map_mul, map_ofNat, conj_ofReal, conj_I]; ring
lemma KInIn_neg (s t : ℝ) : KInIn (-s) (-t) = KInIn s t := by
 unfold KInIn
 have hiff : γIn (-t) = γIn (-s) ↔ γIn t = γIn s := by
   rw [γIn_neg, γIn_neg]
   exact (starRingEnd ℂ).injective.eq_iff
 by_cases h : γIn t = γIn s
 · have h' : γIn (-t) = γIn (-s) := hiff.mpr h
   simp only [h, h', ↓reduceIte]
   rw [deriv2_γIn_neg, deriv_γIn_neg]
   have h3 : starRingEnd ℂ (deriv (deriv γIn) s) / (2 * -starRingEnd ℂ (deriv γIn s)) =
       -starRingEnd ℂ (deriv (deriv γIn) s / (2 * deriv γIn s)) := by
     simp only [map_div₀, map_mul, map_ofNat]; ring
   rw [h3, neg_im, conj_im, neg_neg]
 · have h' : γIn (-t) ≠ γIn (-s) := fun hc => h (hiff.mp hc)
   simp only [h, h', ↓reduceIte]
   rw [deriv_γIn_neg, γIn_neg, γIn_neg]
   have h3 : -starRingEnd ℂ (deriv γIn t) / (starRingEnd ℂ (γIn t) - starRingEnd ℂ (γIn s)) =
       -starRingEnd ℂ (deriv γIn t / (γIn t - γIn s)) := by
     simp only [map_div₀, map_sub]; ring
   rw [h3, neg_im, conj_im, neg_neg]
lemma KInOut_neg (r s t : ℝ) : KInOut r (-s) (-t) = KInOut r s t := by
 unfold KInOut
 rw [deriv_γOut_neg, γOut_neg, γIn_neg]
 have h : -starRingEnd ℂ (deriv (γOut r) t) / (starRingEnd ℂ (γOut r t) - starRingEnd ℂ (γIn s)) =
     -starRingEnd ℂ (deriv (γOut r) t / (γOut r t - γIn s)) := by
   simp only [map_div₀, map_sub]; ring
 rw [h, neg_im, conj_im, neg_neg]
lemma KOutIn_neg (r s t : ℝ) : KOutIn r (-s) (-t) = KOutIn r s t := by
 unfold KOutIn
 rw [deriv_γIn_neg, γIn_neg, γOut_neg]
 have h : -starRingEnd ℂ (deriv γIn t) / (starRingEnd ℂ (γIn t) - starRingEnd ℂ (γOut r s)) =
     -starRingEnd ℂ (deriv γIn t / (γIn t - γOut r s)) := by
   simp only [map_div₀, map_sub]; ring
 rw [h, neg_im, conj_im, neg_neg]
noncomputable def rHom (lam t : ℝ) : ℝ := (1 - lam) * rIn (2 * π * t) + lam
noncomputable def γHom (lam t : ℝ) : ℂ :=
 (rHom lam t : ℂ) * exp (2 * π * I * t)
lemma contDiff_rHom : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => rHom p.1 p.2) :=
 ((contDiff_const.sub contDiff_fst).mul
   (contDiff_rIn.comp (contDiff_const.mul contDiff_snd))).add contDiff_fst
lemma contDiff_γHom : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => γHom p.1 p.2) :=
 (ofRealCLM.contDiff.comp contDiff_rHom).mul
   (contDiff_exp.comp (contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_snd)))
lemma rHom_bounds {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (t : ℝ) :
   (1 / 2 : ℝ) ≤ rHom lam t ∧ rHom lam t ≤ 1 := by
 have h1 := half_le_rIn (2 * π * t)
 have h2 := rIn_le_one (2 * π * t)
 simp only [rHom]
 constructor <;> nlinarith [hlam.1, hlam.2]
lemma γHom_periodic (lam : ℝ) : Periodic (γHom lam) 1 := fun t => by
 simp only [γHom, rHom]
 have hr1 : rIn (2 * π * (t + 1)) = rIn (2 * π * t) := by
   have : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
   rw [this, rIn_periodic]
 have he1 : exp (2 * π * I * ↑(t + 1)) =
     exp (2 * π * I * ↑t) := by
   push_cast
   have : 2 * π * I * (t + 1) = 2 * π * I * t + 2 * π * I := by ring
   rw [this, exp_add, exp_two_pi_mul_I, mul_one]
 rw [hr1, he1]
lemma deriv_γHom_eq (lam t : ℝ) :
   deriv (γHom lam) t =
     (((1 - lam) * deriv rIn (2 * π * t) * (2 * π) : ℝ) : ℂ) *
       exp (2 * π * I * t) +
     (rHom lam t : ℂ) * (exp (2 * π * I * t) * (2 * π * I)) := by
 have hdr : HasDerivAt (fun x => rHom lam x)
     ((1 - lam) * deriv rIn (2 * π * t) * (2 * π)) t := by
   have h1 : HasDerivAt (fun x : ℝ => rIn (2 * π * x))
       (deriv rIn (2 * π * t) * (2 * π)) t := by
     have ha := (contDiff_rIn.differentiable (by simp) (2 * π * t)).hasDerivAt
     have hb : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) t := by
       simpa using (hasDerivAt_id t).const_mul (2 * π)
     exact ha.comp t hb
   exact ((h1.const_mul (1 - lam)).add_const lam).congr_deriv (by ring)
 have hdexp : HasDerivAt (fun x : ℝ => exp (2 * π * I * x))
     (exp (2 * π * I * t) * (2 * π * I)) t := by
   have hlin : HasDerivAt (fun x : ℝ => (2 * π * I : ℂ) * (x : ℂ))
       (2 * π * I) t := by
     simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul (2 * π * I)
   exact hlin.cexp
 exact (hdr.ofReal_comp.mul hdexp).deriv
lemma contDiff_deriv_γHom : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv (γHom p.1) p.2) := by
 have hfun : (fun p : ℝ × ℝ => deriv (γHom p.1) p.2) = fun p =>
     (((1 - p.1) * deriv rIn (2 * π * p.2) * (2 * π) : ℝ) : ℂ) *
       exp (2 * π * I * p.2) +
     (rHom p.1 p.2 : ℂ) * (exp (2 * π * I * p.2) * (2 * π * I)) :=
   funext fun p => deriv_γHom_eq p.1 p.2
 rw [hfun]
 have hderiv_rIn : ContDiff ℝ (⊤ : ℕ∞) (deriv rIn) :=
   (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (contDiff_rIn.fderiv_right (by simp))
 have hA : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
     ((1 - p.1) * deriv rIn (2 * π * p.2) * (2 * π) : ℝ)) :=
   (((contDiff_const.sub contDiff_fst).mul
     (hderiv_rIn.comp (contDiff_const.mul contDiff_snd))).mul contDiff_const)
 have hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => exp (2 * π * I * p.2)) :=
   contDiff_exp.comp (contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_snd))
 exact ((ofRealCLM.contDiff.comp hA).mul hE).add
   ((ofRealCLM.contDiff.comp contDiff_rHom).mul (hE.mul contDiff_const))
noncomputable def EHom (s lam u : ℝ) : ℂ :=
 if u = 0 then deriv (γHom lam) s / π
 else if u = 1 then -(deriv (γHom lam) s / π)
 else (γHom lam (s + u) - γHom lam s) / (Real.sin (π * u) : ℂ)
lemma EHom_ne_zero (s : ℝ) {lam u : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
   EHom s lam u ≠ 0 := by
 have hγ'ne : deriv (γHom lam) s ≠ 0 := by
   rw [deriv_γHom_eq]
   intro hzero
   have hexp_ne : exp (2 * π * I * s) ≠ 0 := exp_ne_zero _
   have hfac : (((1 - lam) * deriv rIn (2 * π * s) * (2 * π) : ℝ) : ℂ) +
       (rHom lam s : ℂ) * (2 * π * I) = 0 := by
     apply mul_right_cancel₀ hexp_ne; linear_combination hzero
   have him := congrArg Complex.im hfac
   simp only [add_im, ofReal_im, zero_add, mul_im, ofReal_re,
     mul_zero, Complex.zero_im,
     show (2 * π * I : ℂ).im = 2 * π by simp,
     show (2 * π * I : ℂ).re = 0 by simp] at him
   have hrpos : 0 < rHom lam s := by linarith [(rHom_bounds hlam s).1]
   have : 0 < rHom lam s * (2 * π) := mul_pos hrpos (by positivity)
   linarith
 simp only [EHom]
 split_ifs with h0 h1
 · exact div_ne_zero hγ'ne (ofReal_ne_zero.mpr pi_ne_zero)
 · exact neg_ne_zero.mpr (div_ne_zero hγ'ne (ofReal_ne_zero.mpr pi_ne_zero))
 · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm h0)
   have hu_lt : u < 1 := lt_of_le_of_ne hu.2 h1
   have hsin_pos : 0 < Real.sin (π * u) :=
     Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hu_pos) (by nlinarith [pi_pos])
   have hnorm : Real.sin (π * u) ≤ ‖γHom lam (s + u) - γHom lam s‖ := by
     have h1 := norm_polar_sub_ge (r₁ := rHom lam (s + u)) (r₂ := rHom lam s)
       (by linarith [(rHom_bounds hlam (s + u)).1])
       (by linarith [(rHom_bounds hlam s).1]) (2 * π * (s + u)) (2 * π * s)
     have hsq : 1 / 2 ≤ Real.sqrt (rHom lam (s + u) * rHom lam s) := by
       have hm : (1 / 2 : ℝ) ^ 2 ≤ rHom lam (s + u) * rHom lam s := by
         nlinarith [(rHom_bounds hlam (s + u)).1, (rHom_bounds hlam s).1]
       calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
         _ ≤ Real.sqrt (rHom lam (s + u) * rHom lam s) := sqrt_le_sqrt hm
     have hang : (2 * π * (s + u) - 2 * π * s) / 2 = π * u := by ring
     rw [hang, abs_of_pos hsin_pos] at h1
     have hcexp : ∀ x : ℝ, (2 * π * I * (x : ℂ)) = ((2 * π * x : ℝ) : ℂ) * I := by
       intro x; push_cast; ring
     simp only [γHom, hcexp]
     nlinarith
   exact div_ne_zero (norm_pos_iff.mp (lt_of_lt_of_le hsin_pos hnorm))
     (ofReal_ne_zero.mpr hsin_pos.ne')
lemma contDiffAt_EHom (s : ℝ) {lam u : ℝ} (_hlam : lam ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
   ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => EHom s p.1 p.2) (lam, u) := by
 by_cases hu0 : u < 1 / 2
 · let Num : ℝ × ℝ → ℂ := fun p => ∫ v in (0 : ℝ)..1, deriv (γHom p.1) (s + v * p.2)
   let Den : ℝ × ℝ → ℂ := fun p => ((∫ v in (0 : ℝ)..1, π * Real.cos (π * v * p.2) : ℝ) : ℂ)
   have hNum_sm : ContDiff ℝ (⊤ : ℕ∞) Num :=
     contDiff_infty_intervalIntegral (K := fun q : (ℝ × ℝ) × ℝ => deriv (γHom q.1.1) (s + q.2 * q.1.2))
       (contDiff_deriv_γHom.comp ((contDiff_fst.comp contDiff_fst).prodMk
         (contDiff_const.add (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))))
   have hDen_sm : ContDiff ℝ (⊤ : ℕ∞) Den :=
     ofRealCLM.contDiff.comp (contDiff_infty_intervalIntegral
       (K := fun q : (ℝ × ℝ) × ℝ => π * Real.cos (π * q.2 * q.1.2))
       (contDiff_const.mul (Real.contDiff_cos.comp
         ((contDiff_const.mul contDiff_snd).mul (contDiff_snd.comp contDiff_fst)))))
   have hDen_val : ∀ p : ℝ × ℝ, p.2 * (∫ v in (0 : ℝ)..1, π * Real.cos (π * v * p.2)) =
       Real.sin (π * p.2) := by
     intro p
     have hderiv : ∀ v ∈ uIcc (0 : ℝ) 1,
         HasDerivAt (fun v : ℝ => Real.sin (π * v * p.2))
           (p.2 * (π * Real.cos (π * v * p.2))) v := by
       intro v _
       have h1 : HasDerivAt (fun v : ℝ => π * v * p.2) (π * p.2) v := by
         have ha := ((hasDerivAt_id v).const_mul π).mul_const p.2
         exact ha.congr_deriv (by ring)
       have h2 := (Real.hasDerivAt_sin (π * v * p.2)).comp v h1
       exact h2.congr_deriv (by ring)
     have hint : IntervalIntegrable (fun v : ℝ => p.2 * (π * Real.cos (π * v * p.2)))
         volume 0 1 :=
       (continuous_const.mul (continuous_const.mul (Real.continuous_cos.comp
         ((continuous_const.mul continuous_id).mul continuous_const)))).intervalIntegrable 0 1
     have h := integral_eq_sub_of_hasDerivAt hderiv hint
     rw [intervalIntegral.integral_const_mul] at h
     simpa using h
   have hNum_val : ∀ p : ℝ × ℝ, ((p.2 : ℝ) : ℂ) * Num p = γHom p.1 (s + p.2) - γHom p.1 s := by
     intro p
     have hderiv : ∀ v ∈ uIcc (0 : ℝ) 1,
         HasDerivAt (fun v : ℝ => γHom p.1 (s + v * p.2))
           (((p.2 : ℝ) : ℂ) * deriv (γHom p.1) (s + v * p.2)) v := by
       intro v _
       have h1 : HasDerivAt (fun v : ℝ => s + v * p.2) p.2 v := by
         have ha := ((hasDerivAt_id v).mul_const p.2).const_add s
         exact ha.congr_deriv (by ring)
       have hγp : ContDiff ℝ (⊤ : ℕ∞) (γHom p.1) :=
         contDiff_γHom.comp (contDiff_const.prodMk contDiff_id)
       have h2 := (hγp.differentiable (by simp) (s + v * p.2)).hasDerivAt.scomp v h1
       exact h2.congr_deriv (by simp [real_smul])
     have hint : IntervalIntegrable (fun v : ℝ => ((p.2 : ℝ) : ℂ) * deriv (γHom p.1) (s + v * p.2))
         volume 0 1 :=
       (continuous_const.mul (contDiff_deriv_γHom.continuous.comp
         (continuous_const.prodMk (continuous_const.add (continuous_id.mul continuous_const))))).intervalIntegrable 0 1
     have h := integral_eq_sub_of_hasDerivAt hderiv hint
     rw [intervalIntegral.integral_const_mul] at h
     simpa [Num] using h
   have hDen_ne : Den (lam, u) ≠ 0 := by
     by_cases hu0' : u = 0
     · simp [Den, hu0', pi_ne_zero]
     · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0')
       have hsin_pos : 0 < Real.sin (π * u) :=
         Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hu_pos) (by nlinarith [pi_pos])
       have hv := hDen_val (lam, u)
       intro hzero
       have hrz : (∫ v in (0 : ℝ)..1, π * Real.cos (π * v * u)) = 0 :=
         Complex.ofReal_eq_zero.mp hzero
       rw [hrz, mul_zero] at hv
       linarith
   have hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Num p / Den p) (lam, u) :=
     contDiffAt_cdiv_real hNum_sm.contDiffAt hDen_sm.contDiffAt hDen_ne
   refine hq.congr_of_eventuallyEq ?_
   have hopen : IsOpen {p : ℝ × ℝ | p.2 < 1 / 2} := isOpen_lt continuous_snd continuous_const
   filter_upwards [hopen.mem_nhds hu0] with ⟨lam', u'⟩ hu'
   change EHom s lam' u' = Num (lam', u') / Den (lam', u')
   have hu'_ne1 : u' ≠ 1 := by linarith
   by_cases hu'0 : u' = 0
   · simp [EHom, Num, Den, hu'0]
   · simp only [EHom, hu'0, hu'_ne1, ↓reduceIte]
     have hu'c : ((u' : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu'0
     have hdv : ((u' : ℝ) : ℂ) * Den (lam', u') = (Real.sin (π * u') : ℂ) := by
       simp only [Den, ← Complex.ofReal_mul, hDen_val (lam', u')]
     rw [← hNum_val (lam', u'), ← hdv]
     exact mul_div_mul_left _ _ hu'c
 · have hu1 : (1 / 4 : ℝ) < u := by linarith
   let Num1 : ℝ × ℝ → ℂ := fun p => ∫ v in (0 : ℝ)..1, deriv (γHom p.1) (s + 1 + v * (p.2 - 1))
   let Den1 : ℝ × ℝ → ℂ := fun p => ((∫ v in (0 : ℝ)..1, -(π * Real.cos (π * v * (p.2 - 1))) : ℝ) : ℂ)
   have hNum1_sm : ContDiff ℝ (⊤ : ℕ∞) Num1 :=
     contDiff_infty_intervalIntegral (K := fun q : (ℝ × ℝ) × ℝ => deriv (γHom q.1.1) (s + 1 + q.2 * (q.1.2 - 1)))
       (contDiff_deriv_γHom.comp ((contDiff_fst.comp contDiff_fst).prodMk
         (contDiff_const.add (contDiff_snd.mul ((contDiff_snd.comp contDiff_fst).sub contDiff_const)))))
   have hDen1_sm : ContDiff ℝ (⊤ : ℕ∞) Den1 :=
     ofRealCLM.contDiff.comp (contDiff_infty_intervalIntegral
       (K := fun q : (ℝ × ℝ) × ℝ => -(π * Real.cos (π * q.2 * (q.1.2 - 1))))
       ((contDiff_const.mul (Real.contDiff_cos.comp
         ((contDiff_const.mul contDiff_snd).mul ((contDiff_snd.comp contDiff_fst).sub contDiff_const)))).neg))
   have hDen1_val : ∀ p : ℝ × ℝ, (p.2 - 1) * (∫ v in (0 : ℝ)..1, -(π * Real.cos (π * v * (p.2 - 1)))) =
       Real.sin (π * p.2) := by
     intro p
     have hderiv : ∀ v ∈ uIcc (0 : ℝ) 1,
         HasDerivAt (fun v : ℝ => -Real.sin (π * v * (p.2 - 1)))
           ((p.2 - 1) * -(π * Real.cos (π * v * (p.2 - 1)))) v := by
       intro v _
       have h1 : HasDerivAt (fun v : ℝ => π * v * (p.2 - 1)) (π * (p.2 - 1)) v := by
         have ha := ((hasDerivAt_id v).const_mul π).mul_const (p.2 - 1)
         exact ha.congr_deriv (by ring)
       have h2 := ((Real.hasDerivAt_sin (π * v * (p.2 - 1))).comp v h1).neg
       exact h2.congr_deriv (by ring)
     have hint : IntervalIntegrable (fun v : ℝ => (p.2 - 1) * -(π * Real.cos (π * v * (p.2 - 1))))
         volume 0 1 :=
       (continuous_const.mul (continuous_const.mul (Real.continuous_cos.comp
         ((continuous_const.mul continuous_id).mul continuous_const))).neg).intervalIntegrable 0 1
     have h := integral_eq_sub_of_hasDerivAt hderiv hint
     rw [intervalIntegral.integral_const_mul] at h
     have hsin : -Real.sin (π * (p.2 - 1)) = Real.sin (π * p.2) := by
       rw [show π * (p.2 - 1) = π * p.2 - π by ring, Real.sin_sub_pi, neg_neg]
     simpa [hsin] using h
   have hNum1_val : ∀ p : ℝ × ℝ, ((p.2 - 1 : ℝ) : ℂ) * Num1 p = γHom p.1 (s + p.2) - γHom p.1 s := by
     intro p
     have hderiv : ∀ v ∈ uIcc (0 : ℝ) 1,
         HasDerivAt (fun v : ℝ => γHom p.1 (s + 1 + v * (p.2 - 1)))
           (((p.2 - 1 : ℝ) : ℂ) * deriv (γHom p.1) (s + 1 + v * (p.2 - 1))) v := by
       intro v _
       have h1 : HasDerivAt (fun v : ℝ => s + 1 + v * (p.2 - 1)) (p.2 - 1) v := by
         have ha := ((hasDerivAt_id v).mul_const (p.2 - 1)).const_add (s + 1)
         exact ha.congr_deriv (by ring)
       have hγp : ContDiff ℝ (⊤ : ℕ∞) (γHom p.1) :=
         contDiff_γHom.comp (contDiff_const.prodMk contDiff_id)
       have h2 := (hγp.differentiable (by simp) (s + 1 + v * (p.2 - 1))).hasDerivAt.scomp v h1
       exact h2.congr_deriv (by simp [real_smul])
     have hint : IntervalIntegrable (fun v : ℝ => ((p.2 - 1 : ℝ) : ℂ) * deriv (γHom p.1) (s + 1 + v * (p.2 - 1)))
         volume 0 1 :=
       (continuous_const.mul (contDiff_deriv_γHom.continuous.comp
         (continuous_const.prodMk (continuous_const.add (continuous_id.mul continuous_const))))).intervalIntegrable 0 1
     have h := integral_eq_sub_of_hasDerivAt hderiv hint
     rw [intervalIntegral.integral_const_mul] at h
     have h1 : s + 1 + 1 * (p.2 - 1) = s + p.2 := by ring
     have h0 : s + 1 + 0 * (p.2 - 1) = s + 1 := by ring
     rw [h1, h0, γHom_periodic] at h
     exact h
   have hDen1_ne : Den1 (lam, u) ≠ 0 := by
     by_cases hu1' : u = 1
     · simp [Den1, hu1', pi_ne_zero]
     · have hu_lt : u < 1 := lt_of_le_of_ne hu.2 hu1'
       have hsin_pos : 0 < Real.sin (π * u) :=
         Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (by linarith)) (by nlinarith [pi_pos])
       have hv := hDen1_val (lam, u)
       intro hzero
       have hrz : (∫ v in (0 : ℝ)..1, -(π * Real.cos (π * v * (u - 1)))) = 0 :=
         Complex.ofReal_eq_zero.mp hzero
       rw [hrz, mul_zero] at hv
       linarith
   have hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Num1 p / Den1 p) (lam, u) :=
     contDiffAt_cdiv_real hNum1_sm.contDiffAt hDen1_sm.contDiffAt hDen1_ne
   refine hq.congr_of_eventuallyEq ?_
   have hopen : IsOpen {p : ℝ × ℝ | (1 / 4 : ℝ) < p.2} := isOpen_lt continuous_const continuous_snd
   filter_upwards [hopen.mem_nhds hu1] with ⟨lam', u'⟩ hu'
   change EHom s lam' u' = Num1 (lam', u') / Den1 (lam', u')
   have hu'_ne0 : u' ≠ 0 := by linarith
   by_cases hu'1 : u' = 1
   · subst hu'1
     simp only [EHom, one_ne_zero, ↓reduceIte, Num1, Den1, sub_self, mul_zero, add_zero,
       Real.cos_zero, mul_one, intervalIntegral.integral_const, sub_zero, one_smul]
     rw [periodic_deriv (γHom_periodic lam') s]
     push_cast; ring
   · simp only [EHom, hu'_ne0, hu'1, ↓reduceIte]
     have hu'c : ((u' - 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_ne_zero.mpr hu'1)
     have hdv : ((u' - 1 : ℝ) : ℂ) * Den1 (lam', u') = (Real.sin (π * u') : ℂ) := by
       simp only [Den1, ← Complex.ofReal_mul, hDen1_val (lam', u')]
     rw [← hNum1_val (lam', u'), ← hdv]
     exact mul_div_mul_left _ _ hu'c
lemma continuousOn_deriv_EHom_div (s : ℝ) :
   ContinuousOn (fun p : ℝ × ℝ => deriv (EHom s p.1) p.2 / EHom s p.1 p.2)
     (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
 intro ⟨lam, u⟩ ⟨hlam, hu⟩
 have hsm := contDiffAt_EHom s hlam hu
 have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (fun p : ℝ × ℝ => EHom s p.1 p.2)) (lam, u) :=
   hsm.fderiv_right (by simp)
 have hE'at : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv (EHom s p.1) p.2) (lam, u) := by
   have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
       (fun p : ℝ × ℝ => (fderiv ℝ (fun q : ℝ × ℝ => EHom s q.1 q.2) p) ((0 : ℝ), (1 : ℝ))) (lam, u) :=
     (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp _ hfd
   refine h2.congr_of_eventuallyEq ?_
   have hsm1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (fun p : ℝ × ℝ => EHom s p.1 p.2) (lam, u) :=
     hsm.of_le (by simp)
   have hev : ∀ᶠ q in 𝓝 (lam, u), DifferentiableAt ℝ (fun p : ℝ × ℝ => EHom s p.1 p.2) q :=
     (hsm1.eventually (by simp)).mono fun q hq => hq.differentiableAt (by simp)
   filter_upwards [hev] with ⟨lam', u'⟩ hdiff
   have hcomp : HasDerivAt (fun x : ℝ => EHom s lam' x)
       ((fderiv ℝ (fun p : ℝ × ℝ => EHom s p.1 p.2) (lam', u')) ((0 : ℝ), (1 : ℝ))) u' := by
     have h1 : HasDerivAt (fun x : ℝ => (lam', x)) ((0 : ℝ), (1 : ℝ)) u' :=
       (hasDerivAt_const u' lam').prodMk (hasDerivAt_id u')
     exact hdiff.hasFDerivAt.comp_hasDerivAt u' h1
   exact hcomp.deriv
 exact (contDiffAt_cdiv_real hE'at hsm (EHom_ne_zero s hlam hu)).continuousAt.continuousWithinAt
lemma integral_KInIn (s : ℝ) : ∫ t in (0 : ℝ)..1, KInIn s t = π := by
 have hE'_cont := continuousOn_deriv_EHom_div s
 let J : ℝ → ℂ := fun lam => ∫ u in (0 : ℝ)..1, deriv (EHom s lam) u / EHom s lam u
 have hexpJ : ∀ lam ∈ Icc (0 : ℝ) 1, exp (J lam) = -1 := by
   intro lam hlam
   have hcont_q : ContinuousOn (fun u => deriv (EHom s lam) u / EHom s lam u) (Icc 0 1) := by
     intro u hu
     exact (hE'_cont (lam, u) ⟨hlam, hu⟩).comp
       (continuous_const.prodMk continuous_id).continuousAt.continuousWithinAt
       (fun v hv => ⟨hlam, hv⟩)
   let Φ : ℝ → ℂ := fun u =>
     EHom s lam u * exp (-(∫ τ in (0 : ℝ)..u, deriv (EHom s lam) τ / EHom s lam τ))
   have hΦ_cont : ContinuousOn Φ (Icc 0 1) := by
     have hE_cont : ContinuousOn (EHom s lam) (Icc 0 1) := fun u hu =>
       ((contDiffAt_EHom s hlam hu).continuousAt.comp
         (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
     have hint_cont : ContinuousOn (fun u => ∫ τ in (0 : ℝ)..u, deriv (EHom s lam) τ / EHom s lam τ)
         (Icc 0 1) := by
       have h := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := (0 : ℝ)) (b₁ := (0 : ℝ)) (b₂ := 1)
         (f := fun τ => deriv (EHom s lam) τ / EHom s lam τ)
         ((hcont_q.mono (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])).intervalIntegrable)
         Set.left_mem_uIcc
       rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h
     exact hE_cont.mul (continuous_exp.comp_continuousOn hint_cont.neg)
   have hΦ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ 0 u := by
     intro u hu
     have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
     have hE_diff : HasDerivAt (EHom s lam) (deriv (EHom s lam) u) u := by
       have hsm := (contDiffAt_EHom s hlam hu').differentiableAt (by simp)
       have h1 : HasDerivAt (fun x : ℝ => (lam, x)) ((0 : ℝ), (1 : ℝ)) u :=
         (hasDerivAt_const u lam).prodMk (hasDerivAt_id u)
       exact (hsm.hasFDerivAt.comp_hasDerivAt u h1).differentiableAt.hasDerivAt
     have hint_d : HasDerivAt
         (fun x => ∫ τ in (0 : ℝ)..x, deriv (EHom s lam) τ / EHom s lam τ)
         (deriv (EHom s lam) u / EHom s lam u) u := by
       refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
       · exact (hcont_q.mono (Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hu')).intervalIntegrable
       · exact (hcont_q.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
       · exact (hcont_q u hu').continuousAt (Icc_mem_nhds hu.1 hu.2)
     have hmul := hE_diff.mul (hint_d.neg.cexp)
     have h0 : deriv (EHom s lam) u *
           exp (-(∫ τ in (0 : ℝ)..u, deriv (EHom s lam) τ / EHom s lam τ)) +
         EHom s lam u * (exp (-(∫ τ in (0 : ℝ)..u, deriv (EHom s lam) τ / EHom s lam τ)) *
           -(deriv (EHom s lam) u / EHom s lam u)) = 0 := by
       have hne := EHom_ne_zero s hlam hu'
       field_simp [hne]; ring
     exact hmul.congr_deriv h0
   have hconst : Φ 1 = Φ 0 := by
     have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one : (0 : ℝ) ≤ 1)
       hΦ_cont hΦ_deriv intervalIntegrable_const
     simp only [intervalIntegral.integral_zero] at h
     exact sub_eq_zero.mp h.symm
   have hE1 : EHom s lam 1 = -EHom s lam 0 := by simp [EHom]
   have hΦ0 : Φ 0 = EHom s lam 0 := by simp [Φ]
   have hΦ1 : Φ 1 = -EHom s lam 0 * exp (-J lam) := by simp [Φ, J, hE1]
   rw [hΦ1, hΦ0] at hconst
   have hE0ne : EHom s lam 0 ≠ 0 := EHom_ne_zero s hlam ⟨le_rfl, zero_le_one⟩
   have h1 : exp (-J lam) = -1 := by
     apply mul_left_cancel₀ hE0ne
     linear_combination -hconst
   rw [exp_neg] at h1
   have := congrArg Inv.inv h1
   simpa using this
 have hJ_cont : ContinuousOn J (Icc (0 : ℝ) 1) := by
   have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
   rcases hcomp.exists_bound_of_continuousOn hE'_cont with ⟨C, hC⟩
   intro lam₀ hlam₀
   refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => C) ?_ ?_
     intervalIntegrable_const ?_
   · refine eventually_nhdsWithin_of_forall fun lam hlam => ?_
     have hcq : ContinuousOn (fun u => deriv (EHom s lam) u / EHom s lam u) (Icc 0 1) :=
       fun u hu => (hE'_cont (lam, u) ⟨hlam, hu⟩).comp
         (continuous_const.prodMk continuous_id).continuousAt.continuousWithinAt
         (fun v hv => ⟨hlam, hv⟩)
     exact (hcq.mono (by rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
       measurableSet_uIoc
   · refine eventually_nhdsWithin_of_forall fun lam hlam => ?_
     refine Eventually.of_forall fun u hu => ?_
     rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
     exact hC (lam, u) ⟨hlam, ⟨hu.1.le, hu.2⟩⟩
   · refine Eventually.of_forall fun u hu => ?_
     rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
     have hmap : ContinuousWithinAt (fun lam : ℝ => (lam, u)) (Icc 0 1) lam₀ :=
       (continuous_id.prodMk continuous_const).continuousAt.continuousWithinAt
     exact ContinuousWithinAt.comp
       (f := fun lam : ℝ => (lam, u))
       (g := fun p : ℝ × ℝ => deriv (EHom s p.1) p.2 / EHom s p.1 p.2)
       (hE'_cont (lam₀, u) ⟨hlam₀, ⟨hu.1.le, hu.2⟩⟩) hmap
       (fun lam hlam => ⟨hlam, ⟨hu.1.le, hu.2⟩⟩)
 have hJ_eq : J 0 = J 1 := by
   have hmem : ∀ lam ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, J lam - J 1 = k * (2 * π * I) := by
     intro lam hlam
     have h1 := hexpJ lam hlam
     have h2 := hexpJ 1 ⟨zero_le_one, le_rfl⟩
     rcases exp_eq_exp_iff_exists_int.mp (h1.trans h2.symm) with ⟨k, hk⟩
     exact ⟨k, by linear_combination hk⟩
   let f_int : ℝ → ℝ := fun lam => ((J lam - J 1) / (2 * π * I)).re
   have hf_cont : ContinuousOn f_int (Icc (0 : ℝ) 1) :=
     reCLM.continuous.comp_continuousOn ((hJ_cont.sub continuousOn_const).div_const _)
   have hf_int : ∀ lam ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, f_int lam = (k : ℝ) := by
     intro lam hlam
     rcases hmem lam hlam with ⟨k, hk⟩
     refine ⟨k, ?_⟩
     simp only [f_int, hk]
     have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
     rw [mul_div_cancel_right₀ _ hpi]; simp
   have hconn : IsPreconnected (f_int '' Icc (0 : ℝ) 1) := isPreconnected_Icc.image _ hf_cont
   have hf0 : f_int 0 = f_int 1 := by
     by_contra hne
     have hf1 : f_int 1 = 0 := by simp [f_int]
     rcases hf_int 0 ⟨le_rfl, zero_le_one⟩ with ⟨k, hk⟩
     have hkne : (k : ℝ) ≠ 0 := by rw [← hk]; rwa [hf1] at hne
     have hmid : (1 / 2 : ℝ) ∈ f_int '' Icc (0 : ℝ) 1 ∨ (-1 / 2 : ℝ) ∈ f_int '' Icc (0 : ℝ) 1 := by
       have hk0 : k ≠ 0 := by exact_mod_cast hkne
       have hmem0 : f_int 0 ∈ f_int '' Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
       have hmem1 : f_int 1 ∈ f_int '' Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
       rcases lt_or_gt_of_ne hk0 with h | h
       · right
         have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
         exact hconn.Icc_subset hmem0 hmem1 ⟨by linarith, by linarith⟩
       · left
         have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h
         exact hconn.Icc_subset hmem1 hmem0 ⟨by linarith, by linarith⟩
     rcases hmid with ⟨x, hx, hfx⟩ | ⟨x, hx, hfx⟩
     · rcases hf_int x hx with ⟨m, hm⟩
       rw [hfx] at hm
       have hm2 : (2 * m : ℤ) = 1 := by
         have : ((2 * m : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
         exact_mod_cast this
       omega
     · rcases hf_int x hx with ⟨m, hm⟩
       rw [hfx] at hm
       have hm2 : (2 * m : ℤ) = -1 := by
         have : ((2 * m : ℤ) : ℝ) = (-1 : ℝ) := by push_cast; linarith
         exact_mod_cast this
       omega
   rcases hmem 0 ⟨le_rfl, zero_le_one⟩ with ⟨k, hk⟩
   have hf0' : f_int 0 = (k : ℝ) := by
     simp only [f_int, hk]
     have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
     rw [mul_div_cancel_right₀ _ hpi]; simp
   have hf1' : f_int 1 = 0 := by simp [f_int]
   have hk0' : k = 0 := by exact_mod_cast (show (k : ℝ) = 0 by linarith)
   subst hk0'
   simp only [Int.cast_zero, zero_mul] at hk
   exact sub_eq_zero.mp hk
 have hJ1 : J 1 = π * I := by
   have hE1_eq : ∀ u ∈ Ioo (0 : ℝ) 1, EHom s 1 u =
       2 * I * exp (π * I * u) * exp (2 * π * I * s) := by
     intro u hu
     have hu0 : u ≠ 0 := hu.1.ne'
     have hu1 : u ≠ 1 := hu.2.ne
     have hsin_pos : 0 < Real.sin (π * u) :=
       Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hu.1) (by nlinarith [pi_pos, hu.2])
     simp only [EHom, hu0, hu1, ↓reduceIte, γHom, rHom, sub_self, zero_mul, zero_add, ofReal_one, one_mul]
     have hfac : exp (2 * π * I * ↑(s + u)) - exp (2 * π * I * ↑s) =
         (exp (2 * π * I * ↑u) - 1) * exp (2 * π * I * ↑s) := by
       push_cast
       rw [show 2 * π * I * (s + u) = 2 * π * I * u + 2 * π * I * s by ring,
         exp_add]
       ring
     rw [hfac]
     have hsin_c : (Real.sin (π * u) : ℂ) =
         (exp (π * I * u) - exp (-(π * I * u))) / (2 * I) := by
       rw [Complex.ofReal_sin, Complex.sin]
       have he1 : -↑(π * u) * I = -(π * I * u) := by push_cast; ring
       have he2 : ↑(π * u) * I = π * I * u := by push_cast; ring
       rw [he1, he2]
       field_simp [I_ne_zero]
       ring_nf
       simp [I_sq]
     have hnum : exp (2 * π * I * u) - 1 =
         2 * I * (Real.sin (π * u) : ℂ) * exp (π * I * u) := by
       rw [hsin_c]
       have hne : (2 * I : ℂ) ≠ 0 := by simp [I_ne_zero]
       rw [mul_div_cancel₀ _ hne, sub_mul, ← exp_add, ← exp_add]
       have h1 : π * I * u + π * I * u = 2 * π * I * u := by ring
       have h2 : -(π * I * u) + π * I * u = 0 := by ring
       rw [h1, h2, exp_zero]
     rw [hnum]
     have hsn : (Real.sin (π * u) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsin_pos.ne'
     field_simp [hsn]
   have hquot1 : ∀ u ∈ Ioo (0 : ℝ) 1, deriv (EHom s 1) u / EHom s 1 u = π * I := by
     intro u hu
     have hd : HasDerivAt (fun x : ℝ =>
         2 * I * exp (π * I * x) * exp (2 * π * I * s))
         ((π * I) * (2 * I * exp (π * I * u) *
           exp (2 * π * I * s))) u := by
       have hlin : HasDerivAt (fun x : ℝ => (π * I : ℂ) * (x : ℂ)) (π * I) u := by
         simpa using (ofRealCLM.hasDerivAt (x := u)).const_mul (π * I)
       exact ((hlin.cexp.const_mul (2 * I)).mul_const
         (exp (2 * π * I * s))).congr_deriv (by ring)
     have hev : EHom s 1 =ᶠ[𝓝 u] fun x : ℝ =>
         2 * I * exp (π * I * x) * exp (2 * π * I * s) :=
       Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) hE1_eq
     have hE'val : deriv (EHom s 1) u = (π * I) * EHom s 1 u := by
       rw [hev.deriv_eq, hd.deriv, ← hE1_eq u hu]
     rw [hE'val, mul_div_cancel_right₀ _ (EHom_ne_zero s ⟨zero_le_one, le_rfl⟩ ⟨hu.1.le, hu.2.le⟩)]
   simp only [J]
   rw [intervalIntegral.integral_congr_ae (g := fun _ => π * I) (by
     have hne1 : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := by rw [ae_iff]; simp
     exact hne1.mono fun u hu hmem => by
       rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hmem
       exact hquot1 u ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩)]
   simp
 have hK0 : ∀ u ∈ Ioo (0 : ℝ) 1, (deriv (EHom s 0) u / EHom s 0 u).im = KInIn s (s + u) := by
   intro u hu
   have hu0 : u ≠ 0 := hu.1.ne'
   have hu1 : u ≠ 1 := hu.2.ne
   have hsin_pos : 0 < Real.sin (π * u) :=
     Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hu.1) (by nlinarith [pi_pos, hu.2])
   have hγ0 : ∀ x, γHom 0 x = γIn x := fun x => by simp [γHom, rHom, γIn]
   have hne : γIn (s + u) ≠ γIn s := by
     intro h
     have h0 : EHom s 0 u = 0 := by simp [EHom, hu0, hu1, hγ0, h]
     exact EHom_ne_zero s ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2.le⟩ h0
   have hE0_eq : EHom s 0 =ᶠ[𝓝 u] fun x => (γIn (s + x) - γIn s) / (Real.sin (π * x) : ℂ) :=
     Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun x hx => by
       simp [EHom, hx.1.ne', hx.2.ne, hγ0]
   have hnum_d : HasDerivAt (fun x : ℝ => γIn (s + x) - γIn s) (deriv γIn (s + u)) u := by
     have h1 : HasDerivAt (fun x : ℝ => s + x) 1 u := by simpa using (hasDerivAt_id u).const_add s
     have h2 := (contDiff_γIn.differentiable (by simp) (s + u)).hasDerivAt.scomp u h1
     exact (h2.sub_const (γIn s)).congr_deriv (by simp)
   have hden_d : HasDerivAt (fun x : ℝ => (Real.sin (π * x) : ℂ))
       ((π * Real.cos (π * u) : ℝ) : ℂ) u := by
     have h1 : HasDerivAt (fun x : ℝ => π * x) π u := by
       simpa using (hasDerivAt_id u).const_mul π
     exact (((Real.hasDerivAt_sin (π * u)).comp u h1).ofReal_comp).congr_deriv
       (by push_cast; ring)
   have hsn : (Real.sin (π * u) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsin_pos.ne'
   have hd_q := hnum_d.div hden_d hsn
   have hE'0 : deriv (EHom s 0) u = (deriv γIn (s + u) * (Real.sin (π * u) : ℂ) -
       (γIn (s + u) - γIn s) * ((π * Real.cos (π * u) : ℝ) : ℂ)) /
       ((Real.sin (π * u) : ℂ) ^ 2) := by
     rw [hE0_eq.deriv_eq]
     exact hd_q.deriv
   have hE0val : EHom s 0 u = (γIn (s + u) - γIn s) / (Real.sin (π * u) : ℂ) := by
     simp [EHom, hu0, hu1, hγ0]
   have hdiv : deriv (EHom s 0) u / EHom s 0 u = deriv γIn (s + u) / (γIn (s + u) - γIn s) -
       ((π * Real.cos (π * u) / Real.sin (π * u) : ℝ) : ℂ) := by
     rw [hE'0, hE0val]
     have hdiff_ne : γIn (s + u) - γIn s ≠ 0 := sub_ne_zero.mpr hne
     rw [Complex.ofReal_div]
     have h1 : (deriv γIn (s + u) * (Real.sin (π * u) : ℂ) -
           (γIn (s + u) - γIn s) * ((π * Real.cos (π * u) : ℝ) : ℂ)) /
         ((Real.sin (π * u) : ℂ) * (γIn (s + u) - γIn s)) =
         deriv γIn (s + u) / (γIn (s + u) - γIn s) -
         ((π * Real.cos (π * u) : ℝ) : ℂ) / (Real.sin (π * u) : ℂ) := by
       rw [sub_div]
       congr 1
       · rw [mul_comm (Real.sin (π * u) : ℂ), mul_div_mul_right _ _ hsn]
       · rw [mul_comm (Real.sin (π * u) : ℂ), mul_div_mul_left _ _ hdiff_ne]
     have h2 : (deriv γIn (s + u) * (Real.sin (π * u) : ℂ) -
           (γIn (s + u) - γIn s) * ((π * Real.cos (π * u) : ℝ) : ℂ)) /
         ((Real.sin (π * u) : ℂ) ^ 2) / ((γIn (s + u) - γIn s) / (Real.sin (π * u) : ℂ)) =
         (deriv γIn (s + u) * (Real.sin (π * u) : ℂ) -
           (γIn (s + u) - γIn s) * ((π * Real.cos (π * u) : ℝ) : ℂ)) /
         ((Real.sin (π * u) : ℂ) * (γIn (s + u) - γIn s)) := by
       rw [sq, div_div]
       congr 1
       rw [mul_assoc, mul_div_cancel₀ _ hsn]
     exact h2.trans h1
   rw [hdiv, sub_im, ofReal_im, sub_zero]
   simp [KInIn, hne]
 have hint_im : (J 0).im = ∫ u in (0 : ℝ)..1, KInIn s (s + u) := by
   have hint0 : IntervalIntegrable (fun u => deriv (EHom s 0) u / EHom s 0 u) volume 0 1 := by
     have hcq : ContinuousOn (fun u => deriv (EHom s 0) u / EHom s 0 u) (Icc 0 1) :=
       fun u hu => (hE'_cont (0, u) ⟨⟨le_rfl, zero_le_one⟩, hu⟩).comp
         (continuous_const.prodMk continuous_id).continuousAt.continuousWithinAt
         (fun v hv => ⟨⟨le_rfl, zero_le_one⟩, hv⟩)
     exact (hcq.mono (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])).intervalIntegrable
   have hcomm : (∫ u in (0 : ℝ)..1, deriv (EHom s 0) u / EHom s 0 u).im =
       ∫ u in (0 : ℝ)..1, (deriv (EHom s 0) u / EHom s 0 u).im :=
     (imCLM.intervalIntegral_comp_comm hint0).symm
   change (∫ u in (0 : ℝ)..1, deriv (EHom s 0) u / EHom s 0 u).im = _
   rw [hcomm]
   refine intervalIntegral.integral_congr_ae ?_
   have hne1 : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := by rw [ae_iff]; simp
   exact hne1.mono fun u hu hmem => by
     rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hmem
     exact hK0 u ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩
 have hshift : ∫ u in (0 : ℝ)..1, KInIn s (s + u) = ∫ t in (0 : ℝ)..1, KInIn s t := by
   have h1 : ∫ u in (0 : ℝ)..1, KInIn s (s + u) = ∫ t in s..(s + 1), KInIn s t := by
     have := intervalIntegral.integral_comp_add_right (fun t => KInIn s t) s (a := (0 : ℝ)) (b := 1)
     simp only [zero_add] at this
     simp only [add_comm] at this ⊢
     exact this
   rw [h1]
   simpa using (KInIn_periodic_right s).intervalIntegral_add_eq s 0
 have hJ0_im : (J 0).im = π := by rw [hJ_eq, hJ1]; simp
 linarith
abbrev PFun := BoundedContinuousFunction (AddCircle (1 : ℝ)) ℝ
abbrev BIEState := PFun × PFun × ℝ
lemma addCircle_quot_eq_iff (x y : ℝ) :
   ((x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))) ↔ ∃ k : ℤ, x - y = k := by
 rw [QuotientAddGroup.eq]
 simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
 constructor
 · rintro ⟨k, hk⟩
   refine ⟨-k, ?_⟩
   push_cast; linarith
 · rintro ⟨k, hk⟩
   refine ⟨-k, ?_⟩
   push_cast; linarith
lemma periodic_eq_of_addCircle_eq {f : ℝ → ℝ} (hf : Periodic f 1) {x y : ℝ}
   (h : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))) : f x = f y := by
 rcases (addCircle_quot_eq_iff x y).mp h with ⟨k, hk⟩
 have hx : x = y + k * 1 := by linarith
 rw [hx]
 exact hf.int_mul k y
noncomputable def liftPFun (f : ℝ → ℝ) (hf : Periodic f 1) (hc : Continuous f) : PFun :=
 BoundedContinuousFunction.mkOfCompact
   (ContinuousMap.mk (Quotient.lift f fun _ _ h =>
       periodic_eq_of_addCircle_eq hf (Quotient.sound h))
     (continuous_quot_lift _ hc))
@[simp]
lemma liftPFun_apply (f : ℝ → ℝ) (hf : Periodic f 1) (hc : Continuous f) (t : ℝ) :
   liftPFun f hf hc (t : AddCircle (1 : ℝ)) = f t := rfl
def evalPFun (μ : PFun) (t : ℝ) : ℝ := μ (t : AddCircle (1 : ℝ))
lemma evalPFun_continuous (μ : PFun) : Continuous (evalPFun μ) :=
 μ.continuous.comp (QuotientAddGroup.continuous_mk)
lemma evalPFun_periodic (μ : PFun) : Periodic (evalPFun μ) 1 := fun t => by
 unfold evalPFun
 congr 1
 rw [addCircle_quot_eq_iff]
 exact ⟨1, by ring⟩
lemma abs_evalPFun_le (μ : PFun) (t : ℝ) : |evalPFun μ t| ≤ ‖μ‖ := by
 simpa [evalPFun, norm_eq_abs] using μ.norm_coe_le_norm (t : AddCircle (1 : ℝ))
lemma norm_liftPFun_le {f : ℝ → ℝ} {hf : Periodic f 1} {hc : Continuous f} {C : ℝ}
   (hC : 0 ≤ C) (hb : ∀ t, |f t| ≤ C) : ‖liftPFun f hf hc‖ ≤ C := by
 rw [BoundedContinuousFunction.norm_le hC]
 intro x
 induction x using Quotient.inductionOn' with
 | h t => simpa [liftPFun_apply, norm_eq_abs] using hb t
noncomputable def liftKernel (K : ℝ × ℝ → ℝ)
   (hpl : ∀ t, Periodic (fun s => K (s, t)) 1)
   (hpr : ∀ s, Periodic (fun t => K (s, t)) 1) :
   AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → ℝ :=
 fun p => Quotient.liftOn₂ p.1 p.2 (fun s t => K (s, t)) fun s₁ t₁ s₂ t₂ hs ht => by
   have h1 : K (s₁, t₁) = K (s₂, t₁) := periodic_eq_of_addCircle_eq (hpl t₁) (Quotient.sound hs)
   have h2 : K (s₂, t₁) = K (s₂, t₂) := periodic_eq_of_addCircle_eq (hpr s₂) (Quotient.sound ht)
   exact h1.trans h2
lemma liftKernel_apply (K : ℝ × ℝ → ℝ)
   (hpl : ∀ t, Periodic (fun s => K (s, t)) 1)
   (hpr : ∀ s, Periodic (fun t => K (s, t)) 1) (s t : ℝ) :
   liftKernel K hpl hpr ((s : AddCircle (1 : ℝ)), (t : AddCircle (1 : ℝ))) = K (s, t) := rfl
lemma continuous_liftKernel {K : ℝ × ℝ → ℝ}
   (hpl : ∀ t, Periodic (fun s => K (s, t)) 1)
   (hpr : ∀ s, Periodic (fun t => K (s, t)) 1)
   (hc : Continuous K) : Continuous (liftKernel K hpl hpr) := by
 have hq : Topology.IsQuotientMap (fun p : ℝ × ℝ => ((p.1 : AddCircle (1 : ℝ)), (p.2 : AddCircle (1 : ℝ)))) :=
   (QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
 rw [hq.continuous_iff]
 exact hc
noncomputable def intOpFun (K : ℝ × ℝ → ℝ)
   (hpl : ∀ t, Periodic (fun s => K (s, t)) 1)
   (hc : Continuous K) (μ : PFun) : PFun :=
 liftPFun (fun s => ∫ t in (0 : ℝ)..1, K (s, t) * evalPFun μ t)
   (fun s => by
     refine intervalIntegral.integral_congr fun t _ => ?_
     have hp : K (s + 1, t) = K (s, t) := hpl t s
     rw [hp])
   (by
     rw [continuous_iff_continuousAt]
     intro s₀
     have hcomp : IsCompact (closedBall s₀ 1 ×ˢ Icc (0 : ℝ) 1) :=
       (isCompact_closedBall s₀ 1).prod isCompact_Icc
     rcases hcomp.exists_bound_of_continuousOn hc.continuousOn with ⟨C, hC⟩
     refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => C * ‖μ‖) ?_ ?_
       intervalIntegrable_const ?_
     · exact Eventually.of_forall fun s =>
         ((hc.comp (continuous_const.prodMk continuous_id)).mul (evalPFun_continuous μ)).aestronglyMeasurable
     · filter_upwards [Metric.closedBall_mem_nhds s₀ zero_lt_one] with s hs
       refine Eventually.of_forall fun t ht => ?_
       rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
       rw [norm_eq_abs, abs_mul]
       have h1 : |K (s, t)| ≤ C := by simpa [norm_eq_abs] using hC (s, t) ⟨hs, ⟨ht.1.le, ht.2⟩⟩
       have h2 : |evalPFun μ t| ≤ ‖μ‖ := abs_evalPFun_le μ t
       have hC0 : 0 ≤ C := le_trans (abs_nonneg _) h1
       exact mul_le_mul h1 h2 (abs_nonneg _) hC0
     · exact Eventually.of_forall fun t _ =>
         ((hc.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt)
noncomputable def intOp (K : ℝ × ℝ → ℝ)
   (hpl : ∀ t, Periodic (fun s => K (s, t)) 1)
   (hpr : ∀ s, Periodic (fun t => K (s, t)) 1)
   (hc : Continuous K) : PFun →L[ℝ] PFun := by
 have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
 have hKc : Continuous (liftKernel K hpl hpr) := continuous_liftKernel hpl hpr hc
 have hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s t, |K (s, t)| ≤ M := by
   rcases isCompact_univ.exists_bound_of_continuousOn hKc.continuousOn with ⟨M, hM⟩
   refine ⟨max M 0, le_max_right _ _, fun s t => ?_⟩
   have := hM ((s : AddCircle (1 : ℝ)), (t : AddCircle (1 : ℝ))) (Set.mem_univ _)
   rw [liftKernel_apply, norm_eq_abs] at this
   exact le_trans this (le_max_left _ _)
 let M : ℝ := Classical.choose hbd
 have hM : 0 ≤ M ∧ ∀ s t, |K (s, t)| ≤ M := Classical.choose_spec hbd
 refine LinearMap.mkContinuous
   { toFun := intOpFun K hpl hc
     map_add' := fun μ₁ μ₂ => by
       ext x
       induction x using QuotientAddGroup.induction_on with
       | H s =>
         change ∫ t in (0 : ℝ)..1, K (s, t) * evalPFun (μ₁ + μ₂) t =
           (∫ t in (0 : ℝ)..1, K (s, t) * evalPFun μ₁ t) +
           (∫ t in (0 : ℝ)..1, K (s, t) * evalPFun μ₂ t)
         have h1 : IntervalIntegrable (fun t => K (s, t) * evalPFun μ₁ t) volume 0 1 :=
           ((hc.comp (continuous_const.prodMk continuous_id)).mul (evalPFun_continuous μ₁)).intervalIntegrable 0 1
         have h2 : IntervalIntegrable (fun t => K (s, t) * evalPFun μ₂ t) volume 0 1 :=
           ((hc.comp (continuous_const.prodMk continuous_id)).mul (evalPFun_continuous μ₂)).intervalIntegrable 0 1
         have hadd : (fun t => K (s, t) * evalPFun (μ₁ + μ₂) t) =
             (fun t => K (s, t) * evalPFun μ₁ t + K (s, t) * evalPFun μ₂ t) := by
           ext t; simp [evalPFun, mul_add]
         rw [hadd, intervalIntegral.integral_add h1 h2]
     map_smul' := fun c μ => by
       ext x
       induction x using QuotientAddGroup.induction_on with
       | H s =>
         change ∫ t in (0 : ℝ)..1, K (s, t) * evalPFun (c • μ) t =
           c * ∫ t in (0 : ℝ)..1, K (s, t) * evalPFun μ t
         have hsmul : (fun t => K (s, t) * evalPFun (c • μ) t) =
             (fun t => c * (K (s, t) * evalPFun μ t)) := by
           ext t; simp [evalPFun]; ring
         rw [hsmul, intervalIntegral.integral_const_mul] }
   M fun μ => by
     simp only [LinearMap.coe_mk, AddHom.coe_mk, intOpFun]
     refine norm_liftPFun_le (mul_nonneg hM.1 (norm_nonneg μ)) fun s => ?_
     have h1 : ‖∫ t in (0 : ℝ)..1, K (s, t) * evalPFun μ t‖ ≤ (M * ‖μ‖) * |1 - 0| := by
       refine norm_integral_le_of_norm_le_const fun t _ => ?_
       rw [norm_eq_abs, abs_mul]
       exact mul_le_mul (hM.2 s t) (abs_evalPFun_le μ t) (abs_nonneg _) hM.1
     simpa [norm_eq_abs] using h1
lemma intOp_apply (K : ℝ × ℝ → ℝ)
   (hpl : ∀ t, Periodic (fun s => K (s, t)) 1)
   (hpr : ∀ s, Periodic (fun t => K (s, t)) 1)
   (hc : Continuous K) (μ : PFun) (s : ℝ) :
   intOp K hpl hpr hc μ (s : AddCircle (1 : ℝ)) = ∫ t in (0 : ℝ)..1, K (s, t) * evalPFun μ t := rfl
lemma isCompactOperator_intOp (K : ℝ × ℝ → ℝ)
   (hpl : ∀ t, Periodic (fun s => K (s, t)) 1)
   (hpr : ∀ s, Periodic (fun t => K (s, t)) 1)
   (hc : Continuous K) : IsCompactOperator (intOp K hpl hpr hc) := by
 rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
 refine ⟨closedBall 0 1, Metric.closedBall_mem_nhds 0 zero_lt_one, ?_⟩
 have hKc : Continuous (liftKernel K hpl hpr) := continuous_liftKernel hpl hpr hc
 have hKunif : UniformContinuous (liftKernel K hpl hpr) :=
   CompactSpace.uniformContinuous_of_continuous hKc
 rcases isCompact_univ.exists_bound_of_continuousOn hKc.continuousOn with ⟨M0, hM0⟩
 set M := max M0 0
 have hM : ∀ s t, |K (s, t)| ≤ M := fun s t => by
   have := hM0 ((s : AddCircle (1 : ℝ)), (t : AddCircle (1 : ℝ))) (Set.mem_univ _)
   rw [liftKernel_apply, norm_eq_abs] at this
   exact le_trans this (le_max_left _ _)
 refine BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc _ ?_ ?_
 · rintro _ x ⟨μ, hμ, rfl⟩
   have hμ1 : ‖μ‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hμ
   induction x using QuotientAddGroup.induction_on with
   | H s =>
     rw [intOp_apply]
     have h1 : |∫ t in (0 : ℝ)..1, K (s, t) * evalPFun μ t| ≤ M := by
       have hle : ‖∫ t in (0 : ℝ)..1, K (s, t) * evalPFun μ t‖ ≤ (M * 1) * |1 - 0| := by
         refine norm_integral_le_of_norm_le_const fun t _ => ?_
         rw [norm_eq_abs, abs_mul]
         exact mul_le_mul (hM s t) (le_trans (abs_evalPFun_le μ t) hμ1) (abs_nonneg _) (le_max_right _ _)
       simpa [norm_eq_abs] using hle
     exact abs_le.mp h1
 · intro x₀
   rw [Metric.equicontinuousAt_iff]
   intro ε hε
   rw [Metric.uniformContinuous_iff] at hKunif
   rcases hKunif (ε / 2) (half_pos hε) with ⟨δ, hδ, hδ_prop⟩
   refine ⟨δ, hδ, fun x hx ⟨_, ⟨μ, hμ, rfl⟩⟩ => ?_⟩
   have hμ1 : ‖μ‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hμ
   induction x using QuotientAddGroup.induction_on with
   | H s =>
     induction x₀ using QuotientAddGroup.induction_on with
     | H s₀ =>
       rw [dist_comm]
       change dist (intOp K hpl hpr hc μ (s : AddCircle (1 : ℝ)))
         (intOp K hpl hpr hc μ (s₀ : AddCircle (1 : ℝ))) < ε
       rw [intOp_apply, intOp_apply, Real.dist_eq]
       have hi1 : IntervalIntegrable (fun t => K (s, t) * evalPFun μ t) volume 0 1 :=
         ((hc.comp (continuous_const.prodMk continuous_id)).mul (evalPFun_continuous μ)).intervalIntegrable 0 1
       have hi2 : IntervalIntegrable (fun t => K (s₀, t) * evalPFun μ t) volume 0 1 :=
         ((hc.comp (continuous_const.prodMk continuous_id)).mul (evalPFun_continuous μ)).intervalIntegrable 0 1
       rw [← intervalIntegral.integral_sub hi1 hi2]
       have hle : ‖∫ t in (0 : ℝ)..1, (K (s, t) * evalPFun μ t - K (s₀, t) * evalPFun μ t)‖ ≤
           (ε / 2) * |1 - 0| := by
         refine norm_integral_le_of_norm_le_const fun t _ => ?_
         have hsub : K (s, t) * evalPFun μ t - K (s₀, t) * evalPFun μ t =
             (K (s, t) - K (s₀, t)) * evalPFun μ t := by ring
         rw [hsub, norm_eq_abs, abs_mul]
         have hkd : |K (s, t) - K (s₀, t)| < ε / 2 := by
           have hdist : dist ((s : AddCircle (1 : ℝ)), (t : AddCircle (1 : ℝ)))
               ((s₀ : AddCircle (1 : ℝ)), (t : AddCircle (1 : ℝ))) < δ := by
             simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hx
           simpa [Real.dist_eq, liftKernel_apply] using hδ_prop hdist
         have h1 : |evalPFun μ t| ≤ 1 := le_trans (abs_evalPFun_le μ t) hμ1
         nlinarith [abs_nonneg (K (s, t) - K (s₀, t)), abs_nonneg (evalPFun μ t)]
       simp only [norm_eq_abs, sub_zero, abs_one, mul_one] at hle
       linarith
noncomputable def meanCLM : PFun →L[ℝ] ℝ :=
 LinearMap.mkContinuous
   { toFun := fun μ => ∫ t in (0 : ℝ)..1, evalPFun μ t
     map_add' := fun μ₁ μ₂ => by
       have h1 : IntervalIntegrable (evalPFun μ₁) volume 0 1 := (evalPFun_continuous μ₁).intervalIntegrable 0 1
       have h2 : IntervalIntegrable (evalPFun μ₂) volume 0 1 := (evalPFun_continuous μ₂).intervalIntegrable 0 1
       have hadd : evalPFun (μ₁ + μ₂) = fun t => evalPFun μ₁ t + evalPFun μ₂ t := rfl
       rw [hadd, intervalIntegral.integral_add h1 h2]
     map_smul' := fun c μ => by
       simp only [RingHom.id_apply, smul_eq_mul]
       have hsm : evalPFun (c • μ) = fun t => c * evalPFun μ t := rfl
       rw [hsm, intervalIntegral.integral_const_mul] }
   1 fun μ => by
     simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
     have h : ‖∫ t in (0 : ℝ)..1, evalPFun μ t‖ ≤ ‖μ‖ * |1 - 0| :=
       norm_integral_le_of_norm_le_const fun t _ => by
         simpa [norm_eq_abs] using abs_evalPFun_le μ t
     simpa using h
lemma isCompactOperator_id_real : IsCompactOperator (ContinuousLinearMap.id ℝ ℝ) :=
 isCompactOperator_id
lemma isCompactOperator_smulRight {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] ℝ) (v : F) :
   IsCompactOperator (L.smulRight v) := by
 have h2 : L.smulRight v = (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v).comp L :=
   ContinuousLinearMap.ext fun x => by simp
 rw [h2]
 exact (isCompactOperator_id_real.clm_comp
   (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v)).comp_clm L
noncomputable def logNormγInPFun : PFun :=
 liftPFun (fun s => Real.log ‖γIn s‖)
   (fun s => by simp [γIn_periodic s])
   ((contDiff_γIn.continuous.norm).log fun s => norm_ne_zero_iff.mpr (γIn_ne_zero s))
noncomputable def constOnePFun : PFun :=
 liftPFun (fun _ => (1 : ℝ)) (fun _ => rfl) continuous_const
noncomputable def bieFst : BIEState →L[ℝ] PFun := ContinuousLinearMap.fst ℝ PFun (PFun × ℝ)
noncomputable def bieSnd1 : BIEState →L[ℝ] PFun :=
 (ContinuousLinearMap.fst ℝ PFun ℝ).comp (ContinuousLinearMap.snd ℝ PFun (PFun × ℝ))
noncomputable def bieSnd2 : BIEState →L[ℝ] ℝ :=
 (ContinuousLinearMap.snd ℝ PFun ℝ).comp (ContinuousLinearMap.snd ℝ PFun (PFun × ℝ))
noncomputable def KOp1 (r : ℝ) (hr : 1 < r) : BIEState →L[ℝ] PFun :=
 ((-(1 / π)) • intOp (fun p => KInIn p.1 p.2)
     KInIn_periodic_left KInIn_periodic_right contDiff_KInIn.continuous).comp bieFst +
 ((1 / π) • intOp (fun p => KInOut r p.1 p.2)
     (KInOut_periodic_left r) (KInOut_periodic_right r) (contDiff_KInOut hr).continuous).comp bieSnd1 +
 ((2 : ℝ) • bieSnd2).smulRight logNormγInPFun
noncomputable def KOp2 (r : ℝ) (hr : 1 < r) : BIEState →L[ℝ] PFun :=
 (meanCLM.smulRight constOnePFun).comp bieSnd1 +
 ((-(1 / π)) • intOp (fun p => KOutIn r p.1 p.2)
     (KOutIn_periodic_left r) (KOutIn_periodic_right r) (contDiff_KOutIn hr).continuous).comp bieFst +
 ((2 * Real.log r) • bieSnd2).smulRight constOnePFun
noncomputable def KOp3 : BIEState →L[ℝ] ℝ :=
 meanCLM.comp bieFst - bieSnd2
noncomputable def KOp (r : ℝ) (hr : 1 < r) : BIEState →L[ℝ] BIEState :=
 (KOp1 r hr).prod ((KOp2 r hr).prod KOp3)
lemma isCompactOperator_prod {E F₁ F₂ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
   {A : E →L[ℝ] F₁} {B : E →L[ℝ] F₂}
   (hA : IsCompactOperator A) (hB : IsCompactOperator B) : IsCompactOperator (A.prod B) := by
 rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image] at hA hB ⊢
 rcases hA with ⟨VA, hVA, hKA⟩
 rcases hB with ⟨VB, hVB, hKB⟩
 refine ⟨VA ∩ VB, Filter.inter_mem hVA hVB, ?_⟩
 refine (hKA.prod hKB).of_isClosed_subset isClosed_closure ?_
 refine closure_minimal ?_ (isClosed_closure.prod isClosed_closure)
 rintro _ ⟨x, ⟨hxA, hxB⟩, rfl⟩
 exact ⟨subset_closure ⟨x, hxA, rfl⟩, subset_closure ⟨x, hxB, rfl⟩⟩
lemma isCompactOperator_KOp {r : ℝ} (hr : 1 < r) : IsCompactOperator (KOp r hr) := by
 have h11 : IsCompactOperator ((-(1 / π) : ℝ) • intOp (fun p => KInIn p.1 p.2)
     KInIn_periodic_left KInIn_periodic_right contDiff_KInIn.continuous) :=
   (isCompactOperator_intOp _ _ _ _).smul (-(1 / π) : ℝ)
 have h12 : IsCompactOperator ((1 / π : ℝ) • intOp (fun p => KInOut r p.1 p.2)
     (KInOut_periodic_left r) (KInOut_periodic_right r) (contDiff_KInOut hr).continuous) :=
   (isCompactOperator_intOp _ _ _ _).smul (1 / π : ℝ)
 have h21 : IsCompactOperator ((-(1 / π) : ℝ) • intOp (fun p => KOutIn r p.1 p.2)
     (KOutIn_periodic_left r) (KOutIn_periodic_right r) (contDiff_KOutIn hr).continuous) :=
   (isCompactOperator_intOp _ _ _ _).smul (-(1 / π) : ℝ)
 have h1 : IsCompactOperator (KOp1 r hr) :=
   ((h11.comp_clm bieFst).add (h12.comp_clm bieSnd1)).add
     (isCompactOperator_smulRight ((2 : ℝ) • bieSnd2) logNormγInPFun)
 have h2 : IsCompactOperator (KOp2 r hr) :=
   (((isCompactOperator_smulRight meanCLM constOnePFun).comp_clm bieSnd1).add
     (h21.comp_clm bieFst)).add
     (isCompactOperator_smulRight ((2 * Real.log r) • bieSnd2) constOnePFun)
 have h3 : IsCompactOperator KOp3 := by
   have hcomp : (ContinuousLinearMap.id ℝ ℝ).comp KOp3 = KOp3 :=
     ContinuousLinearMap.ext fun _ => rfl
   rw [← hcomp]
   exact isCompactOperator_id_real.comp_clm KOp3
 exact isCompactOperator_prod h1 (isCompactOperator_prod h2 h3)
lemma bijective_id_add_KOp_of_injective {r : ℝ} (hr : 1 < r)
   (hinj : Function.Injective (ContinuousLinearMap.id ℝ BIEState + KOp r hr)) :
   Function.Bijective (ContinuousLinearMap.id ℝ BIEState + KOp r hr) := by
 have hfred := (isCompactOperator_KOp hr).hasEigenvalue_or_mem_resolventSet (μ := (-1 : ℝ)) (by norm_num)
 rcases hfred with heig | hres
 · exfalso
   rw [Module.End.hasEigenvalue_iff] at heig
   rcases Submodule.exists_mem_ne_zero_of_ne_bot heig with ⟨x, hx, hne⟩
   rw [Module.End.mem_eigenspace_iff] at hx
   have h0 : (ContinuousLinearMap.id ℝ BIEState + KOp r hr) x = 0 := by
     change x + KOp r hr x = 0
     have hx' : KOp r hr x = -x := by simpa using hx
     rw [hx', add_neg_cancel]
   have h0' : (ContinuousLinearMap.id ℝ BIEState + KOp r hr) 0 = 0 := map_zero _
   exact hne (hinj (h0.trans h0'.symm))
 · rw [spectrum.mem_resolventSet_iff, ContinuousLinearMap.isUnit_iff_bijective] at hres
   have heq : (algebraMap ℝ (BIEState →L[ℝ] BIEState) (-1) - KOp r hr) =
       -(ContinuousLinearMap.id ℝ BIEState + KOp r hr) :=
     ContinuousLinearMap.ext fun x => by
       change ((-1 : ℝ) • x) - KOp r hr x = -(x + KOp r hr x)
       rw [neg_one_smul ℝ x, sub_eq_add_neg, neg_add]
   rw [heq] at hres
   have hbij : Function.Bijective (-(ContinuousLinearMap.id ℝ BIEState + KOp r hr)) := hres
   refine ⟨hinj, fun y => ?_⟩
   rcases hbij.2 (-y) with ⟨x, hx⟩
   exact ⟨x, by simpa using congrArg Neg.neg hx⟩
structure PolarCurve where
 rad : ℝ → ℝ
 rad_smooth : ContDiff ℝ (⊤ : ℕ∞) rad
 rad_periodic : Periodic rad 1
 rad_ge_half : ∀ t, (1 / 2 : ℝ) ≤ rad t
namespace PolarCurve
noncomputable def curve (pc : PolarCurve) (t : ℝ) : ℂ :=
 (pc.rad t : ℂ) * exp (2 * π * I * t)
lemma rad_pos (pc : PolarCurve) (t : ℝ) : 0 < pc.rad t := by linarith [pc.rad_ge_half t]
lemma curve_smooth (pc : PolarCurve) : ContDiff ℝ (⊤ : ℕ∞) pc.curve :=
 (ofRealCLM.contDiff.comp pc.rad_smooth).mul
   (contDiff_exp.comp (contDiff_const.mul ofRealCLM.contDiff))
lemma curve_periodic (pc : PolarCurve) : Periodic pc.curve 1 := fun t => by
 unfold curve
 rw [pc.rad_periodic t]
 congr 1; push_cast
 rw [show 2 * π * I * (t + 1) = 2 * π * I * t + 2 * π * I by ring,
   exp_add, exp_two_pi_mul_I, mul_one]
lemma norm_curve (pc : PolarCurve) (t : ℝ) : ‖pc.curve t‖ = pc.rad t := by
 unfold curve
 rw [norm_mul, norm_real, norm_of_nonneg (pc.rad_pos t).le]
 have : ‖exp (2 * π * I * t)‖ = 1 := by
   have hre : (2 * π * I * (t : ℂ)).re = 0 := by simp
   rw [norm_exp, hre, Real.exp_zero]
 rw [this, mul_one]
lemma curve_ne_zero (pc : PolarCurve) (t : ℝ) : pc.curve t ≠ 0 := by
 intro h; have := pc.norm_curve t; rw [h, norm_zero] at this; linarith [pc.rad_pos t]
lemma deriv_curve_ne_zero (pc : PolarCurve) (t : ℝ) : deriv pc.curve t ≠ 0 := by
 have hdr : HasDerivAt (fun s => (pc.rad s : ℂ)) ((deriv pc.rad t : ℝ) : ℂ) t :=
   (pc.rad_smooth.differentiable (by simp) t).hasDerivAt.ofReal_comp
 have hdexp : HasDerivAt (fun s : ℝ => exp (2 * π * I * s))
     (exp (2 * π * I * t) * (2 * π * I)) t := by
   have hlin : HasDerivAt (fun s : ℝ => (2 * π * I : ℂ) * (s : ℂ))
       (2 * π * I) t := by
     simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul (2 * π * I)
   exact hlin.cexp
 have hcurve_d : HasDerivAt pc.curve
     (((deriv pc.rad t : ℝ) : ℂ) * exp (2 * π * I * t) +
       (pc.rad t : ℂ) * (exp (2 * π * I * t) * (2 * π * I))) t :=
   hdr.mul hdexp
 rw [hcurve_d.deriv]
 intro hzero
 have hexp_ne : exp (2 * π * I * t) ≠ 0 := exp_ne_zero _
 have hfac : ((deriv pc.rad t : ℝ) : ℂ) + (pc.rad t : ℂ) * (2 * π * I) = 0 := by
   apply mul_right_cancel₀ hexp_ne; linear_combination hzero
 have him := congrArg Complex.im hfac
 simp only [add_im, ofReal_im, zero_add, mul_im, ofReal_re,
   mul_zero, Complex.zero_im,
   show (2 * π * I : ℂ).im = 2 * π by simp,
   show (2 * π * I : ℂ).re = 0 by simp] at him
 have : 0 < pc.rad t * (2 * π) := mul_pos (pc.rad_pos t) (by positivity)
 linarith
def inside (pc : PolarCurve) : Set ℂ :=
 {z : ℂ | z = 0 ∨ ‖z‖ < pc.rad (arg z / (2 * π))}
def outside (pc : PolarCurve) : Set ℂ :=
 {z : ℂ | z ≠ 0 ∧ pc.rad (arg z / (2 * π)) < ‖z‖}
lemma mem_range_curve_iff (pc : PolarCurve) (z : ℂ) :
   z ∈ range pc.curve ↔ z ≠ 0 ∧ ‖z‖ = pc.rad (arg z / (2 * π)) := by
 constructor
 · rintro ⟨t, rfl⟩
   refine ⟨pc.curve_ne_zero t, ?_⟩
   rw [pc.norm_curve t]
   have harg : exp (2 * π * I * ((arg (pc.curve t) / (2 * π) : ℝ) : ℂ)) =
       exp (2 * π * I * (t : ℂ)) := by
     have h1 : (2 * π * I * ((arg (pc.curve t) / (2 * π) : ℝ) : ℂ)) =
         (arg (pc.curve t) : ℂ) * I := by
       push_cast; field_simp [pi_ne_zero]
     rw [h1]
     have h2 := norm_mul_exp_arg_mul_I (pc.curve t)
     rw [pc.norm_curve t] at h2
     exact mul_left_cancel₀ (ofReal_ne_zero.mpr (pc.rad_pos t).ne') h2
   rw [exp_eq_exp_iff_exists_int] at harg
   rcases harg with ⟨k, hk⟩
   have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
   have hdiff : ((arg (pc.curve t) / (2 * π) : ℝ) : ℂ) = (t : ℂ) + (k : ℂ) := by
     apply mul_left_cancel₀ hpi; linear_combination hk
   have hreal : arg (pc.curve t) / (2 * π) = t + (k : ℝ) * 1 := by
     have h1 := congrArg Complex.re hdiff
     simp only [ofReal_re, add_re, Complex.intCast_re] at h1
     linarith
   rw [hreal, pc.rad_periodic.int_mul k t]
 · rintro ⟨hz, hnorm⟩
   refine ⟨arg z / (2 * π), ?_⟩
   unfold curve
   rw [← hnorm]
   have h1 : (2 * π * I * ((arg z / (2 * π) : ℝ) : ℂ)) =
       (arg z : ℂ) * I := by
     push_cast; field_simp [pi_ne_zero]
   rw [h1]
   exact norm_mul_exp_arg_mul_I z
lemma curve_ne_of_mem_inside (pc : PolarCurve) {z : ℂ} (hz : z ∈ pc.inside) (t : ℝ) :
   pc.curve t ≠ z := by
 intro h
 have hr : z ∈ range pc.curve := ⟨t, h⟩
 rw [pc.mem_range_curve_iff] at hr
 rcases hz with rfl | hlt
 · exact hr.1 rfl
 · linarith [hr.2]
lemma curve_ne_of_mem_outside (pc : PolarCurve) {z : ℂ} (hz : z ∈ pc.outside) (t : ℝ) :
   pc.curve t ≠ z := by
 intro h
 have hr : z ∈ range pc.curve := ⟨t, h⟩
 rw [pc.mem_range_curve_iff] at hr
 linarith [hr.2, hz.2]
noncomputable def cauchy (pc : PolarCurve) (φ : ℝ → ℂ) (z : ℂ) : ℂ :=
 (1 / (2 * π * I)) * ∫ t in (0 : ℝ)..1, φ t * deriv pc.curve t / (pc.curve t - z)
lemma hasDerivAt_cauchy (pc : PolarCurve) {φ : ℝ → ℂ} (hφ : Continuous φ)
   {z₀ : ℂ} (hz₀ : z₀ ∉ range pc.curve) :
   HasDerivAt (pc.cauchy φ)
     ((1 / (2 * π * I)) *
       ∫ t in (0 : ℝ)..1, φ t * deriv pc.curve t / (pc.curve t - z₀) ^ 2) z₀ := by
 have hcomp_range : IsCompact (pc.curve '' Icc (0 : ℝ) 1) :=
   isCompact_Icc.image pc.curve_smooth.continuous
 have hrange_eq : range pc.curve = pc.curve '' Icc (0 : ℝ) 1 := by
   ext w; constructor
   · rintro ⟨t, rfl⟩
     refine ⟨fract t, ⟨fract_nonneg t, (fract_lt_one t).le⟩, ?_⟩
     have h1 := pc.curve_periodic.int_mul (⌊t⌋ : ℤ) (fract t)
     have h2 : fract t + (⌊t⌋ : ℤ) * 1 = t := by unfold fract; ring
     rw [h2] at h1
     exact h1.symm
   · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
 have hclosed : IsClosed (range pc.curve) := by rw [hrange_eq]; exact hcomp_range.isClosed
 rcases Metric.isOpen_iff.mp hclosed.isOpen_compl z₀ hz₀ with ⟨δ, hδ, hball⟩
 have hdist_ge : ∀ z ∈ closedBall z₀ (δ / 2), ∀ t : ℝ, δ / 2 ≤ ‖pc.curve t - z‖ := by
   intro z hz t
   have h1 : δ ≤ dist (pc.curve t) z₀ := by
     by_contra hlt
     exact hball (lt_of_not_ge hlt) ⟨t, rfl⟩
   have h2 : dist z z₀ ≤ δ / 2 := mem_closedBall.mp hz
   have htri := dist_triangle (pc.curve t) z z₀
   rw [dist_eq_norm] at htri h1
   have htri' : ‖pc.curve t - z₀‖ ≤ ‖pc.curve t - z‖ + dist z z₀ := by
     simpa [dist_eq_norm] using htri
   linarith
 rcases isCompact_Icc.exists_bound_of_continuousOn
     (hφ.mul (contDiff_deriv_infty pc.curve_smooth).continuous).continuousOn with ⟨M, hM⟩
 set C : ℝ := max M 0 / (δ / 2) ^ 2
 have hderiv_int : HasDerivAt (fun z : ℂ => ∫ t in (0 : ℝ)..1, φ t * deriv pc.curve t / (pc.curve t - z))
     (∫ t in (0 : ℝ)..1, φ t * deriv pc.curve t / (pc.curve t - z₀) ^ 2) z₀ := by
   have hs : closedBall z₀ (δ / 2) ∈ 𝓝 z₀ := Metric.closedBall_mem_nhds z₀ (half_pos hδ)
   have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable
       (fun t : ℝ => φ t * deriv pc.curve t / (pc.curve t - z))
       (volume.restrict (uIoc (0 : ℝ) 1)) := by
     filter_upwards [hs] with z hz
     exact ((hφ.mul (contDiff_deriv_infty pc.curve_smooth).continuous).div
       (pc.curve_smooth.continuous.sub continuous_const) fun t =>
         norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hdist_ge z hz t))).aestronglyMeasurable
   have hF_int : IntervalIntegrable (fun t : ℝ => φ t * deriv pc.curve t / (pc.curve t - z₀)) volume 0 1 :=
     ((hφ.mul (contDiff_deriv_infty pc.curve_smooth).continuous).div
       (pc.curve_smooth.continuous.sub continuous_const) fun t =>
         norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ)
           (hdist_ge z₀ (Metric.mem_closedBall_self (half_pos hδ).le) t))).intervalIntegrable 0 1
   have hF'_meas : AEStronglyMeasurable
       (fun t : ℝ => φ t * deriv pc.curve t / (pc.curve t - z₀) ^ 2)
       (volume.restrict (uIoc (0 : ℝ) 1)) :=
     ((hφ.mul (contDiff_deriv_infty pc.curve_smooth).continuous).div
       ((pc.curve_smooth.continuous.sub continuous_const).pow 2) fun t =>
         pow_ne_zero 2 (norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ)
           (hdist_ge z₀ (Metric.mem_closedBall_self (half_pos hδ).le) t)))).aestronglyMeasurable
   have hbound : ∀ᵐ t ∂volume.restrict (uIoc (0 : ℝ) 1), ∀ z ∈ closedBall z₀ (δ / 2),
       ‖φ t * deriv pc.curve t / (pc.curve t - z) ^ 2‖ ≤ C := by
     refine (ae_restrict_mem measurableSet_uIoc).mono fun t ht z hz => ?_
     rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
     rw [norm_div, norm_pow]
     have hnum : ‖φ t * deriv pc.curve t‖ ≤ max M 0 :=
       le_trans (hM t ⟨ht.1.le, ht.2⟩) (le_max_left _ _)
     have hden : (δ / 2) ^ 2 ≤ ‖pc.curve t - z‖ ^ 2 := by
       nlinarith [hdist_ge z hz t, half_pos hδ]
     exact div_le_div₀ (le_max_right _ _) hnum (sq_pos_of_pos (half_pos hδ)) hden
   have hdiff : ∀ᵐ t ∂volume.restrict (uIoc (0 : ℝ) 1), ∀ z ∈ closedBall z₀ (δ / 2),
       HasDerivAt (fun w : ℂ => φ t * deriv pc.curve t / (pc.curve t - w))
         (φ t * deriv pc.curve t / (pc.curve t - z) ^ 2) z := by
     refine Eventually.of_forall fun t z hz => ?_
     have hne : pc.curve t - z ≠ 0 :=
       norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hdist_ge z hz t))
     have hd1 : HasDerivAt (fun w : ℂ => pc.curve t - w) (-1) z :=
       ((hasDerivAt_const z (pc.curve t)).sub (hasDerivAt_id z)).congr_deriv (by ring)
     have hd2 := (hasDerivAt_const z (φ t * deriv pc.curve t)).div hd1 hne
     exact hd2.congr_deriv (by ring)
   have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (0 : ℝ) 1))
     (F := fun z t => φ t * deriv pc.curve t / (pc.curve t - z))
     (F' := fun z t => φ t * deriv pc.curve t / (pc.curve t - z) ^ 2)
     (bound := fun _ => C)
     hs (hF_meas.mono fun z hz => by rwa [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hz)
     hF_int.1
     (by rwa [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hF'_meas)
     (by rwa [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hbound)
     (integrableOn_const (hs := measure_Ioc_lt_top.ne))
     (by rwa [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hdiff)).2
   have heq_int : (fun z : ℂ => ∫ t in (0 : ℝ)..1, φ t * deriv pc.curve t / (pc.curve t - z)) =
       (fun z : ℂ => ∫ t in Ioc (0 : ℝ) 1, φ t * deriv pc.curve t / (pc.curve t - z)) :=
     funext fun z => intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)
   rw [heq_int, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
   exact h1
 exact hderiv_int.const_mul _
lemma deriv_cauchy_eq_cauchy_deriv (pc : PolarCurve) {φ : ℝ → ℂ}
   (hφ : ContDiff ℝ 1 φ) (hφ_per : Periodic φ 1)
   {z : ℂ} (hz : z ∉ range pc.curve) :
   deriv (pc.cauchy φ) z = pc.cauchy (fun t => deriv φ t / deriv pc.curve t) z := by
 rw [(pc.hasDerivAt_cauchy hφ.continuous hz).deriv]
 unfold cauchy
 congr 1
 have hne : ∀ t : ℝ, pc.curve t - z ≠ 0 := fun t h => hz ⟨t, sub_eq_zero.mp h⟩
 have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
     HasDerivAt (fun s => φ s / (pc.curve s - z))
       (deriv φ t / (pc.curve t - z) - φ t * deriv pc.curve t / (pc.curve t - z) ^ 2) t := by
   intro t _
   have h1 := (hφ.differentiable one_ne_zero t).hasDerivAt
   have h2 := ((pc.curve_smooth.differentiable (by simp) t).hasDerivAt).sub_const z
   have h3 := h1.div h2 (hne t)
   exact h3.congr_deriv (by field_simp [hne t])
 have hcont_φ' : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
 have hcont_γ' : Continuous (deriv pc.curve) := (contDiff_deriv_infty pc.curve_smooth).continuous
 have hint1 : IntervalIntegrable (fun t => deriv φ t / (pc.curve t - z)) volume 0 1 :=
   (hcont_φ'.div (pc.curve_smooth.continuous.sub continuous_const) hne).intervalIntegrable 0 1
 have hint2 : IntervalIntegrable (fun t => φ t * deriv pc.curve t / (pc.curve t - z) ^ 2) volume 0 1 :=
   ((hφ.continuous.mul hcont_γ').div ((pc.curve_smooth.continuous.sub continuous_const).pow 2)
     fun t => pow_ne_zero 2 (hne t)).intervalIntegrable 0 1
 have hftc := integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
 have hper : φ 1 / (pc.curve 1 - z) - φ 0 / (pc.curve 0 - z) = 0 := by
   have hφ1 : φ 1 = φ 0 := by simpa using hφ_per 0
   have hγ1 : pc.curve 1 = pc.curve 0 := by simpa using pc.curve_periodic 0
   rw [hφ1, hγ1, sub_self]
 rw [hper, intervalIntegral.integral_sub hint1 hint2] at hftc
 have heq : ∫ t in (0 : ℝ)..1, φ t * deriv pc.curve t / (pc.curve t - z) ^ 2 =
     ∫ t in (0 : ℝ)..1, deriv φ t / (pc.curve t - z) :=
   (sub_eq_zero.mp hftc).symm
 rw [heq]
 refine intervalIntegral.integral_congr fun t _ => ?_
 rw [div_mul_cancel₀ _ (pc.deriv_curve_ne_zero t)]
lemma winding_homotopy_invariant {H : ℝ → ℝ → ℂ} {z : ℂ}
   (hH_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => H p.1 p.2))
   (hH_per : ∀ lam, Periodic (H lam) 1)
   (hH_ne : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, H lam t ≠ z) :
   (∫ t in (0 : ℝ)..1, deriv (H 1) t / (H 1 t - z)) =
   (∫ t in (0 : ℝ)..1, deriv (H 0) t / (H 0 t - z)) := by
 let Ht : ℝ → ℝ → ℂ := fun lam t => deriv (H lam) t
 let Hlam : ℝ → ℝ → ℂ := fun lam t => deriv (fun s => H s t) lam
 have hHt_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Ht p.1 p.2) := by
   have h1 : ContDiff ℝ (⊤ : ℕ∞)
       (fun p : ℝ × ℝ => (fderiv ℝ (fun q : ℝ × ℝ => H q.1 q.2) p) ((0 : ℝ), (1 : ℝ))) :=
     (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hH_sm.fderiv_right (by simp))
   convert h1 using 1
   ext ⟨lam, t⟩
   have hdiff := (hH_sm.differentiable (by simp) (lam, t)).hasFDerivAt
   have hline : HasDerivAt (fun x : ℝ => (lam, x)) ((0 : ℝ), (1 : ℝ)) t :=
     (hasDerivAt_const t lam).prodMk (hasDerivAt_id t)
   exact (hdiff.comp_hasDerivAt t hline).deriv
 have hHlam_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Hlam p.1 p.2) := by
   have h1 : ContDiff ℝ (⊤ : ℕ∞)
       (fun p : ℝ × ℝ => (fderiv ℝ (fun q : ℝ × ℝ => H q.1 q.2) p) ((1 : ℝ), (0 : ℝ))) :=
     (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hH_sm.fderiv_right (by simp))
   convert h1 using 1
   ext ⟨lam, t⟩
   have hdiff := (hH_sm.differentiable (by simp) (lam, t)).hasFDerivAt
   have hline : HasDerivAt (fun x : ℝ => (x, t)) ((1 : ℝ), (0 : ℝ)) lam :=
     (hasDerivAt_id lam).prodMk (hasDerivAt_const lam t)
   exact (hdiff.comp_hasDerivAt lam hline).deriv
 have hclairaut : ∀ lam t, deriv (fun s => Ht s t) lam = deriv (fun x => Hlam lam x) t := by
   intro lam t
   have hsym := ((hH_sm.contDiffAt (x := (lam, t))).of_le
     (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp)
   have h1 : deriv (fun s => Ht s t) lam =
       (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => H q.1 q.2)) (lam, t) ((1 : ℝ), (0 : ℝ))) ((0 : ℝ), (1 : ℝ)) := by
     have hHt_eq : (fun s => Ht s t) = fun s => (fderiv ℝ (fun q : ℝ × ℝ => H q.1 q.2) (s, t)) ((0 : ℝ), (1 : ℝ)) := by
       ext s
       have hd := (hH_sm.differentiable (by simp) (s, t)).hasFDerivAt
       exact (hd.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv
     rw [hHt_eq]
     have hfd := ((hH_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) (lam, t)).hasFDerivAt
     have hline : HasDerivAt (fun s : ℝ => (s, t)) ((1 : ℝ), (0 : ℝ)) lam :=
       (hasDerivAt_id lam).prodMk (hasDerivAt_const lam t)
     have hc := (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt lam
       (hfd.comp_hasDerivAt lam hline)
     exact hc.deriv
   have h2 : deriv (fun x => Hlam lam x) t =
       (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => H q.1 q.2)) (lam, t) ((0 : ℝ), (1 : ℝ))) ((1 : ℝ), (0 : ℝ)) := by
     have hHl_eq : (fun x => Hlam lam x) = fun x => (fderiv ℝ (fun q : ℝ × ℝ => H q.1 q.2) (lam, x)) ((1 : ℝ), (0 : ℝ)) := by
       ext x
       have hd := (hH_sm.differentiable (by simp) (lam, x)).hasFDerivAt
       exact (hd.comp_hasDerivAt lam ((hasDerivAt_id lam).prodMk (hasDerivAt_const lam x))).deriv
     rw [hHl_eq]
     have hfd := ((hH_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) (lam, t)).hasFDerivAt
     have hline : HasDerivAt (fun x : ℝ => (lam, x)) ((0 : ℝ), (1 : ℝ)) t :=
       (hasDerivAt_const t lam).prodMk (hasDerivAt_id t)
     have hc := (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t
       (hfd.comp_hasDerivAt t hline)
     exact hc.deriv
   rw [h1, h2]
   exact hsym.eq ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
 have hne_open : ∃ ε : ℝ, 0 < ε ∧ ∀ lam ∈ Icc (-ε) (1 + ε), ∀ t ∈ Icc (0 : ℝ) 1, H lam t ≠ z := by
   have hclosed : IsClosed {p : ℝ × ℝ | H p.1 p.2 = z} :=
     isClosed_eq hH_sm.continuous continuous_const
   have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
   have hdisj : Disjoint (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) {p : ℝ × ℝ | H p.1 p.2 = z} := by
     rw [disjoint_left]; rintro ⟨lam, t⟩ ⟨hlam, _⟩ heq; exact hH_ne lam hlam t heq
   have hpos : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∃ r > 0,
       ∀ q ∈ ball p r, H q.1 q.2 ≠ z := by
     intro p hp
     have hmem : p ∈ {q : ℝ × ℝ | H q.1 q.2 = z}ᶜ := disjoint_left.mp hdisj hp
     exact Metric.isOpen_iff.mp hclosed.isOpen_compl p hmem
   have hcont_n : ContinuousOn (fun p : ℝ × ℝ => ‖H p.1 p.2 - z‖) (Icc 0 1 ×ˢ Icc 0 1) :=
     (hH_sm.continuous.sub continuous_const).norm.continuousOn
   rcases hcomp.exists_isMinOn ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩ hcont_n with
     ⟨p₀, hp₀, hmin⟩
   have hm_pos : 0 < ‖H p₀.1 p₀.2 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hH_ne p₀.1 hp₀.1 p₀.2))
   have hunif : UniformContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
       (Icc (-1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) :=
     (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH_sm.continuous.continuousOn
   rw [Metric.uniformContinuousOn_iff] at hunif
   rcases hunif (‖H p₀.1 p₀.2 - z‖ / 2) (half_pos hm_pos) with ⟨δ, hδ, hδp⟩
   refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) zero_lt_one, fun lam hlam t ht => ?_⟩
   set lam' : ℝ := max 0 (min 1 lam)
   have hlam'_mem : lam' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
   have hdist : dist (lam, t) (lam', t) < δ := by
     rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
     have h1 : |lam - lam'| ≤ min (δ / 2) 1 := by
       simp only [lam']
       rcases le_total lam 0 with hle0 | hge0
       · have hmin1 : min 1 lam = lam := min_eq_right (by linarith)
         rw [hmin1, max_eq_left hle0, sub_zero, abs_of_nonpos hle0]; linarith [hlam.1]
       · rcases le_total lam 1 with hle1 | hge1
         · have : max 0 (min 1 lam) = lam := by rw [min_eq_right hle1, max_eq_right hge0]
           rw [this, sub_self, abs_zero]; exact le_min (half_pos hδ).le zero_le_one
         · have : max 0 (min 1 lam) = 1 := by rw [min_eq_left hge1, max_eq_right zero_le_one]
           rw [this, abs_of_nonneg (by linarith)]; linarith [hlam.2]
     exact lt_of_le_of_lt h1 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
   have hlam_big : (lam, t) ∈ Icc (-1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 :=
     ⟨⟨by linarith [hlam.1, min_le_right (δ / 2) 1], by linarith [hlam.2, min_le_right (δ / 2) 1]⟩, ht⟩
   have hlam'_big : (lam', t) ∈ Icc (-1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 :=
     ⟨⟨by linarith [hlam'_mem.1], by linarith [hlam'_mem.2]⟩, ht⟩
   have hclose := hδp (lam, t) hlam_big (lam', t) hlam'_big hdist
   have hfar : ‖H p₀.1 p₀.2 - z‖ ≤ ‖H lam' t - z‖ :=
     hmin (show (lam', t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from ⟨hlam'_mem, ht⟩)
   intro heq
   rw [heq, dist_eq_norm] at hclose
   have : ‖H lam' t - z‖ = ‖z - H lam' t‖ := norm_sub_rev _ _
   linarith
 rcases hne_open with ⟨ε, hε, hne_ext⟩
 let W : ℝ → ℂ := fun lam => ∫ t in (0 : ℝ)..1, Ht lam t / (H lam t - z)
 have hW_deriv : ∀ lam ∈ Icc (0 : ℝ) 1, HasDerivAt W 0 lam := by
   intro lam₀ hlam₀
   let Q : ℝ → ℝ → ℂ := fun lam t => (deriv (fun s => Ht s t) lam * (H lam t - z) -
       Ht lam t * Hlam lam t) / (H lam t - z) ^ 2
   have hQ_eq : ∀ lam ∈ Icc (-ε) (1 + ε), ∀ t ∈ Icc (0 : ℝ) 1,
       HasDerivAt (fun x => Hlam lam x / (H lam x - z)) (Q lam t) t := by
     intro lam hlam t ht
     have hd1 := ((hHlam_sm.comp ((contDiff_const (c := lam)).prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt
     have hd2 := (((hH_sm.comp ((contDiff_const (c := lam)).prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt).sub_const z
     have hd3 := hd1.div hd2 (sub_ne_zero.mpr (hne_ext lam hlam t ht))
     refine hd3.congr_deriv ?_
     dsimp only [comp_def, id_eq]
     simp only [Q, Ht, hclairaut lam t]; ring
   have hQ_cont : ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2) (Icc (-ε) (1 + ε) ×ˢ Icc (0 : ℝ) 1) := by
     have hHtlam_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv (fun s => Ht s p.2) p.1) := by
       have h1 : ContDiff ℝ (⊤ : ℕ∞)
           (fun p : ℝ × ℝ => (fderiv ℝ (fun q : ℝ × ℝ => Ht q.1 q.2) p) ((1 : ℝ), (0 : ℝ))) :=
         (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hHt_sm.fderiv_right (by simp))
       convert h1 using 1
       ext ⟨lam, t⟩
       have hd := (hHt_sm.differentiable (by simp) (lam, t)).hasFDerivAt
       exact (hd.comp_hasDerivAt lam ((hasDerivAt_id lam).prodMk (hasDerivAt_const lam t))).deriv
     exact ((hHtlam_sm.continuous.mul (hH_sm.continuous.sub continuous_const)).sub
       (hHt_sm.continuous.mul hHlam_sm.continuous)).continuousOn.div
       (((hH_sm.continuous.sub continuous_const).pow 2).continuousOn)
       (fun p hp => pow_ne_zero 2 (sub_ne_zero.mpr (hne_ext p.1 hp.1 p.2 hp.2)))
   rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hQ_cont with ⟨M, hM⟩
   have hs : Icc (-ε) (1 + ε) ∈ 𝓝 lam₀ := Icc_mem_nhds (by linarith [hlam₀.1]) (by linarith [hlam₀.2])
   have hdiff_W : HasDerivAt W (∫ t in (0 : ℝ)..1, Q lam₀ t) lam₀ := by
     have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (0 : ℝ) 1))
       (F := fun lam t => Ht lam t / (H lam t - z)) (F' := Q) (bound := fun _ => M) hs
       (by
         filter_upwards [hs] with lam hlam
         have hcq : ContinuousOn (fun t => Ht lam t / (H lam t - z)) (Icc 0 1) :=
           (hHt_sm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.div
             ((hH_sm.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const).continuousOn
             (fun t ht => sub_ne_zero.mpr (hne_ext lam hlam t ht))
         exact (hcq.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
       (by
         have hcq : ContinuousOn (fun t => Ht lam₀ t / (H lam₀ t - z)) (Icc 0 1) :=
           (hHt_sm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.div
             ((hH_sm.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const).continuousOn
             (fun t ht => sub_ne_zero.mpr (hne_ext lam₀ ⟨by linarith [hlam₀.1], by linarith [hlam₀.2]⟩ t ht))
         exact (hcq.mono (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])).intervalIntegrable.1)
       (by
         have hcq : ContinuousOn (fun t => Q lam₀ t) (Icc 0 1) := fun t ht =>
           ContinuousWithinAt.comp (f := fun x : ℝ => (lam₀, x)) (g := fun p : ℝ × ℝ => Q p.1 p.2)
             (hQ_cont (lam₀, t) ⟨⟨by linarith [hlam₀.1], by linarith [hlam₀.2]⟩, ht⟩)
             (continuous_const.prodMk continuous_id).continuousAt.continuousWithinAt
             (fun x hx => ⟨⟨by linarith [hlam₀.1], by linarith [hlam₀.2]⟩, hx⟩)
         exact (hcq.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
       (by
         refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht lam hlam => ?_
         exact hM (lam, t) ⟨hlam, ⟨ht.1.le, ht.2⟩⟩)
       (integrableOn_const (hs := measure_Ioc_lt_top.ne))
       (by
         refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht lam hlam => ?_
         have hd1 : HasDerivAt (fun s => Ht s t) (deriv (fun s => Ht s t) lam) lam :=
           ((hHt_sm.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) lam).hasDerivAt
         have hd2 : HasDerivAt (fun s => H s t - z) (Hlam lam t) lam :=
           (((hH_sm.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) lam).hasDerivAt).sub_const z
         exact (hd1.div hd2 (sub_ne_zero.mpr (hne_ext lam hlam t ⟨ht.1.le, ht.2⟩))).congr_deriv rfl)).2
     have heq_W : W = fun lam => ∫ t in Ioc (0 : ℝ) 1, Ht lam t / (H lam t - z) :=
       funext fun lam => intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)
     rw [heq_W, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
     exact h1
   have hint_Q0 : ∫ t in (0 : ℝ)..1, Q lam₀ t = 0 := by
     have hlam0_ext : lam₀ ∈ Icc (-ε) (1 + ε) := ⟨by linarith [hlam₀.1], by linarith [hlam₀.2]⟩
     have hcq : ContinuousOn (fun t => Q lam₀ t) (Icc 0 1) := fun t ht =>
       ContinuousWithinAt.comp (f := fun x : ℝ => (lam₀, x)) (g := fun p : ℝ × ℝ => Q p.1 p.2)
         (hQ_cont (lam₀, t) ⟨hlam0_ext, ht⟩)
         (continuous_const.prodMk continuous_id).continuousAt.continuousWithinAt
         (fun x hx => ⟨hlam0_ext, hx⟩)
     have hftc := integral_eq_sub_of_hasDerivAt
       (fun t ht => hQ_eq lam₀ hlam0_ext t (by rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht))
       ((hcq.mono (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])).intervalIntegrable)
     have hper1 : H lam₀ 1 = H lam₀ 0 := by simpa using hH_per lam₀ 0
     have hper2 : Hlam lam₀ 1 = Hlam lam₀ 0 := by
       have : (fun s => H s 1) = (fun s => H s 0) := funext fun s => by simpa using hH_per s 0
       simp only [Hlam, this]
     rw [hftc, hper1, hper2, sub_self]
   rwa [hint_Q0] at hdiff_W
 have hW_cont : ContinuousOn W (Icc 0 1) :=
   fun lam hlam => (hW_deriv lam hlam).continuousAt.continuousWithinAt
 have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one : (0 : ℝ) ≤ 1)
   hW_cont (fun lam hlam => hW_deriv lam ⟨hlam.1.le, hlam.2.le⟩) intervalIntegrable_const
 simp only [intervalIntegral.integral_zero] at hftc
 exact sub_eq_zero.mp hftc.symm
lemma cauchy_one_outside (pc : PolarCurve) {z : ℂ} (hz : z ∈ pc.outside) :
   pc.cauchy (fun _ => 1) z = 0 := by
 unfold cauchy
 have hhom := winding_homotopy_invariant (H := fun lam t => (lam : ℂ) * pc.curve t) (z := z)
   ((ofRealCLM.contDiff.comp contDiff_fst).mul (pc.curve_smooth.comp contDiff_snd))
   (fun lam t => by simp [pc.curve_periodic t])
   (fun lam hlam t h => by
     have hne0 : z ≠ 0 := hz.1
     by_cases hlam0 : lam = 0
     · subst hlam0; simp at h; exact hne0 h.symm
     · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam.1 (Ne.symm hlam0)
       have hnorm : ‖z‖ = lam * pc.rad t := by
         rw [← h, norm_mul, norm_real, norm_of_nonneg hlam_pos.le, pc.norm_curve]
       have harg : arg z = arg (pc.curve t) := by
         rw [← h, Complex.arg_real_mul _ hlam_pos]
       have hrad_eq : pc.rad (arg z / (2 * π)) = pc.rad t := by
         rw [harg]
         have hmem := (pc.mem_range_curve_iff (pc.curve t)).mp ⟨t, rfl⟩
         rw [pc.norm_curve] at hmem
         exact hmem.2.symm
       have hle : lam * pc.rad t ≤ pc.rad t := by nlinarith [pc.rad_pos t, hlam.2]
       linarith [hz.2, hnorm, hrad_eq])
 have h1 : (∫ t in (0 : ℝ)..1, 1 * deriv pc.curve t / (pc.curve t - z)) =
     ∫ t in (0 : ℝ)..1, deriv (fun t => ((1 : ℝ) : ℂ) * pc.curve t) t / (((1 : ℝ) : ℂ) * pc.curve t - z) := by
   simp
 have h0 : (∫ t in (0 : ℝ)..1, deriv (fun t => ((0 : ℝ) : ℂ) * pc.curve t) t / (((0 : ℝ) : ℂ) * pc.curve t - z)) = 0 := by
   simp
 rw [h1, hhom, h0, mul_zero]
lemma cauchy_one_inside (pc : PolarCurve) {z : ℂ} (hz : z ∈ pc.inside) :
   pc.cauchy (fun _ => 1) z = 1 := by
 rcases isCompact_Icc.exists_bound_of_continuousOn pc.rad_smooth.continuous.continuousOn with ⟨M, hM⟩
 set R : ℝ := max (‖z‖ + 2) (max M 1 + 2)
 have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
 have hR_gt_z : ‖z‖ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
 have hR_gt_rad : ∀ t, pc.rad t < R := fun t => by
   have ht := pc.rad_periodic.int_mul (⌊t⌋ : ℤ) (fract t)
   have h2 : fract t + (⌊t⌋ : ℤ) * 1 = t := by unfold fract; ring
   rw [h2] at ht
   have hb : |pc.rad (fract t)| ≤ M := by
     simpa [norm_eq_abs] using hM (fract t) ⟨fract_nonneg t, (fract_lt_one t).le⟩
   rw [ht]
   have := (abs_le.mp hb).2
   linarith [le_max_right (‖z‖ + 2) (max M 1 + 2), le_max_left M 1]
 let H1 : ℝ → ℝ → ℂ := fun lam t =>
   (((1 - lam) * pc.rad t + lam * R : ℝ) : ℂ) * exp (2 * π * I * t)
 have hH1 := winding_homotopy_invariant (H := H1) (z := z)
   ((ofRealCLM.contDiff.comp (((contDiff_const.sub contDiff_fst).mul
     (pc.rad_smooth.comp contDiff_snd)).add (contDiff_fst.mul contDiff_const))).mul
     (contDiff_exp.comp (contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_snd))))
   (fun lam t => by
     simp only [H1, pc.rad_periodic t]
     congr 1; push_cast
     rw [show 2 * π * I * (t + 1) = 2 * π * I * t + 2 * π * I by ring,
       exp_add, exp_two_pi_mul_I, mul_one])
   (fun lam hlam t h => by
     have hr_pos : 0 < (1 - lam) * pc.rad t + lam * R := by
       have hp := pc.rad_pos t
       have hgt := hR_gt_rad t
       nlinarith [hlam.1, hlam.2]
     have hnorm : ‖z‖ = (1 - lam) * pc.rad t + lam * R := by
       rw [← h]; simp only [H1, norm_mul, norm_real, norm_of_nonneg hr_pos.le]
       have : ‖exp (2 * π * I * t)‖ = 1 := by
         have hre : (2 * π * I * (t : ℂ)).re = 0 := by simp
         rw [norm_exp, hre, Real.exp_zero]
       rw [this, mul_one]
     rcases hz with rfl | hlt
     · rw [norm_zero] at hnorm; linarith
     · have harg : arg z = arg (pc.curve t) := by
         have h1 : z = (((1 - lam) * pc.rad t + lam * R : ℝ) : ℂ) * exp (2 * π * I * t) :=
           h.symm
         have h2 : pc.curve t = (pc.rad t : ℂ) * exp (2 * π * I * t) := rfl
         rw [h1, h2, Complex.arg_real_mul _ hr_pos, Complex.arg_real_mul _ (pc.rad_pos t)]
       have hrad_eq : pc.rad (arg z / (2 * π)) = pc.rad t := by
         rw [harg]
         have hmem := (pc.mem_range_curve_iff (pc.curve t)).mp ⟨t, rfl⟩
         rw [pc.norm_curve] at hmem; exact hmem.2.symm
       have hge : pc.rad t ≤ (1 - lam) * pc.rad t + lam * R := by
         nlinarith [hR_gt_rad t, hlam.1, hlam.2]
       linarith [hlt, hnorm, hrad_eq])
 let H2 : ℝ → ℝ → ℂ := fun lam t => (R : ℂ) * exp (2 * π * I * t) - ((1 - lam : ℝ) : ℂ) * z
 have hH2 := winding_homotopy_invariant (H := H2) (z := 0)
   ((contDiff_const.mul (contDiff_exp.comp
     (contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_snd)))).sub
     ((ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul contDiff_const))
   (fun lam t => by
     simp only [H2]
     congr 2; push_cast
     rw [show 2 * π * I * (t + 1) = 2 * π * I * t + 2 * π * I by ring,
       exp_add, exp_two_pi_mul_I, mul_one])
   (fun lam hlam t h => by
     have heq : (R : ℂ) * exp (2 * π * I * t) = ((1 - lam : ℝ) : ℂ) * z :=
       sub_eq_zero.mp h
     have hn := congrArg norm heq
     have hre : (2 * π * I * (t : ℂ)).re = 0 := by simp
     simp only [norm_mul, norm_real, norm_of_nonneg hR_pos.le,
       norm_of_nonneg (by linarith [hlam.2] : 0 ≤ 1 - lam), norm_exp, hre,
       Real.exp_zero, mul_one] at hn
     nlinarith [hR_gt_z, norm_nonneg z, hlam.1, hlam.2])
 have hH1_0 : H1 0 = pc.curve := funext fun t => by simp [H1, curve]
 have hH1_1 : H1 1 = fun t : ℝ => (R : ℂ) * exp (2 * π * I * t) :=
   funext fun t => by simp [H1]
 have hH2_0 : (fun t => deriv (H2 0) t / (H2 0 t - 0)) =
     fun t => deriv (H1 1) t / (H1 1 t - z) := by
   ext t
   have hd : deriv (H2 0) t = deriv (H1 1) t := by
     have : H2 0 = fun s => H1 1 s - z := funext fun s => by simp [H2, H1]
     rw [this, deriv_sub_const]
   rw [hd]; simp [H2, H1]
 have hH2_1 : (∫ t in (0 : ℝ)..1, deriv (H2 1) t / (H2 1 t - 0)) = 2 * π * I := by
   have hfun : ∀ t, deriv (H2 1) t / (H2 1 t - 0) = 2 * π * I := fun t => by
     have heq : H2 1 = γOut R := funext fun s => by simp [H2, γOut]
     rw [heq, deriv_γOut, sub_zero]
     have hne : γOut R t ≠ 0 := by
       intro h0; have := norm_γOut hR_pos.le t; rw [h0, norm_zero] at this; linarith
     exact mul_div_cancel_right₀ _ hne
   simp_rw [hfun]; simp
 unfold cauchy
 have hint : ∫ t in (0 : ℝ)..1, 1 * deriv pc.curve t / (pc.curve t - z) = 2 * π * I := by
   simp only [one_mul, ← hH1_0, ← hH1, ← hH2_0, ← hH2, hH2_1]
 rw [hint]
 have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
 field_simp [hpi]
lemma periodic_lipschitz_sin {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hφ_per : Periodic φ 1) :
   ∃ L : ℝ, 0 ≤ L ∧ ∀ t s : ℝ, ‖φ t - φ s‖ ≤ L * |Real.sin (π * (t - s))| := by
 have hcont_d : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
 rcases isCompact_Icc.exists_bound_of_continuousOn hcont_d.continuousOn with ⟨M0, hM0⟩
 set M : ℝ := max M0 0
 have hM_all : ∀ x : ℝ, ‖deriv φ x‖ ≤ M := fun x => by
   have hp := (periodic_deriv hφ_per).int_mul (⌊x⌋ : ℤ) (fract x)
   have hadd : fract x + (⌊x⌋ : ℤ) * 1 = x := by unfold fract; ring
   rw [hadd] at hp
   rw [hp]
   exact le_trans (hM0 (fract x) ⟨fract_nonneg x, (fract_lt_one x).le⟩) (le_max_left _ _)
 refine ⟨M / 2, by positivity, fun t s => ?_⟩
 set k : ℤ := ⌊t - s + 1 / 2⌋
 set u : ℝ := (t - s) - k
 have hu_abs : |u| ≤ 1 / 2 := by
   have h1 : (k : ℝ) ≤ t - s + 1 / 2 := Int.floor_le _
   have h2 : t - s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
   rw [abs_le]
   exact ⟨by simp only [u]; linarith, by simp only [u]; linarith⟩
 have hφt : φ t = φ (s + u) := by
   have hp := hφ_per.int_mul k (s + u)
   have hadd : s + u + (k : ℤ) * 1 = t := by simp only [u]; ring
   rwa [hadd] at hp
 have hdiff : ‖φ (s + u) - φ s‖ ≤ M * |u| := by
   have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
     (f := φ) (f' := deriv φ) (C := M)
     (fun x _ => (hφ.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt)
     (fun x _ => hM_all x) convex_univ (Set.mem_univ s) (Set.mem_univ (s + u))
   simpa [add_sub_cancel_left] using hlip
 have hsin_eq : |Real.sin (π * (t - s))| = Real.sin (π * |u|) := by
   have hshift : π * (t - s) = π * u + k * π := by simp only [u]; ring
   rw [hshift, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
   rcases le_total 0 u with hu0 | hu0
   · rw [abs_of_nonneg hu0, abs_of_nonneg]
     exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hu0)
       (by nlinarith [pi_pos, (abs_le.mp hu_abs).2])
   · rw [abs_of_nonpos hu0, show π * (-u) = -(π * u) by ring, Real.sin_neg]
     have hpos : 0 ≤ Real.sin (π * (-u)) :=
       Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (by linarith))
         (by nlinarith [pi_pos, (abs_le.mp hu_abs).1])
     rw [show π * (-u) = -(π * u) by ring, Real.sin_neg] at hpos
     rw [abs_of_nonpos (by linarith)]
 have hsin_ge : 2 * |u| ≤ Real.sin (π * |u|) := by
   have h := Real.mul_le_sin (mul_nonneg pi_pos.le (abs_nonneg u))
     (by nlinarith [pi_pos, hu_abs])
   have hsimp : 2 / π * (π * |u|) = 2 * |u| := by field_simp [pi_ne_zero]
   linarith
 rw [hφt, hsin_eq]
 have hM0' : 0 ≤ M := le_max_right _ _
 nlinarith
noncomputable def cauchyBdy (pc : PolarCurve) (φ : ℝ → ℂ) (s : ℝ) : ℂ :=
 (1 / (2 * π * I)) *
   ∫ t in (0 : ℝ)..1,
     if pc.curve t = pc.curve s then deriv φ s
     else (φ t - φ s) * deriv pc.curve t / (pc.curve t - pc.curve s)
lemma tendsto_cauchy_outside (pc : PolarCurve) {φ : ℝ → ℂ}
   (hφ : ContDiff ℝ 1 φ) (hφ_per : Periodic φ 1) (s₀ : ℝ) :
   Tendsto (pc.cauchy φ) (𝓝[pc.outside] (pc.curve s₀)) (𝓝 (pc.cauchyBdy φ s₀)) := by
 rcases periodic_lipschitz_sin hφ hφ_per with ⟨L, hL, hLip⟩
 rcases isCompact_Icc.exists_bound_of_continuousOn
     (contDiff_deriv_infty pc.curve_smooth).continuous.continuousOn with ⟨D0, hD0⟩
 set D : ℝ := max D0 0
 have hD_all : ∀ t : ℝ, ‖deriv pc.curve t‖ ≤ D := fun t => by
   have hp := (periodic_deriv pc.curve_periodic).int_mul (⌊t⌋ : ℤ) (fract t)
   have hadd : fract t + (⌊t⌋ : ℤ) * 1 = t := by unfold fract; ring
   rw [hadd] at hp; rw [hp]
   exact le_trans (hD0 (fract t) ⟨fract_nonneg t, (fract_lt_one t).le⟩) (le_max_left _ _)
 let sOf : ℂ → ℝ := fun z => arg z / (2 * π)
 have hφ_lim : Tendsto (fun z => φ (sOf z)) (𝓝 (pc.curve s₀)) (𝓝 (φ s₀)) := by
   rw [Metric.tendsto_nhds]
   intro ε hε
   have hunit_lim : Tendsto (fun z : ℂ => z / (‖z‖ : ℂ)) (𝓝 (pc.curve s₀))
       (𝓝 (pc.curve s₀ / (‖pc.curve s₀‖ : ℂ))) :=
     (continuousAt_id).div (ofRealCLM.continuous.continuousAt.comp continuous_norm.continuousAt)
       (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (pc.curve_ne_zero s₀)))
   have hball_ne : ∀ᶠ z in 𝓝 (pc.curve s₀), z ≠ 0 :=
     isOpen_ne.mem_nhds (pc.curve_ne_zero s₀)
   have hε' : 0 < ε / (L + 1) := div_pos hε (by linarith)
   have hclose : ∀ᶠ z in 𝓝 (pc.curve s₀),
       ‖z / (‖z‖ : ℂ) - pc.curve s₀ / (‖pc.curve s₀‖ : ℂ)‖ < 2 * (ε / (L + 1)) := by
     have := (Metric.tendsto_nhds.mp hunit_lim) (2 * (ε / (L + 1))) (by positivity)
     exact this.mono fun z hz => by rwa [dist_eq_norm] at hz
   filter_upwards [hball_ne, hclose] with z hz hcl
   have hz_unit : z / (‖z‖ : ℂ) = (1 : ℂ) * exp (((2 * π * sOf z : ℝ) : ℂ) * I) := by
     have hs : 2 * π * sOf z = arg z := by simp only [sOf]; field_simp [pi_ne_zero]
     rw [hs, one_mul]
     have hn := norm_mul_exp_arg_mul_I z
     have hne : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
     rw [div_eq_iff hne, mul_comm]; exact hn.symm
   have hz0_unit : pc.curve s₀ / (‖pc.curve s₀‖ : ℂ) =
       (1 : ℂ) * exp (((2 * π * s₀ : ℝ) : ℂ) * I) := by
     rw [one_mul, pc.norm_curve s₀]
     unfold curve
     have hne : (pc.rad s₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pc.rad_pos s₀).ne'
     rw [mul_div_cancel_left₀ _ hne]
     congr 1; push_cast; ring
   have hsin_le : 2 * |Real.sin (π * (sOf z - s₀))| ≤
       ‖z / (‖z‖ : ℂ) - pc.curve s₀ / (‖pc.curve s₀‖ : ℂ)‖ := by
     have h1 := norm_polar_sub_ge (r₁ := 1) (r₂ := 1) zero_le_one zero_le_one
       (2 * π * sOf z) (2 * π * s₀)
     rw [mul_one, Real.sqrt_one, mul_one, show (2 * π * sOf z - 2 * π * s₀) / 2 =
       π * (sOf z - s₀) by ring] at h1
     simpa [hz_unit, hz0_unit] using h1
   rw [dist_eq_norm]
   have h1 := hLip (sOf z) s₀
   have h2 : |Real.sin (π * (sOf z - s₀))| < ε / (L + 1) := by linarith
   calc ‖φ (sOf z) - φ s₀‖ ≤ L * |Real.sin (π * (sOf z - s₀))| := h1
     _ ≤ (L + 1) * |Real.sin (π * (sOf z - s₀))| := by
       nlinarith [abs_nonneg (Real.sin (π * (sOf z - s₀)))]
     _ < (L + 1) * (ε / (L + 1)) := by nlinarith
     _ = ε := by field_simp [show (L + 1 : ℝ) ≠ 0 by linarith]
 have hcauchy_eq : ∀ z ∈ pc.outside,
     pc.cauchy φ z = (1 / (2 * π * I)) *
       ∫ t in Ioc (0 : ℝ) 1, (φ t - φ (sOf z)) * deriv pc.curve t / (pc.curve t - z) := by
   intro z hz
   have h1 := pc.cauchy_one_outside hz
   unfold cauchy at h1 ⊢
   have hpi : (1 / (2 * π * I) : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
   have hint0 : ∫ t in (0 : ℝ)..1, deriv pc.curve t / (pc.curve t - z) = 0 := by
     have := mul_eq_zero.mp h1
     simpa using this.resolve_left hpi
   have hne : ∀ t, pc.curve t - z ≠ 0 := fun t => sub_ne_zero.mpr (pc.curve_ne_of_mem_outside hz t)
   have hi1 : IntervalIntegrable (fun t => φ t * deriv pc.curve t / (pc.curve t - z)) volume 0 1 :=
     ((hφ.continuous.mul (contDiff_deriv_infty pc.curve_smooth).continuous).div
       (pc.curve_smooth.continuous.sub continuous_const) hne).intervalIntegrable 0 1
   have hi2 : IntervalIntegrable (fun t => φ (sOf z) * deriv pc.curve t / (pc.curve t - z)) volume 0 1 :=
     ((continuous_const.mul (contDiff_deriv_infty pc.curve_smooth).continuous).div
       (pc.curve_smooth.continuous.sub continuous_const) hne).intervalIntegrable 0 1
   have hsub_int : ∫ t in (0 : ℝ)..1, (φ t - φ (sOf z)) * deriv pc.curve t / (pc.curve t - z) =
       ∫ t in (0 : ℝ)..1, φ t * deriv pc.curve t / (pc.curve t - z) := by
     have hsplit : (fun t => (φ t - φ (sOf z)) * deriv pc.curve t / (pc.curve t - z)) =
         fun t => φ t * deriv pc.curve t / (pc.curve t - z) -
           φ (sOf z) * deriv pc.curve t / (pc.curve t - z) := by ext t; ring
     rw [hsplit, intervalIntegral.integral_sub hi1 hi2]
     have hmul : (fun t => φ (sOf z) * deriv pc.curve t / (pc.curve t - z)) =
         fun t => φ (sOf z) * (deriv pc.curve t / (pc.curve t - z)) := by ext t; ring
     rw [hmul, intervalIntegral.integral_const_mul, hint0, mul_zero, sub_zero]
   rw [← hsub_int, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
 have hnorm_ge : ∀ᶠ z in 𝓝 (pc.curve s₀), (1 / 4 : ℝ) ≤ ‖z‖ := by
   have hcont : ContinuousAt (fun z : ℂ => ‖z‖) (pc.curve s₀) := continuous_norm.continuousAt
   have hgt : (1 / 4 : ℝ) < ‖pc.curve s₀‖ := by rw [pc.norm_curve]; linarith [pc.rad_ge_half s₀]
   exact (hcont.eventually (Ioi_mem_nhds hgt)).mono fun z hz => le_of_lt hz
 let C : ℝ := Real.sqrt 2 * L * D
 have hlim_int : Tendsto
     (fun z => ∫ t in Ioc (0 : ℝ) 1, (φ t - φ (sOf z)) * deriv pc.curve t / (pc.curve t - z))
     (𝓝[pc.outside] (pc.curve s₀))
     (𝓝 (∫ t in Ioc (0 : ℝ) 1,
       if pc.curve t = pc.curve s₀ then deriv φ s₀
       else (φ t - φ s₀) * deriv pc.curve t / (pc.curve t - pc.curve s₀))) := by
   refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
     (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
   · filter_upwards [self_mem_nhdsWithin] with z hz
     have hne : ∀ t, pc.curve t - z ≠ 0 := fun t => sub_ne_zero.mpr (pc.curve_ne_of_mem_outside hz t)
     exact (((hφ.continuous.sub continuous_const).mul (contDiff_deriv_infty pc.curve_smooth).continuous).div
       (pc.curve_smooth.continuous.sub continuous_const) hne).aestronglyMeasurable
   · filter_upwards [nhdsWithin_le_nhds hnorm_ge, self_mem_nhdsWithin] with z hz_norm hz_out
     refine Eventually.of_forall fun t => ?_
     have hz0 : z ≠ 0 := hz_out.1
     have hne : pc.curve t - z ≠ 0 := sub_ne_zero.mpr (pc.curve_ne_of_mem_outside hz_out t)
     have hsin_bd : (1 / Real.sqrt 2) * |Real.sin (π * (t - sOf z))| ≤ ‖pc.curve t - z‖ := by
       have h1 := norm_polar_sub_ge (r₁ := pc.rad t) (r₂ := ‖z‖)
         (pc.rad_pos t).le (norm_nonneg z) (2 * π * t) (2 * π * sOf z)
       have hsq : 1 / (2 * Real.sqrt 2) ≤ Real.sqrt (pc.rad t * ‖z‖) := by
         have hm : (1 / (2 * Real.sqrt 2) : ℝ) ^ 2 ≤ pc.rad t * ‖z‖ := by
           have h2sq : (Real.sqrt 2) ^ 2 = 2 := sq_sqrt (by norm_num)
           have h18 : (1 / (2 * Real.sqrt 2) : ℝ) ^ 2 = 1 / 8 := by
             rw [div_pow, one_pow, mul_pow, h2sq]; norm_num
           rw [h18]; nlinarith [pc.rad_ge_half t]
         calc 1 / (2 * Real.sqrt 2) = Real.sqrt ((1 / (2 * Real.sqrt 2)) ^ 2) :=
               (Real.sqrt_sq (by positivity)).symm
           _ ≤ Real.sqrt (pc.rad t * ‖z‖) := sqrt_le_sqrt hm
       have hang : (2 * π * t - 2 * π * sOf z) / 2 = π * (t - sOf z) := by ring
       rw [hang] at h1
       have hz_polar : (‖z‖ : ℂ) * exp (((2 * π * sOf z : ℝ) : ℂ) * I) = z := by
         have hs : 2 * π * sOf z = arg z := by simp only [sOf]; field_simp [pi_ne_zero]
         rw [hs]; exact norm_mul_exp_arg_mul_I z
       have hc_polar : (pc.rad t : ℂ) * exp (((2 * π * t : ℝ) : ℂ) * I) = pc.curve t := by
         unfold curve; congr 1; congr 1; push_cast; ring
       rw [hz_polar, hc_polar] at h1
       have hmul : 1 / Real.sqrt 2 ≤ 2 * Real.sqrt (pc.rad t * ‖z‖) := by
         have hsq2 : 0 < Real.sqrt 2 := sqrt_pos.mpr (by norm_num)
         have : 2 * (1 / (2 * Real.sqrt 2)) = 1 / Real.sqrt 2 := by field_simp [hsq2.ne']
         linarith
       nlinarith [abs_nonneg (Real.sin (π * (t - sOf z)))]
     rw [norm_div, norm_mul]
     by_cases hsin0 : Real.sin (π * (t - sOf z)) = 0
     · have h0 : ‖φ t - φ (sOf z)‖ = 0 := by
         have := hLip t (sOf z); rw [hsin0, abs_zero, mul_zero] at this
         exact le_antisymm this (norm_nonneg _)
       rw [h0, zero_mul, zero_div]
       exact mul_nonneg (mul_nonneg (sqrt_nonneg 2) hL) (le_max_right _ _)
     · have hsin_pos : 0 < |Real.sin (π * (t - sOf z))| := abs_pos.mpr hsin0
       have hnum : ‖φ t - φ (sOf z)‖ * ‖deriv pc.curve t‖ ≤
           L * D * |Real.sin (π * (t - sOf z))| := by
         have h1 := hLip t (sOf z)
         have h2 := hD_all t
         have hD0' : 0 ≤ D := le_max_right _ _
         nlinarith [norm_nonneg (φ t - φ (sOf z)), norm_nonneg (deriv pc.curve t)]
       have hden_pos : 0 < (1 / Real.sqrt 2) * |Real.sin (π * (t - sOf z))| := by positivity
       calc ‖φ t - φ (sOf z)‖ * ‖deriv pc.curve t‖ / ‖pc.curve t - z‖
           ≤ (L * D * |Real.sin (π * (t - sOf z))|) /
             ((1 / Real.sqrt 2) * |Real.sin (π * (t - sOf z))|) :=
             div_le_div₀ (by positivity) hnum hden_pos hsin_bd
         _ = C := by
             have hsq2 : (Real.sqrt 2 : ℝ) ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
             simp only [C]; field_simp [hsin_pos.ne', hsq2]
   ·
     have hae_ne : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), pc.curve t ≠ pc.curve s₀ := by
       rw [ae_restrict_iff' measurableSet_Ioc]
       have hne_pt : ∀ᵐ t ∂volume, t ≠ fract s₀ ∧ t ≠ 1 := by
         have h1 : ∀ᵐ t ∂volume, t ≠ fract s₀ := by rw [ae_iff]; simp
         have h2 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
         exact h1.and h2
       refine hne_pt.mono fun t ⟨ht1, ht2⟩ hmem heq => ?_
       have hfract_eq : pc.curve (fract s₀) = pc.curve s₀ := by
         have hp := pc.curve_periodic.int_mul (⌊s₀⌋ : ℤ) (fract s₀)
         have hadd : fract s₀ + (⌊s₀⌋ : ℤ) * 1 = s₀ := by unfold fract; ring
         rw [hadd] at hp; exact hp.symm
       rw [← hfract_eq] at heq
       have hnorm : pc.rad t = pc.rad (fract s₀) := by rw [← pc.norm_curve t, ← pc.norm_curve, heq]
       have hexp : exp (2 * π * I * t) =
           exp (2 * π * I * fract s₀) := by
         unfold curve at heq; rw [hnorm] at heq
         exact mul_left_cancel₀ (ofReal_ne_zero.mpr (pc.rad_pos _).ne') heq
       rw [exp_eq_exp_iff_exists_int] at hexp
       rcases hexp with ⟨k, hk⟩
       have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
       have hdiff : (t : ℂ) - ((fract s₀ : ℝ) : ℂ) = (k : ℂ) := by
         apply mul_left_cancel₀ hpi; linear_combination hk
       have hreal : t - fract s₀ = (k : ℝ) := by
         have := congrArg Complex.re hdiff; simpa using this
       have ht_lt1 : t < 1 := lt_of_le_of_ne hmem.2 ht2
       have hk0 : k = 0 := by
         have h1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [fract_nonneg s₀])
         have h2 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [fract_lt_one s₀, hmem.1])
         omega
       subst hk0; simp at hreal; exact ht1 (sub_eq_zero.mp hreal)
     refine hae_ne.mono fun t hne => ?_
     simp only [hne, ↓reduceIte]
     have hnum : Tendsto (fun z => (φ t - φ (sOf z)) * deriv pc.curve t)
         (𝓝[pc.outside] (pc.curve s₀)) (𝓝 ((φ t - φ s₀) * deriv pc.curve t)) :=
       ((tendsto_const_nhds.sub (hφ_lim.mono_left nhdsWithin_le_nhds)).mul tendsto_const_nhds)
     have hden : Tendsto (fun z => pc.curve t - z) (𝓝[pc.outside] (pc.curve s₀))
         (𝓝 (pc.curve t - pc.curve s₀)) :=
       tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
     exact hnum.div hden (sub_ne_zero.mpr hne)
 have hfinal := hlim_int.const_mul (1 / (2 * π * I))
 rw [show cauchyBdy pc φ s₀ = (1 / (2 * π * I)) *
     ∫ t in Ioc (0 : ℝ) 1,
       if pc.curve t = pc.curve s₀ then deriv φ s₀
       else (φ t - φ s₀) * deriv pc.curve t / (pc.curve t - pc.curve s₀) by
     unfold cauchyBdy; rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]]
 exact hfinal.congr' (eventually_nhdsWithin_of_forall fun z hz => (hcauchy_eq z hz).symm)
lemma tendsto_cauchy_inside (pc : PolarCurve) {φ : ℝ → ℂ}
   (hφ : ContDiff ℝ 1 φ) (hφ_per : Periodic φ 1) (s₀ : ℝ) :
   Tendsto (pc.cauchy φ) (𝓝[pc.inside] (pc.curve s₀)) (𝓝 (φ s₀ + pc.cauchyBdy φ s₀)) := by
 rcases periodic_lipschitz_sin hφ hφ_per with ⟨L, hL, hLip⟩
 rcases isCompact_Icc.exists_bound_of_continuousOn
     (contDiff_deriv_infty pc.curve_smooth).continuous.continuousOn with ⟨D0, hD0⟩
 set D : ℝ := max D0 0
 have hD_all : ∀ t : ℝ, ‖deriv pc.curve t‖ ≤ D := fun t => by
   have hp := (periodic_deriv pc.curve_periodic).int_mul (⌊t⌋ : ℤ) (fract t)
   have hadd : fract t + (⌊t⌋ : ℤ) * 1 = t := by unfold fract; ring
   rw [hadd] at hp; rw [hp]
   exact le_trans (hD0 (fract t) ⟨fract_nonneg t, (fract_lt_one t).le⟩) (le_max_left _ _)
 let sOf : ℂ → ℝ := fun z => arg z / (2 * π)
 have hφ_lim : Tendsto (fun z => φ (sOf z)) (𝓝 (pc.curve s₀)) (𝓝 (φ s₀)) := by
   rw [Metric.tendsto_nhds]
   intro ε hε
   have hunit_lim : Tendsto (fun z : ℂ => z / (‖z‖ : ℂ)) (𝓝 (pc.curve s₀))
       (𝓝 (pc.curve s₀ / (‖pc.curve s₀‖ : ℂ))) :=
     (continuousAt_id).div (ofRealCLM.continuous.continuousAt.comp continuous_norm.continuousAt)
       (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (pc.curve_ne_zero s₀)))
   have hball_ne : ∀ᶠ z in 𝓝 (pc.curve s₀), z ≠ 0 := isOpen_ne.mem_nhds (pc.curve_ne_zero s₀)
   have hclose : ∀ᶠ z in 𝓝 (pc.curve s₀),
       ‖z / (‖z‖ : ℂ) - pc.curve s₀ / (‖pc.curve s₀‖ : ℂ)‖ < 2 * (ε / (L + 1)) := by
     have := (Metric.tendsto_nhds.mp hunit_lim) (2 * (ε / (L + 1))) (by positivity)
     exact this.mono fun z hz => by rwa [dist_eq_norm] at hz
   filter_upwards [hball_ne, hclose] with z hz hcl
   have hz_unit : z / (‖z‖ : ℂ) = (1 : ℂ) * exp (((2 * π * sOf z : ℝ) : ℂ) * I) := by
     have hs : 2 * π * sOf z = arg z := by simp only [sOf]; field_simp [pi_ne_zero]
     rw [hs, one_mul]
     have hn := norm_mul_exp_arg_mul_I z
     have hne : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
     rw [div_eq_iff hne, mul_comm]; exact hn.symm
   have hz0_unit : pc.curve s₀ / (‖pc.curve s₀‖ : ℂ) =
       (1 : ℂ) * exp (((2 * π * s₀ : ℝ) : ℂ) * I) := by
     rw [one_mul, pc.norm_curve s₀]; unfold curve
     rw [mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr (pc.rad_pos s₀).ne')]
     congr 1; push_cast; ring
   have hsin_le : 2 * |Real.sin (π * (sOf z - s₀))| ≤
       ‖z / (‖z‖ : ℂ) - pc.curve s₀ / (‖pc.curve s₀‖ : ℂ)‖ := by
     have h1 := norm_polar_sub_ge (r₁ := 1) (r₂ := 1) zero_le_one zero_le_one
       (2 * π * sOf z) (2 * π * s₀)
     rw [mul_one, Real.sqrt_one, mul_one, show (2 * π * sOf z - 2 * π * s₀) / 2 =
       π * (sOf z - s₀) by ring] at h1
     simpa [hz_unit, hz0_unit] using h1
   rw [dist_eq_norm]
   have h2 : |Real.sin (π * (sOf z - s₀))| < ε / (L + 1) := by linarith
   calc ‖φ (sOf z) - φ s₀‖ ≤ L * |Real.sin (π * (sOf z - s₀))| := hLip (sOf z) s₀
     _ ≤ (L + 1) * |Real.sin (π * (sOf z - s₀))| := by
       nlinarith [abs_nonneg (Real.sin (π * (sOf z - s₀)))]
     _ < (L + 1) * (ε / (L + 1)) := by nlinarith
     _ = ε := by field_simp [show (L + 1 : ℝ) ≠ 0 by linarith]
 have hcauchy_eq : ∀ z ∈ pc.inside,
     pc.cauchy φ z = φ (sOf z) + (1 / (2 * π * I)) *
       ∫ t in Ioc (0 : ℝ) 1, (φ t - φ (sOf z)) * deriv pc.curve t / (pc.curve t - z) := by
   intro z hz
   have h1 := pc.cauchy_one_inside hz
   unfold cauchy at h1 ⊢
   have hne : ∀ t, pc.curve t - z ≠ 0 := fun t => sub_ne_zero.mpr (pc.curve_ne_of_mem_inside hz t)
   have hi1 : IntervalIntegrable (fun t => φ t * deriv pc.curve t / (pc.curve t - z)) volume 0 1 :=
     ((hφ.continuous.mul (contDiff_deriv_infty pc.curve_smooth).continuous).div
       (pc.curve_smooth.continuous.sub continuous_const) hne).intervalIntegrable 0 1
   have hi2 : IntervalIntegrable (fun t => φ (sOf z) * deriv pc.curve t / (pc.curve t - z)) volume 0 1 :=
     ((continuous_const.mul (contDiff_deriv_infty pc.curve_smooth).continuous).div
       (pc.curve_smooth.continuous.sub continuous_const) hne).intervalIntegrable 0 1
   have hsub_int : (1 / (2 * π * I)) *
         ∫ t in (0 : ℝ)..1, (φ t - φ (sOf z)) * deriv pc.curve t / (pc.curve t - z) =
       ((1 / (2 * π * I)) *
         ∫ t in (0 : ℝ)..1, φ t * deriv pc.curve t / (pc.curve t - z)) - φ (sOf z) := by
     have hsplit : (fun t => (φ t - φ (sOf z)) * deriv pc.curve t / (pc.curve t - z)) =
         fun t => φ t * deriv pc.curve t / (pc.curve t - z) -
           φ (sOf z) * deriv pc.curve t / (pc.curve t - z) := by ext t; ring
     rw [hsplit, intervalIntegral.integral_sub hi1 hi2, mul_sub]
     congr 1
     have hmul : (fun t => φ (sOf z) * deriv pc.curve t / (pc.curve t - z)) =
         fun t => φ (sOf z) * (1 * deriv pc.curve t / (pc.curve t - z)) := by ext t; ring
     rw [hmul, intervalIntegral.integral_const_mul]
     dsimp only at h1
     calc (1 / (2 * π * I)) * (φ (sOf z) * ∫ t in (0 : ℝ)..1, 1 * deriv pc.curve t / (pc.curve t - z))
         = φ (sOf z) * ((1 / (2 * π * I)) * ∫ t in (0 : ℝ)..1, 1 * deriv pc.curve t / (pc.curve t - z)) := by ring
       _ = φ (sOf z) * 1 := by rw [h1]
       _ = φ (sOf z) := mul_one _
   rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hsub_int
   linear_combination -hsub_int
 have hnorm_ge : ∀ᶠ z in 𝓝 (pc.curve s₀), (1 / 4 : ℝ) ≤ ‖z‖ := by
   have hgt : (1 / 4 : ℝ) < ‖pc.curve s₀‖ := by rw [pc.norm_curve]; linarith [pc.rad_ge_half s₀]
   exact (continuous_norm.continuousAt.eventually (Ioi_mem_nhds hgt)).mono fun z hz => le_of_lt hz
 let C : ℝ := Real.sqrt 2 * L * D
 have hlim_int : Tendsto
     (fun z => ∫ t in Ioc (0 : ℝ) 1, (φ t - φ (sOf z)) * deriv pc.curve t / (pc.curve t - z))
     (𝓝[pc.inside] (pc.curve s₀))
     (𝓝 (∫ t in Ioc (0 : ℝ) 1,
       if pc.curve t = pc.curve s₀ then deriv φ s₀
       else (φ t - φ s₀) * deriv pc.curve t / (pc.curve t - pc.curve s₀))) := by
   refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
     (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
   · filter_upwards [self_mem_nhdsWithin] with z hz
     have hne : ∀ t, pc.curve t - z ≠ 0 := fun t => sub_ne_zero.mpr (pc.curve_ne_of_mem_inside hz t)
     exact (((hφ.continuous.sub continuous_const).mul (contDiff_deriv_infty pc.curve_smooth).continuous).div
       (pc.curve_smooth.continuous.sub continuous_const) hne).aestronglyMeasurable
   · filter_upwards [nhdsWithin_le_nhds hnorm_ge, self_mem_nhdsWithin] with z hz_norm hz_in
     refine Eventually.of_forall fun t => ?_
     have hsin_bd : (1 / Real.sqrt 2) * |Real.sin (π * (t - sOf z))| ≤ ‖pc.curve t - z‖ := by
       have h1 := norm_polar_sub_ge (r₁ := pc.rad t) (r₂ := ‖z‖)
         (pc.rad_pos t).le (norm_nonneg z) (2 * π * t) (2 * π * sOf z)
       have hsq : 1 / (2 * Real.sqrt 2) ≤ Real.sqrt (pc.rad t * ‖z‖) := by
         have hm : (1 / (2 * Real.sqrt 2) : ℝ) ^ 2 ≤ pc.rad t * ‖z‖ := by
           have h2sq : (Real.sqrt 2) ^ 2 = 2 := sq_sqrt (by norm_num)
           have h18 : (1 / (2 * Real.sqrt 2) : ℝ) ^ 2 = 1 / 8 := by
             rw [div_pow, one_pow, mul_pow, h2sq]; norm_num
           rw [h18]; nlinarith [pc.rad_ge_half t]
         calc 1 / (2 * Real.sqrt 2) = Real.sqrt ((1 / (2 * Real.sqrt 2)) ^ 2) :=
               (Real.sqrt_sq (by positivity)).symm
           _ ≤ Real.sqrt (pc.rad t * ‖z‖) := sqrt_le_sqrt hm
       have hang : (2 * π * t - 2 * π * sOf z) / 2 = π * (t - sOf z) := by ring
       rw [hang] at h1
       have hz_polar : (‖z‖ : ℂ) * exp (((2 * π * sOf z : ℝ) : ℂ) * I) = z := by
         have hs : 2 * π * sOf z = arg z := by simp only [sOf]; field_simp [pi_ne_zero]
         rw [hs]; exact norm_mul_exp_arg_mul_I z
       have hc_polar : (pc.rad t : ℂ) * exp (((2 * π * t : ℝ) : ℂ) * I) = pc.curve t := by
         unfold curve; congr 1; congr 1; push_cast; ring
       rw [hz_polar, hc_polar] at h1
       have hmul : 1 / Real.sqrt 2 ≤ 2 * Real.sqrt (pc.rad t * ‖z‖) := by
         have hsq2 : 0 < Real.sqrt 2 := sqrt_pos.mpr (by norm_num)
         have : 2 * (1 / (2 * Real.sqrt 2)) = 1 / Real.sqrt 2 := by field_simp [hsq2.ne']
         linarith
       nlinarith [abs_nonneg (Real.sin (π * (t - sOf z)))]
     rw [norm_div, norm_mul]
     by_cases hsin0 : Real.sin (π * (t - sOf z)) = 0
     · have h0 : ‖φ t - φ (sOf z)‖ = 0 := by
         have := hLip t (sOf z); rw [hsin0, abs_zero, mul_zero] at this
         exact le_antisymm this (norm_nonneg _)
       rw [h0, zero_mul, zero_div]
       exact mul_nonneg (mul_nonneg (sqrt_nonneg 2) hL) (le_max_right _ _)
     · have hsin_pos : 0 < |Real.sin (π * (t - sOf z))| := abs_pos.mpr hsin0
       have hnum : ‖φ t - φ (sOf z)‖ * ‖deriv pc.curve t‖ ≤
           L * D * |Real.sin (π * (t - sOf z))| := by
         have h1 := hLip t (sOf z); have h2 := hD_all t; have hD0' : 0 ≤ D := le_max_right _ _
         nlinarith [norm_nonneg (φ t - φ (sOf z)), norm_nonneg (deriv pc.curve t)]
       have hden_pos : 0 < (1 / Real.sqrt 2) * |Real.sin (π * (t - sOf z))| := by positivity
       calc ‖φ t - φ (sOf z)‖ * ‖deriv pc.curve t‖ / ‖pc.curve t - z‖
           ≤ (L * D * |Real.sin (π * (t - sOf z))|) /
             ((1 / Real.sqrt 2) * |Real.sin (π * (t - sOf z))|) :=
             div_le_div₀ (by positivity) hnum hden_pos hsin_bd
         _ = C := by
             have hsq2 : (Real.sqrt 2 : ℝ) ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
             simp only [C]; field_simp [hsin_pos.ne', hsq2]
   · have hae_ne : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), pc.curve t ≠ pc.curve s₀ := by
       rw [ae_restrict_iff' measurableSet_Ioc]
       have h1 : ∀ᵐ t ∂volume, t ≠ fract s₀ := by rw [ae_iff]; simp
       have h2 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
       refine (h1.and h2).mono fun t ⟨ht1, ht2⟩ hmem heq => ?_
       have hfract_eq : pc.curve (fract s₀) = pc.curve s₀ := by
         have hp := pc.curve_periodic.int_mul (⌊s₀⌋ : ℤ) (fract s₀)
         have hadd : fract s₀ + (⌊s₀⌋ : ℤ) * 1 = s₀ := by unfold fract; ring
         rw [hadd] at hp; exact hp.symm
       rw [← hfract_eq] at heq
       have hnorm : pc.rad t = pc.rad (fract s₀) := by rw [← pc.norm_curve t, ← pc.norm_curve, heq]
       have hexp : exp (2 * π * I * t) =
           exp (2 * π * I * fract s₀) := by
         unfold curve at heq; rw [hnorm] at heq
         exact mul_left_cancel₀ (ofReal_ne_zero.mpr (pc.rad_pos _).ne') heq
       rw [exp_eq_exp_iff_exists_int] at hexp
       rcases hexp with ⟨k, hk⟩
       have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
       have hdiff : (t : ℂ) - ((fract s₀ : ℝ) : ℂ) = (k : ℂ) := by
         apply mul_left_cancel₀ hpi; linear_combination hk
       have hreal : t - fract s₀ = (k : ℝ) := by
         have := congrArg Complex.re hdiff; simpa using this
       have ht_lt1 : t < 1 := lt_of_le_of_ne hmem.2 ht2
       have hk0 : k = 0 := by
         have h1' : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [fract_nonneg s₀])
         have h2' : -1 < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [fract_lt_one s₀, hmem.1])
         omega
       subst hk0; simp at hreal; exact ht1 (sub_eq_zero.mp hreal)
     refine hae_ne.mono fun t hne => ?_
     simp only [hne, ↓reduceIte]
     have hnum : Tendsto (fun z => (φ t - φ (sOf z)) * deriv pc.curve t)
         (𝓝[pc.inside] (pc.curve s₀)) (𝓝 ((φ t - φ s₀) * deriv pc.curve t)) :=
       ((tendsto_const_nhds.sub (hφ_lim.mono_left nhdsWithin_le_nhds)).mul tendsto_const_nhds)
     have hden : Tendsto (fun z => pc.curve t - z) (𝓝[pc.inside] (pc.curve s₀))
         (𝓝 (pc.curve t - pc.curve s₀)) :=
       tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
     exact hnum.div hden (sub_ne_zero.mpr hne)
 have hfinal := (hφ_lim.mono_left nhdsWithin_le_nhds).add (hlim_int.const_mul (1 / (2 * π * I)))
 rw [show cauchyBdy pc φ s₀ = (1 / (2 * π * I)) *
     ∫ t in Ioc (0 : ℝ) 1,
       if pc.curve t = pc.curve s₀ then deriv φ s₀
       else (φ t - φ s₀) * deriv pc.curve t / (pc.curve t - pc.curve s₀) by
     unfold cauchyBdy; rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]]
 exact hfinal.congr' (eventually_nhdsWithin_of_forall fun z hz => (hcauchy_eq z hz).symm)
lemma continuous_cauchyBdy (pc : PolarCurve) {φ : ℝ → ℂ}
   (hφ : ContDiff ℝ 1 φ) (hφ_per : Periodic φ 1) :
   Continuous (pc.cauchyBdy φ) := by
 rw [Metric.continuous_iff]
 intro s₀ ε hε
 have hlim := pc.tendsto_cauchy_outside hφ hφ_per s₀
 rw [Metric.tendsto_nhdsWithin_nhds] at hlim
 rcases hlim (ε / 2) (half_pos hε) with ⟨δ, hδ, hδp⟩
 have hcc := Metric.continuous_iff.mp pc.curve_smooth.continuous s₀ (δ / 2) (half_pos hδ)
 rcases hcc with ⟨η, hη, hηp⟩
 refine ⟨η, hη, fun s hs => ?_⟩
 have hlim_s := pc.tendsto_cauchy_outside hφ hφ_per s
 rw [Metric.tendsto_nhdsWithin_nhds] at hlim_s
 rcases hlim_s (ε / 2) (half_pos hε) with ⟨δs, hδs, hδsp⟩
 set ρ : ℝ := min (δ / 2) δs / (2 * ‖pc.curve s‖)
 have hnorm_pos : 0 < ‖pc.curve s‖ := norm_pos_iff.mpr (pc.curve_ne_zero s)
 have hρ_pos : 0 < ρ := div_pos (lt_min (half_pos hδ) hδs) (by positivity)
 set z : ℂ := ((1 + ρ : ℝ) : ℂ) * pc.curve s
 have hz_out : z ∈ pc.outside := by
   have hz_ne : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (by linarith)) (pc.curve_ne_zero s)
   refine ⟨hz_ne, ?_⟩
   have hnorm_z : ‖z‖ = (1 + ρ) * pc.rad s := by
     simp only [z, norm_mul, norm_real, norm_of_nonneg (by linarith : 0 ≤ 1 + ρ), pc.norm_curve]
   have harg_z : arg z = arg (pc.curve s) := by
     simp only [z]; exact Complex.arg_real_mul _ (by linarith)
   have hrad_eq : pc.rad (arg z / (2 * π)) = pc.rad s := by
     rw [harg_z]
     have hmem := (pc.mem_range_curve_iff (pc.curve s)).mp ⟨s, rfl⟩
     rw [pc.norm_curve] at hmem; exact hmem.2.symm
   rw [hnorm_z, hrad_eq]
   nlinarith [pc.rad_pos s]
 have hdist_zs : dist z (pc.curve s) < min (δ / 2) δs := by
   rw [dist_eq_norm, show z - pc.curve s = (ρ : ℂ) * pc.curve s by simp only [z]; push_cast; ring,
     norm_mul, norm_real, norm_of_nonneg hρ_pos.le]
   simp only [ρ]
   field_simp [hnorm_pos.ne']
   linarith [lt_min (half_pos hδ) hδs]
 have h1 : dist (pc.cauchy φ z) (pc.cauchyBdy φ s) < ε / 2 :=
   hδsp hz_out (lt_of_lt_of_le hdist_zs (min_le_right _ _))
 have hdist_zs0 : dist z (pc.curve s₀) < δ := by
   have htri := dist_triangle z (pc.curve s) (pc.curve s₀)
   have h2 : dist z (pc.curve s) < δ / 2 := lt_of_lt_of_le hdist_zs (min_le_left _ _)
   have h3 : dist (pc.curve s) (pc.curve s₀) < δ / 2 := hηp s hs
   linarith
 have h2 : dist (pc.cauchy φ z) (pc.cauchyBdy φ s₀) < ε / 2 := hδp hz_out hdist_zs0
 have htri := dist_triangle (pc.cauchyBdy φ s) (pc.cauchy φ z) (pc.cauchyBdy φ s₀)
 rw [dist_comm (pc.cauchyBdy φ s) (pc.cauchy φ z)] at htri
 linarith
end PolarCurve
noncomputable def pcIn : PolarCurve where
 rad t := rIn (2 * π * t)
 rad_smooth := contDiff_rIn.comp (contDiff_const.mul contDiff_id)
 rad_periodic t := by
   dsimp only
   have : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
   rw [this, rIn_periodic]
 rad_ge_half t := half_le_rIn _
noncomputable def pcOut (r : ℝ) (hr : 1 < r) : PolarCurve where
 rad _ := r
 rad_smooth := contDiff_const
 rad_periodic _ := rfl
 rad_ge_half _ := by linarith
lemma pcIn_curve : pcIn.curve = γIn := rfl
lemma pcOut_curve (r : ℝ) (hr : 1 < r) : (pcOut r hr).curve = γOut r := rfl
lemma pcIn_inside : pcIn.inside = DIn := by
 ext z
 simp only [PolarCurve.inside, DIn, mem_ofPred_eq, pcIn]
 by_cases hz : z = 0
 · simp [hz]
 · simp only [hz, false_or]
   have h1 : 2 * π * (arg z / (2 * π)) = arg z := by
     field_simp [pi_ne_zero]
   rw [h1, ← radBound_eq_rIn_arg hz]
lemma pcIn_outside : pcIn.outside = DOut := by
 ext z
 simp only [PolarCurve.outside, DOut, mem_ofPred_eq, pcIn]
 by_cases hz : z = 0
 · simp [hz]
 · simp only [hz, ne_eq, not_false_eq_true, true_and]
   have h1 : 2 * π * (arg z / (2 * π)) = arg z := by
     field_simp [pi_ne_zero]
   rw [h1, ← radBound_eq_rIn_arg hz]
lemma pcOut_inside (r : ℝ) (hr : 1 < r) : (pcOut r hr).inside = ball 0 r := by
 ext z
 simp only [PolarCurve.inside, pcOut, mem_ball, dist_zero_right, mem_ofPred_eq]
 by_cases hz : z = 0
 · simp [hz]; linarith
 · simp [hz]
lemma pcOut_outside (r : ℝ) (hr : 1 < r) : (pcOut r hr).outside = {z : ℂ | r < ‖z‖} := by
 ext z
 simp only [PolarCurve.outside, pcOut, mem_ofPred_eq]
 constructor
 · exact fun h => h.2
 · intro h
   refine ⟨?_, h⟩
   intro h0; rw [h0, norm_zero] at h; linarith
lemma pcIn_cauchyBdy_re {μ : ℝ → ℝ} (hμ : ContDiff ℝ 1 μ) (hμ_per : Periodic μ 1) (s : ℝ) :
   (pcIn.cauchyBdy (fun t => (μ t : ℂ)) s).re =
     (1 / (2 * π)) * (∫ t in (0 : ℝ)..1, KInIn s t * μ t) - (1 / 2) * μ s := by
 unfold PolarCurve.cauchyBdy
 have h1 : ∀ w : ℂ, ((1 / (2 * π * I)) * w).re = (1 / (2 * π)) * w.im := fun w => by
   have hc : (1 / (2 * π * I) : ℂ) = ((0 : ℝ) : ℂ) + ((-(1 / (2 * π)) : ℝ) : ℂ) * I := by
     have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
     field_simp [hpi, I_ne_zero]
     push_cast; ring_nf; rw [I_sq]; field_simp [hpi]
   rw [hc]; simp [mul_re]
 rw [h1]
 have hint_ae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
     ((if pcIn.curve t = pcIn.curve s then deriv (fun x => (μ x : ℂ)) s
       else ((μ t : ℂ) - (μ s : ℂ)) * deriv pcIn.curve t / (pcIn.curve t - pcIn.curve s))).im =
     (μ t - μ s) * KInIn s t := by
   have hne1 : ∀ᵐ t ∂volume, t ≠ fract s ∧ t ≠ 1 :=
     (by rw [ae_iff]; simp : ∀ᵐ t ∂volume, t ≠ fract s).and (by rw [ae_iff]; simp)
   refine hne1.mono fun t ⟨ht1, ht2⟩ hmem => ?_
   rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hmem
   have hne : γIn t ≠ γIn s := by
     intro heq
     have hfract : γIn (fract s) = γIn s := by
       have hp := γIn_periodic.int_mul (⌊s⌋ : ℤ) (fract s)
       have hadd : fract s + (⌊s⌋ : ℤ) * 1 = s := by unfold fract; ring
       rw [hadd] at hp; exact hp.symm
     rw [← hfract] at heq
     have ht_ico : t ∈ Ico (0 : ℝ) 1 := ⟨hmem.1.le, lt_of_le_of_ne hmem.2 ht2⟩
     exact ht1 (γIn_injOn ht_ico ⟨fract_nonneg s, fract_lt_one s⟩ heq)
   simp only [pcIn_curve, hne, ↓reduceIte, KInIn]
   rw [show ((μ t : ℂ) - (μ s : ℂ)) * deriv γIn t / (γIn t - γIn s) =
     ((μ t - μ s : ℝ) : ℂ) * (deriv γIn t / (γIn t - γIn s)) by push_cast; ring]
   simp [mul_im]
 have hint_c : IntervalIntegrable (fun t =>
     if pcIn.curve t = pcIn.curve s then deriv (fun x => (μ x : ℂ)) s
     else ((μ t : ℂ) - (μ s : ℂ)) * deriv pcIn.curve t / (pcIn.curve t - pcIn.curve s)) volume 0 1 := by
   have hμc : ContDiff ℝ 1 (fun t => (μ t : ℂ)) := ofRealCLM.contDiff.of_le le_top |>.comp hμ
   have hμc_per : Periodic (fun t => (μ t : ℂ)) 1 := fun t => by simp [hμ_per t]
   rcases PolarCurve.periodic_lipschitz_sin hμc hμc_per with ⟨L, hL, hLip⟩
   rcases isCompact_Icc.exists_bound_of_continuousOn
       (contDiff_deriv_infty pcIn.curve_smooth).continuous.continuousOn with ⟨D0, hD0⟩
   set D : ℝ := max D0 0
   have hD_all : ∀ t, ‖deriv pcIn.curve t‖ ≤ D := fun t => by
     have hp := (periodic_deriv pcIn.curve_periodic).int_mul (⌊t⌋ : ℤ) (fract t)
     have hadd : fract t + (⌊t⌋ : ℤ) * 1 = t := by unfold fract; ring
     rw [hadd] at hp; rw [hp]
     exact le_trans (hD0 (fract t) ⟨fract_nonneg t, (fract_lt_one t).le⟩) (le_max_left _ _)
   have hae_eq : ∀ᵐ t ∂volume.restrict (uIoc (0 : ℝ) 1),
       (if pcIn.curve t = pcIn.curve s then deriv (fun x => (μ x : ℂ)) s
         else ((μ t : ℂ) - (μ s : ℂ)) * deriv pcIn.curve t / (pcIn.curve t - pcIn.curve s)) =
       ((μ t : ℂ) - (μ s : ℂ)) * deriv pcIn.curve t / (pcIn.curve t - pcIn.curve s) := by
     rw [ae_restrict_iff' measurableSet_uIoc]
     have hne1 : ∀ᵐ t ∂volume, t ≠ fract s ∧ t ≠ 1 :=
       (by rw [ae_iff]; simp : ∀ᵐ t ∂volume, t ≠ fract s).and (by rw [ae_iff]; simp)
     refine hne1.mono fun t ⟨ht1, ht2⟩ hmem => ?_
     rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hmem
     have hne : γIn t ≠ γIn s := by
       intro heq
       have hfract : γIn (fract s) = γIn s := by
         have hp := γIn_periodic.int_mul (⌊s⌋ : ℤ) (fract s)
         have hadd : fract s + (⌊s⌋ : ℤ) * 1 = s := by unfold fract; ring
         rw [hadd] at hp; exact hp.symm
       rw [← hfract] at heq
       exact ht1 (γIn_injOn ⟨hmem.1.le, lt_of_le_of_ne hmem.2 ht2⟩ ⟨fract_nonneg s, fract_lt_one s⟩ heq)
     simp [pcIn_curve, hne]
   rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
   rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hae_eq
   refine Integrable.congr ?_ (Filter.EventuallyEq.symm hae_eq)
   refine Integrable.mono' (integrableOn_const (C := L * D) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
   · exact ((((ofRealCLM.continuous.comp hμ.continuous).sub continuous_const).mul
       (contDiff_deriv_infty pcIn.curve_smooth).continuous).measurable.div
       (pcIn.curve_smooth.continuous.sub continuous_const).measurable).aestronglyMeasurable
   · refine Eventually.of_forall fun t => ?_
     by_cases hsin0 : Real.sin (π * (t - s)) = 0
     · have h0 : ‖(μ t : ℂ) - (μ s : ℂ)‖ = 0 := by
         have := hLip t s; rw [hsin0, abs_zero, mul_zero] at this
         exact le_antisymm this (norm_nonneg _)
       rw [norm_div, norm_mul, h0, zero_mul, zero_div]
       exact mul_nonneg hL (le_max_right _ _)
     · have hsin_pos : 0 < |Real.sin (π * (t - s))| := abs_pos.mpr hsin0
       have hden : |Real.sin (π * (t - s))| ≤ ‖pcIn.curve t - pcIn.curve s‖ := by
         have h1 := norm_polar_sub_ge (r₁ := pcIn.rad t) (r₂ := pcIn.rad s)
           (pcIn.rad_pos t).le (pcIn.rad_pos s).le (2 * π * t) (2 * π * s)
         have hsq : 1 / 2 ≤ Real.sqrt (pcIn.rad t * pcIn.rad s) := by
           calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
             _ ≤ Real.sqrt (pcIn.rad t * pcIn.rad s) :=
               sqrt_le_sqrt (by nlinarith [pcIn.rad_ge_half t, pcIn.rad_ge_half s])
         have hang : (2 * π * t - 2 * π * s) / 2 = π * (t - s) := by ring
         rw [hang] at h1
         have hcexp : ∀ x : ℝ, (pcIn.rad x : ℂ) * exp (((2 * π * x : ℝ) : ℂ) * I) =
             pcIn.curve x := fun x => by unfold PolarCurve.curve; congr 1; congr 1; push_cast; ring
         rw [hcexp t, hcexp s] at h1
         nlinarith
       rw [norm_div, norm_mul]
       have hnum : ‖(μ t : ℂ) - (μ s : ℂ)‖ * ‖deriv pcIn.curve t‖ ≤ L * D * |Real.sin (π * (t - s))| := by
         have hD0' : 0 ≤ D := le_max_right _ _
         nlinarith [hLip t s, hD_all t, norm_nonneg ((μ t : ℂ) - (μ s : ℂ)), norm_nonneg (deriv pcIn.curve t)]
       calc ‖(μ t : ℂ) - (μ s : ℂ)‖ * ‖deriv pcIn.curve t‖ / ‖pcIn.curve t - pcIn.curve s‖
           ≤ (L * D * |Real.sin (π * (t - s))|) / |Real.sin (π * (t - s))| :=
             div_le_div₀ (by positivity) hnum hsin_pos hden
         _ = L * D := mul_div_cancel_right₀ _ hsin_pos.ne'
 have hcomm : (∫ t in (0 : ℝ)..1,
     if pcIn.curve t = pcIn.curve s then deriv (fun x => (μ x : ℂ)) s
     else ((μ t : ℂ) - (μ s : ℂ)) * deriv pcIn.curve t / (pcIn.curve t - pcIn.curve s)).im =
     ∫ t in (0 : ℝ)..1,
       (if pcIn.curve t = pcIn.curve s then deriv (fun x => (μ x : ℂ)) s
         else ((μ t : ℂ) - (μ s : ℂ)) * deriv pcIn.curve t / (pcIn.curve t - pcIn.curve s)).im :=
   (imCLM.intervalIntegral_comp_comm hint_c).symm
 dsimp only
 rw [hcomm, intervalIntegral.integral_congr_ae hint_ae]
 have hi1 : IntervalIntegrable (fun t => KInIn s t * μ t) volume 0 1 :=
   ((contDiff_KInIn.continuous.comp (continuous_const.prodMk continuous_id)).mul hμ.continuous).intervalIntegrable 0 1
 have hi2 : IntervalIntegrable (fun t => μ s * KInIn s t) volume 0 1 :=
   (continuous_const.mul (contDiff_KInIn.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
 have hsplit : (fun t => (μ t - μ s) * KInIn s t) = fun t => KInIn s t * μ t - μ s * KInIn s t := by
   ext t; ring
 rw [hsplit, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, integral_KInIn s]
 field_simp [pi_ne_zero]
lemma pcOut_cauchyBdy_re {r : ℝ} (hr : 1 < r) {μ : ℝ → ℝ} (hμ : ContDiff ℝ 1 μ) (hμ_per : Periodic μ 1)
   (s : ℝ) :
   ((pcOut r hr).cauchyBdy (fun t => (μ t : ℂ)) s).re =
     (1 / 2) * (∫ t in (0 : ℝ)..1, μ t) - (1 / 2) * μ s := by
 unfold PolarCurve.cauchyBdy
 have h1 : ∀ w : ℂ, ((1 / (2 * π * I)) * w).re = (1 / (2 * π)) * w.im := fun w => by
   have hc : (1 / (2 * π * I) : ℂ) = ((0 : ℝ) : ℂ) + ((-(1 / (2 * π)) : ℝ) : ℂ) * I := by
     have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
     field_simp [hpi, I_ne_zero]
     push_cast; ring_nf; rw [I_sq]; field_simp [hpi]
   rw [hc]; simp [mul_re]
 rw [h1]
 have hae_ne : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → (pcOut r hr).curve t ≠ (pcOut r hr).curve s := by
   have hne1 : ∀ᵐ t ∂volume, t ≠ fract s ∧ t ≠ 1 :=
     (by rw [ae_iff]; simp : ∀ᵐ t ∂volume, t ≠ fract s).and (by rw [ae_iff]; simp)
   refine hne1.mono fun t ⟨ht1, ht2⟩ hmem heq => ?_
   rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hmem
   have hfract : (pcOut r hr).curve (fract s) = (pcOut r hr).curve s := by
     have hp := (pcOut r hr).curve_periodic.int_mul (⌊s⌋ : ℤ) (fract s)
     have hadd : fract s + (⌊s⌋ : ℤ) * 1 = s := by unfold fract; ring
     rw [hadd] at hp; exact hp.symm
   rw [← hfract] at heq
   unfold PolarCurve.curve at heq
   have hexp := mul_left_cancel₀ (ofReal_ne_zero.mpr (by linarith : r ≠ 0)) heq
   rw [exp_eq_exp_iff_exists_int] at hexp
   rcases hexp with ⟨k, hk⟩
   have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
   have hdiff : (t : ℂ) - ((fract s : ℝ) : ℂ) = (k : ℂ) := by
     apply mul_left_cancel₀ hpi; linear_combination hk
   have hreal : t - fract s = (k : ℝ) := by have := congrArg Complex.re hdiff; simpa using this
   have ht_lt1 : t < 1 := lt_of_le_of_ne hmem.2 ht2
   have hk0 : k = 0 := by
     have h1' : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [fract_nonneg s])
     have h2' : -1 < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [fract_lt_one s, hmem.1])
     omega
   subst hk0; simp at hreal; exact ht1 (sub_eq_zero.mp hreal)
 have hint_ae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
     ((if (pcOut r hr).curve t = (pcOut r hr).curve s then deriv (fun x => (μ x : ℂ)) s
       else ((μ t : ℂ) - (μ s : ℂ)) * deriv (pcOut r hr).curve t / ((pcOut r hr).curve t - (pcOut r hr).curve s))).im =
     (μ t - μ s) * π := by
   refine hae_ne.mono fun t hne hmem => ?_
   have hne' := hne hmem
   simp only [hne', ↓reduceIte]
   rw [pcOut_curve]
   rw [show ((μ t : ℂ) - (μ s : ℂ)) * deriv (γOut r) t / (γOut r t - γOut r s) =
     ((μ t - μ s : ℝ) : ℂ) * (deriv (γOut r) t / (γOut r t - γOut r s)) by push_cast; ring]
   simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
   have hne_out : γOut r t ≠ γOut r s := hne'
   rw [circle_kernel_eq_pi (by linarith) hne_out]
 have hint_c : IntervalIntegrable (fun t =>
     if (pcOut r hr).curve t = (pcOut r hr).curve s then deriv (fun x => (μ x : ℂ)) s
     else ((μ t : ℂ) - (μ s : ℂ)) * deriv (pcOut r hr).curve t / ((pcOut r hr).curve t - (pcOut r hr).curve s)) volume 0 1 := by
   have hμc : ContDiff ℝ 1 (fun t => (μ t : ℂ)) := ofRealCLM.contDiff.of_le le_top |>.comp hμ
   have hμc_per : Periodic (fun t => (μ t : ℂ)) 1 := fun t => by simp [hμ_per t]
   rcases PolarCurve.periodic_lipschitz_sin hμc hμc_per with ⟨L, hL, hLip⟩
   rcases isCompact_Icc.exists_bound_of_continuousOn
       (contDiff_deriv_infty (pcOut r hr).curve_smooth).continuous.continuousOn with ⟨D0, hD0⟩
   set D : ℝ := max D0 0
   have hD_all : ∀ t, ‖deriv (pcOut r hr).curve t‖ ≤ D := fun t => by
     have hp := (periodic_deriv (pcOut r hr).curve_periodic).int_mul (⌊t⌋ : ℤ) (fract t)
     have hadd : fract t + (⌊t⌋ : ℤ) * 1 = t := by unfold fract; ring
     rw [hadd] at hp; rw [hp]
     exact le_trans (hD0 (fract t) ⟨fract_nonneg t, (fract_lt_one t).le⟩) (le_max_left _ _)
   rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
   have hae_eq : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
       (if (pcOut r hr).curve t = (pcOut r hr).curve s then deriv (fun x => (μ x : ℂ)) s
         else ((μ t : ℂ) - (μ s : ℂ)) * deriv (pcOut r hr).curve t / ((pcOut r hr).curve t - (pcOut r hr).curve s)) =
       ((μ t : ℂ) - (μ s : ℂ)) * deriv (pcOut r hr).curve t / ((pcOut r hr).curve t - (pcOut r hr).curve s) := by
     rw [ae_restrict_iff' measurableSet_Ioc]
     refine hae_ne.mono fun t hne hmem => ?_
     have hmem' : t ∈ uIoc (0 : ℝ) 1 := by rwa [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
     simp [hne hmem']
   refine Integrable.congr ?_ (Filter.EventuallyEq.symm hae_eq)
   refine Integrable.mono' (integrableOn_const (C := L * D) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
   · exact ((((ofRealCLM.continuous.comp hμ.continuous).sub continuous_const).mul
       (contDiff_deriv_infty (pcOut r hr).curve_smooth).continuous).measurable.div
       ((pcOut r hr).curve_smooth.continuous.sub continuous_const).measurable).aestronglyMeasurable
   · refine Eventually.of_forall fun t => ?_
     by_cases hsin0 : Real.sin (π * (t - s)) = 0
     · have h0 : ‖(μ t : ℂ) - (μ s : ℂ)‖ = 0 := by
         have := hLip t s; rw [hsin0, abs_zero, mul_zero] at this
         exact le_antisymm this (norm_nonneg _)
       rw [norm_div, norm_mul, h0, zero_mul, zero_div]; exact mul_nonneg hL (le_max_right _ _)
     · have hsin_pos : 0 < |Real.sin (π * (t - s))| := abs_pos.mpr hsin0
       have hden : |Real.sin (π * (t - s))| ≤ ‖(pcOut r hr).curve t - (pcOut r hr).curve s‖ := by
         have h1 := norm_polar_sub_ge (r₁ := r) (r₂ := r) (by linarith) (by linarith)
           (2 * π * t) (2 * π * s)
         have hsq : 1 / 2 ≤ Real.sqrt (r * r) := by
           rw [Real.sqrt_mul_self (by linarith)]; linarith
         have hang : (2 * π * t - 2 * π * s) / 2 = π * (t - s) := by ring
         rw [hang] at h1
         have hcexp : ∀ x : ℝ, (r : ℂ) * exp (((2 * π * x : ℝ) : ℂ) * I) =
             (pcOut r hr).curve x := fun x => by
           unfold PolarCurve.curve; simp only [pcOut]; congr 1; congr 1; push_cast; ring
         rw [hcexp t, hcexp s] at h1; nlinarith
       rw [norm_div, norm_mul]
       have hnum : ‖(μ t : ℂ) - (μ s : ℂ)‖ * ‖deriv (pcOut r hr).curve t‖ ≤ L * D * |Real.sin (π * (t - s))| := by
         have hD0' : 0 ≤ D := le_max_right _ _
         nlinarith [hLip t s, hD_all t, norm_nonneg ((μ t : ℂ) - (μ s : ℂ)), norm_nonneg (deriv (pcOut r hr).curve t)]
       calc ‖(μ t : ℂ) - (μ s : ℂ)‖ * ‖deriv (pcOut r hr).curve t‖ / ‖(pcOut r hr).curve t - (pcOut r hr).curve s‖
           ≤ (L * D * |Real.sin (π * (t - s))|) / |Real.sin (π * (t - s))| :=
             div_le_div₀ (by positivity) hnum hsin_pos hden
         _ = L * D := mul_div_cancel_right₀ _ hsin_pos.ne'
 have hcomm : (∫ t in (0 : ℝ)..1,
     if (pcOut r hr).curve t = (pcOut r hr).curve s then deriv (fun x => (μ x : ℂ)) s
     else ((μ t : ℂ) - (μ s : ℂ)) * deriv (pcOut r hr).curve t / ((pcOut r hr).curve t - (pcOut r hr).curve s)).im =
     ∫ t in (0 : ℝ)..1,
       (if (pcOut r hr).curve t = (pcOut r hr).curve s then deriv (fun x => (μ x : ℂ)) s
         else ((μ t : ℂ) - (μ s : ℂ)) * deriv (pcOut r hr).curve t / ((pcOut r hr).curve t - (pcOut r hr).curve s)).im :=
   (imCLM.intervalIntegral_comp_comm hint_c).symm
 dsimp only
 rw [hcomm, intervalIntegral.integral_congr_ae hint_ae]
 rw [intervalIntegral.integral_mul_const,
   intervalIntegral.integral_sub (hμ.continuous.intervalIntegrable 0 1) intervalIntegrable_const,
   intervalIntegral.integral_const]
 simp only [sub_zero, one_smul]
 field_simp [pi_ne_zero]
def Ann (r : ℝ) : Set ℂ := closedBall 0 r \ DIn
lemma Ann_eq (r : ℝ) :
   Ann r = closedBall 0 r \ interior (OMA.S_mo_433748.enclosed (range γIn)) := by
 rw [interior_enclosed_range_γIn]; rfl
lemma mem_Ann_iff {r : ℝ} (_hr : 1 < r) (z : ℂ) :
   z ∈ Ann r ↔ z ≠ 0 ∧ radBound z ≤ ‖z‖ ∧ ‖z‖ ≤ r := by
 simp only [Ann, Set.mem_sdiff, mem_closedBall, dist_zero_right, DIn, mem_ofPred_eq,
   not_or, not_lt]
 tauto
lemma interior_Ann {r : ℝ} (hr : 1 < r) : interior (Ann r) = ball 0 r ∩ DOut := by
 have hsub : ball 0 r ∩ DOut ⊆ Ann r := by
   intro z ⟨hb, ho⟩
   rw [mem_Ann_iff hr]
   rw [mem_ball, dist_zero_right] at hb
   exact ⟨ho.1, ho.2.le, hb.le⟩
 refine Set.Subset.antisymm ?_ (interior_maximal hsub (isOpen_ball.inter isOpen_DOut))
 intro z hz
 have hmem := (mem_Ann_iff hr z).mp (interior_subset hz)
 rcases Metric.isOpen_iff.mp isOpen_interior z hz with ⟨ε, hε, hball⟩
 have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hmem.1
 constructor
 · rw [mem_ball, dist_zero_right]
   refine lt_of_le_of_ne hmem.2.2 fun heq => ?_
   set t : ℝ := 1 + ε / (2 * ‖z‖)
   have ht_sub : t - 1 = ε / (2 * ‖z‖) := by simp [t]
   have hdist : dist (t • z) z < ε := by
     rw [dist_eq_norm, show t • z - z = (t - 1) • z by rw [sub_smul, one_smul],
       norm_smul, ht_sub, norm_of_nonneg (by positivity)]
     field_simp [hzpos.ne']; linarith
   have hin := (mem_Ann_iff hr (t • z)).mp (interior_subset (hball hdist))
   rw [norm_smul, norm_of_nonneg (by simp only [t]; positivity), heq] at hin
   have ht1 : 1 < t := by simp only [t]; linarith [div_pos hε (by positivity : 0 < 2 * ‖z‖)]
   nlinarith [hin.2.2]
 · refine ⟨hmem.1, lt_of_le_of_ne hmem.2.1 fun heq => ?_⟩
   set t : ℝ := 1 - min (1 / 2) (ε / (2 * ‖z‖))
   have ht_pos : 0 < t := by simp only [t]; linarith [min_le_left (1 / 2 : ℝ) (ε / (2 * ‖z‖))]
   have ht_lt1 : t < 1 := by
     simp only [t]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hε (by positivity : 0 < 2 * ‖z‖))]
   have hdist : dist (t • z) z < ε := by
     have hsub : t • z - z = (t - 1) • z := by rw [sub_smul t 1 z, one_smul]
     rw [dist_eq_norm, hsub, norm_smul, norm_eq_abs, abs_of_neg (by linarith)]
     have hle : 1 - t ≤ ε / (2 * ‖z‖) := by simp only [t]; linarith [min_le_right (1 / 2 : ℝ) (ε / (2 * ‖z‖))]
     calc -(t - 1) * ‖z‖ = (1 - t) * ‖z‖ := by ring
       _ ≤ (ε / (2 * ‖z‖)) * ‖z‖ := by nlinarith
       _ = ε / 2 := by field_simp [hzpos.ne']
       _ < ε := half_lt_self hε
   have hin := (mem_Ann_iff hr (t • z)).mp (interior_subset (hball hdist))
   rw [radBound_smul ht_pos, norm_smul, norm_of_nonneg ht_pos.le, ← heq] at hin
   have hrb : 0 < radBound z := by linarith [(radBound_bounds hmem.1).1]
   nlinarith [hin.2.1]
lemma closure_interior_Ann {r : ℝ} (hr : 1 < r) : closure (interior (Ann r)) = Ann r := by
 have hclosed : IsClosed (Ann r) := isClosed_closedBall.sdiff isOpen_DIn
 refine Set.Subset.antisymm (closure_minimal interior_subset hclosed) ?_
 intro z hz
 rw [mem_Ann_iff hr] at hz
 rw [Metric.mem_closure_iff]
 intro ε hε
 set mid : ℝ := (radBound z + r) / 2
 have hrb_lt : radBound z < r := lt_of_le_of_lt (radBound_bounds hz.1).2 hr
 have hmid_gt : radBound z < mid := by simp only [mid]; linarith
 have hmid_lt : mid < r := by simp only [mid]; linarith
 have hmid_pos : 0 < mid := lt_trans (by linarith [(radBound_bounds hz.1).1]) hmid_gt
 set lam : ℝ := min (1 / 2) (ε / (2 * (|mid - ‖z‖| + 1)))
 have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hε (by positivity))
 have hlam_lt1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
 set ρ : ℝ := (1 - lam) * ‖z‖ + lam * mid
 have hρ_gt : radBound z < ρ := by simp only [ρ]; nlinarith [hz.2.1, hmid_gt]
 have hρ_lt : ρ < r := by simp only [ρ]; nlinarith [hz.2.2, hmid_lt]
 have hρ_pos : 0 < ρ := lt_trans (by linarith [(radBound_bounds hz.1).1]) hρ_gt
 have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
 set w : ℂ := (ρ / ‖z‖) • z
 refine ⟨w, ?_, ?_⟩
 · rw [interior_Ann hr]
   have hw_ne : w ≠ 0 := smul_ne_zero (div_pos hρ_pos hzpos).ne' hz.1
   have hw_norm : ‖w‖ = ρ := by
     simp only [w, norm_smul, norm_of_nonneg (div_pos hρ_pos hzpos).le]
     field_simp [hzpos.ne']
   have hw_rb : radBound w = radBound z := radBound_smul (div_pos hρ_pos hzpos)
   exact ⟨by rw [mem_ball, dist_zero_right, hw_norm]; exact hρ_lt,
     ⟨hw_ne, by rw [hw_rb, hw_norm]; exact hρ_gt⟩⟩
 · rw [dist_eq_norm, show z - w = (1 - ρ / ‖z‖) • z by simp only [w, sub_smul, one_smul],
     norm_smul, norm_eq_abs]
   have hdiff : |1 - ρ / ‖z‖| * ‖z‖ = lam * |mid - ‖z‖| := by
     have h1 : 1 - ρ / ‖z‖ = -lam * (mid - ‖z‖) / ‖z‖ := by
       simp only [ρ]; field_simp [hzpos.ne']; ring
     rw [h1, abs_div, abs_of_pos hzpos, div_mul_cancel₀ _ hzpos.ne', abs_mul, abs_neg, abs_of_pos hlam_pos]
   rw [hdiff]
   have hle : lam ≤ ε / (2 * (|mid - ‖z‖| + 1)) := min_le_right _ _
   have hpos1 : 0 < |mid - ‖z‖| + 1 := by positivity
   calc lam * |mid - ‖z‖| ≤ (ε / (2 * (|mid - ‖z‖| + 1))) * |mid - ‖z‖| := by nlinarith [abs_nonneg (mid - ‖z‖)]
     _ ≤ (ε / (2 * (|mid - ‖z‖| + 1))) * (|mid - ‖z‖| + 1) := by nlinarith [div_pos hε (by positivity : 0 < 2 * (|mid - ‖z‖| + 1))]
     _ = ε / 2 := by field_simp [hpos1.ne']
     _ < ε := half_lt_self hε
lemma uniqueDiffOn_Ann {r : ℝ} (hr : 1 < r) : UniqueDiffOn ℂ (Ann r) := by
 intro z hz
 by_cases hint : z ∈ interior (Ann r)
 · exact (isOpen_interior.uniqueDiffWithinAt hint).mono interior_subset
 · have hzm := (mem_Ann_iff hr z).mp hz
   have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hzm.1
   set mid : ℝ := (radBound z + r) / 2
   have hrb_lt : radBound z < r := lt_of_le_of_lt (radBound_bounds hzm.1).2 hr
   have hmid_gt : radBound z < mid := by simp only [mid]; linarith
   have hmid_lt : mid < r := by simp only [mid]; linarith
   have hne_mid : mid ≠ ‖z‖ := by
     intro heq
     apply hint
     rw [interior_Ann hr]
     exact ⟨by rw [mem_ball, dist_zero_right, ← heq]; exact hmid_lt,
       ⟨hzm.1, by rw [← heq]; exact hmid_gt⟩⟩
   set v : ℂ := ((mid - ‖z‖) / ‖z‖) • z
   have hv_ne : v ≠ 0 := smul_ne_zero (div_ne_zero (sub_ne_zero.mpr hne_mid) hzpos.ne') hzm.1
   have hv_mem : v ∈ tangentConeAt ℂ (Ann r) z := by
     refine mem_tangentConeAt_of_seq atTop (fun n : ℕ => ((n + 2 : ℝ) : ℂ))
       (fun n : ℕ => (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ) * v) ?_ ?_ ?_
     · have h1 : Tendsto (fun n : ℕ => (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
         have hr1 : Tendsto (fun n : ℕ => (n + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
           tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
         have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
           simpa using continuous_ofReal.tendsto (0 : ℝ)
         exact hc.comp hr1
       simpa using h1.mul_const v
     · refine Eventually.of_forall fun n => ?_
       set s : ℝ := (n + 2 : ℝ)⁻¹
       have hs0 : 0 < s := inv_pos.mpr (by positivity)
       have hs1 : s < 1 := inv_lt_one_of_one_lt₀ (by linarith)
       have heq : z + (s : ℂ) * v = (((1 - s) * ‖z‖ + s * mid) / ‖z‖) • z := by
         simp only [v, real_smul]
         push_cast; field_simp [ofReal_ne_zero.mpr hzpos.ne']; ring
       rw [heq, mem_Ann_iff hr]
       have hρ_gt : radBound z < (1 - s) * ‖z‖ + s * mid := by nlinarith [hzm.2.1, hmid_gt]
       have hρ_lt : (1 - s) * ‖z‖ + s * mid < r := by nlinarith [hzm.2.2, hmid_lt]
       have hρ_pos : 0 < (1 - s) * ‖z‖ + s * mid := lt_trans (by linarith [(radBound_bounds hzm.1).1]) hρ_gt
       have hfac_pos : 0 < ((1 - s) * ‖z‖ + s * mid) / ‖z‖ := div_pos hρ_pos hzpos
       refine ⟨smul_ne_zero hfac_pos.ne' hzm.1, ?_, ?_⟩
       · rw [radBound_smul hfac_pos, norm_smul, norm_of_nonneg hfac_pos.le,
           div_mul_cancel₀ _ hzpos.ne']
         exact hρ_gt.le
       · rw [norm_smul, norm_of_nonneg hfac_pos.le, div_mul_cancel₀ _ hzpos.ne']
         exact hρ_lt.le
     · have hconst : (fun n : ℕ => (((n + 2 : ℝ) : ℂ) • ((((n + 2 : ℝ)⁻¹ : ℝ) : ℂ) * v))) = fun _ => v := by
         ext n
         have hne : ((n + 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
         simp only [smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity : (n + 2 : ℝ) ≠ 0),
           ofReal_one, one_mul]
       rw [hconst]; exact tendsto_const_nhds
   refine ⟨?_, subset_closure hz⟩
   have hspan : Submodule.span ℂ (tangentConeAt ℂ (Ann r) z) = ⊤ := by
     rw [Submodule.eq_top_iff']
     intro w
     have hw : w = (w / v) • v := by simp only [smul_eq_mul, div_mul_cancel₀ _ hv_ne]
     rw [hw]
     exact Submodule.smul_mem _ _ (Submodule.subset_span hv_mem)
   rw [hspan]
   exact dense_univ
lemma hasDerivAt_comp_real_complex {F : ℂ → ℂ} {α : ℝ → ℂ} {F' α' : ℂ} {u : ℝ}
   (hF : HasDerivAt F F' (α u)) (hα : HasDerivAt α α' u) :
   HasDerivAt (fun x : ℝ => F (α x)) (F' * α') u := by
 have h1 := (hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hα
 exact h1.congr_deriv (by simp [smul_eq_mul, mul_comm])
lemma exists_bound_deriv_rIn : ∃ Mr : ℝ, 0 ≤ Mr ∧ ∀ θ : ℝ, |deriv rIn θ| ≤ Mr := by
 have hderiv_rIn_cont : Continuous (deriv rIn) :=
   ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (contDiff_rIn.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).continuous
 rcases (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
     hderiv_rIn_cont.continuousOn with ⟨Mr0, hMr0⟩
 refine ⟨max Mr0 0, le_max_right _ _, fun θ => ?_⟩
 have hper : Periodic (deriv rIn) (2 * π) := fun x => by
   have h1 : deriv (fun y => rIn (y + 2 * π)) x = deriv rIn (x + 2 * π) :=
     deriv_comp_add_const rIn (2 * π) x
   have h2 : (fun y => rIn (y + 2 * π)) = rIn := funext rIn_periodic
   rw [h2] at h1; exact h1.symm
 set t := θ / (2 * π)
 have h1 := hper.int_mul (⌊t⌋ : ℤ) (2 * π * fract t)
 have hadd : 2 * π * fract t + (⌊t⌋ : ℤ) * (2 * π) = θ := by
   simp only [t, fract]; field_simp [pi_ne_zero]; ring
 rw [hadd] at h1; rw [h1]
 have hmem : 2 * π * fract t ∈ Icc (0 : ℝ) (2 * π) :=
   ⟨mul_nonneg (by positivity) (fract_nonneg t),
    by nlinarith [pi_pos, fract_lt_one t]⟩
 exact le_trans (by simpa [norm_eq_abs] using hMr0 _ hmem) (le_max_left _ _)
lemma ann_ξ_lipschitz {r : ℝ} (hr : 1 < r) {z₀ : ℂ} (hz₀ : z₀ ∈ Ann r) :
   ∃ Lξ : ℝ, 0 ≤ Lξ ∧ ∀ z ∈ ball z₀ (1 / 4),
     |(‖z‖ - radBound z) / (r - radBound z) - (‖z₀‖ - radBound z₀) / (r - radBound z₀)| ≤ Lξ * ‖z - z₀‖ := by
 have hz₀_mem := (mem_Ann_iff hr z₀).mp hz₀
 have hz₀_ge : (1 / 2 : ℝ) ≤ ‖z₀‖ := le_trans (radBound_bounds hz₀_mem.1).1 hz₀_mem.2.1
 let ξOf : ℂ → ℝ := fun z => (‖z‖ - radBound z) / (r - radBound z)
 have hnot0 : ∀ z ∈ closedBall z₀ (1 / 4), z ≠ 0 := fun z hz h0 => by
   rw [mem_closedBall, h0, dist_zero_left] at hz; linarith
 have hsm_norm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ => ‖z‖) ({0}ᶜ : Set ℂ) :=
   fun z hz => (contDiffAt_norm ℝ hz).contDiffWithinAt
 have hsm_rb : ContDiffOn ℝ (⊤ : ℕ∞) radBound ({0}ᶜ : Set ℂ) :=
   contDiff_rInCos.comp_contDiffOn
     (reCLM.contDiff.contDiffOn.div hsm_norm fun z hz => norm_ne_zero_iff.mpr hz)
 have hsm_ξ : ContDiffOn ℝ (⊤ : ℕ∞) ξOf ({0}ᶜ : Set ℂ) :=
   (hsm_norm.sub hsm_rb).div (contDiffOn_const.sub hsm_rb) fun z hz => by
     have := (radBound_bounds hz).2; linarith
 have hcont_fd : ContinuousOn (fderiv ℝ ξOf) (closedBall z₀ (1 / 4)) := by
   have hopen : IsOpen ({0}ᶜ : Set ℂ) := isOpen_ne
   have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ ξOf) ({0}ᶜ : Set ℂ) :=
     (hsm_ξ.fderivWithin hopen.uniqueDiffOn (by simp)).congr fun z hz =>
       (fderivWithin_of_isOpen hopen hz).symm
   exact h1.continuousOn.mono hnot0
 rcases (isCompact_closedBall z₀ (1 / 4)).exists_bound_of_continuousOn hcont_fd with ⟨M0, hM0⟩
 set M := max M0 0
 refine ⟨M, le_max_right _ _, fun z hz => ?_⟩
 have hlip := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
   (s := closedBall z₀ (1 / 4)) (f := ξOf) (f' := fderiv ℝ ξOf) (C := M)
   (fun x hx => (hsm_ξ.contDiffAt (isOpen_ne.mem_nhds (hnot0 x hx))).differentiableAt (by simp)
     |>.hasFDerivAt.hasFDerivWithinAt)
   (fun x hx => le_trans (hM0 x hx) (le_max_left _ _))
   (convex_closedBall z₀ (1 / 4)) (Metric.mem_closedBall_self (by norm_num))
   (ball_subset_closedBall hz)
 simpa [norm_eq_abs] using hlip
lemma ann_φ_lipschitz {z₀ : ℂ} (hz₀_ge : (1 / 2 : ℝ) ≤ ‖z₀‖)
   {z : ℂ} (hz : z ∈ ball z₀ (1 / 4)) :
   |arg (z / (z₀ / (‖z₀‖ : ℂ)))| ≤ 8 * ‖z - z₀‖ := by
 have hz₀_pos : 0 < ‖z₀‖ := by linarith
 have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp hz₀_pos
 set u₀ : ℂ := z₀ / (‖z₀‖ : ℂ)
 have hu₀_norm : ‖u₀‖ = 1 := by
   simp only [u₀, norm_div, norm_real, norm_of_nonneg hz₀_pos.le]
   exact div_self hz₀_pos.ne'
 set w : ℂ := z / u₀
 have hw_dist : ‖w - (‖z₀‖ : ℂ)‖ = ‖z - z₀‖ := by
   have h1 : w - (‖z₀‖ : ℂ) = (z - z₀) / u₀ := by
     simp only [w, u₀]
     have hnz : (‖z₀‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz₀_pos.ne'
     field_simp [hnz, hz₀_ne]
   rw [h1, norm_div, hu₀_norm, div_one]
 have hlt : ‖z - z₀‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hz
 have hw_re : (1 / 4 : ℝ) < w.re := by
   have h1 : |w.re - ‖z₀‖| ≤ ‖w - (‖z₀‖ : ℂ)‖ := by
     simpa using abs_re_le_norm (w - (‖z₀‖ : ℂ))
   linarith [(abs_le.mp h1).1]
 have hw_norm : (1 / 4 : ℝ) < ‖w‖ := lt_of_lt_of_le hw_re (Complex.re_le_norm w)
 have hw_im : |w.im| ≤ ‖z - z₀‖ := by
   have h1 := abs_im_le_norm (w - (‖z₀‖ : ℂ))
   simpa [hw_dist] using h1
 rw [Complex.arg_of_re_nonneg (by linarith)]
 have harcsin_le : ∀ y : ℝ, |y| ≤ 1 → |Real.arcsin y| ≤ 2 * |y| := fun y hy => by
   have h1 : 0 ≤ |Real.arcsin y| := abs_nonneg _
   have h2 : |Real.arcsin y| ≤ π / 2 := abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin y, Real.arcsin_le_pi_div_two y⟩
   have hmul := Real.mul_le_sin h1 h2
   have hsin_eq : Real.sin |Real.arcsin y| = |y| := by
     rcases le_total 0 y with hy0 | hy0
     · rw [abs_of_nonneg (Real.arcsin_nonneg.mpr hy0), abs_of_nonneg hy0, Real.sin_arcsin (by linarith) (abs_le.mp hy).2]
     · have harc : Real.arcsin y ≤ 0 := by rw [← Real.arcsin_zero]; exact Real.arcsin_le_arcsin hy0
       rw [abs_of_nonpos harc, Real.sin_neg, Real.sin_arcsin (abs_le.mp hy).1 (by linarith), abs_of_nonpos hy0]
   rw [hsin_eq] at hmul
   have h2pi : (1 / 2 : ℝ) ≤ 2 / π := by
     rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith [pi_lt_four]
   nlinarith
 have hw_pos : 0 < ‖w‖ := by linarith
 have hy1 : |w.im / ‖w‖| ≤ 1 := by
   rw [abs_div, abs_of_pos hw_pos, div_le_one hw_pos]
   exact abs_im_le_norm w
 have hdiv : |w.im / ‖w‖| ≤ 4 * ‖z - z₀‖ := by
   rw [abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
   nlinarith [norm_nonneg (z - z₀)]
 linarith [harcsin_le (w.im / ‖w‖) hy1]
lemma hasDerivWithinAt_Ann {r : ℝ} (hr : 1 < r) {F G : ℂ → ℂ}
   (hF_cont : ContinuousOn F (Ann r)) (hG_cont : ContinuousOn G (Ann r))
   (hFG : ∀ z ∈ interior (Ann r), HasDerivAt F (G z) z)
   {z₀ : ℂ} (hz₀ : z₀ ∈ Ann r) :
   HasDerivWithinAt F (G z₀) (Ann r) z₀ := by
 rw [hasDerivWithinAt_iff_tendsto]
 have hz₀_mem := (mem_Ann_iff hr z₀).mp hz₀
 have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_mem.1
 have hz₀_ge : (1 / 2 : ℝ) ≤ ‖z₀‖ := le_trans (radBound_bounds hz₀_mem.1).1 hz₀_mem.2.1
 let u₀ : ℂ := z₀ / (‖z₀‖ : ℂ)
 have hu₀_norm : ‖u₀‖ = 1 := by
   simp only [u₀, norm_div, norm_real, norm_of_nonneg hz₀_pos.le]
   exact div_self hz₀_pos.ne'
 have hu₀_ne : u₀ ≠ 0 := norm_pos_iff.mp (by rw [hu₀_norm]; norm_num)
 let θ₀ : ℝ := arg z₀
 have hu₀_exp : u₀ = exp ((θ₀ : ℂ) * I) := by
   simp only [u₀, θ₀]
   have h := norm_mul_exp_arg_mul_I z₀
   rw [div_eq_iff (ofReal_ne_zero.mpr hz₀_pos.ne'), mul_comm]; exact h.symm
 let ξOf : ℂ → ℝ := fun z => (‖z‖ - radBound z) / (r - radBound z)
 let φOf : ℂ → ℝ := fun z => arg (z / u₀)
 rcases ann_ξ_lipschitz hr hz₀ with ⟨Lξ, hLξ, hξ_bd⟩
 have hφ_lip : ∀ z ∈ ball z₀ (1 / 4), |φOf z| ≤ 8 * ‖z - z₀‖ :=
   fun z hz => ann_φ_lipschitz hz₀_ge hz
 have hderiv_rIn_cont : Continuous (deriv rIn) :=
   ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (contDiff_rIn.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).continuous
 rcases exists_bound_deriv_rIn with ⟨Mr, hMr_nn, hMr_all⟩
 set Cpath : ℝ := (r * Lξ + (Mr + r) * 8) + 1
 have hCpath_pos : 0 < Cpath := by positivity
 rw [Metric.tendsto_nhdsWithin_nhds]
 intro η hη
 have hG_at := Metric.continuousWithinAt_iff.mp (hG_cont z₀ hz₀) (η / (2 * Cpath)) (by positivity)
 rcases hG_at with ⟨δG, hδG, hδGp⟩
 set δ : ℝ := min (1 / 4) (δG / (2 * Cpath))
 have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hδG (by positivity))
 refine ⟨δ, hδ_pos, fun z hz_ann hz_dist => ?_⟩
 by_cases hzz₀ : z = z₀
 · subst hzz₀; simpa [dist_zero_right] using hη
 have hz_ball : z ∈ ball z₀ (1 / 4) :=
   lt_of_lt_of_le hz_dist (min_le_left _ _)
 have hz_mem := (mem_Ann_iff hr z).mp hz_ann
 set ξ₀ : ℝ := ξOf z₀
 set ξ₁ : ℝ := ξOf z
 set θ₁ : ℝ := θ₀ + φOf z
 have hξ_mem : ∀ w ∈ Ann r, ξOf w ∈ Icc (0 : ℝ) 1 := fun w hw => by
   have hwm := (mem_Ann_iff hr w).mp hw
   have hrb := (radBound_bounds hwm.1).2
   have hden : 0 < r - radBound w := by linarith
   exact ⟨div_nonneg (by linarith [hwm.2.1]) hden.le, (div_le_one hden).mpr (by linarith [hwm.2.2])⟩
 have hξ₀_mem : ξ₀ ∈ Icc (0 : ℝ) 1 := hξ_mem z₀ hz₀
 have hξ₁_mem : ξ₁ ∈ Icc (0 : ℝ) 1 := hξ_mem z hz_ann
 let ξP : ℝ → ℝ → ℝ := fun ε u => (1 - ε) * ((1 - u) * ξ₀ + u * ξ₁) + ε / 2
 let θP : ℝ → ℝ := fun u => θ₀ + u * φOf z
 let radP : ℝ → ℝ → ℝ := fun ε u => (1 - ξP ε u) * rIn (θP u) + ξP ε u * r
 let α : ℝ → ℝ → ℂ := fun ε u => (radP ε u : ℂ) * exp ((θP u : ℂ) * I)
 have hα_int : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ u ∈ Icc (0 : ℝ) 1, α ε u ∈ interior (Ann r) := by
   intro ε hε u hu
   have hξu_01 : 0 ≤ (1 - u) * ξ₀ + u * ξ₁ ∧ (1 - u) * ξ₀ + u * ξ₁ ≤ 1 := by
     constructor <;> nlinarith [hξ₀_mem.1, hξ₀_mem.2, hξ₁_mem.1, hξ₁_mem.2, hu.1, hu.2]
   have hξP_pos : 0 < ξP ε u := by simp only [ξP]; nlinarith [hε.1, hε.2, hξu_01.1]
   have hξP_lt1 : ξP ε u < 1 := by simp only [ξP]; nlinarith [hε.1, hε.2, hξu_01.2]
   have hrIn_lt : rIn (θP u) < r := lt_of_le_of_lt (rIn_le_one _) hr
   have hrad_gt : rIn (θP u) < radP ε u := by simp only [radP]; nlinarith [hrIn_lt]
   have hrad_lt : radP ε u < r := by simp only [radP]; nlinarith [hrIn_lt]
   have hrad_pos : 0 < radP ε u := lt_trans (rIn_pos _) hrad_gt
   rw [interior_Ann hr]
   have hnorm : ‖α ε u‖ = radP ε u := by
     simp only [α, norm_mul, norm_real, norm_of_nonneg hrad_pos.le,
       norm_exp_ofReal_mul_I, mul_one]
   have hne0 : α ε u ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact hrad_pos)
   have hrb_eq : radBound (α ε u) = rIn (θP u) := by
     rw [radBound_eq_rIn_arg hne0]
     have hcos : Real.cos (arg (α ε u)) = Real.cos (θP u) := by
       rw [cos_arg hne0, hnorm]
       simp only [α, exp_mul_I, mul_re, ofReal_re, ofReal_im,
         zero_mul, sub_zero, add_re, I_re, mul_zero, I_im, mul_one,
         cos_ofReal_re, sin_ofReal_im, sub_self, add_zero]
       rw [mul_div_cancel_left₀ _ hrad_pos.ne']
     simp only [rIn, g, hcos]
   exact ⟨by rw [mem_ball, dist_zero_right, hnorm]; exact hrad_lt,
     ⟨hne0, by rw [hrb_eq, hnorm]; exact hrad_gt⟩⟩
 let α' : ℝ → ℝ → ℂ := fun ε u =>
   ((((1 - ε) * (ξ₁ - ξ₀) * (r - rIn (θP u)) +
     (1 - ξP ε u) * deriv rIn (θP u) * φOf z : ℝ) : ℂ) +
     (radP ε u : ℂ) * ((φOf z : ℂ) * I)) * exp ((θP u : ℂ) * I)
 have hα_deriv : ∀ ε u, HasDerivAt (α ε) (α' ε u) u := by
   intro ε u
   have hdξ : HasDerivAt (ξP ε) ((1 - ε) * (ξ₁ - ξ₀)) u := by
     have h1 : HasDerivAt (fun x : ℝ => (1 - x) * ξ₀ + x * ξ₁) (ξ₁ - ξ₀) u := by
       have ha := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul_const ξ₀
       have hb := (hasDerivAt_id u).mul_const ξ₁
       exact (ha.add hb).congr_deriv (by ring)
     exact ((h1.const_mul (1 - ε)).add_const (ε / 2)).congr_deriv (by ring)
   have hdθ : HasDerivAt θP (φOf z) u := by
     have ha := ((hasDerivAt_id u).mul_const (φOf z)).const_add θ₀
     exact ha.congr_deriv (by ring)
   have hdrIn : HasDerivAt (fun x => rIn (θP x)) (deriv rIn (θP u) * φOf z) u :=
     (contDiff_rIn.differentiable (by simp) (θP u)).hasDerivAt.comp u hdθ
   have hdrad : HasDerivAt (radP ε)
       ((1 - ε) * (ξ₁ - ξ₀) * (r - rIn (θP u)) + (1 - ξP ε u) * deriv rIn (θP u) * φOf z) u := by
     have h1 := ((hasDerivAt_const u (1 : ℝ)).sub hdξ).mul hdrIn
     have h2 := hdξ.mul_const r
     refine (h1.add h2).congr_deriv ?_
     simp only [Pi.sub_apply, zero_sub]; ring
   have hdexp : HasDerivAt (fun x : ℝ => exp ((θP x : ℂ) * I))
       (exp ((θP u : ℂ) * I) * ((φOf z : ℂ) * I)) u :=
     (hdθ.ofReal_comp.mul_const I).cexp
   exact (hdrad.ofReal_comp.mul hdexp).congr_deriv (by simp only [α']; ring)
 have hα'_bound : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ u ∈ Icc (0 : ℝ) 1,
     ‖α' ε u‖ ≤ Cpath * ‖z - z₀‖ := by
   intro ε hε u hu
   have hξu_01 : 0 ≤ (1 - u) * ξ₀ + u * ξ₁ ∧ (1 - u) * ξ₀ + u * ξ₁ ≤ 1 := by
     constructor <;> nlinarith [hξ₀_mem.1, hξ₀_mem.2, hξ₁_mem.1, hξ₁_mem.2, hu.1, hu.2]
   have hξP_01 : 0 ≤ ξP ε u ∧ ξP ε u ≤ 1 := by
     constructor <;> (simp only [ξP]; nlinarith [hε.1, hε.2, hξu_01.1, hξu_01.2])
   have hrad_le : |radP ε u| ≤ r := by
     have hr1 := rIn_pos (θP u)
     have hr2 := rIn_le_one (θP u)
     rw [abs_of_nonneg (by simp only [radP]; nlinarith [hξP_01.1, hξP_01.2, hr])]
     simp only [radP]; nlinarith [hξP_01.1, hξP_01.2, hr]
   simp only [α', norm_mul, norm_exp_ofReal_mul_I, mul_one]
   have htri := norm_add_le
     (((1 - ε) * (ξ₁ - ξ₀) * (r - rIn (θP u)) + (1 - ξP ε u) * deriv rIn (θP u) * φOf z : ℝ) : ℂ)
     ((radP ε u : ℂ) * ((φOf z : ℂ) * I))
   have hterm1 : ‖(((1 - ε) * (ξ₁ - ξ₀) * (r - rIn (θP u)) +
       (1 - ξP ε u) * deriv rIn (θP u) * φOf z : ℝ) : ℂ)‖ ≤
       r * Lξ * ‖z - z₀‖ + Mr * 8 * ‖z - z₀‖ := by
     rw [norm_real, norm_eq_abs]
     have ha : |(1 - ε) * (ξ₁ - ξ₀) * (r - rIn (θP u))| ≤ r * Lξ * ‖z - z₀‖ := by
       rw [abs_mul, abs_mul, abs_of_pos (show 0 < 1 - ε by linarith [hε.2]),
         abs_of_pos (show 0 < r - rIn (θP u) by linarith [rIn_le_one (θP u), hr])]
       have h1 : |ξ₁ - ξ₀| ≤ Lξ * ‖z - z₀‖ := hξ_bd z hz_ball
       have h2 : r - rIn (θP u) ≤ r := by linarith [rIn_pos (θP u)]
       have h3 : 1 - ε ≤ 1 := by linarith [hε.1]
       calc (1 - ε) * |ξ₁ - ξ₀| * (r - rIn (θP u))
           ≤ 1 * (Lξ * ‖z - z₀‖) * r := by
             refine mul_le_mul (mul_le_mul h3 h1 (abs_nonneg _) zero_le_one) h2
               (by linarith [rIn_le_one (θP u), hr]) (by positivity)
         _ = r * Lξ * ‖z - z₀‖ := by ring
     have hb : |(1 - ξP ε u) * deriv rIn (θP u) * φOf z| ≤ Mr * 8 * ‖z - z₀‖ := by
       rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 - ξP ε u by linarith [hξP_01.2])]
       have h1 : |deriv rIn (θP u)| ≤ Mr := hMr_all (θP u)
       have h2 : |φOf z| ≤ 8 * ‖z - z₀‖ := hφ_lip z hz_ball
       have h3 : 1 - ξP ε u ≤ 1 := by linarith [hξP_01.1]
       have hMr0' : 0 ≤ Mr := hMr_nn
       calc (1 - ξP ε u) * |deriv rIn (θP u)| * |φOf z|
           ≤ 1 * Mr * (8 * ‖z - z₀‖) := by
             refine mul_le_mul (mul_le_mul h3 h1 (abs_nonneg _) zero_le_one) h2
               (abs_nonneg _) (by positivity)
         _ = Mr * 8 * ‖z - z₀‖ := by ring
     linarith [abs_add_le ((1 - ε) * (ξ₁ - ξ₀) * (r - rIn (θP u))) ((1 - ξP ε u) * deriv rIn (θP u) * φOf z)]
   have hterm2 : ‖(radP ε u : ℂ) * ((φOf z : ℂ) * I)‖ ≤ r * 8 * ‖z - z₀‖ := by
     rw [norm_mul, norm_mul, norm_real, norm_real, norm_I, mul_one,
       norm_eq_abs, norm_eq_abs]
     have h2 := hφ_lip z hz_ball
     calc |radP ε u| * |φOf z| ≤ r * (8 * ‖z - z₀‖) :=
           mul_le_mul hrad_le h2 (abs_nonneg _) (by linarith)
       _ = r * 8 * ‖z - z₀‖ := by ring
   simp only [Cpath]
   linarith [htri, hterm1, hterm2, norm_nonneg (z - z₀)]
 have hα0_eq : ∀ ε, α ε 0 = (((1 - ((1 - ε) * ξ₀ + ε / 2)) * rIn θ₀ + ((1 - ε) * ξ₀ + ε / 2) * r : ℝ) : ℂ) * u₀ := by
   intro ε; simp only [α, radP, ξP, θP, sub_zero, one_mul, zero_mul, add_zero, hu₀_exp]
 have hα0_lim : Tendsto (fun ε => α ε 0) (𝓝[>] (0 : ℝ)) (𝓝 z₀) := by
   have hcont : Continuous (fun ε : ℝ => α ε 0) := by
     have : (fun ε : ℝ => α ε 0) = fun ε =>
         (((1 - ((1 - ε) * ξ₀ + ε / 2)) * rIn θ₀ + ((1 - ε) * ξ₀ + ε / 2) * r : ℝ) : ℂ) * u₀ :=
       funext hα0_eq
     rw [this]; fun_prop
   have hat0 : α 0 0 = z₀ := by
     rw [hα0_eq]
     have hval : (1 - ((1 - 0) * ξ₀ + 0 / 2)) * rIn θ₀ + ((1 - 0) * ξ₀ + 0 / 2) * r = ‖z₀‖ := by
       have hrb : rIn θ₀ = radBound z₀ := (radBound_eq_rIn_arg hz₀_mem.1).symm
       have hden : r - radBound z₀ ≠ 0 := by linarith [(radBound_bounds hz₀_mem.1).2]
       simp only [ξ₀, ξOf, hrb]; field_simp [hden]; ring
     rw [hval]; simp only [u₀]
     exact mul_div_cancel₀ z₀ (ofReal_ne_zero.mpr hz₀_pos.ne')
   rw [← hat0]
   exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 have hα1_lim : Tendsto (fun ε => α ε 1) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
   have hcont : Continuous (fun ε : ℝ => α ε 1) := by
     simp only [α, radP, ξP, θP]; fun_prop
   have hat0 : α 0 1 = z := by
     simp only [α, radP, ξP, θP, sub_zero, one_mul, sub_self, zero_mul, zero_add]
     have hexp1 : exp (((θ₀ + φOf z : ℝ) : ℂ) * I) = z / (‖z‖ : ℂ) := by
       have h1 : exp (((θ₀ + φOf z : ℝ) : ℂ) * I) = u₀ * exp ((φOf z : ℂ) * I) := by
         rw [hu₀_exp, ← exp_add]; congr 1; push_cast; ring
       rw [h1]
       have hw : (‖z / u₀‖ : ℂ) * exp ((φOf z : ℂ) * I) = z / u₀ :=
         norm_mul_exp_arg_mul_I (z / u₀)
       have hnw : ‖z / u₀‖ = ‖z‖ := by rw [norm_div, hu₀_norm, div_one]
       rw [hnw] at hw
       have hnz : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_mem.1)
       have h2 : exp ((φOf z : ℂ) * I) = (z / u₀) / (‖z‖ : ℂ) := by
         rw [eq_div_iff hnz, mul_comm]; exact hw
       rw [h2]; field_simp [hu₀_ne, hnz]
     have hrb1 : rIn (θ₀ + φOf z) = radBound z := by
       rw [radBound_eq_rIn_arg hz_mem.1]
       have hcos : Real.cos (θ₀ + φOf z) = Real.cos (arg z) := by
         rw [cos_arg hz_mem.1]
         have hre := congrArg Complex.re hexp1
         rw [exp_mul_I] at hre
         simp only [add_re, cos_ofReal_re, mul_re, sin_ofReal_re,
           I_re, mul_zero, sin_ofReal_im, I_im, mul_one, sub_zero,
           add_zero, div_ofReal_re] at hre
         exact hre
       simp only [rIn, g, hcos]
     have hval : (1 - ξ₁) * rIn (θ₀ + φOf z) + ξ₁ * r = ‖z‖ := by
       have hden : r - radBound z ≠ 0 := by linarith [(radBound_bounds hz_mem.1).2]
       simp only [ξ₁, ξOf, hrb1]; field_simp [hden]; ring
     simp only [zero_div, add_zero]
     rw [hval, hexp1]
     exact mul_div_cancel₀ z (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_mem.1))
   rw [← hat0]
   exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 have hsmall_ε : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
     ‖F (α ε 1) - F (α ε 0) - G z₀ * (α ε 1 - α ε 0)‖ ≤ (η / 2) * ‖z - z₀‖ := by
   have hε_pos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) :=
     Ioo_mem_nhdsGT (by norm_num)
   have hα0_close : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), dist (α ε 0) z₀ < δG / 2 :=
     hα0_lim.eventually (Metric.ball_mem_nhds z₀ (half_pos hδG))
   filter_upwards [hε_pos, hα0_close] with ε hε hα0c
   have hα_close : ∀ u ∈ Icc (0 : ℝ) 1, dist (α ε u) z₀ < δG := fun u hu => by
     have hseg : ‖α ε u - α ε 0‖ ≤ Cpath * ‖z - z₀‖ := by
       have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (0 : ℝ) 1)
         (f := α ε) (f' := α' ε) (C := Cpath * ‖z - z₀‖)
         (fun x _ => (hα_deriv ε x).hasDerivWithinAt)
         (fun x hx => hα'_bound ε hε x hx)
         (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ hu
       have hu1 : |u - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hu.1]; exact hu.2
       have hnn : 0 ≤ Cpath * ‖z - z₀‖ := mul_nonneg hCpath_pos.le (norm_nonneg _)
       have h1 : ‖α ε u - α ε 0‖ ≤ Cpath * ‖z - z₀‖ * |u - 0| := by
         simpa [norm_eq_abs] using hlip
       nlinarith
     have hdist_z : ‖z - z₀‖ < δG / (2 * Cpath) := by
       have := lt_of_lt_of_le hz_dist (min_le_right _ _)
       rwa [dist_eq_norm] at this
     have h1 : Cpath * ‖z - z₀‖ < δG / 2 := by
       have h2 : Cpath * (δG / (2 * Cpath)) = δG / 2 := by field_simp [hCpath_pos.ne']
       nlinarith
     have htri := dist_triangle (α ε u) (α ε 0) z₀
     rw [dist_eq_norm (α ε u) (α ε 0)] at htri
     linarith
   have hftc_d : ∀ u ∈ uIcc (0 : ℝ) 1,
       HasDerivAt (fun x => F (α ε x) - G z₀ * α ε x) ((G (α ε u) - G z₀) * α' ε u) u := by
     intro u hu
     rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
     have h1 := hasDerivAt_comp_real_complex (hFG (α ε u) (hα_int ε hε u hu)) (hα_deriv ε u)
     have h2 := (hα_deriv ε u).const_mul (G z₀)
     exact (h1.sub h2).congr_deriv (by ring)
   have hcont_int : ContinuousOn (fun u => (G (α ε u) - G z₀) * α' ε u) (Icc 0 1) := by
     have hα_cont : Continuous (α ε) :=
       continuous_iff_continuousAt.mpr fun u => (hα_deriv ε u).continuousAt
     have hθ_cont : Continuous θP :=
       continuous_const.add (continuous_id.mul continuous_const)
     have hξ_cont : Continuous (ξP ε) :=
       (continuous_const.mul (((continuous_const.sub continuous_id).mul continuous_const).add
         (continuous_id.mul continuous_const))).add continuous_const
     have hrad_cont : Continuous (radP ε) :=
       ((continuous_const.sub hξ_cont).mul (contDiff_rIn.continuous.comp hθ_cont)).add
         (hξ_cont.mul continuous_const)
     have hα'_cont : Continuous (α' ε) := by
       have hre_cont : Continuous (fun u =>
           (1 - ε) * (ξ₁ - ξ₀) * (r - rIn (θP u)) + (1 - ξP ε u) * deriv rIn (θP u) * φOf z) :=
         (continuous_const.mul (continuous_const.sub (contDiff_rIn.continuous.comp hθ_cont))).add
           (((continuous_const.sub hξ_cont).mul (hderiv_rIn_cont.comp hθ_cont)).mul continuous_const)
       exact ((continuous_ofReal.comp hre_cont).add
         ((continuous_ofReal.comp hrad_cont).mul continuous_const)).mul
           (continuous_exp.comp ((continuous_ofReal.comp hθ_cont).mul continuous_const))
     have hG_comp : ContinuousOn (fun u => G (α ε u)) (Icc 0 1) :=
       hG_cont.comp hα_cont.continuousOn (fun u hu => interior_subset (hα_int ε hε u hu))
     exact (hG_comp.sub continuousOn_const).mul hα'_cont.continuousOn
   have hftc := integral_eq_sub_of_hasDerivAt hftc_d
     ((hcont_int.mono (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])).intervalIntegrable)
   have hlhs : (F (α ε 1) - G z₀ * α ε 1) - (F (α ε 0) - G z₀ * α ε 0) =
       F (α ε 1) - F (α ε 0) - G z₀ * (α ε 1 - α ε 0) := by ring
   rw [← hlhs, ← hftc]
   have hle := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
     (f := fun u => (G (α ε u) - G z₀) * α' ε u) (C := (η / (2 * Cpath)) * (Cpath * ‖z - z₀‖))
     fun u hu => by
       rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
       have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
       rw [norm_mul]
       have hG_bd : ‖G (α ε u) - G z₀‖ ≤ η / (2 * Cpath) := by
         have h := hδGp (interior_subset (hα_int ε hε u hu')) (hα_close u hu')
         rw [dist_eq_norm] at h
         exact le_of_lt h
       have hα'_bd : ‖α' ε u‖ ≤ Cpath * ‖z - z₀‖ := hα'_bound ε hε u hu'
       exact mul_le_mul hG_bd hα'_bd (norm_nonneg _) (by positivity)
   have hsimp : (η / (2 * Cpath)) * (Cpath * ‖z - z₀‖) * |1 - 0| = (η / 2) * ‖z - z₀‖ := by
     simp only [sub_zero, abs_one, mul_one]; field_simp [hCpath_pos.ne']
   linarith
 have hF0_lim : Tendsto (fun ε => F (α ε 0)) (𝓝[>] (0 : ℝ)) (𝓝 (F z₀)) := by
   refine (hF_cont z₀ hz₀).tendsto.comp ?_
   rw [tendsto_nhdsWithin_iff]
   exact ⟨hα0_lim, Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun ε hε =>
     interior_subset (hα_int ε hε 0 ⟨le_rfl, zero_le_one⟩)⟩
 have hF1_lim : Tendsto (fun ε => F (α ε 1)) (𝓝[>] (0 : ℝ)) (𝓝 (F z)) := by
   refine (hF_cont z hz_ann).tendsto.comp ?_
   rw [tendsto_nhdsWithin_iff]
   exact ⟨hα1_lim, Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun ε hε =>
     interior_subset (hα_int ε hε 1 ⟨zero_le_one, le_rfl⟩)⟩
 have hlim_norm : Tendsto (fun ε => ‖F (α ε 1) - F (α ε 0) - G z₀ * (α ε 1 - α ε 0)‖)
     (𝓝[>] (0 : ℝ)) (𝓝 ‖F z - F z₀ - G z₀ * (z - z₀)‖) :=
   ((hF1_lim.sub hF0_lim).sub (tendsto_const_nhds.mul (hα1_lim.sub hα0_lim))).norm
 have hle_final : ‖F z - F z₀ - G z₀ * (z - z₀)‖ ≤ (η / 2) * ‖z - z₀‖ :=
   le_of_tendsto hlim_norm hsmall_ε
 rw [dist_zero_right, norm_mul, norm_inv, norm_norm, norm_norm]
 have hnz : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzz₀)
 have hcomm : F z - F z₀ - (z - z₀) • G z₀ = F z - F z₀ - G z₀ * (z - z₀) := by
   simp [smul_eq_mul, mul_comm]
 rw [hcomm]
 calc ‖z - z₀‖⁻¹ * ‖F z - F z₀ - G z₀ * (z - z₀)‖
     ≤ ‖z - z₀‖⁻¹ * ((η / 2) * ‖z - z₀‖) := by nlinarith [inv_pos.mpr hnz]
   _ = η / 2 := by field_simp [hnz.ne']
   _ < η := half_lt_self hη
lemma contDiffOn_Ann_nat {r : ℝ} (hr : 1 < r) (F : ℕ → ℂ → ℂ)
   (hcont : ∀ k, ContinuousOn (F k) (Ann r))
   (hderiv : ∀ k, ∀ z ∈ interior (Ann r), HasDerivAt (F k) (F (k + 1) z) z)
   (n : ℕ) : ∀ k, ContDiffOn ℂ (n : WithTop ℕ∞) (F k) (Ann r) := by
 induction n with
 | zero => intro k; rw [Nat.cast_zero, contDiffOn_zero]; exact hcont k
 | succ n ih =>
   intro k
   rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_Ann hr)]
   refine ⟨fun z hz => (hasDerivWithinAt_Ann hr (hcont k) (hcont (k + 1)) (hderiv k) hz).differentiableWithinAt,
     by simp, ?_⟩
   have heq : Set.EqOn (fderivWithin ℂ (F k) (Ann r))
       (fun z => (ContinuousLinearMap.id ℂ ℂ).smulRight (F (k + 1) z)) (Ann r) := by
     intro z hz
     have hd := (hasDerivWithinAt_Ann hr (hcont k) (hcont (k + 1)) (hderiv k) hz).hasFDerivWithinAt
     rw [hd.fderivWithin (uniqueDiffOn_Ann hr z hz)]
     ext; simp
   refine ContDiffOn.congr ?_ heq
   have hlin : ContDiff ℂ (⊤ : ℕ∞) (fun w : ℂ => (ContinuousLinearMap.id ℂ ℂ).smulRight w) :=
     ((ContinuousLinearMap.smulRightL ℂ ℂ ℂ (ContinuousLinearMap.id ℂ ℂ)).contDiff)
   exact (hlin.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiffOn (ih (k + 1))
lemma contDiffOn_real_Ann_of_iterated_deriv {r : ℝ} (hr : 1 < r) (F : ℕ → ℂ → ℂ)
   (hcont : ∀ k, ContinuousOn (F k) (Ann r))
   (hderiv : ∀ k, ∀ z ∈ interior (Ann r), HasDerivAt (F k) (F (k + 1) z) z) :
   ContDiffOn ℝ (⊤ : ℕ∞) (F 0) (Ann r) := by
 have hc : ContDiffOn ℂ (⊤ : ℕ∞) (F 0) (Ann r) :=
   contDiffOn_infty.mpr fun n => contDiffOn_Ann_nat hr F hcont hderiv n 0
 exact hc.restrict_scalars ℝ
noncomputable def PolarCurve.iterDeriv (pc : PolarCurve) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
 | 0, φ => φ
 | k + 1, φ => fun t => deriv (pc.iterDeriv k φ) t / deriv pc.curve t
lemma PolarCurve.iterDeriv_smooth (pc : PolarCurve) {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
   ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (pc.iterDeriv k φ)
 | 0 => hφ
 | k + 1 => contDiff_cdiv_real (contDiff_deriv_infty (pc.iterDeriv_smooth hφ k))
     (contDiff_deriv_infty pc.curve_smooth) pc.deriv_curve_ne_zero
lemma PolarCurve.iterDeriv_periodic (pc : PolarCurve) {φ : ℝ → ℂ} (hφ : Periodic φ 1) :
   ∀ k : ℕ, Periodic (pc.iterDeriv k φ) 1
 | 0 => hφ
 | k + 1 => fun t => by
     simp only [PolarCurve.iterDeriv,
       periodic_deriv (pc.iterDeriv_periodic hφ k) t,
       periodic_deriv pc.curve_periodic t]
lemma PolarCurve.cauchyBdy_periodic (pc : PolarCurve) {φ : ℝ → ℂ} (hφ : Periodic φ 1) :
   Periodic (pc.cauchyBdy φ) 1 := fun s => by
 simp only [PolarCurve.cauchyBdy, pc.curve_periodic s, hφ s, periodic_deriv hφ s]
lemma PolarCurve.arg_curve_sub_int (pc : PolarCurve) (s : ℝ) :
   ∃ k : ℤ, arg (pc.curve s) / (2 * π) = s + (k : ℝ) := by
 have h1 : exp ((arg (pc.curve s) : ℂ) * I) =
     exp (2 * π * I * (s : ℂ)) := by
   have hnorm := norm_mul_exp_arg_mul_I (pc.curve s)
   rw [pc.norm_curve] at hnorm
   unfold PolarCurve.curve at hnorm
   exact mul_left_cancel₀ (ofReal_ne_zero.mpr (pc.rad_pos s).ne') hnorm
 rw [exp_eq_exp_iff_exists_int] at h1
 rcases h1 with ⟨k, hk⟩
 refine ⟨k, ?_⟩
 have him := congrArg Complex.im hk
 simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im,
   mul_one, mul_zero, zero_mul, add_zero, sub_zero, add_im, Complex.intCast_re,
   Complex.intCast_im, re_ofNat, im_ofNat] at him
 have hpi : 2 * π ≠ 0 := by positivity
 rw [div_eq_iff hpi]; linarith
lemma PolarCurve.tOf_curve_sub_int (pc : PolarCurve) (s₀ t : ℝ) :
   ∃ k : ℤ, s₀ + arg (pc.curve t / pc.curve s₀) / (2 * π) = t + (k : ℝ) := by
 set w : ℂ := pc.curve t / pc.curve s₀
 have hpos : 0 < ‖w‖ := by
   rw [norm_div, pc.norm_curve, pc.norm_curve]
   exact div_pos (pc.rad_pos t) (pc.rad_pos s₀)
 have hexp : exp ((arg w : ℂ) * I) =
     exp (2 * π * I * ((t - s₀ : ℝ) : ℂ)) := by
   have h1 := norm_mul_exp_arg_mul_I w
   have h2 : w = ((pc.rad t / pc.rad s₀ : ℝ) : ℂ) * exp (2 * π * I * ((t - s₀ : ℝ) : ℂ)) := by
     simp only [w, PolarCurve.curve]
     have hne : (pc.rad s₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pc.rad_pos s₀).ne'
     have hexp_sub : exp (2 * π * I * ((t - s₀ : ℝ) : ℂ)) =
         exp (2 * π * I * (t : ℂ)) / exp (2 * π * I * (s₀ : ℂ)) := by
       rw [← Complex.exp_sub]; congr 1; push_cast; ring
     rw [hexp_sub, Complex.ofReal_div]
     ring
   have hnw : ‖w‖ = pc.rad t / pc.rad s₀ := by
     simp only [w, norm_div, pc.norm_curve]
   rw [hnw] at h1
   exact mul_left_cancel₀ (ofReal_ne_zero.mpr (div_pos (pc.rad_pos t) (pc.rad_pos s₀)).ne') (h1.trans h2)
 rw [exp_eq_exp_iff_exists_int] at hexp
 rcases hexp with ⟨k, hk⟩
 refine ⟨k, ?_⟩
 have him := congrArg Complex.im hk
 simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im,
   mul_one, mul_zero, zero_mul, add_zero, sub_zero, add_im, Complex.intCast_re,
   Complex.intCast_im, re_ofNat, im_ofNat] at him
 have hpi : 2 * π ≠ 0 := by positivity
 have hdiv : arg w / (2 * π) = t - s₀ + (k : ℝ) := by
   rw [div_eq_iff hpi]; linarith
 linarith
open Classical in
noncomputable def PolarCurve.cauchyOutExt (pc : PolarCurve) (φ : ℝ → ℂ) (z : ℂ) : ℂ :=
 if z ∈ pc.outside then pc.cauchy φ z
 else pc.cauchyBdy φ (arg z / (2 * π))
open Classical in
noncomputable def PolarCurve.cauchyInExt (pc : PolarCurve) (φ : ℝ → ℂ) (z : ℂ) : ℂ :=
 if z ∈ pc.inside then pc.cauchy φ z
 else φ (arg z / (2 * π)) + pc.cauchyBdy φ (arg z / (2 * π))
lemma PolarCurve.cauchyOutExt_of_outside (pc : PolarCurve) (φ : ℝ → ℂ) {z : ℂ} (hz : z ∈ pc.outside) :
   pc.cauchyOutExt φ z = pc.cauchy φ z := by
 classical exact if_pos hz
lemma PolarCurve.cauchyOutExt_curve (pc : PolarCurve) {φ : ℝ → ℂ} (hφ : Periodic φ 1) (s : ℝ) :
   pc.cauchyOutExt φ (pc.curve s) = pc.cauchyBdy φ s := by
 classical
 have hnot : pc.curve s ∉ pc.outside := fun h => pc.curve_ne_of_mem_outside h s rfl
 rw [PolarCurve.cauchyOutExt, if_neg hnot]
 rcases pc.arg_curve_sub_int s with ⟨k, hk⟩
 rw [hk]
 simpa [mul_one] using (pc.cauchyBdy_periodic hφ).int_mul k s
lemma PolarCurve.cauchyInExt_of_inside (pc : PolarCurve) (φ : ℝ → ℂ) {z : ℂ} (hz : z ∈ pc.inside) :
   pc.cauchyInExt φ z = pc.cauchy φ z := by
 classical exact if_pos hz
lemma PolarCurve.cauchyInExt_curve (pc : PolarCurve) {φ : ℝ → ℂ} (hφ : Periodic φ 1) (s : ℝ) :
   pc.cauchyInExt φ (pc.curve s) = φ s + pc.cauchyBdy φ s := by
 classical
 have hnot : pc.curve s ∉ pc.inside := fun h => pc.curve_ne_of_mem_inside h s rfl
 rw [PolarCurve.cauchyInExt, if_neg hnot]
 rcases pc.arg_curve_sub_int s with ⟨k, hk⟩
 rw [hk]
 have h1 : φ (s + (k : ℝ)) = φ s := by simpa [mul_one] using hφ.int_mul k s
 have h2 : pc.cauchyBdy φ (s + (k : ℝ)) = pc.cauchyBdy φ s := by
   simpa [mul_one] using (pc.cauchyBdy_periodic hφ).int_mul k s
 rw [h1, h2]
lemma PolarCurve.continuousOn_cauchyOutExt (pc : PolarCurve) (hopen : IsOpen pc.outside)
   {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hφ_per : Periodic φ 1) :
   ContinuousOn (pc.cauchyOutExt φ) (pc.outside ∪ range pc.curve) := by
 intro z hz
 rcases hz with hz_out | ⟨s₀, rfl⟩
 · have heq : pc.cauchyOutExt φ =ᶠ[𝓝 z] pc.cauchy φ :=
     eventuallyEq_of_mem (hopen.mem_nhds hz_out) fun w hw => pc.cauchyOutExt_of_outside φ hw
   have hnot : z ∉ range pc.curve := by rintro ⟨t, ht⟩; exact pc.curve_ne_of_mem_outside hz_out t ht
   have hcont : ContinuousAt (pc.cauchy φ) z :=
     (pc.hasDerivAt_cauchy hφ.continuous hnot).continuousAt
   exact (hcont.congr heq.symm).continuousWithinAt
 · rw [ContinuousWithinAt, pc.cauchyOutExt_curve hφ_per s₀, nhdsWithin_union, tendsto_sup]
   constructor
   · refine (pc.tendsto_cauchy_outside hφ hφ_per s₀).congr' ?_
     exact eventually_nhdsWithin_of_forall fun w hw => (pc.cauchyOutExt_of_outside φ hw).symm
   · let tOf : ℂ → ℝ := fun w => s₀ + arg (w / pc.curve s₀) / (2 * π)
     have htOf : Tendsto tOf (𝓝 (pc.curve s₀)) (𝓝 s₀) := by
       have hdiv : Tendsto (fun w : ℂ => w / pc.curve s₀) (𝓝 (pc.curve s₀)) (𝓝 (1 : ℂ)) := by
         simpa [div_self (pc.curve_ne_zero s₀)] using
           (tendsto_id.div_const (pc.curve s₀) : Tendsto (fun w : ℂ => w / pc.curve s₀) (𝓝 (pc.curve s₀)) (𝓝 (pc.curve s₀ / pc.curve s₀)))
       have harg : Tendsto (fun w : ℂ => arg (w / pc.curve s₀)) (𝓝 (pc.curve s₀)) (𝓝 0) := by
         have h1 := (Complex.continuousAt_arg (by simp : (1 : ℂ) ∈ slitPlane)).tendsto.comp hdiv
         simpa [Complex.arg_one, comp_def] using h1
       simpa [tOf] using tendsto_const_nhds.add (harg.div_const (2 * π))
     have hcomp : Tendsto (fun w => pc.cauchyBdy φ (tOf w)) (𝓝[range pc.curve] (pc.curve s₀))
         (𝓝 (pc.cauchyBdy φ s₀)) :=
       ((pc.continuous_cauchyBdy hφ hφ_per).continuousAt.tendsto.comp htOf).mono_left nhdsWithin_le_nhds
     refine hcomp.congr' (eventually_nhdsWithin_of_forall ?_)
     rintro _ ⟨t, rfl⟩
     rw [pc.cauchyOutExt_curve hφ_per t]
     rcases pc.tOf_curve_sub_int s₀ t with ⟨k, hk⟩
     dsimp only [tOf]; rw [hk]
     simpa [mul_one] using (pc.cauchyBdy_periodic hφ_per).int_mul k t
lemma PolarCurve.continuousOn_cauchyInExt (pc : PolarCurve) (hopen : IsOpen pc.inside)
   {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hφ_per : Periodic φ 1) :
   ContinuousOn (pc.cauchyInExt φ) (pc.inside ∪ range pc.curve) := by
 intro z hz
 rcases hz with hz_in | ⟨s₀, rfl⟩
 · have heq : pc.cauchyInExt φ =ᶠ[𝓝 z] pc.cauchy φ :=
     eventuallyEq_of_mem (hopen.mem_nhds hz_in) fun w hw => pc.cauchyInExt_of_inside φ hw
   have hnot : z ∉ range pc.curve := by rintro ⟨t, ht⟩; exact pc.curve_ne_of_mem_inside hz_in t ht
   have hcont : ContinuousAt (pc.cauchy φ) z :=
     (pc.hasDerivAt_cauchy hφ.continuous hnot).continuousAt
   exact (hcont.congr heq.symm).continuousWithinAt
 · rw [ContinuousWithinAt, pc.cauchyInExt_curve hφ_per s₀, nhdsWithin_union, tendsto_sup]
   constructor
   · refine (pc.tendsto_cauchy_inside hφ hφ_per s₀).congr' ?_
     exact eventually_nhdsWithin_of_forall fun w hw => (pc.cauchyInExt_of_inside φ hw).symm
   · let tOf : ℂ → ℝ := fun w => s₀ + arg (w / pc.curve s₀) / (2 * π)
     have htOf : Tendsto tOf (𝓝 (pc.curve s₀)) (𝓝 s₀) := by
       have hdiv : Tendsto (fun w : ℂ => w / pc.curve s₀) (𝓝 (pc.curve s₀)) (𝓝 (1 : ℂ)) := by
         simpa [div_self (pc.curve_ne_zero s₀)] using
           (tendsto_id.div_const (pc.curve s₀) : Tendsto (fun w : ℂ => w / pc.curve s₀) (𝓝 (pc.curve s₀)) (𝓝 (pc.curve s₀ / pc.curve s₀)))
       have harg : Tendsto (fun w : ℂ => arg (w / pc.curve s₀)) (𝓝 (pc.curve s₀)) (𝓝 0) := by
         have h1 := (Complex.continuousAt_arg (by simp : (1 : ℂ) ∈ slitPlane)).tendsto.comp hdiv
         simpa [Complex.arg_one, comp_def] using h1
       simpa [tOf] using tendsto_const_nhds.add (harg.div_const (2 * π))
     have hcomp : Tendsto (fun w => φ (tOf w) + pc.cauchyBdy φ (tOf w))
         (𝓝[range pc.curve] (pc.curve s₀)) (𝓝 (φ s₀ + pc.cauchyBdy φ s₀)) :=
       (((hφ.continuous.add (pc.continuous_cauchyBdy hφ hφ_per)).continuousAt.tendsto).comp htOf).mono_left
         nhdsWithin_le_nhds
     refine hcomp.congr' (eventually_nhdsWithin_of_forall ?_)
     rintro _ ⟨t, rfl⟩
     rw [pc.cauchyInExt_curve hφ_per t]
     rcases pc.tOf_curve_sub_int s₀ t with ⟨k, hk⟩
     dsimp only [tOf]; rw [hk]
     have h1 : φ (t + (k : ℝ)) = φ t := by simpa [mul_one] using hφ_per.int_mul k t
     have h2 : pc.cauchyBdy φ (t + (k : ℝ)) = pc.cauchyBdy φ t := by
       simpa [mul_one] using (pc.cauchyBdy_periodic hφ_per).int_mul k t
     rw [h1, h2]
lemma Ann_subset_pcIn_outside_union_range {r : ℝ} (hr : 1 < r) :
   Ann r ⊆ pcIn.outside ∪ range pcIn.curve := by
 intro z hz
 have hzm := (mem_Ann_iff hr z).mp hz
 rcases eq_or_lt_of_le hzm.2.1 with heq | hlt
 · right
   rw [pcIn.mem_range_curve_iff]
   refine ⟨hzm.1, ?_⟩
   rw [← heq, radBound_eq_rIn_arg hzm.1]
   simp only [pcIn]; congr 1; field_simp [pi_ne_zero]
 · left; rw [pcIn_outside]; exact ⟨hzm.1, hlt⟩
lemma Ann_subset_pcOut_inside_union_range {r : ℝ} (hr : 1 < r) :
   Ann r ⊆ (pcOut r hr).inside ∪ range (pcOut r hr).curve := by
 intro z hz
 have hzm := (mem_Ann_iff hr z).mp hz
 rcases eq_or_lt_of_le hzm.2.2 with heq | hlt
 · right
   rw [(pcOut r hr).mem_range_curve_iff]
   exact ⟨hzm.1, heq⟩
 · left; rw [pcOut_inside]; simpa [mem_ball, dist_zero_right] using hlt
lemma contDiffOn_pcIn_cauchyOutExt {r : ℝ} (hr : 1 < r) {φ : ℝ → ℂ}
   (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_per : Periodic φ 1) :
   ContDiffOn ℝ (⊤ : ℕ∞) (pcIn.cauchyOutExt φ) (Ann r) := by
 let F : ℕ → ℂ → ℂ := fun k => pcIn.cauchyOutExt (pcIn.iterDeriv k φ)
 have hcont : ∀ k, ContinuousOn (F k) (Ann r) := fun k =>
   (pcIn.continuousOn_cauchyOutExt (by rw [pcIn_outside]; exact isOpen_DOut)
     ((pcIn.iterDeriv_smooth hφ k).of_le (by simp)) (pcIn.iterDeriv_periodic hφ_per k)).mono
       (Ann_subset_pcIn_outside_union_range hr)
 have hderiv : ∀ k, ∀ z ∈ interior (Ann r), HasDerivAt (F k) (F (k + 1) z) z := by
   intro k z hz
   have hz_out : z ∈ pcIn.outside := by
     rw [interior_Ann hr] at hz; rw [pcIn_outside]; exact hz.2
   have hnot : z ∉ range pcIn.curve := by
     rintro ⟨t, ht⟩; exact pcIn.curve_ne_of_mem_outside hz_out t ht
   have hd := pcIn.deriv_cauchy_eq_cauchy_deriv
     ((pcIn.iterDeriv_smooth hφ k).of_le (by simp)) (pcIn.iterDeriv_periodic hφ_per k) hnot
   have hd0 := (pcIn.hasDerivAt_cauchy (pcIn.iterDeriv_smooth hφ k).continuous hnot).differentiableAt.hasDerivAt
   rw [hd] at hd0
   have heq : F k =ᶠ[𝓝 z] pcIn.cauchy (pcIn.iterDeriv k φ) :=
     eventuallyEq_of_mem ((by rw [pcIn_outside]; exact isOpen_DOut : IsOpen pcIn.outside).mem_nhds hz_out)
       fun w hw => pcIn.cauchyOutExt_of_outside _ hw
   have hval : F (k + 1) z = pcIn.cauchy (fun t => deriv (pcIn.iterDeriv k φ) t / deriv pcIn.curve t) z :=
     pcIn.cauchyOutExt_of_outside _ hz_out
   rw [hval]
   exact hd0.congr_of_eventuallyEq heq
 exact contDiffOn_real_Ann_of_iterated_deriv hr F hcont hderiv
lemma contDiffOn_pcOut_cauchyInExt {r : ℝ} (hr : 1 < r) {φ : ℝ → ℂ}
   (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_per : Periodic φ 1) :
   ContDiffOn ℝ (⊤ : ℕ∞) ((pcOut r hr).cauchyInExt φ) (Ann r) := by
 let F : ℕ → ℂ → ℂ := fun k => (pcOut r hr).cauchyInExt ((pcOut r hr).iterDeriv k φ)
 have hcont : ∀ k, ContinuousOn (F k) (Ann r) := fun k =>
   ((pcOut r hr).continuousOn_cauchyInExt (by rw [pcOut_inside]; exact isOpen_ball)
     (((pcOut r hr).iterDeriv_smooth hφ k).of_le (by simp)) ((pcOut r hr).iterDeriv_periodic hφ_per k)).mono
       (Ann_subset_pcOut_inside_union_range hr)
 have hderiv : ∀ k, ∀ z ∈ interior (Ann r), HasDerivAt (F k) (F (k + 1) z) z := by
   intro k z hz
   have hz_in : z ∈ (pcOut r hr).inside := by
     rw [interior_Ann hr] at hz; rw [pcOut_inside]; exact hz.1
   have hnot : z ∉ range (pcOut r hr).curve := by
     rintro ⟨t, ht⟩; exact (pcOut r hr).curve_ne_of_mem_inside hz_in t ht
   have hd := (pcOut r hr).deriv_cauchy_eq_cauchy_deriv
     (((pcOut r hr).iterDeriv_smooth hφ k).of_le (by simp)) ((pcOut r hr).iterDeriv_periodic hφ_per k) hnot
   have hd0 := ((pcOut r hr).hasDerivAt_cauchy ((pcOut r hr).iterDeriv_smooth hφ k).continuous hnot).differentiableAt.hasDerivAt
   rw [hd] at hd0
   have heq : F k =ᶠ[𝓝 z] (pcOut r hr).cauchy ((pcOut r hr).iterDeriv k φ) :=
     eventuallyEq_of_mem ((by rw [pcOut_inside]; exact isOpen_ball : IsOpen (pcOut r hr).inside).mem_nhds hz_in)
       fun w hw => (pcOut r hr).cauchyInExt_of_inside _ hw
   have hval : F (k + 1) z = (pcOut r hr).cauchy (fun t => deriv ((pcOut r hr).iterDeriv k φ) t / deriv (pcOut r hr).curve t) z :=
     (pcOut r hr).cauchyInExt_of_inside _ hz_in
   rw [hval]
   exact hd0.congr_of_eventuallyEq heq
 exact contDiffOn_real_Ann_of_iterated_deriv hr F hcont hderiv
lemma norm_cauchy_le_of_large (pc : PolarCurve) {φ : ℝ → ℂ} (_hφ : Continuous φ)
   {M R : ℝ} (hR : ∀ t ∈ Icc (0 : ℝ) 1, pc.rad t ≤ R)
   (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖φ t * deriv pc.curve t‖ ≤ M)
   {z : ℂ} (hz : R < ‖z‖) :
   ‖pc.cauchy φ z‖ ≤ M / (2 * π * (‖z‖ - R)) := by
 unfold PolarCurve.cauchy
 rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, norm_real,
   norm_of_nonneg pi_pos.le, norm_I, mul_one]
 have hden : 0 < ‖z‖ - R := sub_pos.mpr hz
 have hle := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
   (f := fun t => φ t * deriv pc.curve t / (pc.curve t - z)) (C := M / (‖z‖ - R)) fun t ht => by
     rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
     have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
     rw [norm_div]
     have hsub : ‖z‖ - R ≤ ‖pc.curve t - z‖ := by
       have h1 := norm_sub_norm_le z (pc.curve t)
       rw [norm_sub_rev, pc.norm_curve] at h1
       linarith [hR t ht']
     exact div_le_div₀ (by linarith [hM t ht', norm_nonneg (φ t * deriv pc.curve t)])
       (hM t ht') hden hsub
 simp only [sub_zero, abs_one, mul_one] at hle
 have h2pi : 0 < 2 * π := by positivity
 calc (1 / (2 * π)) * ‖∫ t in (0 : ℝ)..1, φ t * deriv pc.curve t / (pc.curve t - z)‖
     ≤ (1 / (2 * π)) * (M / (‖z‖ - R)) :=
       mul_le_mul_of_nonneg_left hle (by positivity)
   _ = M / (2 * π * (‖z‖ - R)) := by field_simp [h2pi.ne', hden.ne']
lemma re_le_of_forall_mem_frontier_re_le {F : ℂ → ℂ} {U : Set ℂ} {M : ℝ}
   (hU : IsBounded U) (hF : DiffContOnCl ℂ F U)
   (hbdy : ∀ z ∈ frontier U, (F z).re ≤ M) :
   ∀ z ∈ closure U, (F z).re ≤ M := by
 intro z hz
 have hexp : DiffContOnCl ℂ (fun w => exp (F w)) U :=
   ⟨fun w hw => (hF.differentiableOn w hw).cexp, continuous_exp.comp_continuousOn hF.continuousOn⟩
 have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hU hexp (C := Real.exp M) (fun w hw => by
   rw [norm_exp]; exact exp_le_exp.mpr (hbdy w hw)) hz
 exact exp_le_exp.mp (by simpa [norm_exp] using hle)
lemma re_ge_of_forall_mem_frontier_re_ge {F : ℂ → ℂ} {U : Set ℂ} {M : ℝ}
   (hU : IsBounded U) (hF : DiffContOnCl ℂ F U)
   (hbdy : ∀ z ∈ frontier U, M ≤ (F z).re) :
   ∀ z ∈ closure U, M ≤ (F z).re := by
 have h := re_le_of_forall_mem_frontier_re_le hU hF.neg (M := -M) fun z hz => by
   simp only [Pi.neg_apply, neg_re]; linarith [hbdy z hz]
 intro z hz
 have h1 := h z hz; simp only [Pi.neg_apply, neg_re] at h1; linarith
lemma im_le_of_forall_mem_frontier_im_le {F : ℂ → ℂ} {U : Set ℂ} {M : ℝ}
   (hU : IsBounded U) (hF : DiffContOnCl ℂ F U)
   (hbdy : ∀ z ∈ frontier U, (F z).im ≤ M) :
   ∀ z ∈ closure U, (F z).im ≤ M := by
 have hF' : DiffContOnCl ℂ (fun z => -I * F z) U :=
   ⟨fun z hz => (differentiableWithinAt_const (-I)).mul (hF.differentiableOn z hz),
    continuousOn_const.mul hF.continuousOn⟩
 have h := re_le_of_forall_mem_frontier_re_le hU hF' (M := M) fun z hz => by
   simpa using hbdy z hz
 intro z hz; simpa using h z hz
lemma im_ge_of_forall_mem_frontier_im_ge {F : ℂ → ℂ} {U : Set ℂ} {M : ℝ}
   (hU : IsBounded U) (hF : DiffContOnCl ℂ F U)
   (hbdy : ∀ z ∈ frontier U, M ≤ (F z).im) :
   ∀ z ∈ closure U, M ≤ (F z).im := by
 have h := im_le_of_forall_mem_frontier_im_le hU hF.neg (M := -M) fun z hz => by
   simp only [Pi.neg_apply, neg_im]; linarith [hbdy z hz]
 intro z hz
 have h1 := h z hz; simp only [Pi.neg_apply, neg_im] at h1; linarith
lemma log_re_le_of_forall_mem_frontier_le {a M : ℝ} {F : ℂ → ℂ} {U : Set ℂ}
   (hU_open : IsOpen U) (hU_bdd : IsBounded U)
   (hU_ne0 : ∀ z ∈ closure U, z ≠ 0) (hF : DiffContOnCl ℂ F U)
   (hbdy : ∀ z ∈ frontier U, a * Real.log ‖z‖ + (F z).re ≤ M) :
   ∀ z ∈ closure U, a * Real.log ‖z‖ + (F z).re ≤ M := by
 intro z₁ hz₁
 by_contra hlt
 push Not at hlt
 let u : ℂ → ℝ := fun z => a * Real.log ‖z‖ + (F z).re
 have hu_cont : ContinuousOn u (closure U) :=
   (continuousOn_const.mul ((continuous_norm.continuousOn).log fun z hz =>
     norm_ne_zero_iff.mpr (hU_ne0 z hz))).add (continuous_re.comp_continuousOn hF.continuousOn)
 rcases hU_bdd.isCompact_closure.exists_isMaxOn ⟨z₁, hz₁⟩ hu_cont with ⟨z₀, hz₀_cl, hz₀_max⟩
 have hM_lt : M < u z₀ := lt_of_lt_of_le hlt (hz₀_max hz₁)
 have hz₀_U : z₀ ∈ U := by
   by_contra hnot
   have hfr : z₀ ∈ frontier U := ⟨hz₀_cl, by rwa [hU_open.interior_eq]⟩
   linarith [hbdy z₀ hfr]
 set V : Set ℂ := connectedComponentIn U z₀
 have hV_sub : V ⊆ U := connectedComponentIn_subset U z₀
 have hV_open : IsOpen V := hU_open.connectedComponentIn
 have hz₀_V : z₀ ∈ V := mem_connectedComponentIn hz₀_U
 have hV_pre : IsPreconnected V := isPreconnected_connectedComponentIn
 let S : Set ℂ := {z ∈ V | u z = u z₀}
 have hS_open : IsOpen S := by
   rw [Metric.isOpen_iff]
   intro w ⟨hwV, hwu⟩
   rcases Metric.isOpen_iff.mp hV_open w hwV with ⟨ρ₀, hρ₀, hball₀⟩
   have hw_ne0 : w ≠ 0 := hU_ne0 w (subset_closure (hV_sub hwV))
   set ρ : ℝ := min ρ₀ (‖w‖ / 2)
   have hρ_pos : 0 < ρ := lt_min hρ₀ (half_pos (norm_pos_iff.mpr hw_ne0))
   refine ⟨ρ, hρ_pos, fun z hz => ?_⟩
   have hzV : z ∈ V := hball₀ (ball_subset_ball (min_le_left _ _) hz)
   refine ⟨hzV, ?_⟩
   have hslit : ∀ ζ ∈ ball w ρ, ζ / w ∈ slitPlane := fun ζ hζ => by
     left
     have hdist : ‖ζ - w‖ < ‖w‖ / 2 := by
       have := lt_of_lt_of_le (mem_ball.mp hζ) (min_le_right _ _)
       rwa [dist_eq_norm] at this
     have hdiv : ‖ζ / w - 1‖ < 1 / 2 := by
       have heq : ζ / w - 1 = (ζ - w) / w := by field_simp [hw_ne0]
       rw [heq, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hw_ne0)]
       linarith
     have hre := (abs_le.mp (abs_re_le_norm (ζ / w - 1))).1
     simp only [sub_re, one_re] at hre
     linarith
   let H : ℂ → ℂ := fun ζ => exp ((a : ℂ) * Complex.log (ζ / w) + F ζ)
   have hH_diff : DifferentiableOn ℂ H (ball w ρ) := by
     intro ζ hζ
     have hlog : DifferentiableAt ℂ (fun ξ => Complex.log (ξ / w)) ζ := by
       change DifferentiableAt ℂ (Complex.log ∘ fun ξ => ξ / w) ζ
       exact (Complex.differentiableAt_log (hslit ζ hζ)).comp ζ (differentiableAt_id.div_const w)
     have hFζ : DifferentiableAt ℂ F ζ :=
       (hF.differentiableOn.differentiableAt (hU_open.mem_nhds (hV_sub (hball₀ (ball_subset_ball (min_le_left _ _) hζ)))))
     exact ((hlog.const_mul (a : ℂ)).add hFζ).cexp.differentiableWithinAt
   have hH_norm : ∀ ζ ∈ ball w ρ, ‖H ζ‖ = Real.exp (u ζ - a * Real.log ‖w‖) := fun ζ hζ => by
     have hζ_ne0 : ζ ≠ 0 := hU_ne0 ζ (subset_closure (hV_sub (hball₀ (ball_subset_ball (min_le_left _ _) hζ))))
     simp only [H, norm_exp, add_re, mul_re, ofReal_re,
       ofReal_im, zero_mul, sub_zero, Complex.log_re, norm_div,
       Real.log_div (norm_ne_zero_iff.mpr hζ_ne0) (norm_ne_zero_iff.mpr hw_ne0)]
     congr 1; simp only [u]; ring
   have hH_max : IsMaxOn (norm ∘ H) (ball w ρ) w := fun ζ hζ => by
     show ‖H ζ‖ ≤ ‖H w‖
     rw [hH_norm ζ hζ, hH_norm w (mem_ball_self hρ_pos)]
     have hle : u ζ ≤ u z₀ := hz₀_max (subset_closure (hV_sub (hball₀ (ball_subset_ball (min_le_left _ _) hζ))))
     exact exp_le_exp.mpr (by linarith)
   have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball w ρ).isPreconnected
     isOpen_ball hH_diff (mem_ball_self hρ_pos) hH_max hz
   have hnorm_eq := congrArg norm heq
   dsimp only [Function.const_apply] at hnorm_eq
   rw [hH_norm z hz, hH_norm w (mem_ball_self hρ_pos)] at hnorm_eq
   linarith [Real.exp_injective hnorm_eq]
 have hS_eq : V ⊆ S := by
   have hSc_open : IsOpen (V \ S) := by
     rw [show V \ S = V ∩ (u ⁻¹' ({u z₀}ᶜ)) by ext w; simp [S]]
     have huV : ContinuousOn u V := hu_cont.mono (hV_sub.trans subset_closure)
     exact huV.isOpen_inter_preimage hV_open isOpen_compl_singleton
   have hcov : V ⊆ S ∪ (V \ S) := fun w hw => by by_cases h : w ∈ S <;> simp [h, hw]
   have hdisj : Disjoint S (V \ S) := disjoint_sdiff_self_right
   rcases hV_pre.subset_or_subset hS_open hSc_open hdisj hcov with h1 | h2
   · exact h1
   · exfalso; exact (h2 hz₀_V).2 ⟨hz₀_V, rfl⟩
 have hu_clV : ∀ w ∈ closure V, u w = u z₀ := by
   intro w hw
   have hcl_sub : closure V ⊆ closure U := closure_mono hV_sub
   have h1 : Tendsto u (𝓝[V] w) (𝓝 (u w)) :=
     (hu_cont w (hcl_sub hw)).mono_left (nhdsWithin_mono w (hV_sub.trans subset_closure))
   have h2 : Tendsto u (𝓝[V] w) (𝓝 (u z₀)) :=
     tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hS_eq hy).2.symm)
   have : (𝓝[V] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw
   exact tendsto_nhds_unique h1 h2
 have hfr_sub : frontier V ⊆ frontier U := by
   intro w ⟨hw_cl, hw_notint⟩
   refine ⟨closure_mono hV_sub hw_cl, ?_⟩
   rw [hU_open.interior_eq]
   intro hwU
   rcases Metric.isOpen_iff.mp hU_open w hwU with ⟨ρ, hρ, hball⟩
   rcases Metric.mem_closure_iff.mp hw_cl ρ hρ with ⟨y, hyV, hyd⟩
   have hyB : y ∈ ball w ρ := by simpa [mem_ball, dist_comm] using hyd
   have hconn : IsPreconnected (V ∪ ball w ρ) :=
     hV_pre.union' ⟨y, hyV, hyB⟩ (convex_ball w ρ).isPreconnected
   have hsubU : V ∪ ball w ρ ⊆ U := Set.union_subset hV_sub hball
   have hB_sub : ball w ρ ⊆ V :=
     Set.subset_union_right.trans (hconn.subset_connectedComponentIn (Or.inl hz₀_V) hsubU)
   exact hw_notint (by rw [hV_open.interior_eq]; exact hB_sub (mem_ball_self hρ))
 have hfr_ne : (frontier V).Nonempty := by
   by_contra hemp
   rw [Set.not_nonempty_iff_eq_empty] at hemp
   have hV_cl : IsClosed V := by
     rw [← closure_subset_iff_isClosed]
     intro w hw
     by_contra hnot
     have : w ∈ frontier V := ⟨hw, by rwa [hV_open.interior_eq]⟩
     rw [hemp] at this; exact this
   have hclopen : IsClopen V := ⟨hV_cl, hV_open⟩
   rcases isClopen_iff.mp hclopen with h0 | huniv
   · rw [h0] at hz₀_V; exact hz₀_V
   · rcases hU_bdd.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
     have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ U := hV_sub (by rw [huniv]; trivial)
     have hle := hR hmem
     simp only [mem_closedBall, dist_zero_right, norm_real,
       norm_of_nonneg (by linarith [le_max_right R 0] : 0 ≤ max R 0 + 1)] at hle
     linarith [le_max_left R 0]
 rcases hfr_ne with ⟨w, hw⟩
 linarith [hu_clV w hw.1, hbdy w (hfr_sub hw)]
lemma log_re_ge_of_forall_mem_frontier_ge {a M : ℝ} {F : ℂ → ℂ} {U : Set ℂ}
   (hU_open : IsOpen U) (hU_bdd : IsBounded U)
   (hU_ne0 : ∀ z ∈ closure U, z ≠ 0) (hF : DiffContOnCl ℂ F U)
   (hbdy : ∀ z ∈ frontier U, M ≤ a * Real.log ‖z‖ + (F z).re) :
   ∀ z ∈ closure U, M ≤ a * Real.log ‖z‖ + (F z).re := by
 have h := log_re_le_of_forall_mem_frontier_le (a := -a) (M := -M) hU_open hU_bdd hU_ne0 hF.neg
   fun z hz => by simp only [Pi.neg_apply, neg_re]; linarith [hbdy z hz]
 intro z hz
 have h1 := h z hz
 simp only [Pi.neg_apply, neg_re] at h1
 linarith
lemma frontier_interior_Ann {r : ℝ} (hr : 1 < r) :
   frontier (interior (Ann r)) = range γIn ∪ sphere 0 r := by
 rw [frontier, closure_interior_Ann hr, interior_interior]
 ext z
 simp only [Set.mem_sdiff, mem_Ann_iff hr, interior_Ann hr, Set.mem_inter_iff, mem_ball,
   dist_zero_right, DOut, mem_ofPred_eq, Set.mem_union, mem_sphere]
 constructor
 · rintro ⟨⟨hne, hge, hle⟩, hnot⟩
   rcases eq_or_lt_of_le hge with h1 | h1
   · left
     rw [mem_range_γIn_iff]; exact ⟨hne, h1.symm⟩
   · right
     rcases eq_or_lt_of_le hle with h2 | h2
     · exact h2
     · exfalso; exact hnot ⟨h2, hne, h1⟩
 · rintro (⟨t, rfl⟩ | hsph)
   · have hrb : ‖γIn t‖ = radBound (γIn t) := ((mem_range_γIn_iff (γIn t)).mp ⟨t, rfl⟩).2
     refine ⟨⟨γIn_ne_zero t, hrb.symm.le, ?_⟩, fun h => by linarith [h.2.2]⟩
     rw [norm_γIn]; exact le_trans (rIn_le_one _) hr.le
   · have hne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hsph; linarith
     refine ⟨⟨hne, le_trans (radBound_bounds hne).2 (by linarith), hsph.le⟩, fun h => by linarith [h.1]⟩
lemma closure_DIn : closure DIn = DIn ∪ range γIn := by
 have hcl : IsClosed (DIn ∪ range γIn) := by
   have heq : DIn ∪ range γIn = DOutᶜ := by
     ext z
     have hc := congrArg (z ∈ ·) compl_range_γIn
     simp only [Set.mem_compl_iff, Set.mem_union] at hc ⊢
     constructor
     · rintro (hd | hr) hout
       · exact disjoint_left.mp disjoint_DIn_DOut hd hout
       · have : z ∈ DIn ∪ DOut := Or.inr hout
         rw [← compl_range_γIn] at this; exact this hr
     · intro hnout
       by_cases hr : z ∈ range γIn
       · exact Or.inr hr
       · left; rcases hc.mp hr with hd | hout; exact hd; exact absurd hout hnout
   rw [heq]; exact isOpen_DOut.isClosed_compl
 refine Set.Subset.antisymm (closure_minimal Set.subset_union_left hcl) ?_
 rintro z (hz | ⟨t, rfl⟩)
 · exact subset_closure hz
 · rw [Metric.mem_closure_iff]
   intro ε hε
   set s : ℝ := max (1 / 2) (1 - ε / (2 * (‖γIn t‖ + 1)))
   have hs_lt1 : s < 1 := max_lt (by norm_num) (by linarith [div_pos hε (by positivity : 0 < 2 * (‖γIn t‖ + 1))])
   have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
   have hrb : ‖γIn t‖ = radBound (γIn t) := ((mem_range_γIn_iff (γIn t)).mp ⟨t, rfl⟩).2
   refine ⟨s • γIn t, ?_, ?_⟩
   · right
     rw [radBound_smul hs_pos, norm_smul, norm_of_nonneg hs_pos.le, ← hrb]
     nlinarith [norm_pos_iff.mpr (γIn_ne_zero t)]
   · rw [dist_eq_norm, show γIn t - s • γIn t = (1 - s) • γIn t by rw [sub_smul, one_smul],
       norm_smul, norm_of_nonneg (by linarith)]
     have h1 : 1 - s ≤ ε / (2 * (‖γIn t‖ + 1)) := by linarith [le_max_right (1 / 2 : ℝ) (1 - ε / (2 * (‖γIn t‖ + 1)))]
     have hpos : 0 < ‖γIn t‖ + 1 := by positivity
     calc (1 - s) * ‖γIn t‖ ≤ (ε / (2 * (‖γIn t‖ + 1))) * ‖γIn t‖ := by nlinarith [norm_nonneg (γIn t)]
       _ ≤ (ε / (2 * (‖γIn t‖ + 1))) * (‖γIn t‖ + 1) := by nlinarith [div_pos hε (by positivity : 0 < 2 * (‖γIn t‖ + 1))]
       _ = ε / 2 := by field_simp [hpos.ne']
       _ < ε := half_lt_self hε
lemma frontier_DIn : frontier DIn = range γIn := by
 rw [frontier, closure_DIn, isOpen_DIn.interior_eq]
 ext z
 simp only [Set.mem_sdiff, Set.mem_union]
 constructor
 · rintro ⟨hz | hz, hnot⟩
   · exact absurd hz hnot
   · exact hz
 · rintro ⟨t, rfl⟩
   have hrb : ‖γIn t‖ = radBound (γIn t) := ((mem_range_γIn_iff (γIn t)).mp ⟨t, rfl⟩).2
   refine ⟨Or.inr ⟨t, rfl⟩, fun h => ?_⟩
   rcases h with h0 | hlt
   · exact γIn_ne_zero t h0
   · linarith
lemma isPreconnected_interior_Ann {r : ℝ} (hr : 1 < r) : IsPreconnected (interior (Ann r)) := by
 let midPt : ℝ → ℂ := fun θ => (((rIn θ + r) / 2 : ℝ) : ℂ) * exp ((θ : ℂ) * I)
 have hmid_mem : ∀ θ : ℝ, midPt θ ∈ interior (Ann r) := fun θ => by
   have hr1 := rIn_pos θ; have hr2 := rIn_le_one θ
   have hpos : 0 < (rIn θ + r) / 2 := by linarith
   have hnorm : ‖midPt θ‖ = (rIn θ + r) / 2 := by
     simp only [midPt, norm_mul, norm_real, norm_of_nonneg hpos.le,
       norm_exp_ofReal_mul_I, mul_one]
   have hne : midPt θ ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact hpos)
   have hrb : radBound (midPt θ) = rIn θ := by
     rw [radBound_eq_rIn_arg hne]
     have hcos : Real.cos (arg (midPt θ)) = Real.cos θ := by
       rw [cos_arg hne, hnorm]
       simp only [midPt, exp_mul_I, mul_re, ofReal_re, ofReal_im,
         zero_mul, sub_zero, add_re, I_re, mul_zero, I_im, mul_one,
         cos_ofReal_re, sin_ofReal_im, sub_self, add_zero]
       rw [mul_div_cancel_left₀ _ hpos.ne']
     simp only [rIn, g, hcos]
   rw [interior_Ann hr]
   exact ⟨by rw [mem_ball, dist_zero_right, hnorm]; linarith, ⟨hne, by rw [hrb, hnorm]; linarith⟩⟩
 have hpc : IsPathConnected (interior (Ann r)) := by
   refine ⟨midPt 0, hmid_mem 0, fun z hz => ?_⟩
   have hzm := (interior_Ann hr ▸ hz)
   have hne : z ≠ 0 := hzm.2.1
   have hlt_r : ‖z‖ < r := by simpa [mem_ball, dist_zero_right] using hzm.1
   have hgt_rb : radBound z < ‖z‖ := hzm.2.2
   set θ : ℝ := arg z
   have hjoin1 : JoinedIn (interior (Ann r)) (midPt 0) (midPt θ) := by
     refine ⟨⟨⟨fun t : unitInterval => midPt ((t : ℝ) * θ),
       ((continuous_ofReal.comp (((contDiff_rIn.continuous.add continuous_const).div_const 2).comp
         (continuous_subtype_val.mul continuous_const))).mul
         (continuous_exp.comp ((continuous_ofReal.comp
           (continuous_subtype_val.mul continuous_const)).mul continuous_const)))⟩,
       by simp, by simp⟩, fun t => hmid_mem _⟩
   have hjoin2 : JoinedIn (interior (Ann r)) (midPt θ) z := by
     have hmid_eq : midPt θ = (((rIn θ + r) / 2 / ‖z‖) : ℝ) • z := by
       have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hne
       have hexp := norm_mul_exp_arg_mul_I z
       simp only [midPt, θ, real_smul]
       have hnz : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
       calc (((rIn (arg z) + r) / 2 : ℝ) : ℂ) * exp ((arg z : ℂ) * I)
           = (((rIn (arg z) + r) / 2 / ‖z‖ : ℝ) : ℂ) * ((‖z‖ : ℂ) * exp ((arg z : ℂ) * I)) := by
             push_cast; field_simp [hnz]
         _ = (((rIn (arg z) + r) / 2 / ‖z‖ : ℝ) : ℂ) * z := by rw [hexp]
     refine ⟨⟨⟨fun t : unitInterval =>
         ((((1 - (t : ℝ)) * ((rIn θ + r) / 2) + (t : ℝ) * ‖z‖) / ‖z‖ : ℝ) : ℂ) * z,
       by fun_prop⟩, by simp [hmid_eq, real_smul],
       by simp [div_self (norm_ne_zero_iff.mpr hne)]⟩, fun t => ?_⟩
     have hrb_eq : rIn θ = radBound z := (radBound_eq_rIn_arg hne).symm
     have hρ_gt : radBound z < (1 - (t : ℝ)) * ((rIn θ + r) / 2) + (t : ℝ) * ‖z‖ := by
       have h1 : radBound z < (rIn θ + r) / 2 := by linarith [hrb_eq, (radBound_bounds hne).2, hr]
       by_cases ht1 : (t : ℝ) = 1
       · simp [ht1, hgt_rb]
       · have ht_lt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
         nlinarith [t.2.1, h1, hgt_rb]
     have hρ_lt : (1 - (t : ℝ)) * ((rIn θ + r) / 2) + (t : ℝ) * ‖z‖ < r := by
       have h1 : (rIn θ + r) / 2 < r := by linarith [rIn_le_one θ, hr]
       by_cases ht1 : (t : ℝ) = 1
       · simp [ht1, hlt_r]
       · have ht_lt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
         nlinarith [t.2.1, h1, hlt_r]
     have hρ_pos : 0 < (1 - (t : ℝ)) * ((rIn θ + r) / 2) + (t : ℝ) * ‖z‖ :=
       lt_trans (by linarith [(radBound_bounds hne).1]) hρ_gt
     have hfac_pos : 0 < ((1 - (t : ℝ)) * ((rIn θ + r) / 2) + (t : ℝ) * ‖z‖) / ‖z‖ :=
       div_pos hρ_pos (norm_pos_iff.mpr hne)
     rw [interior_Ann hr]
     change ((((1 - (t : ℝ)) * ((rIn θ + r) / 2) + (t : ℝ) * ‖z‖) / ‖z‖ : ℝ) : ℂ) * z ∈ _
     have hsm : ((((1 - (t : ℝ)) * ((rIn θ + r) / 2) + (t : ℝ) * ‖z‖) / ‖z‖ : ℝ) : ℂ) * z =
         (((1 - (t : ℝ)) * ((rIn θ + r) / 2) + (t : ℝ) * ‖z‖) / ‖z‖) • z := by simp [real_smul]
     rw [hsm]
     refine ⟨by rw [mem_ball, dist_zero_right, norm_smul, norm_of_nonneg hfac_pos.le,
           div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]; exact hρ_lt,
       ⟨smul_ne_zero hfac_pos.ne' hne, by
         rw [radBound_smul hfac_pos, norm_smul, norm_of_nonneg hfac_pos.le,
           div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]; exact hρ_gt⟩⟩
   exact hjoin1.trans hjoin2
 exact hpc.isConnected.isPreconnected
lemma evalPFun_KOp1 {r : ℝ} (hr : 1 < r) (x : BIEState) (s : ℝ) :
   evalPFun (KOp1 r hr x) s =
     -(1 / π) * (∫ t in (0 : ℝ)..1, KInIn s t * evalPFun x.1 t) +
     (1 / π) * (∫ t in (0 : ℝ)..1, KInOut r s t * evalPFun x.2.1 t) +
     2 * x.2.2 * Real.log ‖γIn s‖ := by
 change (-(1 / π)) * (intOp (fun p => KInIn p.1 p.2)
     KInIn_periodic_left KInIn_periodic_right contDiff_KInIn.continuous x.1) (s : AddCircle (1 : ℝ)) +
   (1 / π) * (intOp (fun p => KInOut r p.1 p.2)
     (KInOut_periodic_left r) (KInOut_periodic_right r) (contDiff_KInOut hr).continuous x.2.1) (s : AddCircle (1 : ℝ)) +
   (2 * x.2.2) * evalPFun logNormγInPFun s = _
 rw [intOp_apply, intOp_apply]
 have hlog : evalPFun logNormγInPFun s = Real.log ‖γIn s‖ := liftPFun_apply _ _ _ s
 rw [hlog]
lemma evalPFun_KOp2 {r : ℝ} (hr : 1 < r) (x : BIEState) (s : ℝ) :
   evalPFun (KOp2 r hr x) s =
     (∫ t in (0 : ℝ)..1, evalPFun x.2.1 t) -
     (1 / π) * (∫ t in (0 : ℝ)..1, KOutIn r s t * evalPFun x.1 t) +
     (2 * Real.log r) * x.2.2 := by
 change (∫ t in (0 : ℝ)..1, evalPFun x.2.1 t) * evalPFun constOnePFun s +
   (-(1 / π)) * (intOp (fun p => KOutIn r p.1 p.2)
     (KOutIn_periodic_left r) (KOutIn_periodic_right r) (contDiff_KOutIn hr).continuous x.1) (s : AddCircle (1 : ℝ)) +
   ((2 * Real.log r) * x.2.2) * evalPFun constOnePFun s = _
 rw [intOp_apply]
 have h1 : evalPFun constOnePFun s = 1 := liftPFun_apply _ _ _ s
 rw [h1]; ring
lemma smooth_of_id_add_KOp_eq {r c : ℝ} (hr : 1 < r) {x : BIEState}
   (hx : (ContinuousLinearMap.id ℝ BIEState + KOp r hr) x = (0, c • constOnePFun, 0)) :
   ContDiff ℝ (⊤ : ℕ∞) (evalPFun x.1) ∧
   ContDiff ℝ (⊤ : ℕ∞) (evalPFun x.2.1) ∧
   (∫ t in (0 : ℝ)..1, evalPFun x.1 t) = 0 := by
 have hx1 : ∀ s : ℝ, evalPFun x.1 s =
     (1 / π) * (∫ t in (0 : ℝ)..1, evalPFun x.1 t • KInIn s t) -
     (1 / π) * (∫ t in (0 : ℝ)..1, evalPFun x.2.1 t • KInOut r s t) -
     2 * x.2.2 * g (2 * π * s) := by
   intro s
   have h1 := congrArg (fun p : BIEState => evalPFun p.1 s) hx
   change evalPFun x.1 s + evalPFun (KOp1 r hr x) s = 0 at h1
   rw [evalPFun_KOp1 hr x s, norm_γIn, rIn, Real.log_exp] at h1
   have hc1 : (∫ t in (0 : ℝ)..1, KInIn s t * evalPFun x.1 t) =
       ∫ t in (0 : ℝ)..1, evalPFun x.1 t • KInIn s t := by
     congr 1; ext t; simp [smul_eq_mul, mul_comm]
   have hc2 : (∫ t in (0 : ℝ)..1, KInOut r s t * evalPFun x.2.1 t) =
       ∫ t in (0 : ℝ)..1, evalPFun x.2.1 t • KInOut r s t := by
     congr 1; ext t; simp [smul_eq_mul, mul_comm]
   rw [hc1, hc2] at h1; linarith
 have hx2 : ∀ s : ℝ, evalPFun x.2.1 s =
     (c - (∫ t in (0 : ℝ)..1, evalPFun x.2.1 t) - (2 * Real.log r) * x.2.2) +
     (1 / π) * (∫ t in (0 : ℝ)..1, evalPFun x.1 t • KOutIn r s t) := by
   intro s
   have h2 := congrArg (fun p : BIEState => evalPFun p.2.1 s) hx
   have h1 : evalPFun constOnePFun s = 1 := liftPFun_apply _ _ _ s
   change evalPFun x.2.1 s + evalPFun (KOp2 r hr x) s = c * evalPFun constOnePFun s at h2
   rw [evalPFun_KOp2 hr x s, h1] at h2
   have hc3 : (∫ t in (0 : ℝ)..1, KOutIn r s t * evalPFun x.1 t) =
       ∫ t in (0 : ℝ)..1, evalPFun x.1 t • KOutIn r s t := by
     congr 1; ext t; simp [smul_eq_mul, mul_comm]
   rw [hc3] at h2; linarith
 have hx3 : (∫ t in (0 : ℝ)..1, evalPFun x.1 t) = 0 := by
   have h3 := congrArg (fun p : BIEState => p.2.2) hx
   change x.2.2 + ((∫ t in (0 : ℝ)..1, evalPFun x.1 t) - x.2.2) = 0 at h3
   linarith
 refine ⟨?_, ?_, hx3⟩
 · rw [show evalPFun x.1 = fun s =>
       (1 / π) * (∫ t in (0 : ℝ)..1, evalPFun x.1 t • KInIn s t) -
       (1 / π) * (∫ t in (0 : ℝ)..1, evalPFun x.2.1 t • KInOut r s t) -
       2 * x.2.2 * g (2 * π * s) from funext hx1]
   have hI1 := contDiff_infty_intervalIntegral_smul (K := fun p => KInIn p.1 p.2) contDiff_KInIn (evalPFun_continuous x.1)
   have hI2 := contDiff_infty_intervalIntegral_smul (K := fun p => KInOut r p.1 p.2) (contDiff_KInOut hr) (evalPFun_continuous x.2.1)
   have hg : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => g (2 * π * s)) :=
     contDiff_g.comp (contDiff_const.mul contDiff_id)
   exact ((contDiff_const.mul hI1).sub (contDiff_const.mul hI2)).sub (contDiff_const.mul hg)
 · rw [show evalPFun x.2.1 = fun s =>
       (c - (∫ t in (0 : ℝ)..1, evalPFun x.2.1 t) - (2 * Real.log r) * x.2.2) +
       (1 / π) * (∫ t in (0 : ℝ)..1, evalPFun x.1 t • KOutIn r s t) from funext hx2]
   have hI3 := contDiff_infty_intervalIntegral_smul (K := fun p => KOutIn r p.1 p.2) (contDiff_KOutIn hr) (evalPFun_continuous x.1)
   exact contDiff_const.add (contDiff_const.mul hI3)
lemma γOut_ne_zero {r : ℝ} (hr : 0 < r) (t : ℝ) : γOut r t ≠ 0 :=
 norm_pos_iff.mp (by rw [norm_γOut hr.le]; exact hr)
lemma deriv_eq_zero_of_re_const {H : ℂ → ℂ} {U : Set ℂ} {C : ℝ}
   (hU : IsOpen U) (hH : DifferentiableOn ℂ H U) (hre : ∀ z ∈ U, (H z).re = C)
   {z : ℂ} (hz : z ∈ U) : deriv H z = 0 := by
 have hd : HasDerivAt H (deriv H z) z := (hH.differentiableAt (hU.mem_nhds hz)).hasDerivAt
 have h1 : HasDerivAt (fun t : ℝ => (H (z + (t : ℂ))).re) (deriv H z).re 0 := by
   have ha : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 :=
     (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z
   have hd' : HasDerivAt H (deriv H z) (z + ((0 : ℝ) : ℂ)) := by
     simpa only [ofReal_zero, add_zero] using hd
   have hc := hasDerivAt_comp_real_complex (α := fun t : ℝ => z + (t : ℂ)) hd' ha
   simpa [comp_def, mul_one] using reCLM.hasFDerivAt.comp_hasDerivAt 0 hc
 have heq1 : (fun t : ℝ => (H (z + (t : ℂ))).re) =ᶠ[𝓝 (0 : ℝ)] fun _ => C := by
   have hcont : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
   have hmem : (fun t : ℝ => z + (t : ℂ)) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
     hcont.preimage_mem_nhds (by simpa using hU.mem_nhds hz)
   exact Eventually.mono hmem fun t ht => hre _ ht
 have hre0 : (deriv H z).re = 0 :=
   h1.unique ((hasDerivAt_const (0 : ℝ) C).congr_of_eventuallyEq heq1)
 have h2 : HasDerivAt (fun t : ℝ => (H (z + (t : ℂ) * I)).re) (-(deriv H z).im) 0 := by
   have ha : HasDerivAt (fun t : ℝ => z + (t : ℂ) * I) I 0 := by
     simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add z
   have hd' : HasDerivAt H (deriv H z) (z + ((0 : ℝ) : ℂ) * I) := by
     simpa only [ofReal_zero, zero_mul, add_zero] using hd
   have hc := hasDerivAt_comp_real_complex (α := fun t : ℝ => z + (t : ℂ) * I) hd' ha
   simpa [comp_def] using reCLM.hasFDerivAt.comp_hasDerivAt 0 hc
 have heq2 : (fun t : ℝ => (H (z + (t : ℂ) * I)).re) =ᶠ[𝓝 (0 : ℝ)] fun _ => C := by
   have hcont : ContinuousAt (fun t : ℝ => z + (t : ℂ) * I) 0 := by fun_prop
   have hmem : (fun t : ℝ => z + (t : ℂ) * I) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
     hcont.preimage_mem_nhds (by simpa using hU.mem_nhds hz)
   exact Eventually.mono hmem fun t ht => hre _ ht
 have him0 : (deriv H z).im = 0 := by
   have h0 := h2.unique ((hasDerivAt_const (0 : ℝ) C).congr_of_eventuallyEq heq2)
   linarith
 exact Complex.ext hre0 him0
lemma deriv_eq_zero_of_im_const {H : ℂ → ℂ} {U : Set ℂ} {C : ℝ}
   (hU : IsOpen U) (hH : DifferentiableOn ℂ H U) (him : ∀ z ∈ U, (H z).im = C)
   {z : ℂ} (hz : z ∈ U) : deriv H z = 0 := by
 have hre : ∀ w ∈ U, (-I * H w).re = C := fun w hw => by simpa using him w hw
 have h0 := deriv_eq_zero_of_re_const hU (hH.const_mul (-I)) hre hz
 have hd : HasDerivAt (fun w => -I * H w) (-I * deriv H z) z :=
   (hH.differentiableAt (hU.mem_nhds hz)).hasDerivAt.const_mul (-I)
 rw [hd.deriv] at h0
 exact mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) (by simpa using h0)
noncomputable def bieHol (r : ℝ) (hr : 1 < r) (μ_in μ_out : ℝ → ℝ) (z : ℂ) : ℂ :=
 (pcOut r hr).cauchyInExt (fun t => (μ_out t : ℂ)) z -
 pcIn.cauchyOutExt (fun t => (μ_in t : ℂ)) z
lemma bieHol_re_γIn {r : ℝ} (hr : 1 < r) {x : BIEState}
   (hμ_in : ContDiff ℝ 1 (evalPFun x.1)) (s : ℝ) :
   x.2.2 * Real.log ‖γIn s‖ + (bieHol r hr (evalPFun x.1) (evalPFun x.2.1) (γIn s)).re =
     (1 / 2) * (evalPFun x.1 s + evalPFun (KOp1 r hr x) s) := by
 have hγIn_in : γIn s ∈ (pcOut r hr).inside := by
   rw [pcOut_inside, mem_ball, dist_zero_right, norm_γIn]
   exact lt_of_le_of_lt (rIn_le_one _) hr
 have hout : (pcOut r hr).cauchyInExt (fun t => (evalPFun x.2.1 t : ℂ)) (γIn s) =
     (pcOut r hr).cauchy (fun t => (evalPFun x.2.1 t : ℂ)) (γIn s) :=
   (pcOut r hr).cauchyInExt_of_inside _ hγIn_in
 have hout_re : ((pcOut r hr).cauchy (fun t => (evalPFun x.2.1 t : ℂ)) (γIn s)).re =
     (1 / (2 * π)) * ∫ t in (0 : ℝ)..1, KInOut r s t * evalPFun x.2.1 t := by
   unfold PolarCurve.cauchy
   have hre_div : ∀ w : ℂ, (1 / (2 * π * I) * w).re = (1 / (2 * π)) * w.im := fun w => by
     have h1 : (1 : ℂ) / (2 * π * I) = (-I) / (2 * π) := by
       field_simp [I_ne_zero, pi_ne_zero]; simp [I_sq]
     rw [h1]
     simp [div_eq_mul_inv, mul_re, ofReal_re, ofReal_im]
   rw [hre_div]
   have hint : IntervalIntegrable (fun t => (evalPFun x.2.1 t : ℂ) * deriv (pcOut r hr).curve t /
       ((pcOut r hr).curve t - γIn s)) volume 0 1 := by
     refine Continuous.intervalIntegrable ?_ 0 1
     refine ((continuous_ofReal.comp (evalPFun_continuous x.2.1)).mul
       (contDiff_deriv_infty (pcOut r hr).curve_smooth).continuous).div
       ((pcOut r hr).curve_smooth.continuous.sub continuous_const) fun t => ?_
     rw [pcOut_curve]; exact γOut_sub_γIn_ne_zero hr s t
   dsimp only
   rw [show (∫ t in (0 : ℝ)..1, (evalPFun x.2.1 t : ℂ) * deriv (pcOut r hr).curve t /
       ((pcOut r hr).curve t - γIn s)).im =
     imCLM (∫ t in (0 : ℝ)..1, (evalPFun x.2.1 t : ℂ) * deriv (pcOut r hr).curve t /
       ((pcOut r hr).curve t - γIn s)) from rfl,
     (imCLM.intervalIntegral_comp_comm hint).symm]
   congr 1; apply intervalIntegral.integral_congr; intro t _
   simp only [Complex.imCLM_apply, pcOut_curve, KInOut]
   rw [show (evalPFun x.2.1 t : ℂ) * deriv (γOut r) t / (γOut r t - γIn s) =
     (evalPFun x.2.1 t : ℂ) * (deriv (γOut r) t / (γOut r t - γIn s)) by ring]
   simp only [mul_im, ofReal_re, ofReal_im, mul_zero, add_zero, mul_comm]
 have hin : pcIn.cauchyOutExt (fun t => (evalPFun x.1 t : ℂ)) (γIn s) =
     pcIn.cauchyBdy (fun t => (evalPFun x.1 t : ℂ)) s :=
   pcIn.cauchyOutExt_curve (fun t => by simp [evalPFun_periodic x.1 t]) s
 have hin_re := pcIn_cauchyBdy_re hμ_in (evalPFun_periodic x.1) s
 rw [bieHol, sub_re, hout, hout_re, hin, hin_re, evalPFun_KOp1 hr x s]
 ring
lemma bieHol_re_γOut {r : ℝ} (hr : 1 < r) {x : BIEState}
   (hμ_out : ContDiff ℝ 1 (evalPFun x.2.1)) (s : ℝ) :
   x.2.2 * Real.log r + (bieHol r hr (evalPFun x.1) (evalPFun x.2.1) (γOut r s)).re =
     (1 / 2) * (evalPFun x.2.1 s + evalPFun (KOp2 r hr x) s) := by
 have hγOut_out : γOut r s ∈ pcIn.outside := by
   rw [pcIn_outside]; refine ⟨γOut_ne_zero (by linarith) s, ?_⟩
   rw [norm_γOut (by linarith)]; exact lt_of_le_of_lt (radBound_bounds (γOut_ne_zero (by linarith) s)).2 hr
 have hout : (pcOut r hr).cauchyInExt (fun t => (evalPFun x.2.1 t : ℂ)) (γOut r s) =
     (evalPFun x.2.1 s : ℂ) + (pcOut r hr).cauchyBdy (fun t => (evalPFun x.2.1 t : ℂ)) s :=
   (pcOut r hr).cauchyInExt_curve (fun t => by simp [evalPFun_periodic x.2.1 t]) s
 have hout_re := pcOut_cauchyBdy_re hr hμ_out (evalPFun_periodic x.2.1) s
 have hin : pcIn.cauchyOutExt (fun t => (evalPFun x.1 t : ℂ)) (γOut r s) =
     pcIn.cauchy (fun t => (evalPFun x.1 t : ℂ)) (γOut r s) :=
   pcIn.cauchyOutExt_of_outside _ hγOut_out
 have hin_re : (pcIn.cauchy (fun t => (evalPFun x.1 t : ℂ)) (γOut r s)).re =
     (1 / (2 * π)) * ∫ t in (0 : ℝ)..1, KOutIn r s t * evalPFun x.1 t := by
   unfold PolarCurve.cauchy
   have hre_div : ∀ w : ℂ, (1 / (2 * π * I) * w).re = (1 / (2 * π)) * w.im := fun w => by
     have h1 : (1 : ℂ) / (2 * π * I) = (-I) / (2 * π) := by
       field_simp [I_ne_zero, pi_ne_zero]; simp [I_sq]
     rw [h1]
     simp [div_eq_mul_inv, mul_re, ofReal_re, ofReal_im]
   rw [hre_div]
   have hint : IntervalIntegrable (fun t => (evalPFun x.1 t : ℂ) * deriv pcIn.curve t /
       (pcIn.curve t - γOut r s)) volume 0 1 := by
     refine Continuous.intervalIntegrable ?_ 0 1
     refine ((continuous_ofReal.comp (evalPFun_continuous x.1)).mul
       (contDiff_deriv_infty pcIn.curve_smooth).continuous).div
       (pcIn.curve_smooth.continuous.sub continuous_const) fun t => ?_
     rw [pcIn_curve]; exact γIn_sub_γOut_ne_zero hr s t
   dsimp only
   rw [show (∫ t in (0 : ℝ)..1, (evalPFun x.1 t : ℂ) * deriv pcIn.curve t /
       (pcIn.curve t - γOut r s)).im =
     imCLM (∫ t in (0 : ℝ)..1, (evalPFun x.1 t : ℂ) * deriv pcIn.curve t /
       (pcIn.curve t - γOut r s)) from rfl,
     (imCLM.intervalIntegral_comp_comm hint).symm]
   congr 1; apply intervalIntegral.integral_congr; intro t _
   simp only [Complex.imCLM_apply, pcIn_curve, KOutIn]
   rw [show (evalPFun x.1 t : ℂ) * deriv γIn t / (γIn t - γOut r s) =
     (evalPFun x.1 t : ℂ) * (deriv γIn t / (γIn t - γOut r s)) by ring]
   simp only [mul_im, ofReal_re, ofReal_im, mul_zero, add_zero, mul_comm]
 rw [bieHol, sub_re, hout, add_re, ofReal_re, hout_re, hin, hin_re, evalPFun_KOp2 hr x s]
 ring
lemma injective_id_add_KOp {r : ℝ} (hr : 1 < r) :
   Function.Injective (ContinuousLinearMap.id ℝ BIEState + KOp r hr) := by
 rw [injective_iff_map_eq_zero]
 intro x hx
 have hx' : (ContinuousLinearMap.id ℝ BIEState + KOp r hr) x = (0, (0 : ℝ) • constOnePFun, 0) := by
   rw [hx, zero_smul]; rfl
 rcases smooth_of_id_add_KOp_eq hr hx' with ⟨hμ1, hμ2, hmean1⟩
 let μ₁ : ℝ → ℝ := evalPFun x.1
 let μ₂ : ℝ → ℝ := evalPFun x.2.1
 let a : ℝ := x.2.2
 let F₀ : ℂ → ℂ := bieHol r hr μ₁ μ₂
 have hμ1c : ContDiff ℝ (⊤ : ℕ∞) (fun t => (μ₁ t : ℂ)) := ofRealCLM.contDiff.comp hμ1
 have hμ2c : ContDiff ℝ (⊤ : ℕ∞) (fun t => (μ₂ t : ℂ)) := ofRealCLM.contDiff.comp hμ2
 have hμ1_per : Periodic (fun t => (μ₁ t : ℂ)) 1 := fun t => by simp [μ₁, evalPFun_periodic x.1 t]
 have hμ2_per : Periodic (fun t => (μ₂ t : ℂ)) 1 := fun t => by simp [μ₂, evalPFun_periodic x.2.1 t]
 have hF₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) F₀ (Ann r) :=
   (contDiffOn_pcOut_cauchyInExt hr hμ2c hμ2_per).sub (contDiffOn_pcIn_cauchyOutExt hr hμ1c hμ1_per)
 have hF₀_diff : DifferentiableOn ℂ F₀ (interior (Ann r)) := by
   intro z hz
   have hz_in : z ∈ (pcOut r hr).inside := by rw [interior_Ann hr] at hz; rw [pcOut_inside]; exact hz.1
   have hz_out : z ∈ pcIn.outside := by rw [interior_Ann hr] at hz; rw [pcIn_outside]; exact hz.2
   have hnot1 : z ∉ range (pcOut r hr).curve := by rintro ⟨t, ht⟩; exact (pcOut r hr).curve_ne_of_mem_inside hz_in t ht
   have hnot2 : z ∉ range pcIn.curve := by rintro ⟨t, ht⟩; exact pcIn.curve_ne_of_mem_outside hz_out t ht
   have hd1 := ((pcOut r hr).hasDerivAt_cauchy hμ2c.continuous hnot1).congr_of_eventuallyEq
     (eventuallyEq_of_mem ((by rw [pcOut_inside]; exact isOpen_ball : IsOpen (pcOut r hr).inside).mem_nhds hz_in)
       fun w hw => (pcOut r hr).cauchyInExt_of_inside _ hw)
   have hd2 := (pcIn.hasDerivAt_cauchy hμ1c.continuous hnot2).congr_of_eventuallyEq
     (eventuallyEq_of_mem ((by rw [pcIn_outside]; exact isOpen_DOut : IsOpen pcIn.outside).mem_nhds hz_out)
       fun w hw => pcIn.cauchyOutExt_of_outside _ hw)
   exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
 have hF₀_dc : DiffContOnCl ℂ F₀ (interior (Ann r)) :=
   ⟨hF₀_diff, by rw [closure_interior_Ann hr]; exact hF₀_sm.continuousOn⟩
 have hbdy0 : ∀ z ∈ frontier (interior (Ann r)), a * Real.log ‖z‖ + (F₀ z).re = 0 := by
   intro z hz
   rw [frontier_interior_Ann hr] at hz
   rcases hz with ⟨s, rfl⟩ | hsph
   · have h := bieHol_re_γIn hr (hμ1.of_le (by simp)) s
     have h0 := congrArg (fun p : BIEState => evalPFun p.1 s) hx
     change evalPFun x.1 s + evalPFun (KOp1 r hr x) s = 0 at h0
     rw [h0] at h; linarith
   · rw [mem_sphere, dist_zero_right] at hsph
     have hne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hsph; linarith
     set s : ℝ := arg z / (2 * π)
     have hz_eq : γOut r s = z := by
       unfold γOut; rw [← hsph]
       have harg : 2 * π * I * (s : ℂ) = (arg z : ℂ) * I := by
         simp only [s]; push_cast; field_simp [pi_ne_zero]
       rw [harg]; exact norm_mul_exp_arg_mul_I z
     rw [← hz_eq, norm_γOut (by linarith)]
     have h := bieHol_re_γOut hr (hμ2.of_le (by simp)) s
     have h0 := congrArg (fun p : BIEState => evalPFun p.2.1 s) hx
     change evalPFun x.2.1 s + evalPFun (KOp2 r hr x) s = 0 at h0
     rw [h0] at h; linarith
 have hU_bdd : IsBounded (interior (Ann r)) :=
   isBounded_ball.subset (by rw [interior_Ann hr]; exact Set.inter_subset_left)
 have hU_ne0 : ∀ z ∈ closure (interior (Ann r)), z ≠ 0 := fun z hz => by
   rw [closure_interior_Ann hr] at hz; exact ((mem_Ann_iff hr z).mp hz).1
 have hu0 : ∀ z ∈ Ann r, a * Real.log ‖z‖ + (F₀ z).re = 0 := fun z hz => by
   have hz' : z ∈ closure (interior (Ann r)) := by rwa [closure_interior_Ann hr]
   exact le_antisymm
     (log_re_le_of_forall_mem_frontier_le isOpen_interior hU_bdd hU_ne0 hF₀_dc (fun w hw => (hbdy0 w hw).le) z hz')
     (log_re_ge_of_forall_mem_frontier_ge isOpen_interior hU_bdd hU_ne0 hF₀_dc (fun w hw => (hbdy0 w hw).ge) z hz')
 have hderiv_F₀ : ∀ z ∈ interior (Ann r), deriv F₀ z = -(a : ℂ) / z := by
   intro z₀ hz₀
   have hz₀_ne0 : z₀ ≠ 0 := hU_ne0 z₀ (subset_closure hz₀)
   rcases Metric.isOpen_iff.mp isOpen_interior z₀ hz₀ with ⟨ρ₀, hρ₀, hball₀⟩
   set ρ : ℝ := min ρ₀ (‖z₀‖ / 2)
   have hρ_pos : 0 < ρ := lt_min hρ₀ (half_pos (norm_pos_iff.mpr hz₀_ne0))
   have hslit : ∀ z ∈ ball z₀ ρ, z / z₀ ∈ slitPlane := fun z hz => by
     left
     have hdist : ‖z - z₀‖ < ‖z₀‖ / 2 := by
       have := lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _); rwa [dist_eq_norm] at this
     have hdiv : ‖z / z₀ - 1‖ < 1 / 2 := by
       rw [show z / z₀ - 1 = (z - z₀) / z₀ by field_simp [hz₀_ne0], norm_div,
         div_lt_iff₀ (norm_pos_iff.mpr hz₀_ne0)]; linarith
     have hre := (abs_le.mp (abs_re_le_norm (z / z₀ - 1))).1
     simp only [sub_re, one_re] at hre; linarith
   let H : ℂ → ℂ := fun z => (a : ℂ) * Complex.log (z / z₀) + F₀ z
   have hH_diff : DifferentiableOn ℂ H (ball z₀ ρ) := fun z hz => by
     have hlog : DifferentiableAt ℂ (fun ξ => Complex.log (ξ / z₀)) z := by
       change DifferentiableAt ℂ (Complex.log ∘ fun ξ => ξ / z₀) z
       exact (Complex.differentiableAt_log (hslit z hz)).comp z (differentiableAt_id.div_const z₀)
     have hFz : DifferentiableAt ℂ F₀ z :=
       hF₀_diff.differentiableAt (isOpen_interior.mem_nhds (hball₀ (ball_subset_ball (min_le_left _ _) hz)))
     exact ((hlog.const_mul (a : ℂ)).add hFz).differentiableWithinAt
   have hH_re : ∀ z ∈ ball z₀ ρ, (H z).re = -(a * Real.log ‖z₀‖) := fun z hz => by
     have hz_ann : z ∈ Ann r := interior_subset (hball₀ (ball_subset_ball (min_le_left _ _) hz))
     have hz_ne0 : z ≠ 0 := ((mem_Ann_iff hr z).mp hz_ann).1
     simp only [H, add_re, mul_re, ofReal_re, ofReal_im, zero_mul,
       sub_zero, Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hz_ne0) (norm_ne_zero_iff.mpr hz₀_ne0)]
     linarith [hu0 z hz_ann]
   have hd0 := deriv_eq_zero_of_re_const isOpen_ball hH_diff hH_re (mem_ball_self hρ_pos)
   have hlog_d : HasDerivAt (fun z => Complex.log (z / z₀)) (1 / z₀) z₀ := by
     have hd1 : HasDerivAt (fun z : ℂ => z / z₀) (1 / z₀) z₀ := (hasDerivAt_id z₀).div_const z₀
     simpa [div_self hz₀_ne0] using hd1.clog (by simp [div_self hz₀_ne0])
   have hH_d : HasDerivAt H ((a : ℂ) * (1 / z₀) + deriv F₀ z₀) z₀ :=
     (hlog_d.const_mul (a : ℂ)).add (hF₀_diff.differentiableAt (isOpen_interior.mem_nhds hz₀)).hasDerivAt
   rw [hH_d.deriv] at hd0
   linear_combination hd0
 have ha0 : a = 0 := by
   set ρ : ℝ := (1 + r) / 2
   have hρ_gt1 : 1 < ρ := by simp only [ρ]; linarith
   have hρ_ltr : ρ < r := by simp only [ρ]; linarith
   have hγρ_int : ∀ t : ℝ, γOut ρ t ∈ interior (Ann r) := fun t => by
     rw [interior_Ann hr]
     have hne := γOut_ne_zero (by linarith) t
     refine ⟨by rw [mem_ball, dist_zero_right, norm_γOut (by linarith)]; exact hρ_ltr,
       ⟨hne, by rw [norm_γOut (by linarith)]; exact lt_of_le_of_lt (radBound_bounds hne).2 hρ_gt1⟩⟩
   have hftc_d : ∀ t ∈ uIcc (0 : ℝ) 1,
       HasDerivAt (fun s => F₀ (γOut ρ s)) (-(a : ℂ) * (2 * π * I)) t := fun t _ => by
     have hdF : HasDerivAt F₀ (-(a : ℂ) / γOut ρ t) (γOut ρ t) := by
       rw [← hderiv_F₀ (γOut ρ t) (hγρ_int t)]
       exact (hF₀_diff.differentiableAt (isOpen_interior.mem_nhds (hγρ_int t))).hasDerivAt
     have hdγ : HasDerivAt (γOut ρ) (2 * π * I * γOut ρ t) t := by
       rw [← deriv_γOut ρ t]
       exact ((contDiff_γOut ρ).differentiable (by simp) t).hasDerivAt
     refine (hasDerivAt_comp_real_complex hdF hdγ).congr_deriv ?_
     have hne : γOut ρ t ≠ 0 := γOut_ne_zero (by linarith) t
     field_simp [hne]
   have hftc := integral_eq_sub_of_hasDerivAt hftc_d intervalIntegrable_const
   have hper : γOut ρ 1 = γOut ρ 0 := by simpa using γOut_periodic ρ 0
   rw [intervalIntegral.integral_const, hper, sub_self] at hftc
   simpa [pi_ne_zero, I_ne_zero] using hftc
 have hF₀_const : ∃ c₀ : ℂ, ∀ z ∈ Ann r, F₀ z = c₀ := by
   obtain ⟨c₀, hc₀⟩ := isOpen_interior.exists_is_const_of_deriv_eq_zero (isPreconnected_interior_Ann hr)
     hF₀_diff fun z hz => by rw [hderiv_F₀ z hz, ha0]; simp
   refine ⟨c₀, fun z hz => ?_⟩
   have hz_cl : z ∈ closure (interior (Ann r)) := by rwa [closure_interior_Ann hr]
   have h1 : Tendsto F₀ (𝓝[interior (Ann r)] z) (𝓝 (F₀ z)) :=
     (hF₀_sm.continuousOn z hz).mono_left (nhdsWithin_mono z interior_subset)
   have h2 : Tendsto F₀ (𝓝[interior (Ann r)] z) (𝓝 c₀) :=
     tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w hw => (hc₀ w hw).symm)
   have : (𝓝[interior (Ann r)] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
   exact tendsto_nhds_unique h1 h2
 rcases hF₀_const with ⟨c₀, hc₀⟩
 let G_out : ℂ → ℂ := fun z =>
   (pcOut r hr).cauchyOutExt (fun t => (μ₂ t : ℂ)) z - pcIn.cauchyOutExt (fun t => (μ₁ t : ℂ)) z
 have hG_out_im : ∀ z ∈ sphere (0 : ℂ) r, (G_out z).im = c₀.im := by
   intro z hz
   rw [mem_sphere, dist_zero_right] at hz
   have hne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
   set s : ℝ := arg z / (2 * π)
   have hz_eq : γOut r s = z := by
     unfold γOut; rw [← hz]
     have harg : 2 * π * I * (s : ℂ) = (arg z : ℂ) * I := by
       simp only [s]; push_cast; field_simp [pi_ne_zero]
     rw [harg]; exact norm_mul_exp_arg_mul_I z
   have hdiff : F₀ (γOut r s) - G_out (γOut r s) = (μ₂ s : ℂ) := by
     simp only [F₀, bieHol, G_out, ← pcOut_curve r hr,
       (pcOut r hr).cauchyInExt_curve hμ2_per s, (pcOut r hr).cauchyOutExt_curve hμ2_per s]
     ring
   have hz_ann : z ∈ Ann r := by
     rw [mem_Ann_iff hr]; exact ⟨hne, by rw [hz]; exact le_trans (radBound_bounds hne).2 hr.le, hz.le⟩
   rw [← hz_eq]
   have h1 : G_out (γOut r s) = c₀ - (μ₂ s : ℂ) := by
     have hc := hc₀ (γOut r s) (by rwa [hz_eq]); linear_combination -hdiff + hc
   rw [h1]; simp
 have hG_out_lim : Tendsto (fun w : ℂ => G_out (((r ^ 2 : ℝ) : ℂ) / w)) (𝓝[≠] 0) (𝓝 0) := by
   have hM2 : ∃ M2 : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ‖(μ₂ t : ℂ) * deriv (pcOut r hr).curve t‖ ≤ M2 := by
     rcases isCompact_Icc.exists_bound_of_continuousOn
       ((hμ2c.continuous.mul (contDiff_deriv_infty (pcOut r hr).curve_smooth).continuous).continuousOn) with ⟨M2, hM2⟩
     exact ⟨max M2 0, fun t ht => le_trans (hM2 t ht) (le_max_left _ _)⟩
   have hM1 : ∃ M1 : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ‖(μ₁ t : ℂ) * deriv pcIn.curve t‖ ≤ M1 := by
     rcases isCompact_Icc.exists_bound_of_continuousOn
       ((hμ1c.continuous.mul (contDiff_deriv_infty pcIn.curve_smooth).continuous).continuousOn) with ⟨M1, hM1⟩
     exact ⟨max M1 0, fun t ht => le_trans (hM1 t ht) (le_max_left _ _)⟩
   rcases hM2 with ⟨M2, hM2⟩; rcases hM1 with ⟨M1, hM1⟩
   rw [Metric.tendsto_nhdsWithin_nhds]
   intro ε hε
   set M := max M1 0 + max M2 0 + 1
   set R0 : ℝ := r + M / (π * ε) + 1
   set δ : ℝ := min (r / 2) (r ^ 2 / R0)
   have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
   refine ⟨δ, hδ_pos, fun w hw_ne hw_d => ?_⟩
   rw [dist_zero_right] at hw_d ⊢
   have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
   have hzw_gt : R0 < ‖((r ^ 2 : ℝ) : ℂ) / w‖ := by
     rw [norm_div, norm_real, norm_of_nonneg (by positivity), lt_div_iff₀ hw_pos]
     have h1 : ‖w‖ < r ^ 2 / R0 := lt_of_lt_of_le hw_d (min_le_right _ _)
     have h2 := (lt_div_iff₀ (by positivity : 0 < R0)).mp h1
     linarith
   have hgt_r : r < ‖((r ^ 2 : ℝ) : ℂ) / w‖ := by linarith [show 0 < M / (π * ε) by positivity]
   set z : ℂ := ((r ^ 2 : ℝ) : ℂ) / w
   have hz_out2 : z ∈ (pcOut r hr).outside := by rw [pcOut_outside]; exact hgt_r
   have hz_out1 : z ∈ pcIn.outside := by
     rw [pcIn_outside]; refine ⟨norm_pos_iff.mp (by linarith), ?_⟩
     exact lt_of_le_of_lt (radBound_bounds (norm_pos_iff.mp (by linarith))).2 (by linarith)
   have hGeq : G_out z = (pcOut r hr).cauchy (fun t => (μ₂ t : ℂ)) z - pcIn.cauchy (fun t => (μ₁ t : ℂ)) z := by
     simp only [G_out, (pcOut r hr).cauchyOutExt_of_outside _ hz_out2, pcIn.cauchyOutExt_of_outside _ hz_out1]
   rw [hGeq]
   have hb2 := norm_cauchy_le_of_large (pcOut r hr) hμ2c.continuous (R := r)
     (fun t _ => le_rfl) hM2 hgt_r
   have hb1 := norm_cauchy_le_of_large pcIn hμ1c.continuous (R := r)
     (fun t _ => le_trans (rIn_le_one _) hr.le) hM1 hgt_r
   have hden_ge : M / (π * ε) < ‖z‖ - r := by linarith
   have htri := norm_sub_le ((pcOut r hr).cauchy (fun t => (μ₂ t : ℂ)) z) (pcIn.cauchy (fun t => (μ₁ t : ℂ)) z)
   have h2pi_pos : 0 < 2 * π * (‖z‖ - r) := by positivity
   have hsum : (M2 + M1) / (2 * π * (‖z‖ - r)) < ε := by
     rw [div_lt_iff₀ h2pi_pos]
     have hM_ge : M2 + M1 ≤ M := by simp only [M]; linarith [le_max_left M1 0, le_max_left M2 0]
     have hmul := (div_lt_iff₀ (by positivity : 0 < π * ε)).mp hden_ge
     nlinarith [pi_pos, hε]
   linarith [show M2 / (2 * π * (‖z‖ - r)) + M1 / (2 * π * (‖z‖ - r)) =
     (M2 + M1) / (2 * π * (‖z‖ - r)) by ring]
 let H : ℂ → ℂ := fun w => if w = 0 then 0 else G_out (((r ^ 2 : ℝ) : ℂ) / w)
 have hG_out_cont : ContinuousOn G_out {z : ℂ | r ≤ ‖z‖} := by
   have h1 := (pcOut r hr).continuousOn_cauchyOutExt
     (by rw [pcOut_outside]; exact isOpen_lt continuous_const continuous_norm)
     (hμ2c.of_le (by simp)) hμ2_per
   have h2 := pcIn.continuousOn_cauchyOutExt (by rw [pcIn_outside]; exact isOpen_DOut)
     (hμ1c.of_le (by simp)) hμ1_per
   have hsub1 : {z : ℂ | r ≤ ‖z‖} ⊆ (pcOut r hr).outside ∪ range (pcOut r hr).curve := fun z hz => by
     have hzr : r ≤ ‖z‖ := hz
     rcases eq_or_lt_of_le hzr with h | h
     · right; rw [(pcOut r hr).mem_range_curve_iff]
       exact ⟨norm_pos_iff.mp (by linarith), h.symm⟩
     · left; rw [pcOut_outside]; exact h
   have hsub2 : {z : ℂ | r ≤ ‖z‖} ⊆ pcIn.outside ∪ range pcIn.curve := fun z hz => by
     have hzr : r ≤ ‖z‖ := hz
     left; rw [pcIn_outside]
     have hne : z ≠ 0 := norm_pos_iff.mp (by linarith)
     exact ⟨hne, lt_of_le_of_lt (radBound_bounds hne).2 (by linarith)⟩
   exact (h1.mono hsub1).sub (h2.mono hsub2)
 have hG_out_diff : DifferentiableOn ℂ G_out {z : ℂ | r < ‖z‖} := by
   intro z hz
   have hzr : r < ‖z‖ := hz
   have hz_out2 : z ∈ (pcOut r hr).outside := by rw [pcOut_outside]; exact hzr
   have hz_out1 : z ∈ pcIn.outside := by
     rw [pcIn_outside]; have hne : z ≠ 0 := norm_pos_iff.mp (by linarith)
     exact ⟨hne, lt_of_le_of_lt (radBound_bounds hne).2 (by linarith)⟩
   have hnot2 : z ∉ range (pcOut r hr).curve := by rintro ⟨t, ht⟩; exact (pcOut r hr).curve_ne_of_mem_outside hz_out2 t ht
   have hnot1 : z ∉ range pcIn.curve := by rintro ⟨t, ht⟩; exact pcIn.curve_ne_of_mem_outside hz_out1 t ht
   have hd2 := ((pcOut r hr).hasDerivAt_cauchy hμ2c.continuous hnot2).congr_of_eventuallyEq
     (eventuallyEq_of_mem ((by rw [pcOut_outside]; exact isOpen_lt continuous_const continuous_norm : IsOpen (pcOut r hr).outside).mem_nhds hz_out2)
       fun w hw => (pcOut r hr).cauchyOutExt_of_outside _ hw)
   have hd1 := (pcIn.hasDerivAt_cauchy hμ1c.continuous hnot1).congr_of_eventuallyEq
     (eventuallyEq_of_mem ((by rw [pcIn_outside]; exact isOpen_DOut : IsOpen pcIn.outside).mem_nhds hz_out1)
       fun w hw => pcIn.cauchyOutExt_of_outside _ hw)
   exact (hd2.sub hd1).differentiableAt.differentiableWithinAt
 have hH_diff_punct : DifferentiableOn ℂ (fun w => G_out (((r ^ 2 : ℝ) : ℂ) / w)) (ball 0 r \ {0}) := by
   intro w ⟨hw_ball, hw_ne⟩
   have hw_norm : ‖w‖ < r := by simpa [mem_ball, dist_zero_right] using hw_ball
   have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
   have hgt : r < ‖((r ^ 2 : ℝ) : ℂ) / w‖ := by
     rw [norm_div, norm_real, norm_of_nonneg (by positivity), lt_div_iff₀ hw_pos]; nlinarith
   have hinv : DifferentiableAt ℂ (fun ξ : ℂ => ((r ^ 2 : ℝ) : ℂ) / ξ) w :=
     (differentiableAt_const _).div differentiableAt_id hw_ne
   have hGd : DifferentiableAt ℂ G_out (((r ^ 2 : ℝ) : ℂ) / w) :=
     hG_out_diff.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt)
   exact (hGd.comp w hinv).differentiableWithinAt
 have hH_dc : DiffContOnCl ℂ H (ball 0 r) := by
   have hH_cont : ContinuousOn H (closedBall 0 r) := by
     intro w hw
     by_cases hw0 : w = 0
     · subst hw0
       rw [ContinuousWithinAt, show H 0 = 0 from if_pos rfl]
       have hlim : Tendsto H (𝓝[≠] 0) (𝓝 0) :=
         hG_out_lim.congr' (eventually_nhdsWithin_of_forall fun ξ hξ => (if_neg hξ).symm)
       rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
       intro ε hε
       rcases hlim ε hε with ⟨δ, hδ, hδp⟩
       refine ⟨δ, hδ, fun ξ _ hξd => ?_⟩
       by_cases hξ0 : ξ = 0
       · subst hξ0; simpa [H] using hε
       · exact hδp hξ0 hξd
     · have heq : H =ᶠ[𝓝 w] fun ξ => G_out (((r ^ 2 : ℝ) : ℂ) / ξ) :=
         eventuallyEq_of_mem (isOpen_ne.mem_nhds hw0) fun ξ hξ => if_neg hξ
       have hcomp : ContinuousWithinAt (fun ξ => G_out (((r ^ 2 : ℝ) : ℂ) / ξ))
           ({0}ᶜ ∩ closedBall 0 r) w := by
         refine (hG_out_cont (((r ^ 2 : ℝ) : ℂ) / w) ?_).comp
           ((continuousAt_const.div continuousAt_id hw0).continuousWithinAt) fun ξ ⟨hξ0, hξb⟩ => ?_
         · have hw_le : ‖w‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hw
           rw [mem_ofPred_eq, norm_div, norm_real, norm_of_nonneg (by positivity),
             le_div_iff₀ (norm_pos_iff.mpr hw0)]; nlinarith
         · have hξ_le : ‖ξ‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hξb
           rw [mem_ofPred_eq, norm_div, norm_real, norm_of_nonneg (by positivity),
             le_div_iff₀ (norm_pos_iff.mpr hξ0)]; nlinarith
       have hcomp' : ContinuousWithinAt (fun ξ => G_out (((r ^ 2 : ℝ) : ℂ) / ξ)) (closedBall 0 r) w := by
         rw [ContinuousWithinAt, ← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hw0))]
         exact hcomp
       exact hcomp'.congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds) (if_neg hw0)
   have hH_upd : H = Function.update (fun w => G_out (((r ^ 2 : ℝ) : ℂ) / w)) 0 (limUnder (𝓝[≠] 0) (fun w => G_out (((r ^ 2 : ℝ) : ℂ) / w))) := by
     ext w
     by_cases hw0 : w = 0
     · subst hw0; rw [Function.update_self, hG_out_lim.limUnder_eq]; exact if_pos rfl
     · rw [Function.update_of_ne hw0]; exact if_neg hw0
   have hH_bdd : BddAbove (norm ∘ (fun w => G_out (((r ^ 2 : ℝ) : ℂ) / w)) '' (ball 0 r \ {0})) := by
     rcases (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hH_cont with ⟨C, hC⟩
     refine ⟨C, ?_⟩
     rintro _ ⟨w, ⟨hwB, hw0⟩, rfl⟩
     have hCw := hC w (ball_subset_closedBall hwB)
     have hHw : H w = G_out (((r ^ 2 : ℝ) : ℂ) / w) := if_neg hw0
     rw [hHw] at hCw; exact hCw
   have hH_diff : DifferentiableOn ℂ H (ball 0 r) := by
     rw [hH_upd]
     exact Complex.differentiableOn_update_limUnder_of_bddAbove
       (Metric.ball_mem_nhds 0 (by linarith)) hH_diff_punct hH_bdd
   exact ⟨hH_diff, by rwa [closure_ball (0 : ℂ) (by linarith)]⟩
 have hH_im_bdy : ∀ w ∈ frontier (ball (0 : ℂ) r), (H w).im = c₀.im := by
   intro w hw
   rw [frontier_ball (0 : ℂ) (by linarith)] at hw
   have hw0 : w ≠ 0 := by intro h0; rw [h0, mem_sphere, dist_zero_right, norm_zero] at hw; linarith
   have hinv_sph : ((r ^ 2 : ℝ) : ℂ) / w ∈ sphere (0 : ℂ) r := by
     rw [mem_sphere, dist_zero_right] at hw ⊢
     rw [norm_div, norm_real, norm_of_nonneg (by positivity), hw]; field_simp [show r ≠ 0 by linarith]
   simp only [H, if_neg hw0]
   exact hG_out_im _ hinv_sph
 have hH_im : ∀ w ∈ closedBall (0 : ℂ) r, (H w).im = c₀.im := fun w hw => by
   have hw' : w ∈ closure (ball (0 : ℂ) r) := by rwa [closure_ball (0 : ℂ) (by linarith)]
   exact le_antisymm
     (im_le_of_forall_mem_frontier_im_le isBounded_ball hH_dc (fun ξ hξ => (hH_im_bdy ξ hξ).le) w hw')
     (im_ge_of_forall_mem_frontier_im_ge isBounded_ball hH_dc (fun ξ hξ => (hH_im_bdy ξ hξ).ge) w hw')
 have hc0_im : c₀.im = 0 := by
   have h0 := hH_im 0 (Metric.mem_closedBall_self (by linarith))
   simp [H] at h0; exact h0.symm
 have hH_zero : ∀ w ∈ closedBall (0 : ℂ) r, H w = 0 := by
   have hball_eq : ∀ w ∈ ball (0 : ℂ) r, H w = H 0 := fun w hw =>
     (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 r).isPreconnected hH_dc.differentiableOn
       (fun ξ hξ => deriv_eq_zero_of_im_const isOpen_ball hH_dc.differentiableOn
         (fun ζ hζ => hH_im ζ (ball_subset_closedBall hζ)) hξ)
       (mem_ball_self (by linarith)) hw).symm
   intro w hw
   have hw_cl : w ∈ closure (ball (0 : ℂ) r) := by rwa [closure_ball (0 : ℂ) (by linarith)]
   have h1 : Tendsto H (𝓝[ball 0 r] w) (𝓝 (H w)) :=
     (hH_dc.continuousOn w hw_cl).mono_left (nhdsWithin_mono w subset_closure)
   have h2 : Tendsto H (𝓝[ball 0 r] w) (𝓝 0) :=
     tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ξ hξ => by rw [hball_eq ξ hξ]; simp [H])
   have : (𝓝[ball 0 r] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw_cl
   exact tendsto_nhds_unique h1 h2
 have hc0_zero : c₀ = 0 := by
   have hre : c₀.re = 0 := by
     have h := hu0 (γOut r 0) (by
       rw [mem_Ann_iff hr]; refine ⟨γOut_ne_zero (by linarith) 0, ?_, by rw [norm_γOut (by linarith)]⟩
       rw [norm_γOut (by linarith)]; exact le_trans (radBound_bounds (γOut_ne_zero (by linarith) 0)).2 hr.le)
     rw [ha0, zero_mul, zero_add, hc₀] at h; exact h
     rw [mem_Ann_iff hr]; refine ⟨γOut_ne_zero (by linarith) 0, ?_, by rw [norm_γOut (by linarith)]⟩
     rw [norm_γOut (by linarith)]; exact le_trans (radBound_bounds (γOut_ne_zero (by linarith) 0)).2 hr.le
   exact Complex.ext hre hc0_im
 have hμ2_zero : ∀ s : ℝ, μ₂ s = 0 := fun s => by
   have hw_ne : γOut r (-s) ≠ 0 := γOut_ne_zero (by linarith) (-s)
   have hinv_eq : ((r ^ 2 : ℝ) : ℂ) / γOut r (-s) = γOut r s := by
     simp only [γOut]
     have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
     have hexp_ne : exp (2 * π * I * ((-s : ℝ) : ℂ)) ≠ 0 := exp_ne_zero _
     rw [div_eq_iff (mul_ne_zero hr_ne hexp_ne)]
     push_cast
     have h1 : exp (2 * π * I * (s : ℂ)) * exp (2 * π * I * (-(s : ℂ))) = 1 := by
       rw [← exp_add]; simp
     calc ((r : ℂ) ^ 2) = (r : ℂ) * (r : ℂ) * 1 := by ring
       _ = (r : ℂ) * (r : ℂ) * (exp (2 * π * I * (s : ℂ)) * exp (2 * π * I * (-(s : ℂ)))) := by rw [h1]
       _ = (r : ℂ) * exp (2 * π * I * (s : ℂ)) * ((r : ℂ) * exp (2 * π * I * (-(s : ℂ)))) := by ring
   have hG0 : G_out (γOut r s) = 0 := by
     have h1 := hH_zero (γOut r (-s)) (by rw [mem_closedBall, dist_zero_right, norm_γOut (by linarith)])
     simp only [H, if_neg hw_ne, hinv_eq] at h1; exact h1
   have hF0_val : F₀ (γOut r s) = 0 := by
     rw [hc₀ (γOut r s) (by
       rw [mem_Ann_iff hr]; refine ⟨γOut_ne_zero (by linarith) s, ?_, by rw [norm_γOut (by linarith)]⟩
       rw [norm_γOut (by linarith)]; exact le_trans (radBound_bounds (γOut_ne_zero (by linarith) s)).2 hr.le), hc0_zero]
   have hdiff : F₀ (γOut r s) - G_out (γOut r s) = (μ₂ s : ℂ) := by
     simp only [F₀, bieHol, G_out, ← pcOut_curve r hr,
       (pcOut r hr).cauchyInExt_curve hμ2_per s, (pcOut r hr).cauchyOutExt_curve hμ2_per s]; ring
   rw [hF0_val, hG0, sub_zero] at hdiff
   exact_mod_cast hdiff.symm
 have hbdy_in0 : ∀ s : ℝ, pcIn.cauchyBdy (fun t => (μ₁ t : ℂ)) s = 0 := fun s => by
   have hF0_val : F₀ (γIn s) = 0 := by
     rw [hc₀ (γIn s) (by
       rw [mem_Ann_iff hr]; have hrb := ((mem_range_γIn_iff (γIn s)).mp ⟨s, rfl⟩).2
       exact ⟨γIn_ne_zero s, hrb.symm.le, by rw [norm_γIn]; exact le_trans (rIn_le_one _) hr.le⟩), hc0_zero]
   have hout0 : (pcOut r hr).cauchyInExt (fun t => (μ₂ t : ℂ)) (γIn s) = 0 := by
     have hmem : γIn s ∈ (pcOut r hr).inside := by
       rw [pcOut_inside, mem_ball, dist_zero_right, norm_γIn]; exact lt_of_le_of_lt (rIn_le_one _) hr
     rw [(pcOut r hr).cauchyInExt_of_inside _ hmem, PolarCurve.cauchy]
     have hzero : (fun t => (μ₂ t : ℂ) * deriv (pcOut r hr).curve t / ((pcOut r hr).curve t - γIn s)) = fun _ => 0 := by
       ext t; simp [hμ2_zero t]
     rw [hzero, intervalIntegral.integral_zero, mul_zero]
   have hF0_val' : -pcIn.cauchyOutExt (fun t => (μ₁ t : ℂ)) (γIn s) = 0 := by
     simpa only [F₀, bieHol, hout0, zero_sub] using hF0_val
   rw [← pcIn_curve, pcIn.cauchyOutExt_curve hμ1_per s] at hF0_val'
   exact neg_eq_zero.mp hF0_val'
 let G_in : ℂ → ℂ := pcIn.cauchyInExt (fun t => (μ₁ t : ℂ))
 have hG_in_dc : DiffContOnCl ℂ G_in DIn := by
   refine ⟨?_, ?_⟩
   · intro z hz
     have hz_in : z ∈ pcIn.inside := by rwa [pcIn_inside]
     have hnot : z ∉ range pcIn.curve := by rintro ⟨t, ht⟩; exact pcIn.curve_ne_of_mem_inside hz_in t ht
     have hd := (pcIn.hasDerivAt_cauchy hμ1c.continuous hnot).congr_of_eventuallyEq
       (eventuallyEq_of_mem ((by rw [pcIn_inside]; exact isOpen_DIn : IsOpen pcIn.inside).mem_nhds hz_in)
         fun w hw => pcIn.cauchyInExt_of_inside _ hw)
     exact hd.differentiableAt.differentiableWithinAt
   · rw [closure_DIn]
     have h := pcIn.continuousOn_cauchyInExt (by rw [pcIn_inside]; exact isOpen_DIn)
       (hμ1c.of_le (by simp)) hμ1_per
     rwa [pcIn_inside, pcIn_curve] at h
 have hG_in_im_bdy : ∀ z ∈ frontier DIn, (G_in z).im = 0 := by
   intro z hz
   rw [frontier_DIn] at hz
   rcases hz with ⟨s, rfl⟩
   simp only [G_in, ← pcIn_curve, pcIn.cauchyInExt_curve hμ1_per s, hbdy_in0 s, add_zero, ofReal_im]
 have hG_in_im : ∀ z ∈ closure DIn, (G_in z).im = 0 := fun z hz =>
   le_antisymm
     (im_le_of_forall_mem_frontier_im_le isBounded_DIn hG_in_dc (fun w hw => (hG_in_im_bdy w hw).le) z hz)
     (im_ge_of_forall_mem_frontier_im_ge isBounded_DIn hG_in_dc (fun w hw => (hG_in_im_bdy w hw).ge) z hz)
 have hG_in_const : ∃ c₁ : ℂ, ∀ z ∈ closure DIn, G_in z = c₁ := by
   obtain ⟨c₁, hc₁⟩ := isOpen_DIn.exists_is_const_of_deriv_eq_zero isPreconnected_DIn hG_in_dc.differentiableOn
     fun z hz => deriv_eq_zero_of_im_const isOpen_DIn hG_in_dc.differentiableOn
       (fun w hw => hG_in_im w (subset_closure hw)) hz
   refine ⟨c₁, fun z hz => ?_⟩
   have h1 : Tendsto G_in (𝓝[DIn] z) (𝓝 (G_in z)) :=
     (hG_in_dc.continuousOn z hz).mono_left (nhdsWithin_mono z subset_closure)
   have h2 : Tendsto G_in (𝓝[DIn] z) (𝓝 c₁) :=
     tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w hw => (hc₁ w hw).symm)
   have : (𝓝[DIn] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
   exact tendsto_nhds_unique h1 h2
 rcases hG_in_const with ⟨c₁, hc₁⟩
 have hμ1_const : ∀ s : ℝ, μ₁ s = c₁.re := fun s => by
   have h := hc₁ (γIn s) (by rw [closure_DIn]; exact Or.inr ⟨s, rfl⟩)
   simp only [G_in, ← pcIn_curve, pcIn.cauchyInExt_curve hμ1_per s, hbdy_in0 s, add_zero] at h
   exact_mod_cast congrArg Complex.re h
 have hc1_zero : c₁.re = 0 := by
   have h : (∫ t in (0 : ℝ)..1, μ₁ t) = c₁.re := by
     rw [show μ₁ = fun _ => c₁.re from funext hμ1_const, intervalIntegral.integral_const]
     simp
   linarith [hmean1]
 have hμ1_zero : ∀ s : ℝ, μ₁ s = 0 := fun s => by rw [hμ1_const s, hc1_zero]
 ext1
 · ext q
   induction q using QuotientAddGroup.induction_on with
   | H s => exact hμ1_zero s
 · ext1
   · ext q
     induction q using QuotientAddGroup.induction_on with
     | H s => exact hμ2_zero s
   · exact ha0
structure AnnUniform (r : ℝ) (hr : 1 < r) where
 a : ℝ
 F₀ : ℂ → ℂ
 G₀ : ℂ → ℂ
 F₀_smooth : ContDiffOn ℝ (⊤ : ℕ∞) F₀ (Ann r)
 G₀_cont : ContinuousOn G₀ (Ann r)
 F₀_hasDerivWithin : ∀ z ∈ Ann r, HasDerivWithinAt F₀ (G₀ z) (Ann r) z
 F₀_hasDeriv : ∀ z ∈ interior (Ann r), HasDerivAt F₀ (G₀ z) z
 u_γIn : ∀ s : ℝ, a * Real.log ‖γIn s‖ + (F₀ (γIn s)).re = 0
 u_γOut : ∀ s : ℝ, a * Real.log r + (F₀ (γOut r s)).re = 1
 F₀_conj : ∀ z ∈ Ann r, F₀ (starRingEnd ℂ z) = starRingEnd ℂ (F₀ z)
 a_pos : 0 < a
 outer_normal_pos : ∀ t : ℝ, 1 / (Real.log r + 1 / 2) ≤ a + (γOut r t * G₀ (γOut r t)).re
namespace AnnUniform
noncomputable def u {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (z : ℂ) : ℝ :=
 S.a * Real.log ‖z‖ + (S.F₀ z).re
noncomputable def L {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) : ℝ := 1 / S.a
noncomputable def r' {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) : ℝ := Real.exp S.L
noncomputable def f {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (z : ℂ) : ℂ :=
 z * exp ((S.L : ℂ) * S.F₀ z)
lemma L_pos {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) : 0 < S.L :=
 one_div_pos.mpr S.a_pos
lemma one_lt_r' {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) : 1 < S.r' :=
 one_lt_exp_iff.mpr S.L_pos
lemma F₀_diffContOnCl {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) :
   DiffContOnCl ℂ S.F₀ (interior (Ann r)) :=
 ⟨fun z hz => (S.F₀_hasDeriv z hz).differentiableAt.differentiableWithinAt,
  by rw [closure_interior_Ann hr]; exact S.F₀_smooth.continuousOn⟩
lemma u_bounds {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) {z : ℂ} (hz : z ∈ Ann r) :
   0 ≤ S.u z ∧ S.u z ≤ 1 := by
 have hU_bdd : IsBounded (interior (Ann r)) :=
   isBounded_ball.subset (by rw [interior_Ann hr]; exact Set.inter_subset_left)
 have hU_ne0 : ∀ w ∈ closure (interior (Ann r)), w ≠ 0 := fun w hw => by
   rw [closure_interior_Ann hr] at hw; exact ((mem_Ann_iff hr w).mp hw).1
 have hz' : z ∈ closure (interior (Ann r)) := by rwa [closure_interior_Ann hr]
 have hbdy : ∀ w ∈ frontier (interior (Ann r)), 0 ≤ S.u w ∧ S.u w ≤ 1 := by
   intro w hw
   rw [frontier_interior_Ann hr] at hw
   rcases hw with ⟨s, rfl⟩ | hsph
   · unfold u; rw [S.u_γIn s]; exact ⟨le_rfl, zero_le_one⟩
   · rw [mem_sphere, dist_zero_right] at hsph
     set s : ℝ := arg w / (2 * π)
     have hw_eq : γOut r s = w := by
       unfold γOut; rw [← hsph]
       have harg : 2 * π * I * (s : ℂ) = (arg w : ℂ) * I := by
         simp only [s]; push_cast; field_simp [pi_ne_zero]
       rw [harg]; exact norm_mul_exp_arg_mul_I w
     unfold u; rw [← hw_eq, norm_γOut (by linarith), S.u_γOut s]; exact ⟨zero_le_one, le_rfl⟩
 exact ⟨log_re_ge_of_forall_mem_frontier_ge isOpen_interior hU_bdd hU_ne0 S.F₀_diffContOnCl
     (fun w hw => (hbdy w hw).1) z hz',
   log_re_le_of_forall_mem_frontier_le isOpen_interior hU_bdd hU_ne0 S.F₀_diffContOnCl
     (fun w hw => (hbdy w hw).2) z hz'⟩
lemma norm_f {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) {z : ℂ} (hz : z ≠ 0) :
   ‖S.f z‖ = Real.exp (S.L * S.u z) := by
 simp only [f, u, L, norm_mul, norm_exp, mul_re, ofReal_re,
   ofReal_im, zero_mul, sub_zero]
 have h1 : ‖z‖ = Real.exp (Real.log ‖z‖) := (Real.exp_log (norm_pos_iff.mpr hz)).symm
 conv_lhs => rw [h1]
 rw [← Real.exp_add]
 congr 1; field_simp [S.a_pos.ne']
lemma f_smooth {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) : ContDiffOn ℝ (⊤ : ℕ∞) S.f (Ann r) :=
 contDiffOn_id.mul (((contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) exp).restrict_scalars ℝ).comp_contDiffOn
   (contDiffOn_const.mul S.F₀_smooth))
lemma f_diff {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) : DifferentiableOn ℂ S.f (interior (Ann r)) :=
 fun z hz => (differentiableAt_id.mul ((S.F₀_hasDeriv z hz).differentiableAt.const_mul (S.L : ℂ)).cexp).differentiableWithinAt
lemma f_conj {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) {z : ℂ} (hz : z ∈ Ann r) :
   S.f (starRingEnd ℂ z) = starRingEnd ℂ (S.f z) := by
 simp only [f, S.F₀_conj z hz, map_mul, ← exp_conj, conj_ofReal]
lemma F₀_neg_one {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) : S.F₀ (-1) = 0 := by
 have hγ : γIn (1 / 2) = -1 := by
   unfold γIn
   have h1 : 2 * π * (1 / 2 : ℝ) = π := by ring
   rw [h1, rIn, g_pi, Real.exp_zero, ofReal_one, one_mul]
   have h2 : 2 * π * I * ((1 / 2 : ℝ) : ℂ) = (π : ℂ) * I := by
     push_cast; ring
   rw [h2, exp_pi_mul_I]
 have hre : (S.F₀ (-1)).re = 0 := by
   have h := S.u_γIn (1 / 2)
   rw [hγ, norm_neg, norm_one, Real.log_one, mul_zero, zero_add] at h
   exact h
 have hmem : (-1 : ℂ) ∈ Ann r := by
   rw [← hγ, mem_Ann_iff hr]
   have hrb := ((mem_range_γIn_iff (γIn (1 / 2))).mp ⟨1 / 2, rfl⟩).2
   exact ⟨γIn_ne_zero (1 / 2), hrb.symm.le, by rw [norm_γIn]; exact le_trans (rIn_le_one _) hr.le⟩
 have him : (S.F₀ (-1)).im = 0 := by
   have hc := congrArg Complex.im (S.F₀_conj (-1) hmem)
   simp only [map_neg, map_one, conj_im] at hc
   linarith
 exact Complex.ext hre him
lemma f_neg_one {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) : S.f (-1) = -1 := by
 simp [f, S.F₀_neg_one]
end AnnUniform
lemma integral_comp_neg_periodic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {φ : ℝ → E} (hφ : Periodic φ 1) :
   (∫ t in (0 : ℝ)..1, φ (-t)) = ∫ t in (0 : ℝ)..1, φ t := by
 rw [intervalIntegral.integral_comp_neg]
 have h1 := hφ.intervalIntegral_add_eq (t := -1) (s := 0)
 simpa only [zero_add, neg_add_cancel, neg_zero] using h1
lemma exists_annUniform {r : ℝ} (hr : 1 < r) : Nonempty (AnnUniform r hr) := by
 obtain ⟨x, hx⟩ := (bijective_id_add_KOp_of_injective hr (injective_id_add_KOp hr)).2
   (0, (2 : ℝ) • constOnePFun, 0)
 rcases smooth_of_id_add_KOp_eq hr hx with ⟨hμ1_sm, hμ2_sm, _⟩
 let reflPFun : PFun → PFun := fun μ =>
   liftPFun (fun t => evalPFun μ (-t))
     (fun t => by
       have hp := evalPFun_periodic μ (-(t + 1))
       simpa [show -(t + 1) + 1 = -t by ring] using hp.symm)
     ((evalPFun_continuous μ).comp continuous_neg)
 have hrefl_apply : ∀ μ t, evalPFun (reflPFun μ) t = evalPFun μ (-t) := fun μ t =>
   liftPFun_apply _ _ _ t
 have hx_refl : (ContinuousLinearMap.id ℝ BIEState + KOp r hr) (reflPFun x.1, reflPFun x.2.1, x.2.2) =
     (0, (2 : ℝ) • constOnePFun, 0) := by
   have hγIn_neg : ∀ s : ℝ, ‖γIn (-s)‖ = ‖γIn s‖ := fun s => by
     rw [norm_γIn, norm_γIn, rIn, rIn, g, g, show 2 * π * (-s) = -(2 * π * s) by ring, Real.cos_neg]
   ext1
   · ext q
     induction q using QuotientAddGroup.induction_on with
     | H s =>
       change evalPFun (reflPFun x.1) s + evalPFun (KOp1 r hr (reflPFun x.1, reflPFun x.2.1, x.2.2)) s = 0
       rw [hrefl_apply, evalPFun_KOp1 hr]
       have hI1 : (∫ t in (0 : ℝ)..1, KInIn s t * evalPFun (reflPFun x.1) t) =
           ∫ t in (0 : ℝ)..1, KInIn (-s) t * evalPFun x.1 t := by
         have hp1 : Periodic (fun t => KInIn s t * evalPFun (reflPFun x.1) t) 1 := fun t => by
           dsimp only
           have h1 : KInIn s (t + 1) = KInIn s t := KInIn_periodic_right s t
           rw [h1, evalPFun_periodic (reflPFun x.1) t]
         rw [← integral_comp_neg_periodic hp1]
         apply intervalIntegral.integral_congr; intro t _
         dsimp only; rw [hrefl_apply, neg_neg]
         have h1 : KInIn s (-t) = KInIn (-s) t := by simpa using KInIn_neg (-s) t
         rw [h1]
       have hI2 : (∫ t in (0 : ℝ)..1, KInOut r s t * evalPFun (reflPFun x.2.1) t) =
           ∫ t in (0 : ℝ)..1, KInOut r (-s) t * evalPFun x.2.1 t := by
         have hp2 : Periodic (fun t => KInOut r s t * evalPFun (reflPFun x.2.1) t) 1 := fun t => by
           dsimp only
           have h1 : KInOut r s (t + 1) = KInOut r s t := KInOut_periodic_right r s t
           rw [h1, evalPFun_periodic (reflPFun x.2.1) t]
         rw [← integral_comp_neg_periodic hp2]
         apply intervalIntegral.integral_congr; intro t _
         dsimp only; rw [hrefl_apply, neg_neg]
         have h1 : KInOut r s (-t) = KInOut r (-s) t := by simpa using KInOut_neg r (-s) t
         rw [h1]
       dsimp only at hI1 hI2 ⊢
       rw [hI1, hI2, ← hγIn_neg s]
       have h0 := congrArg (fun p : BIEState => evalPFun p.1 (-s)) hx
       change evalPFun x.1 (-s) + evalPFun (KOp1 r hr x) (-s) = 0 at h0
       rw [evalPFun_KOp1 hr] at h0; exact h0
   · ext1
     · ext q
       induction q using QuotientAddGroup.induction_on with
       | H s =>
         change evalPFun (reflPFun x.2.1) s + evalPFun (KOp2 r hr (reflPFun x.1, reflPFun x.2.1, x.2.2)) s =
           evalPFun ((2 : ℝ) • constOnePFun) s
         rw [hrefl_apply, evalPFun_KOp2 hr]
         have hM : (∫ t in (0 : ℝ)..1, evalPFun (reflPFun x.2.1) t) = ∫ t in (0 : ℝ)..1, evalPFun x.2.1 t := by
           have heq : (fun t => evalPFun (reflPFun x.2.1) t) = fun t => evalPFun x.2.1 (-t) := funext (hrefl_apply x.2.1)
           rw [heq]; exact integral_comp_neg_periodic (evalPFun_periodic x.2.1)
         have hI3 : (∫ t in (0 : ℝ)..1, KOutIn r s t * evalPFun (reflPFun x.1) t) =
             ∫ t in (0 : ℝ)..1, KOutIn r (-s) t * evalPFun x.1 t := by
           have hp3 : Periodic (fun t => KOutIn r s t * evalPFun (reflPFun x.1) t) 1 := fun t => by
             dsimp only
             have h1 : KOutIn r s (t + 1) = KOutIn r s t := KOutIn_periodic_right r s t
             rw [h1, evalPFun_periodic (reflPFun x.1) t]
           rw [← integral_comp_neg_periodic hp3]
           apply intervalIntegral.integral_congr; intro t _
           dsimp only; rw [hrefl_apply, neg_neg]
           have h1 : KOutIn r s (-t) = KOutIn r (-s) t := by simpa using KOutIn_neg r (-s) t
           rw [h1]
         dsimp only at hM hI3 ⊢
         rw [hM, hI3]
         have h0 := congrArg (fun p : BIEState => evalPFun p.2.1 (-s)) hx
         change evalPFun x.2.1 (-s) + evalPFun (KOp2 r hr x) (-s) = evalPFun ((2 : ℝ) • constOnePFun) (-s) at h0
         rw [evalPFun_KOp2 hr] at h0
         have hc : evalPFun ((2 : ℝ) • constOnePFun) (-s) = evalPFun ((2 : ℝ) • constOnePFun) s := by
           change 2 * evalPFun constOnePFun (-s) = 2 * evalPFun constOnePFun s
           have h1 : evalPFun constOnePFun (-s) = 1 := liftPFun_apply _ _ _ (-s)
           have h2 : evalPFun constOnePFun s = 1 := liftPFun_apply _ _ _ s
           rw [h1, h2]
         rw [← hc]; exact h0
     · change x.2.2 + ((∫ t in (0 : ℝ)..1, evalPFun (reflPFun x.1) t) - x.2.2) = 0
       have hM : (∫ t in (0 : ℝ)..1, evalPFun (reflPFun x.1) t) = ∫ t in (0 : ℝ)..1, evalPFun x.1 t := by
         have heq : (fun t => evalPFun (reflPFun x.1) t) = fun t => evalPFun x.1 (-t) := funext (hrefl_apply x.1)
         rw [heq]; exact integral_comp_neg_periodic (evalPFun_periodic x.1)
       rw [hM]
       have h0 := congrArg (fun p : BIEState => p.2.2) hx
       exact h0
 have heven_state : (reflPFun x.1, reflPFun x.2.1, x.2.2) = x :=
   injective_id_add_KOp hr (hx_refl.trans hx.symm)
 have hμ1_even : ∀ t : ℝ, evalPFun x.1 (-t) = evalPFun x.1 t := fun t => by
   have h := congrArg (fun p : BIEState => evalPFun p.1 t) heven_state
   simpa [hrefl_apply] using h
 have hμ2_even : ∀ t : ℝ, evalPFun x.2.1 (-t) = evalPFun x.2.1 t := fun t => by
   have h := congrArg (fun p : BIEState => evalPFun p.2.1 t) heven_state
   simpa [hrefl_apply] using h
 let μ₁ : ℝ → ℝ := evalPFun x.1
 let μ₂ : ℝ → ℝ := evalPFun x.2.1
 let F₀ : ℂ → ℂ := bieHol r hr μ₁ μ₂
 have hμ1c : ContDiff ℝ (⊤ : ℕ∞) (fun t => (μ₁ t : ℂ)) := ofRealCLM.contDiff.comp hμ1_sm
 have hμ2c : ContDiff ℝ (⊤ : ℕ∞) (fun t => (μ₂ t : ℂ)) := ofRealCLM.contDiff.comp hμ2_sm
 have hμ1_per : Periodic (fun t => (μ₁ t : ℂ)) 1 := fun t => by simp [μ₁, evalPFun_periodic x.1 t]
 have hμ2_per : Periodic (fun t => (μ₂ t : ℂ)) 1 := fun t => by simp [μ₂, evalPFun_periodic x.2.1 t]
 let G₀ : ℂ → ℂ := fun z =>
   (pcOut r hr).cauchyInExt ((pcOut r hr).iterDeriv 1 (fun t => (μ₂ t : ℂ))) z -
   pcIn.cauchyOutExt (pcIn.iterDeriv 1 (fun t => (μ₁ t : ℂ))) z
 have hF₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) F₀ (Ann r) :=
   (contDiffOn_pcOut_cauchyInExt hr hμ2c hμ2_per).sub (contDiffOn_pcIn_cauchyOutExt hr hμ1c hμ1_per)
 have hG₀_cont : ContinuousOn G₀ (Ann r) :=
   (((pcOut r hr).continuousOn_cauchyInExt (by rw [pcOut_inside]; exact isOpen_ball)
     (((pcOut r hr).iterDeriv_smooth hμ2c 1).of_le (by simp)) ((pcOut r hr).iterDeriv_periodic hμ2_per 1)).mono
       (Ann_subset_pcOut_inside_union_range hr)).sub
   ((pcIn.continuousOn_cauchyOutExt (by rw [pcIn_outside]; exact isOpen_DOut)
     ((pcIn.iterDeriv_smooth hμ1c 1).of_le (by simp)) (pcIn.iterDeriv_periodic hμ1_per 1)).mono
       (Ann_subset_pcIn_outside_union_range hr))
 have hF₀_hd : ∀ z ∈ interior (Ann r), HasDerivAt F₀ (G₀ z) z := by
   intro z hz
   have hz_in : z ∈ (pcOut r hr).inside := by rw [interior_Ann hr] at hz; rw [pcOut_inside]; exact hz.1
   have hz_out : z ∈ pcIn.outside := by rw [interior_Ann hr] at hz; rw [pcIn_outside]; exact hz.2
   have hnot2 : z ∉ range (pcOut r hr).curve := by rintro ⟨t, ht⟩; exact (pcOut r hr).curve_ne_of_mem_inside hz_in t ht
   have hnot1 : z ∉ range pcIn.curve := by rintro ⟨t, ht⟩; exact pcIn.curve_ne_of_mem_outside hz_out t ht
   have hd2 := ((pcOut r hr).hasDerivAt_cauchy hμ2c.continuous hnot2).differentiableAt.hasDerivAt
   rw [(pcOut r hr).deriv_cauchy_eq_cauchy_deriv (hμ2c.of_le (by simp)) hμ2_per hnot2] at hd2
   have hd2' := hd2.congr_of_eventuallyEq
     (eventuallyEq_of_mem ((by rw [pcOut_inside]; exact isOpen_ball : IsOpen (pcOut r hr).inside).mem_nhds hz_in)
       fun w hw => (pcOut r hr).cauchyInExt_of_inside _ hw)
   have hd1 := (pcIn.hasDerivAt_cauchy hμ1c.continuous hnot1).differentiableAt.hasDerivAt
   rw [pcIn.deriv_cauchy_eq_cauchy_deriv (hμ1c.of_le (by simp)) hμ1_per hnot1] at hd1
   have hd1' := hd1.congr_of_eventuallyEq
     (eventuallyEq_of_mem ((by rw [pcIn_outside]; exact isOpen_DOut : IsOpen pcIn.outside).mem_nhds hz_out)
       fun w hw => pcIn.cauchyOutExt_of_outside _ hw)
   have hGeq : G₀ z = (pcOut r hr).cauchy (fun t => deriv (fun s => (μ₂ s : ℂ)) t / deriv (pcOut r hr).curve t) z -
       pcIn.cauchy (fun t => deriv (fun s => (μ₁ s : ℂ)) t / deriv pcIn.curve t) z := by
     simp only [G₀, (pcOut r hr).cauchyInExt_of_inside _ hz_in, pcIn.cauchyOutExt_of_outside _ hz_out, PolarCurve.iterDeriv]
   rw [hGeq]; exact hd2'.sub hd1'
 have hF₀_hdw : ∀ z ∈ Ann r, HasDerivWithinAt F₀ (G₀ z) (Ann r) z := fun z hz =>
   hasDerivWithinAt_Ann hr hF₀_sm.continuousOn hG₀_cont hF₀_hd hz
 have hu_γIn : ∀ s : ℝ, x.2.2 * Real.log ‖γIn s‖ + (F₀ (γIn s)).re = 0 := fun s => by
   have h := bieHol_re_γIn hr (hμ1_sm.of_le (by simp)) s
   have h0 := congrArg (fun p : BIEState => evalPFun p.1 s) hx
   change evalPFun x.1 s + evalPFun (KOp1 r hr x) s = 0 at h0
   rw [h0] at h; linarith
 have hu_γOut : ∀ s : ℝ, x.2.2 * Real.log r + (F₀ (γOut r s)).re = 1 := fun s => by
   have h := bieHol_re_γOut hr (hμ2_sm.of_le (by simp)) s
   have h0 := congrArg (fun p : BIEState => evalPFun p.2.1 s) hx
   have h1 : evalPFun constOnePFun s = 1 := liftPFun_apply _ _ _ s
   change evalPFun x.2.1 s + evalPFun (KOp2 r hr x) s = 2 * evalPFun constOnePFun s at h0
   rw [h1] at h0; linarith
 have hconj_cauchy : ∀ (pc : PolarCurve) (μ : ℝ → ℝ) (hμ_cont : Continuous μ) (hμ_per : Periodic μ 1)
     (hμ_ev : ∀ t, μ (-t) = μ t)
     (hγ_neg : ∀ t, pc.curve (-t) = starRingEnd ℂ (pc.curve t))
     (hdγ_neg : ∀ t, deriv pc.curve (-t) = -starRingEnd ℂ (deriv pc.curve t))
     {z : ℂ} (hz : z ∉ range pc.curve) (hzc : starRingEnd ℂ z ∉ range pc.curve),
     pc.cauchy (fun t => (μ t : ℂ)) (starRingEnd ℂ z) = starRingEnd ℂ (pc.cauchy (fun t => (μ t : ℂ)) z) := by
   intro pc μ hμ_cont hμ_per hμ_ev hγ_neg hdγ_neg z hz hzc
   unfold PolarCurve.cauchy
   rw [map_mul, map_div₀, map_one, map_mul, map_mul, map_ofNat, conj_ofReal, conj_I]
   have hcomm : starRingEnd ℂ (∫ t in (0 : ℝ)..1, (μ t : ℂ) * deriv pc.curve t / (pc.curve t - z)) =
       ∫ t in (0 : ℝ)..1, starRingEnd ℂ ((μ t : ℂ) * deriv pc.curve t / (pc.curve t - z)) := by
     have hint : IntervalIntegrable (fun t => (μ t : ℂ) * deriv pc.curve t / (pc.curve t - z)) volume 0 1 := by
       refine Continuous.intervalIntegrable ?_ 0 1
       exact ((continuous_ofReal.comp hμ_cont).mul (contDiff_deriv_infty pc.curve_smooth).continuous).div
         (pc.curve_smooth.continuous.sub continuous_const) fun t => sub_ne_zero.mpr (fun h => hz ⟨t, h⟩)
     exact (conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint).symm
   rw [hcomm]
   have hneg := integral_comp_neg_periodic (φ := fun t => (μ t : ℂ) * deriv pc.curve t / (pc.curve t - starRingEnd ℂ z))
     (fun t => by simp only [hμ_per t, periodic_deriv pc.curve_periodic t, pc.curve_periodic t])
   rw [← hneg]
   have heq_int : (∫ t in (0 : ℝ)..1, (μ (-t) : ℂ) * deriv pc.curve (-t) / (pc.curve (-t) - starRingEnd ℂ z)) =
       -(∫ t in (0 : ℝ)..1, starRingEnd ℂ ((μ t : ℂ) * deriv pc.curve t / (pc.curve t - z))) := by
     rw [← intervalIntegral.integral_neg]
     apply intervalIntegral.integral_congr; intro t _
     dsimp only; rw [hμ_ev t, hdγ_neg t, hγ_neg t]
     simp only [map_div₀, map_mul, map_sub, conj_ofReal]; ring
   rw [heq_int]; ring
 have hF₀_conj : ∀ z ∈ Ann r, F₀ (starRingEnd ℂ z) = starRingEnd ℂ (F₀ z) := by
   have hγIn_neg : ∀ t : ℝ, γIn (-t) = starRingEnd ℂ (γIn t) := fun t => by
     simp only [γIn, rIn, g, show 2 * π * (-t) = -(2 * π * t) by ring, Real.cos_neg,
       map_mul, conj_ofReal, ← exp_conj, map_ofNat, conj_I]
     congr 2; push_cast; ring
   have hconj_int : ∀ z ∈ interior (Ann r), starRingEnd ℂ z ∈ interior (Ann r) := fun z hz => by
     rw [interior_Ann hr] at hz ⊢
     refine ⟨by simpa [mem_ball, dist_zero_right] using hz.1,
       ⟨fun h => hz.2.1 (by simpa using congrArg (starRingEnd ℂ) h), ?_⟩⟩
     have hrb : radBound (starRingEnd ℂ z) = radBound z := by
       simp only [radBound, conj_re, norm_conj]
     rw [hrb, norm_conj]; exact hz.2.2
   have hconj_on_int : ∀ z ∈ interior (Ann r), F₀ (starRingEnd ℂ z) = starRingEnd ℂ (F₀ z) := fun z hz => by
     have hzc := hconj_int z hz
     have hz_in : z ∈ (pcOut r hr).inside := by rw [interior_Ann hr] at hz; rw [pcOut_inside]; exact hz.1
     have hzc_in : starRingEnd ℂ z ∈ (pcOut r hr).inside := by rw [interior_Ann hr] at hzc; rw [pcOut_inside]; exact hzc.1
     have hz_out : z ∈ pcIn.outside := by rw [interior_Ann hr] at hz; rw [pcIn_outside]; exact hz.2
     have hzc_out : starRingEnd ℂ z ∈ pcIn.outside := by rw [interior_Ann hr] at hzc; rw [pcIn_outside]; exact hzc.2
     simp only [F₀, bieHol, (pcOut r hr).cauchyInExt_of_inside _ hz_in, (pcOut r hr).cauchyInExt_of_inside _ hzc_in,
       pcIn.cauchyOutExt_of_outside _ hz_out, pcIn.cauchyOutExt_of_outside _ hzc_out, map_sub]
     rw [hconj_cauchy (pcOut r hr) μ₂ (evalPFun_continuous x.2.1) (evalPFun_periodic x.2.1) hμ2_even
           (γOut_neg r) (deriv_γOut_neg r)
           (by rintro ⟨t, ht⟩; exact (pcOut r hr).curve_ne_of_mem_inside hz_in t ht)
           (by rintro ⟨t, ht⟩; exact (pcOut r hr).curve_ne_of_mem_inside hzc_in t ht),
         hconj_cauchy pcIn μ₁ (evalPFun_continuous x.1) (evalPFun_periodic x.1) hμ1_even
           hγIn_neg deriv_γIn_neg
           (by rintro ⟨t, ht⟩; exact pcIn.curve_ne_of_mem_outside hz_out t ht)
           (by rintro ⟨t, ht⟩; exact pcIn.curve_ne_of_mem_outside hzc_out t ht)]
   intro z hz
   have hz_cl : z ∈ closure (interior (Ann r)) := by rwa [closure_interior_Ann hr]
   have hzc_ann : starRingEnd ℂ z ∈ Ann r := by
     have hzm := (mem_Ann_iff hr z).mp hz
     rw [mem_Ann_iff hr]
     have hrb : radBound (starRingEnd ℂ z) = radBound z := by simp [radBound]
     exact ⟨fun h => hzm.1 (by simpa using congrArg (starRingEnd ℂ) h), by rw [hrb, norm_conj]; exact hzm.2.1,
       by rw [norm_conj]; exact hzm.2.2⟩
   have h1 : Tendsto (fun w => F₀ (starRingEnd ℂ w)) (𝓝[interior (Ann r)] z) (𝓝 (F₀ (starRingEnd ℂ z))) := by
     have hcont_c : Tendsto (starRingEnd ℂ) (𝓝[interior (Ann r)] z) (𝓝[Ann r] (starRingEnd ℂ z)) :=
       tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
         eventually_nhdsWithin_of_forall fun w hw => interior_subset (hconj_int w hw)⟩
     exact (hF₀_sm.continuousOn (starRingEnd ℂ z) hzc_ann).tendsto.comp hcont_c
   have h2 : Tendsto (fun w => F₀ (starRingEnd ℂ w)) (𝓝[interior (Ann r)] z) (𝓝 (starRingEnd ℂ (F₀ z))) := by
     have h2' : Tendsto (fun w => starRingEnd ℂ (F₀ w)) (𝓝[interior (Ann r)] z) (𝓝 (starRingEnd ℂ (F₀ z))) :=
       Complex.continuous_conj.continuousAt.tendsto.comp
         ((hF₀_sm.continuousOn z hz).mono_left (nhdsWithin_mono z interior_subset))
     exact h2'.congr' (eventually_nhdsWithin_of_forall fun w hw => (hconj_on_int w hw).symm)
   have : (𝓝[interior (Ann r)] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
   exact tendsto_nhds_unique h1 h2
 have hlogr_pos : 0 < Real.log r := log_pos hr
 set den : ℝ := Real.log r + 1 / 2
 have hden_pos : 0 < den := by simp only [den]; linarith
 have hu_le_W : ∀ z ∈ Ann r, x.2.2 * Real.log ‖z‖ + (F₀ z).re ≤ (Real.log ‖z‖ + 1 / 2) / den := by
   have hU_bdd : IsBounded (interior (Ann r)) :=
     isBounded_ball.subset (by rw [interior_Ann hr]; exact Set.inter_subset_left)
   have hU_ne0 : ∀ w ∈ closure (interior (Ann r)), w ≠ 0 := fun w hw => by
     rw [closure_interior_Ann hr] at hw; exact ((mem_Ann_iff hr w).mp hw).1
   have hF_dc : DiffContOnCl ℂ (fun z => F₀ z - ((1 / (2 * den) : ℝ) : ℂ)) (interior (Ann r)) :=
     ⟨fun z hz => ((hF₀_hd z hz).sub (hasDerivAt_const z _)).differentiableAt.differentiableWithinAt,
      by rw [closure_interior_Ann hr]; exact hF₀_sm.continuousOn.sub continuousOn_const⟩
   have hle := log_re_le_of_forall_mem_frontier_le (a := x.2.2 - 1 / den) (M := 0) isOpen_interior hU_bdd hU_ne0 hF_dc
     (fun w hw => by
       rw [frontier_interior_Ann hr] at hw
       simp only [sub_re, ofReal_re]
       rcases hw with ⟨s, rfl⟩ | hsph
       · have h1 := hu_γIn s
         have hlog_ge : -(1 / 2 : ℝ) ≤ Real.log ‖γIn s‖ := by
           rw [norm_γIn, rIn, Real.log_exp]; exact neg_half_le_g _
         have h2 : (Real.log ‖γIn s‖ + 1 / 2) / den ≥ 0 := div_nonneg (by linarith) hden_pos.le
         have halg : (x.2.2 - 1 / den) * Real.log ‖γIn s‖ + ((F₀ (γIn s)).re - 1 / (2 * den)) =
             (x.2.2 * Real.log ‖γIn s‖ + (F₀ (γIn s)).re) - (Real.log ‖γIn s‖ + 1 / 2) / den := by
           field_simp [hden_pos.ne']; ring
         linarith
       · rw [mem_sphere, dist_zero_right] at hsph
         set s : ℝ := arg w / (2 * π)
         have hw_eq : γOut r s = w := by
           unfold γOut; rw [← hsph]
           have harg : 2 * π * I * (s : ℂ) = (arg w : ℂ) * I := by
             simp only [s]; push_cast; field_simp [pi_ne_zero]
           rw [harg]; exact norm_mul_exp_arg_mul_I w
         have h1 := hu_γOut s
         rw [hw_eq] at h1; rw [hsph]
         have halg : (x.2.2 - 1 / den) * Real.log r + ((F₀ w).re - 1 / (2 * den)) =
             (x.2.2 * Real.log r + (F₀ w).re) - 1 := by
           simp only [den]; field_simp [hden_pos.ne']; ring
         linarith)
   intro z hz
   have h1 := hle z (by rwa [closure_interior_Ann hr])
   simp only [sub_re, ofReal_re] at h1
   have halg : (x.2.2 - 1 / den) * Real.log ‖z‖ + ((F₀ z).re - 1 / (2 * den)) =
       (x.2.2 * Real.log ‖z‖ + (F₀ z).re) - (Real.log ‖z‖ + 1 / 2) / den := by
     field_simp [hden_pos.ne']; ring
   linarith
 have houter_normal : ∀ t : ℝ, 1 / den ≤ x.2.2 + (γOut r t * G₀ (γOut r t)).re := by
   intro t
   let e : ℂ := exp (2 * π * I * (t : ℂ))
   have he_norm : ‖e‖ = 1 := by
     simp only [e]
     rw [show 2 * π * I * (t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring]
     exact norm_exp_ofReal_mul_I _
   have hseg_mem : ∀ ρ ∈ Icc (1 : ℝ) r, (ρ : ℂ) * e ∈ Ann r := fun ρ hρ => by
     have hρ_pos : 0 < ρ := by linarith [hρ.1]
     have hnorm : ‖(ρ : ℂ) * e‖ = ρ := by
       rw [norm_mul, norm_real, norm_of_nonneg hρ_pos.le, he_norm, mul_one]
     have hne : (ρ : ℂ) * e ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact hρ_pos)
     rw [mem_Ann_iff hr]; exact ⟨hne, by rw [hnorm]; exact le_trans (radBound_bounds hne).2 hρ.1, by rw [hnorm]; exact hρ.2⟩
   let φ : ℝ → ℝ := fun ρ => (Real.log ρ + 1 / 2) / den - (x.2.2 * Real.log ρ + (F₀ ((ρ : ℂ) * e)).re)
   have hφ_nn : ∀ ρ ∈ Icc (1 : ℝ) r, 0 ≤ φ ρ := fun ρ hρ => by
     have hρ_pos : 0 < ρ := by linarith [hρ.1]
     have hnorm : ‖(ρ : ℂ) * e‖ = ρ := by
       rw [norm_mul, norm_real, norm_of_nonneg hρ_pos.le, he_norm, mul_one]
     have h := hu_le_W ((ρ : ℂ) * e) (hseg_mem ρ hρ)
     rw [hnorm] at h; simp only [φ]; linarith
   have hφ_r : φ r = 0 := by
     have h1 : (r : ℂ) * e = γOut r t := rfl
     simp only [φ, h1, hu_γOut t, den]; field_simp [hden_pos.ne']; ring
   have hφ_hdw : HasDerivWithinAt φ ((1 / den - x.2.2) / r - (G₀ (γOut r t) * e).re) (Icc (1 : ℝ) r) r := by
     have hlog : HasDerivWithinAt Real.log (1 / r) (Icc (1 : ℝ) r) r := by
       simpa [one_div] using (Real.hasDerivAt_log (by linarith : r ≠ 0)).hasDerivWithinAt
     have hF_comp : HasDerivWithinAt (fun ρ : ℝ => (F₀ ((ρ : ℂ) * e)).re) (G₀ (γOut r t) * e).re (Icc (1 : ℝ) r) r := by
       have hlin : HasDerivWithinAt (fun ρ : ℝ => (ρ : ℂ) * e) e (Icc (1 : ℝ) r) r := by
         simpa [one_mul] using ((hasDerivAt_id r).ofReal_comp.mul_const e).hasDerivWithinAt
       have hFc : HasDerivWithinAt F₀ (G₀ (γOut r t)) (Ann r) ((r : ℂ) * e) := hF₀_hdw (γOut r t) (hseg_mem r ⟨hr.le, le_rfl⟩)
       have hcomp := (hFc.hasFDerivWithinAt.restrictScalars ℝ).comp_hasDerivWithinAt r hlin hseg_mem
       have hre := reCLM.hasFDerivAt.comp_hasDerivWithinAt r hcomp
       exact hre.congr_deriv (by simp [smul_eq_mul, mul_comm])
     have h1 : HasDerivWithinAt (fun ρ : ℝ => (Real.log ρ + 1 / 2) / den) ((1 / r) / den) (Icc (1 : ℝ) r) r :=
       (hlog.add_const (1 / 2)).div_const den
     have h2 : HasDerivWithinAt (fun ρ : ℝ => x.2.2 * Real.log ρ + (F₀ ((ρ : ℂ) * e)).re)
         (x.2.2 * (1 / r) + (G₀ (γOut r t) * e).re) (Icc (1 : ℝ) r) r :=
       (hlog.const_mul x.2.2).add hF_comp
     exact (h1.sub h2).congr_deriv (by field_simp [show r ≠ 0 by linarith, hden_pos.ne']; ring)
   have hd_nonpos : (1 / den - x.2.2) / r - (G₀ (γOut r t) * e).re ≤ 0 := by
     have hslope : Tendsto (fun ρ => (ρ - r)⁻¹ * (φ ρ - φ r)) (𝓝[Iio r] r) (𝓝 ((1 / den - x.2.2) / r - (G₀ (γOut r t) * e).re)) := by
       have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hφ_hdw
       have hsub : Ioo (1 : ℝ) r ⊆ Icc (1 : ℝ) r \ {r} := fun ρ hρ => ⟨⟨hρ.1.le, hρ.2.le⟩, hρ.2.ne⟩
       have h2 := h1.mono_left (nhdsWithin_mono r hsub)
       have h3 : 𝓝[Ioo (1 : ℝ) r] r = 𝓝[Iio r] r := by
         rw [show Ioo (1 : ℝ) r = Ioi (1 : ℝ) ∩ Iio r from rfl,
           nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr))]
       rw [h3] at h2
       exact h2.congr fun ρ => by simp [slope_def_field, div_eq_inv_mul]
     have hev : ∀ᶠ ρ in 𝓝[Iio r] r, (ρ - r)⁻¹ * (φ ρ - φ r) ≤ 0 := by
       have hmem : Ioo (1 : ℝ) r ∈ 𝓝[Iio r] r := Ioo_mem_nhdsLT hr
       refine Eventually.mono hmem fun ρ hρ => ?_
       rw [hφ_r, sub_zero]
       exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (by linarith [hρ.2])) (hφ_nn ρ ⟨hρ.1.le, hρ.2.le⟩)
     exact le_of_tendsto hslope hev
   have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r by linarith) hd_nonpos
   have hre_mul : r * (G₀ (γOut r t) * e).re = (γOut r t * G₀ (γOut r t)).re := by
     have h1 : γOut r t * G₀ (γOut r t) = (r : ℂ) * (G₀ (γOut r t) * e) := by unfold γOut; ring
     rw [h1]; simp
   have hsimp : r * ((1 / den - x.2.2) / r - (G₀ (γOut r t) * e).re) =
       1 / den - x.2.2 - (γOut r t * G₀ (γOut r t)).re := by
     rw [mul_sub, mul_div_cancel₀ _ (by linarith : r ≠ 0), hre_mul]
   linarith
 have ha_pos : 0 < x.2.2 := by
   have hγ_mem : ∀ s : ℝ, γOut r s ∈ Ann r := fun s => by
     rw [mem_Ann_iff hr]; refine ⟨γOut_ne_zero (by linarith) s, ?_, by rw [norm_γOut (by linarith)]⟩
     rw [norm_γOut (by linarith)]; exact le_trans (radBound_bounds (γOut_ne_zero (by linarith) s)).2 hr.le
   let g_re : ℝ → ℝ := fun t => (γOut r t * G₀ (γOut r t)).re
   have hg_cont : Continuous g_re :=
     continuous_re.comp ((contDiff_γOut r).continuous.mul (hG₀_cont.comp_continuous (contDiff_γOut r).continuous hγ_mem))
   have hg_int : IntervalIntegrable g_re volume 0 1 := hg_cont.intervalIntegrable 0 1
   have hd_im : ∀ t : ℝ, HasDerivAt (fun s => (F₀ (γOut r s)).im) (2 * π * g_re t) t := fun t => by
     have hγd : HasDerivAt (γOut r) (2 * π * I * γOut r t) t := by
       rw [← deriv_γOut r t]; exact ((contDiff_γOut r).differentiable (by simp) t).hasDerivAt
     have hFc : HasDerivWithinAt F₀ (G₀ (γOut r t)) (Ann r) (γOut r t) := hF₀_hdw _ (hγ_mem t)
     have hcomp := (hFc.hasFDerivWithinAt.restrictScalars ℝ).comp_hasDerivAt t hγd (Eventually.of_forall hγ_mem)
     have him := imCLM.hasFDerivAt.comp_hasDerivAt t hcomp
     refine him.congr_deriv ?_
     simp only [ContinuousLinearMap.coe_restrictScalars', toSpanSingleton_apply,
       smul_eq_mul, Complex.imCLM_apply, g_re]
     rw [show (2 * π * I * γOut r t) * G₀ (γOut r t) =
       ((2 * π : ℝ) : ℂ) * (I * (γOut r t * G₀ (γOut r t))) by push_cast; ring]
     simp [mul_im]
   have hftc := integral_eq_sub_of_hasDerivAt (fun t _ => hd_im t)
     ((continuous_const.mul hg_cont).intervalIntegrable 0 1)
   have hper : γOut r 1 = γOut r 0 := by simpa using γOut_periodic r 0
   rw [hper, sub_self] at hftc
   have hint_re0 : (∫ t in (0 : ℝ)..1, g_re t) = 0 := by
     rw [intervalIntegral.integral_const_mul] at hftc
     exact (mul_eq_zero.mp hftc).resolve_left (by positivity)
   have hle_int : (∫ t in (0 : ℝ)..1, (1 / den : ℝ)) ≤ ∫ t in (0 : ℝ)..1, (x.2.2 + g_re t) :=
     intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
       (intervalIntegrable_const.add hg_int) fun t _ => houter_normal t
   rw [intervalIntegral.integral_const, intervalIntegral.integral_add intervalIntegrable_const hg_int,
     intervalIntegral.integral_const, hint_re0] at hle_int
   simp only [sub_zero, one_smul, add_zero] at hle_int
   exact lt_of_lt_of_le (one_div_pos.mpr hden_pos) hle_int
 exact ⟨⟨x.2.2, F₀, G₀, hF₀_sm, hG₀_cont, hF₀_hdw, hF₀_hd, hu_γIn, hu_γOut, hF₀_conj, ha_pos, houter_normal⟩⟩
namespace AnnUniform
lemma u_strict_bounds {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) {z : ℂ} (hz : z ∈ interior (Ann r)) :
   0 < S.u z ∧ S.u z < 1 := by
 have hclopen_const : ∀ M : ℝ, (∀ w ∈ interior (Ann r), S.u w ≤ M) →
     (∃ z₀ ∈ interior (Ann r), S.u z₀ = M) → ∀ w ∈ Ann r, S.u w = M := by
   intro M hle ⟨z₀, hz₀, hM⟩
   let E : Set ℂ := {w ∈ interior (Ann r) | S.u w = M}
   have hE_open : IsOpen E := by
     rw [Metric.isOpen_iff]
     intro w ⟨hwI, hwu⟩
     rcases Metric.isOpen_iff.mp isOpen_interior w hwI with ⟨ρ₀, hρ₀, hball₀⟩
     have hw_ne0 : w ≠ 0 := ((mem_Ann_iff hr w).mp (interior_subset hwI)).1
     set ρ : ℝ := min ρ₀ (‖w‖ / 2)
     have hρ_pos : 0 < ρ := lt_min hρ₀ (half_pos (norm_pos_iff.mpr hw_ne0))
     refine ⟨ρ, hρ_pos, fun ζ hζ => ⟨hball₀ (ball_subset_ball (min_le_left _ _) hζ), ?_⟩⟩
     have hslit : ∀ ξ ∈ ball w ρ, ξ / w ∈ slitPlane := fun ξ hξ => by
       left
       have hdist : ‖ξ - w‖ < ‖w‖ / 2 := by
         have := lt_of_lt_of_le (mem_ball.mp hξ) (min_le_right _ _); rwa [dist_eq_norm] at this
       have hdiv : ‖ξ / w - 1‖ < 1 / 2 := by
         rw [show ξ / w - 1 = (ξ - w) / w by field_simp [hw_ne0], norm_div,
           div_lt_iff₀ (norm_pos_iff.mpr hw_ne0)]; linarith
       have hre := (abs_le.mp (abs_re_le_norm (ξ / w - 1))).1
       simp only [sub_re, one_re] at hre; linarith
     let H : ℂ → ℂ := fun ξ => exp ((S.a : ℂ) * Complex.log (ξ / w) + S.F₀ ξ)
     have hH_diff : DifferentiableOn ℂ H (ball w ρ) := fun ξ hξ => by
       have hlog : DifferentiableAt ℂ (fun η => Complex.log (η / w)) ξ := by
         change DifferentiableAt ℂ (Complex.log ∘ fun η => η / w) ξ
         exact (Complex.differentiableAt_log (hslit ξ hξ)).comp ξ (differentiableAt_id.div_const w)
       have hFξ : DifferentiableAt ℂ S.F₀ ξ :=
         (S.F₀_hasDeriv ξ (hball₀ (ball_subset_ball (min_le_left _ _) hξ))).differentiableAt
       exact ((hlog.const_mul (S.a : ℂ)).add hFξ).cexp.differentiableWithinAt
     have hH_norm : ∀ ξ ∈ ball w ρ, ‖H ξ‖ = Real.exp (S.u ξ - S.a * Real.log ‖w‖) := fun ξ hξ => by
       have hξ_ne0 : ξ ≠ 0 := ((mem_Ann_iff hr ξ).mp (interior_subset (hball₀ (ball_subset_ball (min_le_left _ _) hξ)))).1
       simp only [H, u, norm_exp, add_re, mul_re, ofReal_re,
         ofReal_im, zero_mul, sub_zero, Complex.log_re, norm_div,
         Real.log_div (norm_ne_zero_iff.mpr hξ_ne0) (norm_ne_zero_iff.mpr hw_ne0)]
       congr 1; ring
     have hH_max : IsMaxOn (norm ∘ H) (ball w ρ) w := fun ξ hξ => by
       show ‖H ξ‖ ≤ ‖H w‖
       rw [hH_norm ξ hξ, hH_norm w (mem_ball_self hρ_pos)]
       exact exp_le_exp.mpr (by linarith [hle ξ (hball₀ (ball_subset_ball (min_le_left _ _) hξ))])
     have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball w ρ).isPreconnected
       isOpen_ball hH_diff (mem_ball_self hρ_pos) hH_max hζ
     have hnorm_eq := congrArg norm heq
     dsimp only [Function.const_apply] at hnorm_eq
     rw [hH_norm ζ hζ, hH_norm w (mem_ball_self hρ_pos)] at hnorm_eq
     linarith [Real.exp_injective hnorm_eq]
   have hu_cont : ContinuousOn S.u (Ann r) :=
     (continuousOn_const.mul (continuous_norm.continuousOn.log fun w hw =>
       norm_ne_zero_iff.mpr ((mem_Ann_iff hr w).mp hw).1)).add
     (continuous_re.comp_continuousOn S.F₀_smooth.continuousOn)
   have hEc_open : IsOpen (interior (Ann r) \ E) := by
     rw [show interior (Ann r) \ E = interior (Ann r) ∩ (S.u ⁻¹' ({M}ᶜ)) by ext w; simp [E]]
     exact (hu_cont.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_compl_singleton
   have hE_eq : interior (Ann r) ⊆ E := by
     rcases (isPreconnected_interior_Ann hr).subset_or_subset hE_open hEc_open disjoint_sdiff_self_right
         (fun w hw => by by_cases h : w ∈ E <;> simp [h, hw]) with h1 | h2
     · exact h1
     · exfalso; exact (h2 hz₀).2 ⟨hz₀, hM⟩
   intro w hw
   have hw_cl : w ∈ closure (interior (Ann r)) := by rwa [closure_interior_Ann hr]
   have h1 : Tendsto S.u (𝓝[interior (Ann r)] w) (𝓝 (S.u w)) :=
     (hu_cont w hw).mono_left (nhdsWithin_mono w interior_subset)
   have h2 : Tendsto S.u (𝓝[interior (Ann r)] w) (𝓝 M) :=
     tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hE_eq hy).2.symm)
   have : (𝓝[interior (Ann r)] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw_cl
   exact tendsto_nhds_unique h1 h2
 have hbd := S.u_bounds (interior_subset hz)
 constructor
 · refine lt_of_le_of_ne hbd.1 ?_
   intro h0
   have hle0 : ∀ w ∈ interior (Ann r), (-S.a) * Real.log ‖w‖ + (-S.F₀ w).re ≤ 0 := fun w hw => by
     have := (S.u_bounds (interior_subset hw)).1; unfold u at this; simp only [neg_re]; linarith
   let E : Set ℂ := {w ∈ interior (Ann r) | S.u w = 0}
   have hE_open : IsOpen E := by
     rw [Metric.isOpen_iff]
     intro w ⟨hwI, hwu⟩
     rcases Metric.isOpen_iff.mp isOpen_interior w hwI with ⟨ρ₀, hρ₀, hball₀⟩
     have hw_ne0 : w ≠ 0 := ((mem_Ann_iff hr w).mp (interior_subset hwI)).1
     set ρ : ℝ := min ρ₀ (‖w‖ / 2)
     have hρ_pos : 0 < ρ := lt_min hρ₀ (half_pos (norm_pos_iff.mpr hw_ne0))
     refine ⟨ρ, hρ_pos, fun ζ hζ => ⟨hball₀ (ball_subset_ball (min_le_left _ _) hζ), ?_⟩⟩
     have hslit : ∀ ξ ∈ ball w ρ, ξ / w ∈ slitPlane := fun ξ hξ => by
       left
       have hdist : ‖ξ - w‖ < ‖w‖ / 2 := by
         have := lt_of_lt_of_le (mem_ball.mp hξ) (min_le_right _ _); rwa [dist_eq_norm] at this
       have hdiv : ‖ξ / w - 1‖ < 1 / 2 := by
         rw [show ξ / w - 1 = (ξ - w) / w by field_simp [hw_ne0], norm_div,
           div_lt_iff₀ (norm_pos_iff.mpr hw_ne0)]; linarith
       have hre := (abs_le.mp (abs_re_le_norm (ξ / w - 1))).1
       simp only [sub_re, one_re] at hre; linarith
     let H : ℂ → ℂ := fun ξ => exp (-((S.a : ℂ) * Complex.log (ξ / w) + S.F₀ ξ))
     have hH_diff : DifferentiableOn ℂ H (ball w ρ) := fun ξ hξ => by
       have hlog : DifferentiableAt ℂ (fun η => Complex.log (η / w)) ξ := by
         change DifferentiableAt ℂ (Complex.log ∘ fun η => η / w) ξ
         exact (Complex.differentiableAt_log (hslit ξ hξ)).comp ξ (differentiableAt_id.div_const w)
       have hFξ : DifferentiableAt ℂ S.F₀ ξ :=
         (S.F₀_hasDeriv ξ (hball₀ (ball_subset_ball (min_le_left _ _) hξ))).differentiableAt
       exact ((hlog.const_mul (S.a : ℂ)).add hFξ).neg.cexp.differentiableWithinAt
     have hH_norm : ∀ ξ ∈ ball w ρ, ‖H ξ‖ = Real.exp (-(S.u ξ - S.a * Real.log ‖w‖)) := fun ξ hξ => by
       have hξ_ne0 : ξ ≠ 0 := ((mem_Ann_iff hr ξ).mp (interior_subset (hball₀ (ball_subset_ball (min_le_left _ _) hξ)))).1
       simp only [H, u, norm_exp, neg_re, add_re, mul_re, ofReal_re,
         ofReal_im, zero_mul, sub_zero, Complex.log_re, norm_div,
         Real.log_div (norm_ne_zero_iff.mpr hξ_ne0) (norm_ne_zero_iff.mpr hw_ne0)]
       congr 1; ring
     have hH_max : IsMaxOn (norm ∘ H) (ball w ρ) w := fun ξ hξ => by
       show ‖H ξ‖ ≤ ‖H w‖
       rw [hH_norm ξ hξ, hH_norm w (mem_ball_self hρ_pos)]
       exact exp_le_exp.mpr (by linarith [(S.u_bounds (interior_subset (hball₀ (ball_subset_ball (min_le_left _ _) hξ)))).1])
     have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball w ρ).isPreconnected
       isOpen_ball hH_diff (mem_ball_self hρ_pos) hH_max hζ
     have hnorm_eq := congrArg norm heq
     dsimp only [Function.const_apply] at hnorm_eq
     rw [hH_norm ζ hζ, hH_norm w (mem_ball_self hρ_pos)] at hnorm_eq
     linarith [Real.exp_injective hnorm_eq]
   have hu_cont : ContinuousOn S.u (Ann r) :=
     (continuousOn_const.mul (continuous_norm.continuousOn.log fun w hw =>
       norm_ne_zero_iff.mpr ((mem_Ann_iff hr w).mp hw).1)).add
     (continuous_re.comp_continuousOn S.F₀_smooth.continuousOn)
   have hEc_open : IsOpen (interior (Ann r) \ E) := by
     rw [show interior (Ann r) \ E = interior (Ann r) ∩ (S.u ⁻¹' ({0}ᶜ)) by ext w; simp [E]]
     exact (hu_cont.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_compl_singleton
   have hE_eq : interior (Ann r) ⊆ E := by
     rcases (isPreconnected_interior_Ann hr).subset_or_subset hE_open hEc_open disjoint_sdiff_self_right
         (fun w hw => by by_cases h : w ∈ E <;> simp [h, hw]) with h1 | h2
     · exact h1
     · exfalso; exact (h2 hz).2 ⟨hz, h0.symm⟩
   have hγOut_ann : γOut r 0 ∈ Ann r := by
     rw [mem_Ann_iff hr]; refine ⟨γOut_ne_zero (by linarith) 0, ?_, by rw [norm_γOut (by linarith)]⟩
     rw [norm_γOut (by linarith)]; exact le_trans (radBound_bounds (γOut_ne_zero (by linarith) 0)).2 hr.le
   have h1 : Tendsto S.u (𝓝[interior (Ann r)] (γOut r 0)) (𝓝 (S.u (γOut r 0))) :=
     (hu_cont (γOut r 0) hγOut_ann).mono_left (nhdsWithin_mono _ interior_subset)
   have h2 : Tendsto S.u (𝓝[interior (Ann r)] (γOut r 0)) (𝓝 0) :=
     tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hE_eq hy).2.symm)
   have : (𝓝[interior (Ann r)] (γOut r 0)).NeBot :=
     mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_interior_Ann hr]; exact hγOut_ann)
   have hval : S.u (γOut r 0) = 0 := tendsto_nhds_unique h1 h2
   have hval1 : S.u (γOut r 0) = 1 := by unfold u; rw [norm_γOut (by linarith), S.u_γOut 0]
   linarith
 · refine lt_of_le_of_ne hbd.2 ?_
   intro h1
   have hall := hclopen_const 1 (fun w hw => (S.u_bounds (interior_subset hw)).2) ⟨z, hz, h1⟩
   have hγIn_ann : γIn 0 ∈ Ann r := by
     rw [mem_Ann_iff hr]; have hrb := ((mem_range_γIn_iff (γIn 0)).mp ⟨0, rfl⟩).2
     exact ⟨γIn_ne_zero 0, hrb.symm.le, by rw [norm_γIn]; exact le_trans (rIn_le_one _) hr.le⟩
   have hval := hall (γIn 0) hγIn_ann
   have hval0 : S.u (γIn 0) = 0 := S.u_γIn 0
   linarith
noncomputable def θOut {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (t : ℝ) : ℝ :=
 2 * π * t + S.L * (S.F₀ (γOut r t)).im
noncomputable def θIn {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (t : ℝ) : ℝ :=
 2 * π * t + S.L * (S.F₀ (γIn t)).im
lemma θOut_add_one {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (t : ℝ) :
   S.θOut (t + 1) = S.θOut t + 2 * π := by
 simp only [θOut, γOut_periodic r t]; ring
lemma θIn_add_one {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (t : ℝ) :
   S.θIn (t + 1) = S.θIn t + 2 * π := by
 simp only [θIn, γIn_periodic t]; ring
lemma f_γOut_eq {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (t : ℝ) :
   S.f (γOut r t) = (S.r' : ℂ) * exp ((S.θOut t : ℂ) * I) := by
 simp only [f, r', θOut, γOut]
 have hr_eq : (r : ℂ) = exp ((Real.log r : ℂ)) := by
   rw [← ofReal_exp, Real.exp_log (by linarith)]
 have hsplit : (S.L : ℂ) * S.F₀ (γOut r t) =
     (((S.L * (S.F₀ (γOut r t)).re : ℝ) : ℂ) + ((S.L * (S.F₀ (γOut r t)).im : ℝ) : ℂ) * I) := by
   apply Complex.ext <;> simp
 have hre : Real.log r + S.L * (S.F₀ (γOut r t)).re = S.L := by
   have h := S.u_γOut t; unfold L; field_simp [S.a_pos.ne']; linarith
 calc (r : ℂ) * exp (2 * π * I * (t : ℂ)) * exp ((S.L : ℂ) * S.F₀ (γOut r t))
     = exp (Real.log r : ℂ) * exp (2 * π * I * (t : ℂ)) *
         exp (((S.L * (S.F₀ (γOut r t)).re : ℝ) : ℂ) + ((S.L * (S.F₀ (γOut r t)).im : ℝ) : ℂ) * I) := by
       rw [← hr_eq, hsplit]
   _ = exp ((Real.log r + S.L * (S.F₀ (γOut r t)).re : ℝ) : ℂ) *
         exp (((2 * π * t + S.L * (S.F₀ (γOut r t)).im : ℝ) : ℂ) * I) := by
       rw [← exp_add, ← exp_add, ← exp_add]; congr 1; push_cast; ring
   _ = (Real.exp S.L : ℂ) * exp (((2 * π * t + S.L * (S.F₀ (γOut r t)).im : ℝ) : ℂ) * I) := by
       rw [hre, ofReal_exp]
lemma f_γIn_eq {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (t : ℝ) :
   S.f (γIn t) = exp ((S.θIn t : ℂ) * I) := by
 simp only [f, θIn]
 have hnorm : ‖γIn t‖ = rIn (2 * π * t) := norm_γIn t
 have hr_eq : (rIn (2 * π * t) : ℂ) = exp ((Real.log ‖γIn t‖ : ℂ)) := by
   rw [← ofReal_exp, hnorm, Real.exp_log (rIn_pos _)]
 have hsplit : (S.L : ℂ) * S.F₀ (γIn t) =
     (((S.L * (S.F₀ (γIn t)).re : ℝ) : ℂ) + ((S.L * (S.F₀ (γIn t)).im : ℝ) : ℂ) * I) := by
   apply Complex.ext <;> simp
 have hre : Real.log ‖γIn t‖ + S.L * (S.F₀ (γIn t)).re = 0 := by
   have h := S.u_γIn t; unfold L; field_simp [S.a_pos.ne']; linarith
 have hγ_eq : γIn t = exp (Real.log ‖γIn t‖ : ℂ) * exp (2 * π * I * (t : ℂ)) := by
   conv_lhs => unfold γIn; rw [hr_eq]
 rw [hsplit]
 calc γIn t * exp (((S.L * (S.F₀ (γIn t)).re : ℝ) : ℂ) + ((S.L * (S.F₀ (γIn t)).im : ℝ) : ℂ) * I)
     = exp (Real.log ‖γIn t‖ : ℂ) * exp (2 * π * I * (t : ℂ)) *
         exp (((S.L * (S.F₀ (γIn t)).re : ℝ) : ℂ) + ((S.L * (S.F₀ (γIn t)).im : ℝ) : ℂ) * I) := by
       congr 1
   _ = exp ((Real.log ‖γIn t‖ + S.L * (S.F₀ (γIn t)).re : ℝ) : ℂ) *
         exp (((2 * π * t + S.L * (S.F₀ (γIn t)).im : ℝ) : ℂ) * I) := by
       rw [← exp_add, ← exp_add, ← exp_add]; congr 1; push_cast; ring
   _ = exp (((2 * π * t + S.L * (S.F₀ (γIn t)).im : ℝ) : ℂ) * I) := by
       rw [hre, ofReal_zero, exp_zero, one_mul]
lemma hasDerivAt_θOut {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (t : ℝ) :
   HasDerivAt S.θOut (2 * π * S.L * (S.a + (γOut r t * S.G₀ (γOut r t)).re)) t := by
 have hγ_mem : ∀ s : ℝ, γOut r s ∈ Ann r := fun s => by
   rw [mem_Ann_iff hr]; refine ⟨γOut_ne_zero (by linarith) s, ?_, by rw [norm_γOut (by linarith)]⟩
   rw [norm_γOut (by linarith)]; exact le_trans (radBound_bounds (γOut_ne_zero (by linarith) s)).2 hr.le
 have hγd : HasDerivAt (γOut r) (2 * π * I * γOut r t) t := by
   rw [← deriv_γOut r t]; exact ((contDiff_γOut r).differentiable (by simp) t).hasDerivAt
 have hcomp := ((S.F₀_hasDerivWithin _ (hγ_mem t)).hasFDerivWithinAt.restrictScalars ℝ).comp_hasDerivAt
   t hγd (Eventually.of_forall hγ_mem)
 have him : HasDerivAt (fun s => (S.F₀ (γOut r s)).im) (2 * π * (γOut r t * S.G₀ (γOut r t)).re) t := by
   refine (imCLM.hasFDerivAt.comp_hasDerivAt t hcomp).congr_deriv ?_
   simp only [ContinuousLinearMap.coe_restrictScalars', toSpanSingleton_apply,
     smul_eq_mul, Complex.imCLM_apply]
   rw [show (2 * π * I * γOut r t) * S.G₀ (γOut r t) =
     ((2 * π : ℝ) : ℂ) * (I * (γOut r t * S.G₀ (γOut r t))) by push_cast; ring]
   simp [mul_im]
 have hlin : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
   simpa using (hasDerivAt_id t).const_mul (2 * π)
 refine (hlin.add (him.const_mul S.L)).congr_deriv ?_
 unfold L; field_simp [S.a_pos.ne']
lemma strictMono_θOut {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) : StrictMono S.θOut :=
 strictMono_of_deriv_pos fun t => by
   rw [(S.hasDerivAt_θOut t).deriv]
   have hpos1 : 0 < 1 / (Real.log r + 1 / 2) := one_div_pos.mpr (by linarith [log_pos hr])
   have hpos2 : 0 < S.a + (γOut r t * S.G₀ (γOut r t)).re := lt_of_lt_of_le hpos1 (S.outer_normal_pos t)
   have hL := S.L_pos
   positivity
lemma circle_bijection_of_angle {ρ : ℝ} (hρ : 0 < ρ) {γ : ℝ → ℂ} {F : ℂ → ℂ} {θ : ℝ → ℝ}
   (hγ_per : Periodic γ 1)
   (_hγ_inj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k)
   (hF_eq : ∀ t, F (γ t) = (ρ : ℂ) * exp ((θ t : ℂ) * I))
   (hθ_strict : StrictMono θ) (hθ_cont : Continuous θ)
   (hθ_step : ∀ t, θ (t + 1) = θ t + 2 * π) :
   F '' range γ = sphere 0 ρ ∧ InjOn F (range γ) := by
 have hθ_int : ∀ (k : ℤ) (t : ℝ), θ (t + k) = θ t + k * (2 * π) := fun k => by
   induction k using Int.induction_on with
   | zero => intro t; simp
   | succ n ih => intro t; push_cast at ih ⊢; rw [← add_assoc, hθ_step, ih]; ring
   | pred n ih =>
     intro t
     have h := hθ_step (t + (-(n : ℤ) - 1 : ℤ))
     have h1 : t + (-(n : ℤ) - 1 : ℤ) + 1 = t + (-(n : ℤ) : ℤ) := by push_cast; ring
     rw [h1, ih] at h; push_cast at h ⊢; linarith
 constructor
 · ext w
   simp only [Set.mem_image, Set.mem_range, mem_sphere, dist_zero_right]
   constructor
   · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
     rw [hF_eq t, norm_mul, norm_real, norm_of_nonneg hρ.le, norm_exp_ofReal_mul_I, mul_one]
   · intro hw
     have hne : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; exact hρ)
     set α : ℝ := arg w
     set k : ℤ := ⌊(α - θ 0) / (2 * π)⌋
     set α' : ℝ := α - k * (2 * π)
     have hα_lo : θ 0 ≤ α' := by
       have h1 := Int.floor_le ((α - θ 0) / (2 * π))
       have h2 := (le_div_iff₀ (by positivity : 0 < 2 * π)).mp h1
       simp only [α']; linarith
     have hα_hi : α' ≤ θ 1 := by
       have h1 := Int.lt_floor_add_one ((α - θ 0) / (2 * π))
       have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * π)).mp h1
       have hθ1 : θ 1 = θ 0 + 2 * π := by simpa using hθ_step 0
       simp only [α']; linarith
     rcases intermediate_value_Icc zero_le_one hθ_cont.continuousOn ⟨hα_lo, hα_hi⟩ with ⟨t, _, ht⟩
     refine ⟨γ t, ⟨t, rfl⟩, ?_⟩
     rw [hF_eq t, ht]
     have hexp : exp ((α' : ℂ) * I) = exp ((α : ℂ) * I) := by
       rw [exp_eq_exp_iff_exists_int]
       exact ⟨-k, by simp only [α']; push_cast; ring⟩
     rw [hexp, ← hw]; exact norm_mul_exp_arg_mul_I w
 · rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ heq
   rw [hF_eq t₁, hF_eq t₂] at heq
   have hexp := mul_left_cancel₀ (ofReal_ne_zero.mpr hρ.ne') heq
   rw [exp_eq_exp_iff_exists_int] at hexp
   rcases hexp with ⟨k, hk⟩
   have him := congrArg Complex.im hk
   simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im,
     mul_one, mul_zero, zero_mul, add_zero, sub_zero, add_im, Complex.intCast_re, Complex.intCast_im,
     re_ofNat, im_ofNat] at him
   have hθ_eq : θ t₁ = θ (t₂ + k) := by rw [hθ_int k t₂]; linarith
   have ht_eq : t₁ = t₂ + k := hθ_strict.injective hθ_eq
   rw [ht_eq]; simpa [mul_one] using hγ_per.int_mul k t₂
lemma deriv_γIn_div_γIn_im (t : ℝ) : (deriv γIn t / γIn t).im = 2 * π := by
 have hd1 : HasDerivAt (fun s : ℝ => (rIn (2 * π * s) : ℂ))
     (((2 * π * deriv rIn (2 * π * t) : ℝ) : ℂ)) t := by
   have h1 := ((contDiff_rIn.differentiable (by simp) (2 * π * t)).hasDerivAt).comp t
     ((hasDerivAt_id t).const_mul (2 * π))
   exact (h1.congr_deriv (by ring)).ofReal_comp
 have hd2 : HasDerivAt (fun s : ℝ => exp (2 * π * I * (s : ℂ)))
     (2 * π * I * exp (2 * π * I * (t : ℂ))) t := by
   have h1 := ((hasDerivAt_id t).ofReal_comp.const_mul (2 * π * I)).cexp
   exact h1.congr_deriv (by simp; ring)
 have hdγ : deriv γIn t =
     ((2 * π * deriv rIn (2 * π * t) : ℝ) : ℂ) * exp (2 * π * I * (t : ℂ)) +
     (rIn (2 * π * t) : ℂ) * (2 * π * I * exp (2 * π * I * (t : ℂ))) :=
   (hd1.mul hd2).deriv
 have hne_r : (rIn (2 * π * t) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (rIn_pos _).ne'
 have hne_e : exp (2 * π * I * (t : ℂ)) ≠ 0 := exp_ne_zero _
 have hdiv : deriv γIn t / γIn t =
     ((2 * π * deriv rIn (2 * π * t) / rIn (2 * π * t) : ℝ) : ℂ) +
     ((2 * π : ℝ) : ℂ) * I := by
   rw [hdγ]
   unfold γIn
   push_cast; field_simp [hne_r, hne_e]
 rw [hdiv]; simp
lemma hasDerivAt_θIn {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (t : ℝ) :
   HasDerivAt S.θIn (S.L * (((S.a : ℂ) / γIn t + S.G₀ (γIn t)) * deriv γIn t).im) t := by
 have hγ_mem : ∀ s : ℝ, γIn s ∈ Ann r := fun s => by
   rw [mem_Ann_iff hr]; have hrb := ((mem_range_γIn_iff (γIn s)).mp ⟨s, rfl⟩).2
   exact ⟨γIn_ne_zero s, hrb.symm.le, by rw [norm_γIn]; exact le_trans (rIn_le_one _) hr.le⟩
 have hγd : HasDerivAt γIn (deriv γIn t) t := (contDiff_γIn.differentiable (by simp) t).hasDerivAt
 have hcomp := ((S.F₀_hasDerivWithin _ (hγ_mem t)).hasFDerivWithinAt.restrictScalars ℝ).comp_hasDerivAt
   t hγd (Eventually.of_forall hγ_mem)
 have him : HasDerivAt (fun s => (S.F₀ (γIn s)).im) (S.G₀ (γIn t) * deriv γIn t).im t := by
   refine (imCLM.hasFDerivAt.comp_hasDerivAt t hcomp).congr_deriv ?_
   simp only [ContinuousLinearMap.coe_restrictScalars', toSpanSingleton_apply,
     smul_eq_mul, Complex.imCLM_apply, mul_comm]
 have hlin : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
   simpa using (hasDerivAt_id t).const_mul (2 * π)
 refine (hlin.add (him.const_mul S.L)).congr_deriv ?_
 have h1 : (((S.a : ℂ) / γIn t + S.G₀ (γIn t)) * deriv γIn t).im =
     S.a * (deriv γIn t / γIn t).im + (S.G₀ (γIn t) * deriv γIn t).im := by
   rw [add_mul, add_im, show (S.a : ℂ) / γIn t * deriv γIn t = (S.a : ℂ) * (deriv γIn t / γIn t) by ring]
   simp [mul_im]
 rw [h1, deriv_γIn_div_γIn_im t]
 unfold L; field_simp [S.a_pos.ne']
lemma exists_interior_disk_at_γIn {r : ℝ} (hr : 1 < r) (t₀ : ℝ) :
   let z₀ : ℂ := γIn t₀
   let ν : ℂ := (-I * deriv γIn t₀) / (‖deriv γIn t₀‖ : ℂ)
   ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ ball (z₀ + (ρ : ℂ) * ν) ρ ⊆ interior (Ann r) := by
 set z₀ : ℂ := γIn t₀
 set T : ℂ := deriv γIn t₀
 have hz₀_ne : z₀ ≠ 0 := γIn_ne_zero t₀
 have hT_ne : T ≠ 0 := deriv_γIn_ne_zero t₀
 have hz₀_ge : (1 / 2 : ℝ) ≤ ‖z₀‖ := by rw [norm_γIn]; exact half_le_rIn _
 have hz₀_le : ‖z₀‖ ≤ 1 := by rw [norm_γIn]; exact rIn_le_one _
 set ν : ℂ := (-I * T) / (‖T‖ : ℂ)
 have hν_norm : ‖ν‖ = 1 := by
   simp only [ν, norm_div, norm_mul, norm_neg, norm_I, one_mul, norm_real,
     norm_of_nonneg (norm_nonneg T)]
   exact div_self (norm_ne_zero_iff.mpr hT_ne)
 let Φ : ℂ → ℝ := fun z => ‖z‖ - radBound z
 have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ ({0}ᶜ : Set ℂ) := by
   have hsm_norm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ => ‖z‖) ({0}ᶜ : Set ℂ) :=
     fun z hz => (contDiffAt_norm ℝ hz).contDiffWithinAt
   have hsm_rb : ContDiffOn ℝ (⊤ : ℕ∞) radBound ({0}ᶜ : Set ℂ) :=
     contDiff_rInCos.comp_contDiffOn
       (reCLM.contDiff.contDiffOn.div hsm_norm fun z hz => norm_ne_zero_iff.mpr hz)
   exact hsm_norm.sub hsm_rb
 have hnot0 : closedBall z₀ (1 / 4) ⊆ ({0}ᶜ : Set ℂ) := fun z hz h0 => by
   rw [mem_closedBall, h0, dist_zero_left] at hz; linarith
 have hΦ_lip2 : ∃ L₂ : ℝ, 0 ≤ L₂ ∧ ∀ z ∈ closedBall z₀ (1 / 4),
     |Φ z - Φ z₀ - fderiv ℝ Φ z₀ (z - z₀)| ≤ L₂ * ‖z - z₀‖ ^ 2 := by
   have hfd_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) ({0}ᶜ : Set ℂ) :=
     (hΦ_sm.fderivWithin isOpen_ne.uniqueDiffOn (m := (⊤ : ℕ∞)) (by simp)).congr fun z hz =>
       (fderivWithin_of_isOpen isOpen_ne hz).symm
   have hfd2_cont : ContinuousOn (fun z => ‖fderiv ℝ (fderiv ℝ Φ) z‖) (closedBall z₀ (1 / 4)) :=
     ((hfd_sm.fderivWithin isOpen_ne.uniqueDiffOn (m := (⊤ : ℕ∞)) (by simp)).congr fun z hz =>
       (fderivWithin_of_isOpen isOpen_ne hz).symm).continuousOn.norm.mono hnot0
   rcases (isCompact_closedBall z₀ (1 / 4)).exists_bound_of_continuousOn hfd2_cont with ⟨M0, hM0⟩
   set L₂ : ℝ := max M0 0
   refine ⟨L₂, le_max_right _ _, fun z hz => ?_⟩
   have hlip_fd : ∀ x ∈ closedBall z₀ (1 / 4), ‖fderiv ℝ Φ x - fderiv ℝ Φ z₀‖ ≤ L₂ * ‖x - z₀‖ := fun x hx =>
     Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := closedBall z₀ (1 / 4))
       (f := fderiv ℝ Φ) (f' := fderiv ℝ (fderiv ℝ Φ)) (C := L₂)
       (fun w hw => (hfd_sm.contDiffAt (isOpen_ne.mem_nhds (hnot0 hw))).differentiableAt (by simp)
         |>.hasFDerivAt.hasFDerivWithinAt)
       (fun w hw => by
         have h1 := hM0 w hw
         rw [norm_eq_abs, abs_of_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ Φ) w))] at h1
         exact le_trans h1 (le_max_left _ _))
       (convex_closedBall z₀ (1 / 4)) (Metric.mem_closedBall_self (by norm_num)) hx
   let ψ : ℂ → ℝ := fun x => Φ x - fderiv ℝ Φ z₀ x
   have hψ_bd := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
     (s := closedBall z₀ ‖z - z₀‖) (f := ψ) (f' := fun x => fderiv ℝ Φ x - fderiv ℝ Φ z₀)
     (C := L₂ * ‖z - z₀‖)
     (fun x hx => by
       have hx4 : x ∈ closedBall z₀ (1 / 4) := by
         have hz4 : ‖z - z₀‖ ≤ 1 / 4 := by simpa [mem_closedBall, dist_eq_norm] using hz
         exact Metric.closedBall_subset_closedBall hz4 hx
       exact ((hΦ_sm.contDiffAt (isOpen_ne.mem_nhds (hnot0 hx4))).differentiableAt (by simp)
         |>.hasFDerivAt.sub (fderiv ℝ Φ z₀).hasFDerivAt).hasFDerivWithinAt)
     (fun x hx => by
       have hz4 : ‖z - z₀‖ ≤ 1 / 4 := by simpa [mem_closedBall, dist_eq_norm] using hz
       have hx4 : x ∈ closedBall z₀ (1 / 4) := Metric.closedBall_subset_closedBall hz4 hx
       have hxd : ‖x - z₀‖ ≤ ‖z - z₀‖ := by simpa [mem_closedBall, dist_eq_norm] using hx
       exact le_trans (hlip_fd x hx4) (mul_le_mul_of_nonneg_left hxd (le_max_right _ _)))
     (convex_closedBall z₀ ‖z - z₀‖) (Metric.mem_closedBall_self (norm_nonneg _))
     (mem_closedBall.mpr (by rw [dist_eq_norm]))
   have hψ_eq : ψ z - ψ z₀ = Φ z - Φ z₀ - fderiv ℝ Φ z₀ (z - z₀) := by
     simp only [ψ, map_sub]; ring
   rw [hψ_eq, norm_eq_abs] at hψ_bd
   nlinarith [hψ_bd]
 rcases hΦ_lip2 with ⟨L₂, hL₂, hΦ_tay⟩
 have hΦ_z₀ : Φ z₀ = 0 := by
   simp only [Φ]; exact sub_eq_zero.mpr ((mem_range_γIn_iff z₀).mp ⟨t₀, rfl⟩).2
 have hDΦ_T : fderiv ℝ Φ z₀ T = 0 := by
   have hΦ_at : HasFDerivAt Φ (fderiv ℝ Φ z₀) z₀ :=
     (hΦ_sm.contDiffAt (isOpen_ne.mem_nhds hz₀_ne)).differentiableAt (by simp) |>.hasFDerivAt
   have hγd : HasDerivAt γIn T t₀ := (contDiff_γIn.differentiable (by simp) t₀).hasDerivAt
   have hc : HasDerivAt (fun t => Φ (γIn t)) (fderiv ℝ Φ z₀ T) t₀ := by
     simpa [comp_def] using hΦ_at.comp_hasDerivAt t₀ hγd
   have h0 : (fun t => Φ (γIn t)) = fun _ => 0 := funext fun t =>
     sub_eq_zero.mpr ((mem_range_γIn_iff (γIn t)).mp ⟨t, rfl⟩).2
   rw [h0] at hc
   exact hc.unique (hasDerivAt_const t₀ (0 : ℝ))
 have hDΦ_dir : ∀ v : ℂ, fderiv ℝ Φ z₀ v = (v * starRingEnd ℂ ν).re * fderiv ℝ Φ z₀ ν := fun v => by
   set uT : ℂ := T / (‖T‖ : ℂ)
   have huT_norm : ‖uT‖ = 1 := by
     simp only [uT, norm_div, norm_real, norm_of_nonneg (norm_nonneg T)]
     exact div_self (norm_ne_zero_iff.mpr hT_ne)
   have hν_eq : ν = -I * uT := by simp only [ν, uT]; ring
   have hv_decomp : v = (v * starRingEnd ℂ uT).re • uT + (v * starRingEnd ℂ ν).re • ν := by
     have huT_mul : uT * starRingEnd ℂ uT = 1 := by
       rw [Complex.mul_conj, normSq_eq_norm_sq, huT_norm]; norm_num
     have h1' : (v * starRingEnd ℂ ν).re = -(v * starRingEnd ℂ uT).im := by
       rw [hν_eq, map_mul, map_neg, conj_I, neg_neg, show v * (I * starRingEnd ℂ uT) =
         I * (v * starRingEnd ℂ uT) by ring]
       simp [mul_re]
     rw [h1', hν_eq, real_smul, real_smul]
     have hsplit : v * starRingEnd ℂ uT = ((v * starRingEnd ℂ uT).re : ℂ) + ((v * starRingEnd ℂ uT).im : ℂ) * I :=
       (re_add_im _).symm
     calc v = (v * starRingEnd ℂ uT) * uT := by rw [mul_assoc, mul_comm (starRingEnd ℂ uT), huT_mul, mul_one]
       _ = (((v * starRingEnd ℂ uT).re : ℂ) + ((v * starRingEnd ℂ uT).im : ℂ) * I) * uT := by
         conv_lhs => rw [hsplit]
       _ = ((v * starRingEnd ℂ uT).re : ℂ) * uT + ((-(v * starRingEnd ℂ uT).im : ℝ) : ℂ) * (-I * uT) := by
         push_cast; ring
   have hDΦ_uT : fderiv ℝ Φ z₀ uT = 0 := by
     have huT_sm : uT = (‖T‖⁻¹ : ℝ) • T := by simp [uT, real_smul, div_eq_inv_mul]
     rw [huT_sm, map_smul, hDΦ_T, smul_zero]
   conv_lhs => rw [hv_decomp]
   rw [map_add, map_smul, map_smul, hDΦ_uT, smul_zero, zero_add, smul_eq_mul]
 have hDΦ_ν_pos : 0 < fderiv ℝ Φ z₀ ν := by
   have hDΦ_rad : fderiv ℝ Φ z₀ (z₀ / (‖z₀‖ : ℂ)) = 1 := by
     have hΦ_at : HasFDerivAt Φ (fderiv ℝ Φ z₀) (z₀ + ((0 : ℝ) : ℂ) * (z₀ / (‖z₀‖ : ℂ))) := by
       simpa only [ofReal_zero, zero_mul, add_zero] using
         ((hΦ_sm.contDiffAt (isOpen_ne.mem_nhds hz₀_ne)).differentiableAt (by simp) |>.hasFDerivAt)
     have hline : HasDerivAt (fun s : ℝ => z₀ + (s : ℂ) * (z₀ / (‖z₀‖ : ℂ))) (z₀ / (‖z₀‖ : ℂ)) 0 := by
       simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (z₀ / (‖z₀‖ : ℂ))).const_add z₀
     have hc : HasDerivAt (fun s : ℝ => Φ (z₀ + (s : ℂ) * (z₀ / (‖z₀‖ : ℂ)))) (fderiv ℝ Φ z₀ (z₀ / (‖z₀‖ : ℂ))) 0 := by
       simpa [comp_def] using hΦ_at.comp_hasDerivAt (0 : ℝ) hline
     have hev : (fun s : ℝ => Φ (z₀ + (s : ℂ) * (z₀ / (‖z₀‖ : ℂ)))) =ᶠ[𝓝 (0 : ℝ)] fun s => s := by
       have hmem : Ioi (-‖z₀‖) ∈ 𝓝 (0 : ℝ) :=
         isOpen_Ioi.mem_nhds (show -‖z₀‖ < 0 by linarith [norm_pos_iff.mpr hz₀_ne])
       refine Eventually.mono hmem fun s hs => ?_
       dsimp only
       have hpos : 0 < 1 + s / ‖z₀‖ := by
         have : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
         rw [show 1 + s / ‖z₀‖ = (‖z₀‖ + s) / ‖z₀‖ by field_simp [this.ne']]
         exact div_pos (by linarith [hs]) this
       have hsm : z₀ + (s : ℂ) * (z₀ / (‖z₀‖ : ℂ)) = (1 + s / ‖z₀‖) • z₀ := by
         rw [real_smul]; push_cast; field_simp [ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₀_ne)]
       rw [hsm]; simp only [Φ, radBound_smul hpos, norm_smul, norm_of_nonneg hpos.le]
       have hrb : radBound z₀ = ‖z₀‖ := ((mem_range_γIn_iff z₀).mp ⟨t₀, rfl⟩).2.symm
       rw [hrb]; field_simp [norm_ne_zero_iff.mpr hz₀_ne]; ring
     exact hc.unique ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hev)
   have hdot_pos : 0 < ((z₀ / (‖z₀‖ : ℂ)) * starRingEnd ℂ ν).re := by
     have hconj_eq : ((z₀ / (‖z₀‖ : ℂ)) * starRingEnd ℂ ν).re = (starRingEnd ℂ (z₀ / (‖z₀‖ : ℂ)) * ν).re := by
       rw [← conj_re (starRingEnd ℂ (z₀ / (‖z₀‖ : ℂ)) * ν), map_mul, RingHomCompTriple.comp_apply]
       simp
     rw [hconj_eq]
     have hcz : starRingEnd ℂ z₀ = ((‖z₀‖ ^ 2 : ℝ) : ℂ) / z₀ := by
       rw [eq_div_iff hz₀_ne, mul_comm, Complex.mul_conj, normSq_eq_norm_sq]
     have h1 : starRingEnd ℂ (z₀ / (‖z₀‖ : ℂ)) * ν =
         ((‖z₀‖ / ‖T‖ : ℝ) : ℂ) * (-I * (T / z₀)) := by
       simp only [ν, map_div₀, conj_ofReal, hcz]
       have hnz : (‖z₀‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₀_ne)
       have hnT : (‖T‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hT_ne)
       push_cast; field_simp [hnz, hnT, hz₀_ne]
     rw [h1]
     simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
       neg_re, I_re, I_im, neg_mul, one_mul]
     rw [deriv_γIn_div_γIn_im t₀]
     have hpos1 : 0 < ‖z₀‖ / ‖T‖ := div_pos (norm_pos_iff.mpr hz₀_ne) (norm_pos_iff.mpr hT_ne)
     have hpos2 : 0 < 2 * π := by positivity
     nlinarith
   have hmul := hDΦ_dir (z₀ / (‖z₀‖ : ℂ))
   rw [hDΦ_rad] at hmul
   nlinarith
 set ρ : ℝ := min (1 / 8) (min ((r - 1) / 4) (fderiv ℝ Φ z₀ ν / (4 * L₂ + 1)))
 have hρ_pos : 0 < ρ := lt_min (by norm_num) (lt_min (by linarith) (div_pos hDΦ_ν_pos (by positivity)))
 refine ⟨ρ, hρ_pos, min_le_left _ _, ?_⟩
 set c : ℂ := z₀ + (ρ : ℂ) * ν
 intro z hz
 have hdist : ‖z - c‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hz
 have hdist_z₀ : ‖z - z₀‖ < 2 * ρ := by
   have h1 := norm_sub_le (z - c) (z₀ - c)
   have h2 : z - z₀ = (z - c) - (z₀ - c) := by ring
   have h3 : ‖z₀ - c‖ = ρ := by
     simp only [c, sub_add_cancel_left, norm_neg, norm_mul, norm_real,
       norm_of_nonneg hρ_pos.le, hν_norm, mul_one]
   rw [h2]; linarith
 have hz_ball4 : z ∈ closedBall z₀ (1 / 4) := by
   rw [mem_closedBall, dist_eq_norm]
   linarith [min_le_left (1 / 8 : ℝ) (min ((r - 1) / 4) (fderiv ℝ Φ z₀ ν / (4 * L₂ + 1)))]
 have hnorm_sq : ‖z - z₀‖ ^ 2 < 2 * ρ * ((z - z₀) * starRingEnd ℂ ν).re := by
   set w : ℂ := z - z₀
   have hwc : z - c = w - (ρ : ℂ) * ν := by simp only [w, c]; ring
   have hsq : ‖w - (ρ : ℂ) * ν‖ ^ 2 = ‖w‖ ^ 2 - 2 * ρ * (w * starRingEnd ℂ ν).re + ρ ^ 2 := by
     have hν_sq : ν.re * ν.re + ν.im * ν.im = 1 := by
       have h1 : Complex.normSq ν = 1 := by rw [normSq_eq_norm_sq, hν_norm]; norm_num
       simpa [Complex.normSq_apply] using h1
     rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
     simp only [Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im,
       ofReal_re, ofReal_im, conj_re, conj_im]
     nlinarith [hν_sq]
   have hlt : ‖w - (ρ : ℂ) * ν‖ ^ 2 < ρ ^ 2 := by
     rw [← hwc]; nlinarith [norm_nonneg (z - c)]
   linarith
 have hΦ_pos : 0 < Φ z := by
   have hne_z₀ : z ≠ z₀ := by
     intro heq; subst heq; rw [sub_self, norm_zero] at hnorm_sq; simp at hnorm_sq
   have hw_pos : 0 < ‖z - z₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_z₀))
   have htay := (abs_le.mp (hΦ_tay z hz_ball4)).1
   rw [hΦ_z₀, sub_zero, hDΦ_dir (z - z₀)] at htay
   have hρ_le : ρ ≤ fderiv ℝ Φ z₀ ν / (4 * L₂ + 1) :=
     le_trans (min_le_right _ _) (min_le_right _ _)
   have h1 : (4 * L₂ + 1) * ρ ≤ fderiv ℝ Φ z₀ ν := by
     have := (le_div_iff₀ (by positivity : 0 < 4 * L₂ + 1)).mp hρ_le; linarith
   have h2 : 2 * ρ * (L₂ * ‖z - z₀‖ ^ 2) < 2 * ρ * (((z - z₀) * starRingEnd ℂ ν).re * fderiv ℝ Φ z₀ ν) := by
     have hmul1 : 2 * ρ * L₂ < fderiv ℝ Φ z₀ ν := by nlinarith
     have h3 : (2 * ρ * L₂) * ‖z - z₀‖ ^ 2 < fderiv ℝ Φ z₀ ν * ‖z - z₀‖ ^ 2 :=
       mul_lt_mul_of_pos_right hmul1 hw_pos
     have h4 : fderiv ℝ Φ z₀ ν * ‖z - z₀‖ ^ 2 < fderiv ℝ Φ z₀ ν * (2 * ρ * ((z - z₀) * starRingEnd ℂ ν).re) :=
       mul_lt_mul_of_pos_left hnorm_sq hDΦ_ν_pos
     linarith
   have h3 : L₂ * ‖z - z₀‖ ^ 2 < ((z - z₀) * starRingEnd ℂ ν).re * fderiv ℝ Φ z₀ ν := by
     nlinarith [hρ_pos]
   linarith
 have hz_ne0 : z ≠ 0 := hnot0 hz_ball4
 have hz_ltr : ‖z‖ < r := by
   have h1 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by simpa [sub_add_cancel] using norm_add_le z₀ (z - z₀)
   have hρ_r : ρ ≤ (r - 1) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
   linarith
 rw [interior_Ann hr]
 exact ⟨by rw [mem_ball, dist_zero_right]; exact hz_ltr, ⟨hz_ne0, by simp only [Φ] at hΦ_pos; linarith⟩⟩
lemma strictMono_θIn {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) : StrictMono S.θIn := by
 refine strictMono_of_deriv_pos fun t₀ => ?_
 rw [(S.hasDerivAt_θIn t₀).deriv]
 set z₀ : ℂ := γIn t₀
 set T : ℂ := deriv γIn t₀
 have hz₀_ne : z₀ ≠ 0 := γIn_ne_zero t₀
 have hT_ne : T ≠ 0 := deriv_γIn_ne_zero t₀
 have hz₀_ge : (1 / 2 : ℝ) ≤ ‖z₀‖ := by rw [norm_γIn]; exact half_le_rIn _
 set ν : ℂ := (-I * T) / (‖T‖ : ℂ)
 have hν_norm : ‖ν‖ = 1 := by
   simp only [ν, norm_div, norm_mul, norm_neg, norm_I, one_mul, norm_real,
     norm_of_nonneg (norm_nonneg T)]
   exact div_self (norm_ne_zero_iff.mpr hT_ne)
 rcases exists_interior_disk_at_γIn hr t₀ with ⟨ρ, hρ_pos, hρ8, hball_sub⟩
 set c : ℂ := z₀ + (ρ : ℂ) * ν
 have hc_ge : (1 / 4 : ℝ) ≤ ‖c‖ := by
   have h2 : ‖(ρ : ℂ) * ν‖ = ρ := by
     rw [norm_mul, norm_real, norm_of_nonneg hρ_pos.le, hν_norm, mul_one]
   have h3 : ‖z₀‖ ≤ ‖c‖ + ‖(ρ : ℂ) * ν‖ := by
     simpa only [c, add_sub_cancel_right] using norm_sub_le c ((ρ : ℂ) * ν)
   linarith
 have hsph_sub : sphere c (ρ / 2) ⊆ interior (Ann r) := fun z hz =>
   hball_sub (by rw [mem_ball]; rw [mem_sphere] at hz; linarith)
 have hu_cont_sph : ContinuousOn S.u (sphere c (ρ / 2)) := by
   refine ((continuousOn_const.mul (continuous_norm.continuousOn.log fun z hz =>
     norm_ne_zero_iff.mpr ((mem_Ann_iff hr z).mp (interior_subset (hsph_sub hz))).1)).add
     (continuous_re.comp_continuousOn (S.F₀_smooth.continuousOn.mono (hsph_sub.trans interior_subset))))
 have hsph_ne : (sphere c (ρ / 2)).Nonempty :=
   ⟨c + ((ρ / 2 : ℝ) : ℂ), by simp [hρ_pos.le]⟩
 rcases (isCompact_sphere c (ρ / 2)).exists_isMinOn hsph_ne hu_cont_sph with ⟨z_m, hzm_sph, hzm_min⟩
 set m : ℝ := S.u z_m
 have hm_pos : 0 < m := (S.u_strict_bounds (hsph_sub hzm_sph)).1
 let U : Set ℂ := ball 0 ρ \ closedBall 0 (ρ / 2)
 have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
 have hU_bdd : IsBounded U := isBounded_ball.subset sdiff_subset
 have hclU_sub : closure U ⊆ closedBall 0 ρ \ ball 0 (ρ / 2) := by
   refine closure_minimal (fun w hw => ⟨ball_subset_closedBall hw.1, fun hb => hw.2 (ball_subset_closedBall hb)⟩)
     (isClosed_closedBall.sdiff isOpen_ball)
 have hU_ne0 : ∀ w ∈ closure U, w ≠ 0 := fun w hw h0 => by
   have h1 := (hclU_sub hw).2
   rw [h0] at h1; exact h1 (mem_ball_self (half_pos hρ_pos))
 have hc_add_mem : ∀ w ∈ closure U, c + w ∈ Ann r := fun w hw => by
   have hw_le : ‖w‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using (hclU_sub hw).1
   have hcl_ball : c + w ∈ closedBall c ρ := by simpa [mem_closedBall, dist_eq_norm] using hw_le
   rw [← closure_ball c hρ_pos.ne'] at hcl_ball
   rw [← closure_interior_Ann hr]
   exact closure_mono hball_sub hcl_ball
 have hc_slit : ∀ w ∈ closedBall (0 : ℂ) ρ, (c + w) / c ∈ slitPlane := fun w hw => by
   left
   have hw_le : ‖w‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hw
   have hc_ne : c ≠ 0 := norm_pos_iff.mp (by linarith)
   have hdiv : ‖w / c‖ ≤ 1 / 2 := by
     rw [norm_div, div_le_iff₀ (by linarith)]; linarith
   have hre := (abs_le.mp (abs_re_le_norm (w / c))).1
   have h1 : (c + w) / c = 1 + w / c := by field_simp [hc_ne]
   rw [h1]; simp only [add_re, one_re]; linarith
 set k : ℝ := m / Real.log 2
 have hk_pos : 0 < k := div_pos hm_pos (log_pos (by norm_num))
 let F_bar : ℂ → ℂ := fun w =>
   (S.a : ℂ) * (Complex.log ((c + w) / c) + (Real.log ‖c‖ : ℂ)) + S.F₀ (c + w) - ((k * Real.log ρ : ℝ) : ℂ)
 have hF_bar_dc : DiffContOnCl ℂ F_bar U := by
   refine ⟨fun w hw => ?_, ?_⟩
   · have hcw_int : c + w ∈ interior (Ann r) :=
       hball_sub (by simpa [mem_ball, dist_eq_norm] using hw.1)
     have hlog : DifferentiableAt ℂ (fun ξ => Complex.log ((c + ξ) / c)) w := by
       change DifferentiableAt ℂ (Complex.log ∘ fun ξ => (c + ξ) / c) w
       exact (Complex.differentiableAt_log (hc_slit w (ball_subset_closedBall hw.1))).comp w
         ((differentiableAt_const c).add differentiableAt_id |>.div_const c)
     have hF : DifferentiableAt ℂ (fun ξ => S.F₀ (c + ξ)) w :=
       (S.F₀_hasDeriv (c + w) hcw_int).differentiableAt.comp w ((differentiableAt_const c).add differentiableAt_id)
     exact ((((hlog.add (differentiableAt_const _)).const_mul (S.a : ℂ)).add hF).sub
       (differentiableAt_const _)).differentiableWithinAt
   · have hlog_c : ContinuousOn (fun w => Complex.log ((c + w) / c)) (closure U) := fun w hw => by
       have h1 : ContinuousAt (Complex.log ∘ fun ξ => (c + ξ) / c) w :=
         ContinuousAt.comp (g := Complex.log) (f := fun ξ => (c + ξ) / c)
           (Complex.differentiableAt_log (hc_slit w (hclU_sub hw).1)).continuousAt
           ((continuousAt_const.add continuousAt_id).div_const c)
       exact h1.continuousWithinAt
     have hF_c : ContinuousOn (fun w => S.F₀ (c + w)) (closure U) :=
       S.F₀_smooth.continuousOn.comp (continuous_const.add continuous_id).continuousOn hc_add_mem
     exact (((continuousOn_const.mul (hlog_c.add continuousOn_const)).add hF_c).sub continuousOn_const)
 have hbar_val : ∀ w ∈ closure U, k * Real.log ‖w‖ + (F_bar w).re = S.u (c + w) - k * Real.log (ρ / ‖w‖) := fun w hw => by
   have hc_ne : c ≠ 0 := norm_pos_iff.mp (by linarith)
   have hcw_ne : c + w ≠ 0 := ((mem_Ann_iff hr (c + w)).mp (hc_add_mem w hw)).1
   have hw_ne : w ≠ 0 := hU_ne0 w hw
   simp only [F_bar, u, sub_re, add_re, mul_re, ofReal_re, ofReal_im,
     zero_mul, sub_zero, Complex.log_re, norm_div,
     Real.log_div (norm_ne_zero_iff.mpr hcw_ne) (norm_ne_zero_iff.mpr hc_ne),
     Real.log_div hρ_pos.ne' (norm_ne_zero_iff.mpr hw_ne)]
   ring
 have hbar_ge : ∀ w ∈ closure U, 0 ≤ k * Real.log ‖w‖ + (F_bar w).re := by
   refine log_re_ge_of_forall_mem_frontier_ge hU_open hU_bdd hU_ne0 hF_bar_dc fun w hw => ?_
   rw [hbar_val w hw.1]
   have hcl := hclU_sub hw.1
   have hw_le : ‖w‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hcl.1
   have hw_ge : ρ / 2 ≤ ‖w‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hcl.2
   have hnotU : w ∉ U := by have hw2 := hw.2; rwa [hU_open.interior_eq] at hw2
   rcases eq_or_lt_of_le hw_le with h1 | h1
   · rw [h1, div_self hρ_pos.ne', Real.log_one, mul_zero, sub_zero]
     exact (S.u_bounds (hc_add_mem w hw.1)).1
   · have h2 : ‖w‖ = ρ / 2 := by
       rcases eq_or_lt_of_le hw_ge with h | h
       · exact h.symm
       · exfalso; exact hnotU ⟨by simpa [mem_ball, dist_zero_right] using h1,
           by simpa [mem_closedBall, dist_zero_right, not_le] using h⟩
     rw [h2, show ρ / (ρ / 2) = 2 by field_simp [hρ_pos.ne']]
     have hk_mul : k * Real.log 2 = m := div_mul_cancel₀ m (log_pos (by norm_num)).ne'
     rw [hk_mul]
     have hcw_sph : c + w ∈ sphere c (ρ / 2) := by
       simpa [mem_sphere, dist_eq_norm] using h2
     have hm_le : m ≤ S.u (c + w) := hzm_min hcw_sph
     linarith
 have hseg_clU : ∀ s ∈ Icc (0 : ℝ) (ρ / 2), -((ρ - s : ℝ) : ℂ) * ν ∈ closure U := fun s hs => by
   rw [Metric.mem_closure_iff]
   intro ε hε
   set s' : ℝ := if s < ρ / 4 then s + min (ρ / 8) (ε / 2) else s - min (ρ / 8) (ε / 2)
   have hδ_pos : 0 < min (ρ / 8) (ε / 2) := lt_min (by linarith) (half_pos hε)
   have hs'_in : s' ∈ Ioo (0 : ℝ) (ρ / 2) := by
     simp only [s']
     split_ifs with h
     · exact ⟨by linarith [hs.1], by linarith [min_le_left (ρ / 8) (ε / 2)]⟩
     · exact ⟨by linarith [min_le_left (ρ / 8) (ε / 2)], by linarith [hs.2]⟩
   have hs'_dist : |s' - s| < ε := by
     simp only [s']
     split_ifs <;> simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg,
       abs_of_pos hδ_pos] <;> linarith [min_le_right (ρ / 8) (ε / 2)]
   refine ⟨-((ρ - s' : ℝ) : ℂ) * ν, ?_, ?_⟩
   · have hnorm : ‖-((ρ - s' : ℝ) : ℂ) * ν‖ = ρ - s' := by
       rw [norm_mul, norm_neg, norm_real, norm_of_nonneg (by linarith [hs'_in.2]), hν_norm, mul_one]
     exact ⟨by rw [mem_ball, dist_zero_right, hnorm]; linarith [hs'_in.1],
       by rw [mem_closedBall, dist_zero_right, hnorm, not_le]; linarith [hs'_in.2]⟩
   · rw [dist_eq_norm, show -((ρ - s : ℝ) : ℂ) * ν - -((ρ - s' : ℝ) : ℂ) * ν = ((s - s' : ℝ) : ℂ) * ν by push_cast; ring,
       norm_mul, norm_real, norm_eq_abs, hν_norm, mul_one, abs_sub_comm]
     exact hs'_dist
 have hdu_pos : 0 < (((S.a : ℂ) / z₀ + S.G₀ z₀) * ν).re := by
   let ψ : ℝ → ℝ := fun s => S.u (z₀ + (s : ℂ) * ν) - k * Real.log (ρ / (ρ - s))
   have hψ_nn : ∀ s ∈ Icc (0 : ℝ) (ρ / 2), 0 ≤ ψ s := fun s hs => by
     set w : ℂ := -((ρ - s : ℝ) : ℂ) * ν
     have hw_cl : w ∈ closure U := hseg_clU s hs
     have hcw : c + w = z₀ + (s : ℂ) * ν := by simp only [c, w]; push_cast; ring
     have hwn : ‖w‖ = ρ - s := by
       simp only [w, norm_mul, norm_neg, norm_real, norm_of_nonneg (by linarith [hs.2] : 0 ≤ ρ - s),
         hν_norm, mul_one]
     have h1 := hbar_ge w hw_cl
     rw [hbar_val w hw_cl, hcw, hwn] at h1; exact h1
   have hψ_0 : ψ 0 = 0 := by
     simp only [ψ, ofReal_zero, zero_mul, add_zero, sub_zero, div_self hρ_pos.ne', Real.log_one, mul_zero]
     exact S.u_γIn t₀
   have hseg_ann : ∀ s ∈ Icc (0 : ℝ) (ρ / 2), z₀ + (s : ℂ) * ν ∈ Ann r := fun s hs => by
     have hcw : c + (-((ρ - s : ℝ) : ℂ) * ν) = z₀ + (s : ℂ) * ν := by simp only [c]; push_cast; ring
     rw [← hcw]; exact hc_add_mem _ (by simpa using hseg_clU s hs)
   have hψ_hdw : HasDerivWithinAt ψ ((((S.a : ℂ) / z₀ + S.G₀ z₀) * ν).re - k / ρ) (Icc (0 : ℝ) (ρ / 2)) 0 := by
     have hlin : HasDerivWithinAt (fun s : ℝ => z₀ + (s : ℂ) * ν) ν (Icc (0 : ℝ) (ρ / 2)) 0 := by
       simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const ν).const_add z₀ |>.hasDerivWithinAt
     have hF_d : HasDerivWithinAt (fun s : ℝ => (S.F₀ (z₀ + (s : ℂ) * ν)).re) (S.G₀ z₀ * ν).re (Icc (0 : ℝ) (ρ / 2)) 0 := by
       have hFc : HasDerivWithinAt S.F₀ (S.G₀ z₀) (Ann r) (z₀ + ((0 : ℝ) : ℂ) * ν) := by
         simpa using S.F₀_hasDerivWithin z₀ (by simpa using hseg_ann 0 ⟨le_rfl, (half_pos hρ_pos).le⟩)
       have hc := (hFc.hasFDerivWithinAt.restrictScalars ℝ).comp_hasDerivWithinAt 0 hlin hseg_ann
       exact (reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hc).congr_deriv (by
         simp [toSpanSingleton_apply, smul_eq_mul, mul_comm])
     have hlog_n : HasDerivWithinAt (fun s : ℝ => Real.log ‖z₀ + (s : ℂ) * ν‖) ((ν / z₀).re) (Icc (0 : ℝ) (ρ / 2)) 0 := by
       have hlogc : HasDerivAt (fun z : ℂ => Complex.log (z / z₀)) (1 / z₀) (z₀ + ((0 : ℝ) : ℂ) * ν) := by
         simpa [div_self hz₀_ne] using ((hasDerivAt_id z₀).div_const z₀).clog (by simp [div_self hz₀_ne])
       have hc := hasDerivAt_comp_real_complex (α := fun s : ℝ => z₀ + (s : ℂ) * ν)
         hlogc (by simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const ν).const_add z₀)
       have hre := (reCLM.hasFDerivAt.comp_hasDerivAt 0 hc).hasDerivWithinAt (s := Icc (0 : ℝ) (ρ / 2))
       have hev : (fun s : ℝ => Real.log ‖z₀ + (s : ℂ) * ν‖) =ᶠ[𝓝 (0 : ℝ)] fun s => (Complex.log ((z₀ + (s : ℂ) * ν) / z₀)).re + Real.log ‖z₀‖ := by
         have hmem : ball (0 : ℝ) (‖z₀‖ / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (half_pos (norm_pos_iff.mpr hz₀_ne))
         refine Eventually.mono hmem fun s hs => ?_
         have hs_lt : |s| < ‖z₀‖ / 2 := by simpa [mem_ball, Real.dist_eq] using hs
         have hne : z₀ + (s : ℂ) * ν ≠ 0 := by
           intro h0
           have h2 : ‖(s : ℂ) * ν‖ = |s| := by simp [hν_norm]
           have h4 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
           rw [norm_neg, h2] at h4
           linarith
         simp only [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hne) (norm_ne_zero_iff.mpr hz₀_ne)]
         ring
       refine ((hre.add_const (Real.log ‖z₀‖)).congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) (by simp [div_self hz₀_ne])).congr_deriv ?_
       simp [div_eq_mul_inv, mul_comm]
     have hbar_d : HasDerivWithinAt (fun s : ℝ => k * Real.log (ρ / (ρ - s))) (k / ρ) (Icc (0 : ℝ) (ρ / 2)) 0 := by
       have h1 : HasDerivAt (fun s : ℝ => ρ / (ρ - s)) (1 / ρ) 0 := by
         have hsub : HasDerivAt (fun s : ℝ => ρ - s) (-1) 0 :=
           ((hasDerivAt_const (0 : ℝ) ρ).sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by norm_num)
         exact ((hasDerivAt_const 0 ρ).div hsub (by simp [hρ_pos.ne'])).congr_deriv (by field_simp [hρ_pos.ne']; ring)
       have h2 := (h1.log (by simp [hρ_pos.ne'])).const_mul k
       exact h2.hasDerivWithinAt.congr_deriv (by simp [div_self hρ_pos.ne']; ring)
     refine (((hlog_n.const_mul S.a).add hF_d).sub hbar_d).congr_deriv ?_
     have halg : (((S.a : ℂ) / z₀ + S.G₀ z₀) * ν).re = S.a * (ν / z₀).re + (S.G₀ z₀ * ν).re := by
       rw [add_mul, add_re, show (S.a : ℂ) / z₀ * ν = (S.a : ℂ) * (ν / z₀) by ring]; simp
     linarith
   have hd_nonneg : 0 ≤ (((S.a : ℂ) / z₀ + S.G₀ z₀) * ν).re - k / ρ := by
     have hslope : Tendsto (fun s => s⁻¹ * (ψ s - ψ 0)) (𝓝[Ioi 0] 0)
         (𝓝 ((((S.a : ℂ) / z₀ + S.G₀ z₀) * ν).re - k / ρ)) := by
       have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hψ_hdw
       have hsub : Ioo (0 : ℝ) (ρ / 2) ⊆ Icc (0 : ℝ) (ρ / 2) \ {0} := fun s hs => ⟨⟨hs.1.le, hs.2.le⟩, hs.1.ne'⟩
       have h2 := h1.mono_left (nhdsWithin_mono 0 hsub)
       have h3 : 𝓝[Ioo (0 : ℝ) (ρ / 2)] 0 = 𝓝[Ioi 0] 0 := by
         rw [show Ioo (0 : ℝ) (ρ / 2) = Iio (ρ / 2) ∩ Ioi 0 by ext x; simp [and_comm],
           nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (half_pos hρ_pos)))]
       rw [h3] at h2
       exact h2.congr fun s => by simp [slope_def_field, div_eq_inv_mul]
     have hev : ∀ᶠ s in 𝓝[Ioi 0] 0, 0 ≤ s⁻¹ * (ψ s - ψ 0) :=
       Eventually.mono (Ioo_mem_nhdsGT (half_pos hρ_pos)) fun s hs => by
         rw [hψ_0, sub_zero]; exact mul_nonneg (inv_nonneg.mpr hs.1.le) (hψ_nn s ⟨hs.1.le, hs.2.le⟩)
     exact ge_of_tendsto hslope hev
   linarith [div_pos hk_pos hρ_pos]
 have him_eq : (((S.a : ℂ) / z₀ + S.G₀ z₀) * T).im = ‖T‖ * (((S.a : ℂ) / z₀ + S.G₀ z₀) * ν).re := by
   have h1 : (((S.a : ℂ) / z₀ + S.G₀ z₀) * ν) = (((1 / ‖T‖ : ℝ) : ℂ)) * (-I * (((S.a : ℂ) / z₀ + S.G₀ z₀) * T)) := by
     simp only [ν]; push_cast; ring
   rw [h1]
   simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
     neg_re, I_re, I_im, neg_mul, one_mul]
   field_simp [norm_ne_zero_iff.mpr hT_ne]; ring
 rw [him_eq]
 have hL := S.L_pos
 have hTn : 0 < ‖T‖ := norm_pos_iff.mpr hT_ne
 positivity
lemma f_image_and_injOn_γIn {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) :
   S.f '' range γIn = sphere 0 1 ∧ InjOn S.f (range γIn) :=
 circle_bijection_of_angle zero_lt_one γIn_periodic
   (fun s t h => by
     have h1 : ∃ k : ℤ, s - t = k := by
       have hfs : γIn (fract s) = γIn s := by
         have hp := γIn_periodic.int_mul (⌊s⌋ : ℤ) (fract s)
         rw [show fract s + (⌊s⌋ : ℤ) * 1 = s by unfold fract; ring] at hp
         exact hp.symm
       have hft : γIn (fract t) = γIn t := by
         have hp := γIn_periodic.int_mul (⌊t⌋ : ℤ) (fract t)
         rw [show fract t + (⌊t⌋ : ℤ) * 1 = t by unfold fract; ring] at hp
         exact hp.symm
       have hfeq : fract s = fract t :=
         γIn_injOn ⟨fract_nonneg s, fract_lt_one s⟩ ⟨fract_nonneg t, fract_lt_one t⟩
           (by rw [hfs, hft, h])
       refine ⟨⌊s⌋ - ⌊t⌋, ?_⟩
       unfold fract at hfeq; push_cast; linarith
     exact h1)
   (fun t => by simpa using S.f_γIn_eq t)
   S.strictMono_θIn
   (continuous_iff_continuousAt.mpr fun t => (S.hasDerivAt_θIn t).continuousAt)
   S.θIn_add_one
lemma f_image_and_injOn_sphere {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) :
   S.f '' sphere 0 r = sphere 0 S.r' ∧ InjOn S.f (sphere 0 r) := by
 have hrange : range (γOut r) = sphere 0 r := by
   ext z
   simp only [Set.mem_range, mem_sphere, dist_zero_right]
   constructor
   · rintro ⟨t, rfl⟩; exact norm_γOut (by linarith) t
   · intro hz
     refine ⟨arg z / (2 * π), ?_⟩
     unfold γOut; rw [← hz]
     have harg : 2 * π * I * ((arg z / (2 * π) : ℝ) : ℂ) = (arg z : ℂ) * I := by
       push_cast; field_simp [pi_ne_zero]
     rw [harg]; exact norm_mul_exp_arg_mul_I z
 rw [← hrange]
 exact circle_bijection_of_angle (lt_trans zero_lt_one S.one_lt_r') (γOut_periodic r)
   (fun s t h => by
     unfold γOut at h
     have hexp := mul_left_cancel₀ (ofReal_ne_zero.mpr (by linarith : r ≠ 0)) h
     rw [exp_eq_exp_iff_exists_int] at hexp
     rcases hexp with ⟨k, hk⟩
     refine ⟨k, ?_⟩
     have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
     have hd : (s : ℂ) - (t : ℂ) = (k : ℂ) := by apply mul_left_cancel₀ hpi; linear_combination hk
     exact_mod_cast congrArg Complex.re hd)
   S.f_γOut_eq
   S.strictMono_θOut
   (continuous_iff_continuousAt.mpr fun t => (S.hasDerivAt_θOut t).continuousAt)
   S.θOut_add_one
lemma logDeriv_div_prod {α : ℝ → ℂ} {h : ℂ → ℂ} {Z : Finset ℂ} {m : ℂ → ℕ}
   {t : ℝ} {α' h' : ℂ}
   (hα : HasDerivAt α α' t) (hh : HasDerivAt (h ∘ α) h' t)
   (hh_ne : h (α t) ≠ 0) (hZ_ne : ∀ z ∈ Z, α t - z ≠ 0) :
   deriv (fun s => h (α s) / ∏ z ∈ Z, (α s - z) ^ m z) t /
     (h (α t) / ∏ z ∈ Z, (α t - z) ^ m z) =
   h' / h (α t) - ∑ z ∈ Z, (m z : ℂ) * (α' / (α t - z)) := by
 let P : ℝ → ℂ := fun s => ∏ z ∈ Z, (α s - z) ^ m z
 have hP_ne : P t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z hz => pow_ne_zero _ (hZ_ne z hz)
 have hP_hd : HasDerivAt P (∑ z ∈ Z, (∏ w ∈ Z.erase z, (α t - w) ^ m w) * ((m z : ℂ) * (α t - z) ^ (m z - 1) * α')) t := by
   have hfac : ∀ z ∈ Z, HasDerivAt (fun s => (α s - z) ^ m z) ((m z : ℂ) * (α t - z) ^ (m z - 1) * α') t :=
     fun z _ => ((hα.sub_const z).pow (m z)).congr_deriv (by ring)
   have hP_eq : P = ∏ z ∈ Z, fun s => (α s - z) ^ m z := by ext s; simp [P]
   rw [hP_eq]
   exact (HasDerivAt.finsetProd hfac).congr_deriv (by
     apply Finset.sum_congr rfl; intro z _; ring)
 have hP_div : deriv P t / P t = ∑ z ∈ Z, (m z : ℂ) * (α' / (α t - z)) := by
   rw [hP_hd.deriv, Finset.sum_div]
   apply Finset.sum_congr rfl; intro z hz
   have hsplit : P t = (α t - z) ^ m z * ∏ w ∈ Z.erase z, (α t - w) ^ m w :=
     (Finset.mul_prod_erase Z (fun w => (α t - w) ^ m w) hz).symm
   have hprod_ne : (∏ w ∈ Z.erase z, (α t - w) ^ m w) ≠ 0 :=
     Finset.prod_ne_zero_iff.mpr fun w hw => pow_ne_zero _ (hZ_ne w (Finset.mem_of_mem_erase hw))
   rcases Nat.eq_zero_or_pos (m z) with h0 | hpos
   · simp [h0]
   · have hpow : (α t - z) ^ m z = (α t - z) ^ (m z - 1) * (α t - z) := by
       rw [← pow_succ, Nat.sub_add_cancel hpos]
     rw [hsplit, hpow]
     have hne1 : α t - z ≠ 0 := hZ_ne z hz
     have hne2 : (α t - z) ^ (m z - 1) ≠ 0 := pow_ne_zero _ hne1
     field_simp [hprod_ne, hne1, hne2]
 have hq_hd : HasDerivAt (fun s => h (α s) / P s) ((h' * P t - h (α t) * deriv P t) / P t ^ 2) t := by
   rw [hP_hd.deriv]; exact hh.div hP_hd hP_ne
 rw [hq_hd.deriv]
 have halg : ((h' * P t - h (α t) * deriv P t) / P t ^ 2) / (h (α t) / P t) =
     h' / h (α t) - deriv P t / P t := by field_simp [hh_ne, hP_ne]
 rw [halg, hP_div]
lemma tendsto_integral_of_continuousOn_prod {Φ : ℝ → ℝ → ℂ} {I : Set ℝ} {lam₀ : ℝ} {seq : ℝ → ℝ}
   (hI_comp : IsCompact I) (hlam₀ : lam₀ ∈ I)
   (hΦc : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (I ×ˢ Icc (0 : ℝ) 1))
   (hseq_lim : Tendsto seq (𝓝[>] (0 : ℝ)) (𝓝 lam₀))
   (hseq_I : ∀ᶠ δ in 𝓝[>] (0 : ℝ), seq δ ∈ I) :
   Tendsto (fun δ => ∫ t in (0 : ℝ)..1, Φ (seq δ) t) (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, Φ lam₀ t)) := by
 rcases (hI_comp.prod isCompact_Icc).exists_bound_of_continuousOn hΦc with ⟨B, hB⟩
 refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => max B 0) ?_ ?_
   intervalIntegrable_const ?_
 · filter_upwards [hseq_I] with δ hδI
   exact (hΦc.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => by
     rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
     exact ⟨hδI, ht.1.le, ht.2⟩).aestronglyMeasurable measurableSet_uIoc
 · filter_upwards [hseq_I] with δ hδI
   refine Eventually.of_forall fun t ht => ?_
   rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
   exact le_trans (hB (seq δ, t) ⟨hδI, ht.1.le, ht.2⟩) (le_max_left _ _)
 · refine Eventually.of_forall fun t ht => ?_
   rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
   have hpair : Tendsto (fun δ => (seq δ, t)) (𝓝[>] (0 : ℝ)) (𝓝[I ×ˢ Icc 0 1] (lam₀, t)) :=
     tendsto_nhdsWithin_iff.mpr ⟨hseq_lim.prodMk_nhds tendsto_const_nhds,
       hseq_I.mono fun δ hδI => ⟨hδI, ht.1.le, ht.2⟩⟩
   exact (hΦc (lam₀, t) ⟨hlam₀, ht.1.le, ht.2⟩).tendsto.comp hpair
lemma bijective_interior {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr)
   {w₀ : ℂ} (hw1 : 1 < ‖w₀‖) (hw2 : ‖w₀‖ < S.r') :
   ∃! z ∈ interior (Ann r), S.f z = w₀ := by
 let h : ℂ → ℂ := fun z => S.f z - w₀
 have hh_diff : DifferentiableOn ℂ h (interior (Ann r)) := S.f_diff.sub (differentiableOn_const w₀)
 have hh_an : AnalyticOnNhd ℂ h (interior (Ann r)) := hh_diff.analyticOnNhd isOpen_interior
 have hh_cont : ContinuousOn h (Ann r) := S.f_smooth.continuousOn.sub continuousOn_const
 have hnot_zero : ∃ z ∈ interior (Ann r), h z ≠ 0 := by
   have hγ0_ann : γIn 0 ∈ Ann r := by
     rw [mem_Ann_iff hr]; have hrb := ((mem_range_γIn_iff (γIn 0)).mp ⟨0, rfl⟩).2
     exact ⟨γIn_ne_zero 0, hrb.symm.le, by rw [norm_γIn]; exact le_trans (rIn_le_one _) hr.le⟩
   have hh0_ne : h (γIn 0) ≠ 0 := by
     intro h0
     have h1 : S.f (γIn 0) = w₀ := sub_eq_zero.mp h0
     have h2 : ‖S.f (γIn 0)‖ = 1 := by rw [S.f_γIn_eq 0, norm_exp_ofReal_mul_I]
     linarith [h1 ▸ h2]
   have hlim : Tendsto h (𝓝[interior (Ann r)] (γIn 0)) (𝓝 (h (γIn 0))) :=
     (hh_cont (γIn 0) hγ0_ann).mono_left (nhdsWithin_mono _ interior_subset)
   have hev : ∀ᶠ z in 𝓝[interior (Ann r)] (γIn 0), h z ≠ 0 :=
     hlim.eventually (isOpen_ne.mem_nhds hh0_ne)
   have : (𝓝[interior (Ann r)] (γIn 0)).NeBot :=
     mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_interior_Ann hr]; exact hγ0_ann)
   rcases (hev.and self_mem_nhdsWithin).exists with ⟨z, hz_ne, hz_int⟩
   exact ⟨z, hz_int, hz_ne⟩
 have hne_punct : ∀ z ∈ interior (Ann r), ∀ᶠ ζ in 𝓝[≠] z, h ζ ≠ 0 := by
   rcases hh_an.eqOn_zero_or_eventually_ne_zero_of_preconnected (isPreconnected_interior_Ann hr) with hzero | hne
   · rcases hnot_zero with ⟨z, hz, hne0⟩; exact absurd (hzero hz) hne0
   · intro z hz
     have hdisj := Filter.disjoint_principal_right.mp (mem_codiscreteWithin.mp hne z hz)
     filter_upwards [hdisj, nhdsWithin_le_nhds (isOpen_interior.mem_nhds hz)] with ζ hζ1 hζ2
     by_contra h0
     exact hζ1 ⟨hζ2, fun hne' => hne' h0⟩
 let Z : Set ℂ := {z ∈ interior (Ann r) | h z = 0}
 have hZ_closed : IsClosed Z := by
   rw [← closure_subset_iff_isClosed]
   intro z hz
   have hz_ann : z ∈ Ann r := by
     rw [← closure_interior_Ann hr]; exact closure_mono (fun w hw => hw.1) hz
   have hhz : h z = 0 := by
     have h1 : Tendsto h (𝓝[Z] z) (𝓝 (h z)) :=
       (hh_cont z hz_ann).mono_left (nhdsWithin_mono z fun w hw => interior_subset hw.1)
     have h2 : Tendsto h (𝓝[Z] z) (𝓝 0) :=
       tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w hw => hw.2.symm)
     have : (𝓝[Z] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
     exact tendsto_nhds_unique h1 h2
   have hfz : ‖S.f z‖ = ‖w₀‖ := by rw [sub_eq_zero.mp hhz]
   have hz_int : z ∈ interior (Ann r) := by
     by_contra hnot
     have hfr : z ∈ frontier (interior (Ann r)) := by
       rw [frontier, closure_interior_Ann hr, interior_interior]; exact ⟨hz_ann, hnot⟩
     rw [frontier_interior_Ann hr] at hfr
     rcases hfr with ⟨t, rfl⟩ | hsph
     · have : ‖S.f (γIn t)‖ = 1 := by rw [S.f_γIn_eq t, norm_exp_ofReal_mul_I]
       linarith
     · rw [mem_sphere, dist_zero_right] at hsph
       have hne : z ≠ 0 := norm_pos_iff.mp (by linarith)
       have : S.f z ∈ sphere (0 : ℂ) S.r' := by
         rw [← S.f_image_and_injOn_sphere.1]; exact ⟨z, by simpa [mem_sphere, dist_zero_right] using hsph, rfl⟩
       rw [mem_sphere, dist_zero_right] at this; linarith
   exact ⟨hz_int, hhz⟩
 have hZ_fin : Z.Finite := by
   have hZ_comp : IsCompact Z :=
     (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset hZ_closed fun z hz =>
       (interior_subset hz.1).1
   have hcover : ∀ z : ℂ, ∃ U : Set ℂ, IsOpen U ∧ (z ∈ Z → z ∈ U ∧ U ∩ Z ⊆ {z}) := fun z => by
     by_cases hz : z ∈ Z
     · have hev := eventually_nhdsWithin_iff.mp (hne_punct z hz.1)
       rcases _root_.mem_nhds_iff.mp hev with ⟨U, hU_sub, hU_open, hzU⟩
       refine ⟨U, hU_open, fun _ => ⟨hzU, fun w ⟨hwU, hwZ⟩ => ?_⟩⟩
       by_contra hne
       exact hU_sub hwU hne hwZ.2
     · exact ⟨∅, isOpen_empty, fun h => absurd h hz⟩
   choose U hU_open hU_spec using hcover
   rcases hZ_comp.elim_finite_subcover_image (fun z _ => hU_open z)
       (fun z hz => Set.mem_biUnion hz (hU_spec z hz).1) with ⟨F, hFZ, hFfin, hFcov⟩
   refine (hFfin.biUnion fun z _ => Set.finite_singleton z).subset fun w hw => ?_
   rcases Set.mem_iUnion₂.mp (hFcov hw) with ⟨z, hzF, hwU⟩
   exact Set.mem_biUnion hzF ((hU_spec z (hFZ hzF)).2 ⟨hwU, hw⟩)
 classical
 let Zf : Finset ℂ := hZ_fin.toFinset
 have hZf_iff : ∀ z, z ∈ Zf ↔ z ∈ interior (Ann r) ∧ h z = 0 := fun z => by simp [Zf, Z]
 have hfac_ex : ∀ z : ℂ, ∃ (n : ℕ) (g : ℂ → ℂ),
     (z ∈ Zf → 1 ≤ n ∧ AnalyticAt ℂ g z ∧ g z ≠ 0 ∧ ∀ᶠ ζ in 𝓝 z, h ζ = (ζ - z) ^ n * g ζ) := fun z => by
   by_cases hz : z ∈ Zf
   · have hz' := (hZf_iff z).mp hz
     have hnot0_loc : ¬∀ᶠ ζ in 𝓝 z, h ζ = 0 := fun hall => by
       have h1 := ((hall.filter_mono nhdsWithin_le_nhds).and (hne_punct z hz'.1))
       rcases h1.exists with ⟨ζ, h0, hne⟩; exact hne h0
     rcases ((hh_an z hz'.1).exists_eventuallyEq_pow_smul_nonzero_iff).mpr hnot0_loc with ⟨n, g, hg_an, hg_ne, hg_eq⟩
     have hn1 : 1 ≤ n := by
       by_contra h0; push Not at h0; have hn0 : n = 0 := by omega
       have hat := hg_eq.self_of_nhds; rw [hn0, pow_zero, one_smul] at hat
       exact hg_ne (hat.symm.trans hz'.2)
     exact ⟨n, g, fun _ => ⟨hn1, hg_an, hg_ne, hg_eq.mono fun ζ hζ => by simpa [smul_eq_mul] using hζ⟩⟩
   · exact ⟨0, fun _ => 1, fun h => absurd h hz⟩
 choose m gLoc hm_spec using hfac_ex
 let P : ℂ → ℂ := fun ζ => ∏ z ∈ Zf, (ζ - z) ^ m z
 let q : ℂ → ℂ := fun ζ =>
   if ζ ∈ Zf then gLoc ζ ζ / ∏ w ∈ Zf.erase ζ, (ζ - w) ^ m w
   else h ζ / P ζ
 have hq_hol : ∀ z ∈ interior (Ann r), DifferentiableAt ℂ q z ∧ q z ≠ 0 := by
   intro z hz
   by_cases hzZ : z ∈ Zf
   · rcases hm_spec z hzZ with ⟨hm1, hg_an, hg_ne, hg_eq⟩
     let Q : ℂ → ℂ := fun ζ => ∏ w ∈ Zf.erase z, (ζ - w) ^ m w
     have hQ_ne : Q z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w hw =>
       pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hw).symm)
     have hQ_diff : Differentiable ℂ Q := fun ζ => by
       have hQ_eq : Q = ∏ w ∈ Zf.erase z, fun ξ => (ξ - w) ^ m w := by ext ξ; simp [Q]
       rw [hQ_eq]
       exact DifferentiableAt.finsetProd fun w _ => (differentiableAt_id.sub_const w).pow (m w)
     have hq_loc : q =ᶠ[𝓝 z] fun ζ => gLoc z ζ / Q ζ := by
       have hopen_disj : ({ζ : ℂ | ∀ w ∈ Zf.erase z, ζ ≠ w}) ∈ 𝓝 z := by
         have hcl : IsClosed ((Zf.erase z : Set ℂ)) := (Zf.erase z).finite_toSet.isClosed
         have hmem : z ∉ (Zf.erase z : Set ℂ) := by simp
         exact Eventually.mono (hcl.isOpen_compl.mem_nhds hmem) fun ζ hζ w hw heq => hζ (by rwa [heq])
       filter_upwards [hg_eq, hopen_disj] with ζ hζ hdisj
       by_cases hζz : ζ = z
       · subst hζz; simp [q, Q, hzZ]
       · have hζnot : ζ ∉ Zf := fun hmem => hdisj ζ (Finset.mem_erase.mpr ⟨hζz, hmem⟩) rfl
         simp only [q, if_neg hζnot, hζ, P]
         have hsplit : (∏ w ∈ Zf, (ζ - w) ^ m w) = (ζ - z) ^ m z * Q ζ :=
           (Finset.mul_prod_erase Zf (fun w => (ζ - w) ^ m w) hzZ).symm
         rw [hsplit]
         have hne_z : (ζ - z) ^ m z ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hζz)
         field_simp [hne_z]
     have hd : DifferentiableAt ℂ (fun ζ => gLoc z ζ / Q ζ) z :=
       hg_an.differentiableAt.div (hQ_diff z) hQ_ne
     exact ⟨hd.congr_of_eventuallyEq hq_loc, by rw [hq_loc.self_of_nhds]; exact div_ne_zero hg_ne hQ_ne⟩
   · have hh_ne : h z ≠ 0 := fun h0 => hzZ ((hZf_iff z).mpr ⟨hz, h0⟩)
     have hP_ne : P z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w hw =>
       pow_ne_zero _ (sub_ne_zero.mpr fun heq => hzZ (heq ▸ hw))
     have hq_loc : q =ᶠ[𝓝 z] fun ζ => h ζ / P ζ := by
       have hcl : IsClosed (Zf : Set ℂ) := Zf.finite_toSet.isClosed
       exact Eventually.mono (hcl.isOpen_compl.mem_nhds hzZ) fun ζ hζ => if_neg hζ
     have hP_diff : Differentiable ℂ P := fun ζ => by
       have hP_eq : P = ∏ w ∈ Zf, fun ξ => (ξ - w) ^ m w := by ext ξ; simp [P]
       rw [hP_eq]
       exact DifferentiableAt.finsetProd fun w _ => (differentiableAt_id.sub_const w).pow (m w)
     have hd : DifferentiableAt ℂ (fun ζ => h ζ / P ζ) z :=
       (hh_diff.differentiableAt (isOpen_interior.mem_nhds hz)).div (hP_diff z) hP_ne
     exact ⟨hd.congr_of_eventuallyEq hq_loc, by rw [hq_loc.self_of_nhds]; exact div_ne_zero hh_ne hP_ne⟩
 let H : ℝ → ℝ → ℂ := fun lam t =>
   (((1 - lam) * rIn (2 * π * t) + lam * r : ℝ) : ℂ) * exp (2 * π * I * (t : ℂ))
 have hH_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => H p.1 p.2) :=
   (ofRealCLM.contDiff.comp ((((contDiff_const.sub contDiff_fst).mul
     (contDiff_rIn.comp (contDiff_const.mul contDiff_snd))).add (contDiff_fst.mul contDiff_const)))).mul
   ((contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) exp).restrict_scalars ℝ |>.comp
     (contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_snd)))
 have hH_int : ∀ lam ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, H lam t ∈ interior (Ann r) := fun lam hlam t => by
   have hrad_gt : rIn (2 * π * t) < (1 - lam) * rIn (2 * π * t) + lam * r := by
     nlinarith [rIn_le_one (2 * π * t), hr, hlam.1, hlam.2]
   have hrad_lt : (1 - lam) * rIn (2 * π * t) + lam * r < r := by
     nlinarith [rIn_le_one (2 * π * t), hr, hlam.1, hlam.2]
   have hrad_pos : 0 < (1 - lam) * rIn (2 * π * t) + lam * r := lt_trans (rIn_pos _) hrad_gt
   have hnorm : ‖H lam t‖ = (1 - lam) * rIn (2 * π * t) + lam * r := by
     simp only [H, norm_mul, norm_real, norm_of_nonneg hrad_pos.le]
     rw [show 2 * π * I * (t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring,
       norm_exp_ofReal_mul_I, mul_one]
   have hne : H lam t ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact hrad_pos)
   have hrb : radBound (H lam t) = rIn (2 * π * t) := by
     rw [radBound_eq_rIn_arg hne]
     have hcos : Real.cos (arg (H lam t)) = Real.cos (2 * π * t) := by
       rw [cos_arg hne, hnorm]
       simp only [H, show 2 * π * I * (t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring,
         exp_mul_I, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
         add_re, I_re, mul_zero, I_im, mul_one, cos_ofReal_re,
         sin_ofReal_im, sub_self, add_zero]
       rw [mul_div_cancel_left₀ _ hrad_pos.ne']
     simp only [rIn, g, hcos]
   rw [interior_Ann hr]
   exact ⟨by rw [mem_ball, dist_zero_right, hnorm]; exact hrad_lt, ⟨hne, by rw [hrb, hnorm]; exact hrad_gt⟩⟩
 have hhom_δ : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4),
     (∫ t in (0 : ℝ)..1, deriv (fun s => q (H (1 - δ) s)) t / q (H (1 - δ) t)) =
     (∫ t in (0 : ℝ)..1, deriv (fun s => q (H δ s)) t / q (H δ t)) := by
   intro δ hδ
   let ψ : ℝ → ℝ := fun lam => 1 / 2 + (1 / 2 - δ) * Real.sin (π * (lam - 1 / 2))
   have hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ :=
     contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
   have hψ_in : ∀ lam : ℝ, ψ lam ∈ Ioo (0 : ℝ) 1 := fun lam => by
     have hs := Real.sin_mem_Icc (π * (lam - 1 / 2))
     constructor <;> (simp only [ψ]; nlinarith [hδ.1, hδ.2, hs.1, hs.2])
   have hq_sm : ContDiffOn ℝ (⊤ : ℕ∞) q (interior (Ann r)) :=
     (DifferentiableOn.contDiffOn (fun z hz => (hq_hol z hz).1.differentiableWithinAt)
       isOpen_interior).restrict_scalars ℝ
   let K : ℝ → ℝ → ℂ := fun lam t => q (H (ψ lam) t)
   have hK_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => K p.1 p.2) :=
     hq_sm.comp_contDiff (hH_sm.comp ((hψ_sm.comp contDiff_fst).prodMk contDiff_snd))
       fun p => hH_int (ψ p.1) (hψ_in p.1) p.2
   have hK_per : ∀ lam, Periodic (K lam) 1 := fun lam t => by
     simp only [K, H]
     have hrp : rIn (2 * π * (t + 1)) = rIn (2 * π * t) := by
       rw [show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring]; exact rIn_periodic _
     have hep : exp (2 * π * I * ((t + 1 : ℝ) : ℂ)) =
         exp (2 * π * I * (t : ℂ)) := by
       rw [show 2 * π * I * ((t + 1 : ℝ) : ℂ) = 2 * π * I * (t : ℂ) + 2 * π * I by push_cast; ring,
         exp_add, exp_two_pi_mul_I, mul_one]
     rw [hrp, hep]
   have hinv := PolarCurve.winding_homotopy_invariant (H := K) (z := 0) hK_sm hK_per
     (fun lam _ t => (hq_hol _ (hH_int (ψ lam) (hψ_in lam) t)).2)
   have hψ1 : ψ 1 = 1 - δ := by
     simp only [ψ, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show π * (1 / 2) = π / 2 by ring,
       Real.sin_pi_div_two, mul_one]; ring
   have hψ0 : ψ 0 = δ := by
     simp only [ψ, zero_sub, show π * -(1 / 2) = -(π / 2) by ring,
       Real.sin_neg, Real.sin_pi_div_two]; ring
   simpa only [K, hψ1, hψ0, sub_zero] using hinv
 let ξOf : ℂ → ℝ := fun z => (‖z‖ - radBound z) / (r - radBound z)
 have hξ_H : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, ξOf (H lam t) = lam := fun lam hlam t => by
   have hrad_pos : 0 < (1 - lam) * rIn (2 * π * t) + lam * r := by
     have h1 := rIn_pos (2 * π * t); have h2 := rIn_le_one (2 * π * t)
     nlinarith [hr, hlam.1, hlam.2]
   have hnorm : ‖H lam t‖ = (1 - lam) * rIn (2 * π * t) + lam * r := by
     simp only [H, norm_mul, norm_real, norm_of_nonneg hrad_pos.le]
     rw [show 2 * π * I * (t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring,
       norm_exp_ofReal_mul_I, mul_one]
   have hne : H lam t ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact hrad_pos)
   have hrb : radBound (H lam t) = rIn (2 * π * t) := by
     rw [radBound_eq_rIn_arg hne]
     have hcos : Real.cos (arg (H lam t)) = Real.cos (2 * π * t) := by
       rw [cos_arg hne, hnorm]
       simp only [H, show 2 * π * I * (t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring,
         exp_mul_I, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
         add_re, I_re, mul_zero, I_im, mul_one, cos_ofReal_re,
         sin_ofReal_im, sub_self, add_zero]
       rw [mul_div_cancel_left₀ _ hrad_pos.ne']
     simp only [rIn, g, hcos]
   have hden : r - rIn (2 * π * t) ≠ 0 := by linarith [rIn_le_one (2 * π * t), hr]
   simp only [ξOf, hnorm, hrb]; field_simp [hden]; ring
 have hδ₀_ex : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 4 ∧
     ∀ z ∈ Zf, δ₀ < ξOf z ∧ ξOf z < 1 - δ₀ := by
   by_cases hemp : Zf = ∅
   · exact ⟨1 / 8, by norm_num, by norm_num, fun z hz => by simp [hemp] at hz⟩
   · have hne : Zf.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
     set dmin := Zf.inf' hne fun z => min (ξOf z) (1 - ξOf z)
     have hdmin_pos : 0 < dmin := by
       rw [Finset.lt_inf'_iff]
       intro z hz
       have hz_int := ((hZf_iff z).mp hz).1
       rw [interior_Ann hr] at hz_int
       have hlt_r : ‖z‖ < r := by simpa [mem_ball, dist_zero_right] using hz_int.1
       have hgt_rb : radBound z < ‖z‖ := hz_int.2.2
       have hden : 0 < r - radBound z := by linarith [(radBound_bounds hz_int.2.1).2, hr]
       refine lt_min (div_pos (by linarith) hden) ?_
       rw [sub_pos, div_lt_one hden]; linarith
     refine ⟨min (1 / 8) (dmin / 2), lt_min (by norm_num) (half_pos hdmin_pos),
       lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun z hz => ?_⟩
     have hle : dmin ≤ min (ξOf z) (1 - ξOf z) := Finset.inf'_le _ hz
     have h1 : min (1 / 8) (dmin / 2) ≤ dmin / 2 := min_le_right _ _
     exact ⟨by linarith [le_trans hle (min_le_left _ _)], by linarith [le_trans hle (min_le_right _ _)]⟩
 rcases hδ₀_ex with ⟨δ₀, hδ₀_pos, hδ₀_lt, hδ₀_sep⟩
 have hH_ann : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, H lam t ∈ Ann r := fun lam hlam t => by
   have hrad_ge : rIn (2 * π * t) ≤ (1 - lam) * rIn (2 * π * t) + lam * r := by
     nlinarith [rIn_le_one (2 * π * t), hr, hlam.1, hlam.2]
   have hrad_le : (1 - lam) * rIn (2 * π * t) + lam * r ≤ r := by
     nlinarith [rIn_le_one (2 * π * t), hr, hlam.1, hlam.2]
   have hrad_pos : 0 < (1 - lam) * rIn (2 * π * t) + lam * r := lt_of_lt_of_le (rIn_pos _) hrad_ge
   have hnorm : ‖H lam t‖ = (1 - lam) * rIn (2 * π * t) + lam * r := by
     simp only [H, norm_mul, norm_real, norm_of_nonneg hrad_pos.le]
     rw [show 2 * π * I * (t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring,
       norm_exp_ofReal_mul_I, mul_one]
   have hne : H lam t ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact hrad_pos)
   have hrb : radBound (H lam t) = rIn (2 * π * t) := by
     rw [radBound_eq_rIn_arg hne]
     have hcos : Real.cos (arg (H lam t)) = Real.cos (2 * π * t) := by
       rw [cos_arg hne, hnorm]
       simp only [H, show 2 * π * I * (t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring,
         exp_mul_I, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
         add_re, I_re, mul_zero, I_im, mul_one, cos_ofReal_re,
         sin_ofReal_im, sub_self, add_zero]
       rw [mul_div_cancel_left₀ _ hrad_pos.ne']
     simp only [rIn, g, hcos]
   rw [mem_Ann_iff hr]; exact ⟨hne, by rw [hrb, hnorm]; exact hrad_ge, by rw [hnorm]; exact hrad_le⟩
 have hH_notZ : ∀ lam ∈ Icc (0 : ℝ) 1, (lam ≤ δ₀ ∨ 1 - δ₀ ≤ lam) → ∀ t : ℝ,
     h (H lam t) ≠ 0 ∧ ∀ z ∈ Zf, H lam t - z ≠ 0 := fun lam hlam hside t => by
   have hnot : H lam t ∉ Zf := fun hmem => by
     have hsep := hδ₀_sep _ hmem
     rw [hξ_H lam hlam t] at hsep
     rcases hside with h1 | h1 <;> linarith
   refine ⟨fun hh0 => ?_, fun z hz heq => hnot (by rwa [sub_eq_zero.mp heq])⟩
   by_cases hint : H lam t ∈ interior (Ann r)
   · exact hnot ((hZf_iff _).mpr ⟨hint, hh0⟩)
   · have hfr : H lam t ∈ frontier (interior (Ann r)) := by
       rw [frontier, closure_interior_Ann hr, interior_interior]; exact ⟨hH_ann lam hlam t, hint⟩
     rw [frontier_interior_Ann hr] at hfr
     have hfz : ‖S.f (H lam t)‖ = ‖w₀‖ := by rw [sub_eq_zero.mp hh0]
     rcases hfr with ⟨s, hs⟩ | hsph
     · have : ‖S.f (H lam t)‖ = 1 := by rw [← hs, S.f_γIn_eq s, norm_exp_ofReal_mul_I]
       linarith
     · have : S.f (H lam t) ∈ sphere (0 : ℂ) S.r' := by
         rw [← S.f_image_and_injOn_sphere.1]; exact ⟨H lam t, hsph, rfl⟩
       rw [mem_sphere, dist_zero_right] at this; linarith
 let f' : ℂ → ℂ := fun z => exp ((S.L : ℂ) * S.F₀ z) * (1 + z * ((S.L : ℂ) * S.G₀ z))
 have hf_hdw : ∀ z ∈ Ann r, HasDerivWithinAt S.f (f' z) (Ann r) z := fun z hz => by
   have he : HasDerivWithinAt (fun w => exp ((S.L : ℂ) * S.F₀ w))
       (exp ((S.L : ℂ) * S.F₀ z) * ((S.L : ℂ) * S.G₀ z)) (Ann r) z :=
     ((S.F₀_hasDerivWithin z hz).const_mul (S.L : ℂ)).cexp
   exact ((hasDerivWithinAt_id z (Ann r)).mul he).congr_deriv (by simp only [f', id_eq]; ring)
 let Ht : ℝ → ℝ → ℂ := fun lam t => deriv (H lam) t
 have hHt_cont : Continuous (fun p : ℝ × ℝ => Ht p.1 p.2) := by
   have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (fderiv ℝ (fun q : ℝ × ℝ => H q.1 q.2) p) ((0 : ℝ), (1 : ℝ))) :=
     (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hH_sm.fderiv_right (by simp))
   refine h1.continuous.congr fun ⟨lam, t⟩ => ?_
   have hd := (hH_sm.differentiable (by simp) (lam, t)).hasFDerivAt
   exact (hd.comp_hasDerivAt t ((hasDerivAt_const t lam).prodMk (hasDerivAt_id t))).deriv.symm
 let Φ : ℝ → ℝ → ℂ := fun lam t =>
   (f' (H lam t) * Ht lam t) / h (H lam t) - ∑ z ∈ Zf, (m z : ℂ) * (Ht lam t / (H lam t - z))
 have hq_eq_Φ : ∀ lam ∈ Ioo (0 : ℝ) 1, (lam ≤ δ₀ ∨ 1 - δ₀ ≤ lam) → ∀ t : ℝ,
     deriv (fun s => q (H lam s)) t / q (H lam t) = Φ lam t := fun lam hlam hside t => by
   have hnot := hH_notZ lam ⟨hlam.1.le, hlam.2.le⟩ hside t
   have hq_ev : (fun s => q (H lam s)) =ᶠ[𝓝 t] fun s => h (H lam s) / P (H lam s) := by
     have hopen : IsOpen (Zf : Set ℂ)ᶜ := Zf.finite_toSet.isClosed.isOpen_compl
     have hcont : ContinuousAt (H lam) t := (hH_sm.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
     have hmem : H lam t ∉ Zf := fun hz => hnot.2 _ hz (sub_self _)
     exact Eventually.mono (hcont.preimage_mem_nhds (hopen.mem_nhds hmem)) fun s hs => if_neg hs
   have hq_at : q (H lam t) = h (H lam t) / P (H lam t) := hq_ev.self_of_nhds
   rw [hq_ev.deriv_eq, hq_at]
   have hα : HasDerivAt (H lam) (Ht lam t) t :=
     ((hH_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt
   have hfh : HasDerivAt (h ∘ H lam) (f' (H lam t) * Ht lam t) t := by
     have hFc : HasDerivAt h (f' (H lam t)) (H lam t) :=
       ((hf_hdw _ (interior_subset (hH_int lam hlam t))).hasDerivAt
         (mem_interior_iff_mem_nhds.mp (hH_int lam hlam t))).sub_const w₀
     exact hasDerivAt_comp_real_complex hFc hα
   exact logDeriv_div_prod hα hfh hnot.1 hnot.2
 have hΦ_cont_on : ∀ I : Set ℝ, IsCompact I → I ⊆ Icc 0 1 →
     (∀ lam ∈ I, lam ≤ δ₀ ∨ 1 - δ₀ ≤ lam) →
     ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (I ×ˢ Icc (0 : ℝ) 1) := by
   intro I _ hIsub hIside
   have hf'_cont : ContinuousOn f' (Ann r) :=
     (continuous_exp.comp_continuousOn (continuousOn_const.mul S.F₀_smooth.continuousOn)).mul
       (continuousOn_const.add (continuousOn_id.mul (continuousOn_const.mul S.G₀_cont)))
   have h1 : ContinuousOn (fun p : ℝ × ℝ => (f' (H p.1 p.2) * Ht p.1 p.2) / h (H p.1 p.2)) (I ×ˢ Icc 0 1) :=
     ((hf'_cont.comp hH_sm.continuous.continuousOn fun p hp => hH_ann p.1 (hIsub hp.1) p.2).mul hHt_cont.continuousOn).div
       (hh_cont.comp hH_sm.continuous.continuousOn fun p hp => hH_ann p.1 (hIsub hp.1) p.2)
       fun p hp => (hH_notZ p.1 (hIsub hp.1) (hIside p.1 hp.1) p.2).1
   have h2 : ContinuousOn (fun p : ℝ × ℝ => ∑ z ∈ Zf, (m z : ℂ) * (Ht p.1 p.2 / (H p.1 p.2 - z))) (I ×ˢ Icc 0 1) :=
     continuousOn_finsetSum _ fun z hz => continuousOn_const.mul
       (hHt_cont.continuousOn.div (hH_sm.continuous.continuousOn.sub continuousOn_const)
         fun p hp => (hH_notZ p.1 (hIsub hp.1) (hIside p.1 hp.1) p.2).2 z hz)
   exact h1.sub h2
 have hlim_int : ∀ lam₀ ∈ ({(0 : ℝ), (1 : ℝ)} : Set ℝ),
     ∀ (seq : ℝ → ℝ), Tendsto seq (𝓝[>] (0 : ℝ)) (𝓝 lam₀) →
     (∀ᶠ δ in 𝓝[>] (0 : ℝ), seq δ ∈ Icc (0 : ℝ) 1 ∧ (seq δ ≤ δ₀ ∨ 1 - δ₀ ≤ seq δ)) →
     Tendsto (fun δ => ∫ t in (0 : ℝ)..1, Φ (seq δ) t) (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, Φ lam₀ t)) := by
   intro lam₀ hlam₀ seq hseq_lim hseq_in
   let I : Set ℝ := if lam₀ = 0 then Icc 0 δ₀ else Icc (1 - δ₀) 1
   have hI_comp : IsCompact I := by simp only [I]; split_ifs <;> exact isCompact_Icc
   have hI_sub : I ⊆ Icc 0 1 := by
     simp only [I]; split_ifs <;> (intro x hx; exact ⟨by linarith [hx.1, hδ₀_pos, hδ₀_lt], by linarith [hx.2, hδ₀_pos, hδ₀_lt]⟩)
   have hI_side : ∀ x ∈ I, x ≤ δ₀ ∨ 1 - δ₀ ≤ x := by
     simp only [I]; split_ifs
     · intro x hx; exact Or.inl hx.2
     · intro x hx; exact Or.inr hx.1
   have hΦc := hΦ_cont_on I hI_comp hI_sub hI_side
   have hlam₀_I : lam₀ ∈ I := by
     rcases hlam₀ with rfl | rfl <;> simp [I, hδ₀_pos.le]
   have hseq_I : ∀ᶠ δ in 𝓝[>] (0 : ℝ), seq δ ∈ I := by
     rcases hlam₀ with rfl | rfl
     · have hlt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), seq δ < 1 - δ₀ :=
         hseq_lim.eventually (isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 - δ₀ by linarith))
       filter_upwards [hseq_in, hlt] with δ h1 h2
       simp only [I, if_pos rfl]
       exact ⟨h1.1.1, h1.2.resolve_right (not_le.mpr h2)⟩
     · have hgt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ₀ < seq δ :=
         hseq_lim.eventually (isOpen_Ioi.mem_nhds (show δ₀ < (1 : ℝ) by linarith))
       filter_upwards [hseq_in, hgt] with δ h1 h2
       simp only [I, show (1 : ℝ) ≠ 0 by norm_num, if_false]
       exact ⟨h1.2.resolve_left (not_le.mpr h2), h1.1.2⟩
   exact tendsto_integral_of_continuousOn_prod hI_comp hlam₀_I hΦc hseq_lim hseq_I
 have hlim1 : Tendsto (fun δ => ∫ t in (0 : ℝ)..1, Φ (1 - δ) t) (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, Φ 1 t)) :=
   hlim_int 1 (Or.inr rfl) (fun δ => 1 - δ)
     (by simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) : Tendsto (fun δ : ℝ => 1 - δ) (𝓝[>] 0) (𝓝 (1 - 0))))
     (Eventually.mono (Ioo_mem_nhdsGT hδ₀_pos) fun δ hδ =>
       ⟨⟨by linarith [hδ.2, hδ₀_lt], by linarith [hδ.1]⟩, Or.inr (by linarith [hδ.2])⟩)
 have hlim0 : Tendsto (fun δ => ∫ t in (0 : ℝ)..1, Φ δ t) (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, Φ 0 t)) :=
   hlim_int 0 (Or.inl rfl) id (tendsto_id.mono_left nhdsWithin_le_nhds)
     (Eventually.mono (Ioo_mem_nhdsGT hδ₀_pos) fun δ hδ =>
       show δ ∈ Icc (0 : ℝ) 1 ∧ (δ ≤ δ₀ ∨ 1 - δ₀ ≤ δ) from
         ⟨⟨hδ.1.le, by linarith [hδ.2, hδ₀_lt]⟩, Or.inl hδ.2.le⟩)
 have heq_ev : (fun δ => ∫ t in (0 : ℝ)..1, Φ (1 - δ) t) =ᶠ[𝓝[>] (0 : ℝ)] fun δ => ∫ t in (0 : ℝ)..1, Φ δ t := by
   refine Eventually.mono (Ioo_mem_nhdsGT hδ₀_pos) fun δ hδ => ?_
   have hδ4 : δ ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hδ.1, lt_trans hδ.2 hδ₀_lt⟩
   have h1 := hhom_δ δ hδ4
   have hl : (∫ t in (0 : ℝ)..1, deriv (fun s => q (H (1 - δ) s)) t / q (H (1 - δ) t)) =
       ∫ t in (0 : ℝ)..1, Φ (1 - δ) t :=
     intervalIntegral.integral_congr fun t _ =>
       hq_eq_Φ (1 - δ) ⟨by linarith [hδ4.2], by linarith [hδ4.1]⟩ (Or.inr (by linarith [hδ.2])) t
   have hr' : (∫ t in (0 : ℝ)..1, deriv (fun s => q (H δ s)) t / q (H δ t)) =
       ∫ t in (0 : ℝ)..1, Φ δ t :=
     intervalIntegral.integral_congr fun t _ =>
       hq_eq_Φ δ ⟨hδ4.1, by linarith [hδ4.2]⟩ (Or.inl hδ.2.le) t
   exact hl.symm.trans (h1.trans hr')
 have hΦ_eq : (∫ t in (0 : ℝ)..1, Φ 1 t) = ∫ t in (0 : ℝ)..1, Φ 0 t :=
   tendsto_nhds_unique (hlim1.congr' heq_ev) hlim0
 have hH1 : H 1 = γOut r := by ext t; simp [H, γOut]
 have hH0 : H 0 = γIn := by ext t; simp [H, γIn]
 have h2pi_ne : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
 have hf_γOut_sm : ContDiff ℝ (⊤ : ℕ∞) (fun t => S.f (γOut r t)) :=
   S.f_smooth.comp_contDiff (contDiff_γOut r) fun t => by
     rw [mem_Ann_iff hr]; refine ⟨γOut_ne_zero (by linarith) t, ?_, by rw [norm_γOut (by linarith)]⟩
     rw [norm_γOut (by linarith)]; exact le_trans (radBound_bounds (γOut_ne_zero (by linarith) t)).2 hr.le
 have hf_γIn_sm : ContDiff ℝ (⊤ : ℕ∞) (fun t => S.f (γIn t)) :=
   S.f_smooth.comp_contDiff contDiff_γIn fun t => by
     rw [mem_Ann_iff hr]; have hrb := ((mem_range_γIn_iff (γIn t)).mp ⟨t, rfl⟩).2
     exact ⟨γIn_ne_zero t, hrb.symm.le, by rw [norm_γIn]; exact le_trans (rIn_le_one _) hr.le⟩
 have hI_out : (∫ t in (0 : ℝ)..1, (f' (γOut r t) * deriv (γOut r) t) / (S.f (γOut r t) - w₀)) =
     2 * π * I := by
   have hderiv_eq : ∀ t, f' (γOut r t) * deriv (γOut r) t = deriv (fun s => S.f (γOut r s)) t := fun t => by
     have hγ_mem : ∀ s, γOut r s ∈ Ann r := fun s => by
       rw [mem_Ann_iff hr]; refine ⟨γOut_ne_zero (by linarith) s, ?_, by rw [norm_γOut (by linarith)]⟩
       rw [norm_γOut (by linarith)]; exact le_trans (radBound_bounds (γOut_ne_zero (by linarith) s)).2 hr.le
     have hγd : HasDerivAt (γOut r) (deriv (γOut r) t) t := ((contDiff_γOut r).differentiable (by simp) t).hasDerivAt
     have hcomp := ((hf_hdw _ (hγ_mem t)).hasFDerivWithinAt.restrictScalars ℝ).comp_hasDerivAt t hγd
       (Eventually.of_forall hγ_mem)
     simpa [comp_def, toSpanSingleton_apply, smul_eq_mul, mul_comm] using hcomp.deriv.symm
   rw [show (∫ t in (0 : ℝ)..1, (f' (γOut r t) * deriv (γOut r) t) / (S.f (γOut r t) - w₀)) =
       ∫ t in (0 : ℝ)..1, deriv (fun s => S.f (γOut r s)) t / (S.f (γOut r t) - w₀) by
     apply intervalIntegral.integral_congr; intro t _; dsimp only; rw [hderiv_eq t]]
   let Hout : ℝ → ℝ → ℂ := fun lam t => S.f (γOut r t) - (lam : ℂ) * w₀
   have hHout_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Hout p.1 p.2) :=
     (hf_γOut_sm.comp contDiff_snd).sub ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
   have hHout_ne : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, Hout lam t ≠ 0 := fun lam hlam t h0 => by
     have heq : S.f (γOut r t) = (lam : ℂ) * w₀ := sub_eq_zero.mp h0
     have h1 : ‖S.f (γOut r t)‖ = S.r' := by
       rw [S.f_γOut_eq t, norm_mul, norm_real, norm_of_nonneg (lt_trans zero_lt_one S.one_lt_r').le,
         norm_exp_ofReal_mul_I, mul_one]
     have h2 : ‖(lam : ℂ) * w₀‖ ≤ ‖w₀‖ := by
       rw [norm_mul, norm_real, norm_of_nonneg hlam.1]; nlinarith [hlam.2, norm_nonneg w₀]
     linarith [heq ▸ h1]
   have hhom := PolarCurve.winding_homotopy_invariant (H := Hout) (z := 0) hHout_sm
     (fun lam t => by simp [Hout, γOut_periodic r t]) hHout_ne
   have h1_eq : (fun t => deriv (Hout 1) t / (Hout 1 t - 0)) =
       fun t => deriv (fun s => S.f (γOut r s)) t / (S.f (γOut r t) - w₀) := by
     ext t; simp [Hout, deriv_sub_const]
   have h0_eq : (fun t => deriv (Hout 0) t / (Hout 0 t - 0)) =
       fun t => ((deriv S.θOut t : ℝ) : ℂ) * I := by
     ext t
     have hH0_f : Hout 0 = fun s => (S.r' : ℂ) * exp ((S.θOut s : ℂ) * I) := by
       ext s; simp [Hout, S.f_γOut_eq s]
     rw [hH0_f]
     have hd : HasDerivAt (fun s => (S.r' : ℂ) * exp ((S.θOut s : ℂ) * I))
         ((S.r' : ℂ) * (exp ((S.θOut t : ℂ) * I) * (((deriv S.θOut t : ℝ) : ℂ) * I))) t := by
       have hθd : HasDerivAt S.θOut (deriv S.θOut t) t := (S.hasDerivAt_θOut t).differentiableAt.hasDerivAt
       exact ((hθd.ofReal_comp.mul_const I).cexp).const_mul (S.r' : ℂ)
     rw [hd.deriv, sub_zero]
     have hne1 : (S.r' : ℂ) ≠ 0 := ofReal_ne_zero.mpr (lt_trans zero_lt_one S.one_lt_r').ne'
     have hne2 : exp ((S.θOut t : ℂ) * I) ≠ 0 := exp_ne_zero _
     field_simp [hne1, hne2]
   rw [← h1_eq, hhom, h0_eq]
   have hftc_d : ∀ t ∈ uIcc (0 : ℝ) 1,
       HasDerivAt (fun s => (S.θOut s : ℂ) * I) (((deriv S.θOut t : ℝ) : ℂ) * I) t := fun t _ =>
     ((S.hasDerivAt_θOut t).differentiableAt.hasDerivAt.ofReal_comp).mul_const I
   have hcont_θ' : Continuous (fun t => ((deriv S.θOut t : ℝ) : ℂ) * I) := by
     have h1 : deriv S.θOut = fun t => 2 * π * S.L * (S.a + (γOut r t * S.G₀ (γOut r t)).re) :=
       funext fun t => (S.hasDerivAt_θOut t).deriv
     rw [h1]
     have hγ_mem : ∀ s, γOut r s ∈ Ann r := fun s => by
       rw [mem_Ann_iff hr]; refine ⟨γOut_ne_zero (by linarith) s, ?_, by rw [norm_γOut (by linarith)]⟩
       rw [norm_γOut (by linarith)]; exact le_trans (radBound_bounds (γOut_ne_zero (by linarith) s)).2 hr.le
     exact (continuous_ofReal.comp (continuous_const.mul (continuous_const.add
       (continuous_re.comp ((contDiff_γOut r).continuous.mul
         (S.G₀_cont.comp_continuous (contDiff_γOut r).continuous hγ_mem)))))).mul continuous_const
   rw [integral_eq_sub_of_hasDerivAt hftc_d (hcont_θ'.intervalIntegrable 0 1)]
   have hstep : S.θOut 1 = S.θOut 0 + 2 * π := by simpa using S.θOut_add_one 0
   rw [hstep]; push_cast; ring
 have hI_in : (∫ t in (0 : ℝ)..1, (f' (γIn t) * deriv γIn t) / (S.f (γIn t) - w₀)) = 0 := by
   have hderiv_eq : ∀ t, f' (γIn t) * deriv γIn t = deriv (fun s => S.f (γIn s)) t := fun t => by
     have hγ_mem : ∀ s, γIn s ∈ Ann r := fun s => by
       rw [mem_Ann_iff hr]; have hrb := ((mem_range_γIn_iff (γIn s)).mp ⟨s, rfl⟩).2
       exact ⟨γIn_ne_zero s, hrb.symm.le, by rw [norm_γIn]; exact le_trans (rIn_le_one _) hr.le⟩
     have hγd : HasDerivAt γIn (deriv γIn t) t := (contDiff_γIn.differentiable (by simp) t).hasDerivAt
     have hcomp := ((hf_hdw _ (hγ_mem t)).hasFDerivWithinAt.restrictScalars ℝ).comp_hasDerivAt t hγd
       (Eventually.of_forall hγ_mem)
     simpa [comp_def, toSpanSingleton_apply, smul_eq_mul, mul_comm] using hcomp.deriv.symm
   rw [show (∫ t in (0 : ℝ)..1, (f' (γIn t) * deriv γIn t) / (S.f (γIn t) - w₀)) =
       ∫ t in (0 : ℝ)..1, deriv (fun s => S.f (γIn s)) t / (S.f (γIn t) - w₀) by
     apply intervalIntegral.integral_congr; intro t _; dsimp only; rw [hderiv_eq t]]
   let Hin : ℝ → ℝ → ℂ := fun lam t => (lam : ℂ) * S.f (γIn t)
   have hHin_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Hin p.1 p.2) :=
     (ofRealCLM.contDiff.comp contDiff_fst).mul (hf_γIn_sm.comp contDiff_snd)
   have hHin_ne : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, Hin lam t ≠ w₀ := fun lam hlam t h0 => by
     have h1 : ‖Hin lam t‖ = lam := by
       simp only [Hin, norm_mul, norm_real, norm_of_nonneg hlam.1,
         S.f_γIn_eq t, norm_exp_ofReal_mul_I, mul_one]
     linarith [h0 ▸ h1, hlam.2]
   have hhom := PolarCurve.winding_homotopy_invariant (H := Hin) (z := w₀) hHin_sm
     (fun lam t => by simp [Hin, γIn_periodic t]) hHin_ne
   have h1_eq : (fun t => deriv (Hin 1) t / (Hin 1 t - w₀)) =
       fun t => deriv (fun s => S.f (γIn s)) t / (S.f (γIn t) - w₀) := by
     ext t; simp [Hin]
   have h0_eq : (fun t => deriv (Hin 0) t / (Hin 0 t - w₀)) = fun _ => 0 := by
     ext t; simp [Hin]
   rw [← h1_eq, hhom, h0_eq, intervalIntegral.integral_zero]
 have hsum1 : (∫ t in (0 : ℝ)..1, Φ 1 t) = 2 * π * I - (∑ z ∈ Zf, (m z : ℂ)) * (2 * π * I) := by
   have hΦ1 : (fun t => Φ 1 t) = fun t =>
       (f' (γOut r t) * deriv (γOut r) t) / (S.f (γOut r t) - w₀) -
       ∑ z ∈ Zf, (m z : ℂ) * (deriv (γOut r) t / (γOut r t - z)) := by
     ext t; simp [Φ, Ht, hH1, h]
   rw [hΦ1]
   have hint1 : IntervalIntegrable (fun t => (f' (γOut r t) * deriv (γOut r) t) / (S.f (γOut r t) - w₀)) volume 0 1 :=
     ((hΦ_cont_on {1} isCompact_singleton (by simp) (by simp [hδ₀_pos.le])).mono (fun p hp => hp) |> fun _ => by
       refine Continuous.intervalIntegrable ?_ 0 1
       have hγ_mem : ∀ s, γOut r s ∈ Ann r := fun s => by
         rw [mem_Ann_iff hr]; refine ⟨γOut_ne_zero (by linarith) s, ?_, by rw [norm_γOut (by linarith)]⟩
         rw [norm_γOut (by linarith)]; exact le_trans (radBound_bounds (γOut_ne_zero (by linarith) s)).2 hr.le
       have hf'c : Continuous (fun t => f' (γOut r t)) :=
         (continuous_exp.comp (continuous_const.mul (S.F₀_smooth.continuousOn.comp_continuous (contDiff_γOut r).continuous hγ_mem))).mul
           (continuous_const.add ((contDiff_γOut r).continuous.mul (continuous_const.mul
             (S.G₀_cont.comp_continuous (contDiff_γOut r).continuous hγ_mem))))
       exact (hf'c.mul (contDiff_deriv_infty (contDiff_γOut r)).continuous).div
         (hf_γOut_sm.continuous.sub continuous_const) fun t => by
           have := (hH_notZ 1 ⟨zero_le_one, le_rfl⟩ (Or.inr (by linarith)) t).1
           simpa [hH1, h] using this)
   have hint2 : ∀ z ∈ Zf, IntervalIntegrable (fun t => (m z : ℂ) * (deriv (γOut r) t / (γOut r t - z))) volume 0 1 := fun z hz =>
     (continuous_const.mul ((contDiff_deriv_infty (contDiff_γOut r)).continuous.div
       ((contDiff_γOut r).continuous.sub continuous_const) fun t => by
         have := (hH_notZ 1 ⟨zero_le_one, le_rfl⟩ (Or.inr (by linarith)) t).2 z hz
         simpa [hH1] using this)).intervalIntegrable 0 1
   have hint2_sum : IntervalIntegrable (fun t => ∑ z ∈ Zf, (m z : ℂ) * (deriv (γOut r) t / (γOut r t - z))) volume 0 1 := by
     have heq : (∑ z ∈ Zf, fun t => (m z : ℂ) * (deriv (γOut r) t / (γOut r t - z))) =
         fun t => ∑ z ∈ Zf, (m z : ℂ) * (deriv (γOut r) t / (γOut r t - z)) := by ext t; simp
     rw [← heq]; exact IntervalIntegrable.sum Zf hint2
   rw [intervalIntegral.integral_sub hint1 hint2_sum, hI_out,
     intervalIntegral.integral_finsetSum hint2, Finset.sum_mul]
   congr 1; apply Finset.sum_congr rfl; intro z hz
   rw [intervalIntegral.integral_const_mul]
   have hz_in : z ∈ (pcOut r hr).inside := by
     rw [pcOut_inside]; exact (interior_Ann hr ▸ ((hZf_iff z).mp hz).1).1
   have hcauchy := (pcOut r hr).cauchy_one_inside hz_in
   unfold PolarCurve.cauchy at hcauchy
   simp only [pcOut_curve, one_mul] at hcauchy
   have hval : (∫ t in (0 : ℝ)..1, deriv (γOut r) t / (γOut r t - z)) = 2 * π * I := by
     have h1 := congrArg ((2 * π * I) * ·) hcauchy
     simp only [← mul_assoc, mul_one_div_cancel h2pi_ne, one_mul, mul_one] at h1; exact h1
   rw [hval]
 have hsum0 : (∫ t in (0 : ℝ)..1, Φ 0 t) = 0 := by
   have hΦ0 : (fun t => Φ 0 t) = fun t =>
       (f' (γIn t) * deriv γIn t) / (S.f (γIn t) - w₀) -
       ∑ z ∈ Zf, (m z : ℂ) * (deriv γIn t / (γIn t - z)) := by
     ext t; simp [Φ, Ht, hH0, h]
   rw [hΦ0]
   have hint1 : IntervalIntegrable (fun t => (f' (γIn t) * deriv γIn t) / (S.f (γIn t) - w₀)) volume 0 1 := by
     refine Continuous.intervalIntegrable ?_ 0 1
     have hγ_mem : ∀ s, γIn s ∈ Ann r := fun s => by
       rw [mem_Ann_iff hr]; have hrb := ((mem_range_γIn_iff (γIn s)).mp ⟨s, rfl⟩).2
       exact ⟨γIn_ne_zero s, hrb.symm.le, by rw [norm_γIn]; exact le_trans (rIn_le_one _) hr.le⟩
     have hf'c : Continuous (fun t => f' (γIn t)) :=
       (continuous_exp.comp (continuous_const.mul (S.F₀_smooth.continuousOn.comp_continuous contDiff_γIn.continuous hγ_mem))).mul
         (continuous_const.add (contDiff_γIn.continuous.mul (continuous_const.mul
           (S.G₀_cont.comp_continuous contDiff_γIn.continuous hγ_mem))))
     exact (hf'c.mul (contDiff_deriv_infty contDiff_γIn).continuous).div
       (hf_γIn_sm.continuous.sub continuous_const) fun t => by
         have := (hH_notZ 0 ⟨le_rfl, zero_le_one⟩ (Or.inl hδ₀_pos.le) t).1
         simpa [hH0, h] using this
   have hint2 : ∀ z ∈ Zf, IntervalIntegrable (fun t => (m z : ℂ) * (deriv γIn t / (γIn t - z))) volume 0 1 := fun z hz =>
     (continuous_const.mul ((contDiff_deriv_infty contDiff_γIn).continuous.div
       (contDiff_γIn.continuous.sub continuous_const) fun t => by
         have := (hH_notZ 0 ⟨le_rfl, zero_le_one⟩ (Or.inl hδ₀_pos.le) t).2 z hz
         simpa [hH0] using this)).intervalIntegrable 0 1
   have hint2_sum : IntervalIntegrable (fun t => ∑ z ∈ Zf, (m z : ℂ) * (deriv γIn t / (γIn t - z))) volume 0 1 := by
     have heq : (∑ z ∈ Zf, fun t => (m z : ℂ) * (deriv γIn t / (γIn t - z))) =
         fun t => ∑ z ∈ Zf, (m z : ℂ) * (deriv γIn t / (γIn t - z)) := by ext t; simp
     rw [← heq]; exact IntervalIntegrable.sum Zf hint2
   rw [intervalIntegral.integral_sub hint1 hint2_sum, hI_in,
     intervalIntegral.integral_finsetSum hint2, zero_sub]
   have hsum_z : ∑ z ∈ Zf, ∫ t in (0 : ℝ)..1, (m z : ℂ) * (deriv γIn t / (γIn t - z)) = 0 := by
     refine Finset.sum_eq_zero fun z hz => ?_
     rw [intervalIntegral.integral_const_mul]
     have hz_out : z ∈ pcIn.outside := by
       rw [pcIn_outside]; exact (interior_Ann hr ▸ ((hZf_iff z).mp hz).1).2
     have hcauchy := pcIn.cauchy_one_outside hz_out
     unfold PolarCurve.cauchy at hcauchy
     simp only [pcIn_curve, one_mul] at hcauchy
     have hval : (∫ t in (0 : ℝ)..1, deriv γIn t / (γIn t - z)) = 0 := by
       have h1 := congrArg ((2 * π * I) * ·) hcauchy
       simp only [← mul_assoc, mul_one_div_cancel h2pi_ne, one_mul, mul_zero] at h1; exact h1
     rw [hval, mul_zero]
   rw [hsum_z, neg_zero]
 rw [hsum1, hsum0] at hΦ_eq
 have hsum_one_c : (∑ z ∈ Zf, (m z : ℂ)) = 1 := by
   apply mul_right_cancel₀ h2pi_ne; linear_combination -hΦ_eq
 have hsum_one : ∑ z ∈ Zf, m z = 1 := by
   have : ((∑ z ∈ Zf, m z : ℕ) : ℂ) = (1 : ℂ) := by simpa [Nat.cast_sum] using hsum_one_c
   exact_mod_cast this
 have hcard_le : Zf.card ≤ 1 := by
   have hge : Zf.card ≤ ∑ z ∈ Zf, m z := by
     simpa using Finset.sum_le_sum fun z hz => (hm_spec z hz).1
   omega
 have hne : Zf.Nonempty := by
   by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
   simp [hemp] at hsum_one
 rcases hne with ⟨z₀, hz₀⟩
 refine ⟨z₀, ⟨((hZf_iff z₀).mp hz₀).1, sub_eq_zero.mp ((hZf_iff z₀).mp hz₀).2⟩, fun z ⟨hz_int, hfz⟩ => ?_⟩
 have hz_mem : z ∈ Zf := (hZf_iff z).mpr ⟨hz_int, sub_eq_zero.mpr hfz⟩
 by_contra hne_z
 have hcard2 : 2 ≤ Zf.card := Finset.one_lt_card.mpr ⟨z, hz_mem, z₀, hz₀, hne_z⟩
 omega
lemma injOn_Ann {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) : InjOn S.f (Ann r) := by
 intro z₁ hz₁ z₂ hz₂ heq
 have hnorm_eq : ‖S.f z₁‖ = ‖S.f z₂‖ := congrArg norm heq
 have hclass : ∀ z ∈ Ann r, (z ∈ range γIn ∧ ‖S.f z‖ = 1) ∨
     (z ∈ sphere 0 r ∧ ‖S.f z‖ = S.r') ∨
     (z ∈ interior (Ann r) ∧ 1 < ‖S.f z‖ ∧ ‖S.f z‖ < S.r') := fun z hz => by
   by_cases hint : z ∈ interior (Ann r)
   · right; right; refine ⟨hint, ?_, ?_⟩
     · have hne := ((mem_Ann_iff hr z).mp hz).1
       rw [S.norm_f hne, one_lt_exp_iff]
       exact mul_pos S.L_pos (S.u_strict_bounds hint).1
     · have hne := ((mem_Ann_iff hr z).mp hz).1
       rw [S.norm_f hne, r', exp_lt_exp]
       nlinarith [S.L_pos, (S.u_strict_bounds hint).2]
   · have hfr : z ∈ frontier (interior (Ann r)) := by
       rw [frontier, closure_interior_Ann hr, interior_interior]; exact ⟨hz, hint⟩
     rw [frontier_interior_Ann hr] at hfr
     rcases hfr with ⟨t, rfl⟩ | hsph
     · left; exact ⟨⟨t, rfl⟩, by rw [S.f_γIn_eq t, norm_exp_ofReal_mul_I]⟩
     · right; left; refine ⟨hsph, ?_⟩
       have hmem : S.f z ∈ sphere (0 : ℂ) S.r' := by
         rw [← S.f_image_and_injOn_sphere.1]; exact ⟨z, hsph, rfl⟩
       simpa [mem_sphere, dist_zero_right] using hmem
 have hr'1 := S.one_lt_r'
 rcases hclass z₁ hz₁ with ⟨h1, hn1⟩ | ⟨h1, hn1⟩ | ⟨h1, hn1a, hn1b⟩ <;>
 rcases hclass z₂ hz₂ with ⟨h2, hn2⟩ | ⟨h2, hn2⟩ | ⟨h2, hn2a, hn2b⟩
 · exact S.f_image_and_injOn_γIn.2 h1 h2 heq
 · linarith
 · linarith
 · linarith
 · exact S.f_image_and_injOn_sphere.2 h1 h2 heq
 · linarith
 · linarith
 · linarith
 · rcases S.bijective_interior hn1a hn1b with ⟨z₀, _, huniq⟩
   exact (huniq z₁ ⟨h1, rfl⟩).trans (huniq z₂ ⟨h2, heq.symm⟩).symm
lemma image_Ann {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) :
   S.f '' Ann r = {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ S.r'} := by
 ext w
 simp only [Set.mem_image, mem_ofPred_eq]
 constructor
 · rintro ⟨z, hz, rfl⟩
   have hne := ((mem_Ann_iff hr z).mp hz).1
   have hbd := S.u_bounds hz
   rw [S.norm_f hne, r']
   exact ⟨one_le_exp (mul_nonneg S.L_pos.le hbd.1),
     exp_le_exp.mpr (by nlinarith [S.L_pos, hbd.2])⟩
 · rintro ⟨hw1, hw2⟩
   rcases eq_or_lt_of_le hw1 with h1 | h1
   · have hmem : w ∈ sphere (0 : ℂ) 1 := by simpa [mem_sphere, dist_zero_right] using h1.symm
     rw [← S.f_image_and_injOn_γIn.1] at hmem
     rcases hmem with ⟨z, ⟨t, rfl⟩, rfl⟩
     refine ⟨γIn t, ?_, rfl⟩
     rw [mem_Ann_iff hr]; have hrb := ((mem_range_γIn_iff (γIn t)).mp ⟨t, rfl⟩).2
     exact ⟨γIn_ne_zero t, hrb.symm.le, by rw [norm_γIn]; exact le_trans (rIn_le_one _) hr.le⟩
   · rcases eq_or_lt_of_le hw2 with h2 | h2
     · have hmem : w ∈ sphere (0 : ℂ) S.r' := by simpa [mem_sphere, dist_zero_right] using h2
       rw [← S.f_image_and_injOn_sphere.1] at hmem
       rcases hmem with ⟨z, hz_sph, rfl⟩
       refine ⟨z, ?_, rfl⟩
       rw [mem_sphere, dist_zero_right] at hz_sph
       have hne : z ≠ 0 := norm_pos_iff.mp (by linarith)
       rw [mem_Ann_iff hr]; exact ⟨hne, by rw [hz_sph]; exact le_trans (radBound_bounds hne).2 hr.le, hz_sph.le⟩
     · rcases S.bijective_interior h1 h2 with ⟨z, ⟨hz_int, hfz⟩, _⟩
       exact ⟨z, interior_subset hz_int, hfz⟩
end AnnUniform
lemma cauchy_deriv_bound_of_re_le {G : ℂ → ℂ} {c : ℂ} {R M : ℝ}
   (hR : 0 < R) (_hM : 0 ≤ M) (hG : DiffContOnCl ℂ G (ball c R))
   (hre : ∀ z ∈ sphere c R, |(G z).re| ≤ M) :
   ‖deriv G c‖ ≤ 2 * M / R := by
 have hG_cl : ContinuousOn G (closedBall c R) := by
   simpa only [closure_ball c hR.ne'] using hG.continuousOn
 have hq_dc : DiffContOnCl ℂ (dslope G c) (ball c R) :=
   ⟨(Complex.differentiableOn_dslope (Metric.ball_mem_nhds c hR)).mpr hG.differentiableOn, by
     rw [closure_ball c hR.ne']
     exact (continuousOn_dslope (Metric.closedBall_mem_nhds c hR)).mpr
       ⟨hG_cl, hG.differentiableAt isOpen_ball (mem_ball_self hR)⟩⟩
 have h1 := hq_dc.circleIntegral_sub_inv_smul (mem_ball_self hR)
 have h2 := hG.circleIntegral_eq_zero hR.le
 rw [dslope_same] at h1
 unfold circleIntegral at h1 h2
 have hR_ne : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
 have hpi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
 have h2pi_ne : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
 have hcont_G : Continuous (fun θ : ℝ => G (circleMap c R θ)) :=
   hG_cl.comp_continuous (continuous_circleMap c R) fun θ =>
     sphere_subset_closedBall (circleMap_mem_sphere c hR.le θ)
 have hint_pos : IntervalIntegrable (fun θ : ℝ => G (circleMap c R θ) * exp (-(θ : ℂ) * I)) volume 0 (2 * π) :=
   (hcont_G.mul (continuous_exp.comp (continuous_ofReal.neg.mul continuous_const))).intervalIntegrable 0 (2 * π)
 have hint_exp0 : (∫ θ in (0 : ℝ)..2 * π, exp (-(θ : ℂ) * I)) = 0 := by
   have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
       HasDerivAt (fun x : ℝ => I * exp (-(x : ℂ) * I)) (exp (-(θ : ℂ) * I)) θ := fun θ _ => by
     have h := (((hasDerivAt_id θ).ofReal_comp.neg.mul_const I).cexp).const_mul I
     refine h.congr_deriv ?_
     simp only [id_eq, ofReal_one]; linear_combination -exp (-(θ : ℂ) * I) * I_sq
   rw [integral_eq_sub_of_hasDerivAt hd
     ((continuous_exp.comp (continuous_ofReal.neg.mul continuous_const)).intervalIntegrable 0 (2 * π))]
   simp [show -(2 * (π : ℂ)) * I = -(2 * π * I) by ring, exp_neg, exp_two_pi_mul_I]
 have h1' : (∫ θ in (0 : ℝ)..2 * π, G (circleMap c R θ) * exp (-(θ : ℂ) * I)) =
     (2 * π * R : ℂ) * deriv G c := by
   have hcongr : (∫ θ in (0 : ℝ)..2 * π,
       deriv (circleMap c R) θ • ((circleMap c R θ - c)⁻¹ • dslope G c (circleMap c R θ))) =
       (I / (R : ℂ)) * ∫ θ in (0 : ℝ)..2 * π,
         (G (circleMap c R θ) - G c) * exp (-(θ : ℂ) * I) := by
     rw [← intervalIntegral.integral_const_mul]
     apply intervalIntegral.integral_congr; intro θ _
     dsimp only
     have hne : circleMap c R θ ≠ c := circleMap_ne_center hR.ne'
     have hsub : circleMap c R θ - c = (R : ℂ) * exp ((θ : ℂ) * I) := by simp [circleMap]
     rw [deriv_circleMap, dslope_of_ne G hne, slope_def_field, hsub]
     simp only [smul_eq_mul, circleMap, zero_add]
     have hexp_ne : exp ((θ : ℂ) * I) ≠ 0 := exp_ne_zero _
     have hce : exp (-(θ : ℂ) * I) = (exp ((θ : ℂ) * I))⁻¹ := by
       rw [← exp_neg]; congr 1; ring
     rw [hce]
     field_simp [hR_ne, hexp_ne]
   rw [hcongr] at h1
   have hsplit : (∫ θ in (0 : ℝ)..2 * π, (G (circleMap c R θ) - G c) * exp (-(θ : ℂ) * I)) =
       ∫ θ in (0 : ℝ)..2 * π, G (circleMap c R θ) * exp (-(θ : ℂ) * I) := by
     have heq : (fun θ : ℝ => (G (circleMap c R θ) - G c) * exp (-(θ : ℂ) * I)) =
         fun θ => G (circleMap c R θ) * exp (-(θ : ℂ) * I) -
           G c * exp (-(θ : ℂ) * I) := funext fun θ => sub_mul _ _ _
     have hint_const : IntervalIntegrable (fun θ : ℝ => G c * exp (-(θ : ℂ) * I)) volume 0 (2 * π) :=
       (continuous_const.mul (continuous_exp.comp (continuous_ofReal.neg.mul continuous_const))).intervalIntegrable 0 (2 * π)
     rw [heq, intervalIntegral.integral_sub hint_pos hint_const,
       intervalIntegral.integral_const_mul, hint_exp0, mul_zero, sub_zero]
   rw [hsplit] at h1
   simp only [smul_eq_mul] at h1
   have hIR : (I / (R : ℂ)) ≠ 0 := div_ne_zero I_ne_zero hR_ne
   apply mul_left_cancel₀ hIR
   rw [h1]; field_simp [hR_ne]
 have h2' : (∫ θ in (0 : ℝ)..2 * π, starRingEnd ℂ (G (circleMap c R θ)) * exp (-(θ : ℂ) * I)) = 0 := by
   have hcongr : (∫ θ in (0 : ℝ)..2 * π, deriv (circleMap c R) θ • G (circleMap c R θ)) =
       ((R : ℂ) * I) * ∫ θ in (0 : ℝ)..2 * π, G (circleMap c R θ) * exp ((θ : ℂ) * I) := by
     rw [← intervalIntegral.integral_const_mul]
     apply intervalIntegral.integral_congr; intro θ _
     dsimp only; rw [deriv_circleMap]; simp only [circleMap, zero_add, smul_eq_mul]; ring
   rw [hcongr] at h2
   have hzero : (∫ θ in (0 : ℝ)..2 * π, G (circleMap c R θ) * exp ((θ : ℂ) * I)) = 0 :=
     (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hR_ne I_ne_zero)
   have hint_c : IntervalIntegrable (fun θ : ℝ => G (circleMap c R θ) * exp ((θ : ℂ) * I)) volume 0 (2 * π) :=
     (hcont_G.mul (continuous_exp.comp (continuous_ofReal.mul continuous_const))).intervalIntegrable 0 (2 * π)
   have hconj : (∫ θ in (0 : ℝ)..2 * π, starRingEnd ℂ (G (circleMap c R θ) * exp ((θ : ℂ) * I))) = 0 := by
     have hcomm := conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_c
     have h0 : conjCLE.toContinuousLinearMap (∫ θ in (0 : ℝ)..2 * π, G (circleMap c R θ) * exp ((θ : ℂ) * I)) = 0 := by
       rw [hzero, map_zero]
     exact hcomm.trans h0
   rw [← hconj]
   apply intervalIntegral.integral_congr; intro θ _
   dsimp only
   simp only [map_mul, ← exp_conj, conj_ofReal, conj_I, mul_neg, neg_mul]
 have hsum : (2 * π * R : ℂ) * deriv G c =
     (2 : ℂ) * ∫ θ in (0 : ℝ)..2 * π, ((G (circleMap c R θ)).re : ℂ) * exp (-(θ : ℂ) * I) := by
   have hint_conj : IntervalIntegrable (fun θ : ℝ => starRingEnd ℂ (G (circleMap c R θ)) * exp (-(θ : ℂ) * I)) volume 0 (2 * π) :=
     ((Complex.continuous_conj.comp hcont_G).mul
       (continuous_exp.comp (continuous_ofReal.neg.mul continuous_const))).intervalIntegrable 0 (2 * π)
   have hadd := congrArg₂ (· + ·) h1' h2'
   rw [add_zero, ← intervalIntegral.integral_add hint_pos hint_conj] at hadd
   rw [← hadd, ← intervalIntegral.integral_const_mul]
   apply intervalIntegral.integral_congr; intro θ _
   dsimp only
   have hre2 : G (circleMap c R θ) + starRingEnd ℂ (G (circleMap c R θ)) = (2 : ℂ) * ((G (circleMap c R θ)).re : ℂ) := by
     rw [Complex.add_conj]; push_cast; ring
   rw [← add_mul, hre2]; ring
 have hnorm_eq : (2 * π * R) * ‖deriv G c‖ =
     2 * ‖∫ θ in (0 : ℝ)..2 * π, ((G (circleMap c R θ)).re : ℂ) * exp (-(θ : ℂ) * I)‖ := by
   have hn := congrArg norm hsum
   simp only [norm_mul, Complex.norm_ofNat, norm_real, norm_of_nonneg pi_pos.le,
     norm_of_nonneg hR.le] at hn
   exact hn
 have hint_bd := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
   (f := fun θ : ℝ => ((G (circleMap c R θ)).re : ℂ) * exp (-(θ : ℂ) * I)) (C := M) fun θ _ => by
     rw [norm_mul, norm_real, norm_eq_abs,
       show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
       norm_exp_ofReal_mul_I, mul_one]
     exact hre _ (circleMap_mem_sphere c hR.le θ)
 rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * π)] at hint_bd
 have hden : 0 < 2 * π * R := by positivity
 rw [le_div_iff₀ hR]
 have h1 : (2 * π * R) * ‖deriv G c‖ ≤ (2 * π) * (2 * M) := by linarith
 nlinarith [pi_pos]
namespace AnnUniform
noncomputable def Flp {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (ζ : ℂ) : ℂ :=
 (S.a : ℂ) * ζ + S.F₀ (exp ζ)
lemma Flp_re {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (ζ : ℂ) :
   (S.Flp ζ).re = S.u (exp ζ) := by
 simp only [Flp, u, add_re, mul_re, ofReal_re, ofReal_im,
   zero_mul, sub_zero, norm_exp, Real.log_exp]
lemma f_exp_eq {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (ζ : ℂ) :
   S.f (exp ζ) = exp ((S.L : ℂ) * S.Flp ζ) := by
 simp only [f, Flp, L]
 rw [← exp_add]; congr 1
 have ha : (S.a : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.a_pos.ne'
 push_cast; field_simp [ha]
lemma L_le_six_log_r {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (hs₀ : Real.log r ≤ 1 / 10000000) :
   S.L ≤ 6 * Real.log r := by
 set s₀ : ℝ := Real.log r
 have hs₀_pos : 0 < s₀ := log_pos hr
 let R₁ : Set ℂ := {ζ : ℂ | 0 < ζ.re ∧ ζ.re < s₀ ∧ -π / 2 < ζ.im ∧ ζ.im < π / 2}
 let C₁ : Set ℂ := {ζ : ℂ | 0 ≤ ζ.re ∧ ζ.re ≤ s₀ ∧ -π / 2 ≤ ζ.im ∧ ζ.im ≤ π / 2}
 have hR₁_open : IsOpen R₁ :=
   (isOpen_lt continuous_const continuous_re).inter
     ((isOpen_lt continuous_re continuous_const).inter
       ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
 have hC₁_closed : IsClosed C₁ :=
   (isClosed_le continuous_const continuous_re).inter
     ((isClosed_le continuous_re continuous_const).inter
       ((isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_im continuous_const)))
 have hR₁_bdd : IsBounded R₁ := by
   rw [isBounded_iff_subset_closedBall (0 : ℂ)]
   refine ⟨s₀ + π / 2, fun ζ hζ => ?_⟩
   rw [mem_closedBall, dist_zero_right]
   have h1 := norm_le_abs_re_add_abs_im ζ
   have hre : |ζ.re| ≤ s₀ := abs_le.mpr ⟨by linarith [hζ.1], hζ.2.1.le⟩
   have him : |ζ.im| ≤ π / 2 := abs_le.mpr ⟨by linarith [hζ.2.2.1], hζ.2.2.2.le⟩
   linarith
 have hcl_sub : closure R₁ ⊆ C₁ :=
   closure_minimal (fun ζ hζ => ⟨hζ.1.le, hζ.2.1.le, hζ.2.2.1.le, hζ.2.2.2.le⟩) hC₁_closed
 have hexp_ann : ∀ ζ ∈ C₁, exp ζ ∈ Ann r := fun ζ hζ => by
   have hne : exp ζ ≠ 0 := exp_ne_zero ζ
   have hcos_nn : 0 ≤ Real.cos ζ.im := cos_nonneg_of_mem_Icc ⟨by linarith [hζ.2.2.1], hζ.2.2.2⟩
   have hrb : radBound (exp ζ) = 1 := by
     rw [radBound_eq_rIn_arg hne]
     have hcos : Real.cos (arg (exp ζ)) = Real.cos ζ.im := by
       rw [cos_arg hne, exp_re, norm_exp, mul_div_cancel_left₀ _ (exp_pos _).ne']
     have hg0 : g (arg (exp ζ)) = 0 := g_eq_zero_of_cos_nonneg (by rwa [hcos])
     simp only [rIn, hg0, Real.exp_zero]
   rw [mem_Ann_iff hr, hrb, norm_exp]
   exact ⟨hne, one_le_exp hζ.1, by rw [← Real.exp_log (by linarith : 0 < r)]; exact exp_le_exp.mpr hζ.2.1⟩
 have hexp_int : ∀ ζ ∈ R₁, exp ζ ∈ interior (Ann r) := fun ζ hζ => by
   have hne : exp ζ ≠ 0 := exp_ne_zero ζ
   have hcos_nn : 0 ≤ Real.cos ζ.im := cos_nonneg_of_mem_Icc ⟨by linarith [hζ.2.2.1], hζ.2.2.2.le⟩
   have hrb : radBound (exp ζ) = 1 := by
     rw [radBound_eq_rIn_arg hne]
     have hcos : Real.cos (arg (exp ζ)) = Real.cos ζ.im := by
       rw [cos_arg hne, exp_re, norm_exp, mul_div_cancel_left₀ _ (exp_pos _).ne']
     have hg0 : g (arg (exp ζ)) = 0 := g_eq_zero_of_cos_nonneg (by rwa [hcos])
     simp only [rIn, hg0, Real.exp_zero]
   rw [interior_Ann hr]
   have hball : exp ζ ∈ ball (0 : ℂ) r := by
     rw [mem_ball, dist_zero_right, norm_exp, ← Real.exp_log (by linarith : 0 < r)]
     exact exp_lt_exp.mpr hζ.2.1
   exact ⟨hball, ⟨hne, by rw [hrb, norm_exp]; exact one_lt_exp_iff.mpr hζ.1⟩⟩
 set chMax : ℝ := Real.cosh (π ^ 2 / (4 * s₀))
 have hchMax_pos : 0 < chMax := cosh_pos _
 let B₁ : ℂ → ℂ := fun ζ =>
   ζ / (s₀ : ℂ) + Complex.cos (((π / (2 * s₀) : ℝ) : ℂ) * ζ) / (chMax : ℂ)
 have hB₁_re : ∀ ζ : ℂ, (B₁ ζ).re =
     ζ.re / s₀ + Real.cos (π * ζ.re / (2 * s₀)) * Real.cosh (π * ζ.im / (2 * s₀)) / chMax := fun ζ => by
   have hmul : (((π / (2 * s₀) : ℝ) : ℂ) * ζ) =
       ((π * ζ.re / (2 * s₀) : ℝ) : ℂ) + ((π * ζ.im / (2 * s₀) : ℝ) : ℂ) * I := by
     conv_lhs => rw [← re_add_im ζ]
     push_cast; ring
   simp only [B₁, add_re, div_ofReal_re, hmul, Complex.cos_add,
     cos_ofReal_re, cos_ofReal_im, sin_ofReal_re, sin_ofReal_im,
     cos_mul_I, sin_mul_I, sub_re, mul_re, mul_im,
     I_re, I_im, cosh_ofReal_re, cosh_ofReal_im,
     sinh_ofReal_re, sinh_ofReal_im]
   ring
 have hdiff_dc : DiffContOnCl ℂ (fun ζ => S.Flp ζ - B₁ ζ) R₁ := by
   have hB_diff : Differentiable ℂ B₁ :=
     (differentiable_id.div_const _).add ((Complex.differentiable_cos.comp (differentiable_id.const_mul _)).div_const _)
   refine ⟨fun ζ hζ => ?_, ?_⟩
   · have hF : DifferentiableAt ℂ S.Flp ζ :=
       (differentiableAt_id.const_mul (S.a : ℂ)).add ((S.F₀_hasDeriv _ (hexp_int ζ hζ)).differentiableAt.comp ζ (differentiableAt_exp))
     exact (hF.sub (hB_diff ζ)).differentiableWithinAt
   · have hFc : ContinuousOn S.Flp (closure R₁) :=
       (continuousOn_const.mul continuousOn_id).add
         (S.F₀_smooth.continuousOn.comp continuous_exp.continuousOn fun ζ hζ => hexp_ann ζ (hcl_sub hζ))
     exact hFc.sub hB_diff.continuous.continuousOn
 have hle_B₁ : ∀ ζ ∈ closure R₁, (S.Flp ζ).re ≤ (B₁ ζ).re := by
   have h := re_le_of_forall_mem_frontier_re_le hR₁_bdd hdiff_dc (M := 0) fun ζ hζ => by
     have hC : ζ ∈ C₁ := hcl_sub hζ.1
     have hnotR : ζ ∉ R₁ := by have h2 := hζ.2; rwa [hR₁_open.interior_eq] at h2
     rw [sub_re, S.Flp_re, hB₁_re]
     have hcos_nn : 0 ≤ Real.cos (π * ζ.re / (2 * s₀)) :=
       cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos, div_nonneg (mul_nonneg pi_pos.le hC.1) (by positivity : 0 ≤ 2 * s₀)],
         by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pi_pos, hC.2.1]⟩
     have h0 : ζ.re = 0 ∨ ζ.re = s₀ ∨ ζ.im = -π / 2 ∨ ζ.im = π / 2 := by
       by_contra hno; push Not at hno
       exact hnotR ⟨lt_of_le_of_ne hC.1 (Ne.symm hno.1), lt_of_le_of_ne hC.2.1 hno.2.1,
         lt_of_le_of_ne hC.2.2.1 (Ne.symm hno.2.2.1), lt_of_le_of_ne hC.2.2.2 hno.2.2.2⟩
     rcases h0 with hre0 | hres | him1 | him2
     · have hmem : exp ζ ∈ range γIn := by
         rw [mem_range_γIn_iff]; refine ⟨exp_ne_zero ζ, ?_⟩
         rw [norm_exp, hre0, Real.exp_zero, radBound_eq_rIn_arg (exp_ne_zero ζ)]
         have hcos : Real.cos (arg (exp ζ)) = Real.cos ζ.im := by
           rw [cos_arg (exp_ne_zero ζ), exp_re, norm_exp,
             mul_div_cancel_left₀ _ (exp_pos _).ne']
         have hg0 : g (arg (exp ζ)) = 0 :=
           g_eq_zero_of_cos_nonneg (by rw [hcos]; exact cos_nonneg_of_mem_Icc ⟨by linarith [hC.2.2.1], hC.2.2.2⟩)
         simp only [rIn, hg0, Real.exp_zero]
       rcases hmem with ⟨t, ht⟩
       rw [← ht, u, S.u_γIn t, hre0, zero_div, zero_add]
       have hterm : 0 ≤ Real.cos (π * 0 / (2 * s₀)) * Real.cosh (π * ζ.im / (2 * s₀)) / chMax := by
         have : 0 ≤ Real.cosh (π * ζ.im / (2 * s₀)) := (cosh_pos _).le
         rw [mul_zero, zero_div, Real.cos_zero, one_mul]; positivity
       linarith
     · have hu1 : S.u (exp ζ) = 1 := by
         have hnorm : ‖exp ζ‖ = r := by rw [norm_exp, hres, Real.exp_log (by linarith)]
         set t : ℝ := arg (exp ζ) / (2 * π)
         have heq : γOut r t = exp ζ := by
           unfold γOut; rw [← hnorm]
           have harg : 2 * π * I * (t : ℂ) = (arg (exp ζ) : ℂ) * I := by
             simp only [t]; push_cast; field_simp [pi_ne_zero]
           rw [harg]; exact norm_mul_exp_arg_mul_I _
         rw [← heq, u, norm_γOut (by linarith), S.u_γOut t]
       rw [hu1, hres, div_self hs₀_pos.ne', show π * s₀ / (2 * s₀) = π / 2 by field_simp [hs₀_pos.ne'],
         Real.cos_pi_div_two, zero_mul, zero_div, add_zero, sub_self]
     · have hch : Real.cosh (π * ζ.im / (2 * s₀)) = chMax := by
         rw [him1, show π * (-π / 2) / (2 * s₀) = -(π ^ 2 / (4 * s₀)) by ring, Real.cosh_neg]
       rw [hch, mul_div_cancel_right₀ _ hchMax_pos.ne']
       have hcos_ge : 1 - ζ.re / s₀ ≤ Real.cos (π * ζ.re / (2 * s₀)) := by
         set x : ℝ := 1 - ζ.re / s₀
         have hx0 : 0 ≤ x := by simp only [x]; rw [sub_nonneg, div_le_one hs₀_pos]; exact hC.2.1
         have hx1 : x ≤ 1 := by simp only [x]; linarith [div_nonneg hC.1 hs₀_pos.le]
         have hsin := Real.mul_le_sin (x := π / 2 * x)
           (mul_nonneg (by positivity) hx0) (by nlinarith [pi_pos, hx1])
         have heq_ang : π / 2 - π / 2 * x = π * ζ.re / (2 * s₀) := by
           simp only [x]; field_simp [hs₀_pos.ne']; ring
         rw [← Real.cos_pi_div_two_sub, heq_ang] at hsin
         have hsimp : 2 / π * (π / 2 * x) = x := by field_simp [pi_ne_zero]
         linarith
       linarith [(S.u_bounds (hexp_ann ζ hC)).2]
     · have hch : Real.cosh (π * ζ.im / (2 * s₀)) = chMax := by
         rw [him2, show π * (π / 2) / (2 * s₀) = π ^ 2 / (4 * s₀) by ring]
       rw [hch, mul_div_cancel_right₀ _ hchMax_pos.ne']
       have hcos_ge : 1 - ζ.re / s₀ ≤ Real.cos (π * ζ.re / (2 * s₀)) := by
         set x : ℝ := 1 - ζ.re / s₀
         have hx0 : 0 ≤ x := by simp only [x]; rw [sub_nonneg, div_le_one hs₀_pos]; exact hC.2.1
         have hx1 : x ≤ 1 := by simp only [x]; linarith [div_nonneg hC.1 hs₀_pos.le]
         have hsin := Real.mul_le_sin (x := π / 2 * x)
           (mul_nonneg (by positivity) hx0) (by nlinarith [pi_pos, hx1])
         have heq_ang : π / 2 - π / 2 * x = π * ζ.re / (2 * s₀) := by
           simp only [x]; field_simp [hs₀_pos.ne']; ring
         rw [← Real.cos_pi_div_two_sub, heq_ang] at hsin
         have hsimp : 2 / π * (π / 2 * x) = x := by field_simp [pi_ne_zero]
         linarith
       linarith [(S.u_bounds (hexp_ann ζ hC)).2]
   intro ζ hζ; have := h ζ hζ; rw [sub_re] at this; linarith
 have hnorm_ge : ∀ τ ∈ Icc (-(1 / 6) : ℝ) (1 / 6), 1 / (2 * s₀) ≤ S.a + (γOut r τ * S.G₀ (γOut r τ)).re := by
   intro τ hτ
   set t : ℝ := 2 * π * τ
   have ht_lo : -π / 2 < t := by simp only [t]; nlinarith [pi_pos, hτ.1]
   have ht_hi : t < π / 2 := by simp only [t]; nlinarith [pi_pos, hτ.2]
   have ht_abs : |t| ≤ π / 3 := abs_le.mpr ⟨by simp only [t]; nlinarith [pi_pos, hτ.1],
     by simp only [t]; nlinarith [pi_pos, hτ.2]⟩
   have hseg_cl : ∀ s ∈ Icc (0 : ℝ) s₀, ((s : ℂ) + (t : ℂ) * I) ∈ closure R₁ := fun s hs => by
     rw [Metric.mem_closure_iff]; intro ε hε
     set s' : ℝ := if s < s₀ / 2 then s + min (s₀ / 4) (ε / 2) else s - min (s₀ / 4) (ε / 2)
     have hδp : 0 < min (s₀ / 4) (ε / 2) := lt_min (by positivity) (half_pos hε)
     refine ⟨(s' : ℂ) + (t : ℂ) * I, ?_, ?_⟩
     · simp only [R₁, mem_ofPred_eq, add_re, ofReal_re, mul_re,
         I_re, mul_zero, ofReal_im, I_im, sub_zero, add_zero,
         add_im, mul_im, mul_one, zero_add]
       refine ⟨?_, ?_, ht_lo, ht_hi⟩ <;> (simp only [s']; split_ifs <;> linarith [hs.1, hs.2, min_le_left (s₀ / 4) (ε / 2)])
     · rw [dist_eq_norm, show ((s : ℂ) + (t : ℂ) * I) - ((s' : ℂ) + (t : ℂ) * I) = ((s - s' : ℝ) : ℂ) by push_cast; ring,
         norm_real, norm_eq_abs]
       simp only [s']; split_ifs <;> simp only [sub_add_cancel_left, sub_sub_cancel, abs_neg,
         abs_of_pos hδp] <;> linarith [min_le_right (s₀ / 4) (ε / 2)]
   let φ : ℝ → ℝ := fun s => (B₁ ((s : ℂ) + (t : ℂ) * I)).re - (S.Flp ((s : ℂ) + (t : ℂ) * I)).re
   have hφ_nn : ∀ s ∈ Icc (0 : ℝ) s₀, 0 ≤ φ s := fun s hs => sub_nonneg.mpr (hle_B₁ _ (hseg_cl s hs))
   have hexp_s₀ : exp ((s₀ : ℂ) + (t : ℂ) * I) = γOut r τ := by
     rw [exp_add, ← ofReal_exp, Real.exp_log (by linarith)]
     unfold γOut; congr 2; simp only [t]; push_cast; ring
   have hφ_s₀ : φ s₀ = 0 := by
     have hnorm : ‖γOut r τ‖ = r := norm_γOut (by linarith) τ
     simp only [φ, hB₁_re, S.Flp_re, add_re, ofReal_re, mul_re,
       I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero, add_zero,
       hexp_s₀, u, hnorm, S.u_γOut τ]
     rw [div_self hs₀_pos.ne', show π * s₀ / (2 * s₀) = π / 2 by field_simp [hs₀_pos.ne'],
       Real.cos_pi_div_two, zero_mul, zero_div, add_zero, sub_self]
   set rat : ℝ := Real.cosh (π * t / (2 * s₀)) / chMax
   have hφ_hdw : HasDerivWithinAt φ (1 / s₀ - (π / (2 * s₀)) * rat - (S.a + (γOut r τ * S.G₀ (γOut r τ)).re))
       (Icc (0 : ℝ) s₀) s₀ := by
     have hB_d : HasDerivAt (fun s : ℝ => (B₁ ((s : ℂ) + (t : ℂ) * I)).re) (1 / s₀ - (π / (2 * s₀)) * rat) s₀ := by
       have heq : (fun s : ℝ => (B₁ ((s : ℂ) + (t : ℂ) * I)).re) =
           fun s => s / s₀ + Real.cos (π * s / (2 * s₀)) * rat := by
         ext s; rw [hB₁_re]; simp only [rat, add_re, ofReal_re, mul_re,
           I_re, mul_zero, ofReal_im, I_im, sub_zero, add_zero,
           add_im, mul_im, mul_one, zero_add]; ring
       rw [heq]
       have h1 : HasDerivAt (fun s : ℝ => s / s₀) (1 / s₀) s₀ := (hasDerivAt_id s₀).div_const s₀
       have h2 : HasDerivAt (fun s : ℝ => π * s / (2 * s₀)) (π / (2 * s₀)) s₀ := by
         simpa using ((hasDerivAt_id s₀).const_mul π).div_const (2 * s₀)
       have h3 := (h2.cos.mul_const rat)
       refine (h1.add h3).congr_deriv ?_
       rw [show π * s₀ / (2 * s₀) = π / 2 by field_simp [hs₀_pos.ne'], Real.sin_pi_div_two]; ring
     have hF_d : HasDerivWithinAt (fun s : ℝ => (S.Flp ((s : ℂ) + (t : ℂ) * I)).re)
         (S.a + (γOut r τ * S.G₀ (γOut r τ)).re) (Icc (0 : ℝ) s₀) s₀ := by
       have h1 : HasDerivAt (fun s : ℝ => exp ((s : ℂ) + (t : ℂ) * I)) (γOut r τ) s₀ := by
         have ha : HasDerivAt (fun s : ℝ => (s : ℂ) + (t : ℂ) * I) 1 s₀ :=
           (hasDerivAt_id s₀).ofReal_comp.add_const _
         simpa [hexp_s₀, mul_one] using ha.cexp
       have hFc := S.F₀_hasDerivWithin (exp ((s₀ : ℂ) + (t : ℂ) * I))
         (hexp_ann _ (hcl_sub (hseg_cl s₀ ⟨hs₀_pos.le, le_rfl⟩)))
       have hcomp := (hFc.hasFDerivWithinAt.restrictScalars ℝ).comp_hasDerivWithinAt s₀ h1.hasDerivWithinAt
         fun s hs => hexp_ann _ (hcl_sub (hseg_cl s hs))
       have hre := reCLM.hasFDerivAt.comp_hasDerivWithinAt s₀ hcomp
       have hlin : HasDerivWithinAt (fun s : ℝ => S.a * s) S.a (Icc (0 : ℝ) s₀) s₀ := by
         simpa using ((hasDerivAt_id s₀).const_mul S.a).hasDerivWithinAt
       have heq : (fun s : ℝ => (S.Flp ((s : ℂ) + (t : ℂ) * I)).re) =
           fun s : ℝ => S.a * s + (S.F₀ (exp ((s : ℂ) + (t : ℂ) * I))).re := by
         ext s; simp only [Flp, add_re, mul_re, ofReal_re, ofReal_im,
           I_re, I_im]; ring
       rw [heq]
       exact (hlin.add hre).congr_deriv (by
         rw [hexp_s₀]; simp [toSpanSingleton_apply, smul_eq_mul])
     exact hB_d.hasDerivWithinAt.sub hF_d
   have hd_nonpos : 1 / s₀ - (π / (2 * s₀)) * rat - (S.a + (γOut r τ * S.G₀ (γOut r τ)).re) ≤ 0 := by
     have hslope : Tendsto (fun s => (s - s₀)⁻¹ * (φ s - φ s₀)) (𝓝[Iio s₀] s₀)
         (𝓝 (1 / s₀ - (π / (2 * s₀)) * rat - (S.a + (γOut r τ * S.G₀ (γOut r τ)).re))) := by
       have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hφ_hdw
       have hsub : Ioo (0 : ℝ) s₀ ⊆ Icc (0 : ℝ) s₀ \ {s₀} := fun s hs => ⟨⟨hs.1.le, hs.2.le⟩, hs.2.ne⟩
       have h2 := h1.mono_left (nhdsWithin_mono s₀ hsub)
       have h3 : 𝓝[Ioo (0 : ℝ) s₀] s₀ = 𝓝[Iio s₀] s₀ := by
         rw [show Ioo (0 : ℝ) s₀ = Ioi (0 : ℝ) ∩ Iio s₀ from rfl,
           nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hs₀_pos))]
       rw [h3] at h2
       exact h2.congr fun s => by simp [slope_def_field, div_eq_inv_mul]
     have hev : ∀ᶠ s in 𝓝[Iio s₀] s₀, (s - s₀)⁻¹ * (φ s - φ s₀) ≤ 0 :=
       Eventually.mono (Ioo_mem_nhdsLT hs₀_pos) fun s hs => by
         rw [hφ_s₀, sub_zero]
         exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (by linarith [hs.2])) (hφ_nn s ⟨hs.1.le, hs.2.le⟩)
     exact le_of_tendsto hslope hev
   have hrat_le : rat ≤ 1 / π := by
     set A : ℝ := π * |t| / (2 * s₀)
     set B : ℝ := π ^ 2 / (4 * s₀)
     have hA_le : Real.cosh (π * t / (2 * s₀)) = Real.cosh A := by
       rcases le_total 0 t with ht0 | ht0
       · simp [A, abs_of_nonneg ht0]
       · simp only [A, abs_of_nonpos ht0, mul_neg, neg_div, Real.cosh_neg]
     have hcoshA : Real.cosh A ≤ Real.exp A := by
       rw [Real.cosh_eq]
       have hA0 : 0 ≤ A := by positivity
       have h1 : Real.exp (-A) ≤ Real.exp A := exp_le_exp.mpr (by linarith)
       linarith
     have hcoshB : Real.exp B / 2 ≤ chMax := by
       simp only [chMax, Real.cosh_eq]; linarith [exp_pos (-B)]
     have hdiff_ge : π ^ 2 / (12 * s₀) ≤ B - A := by
       have h1 : A ≤ π ^ 2 / (6 * s₀) := by
         simp only [A]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
         have hpi_t : π * |t| ≤ π ^ 2 / 3 := by nlinarith [pi_pos, ht_abs]
         nlinarith [hs₀_pos]
       simp only [B] at *; field_simp [hs₀_pos.ne'] at h1 ⊢; linarith
     have hexp_ge : 2 * π ≤ Real.exp (B - A) := by
       have h1 := add_one_le_exp (B - A)
       have hpi3 : (3 : ℝ) < π := pi_gt_three
       have h2 : 2 * π ≤ π ^ 2 / (12 * s₀) := by
         rw [le_div_iff₀ (by positivity : 0 < 12 * s₀)]
         nlinarith [pi_pos, hs₀]
       linarith
     rw [show rat = Real.cosh A / chMax by rw [← hA_le], div_le_div_iff₀ hchMax_pos pi_pos, one_mul]
     have h3 : Real.exp A * (2 * π) ≤ Real.exp B := by
       calc Real.exp A * (2 * π) ≤ Real.exp A * Real.exp (B - A) :=
             mul_le_mul_of_nonneg_left hexp_ge (exp_pos A).le
         _ = Real.exp B := by rw [← Real.exp_add]; ring_nf
     nlinarith
   have hmul : (π / (2 * s₀)) * rat ≤ 1 / (2 * s₀) := by
     calc (π / (2 * s₀)) * rat ≤ (π / (2 * s₀)) * (1 / π) :=
           mul_le_mul_of_nonneg_left hrat_le (by positivity)
       _ = 1 / (2 * s₀) := by field_simp [pi_ne_zero, hs₀_pos.ne']
   have halg : 1 / s₀ - 1 / (2 * s₀) = 1 / (2 * s₀) := by field_simp [hs₀_pos.ne']; ring
   linarith
 let g_re : ℝ → ℝ := fun τ => S.a + (γOut r τ * S.G₀ (γOut r τ)).re
 have hg_nn : ∀ τ : ℝ, 0 ≤ g_re τ := fun τ =>
   le_trans (one_div_nonneg.mpr (by linarith)) (S.outer_normal_pos τ)
 have hg_cont : Continuous g_re := by
   have hγ_mem : ∀ s, γOut r s ∈ Ann r := fun s => by
     rw [mem_Ann_iff hr]; refine ⟨γOut_ne_zero (by linarith) s, ?_, by rw [norm_γOut (by linarith)]⟩
     rw [norm_γOut (by linarith)]; exact le_trans (radBound_bounds (γOut_ne_zero (by linarith) s)).2 hr.le
   exact continuous_const.add (continuous_re.comp ((contDiff_γOut r).continuous.mul
     (S.G₀_cont.comp_continuous (contDiff_γOut r).continuous hγ_mem)))
 have hg_per : Periodic g_re 1 := fun τ => by simp [g_re, γOut_periodic r τ]
 have hint_a : (∫ τ in (-(1 / 2) : ℝ)..(1 / 2), g_re τ) = S.a := by
   have hper_eq := hg_per.intervalIntegral_add_eq (t := -(1 / 2)) (s := 0)
   have h01 : (∫ τ in (0 : ℝ)..1, g_re τ) = S.a := by
     have hθ := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
       (fun τ _ => S.hasDerivAt_θOut τ) ((continuous_const.mul hg_cont).intervalIntegrable 0 1)
     have hstep : S.θOut 1 = S.θOut 0 + 2 * π := by simpa using S.θOut_add_one 0
     rw [hstep, add_sub_cancel_left, intervalIntegral.integral_const_mul] at hθ
     have h2piL : 2 * π * S.L ≠ 0 := by have := S.L_pos; positivity
     have h1 : (∫ τ in (0 : ℝ)..1, g_re τ) = 1 / S.L := by
       apply mul_left_cancel₀ h2piL; rw [hθ]; field_simp [S.L_pos.ne']
     rw [h1]; unfold L; field_simp [S.a_pos.ne']
   have hshift : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by norm_num
   rw [hshift, zero_add] at hper_eq
   exact hper_eq.trans h01
 have h1 : (∫ τ in (-(1 / 6) : ℝ)..(1 / 6), g_re τ) ≤ ∫ τ in (-(1 / 2) : ℝ)..(1 / 2), g_re τ := by
   have ha := integral_add_adjacent_intervals (μ := volume)
     (hg_cont.intervalIntegrable (-(1 / 2)) (-(1 / 6))) (hg_cont.intervalIntegrable (-(1 / 6)) (1 / 6))
   have hb := integral_add_adjacent_intervals (μ := volume)
     (hg_cont.intervalIntegrable (-(1 / 2)) (1 / 6)) (hg_cont.intervalIntegrable (1 / 6) (1 / 2))
   have hleft : 0 ≤ ∫ τ in (-(1 / 2) : ℝ)..(-(1 / 6)), g_re τ :=
     intervalIntegral.integral_nonneg (by norm_num) fun τ _ => hg_nn τ
   have hright : 0 ≤ ∫ τ in (1 / 6 : ℝ)..(1 / 2), g_re τ :=
     intervalIntegral.integral_nonneg (by norm_num) fun τ _ => hg_nn τ
   linarith
 have h2 : 1 / (6 * s₀) ≤ ∫ τ in (-(1 / 6) : ℝ)..(1 / 6), g_re τ := by
   have hle := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-(1 / 6) : ℝ) ≤ 1 / 6)
     intervalIntegrable_const (hg_cont.intervalIntegrable _ _) fun τ hτ => hnorm_ge τ hτ
   rw [intervalIntegral.integral_const] at hle
   have hsimp : ((1 / 6 : ℝ) - -(1 / 6)) • (1 / (2 * s₀)) = 1 / (6 * s₀) := by
     simp only [smul_eq_mul]; field_simp [hs₀_pos.ne']; ring
   linarith
 have ha_ge : 1 / (6 * s₀) ≤ S.a := by linarith
 unfold L; rw [one_div_le S.a_pos (by positivity)]
 exact ha_ge
lemma outer_normal_le_inv_log_r {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (τ : ℝ) :
   S.a + (γOut r τ * S.G₀ (γOut r τ)).re ≤ 1 / Real.log r := by
 set s₀ : ℝ := Real.log r
 have hs₀_pos : 0 < s₀ := log_pos hr
 let U : Set ℂ := ball 0 r \ closedBall 0 1
 have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
 have hU_bdd : IsBounded U := isBounded_ball.subset sdiff_subset
 have hclU_sub : closure U ⊆ closedBall 0 r \ ball 0 1 :=
   closure_minimal (fun w hw => ⟨ball_subset_closedBall hw.1, fun hb => hw.2 (ball_subset_closedBall hb)⟩)
     (isClosed_closedBall.sdiff isOpen_ball)
 have hU_ne0 : ∀ w ∈ closure U, w ≠ 0 := fun w hw h0 => by
   have := (hclU_sub hw).2; rw [h0] at this; exact this (mem_ball_self zero_lt_one)
 have hcl_ann : closure U ⊆ Ann r := fun w hw => by
   have h1 := hclU_sub hw
   have hw_le : ‖w‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using h1.1
   have hw_ge : 1 ≤ ‖w‖ := by simpa [mem_ball, dist_zero_right, not_lt] using h1.2
   rw [mem_Ann_iff hr]; exact ⟨hU_ne0 w hw, le_trans (radBound_bounds (hU_ne0 w hw)).2 hw_ge, hw_le⟩
 have hU_int : U ⊆ interior (Ann r) := fun w hw => by
   have hw_lt : ‖w‖ < r := by simpa [mem_ball, dist_zero_right] using hw.1
   have hw_gt : 1 < ‖w‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hw.2
   have hne : w ≠ 0 := norm_pos_iff.mp (by linarith)
   rw [interior_Ann hr]; exact ⟨hw.1, ⟨hne, lt_of_le_of_lt (radBound_bounds hne).2 hw_gt⟩⟩
 have hF_dc : DiffContOnCl ℂ S.F₀ U :=
   ⟨fun w hw => (S.F₀_hasDeriv w (hU_int hw)).differentiableAt.differentiableWithinAt,
    S.F₀_smooth.continuousOn.mono hcl_ann⟩
 have hge_log : ∀ w ∈ closure U, Real.log ‖w‖ / s₀ ≤ S.u w := by
   have h := log_re_ge_of_forall_mem_frontier_ge (a := S.a - 1 / s₀) (M := 0) hU_open hU_bdd hU_ne0 hF_dc fun w hw => by
     have h1 := hclU_sub hw.1
     have hw_le : ‖w‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using h1.1
     have hw_ge : 1 ≤ ‖w‖ := by simpa [mem_ball, dist_zero_right, not_lt] using h1.2
     have hnotU : w ∉ U := by have hw2 := hw.2; rwa [hU_open.interior_eq] at hw2
     have halg : (S.a - 1 / s₀) * Real.log ‖w‖ + (S.F₀ w).re = S.u w - Real.log ‖w‖ / s₀ := by
       unfold u; ring
     rw [halg]
     rcases eq_or_lt_of_le hw_ge with hge1 | hgt1
     · rw [← hge1, Real.log_one, zero_div, sub_zero]; exact (S.u_bounds (hcl_ann hw.1)).1
     · have heqr : ‖w‖ = r := by
         rcases eq_or_lt_of_le hw_le with h | h
         · exact h
         · exfalso; exact hnotU ⟨by simpa [mem_ball, dist_zero_right] using h,
             by simpa [mem_closedBall, dist_zero_right, not_le] using hgt1⟩
       set t : ℝ := arg w / (2 * π)
       have hweq : γOut r t = w := by
         unfold γOut; rw [← heqr]
         have harg : 2 * π * I * (t : ℂ) = (arg w : ℂ) * I := by
           simp only [t]; push_cast; field_simp [pi_ne_zero]
         rw [harg]; exact norm_mul_exp_arg_mul_I w
       rw [← hweq, u, norm_γOut (by linarith), S.u_γOut t, show Real.log r / s₀ = 1 from div_self hs₀_pos.ne', sub_self]
   intro w hw; have h1 := h w hw; rw [sub_mul, one_div_mul_eq_div] at h1; unfold u; linarith
 let e : ℂ := exp (2 * π * I * (τ : ℂ))
 have he_norm : ‖e‖ = 1 := by
   simp only [e]
   rw [show 2 * π * I * (τ : ℂ) = ((2 * π * τ : ℝ) : ℂ) * I by push_cast; ring]
   exact norm_exp_ofReal_mul_I _
 have hseg_clU : ∀ ρ ∈ Icc (1 : ℝ) r, (ρ : ℂ) * e ∈ closure U := fun ρ hρ => by
   rw [Metric.mem_closure_iff]; intro ε hε
   set ρ' : ℝ := if ρ < (1 + r) / 2 then ρ + min ((r - 1) / 4) (ε / 2) else ρ - min ((r - 1) / 4) (ε / 2)
   have hδp : 0 < min ((r - 1) / 4) (ε / 2) := lt_min (by linarith) (half_pos hε)
   have hρ'_in : ρ' ∈ Ioo (1 : ℝ) r := by
     simp only [ρ']; split_ifs <;> exact ⟨by linarith [hρ.1, min_le_left ((r - 1) / 4) (ε / 2)],
       by linarith [hρ.2, min_le_left ((r - 1) / 4) (ε / 2)]⟩
   refine ⟨(ρ' : ℂ) * e, ?_, ?_⟩
   · have hnorm : ‖(ρ' : ℂ) * e‖ = ρ' := by
       rw [norm_mul, norm_real, norm_of_nonneg (by linarith [hρ'_in.1]), he_norm, mul_one]
     exact ⟨by rw [mem_ball, dist_zero_right, hnorm]; exact hρ'_in.2,
       by rw [mem_closedBall, dist_zero_right, hnorm, not_le]; exact hρ'_in.1⟩
   · rw [dist_eq_norm, show (ρ : ℂ) * e - (ρ' : ℂ) * e = ((ρ - ρ' : ℝ) : ℂ) * e by push_cast; ring,
       norm_mul, norm_real, norm_eq_abs, he_norm, mul_one]
     simp only [ρ']; split_ifs <;> simp only [sub_add_cancel_left, sub_sub_cancel, abs_neg,
       abs_of_pos hδp] <;> linarith [min_le_right ((r - 1) / 4) (ε / 2)]
 let φ : ℝ → ℝ := fun ρ => S.u ((ρ : ℂ) * e) - Real.log ρ / s₀
 have hφ_nn : ∀ ρ ∈ Icc (1 : ℝ) r, 0 ≤ φ ρ := fun ρ hρ => by
   have hnorm : ‖(ρ : ℂ) * e‖ = ρ := by
     rw [norm_mul, norm_real, norm_of_nonneg (by linarith [hρ.1]), he_norm, mul_one]
   have h := hge_log ((ρ : ℂ) * e) (hseg_clU ρ hρ)
   rw [hnorm] at h; simp only [φ]; linarith
 have hφ_r : φ r = 0 := by
   have h1 : (r : ℂ) * e = γOut r τ := rfl
   have hnorm : ‖γOut r τ‖ = r := norm_γOut (by linarith) τ
   simp only [φ, h1, u, hnorm, S.u_γOut τ, show Real.log r / s₀ = 1 from div_self hs₀_pos.ne', sub_self]
 have hφ_hdw : HasDerivWithinAt φ ((S.a - 1 / s₀) / r + (S.G₀ (γOut r τ) * e).re) (Icc (1 : ℝ) r) r := by
   have hlog : HasDerivWithinAt Real.log (1 / r) (Icc (1 : ℝ) r) r := by
     simpa [one_div] using (Real.hasDerivAt_log (by linarith : r ≠ 0)).hasDerivWithinAt
   have hF_comp : HasDerivWithinAt (fun ρ : ℝ => (S.F₀ ((ρ : ℂ) * e)).re) (S.G₀ (γOut r τ) * e).re (Icc (1 : ℝ) r) r := by
     have hlin : HasDerivWithinAt (fun ρ : ℝ => (ρ : ℂ) * e) e (Icc (1 : ℝ) r) r := by
       simpa [one_mul] using ((hasDerivAt_id r).ofReal_comp.mul_const e).hasDerivWithinAt
     have hFc := S.F₀_hasDerivWithin (γOut r τ) (hcl_ann (hseg_clU r ⟨hr.le, le_rfl⟩))
     have hcomp := (hFc.hasFDerivWithinAt.restrictScalars ℝ).comp_hasDerivWithinAt r hlin fun ρ hρ => hcl_ann (hseg_clU ρ hρ)
     exact (reCLM.hasFDerivAt.comp_hasDerivWithinAt r hcomp).congr_deriv (by
       simp [toSpanSingleton_apply, smul_eq_mul, mul_comm])
   have heq : φ =ᶠ[𝓝[Icc (1 : ℝ) r] r] fun ρ => S.a * Real.log ρ + (S.F₀ ((ρ : ℂ) * e)).re - Real.log ρ / s₀ :=
     eventually_nhdsWithin_of_forall fun ρ hρ => by
       have hnorm : ‖(ρ : ℂ) * e‖ = ρ := by
         rw [norm_mul, norm_real, norm_of_nonneg (by linarith [hρ.1]), he_norm, mul_one]
       simp only [φ, u, hnorm]
   have h1 := ((hlog.const_mul S.a).add hF_comp).sub (hlog.div_const s₀)
   refine (h1.congr_of_eventuallyEq heq (by
     have hnorm : ‖(r : ℂ) * e‖ = r := by
       rw [norm_mul, norm_real, norm_of_nonneg (by linarith), he_norm, mul_one]
     change S.a * Real.log ‖(r : ℂ) * e‖ + (S.F₀ ((r : ℂ) * e)).re - Real.log r / s₀ = _
     rw [hnorm]; rfl)).congr_deriv ?_
   field_simp [show r ≠ 0 by linarith, hs₀_pos.ne']; ring
 have hd_nonpos : (S.a - 1 / s₀) / r + (S.G₀ (γOut r τ) * e).re ≤ 0 := by
   have hslope : Tendsto (fun ρ => (ρ - r)⁻¹ * (φ ρ - φ r)) (𝓝[Iio r] r)
       (𝓝 ((S.a - 1 / s₀) / r + (S.G₀ (γOut r τ) * e).re)) := by
     have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hφ_hdw
     have hsub : Ioo (1 : ℝ) r ⊆ Icc (1 : ℝ) r \ {r} := fun ρ hρ => ⟨⟨hρ.1.le, hρ.2.le⟩, hρ.2.ne⟩
     have h2 := h1.mono_left (nhdsWithin_mono r hsub)
     have h3 : 𝓝[Ioo (1 : ℝ) r] r = 𝓝[Iio r] r := by
       rw [show Ioo (1 : ℝ) r = Ioi (1 : ℝ) ∩ Iio r from rfl,
         nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr))]
     rw [h3] at h2
     exact h2.congr fun ρ => by simp [slope_def_field, div_eq_inv_mul]
   have hev : ∀ᶠ ρ in 𝓝[Iio r] r, (ρ - r)⁻¹ * (φ ρ - φ r) ≤ 0 :=
     Eventually.mono (Ioo_mem_nhdsLT hr) fun ρ hρ => by
       rw [hφ_r, sub_zero]
       exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (by linarith [hρ.2])) (hφ_nn ρ ⟨hρ.1.le, hρ.2.le⟩)
   exact le_of_tendsto hslope hev
 have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r by linarith) hd_nonpos
 have hre_mul : r * (S.G₀ (γOut r τ) * e).re = (γOut r τ * S.G₀ (γOut r τ)).re := by
   have h1 : γOut r τ * S.G₀ (γOut r τ) = (r : ℂ) * (S.G₀ (γOut r τ) * e) := by unfold γOut; ring
   rw [h1]; simp
 have hsimp : r * ((S.a - 1 / s₀) / r + (S.G₀ (γOut r τ) * e).re) =
     S.a - 1 / s₀ + (γOut r τ * S.G₀ (γOut r τ)).re := by
   rw [mul_add, mul_div_cancel₀ _ (by linarith : r ≠ 0), hre_mul]
 linarith
lemma exp_mem_Ann_near_pi {r : ℝ} (hr : 1 < r) (hs₀ : Real.log r ≤ 1 / 10000000)
   {ζ : ℂ} (hre1 : -5 * Real.log r ≤ ζ.re) (hre2 : ζ.re ≤ Real.log r)
   (him1 : π - 5 * Real.sqrt (Real.log r / 50) / 4 ≤ ζ.im)
   (him2 : ζ.im ≤ π - 3 * Real.sqrt (Real.log r / 50) / 4) :
   exp ζ ∈ Ann r ∧ (ζ.re < Real.log r → exp ζ ∈ interior (Ann r)) := by
 set s₀ : ℝ := Real.log r
 have hs₀_pos : 0 < s₀ := log_pos hr
 set δ : ℝ := Real.sqrt (s₀ / 50)
 have hδ_pos : 0 < δ := sqrt_pos.mpr (by positivity)
 have hδ_sq : δ ^ 2 = s₀ / 50 := sq_sqrt (by positivity)
 have hδ_lt : δ < 1 / 2000 := by
   have h1 : δ ^ 2 < (1 / 2000 : ℝ) ^ 2 := by rw [hδ_sq]; linarith
   nlinarith [hδ_pos]
 have hpi_sub : |π - ζ.im| ≤ 1 / 200 := by
   rw [abs_of_pos (by linarith)]; linarith
 have hne : exp ζ ≠ 0 := exp_ne_zero ζ
 have hcos : Real.cos (arg (exp ζ)) = Real.cos ζ.im := by
   rw [cos_arg hne, exp_re, norm_exp, mul_div_cancel_left₀ _ (exp_pos _).ne']
 have hrb_eq : radBound (exp ζ) = Real.exp (g ζ.im) := by
   rw [radBound_eq_rIn_arg hne]; simp only [rIn, g, hcos]
 have hg_lt : g ζ.im < -5 * s₀ := by
   have h1 := g_le_neg_sq_near_pi hpi_sub
   rw [show π - (π - ζ.im) = ζ.im by ring] at h1
   have h2 : 3 * δ / 4 ≤ π - ζ.im := by linarith
   have h3 : (3 * δ / 4) ^ 2 ≤ (π - ζ.im) ^ 2 := by nlinarith
   have h4 : 500 * (3 * δ / 4) ^ 2 = (45 / 8) * s₀ := by
     have : (3 * δ / 4) ^ 2 = (9 / 16) * δ ^ 2 := by ring
     rw [this, hδ_sq]; ring
   linarith
 have hrb_lt : radBound (exp ζ) < ‖exp ζ‖ := by
   rw [hrb_eq, norm_exp]; exact exp_lt_exp.mpr (lt_of_lt_of_le hg_lt hre1)
 have hnorm_le : ‖exp ζ‖ ≤ r := by
   rw [norm_exp, ← Real.exp_log (by linarith : 0 < r)]; exact exp_le_exp.mpr hre2
 exact ⟨(mem_Ann_iff hr _).mpr ⟨hne, hrb_lt.le, hnorm_le⟩, fun hlt => by
   rw [interior_Ann hr]
   have hball : exp ζ ∈ ball (0 : ℂ) r := by
     rw [mem_ball, dist_zero_right, norm_exp, ← Real.exp_log (by linarith : 0 < r)]
     exact exp_lt_exp.mpr hlt
   exact ⟨hball, ⟨hne, hrb_lt⟩⟩⟩
lemma hasDerivWithinAt_schwarz {F : ℂ → ℂ} {s : Set ℂ} {s₀ : ℝ} {ζ₀ F' : ℂ}
   (hF : HasDerivWithinAt F F' s (2 * (s₀ : ℂ) - starRingEnd ℂ ζ₀))
   {t : Set ℂ} (ht : ∀ ζ ∈ t, 2 * (s₀ : ℂ) - starRingEnd ℂ ζ ∈ s) :
   HasDerivWithinAt (fun ζ => (1 : ℂ) - starRingEnd ℂ (F (2 * (s₀ : ℂ) - starRingEnd ℂ ζ)))
     (starRingEnd ℂ F') t ζ₀ := by
 rw [hasDerivWithinAt_iff_tendsto] at hF ⊢
 let ρ : ℂ → ℂ := fun ζ => 2 * (s₀ : ℂ) - starRingEnd ℂ ζ
 have hρ_tend : Tendsto ρ (𝓝[t] ζ₀) (𝓝[s] (ρ ζ₀)) :=
   tendsto_nhdsWithin_iff.mpr ⟨((continuous_const.sub Complex.continuous_conj).continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
     eventually_nhdsWithin_of_forall ht⟩
 refine (hF.comp hρ_tend).congr fun ζ => ?_
 dsimp only [comp_def, ρ]
 have h1 : ‖(2 * (s₀ : ℂ) - starRingEnd ℂ ζ) - (2 * (s₀ : ℂ) - starRingEnd ℂ ζ₀)‖ = ‖ζ - ζ₀‖ := by
   rw [show (2 * (s₀ : ℂ) - starRingEnd ℂ ζ) - (2 * (s₀ : ℂ) - starRingEnd ℂ ζ₀) = -starRingEnd ℂ (ζ - ζ₀) by
     rw [map_sub]; ring, norm_neg, norm_conj]
 have h2 : ‖((1 : ℂ) - starRingEnd ℂ (F (2 * (s₀ : ℂ) - starRingEnd ℂ ζ))) -
     ((1 : ℂ) - starRingEnd ℂ (F (2 * (s₀ : ℂ) - starRingEnd ℂ ζ₀))) - (ζ - ζ₀) • starRingEnd ℂ F'‖ =
     ‖F (2 * (s₀ : ℂ) - starRingEnd ℂ ζ) - F (2 * (s₀ : ℂ) - starRingEnd ℂ ζ₀) -
       ((2 * (s₀ : ℂ) - starRingEnd ℂ ζ) - (2 * (s₀ : ℂ) - starRingEnd ℂ ζ₀)) • F'‖ := by
   have heq : ((1 : ℂ) - starRingEnd ℂ (F (2 * (s₀ : ℂ) - starRingEnd ℂ ζ))) -
       ((1 : ℂ) - starRingEnd ℂ (F (2 * (s₀ : ℂ) - starRingEnd ℂ ζ₀))) - (ζ - ζ₀) • starRingEnd ℂ F' =
       -starRingEnd ℂ (F (2 * (s₀ : ℂ) - starRingEnd ℂ ζ) - F (2 * (s₀ : ℂ) - starRingEnd ℂ ζ₀) -
         ((2 * (s₀ : ℂ) - starRingEnd ℂ ζ) - (2 * (s₀ : ℂ) - starRingEnd ℂ ζ₀)) • F') := by
     simp only [smul_eq_mul, map_sub, map_mul, map_ofNat, conj_ofReal, Complex.conj_conj]; ring
   rw [heq, norm_neg, norm_conj]
 rw [h1, h2]
lemma Flp_im_diff_le_one {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (hs₀ : Real.log r ≤ 1 / 10000000) :
   |(S.Flp ((Real.log r : ℂ) + ((π - Real.sqrt (Real.log r / 50) : ℝ) : ℂ) * I)).im -
    (S.Flp (((π - Real.sqrt (Real.log r / 50) : ℝ) : ℂ) * I)).im| ≤ 1 := by
 set s₀ : ℝ := Real.log r
 have hs₀_pos : 0 < s₀ := log_pos hr
 set δ : ℝ := Real.sqrt (s₀ / 50)
 have hδ_pos : 0 < δ := sqrt_pos.mpr (by positivity)
 have hδ_sq : δ ^ 2 = s₀ / 50 := sq_sqrt (by positivity)
 have h4s_lt : 4 * s₀ < δ / 4 := by
   have h1 : (16 * s₀) ^ 2 < δ ^ 2 := by rw [hδ_sq]; nlinarith
   nlinarith
 let G : ℂ → ℂ := fun ζ =>
   if ζ.re ≤ s₀ then S.Flp ζ - 1 else 1 - starRingEnd ℂ (S.Flp (2 * (s₀ : ℂ) - starRingEnd ℂ ζ))
 let Box : Set ℂ := {ζ : ℂ | -5 * s₀ ≤ ζ.re ∧ ζ.re ≤ s₀ ∧ π - 5 * δ / 4 ≤ ζ.im ∧ ζ.im ≤ π - 3 * δ / 4}
 let BoxRefl : Set ℂ := {ζ : ℂ | -5 * s₀ ≤ ζ.re ∧ ζ.re ≤ 7 * s₀ ∧ π - 5 * δ / 4 ≤ ζ.im ∧ ζ.im ≤ π - 3 * δ / 4}
 have hFlp_hdw : ∀ ζ ∈ Box, HasDerivWithinAt S.Flp ((S.a : ℂ) + exp ζ * S.G₀ (exp ζ)) Box ζ := fun ζ hζ => by
   have hAnn : ∀ w ∈ Box, exp w ∈ Ann r := fun w hw =>
     (exp_mem_Ann_near_pi hr hs₀ hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).1
   have hFc := S.F₀_hasDerivWithin (exp ζ) (hAnn ζ hζ)
   have hcomp := hFc.comp ζ (hasDerivAt_exp ζ).hasDerivWithinAt hAnn
   have hlin : HasDerivWithinAt (fun w : ℂ => (S.a : ℂ) * w) (S.a : ℂ) Box ζ := by
     simpa using (hasDerivWithinAt_id ζ Box).const_mul (S.a : ℂ)
   exact (hlin.add hcomp).congr_deriv (by ring)
 have hG_match : ∀ ζ ∈ Box, ζ.re = s₀ →
     S.Flp ζ - 1 = 1 - starRingEnd ℂ (S.Flp (2 * (s₀ : ℂ) - starRingEnd ℂ ζ)) := fun ζ _ hre => by
   have hself : 2 * (s₀ : ℂ) - starRingEnd ℂ ζ = ζ := by
     apply Complex.ext; · simp [hre]; linarith
     · simp
   rw [hself]
   have hre1 : (S.Flp ζ).re = 1 := by
     rw [S.Flp_re]
     have hnorm : ‖exp ζ‖ = r := by rw [norm_exp, hre, Real.exp_log (by linarith)]
     set t : ℝ := arg (exp ζ) / (2 * π)
     have heq : γOut r t = exp ζ := by
       unfold γOut; rw [← hnorm]
       have harg : 2 * π * I * (t : ℂ) = (arg (exp ζ) : ℂ) * I := by
         simp only [t]; push_cast; field_simp [pi_ne_zero]
       rw [harg]; exact norm_mul_exp_arg_mul_I _
     rw [← heq, u, norm_γOut (by linarith), S.u_γOut t]
   apply Complex.ext
   · simp [hre1]
   · simp
 have hG_deriv : ∀ ζ ∈ BoxRefl, (-5 * s₀ < ζ.re ∧ ζ.re < 7 * s₀ ∧ π - 5 * δ / 4 < ζ.im ∧ ζ.im < π - 3 * δ / 4) →
     DifferentiableAt ℂ G ζ := by
   intro ζ hζ hopen
   rcases lt_trichotomy ζ.re s₀ with hlt | heq | hgt
   · have hmem : {w : ℂ | -5 * s₀ < w.re ∧ w.re < s₀ ∧ π - 5 * δ / 4 < w.im ∧ w.im < π - 3 * δ / 4} ∈ 𝓝 ζ :=
       ((isOpen_lt continuous_const continuous_re).inter
         ((isOpen_lt continuous_re continuous_const).inter
           ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))).mem_nhds
         ⟨hopen.1, hlt, hopen.2.2.1, hopen.2.2.2⟩
     have hev : G =ᶠ[𝓝 ζ] fun w => S.Flp w - 1 :=
       Eventually.mono hmem fun w hw => if_pos hw.2.1.le
     have hhd : HasDerivAt (fun w => S.Flp w - 1) ((S.a : ℂ) + exp ζ * S.G₀ (exp ζ)) ζ :=
       (((hFlp_hdw ζ ⟨hopen.1.le, hlt.le, hopen.2.2.1.le, hopen.2.2.2.le⟩).hasDerivAt
         (mem_of_superset hmem fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩)).sub_const 1)
     exact (hhd.congr_of_eventuallyEq hev).differentiableAt
   ·
     set F' : ℂ := (S.a : ℂ) + exp ζ * S.G₀ (exp ζ)
     have hF'_im : F'.im = 0 := by
       have hline_mem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ζ + (t : ℂ) * I ∈ Box := by
         have hmem : Ioo (π - 5 * δ / 4 - ζ.im) (π - 3 * δ / 4 - ζ.im) ∈ 𝓝 (0 : ℝ) :=
           isOpen_Ioo.mem_nhds ⟨by linarith [hopen.2.2.1], by linarith [hopen.2.2.2]⟩
         refine Eventually.mono hmem fun t ht => ?_
         simp only [Box, mem_ofPred_eq, add_re, mul_re, ofReal_re,
           I_re, mul_zero, ofReal_im, I_im, sub_zero, add_zero,
           add_im, mul_im, mul_one]
         exact ⟨by linarith [heq], by linarith [heq], by linarith [ht.1], by linarith [ht.2]⟩
       have hhd_line : HasDerivAt (fun t : ℝ => (S.Flp (ζ + (t : ℂ) * I)).re) (-F'.im) 0 := by
         have h1 : HasDerivWithinAt S.Flp F' Box (ζ + ((0 : ℝ) : ℂ) * I) := by
           simpa only [ofReal_zero, zero_mul, add_zero] using
             hFlp_hdw ζ ⟨by linarith [heq], heq.le, hopen.2.2.1.le, hopen.2.2.2.le⟩
         have hlin : HasDerivAt (fun t : ℝ => ζ + (t : ℂ) * I) I 0 := by
           simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add ζ
         have hc := (h1.hasFDerivWithinAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hlin hline_mem
         refine (reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc).congr_deriv ?_
         simp [toSpanSingleton_apply, smul_eq_mul, mul_re]
       have hconst1 : (fun t : ℝ => (S.Flp (ζ + (t : ℂ) * I)).re) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) :=
         hline_mem.mono fun t _ => by
           dsimp only
           rw [S.Flp_re]
           have hre_t : (ζ + (t : ℂ) * I).re = s₀ := by simp [heq]
           have hnorm : ‖exp (ζ + (t : ℂ) * I)‖ = r := by
             rw [norm_exp, hre_t, Real.exp_log (by linarith)]
           set τ : ℝ := arg (exp (ζ + (t : ℂ) * I)) / (2 * π)
           have hγ : γOut r τ = exp (ζ + (t : ℂ) * I) := by
             unfold γOut; rw [← hnorm]
             have harg : 2 * π * I * (τ : ℂ) = (arg (exp (ζ + (t : ℂ) * I)) : ℂ) * I := by
               simp only [τ]; push_cast; field_simp [pi_ne_zero]
             rw [harg]; exact norm_mul_exp_arg_mul_I _
           rw [← hγ, u, norm_γOut (by linarith), S.u_γOut τ]
       have h0 := hhd_line.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hconst1)
       linarith
     have hF'_conj : starRingEnd ℂ F' = F' := Complex.ext rfl (by simp [hF'_im])
     let U₀ : Set ℂ := {w : ℂ | -5 * s₀ < w.re ∧ w.re < 7 * s₀ ∧ π - 5 * δ / 4 < w.im ∧ w.im < π - 3 * δ / 4}
     have hU₀_mem : U₀ ∈ 𝓝 ζ :=
       ((isOpen_lt continuous_const continuous_re).inter
         ((isOpen_lt continuous_re continuous_const).inter
           ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))).mem_nhds hopen
     have hL : HasDerivWithinAt G F' (U₀ ∩ {w : ℂ | w.re ≤ s₀}) ζ := by
       have h1 := ((hFlp_hdw ζ ⟨by linarith [heq], heq.le, hopen.2.2.1.le, hopen.2.2.2.le⟩).sub_const 1).mono
         (show U₀ ∩ {w : ℂ | w.re ≤ s₀} ⊆ Box from fun w ⟨hwU, hwre⟩ => ⟨hwU.1.le, hwre, hwU.2.2.1.le, hwU.2.2.2.le⟩)
       exact h1.congr (fun w ⟨_, hwre⟩ => if_pos hwre) (if_pos heq.le)
     have hR : HasDerivWithinAt G F' (U₀ ∩ {w : ℂ | s₀ ≤ w.re}) ζ := by
       have hself : 2 * (s₀ : ℂ) - starRingEnd ℂ ζ = ζ := by
         apply Complex.ext; · simp [heq]; linarith
         · simp
       have hF'1 : HasDerivWithinAt S.Flp F' Box (2 * (s₀ : ℂ) - starRingEnd ℂ ζ) := by
         rw [hself]; exact hFlp_hdw ζ ⟨by linarith [heq], heq.le, hopen.2.2.1.le, hopen.2.2.2.le⟩
       have hsch := hasDerivWithinAt_schwarz hF'1 (t := U₀ ∩ {w : ℂ | s₀ ≤ w.re}) fun w ⟨hwU, hwre⟩ => by
         have hwre' : s₀ ≤ w.re := hwre
         simp only [Box, mem_ofPred_eq, sub_re, mul_re, re_ofNat, ofReal_re,
           im_ofNat, ofReal_im, conj_re, sub_im, mul_im, conj_im,
           mul_zero, zero_mul, sub_zero, add_zero]
         exact ⟨by linarith [hwU.2.1], by linarith, by linarith [hwU.2.2.1], by linarith [hwU.2.2.2]⟩
       rw [hF'_conj] at hsch
       refine hsch.congr (fun w ⟨hwU, hwre⟩ => ?_) ?_
       · have hwre' : s₀ ≤ w.re := hwre
         rcases eq_or_lt_of_le hwre' with hw_eq | hw_lt
         · simp only [G, if_pos hw_eq.ge]
           exact hG_match w ⟨hwU.1.le, hw_eq.ge, hwU.2.2.1.le, hwU.2.2.2.le⟩ hw_eq.symm
         · exact if_neg (not_le.mpr hw_lt)
       · simp only [G, if_pos heq.le]
         exact hG_match ζ ⟨by linarith [heq], heq.le, hopen.2.2.1.le, hopen.2.2.2.le⟩ heq
     have hunion := hL.union hR
     have hcov : U₀ ⊆ (U₀ ∩ {w : ℂ | w.re ≤ s₀}) ∪ (U₀ ∩ {w : ℂ | s₀ ≤ w.re}) := fun w hw => by
       rcases le_total w.re s₀ with h | h
       · exact Or.inl ⟨hw, h⟩
       · exact Or.inr ⟨hw, h⟩
     exact (hunion.hasDerivAt (mem_of_superset hU₀_mem hcov)).differentiableAt
   ·
     have hmem : {w : ℂ | s₀ < w.re ∧ w.re < 7 * s₀ ∧ π - 5 * δ / 4 < w.im ∧ w.im < π - 3 * δ / 4} ∈ 𝓝 ζ :=
       ((isOpen_lt continuous_const continuous_re).inter
         ((isOpen_lt continuous_re continuous_const).inter
           ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))).mem_nhds
         ⟨hgt, hopen.2.1, hopen.2.2.1, hopen.2.2.2⟩
     have hζ_r : 2 * (s₀ : ℂ) - starRingEnd ℂ ζ ∈ Box := by
       simp only [Box, mem_ofPred_eq, sub_re, mul_re, re_ofNat, ofReal_re,
         im_ofNat, ofReal_im, conj_re, sub_im, mul_im, conj_im]
       exact ⟨by linarith [hopen.2.1], by linarith, by linarith [hopen.2.2.1], by linarith [hopen.2.2.2]⟩
     have hsch := hasDerivWithinAt_schwarz (hFlp_hdw _ hζ_r)
       (t := {w : ℂ | s₀ < w.re ∧ w.re < 7 * s₀ ∧ π - 5 * δ / 4 < w.im ∧ w.im < π - 3 * δ / 4})
       fun w hw => by
         simp only [Box, mem_ofPred_eq, sub_re, mul_re, re_ofNat, ofReal_re,
           im_ofNat, ofReal_im, conj_re, sub_im, mul_im, conj_im]
         exact ⟨by linarith [hw.2.1], by linarith [hw.1], by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩
     have hhd := hsch.hasDerivAt hmem
     have hev : G =ᶠ[𝓝 ζ] fun w => 1 - starRingEnd ℂ (S.Flp (2 * (s₀ : ℂ) - starRingEnd ℂ w)) :=
       Eventually.mono hmem fun w hw => if_neg (not_le.mpr hw.1)
     exact (hhd.congr_of_eventuallyEq hev).differentiableAt
 have hderiv_bd : ∀ s ∈ Icc (0 : ℝ) s₀, ‖deriv G ((s : ℂ) + ((π - δ : ℝ) : ℂ) * I)‖ ≤ 1 / (2 * s₀) := by
   intro s hs
   set c : ℂ := (s : ℂ) + ((π - δ : ℝ) : ℂ) * I
   have hball_open : ∀ w ∈ closedBall c (4 * s₀),
       w ∈ BoxRefl ∧ (-5 * s₀ < w.re ∧ w.re < 7 * s₀ ∧ π - 5 * δ / 4 < w.im ∧ w.im < π - 3 * δ / 4) := fun w hw => by
     have hd : ‖w - c‖ ≤ 4 * s₀ := by simpa [mem_closedBall, dist_eq_norm] using hw
     have hre := abs_le.mp (le_trans (abs_re_le_norm (w - c)) hd)
     have him := abs_le.mp (le_trans (abs_im_le_norm (w - c)) hd)
     simp only [c, sub_re, add_re, ofReal_re, mul_re, I_re,
       mul_zero, ofReal_im, I_im, sub_zero, add_zero,
       sub_im, add_im, mul_im, mul_one] at hre him
     exact ⟨⟨by linarith [hs.1, hre.1], by linarith [hs.2, hre.2], by linarith [h4s_lt, him.1], by linarith [h4s_lt, him.2]⟩,
       ⟨by linarith [hs.1, hre.1], by linarith [hs.2, hre.2], by linarith [h4s_lt, him.1], by linarith [h4s_lt, him.2]⟩⟩
   have hG_dc : DiffContOnCl ℂ G (ball c (4 * s₀)) :=
     ⟨fun w hw => (hG_deriv w (hball_open w (ball_subset_closedBall hw)).1
       (hball_open w (ball_subset_closedBall hw)).2).differentiableWithinAt,
      fun w hw => by
        rw [closure_ball c (by positivity)] at hw
        exact (hG_deriv w (hball_open w hw).1 (hball_open w hw).2).continuousAt.continuousWithinAt⟩
   have hG_re_le : ∀ w ∈ sphere c (4 * s₀), |(G w).re| ≤ 1 := fun w hw => by
     have hwb := (hball_open w (sphere_subset_closedBall hw)).1
     simp only [G]
     split_ifs with hle
     · have hu := S.u_bounds (exp_mem_Ann_near_pi hr hs₀ hwb.1 hle hwb.2.2.1 hwb.2.2.2).1
       rw [sub_re, one_re, S.Flp_re]; exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
     · have hwr : 2 * (s₀ : ℂ) - starRingEnd ℂ w ∈ Box := by
         simp only [Box, mem_ofPred_eq, sub_re, mul_re, re_ofNat, ofReal_re,
           im_ofNat, ofReal_im, conj_re, sub_im, mul_im, conj_im]
         exact ⟨by linarith [hwb.2.1], by linarith [not_le.mp hle], by linarith [hwb.2.2.1], by linarith [hwb.2.2.2]⟩
       have hu := S.u_bounds (exp_mem_Ann_near_pi hr hs₀ hwr.1 hwr.2.1 hwr.2.2.1 hwr.2.2.2).1
       rw [sub_re, one_re, conj_re, S.Flp_re]
       exact abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
   have hbd := cauchy_deriv_bound_of_re_le (R := 4 * s₀) (M := 1) (by positivity) zero_le_one hG_dc hG_re_le
   have hsimp : 2 * (1 : ℝ) / (4 * s₀) = 1 / (2 * s₀) := by field_simp [hs₀_pos.ne']; ring
   linarith
 let ψ : ℝ → ℝ := fun s => (G ((s : ℂ) + ((π - δ : ℝ) : ℂ) * I)).im
 have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (0 : ℝ) s₀)
   (f := ψ) (f' := fun s => (deriv G ((s : ℂ) + ((π - δ : ℝ) : ℂ) * I)).im)
   (C := 1 / (2 * s₀))
   (fun s hs => by
     have hG_at : DifferentiableAt ℂ G ((s : ℂ) + ((π - δ : ℝ) : ℂ) * I) := by
       refine hG_deriv _ ?_ ?_ <;>
       (simp only [BoxRefl, mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re,
         mul_zero, ofReal_im, I_im, sub_zero, add_zero,
         add_im, mul_im, mul_one];
        exact ⟨by linarith [hs.1, hs₀_pos], by linarith [hs.2, hs₀_pos], by linarith [hδ_pos], by linarith [hδ_pos]⟩)
     have ha : HasDerivAt (fun x : ℝ => (x : ℂ) + ((π - δ : ℝ) : ℂ) * I) 1 s :=
       (hasDerivAt_id s).ofReal_comp.add_const _
     have hc := hasDerivAt_comp_real_complex (α := fun x : ℝ => (x : ℂ) + ((π - δ : ℝ) : ℂ) * I)
       hG_at.hasDerivAt ha
     simpa [ψ, comp_def, mul_one] using (imCLM.hasFDerivAt.comp_hasDerivAt s hc).hasDerivWithinAt)
   (fun s hs => by
     rw [norm_eq_abs]
     exact le_trans (abs_im_le_norm _) (hderiv_bd s hs))
   (convex_Icc 0 s₀) ⟨le_rfl, hs₀_pos.le⟩ ⟨hs₀_pos.le, le_rfl⟩
 have hψs₀ : ψ s₀ = (S.Flp ((s₀ : ℂ) + ((π - δ : ℝ) : ℂ) * I)).im := by
   simp [ψ, G]
 have hψ0 : ψ 0 = (S.Flp (((π - δ : ℝ) : ℂ) * I)).im := by
   simp [ψ, G, hs₀_pos.le]
 rw [hψs₀, hψ0, norm_eq_abs, norm_eq_abs, sub_zero, abs_of_pos hs₀_pos] at hmv
 have hhalf : (1 / (2 * s₀)) * s₀ = 1 / 2 := by field_simp [hs₀_pos.ne']
 linarith
lemma u_lp_ge_two_thirds {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (hs₀ : Real.log r ≤ 1 / 10000000) :
   (2 / 3 : ℝ) ≤ S.u (exp (((π - Real.sqrt (Real.log r / 50) : ℝ) : ℂ) * I)) := by
 set s₀ : ℝ := Real.log r
 have hs₀_pos : 0 < s₀ := log_pos hr
 set δ : ℝ := Real.sqrt (s₀ / 50)
 have hδ_pos : 0 < δ := sqrt_pos.mpr (by positivity)
 have hδ_sq : δ ^ 2 = s₀ / 50 := sq_sqrt (by positivity)
 set lam : ℝ := 2 * π / δ
 have hlam_pos : 0 < lam := div_pos (by positivity) hδ_pos
 let Q : Set ℂ := {ζ : ℂ | -5 * s₀ < ζ.re ∧ ζ.re < s₀ ∧ π - 5 * δ / 4 < ζ.im ∧ ζ.im < π - 3 * δ / 4}
 let CQ : Set ℂ := {ζ : ℂ | -5 * s₀ ≤ ζ.re ∧ ζ.re ≤ s₀ ∧ π - 5 * δ / 4 ≤ ζ.im ∧ ζ.im ≤ π - 3 * δ / 4}
 have hQ_open : IsOpen Q :=
   (isOpen_lt continuous_const continuous_re).inter
     ((isOpen_lt continuous_re continuous_const).inter
       ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
 have hCQ_closed : IsClosed CQ :=
   (isClosed_le continuous_const continuous_re).inter
     ((isClosed_le continuous_re continuous_const).inter
       ((isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_im continuous_const)))
 have hQ_bdd : IsBounded Q := by
   rw [isBounded_iff_subset_closedBall (0 : ℂ)]
   refine ⟨5 * s₀ + π + 2 * δ, fun ζ hζ => ?_⟩
   rw [mem_closedBall, dist_zero_right]
   have h1 := norm_le_abs_re_add_abs_im ζ
   have hre : |ζ.re| ≤ 5 * s₀ := abs_le.mpr ⟨by linarith [hζ.1], by linarith [hζ.2.1]⟩
   have him : |ζ.im| ≤ π + 2 * δ := abs_le.mpr ⟨by linarith [hζ.2.2.1, pi_pos, hδ_pos], by linarith [hζ.2.2.2, hδ_pos]⟩
   linarith
 have hcl_sub : closure Q ⊆ CQ :=
   closure_minimal (fun ζ hζ => ⟨hζ.1.le, hζ.2.1.le, hζ.2.2.1.le, hζ.2.2.2.le⟩) hCQ_closed
 set shMax : ℝ := Real.sinh (6 * lam * s₀)
 have hshMax_pos : 0 < shMax := sinh_pos_iff.mpr (by positivity)
 let B₄ : ℂ → ℂ := fun ζ =>
   Complex.sinh ((lam : ℂ) * (ζ + ((5 * s₀ : ℝ) : ℂ) - ((π - δ : ℝ) : ℂ) * I)) / (shMax : ℂ)
 have hB₄_re : ∀ ζ : ℂ, (B₄ ζ).re =
     Real.sinh (lam * (ζ.re + 5 * s₀)) * Real.cos (lam * (ζ.im - (π - δ))) / shMax := fun ζ => by
   have hmul : (lam : ℂ) * (ζ + ((5 * s₀ : ℝ) : ℂ) - ((π - δ : ℝ) : ℂ) * I) =
       ((lam * (ζ.re + 5 * s₀) : ℝ) : ℂ) + ((lam * (ζ.im - (π - δ)) : ℝ) : ℂ) * I := by
     apply Complex.ext <;> simp
   simp only [B₄, div_ofReal_re, hmul, Complex.sinh_add, sinh_ofReal_re, sinh_ofReal_im,
     cosh_ofReal_re, cosh_ofReal_im, sinh_mul_I, cosh_mul_I,
     add_re, mul_re, mul_im, I_re, I_im,
     cos_ofReal_re, cos_ofReal_im, sin_ofReal_re, sin_ofReal_im]
   ring
 have hdiff_dc : DiffContOnCl ℂ (fun ζ => S.Flp ζ - B₄ ζ) Q := by
   have hB_diff : Differentiable ℂ B₄ :=
     (Complex.differentiable_sinh.comp (((differentiable_id.add_const _).sub_const _).const_mul _)).div_const _
   refine ⟨fun ζ hζ => ?_, ?_⟩
   · have hF : DifferentiableAt ℂ S.Flp ζ :=
       (differentiableAt_id.const_mul (S.a : ℂ)).add
         ((S.F₀_hasDeriv _ ((exp_mem_Ann_near_pi hr hs₀ hζ.1.le hζ.2.1.le hζ.2.2.1.le hζ.2.2.2.le).2 hζ.2.1)).differentiableAt.comp
           ζ differentiableAt_exp)
     exact (hF.sub (hB_diff ζ)).differentiableWithinAt
   · have hFc : ContinuousOn S.Flp (closure Q) :=
       (continuousOn_const.mul continuousOn_id).add
         (S.F₀_smooth.continuousOn.comp continuous_exp.continuousOn fun ζ hζ =>
           (exp_mem_Ann_near_pi hr hs₀ (hcl_sub hζ).1 (hcl_sub hζ).2.1 (hcl_sub hζ).2.2.1 (hcl_sub hζ).2.2.2).1)
     exact hFc.sub hB_diff.continuous.continuousOn
 have hge_B₄ : ∀ ζ ∈ closure Q, (B₄ ζ).re ≤ (S.Flp ζ).re := by
   have h := re_ge_of_forall_mem_frontier_re_ge hQ_bdd hdiff_dc (M := 0) fun ζ hζ => by
     have hC : ζ ∈ CQ := hcl_sub hζ.1
     have hnotQ : ζ ∉ Q := by have h2 := hζ.2; rwa [hQ_open.interior_eq] at h2
     rw [sub_re, S.Flp_re, hB₄_re]
     have h0 : ζ.re = -5 * s₀ ∨ ζ.re = s₀ ∨ ζ.im = π - 5 * δ / 4 ∨ ζ.im = π - 3 * δ / 4 := by
       by_contra hno; push Not at hno
       exact hnotQ ⟨lt_of_le_of_ne hC.1 (Ne.symm hno.1), lt_of_le_of_ne hC.2.1 hno.2.1,
         lt_of_le_of_ne hC.2.2.1 (Ne.symm hno.2.2.1), lt_of_le_of_ne hC.2.2.2 hno.2.2.2⟩
     have hu0 := (S.u_bounds (exp_mem_Ann_near_pi hr hs₀ hC.1 hC.2.1 hC.2.2.1 hC.2.2.2).1).1
     rcases h0 with h1 | h2 | h3 | h4
     · rw [h1, show -5 * s₀ + 5 * s₀ = 0 by ring, mul_zero, Real.sinh_zero, zero_mul, zero_div]; linarith
     · have hu1 : S.u (exp ζ) = 1 := by
         have hnorm : ‖exp ζ‖ = r := by rw [norm_exp, h2, Real.exp_log (by linarith)]
         set t : ℝ := arg (exp ζ) / (2 * π)
         have heq : γOut r t = exp ζ := by
           unfold γOut; rw [← hnorm]
           have harg : 2 * π * I * (t : ℂ) = (arg (exp ζ) : ℂ) * I := by
             simp only [t]; push_cast; field_simp [pi_ne_zero]
           rw [harg]; exact norm_mul_exp_arg_mul_I _
         rw [← heq, u, norm_γOut (by linarith), S.u_γOut t]
       rw [hu1, h2, show lam * (s₀ + 5 * s₀) = 6 * lam * s₀ by ring, show Real.sinh (6 * lam * s₀) = shMax from rfl,
         mul_div_cancel_left₀ _ hshMax_pos.ne']
       linarith [cos_le_one (lam * (ζ.im - (π - δ)))]
     · rw [h3, show lam * (π - 5 * δ / 4 - (π - δ)) = -(π / 2) by
         simp only [lam]; field_simp [hδ_pos.ne']; ring, Real.cos_neg, Real.cos_pi_div_two, mul_zero, zero_div]
       linarith
     · rw [h4, show lam * (π - 3 * δ / 4 - (π - δ)) = π / 2 by
         simp only [lam]; field_simp [hδ_pos.ne']; ring, Real.cos_pi_div_two, mul_zero, zero_div]
       linarith
   intro ζ hζ; have := h ζ hζ; rw [sub_re] at this; linarith
 have hpt_Q : ((π - δ : ℝ) : ℂ) * I ∈ Q := by
   simp only [Q, mem_ofPred_eq, mul_re, ofReal_re, I_re, mul_zero,
     ofReal_im, I_im, sub_self, mul_im, mul_one]
   exact ⟨by linarith, hs₀_pos, by linarith, by linarith⟩
 have hge_val := hge_B₄ _ (subset_closure hpt_Q)
 rw [S.Flp_re, hB₄_re] at hge_val
 simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
   sub_self, zero_add, mul_im, mul_one, add_zero] at hge_val
 rw [Real.cos_zero, mul_one] at hge_val
 set x : ℝ := lam * s₀
 have hx_pos : 0 < x := mul_pos hlam_pos hs₀_pos
 have hx_lt : 6 * x ≤ 1 / 5 := by
   have h1 : (6 * x) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
     have hsq : x ^ 2 = 200 * π ^ 2 * s₀ := by
       simp only [x, lam]; rw [div_mul_eq_mul_div, div_pow, hδ_sq]; field_simp [hs₀_pos.ne']; ring
     have hpi4 : π ^ 2 < 16 := by nlinarith [pi_lt_four, pi_pos]
     nlinarith [hsq, hs₀]
   nlinarith
 have hsh5 : 5 * x ≤ Real.sinh (5 * x) := by
   have hmono : MonotoneOn (fun y : ℝ => Real.sinh y - y) (Ici 0) :=
     monotoneOn_of_deriv_nonneg (convex_Ici 0)
       (Real.continuous_sinh.sub continuous_id).continuousOn
       ((Real.differentiable_sinh.sub differentiable_id).differentiableOn)
       fun y _ => by
         have hd : HasDerivAt (fun t => Real.sinh t - t) (Real.cosh y - 1) y :=
           (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)
         rw [hd.deriv]; linarith [one_le_cosh y]
   have h0 := hmono (a := 0) (b := 5 * x) (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith)) (by linarith)
   simp only [Real.sinh_zero, sub_self] at h0; linarith
 have hsh6 : shMax ≤ (15 / 2) * x := by
   simp only [shMax, show 6 * lam * s₀ = 6 * x by simp only [x]; ring, Real.sinh_eq]
   have he_neg : 1 - 6 * x ≤ Real.exp (-(6 * x)) := by linarith [add_one_le_exp (-(6 * x))]
   have he_pos : Real.exp (6 * x) ≤ (1 - 6 * x)⁻¹ := by
     rw [le_inv_comm₀ (exp_pos _) (by linarith), ← Real.exp_neg]; exact he_neg
   have hden_ge : (4 / 5 : ℝ) ≤ 1 - 6 * x := by linarith
   have hinv_le : (1 - 6 * x)⁻¹ ≤ 5 / 4 := by
     rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
   have halg : (1 - 6 * x)⁻¹ - (1 - 6 * x) = 6 * x * (2 - 6 * x) * (1 - 6 * x)⁻¹ := by
     field_simp [show 1 - 6 * x ≠ 0 by linarith]; ring
   have hbd1 : (1 - 6 * x)⁻¹ - (1 - 6 * x) ≤ 15 * x := by
     rw [halg]
     have h1 : 6 * x * (2 - 6 * x) ≤ 12 * x := by nlinarith
     nlinarith [mul_le_mul h1 hinv_le (by positivity) (by positivity)]
   linarith
 have hrat : (2 / 3 : ℝ) ≤ Real.sinh (5 * x) / shMax := by
   rw [le_div_iff₀ hshMax_pos]; nlinarith
 rw [show lam * (5 * s₀) = 5 * x by simp only [x]; ring] at hge_val
 linarith
lemma re_f_lt_neg_one {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) (hs₀ : Real.log r ≤ 1 / 10000000) :
   (S.f (exp (((π - Real.sqrt (Real.log r / 50) : ℝ) : ℂ) * I))).re < -1 := by
 set s₀ : ℝ := Real.log r
 have hs₀_pos : 0 < s₀ := log_pos hr
 set δ : ℝ := Real.sqrt (s₀ / 50)
 have hδ_pos : 0 < δ := sqrt_pos.mpr (by positivity)
 have hδ_sq : δ ^ 2 = s₀ / 50 := sq_sqrt (by positivity)
 have hδ_lt : δ < 1 / 2000 := by
   have : δ ^ 2 < (1 / 2000 : ℝ) ^ 2 := by rw [hδ_sq]; linarith
   nlinarith
 have hL_le : S.L ≤ 6 * s₀ := S.L_le_six_log_r hs₀
 have hu_ge : (2 / 3 : ℝ) ≤ S.u (exp (((π - δ : ℝ) : ℂ) * I)) := S.u_lp_ge_two_thirds hs₀
 have him_diff : |(S.Flp ((s₀ : ℂ) + ((π - δ : ℝ) : ℂ) * I)).im -
     (S.Flp (((π - δ : ℝ) : ℂ) * I)).im| ≤ 1 := S.Flp_im_diff_le_one hs₀
 have hv_top : |(S.Flp ((s₀ : ℂ) + (π : ℂ) * I)).im -
     (S.Flp ((s₀ : ℂ) + ((π - δ : ℝ) : ℂ) * I)).im| ≤ δ / s₀ := by
   have hFlp_s₀ : ∀ t : ℝ, (S.Flp ((s₀ : ℂ) + (t : ℂ) * I)).im = S.a * S.θOut (t / (2 * π)) := fun t => by
     have hexp : exp ((s₀ : ℂ) + (t : ℂ) * I) = γOut r (t / (2 * π)) := by
       rw [exp_add, ← ofReal_exp, Real.exp_log (by linarith)]
       unfold γOut; congr 2; push_cast; field_simp [pi_ne_zero]
     simp only [Flp, θOut, hexp, add_im, mul_im, ofReal_re, ofReal_im,
       I_re, I_im, mul_one, mul_zero, zero_mul, add_zero, zero_add]
     unfold L; field_simp [S.a_pos.ne']
   have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (π - δ) π)
     (f := fun t => S.a * S.θOut (t / (2 * π)))
     (f' := fun t => S.a + (γOut r (t / (2 * π)) * S.G₀ (γOut r (t / (2 * π)))).re)
     (C := 1 / s₀)
     (fun t _ => by
       have h1 := ((S.hasDerivAt_θOut (t / (2 * π))).comp t ((hasDerivAt_id t).div_const (2 * π))).const_mul S.a
       refine h1.hasDerivWithinAt.congr_deriv ?_
       unfold L; field_simp [S.a_pos.ne', pi_ne_zero])
     (fun t _ => by
       rw [norm_eq_abs, abs_of_nonneg (le_trans (one_div_nonneg.mpr (by linarith)) (S.outer_normal_pos _))]
       exact S.outer_normal_le_inv_log_r _)
     (convex_Icc _ _) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
   rw [← hFlp_s₀ π, ← hFlp_s₀ (π - δ), norm_eq_abs, norm_eq_abs,
     abs_sub_comm, show π - δ - π = -δ by ring, abs_neg, abs_of_pos hδ_pos] at hmv
   simpa [div_eq_inv_mul, mul_comm] using hmv
 have hFlp_pi_im : (S.Flp ((s₀ : ℂ) + (π : ℂ) * I)).im = S.a * π := by
   have hexp : exp ((s₀ : ℂ) + (π : ℂ) * I) = (-r : ℂ) := by
     rw [exp_add, ← ofReal_exp, Real.exp_log (by linarith), exp_pi_mul_I]; ring
   have hmem : (-r : ℂ) ∈ Ann r := by
     rw [mem_Ann_iff hr]; refine ⟨by simp [show r ≠ 0 by linarith], ?_, by simp [abs_of_pos (by linarith : 0 < r)]⟩
     simp only [norm_neg, norm_real, norm_of_nonneg (by linarith : 0 ≤ r)]
     exact le_trans (radBound_bounds (by simp [show r ≠ 0 by linarith])).2 hr.le
   have him0 : (S.F₀ (-r : ℂ)).im = 0 := by
     have hc := congrArg Complex.im (S.F₀_conj (-r : ℂ) hmem)
     simp only [map_neg, conj_ofReal, conj_im] at hc; linarith
   simp only [Flp, hexp, add_im, mul_im, ofReal_re, ofReal_im,
     I_re, I_im, mul_one, mul_zero, zero_mul, add_zero, zero_add, him0]
 set z₀ : ℂ := exp (((π - δ : ℝ) : ℂ) * I)
 set X : ℝ := S.L * S.u z₀
 set v₀ : ℝ := S.L * (S.Flp (((π - δ : ℝ) : ℂ) * I)).im
 set Y : ℝ := |π - v₀|
 have hf_re : (S.f z₀).re = -(Real.exp X * Real.cos Y) := by
   rw [S.f_exp_eq]
   have hmul : (S.L : ℂ) * S.Flp (((π - δ : ℝ) : ℂ) * I) = (X : ℂ) + (v₀ : ℂ) * I := by
     apply Complex.ext
     · simp only [X, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
         add_re, I_re, I_im, mul_zero, add_zero, S.Flp_re]; rfl
     · simp only [v₀, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
         add_im, I_re, I_im, mul_one, zero_add]
   rw [hmul, exp_add, mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
     zero_mul, sub_zero, exp_mul_I, add_re, cos_ofReal_re,
     mul_re, sin_ofReal_re, I_re, mul_zero, sin_ofReal_im,
     I_im, mul_one, sub_zero, add_zero]
   have hcos_eq : Real.cos v₀ = -Real.cos Y := by
     rw [show Y = |π - v₀| from rfl, cos_abs, Real.cos_pi_sub]; ring
   rw [hcos_eq]; ring
 have hY_le : Y ≤ S.L * (δ / s₀ + 1) := by
   have hpi_v : π - v₀ = S.L * ((S.Flp ((s₀ : ℂ) + (π : ℂ) * I)).im -
       (S.Flp (((π - δ : ℝ) : ℂ) * I)).im) := by
     simp only [v₀, hFlp_pi_im, L]; field_simp [S.a_pos.ne']
   rw [show Y = |π - v₀| from rfl, hpi_v, abs_mul, abs_of_pos S.L_pos]
   have htri : |(S.Flp ((s₀ : ℂ) + (π : ℂ) * I)).im - (S.Flp (((π - δ : ℝ) : ℂ) * I)).im| ≤
       δ / s₀ + 1 := by
     have h1 := abs_add_le
       ((S.Flp ((s₀ : ℂ) + (π : ℂ) * I)).im - (S.Flp ((s₀ : ℂ) + ((π - δ : ℝ) : ℂ) * I)).im)
       ((S.Flp ((s₀ : ℂ) + ((π - δ : ℝ) : ℂ) * I)).im - (S.Flp (((π - δ : ℝ) : ℂ) * I)).im)
     rw [sub_add_sub_cancel] at h1
     linarith
   exact mul_le_mul_of_nonneg_left htri S.L_pos.le
 have hY_sq : Y ^ 2 ≤ (1 / 5) * S.L := by
   have h1 : Y ^ 2 ≤ S.L * (S.L * (δ / s₀ + 1) ^ 2) := by
     calc Y ^ 2 ≤ (S.L * (δ / s₀ + 1)) ^ 2 := by nlinarith [abs_nonneg (π - v₀), hY_le]
       _ = S.L * (S.L * (δ / s₀ + 1) ^ 2) := by ring
   have h2 : S.L * (δ / s₀ + 1) ^ 2 ≤ 6 * s₀ * (δ / s₀ + 1) ^ 2 :=
     mul_le_mul_of_nonneg_right hL_le (sq_nonneg _)
   have h3 : 6 * s₀ * (δ / s₀ + 1) ^ 2 = 6 * (1 / 50 + 2 * δ + s₀) := by
     have hsq : s₀ * (δ / s₀) ^ 2 = 1 / 50 := by rw [div_pow, hδ_sq]; field_simp [hs₀_pos.ne']
     have halg : s₀ * (δ / s₀ + 1) ^ 2 = s₀ * (δ / s₀) ^ 2 + 2 * δ + s₀ := by
       field_simp [hs₀_pos.ne']; ring
     rw [mul_assoc, halg, hsq]
   have h4 : 6 * (1 / 50 + 2 * δ + s₀) ≤ 1 / 5 := by linarith
   nlinarith [S.L_pos]
 have hcos_ge : 1 - Y ^ 2 / 2 ≤ Real.cos Y := by
   have hmono : MonotoneOn (fun y : ℝ => Real.cos y - (1 - y ^ 2 / 2)) (Ici 0) :=
     monotoneOn_of_deriv_nonneg (convex_Ici 0)
       (Real.continuous_cos.sub (continuous_const.sub ((continuous_id.pow 2).div_const 2))).continuousOn
       (Real.differentiable_cos.sub (differentiable_const 1 |>.sub ((differentiable_id.pow 2).div_const 2))).differentiableOn
       fun y hy => by
         have hd : HasDerivAt (fun t : ℝ => Real.cos t - (1 - t ^ 2 / 2)) (y - Real.sin y) y := by
           have h1 := Real.hasDerivAt_cos y
           have h2 := (hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).pow 2).div_const 2)
           exact (h1.sub h2).congr_deriv (by simp only [id_eq]; ring)
         rw [hd.deriv]
         have hy0 : 0 ≤ y := mem_Ici.mp (interior_subset hy)
         linarith [sin_le hy0]
   have h0 := hmono (a := 0) (b := Y) (mem_Ici.mpr le_rfl) (mem_Ici.mpr (abs_nonneg _)) (abs_nonneg _)
   simp only [Real.cos_zero, sq, mul_zero, zero_div, sub_zero, sub_self] at h0; linarith
 have hX_ge : (2 / 3) * S.L ≤ X := by linarith [mul_le_mul_of_nonneg_left hu_ge S.L_pos.le]
 have hX_le : X ≤ 1 := by
   have hz₀_ann : z₀ ∈ Ann r := by
     have hre0 : (((π - δ : ℝ) : ℂ) * I).re = 0 := by
       simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero]
     have him0 : (((π - δ : ℝ) : ℂ) * I).im = π - δ := by
       simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
     exact (exp_mem_Ann_near_pi hr hs₀ (ζ := ((π - δ : ℝ) : ℂ) * I)
       (by rw [hre0]; linarith) (by rw [hre0]; linarith) (by rw [him0]; linarith) (by rw [him0]; linarith)).1
   have hu1 := (S.u_bounds hz₀_ann).2
   have hX1 : X ≤ S.L := by nlinarith [S.L_pos]
   linarith
 have hexp_ge : 1 + X ≤ Real.exp X := by linarith [add_one_le_exp X]
 have hprod : 1 < Real.exp X * Real.cos Y := by
   have h1 : 1 < (1 + X) * (1 - Y ^ 2 / 2) := by nlinarith [S.L_pos, hX_ge, hX_le, hY_sq]
   have h2 : (1 + X) * (1 - Y ^ 2 / 2) ≤ Real.exp X * Real.cos Y :=
     mul_le_mul hexp_ge hcos_ge (by nlinarith [hY_sq, hL_le, hs₀]) (exp_pos X).le
   linarith
 linarith [hf_re]
lemma neg_real_not_mem_enclosed {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr) {x : ℝ} (hx : 1 < x) :
   ((-x : ℝ) : ℂ) ∉ OMA.S_mo_433748.enclosed (S.f '' sphere 0 1) := by
 let Ray : Set ℂ := (fun t : ℝ => ((-t : ℝ) : ℂ)) '' Ioi (1 : ℝ)
 have hRay_disj : Ray ⊆ (S.f '' sphere 0 1)ᶜ := by
   rintro _ ⟨t, ht, rfl⟩ ⟨z, hz_sph, hfz⟩
   have hz_ann : z ∈ Ann r := by
     rw [mem_sphere, dist_zero_right] at hz_sph
     have hne : z ≠ 0 := norm_pos_iff.mp (by rw [hz_sph]; exact zero_lt_one)
     rw [mem_Ann_iff hr]; exact ⟨hne, by rw [hz_sph]; exact (radBound_bounds hne).2, by rw [hz_sph]; exact hr.le⟩
   rcases lt_or_ge S.r' t with hgt | hle
   · have hmem : S.f z ∈ S.f '' Ann r := ⟨z, hz_ann, rfl⟩
     rw [S.image_Ann, mem_ofPred_eq, hfz, norm_real, norm_eq_abs,
       abs_neg, abs_of_pos (by linarith [mem_Ioi.mp ht])] at hmem
     linarith [hmem.2]
   · have hseg_ann : ∀ ρ ∈ Icc (1 : ℝ) r, ((-ρ : ℝ) : ℂ) ∈ Ann r := fun ρ hρ => by
       have hne : ((-ρ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [hρ.1])
       rw [mem_Ann_iff hr]; refine ⟨hne, ?_, ?_⟩
       · rw [norm_real, norm_eq_abs, abs_neg, abs_of_pos (by linarith [hρ.1])]
         exact le_trans (radBound_bounds hne).2 hρ.1
       · rw [norm_real, norm_eq_abs, abs_neg, abs_of_pos (by linarith [hρ.1])]; exact hρ.2
     let ψ : ℝ → ℝ := fun ρ => (S.f ((-ρ : ℝ) : ℂ)).re
     have hψ_eq : ∀ ρ ∈ Icc (1 : ℝ) r, S.f ((-ρ : ℝ) : ℂ) = (ψ ρ : ℂ) := fun ρ hρ => by
       have hc := congrArg Complex.im (S.f_conj (hseg_ann ρ hρ))
       simp only [conj_ofReal, conj_im] at hc
       exact Complex.ext rfl (by simp only [ofReal_im]; linarith)
     have hψ_cont : ContinuousOn ψ (Icc (1 : ℝ) r) :=
       continuous_re.comp_continuousOn (S.f_smooth.continuousOn.comp
         (continuous_ofReal.comp continuous_neg).continuousOn hseg_ann)
     have hψ1 : ψ 1 = -1 := by simp [ψ, S.f_neg_one]
     have hψ_neg : ∀ ρ ∈ Icc (1 : ℝ) r, ψ ρ < 0 := fun ρ hρ => by
       by_contra hnn; push Not at hnn
       rcases intermediate_value_Icc hρ.1 (hψ_cont.mono (Icc_subset_Icc_right hρ.2)) ⟨by linarith [hψ1], hnn⟩ with ⟨ρ₀, hρ₀, h0⟩
       have hf0 : S.f ((-ρ₀ : ℝ) : ℂ) = 0 := by rw [hψ_eq ρ₀ ⟨hρ₀.1, le_trans hρ₀.2 hρ.2⟩, h0]; simp
       have hmem : S.f ((-ρ₀ : ℝ) : ℂ) ∈ S.f '' Ann r := ⟨_, hseg_ann ρ₀ ⟨hρ₀.1, le_trans hρ₀.2 hρ.2⟩, rfl⟩
       rw [S.image_Ann, mem_ofPred_eq, hf0, norm_zero] at hmem; linarith [hmem.1]
     have hψr : ψ r = -S.r' := by
       have hmem : S.f ((-r : ℝ) : ℂ) ∈ sphere (0 : ℂ) S.r' := by
         rw [← S.f_image_and_injOn_sphere.1]
         exact ⟨((-r : ℝ) : ℂ), by simp [abs_of_pos (by linarith : 0 < r)], rfl⟩
       rw [hψ_eq r ⟨hr.le, le_rfl⟩, mem_sphere, dist_zero_right, norm_real, norm_eq_abs,
         abs_of_neg (hψ_neg r ⟨hr.le, le_rfl⟩)] at hmem
       linarith
     rcases intermediate_value_Icc' hr.le hψ_cont
       (show (-t : ℝ) ∈ Icc (ψ r) (ψ 1) from ⟨by rw [hψr]; linarith, by rw [hψ1]; linarith [mem_Ioi.mp ht]⟩) with ⟨ρ, hρ, hψρ⟩
     have hfeq : S.f ((-ρ : ℝ) : ℂ) = S.f z := by rw [hψ_eq ρ hρ, hψρ, hfz]
     have hzeq : ((-ρ : ℝ) : ℂ) = z := S.injOn_Ann (hseg_ann ρ hρ) hz_ann hfeq
     have hρ1 : ρ = 1 := by
       have hn := congrArg norm hzeq
       have hnz : ‖z‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hz_sph
       rw [hnz, norm_real, norm_eq_abs, abs_neg, abs_of_pos (by linarith [hρ.1])] at hn
       exact hn
     rw [hρ1, hψ1] at hψρ; linarith [mem_Ioi.mp ht]
 have hRay_pre : IsPreconnected Ray :=
   isPreconnected_Ioi.image _ (continuous_ofReal.comp continuous_neg).continuousOn
 have hRay_unbdd : ¬ IsBounded Ray := by
   intro hb
   rcases hb.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
   have hmem : ((-(max R 1 + 1) : ℝ) : ℂ) ∈ Ray :=
     ⟨max R 1 + 1, mem_Ioi.mpr (by linarith [le_max_right R 1]), rfl⟩
   have hle := hR hmem
   rw [mem_closedBall, dist_zero_right, norm_real, norm_eq_abs, abs_neg,
     abs_of_pos (by linarith [le_max_right R 1])] at hle
   linarith [le_max_left R 1]
 have hx_Ray : ((-x : ℝ) : ℂ) ∈ Ray := ⟨x, hx, rfl⟩
 intro hmem
 rcases hmem with h1 | ⟨_, hbdd⟩
 · exact hRay_disj hx_Ray h1
 · exact hRay_unbdd (hbdd.subset (hRay_pre.subset_connectedComponentIn hx_Ray hRay_disj))
lemma not_convex_enclosed_image_sphere {r : ℝ} {hr : 1 < r} (S : AnnUniform r hr)
   (hs₀ : Real.log r ≤ 1 / 10000000) :
   ¬ Convex ℝ (OMA.S_mo_433748.enclosed (S.f '' sphere 0 1)) := by
 intro hconv
 set δ : ℝ := Real.sqrt (Real.log r / 50)
 set zPos : ℂ := exp (((π - δ : ℝ) : ℂ) * I)
 have hzPos_sph : zPos ∈ sphere (0 : ℂ) 1 := by
   rw [mem_sphere, dist_zero_right]
   exact norm_exp_ofReal_mul_I _
 have hzNeg_sph : starRingEnd ℂ zPos ∈ sphere (0 : ℂ) 1 := by
   rw [mem_sphere, dist_zero_right, norm_conj]
   exact norm_exp_ofReal_mul_I _
 have hzPos_ann : zPos ∈ Ann r := by
   rw [mem_sphere, dist_zero_right] at hzPos_sph
   have hne : zPos ≠ 0 := norm_pos_iff.mp (by rw [hzPos_sph]; exact zero_lt_one)
   rw [mem_Ann_iff hr]; exact ⟨hne, by rw [hzPos_sph]; exact (radBound_bounds hne).2, by rw [hzPos_sph]; exact hr.le⟩
 have hpPos : S.f zPos ∈ OMA.S_mo_433748.enclosed (S.f '' sphere 0 1) :=
   Or.inl ⟨zPos, hzPos_sph, rfl⟩
 have hpNeg : starRingEnd ℂ (S.f zPos) ∈ OMA.S_mo_433748.enclosed (S.f '' sphere 0 1) :=
   Or.inl ⟨starRingEnd ℂ zPos, hzNeg_sph, S.f_conj hzPos_ann⟩
 have hmid := hconv hpPos hpNeg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
 have hmid_eq : (1 / 2 : ℝ) • S.f zPos + (1 / 2 : ℝ) • starRingEnd ℂ (S.f zPos) = (((S.f zPos).re : ℝ) : ℂ) := by
   apply Complex.ext
   · simp [real_smul]; ring
   · simp [real_smul]
 rw [hmid_eq] at hmid
 have hlt : (S.f zPos).re < -1 := S.re_f_lt_neg_one hs₀
 have hnot := S.neg_real_not_mem_enclosed (x := -(S.f zPos).re) (by linarith)
 rw [neg_neg] at hnot
 exact hnot hmid
end AnnUniform
end Mo433748Disproof
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433748.main) := by
 intro hmain
 rcases hmain Mo433748Disproof.γIn Mo433748Disproof.contDiff_γIn Mo433748Disproof.γIn_periodic
   Mo433748Disproof.γIn_injOn Mo433748Disproof.deriv_γIn_ne_zero
   Mo433748Disproof.enclosed_range_γIn_subset_closedBall
   Mo433748Disproof.range_γIn_inter_sphere_nonempty with ⟨r₀, hr₀, hfor⟩
 set s₀ : ℝ := min ((Real.log r₀) / 2) (1 / 10000000)
 have hs₀_pos : 0 < s₀ := lt_min (half_pos (Real.log_pos hr₀)) (by norm_num)
 have hs₀_le : s₀ ≤ 1 / 10000000 := min_le_right _ _
 set r : ℝ := Real.exp s₀
 have hr1 : 1 < r := Real.one_lt_exp_iff.mpr hs₀_pos
 have hr_lt : r < r₀ := by
   have h1 : s₀ < Real.log r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self (Real.log_pos hr₀))
   rw [← Real.exp_log (lt_trans zero_lt_one hr₀)]
   exact Real.exp_lt_exp.mpr h1
 rcases Mo433748Disproof.exists_annUniform hr1 with ⟨S⟩
 have hconv := hfor r hr1 hr_lt S.r' S.f S.one_lt_r'
   (by rw [← Mo433748Disproof.Ann_eq r]; exact S.injOn_Ann)
   (by rw [← Mo433748Disproof.Ann_eq r]; exact S.f_smooth)
   (by rw [← Mo433748Disproof.Ann_eq r]; exact S.f_diff)
   (by rw [← Mo433748Disproof.Ann_eq r]; exact S.image_Ann)
   S.f_image_and_injOn_γIn.1
 exact S.not_convex_enclosed_image_sphere (by simp only [r, Real.log_exp]; exact hs₀_le) hconv
