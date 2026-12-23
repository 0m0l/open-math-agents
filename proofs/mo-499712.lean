import OMAStatements.S_mo_499712
import Mathlib

/-!
# A convergent logarithmic expansion for an elliptic integral with coalescing roots
Source: https://mathoverflow.net/questions/499712
Credit: @Cameron-Lyons

Let t=m−x. The singular factor is the square root of t²−h². On the part of
the path where this matters, take z=exp((1−s) Log h), t=(z+h²/z)/2.
Our differential then has no singularity at the moving endpoint.
To extract the logarithm without nonuniform Taylor expansions, put the
remaining analytic factor under the Cauchy integral on |u|=3/4 and integrate
the Cauchy kernel explicitly. Two extra logarithms cancel at z=h. The other
endpoint z=1 is fixed and yields only holomorphic dependence on (p,q).
The last part evaluates the finite term at c₀=3 by real primitives.

Supplementary calculation for the example in the question
---------------------------------------------------------

The theorem below proves the exact convergent representation for all c₀,c₁
and evaluates its leading coefficients. Here are details for extracting one
more order by hand. They also account for the sixth root in the question.

Take c₀=3, c₁=−1/2, p=δ₊, q=δ₋, η=|p|+|q|. For the roots as POSTED we get

  i period / √3 = −3 + p(1/12 + log(6)/6 − Log(h)/6) + q log(2)/6
                   + (p−q)(1/18 − √3 π/54) + O(η²(1+|Log h|)).

With the paper's e₆=2(1−p/36−q/12) the entire (p−q) correction is absent.
For positive p and h=−i√(p/3), Log h=(log p−log 3−iπ)/2. Taking the real
part for real parameters then gives the quoted coefficients for that e₆.
An unqualified logarithm of p would lose the dependence on the sheet.

For verification put z=t/d, k=h/d, F(z)=profile 3 (−1/2) v (d z)/√3.
For h>0 and small real q the normalized integral runs from k to 1 with
integrand F(z)/√(z²−k²). Near z=0 subtract the first three Taylor terms
f₀+f₁z+f₂z². Their exact integrals are given by multiplying these coefficients
respectively by L=acosh(1/k), √(1−k²), [√(1−k²)+k² L]/2.
For the remainder H, replace the kernel by 1/z+k²/(2z³) to first order.
The error is O(k³) by splitting at 2k and using H=O(z³) near zero.
It suffices to identify terms along p=−3h², q=λp for arbitrary real λ,
since the theorem gives holomorphic coefficients multiplying 1 and Log h.

At zero, F=−√3 z(1+z)/√((1−z)(3+z)), f₁=−1, f₂=−4/3, and f₀=−p/18
to first order. Substitute y=√(3(1−z)/(3+z)) in the remaining integrals.
With derivatives evaluated at p=q=0, direct integration gives

  ∫₀¹ H/(2z³) dz = −1/3 − (2/3)log 3,
  ∫₀¹ ∂p(F−f₀)/z dz = 11/36 − √3 π/54 − log(3)/18,
  ∫₀¹ ∂q(F−f₀)/z dz = −1/18 + √3 π/54 + log(2)/6.

For the paper's e₆ the final two values become 1/4−log(3)/18 and log(2)/6.
Combining these integrals with k²=−p/3+O(η²) gives the expansion above.
-/

namespace OMA.S_mo_499712

open Filter Set Function MeasureTheory Metric
open scoped Topology BigOperators Real Interval

noncomputable section

/-! ## Slit-plane branches of the three square roots -/

lemma sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases h : z = 0
  · simp [h]
  rw [sqrt_eq_exp h, pow_two, ← Complex.exp_add, add_halves, Complex.exp_log h]

lemma sqrt_ne {z : ℂ} (hz : z ∈ Complex.slitPlane) : Complex.sqrt z ≠ 0 := by
  intro h
  have := sqrt_sq z
  rw [h, zero_pow (by decide)] at this
  exact Complex.slitPlane_ne_zero hz this.symm

lemma csmooth {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℂ 1 Complex.sqrt z :=
  (Complex.differentiableOn_sqrt.analyticAt
    (Complex.isOpen_slitPlane.mem_nhds hz)).contDiffAt

lemma sqrt_real {x : ℝ} (hx : 0 ≤ x) : Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  open scoped ComplexOrder in
    simpa using (Complex.sqrt_of_nonneg (a := (x : ℂ)) (by exact_mod_cast hx))

lemma sqrt_of_sq {x : ℝ} (hx : 0 ≤ x) : Complex.sqrt ((x : ℂ)^2) = x := by
  rw [← Complex.ofReal_pow, sqrt_real (sq_nonneg _), Real.sqrt_sq hx]

lemma slit_real {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ Complex.slitPlane := by
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa))

lemma slit_sub {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]; exact Complex.mem_slitPlane_of_norm_lt_one (by simpa)

lemma root_sq (v : V) {u : ℂ} (hu : u ≠ 0) : root v u ^ 2 = u ^ 2 - a v := by
  rw [root, mul_pow, sqrt_sq]; field_simp

lemma root_zero (u : ℂ) : root 0 u = u := by simp [root, a]

lemma other_sq (v : V) (t : ℂ) :
    other v t ^ 2 = (e₆ v - m v + t) * ((b v - m v + t)^2 + v.2/3) := by
  rw [other, mul_pow, sqrt_sq, sqrt_sq]

def goodOther (v : V) (t : ℂ) : Prop :=
  (e₆ v - m v + t) ∈ Complex.slitPlane ∧ ((b v - m v + t)^2 + v.2/3) ∈ Complex.slitPlane

def goodRoot (v : V) (u : ℂ) : Prop := u ≠ 0 ∧ (1 - a v / u^2) ∈ Complex.slitPlane

lemma goodOther.ne {v : V} {t : ℂ} (h : goodOther v t) : other v t ≠ 0 :=
  mul_ne_zero (sqrt_ne h.1) (sqrt_ne h.2)

lemma goodRoot.ne {v : V} {u : ℂ} (h : goodRoot v u) : root v u ≠ 0 :=
  mul_ne_zero h.1 (sqrt_ne h.2)

lemma smooth_sqrt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (h : f x ∈ Complex.slitPlane) (hf : ContDiffAt ℂ 1 f x) :
    ContDiffAt ℂ 1 (fun y => Complex.sqrt (f y)) x := (csmooth h).comp x hf

lemma other_smooth {v : V} {t : ℂ} (h : goodOther v t) :
    ContDiffAt ℂ 1 (fun z : V × ℂ => other z.1 z.2) (v,t) := by
  unfold other
  apply ContDiffAt.mul
  · refine smooth_sqrt h.1 ?_
    unfold e₆ m; fun_prop
  · refine smooth_sqrt h.2 ?_
    unfold b m; fun_prop

lemma root_smooth {v : V} {u : ℂ} (h : goodRoot v u) :
    ContDiffAt ℂ 1 (fun z : V × ℂ => root z.1 z.2) (v,u) := by
  unfold root
  apply ContDiffAt.mul (by fun_prop)
  refine smooth_sqrt h.2 ?_
  unfold a
  fun_prop (disch := exact pow_ne_zero _ h.1)

/-! ## Uniform control of the branch choices near the limiting configuration -/

@[simp] lemma a₀ : a 0 = 0 := by simp [a]
@[simp] lemma e₁₀ : e₁ 0 = -2 := by simp [e₁]
@[simp] lemma m₀ : m 0 = -1 := by simp [m]
@[simp] lemma b₀ : b 0 = 1 := by simp [b]
@[simp] lemma e₆₀ : e₆ 0 = 2 := by simp [e₆]
@[simp] lemma d₀ : d 0 = 1 := by norm_num [d]
@[simp] lemma r₀ : r 0 = 1/2 := by simp [r]
@[simp] lemma span₀ : spanX 0 = 1/2 := by norm_num [spanX]

lemma ot₀ (s : ℂ) : outerT 0 s = 1-s^2/2 := by
  simp [outerT, outerX]; ring

lemma nearby {X : Type} [TopologicalSpace X] {v : V} {K : Set X}
    (hk : IsCompact K) (P : V × X → Prop)
    (h : ∀ z ∈ K, ∀ᶠ y in 𝓝 (v,z), P y) :
    ∀ᶠ w in 𝓝 v, ∀ z ∈ K, P (w,z) := by
  obtain ⟨U,W,hU,_,hv,hK,huw⟩ := generalized_tube_lemma
    (isCompact_singleton (x := v)) hk (isOpen_interior (s := {y | P y})) (by
      rintro ⟨w,z⟩ ⟨hw,hz⟩
      obtain rfl : w = v := hw
      exact mem_interior_iff_mem_nhds.mpr (h z hz))
  filter_upwards [hU.mem_nhds (hv rfl)] with w hw z hz
  exact interior_subset (huw ⟨hw,hK hz⟩)

lemma goodRoot.around {v : V} {u : ℂ} (h : goodRoot v u) :
    ∀ᶠ y in 𝓝 (v,u), goodRoot y.1 y.2 := by
  have h1 : ContinuousAt (fun y : V × ℂ => 1 - a y.1 / y.2^2) (v,u) := by
    unfold a; fun_prop (disch := exact pow_ne_zero _ h.1)
  exact (continuousAt_snd.eventually_ne h.1).and
    (h1.eventually (Complex.isOpen_slitPlane.mem_nhds h.2))

lemma goodOther.around {v : V} {t : ℂ} (h : goodOther v t) :
    ∀ᶠ y in 𝓝 (v,t), goodOther y.1 y.2 := by
  have h1 : Continuous (fun y : V × ℂ => e₆ y.1 - m y.1 + y.2) := by
    unfold e₆ m; fun_prop
  have h2 : Continuous (fun y : V × ℂ => (b y.1 - m y.1 + y.2)^2 + y.1.2/3) := by
    unfold b m; fun_prop
  exact ((h1.continuousAt (x := (v,t))).eventually (Complex.isOpen_slitPlane.mem_nhds h.1)).and
    ((h2.continuousAt (x := (v,t))).eventually (Complex.isOpen_slitPlane.mem_nhds h.2))

lemma goodRoot0 {u : ℂ} (hu : u ≠ 0) : goodRoot 0 u :=
  ⟨hu, by simp⟩

lemma in_disc (t : ℂ) (ht : t ∈ closedBall (0:ℂ) (3/4)) :
    d 0 - t ∈ Complex.slitPlane ∧ goodOther 0 t := by
  rw [mem_closedBall, dist_zero_right] at ht
  have ⟨hr,hr'⟩ := abs_le.mp ((Complex.abs_re_le_norm t).trans ht)
  have ⟨hi,hi'⟩ := abs_le.mp ((Complex.abs_im_le_norm t).trans ht)
  refine ⟨by rw [d₀]; exact slit_sub (by linarith), ?_, ?_⟩
  · apply Complex.mem_slitPlane_iff.mpr; left
    norm_num; linarith
  · apply Complex.mem_slitPlane_iff.mpr; left
    norm_num [pow_two]; nlinarith

structure Safe (v : V) : Prop where
  small : ‖a v‖ < 1/16
  span : spanX v ∈ Complex.slitPlane
  disc : ∀ t ∈ closedBall (0:ℂ) (3/4), d v - t ∈ Complex.slitPlane ∧ goodOther v t
  circle : ∀ u ∈ sphere (0:ℂ) (3/4), goodRoot v u ∧ 1 < ‖u + root v u‖
  seg : ∀ s ∈ Icc (0:ℝ) 1, goodRoot v (outerT v s) ∧ goodOther v (outerT v s)
  join : root v (r v) + (1-a v)/2 ≠ 0

lemma in_seg {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    goodRoot 0 (outerT 0 s) ∧ goodOther 0 (outerT 0 s) := by
  have hx : 0 < 1-s^2/2 := by nlinarith [hs.1,hs.2]
  rw [ot₀, show 1-(s:ℂ)^2/2 = ((1-s^2/2:ℝ):ℂ) by push_cast; rfl]
  refine ⟨goodRoot0 (by exact_mod_cast hx.ne'), ?_, ?_⟩
  · simpa using slit_real (show 0 < 2 - (-1) + (1-s^2/2) by linarith)
  · simpa using slit_real (show 0 < (1 - (-1) + (1-s^2/2))^2 by positivity)

lemma safe_near : ∀ᶠ v in 𝓝 (0 : V), Safe v := by
  have sm : ∀ᶠ v in 𝓝 (0 : V), ‖a v‖ < 1/16 :=
    (show ContinuousAt (fun v => ‖a v‖) (0:V) by unfold a; fun_prop).eventually
      (gt_mem_nhds (by norm_num))
  have sp : ∀ᶠ v in 𝓝 (0 : V), spanX v ∈ Complex.slitPlane :=
    (show ContinuousAt spanX (0:V) by unfold spanX d m e₁ r a; fun_prop).eventually
      (Complex.isOpen_slitPlane.mem_nhds (by rw [span₀]; simpa using slit_real (show (0:ℝ) < 1/2 by norm_num)))
  have di : ∀ᶠ v in 𝓝 (0 : V), ∀ t ∈ closedBall (0:ℂ) (3/4),
      d v - t ∈ Complex.slitPlane ∧ goodOther v t := by
    refine nearby (isCompact_closedBall _ _) (fun y =>
      d y.1 - y.2 ∈ Complex.slitPlane ∧ goodOther y.1 y.2) ?_
    intro t ht
    have hc : ContinuousAt (fun y : V × ℂ => d y.1 - y.2) (0,t) := by
      unfold d m e₁; fun_prop
    exact (hc.eventually (Complex.isOpen_slitPlane.mem_nhds (in_disc t ht).1)).and
      (in_disc t ht).2.around
  have ci : ∀ᶠ v in 𝓝 (0 : V), ∀ u ∈ sphere (0:ℂ) (3/4),
      goodRoot v u ∧ 1 < ‖u + root v u‖ := by
    refine nearby (isCompact_sphere _ _) (fun y =>
      goodRoot y.1 y.2 ∧ 1 < ‖y.2 + root y.1 y.2‖) ?_
    intro u hu
    rw [mem_sphere, dist_zero_right] at hu
    have gu := goodRoot0 (show u ≠ 0 by intro h; simp [h] at hu; norm_num at hu)
    have hc := (continuousAt_snd.add (root_smooth gu).continuousAt).norm
    exact gu.around.and (hc.eventually (lt_mem_nhds (by
      change 1 < ‖u + root 0 u‖
      simp only [root_zero, ← two_mul, norm_mul, hu]; norm_num)))
  have sg : ∀ᶠ v in 𝓝 (0 : V), ∀ s ∈ Icc (0:ℝ) 1,
      goodRoot v (outerT v s) ∧ goodOther v (outerT v s) := by
    refine nearby (X := ℝ) isCompact_Icc (fun y => goodRoot y.1 (outerT y.1 y.2) ∧
      goodOther y.1 (outerT y.1 y.2)) ?_
    intro s hs
    have hc : ContinuousAt (fun y : V × ℝ => (y.1,outerT y.1 y.2)) (0,s) := by
      unfold outerT outerX spanX d r a m e₁; fun_prop
    exact hc.eventually ((in_seg hs).1.around.and (in_seg hs).2.around)
  have jo : ∀ᶠ v in 𝓝 (0 : V), root v (r v) + (1-a v)/2 ≠ 0 := by
    have h : ContinuousAt (fun v => root v (r v)) (0:V) :=
      (root_smooth (goodRoot0 (show r 0 ≠ 0 by norm_num))).continuousAt.comp (f := fun v => (v,r v)) (x := (0:V))
        (show ContinuousAt (fun v => (v,r v)) 0 by unfold r a; fun_prop)
    exact (h.add (show ContinuousAt (fun v => (1-a v)/2) 0 by unfold a; fun_prop)).eventually_ne
      (by norm_num [root_zero])
  filter_upwards [sm,sp,di,ci,sg,jo] with v h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

lemma safe0 : Safe 0 := safe_near.self_of_nhds

/-! ## Smoothness of the fixed-contour integrands -/

lemma profile_smooth (c₀ c₁ : ℂ) {v : V} (hv : Safe v)
    {u : ℂ} (hu : u ∈ closedBall (0:ℂ) (3/4)) :
    ContDiffAt ℂ 1 (fun z : V × ℂ => profile c₀ c₁ z.1 z.2) (v,u) := by
  obtain ⟨h1,h2⟩ := hv.disc u hu
  unfold profile
  apply ContDiffAt.div
  · unfold num m; fun_prop
  · refine ContDiffAt.mul (smooth_sqrt h1 ?_) (other_smooth h2)
    unfold d e₁ m; fun_prop
  · exact mul_ne_zero (sqrt_ne h1) h2.ne

lemma profile_hol (c₀ c₁ : ℂ) {v : V} (hv : Safe v) :
    DifferentiableOn ℂ (profile c₀ c₁ v) (closedBall 0 (3/4)) := by
  intro u hu
  exact (((profile_smooth c₀ c₁ hv hu).differentiableAt (by simp)).comp u
    (hasFDerivAt_prodMk_right v u).differentiableAt).differentiableWithinAt

lemma outer_smooth (c₀ c₁ : ℂ) {v : V} (hv : Safe v)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℂ 1 (fun z : V × ℂ => outer c₀ c₁ z.1 z.2) (v,s) := by
  obtain ⟨h1,h2⟩ := hv.seg s hs
  have hc : ContDiffAt ℂ 1 (fun z : V × ℂ => (z.1, outerT z.1 z.2)) (v,s) := by
    unfold outerT outerX spanX d m e₁ r a; fun_prop
  unfold outer
  apply ContDiffAt.div
  · have hsp : ContDiffAt ℂ 1 (fun z : V × ℂ => Complex.sqrt (spanX z.1)) (v,s) := by
      refine smooth_sqrt hv.span ?_
      unfold spanX d m e₁ r a; fun_prop
    refine ContDiffAt.mul (ContDiffAt.mul contDiffAt_const hsp) ?_
    unfold num outerX spanX d m e₁ r a; fun_prop
  · exact ((other_smooth h2).comp (v,(s:ℂ)) hc).mul ((root_smooth h1).comp (v,(s:ℂ)) hc)
  · exact mul_ne_zero h2.ne h1.ne

lemma ratio_slit {x y : ℂ} (hy : 1 < ‖y‖) (hx : ‖x‖ ≤ 1) :
    1 - x/y ∈ Complex.slitPlane := by
  apply slit_sub
  rw [norm_div, div_lt_one (by linarith : 0 < ‖y‖)]
  exact hx.trans_lt hy

lemma adjust_smooth {v : V} (hv : Safe v) {u : ℂ} (hu : u ∈ sphere (0:ℂ) (3/4)) :
    ContDiffAt ℂ 1 (fun z : V × ℂ => adjust z.1 z.2) (v,u) := by
  obtain ⟨hr,hR⟩ := hv.circle u hu
  have ne : u + root v u ≠ 0 := norm_pos_iff.mp (by linarith)
  have h : ContDiffAt ℂ 1 (fun z : V × ℂ => z.2 + root z.1 z.2) (v,u) :=
    contDiffAt_snd.add (root_smooth hr)
  apply ContDiffAt.sub
  · exact (Complex.contDiffAt_log (ratio_slit hR
      (show ‖a v‖ ≤ 1 by linarith [hv.small]))).comp (v,u)
      (contDiffAt_const.sub ((show ContDiffAt ℂ 1 (fun z : V × ℂ => a z.1) (v,u)
        by unfold a; fun_prop).div h ne))
  · exact (Complex.contDiffAt_log (ratio_slit hR
      (show ‖(1:ℂ)‖ ≤ 1 by simp))).comp (v,u)
      (contDiffAt_const.sub (contDiffAt_const.div h ne))

lemma quotient_smooth (c₀ c₁ : ℂ) {v : V} (hv : Safe v)
    {u : ℂ} (hu : u ∈ sphere (0:ℂ) (3/4)) :
    ContDiffAt ℂ 1 (fun z : V × ℂ => profile c₀ c₁ z.1 z.2 / root z.1 z.2) (v,u) :=
  (profile_smooth c₀ c₁ hv (sphere_subset_closedBall hu)).div
    (root_smooth (hv.circle u hu).1) (hv.circle u hu).1.ne

/-! ## Holomorphic dependence on parameters for compact integrals -/

lemma parameter_integral (F : V × ℂ → ℂ) {v : V} {γ w : ℝ → ℂ}
    {b' : ℝ} (hg : Continuous γ) (hw : Continuous w)
    (hf : ∀ s ∈ Icc (0:ℝ) b', ContDiffAt ℂ 1 F (v,γ s)) :
    DifferentiableAt ℂ (fun z => ∫ s in Icc (0:ℝ) b', w s * F (z,γ s)) v := by
  have he : ∀ᶠ z in 𝓝 v, ∀ s ∈ Icc (0:ℝ) b', ContDiffAt ℂ 1 F (z,γ s) := by
    refine nearby isCompact_Icc (fun y => ContDiffAt ℂ 1 F (y.1,γ y.2)) ?_
    intro s hs
    have hc : ContinuousAt (fun y : V × ℝ => (y.1, γ y.2)) (v,s) := by fun_prop
    exact hc.eventually ((hf s hs).eventually (by simp))
  obtain ⟨δ,hδ,hU⟩ := nhds_basis_closedBall.mem_iff.mp he
  let U := closedBall v δ
  let D := fun z s => w s • (fderiv ℂ F (z,γ s)).comp (ContinuousLinearMap.inl ℂ V ℂ)
  have dc (z : V) (hz : z ∈ U) (s : ℝ) (hs : s ∈ Icc (0:ℝ) b') :
      ContinuousAt (fun y : V × ℝ => D y.1 y.2) (z,s) := by
    have hc : ContinuousAt (fun y : V × ℝ => (y.1, γ y.2)) (z,s) := by fun_prop
    have hj : ContDiffAt ℂ 1 F (z,γ s) := hU hz s hs
    exact (hw.continuousAt.comp continuousAt_snd).smul
      (((hj.continuousAt_fderiv (by simp)).comp (f := fun y : V × ℝ => (y.1, γ y.2)) hc).clm_comp continuousAt_const)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall v δ).prod
    (isCompact_Icc (a := (0:ℝ)) (b := b'))).exists_bound_of_continuousOn
      (f := fun y => D y.1 y.2) (fun y hy => (dc y.1 hy.1 y.2 hy.2).continuousWithinAt)
  have hmeas (z : V) (hz : z ∈ U) :
      IntegrableOn (fun s => w s * F (z,γ s)) (Icc 0 b') := by
    apply ContinuousOn.integrableOn_Icc
    intro s hs
    have hj : ContDiffAt ℂ 1 F (z,γ s) := hU hz s hs
    have hc : ContinuousAt (fun t => (z, γ t)) s := by fun_prop
    exact (hw.continuousAt.mul (hj.continuousAt.comp (f := fun t => (z, γ t)) hc)).continuousWithinAt
  have hm : U ∈ 𝓝 v := closedBall_mem_nhds v hδ
  have hv : v ∈ U := mem_of_mem_nhds hm
  have dm : IntegrableOn (D v) (Icc 0 b') := by
    apply ContinuousOn.integrableOn_Icc
    intro s hs
    exact ((dc v hv s hs).comp (show ContinuousAt (fun t : ℝ => (v,t)) s by
      fun_prop)).continuousWithinAt
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (F := fun z s => w s * F (z,γ s)) (F' := D) (bound := fun _ => C) hm
    ?_ (hmeas v hv) dm.aestronglyMeasurable ?_ ?_ ?_).differentiableAt
  · filter_upwards [hm] with z hz using (hmeas z hz).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs z hz
    exact hC (z,s) ⟨hz,hs⟩
  · exact (continuousOn_const.integrableOn_Icc (f := fun _ => C))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs z hz
    have hj : ContDiffAt ℂ 1 F (z,γ s) := hU hz s hs
    exact (((hj.differentiableAt (by simp)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_left z (γ s))).const_mul (w s))

lemma on_circle (s : ℝ) : circleMap 0 (3/4) s ∈ sphere (0:ℂ) (3/4) :=
  circleMap_mem_sphere 0 (by norm_num) s

lemma d_circle : Continuous (deriv (circleMap 0 (3/4))) := by
  simp_rw [funext (deriv_circleMap 0 (3/4))]
  exact (continuous_circleMap _ _).mul continuous_const

lemma parameter_circle (F : V × ℂ → ℂ) {v : V}
    (hf : ∀ s ∈ sphere (0:ℂ) (3/4), ContDiffAt ℂ 1 F (v,s)) :
    DifferentiableAt ℂ (fun z => avg (fun u => F (z,u))) v := by
  simp only [avg, circleIntegral_def_Icc, smul_eq_mul]
  exact (parameter_integral F (continuous_circleMap _ _) d_circle
    (fun t _ => hf _ (on_circle t))).const_mul _

lemma holomorphic (c₀ c₁ : ℂ) {v : V} (hv : Safe v) :
    DifferentiableAt ℂ (regular c₀ c₁) v ∧ DifferentiableAt ℂ (residue c₀ c₁) v := by
  have ho := parameter_integral (fun z => outer c₀ c₁ z.1 z.2) Complex.continuous_ofReal
    (continuous_const (y := (1:ℂ))) (fun _ hs => outer_smooth c₀ c₁ hv hs)
  simp only [one_mul, integral_Icc_eq_integral_Ioc] at ho
  exact ⟨ho.add (parameter_circle (fun z => profile c₀ c₁ z.1 z.2 / root z.1 z.2 *
    adjust z.1 z.2) (fun _ hu => (quotient_smooth c₀ c₁ hv hu).mul (adjust_smooth hv hu))),
    parameter_circle (fun z => profile c₀ c₁ z.1 z.2 / root z.1 z.2)
      (fun _ hu => quotient_smooth c₀ c₁ hv hu)⟩

/-! ## Exchanging a Cauchy integral with a path integral -/

lemma avg_congr {f g : ℂ → ℂ} (h : EqOn f g (sphere (0:ℂ) (3/4))) :
    avg f = avg g := by
  unfold avg
  rw [circleIntegral.integral_congr (by norm_num) h]

lemma avg_mul_const (f : ℂ → ℂ) (k : ℂ) :
    avg (fun u => f u * k) = avg f * k := by
  simp only [avg, circleIntegral_def_Icc, smul_eq_mul, ← mul_assoc, integral_mul_const]

lemma avg_sub {f g : ℂ → ℂ} (hf : ContinuousOn f (sphere 0 (3/4)))
    (hg : ContinuousOn g (sphere 0 (3/4))) :
    avg (fun u => f u - g u) = avg f - avg g := by
  unfold avg
  rw [circleIntegral.integral_sub (hf.circleIntegrable (by norm_num))
    (hg.circleIntegrable (by norm_num)), mul_sub]

lemma cauchy {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 (3/4)))
    {x : ℂ} (hx : x ∈ ball (0:ℂ) (3/4)) :
    avg (fun u => f u / (u-x)) = f x := by
  have h := hf.circleIntegral_sub_inv_smul hx
  simp only [smul_eq_mul, mul_comm (_ - x)⁻¹, ← div_eq_mul_inv] at h
  unfold avg
  rw [h, inv_mul_cancel_left₀]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

lemma apart {u x : ℂ} (hu : u ∈ sphere (0:ℂ) (3/4)) (hx : x ∈ ball (0:ℂ) (3/4)) :
    u - x ≠ 0 := sub_ne_zero.mpr (by
      rintro rfl
      rw [mem_sphere] at hu
      exact (mem_ball.mp hx).ne hu)

lemma swap {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 (3/4)))
    {t : ℝ → ℂ} (ht : Continuous t)
    (hm : ∀ s ∈ Icc (0:ℝ) 1, t s ∈ ball (0:ℂ) (3/4)) (k : ℂ) :
    avg (fun u => f u * (∫ s in Ioc (0:ℝ) 1, k / (u - t s))) =
      k * ∫ s in Ioc (0:ℝ) 1, f (t s) := by
  let γ := circleMap 0 (3/4)
  let A := Icc (0:ℝ) (2*π)
  let B := Icc (0:ℝ) 1
  let H := fun (x s : ℝ) => deriv γ x * (f (γ x) * (k / (γ x - t s)))
  have hγ : Continuous γ := continuous_circleMap _ _
  have hc : Continuous (f ∘ γ) :=
    hf.continuousOn.comp_continuous hγ (fun x => sphere_subset_closedBall (on_circle x))
  have hi : Integrable (uncurry H) ((volume.restrict A).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    apply ContinuousOn.mul (d_circle.comp continuous_fst).continuousOn
    apply ContinuousOn.mul (hc.comp continuous_fst).continuousOn
    exact continuousOn_const.div ((hγ.comp continuous_fst).sub
      (ht.comp continuous_snd)).continuousOn (fun y hy => apart (on_circle y.1) (hm y.2 hy.2))
  have eq (s : ℝ) (hs : s ∈ B) :
      avg (fun u => f u * (k / (u - t s))) = k * f (t s) := by
    calc
      _ = avg (fun u => f u / (u-t s) * k) :=
        avg_congr (fun u _ => by ring)
      _ = _ := by rw [avg_mul_const, cauchy hf (hm s hs), mul_comm]
  rw [← integral_Icc_eq_integral_Ioc]
  simp_rw [← integral_Icc_eq_integral_Ioc, avg, circleIntegral_def_Icc, smul_eq_mul,
    ← integral_const_mul]
  rw [integral_integral_swap (f := fun x s => (2 * (π:ℂ) * Complex.I)⁻¹ * H x s)
    (hi.const_mul _)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  simpa only [avg, circleIntegral_def_Icc, smul_eq_mul, ← integral_const_mul] using eq s hs

/-! ## Bounds along the path from h to 1 -/

section

lemma integrate {P f : ℝ → ℂ} (hc : ContinuousOn f (Icc 0 1))
    (hp : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt P (f s) s) :
    (∫ s in Ioc (0:ℝ) 1, f s) = P 1 - P 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rwa [uIcc_of_le zero_le_one]
  · apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le zero_le_one]

lemma log_deriv {f : ℝ → ℂ} {s : ℝ} {d' : ℂ} (hf : HasDerivAt f d' s)
    (hs : f s ∈ Complex.slitPlane) :
    HasDerivAt (fun s => Complex.log (f s)) (d' / f s) s := by
  simpa [div_eq_mul_inv, mul_comm, Function.comp_def] using! (Complex.hasDerivAt_log hs).comp s hf

lemma of_deriv (s : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 s := by
  simpa using (hasDerivAt_id' (s:ℂ)).comp_ofReal

@[simp] lemma rad_zero {h : ℂ} (hh : h ≠ 0) : radial h 0 = h := by
  simp [radial, Complex.exp_log hh]

@[simp] lemma rad_one (h : ℂ) : radial h 1 = 1 := by simp [radial]

lemma rad_ne (h : ℂ) (s : ℝ) : radial h s ≠ 0 := Complex.exp_ne_zero _

lemma rad_deriv (h : ℂ) (s : ℝ) :
    HasDerivAt (radial h) (-Complex.log h * radial h s) s := by
  convert (((of_deriv s).const_sub 1).mul_const (Complex.log h)).cexp using 1
  all_goals (unfold radial; ring)

lemma rad_cont (h : ℂ) : Continuous (radial h) :=
  continuous_iff_continuousAt.mpr fun s => (rad_deriv h s).continuousAt

lemma tip_cont (v : V) (h : ℂ) : Continuous (tipT v h) :=
  ((rad_cont h).add (continuous_const.div (rad_cont h) (rad_ne h))).div_const _

structure Sheet (v : V) (h : ℂ) : Prop extends Safe v where
  nz : h ≠ 0
  sq : h^2 = a v

variable {v : V} {h : ℂ} {s : ℝ}

lemma Sheet.tiny (S : Sheet v h) : ‖h‖ < 1/4 := by
  have h1 := S.small
  rw [← S.sq, norm_pow] at h1
  nlinarith

lemma rad_norm (h : ℂ) (s : ℝ) :
    ‖radial h s‖ = Real.exp ((1-s) * Real.log ‖h‖) := by
  simp [radial, Complex.norm_exp, Complex.mul_re, Complex.log_re]

lemma Sheet.lower (S : Sheet v h) (hs : 0 < s) : ‖h‖ < ‖radial h s‖ := by
  have hp := norm_pos_iff.mpr S.nz
  have h1 := Real.log_neg hp (show ‖h‖ < 1 by linarith [S.tiny])
  rw [rad_norm, ← Real.log_lt_iff_lt_exp hp]
  nlinarith

lemma Sheet.rad_bounds (S : Sheet v h) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖radial h s‖ ≤ 1 ∧ ‖a v / radial h s‖ ≤ ‖h‖ := by
  have hp := norm_pos_iff.mpr S.nz
  have h1 := Real.log_neg hp (show ‖h‖ < 1 by linarith [S.tiny])
  constructor
  · rw [rad_norm, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) h1.le
  · rw [norm_div, ← S.sq, norm_pow, div_le_iff₀ (norm_pos_iff.mpr (rad_ne _ _)), pow_two]
    apply mul_le_mul_of_nonneg_left _ hp.le
    rcases hs.1.eq_or_lt with rfl|hp'
    · simp [rad_zero S.nz]
    · exact (S.lower hp').le

lemma Sheet.inside (S : Sheet v h) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    tipT v h s ∈ ball (0:ℂ) (3/4) := by
  rw [mem_ball, dist_zero_right, tipT, norm_div]
  norm_num
  obtain ⟨h1,h2⟩ := S.rad_bounds hs
  linarith [norm_add_le (radial h s) (a v / radial h s), S.tiny]

end

/-! ## Exact primitive for the transformed Cauchy kernel -/

section

variable {v : V} {h u : ℂ}

lemma inverse_deriv (v : V) (h : ℂ) (s : ℝ) :
    HasDerivAt (fun t => a v / radial h t) (Complex.log h * (a v / radial h s)) s := by
  have hd := (hasDerivAt_const s (a v)).div (rad_deriv h s) (rad_ne h s)
  rw [show (0 * radial h s - a v * (-Complex.log h * radial h s)) / radial h s ^ 2 =
    Complex.log h * (a v / radial h s) by have := rad_ne h s; field_simp; ring] at hd
  exact hd

lemma kernel_algebra (x y u D L : ℂ) (hs : D^2 = u^2-x*y)
    (hd : D ≠ 0) (hr : u+D ≠ 0) (ha : 1 - y/(u+D) ≠ 0)
    (hb : 1 - x/(u+D) ≠ 0) (hc : u - (x+y)/2 ≠ 0) :
    (-L + (-(L*y/(u+D))) / (1-y/(u+D)) -
      (-(-L*x/(u+D))) / (1-x/(u+D))) / D = -L / (u - (x+y)/2) := by
  have h₁ : u+D-y ≠ 0 := by
    intro h; apply ha; rw [← sub_eq_zero.mp h, div_self hr, sub_self]
  have h₂ : u+D-x ≠ 0 := by
    intro h; apply hb; rw [← sub_eq_zero.mp h, div_self hr, sub_self]
  rw [show 1-y/(u+D) = (u+D-y)/(u+D) by rw [sub_div, div_self hr],
    show 1-x/(u+D) = (u+D-x)/(u+D) by rw [sub_div, div_self hr] ]
  rw [div_eq_div_iff hd hc]
  field_simp
  ring_nf
  rw [show D^3 = (u^2-x*y) * D by rw [← hs]; ring, hs]
  ring

def cPrimitive (v : V) (h u : ℂ) (s : ℝ) : ℂ :=
  ((1 - (s:ℂ)) * Complex.log h +
    Complex.log (1 - a v / radial h s / (u + root v u)) -
    Complex.log (1 - radial h s / (u + root v u))) / root v u

lemma kernel_deriv (S : Sheet v h) (hu : u ∈ sphere (0:ℂ) (3/4))
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (cPrimitive v h u) (-Complex.log h / (u - tipT v h s)) s := by
  obtain ⟨hr,hR⟩ := S.circle u hu
  have hsl := S.rad_bounds hs
  have h1 := ratio_slit hR (hsl.2.trans (show ‖h‖ ≤ 1 by linarith [S.tiny]))
  have h2 := ratio_slit hR hsl.1
  have hsq : root v u ^ 2 = u^2 - radial h s * (a v / radial h s) := by
    rw [root_sq v hr.1, mul_div_cancel₀ _ (rad_ne _ _)]
  have h₁ := log_deriv (((inverse_deriv v h s).div_const (u + root v u)).const_sub 1) h1
  have h₂ := log_deriv (((rad_deriv h s).div_const (u + root v u)).const_sub 1) h2
  have h₃ := ((of_deriv s).const_sub 1).mul_const (Complex.log h)
  rw [neg_one_mul] at h₃
  have hp := ((h₃.add h₁).sub h₂).div_const (root v u)
  have hk := kernel_algebra _ _ _ _ (Complex.log h) hsq hr.ne (norm_pos_iff.mp (by linarith))
    (Complex.slitPlane_ne_zero h1) (Complex.slitPlane_ne_zero h2) (apart hu (S.inside s hs))
  rw [← show -Complex.log h / (u - tipT v h s) = _ from hk.symm] at hp
  exact hp

end

/-! ## Isolation of the logarithm -/

lemma kernel_integral {v : V} {h u : ℂ} (S : Sheet v h)
    (hu : u ∈ sphere (0:ℂ) (3/4)) :
    (∫ s in Ioc (0:ℝ) 1, -Complex.log h / (u - tipT v h s)) =
      (adjust v u - Complex.log h) / root v u := by
  rw [integrate _ (kernel_deriv S hu)]
  · have hv : a v / h = h := by rw [← S.sq, pow_two, mul_div_cancel_right₀ _ S.nz]
    simp [cPrimitive, adjust, rad_zero S.nz, hv]
    ring
  · exact continuousOn_const.div (continuous_const.sub (tip_cont v h)).continuousOn
      (fun s hs => apart hu (S.inside s hs))

lemma split_tip (c₀ c₁ : ℂ) {v : V} {h : ℂ} (S : Sheet v h) :
    -Complex.log h * (∫ s in Ioc (0:ℝ) 1, profile c₀ c₁ v (tipT v h s)) =
    avg (fun u => profile c₀ c₁ v u / root v u * adjust v u) -
      residue c₀ c₁ v * Complex.log h := by
  have q : ContinuousOn (fun u => profile c₀ c₁ v u / root v u)
      (sphere (0:ℂ) (3/4)) := by
    intro u hu
    exact ((quotient_smooth c₀ c₁ S.toSafe hu).continuousAt.comp
      (f := fun s => (v,s)) (by fun_prop)).continuousWithinAt
  have r' : ContinuousOn (adjust v) (sphere 0 (3/4)) := by
    intro u hu
    exact ((adjust_smooth S.toSafe hu).continuousAt.comp
      (f := fun s => (v,s)) (by fun_prop)).continuousWithinAt
  rw [← swap (profile_hol c₀ c₁ S.toSafe) (tip_cont v h) S.inside, residue,
    ← avg_mul_const, ← avg_sub (f := fun u => profile c₀ c₁ v u / root v u * adjust v u)
      (g := fun u => profile c₀ c₁ v u / root v u * Complex.log h) (q.mul r') (q.mul continuousOn_const)]
  apply avg_congr
  intro u hu
  dsimp only
  rw [kernel_integral S hu]
  ring

/-! ## Matching the two arcs and verifying the sextic -/

section

variable {v : V} {h : ℂ}

lemma outer_deriv (v : V) (s : ℝ) :
    HasDerivAt (fun t : ℝ => outerX v t) (2 * spanX v * (s:ℂ)) s := by
  have h := (((of_deriv s).mul (of_deriv s)).const_mul (spanX v)).const_add (e₁ v)
  simpa [outerX, pow_two, two_mul, mul_add, add_mul] using h

lemma tip_deriv (v : V) (h : ℂ) (s : ℝ) :
    HasDerivAt (tipX v h) (Complex.log h * ((radial h s - a v / radial h s)/2)) s := by
  have hd := (((rad_deriv h s).add (inverse_deriv v h s)).div_const 2).const_sub (m v)
  rw [show -((-Complex.log h * radial h s + Complex.log h * (a v / radial h s)) / 2) =
      Complex.log h * ((radial h s - a v / radial h s)/2) by ring] at hd
  exact hd

lemma outer_end (v : V) : outerT v 1 = r v := by
  unfold outerT outerX spanX d; ring

lemma tip_end (v : V) (h : ℂ) : tipT v h 1 = r v := by simp [tipT, r]

lemma Safe.at_end (hv : Safe v) : root v (r v) = (1-a v)/2 := by
  have hne : r v ≠ 0 := by
    simpa [outer_end] using (hv.seg 1 (by simp)).1.1
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (root v (r v) - (1-a v)/2) *
      (root v (r v) + (1-a v)/2) = 0 by
    rw [mul_comm, ← sq_sub_sq, root_sq v hne]; unfold r; ring)).resolve_right hv.join

lemma Sheet.begin_tip (S : Sheet v h) : tipX v h 0 = m v - h := by
  have hv : a v / h = h := by rw [← S.sq, pow_two, mul_div_cancel_right₀ _ S.nz]
  simp [tipX, tipT, rad_zero S.nz, hv]

lemma match_x (v : V) (h : ℂ) : outerX v 1 = tipX v h 1 := by
  rw [tipX, tip_end, ← outer_end, outerT]; ring

lemma match_y (hv : Safe v) (h : ℂ) : outerY v 1 = tipY v h 1 := by
  simp [outerY, tipY, outer_end, tip_end, hv.at_end, spanX]

lemma sq_y (v : V) (x t c y : ℂ) (ht : t = m v - x) (hc : c^2 = x - e₁ v)
    (hy : y^2 = t^2 - a v) :
    (Complex.I * c * other v t * y)^2 = sextic v x := by
  rw [mul_pow, mul_pow, mul_pow, Complex.I_sq, hc, other_sq, hy, ht]
  unfold sextic a
  ring

lemma outer_square (hv : Safe v) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    outerY v s ^ 2 = sextic v (outerX v s) := by
  apply sq_y _ _ _ _ _ rfl _ (root_sq v (hv.seg s hs).1.1)
  rw [mul_pow, sqrt_sq, outerX]; ring

lemma tip_square (v : V) (h : ℂ) (s : ℝ) :
    tipY v h s ^ 2 = sextic v (tipX v h s) := by
  apply sq_y _ _ (tipT v h s)
  · unfold tipX; ring
  · rw [sqrt_sq, tipX, d]; ring
  · unfold tipT; have := rad_ne h s; field_simp; ring

end

/-! ## Continuity and nonvanishing on the open arcs -/

section

variable {v : V} {h : ℂ}

lemma Sheet.tip_good (S : Sheet v h) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    d v - tipT v h s ∈ Complex.slitPlane ∧ goodOther v (tipT v h s) :=
  S.disc _ (ball_subset_closedBall (S.inside s hs))

lemma Sheet.no_tip_zero (S : Sheet v h) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    (radial h s - a v / radial h s)/2 ≠ 0 := by
  have he : radial h s ≠ a v / radial h s :=
    fun h' => ((S.rad_bounds (Ioc_subset_Icc_self hs)).2.trans_lt
      (S.lower hs.1)).ne (congrArg norm h'.symm)
  exact div_ne_zero (sub_ne_zero.mpr he) (by norm_num)

lemma real_ne {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) : (s:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hs.1.ne'

lemma outer_branch (hv : Safe v) :
    branch v (fun s => outerX v s) (fun s => outerY v s) := by
  refine ⟨fun s _ => (outer_deriv v s).differentiableAt.differentiableWithinAt, ?_,
    outer_square hv, ?_⟩
  · intro s hs
    obtain ⟨hr,ho⟩ := hv.seg s hs
    have ht : ContinuousAt (fun t : ℝ => (v,outerT v t)) s := by
      unfold outerT outerX; fun_prop
    exact (((continuousAt_const.mul (continuousAt_const.mul
      Complex.continuous_ofReal.continuousAt)).mul
      ((other_smooth ho).continuousAt.comp (f := fun t : ℝ => (v,outerT v t)) ht)).mul
      ((root_smooth hr).continuousAt.comp (f := fun t : ℝ => (v,outerT v t)) ht)).continuousWithinAt
  · intro s hs
    obtain ⟨hr,ho⟩ := hv.seg s (Ioc_subset_Icc_self hs)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (mul_ne_zero (sqrt_ne hv.span) (real_ne hs))) ho.ne) hr.ne

lemma tip_branch (S : Sheet v h) : branch v (tipX v h) (tipY v h) := by
  refine ⟨fun s _ => (tip_deriv v h s).differentiableAt.differentiableWithinAt,
    ?_, fun s _ => tip_square v h s, ?_⟩
  · intro s hs
    obtain ⟨hr,ho⟩ := S.tip_good hs
    have h1 : ContinuousAt (fun t => Complex.sqrt (d v - tipT v h t)) s :=
      (csmooth hr).continuousAt.comp (f := fun t => d v - tipT v h t)
        (continuousAt_const.sub (tip_cont v h).continuousAt)
    have h2 : ContinuousAt (fun t => other v (tipT v h t)) s :=
      (other_smooth ho).continuousAt.comp (f := fun t => (v,tipT v h t))
        (continuousAt_const.prodMk_nhds (tip_cont v h).continuousAt)
    exact (((continuousAt_const.mul h1).mul h2).mul (((rad_cont h).sub
      (continuous_const.div (rad_cont h) (rad_ne h))).div_const _).continuousAt).continuousWithinAt
  · intro s hs
    obtain ⟨hr,ho⟩ := S.tip_good (Ioc_subset_Icc_self hs)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (sqrt_ne hr)) ho.ne)
      (S.no_tip_zero hs)

end

/-! ## The two pulled-back differentials and the period identity -/

section

variable {v : V} {h : ℂ}

lemma outer_value (c₀ c₁ : ℂ) (hv : Safe v) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    Complex.I * pull c₀ c₁ v (fun t => outerX v t) (fun t => outerY v t) s =
      outer c₀ c₁ v s := by
  obtain ⟨hr,ho⟩ := hv.seg s (Ioc_subset_Icc_self hs)
  have hI := Complex.I_ne_zero
  have hx := sqrt_ne hv.span
  have hn := real_ne hs
  have hu := hr.ne
  have hw := ho.ne
  unfold pull
  rw [(outer_deriv v s).deriv]
  simp only [outerY, outer]
  field_simp
  rw [sqrt_sq]

lemma tip_value (c₀ c₁ : ℂ) (S : Sheet v h) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    Complex.I * pull c₀ c₁ v (tipX v h) (tipY v h) s =
      Complex.log h * profile c₀ c₁ v (tipT v h s) := by
  obtain ⟨hr,ho⟩ := S.tip_good (Ioc_subset_Icc_self hs)
  have hI := Complex.I_ne_zero
  have hx := sqrt_ne hr
  have hu := S.no_tip_zero hs
  have hw := ho.ne
  unfold pull
  rw [(tip_deriv v h s).deriv, tipY, profile, tipX]
  generalize (radial h s - a v / radial h s) / 2 = y at hu ⊢
  field_simp

lemma pull_check {f g : ℝ → ℂ} (hc : ContinuousOn g (Icc 0 1))
    (he : ∀ s ∈ Ioc (0:ℝ) 1, Complex.I * f s = g s) :
    IntegrableOn f (Ioc 0 1) ∧
      Complex.I * (∫ s in Ioc (0:ℝ) 1, f s) = ∫ s in Ioc (0:ℝ) 1, g s := by
  constructor
  · have hi : IntegrableOn (fun s => Complex.I⁻¹ * g s) (Ioc 0 1) :=
      (continuousOn_const.mul hc).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    apply hi.congr_fun _ measurableSet_Ioc
    intro s hs
    change Complex.I⁻¹ * g s = _
    rw [← he s hs, inv_mul_cancel_left₀ Complex.I_ne_zero]
  · rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc he

lemma full_path (c₀ c₁ : ℂ) (S : Sheet v h) :
    pathOK c₀ c₁ v h ∧
    Complex.I * period c₀ c₁ v h = regular c₀ c₁ v - residue c₀ c₁ v * Complex.log h := by
  have ho : ContinuousOn (fun s : ℝ => outer c₀ c₁ v s) (Icc 0 1) := by
    intro s hs
    exact ((outer_smooth c₀ c₁ S.toSafe hs).continuousAt.comp
      (f := fun t : ℝ => (v,(t:ℂ))) (by fun_prop)).continuousWithinAt
  have ht : ContinuousOn (fun s => Complex.log h * profile c₀ c₁ v (tipT v h s))
      (Icc 0 1) := continuousOn_const.mul ((profile_hol c₀ c₁ S.toSafe).continuousOn.comp
        (tip_cont v h).continuousOn (fun s hs => ball_subset_closedBall (S.inside s hs)))
  obtain ⟨io,eo⟩ := pull_check ho (fun _ hs => outer_value c₀ c₁ S.toSafe hs)
  obtain ⟨it,et⟩ := pull_check ht (fun _ hs => tip_value c₀ c₁ S hs)
  constructor
  · exact ⟨by simp [outerX], S.begin_tip, by simpa using match_x v h,
      by simpa using match_y S.toSafe h, outer_branch S.toSafe, tip_branch S, io, it⟩
  · rw [period, mul_sub, eo, et, integral_const_mul, regular, add_sub_assoc,
      ← split_tip c₀ c₁ S, neg_mul, sub_eq_add_neg]

end

/-! ## Evaluation at the central parameter -/

lemma other_base (x : ℝ) (hx : 0 ≤ x) :
    other 0 x = Complex.sqrt (3+(x:ℂ)) * (2+x) := by
  have h1 := sqrt_of_sq (show 0 ≤ 2+x by linarith)
  push_cast at h1
  simp only [other, e₆₀, b₀, m₀, Prod.snd_zero, zero_div, add_zero]
  rw [show (2:ℂ) - -1 = 3 by norm_num, show (1:ℂ) - -1 = 2 by norm_num, h1]

lemma base_residue (c₀ c₁ : ℂ) : residue c₀ c₁ 0 = (c₀-3) / (2 * Complex.sqrt 3) := by
  have hc := cauchy (profile_hol c₀ c₁ safe0) (mem_ball_self (x := (0:ℂ))
    (by norm_num : (0:ℝ) < 3/4))
  simp only [sub_zero] at hc
  have ho : other 0 0 = Complex.sqrt 3 * 2 := by simpa using other_base 0 le_rfl
  simp only [residue, root_zero]
  rw [hc, profile, sub_zero, sub_zero, ho]
  simp [num]
  ring

def g (u : ℂ) := -3 * (1 + u) * (2 + u) / (Complex.sqrt (1-u) * other 0 u)

lemma g_hol : DifferentiableOn ℂ g (closedBall 0 (3/4)) := by
  intro u hu
  obtain ⟨h1,h2⟩ := in_disc u hu
  rw [d₀] at h1
  have ho : DifferentiableAt ℂ (other 0) u :=
    ((other_smooth h2).differentiableAt (by simp)).comp u
      (hasFDerivAt_prodMk_right 0 u).differentiableAt
  have hs : DifferentiableAt ℂ (fun z => Complex.sqrt (1-z)) u :=
    ((csmooth h1).differentiableAt (by simp)).comp u
      (show DifferentiableAt ℂ (fun z => 1-z) u by fun_prop)
  exact (DifferentiableAt.div (c := fun z => -3 * (1 + z) * (2 + z)) (by fun_prop)
    (hs.mul ho) (mul_ne_zero (sqrt_ne h1) h2.ne)).differentiableWithinAt

lemma zero_profile (c₁ u : ℂ) : profile 3 c₁ 0 u = u * g u := by
  simp [profile, num, g]; ring

lemma sqrt_deriv {f : ℝ → ℂ} {s : ℝ} {d' : ℂ} (hf : HasDerivAt f d' s)
    (hs : f s ∈ Complex.slitPlane) :
    HasDerivAt (fun s => Complex.sqrt (f s)) (d' / (2 * Complex.sqrt (f s))) s := by
  have he := (Complex.hasDerivAt_sqrt hs).comp s hf
  rw [neg_div, Complex.cpow_neg] at he
  rw [show d' / (2 * Complex.sqrt (f s)) = ((f s)^(1/2:ℂ))⁻¹ / 2 * d' by
    rw [one_div (2:ℂ)]; unfold Complex.sqrt; ring]
  exact he

/-! ## The finite correction becomes an ordinary integral over [0,1/2] -/

lemma half_in (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    (s:ℂ)/2 ∈ ball (0:ℂ) (3/4) := by
  rw [mem_ball, dist_zero_right, norm_div, Complex.norm_of_nonneg hs.1]
  norm_num; linarith [hs.2]

lemma half_kernel {u : ℂ} (hu : u ∈ sphere (0:ℂ) (3/4)) :
    (∫ s in Ioc (0:ℝ) 1, (1/2:ℂ) / (u - (s:ℂ)/2)) = adjust 0 u := by
  have h : 1 < ‖u+u‖ := by simpa [root_zero] using (safe0.circle u hu).2
  have hu' : u ≠ 0 := (safe0.circle u hu).1.1
  let P := fun s : ℝ => -Complex.log (1-(s:ℂ)/(u+u))
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt P ((1/2:ℂ)/(u-(s:ℂ)/2)) s := by
    have hn := ratio_slit h (show ‖(s:ℂ)‖ ≤ 1 by
      rw [Complex.norm_of_nonneg hs.1]; exact hs.2)
    have hd := (log_deriv (((of_deriv s).div_const (u+u)).const_sub 1) hn).neg
    have h1 : u + u ≠ 0 := norm_pos_iff.mp (by linarith)
    have h2 := Complex.slitPlane_ne_zero hn
    have h3 := apart hu (half_in s hs)
    rw [show -(-(1 / (u + u)) / (1 - (s:ℂ)/(u + u))) =
        (1/2:ℂ)/(u-(s:ℂ)/2) by field_simp; ring] at hd
    exact hd
  rw [integrate _ hp]
  · simp [P, adjust, root_zero]
  · exact continuousOn_const.div
      (continuous_const.sub (Complex.continuous_ofReal.div_const _)).continuousOn
      (fun s hs => apart hu (half_in s hs))

lemma half_path (c₁ : ℂ) :
    avg (fun u => profile 3 c₁ 0 u / root 0 u * adjust 0 u) =
      (1/2:ℂ) * ∫ s in Ioc (0:ℝ) 1, g ((s:ℂ)/2) := by
  rw [← swap g_hol (Complex.continuous_ofReal.div_const _) half_in]
  apply avg_congr
  intro u hu
  dsimp only
  rw [half_kernel hu, zero_profile, root_zero, mul_div_cancel_left₀ _ (safe0.circle u hu).1.1]

/-! ## Evaluation of the two elementary primitives -/

def lowerP (s : ℝ) :=
  3 * Complex.sqrt (1-(s:ℂ)/2) * Complex.sqrt (3+(s:ℂ)/2)

lemma lower_algebra (x : ℝ) (hx : 0 ≤ x) (hu : x < 1) :
    3 * (-(1 / 2) / (2 * Complex.sqrt (1-(x:ℂ)))) * Complex.sqrt (3+x)
    + 3 * Complex.sqrt (1-x) * (1 / 2 / (2 * Complex.sqrt (3+x))) =
    (1/2:ℂ) * g x := by
  have hn := sqrt_ne (show 1-(x:ℂ) ∈ Complex.slitPlane by
    simpa using slit_real (sub_pos.mpr hu))
  have hm := sqrt_ne (show 3+(x:ℂ) ∈ Complex.slitPlane by
    simpa using slit_real (show 0 < 3+x by linarith))
  have h2 : 2+(x:ℂ) ≠ 0 := by exact_mod_cast (show 2+x ≠ 0 by linarith)
  rw [g, other_base x hx]
  field_simp
  simp only [sqrt_sq]
  ring

lemma lower_deriv (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt lowerP ((1/2:ℂ) * g ((s:ℂ)/2)) s := by
  have hx : 0 ≤ s/2 := by linarith [hs.1]
  have hu : s/2 < 1 := by linarith [hs.2]
  have h1 : 1-(s:ℂ)/2 ∈ Complex.slitPlane := by
    simpa using slit_real (sub_pos.mpr hu)
  have h2 : 3+(s:ℂ)/2 ∈ Complex.slitPlane := by
    simpa using slit_real (show 0 < 3+s/2 by linarith)
  have hd := (of_deriv s).div_const 2
  have hp := ((sqrt_deriv (hd.const_sub 1) h1).const_mul 3).mul
    (sqrt_deriv (hd.const_add 3) h2)
  have eq := lower_algebra _ hx hu
  push_cast at eq
  rw [← eq]
  exact hp

lemma lower_value :
    (1/2:ℂ) * (∫ s in Ioc (0:ℝ) 1, g ((s:ℂ)/2)) =
      3 * Complex.sqrt (1/2) * Complex.sqrt (3+1/2) - 3 * Complex.sqrt 3 := by
  rw [← integral_const_mul, integrate _ lower_deriv]
  · simp [lowerP]; norm_num
  · exact continuousOn_const.mul (g_hol.continuousOn.comp
      (Complex.continuous_ofReal.div_const _).continuousOn (fun s hs =>
        ball_subset_closedBall (half_in s hs)))

def upperP (s : ℝ) :=
  -3 * Complex.sqrt (1/2) * (s:ℂ) * Complex.sqrt (3 + (1-(s:ℂ)^2/2))

lemma outer_base (c₁ : ℂ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    outer 3 c₁ 0 s = -6 * Complex.sqrt (1/2) * (1 + outerT 0 s) /
      Complex.sqrt (3 + outerT 0 s) := by
  let t := 1-s^2/2
  have ht : 0 < t := by unfold t; nlinarith [hs.1,hs.2]
  have he : outerT 0 s = (t:ℂ) := by simp [ot₀,t]
  have hX : outerX 0 s = -1 - (t:ℂ) := by rw [← he, outerT, m₀]; ring
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have ht'' : 2 + (t:ℂ) ≠ 0 := by exact_mod_cast (show 2+t ≠ 0 by linarith)
  have hr := sqrt_ne (show 3+(t:ℂ) ∈ Complex.slitPlane by
    simpa using slit_real (show 0 < 3+t by linarith))
  rw [outer, root_zero, he, other_base _ ht.le, span₀, hX]
  simp only [num, Prod.fst_zero, Prod.snd_zero, add_zero, mul_zero]
  field_simp
  ring

lemma upper_deriv (c₁ : ℂ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt upperP (outer 3 c₁ 0 s) s := by
  have hx : 3 + (1-(s:ℂ)^2/2) ∈ Complex.slitPlane := by
    simpa using slit_real (show 0 < 3 + (1-s^2/2) by nlinarith [hs.1,hs.2])
  have hn := sqrt_ne hx
  have hd := ((((of_deriv s).pow 2).div_const 2).const_sub 1).const_add 3
  have hp := ((of_deriv s).const_mul (-3 * Complex.sqrt (1/2))).mul (sqrt_deriv hd hx)
  rw [outer_base c₁ s hs, ot₀]
  convert hp using 1
  all_goals try rfl
  · simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp
    rw [sqrt_sq]
    ring

lemma upper_value (c₁ : ℂ) :
    (∫ s in Ioc (0:ℝ) 1, outer 3 c₁ 0 s) =
      -3 * Complex.sqrt (1/2) * Complex.sqrt (3+1/2) := by
  rw [integrate _ (upper_deriv c₁)]
  · norm_num [upperP]
  · intro s hs
    exact ((outer_smooth 3 c₁ safe0 hs).continuousAt.comp
      (f := fun t : ℝ => ((0:V),(t:ℂ))) (by fun_prop)).continuousWithinAt

lemma base_regular (c₁ : ℂ) : regular 3 c₁ 0 = -3 * Complex.sqrt 3 := by
  rw [regular, upper_value, half_path, lower_value]; ring

end

end OMA.S_mo_499712

open OMA.S_mo_499712

theorem OMA.solution : type_of% @OMA.S_mo_499712.main := by
  intro c₀ c₁
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp safe_near
  refine ⟨ε,hε, ?_, ?_, base_residue c₀ c₁, base_regular c₁, ?_⟩
  · exact fun _ hv => (holomorphic c₀ c₁ (h hv)).1.differentiableWithinAt
  · exact fun _ hv => (holomorphic c₀ c₁ (h hv)).2.differentiableWithinAt
  · exact fun _ hv _ hn hs => full_path c₀ c₁ ⟨h hv,hn,hs⟩
