import OMAStatements.S_mo_511764
import Mathlib

-- Credit: @mjkang-estrella (Codex)

/-!
A Euclidean argument for the conformal Riesz measure estimate.
For context, see Shiguang Ma, "Cohn-Vossen theory for locally conformally
flat manifolds", arXiv:2606.13979. Here we work entirely with the given
quadratic form. Its radial component controls the loss of angular symmetry
of the log scale factor. A localized divergence identity converts this to
smallness of the normalized mass of the negative Laplacian off the origin.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff ENNReal Interval RealInnerProductSpace Laplacian Topology
open OMA.S_mo_511764
namespace ConformalMass
variable {n : ℕ} {w u : Space n → ℝ}

def frame (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

def grad (w : Space n → ℝ) : Space n → Space n := gradient w

def divg (v : Space n → Space n) (x : Space n) : ℝ :=
  ∑ i, ⟪fderiv ℝ v x (frame n i), frame n i⟫

def F (w : Space n → ℝ) (x : Space n) := -divg (grad w) x

def H (w : Space n → ℝ) (x v : Space n) := ⟪fderiv ℝ (grad w) x v, v⟫

def Q (w : Space n → ℝ) (x v : Space n) :=
  ‖v‖^2 * F w x - (n-2:ℝ) * H w x v

structure Good (w : Space n → ℝ) : Prop where
  dim : 3 ≤ n
  smooth : ContDiff ℝ 2 w
  ric : ∀ x v, (n-2:ℝ)*(‖v‖^2*‖grad w x‖^2 - ⟪grad w x, v⟫^2) ≤ Q w x v

lemma grad_dot (w : Space n → ℝ) (x v : Space n) :
    ⟪grad w x, v⟫ = fderiv ℝ w x v := inner_gradient_left

lemma grad_norm (w : Space n → ℝ) (x : Space n) :
    ‖grad w x‖ = ‖fderiv ℝ w x‖ := (InnerProductSpace.toDual ℝ (Space n)).symm.norm_map _

lemma cgrad (hw : ContDiff ℝ 2 w) : ContDiff ℝ 1 (grad w) :=
  (InnerProductSpace.toDual ℝ (Space n)).symm.toContinuousLinearEquiv.contDiff.comp
    (hw.fderiv_right (by norm_num))

lemma dgrad (hw : ContDiff ℝ 2 w) : Differentiable ℝ (grad w) :=
  (cgrad hw).differentiable one_ne_zero

lemma hess (hw : ContDiff ℝ 2 w) (x v : Space n) :
    H w x v = iteratedFDeriv ℝ 2 w x ![v,v] := by
  have he : (fun z => ⟪grad w z,v⟫) = (fun z => fderiv ℝ w z v) := funext fun z => grad_dot w z v
  have h₁ := fderiv_inner_apply ℝ (dgrad hw x) (differentiableAt_const (c := v)) v
  change fderiv ℝ (fun z => ⟪grad w z,v⟫) x v = _ at h₁
  rw [he, fderiv_clm_apply (((hw.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero) x)
    (differentiableAt_const (c := v))] at h₁
  rw [iteratedFDeriv_two_apply]
  simpa [H] using h₁.symm

lemma lap (hw : ContDiff ℝ 2 w) (x : Space n) : (Δ w) x = -F w x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w (frame n)]
  simp only [F, divg, neg_neg]
  exact Finset.sum_congr rfl fun i _ => (hess hw x _).symm

lemma Good.nd (h : Good w) : 3 ≤ (n:ℝ) := by exact_mod_cast h.dim

lemma Good.trace (h : Good w) (x : Space n) :
    (n-2:ℝ) * ‖grad w x‖^2 ≤ 2 * F w x := by
  have hc := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.ric x (frame n i))
  have hs : ∑ i, H w x (frame n i) = -F w x := by simp [F,divg,H]
  simp only [Q, OrthonormalBasis.norm_eq_one, one_pow, one_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, OrthonormalBasis.sum_sq_inner_left, hs,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)-1 by linarith [h.nd])
  linarith only [hc]

lemma Good.g2 (h : Good w) (x : Space n) : ‖grad w x‖^2 ≤ 2 * F w x := by
  nlinarith only [h.nd, h.trace x, sq_nonneg ‖grad w x‖]

lemma Good.fnn (h : Good w) (x : Space n) : 0 ≤ F w x := by nlinarith only [h.g2 x]

lemma sqdot (x y : Space n) : ⟪x,y⟫^2 ≤ ‖y‖^2 * ‖x‖^2 := by
  rw [mul_comm, ← mul_pow]
  exact sq_le_sq.mpr ((abs_real_inner_le_norm x y).trans (le_abs_self _))

lemma Good.qnn (h : Good w) (x v : Space n) : 0 ≤ Q w x v :=
  (mul_nonneg (by linarith [h.nd]) (sub_nonneg.mpr (sqdot _ _))).trans (h.ric _ _)

lemma cdiv {v : Space n → Space n} (hv : ContDiff ℝ 1 v) : Continuous (divg v) := by
  unfold divg
  have hd := hv.continuous_fderiv one_ne_zero
  fun_prop

lemma Good.cf (h : Good w) : Continuous (F w) := (cdiv (cgrad h.smooth)).neg

lemma Good.cg (h : Good w) : Continuous (grad w) := (cgrad h.smooth).continuous

lemma Good.ch (h : Good w) : Continuous (fun z : Space n × Space n => H w z.1 z.2) := by
  have h' := (cgrad h.smooth).continuous_fderiv one_ne_zero
  unfold H
  fun_prop

lemma Good.cq (h : Good w) : Continuous (fun z : Space n × Space n => Q w z.1 z.2) :=
  (continuous_snd.norm.pow 2 |>.mul (h.cf.comp continuous_fst)).sub (continuous_const.mul h.ch)

lemma div_sub {v z : Space n → Space n} (hv : Differentiable ℝ v)
    (hz : Differentiable ℝ z) (x : Space n) :
    divg (fun y => v y - z y) x = divg v x - divg z x := by
  simp only [divg, fderiv_fun_sub (hv x) (hz x), sub_apply,
    inner_sub_left, Finset.sum_sub_distrib]

lemma div_id (x : Space n) : divg (fun z => z) x = (n:ℝ) := by
  simp [divg]

lemma div_smul {v : Space n → Space n} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (x : Space n) :
    divg (fun y => u y • v y) x = u x * divg v x + fderiv ℝ u x (v x) := by
  simp only [divg, fderiv_fun_smul (hu x) (hv x), add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
    real_inner_smul_left, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  simp_rw [← grad_dot]
  simpa only [real_inner_comm (v x)] using (frame n).sum_inner_mul_inner (grad u x) (v x)

def density (c : ℝ) (w : Space n → ℝ) (x : Space n) := Real.exp (c * w x)

lemma ddensity (c : ℝ) (hw : Differentiable ℝ w) (x v : Space n) :
    fderiv ℝ (density c w) x v = c * density c w x * ⟪grad w x, v⟫ := by
  unfold density
  rw [(((hw x).hasFDerivAt.const_mul c).exp).fderiv, grad_dot]
  simp [mul_assoc, mul_left_comm]

lemma gdensity (c : ℝ) (hw : Differentiable ℝ w) :
    grad (density c w) = (fun x => (c * density c w x) • grad w x) := by
  funext x
  apply ext_inner_right ℝ
  intro v
  rw [grad_dot, ddensity c hw, real_inner_smul_left]

lemma hdensity (c : ℝ) (hw : ContDiff ℝ 2 w) (x v : Space n) :
    H (density c w) x v = c * density c w x * H w x v +
      c ^ 2 * density c w x * ⟪grad w x, v⟫^2 := by
  have hd := hw.differentiable (by norm_num)
  have hf : Differentiable ℝ (density c w) := by unfold density; fun_prop
  have he : Differentiable ℝ (fun z => c * density c w z) := by fun_prop
  unfold H
  rw [gdensity c hd, fderiv_fun_smul (he x) (dgrad hw x), fderiv_const_mul (hf x)]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_left, real_inner_smul_left, smul_eq_mul,
    ddensity c hd]
  ring

lemma fdensity (c : ℝ) (hw : ContDiff ℝ 2 w) (x : Space n) :
    F (density c w) x = c * density c w x * F w x -
      c ^ 2 * density c w x * ‖grad w x‖^2 := by
  have hd := hw.differentiable (by norm_num)
  have hf : Differentiable ℝ (density c w) := by unfold density; fun_prop
  have he : Differentiable ℝ (fun z => c * density c w z) := by fun_prop
  unfold F
  rw [gdensity c hd, div_smul he (dgrad hw), fderiv_const_mul (hf x)]
  simp only [smul_apply, smul_eq_mul, ddensity c hd, real_inner_self_eq_norm_sq]
  ring

lemma density_good (hn : 3 ≤ n) (hw : ContDiff ℝ 2 w)
    (hr : NonnegativeRicci (density ((n-2:ℝ)/2) w)) : Good w := by
  refine ⟨hn,hw,?_⟩
  intro x v
  let c := (n-2:ℝ)/2
  have hc : 0 < c := by
    unfold c
    have : 3 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  have hd := hw.differentiable (by norm_num)
  have hf : ContDiff ℝ 2 (density c w) := by unfold density; fun_prop
  have h := hr x v
  change 0 ≤ -((n : ℝ) - 2) * density c w x * iteratedFDeriv ℝ 2 (density c w) x ![v,v] + _ -
    (density c w x * (Δ (density c w)) x + ‖fderiv ℝ (density c w) x‖^2) * ‖v‖^2 at h
  rw [← hess hf, lap hf, hdensity c hw, fdensity c hw, ddensity c hd,
    ← grad_norm, gdensity c hd, norm_smul, Real.norm_eq_abs, mul_pow |c * density c w x|, sq_abs] at h
  have hp : 0 < density c w x := Real.exp_pos _
  apply le_of_mul_le_mul_left _ (show 0 < c * density c w x ^ 2 by positivity)
  unfold Q
  dsimp [c] at h ⊢
  linarith only [h]

lemma mass_le (h : Good w) (x : Space n) :
    let u := density ((n-2:ℝ)/2) w
    u x * (-(Δ u) x) ≤ ((n-2:ℝ)/2) * density (n-2) w x * F w x := by
  let c := ((n-2:ℝ)/2)
  have hf : ContDiff ℝ 2 (density c w) := by
    have := h.smooth
    unfold density
    fun_prop
  have he : density (n-2) w x = (density c w x)^2 := by
    unfold density
    rw [sq, ← Real.exp_add]
    congr 1
    unfold c
    ring
  dsimp only
  rw [lap hf, neg_neg, fdensity c h.smooth, he]
  change density c w x * (c * _ * _ - c^2 * _ * _) ≤ c * _ * _
  nlinarith only [show 0 ≤ c^2 * (density c w x)^2 * ‖grad w x‖^2 by positivity]

def zoom (w : Space n → ℝ) (x : Space n) (r : ℝ) (y : Space n) :=
  w (x + r • y)

lemma zoom_g (h : Good w) (x : Space n) (r : ℝ) :
    grad (zoom w x r) = fun y => r • grad w (x + r • y) := by
  funext y
  apply ext_inner_right ℝ
  intro v
  rw [grad_dot, real_inner_smul_left, grad_dot]
  unfold zoom
  rw [fderiv_fun_comp _ ((h.smooth.differentiable (by norm_num)) _)
    (by fun_prop : DifferentiableAt ℝ (fun z : Space n => x + r • z) y),
    fderiv_const_add, fderiv_fun_const_smul differentiableAt_fun_id]
  simp

lemma zoom_H (h : Good w) (x : Space n) (r : ℝ) (y v : Space n) :
    H (zoom w x r) y v = r^2 * H w (x + r • y) v := by
  unfold H
  have hf : DifferentiableAt ℝ (fun z : Space n => x + r • z) y := by fun_prop
  have hg := dgrad h.smooth
  rw [zoom_g h, fderiv_fun_const_smul (show DifferentiableAt ℝ (fun z => grad w (x + r • z)) y from (hg _).comp y hf),
    fderiv_fun_comp _ (hg _) hf, fderiv_const_add, fderiv_fun_const_smul differentiableAt_fun_id]
  simp [real_inner_smul_left, sq, mul_assoc]

lemma zoom_F (h : Good w) (x : Space n) (r : ℝ) (y : Space n) :
    F (zoom w x r) y = r^2 * F w (x + r • y) := by
  change -(∑ i, H (zoom w x r) y (frame n i)) = r^2 * -(∑ i, H w (x + r • y) (frame n i))
  simp_rw [zoom_H h, ← Finset.mul_sum, mul_neg]

lemma zoom_Q (h : Good w) (x : Space n) (r : ℝ) (y v : Space n) :
    Q (zoom w x r) y v = r^2 * Q w (x + r • y) v := by
  unfold Q
  rw [zoom_H h, zoom_F h]
  ring

lemma Good.zoomGood (h : Good w) (x : Space n) (r : ℝ) : Good (zoom w x r) := by
  refine ⟨h.dim, ?_, fun y v => ?_⟩
  · have := h.smooth
    unfold zoom
    fun_prop
  · rw [zoom_Q h, zoom_g h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h.ric (x + r • y) v) (sq_nonneg r))
    ring

def tang (w : Space n → ℝ) (x : Space n) :=
  ‖x‖^2 • grad w x - ⟪grad w x,x⟫ • x

lemma Good.ct (h : Good w) : ContDiff ℝ 1 (tang w) := by
  have hg := cgrad h.smooth
  exact ((contDiff_id.norm_sq ℝ).smul hg).sub ((hg.inner ℝ contDiff_id).smul contDiff_id)

lemma tang_dot (w : Space n → ℝ) (x : Space n) : ⟪x,tang w x⟫ = 0 := by
  simp [tang, inner_sub_right, real_inner_smul_right, real_inner_comm (grad w x),
    mul_comm]

lemma Good.tang_sq (h : Good w) (x : Space n) :
    ‖tang w x‖^2 ≤ ‖x‖^2 * Q w x x := by
  have ha : ‖x‖^2*‖grad w x‖^2 - ⟪grad w x,x⟫^2 ≤ Q w x x := by
    refine le_trans ?_ (h.ric x x)
    nlinarith [h.nd, sqdot (grad w x) x]
  rw [← real_inner_self_eq_norm_sq, show ⟪tang w x,tang w x⟫ = ‖x‖^2 *
      (‖x‖^2*‖grad w x‖^2 - ⟪grad w x,x⟫^2) by
    have hd := tang_dot w x
    unfold tang at hd
    rw [show tang w x = ‖x‖^2 • grad w x - ⟪grad w x,x⟫ • x from rfl,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, hd]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring]
  exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)

lemma tang_div (h : Good w) (x : Space n) :
    divg (tang w) x = -(‖x‖^2 * F w x) - H w x x - (n-1:ℝ)*⟪grad w x,x⟫ := by
  have hg := dgrad h.smooth
  have hn : Differentiable ℝ (fun z : Space n => ‖z‖^2) := differentiable_id.norm_sq ℝ
  have hp : Differentiable ℝ (fun z : Space n => ⟪grad w z,z⟫) := hg.inner ℝ differentiable_id
  unfold tang
  rw [div_sub (hn.fun_smul hg) (hp.fun_smul differentiable_fun_id), div_smul hn hg, div_smul hp differentiable_fun_id,
    fderiv_norm_sq_apply, fderiv_inner_apply ℝ (hg x) differentiableAt_fun_id]
  simp only [div_id, fderiv_fun_id, ContinuousLinearMap.id_apply, add_apply, innerSL_apply_apply,
    two_smul, real_inner_comm (grad w x)]
  unfold H F
  ring

lemma q_identity (h : Good w) (x : Space n) :
    Q w x x = (n-1:ℝ) * (‖x‖^2 * F w x) + (n-2:ℝ) * divg (tang w) x +
      (n-1:ℝ) * (n-2:ℝ) * ⟪grad w x,x⟫ := by
  rw [tang_div h]
  unfold Q
  ring

/-- A compact test of class C¹. -/
structure Test (u : Space n → ℝ) : Prop where
  cd : ContDiff ℝ 1 u
  cs : HasCompactSupport u

lemma Test.c (h : Test u) : Continuous u := h.cd.continuous
lemma Test.d (h : Test u) : Differentiable ℝ u := h.cd.differentiable one_ne_zero
lemma Test.i (h : Test u) : Integrable u := h.c.integrable_of_hasCompactSupport h.cs
lemma Test.cder (h : Test u) : Continuous (fderiv ℝ u) :=
  h.cd.continuous_fderiv one_ne_zero

lemma Test.im (h : Test u) {f : Space n → ℝ} (hf : Continuous f) :
    Integrable (fun x => u x * f x) :=
  (h.c.mul hf).integrable_of_hasCompactSupport (h.cs.mul_right (f' := f))

lemma Test.tm (h : Test u) {f : Space n → ℝ} (hf : ContDiff ℝ 1 f) :
    Test (fun x => u x * f x) := ⟨h.cd.mul hf, h.cs.mul_right (f' := f)⟩

lemma Test.idv (h : Test u) {v : Space n → Space n} (hv : Continuous v) :
    Integrable (fun x => fderiv ℝ u x (v x)) := by
  refine (h.cder.clm_apply hv).integrable_of_hasCompactSupport ?_
  exact HasCompactSupport.of_support_subset_isCompact (h.cs.fderiv ℝ)
    (fun x hx => subset_tsupport _ (show x ∈ Function.support (fderiv ℝ u) from fun he =>
      hx (by change fderiv ℝ u x (v x) = 0; rw [he]; rfl)))

lemma Test.zero (h : Test u) (v : Space n) : (∫ x, fderiv ℝ u x v) = 0 := by
  have hi := h.idv (continuous_const (y := v))
  have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := u) (v := v)
    (by simp) (by simpa using hi) (by simpa using h.i)
    (fun _ _ => differentiableAt_const _) (fun x _ => h.d x)
  simpa using hb

lemma zero_div {v : Space n → Space n} (hv : ContDiff ℝ 1 v) (hs : HasCompactSupport v) :
    (∫ x, divg v x) = 0 := by
  let z (i : Fin n) (x : Space n) := ⟪v x, frame n i⟫
  have ht (i : Fin n) : Test (z i) :=
    ⟨hv.inner ℝ contDiff_const, hs.comp_left (g := fun a => ⟪a,frame n i⟫) (by simp)⟩
  have he (x : Space n) : divg v x = ∑ i, fderiv ℝ (z i) x (frame n i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold z
    rw [fderiv_inner_apply ℝ (hv.differentiable one_ne_zero x) (differentiableAt_const _)]
    simp
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (ht i).idv (continuous_const (y := frame n i)))]
  exact Finset.sum_eq_zero (fun i _ => (ht i).zero _)

lemma ibp (h : Test u) {v : Space n → Space n} (hv : ContDiff ℝ 1 v) :
    (∫ x, u x * divg v x) = -∫ x, fderiv ℝ u x (v x) := by
  have hz := zero_div (h.cd.smul hv) (h.cs.smul_right (f' := v))
  change (∫ x, divg (fun z => u z • v z) x) = 0 at hz
  simp_rw [div_smul h.d (hv.differentiable one_ne_zero)] at hz
  rw [integral_add (h.im (cdiv hv)) (h.idv hv.continuous)] at hz
  linarith

lemma ibpF (h : Test u) (hw : Good w) :
    (∫ x, u x * F w x) = ∫ x, fderiv ℝ u x (grad w x) := by
  simp only [F, mul_neg, integral_neg, ibp h (cgrad hw.smooth), neg_neg]

def ramp (k : ℕ) (t : ℝ) := (max t 0)^k

lemma dramp (k : ℕ) (t : ℝ) :
    HasDerivAt (ramp (k+2)) (((k:ℝ)+2) * ramp (k+1) t) t := by
  have hi := (hasDerivAt_id' t).pow (k+2)
  have hz := hasDerivAt_const t (0:ℝ)
  simp only [Nat.cast_add, Nat.cast_ofNat, show k + 2 - 1 = k+1 by omega, mul_one] at hi
  rcases lt_trichotomy t 0 with hn|he|hp
  · simp only [ramp, max_eq_right hn.le, zero_pow (Nat.succ_ne_zero _), mul_zero]
    refine hz.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hn] with x hx
    simp [ramp, max_eq_right (le_of_lt hx)]
  · subst t
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0:ℝ))]
    simp only [ramp, max_self, zero_pow (Nat.succ_ne_zero _), mul_zero] at hi ⊢
    apply HasDerivWithinAt.union
    · apply hz.hasDerivWithinAt.congr
      · exact fun x hx => by simp [ramp, max_eq_right (show x ≤ 0 from hx)]
      · simp [ramp]
    · apply hi.hasDerivWithinAt.congr
      · exact fun x hx => by simp [ramp, max_eq_left (show 0 ≤ x from hx)]
      · simp [ramp]
  · simp only [ramp, max_eq_left hp.le]
    refine hi.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hp] with x hx
    simp [ramp, max_eq_left (le_of_lt hx)]

lemma cramp (k : ℕ) : ContDiff ℝ 1 (ramp (k+2)) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (dramp k t).differentiableAt, ?_⟩
  rw [show deriv (ramp (k+2)) = fun t => ((k:ℝ)+2) * ramp (k+1) t from
    funext fun t => (dramp k t).deriv]
  unfold ramp
  fun_prop

def K (k : ℕ) (x : Space n) := ramp k (1 - ‖x‖^2)

lemma knn (k : ℕ) (x : Space n) : 0 ≤ K k x :=
  pow_nonneg (le_max_right _ _) _

lemma kle (k : ℕ) (x : Space n) : K k x ≤ 1 :=
  pow_le_one₀ (le_max_right _ _) (max_le (by nlinarith) zero_le_one)

lemma kzero {x : Space n} {k : ℕ} (hk : 0 < k) (hx : 1 ≤ ‖x‖) : K k x = 0 := by
  simp [K, ramp, max_eq_right (show 1-‖x‖^2 ≤ 0 by nlinarith), hk.ne']

lemma ktest (n k : ℕ) : Test (K (n := n) (k+2)) := by
  refine ⟨(cramp k).comp (contDiff_const.sub (contDiff_id.norm_sq ℝ)), ?_⟩
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space n) 1)
  intro x hx
  simp only [mem_closedBall, dist_zero_right, not_le] at hx
  exact kzero (by omega) hx.le

lemma dk (k : ℕ) (x v : Space n) :
    fderiv ℝ (K (k+2)) x v = -2 * ((k:ℝ)+2) * K (k+1) x * ⟪x,v⟫ := by
  have hd : DifferentiableAt ℝ (fun z : Space n => 1-‖z‖^2) x :=
    (differentiable_id.norm_sq ℝ).differentiableAt.const_sub _
  have he := (dramp k _).comp_hasFDerivAt x hd.hasFDerivAt
  change fderiv ℝ (ramp (k+2) ∘ fun z : Space n => 1-‖z‖^2) x v = _
  rw [he.fderiv, fderiv_const_sub, fderiv_norm_sq_apply]
  simp only [smul_apply, neg_apply, smul_eq_mul, two_smul, innerSL_apply_apply, add_apply, K]
  ring

lemma dk2 (x v : Space n) : fderiv ℝ (K 2) x v = -4 * K 1 x * ⟪x,v⟫ := by
  rw [dk 0]; norm_num

lemma dk3 (x v : Space n) : fderiv ℝ (K 3) x v = -6 * K 2 x * ⟪x,v⟫ := by
  rw [dk 1]; norm_num

lemma kc (k : ℕ) : Continuous (K (n := n) k) := by unfold K ramp; fun_prop

lemma khalf {x : Space n} (hx : ‖x‖ ≤ 1/2) : 1/2 ≤ K 2 x := by
  have : 3/4 ≤ max (1-‖x‖^2) 0 := le_max_of_le_left (by nlinarith [norm_nonneg x])
  unfold K ramp
  nlinarith

def rad (w : Space n → ℝ) (y : Space n) := ⟪grad w y,y⟫
def quad (w : Space n → ℝ) (y : Space n) := Q w y y
def second (w : Space n → ℝ) (y : Space n) := H w y y

lemma Good.cr (h : Good w) : Continuous (rad w) := h.cg.inner continuous_id
lemma Good.csecond (h : Good w) : Continuous (second w) := h.ch.comp (continuous_id.prodMk continuous_id)

lemma Good.cquad (h : Good w) : Continuous (quad w) := by
  have hc : Continuous (fun y : Space n => ‖y‖^2) := by fun_prop
  exact (hc.mul h.cf).sub (continuous_const.mul h.csecond)

lemma kt2 (n : ℕ) : Test (K (n := n) 2) := ktest n 0
lemma kt3 (n : ℕ) : Test (K (n := n) 3) := ktest n 1

def Z (n : ℕ) := ∫ y : Space n, K 2 y
def mean (w : Space n → ℝ) := (∫ y, K 2 y * w y) / Z n
def rise (w : Space n → ℝ) := -(∫ y, K 2 y * rad w y) / Z n
def mass (w : Space n → ℝ) := ∫ y, K 3 y * F w y

lemma zpos (n : ℕ) : 0 < Z n :=
  integral_pos_of_integrable_nonneg_nonzero (kc _) (kt2 n).i (knn _)
    (x := 0) (by norm_num [K,ramp])

lemma mass_eq (h : Good w) : mass w = 6 * Z n * rise w := by
  have he (x : Space n) : fderiv ℝ (K 3) x (grad w x) = -6 * (K 2 x * rad w x) := by
    rw [dk3, real_inner_comm (grad w x), rad, mul_assoc]
  unfold mass rise
  rw [ibpF (kt3 n) h]
  simp_rw [he]
  rw [integral_const_mul]
  field_simp [(zpos n).ne']

lemma Good.rnn (h : Good w) : 0 ≤ rise w := by
  have hm : 0 ≤ mass w := integral_nonneg fun y => mul_nonneg (knn _ _) (h.fnn _)
  rw [mass_eq h] at hm
  exact nonneg_of_mul_nonneg_right hm (by have := zpos n; positivity)

lemma iq (h : Good w) : (∫ y, K 2 y * quad w y) =
    -((n:ℝ)-1) * (∫ y, K 2 y * (second w y + rad w y)) := by
  have ht := kt2 n
  have he : (∫ y, K 2 y * divg (tang w) y) = 0 := by
    rw [ibp ht h.ct]
    simp_rw [dk2, tang_dot, mul_zero]
    simp
  have hi := ht.im (cdiv h.ct)
  have hj := (ht.im (h.csecond.add h.cr)).const_mul (-((n:ℝ)-1))
  have hh := integral_add hi.neg hj
  simp only [Pi.neg_apply, Pi.add_apply, integral_neg, he, neg_zero, zero_add, integral_const_mul] at hh
  refine Eq.trans ?_ hh
  congr 1
  funext y
  simp only [tang_div h, quad, Q, second, rad]
  ring

def J (n : ℕ) := ∫ y : Space n, K 1 y
lemma jnn (n : ℕ) : 0 ≤ J n := integral_nonneg (knn _)

lemma ki (n : ℕ) : Integrable (K (n:=n) 1) := by
  refine (kc 1).integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_closedBall (0 : Space n) 1) ?_)
  intro x hx
  simp only [mem_closedBall, dist_zero_right, not_le] at hx
  exact kzero (by omega) hx.le

lemma mass_bd (h : Good w) : mass w ≤ 72 * J n := by
  have hp (y : Space n) : -12 * (K 2 y * rad w y) ≤ K 3 y * F w y + 72 * K 1 y := by
    by_cases hy : 1 ≤ ‖y‖
    · simp [kzero (k:=1) (by norm_num) hy, kzero (k:=2) (by norm_num) hy,
        kzero (k:=3) (by norm_num) hy]
    have hr : rad w y ^ 2 ≤ 2 * F w y := by
      refine (sqdot _ _).trans (le_trans ?_ (h.g2 y))
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg y])
    have he : -12*(K 1 y*rad w y) ≤ (K 1 y)^2 * F w y + 72 := by
      nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (K 1 y)), sq_nonneg (K 1 y*rad w y+12)]
    have hi := mul_le_mul_of_nonneg_left he (knn 1 y)
    unfold K ramp at *
    linarith only [hi]
  have hi := integral_mono (((kt2 n).im h.cr).const_mul (-12))
    (((kt3 n).im h.cf).add ((ki n).const_mul 72)) hp
  simp only [Pi.add_apply] at hi
  rw [integral_add ((kt3 n).im h.cf) ((ki n).const_mul 72), integral_const_mul,
    integral_const_mul] at hi
  change -12 * (∫ y, K 2 y * rad w y) ≤ mass w + 72 * J n at hi
  have hm := mass_eq h
  unfold rise at hm
  field_simp [(zpos n).ne'] at hm
  linarith

def budget (n : ℕ) := 12 * J n / Z n

lemma budget_nn (n : ℕ) : 0 ≤ budget n :=
  div_nonneg (mul_nonneg (by norm_num) (jnn n)) (zpos n).le

lemma Good.rbd (h : Good w) : rise w ≤ budget n := by
  rw [budget, le_div_iff₀ (zpos n)]
  linarith only [mass_eq h, mass_bd h]

/-- Differentiation under a compactly supported weight. -/
lemma intDer {f g : ℝ → Space n → ℝ} (ht : Test u)
    (hf : ∀ s, Continuous (f s)) (hg : Continuous (fun p : ℝ × Space n => g p.1 p.2))
    (hd : ∀ y s, HasDerivAt (fun r => f r y) (g s y) s) (s : ℝ) :
    HasDerivAt (fun r => ∫ y, u y * f r y) (∫ y, u y * g s y) s := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := s-1) (b := s+1)).prod ht.cs).exists_bound_of_continuousOn
    hg.continuousOn
  have hgc : Continuous (g s) := hg.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun t y => u y * f t y) (F' := fun t y => u y * g t y)
    (bound := fun y => ‖u y‖ * C) (Icc_mem_nhds (by linarith : s-1 < s) (by linarith : s < s+1))
    (.of_forall fun t => (ht.c.mul (hf t)).aestronglyMeasurable) (ht.im (hf s))
    (ht.c.mul hgc).aestronglyMeasurable (.of_forall ?_) (ht.i.norm.mul_const _)
    (.of_forall fun y t _ => (hd y t).const_mul _)).2
  intro y t h
  rw [norm_mul]
  by_cases hy : u y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_left (hC (t,y) ⟨h, subset_tsupport _ hy⟩) (norm_nonneg _)

lemma dline (x y : Space n) (s : ℝ) : HasDerivAt (fun t => x + t • y) y s := by
  simpa only [one_smul] using ((hasDerivAt_id' s).smul_const y).const_add x

lemma Good.cw (h : Good w) : Continuous w := h.smooth.continuous

lemma Good.dw (h : Good w) : Differentiable ℝ w := h.smooth.differentiable (by norm_num)

lemma line_w (h : Good w) (x y : Space n) (s : ℝ) :
    HasDerivAt (fun t => w (x+t • y)) ⟪grad w (x+s • y),y⟫ s := by
  rw [grad_dot]
  exact (h.dw _).hasFDerivAt.comp_hasDerivAt s (dline x y s)

lemma line_g (h : Good w) (x y : Space n) (s : ℝ) :
    HasDerivAt (fun t => ⟪grad w (x+t • y),y⟫) (H w (x+s • y) y) s := by
  have hd := (dgrad h.smooth _).hasFDerivAt.comp_hasDerivAt s (dline x y s)
  simpa only [Function.comp_apply, inner_zero_right, zero_add, H] using
    (hd.inner ℝ (hasDerivAt_const s y))

def coord (w : Space n → ℝ) (x : Space n) (s : ℝ) :=
  (∫ y, K 2 y * ⟪grad w (x+s • y),y⟫) / Z n

def mu (w : Space n → ℝ) (x : Space n) (s : ℝ) := mean (zoom w x s)
def ar (w : Space n → ℝ) (x : Space n) (s : ℝ) := rise (zoom w x s)
def dq (w : Space n → ℝ) (x : Space n) (s : ℝ) :=
  (∫ y, K 2 y * quad (zoom w x s) y) / (((n:ℝ)-1) * Z n)

lemma dmu (h : Good w) (x : Space n) (s : ℝ) :
    HasDerivAt (mu w x) (coord w x s) s := by
  have hw := h.cw
  have hg := h.cg
  exact (intDer (f := zoom w x) (g := fun s y => ⟪grad w (x+s • y),y⟫)
    (kt2 n) (fun s => by unfold zoom; fun_prop) (by fun_prop) (line_w h x) s).div_const _

lemma dcoord (h : Good w) (x : Space n) (s : ℝ) :
    HasDerivAt (coord w x) ((∫ y, K 2 y * H w (x+s • y) y) / Z n) s := by
  have hg := h.cg
  have hh : Continuous (fun p : ℝ × Space n => H w (x + p.1 • p.2) p.2) :=
    h.ch.comp (show Continuous (fun p : ℝ × Space n => (x+p.1 • p.2,p.2)) by fun_prop)
  exact (intDer (f := fun s y => ⟪grad w (x+s • y),y⟫)
    (g := fun s y => H w (x+s • y) y) (kt2 n) (fun s => by fun_prop) hh (line_g h x) s).div_const _

lemma ar_eq (h : Good w) (x : Space n) (s : ℝ) :
    ar w x s = -s * coord w x s := by
  unfold ar rise coord rad
  simp_rw [zoom_g h, real_inner_smul_left, mul_left_comm (K 2 _) s]
  rw [integral_const_mul]
  ring

lemma dq_eq (h : Good w) (x : Space n) (s : ℝ) :
    dq w x s = -s * coord w x s - s^2 * ((∫ y, K 2 y * H w (x+s • y) y) / Z n) := by
  have hc : Continuous (fun y => H w (x+s • y) y) :=
    h.ch.comp (show Continuous (fun y : Space n => (x+s • y,y)) by fun_prop)
  have hg := h.cg
  have hh : Continuous (fun y => ⟪grad w (x+s • y),y⟫) := by fun_prop
  unfold dq coord
  rw [iq (h.zoomGood x s)]
  simp_rw [second, rad, zoom_H h, zoom_g h, real_inner_smul_left, mul_add,
    mul_left_comm (K 2 _) (s^2), mul_left_comm (K 2 _) s]
  rw [integral_add (((kt2 n).im hc).const_mul _) (((kt2 n).im hh).const_mul _),
    integral_const_mul, integral_const_mul]
  field_simp [(zpos n).ne', show (n:ℝ)-1 ≠ 0 by linarith [h.nd] ]
  ring

lemma dar (h : Good w) (x : Space n) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (ar w x) (dq w x s / s) s := by
  have he : ar w x = fun r => -r * coord w x r := funext (ar_eq h x)
  rw [he, dq_eq h]
  have hd := (hasDerivAt_id' s).neg.mul (dcoord h x s)
  rw [show (-s * coord w x s - s^2 * ((∫ y, K 2 y * H w (x+s • y) y) / Z n)) / s =
    -(1:ℝ) * coord w x s + (-s) * ((∫ y, K 2 y * H w (x+s • y) y) / Z n)
    by field_simp; ring]
  exact hd

lemma mu_zero (w : Space n → ℝ) (x : Space n) : mu w x 0 = w x := by
  unfold mu mean zoom
  simp only [zero_smul, add_zero, integral_mul_const]
  exact mul_div_cancel_left₀ _ (zpos n).ne'

lemma mu_one (w : Space n → ℝ) : mu w 0 1 = mean w := by
  simp [mu, show zoom w 0 1 = w from by funext y; simp [zoom] ]

lemma zoom_twice (w : Space n → ℝ) (x : Space n) (r s : ℝ) :
    zoom (zoom w x r) 0 s = zoom w x (r*s) := by
  funext y
  simp [zoom, mul_smul]

lemma cmu (h : Good w) (x : Space n) : Continuous (mu w x) :=
  continuous_iff_continuousAt.mpr fun s => (dmu h x s).continuousAt

lemma mu_anti (h : Good w) (x : Space n) : AntitoneOn (mu w x) (Ici 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ)) (cmu h x).continuousOn
    (f' := coord w x) (fun s _ => (dmu h x s).hasDerivWithinAt)
  rw [interior_Ici]
  intro t ht
  have hr : 0 ≤ ar w x t := (h.zoomGood x t).rnn
  rw [ar_eq h] at hr
  exact nonpos_of_mul_nonneg_right hr (neg_neg_of_pos (show 0 < t from ht))

lemma mu_le (h : Good w) (x : Space n) {s : ℝ} (hs : 0 ≤ s) : mu w x s ≤ w x := by
  simpa only [mu_zero] using mu_anti h x (mem_Ici.mpr (le_refl (0:ℝ))) hs hs

lemma dq_nn (h : Good w) (x : Space n) (s : ℝ) : 0 ≤ dq w x s :=
  div_nonneg (integral_nonneg fun y => mul_nonneg (knn _ _) ((h.zoomGood x s).qnn _ _))
    (mul_nonneg (by linarith [h.nd]) (zpos n).le)

lemma da_on (h : Good w) (x : Space n) : DifferentiableOn ℝ (ar w x) (Ioi 0) :=
  fun _ ht => (dar h x ht).differentiableAt.differentiableWithinAt

lemma ar_mono (h : Good w) (x : Space n) : MonotoneOn (ar w x) (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ)) (da_on h x).continuousOn
    ((da_on h x).mono interior_subset) ?_
  rw [interior_Ioi]
  intro s hs
  have hs' : 0 < s := hs
  rw [(dar h x hs').deriv]
  exact div_nonneg (dq_nn h _ _) hs'.le

lemma mu_log (h : Good w) (x : Space n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    mu w x a ≤ mu w x b + ar w x b * (Real.log b - Real.log a) := by
  have hb := ha.trans_le hab
  let f := fun t => mu w x t + ar w x b * Real.log t
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (coord w x t + ar w x b * t⁻¹) t :=
    (dmu h x t).add ((Real.hasDerivAt_log ht.ne').const_mul _)
  have ht : MonotoneOn f (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t h' => (hd t (ha.trans_le h'.1)).continuousAt.continuousWithinAt)
      (f' := fun t => coord w x t + ar w x b * t⁻¹)
      (fun t h' => (hd t (ha.trans_le (interior_subset h').1)).hasDerivWithinAt) ?_
    intro t h'
    have hmem : t ∈ Icc a b := interior_subset h'
    have hp := ha.trans_le hmem.1
    have hr := ar_mono h x hp hb hmem.2
    rw [ar_eq h x t] at hr
    apply nonneg_of_mul_nonneg_right _ hp
    rw [mul_comm t, add_mul, mul_assoc, inv_mul_cancel₀ hp.ne']
    linarith
  have hi := ht (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  unfold f at hi
  linarith

lemma cheap_scale (h : Good w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ s ∈ Ioo (16:ℝ) 32, dq (zoom w 0 R) 0 s ≤ ε := by
  let S := ar w 0 '' Ioi (0:ℝ)
  have hs : S.Nonempty := ⟨ar w 0 1, 1, by norm_num, rfl⟩
  have hb : BddAbove S := by
    refine ⟨budget n, ?_⟩
    rintro _ ⟨r,_,rfl⟩
    exact (h.zoomGood _ _).rbd
  obtain ⟨_,⟨t,ht,rfl⟩,hlt⟩ := exists_lt_of_lt_csSup hs (sub_lt_self _ (half_pos he))
  filter_upwards [eventually_ge_atTop t] with R hR
  have ht' : 0 < t := ht
  have hr := ht'.trans_le hR
  have h' := h.zoomGood 0 R
  have ho : Icc (16:ℝ) 32 ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le (by norm_num) hx.1
  obtain ⟨s,hs',heq⟩ := exists_hasDerivAt_eq_slope _ (fun s => dq (zoom w 0 R) 0 s / s)
    (show (16:ℝ) < 32 by norm_num) ((da_on h' 0).continuousOn.mono ho)
    (fun _ hx => dar h' 0 (ho (Ioo_subset_Icc_self hx)))
  refine ⟨s,hs',?_⟩
  have hle := ar_mono h 0 ht (show 0 < R*16 by positivity) (by linarith)
  have hh := le_csSup hb (show ar w 0 (R*32) ∈ S from ⟨_, show 0 < R*32 by positivity,rfl⟩)
  have hzoom (r : ℝ) : ar (zoom w 0 R) 0 r = ar w 0 (R*r) := by rw [ar, zoom_twice, ar]
  rw [hzoom, hzoom] at heq
  have hdiv : dq (zoom w 0 R) 0 s / s ≤ ε / 32 := by rw [heq]; linarith
  rw [div_le_iff₀ (by linarith [hs'.1] : 0 < s)] at hdiv
  nlinarith [hs'.2]

abbrev disk (n : ℕ) (r : ℝ) := closedBall (0 : Space n) r

lemma ic {f : Space n → ℝ} (hf : Continuous f) (r : ℝ) : IntegrableOn f (disk n r) :=
  hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

lemma dt {f g : Space n → ℝ} {r : ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, ‖x‖ ≤ r → f x ≤ g x) : (∫ x in disk n r, f x) ≤ ∫ x in disk n r, g x :=
  setIntegral_mono_on (ic hf r) (ic hg r) measurableSet_closedBall
    (fun x hx => h x (mem_closedBall_zero_iff.mp hx))

lemma scaled_int (f : Space n → ℝ) (x : Space n) {r : ℝ} (hr : 0 < r) :
    (∫ y, f y) = r^n * (∫ y, f (x+r • y)) := by
  have hv := Measure.integral_comp_smul (volume : Measure (Space n)) (fun z => f (x+z)) r
  simp only [Space, finrank_euclideanSpace_fin, integral_add_left_eq_self, smul_eq_mul,
    abs_of_pos (inv_pos.mpr (pow_pos hr n))] at hv
  rw [hv, mul_inv_cancel_left₀ (pow_ne_zero _ hr.ne')]

lemma disk_int (f : Space n → ℝ) (x : Space n) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (∫ y in closedBall x (r*a), f y) = r^n * (∫ y in disk n a, f (x+r • y)) := by
  rw [← integral_indicator measurableSet_closedBall, scaled_int _ x hr,
    ← integral_indicator measurableSet_closedBall]
  have hm (y : Space n) : x+r • y ∈ closedBall x (r*a) ↔ y ∈ disk n a := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg hr.le,
      mul_le_mul_iff_right₀ hr, mem_closedBall_zero_iff]
  congr 2
  funext y
  by_cases hy : y ∈ disk n a
  · rw [indicator_of_mem ((hm y).mpr hy), indicator_of_mem hy]
  · rw [indicator_of_notMem (mt (hm y).mp hy), indicator_of_notMem hy]

lemma disk_scale (f : Space n → ℝ) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (∫ y in disk n (r*a), f y) = r^n * (∫ y in disk n a, f (r • y)) := by
  simpa only [zero_add] using disk_int f 0 hr a

lemma disk_mono {f : Space n → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {a b : ℝ} (hab : a ≤ b) : (∫ y in disk n a, f y) ≤ ∫ y in disk n b, f y :=
  setIntegral_mono_set (ic hf b) (.of_forall hn)
    (.of_forall fun _ hx => closedBall_subset_closedBall hab hx)

lemma sub_int {f : Space n → ℝ} {R : ℝ} (hc : Continuous f) (hf : ∀ z, 0 ≤ f z)
    (x : Space n) {δ : ℝ} (hd : 0 < δ) (hx : ‖x‖ + δ ≤ R) :
    δ^n * (∫ y, K 2 y * f (x + δ • y)) ≤ ∫ z in disk n R, f z := by
  have hs : closedBall x (δ*1) ⊆ disk n R := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm, mul_one] at hz
    rw [mem_closedBall_zero_iff]
    linarith [norm_sub_le z x, norm_le_norm_sub_add z x]
  refine le_trans ?_ (setIntegral_mono_set (s := closedBall x (δ*1)) (ic hc R) (.of_forall hf) (.of_forall fun _ => @hs _))
  rw [disk_int _ _ hd]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hd.le n)
  have hi : Continuous (fun y => f (x + δ • y)) := by fun_prop
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := disk n 1)
    (f := fun y => K 2 y * f (x + δ • y)) (fun y hy => by
      rw [kzero (by norm_num : 0<2) (not_le.mp (mt mem_closedBall_zero_iff.mpr hy)).le, zero_mul])]
  exact dt ((kc 2).mul hi) hi (fun y _ => mul_le_of_le_one_left (hf _) (kle _ _))

lemma quad_scale (h : Good w) (r : ℝ) (y : Space n) :
    quad (zoom w 0 r) y = quad w (r • y) := by
  unfold quad
  rw [zoom_Q h, zero_add]
  simp only [Q, H, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, map_smul,
    real_inner_smul_left, real_inner_smul_right]
  ring

lemma quad_int (h : Good w) {s : ℝ} (hs : s ∈ Ioo (16:ℝ) 32) :
    (∫ y in disk n 8, quad w y) ≤
      32^n * (2 * (((n:ℝ)-1)*Z n) * dq w 0 s) := by
  have hp : 0 < s := by linarith [hs.1]
  have h' := h.zoomGood 0 s
  have he := (kt2 n).im h'.cquad
  have ht : (∫ y in disk n (1/2), quad (zoom w 0 s) y) ≤
      2 * (∫ y, K 2 y * quad (zoom w 0 s) y) := by
    rw [← integral_const_mul]
    refine le_trans ?_ (setIntegral_le_integral (s := disk n (1/2)) (he.const_mul 2)
      (.of_forall fun y => mul_nonneg (by norm_num) (mul_nonneg (knn _ _) (h'.qnn _ _))))
    refine dt h'.cquad (continuous_const.mul ((kc 2).mul h'.cquad)) (fun y hy => ?_)
    have h0 : 0 ≤ quad (zoom w 0 s) y := h'.qnn _ _
    nlinarith [khalf hy]
  refine (disk_mono h.cquad (fun _ => h.qnn _ _) (show 8 ≤ s*(1/2) by linarith [hs.1])).trans ?_
  rw [disk_scale _ hp]
  simp_rw [← quad_scale h]
  have hv : 0 < ((n:ℝ)-1)*Z n := mul_pos (by linarith [h.nd]) (zpos n)
  unfold dq
  rw [mul_assoc 2, mul_div_cancel₀ _ hv.ne']
  exact mul_le_mul (pow_le_pow_left₀ hp.le hs.2.le n) ht
    (integral_nonneg fun y => h'.qnn _ _) (by positivity)

lemma quad_small (h : Good w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, (∫ y in disk n 8, quad (zoom w 0 R) y) ≤ ε := by
  have hv : 0 < ((n:ℝ)-1)*Z n := mul_pos (by linarith [h.nd]) (zpos n)
  let C := (32:ℝ)^n * (2 * (((n:ℝ)-1)*Z n))
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [cheap_scale h (div_pos he hc)] with R hR
  obtain ⟨s,hs,ha⟩ := hR
  have hi := (le_div_iff₀' hc).mp ha
  unfold C at hi
  rw [mul_assoc ((32:ℝ)^n)] at hi
  exact (quad_int (h.zoomGood 0 R) hs).trans hi

lemma k32 (y : Space n) : K 3 y ≤ K 2 y := by
  have he : K 3 y = K 2 y * K 1 y := by simp [K,ramp,pow_succ]
  rw [he]
  exact mul_le_of_le_one_right (knn _ _) (kle _ _)

lemma g_int (h : Good w) :
    (∫ y, K 2 y * ‖grad w y‖) ≤ 145 * J n := by
  have hp (y : Space n) : K 2 y * ‖grad w y‖ ≤ K 1 y + 2 * (K 3 y * F w y) := by
    have he : K 1 y*‖grad w y‖ ≤ 1 + 2*((K 1 y)^2*F w y) := by
      nlinarith only [mul_le_mul_of_nonneg_left (h.g2 y) (sq_nonneg (K 1 y)),
        sq_nonneg (K 1 y*‖grad w y‖-1/2)]
    have hi := mul_le_mul_of_nonneg_left he (knn 1 y)
    unfold K ramp at hi ⊢
    linarith
  have hi := integral_mono ((kt2 n).im h.cg.norm)
    ((ki n).add (((kt3 n).im h.cf).const_mul 2)) hp
  simp only [Pi.add_apply] at hi
  rw [integral_add (ki n) (((kt3 n).im h.cf).const_mul _), integral_const_mul] at hi
  change _ ≤ J n + 2 * mass w at hi
  linarith only [hi, mass_bd h]

def along (w : Space n → ℝ) (x : Space n) (δ : ℝ) (y : Space n) :=
  tang w (x+δ • y)

lemma calong (h : Good w) (x : Space n) (δ : ℝ) : ContDiff ℝ 1 (along w x δ) :=
  h.ct.comp (show ContDiff ℝ 1 (fun y : Space n => x+δ • y) by fun_prop)

lemma dalong (h : Good w) (x : Space n) (δ : ℝ) (y : Space n) :
    divg (along w x δ) y = δ * divg (tang w) (x+δ • y) := by
  unfold along divg
  have hf : DifferentiableAt ℝ (fun z : Space n => x + δ • z) y := by fun_prop
  rw [fderiv_fun_comp _ (h.ct.differentiable one_ne_zero _) hf, fderiv_const_add,
    fderiv_fun_const_smul differentiableAt_fun_id]
  simp [real_inner_smul_left, Finset.mul_sum]

lemma along_bound (h : Good w) (z : Space n) (hz : ‖z‖ ≤ 5) :
    ‖tang w z‖ ≤ 5 * (1 + quad w z) := by
  have hq : 0 ≤ quad w z := h.qnn _ _
  have ht : ‖tang w z‖^2 ≤ 25 * quad w z :=
    (h.tang_sq z).trans (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg z]) hq)
  nlinarith [sq_nonneg (quad w z)]

lemma along_ibp_bound (h : Good w) (z y : Space n) (hz : ‖z‖ ≤ 5) (hy : ‖y‖ ≤ 1) :
    fderiv ℝ (K 3) y (tang w z) ≤ 30 * (K 2 y + K 2 y * quad w z) := by
  have hd := (abs_real_inner_le_norm y (tang w z)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hy).trans (along_bound h z hz))
  rw [dk3]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hd).1 (knn 2 y)]

lemma along_dot (h : Good w) (x y : Space n) (δ : ℝ) (hz : ‖x+δ • y‖ ≤ 5) :
    -(K 3 y * (δ * rad w (x+δ • y))) ≤ 5 * (K 2 y * ‖grad (zoom w x δ) y‖) := by
  have hd := (abs_real_inner_le_norm (grad (zoom w x δ) y) (x+δ • y)).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  rw [zoom_g h, real_inner_smul_left] at hd
  rw [zoom_g h, rad]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hd).1 (knn 3 y),
    mul_le_mul_of_nonneg_right (k32 y) (norm_nonneg (δ • grad w (x+δ • y)))]

def flux (u : Space n → ℝ) (v : Space n → Space n) (y : Space n) :=
  u y * divg v y + fderiv ℝ u y (v y)

lemma flux_i (ht : Test u) {v : Space n → Space n} (hv : ContDiff ℝ 1 v) :
    Integrable (flux u v) :=
  (ht.im (cdiv hv)).add (ht.idv hv.continuous)

lemma flux_zero (ht : Test u) {v : Space n → Space n} (hv : ContDiff ℝ 1 v) :
    (∫ y, flux u v y) = 0 := by
  unfold flux
  rw [integral_add (ht.im (cdiv hv)) (ht.idv hv.continuous), ibp ht hv, neg_add_cancel]

def RingPt (x : Space n) := 1/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 4

lemma nearby {x y : Space n} (hx : RingPt x) (hy : ‖y‖ ≤ 1)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    1/8 ≤ ‖x+δ • y‖ ∧ ‖x+δ • y‖ ≤ 5 := by
  have hi : ‖δ • y‖ ≤ 1/8 := by
    rw [norm_smul_of_nonneg hd.le]
    exact (mul_le_of_le_one_right hd.le hy).trans hd'
  constructor
  · have he := norm_sub_le (x + δ • y) (δ • y)
    rw [add_sub_cancel_right] at he
    linarith [hx.1]
  · linarith [hx.2, norm_add_le x (δ • y)]

def cost (n : ℕ) :=
  1 + (n-2:ℝ) * 30 * (Z n + 1) + ((n:ℝ)-1) * (n-2:ℝ) * 5 * (145 * J n)

set_option maxHeartbeats 800000 in
lemma local_ineq (h : Good w) {x : Space n} (hx : RingPt x)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/8) (y : Space n) :
    (1/64) * (K 3 y * F (zoom w x δ) y) + ((n:ℝ)-2) * δ * flux (K 3) (along w x δ) y ≤
    δ * (K 2 y * quad w (x+δ • y) +
      (n-2:ℝ) * 30 * (K 2 y + K 2 y * quad w (x+δ • y)) +
      ((n:ℝ)-1) * (n-2:ℝ) * 5 * (K 2 y * ‖grad (zoom w x δ) y‖)) := by
  by_cases hy : 1 ≤ ‖y‖
  · simp [flux, dk3, kzero (k:=2) (by norm_num) hy, kzero (k:=3) (by norm_num) hy]
  have hy' := (not_le.mp hy).le
  have hz := nearby hx hy' hd hd'
  let z := x+δ • y
  have ha : (1/64:ℝ) ≤ ((n:ℝ)-1) * ‖z‖^2 :=
    (show 1/64 ≤ ‖z‖^2 by nlinarith [show 1/8 ≤ ‖z‖ from hz.1]).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith [h.nd]))
  have a := mul_le_mul_of_nonneg_right ha (mul_nonneg (knn 3 y) ((h.zoomGood x δ).fnn y))
  have b : δ * K 3 y * quad w z ≤ K 2 y * quad w z :=
    mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (knn _ _) (by linarith : δ ≤ 1)).trans (k32 y)) (h.qnn _ _)
  have c := along_ibp_bound h z y hz.2 hy'
  have d := along_dot h x y δ hz.2
  have he : 0 ≤ (n:ℝ)-2 := by linarith [h.nd]
  have hf : 0 ≤ (n:ℝ)-1 := by linarith
  refine le_trans (add_le_add_left a _) ?_
  rw [zoom_F h, flux, dalong h]
  change _ * (K 3 y * (δ^2 * F w z)) + _ * (K 3 y * (δ * divg (tang w) z)
    + fderiv ℝ (K 3) y (tang w z)) ≤ _
  have eq : quad w z = ((n:ℝ)-1) * (‖z‖^2 * F w z) + ((n:ℝ)-2) * divg (tang w) z +
      ((n:ℝ)-1)*((n:ℝ)-2)*rad w z := q_identity h z
  change -(K 3 y * (δ * rad w z)) ≤ _ at d
  have hz' := congrArg (fun t : ℝ => δ^2 * K 3 y * t) eq
  change _ ≤ δ * (K 2 y * quad w z + _ * (K 2 y + K 2 y * quad w z) + _) 
  linarith only [hz', mul_le_mul_of_nonneg_left b hd.le,
    mul_le_mul_of_nonneg_left c (mul_nonneg hd.le he),
    mul_le_mul_of_nonneg_left d (mul_nonneg hd.le (mul_nonneg hf he))]

set_option maxHeartbeats 800000 in
lemma local_mass (h : Good w) {x : Space n} (hx : RingPt x)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/8)
    (hq : (∫ z in disk n 8, quad w z) ≤ δ^n) :
    (1/64) * mass (zoom w x δ) ≤ δ * cost n := by
  have h' := h.zoomGood x δ
  have hi : Continuous (fun y => quad w (x+δ • y)) :=
    h.cquad.comp (show Continuous (fun y : Space n => x+δ • y) by fun_prop)
  have hq' : (∫ y, K 2 y * quad w (x + δ • y)) ≤ 1 := by
    have hs := sub_int h.cquad (fun _ => h.qnn _ _) x hd
      (show ‖x‖ + δ ≤ 8 by linarith [hx.2])
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact hs.trans hq) (pow_pos hd n)
  have hm := ((kt3 n).im h'.cf).const_mul (1/64)
  have hv := calong h x δ
  have ha := (flux_i (kt3 n) hv).const_mul (((n:ℝ)-2) * δ)
  have hb := (kt2 n).im hi
  have hc := ((kt2 n).i.fun_add hb).const_mul ((n-2:ℝ)*30)
  have hg := ((kt2 n).im h'.cg.norm).const_mul (((n:ℝ)-1) * (n-2:ℝ) * 5)
  have hl := integral_mono (hm.fun_add ha) (((hb.fun_add hc).fun_add hg).const_mul δ) (local_ineq h hx hd hd')
  rw [integral_add hm ha, integral_const_mul, integral_const_mul, flux_zero (kt3 n) hv,
    mul_zero, add_zero, integral_const_mul, integral_add (hb.fun_add hc) hg, integral_add hb hc,
    integral_const_mul, integral_const_mul, integral_add (kt2 n).i hb] at hl
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ hd.le)
  have he : 0 ≤ (n:ℝ)-2 := by linarith [h.nd]
  have hf : 0 ≤ (n:ℝ)-1 := by linarith
  exact add_le_add (add_le_add hq' (mul_le_mul_of_nonneg_left (add_le_add le_rfl hq') (by positivity)))
    (mul_le_mul_of_nonneg_left (g_int h') (by positivity))

lemma small_rise (h : Good w) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ ∀ᶠ R : ℝ in atTop,
      ∀ x : Space n, RingPt x → ar (zoom w 0 R) x δ ≤ ε := by
  have hz := zpos n
  have hj := jnn n
  have hn : 0 ≤ (n:ℝ)-2 := by linarith [h.nd]
  have hn' : 0 ≤ (n:ℝ)-1 := by linarith
  have hc : 0 < cost n := by unfold cost; positivity
  let δ := min (1/8) ((1/64 * (6 * Z n) * ε) / cost n)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/8 := min_le_left _ _
  have he' : δ * cost n ≤ 1/64 * (6 * Z n) * ε := (le_div_iff₀ hc).mp (min_le_right _ _)
  refine ⟨δ,hd,hd',?_⟩
  filter_upwards [quad_small h (pow_pos hd n)] with R hR
  intro x hx
  have hm := (local_mass (h.zoomGood 0 R) hx hd hd' hR).trans he'
  rw [mass_eq ((h.zoomGood 0 R).zoomGood x δ), ← mul_assoc] at hm
  exact le_of_mul_le_mul_left hm (by positivity)

/-- Weighted means are Lipschitz on the scale of the averaging radius. -/
def speed (n : ℕ) := 145 * J n / Z n
lemma speed_nn (n : ℕ) : 0 ≤ speed n :=
  div_nonneg (mul_nonneg (by norm_num) (jnn n)) (zpos n).le

lemma move_d (h : Good w) (x v : Space n) (s : ℝ) :
    HasDerivAt (fun t => mu w (x+t • v) 1)
      ((∫ y, K 2 y * ⟪grad w (x+s • v+y),v⟫) / Z n) s := by
  have hw := h.cw
  have hg := h.cg
  have hd (y : Space n) (t : ℝ) : HasDerivAt (fun r => w (x+r • v+y)) ⟪grad w (x+t • v+y),v⟫ t := by
    simpa only [add_right_comm x y] using line_w h (x+y) v t
  simp only [mu,mean,zoom,one_smul]
  exact (intDer (kt2 n) (f := fun r y => w (x+r • v+y))
    (g := fun r y => ⟪grad w (x+r • v+y),v⟫) (fun _ => by fun_prop) (by fun_prop)
    hd s).div_const _

lemma lip_one (h : Good w) (x z : Space n) :
    |mu w x 1 - mu w z 1| ≤ speed n * ‖x-z‖ := by
  let v := x-z
  obtain ⟨s,_,he⟩ := exists_hasDerivAt_eq_slope (fun t => mu w (z+t • v) 1)
    (fun t => (∫ y, K 2 y * ⟪grad w (z+t • v+y),v⟫) / Z n)
    (show (0:ℝ) < 1 by norm_num) (fun t _ => (move_d h z v t).continuousAt.continuousWithinAt)
    (fun t _ => move_d h z v t)
  rw [one_smul, show z + v = x by unfold v; abel, zero_smul, add_zero, sub_zero, div_one] at he
  rw [← he, abs_div, abs_of_pos (zpos n), speed, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (zpos n).le
  let u := zoom w (z+s • v) 1
  have hu : Good u := h.zoomGood _ _
  have hs (y : Space n) : grad w (z+s • v+y) = grad u y := by
    unfold u
    simp only [zoom_g h, one_smul]
  simp_rw [hs]
  refine abs_integral_le_integral_abs.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (g_int hu) (norm_nonneg v))
  rw [← integral_mul_const]
  refine integral_mono (((kt2 n).im (hu.cg.inner (continuous_const (y:=v)))).abs)
    (((kt2 n).im hu.cg.norm).mul_const _) (fun y => ?_)
  change |K 2 y * ⟪grad u y,v⟫| ≤ K 2 y * ‖grad u y‖ * ‖v‖
  rw [abs_mul, abs_of_nonneg (knn _ _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (knn _ _)

lemma mean_lip (h : Good w) (x z : Space n) {s : ℝ} (hs : 0 < s) :
    |mu w x s - mu w z s| ≤ speed n / s * ‖x-z‖ := by
  have he (a : Space n) : mu (zoom w 0 s) (s⁻¹ • a) 1 = mu w a s := by
    have hz : zoom (zoom w 0 s) (s⁻¹ • a) 1 = zoom w a s := by
      funext y
      simp only [zoom, zero_add, one_smul, smul_add, smul_inv_smul₀ hs.ne']
    rw [mu, hz, mu]
  have hl := lip_one (h.zoomGood 0 s) (s⁻¹ • x) (s⁻¹ • z)
  rw [he, he, ← smul_sub, norm_smul_of_nonneg (inv_pos.mpr hs).le] at hl
  rwa [div_eq_mul_inv, mul_assoc]

lemma cmu_x (h : Good w) {s : ℝ} (hs : 0 < s) : Continuous (fun x => mu w x s) := by
  have hl : LipschitzWith ⟨speed n / s, div_nonneg (speed_nn n) hs.le⟩ (fun x => mu w x s) := by
    refine .of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact mean_lip h x y hs
  exact hl.continuous

lemma lower (h : Good w) {x : Space n} (hx : ‖x‖ ≤ 4) : mean w - 4 * speed n ≤ w x := by
  have ht := lip_one h x 0
  rw [mu_one, sub_zero] at ht
  linarith only [mu_le h x zero_le_one, (abs_le.mp ht).1, mul_le_mul_of_nonneg_left hx (speed_nn n)]

lemma upper (h : Good w) {x : Space n} (hx : ‖x‖ ≤ 4) : mu w x 1 ≤ mean w + 4 * speed n := by
  have ht := lip_one h x 0
  rw [mu_one, sub_zero] at ht
  linarith only [(abs_le.mp ht).2, mul_le_mul_of_nonneg_left hx (speed_nn n)]

lemma swap_mu (h : Good w) (s r : ℝ) :
    (∫ x, K 2 x * mu w (r • x) s) = ∫ y, K 2 y * mu w (s • y) r := by
  let f (x y : Space n) := K 2 x * (K 2 y * w (r • x + s • y))
  have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
    have hw := h.cw
    have hk := kc (n:=n) 2
    have hc : Continuous (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro ((isCompact_closedBall (0 : Space n) 1).prod
      (isCompact_closedBall (0 : Space n) 1))
    rintro ⟨x,y⟩ hxy
    simp only [mem_prod, mem_closedBall_zero_iff, not_and] at hxy
    by_cases hx : ‖x‖ ≤ 1
    · simp [f, kzero (k:=2) (by norm_num) (not_le.mp (hxy hx)).le]
    · simp [f, kzero (k:=2) (by norm_num) (not_le.mp hx).le]
  have he := integral_integral_swap (f:=f) hi
  unfold f at he
  unfold mu mean zoom
  simp_rw [← mul_div_assoc, ← integral_const_mul, integral_div]
  rw [he]
  congr 2
  funext y
  congr 1
  funext x
  rw [add_comm, mul_left_comm]

def resid (w : Space n → ℝ) (s : ℝ) (x : Space n) := w x - mu w x s
lemma resid_nn (h : Good w) {s : ℝ} (hs : 0 < s) (x : Space n) : 0 ≤ resid w s x :=
  sub_nonneg.mpr (mu_le h x hs.le)

lemma cresid (h : Good w) {s : ℝ} (hs : 0 < s) : Continuous (resid w s) :=
  h.cw.sub (cmu_x h hs)

lemma resid_mean (h : Good w) {s : ℝ} (hs : 0 < s) :
    (∫ x, K 2 x * resid w s ((8:ℝ) • x)) ≤ Z n * (speed n * s) := by
  have hc : Continuous (fun x : Space n => (8:ℝ) • x) := by fun_prop
  have he : (∫ x : Space n, K 2 x * w ((8:ℝ) • x)) =
      ∫ y : Space n, K 2 y * mu w 0 8 := by
    rw [integral_mul_const]
    simp only [mu,mean,zoom,zero_add]
    exact (mul_div_cancel₀ _ (zpos n).ne').symm
  unfold resid
  simp_rw [mul_sub]
  have hi : Continuous (fun x : Space n => w ((8:ℝ) • x)) := h.cw.comp hc
  have hj : Continuous (fun x : Space n => mu w ((8:ℝ) • x) s) := (cmu_x h hs).comp hc
  rw [integral_sub ((kt2 n).im hi) ((kt2 n).im hj), he, swap_mu h, Z, ← integral_mul_const]
  have hs' : Continuous (fun x : Space n => s • x) := by fun_prop
  have hm : Continuous (fun y : Space n => mu w (s • y) 8) := (cmu_x h (s:=8) (by norm_num)).comp hs'
  rw [← integral_sub ((kt2 n).i.mul_const _) ((kt2 n).im hm)]
  refine integral_mono (((kt2 n).i.mul_const _).sub
    ((kt2 n).im hm)) ((kt2 n).i.mul_const _) ?_
  intro y
  change K 2 y * mu w 0 8 - K 2 y * mu w (s • y) 8 ≤ K 2 y * (speed n * s)
  by_cases hy : 1 ≤ ‖y‖
  · simp [kzero (k:=2) (by norm_num) hy]
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (knn _ _)
  have hl := (abs_le.mp (mean_lip h 0 (s • y) (s:=8) (by norm_num))).2
  rw [zero_sub, norm_neg, norm_smul_of_nonneg hs.le] at hl
  exact hl.trans (mul_le_mul (by linarith [speed_nn n]) (mul_le_of_le_one_right hs.le (not_le.mp hy).le)
    (mul_nonneg hs.le (norm_nonneg _)) (speed_nn n))

def resCost (n : ℕ) := (8:ℝ)^n * (2 * Z n * speed n)

lemma rc_nn (n : ℕ) : 0 ≤ resCost n := by
  have := speed_nn n
  have := zpos n
  unfold resCost
  positivity

lemma resid_int (h : Good w) {s : ℝ} (hs : 0 < s) :
    (∫ x in disk n 4, resid w s x) ≤ resCost n * s := by
  have hc : Continuous (fun x : Space n => resid w s ((8:ℝ) • x)) :=
    (cresid h hs).comp (show Continuous (fun x : Space n => (8:ℝ) • x) by fun_prop)
  rw [show (4:ℝ) = 8*(1/2) by norm_num, disk_scale _ (by norm_num : (0:ℝ) < 8),
    resCost, mul_assoc ((8:ℝ)^n), mul_assoc 2, mul_assoc 2, mul_assoc (Z n)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (resid_mean h hs) (by norm_num : (0:ℝ) ≤ 2))
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := disk n (1/2)) (((kt2 n).im hc).const_mul 2)
    (.of_forall fun y => mul_nonneg (by norm_num) (mul_nonneg (knn _ _) (resid_nn h hs _))))
  refine dt hc (continuous_const.mul ((kc 2).mul hc)) (fun y hy => ?_)
  linarith only [mul_le_mul_of_nonneg_right (khalf hy) (resid_nn h hs ((8:ℝ) • y))]

/-- At each level k the excess above the linear barrier is bounded
by a residual whose integral decreases exponentially in k. -/
def floorCost (n : ℕ) (δ : ℝ) := 4 * speed n + budget n * (-Real.log δ)

def scale (k : ℕ) := Real.exp (-(k:ℝ))

lemma scpos (k : ℕ) : 0 < scale k := Real.exp_pos _

lemma level (h : Good w) {δ ε : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (he : 0 < ε) {x : Space n} (hx : RingPt x) (hr : ar w x δ ≤ ε) (k : ℕ) :
    w x - mean w ≤ floorCost n δ + ε * k + resid w (scale k) x := by
  have hu := mu_log h x hd hd'
  rw [Real.log_one, zero_sub] at hu
  have hbd : ar w x 1 ≤ budget n := (h.zoomGood _ _).rbd
  have hh : mu w x δ ≤ mean w + floorCost n δ := by
    unfold floorCost
    linarith only [hu, upper h hx.2, mul_le_mul_of_nonneg_right hbd
      (neg_nonneg.mpr (Real.log_nonpos hd.le hd'))]
  unfold resid
  rcases le_total δ (scale k) with hl|hl
  · linarith only [mu_anti h x hd.le (scpos k).le hl, hh,
      mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) k)]
  have h1 := mu_log h x (scpos k) hl
  have h2 := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (Real.log_le_log (scpos k) hl))
  unfold scale at *
  rw [Real.log_exp] at h1 h2
  linarith only [h1,h2,hh,mul_nonpos_of_nonneg_of_nonpos he.le (Real.log_nonpos hd.le hd')]

def levelFactor (L A : ℝ) := Real.exp (L * (A + 1) + 1/2)

lemma peaks {L ε A u : ℝ} (hL : 0 < L) (heq : L * ε = 1/2)
    (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k) (hl : ∀ k : ℕ, u ≤ A + ε * k + b k)
    (N : ℕ) (hN : u ≤ A + 1 + ε * N) :
    Real.exp (L * u) ≤ levelFactor L A * (1 + ∑ k ∈ Finset.range N, Real.exp ((k:ℝ)/2) * b k) := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero] at hN
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_one, levelFactor, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hN hL.le]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hp : 0 < levelFactor L A := Real.exp_pos _
    by_cases hu : u ≤ A + 1 + ε * N
    · exact (ih hu).trans (mul_le_mul_of_nonneg_left
        (by linarith only [mul_nonneg (Real.exp_pos ((N:ℝ)/2)).le (hb N)]) hp.le)
    have hn : 1 ≤ b N := by linarith only [hl N,not_le.mp hu]
    have hs : 0 ≤ ∑ k ∈ Finset.range N, Real.exp ((k:ℝ)/2) * b k :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hb _)
    refine le_trans (b := levelFactor L A * Real.exp ((N:ℝ)/2)) ?_
      (mul_le_mul_of_nonneg_left ?_ hp.le)
    · rw [levelFactor, ← Real.exp_add, Real.exp_le_exp]
      rw [Nat.cast_succ] at hN
      linarith only [mul_le_mul_of_nonneg_left hN hL.le, heq,
        congrArg (fun t : ℝ => t * (N:ℝ)) heq]
    · linarith only [hs, le_mul_of_one_le_right (Real.exp_pos ((N:ℝ)/2)).le hn]

def levelSum (w : Space n → ℝ) (N : ℕ) (x : Space n) :=
  1 + ∑ k ∈ Finset.range N, Real.exp ((k:ℝ)/2) * resid w (scale k) x

lemma cSeries (h : Good w) (N : ℕ) : Continuous (levelSum w N) :=
  continuous_const.add (continuous_finsetSum _ fun k _ => continuous_const.mul (cresid h (scpos k)))

lemma levelSum_nn (h : Good w) (N : ℕ) (x : Space n) : 0 ≤ levelSum w N x :=
  add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (resid_nn h (scpos _) _))

def seriesBound (n : ℕ) := (∫ _ in disk n 4, (1:ℝ)) +
    resCost n * ∑' k : ℕ, Real.exp (-1/2) ^ k

lemma seriesBound_nn (n : ℕ) : 0 ≤ seriesBound n :=
  add_nonneg (integral_nonneg fun _ => zero_le_one)
    (mul_nonneg (rc_nn _) (tsum_nonneg fun _ => pow_nonneg (Real.exp_pos _).le _))

lemma levelSum_int (h : Good w) (N : ℕ) : (∫ x in disk n 4, levelSum w N x) ≤ seriesBound n := by
  have hg : Summable (fun k : ℕ => Real.exp (-1/2) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc (k : ℕ) : IntegrableOn (fun x => Real.exp ((k:ℝ)/2) * resid w (scale k) x) (disk n 4) :=
    ic (continuous_const.mul (cresid h (scpos k))) _
  have hi := integrable_finsetSum (Finset.range N) (fun k _ => hc k)
  unfold levelSum seriesBound
  rw [integral_add (ic continuous_const _) hi, integral_finsetSum _ (fun k _ => hc k)]
  apply add_le_add le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hg.sum_le_tsum (Finset.range N) (fun k _ => pow_nonneg (Real.exp_pos _).le _)) (rc_nn n))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (resid_int h (scpos k)) (Real.exp_pos _).le).trans ?_
  rw [scale, mul_left_comm, ← Real.exp_add, ← Real.exp_nat_mul]
  exact le_of_eq (by ring_nf)

def shell (n : ℕ) : Set (Space n) := {x | RingPt x}

lemma shell_sub (n : ℕ) : shell n ⊆ disk n 4 :=
  fun _ hx => mem_closedBall_zero_iff.mpr hx.2

lemma compact_shell (n : ℕ) : IsCompact (shell n) := by
  refine (isCompact_closedBall _ _).of_isClosed_subset ?_ (shell_sub n)
  exact isClosed_Icc.preimage (continuous_norm (E:=Space n))

def weight (L : ℝ) (w : Space n → ℝ) (x : Space n) := Real.exp (L * (w x - mean w))

lemma wc (h : Good w) (L : ℝ) : Continuous (weight L w) := by
  have := h.cw
  unfold weight
  fun_prop

lemma wp (L : ℝ) (w : Space n → ℝ) (x : Space n) : 0 < weight L w x := Real.exp_pos _

lemma exp_shell (h : Good w) {L δ ε : ℝ} (hL : 0 < L) (he : 0 < ε) (heq : L*ε = 1/2)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hr : ∀ x, RingPt x → ar w x δ ≤ ε) :
    (∫ x in shell n, weight L w x) ≤ levelFactor L (floorCost n δ) * seriesBound n := by
  obtain ⟨M,hM⟩ := (compact_shell n).exists_bound_of_continuousOn h.cw.continuousOn
  obtain ⟨N,hN⟩ := exists_nat_ge ((M - mean w - (floorCost n δ + 1)) / ε)
  rw [div_le_iff₀ he] at hN
  have hp : 0 < levelFactor L (floorCost n δ) := Real.exp_pos _
  have hc : Continuous (fun x => levelFactor L (floorCost n δ) * levelSum w N x) :=
    continuous_const.mul (cSeries h N)
  have hi : (∫ x in shell n, weight L w x) ≤
      ∫ x in shell n, levelFactor L (floorCost n δ) * levelSum w N x := by
    refine setIntegral_mono_on ((wc h L).continuousOn.integrableOn_compact (compact_shell n))
      (hc.continuousOn.integrableOn_compact (compact_shell n)) (compact_shell n).measurableSet ?_
    intro x hx
    have hm : w x ≤ M := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM x hx)
    exact peaks hL heq (fun k => resid w (scale k) x) (fun k => resid_nn h (scpos k) x)
      (level h hd hd' he hx (hr x hx)) N (by linarith)
  refine hi.trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    ((setIntegral_mono_set (ic (cSeries h N) 4) (.of_forall (levelSum_nn h N))
      (.of_forall (fun _ => @shell_sub n _))).trans (levelSum_int h N)) hp.le

lemma exp_bound (h : Good w) {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, (∫ x in shell n, weight L (zoom w 0 R) x) ≤ C := by
  let ε := 1/(2*L)
  have he : 0 < ε := by unfold ε; positivity
  have heq : L*ε = 1/2 := by unfold ε; field_simp
  obtain ⟨δ,hd,hd',hr⟩ := small_rise h he
  refine ⟨levelFactor L (floorCost n δ) * seriesBound n,
    mul_nonneg (Real.exp_pos _).le (seriesBound_nn n),?_⟩
  filter_upwards [hr] with R hR
  exact exp_shell (h.zoomGood 0 R) hL he heq hd (by linarith) hR

/-- The gradient version of the Ricci inequality gains half an exponent
of integrability by testing the system with a multiple of the gradient. -/
def mult (w : Space n → ℝ) (x : Space n) :=
  Real.sqrt (Real.sqrt (1 + ‖grad w x‖^2))

def fieldG (w : Space n → ℝ) (x : Space n) := mult w x • grad w x
def high (w : Space n → ℝ) (x : Space n) := mult w x * ‖grad w x‖^2

lemma mult_pos (w : Space n → ℝ) (x : Space n) : 0 < mult w x := by
  unfold mult
  positivity

lemma mult_sq (w : Space n → ℝ) (x : Space n) :
    mult w x ^ 2 = Real.sqrt (1 + ‖grad w x‖^2) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

lemma mult_four (w : Space n → ℝ) (x : Space n) :
    mult w x ^ 4 = 1 + ‖grad w x‖^2 := by
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul, mult_sq, Real.sq_sqrt (by positivity)]

lemma high_nn (w : Space n → ℝ) (x : Space n) : 0 ≤ high w x :=
  mul_nonneg (mult_pos _ _).le (sq_nonneg _)

lemma mult_cd (h : Good w) : ContDiff ℝ 1 (mult w) := by
  have hi : ContDiff ℝ 1 (fun x => 1 + ‖grad w x‖^2) :=
    contDiff_const.add ((cgrad h.smooth).norm_sq ℝ)
  exact (hi.sqrt (fun _ => by positivity)).sqrt (fun _ => by positivity)

lemma chigh (h : Good w) : Continuous (high w) :=
  (mult_cd h).continuous.mul (h.cg.norm.pow 2)

lemma field_cd (h : Good w) : ContDiff ℝ 1 (fieldG w) := (mult_cd h).smul (cgrad h.smooth)

lemma mult_eq (h : Good w) (x : Space n) :
    2 * mult w x ^ 3 * fderiv ℝ (mult w) x (grad w x) = H w x (grad w x) := by
  have hf := ((dgrad h.smooth x).hasFDerivAt.norm_sq.const_add (1:ℝ))
  have he := (hf.sqrt (by positivity)).sqrt (by positivity)
  change HasFDerivAt (mult w) _ x at he
  rw [he.fderiv]
  simp only [smul_apply, smul_eq_mul, two_smul, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ← mult_sq, H]
  rw [real_inner_comm (fderiv ℝ (grad w) x (grad w x)) (grad w x)]
  have ht := mult_pos w x
  rw [Real.sqrt_sq ht.le]
  field_simp
  ring

lemma div_bound (h : Good w) (x : Space n) : high w x ≤ -4 * divg (fieldG w) x := by
  have ht := mult_pos w x
  have hz := h.qnn x (grad w x)
  unfold Q at hz
  have hn : 1 ≤ (n:ℝ)-2 := by linarith [h.nd]
  have hf : 0 ≤ ‖grad w x‖^2 * F w x := mul_nonneg (sq_nonneg _) (h.fnn _)
  have ha : H w x (grad w x) ≤ ‖grad w x‖^2 * F w x := by
    rcases le_total (H w x (grad w x)) 0 with he|he
    · exact he.trans hf
    · exact (le_mul_of_one_le_left he hn).trans (sub_nonneg.mp hz)
  have hb : 2 * fderiv ℝ (mult w) x (grad w x) ≤ mult w x * F w x := by
    refine le_of_mul_le_mul_left ?_ (pow_pos ht 3)
    have hi : ‖grad w x‖^2 * F w x ≤ mult w x ^ 4 * F w x := by
      rw [mult_four]
      exact mul_le_mul_of_nonneg_right (by linarith) (h.fnn _)
    linarith only [mult_eq h x, ha, hi]
  have hd := mul_le_mul_of_nonneg_left (h.g2 x) ht.le
  unfold high fieldG
  rw [div_smul ((mult_cd h).differentiable one_ne_zero) (dgrad h.smooth)]
  unfold F at hb hd
  linarith only [hb,hd]

lemma field_norm (w : Space n → ℝ) (y : Space n) :
    ‖fieldG w y‖ ≤ 1 + ‖grad w y‖^2 := by
  rw [fieldG, norm_smul_of_nonneg (mult_pos _ _).le]
  have he := mult_four w y
  have hm : mult w y ^ 2 ≤ 1 + ‖grad w y‖^2 := by
    nlinarith [sq_nonneg (mult w y ^ 2 - 1)]
  nlinarith [sq_nonneg (mult w y - ‖grad w y‖)]

lemma k4_bd (h : Good w) (y : Space n) :
    fderiv ℝ (K 4) y (fieldG w y) ≤ 8 * (K 2 y + 2 * (K 3 y * F w y)) := by
  have hd : fderiv ℝ (K 4) y (fieldG w y) = -8 * K 3 y * ⟪y,fieldG w y⟫ := by
    rw [dk 2]; norm_num
  rw [hd]
  by_cases hy : 1 ≤ ‖y‖
  · simp [kzero (k:=2) (by norm_num) hy, kzero (k:=3) (by norm_num) hy]
  have hi := (abs_real_inner_le_norm y (fieldG w y)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (not_le.mp hy).le).trans (field_norm w y))
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hi).1 (knn 3 y),
    mul_le_mul_of_nonneg_left (h.g2 y) (knn 3 y), k32 y]

lemma kt4 (n : ℕ) : Test (K (n := n) 4) := ktest n 2

lemma high_int (h : Good w) :
    (∫ y, K 4 y * high w y) ≤ 32 * (Z n + 144 * J n) := by
  have ht := kt4 n
  have hv := field_cd h
  have hi := integral_mono (ht.im (chigh h)) ((ht.im (cdiv hv)).const_mul (-4)) (fun y => by
    change K 4 y * high w y ≤ -4 * (K 4 y * divg (fieldG w) y)
    rw [mul_left_comm (-4)]
    exact mul_le_mul_of_nonneg_left (div_bound h y) (knn _ _))
  rw [integral_const_mul, ibp ht hv] at hi
  have hj := integral_mono (ht.idv hv.continuous)
    (((kt2 n).i.fun_add (((kt3 n).im h.cf).const_mul 2)).const_mul 8) (k4_bd h)
  rw [integral_const_mul, integral_add (kt2 n).i (((kt3 n).im h.cf).const_mul 2),
    integral_const_mul] at hj
  change _ ≤ 8 * (Z n + 2 * mass w) at hj
  linarith only [hi,hj,mass_bd h]

lemma high_scale (h : Good w) (x : Space n) :
    high w ((8:ℝ) • x) ≤ high (zoom w 0 8) x := by
  have hg : ‖grad w ((8:ℝ) • x)‖^2 ≤ ‖grad (zoom w 0 8) x‖^2 := by
    simp only [zoom_g h, zero_add, norm_smul_of_nonneg (show (0:ℝ) ≤ 8 by norm_num)]
    nlinarith only [sq_nonneg ‖grad w ((8:ℝ) • x)‖]
  have hm : mult w ((8:ℝ) • x) ≤ mult (zoom w 0 8) x :=
    Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (add_le_add le_rfl hg))
  exact mul_le_mul hm hg (sq_nonneg _) (mult_pos _ _).le

def gradCost (n : ℕ) := (8:ℝ)^n * (4 * (32 * (Z n + 144 * J n)))

lemma gc_nn (n : ℕ) : 0 ≤ gradCost n := by
  have := zpos n
  have := jnn n
  unfold gradCost
  positivity

lemma high_ball (h : Good w) : (∫ x in disk n 4, high w x) ≤ gradCost n := by
  have h' := h.zoomGood 0 8
  rw [show (4:ℝ) = 8*(1/2) by norm_num, disk_scale _ (by norm_num : (0:ℝ) < 8), gradCost]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (high_int h') (by norm_num : (0:ℝ) ≤ 4))
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := disk n (1/2))
    (((kt4 n).im (chigh h')).const_mul 4)
    (.of_forall fun y => mul_nonneg (by norm_num) (mul_nonneg (knn _ _) (high_nn _ _))))
  have hc : Continuous (fun y : Space n => high w ((8:ℝ) • y)) :=
    (chigh h).comp (show Continuous (fun y : Space n => (8:ℝ) • y) by fun_prop)
  refine dt hc (continuous_const.mul ((kc 4).mul (chigh h'))) (fun y hy => (high_scale h y).trans ?_)
  have hk : 1/4 ≤ K 4 y := by
    rw [show K 4 y = (K 2 y)^2 from (pow_mul _ 2 2)]
    nlinarith [khalf hy]
  linarith only [mul_le_mul_of_nonneg_right hk (high_nn (zoom w 0 8) y)]

lemma exp_grad (w : Space n → ℝ) (x : Space n) (L : ℝ) :
    weight L w x * ‖grad w x‖^2 ≤ weight (5*L) w x + high w x := by
  have he : weight (5*L) w x = weight L w x ^ 5 := by
    unfold weight
    rw [mul_assoc, ← Real.exp_nat_mul]
    norm_num
  rw [he]
  rcases le_total (weight L w x) (mult w x) with h|h
  · exact le_add_of_nonneg_of_le (pow_nonneg (wp _ _ _).le _)
      (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  · have hh : ‖grad w x‖^2 ≤ weight L w x ^ 4 := by
      refine le_trans ?_ (pow_le_pow_left₀ (mult_pos _ _).le h 4)
      rw [mult_four]
      linarith
    exact le_add_of_le_of_nonneg
      (by rw [pow_succ' (weight L w x) 4]; exact mul_le_mul_of_nonneg_left hh (wp _ _ _).le)
      (high_nn _ _)

lemma exp_grad_one (w : Space n → ℝ) (x : Space n) (L : ℝ) :
    weight L w x * ‖grad w x‖ ≤ 1 + 2 * weight (5*L) w x + high w x := by
  have hh : weight L w x ≤ 1 + weight (5*L) w x := by
    rcases le_total (L * (w x - mean w)) 0 with h|h
    · exact le_add_of_le_of_nonneg (Real.exp_le_one_iff.mpr h) (wp _ _ _).le
    · refine le_add_of_nonneg_of_le zero_le_one ?_
      unfold weight
      exact Real.exp_le_exp.mpr (by linarith)
  have ht : ‖grad w x‖ ≤ 1 + ‖grad w x‖^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left ht (wp L w x).le, hh, exp_grad w x L]

def ann (n : ℕ) : Set (Space n) := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}

lemma compact_ann (n : ℕ) : IsCompact (ann n) :=
  (isCompact_closedBall (0 : Space n) 2).of_isClosed_subset
    (isClosed_Icc.preimage (continuous_norm (E:=Space n))) (fun _ hx => mem_closedBall_zero_iff.mpr hx.2)

def cutoff (x : Space n) := ramp 2 (‖x‖^2-1/16) * ramp 2 (16-‖x‖^2)

lemma cut_nn (x : Space n) : 0 ≤ cutoff x := by unfold cutoff ramp; positivity

lemma cut_in {x : Space n} (hx : x ∈ ann n) : 1 ≤ cutoff x := by
  have h1 : 1/2 ≤ max (‖x‖^2 - 1/16) 0 := le_max_of_le_left (by nlinarith [hx.1])
  have h2 : 2 ≤ max (16 - ‖x‖^2) 0 := le_max_of_le_left (by nlinarith [hx.2,norm_nonneg x])
  unfold cutoff ramp
  rw [← mul_pow]
  have := mul_le_mul h1 h2 (by norm_num) (by linarith)
  nlinarith

lemma cut_out {x : Space n} (hx : x ∉ shell n) : cutoff x = 0 := by
  by_cases hp : 1/4 ≤ ‖x‖
  · have : 4 < ‖x‖ := not_le.mp (fun he => hx ⟨hp,he⟩)
    simp [cutoff,ramp,max_eq_right (show 16 - ‖x‖^2 ≤ 0 by nlinarith)]
  · unfold cutoff ramp
    rw [max_eq_right (show ‖x‖^2 - 1/16 ≤ 0 by nlinarith [norm_nonneg x])]
    simp

lemma cut_test (n : ℕ) : Test (cutoff (n:=n)) := by
  have hi : ContDiff ℝ 1 (fun x : Space n => ‖x‖^2) := contDiff_id.norm_sq ℝ
  have h1 : ContDiff ℝ 1 (fun x : Space n => ramp 2 (‖x‖^2-1/16)) :=
    (cramp 0).comp (hi.sub contDiff_const)
  have h2 : ContDiff ℝ 1 (fun x : Space n => ramp 2 (16-‖x‖^2)) :=
    (cramp 0).comp (contDiff_const.sub hi)
  exact ⟨h1.mul h2, HasCompactSupport.intro (compact_shell n) (fun _ hx => cut_out hx)⟩

def weightedCut (L : ℝ) (w : Space n → ℝ) (x : Space n) := cutoff x * weight L w x

lemma weight_cd (h : Good w) (L : ℝ) : ContDiff ℝ 1 (weight L w) := by
  have hw : ContDiff ℝ 1 w := h.smooth.of_le (by norm_num)
  unfold weight
  fun_prop

lemma wt (h : Good w) (L : ℝ) : Test (weightedCut L w) := (cut_test n).tm (weight_cd h _)

lemma cut_der_out (w : Space n → ℝ) (L : ℝ) {x : Space n} (hx : x ∉ shell n) :
    fderiv ℝ (weightedCut L w) x = 0 := by
  have he : weightedCut L w =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [(compact_shell n).isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp [weightedCut, cut_out hy]
  rw [he.fderiv_eq]
  simp

lemma weight_d (h : Good w) (L : ℝ) (x : Space n) :
    fderiv ℝ (weight L w) x (grad w x) = L * weight L w x * ‖grad w x‖^2 := by
  have hd : DifferentiableAt ℝ (fun z => w z - mean w) x := (h.dw x).sub_const _
  have hd' : DifferentiableAt ℝ (fun z => L * (w z - mean w)) x := hd.const_mul _
  unfold weight
  rw [fderiv_exp hd', fderiv_const_mul hd, fderiv_sub_const, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ← grad_dot, real_inner_self_eq_norm_sq]
  ring

lemma cut_constant (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ x ∈ shell n, cutoff x ≤ B ∧ ‖fderiv ℝ cutoff x‖ ≤ B := by
  obtain ⟨b,hb⟩ := (compact_shell n).exists_bound_of_continuousOn (cut_test n).c.continuousOn
  obtain ⟨c,hc⟩ := (compact_shell n).exists_bound_of_continuousOn (cut_test n).cder.continuousOn
  refine ⟨max 0 (max b c), le_max_left _ _, ?_⟩
  intro x hx
  exact ⟨le_max_of_le_right (le_max_of_le_left
    ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb x hx))),
    le_max_of_le_right (le_max_of_le_right (hc x hx))⟩

lemma cut_bound (h : Good w) {L B : ℝ} (hL : 0 < L) (hb : 0 ≤ B)
    {x : Space n} (hx : cutoff x ≤ B ∧ ‖fderiv ℝ cutoff x‖ ≤ B) :
    fderiv ℝ (weightedCut L w) x (grad w x) ≤
      B * (1 + 2 * weight (5*L) w x + high w x) + B * L * (weight (5*L) w x + high w x) := by
  have hi := ((fderiv ℝ cutoff x).le_opNorm (grad w x)).trans
    (mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _))
  rw [Real.norm_eq_abs] at hi
  have hp := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hi) (wp L w x).le
  have hj := mul_le_mul_of_nonneg_right hx.1
    (mul_nonneg (mul_nonneg hL.le (wp L w x).le) (sq_nonneg ‖grad w x‖))
  unfold weightedCut
  rw [fderiv_fun_mul ((cut_test n).d x) ((weight_cd h L).differentiable one_ne_zero x),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, weight_d h]
  linarith only [hp,hj,mul_le_mul_of_nonneg_left (exp_grad_one w x L) hb,
    mul_le_mul_of_nonneg_left (exp_grad w x L) (mul_nonneg hb hL.le)]

lemma ann_ibp (h : Good w) (L : ℝ) :
    (∫ x in ann n, weight L w x * F w x) ≤
    ∫ x in shell n, fderiv ℝ (weightedCut L w) x (grad w x) := by
  have hw := wt h L
  have ha : Continuous (fun x => weight L w x * F w x) := (wc h L).mul h.cf
  have hb : Continuous (fun x => weightedCut L w x * F w x) := hw.c.mul h.cf
  have hi : (∫ x in ann n, weight L w x * F w x) ≤ ∫ x in ann n, weightedCut L w x * F w x := by
    refine setIntegral_mono_on (ha.continuousOn.integrableOn_compact (compact_ann n))
      (hb.continuousOn.integrableOn_compact (compact_ann n)) (compact_ann n).measurableSet ?_
    intro x hx
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (wp L w x).le (cut_in hx)) (h.fnn _)
  have hj := setIntegral_le_integral (s := ann n) (hw.im h.cf)
    (.of_forall fun y => mul_nonneg (mul_nonneg (cut_nn _) (wp _ _ _).le) (h.fnn _))
  rw [ibpF hw h] at hj
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := shell n)
    (f := fun x => fderiv ℝ (weightedCut L w) x (grad w x))
    (fun x hx => by rw [cut_der_out w L hx]; rfl)]
  exact hi.trans hj

def ringCost (n : ℕ) (B L E : ℝ) :=
  B * ((∫ _ in shell n, (1:ℝ)) + 2 * E + gradCost n) + B * L * (E + gradCost n)

lemma ann_le (h : Good w) {B L E : ℝ} (hL : 0 < L) (hb : 0 ≤ B)
    (hc : ∀ x ∈ shell n, cutoff x ≤ B ∧ ‖fderiv ℝ cutoff x‖ ≤ B)
    (he : (∫ x in shell n, weight (5*L) w x) ≤ E) :
    (∫ x in ann n, weight L w x * F w x) ≤ ringCost n B L E := by
  have hg : (∫ x in shell n, high w x) ≤ gradCost n :=
    (setIntegral_mono_set (s := shell n) (ic (chigh h) 4) (.of_forall (high_nn _))
      (.of_forall (fun _ => @shell_sub n _))).trans (high_ball h)
  have ho : Integrable (fun _ : Space n => (1:ℝ)) (volume.restrict (shell n)) :=
    continuous_const.continuousOn.integrableOn_compact (compact_shell n)
  have hw : Integrable (weight (5*L) w) (volume.restrict (shell n)) :=
    (wc h _).continuousOn.integrableOn_compact (compact_shell n)
  have hi : Integrable (high w) (volume.restrict (shell n)) :=
    (chigh h).continuousOn.integrableOn_compact (compact_shell n)
  have h1 := ((ho.fun_add (hw.const_mul 2)).fun_add hi).const_mul B
  have h2 := (hw.fun_add hi).const_mul (B*L)
  refine (ann_ibp h L).trans ((setIntegral_mono_on ((wt h L).idv h.cg).integrableOn
    (h1.fun_add h2) (compact_shell n).measurableSet (fun x hx => cut_bound h hL hb (hc x hx))).trans ?_)
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_add (ho.fun_add (hw.const_mul 2)) hi, integral_add ho (hw.const_mul 2),
    integral_const_mul, integral_add hw hi]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num))) hg) hb)
    (mul_le_mul_of_nonneg_left (add_le_add he hg) (mul_nonneg hb hL.le))

lemma ann_bound (h : Good w) {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      (∫ x in ann n, weight L (zoom w 0 R) x * F (zoom w 0 R) x) ≤ C := by
  obtain ⟨E,he,hs⟩ := exp_bound h (show 0 < 5*L by positivity)
  obtain ⟨B,hb,hc⟩ := cut_constant n
  refine ⟨ringCost n B L E,?_,?_⟩
  · have := gc_nn n
    have : 0 ≤ (∫ _ in shell n, (1:ℝ)) := integral_nonneg fun _ => zero_le_one
    unfold ringCost
    positivity
  filter_upwards [hs] with R hR
  exact ann_le (h.zoomGood _ _) hL hb hc hR

/-- The Euclidean mass of the majorant and the cost of crossing a shell. -/
def potential (w : Space n → ℝ) (x : Space n) :=
  density (n-2:ℝ) w x * F w x

def energy (w : Space n → ℝ) (r : ℝ) := ∫ x in disk n r, potential w x

def lengthScale (w : Space n → ℝ) (r : ℝ) := r * Real.exp (mu w 0 r)

lemma pot_c (h : Good w) : Continuous (potential w) := by
  have := h.cw
  exact Continuous.mul (by unfold density; fun_prop) h.cf

lemma pot_nn (h : Good w) (x : Space n) : 0 ≤ potential w x :=
  mul_nonneg (Real.exp_pos _).le (h.fnn _)

lemma e_nn (h : Good w) (r : ℝ) : 0 ≤ energy w r := integral_nonneg (pot_nn h)

lemma basic_ann {f : Space n → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    (∫ x in disk n 2, f x) - (∫ x in disk n 1, f x) ≤ ∫ x in ann n, f x := by
  rw [← setIntegral_sdiff (t:=disk n 1) measurableSet_closedBall (ic hc 2)
    (closedBall_subset_closedBall (by norm_num))]
  have hs : disk n 2 \ disk n 1 ⊆ ann n := by
    intro x hx
    exact ⟨(not_le.mp (mt mem_closedBall_zero_iff.mpr hx.2)).le, mem_closedBall_zero_iff.mp hx.1⟩
  exact setIntegral_mono_set (s := disk n 2 \ disk n 1)
    (hc.continuousOn.integrableOn_compact (compact_ann n)) (.of_forall hn) (.of_forall (fun _ => @hs _))

lemma e_scale (h : Good w) (r : ℝ) (x : Space n) :
    r ^ n * potential w (r • x) =
    lengthScale w r ^ (n-2) * (weight (n-2:ℝ) (zoom w 0 r) x * F (zoom w 0 r) x) := by
  have he : Real.exp (mu w 0 r) ^ (n-2) * weight (n-2:ℝ) (zoom w 0 r) x =
      density (n-2:ℝ) w (r • x) := by
    rw [← Real.exp_nat_mul, Nat.cast_sub (show 2 ≤ n by linarith [h.dim]), Nat.cast_ofNat,
      weight, ← Real.exp_add, density, mu]
    congr 1
    rw [show zoom w 0 r x = w (r • x) by simp [zoom] ]
    ring
  have hr : r ^ n = r ^ (n-2) * r^2 := by rw [← pow_add, Nat.sub_add_cancel (by linarith [h.dim])]
  rw [potential, lengthScale, mul_pow, zoom_F h, zero_add, hr, ← he]
  ring

lemma e_diff (h : Good w) {r : ℝ} (hr : 0 < r) :
    energy w (2*r) - energy w r ≤ lengthScale w r ^ (n-2) *
      (∫ x in ann n, weight (n-2:ℝ) (zoom w 0 r) x * F (zoom w 0 r) x) := by
  have hc : Continuous (fun x => potential w (r • x)) :=
    (pot_c h).comp (show Continuous (fun x : Space n => r • x) by fun_prop)
  have he : energy w r = r^n * (∫ y in disk n 1, potential w (r • y)) := by
    simpa only [mul_one,energy] using disk_scale (potential w) hr 1
  rw [he, energy, mul_comm 2, disk_scale _ hr, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left (basic_ann hc (fun x => pot_nn h _)) (pow_nonneg hr.le n)).trans ?_
  rw [← integral_const_mul, ← integral_const_mul]
  simp_rw [e_scale h r]
  exact le_rfl

lemma e_bound (h : Good w) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop,
    energy w (2*r) ≤ energy w r + C * lengthScale w r ^ (n-2) := by
  obtain ⟨C,hc,he⟩ := ann_bound h (show 0 < (n:ℝ)-2 by linarith [h.nd])
  refine ⟨C,hc,?_⟩
  filter_upwards [he, eventually_gt_atTop (0:ℝ)] with r hh hr
  have hl : 0 ≤ lengthScale w r := mul_nonneg hr.le (Real.exp_pos _).le
  linarith only [e_diff h hr, mul_le_mul_of_nonneg_left hh (pow_nonneg hl (n-2))]

lemma interior_lower (h : Good w) {r : ℝ} (hr : 0 < r) {z : Space n} (hz : ‖z‖ ≤ r) :
    Real.exp (mu w 0 r) ≤ Real.exp (4 * speed n) * Real.exp (w z) := by
  have hb : ‖r⁻¹ • z‖ ≤ 4 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr]
    linarith
  have he := lower (h.zoomGood 0 r) hb
  rw [show zoom w 0 r (r⁻¹ • z) = w z by simp [zoom, smul_inv_smul₀ hr.ne'] ] at he
  rw [← Real.exp_add, Real.exp_le_exp, mu]
  linarith

def vel (w : Space n → ℝ) (γ : ℝ → Space n) (s : ℝ) :=
  Real.exp (w (γ s)) * ‖deriv γ s‖

def len (w : Space n → ℝ) (γ : ℝ → Space n) (s : ℝ) :=
  ∫ t in (0:ℝ)..s, vel w γ t

variable {γ : ℝ → Space n}

lemma vel_nn (w : Space n → ℝ) (γ : ℝ → Space n) (s : ℝ) : 0 ≤ vel w γ s :=
  mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

lemma len_nn (w : Space n → ℝ) (γ : ℝ → Space n) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ len w γ t :=
  intervalIntegral.integral_nonneg ht (fun s _ => vel_nn w γ s)

lemma cv (h : Good w) (hg : ContDiff ℝ 1 γ) : Continuous (vel w γ) :=
  (h.cw.comp hg.continuous).rexp.mul (hg.continuous_deriv le_rfl).norm

lemma first_hit (hg : Continuous γ) {r t : ℝ} (ht : 0 ≤ t)
    (h0 : ‖γ 0‖ ≤ r) (h1 : r ≤ ‖γ t‖) :
    ∃ b ∈ Icc 0 t, ‖γ b‖ = r ∧ ∀ s ∈ Icc 0 b, ‖γ s‖ ≤ r := by
  let S := Icc 0 t ∩ (fun s => ‖γ s‖) ⁻¹' {r}
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hg.norm)
  obtain ⟨z,hz,hzr⟩ := intermediate_value_Icc ht hg.norm.continuousOn (show r ∈ Icc _ _ from ⟨h0,h1⟩)
  obtain ⟨b,hb,hm⟩ := hc.exists_isMinOn ⟨z,hz,hzr⟩ continuousOn_id
  have he : ‖γ b‖ = r := hb.2
  refine ⟨b,hb.1,he,?_⟩
  intro s hs
  by_contra! hh
  obtain ⟨a,ha,har⟩ := intermediate_value_Icc hs.1 hg.norm.continuousOn (show r ∈ Icc _ _ from ⟨h0,hh.le⟩)
  have hl : b ≤ a := hm (show a ∈ S from ⟨⟨ha.1,ha.2.trans (hs.2.trans hb.1.2)⟩,har⟩)
  have : b = s := le_antisymm (hl.trans ha.2) hs.2
  rw [← this,he] at hh
  exact lt_irrefl _ hh

def factor (n : ℕ) := 2 * Real.exp (4 * speed n)
lemma factor_pos (n : ℕ) : 0 < factor n := by unfold factor; positivity

lemma cross (h : Good w) (hg : ContDiff ℝ 1 γ) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (h0 : ‖γ 0‖ ≤ r) (h1 : 2*r ≤ ‖γ t‖) :
    ∃ a ∈ Icc 0 t, r ≤ ‖γ a‖ ∧ lengthScale w (2*r) ≤ factor n * (len w γ t - len w γ a) := by
  obtain ⟨b,hb,he,hb'⟩ := first_hit hg.continuous ht (show ‖γ 0‖ ≤ 2*r by linarith) h1
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc hb.1 hg.continuous.norm.continuousOn
    (show r ∈ Icc ‖γ 0‖ ‖γ b‖ from ⟨h0,by linarith⟩)
  change ‖γ a‖ = r at ha'
  refine ⟨a,⟨ha.1,ha.2.trans hb.2⟩,ha'.ge,?_⟩
  have hd := hg.continuous_deriv le_rfl
  have hv := cv h hg
  have ha1 : r ≤ ∫ s in a..b, ‖deriv γ s‖ := by
    refine le_trans ?_ (intervalIntegral.norm_integral_le_integral_norm (f := deriv γ) ha.2)
    rw [intervalIntegral.integral_deriv_eq_sub (fun s _ => hg.differentiable one_ne_zero s)
      (hd.intervalIntegrable a b)]
    linarith [norm_le_norm_sub_add (γ b) (γ a)]
  have ha2 : Real.exp (mu w 0 (2*r)) * (∫ s in a..b, ‖deriv γ s‖) ≤
      Real.exp (4 * speed n) * (∫ s in a..b, vel w γ s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ha.2
      ((continuous_const.mul hd.norm).intervalIntegrable a b)
      ((continuous_const.mul hv).intervalIntegrable a b) ?_
    intro s hs
    have hl := interior_lower h (by positivity : 0 < 2*r) (hb' s ⟨ha.1.trans hs.1,hs.2⟩)
    simpa only [vel, mul_assoc] using mul_le_mul_of_nonneg_right hl (norm_nonneg (deriv γ s))
  have ha3 : (∫ s in a..b, vel w γ s) ≤ len w γ t - len w γ a := by
    have hm := intervalIntegral.integral_mono_interval (le_refl a) ha.2 hb.2
      (.of_forall (vel_nn w γ)) (hv.intervalIntegrable (μ:=volume) a t)
    have hs := intervalIntegral.integral_add_adjacent_intervals (hv.intervalIntegrable (μ:=volume) 0 a)
      (hv.intervalIntegrable a t)
    unfold len
    linarith
  unfold lengthScale factor
  linarith only [mul_le_mul_of_nonneg_left ha1 (Real.exp_pos (mu w 0 (2*r))).le,ha2,
    mul_le_mul_of_nonneg_left ha3 (Real.exp_pos (4 * speed n)).le]

lemma power_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {d : ℕ} (hd : 0 < d) :
    a^d + b^d ≤ (a+b)^d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ, pow_succ, pow_succ, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (le_add_of_nonneg_right hb) _) ha)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb (le_add_of_nonneg_left ha) _) hb)

def dyad (r : ℝ) (i : ℕ) := (2:ℝ)^i * r

lemma dyad_next (r : ℝ) (i : ℕ) : dyad r (i+1) = 2 * dyad r i := by
  unfold dyad
  rw [pow_succ', mul_assoc]

lemma dyad_ge {r : ℝ} (hr : 0 < r) (i : ℕ) : r ≤ dyad r i :=
  le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))

lemma len_mono (h : Good w) (hg : ContDiff ℝ 1 γ) {a t : ℝ} (ha : a ∈ Icc 0 t) :
    len w γ a ≤ len w γ t :=
  intervalIntegral.integral_mono_interval le_rfl ha.1 ha.2 (.of_forall (vel_nn w γ))
    ((cv h hg).intervalIntegrable _ _)

set_option maxHeartbeats 600000 in
lemma cross_sum (h : Good w) (hg : ContDiff ℝ 1 γ) {r C : ℝ} (hr : 0 < r) (hc : 0 ≤ C)
    (he : ∀ R ≥ r, energy w (2*R) ≤ energy w R + C * lengthScale w R ^ (n-2))
    (h0 : ‖γ 0‖ ≤ r) (i : ℕ) {t : ℝ} (ht : 0 ≤ t) (hx : dyad r i ≤ ‖γ t‖) :
    energy w (2*dyad r i) ≤ energy w (2*r) + C * factor n ^ (n-2) * len w γ t ^ (n-2) := by
  have hb := factor_pos n
  induction i generalizing t with
  | zero =>
    rw [show dyad r 0 = r by simp [dyad] ]
    have := len_nn w γ ht
    exact le_add_of_nonneg_right (by positivity)
  | succ i ih =>
    rw [dyad_next] at hx ⊢
    have hri := hr.trans_le (dyad_ge hr i)
    obtain ⟨a,ha,ha',hspan⟩ := cross h hg hri ht (h0.trans (dyad_ge hr i)) hx
    have hi := ih ha.1 ha'
    have hs := he (2 * dyad r i) (by linarith [dyad_ge hr i])
    have hn : 0 < n - 2 := by have := h.dim; omega
    have hp := power_sum (len_nn w γ ha.1) (sub_nonneg.mpr (len_mono h hg ha)) hn
    rw [add_sub_cancel] at hp
    have hl : 0 ≤ lengthScale w (2*dyad r i) := by unfold lengthScale; positivity
    have hq := pow_le_pow_left₀ hl hspan (n-2)
    rw [mul_pow] at hq
    linarith only [hi,hs,mul_le_mul_of_nonneg_left hq hc,
      mul_le_mul_of_nonneg_left hp (mul_nonneg hc (pow_nonneg hb.le (n-2)))]

lemma energy_cover (h : Good w) (p : Space n) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ D : ℝ, 1 ≤ D → ∀ γ : ℝ → Space n, ContDiff ℝ 1 γ → γ 0 = p → len w γ 1 ≤ D →
      ∃ i : ℕ, γ 1 ∈ disk n (2*dyad r i) ∧ energy w (2*dyad r i) ≤ C * D ^ (n-2) := by
  obtain ⟨B,hb,he⟩ := e_bound h
  obtain ⟨r,hrr⟩ := eventually_atTop.mp
    (((eventually_gt_atTop (0:ℝ)).and (eventually_ge_atTop ‖p‖)).and he)
  obtain ⟨hr,hp⟩ := (hrr r le_rfl).1
  have hbnd := fun R hR => (hrr R hR).2
  let A := B * factor n ^ (n-2)
  have ha : 0 ≤ A := mul_nonneg hb (pow_nonneg (factor_pos n).le _)
  have hE := e_nn h (2*r)
  refine ⟨r,energy w (2*r) + A,hr,add_nonneg hE ha,?_⟩
  intro D hD γ hg hg0 hl
  have hbase := le_mul_of_one_le_right hE (one_le_pow₀ (n:=n-2) hD)
  rw [add_mul]
  rcases le_total ‖γ 1‖ r with hx|hx
  · refine ⟨0,?_⟩
    rw [show dyad r 0 = r by simp [dyad], mem_closedBall_zero_iff]
    exact ⟨by linarith, hbase.trans (le_add_of_nonneg_right
      (mul_nonneg ha (pow_nonneg (zero_le_one.trans hD) _)))⟩
  obtain ⟨i,hi,hs⟩ := exists_nat_pow_near ((one_le_div hr).mpr hx) (show (1:ℝ) < 2 by norm_num)
  rw [le_div_iff₀ hr] at hi
  rw [div_lt_iff₀ hr, pow_succ', mul_assoc] at hs
  have h0 : ‖γ 0‖ ≤ r := by rw [hg0]; exact hp
  refine ⟨i,mem_closedBall_zero_iff.mpr hs.le,?_⟩
  exact (cross_sum h hg hr hb hbnd h0 i zero_le_one hi).trans (add_le_add hbase
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (len_nn w γ zero_le_one) hl _) ha))

lemma arc_eq (h : Good w) (x : Space n) :
    density ((n-2:ℝ)/2) w x ^ (2/((n:ℝ)-2)) = Real.exp (w x) := by
  unfold density
  rw [Real.rpow_def_of_pos (Real.exp_pos _) _, Real.log_exp]
  congr 1
  have hn : (n:ℝ)-2 ≠ 0 := by linarith [h.nd]
  field_simp

lemma short_path (h : Good w) (p x : Space n) {D : ℝ}
    (hd : conformalDist (density ((n-2:ℝ)/2) w) p x < D) :
    ∃ γ : ℝ → Space n, ContDiff ℝ 1 γ ∧ γ 0 = p ∧ γ 1 = x ∧ len w γ 1 ≤ D := by
  unfold conformalDist at hd
  simp_rw [arc_eq h] at hd
  let S := {L : ℝ | ∃ γ : ℝ → Space n, ContDiff ℝ 1 γ ∧ γ 0 = p ∧ γ 1 = x ∧ L = len w γ 1}
  have hs : S.Nonempty := by
    refine ⟨_,(fun t => p + t • (x-p)),by fun_prop,by simp,by simp, rfl⟩
  obtain ⟨_,⟨γ,hg,h0,h1,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt hs hd
  exact ⟨γ,hg,h0,h1,hlt.le⟩

def originalMass (u : Space n → ℝ) (x : Space n) := ENNReal.ofReal (u x * (-(Δ u) x))

lemma majorant (h : Good w) (R : ℝ) :
    (∫⁻ x in disk n R, originalMass (density ((n-2:ℝ)/2) w) x) ≤
      ENNReal.ofReal (((n-2:ℝ)/2) * energy w R) := by
  have hc : 0 ≤ ((n-2:ℝ)/2) := by linarith [h.nd]
  rw [energy, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
    ((ic (pot_c h) R).integrable.const_mul _) (.of_forall fun x => mul_nonneg hc (pot_nn h x))]
  refine lintegral_mono fun x => ENNReal.ofReal_mono ?_
  unfold potential
  rw [← mul_assoc]
  exact mass_le h x

/-- Use a countable directed union of disks whose mass is affordable.
This does not require prior measurability of the intrinsic ball. -/
lemma ball_bound (h : Good w) (p : Space n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ D : ℝ in atTop,
      (∫⁻ x in {x | conformalDist (density ((n-2:ℝ)/2) w) p x < D},
        originalMass (density ((n-2:ℝ)/2) w) x) ≤ ENNReal.ofReal (C * D^(n-2)) := by
  obtain ⟨r,B,_,hb,he⟩ := energy_cover h p
  have hc : 0 ≤ ((n-2:ℝ)/2) := by linarith [h.nd]
  refine ⟨_,mul_nonneg hc hb,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with D hD
  let I := {i : ℕ // energy w (2 * dyad r i) ≤ B * D^(n-2)}
  let s (i : I) := disk n (2 * dyad r i.val)
  have hd : Directed (· ⊆ ·) s := by
    intro i j
    rcases le_total (2*dyad r i.val) (2*dyad r j.val) with hle|hle
    · exact ⟨j, closedBall_subset_closedBall hle, Subset.rfl⟩
    · exact ⟨i, Subset.rfl, closedBall_subset_closedBall hle⟩
  have hs : {x | conformalDist (density ((n-2:ℝ)/2) w) p x < D} ⊆ ⋃ i, s i := by
    intro x hx
    obtain ⟨γ,hg,h0,h1,hl⟩ := short_path h p x hx
    obtain ⟨i,hi,hb'⟩ := he D hD γ hg h0 hl
    rw [h1] at hi
    exact mem_iUnion.mpr ⟨⟨i,hb'⟩,hi⟩
  refine (lintegral_mono_set hs).trans ?_
  rw [setLIntegral_iUnion_of_directed _ hd, mul_assoc]
  exact iSup_le fun i => (majorant h (2 * dyad r i.val)).trans
    (ENNReal.ofReal_mono (mul_le_mul_of_nonneg_left i.property hc))

end ConformalMass

open ConformalMass

theorem OMA.solution : type_of% @OMA.S_mo_511764.main := by
  intro n hn u hu hp _ _ hr p
  have hn' : (n:ℝ)-2 ≠ 0 := by
    have : 3 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  let w := fun x => (2 / ((n:ℝ)-2)) * Real.log (u x)
  have hw : ContDiff ℝ 2 w := contDiff_const.mul
    ((contDiff_infty.mp hu 2).log (fun x => (hp x).ne'))
  have he : density ((n-2:ℝ)/2) w = u := by
    funext x
    unfold density w
    rw [show ((n:ℝ)-2)/2 * (2/((n:ℝ)-2) * Real.log (u x)) = Real.log (u x) by field_simp]
    exact Real.exp_log (hp x)
  have hg := density_good hn hw (by rwa [he])
  have hb := ball_bound hg p
  rw [he] at hb
  exact hb

end

