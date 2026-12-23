import OMAReductions.R_mo_472424_R1
import Mathlib

-- mo-472424.R1.H2: projection of the merged statement proof proofs/mo-472424.lean (landed by site claim c202612180430032536223755),
-- reused verbatim below and specialised to H2 of the reduction by @bigdegenenergy (PR #301439).

/-! The maximum principle and the upper model on smaller disks. -/

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

theorem diskOpen : IsOpen disk := isOpen_ball

theorem inDisk {x : Plane} : x ∈ disk ↔ ‖x‖ < 1 := mem_ball_zero_iff

theorem lap_disk (u : Plane → ℝ) {x : Plane} (hx : x ∈ disk) :
    laplacianWithin u disk x = Δ u x := by
  rw [laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis u diskOpen.uniqueDiffOn hx,
    iteratedFDerivWithin_of_isOpen 2 diskOpen hx,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]

def Regular (q : Plane → ℝ) : Prop :=
  ContDiffOn ℝ ∞ q disk ∧ ∀ x ∈ disk, 0 < q x

theorem regular_of_smooth {q : Plane → ℝ} (hq : smoothMetric q) : Regular q :=
  ⟨hq.1, hq.2.1⟩

theorem lap_log {q : Plane → ℝ} (hq : Regular q) {x : Plane} (hx : x ∈ disk) :
    Δ (fun y => Real.log (q y)) x = -curvature q x * (2 * q x) := by
  unfold curvature
  rw [lap_disk _ hx, neg_div, neg_neg, div_mul_cancel₀ _ (by have := hq.2 x hx; positivity)]

theorem logSmooth {q : Plane → ℝ} (hq : Regular q) {x : Plane} (hx : x ∈ disk) :
    ContDiffAt ℝ 2 (fun y => Real.log (q y)) x :=
  ((hq.1.contDiffAt (diskOpen.mem_nhds hx)).of_le (show (2 : ℕ∞ω) ≤ ∞ by exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).log (hq.2 x hx).ne'

/-- One-dimensional second derivative test using the mean value theorem. -/
theorem second_test {f g : ℝ → ℝ} {a : ℝ}
    (h : IsLocalMax f 0) (df : ∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t)
    (dg : HasDerivAt g a 0) : a ≤ 0 := by
  by_contra! ha
  have gz : g 0 = 0 := df.self_of_nhds.deriv.symm.trans h.deriv_eq_zero
  have pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → 0 < g t := by
    apply (eventually_nhdsWithin_iff (s := Ioi (0 : ℝ)) (p := fun t => 0 < g t)).mp
    filter_upwards [dg.tendsto_slope_zero_right.eventually (lt_mem_nhds ha),
      self_mem_nhdsWithin] with t ht ht'
    simp only [zero_add, gz, sub_zero, smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_nonneg.mpr (le_of_lt ht'))
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.mp ((df.and pos).and h)
  have H' (t : ℝ) (ht : t ∈ Icc 0 (r/2)) := H (y := t) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2])
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g (show 0 < r/2 by positivity)
    (fun t ht => (H' t ht).1.1.continuousAt.continuousWithinAt)
    (fun t ht => (H' t (Ioo_subset_Icc_self ht)).1.1)
  have hc' := (H' c (Ioo_subset_Icc_self hc)).1.2 hc.1
  rw [he] at hc'
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (H' _ (right_mem_Icc.mpr (by positivity))).2)
    (by linarith))) hc'

def hess (u : Plane → ℝ) (x v : Plane) : ℝ := fderiv ℝ (fderiv ℝ u) x v v

theorem line_derivs {u : Plane → ℝ} {x : Plane} (hu : ContDiffAt ℝ 2 u x) (v : Plane) :
    (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => u (x + s • v))
      (fderiv ℝ u (x + t • v) v) t) ∧
    HasDerivAt (fun t : ℝ => fderiv ℝ u (x + t • v) v) (hess u x v) 0 := by
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  constructor
  · have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
      simpa using (d 0).continuousAt.tendsto
    filter_upwards [ht.eventually (hu.eventually (by simp))] with t ht'
    exact (ht'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (d t)
  · have hd : DifferentiableAt ℝ (fderiv ℝ u) (x + (0 : ℝ) • v) := by
      simpa using (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hd' := hd.hasFDerivAt.comp_hasDerivAt 0 (d 0)
    have ha := hd'.clm_apply (hasDerivAt_const (0 : ℝ) v)
    simp only [zero_smul, add_zero, map_zero, Function.comp_apply] at ha
    exact ha

theorem lap_trace (u : Plane → ℝ) (x : Plane) (b : OrthonormalBasis (Fin 2) ℝ Plane) :
    Δ u x = ∑ i, hess u x (b i) := by
  simp [laplacian_eq_iteratedFDeriv_orthonormalBasis u b, iteratedFDeriv_two_apply, hess]

theorem lap_max {u : Plane → ℝ} {x : Plane} (hu : ContDiffAt ℝ 2 u x)
    (hm : IsLocalMax u x) : Δ u x ≤ 0 := by
  rw [lap_trace _ _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  apply Finset.sum_nonpos
  intro i _
  let v := EuclideanSpace.basisFun (Fin 2) ℝ i
  apply second_test (g := fun t : ℝ => fderiv ℝ u (x + t • v) v)
    _ (line_derivs hu v).1 (line_derivs hu v).2
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).continuousAt
      (x := 0) |>.tendsto
  simpa [IsLocalMax, IsMaxFilter] using ht.eventually hm

end DiskProof
end

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

def gap (R : ℝ) (x : Plane) := R ^ 2 - ‖x‖ ^ 2

def barrier (R : ℝ) (x : Plane) := Real.log (gap R x)

theorem gap_cont (R : ℝ) : Continuous (gap R) := by unfold gap; fun_prop

theorem gap_pos {R : ℝ} {x : Plane} (hx : x ∈ ball (0 : Plane) R) : 0 < gap R x :=
  sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg x, mem_ball_zero_iff.mp hx])
    (mem_ball_zero_iff.mp hx))

theorem subdisk {R : ℝ} (hR : R < 1) : closedBall (0 : Plane) R ⊆ disk :=
  fun _ hx => inDisk.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt hR)

theorem barrier_smooth {R : ℝ} {x : Plane} (hx : x ∈ ball (0 : Plane) R) :
    ContDiffAt ℝ 2 (barrier R) x :=
  (contDiffAt_const.sub (contDiff_norm_sq (𝕜 := ℝ) (E := Plane)).contDiffAt).log (gap_pos hx).ne'

theorem barrier_hess {R : ℝ} {x : Plane} (hx : x ∈ ball (0 : Plane) R) (v : Plane) :
    hess (barrier R) x v =
      (-(2 * ‖v‖ ^ 2) * gap R x - 4 * ⟪x, v⟫_ℝ ^ 2) / gap R x ^ 2 := by
  let p := fun t : ℝ => x + t • v
  have dp (t : ℝ) : HasDerivAt p v t := by
    simpa [p] using ((hasDerivAt_id' t).smul_const v).const_add x
  have dg (t : ℝ) : HasDerivAt (fun s => gap R (p s)) (-(2 * ⟪p t, v⟫_ℝ)) t :=
    (dp t).norm_sq.const_sub _
  have h0 : p 0 = x := by simp [p]
  have g0 : gap R (p 0) ≠ 0 := h0.symm ▸ (gap_pos hx).ne'
  obtain ⟨hd, hdd⟩ := line_derivs (barrier_smooth hx) v
  have eq : (fun t => fderiv ℝ (barrier R) (p t) v) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => -(2 * ⟪p t, v⟫_ℝ) / gap R (p t)) := by
    filter_upwards [hd, (dg 0).continuousAt.eventually_ne g0] with t ht ht'
    exact ht.unique ((dg t).log ht')
  have hn := (((dp 0).inner ℝ (hasDerivAt_const (0 : ℝ) v)).const_mul 2).neg
  have he := (hdd.congr_of_eventuallyEq eq.symm).unique (hn.div (dg 0) g0)
  rw [he, Pi.neg_apply, h0, inner_zero_right, zero_add, real_inner_self_eq_norm_sq]
  ring

theorem lap_barrier {R : ℝ} {x : Plane} (hx : x ∈ ball (0 : Plane) R) :
    Δ (barrier R) x = -(4 * R ^ 2) / gap R x ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [lap_trace _ _ b]
  simp_rw [barrier_hess hx, b.norm_eq_one]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, b.sum_sq_inner_left]
  simp [gap]
  ring

theorem penalized_lap {u : Plane → ℝ} {x : Plane} {R : ℝ} (c : ℝ)
    (hu : ContDiffAt ℝ 2 u x) (hx : x ∈ ball (0 : Plane) R)
    (hm : IsLocalMax (fun y => u y + c * barrier R y) x) :
    Δ u x ≤ c * (4 * R ^ 2 / gap R x ^ 2) := by
  have hs := barrier_smooth hx
  have hc : ContDiffAt ℝ 2 (c • barrier R) x := by
    exact (contDiffAt_const (c := c)).mul hs
  have h := lap_max (hu.add hc) hm
  change Δ (u + c • barrier R) x ≤ 0 at h
  rw [hu.laplacian_add hc, laplacian_smul c hs, lap_barrier hx,
    smul_eq_mul, neg_div, mul_neg] at h
  linarith

end DiskProof
end

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

/-- The compact maximum is positive and hence avoids the boundary. -/
theorem upper_radius {q : Plane → ℝ} {b R : ℝ} (hb : 0 < b) (hq : Regular q)
    (hk : ∀ x ∈ disk, curvature q x ≤ -b) (hR : R < 1)
    {x : Plane} (hx : x ∈ ball (0 : Plane) R) :
    b * q x * gap R x ^ 2 ≤ 4 * R ^ 2 := by
  let f := fun y => q y * gap R y ^ 2
  have hc : ContinuousOn f (closedBall 0 R) :=
    (hq.1.continuousOn.mono (subdisk hR)).mul ((gap_cont R).pow 2).continuousOn
  have hx' := ball_subset_closedBall hx
  obtain ⟨p, hp, hm⟩ := (isCompact_closedBall (0 : Plane) R).exists_isMaxOn ⟨x, hx'⟩ hc
  have hxq := hq.2 x (subdisk hR hx')
  have hf : 0 < f p :=
    (mul_pos hxq (pow_pos (gap_pos hx) 2)).trans_le (hm hx')
  have hp' : p ∈ ball (0 : Plane) R := by
    rw [mem_ball_zero_iff]
    refine (mem_closedBall_zero_iff.mp hp).lt_of_ne ?_
    intro he
    simp [f, gap, he] at hf
  have hd := subdisk hR hp
  have logf (z : Plane) (hz : z ∈ ball (0 : Plane) R) :
      Real.log (f z) = Real.log (q z) + 2 * barrier R z := by
    have hqz := hq.2 z (subdisk hR (ball_subset_closedBall hz))
    rw [show f z = _ from rfl, Real.log_mul hqz.ne' (pow_pos (gap_pos hz) 2).ne',
      Real.log_pow]
    norm_num [barrier]
  have hmax : IsLocalMax (fun z => Real.log (q z) + 2 * barrier R z) p := by
    filter_upwards [isOpen_ball.mem_nhds hp'] with z hz
    rw [← logf z hz, ← logf p hp']
    exact Real.log_le_log (mul_pos (hq.2 z (subdisk hR (ball_subset_closedBall hz)))
      (pow_pos (gap_pos hz) _)) (hm (ball_subset_closedBall hz))
  have h := penalized_lap 2 (logSmooth hq hd) hp' hmax
  rw [lap_log hq hd, ← mul_div_assoc, le_div_iff₀ (pow_pos (gap_pos hp') 2)] at h
  have hkp : b ≤ -curvature q p := by linarith [hk p hd]
  calc
    _ = b * f x := mul_assoc _ _ _
    _ ≤ b * f p := mul_le_mul_of_nonneg_left (hm hx') hb.le
    _ ≤ -curvature q p * f p := mul_le_mul_of_nonneg_right hkp hf.le
    _ ≤ _ := by unfold f; linarith

theorem ahlfors_upper {q : Plane → ℝ} {b : ℝ} (hb : 0 < b) (hq : Regular q)
    (hk : ∀ x ∈ disk, curvature q x ≤ -b) {x : Plane} (hx : x ∈ disk) :
    q x ≤ 4 / (b * gap 1 x ^ 2) := by
  have hc : Continuous (fun R : ℝ => b * q x * gap R x ^ 2) := by
    unfold gap
    fun_prop
  have ht : Continuous (fun R : ℝ => 4 * R ^ 2) := by fun_prop
  have h : b * q x * gap 1 x ^ 2 ≤ 4 * (1 : ℝ) ^ 2 := by
    apply le_of_tendsto_of_tendsto (hc.continuousWithinAt (s := Iio 1) (x := 1))
      (ht.continuousWithinAt (s := Iio 1) (x := 1))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (inDisk.mp hx))] with R hR hxR
    exact upper_radius hb hq hk hR (mem_ball_zero_iff.mpr hxR)
  rw [le_div_iff₀ (mul_pos hb (pow_pos (gap_pos hx) 2))]
  linarith

end DiskProof
end

/-! An interior derivative estimate by reflecting the second point of a pair. -/

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

def Second (f : ℝ → ℝ) (a : ℝ) :=
  ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t) ∧ HasDerivAt g a 0

namespace Second
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem add (h : Second f a) (k : Second g b) :
    Second (fun t => f t + g t) (a + b) := by
  obtain ⟨u, hu, du⟩ := h
  obtain ⟨v, hv, dv⟩ := k
  refine ⟨fun t => u t + v t, ?_, du.add dv⟩
  filter_upwards [hu, hv] with t ht ht' using ht.add ht'

theorem sub (h : Second f a) (k : Second g b) :
    Second (fun t => f t - g t) (a - b) := by
  obtain ⟨u, hu, du⟩ := h
  obtain ⟨v, hv, dv⟩ := k
  refine ⟨fun t => u t - v t, ?_, du.sub dv⟩
  filter_upwards [hu, hv] with t ht ht' using ht.sub ht'

theorem scale (c : ℝ) (h : Second f a) : Second (fun t => c * f t) (c * a) := by
  obtain ⟨u, hu, du⟩ := h
  refine ⟨fun t => c * u t, ?_, du.const_mul c⟩
  filter_upwards [hu] with t ht using ht.const_mul c

theorem max (h : Second f a) (hm : IsLocalMax f 0) : a ≤ 0 := by
  obtain ⟨u, hu, du⟩ := h
  exact second_test hm hu du

theorem line {u : Plane → ℝ} {x : Plane} (h : ContDiffAt ℝ 2 u x) (v : Plane) :
    Second (fun t : ℝ => u (x + t • v)) (hess u x v) :=
  ⟨_, line_derivs h v⟩

theorem square (x v z : Plane) :
    Second (fun t : ℝ => ‖x + t • v - z‖ ^ 2) (2 * ‖v‖ ^ 2) := by
  let p := fun t : ℝ => x + t • v - z
  have dp (t : ℝ) : HasDerivAt p v t := by
    simpa [p] using (((hasDerivAt_id' t).smul_const v).const_add x).sub_const z
  refine ⟨fun t => 2 * ⟪p t, v⟫_ℝ, Eventually.of_forall fun t => (dp t).norm_sq, ?_⟩
  simpa [real_inner_self_eq_norm_sq] using
    ((dp 0).inner ℝ (hasDerivAt_const (0 : ℝ) v)).const_mul 2

theorem distance {x y v w : Plane} {s : ℝ} (hs : v - w = s • (x - y)) :
    Second (fun t : ℝ => ‖x + t • v - (y + t • w)‖) 0 := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t * s :=
    (show Continuous (fun t : ℝ => 1 + t * s) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp))
  refine ⟨fun _ => s * ‖x - y‖, ?_, hasDerivAt_const _ _⟩
  filter_upwards [h.eventually_nhds] with t ht
  have d : HasDerivAt (fun u : ℝ => (1 + u * s) * ‖x - y‖) (s * ‖x - y‖) t := by
    simpa using ((((hasDerivAt_id' t).mul_const s).const_add 1).mul_const ‖x - y‖)
  apply d.congr_of_eventuallyEq
  filter_upwards [ht] with u hu
  rw [show x + u • v - (y + u • w) = (1 + u * s) • (x - y) by
    rw [add_smul, one_smul, mul_smul, ← hs, smul_sub]; abel,
    norm_smul, Real.norm_eq_abs, abs_of_pos hu]

theorem separation (x y v w : Plane) :
    Second (fun t : ℝ => ‖x + t • v - (y + t • w)‖ ^ 2) (2 * ‖v - w‖ ^ 2) := by
  have e : (fun t : ℝ => ‖x + t • v - (y + t • w)‖ ^ 2) =
      (fun t : ℝ => ‖x + t • (v - w) - y‖ ^ 2) := by
    ext t
    rw [smul_sub, show x + t • v - (y + t • w) = x + (t • v - t • w) - y by abel]
  rw [e]
  exact square _ _ _

end Second

def test (u : Plane → ℝ) (z : Plane) (L P : ℝ) (x y : Plane) :=
  u x - u y - L * ‖x - y‖ + 2 * P * ‖x - y‖ ^ 2 -
    P * (‖x - z‖ ^ 2 + ‖y - z‖ ^ 2)

theorem test_line {u : Plane → ℝ} {z x y v w : Plane} {L P s : ℝ}
    (hx : ContDiffAt ℝ 2 u x) (hy : ContDiffAt ℝ 2 u y) (hs : v - w = s • (x - y))
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hm : ∀ᶠ t : ℝ in 𝓝 0, test u z L P (x + t • v) (y + t • w) ≤ test u z L P x y) :
    hess u x v - hess u y w + 4 * P * ‖v - w‖ ^ 2 - 4 * P ≤ 0 := by
  have h := ((((Second.line hx v).sub (Second.line hy w)).sub
    ((Second.distance hs).scale L)).add ((Second.separation x y v w).scale (2 * P))).sub
      (((Second.square x v z).add (Second.square y w z)).scale P)
  have h' := h.max (by
    change IsLocalMax (fun t : ℝ => test u z L P (x + t • v) (y + t • w)) 0
    simpa [IsLocalMax, IsMaxFilter] using hm)
  rw [hv, hw] at h'
  linarith

end DiskProof
end

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

open Submodule

def mirror (d : Plane) : Plane ≃ₗᵢ[ℝ] Plane := (ℝ ∙ d)ᗮ.reflection

theorem mirror_diff (d v : Plane) :
    v - mirror d v = (2 * (⟪d, v⟫_ℝ / ‖d‖ ^ 2)) • d := by
  unfold mirror
  rw [reflection_orthogonal_apply, reflection_singleton_apply, mul_smul]
  module

theorem mirror_sum {d : Plane} (hd : d ≠ 0) (b : OrthonormalBasis (Fin 2) ℝ Plane) :
    ∑ i, ‖b i - mirror d (b i)‖ ^ 2 = 4 := by
  have h : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have e (i : Fin 2) : ‖b i - mirror d (b i)‖ ^ 2 = 4 * ⟪d, b i⟫_ℝ ^ 2 / ‖d‖ ^ 2 := by
    rw [mirror_diff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  simp_rw [e]
  rw [← Finset.sum_div, ← Finset.mul_sum, b.sum_sq_inner_left, mul_div_cancel_right₀ _ (pow_ne_zero 2 h)]

/-- Reflect the displacement of the second point across the perpendicular bisector.
The distance term is affine in each of these variations near zero. -/
theorem reflected_max {u : Plane → ℝ} {z x y : Plane} {L P R : ℝ}
    (hx : ContDiffAt ℝ 2 u x) (hy : ContDiffAt ℝ 2 u y) (hne : x ≠ y)
    (hi : x ∈ ball z R) (hj : y ∈ ball z R)
    (hm : ∀ a ∈ closedBall z R, ∀ b ∈ closedBall z R,
      test u z L P a b ≤ test u z L P x y) :
    Δ u x - Δ u y + 8 * P ≤ 0 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let c := b.map (mirror (x - y))
  have h (i : Fin 2) : hess u x (b i) - hess u y (c i) +
      4 * P * ‖b i - c i‖ ^ 2 - 4 * P ≤ 0 := by
    apply test_line (L := L) (z := z) hx hy (mirror_diff (x - y) (b i))
      (b.norm_eq_one i) (c.norm_eq_one i)
    have h₁ : ∀ᶠ t : ℝ in 𝓝 0, x + t • b i ∈ ball z R :=
      (show Continuous (fun t : ℝ => x + t • b i) by fun_prop).continuousAt.eventually
        (isOpen_ball.eventually_mem (by simpa using hi))
    have h₂ : ∀ᶠ t : ℝ in 𝓝 0, y + t • c i ∈ ball z R :=
      (show Continuous (fun t : ℝ => y + t • c i) by fun_prop).continuousAt.eventually
        (isOpen_ball.eventually_mem (by simpa using hj))
    filter_upwards [h₁, h₂] with t ht ht' using hm _ (ball_subset_closedBall ht)
      _ (ball_subset_closedBall ht')
  have H := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← lap_trace _ _ b, ← lap_trace _ _ c] at H
  have e : ∑ i, ‖b i - c i‖ ^ 2 = 4 := mirror_sum (sub_ne_zero.mpr hne) b
  rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  norm_num at H
  linarith

theorem test_nonpos {u : Plane → ℝ} {z : Plane} {P R : ℝ}
    (hp : 0 < P) (hr : 0 < R)
    (hs : ∀ x ∈ closedBall z R, ContDiffAt ℝ 2 u x)
    (hb : ∀ x ∈ closedBall z R, |u x| ≤ P * R ^ 2 / 2)
    (hl : ∀ x ∈ closedBall z R, |Δ u x| ≤ P)
    {a b : Plane} (ha : a ∈ closedBall z R) (hb' : b ∈ closedBall z R) :
    test u z (4 * P * R) P a b ≤ 0 := by
  let s := closedBall z R
  let f := fun p : Plane × Plane => test u z (4 * P * R) P p.1 p.2
  have hc : ContinuousOn f (s ×ˢ s) := by
    intro p h
    have h₁ : ContinuousAt u p.1 := (hs _ h.1).continuousAt
    have h₂ : ContinuousAt u p.2 := (hs _ h.2).continuousAt
    apply ContinuousAt.continuousWithinAt
    have H₁ := h₁.comp (continuous_fst.continuousAt (x := p))
    have H₂ := h₂.comp (continuous_snd.continuousAt (x := p))
    unfold f test
    exact (((H₁.sub H₂).sub (by fun_prop)).add (by fun_prop)).sub (by fun_prop)
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hm⟩ := ((isCompact_closedBall z R).prod
    (isCompact_closedBall z R)).exists_isMaxOn ⟨(a, b), ha, hb'⟩ hc
  refine (hm (show (a,b) ∈ s ×ˢ s from ⟨ha, hb'⟩)).trans ?_
  change test u z (4 * P * R) P x y ≤ 0
  by_contra! h
  have hne : x ≠ y := by
    rintro rfl
    simp [test] at h
    nlinarith [mul_nonneg hp.le (sq_nonneg ‖x - z‖)]
  have dx : ‖x - z‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hx
  have dy : ‖y - z‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hy
  have hd : ‖x - y‖ ≤ 2 * R := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right x y z, mem_closedBall.mp hx, mem_closedBall.mp hy]
  have hd' := mul_nonneg hp.le (mul_nonneg (norm_nonneg (x-y)) (sub_nonneg.mpr hd))
  have hh : ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 < R ^ 2 := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    unfold test at h
    linarith [(abs_le.mp (hb x hx)).2, (abs_le.mp (hb y hy)).1]
  have hi : x ∈ ball z R := by
    rw [mem_ball, dist_eq_norm]
    nlinarith [sq_nonneg ‖y - z‖]
  have hj : y ∈ ball z R := by
    rw [mem_ball, dist_eq_norm]
    nlinarith [sq_nonneg ‖x - z‖]
  have H := reflected_max (L := 4 * P * R) (P := P) (hs _ hx) (hs _ hy) hne hi hj
    (fun i hi' j hj' => hm (show (i,j) ∈ s ×ˢ s from ⟨hi', hj'⟩))
  linarith [(abs_le.mp (hl x hx)).1, (abs_le.mp (hl y hy)).2]

theorem interior_gradient {u : Plane → ℝ} {z : Plane} {P R : ℝ}
    (hp : 0 < P) (hr : 0 < R) (hr' : R ≤ 1)
    (hs : ∀ x ∈ closedBall z R, ContDiffAt ℝ 2 u x)
    (hb : ∀ x ∈ closedBall z R, |u x| ≤ P * R ^ 2 / 2)
    (hl : ∀ x ∈ closedBall z R, |Δ u x| ≤ P) :
    ‖fderiv ℝ u z‖ ≤ 4 * P := by
  have hz : z ∈ closedBall z R := mem_closedBall_self hr.le
  have H (v : Plane) : fderiv ℝ u z v ≤ 4 * P * ‖v‖ := by
    have hd := (line_derivs (hs _ hz) v).1.self_of_nhds
    simp only [zero_smul, add_zero] at hd
    apply le_of_tendsto hd.tendsto_slope_zero_right
    have ht : ∀ᶠ t : ℝ in 𝓝 0, z + t • v ∈ ball z R :=
      (show Continuous (fun t : ℝ => z + t • v) by fun_prop).continuousAt.eventually
        (isOpen_ball.eventually_mem (by simpa using (mem_ball_self hr : z ∈ ball z R)))
    filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h h'
    change 0 < t at h'
    have he := test_nonpos hp hr hs hb hl (ball_subset_closedBall h) hz
    simp only [test, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos h',
      sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at he
    simp only [zero_smul, add_zero, zero_add, smul_eq_mul]
    rw [inv_mul_le_iff₀ h']
    linarith [mul_nonneg hp.le (sq_nonneg (t * ‖v‖)),
      mul_le_mul_of_nonneg_left hr' (show 0 ≤ P * t * ‖v‖ by positivity)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Real.norm_eq_abs, abs_le]
  have hn := H (-v)
  rw [map_neg, norm_neg] at hn
  exact ⟨by linarith, H v⟩

end DiskProof
end

/-! Paths with constant ends can be joined and rescaled without changing total length. -/

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

open intervalIntegral

def speed (q : Plane → ℝ) (γ : ℝ → Plane) (t : ℝ) := Real.sqrt (q (γ t)) * ‖deriv γ t‖

def Route (q : Plane → ℝ) (x y : Plane) (L : ℝ) : Prop :=
  ∃ γ : ℝ → Plane, ContDiff ℝ 1 γ ∧ (∀ t, γ t ∈ disk) ∧
    (∀ t ≤ 0, γ t = x) ∧ (∀ t ≥ 1, γ t = y) ∧ (∫ t in (0 : ℝ)..1, speed q γ t) ≤ L

variable {q : Plane → ℝ} {x y z : Plane} {L M : ℝ}

theorem speed_cont (hq : Regular q) {γ : ℝ → Plane} (hc : ContDiff ℝ 1 γ)
    (hm : ∀ t, γ t ∈ disk) : Continuous (speed q γ) := by
  have h : Continuous (fun t => q (γ t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hq.1.continuousOn.continuousAt (diskOpen.mem_nhds (hm t))).comp hc.continuous.continuousAt
  exact h.sqrt.mul hc.continuous_deriv_one.norm

theorem Route.bound (h : Route q x y L) : lengthDistance q x y ≤ L := by
  obtain ⟨γ,hc,hm,hs,he,hL⟩ := h
  unfold lengthDistance
  refine le_trans (csInf_le ?_ ?_) hL
  · refine ⟨0, ?_⟩
    rintro _ ⟨f,_,_,_,_,rfl⟩
    exact integral_nonneg zero_le_one (fun t _ => by positivity)
  · refine ⟨γ,hc.contDiffOn,fun t _ => hm t,hs 0 le_rfl,he 1 le_rfl,?_⟩
    apply integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only
    rw [(hc.differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    rfl

theorem Route.refl (hx : x ∈ disk) : Route q x x 0 := by
  refine ⟨fun _ => x, contDiff_const, fun _ => hx, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  simp [speed]

theorem speed_reparam {γ η : ℝ → Plane} {a b d : ℝ} (hab : a < b)
    (hc : ContDiff ℝ 1 γ) (he : ContDiff ℝ 1 η)
    (h : ∀ t ∈ Icc a b, γ t = η (2 * t - d)) :
    (∫ t in a..b, speed q γ t) = ∫ t in 2 * a - d..2 * b - d, speed q η t := by
  rw [← smul_integral_comp_mul_sub (speed q η) 2 d, ← integral_smul]
  apply integral_congr
  rw [uIcc_of_le hab.le]
  intro t ht
  have hu := uniqueDiffOn_Icc hab t ht
  have ht' : HasDerivAt (fun t : ℝ => 2 * t - d) 2 t := by
    simpa using (((hasDerivAt_id' t).const_mul 2).sub_const d)
  have hd := (he.differentiable (by simp) (2 * t - d)).hasDerivAt.scomp t ht'
  have H : deriv γ t = (2 : ℝ) • deriv η (2 * t - d) := by
    rw [← (hc.differentiable (by simp) t).derivWithin hu,
      derivWithin_congr (show EqOn γ (η ∘ (fun s : ℝ => 2*s-d)) (Icc a b) from h) (h t ht)]
    exact hd.hasDerivWithinAt.derivWithin hu
  dsimp only [speed]
  rw [h t ht, H, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), smul_eq_mul]
  ring

theorem Route.trans (hq : Regular q) (h : Route q x y L) (k : Route q y z M) :
    Route q x z (L + M) := by
  obtain ⟨γ,hc,hm,hs,he,hL⟩ := h
  obtain ⟨η,kc,km,ks,ke,kM⟩ := k
  let f := fun t : ℝ => γ (2*t) + η (2*t-1) - y
  have hf : ContDiff ℝ 1 f := by unfold f; fun_prop
  have h₁ (t : ℝ) (ht : t ≤ 1/2) : f t = γ (2*t) := by
    simp [f, ks _ (by linarith : 2*t-1 ≤ 0)]
  have h₂ (t : ℝ) (ht : 1/2 ≤ t) : f t = η (2*t-1) := by
    unfold f
    rw [he _ (by linarith : 1 ≤ 2*t)]
    abel
  have hd (t : ℝ) : f t ∈ disk := by
    rcases le_total t (1/2) with ht|ht
    · rw [h₁ t ht]; exact hm _
    · rw [h₂ t ht]; exact km _
  refine ⟨f,hf,hd,?_,?_,?_⟩
  · intro t ht
    rw [h₁ t (by linarith), hs _ (by linarith)]
  · intro t ht
    rw [h₂ t (by linarith), ke _ (by linarith)]
  · have hi := (speed_cont hq hf hd).intervalIntegrable (μ := MeasureTheory.volume)
    have e₁ := speed_reparam (q := q) (d := 0) (by norm_num : (0:ℝ) < 1/2) hf hc
      (fun t ht => by simpa using h₁ t ht.2)
    have e₂ := speed_reparam (q := q) (d := 1) (by norm_num : (1:ℝ)/2 < 1) hf kc
      (fun t ht => h₂ t ht.1)
    norm_num at e₁ e₂
    rw [← integral_add_adjacent_intervals (hi 0 (1/2)) (hi (1/2) 1), e₁, e₂]
    exact add_le_add hL kM

theorem route_segment (hq : Regular q) {S : Set Plane} (hS : Convex ℝ S)
    (hx : x ∈ S) (hy : y ∈ S) (h : ∀ x' ∈ S, x' ∈ disk ∧
    Real.sqrt (q x') * dist y x ≤ L) : Route q x y L := by
  let s := Real.smoothTransition
  have hs : ContDiff ℝ 1 s := Real.smoothTransition.contDiff (n := 1)
  let γ := fun t => x + s t • (y - x)
  have hc : ContDiff ℝ 1 γ := by unfold γ; fun_prop
  have hd (t) : γ t ∈ S := by
    rw [show γ t = (1 - s t) • x + s t • y by unfold γ; module]
    exact hS hx hy (sub_nonneg.mpr (Real.smoothTransition.le_one t))
      (Real.smoothTransition.nonneg t) (sub_add_cancel _ _)
  refine ⟨γ,hc,fun t => (h _ (hd t)).1,?_,?_,?_⟩
  · intro t ht
    simp [γ, s, Real.smoothTransition.zero_of_nonpos ht]
  · intro t ht
    simp [γ, s, Real.smoothTransition.one_of_one_le ht]
  · have hi := speed_cont hq hc (fun t => (h _ (hd t)).1)
    have hl : Continuous (fun t => L * deriv s t) := continuous_const.mul hs.continuous_deriv_one
    refine le_trans (integral_mono_on zero_le_one (hi.intervalIntegrable _ _)
      (hl.intervalIntegrable _ _) ?_) ?_
    · intro t _
      have ht : 0 ≤ deriv s t := Real.smoothTransition.monotone.deriv_nonneg
      have he : deriv γ t = deriv s t • (y-x) :=
        (((hs.differentiable (by simp) t).hasDerivAt.smul_const (y-x)).const_add x).deriv
      rw [speed, he, norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm]
      linarith [mul_le_mul_of_nonneg_right (h _ (hd t)).2 ht]
    · rw [integral_const_mul, integral_deriv_eq_sub (fun t _ => hs.differentiable (by simp) t)
        (hs.continuous_deriv_one.intervalIntegrable _ _)]
      simp [s, Real.smoothTransition.one, Real.smoothTransition.zero]

end DiskProof
end

/-! A logarithmic penalty converts curvature control on one compact disk into local stability. -/

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

/-- Only the lower estimate has to come from completeness. -/
structure Trapped (a b : ℝ) (q : Plane → ℝ) : Prop where
  reg : Regular q
  neg : ∀ x ∈ disk, curvature q x ≤ -b
  lower : ∀ x ∈ disk, 4 / gap 1 x ^ 2 ≤ a * q x

variable {a b : ℝ} {q r : Plane → ℝ}

def diffLog (q r : Plane → ℝ) (x : Plane) := Real.log (q x) - Real.log (r x)

theorem diffLog_le {x : Plane} (hq : Regular q) (hr : Regular r) (hx : x ∈ disk) :
    diffLog q r x * r x ≤ q x - r x := by
  have hp := hq.2 x hx
  have hs := hr.2 x hx
  unfold diffLog
  rw [← Real.log_div hp.ne' hs.ne', ← le_div_iff₀ hs, sub_div, div_self hs.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hp hs)

theorem ratio_bound (hb : 0 < b) (hq : Trapped a b q) (hr : Trapped a b r)
    {x : Plane} (hx : x ∈ disk) : diffLog q r x ≤ a / b := by
  have hs := hr.reg.2 x hx
  have h := ahlfors_upper hb hq.reg hq.neg hx
  rw [mul_comm, ← div_div] at h
  have he := (le_div_iff₀ hb).mp h
  rw [le_div_iff₀ hb, ← mul_le_mul_iff_left₀ hs]
  nlinarith [mul_le_mul_of_nonneg_right (diffLog_le hq.reg hr.reg hx) hb.le,
    hr.lower x hx, mul_pos hs hb]

theorem diffLog_lap (hb : 0 < b) (hq : Trapped a b q) (hr : Trapped a b r)
    {x : Plane} (hx : x ∈ disk) (hpos : 0 ≤ diffLog q r x) :
    2 * ((b * diffLog q r x - (curvature q x - curvature r x)) * r x) ≤
      Δ (diffLog q r) x := by
  have h₁ := diffLog_le hq.reg hr.reg hx
  have h₂ := mul_nonneg hpos (hr.reg.2 x hx).le
  have h₃ : b ≤ -curvature q x := by linarith [hq.neg x hx]
  have h₄ := mul_le_mul h₃ h₁ h₂ (hb.le.trans h₃)
  change _ ≤ Δ ((fun y => Real.log (q y)) - (fun y => Real.log (r y))) x
  rw [(logSmooth hq.reg hx).laplacian_sub (logSmooth hr.reg hx),
    lap_log hq.reg hx, lap_log hr.reg hx]
  linarith

theorem barrier_nonpos {x : Plane} (hx : x ∈ disk) : barrier 1 x ≤ 0 :=
  Real.log_nonpos (gap_pos hx).le (by unfold gap; nlinarith [sq_nonneg ‖x‖])

theorem diffLog_cont (hq : Regular q) (hr : Regular r) :
    ContinuousOn (diffLog q r) disk := by
  intro x hx
  exact ((logSmooth hq hx).continuousAt.sub (logSmooth hr hx).continuousAt).continuousWithinAt

/-- Curvature control is needed only up to the chosen radius. -/
theorem compare_radius (ha : 0 < a) (hb : 0 < b) (hq : Trapped a b q) (hr : Trapped a b r)
    {R t : ℝ} (hR : R < 1) (ht : 0 < t)
    (edge : a / b + b * t * Real.log (1 - R ^ 2) ≤ 0)
    (hk : ∀ x ∈ closedBall (0 : Plane) R, curvature q x - curvature r x ≤ b * t)
    {x : Plane} (hx : x ∈ closedBall (0 : Plane) R) :
    diffLog q r x + b * t * barrier 1 x ≤ (a + 1) * t := by
  let f := fun y => diffLog q r y + b * t * barrier 1 y
  have hc : ContinuousOn f (closedBall 0 R) := by
    intro z hz
    have hd := subdisk hR hz
    exact (diffLog_cont hq.reg hr.reg z hd |>.mono (subdisk hR)).add
      (continuousWithinAt_const.mul (barrier_smooth hd).continuousAt.continuousWithinAt)
  obtain ⟨p, hp, hm⟩ := (isCompact_closedBall (0 : Plane) R).exists_isMaxOn ⟨x, hx⟩ hc
  refine (hm hx).trans ?_
  by_cases hfp : f p ≤ 0
  · exact hfp.trans (by positivity)
  have hd := subdisk hR hp
  have he := ratio_bound hb hq hr hd
  have hi : p ∈ ball (0 : Plane) R := by
    rw [mem_ball_zero_iff]
    refine (mem_closedBall_zero_iff.mp hp).lt_of_ne ?_
    intro h
    apply hfp
    simp only [f, barrier, gap, one_pow, h]
    linarith
  have hl : IsLocalMax f p :=
    hm.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hi) ball_subset_closedBall)
  have hs : ContDiffAt ℝ 2 (diffLog q r) p := (logSmooth hq.reg hd).sub (logSmooth hr.reg hd)
  have hu := penalized_lap (b * t) hs hd hl
  rw [one_pow, mul_one] at hu
  have hft : f p ≤ diffLog q r p :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) (barrier_nonpos hd))
  have hlo := diffLog_lap hb hq hr hd ((not_le.mp hfp).le.trans hft)
  have hh := (hlo.trans hu).trans
    (mul_le_mul_of_nonneg_left (hr.lower p hd) (mul_pos hb ht).le)
  refine hft.trans ?_
  apply (mul_le_mul_iff_left₀ (mul_pos hb (hr.reg.2 p hd))).mp
  linarith [mul_le_mul_of_nonneg_right (hk p hp) (hr.reg.2 p hd).le,
    show 0 < a * b * t * r p from mul_pos (by positivity) (hr.reg.2 p hd)]

end DiskProof
end

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

variable {a b : ℝ} {K : Set Plane}

theorem outer_radius (a : ℝ) {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hc : IsCompact K) (hd : K ⊆ disk) :
    ∃ R < (1 : ℝ), K ⊆ closedBall (0 : Plane) R ∧
      a / b + b * t * Real.log (1 - R ^ 2) ≤ 0 := by
  obtain ⟨r, hr, hsub⟩ := exists_pos_lt_subset_ball zero_lt_one hc.isClosed hd
  have hlim : Tendsto (fun R : ℝ => 1 - R ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show Continuous (fun R : ℝ => 1 - R ^ 2) by fun_prop).continuousWithinAt
        (s := Iio 1) (x := 1) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with R hR hR'
      change R < 1 at hR
      change 0 < R at hR'
      change 0 < 1 - R ^ 2
      nlinarith
  have h := (Real.tendsto_log_nhdsGT_zero.comp hlim).eventually
    (eventually_le_atBot (-(a / b) / (b * t)))
  obtain ⟨R, h₁, h₂, h₃⟩ := (h.and ((eventually_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hr.2)))).exists
  refine ⟨R, h₂, hsub.trans (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (le_of_lt h₃))), ?_⟩
  have h₄ := (le_div_iff₀ (mul_pos hb ht)).mp h₁
  simp only [Function.comp_apply] at h₄
  linarith

/-- Fix the test radius and curvature tolerance before choosing either metric. -/
theorem stability (ha : 0 < a) (hb : 0 < b) (hc : IsCompact K) (hd : K ⊆ disk)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R < (1 : ℝ), ∃ δ > (0 : ℝ), ∀ q r, Trapped a b q → Trapped a b r →
      (∀ x ∈ closedBall (0 : Plane) R, curvature q x - curvature r x ≤ δ) →
      ∀ x ∈ K, diffLog q r x < ε := by
  have hbc : ContinuousOn (barrier 1) K := fun _ hx =>
    (barrier_smooth (hd hx)).continuousAt.continuousWithinAt
  obtain ⟨m, hm⟩ := hc.bddBelow_image hbc
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, (a + 1) * t - b * t * m < ε := by
    have h : Continuous (fun t : ℝ => (a + 1) * t - b * t * m) := by fun_prop
    exact (h.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (gt_mem_nhds (by simpa using he))
  obtain ⟨t, h₁, ht⟩ := (hsmall.and eventually_mem_nhdsWithin).exists
  change 0 < t at ht
  obtain ⟨R, hR, hs, hedge⟩ := outer_radius a hb ht hc hd
  refine ⟨R, hR, b * t, mul_pos hb ht, ?_⟩
  intro q r hq hr hk x hx
  have h := compare_radius ha hb hq hr hR ht hedge hk (hs hx)
  have h₂ := mul_le_mul_of_nonneg_left (hm (mem_image_of_mem (barrier 1) hx)) (mul_pos hb ht).le
  linarith

theorem uniqueness (ha : 0 < a) (hb : 0 < b) {q r : Plane → ℝ}
    (hq : Trapped a b q) (hr : Trapped a b r) (hk : EqOn (curvature q) (curvature r) disk) :
    EqOn q r disk := by
  intro x hx
  have h : Real.log (q x) = Real.log (r x) := by
    apply dist_le_zero.mp
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨R, hR, δ, hδ, H⟩ := stability ha hb isCompact_singleton (singleton_subset_iff.mpr hx) he
    rw [zero_add, Real.dist_eq, abs_le]
    have h₁ := H q r hq hr (fun z hz => by
      rw [hk (subdisk hR hz), sub_self]; exact hδ.le) x rfl
    have h₂ := H r q hr hq (fun z hz => by
      rw [hk (subdisk hR hz), sub_self]; exact hδ.le) x rfl
    unfold diffLog at *
    constructor <;> linarith
  exact Real.log_injOn_pos (hq.reg.2 x hx) (hr.reg.2 x hx) h

theorem values_of_smooth {u : ℕ → Plane → ℝ} {v : Plane → ℝ}
    (h : smoothLocalLimit u v) (hc : IsCompact K) (hd : K ⊆ disk) :
    TendstoUniformlyOn u v atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  simpa only [dist_iteratedFDerivWithin_zero] using
    Metric.tendstoUniformlyOn_iff.mp (h 0 K hc hd) ε he

theorem log_convergence (ha : 0 < a) (hb : 0 < b) {q : ℕ → Plane → ℝ} {r : Plane → ℝ}
    (hq : ∀ n, Trapped a b (q n)) (hr : Trapped a b r)
    (hk : smoothLocalLimit (fun n => curvature (q n)) (curvature r))
    (hc : IsCompact K) (hd : K ⊆ disk) :
    TendstoUniformlyOn (fun n x => Real.log (q n x)) (fun x => Real.log (r x)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  obtain ⟨R, hR, δ, hδ, H⟩ := stability ha hb hc hd he
  have h := values_of_smooth hk (isCompact_closedBall 0 R) (subdisk hR)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hδ] with n hn
  intro x hx
  simp only [Real.dist_eq, abs_lt] at hn ⊢
  have h₁ := H (q n) r (hq n) hr (fun z hz => by linarith [(hn z hz).1]) x hx
  have h₂ := H r (q n) hr (hq n) (fun z hz => (hn z hz).2.le) x hx
  unfold diffLog at h₁ h₂
  constructor <;> linarith

end DiskProof
end

/-! Convergence at varying base points and commutation with directional derivatives. -/

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

variable {E : Type} [MetricSpace E] {u : ℕ → Plane → E} {v : Plane → E}

/-- Convergence as both the index and the base point vary. -/
def Joint (u : ℕ → Plane → E) (v : Plane → E) :=
  ∀ x ∈ disk, Tendsto (fun p : ℕ × Plane => u p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (v x))

theorem Joint.uniform (h : Joint u v) (hv : ContinuousOn v disk)
    {K : Set Plane} (hc : IsCompact K) (hd : K ⊆ disk) :
    TendstoUniformlyOn u v atTop K := by
  have hl : TendstoLocallyUniformlyOn u v atTop disk := by
    apply diskOpen.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro x hx
    have h₁ : Tendsto (fun p : ℕ × Plane => v p.2) (atTop ×ˢ 𝓝 x) (𝓝 (v x)) :=
      (hv.continuousAt (diskOpen.mem_nhds hx)).tendsto.comp tendsto_snd
    exact (h₁.prodMk_nhds (h x hx)).mono_right (nhds_le_uniformity _)
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp (hl.mono hd)

theorem disk_room {x : Plane} (hx : x ∈ disk) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ closedBall x (2 * R) ⊆ disk := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (diskOpen.mem_nhds hx)
  refine ⟨min (r / 2) 1, lt_min (by positivity) zero_lt_one, min_le_right _ _, ?_⟩
  exact (closedBall_subset_closedBall (by linarith [min_le_left (r / 2) 1])).trans h

theorem joint_of_uniform (hv : ContinuousOn v disk)
    (h : ∀ K : Set Plane, IsCompact K → K ⊆ disk → TendstoUniformlyOn u v atTop K) :
    Joint u v := by
  intro x hx
  obtain ⟨r, hr, _, hs⟩ := disk_room hx
  have hv' := (hv.continuousAt (diskOpen.mem_nhds hx)).tendsto
  rw [Metric.tendsto_nhds]
  intro ε he
  have he' := half_pos he
  have hu := Metric.tendstoUniformlyOn_iff.mp (h _ (isCompact_closedBall _ _) hs) _ he'
  have h₁ : Tendsto Prod.fst ((atTop : Filter ℕ) ×ˢ 𝓝 x) atTop := tendsto_fst
  have h₂ : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  filter_upwards [h₁.eventually hu, h₂.eventually (Metric.tendsto_nhds.mp hv' _ he'),
    h₂.eventually (closedBall_mem_nhds x (show 0 < 2 * r by positivity))] with p hp hq ht
  exact (dist_triangle (u p.1 p.2) (v p.2) (v x)).trans_lt (by
    rw [dist_comm (u _ _) (v p.2)]
    linarith [hp _ ht])

theorem Joint.congr {u' : ℕ → Plane → E} {v' : Plane → E} (h : Joint u v)
    (hu : ∀ n, EqOn (u n) (u' n) disk) (hv : EqOn v v' disk) : Joint u' v' := by
  intro x hx
  rw [← hv hx]
  apply (h x hx).congr'
  have h₂ : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  filter_upwards [h₂.eventually (diskOpen.eventually_mem hx)] with p hp using hu p.1 hp

theorem Joint.exp {f : ℕ → Plane → ℝ} {g : Plane → ℝ} (h : Joint f g) :
    Joint (fun n x => Real.exp (f n x)) (fun x => Real.exp (g x)) :=
  fun x hx => (h x hx).rexp

end DiskProof
end

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

def Smooth (u : Plane → ℝ) := ∀ x ∈ disk, ContDiffAt ℝ ∞ u x

def dir (v : Plane) (u : Plane → ℝ) (x : Plane) := fderiv ℝ u x v

variable {u w : Plane → ℝ} {x : Plane}

theorem Smooth.two (h : Smooth u) (hx : x ∈ disk) : ContDiffAt ℝ 2 u x :=
  (h x hx).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))

theorem Smooth.diff (h : Smooth u) (hx : x ∈ disk) : DifferentiableAt ℝ u x :=
  (h.two hx).differentiableAt (by norm_num)

theorem Smooth.cont (h : Smooth u) : ContinuousOn u disk :=
  fun _ hx => (h.diff hx).continuousAt.continuousWithinAt

theorem Smooth.fd (h : Smooth u) (hx : x ∈ disk) :
    ContDiffAt ℝ ∞ (fderiv ℝ u) x :=
  (h x hx).fderiv_right (by rw [ENat.coe_top_add_one])

theorem Smooth.partialD (h : Smooth u) (v : Plane) : Smooth (dir v u) :=
  fun _ hx => (h.fd hx).clm_apply contDiffAt_const

theorem dir_congr (h : EqOn u w disk) (v : Plane) : EqOn (dir v u) (dir v w) disk := by
  intro x hx
  have he : u =ᶠ[𝓝 x] w := h.eventuallyEq_of_mem (diskOpen.mem_nhds hx)
  unfold dir
  rw [he.fderiv_eq]

theorem dir_dir (h : Smooth u) (hx : x ∈ disk) (v w : Plane) :
    dir v (dir w u) x = fderiv ℝ (fderiv ℝ u) x v w := by
  have hd := ((h.fd hx).differentiableAt (by simp)).hasFDerivAt
  have he := (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w x)).fderiv
  unfold dir
  rw [he]
  simp

theorem dir_comm (h : Smooth u) (v w : Plane) : EqOn (dir v (dir w u)) (dir w (dir v u)) disk := by
  intro x hx
  rw [dir_dir h hx, dir_dir h hx]
  exact (h.two hx).isSymmSndFDerivAt (by simp) _ _

theorem lap_dirs (h : Smooth u) (hx : x ∈ disk)
    (b : OrthonormalBasis (Fin 2) ℝ Plane) :
    Δ u x = dir (b 0) (dir (b 0) u) x + dir (b 1) (dir (b 1) u) x := by
  rw [lap_trace u x b, Fin.sum_univ_two, dir_dir h hx, dir_dir h hx]
  rfl

theorem Smooth.lap (h : Smooth u) : Smooth (Δ u) := by
  intro x hx
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  refine (((h.partialD (b 0)).partialD (b 0) x hx).add
    ((h.partialD (b 1)).partialD (b 1) x hx)).congr_of_eventuallyEq ?_
  filter_upwards [diskOpen.eventually_mem hx] with y hy using lap_dirs h hy b

theorem lap_dir (h : Smooth u) (v : Plane) : EqOn (Δ (dir v u)) (dir v (Δ u)) disk := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let d := fun i => dir (b i) (dir (b i) u)
  have he : EqOn (Δ u) (d 0 + d 1) disk := fun _ hx => lap_dirs h hx b
  have comm (i : Fin 2) : EqOn (dir (b i) (dir (b i) (dir v u))) (dir v (d i)) disk :=
    (dir_congr (dir_comm h (b i) v) (b i)).trans (dir_comm (h.partialD (b i)) (b i) v)
  intro x hx
  rw [lap_dirs (h.partialD v) hx b, dir_congr he v hx, comm 0 hx, comm 1 hx]
  have hd (i : Fin 2) : DifferentiableAt ℝ (d i) x :=
    ((h.partialD (b i)).partialD (b i)).diff hx
  unfold dir
  rw [fderiv_add (hd 0) (hd 1)]
  rfl

theorem smooth_log {q : Plane → ℝ} (hq : Regular q) : Smooth (fun x => Real.log (q x)) :=
  fun x hx => (hq.1.contDiffAt (diskOpen.mem_nhds hx)).log (hq.2 x hx).ne'

theorem smooth_curvature {q : Plane → ℝ} (hq : Regular q) : Smooth (curvature q) := by
  intro x hx
  have hq' := hq.1.contDiffAt (diskOpen.mem_nhds hx)
  have hd : ContDiffAt ℝ ∞ (fun x => 2 * q x) x := contDiffAt_const.mul hq'
  refine (((smooth_log hq).lap x hx).neg.div hd (by have := hq.2 x hx; positivity)).congr_of_eventuallyEq ?_
  filter_upwards [diskOpen.eventually_mem hx] with y hy
  unfold curvature
  rw [lap_disk _ hy]
  rfl

end DiskProof
end

/-! Directional derivatives and the multilinear norm give equivalent convergence tests. -/

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

/-- Local convergence of all fixed directional derivatives up to order k. -/
def Jets : ℕ → (ℕ → Plane → ℝ) → (Plane → ℝ) → Prop
  | 0, u, v => Joint u v
  | k+1, u, v => Jets k u v ∧ ∀ d, Jets k (fun n => dir d (u n)) (dir d v)

variable {k : ℕ} {u w : ℕ → Plane → ℝ} {v z : Plane → ℝ}

theorem Jets.lower (h : Jets (k+1) u v) : Jets k u v := by
  rw [Jets] at h
  exact h.1

theorem Jets.partialD (h : Jets (k+1) u v) (d : Plane) :
    Jets k (fun n => dir d (u n)) (dir d v) := by
  rw [Jets] at h
  exact h.2 d

theorem Jets.congr (h : Jets k u v) (hu : ∀ n, EqOn (u n) (w n) disk)
    (hv : EqOn v z disk) : Jets k w z := by
  induction k generalizing u v w z with
  | zero => exact Joint.congr h hu hv
  | succ k ih =>
    rw [Jets]
    exact ⟨ih h.lower hu hv, fun d =>
      ih (h.partialD d) (fun n => dir_congr (hu n) d) (dir_congr hv d)⟩

theorem Jets.constant (k : ℕ) (c : ℝ) : Jets k (fun _ _ => c) (fun _ => c) := by
  induction k generalizing c with
  | zero => rw [Jets]; exact fun _ _ => tendsto_const_nhds
  | succ k ih =>
    rw [Jets]
    exact ⟨ih c, fun d => by
      have e : dir d (fun _ => c) = fun _ => 0 := by ext x; simp [dir]
      simp only [e]
      exact ih 0⟩

theorem Jets.add (h : Jets k u v) (g : Jets k w z)
    (hu : ∀ n, Smooth (u n)) (hv : Smooth v) (hw : ∀ n, Smooth (w n)) (hz : Smooth z) :
    Jets k (fun n x => u n x + w n x) (fun x => v x + z x) := by
  induction k generalizing u v w z with
  | zero =>
    rw [Jets] at h g ⊢
    exact fun x hx => (h x hx).add (g x hx)
  | succ k ih =>
    rw [Jets]
    refine ⟨ih h.lower g.lower hu hv hw hz, fun d => ?_⟩
    apply (ih (h.partialD d) (g.partialD d) (fun n => (hu n).partialD d)
      (hv.partialD d) (fun n => (hw n).partialD d) (hz.partialD d)).congr
    · intro n x hx
      simp only [dir, fderiv_fun_add ((hu n).diff hx) ((hw n).diff hx),
        add_apply]
    · intro x hx
      simp only [dir, fderiv_fun_add (hv.diff hx) (hz.diff hx), add_apply]

theorem Smooth.times {f g : Plane → ℝ} (h : Smooth f) (k : Smooth g) :
    Smooth (fun x => f x * g x) := fun x hx => (h x hx).mul (k x hx)

theorem Jets.mul (h : Jets k u v) (g : Jets k w z)
    (hu : ∀ n, Smooth (u n)) (hv : Smooth v) (hw : ∀ n, Smooth (w n)) (hz : Smooth z) :
    Jets k (fun n x => u n x * w n x) (fun x => v x * z x) := by
  induction k generalizing u v w z with
  | zero =>
    rw [Jets] at h g ⊢
    exact fun x hx => (h x hx).mul (g x hx)
  | succ k ih =>
    rw [Jets]
    refine ⟨ih h.lower g.lower hu hv hw hz, fun d => ?_⟩
    have h₁ := ih h.lower (g.partialD d) hu hv (fun n => (hw n).partialD d) (hz.partialD d)
    have h₂ := ih g.lower (h.partialD d) hw hz (fun n => (hu n).partialD d) (hv.partialD d)
    apply (h₁.add h₂ (fun n => (hu n).times ((hw n).partialD d))
      (hv.times (hz.partialD d)) (fun n => (hw n).times ((hu n).partialD d))
      (hz.times (hv.partialD d))).congr
    · intro n x hx
      simp [dir, fderiv_fun_mul ((hu n).diff hx) ((hw n).diff hx)]
    · intro x hx
      simp [dir, fderiv_fun_mul (hv.diff hx) (hz.diff hx)]

theorem Jets.exp (h : Jets k u v) (hu : ∀ n, Smooth (u n)) (hv : Smooth v) :
    Jets k (fun n x => Real.exp (u n x)) (fun x => Real.exp (v x)) := by
  induction k with
  | zero => exact Joint.exp h
  | succ k ih =>
    rw [Jets]
    have ht := ih h.lower
    refine ⟨ht, fun d => ?_⟩
    apply (ht.mul (h.partialD d) (fun n x hx => (hu n x hx).exp)
      (fun x hx => (hv x hx).exp) (fun n => (hu n).partialD d) (hv.partialD d)).congr
    · intro n x hx
      simp [dir, fderiv_exp ((hu n).diff hx)]
    · intro x hx
      simp [dir, fderiv_exp (hv.diff hx)]

end DiskProof
end

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

abbrev Tensor (k : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin k => Plane) ℝ

theorem tensor_finite (k : ℕ) : FiniteDimensional ℝ (Tensor k) := by
  induction k with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ Plane ℝ
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  | succ k ih =>
    let : FiniteDimensional ℝ (Tensor k) := ih
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Plane) ℝ
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective

theorem tensor_limit {k : ℕ} {α : Type} {F : α → Tensor k} {G : Tensor k} {l : Filter α} :
    Tendsto F l (𝓝 G) ↔ ∀ m : Fin k → Plane, Tendsto (fun p => F p m) l (𝓝 (G m)) := by
  let := tensor_finite k
  let e : Tensor k →ₗ[ℝ] ((Fin k → Plane) → ℝ) :=
    { toFun := fun T m => T m
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective e := by
    intro A B h
    ext m
    exact congrFun h m
  have he := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)
  rw [he.isEmbedding.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

theorem order_le (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

theorem dir_iter {v : Plane → ℝ} (hv : Smooth v) {x : Plane} (hx : x ∈ disk)
    {k : ℕ} (m : Fin (k+1) → Plane) :
    iteratedFDeriv ℝ (k+1) v x m =
      iteratedFDeriv ℝ k (dir (m (Fin.last k)) v) x (Fin.init m) := by
  let e := ContinuousLinearMap.apply ℝ ℝ (m (Fin.last k))
  have h : dir (m (Fin.last k)) v = e ∘ fderiv ℝ v := rfl
  rw [iteratedFDeriv_succ_apply_right, h, e.iteratedFDeriv_comp_left (hv.fd hx) (order_le k)]
  rfl

variable {u : ℕ → Plane → ℝ} {v : Plane → ℝ} {k : ℕ}

def Coordinates (k : ℕ) (u : ℕ → Plane → ℝ) (v : Plane → ℝ) :=
  ∀ m : Fin k → Plane, Joint (fun n x => iteratedFDeriv ℝ k (u n) x m)
    (fun x => iteratedFDeriv ℝ k v x m)

theorem coord_succ (hu : ∀ n, Smooth (u n)) (hv : Smooth v) :
    Coordinates (k+1) u v ↔ ∀ d, Coordinates k (fun n => dir d (u n)) (dir d v) := by
  constructor
  · intro h d m
    let w : Fin (k+1) → Plane := Fin.snoc m d
    apply (h w).congr
    · intro n x hx
      dsimp only
      rw [dir_iter (hu n) hx w]
      simp only [w, Fin.snoc_last, Fin.init_snoc]
    · intro x hx
      dsimp only
      rw [dir_iter hv hx w]
      simp only [w, Fin.snoc_last, Fin.init_snoc]
  · intro h m
    apply (h (m (Fin.last k)) (Fin.init m)).congr
    · exact fun n _ hx => (dir_iter (hu n) hx m).symm
    · exact fun _ hx => (dir_iter hv hx m).symm

theorem Jets.coords (hu : ∀ n, Smooth (u n)) (hv : Smooth v) (h : Jets k u v) :
    Coordinates k u v := by
  induction k generalizing u v with
  | zero =>
    rw [Jets] at h
    intro m
    simpa only [iteratedFDeriv_zero_apply] using h
  | succ k ih =>
    exact (coord_succ hu hv).mpr fun d =>
      ih (fun n => (hu n).partialD d) (hv.partialD d) (h.partialD d)

theorem jets_of_coords (hu : ∀ n, Smooth (u n)) (hv : Smooth v)
    (h : ∀ i, Coordinates i u v) (k : ℕ) : Jets k u v := by
  induction k generalizing u v with
  | zero =>
    rw [Jets]
    simpa only [iteratedFDeriv_zero_apply] using h 0 0
  | succ k ih =>
    rw [Jets]
    exact ⟨ih hu hv h, fun d => ih (fun n => (hu n).partialD d) (hv.partialD d)
      (fun i => (coord_succ hu hv).mp (h (i+1)) d)⟩

theorem coords_iff :
    Coordinates k u v ↔ Joint (fun n => iteratedFDerivWithin ℝ k (u n) disk)
      (iteratedFDerivWithin ℝ k v disk) := by
  have eq : Coordinates k u v ↔ Joint (fun n => iteratedFDeriv ℝ k (u n))
      (iteratedFDeriv ℝ k v) := by
    constructor
    · exact fun h x hx => tensor_limit.mpr fun m => h m x hx
    · exact fun h m x hx => tensor_limit.mp (h x hx) m
  rw [eq]
  exact ⟨fun h => h.congr (fun _ => (iteratedFDerivWithin_of_isOpen k diskOpen).symm)
    (iteratedFDerivWithin_of_isOpen k diskOpen).symm, fun h =>
      h.congr (fun _ => iteratedFDerivWithin_of_isOpen k diskOpen)
        (iteratedFDerivWithin_of_isOpen k diskOpen)⟩

theorem jets_iff_smooth (hu : ∀ n, Smooth (u n)) (hv : Smooth v) :
    (∀ k, Jets k u v) ↔ smoothLocalLimit u v := by
  have hc (k : ℕ) : ContinuousOn (iteratedFDerivWithin ℝ k v disk) disk :=
    (show ContDiffOn ℝ ∞ v disk from fun x hx => (hv x hx).contDiffWithinAt
      ).continuousOn_iteratedFDerivWithin (order_le k) diskOpen.uniqueDiffOn
  constructor
  · intro h k K hK hd
    exact (coords_iff.mp (Jets.coords hu hv (h k))).uniform (hc k) hK hd
  · intro h
    exact jets_of_coords hu hv fun k => coords_iff.mpr (joint_of_uniform (hc k) (h k))

end DiskProof
end

/-! Each application of the interior estimate gains one derivative of the logarithm. -/

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

variable {u : ℕ → Plane → ℝ} {v : Plane → ℝ}

theorem Joint.gradient (hu : ∀ n, Smooth (u n)) (hv : Smooth v)
    (h : Joint u v) (hl : Joint (fun n => Δ (u n)) (Δ v)) :
    Joint (fun n => fderiv ℝ (u n)) (fderiv ℝ v) := by
  intro x hx
  have h₁ : Tendsto Prod.fst ((atTop : Filter ℕ) ×ˢ 𝓝 x) atTop := tendsto_fst
  have h₂ : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  apply ((hv.fd hx).continuousAt.tendsto.comp h₂).congr_dist
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨R, hr, hr', hs⟩ := disk_room hx
  let P := ε / 8
  have hp : 0 < P := by unfold P; positivity
  have hb := Metric.tendstoUniformlyOn_iff.mp
    (h.uniform hv.cont (isCompact_closedBall _ _) hs) (P * R ^ 2 / 2) (by positivity)
  have hk := Metric.tendstoUniformlyOn_iff.mp
    (hl.uniform hv.lap.cont (isCompact_closedBall _ _) hs) P hp
  filter_upwards [h₁.eventually hb, h₁.eventually hk,
    h₂.eventually (closedBall_mem_nhds x hr)] with p h₃ h₄ hz
  have sub : closedBall p.2 R ⊆ closedBall x (2 * R) := by
    intro y hy
    rw [mem_closedBall]
    linarith [dist_triangle y p.2 x, mem_closedBall.mp hy]
  have sd := sub.trans hs
  have hc (y) (hy : y ∈ closedBall p.2 R) : ContDiffAt ℝ 2 (v - u p.1) y :=
    (hv.two (sd hy)).sub ((hu p.1).two (sd hy))
  have h₅ (y) (hy : y ∈ closedBall p.2 R) : |(v - u p.1) y| ≤ P * R ^ 2 / 2 := by
    simpa only [Real.dist_eq, Pi.sub_apply] using (h₃ y (sub hy)).le
  have h₆ (y) (hy : y ∈ closedBall p.2 R) : |Δ (v - u p.1) y| ≤ P := by
    rw [(hv.two (sd hy)).laplacian_sub ((hu p.1).two (sd hy))]
    simpa only [Real.dist_eq] using (h₄ y (sub hy)).le
  have h₇ := interior_gradient hp hr hr' hc h₅ h₆
  have hd := sd (mem_closedBall_self hr.le)
  rw [fderiv_sub (hv.diff hd) ((hu p.1).diff hd)] at h₇
  change dist (dist (fderiv ℝ v p.2) (fderiv ℝ (u p.1) p.2)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_eq_norm]
  exact h₇.trans_lt (show 4 * P < ε by unfold P; linarith)

theorem Joint.partialD (hu : ∀ n, Smooth (u n)) (hv : Smooth v)
    (h : Joint u v) (hl : Joint (fun n => Δ (u n)) (Δ v)) (w : Plane) :
    Joint (fun n => dir w (u n)) (dir w v) := by
  intro x hx
  exact ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp (Joint.gradient hu hv h hl x hx)

end DiskProof
end

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

variable {u : ℕ → Plane → ℝ} {v : Plane → ℝ} {k : ℕ}

theorem elliptic_step (hu : ∀ n, Smooth (u n)) (hv : Smooth v)
    (h : Jets k u v) (hl : Jets k (fun n => Δ (u n)) (Δ v)) : Jets (k+1) u v := by
  induction k generalizing u v with
  | zero =>
    rw [Jets] at h hl
    rw [Jets]
    exact ⟨h, Joint.partialD hu hv h hl⟩
  | succ k ih =>
    rw [Jets]
    refine ⟨h, fun d => ?_⟩
    apply ih (fun n => (hu n).partialD d) (hv.partialD d) (h.partialD d)
    exact (hl.partialD d).congr (fun n => (lap_dir (hu n) d).symm) (lap_dir hv d).symm

variable {q : ℕ → Plane → ℝ} {r : Plane → ℝ}

theorem exp_log_on {f : Plane → ℝ} (hf : Regular f) :
    EqOn (fun x => Real.exp (Real.log (f x))) f disk := fun x hx => Real.exp_log (hf.2 x hx)

theorem log_rhs {f : Plane → ℝ} (hf : Regular f) :
    EqOn (fun x => -2 * (curvature f x * f x)) (Δ (fun x => Real.log (f x))) disk := by
  intro x hx
  rw [lap_log hf hx]
  ring

theorem log_jets (hq : ∀ n, Regular (q n)) (hr : Regular r)
    (h : Joint (fun n x => Real.log (q n x)) (fun x => Real.log (r x)))
    (hk : ∀ k, Jets k (fun n => curvature (q n)) (curvature r)) (k : ℕ) :
    Jets k (fun n x => Real.log (q n x)) (fun x => Real.log (r x)) := by
  have hu := fun n => smooth_log (hq n)
  have hv := smooth_log hr
  induction k with
  | zero => exact h
  | succ k ih =>
    apply elliptic_step hu hv ih
    have he := (ih.exp hu hv).congr (fun n => exp_log_on (hq n)) (exp_log_on hr)
    have hq' : ∀ n, Smooth (q n) := fun n _ hx =>
      (hq n).1.contDiffAt (diskOpen.mem_nhds hx)
    have hr' : Smooth r := fun _ hx => hr.1.contDiffAt (diskOpen.mem_nhds hx)
    have hs := fun n => smooth_curvature (hq n)
    have ht := smooth_curvature hr
    have h₁ := (hk k).mul he hs ht hq' hr'
    have hc : Smooth (fun _ => -2) := fun _ _ => contDiffAt_const
    have h₂ := (Jets.constant k (-2)).mul h₁ (fun _ => hc) hc
      (fun n => (hs n).times (hq' n)) (ht.times hr')
    exact h₂.congr (fun n => log_rhs (hq n)) (log_rhs hr)

theorem metric_jets {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq : ∀ n, Trapped a b (q n)) (hr : Trapped a b r)
    (hk : smoothLocalLimit (fun n => curvature (q n)) (curvature r))
    (hj : ∀ k, Jets k (fun n => curvature (q n)) (curvature r)) (k : ℕ) :
    Jets k q r := by
  have h := joint_of_uniform (smooth_log hr.reg).cont (fun _ hc hd =>
    log_convergence ha hb hq hr hk hc hd)
  have h₁ := log_jets (fun n => (hq n).reg) hr.reg h hj k
  exact (h₁.exp (fun n => smooth_log (hq n).reg) (smooth_log hr.reg)).congr
    (fun n => exp_log_on (hq n).reg) (exp_log_on hr.reg)

end DiskProof
end

/-! A bump function detects convergence in the length distance. Summable steps give Cauchy sequences. -/

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

open MeasureTheory

variable {q : Plane → ℝ} {x y : Plane}

theorem test_distance (hq : Regular q) (hx : x ∈ disk) (hy : y ∈ disk)
    {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) {C : ℝ} (hc : 0 < C)
    (hb : ∀ z ∈ disk, ‖fderiv ℝ f z‖ ≤ C * Real.sqrt (q z)) :
    ‖f y - f x‖ / C ≤ lengthDistance q x y := by
  unfold lengthDistance
  apply le_csInf
  · let l := fun t : ℝ => (1-t) • x + t • y
    have hl : ContDiff ℝ 1 l := by unfold l; fun_prop
    have hm : MapsTo l (Icc 0 1) disk := fun t ht =>
      (convex_ball (0 : Plane) 1) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    exact ⟨_, l, hl.contDiffOn, hm, by simp [l], by simp [l], rfl⟩
  rintro _ ⟨γ,hγ,hm,hx',hy',rfl⟩
  rw [div_le_iff₀ hc, mul_comm _ C, ← intervalIntegral.integral_const_mul]
  rw [← hx', ← hy']
  let s := Icc (0:ℝ) 1
  let B := fun t => C * (Real.sqrt (q (γ t)) * ‖derivWithin γ s t‖)
  have hB : ContinuousOn B s := continuousOn_const.mul
    ((hq.1.continuousOn.comp hγ.continuousOn hm).sqrt.mul
      (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm)
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : DifferentiableAt ℝ γ t :=
    (hγ.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)
  have hdf := hf.differentiable (by simp)
  apply norm_sub_le_integral_of_norm_deriv_le_of_le (f := f ∘ γ) (B := B) zero_le_one
    (hf.continuous.comp_continuousOn hγ.continuousOn)
    (fun t ht => ((hdf _).comp t (hd t ht)).differentiableWithinAt) _
    (hB.intervalIntegrable_of_Icc zero_le_one)
  apply Eventually.of_forall
  intro t ht
  unfold B s
  have de : deriv (f ∘ γ) t = fderiv ℝ f (γ t) (deriv γ t) :=
    ((hdf (γ t)).hasFDerivAt.comp_hasDerivAt t (hd t ht).hasDerivAt).deriv
  rw [de, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
    ← mul_assoc]
  exact ((fderiv ℝ f (γ t)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hb _ (hm (Ioo_subset_Icc_self ht))) (norm_nonneg _))

theorem disk_tendsto (hq : Regular q) {u : ℕ → Plane} (hu : ∀ n, u n ∈ disk)
    (hx : x ∈ disk) (hlim : Tendsto (fun n => lengthDistance q (u n) x) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (diskOpen.mem_nhds hx) (ball_mem_nhds x he))
  let f : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hf : ContDiff ℝ 1 f := f.contDiff
  have hsub : closedBall x r ⊆ disk := hs.trans inter_subset_left
  have hc : ContinuousOn (fun z => ‖fderiv ℝ f z‖ / Real.sqrt (q z)) (closedBall x r) :=
    (hf.continuous_fderiv (by simp)).norm.continuousOn.div
      (hq.1.continuousOn.mono hsub).sqrt (fun z hz => (Real.sqrt_pos.mpr (hq.2 z (hsub hz))).ne')
  obtain ⟨M,hM⟩ := (isCompact_closedBall x r).bddAbove_image hc
  let C := max M 1
  have hp : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hb (z : Plane) (hz : z ∈ disk) : ‖fderiv ℝ f z‖ ≤ C * Real.sqrt (q z) := by
    by_cases h : z ∈ closedBall x r
    · rw [← div_le_iff₀ (Real.sqrt_pos.mpr (hq.2 z hz))]
      exact (hM (mem_image_of_mem _ h)).trans (le_max_left _ _)
    · have ha : z ∉ tsupport f := by rw [f.tsupport_eq]; exact h
      rw [fderiv_of_notMem_tsupport ℝ ha, norm_zero]
      positivity
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < 1/C by positivity))] with n hn
  by_contra h
  have h' : f.rOut ≤ dist (u n) x := by
    by_contra! h'
    exact h (show u n ∈ ball x ε from (hs (mem_closedBall.mpr h'.le)).2)
  have H := test_distance hq (hu n) hx hf hp hb
  rw [f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le), f.zero_of_le_dist h',
    sub_zero, norm_one] at H
  exact (not_lt_of_ge H) hn

end DiskProof
end

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

variable {q : Plane → ℝ}

theorem route_both (hq : Regular q) {x y : Plane} {L : ℝ}
    (h : ∀ w ∈ closedBall x (dist y x), w ∈ disk ∧ Real.sqrt (q w) * dist y x ≤ L) :
    Route q x y L ∧ Route q y x L := by
  have hx : x ∈ closedBall x (dist y x) := mem_closedBall_self dist_nonneg
  have hy : y ∈ closedBall x (dist y x) := mem_closedBall.mpr le_rfl
  exact ⟨route_segment hq (convex_closedBall _ _) hx hy h,
    route_segment hq (convex_closedBall _ _) hy hx (by rwa [dist_comm x y])⟩

theorem chain_cauchy (hq : Regular q) {u : ℕ → Plane} (hu : ∀ n, u n ∈ disk)
    {m : ℕ → ℝ} (hm : ∀ n, 0 ≤ m n) (ha : Antitone m)
    (h : ∀ i, ∃ L ≤ m i - m (i+1), Route q (u i) (u (i+1)) L ∧ Route q (u (i+1)) (u i) L) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, lengthDistance q (u i) (u j) < ε := by
  have H (i j : ℕ) (hij : i ≤ j) :
      ∃ L ≤ m i - m j, Route q (u i) (u j) L ∧ Route q (u j) (u i) L := by
    induction j, hij using Nat.le_induction with
    | base => exact ⟨0, by simp, Route.refl (hu i), Route.refl (hu i)⟩
    | succ j _ ih =>
      obtain ⟨a,ha',h₁,h₂⟩ := ih
      obtain ⟨b,hb,h₃,h₄⟩ := h j
      exact ⟨a+b, by linarith, h₁.trans hq h₃, add_comm b a ▸ h₄.trans hq h₂⟩
  have hbd : BddBelow (range m) := ⟨0, by rintro _ ⟨n,rfl⟩; exact hm n⟩
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_atTop_ciInf ha hbd).eventually
    (gt_mem_nhds (show iInf m < iInf m + ε by linarith)))
  refine ⟨N,?_⟩
  intro i hi j hj
  rcases le_total i j with h'|h'
  · obtain ⟨l,hl,h₁,_⟩ := H i j h'
    exact h₁.bound.trans_lt (by linarith [hN i hi, ciInf_le hbd j])
  · obtain ⟨l,hl,_,h₂⟩ := H j i h'
    exact h₂.bound.trans_lt (by linarith [hN j hj, ciInf_le hbd i])

theorem chain_cost (hq : Regular q) {u : ℕ → Plane} (hu : ∀ n, u n ∈ disk)
    {w : ℕ → ℝ} {K d : ℝ} (hK : 0 < K) (hd : 0 < d)
    (hw : ∀ n, w n + d ≤ w (n+1))
    (h : ∀ n, ∀ x ∈ closedBall (u n) (dist (u (n+1)) (u n)), x ∈ disk ∧
      Real.sqrt (q x) * dist (u (n+1)) (u n) ≤ K * Real.exp (-w n / 2)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, lengthDistance q (u i) (u j) < ε := by
  let c := Real.exp (-d/2)
  have hc : 0 < 1 - c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let l := fun n => K * Real.exp (-w n / 2)
  let m := fun n => l n / (1-c)
  have hp (n) : 0 ≤ l n := by unfold l; positivity
  have he (n) : l n ≤ m n - m (n+1) := by
    have h₁ : l (n+1) ≤ l n * c := by
      unfold l c
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hw n])) hK.le
    unfold m
    rw [← sub_div, le_div_iff₀ hc]
    linarith
  have ha : Antitone m := antitone_nat_of_succ_le (fun n => by linarith [he n, hp n])
  exact chain_cauchy hq hu (m := m) (fun n => div_nonneg (hp n) hc.le) ha
    (fun n => ⟨l n, he n, route_both hq (h n)⟩)

end DiskProof
end

/-! A weighted maximum supplies an inner ball for comparison on an annulus. -/

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

def radiusSq (z x : Plane) := ‖x - z‖ ^ 2

def logSq (z x : Plane) := Real.log (radiusSq z x)

theorem radiusSmooth (z x : Plane) : ContDiffAt ℝ 2 (radiusSq z) x :=
  (contDiffAt_id.sub contDiffAt_const).norm_sq (𝕜 := ℝ)

theorem lap_radius (z x : Plane) : Δ (radiusSq z) x = 4 := by
  have e (v : Plane) : hess (radiusSq z) x v = 2 * ‖v‖ ^ 2 := by
    obtain ⟨g,hg,hg'⟩ := Second.square x v z
    obtain ⟨hf,hf'⟩ := line_derivs (radiusSmooth z x) v
    exact hf'.unique (hg'.congr_of_eventuallyEq (hf.and hg |>.mono fun _ h => h.1.unique h.2))
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [lap_trace _ _ b, Fin.sum_univ_two, e, e, b.norm_eq_one, b.norm_eq_one]
  norm_num

theorem logSq_smooth {z x : Plane} (h : x ≠ z) : ContDiffAt ℝ 2 (logSq z) x :=
  (radiusSmooth z x).log (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))

theorem lap_logSq {z x : Plane} (h : x ≠ z) : Δ (logSq z) x = 0 := by
  have e (v : Plane) : hess (logSq z) x v =
      (2 * ‖v‖ ^ 2 * ‖x-z‖ ^ 2 - 4 * ⟪x-z, v⟫_ℝ ^ 2) / (‖x-z‖ ^ 2) ^ 2 := by
    let p := fun t : ℝ => x + t • v - z
    have dp (t : ℝ) : HasDerivAt p v t := by
      simpa [p] using (((hasDerivAt_id' t).smul_const v).const_add x).sub_const z
    have h0 : p 0 = x - z := by simp [p]
    have g0 : ‖p 0‖ ^ 2 ≠ 0 := by
      rw [h0]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    obtain ⟨hd, hdd⟩ := line_derivs (logSq_smooth h) v
    have eq : (fun t : ℝ => fderiv ℝ (logSq z) (x + t • v) v) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => 2 * ⟪p t, v⟫_ℝ / ‖p t‖ ^ 2) := by
      filter_upwards [hd, (dp 0).norm_sq.continuousAt.eventually_ne g0] with t ht ht'
      exact ht.unique ((dp t).norm_sq.log ht')
    have hn := ((dp 0).inner ℝ (hasDerivAt_const (0 : ℝ) v)).const_mul 2
    have he := (hdd.congr_of_eventuallyEq eq.symm).unique (hn.div (dp 0).norm_sq g0)
    rw [he, h0, inner_zero_right, zero_add, real_inner_self_eq_norm_sq]
    ring
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [lap_trace _ _ b]
  simp_rw [e, b.norm_eq_one]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    b.sum_sq_inner_left]
  apply div_eq_zero_iff.mpr
  left
  simp
  ring

def comparison (p : Plane) (S A D : ℝ) (x : Plane) :=
  A * (Real.log (S ^ 2) - logSq p x) + D * (radiusSq p x - S ^ 2)

theorem comparison_lap (p x : Plane) (S A D : ℝ) (hne : x ≠ p) :
    ContDiffAt ℝ 2 (comparison p S A D) x ∧ Δ (comparison p S A D) x = 4 * D := by
  let c := fun _ : Plane => Real.log (S ^ 2)
  let e := fun _ : Plane => S ^ 2
  have hc : ContDiffAt ℝ 2 c x := contDiffAt_const
  have he : ContDiffAt ℝ 2 e x := contDiffAt_const
  have hl := logSq_smooth hne
  have hr := radiusSmooth p x
  have h₁ : ContDiffAt ℝ 2 (A • (c - logSq p)) x :=
    (contDiffAt_const (c := A)).mul (hc.sub hl)
  have h₂ : ContDiffAt ℝ 2 (D • (radiusSq p - e)) x :=
    (contDiffAt_const (c := D)).mul (hr.sub he)
  refine ⟨h₁.add h₂, ?_⟩
  change Δ (A • (c - logSq p) + D • (radiusSq p - e)) x = _
  rw [h₁.laplacian_add h₂, laplacian_smul A (f := c - logSq p) (hc.sub hl),
    laplacian_smul D (f := radiusSq p - e) (hr.sub he),
    hc.laplacian_sub hl, hr.laplacian_sub he, lap_logSq hne, lap_radius]
  simp [c, e, laplacian_const, mul_comm]

theorem annulus {p : Plane} {r S A D : ℝ} {u : Plane → ℝ} (hr : 0 < r)
    (hs : ∀ x ∈ closedBall p S, ContDiffAt ℝ 2 u x)
    (hl : ∀ x ∈ closedBall p S, Δ u x < 4 * D)
    (hu : ∀ x ∈ closedBall p S, 0 ≤ u x)
    (hi : ∀ x, dist x p = r → comparison p S A D x ≤ u x)
    {y : Plane} (hy : y ∈ closedBall p S) (hy' : r ≤ dist y p) :
    comparison p S A D y ≤ u y := by
  let s := closedBall p S \ ball p r
  have neq (x) (hx : x ∈ s) : x ≠ p := by
    intro he
    exact hx.2 (he.symm ▸ mem_ball_self hr)
  have hc : IsCompact s := (isCompact_closedBall p S).diff isOpen_ball
  let f := comparison p S A D - u
  have hd (x) (hx : x ∈ s) : ContDiffAt ℝ 2 f x :=
    (comparison_lap p x S A D (neq x hx)).1.sub (hs x hx.1)
  have hy₀ : y ∈ s := ⟨hy, not_lt.mpr hy'⟩
  obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn ⟨y, hy₀⟩
    (show ContinuousOn f s from fun a ha => (hd a ha).continuousAt.continuousWithinAt)
  apply sub_nonpos.mp
  refine (hm hy₀).trans ?_
  rcases (le_of_not_gt (show ¬dist x p < r from hx.2)).eq_or_lt with h|h
  · exact sub_nonpos.mpr (hi x h.symm)
  rcases (mem_closedBall.mp hx.1).eq_or_lt with he|he
  · have H := hu x hx.1
    rw [dist_eq_norm] at he
    simp [f, comparison, logSq, radiusSq, he, H]
  have hi' : s ∈ 𝓝 x :=
    inter_mem (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr he)) ball_subset_closedBall)
      (mem_of_superset ((isClosed_closedBall (x := p) (ε := r)).isOpen_compl.mem_nhds
        (show x ∈ (closedBall p r)ᶜ from not_le.mpr h)) (compl_subset_compl.mpr ball_subset_closedBall))
  have H := lap_max (hd x hx) (hm.isLocalMax hi')
  obtain ⟨h₁,h₂⟩ := comparison_lap p x S A D (neq x hx)
  unfold f at H
  rw [h₁.laplacian_sub (hs x hx.1), h₂] at H
  linarith [hl x hx.1]

end DiskProof
end

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

/-- A weighted maximum and a ball on which at least half of that value persists. -/
theorem find_peak {u : Plane → ℝ} {z : Plane} {R : ℝ} (hr : 0 < R)
    (hs : ∀ x ∈ closedBall z R, ContDiffAt ℝ 2 u x)
    (hu : ∀ x ∈ closedBall z R, 1 ≤ u x)
    (hl : ∀ x ∈ closedBall z R, |Δ u x| * R ^ 2 ≤ 1) :
    ∃ p ∈ closedBall z R, ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      u z * R ^ 2 ≤ u p * r ^ 2 ∧
      ∀ y ∈ closedBall p (r/256), u p / 2 ≤ u y := by
  have hz : z ∈ closedBall z R := mem_closedBall_self hr.le
  let f := fun x => u x * (R - dist x z) ^ 2
  have hc : ContinuousOn f (closedBall z R) :=
    (show ContinuousOn u (closedBall z R) from fun x hx =>
      (hs _ hx).continuousAt.continuousWithinAt).mul (by fun_prop)
  obtain ⟨p, hp, hm⟩ := (isCompact_closedBall z R).exists_isMaxOn ⟨z, hz⟩ hc
  let r := R - dist p z
  have hm' : u z * R ^ 2 ≤ u p * r ^ 2 := by simpa [f, r] using hm hz
  have hr' : 0 < r := by
    have he : 0 ≤ r := sub_nonneg.mpr (mem_closedBall.mp hp)
    refine he.lt_of_ne ?_
    intro h
    rw [← h] at hm'
    have h' : 0 < u z := lt_of_lt_of_le zero_lt_one (hu z hz)
    nlinarith [mul_pos h' (sq_pos_of_pos hr)]
  have hR : r ≤ R := sub_le_self _ dist_nonneg
  have hpu := hu p hp
  have hpos : 0 < u p := by linarith
  refine ⟨p,hp,r,hr',hR,hm',?_⟩
  have hsub (x : Plane) (hx : x ∈ closedBall p (r/2)) :
      r / 2 ≤ R - dist x z := by
    linarith [dist_triangle x p z, mem_closedBall.mp hx, show r = R - dist p z from rfl]
  have hin : closedBall p (r/2) ⊆ closedBall z R := by
    intro x hx
    rw [mem_closedBall]
    linarith [hsub x hx]
  let P := 32 * u p / r ^ 2
  have hP : 0 < P := by unfold P; positivity
  have he : P * r ^ 2 = 32 * u p := div_mul_cancel₀ _ (by positivity)
  have hb (x : Plane) (hx : x ∈ closedBall p (r/2)) : |u x| ≤ P * (r/2)^2 / 2 := by
    have hx' := hin hx
    have hx₀ : 0 ≤ u x := zero_le_one.trans (hu x hx')
    have hxm : u x * (R - dist x z)^2 ≤ u p * r^2 := hm hx'
    have hxx := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (hsub x hx) 2) hx₀).trans hxm
    have hxu : u x ≤ 4 * u p := by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hr')).mp
      linarith
    rw [abs_of_nonneg hx₀]
    linarith
  have hk (x : Plane) (hx : x ∈ closedBall p (r/2)) : |Δ u x| ≤ P := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hr')).mp
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr'.le hR 2) (abs_nonneg (Δ u x))
    linarith [hl x (hin hx)]
  intro y hy
  have hy' := closedBall_subset_closedBall (show r/256 ≤ r/2 by linarith) hy
  have H := test_nonpos hP (half_pos hr') (fun x hx => hs x (hin hx)) hb hk
    (mem_closedBall_self (half_pos hr').le) hy'
  have hdist : ‖p-y‖ ≤ r/256 := by rw [← dist_eq_norm, dist_comm]; exact mem_closedBall.mp hy
  have h₁ := mul_le_mul_of_nonneg_left hdist (show 0 ≤ P * r by positivity)
  rw [test, sub_self, norm_zero, norm_sub_rev y p] at H
  linarith [mul_nonneg hP.le (sq_nonneg ‖p-y‖)]

end DiskProof
end

/-! Propagation of large values and the equation for the logarithmic deficit. -/

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

theorem local_harnack {u : Plane → ℝ} {z : Plane} {R : ℝ} (hr : 0 < R)
    (hs : ∀ x ∈ closedBall z (5 * R), ContDiffAt ℝ 2 u x)
    (hu : ∀ x ∈ closedBall z (5 * R), 1 ≤ u x)
    (hl : ∀ x ∈ closedBall z (5 * R), |Δ u x| * R ^ 2 ≤ 1)
    {y : Plane} (hy : y ∈ closedBall z R) : u z / 4194304 - 16 ≤ u y := by
  have hin : closedBall z R ⊆ closedBall z (5 * R) :=
    closedBall_subset_closedBall (by linarith)
  obtain ⟨p, hp, r, hr', hR, hm, hnear⟩ := find_peak hr
    (u := u) (z := z) (fun x hx => hs x (hin hx)) (fun x hx => hu x (hin hx))
      (fun x hx => hl x (hin hx))
  have sub : closedBall p (4 * R) ⊆ closedBall z (5 * R) := by
    intro x hx
    rw [mem_closedBall]
    linarith [dist_triangle x p z, mem_closedBall.mp hx, mem_closedBall.mp hp]
  have hz := hu z (hin (mem_closedBall_self hr.le))
  have hp' := hu p (hin hp)
  have hpu : 0 < u p := by linarith
  have hzu : 0 < u z := by linarith
  let A := u z / 2097152
  let D := 1 / R ^ 2
  have hD : 0 < D := by unfold D; positivity
  have hA : 0 < A := by unfold A; positivity
  have hDe : D * R ^ 2 = 1 := div_mul_cancel₀ _ (by positivity)
  have hL (x) (hx : x ∈ closedBall p (4 * R)) : Δ u x < 4 * D := by
    apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos hr)).mp
    linarith [hl x (sub hx), mul_le_mul_of_nonneg_right (le_abs_self (Δ u x)) (sq_nonneg R)]
  have hinner (x : Plane) (hx : dist x p = r / 256) :
      comparison p (4 * R) A D x ≤ u x := by
    have hx' := hnear x (mem_closedBall.mpr hx.le)
    rw [comparison, logSq, radiusSq, ← dist_eq_norm, hx,
      ← Real.log_div (by positivity) (by positivity)]
    have hlog := Real.log_le_sub_one_of_pos
      (show 0 < (4 * R) ^ 2 / (r / 256) ^ 2 by positivity)
    have h₁ : A * ((4 * R) ^ 2 / (r / 256) ^ 2) ≤ u p / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      unfold A
      linarith
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hD.le
      (sub_nonpos.mpr (pow_le_pow_left₀ (by positivity) (show r/256 ≤ 4*R by linarith) 2))
    linarith [mul_le_mul_of_nonneg_left hlog hA.le]
  by_cases h : dist y p ≤ r/256
  · have h₁ := hnear y (mem_closedBall.mpr h)
    have h₂ : u z ≤ u p := by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).mp
      exact hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr'.le hR 2) hpu.le)
    linarith
  have hd : dist y p ≤ 2 * R := by
    linarith [mem_closedBall.mp hp, mem_closedBall.mp hy, dist_triangle_right y p z]
  have hy' : y ∈ closedBall p (4 * R) := mem_closedBall.mpr (by linarith)
  have H := annulus (show 0 < r/256 by positivity) (fun x hx => hs x (sub hx))
    hL (fun x hx => zero_le_one.trans (hu x (sub hx))) hinner hy' (not_le.mp h).le
  rw [comparison, logSq, radiusSq, ← dist_eq_norm] at H
  have hpos : 0 < dist y p := by linarith [not_le.mp h]
  have hlog : 1 / 2 ≤ Real.log ((4 * R) ^ 2) - Real.log (dist y p ^ 2) := by
    have h₁ := Real.log_le_sub_one_of_pos (show 0 < dist y p ^ 2 / (4 * R) ^ 2 by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h₁
    have h₂ : dist y p ^ 2 / (4 * R) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ hpos.le hd 2]
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hlog hA.le
  unfold A at H h₁
  linarith [mul_nonneg hD.le (sq_nonneg (dist y p))]

/-- A positive lower bound for the Laplacian forces a fixed increase on a sphere. -/
theorem lap_ascent {u : Plane → ℝ} {z : Plane} {R c : ℝ} (hr : 0 < R)
    (hs : ∀ x ∈ closedBall z R, ContDiffAt ℝ 2 u x)
    (hl : ∀ x ∈ closedBall z R, 4 * c < Δ u x) :
    ∃ y ∈ closedBall z R, u z + c * R ^ 2 ≤ u y := by
  let f := u - c • radiusSq z
  have hc (x) : ContDiffAt ℝ 2 (c • radiusSq z) x :=
    (contDiffAt_const (c := c)).mul (radiusSmooth z x)
  have hf (x) (hx : x ∈ closedBall z R) : ContDiffAt ℝ 2 f x := (hs x hx).sub (hc x)
  have hz : z ∈ closedBall z R := mem_closedBall_self hr.le
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall z R).exists_isMaxOn ⟨z,hz⟩
    (show ContinuousOn f _ from fun x hx => (hf x hx).continuousAt.continuousWithinAt)
  refine ⟨y,hy,?_⟩
  rcases (mem_closedBall.mp hy).eq_or_lt with h | h
  · have H : f z ≤ f y := hm hz
    simp [f, radiusSq, ← dist_eq_norm, h] at H
    linarith
  have H := lap_max (hf y hy) (hm.isLocalMax
    (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr h)) ball_subset_closedBall))
  unfold f at H
  rw [(hs y hy).laplacian_sub (hc y), laplacian_smul c (radiusSmooth z y), lap_radius,
    smul_eq_mul] at H
  linarith [hl y hy]

end DiskProof
end

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

def ceiling (a b : ℝ) := 1 + Real.log (4 * a / b)

def deficit (a b : ℝ) (q : Plane → ℝ) (x : Plane) :=
  ceiling a b - (Real.log a + Real.log (q x) + 2 * barrier 1 x)

def scaleFactor (a b : ℝ) := 64 + 64 * a / b

structure Pinched (a b : ℝ) (q : Plane → ℝ) : Prop where
  pos : 0 < b
  le : b ≤ a
  reg : Regular q
  lo : ∀ x ∈ disk, -a ≤ curvature q x
  hi : ∀ x ∈ disk, curvature q x ≤ -b

namespace Pinched
variable {a b : ℝ} {q : Plane → ℝ} {x : Plane}

theorem apos (h : Pinched a b q) : 0 < a := h.pos.trans_le h.le

theorem large (h : Pinched a b q) : 64 ≤ scaleFactor a b := by
  have := h.apos
  have := h.pos
  exact le_add_of_nonneg_right (by positivity)

theorem factor_pos (h : Pinched a b q) : 0 < scaleFactor a b :=
  lt_of_lt_of_le (by norm_num) h.large

theorem log_identity (h : Pinched a b q) (hx : x ∈ disk) :
    Real.log (a * q x * gap 1 x ^ 2) = ceiling a b - deficit a b q x := by
  have ha := h.apos
  have hq := h.reg.2 x hx
  have hg := gap_pos hx
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul ha.ne' hq.ne', Real.log_pow]
  unfold deficit barrier
  push_cast
  ring

theorem unit (h : Pinched a b q) (hx : x ∈ disk) : 1 ≤ deficit a b q x := by
  have hb := h.pos
  have ha := h.apos
  have hq := h.reg.2 x hx
  have hg := gap_pos hx
  have H := ahlfors_upper hb h.reg h.hi hx
  rw [mul_comm b, ← div_div, le_div_iff₀ hb, le_div_iff₀ (by positivity)] at H
  have he : a * q x * gap 1 x ^ 2 ≤ 4 * a / b := by
    rw [le_div_iff₀ hb]
    linarith [mul_le_mul_of_nonneg_left H ha.le]
  have hl := Real.log_le_log (by positivity) he
  rw [h.log_identity hx, ceiling] at hl
  linarith

theorem equation (h : Pinched a b q) (hx : x ∈ disk) :
    ContDiffAt ℝ 2 (deficit a b q) x ∧
    Δ (deficit a b q) x * gap 1 x ^ 2 = 8 + 2 * curvature q x * q x * gap 1 x ^ 2 := by
  let c := fun _ : Plane => ceiling a b
  let d := fun _ : Plane => Real.log a
  let f := fun y => Real.log (q y)
  have hc : ContDiffAt ℝ 2 c x := contDiffAt_const
  have hd : ContDiffAt ℝ 2 d x := contDiffAt_const
  have hf : ContDiffAt ℝ 2 f x := logSmooth h.reg hx
  have hg : ContDiffAt ℝ 2 ((2 : ℝ) • barrier 1) x :=
    (contDiffAt_const (c := (2 : ℝ))).mul (barrier_smooth hx)
  have hs : ContDiffAt ℝ 2 (d + f) x := hd.add hf
  have ht : ContDiffAt ℝ 2 (d + f + (2 : ℝ) • barrier 1) x := hs.add hg
  refine ⟨hc.sub ht, ?_⟩
  change Δ (c - (d + f + (2 : ℝ) • barrier 1)) x * _ = _
  rw [hc.laplacian_sub ht, hs.laplacian_add hg, hd.laplacian_add hf,
    laplacian_smul (2 : ℝ) (barrier_smooth hx), lap_barrier hx]
  unfold c d f
  rw [laplacian_const, laplacian_const, lap_log h.reg hx]
  simp only [Pi.zero_apply, smul_eq_mul]
  have hne := (gap_pos hx).ne'
  field_simp
  ring

theorem bounded_lap (h : Pinched a b q) (hx : x ∈ disk) :
    |Δ (deficit a b q) x| * gap 1 x ^ 2 ≤ scaleFactor a b := by
  have hb := h.pos
  have ha := h.apos
  have hq := h.reg.2 x hx
  have hg := gap_pos hx
  have H := ahlfors_upper hb h.reg h.hi hx
  rw [le_div_iff₀ (by positivity)] at H
  have H₁ : a * q x * gap 1 x ^ 2 ≤ 4 * a / b := by
    rw [le_div_iff₀ hb]
    linarith [mul_le_mul_of_nonneg_left H ha.le]
  have H₂ := mul_le_mul_of_nonneg_right (h.lo x hx) (show 0 ≤ q x * gap 1 x ^ 2 by positivity)
  have H₃ := mul_le_mul_of_nonneg_right ((h.hi x hx).trans (neg_nonpos.mpr hb.le))
    (show 0 ≤ q x * gap 1 x ^ 2 by positivity)
  rw [← abs_of_nonneg (sq_nonneg (gap 1 x)) , ← abs_mul, (h.equation hx).2, abs_le]
  have he : scaleFactor a b = 64 + 16 * (4 * a / b) := by unfold scaleFactor; ring
  constructor <;> linarith [h.large, show 0 < 4 * a / b by positivity]

theorem high_lap (h : Pinched a b q) (hx : x ∈ disk)
    (hi : ceiling a b ≤ deficit a b q x) :
    6 ≤ Δ (deficit a b q) x * gap 1 x ^ 2 := by
  have ha := h.apos
  have hq := h.reg.2 x hx
  have hg := gap_pos hx
  have h₁ : a * q x * gap 1 x ^ 2 ≤ 1 := by
    rw [← Real.log_le_log_iff (by positivity) zero_lt_one, h.log_identity hx, Real.log_one]
    linarith
  rw [(h.equation hx).2]
  linarith [mul_le_mul_of_nonneg_right (h.lo x hx) (show 0 ≤ q x * gap 1 x ^ 2 by positivity)]

end Pinched

end DiskProof
end

/-! An unbounded deficit would give an escaping sequence of finite total length. -/

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

theorem gap_near {z x : Plane} {L : ℝ} (hz : z ∈ disk) (hL : 64 ≤ L)
    (hx : x ∈ closedBall z (5 * (gap 1 z / L))) :
    x ∈ disk ∧ gap 1 z ≤ 2 * gap 1 x ∧ gap 1 x ≤ 2 * gap 1 z := by
  have hg := gap_pos hz
  have hd := mem_closedBall.mp hx
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < L)] at hd
  have hd' : 8 * dist x z ≤ gap 1 z := by
    linarith [mul_le_mul_of_nonneg_left hL (dist_nonneg (x := x) (y := z))]
  have he := norm_sub_norm_le x z
  rw [← dist_eq_norm] at he
  have he' := norm_sub_norm_le z x
  rw [← dist_eq_norm, dist_comm] at he'
  have hz' := inDisk.mp hz
  unfold gap at *
  have h₁ : ‖x‖ < 1 := by nlinarith [sq_nonneg (1 - ‖z‖)]
  have h₂ := mul_nonneg (show 0 ≤ 2 - (‖x‖ + ‖z‖) by linarith)
    (dist_nonneg (x := x) (y := z))
  have h₃ := mul_le_mul_of_nonneg_right he (show 0 ≤ ‖x‖ + ‖z‖ by positivity)
  have h₄ := mul_le_mul_of_nonneg_right he' (show 0 ≤ ‖x‖ + ‖z‖ by positivity)
  exact ⟨inDisk.mpr h₁, by nlinarith, by nlinarith⟩

def height (a b : ℝ) (q : Plane → ℝ) (x : Plane) :=
  deficit a b q x / 4194304 - 16 - ceiling a b

def increment (a b : ℝ) := 1 / 4 / scaleFactor a b ^ 2 / 4194304

namespace Pinched
variable {a b : ℝ} {q : Plane → ℝ} {z : Plane}

theorem persistence (h : Pinched a b q) (hz : z ∈ disk)
    {y : Plane} (hy : y ∈ closedBall z (gap 1 z / scaleFactor a b)) :
    height a b q z + ceiling a b ≤ deficit a b q y := by
  let R := gap 1 z / scaleFactor a b
  have hr : 0 < R := div_pos (gap_pos hz) h.factor_pos
  have hd (x) (hx : x ∈ closedBall z (5*R)) := (gap_near hz h.large hx).1
  have hl (x) (hx : x ∈ closedBall z (5*R)) : |Δ (deficit a b q) x| * R ^ 2 ≤ 1 := by
    have hg := (gap_near hz h.large hx).2.1
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gap_pos hz).le hg 2)
      (abs_nonneg (Δ (deficit a b q) x))
    unfold R
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos h.factor_pos)]
    nlinarith [h.bounded_lap (hd x hx), h.large]
  rw [height, sub_add_cancel]
  exact local_harnack hr (fun _ hx => (h.equation (hd _ hx)).1)
    (fun _ hx => h.unit (hd _ hx)) hl hy

theorem step (h : Pinched a b q) (hz : z ∈ disk) (hh : 0 ≤ height a b q z) :
    ∃ y ∈ disk, height a b q z + increment a b ≤ height a b q y ∧
      ∀ x ∈ closedBall z (dist y z), x ∈ disk ∧
        Real.sqrt (q x) * dist y z ≤
          (2 / Real.sqrt a) * Real.exp (-(height a b q z) / 2) := by
  let R := gap 1 z / scaleFactor a b
  let c := 1 / 4 / gap 1 z ^ 2
  have hg := gap_pos hz
  have hL := h.factor_pos
  have hr : 0 < R := div_pos hg hL
  have hnear (x) (hx : x ∈ closedBall z R) :=
    gap_near hz h.large (closedBall_subset_closedBall (show R ≤ 5 * R by linarith) hx)
  have hl (x) (hx : x ∈ closedBall z R) : 4 * c < Δ (deficit a b q) x := by
    have h₁ := h.high_lap (hnear x hx).1 (by linarith [h.persistence hz hx])
    have h₂ : 0 < Δ (deficit a b q) x :=
      pos_of_mul_pos_left (by linarith : 0 < Δ (deficit a b q) x * gap 1 x ^ 2) (sq_nonneg _)
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (gap_pos (hnear x hx).1).le (hnear x hx).2.2 2) h₂.le
    unfold c
    rw [← mul_div_assoc, div_lt_iff₀ (sq_pos_of_pos hg)]
    linarith
  obtain ⟨y,hy,he⟩ := lap_ascent (z := z) hr (fun x hx => (h.equation (hnear x hx).1).1) hl
  refine ⟨y,(hnear y hy).1,?_,?_⟩
  · have h₁ : c * R ^ 2 = 1 / 4 / scaleFactor a b ^ 2 := by unfold c R; field_simp
    unfold height increment
    rw [h₁] at he
    linarith
  intro x hx
  have hx' := closedBall_subset_closedBall (mem_closedBall.mp hy) hx
  obtain ⟨hd,hg',_⟩ := hnear x hx'
  refine ⟨hd,?_⟩
  have ha := h.apos
  have hq := h.reg.2 x hd
  have hgp := gap_pos hd
  have h₁ : a * q x * gap 1 x ^ 2 ≤ Real.exp (-height a b q z) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp, h.log_identity hd]
    linarith [h.persistence hz hx']
  have hexp (t : ℝ) : Real.sqrt (Real.exp t) = Real.exp (t/2) := by
    rw [← Real.sqrt_sq (Real.exp_pos (t/2)).le, sq, ← Real.exp_add, add_halves]
  have h₂ := Real.sqrt_le_sqrt h₁
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul ha.le, Real.sqrt_sq hgp.le, hexp] at h₂
  have h₃ : dist y z ≤ 2 * gap 1 x := by
    have ht : R ≤ gap 1 z := div_le_self hg.le (by linarith [h.large])
    exact (mem_closedBall.mp hy).trans (ht.trans hg')
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr ha)]
  linarith [mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ Real.sqrt a * Real.sqrt (q x) by positivity)]

end Pinched

end DiskProof
end

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

/-- A uniform lower bound with a constant depending only on the curvature interval. -/
def CoarseLower : Prop :=
  ∀ a b : ℝ, 0 < b → b ≤ a → ∃ A : ℝ, 0 < A ∧
    ∀ q, smoothMetric q →
      (∀ x ∈ disk, -a ≤ curvature q x ∧ curvature q x ≤ -b) →
      ∀ x ∈ disk, 4 / gap 1 x ^ 2 ≤ A * q x

theorem no_escape {q : Plane → ℝ} (hq : smoothMetric q) {w : Plane → ℝ}
    (hc : ∀ x ∈ disk, ContinuousAt w x) {K d : ℝ} (hK : 0 < K) (hd : 0 < d)
    (hs : ∀ z ∈ disk, 0 ≤ w z → ∃ y ∈ disk, w z + d ≤ w y ∧
      ∀ x ∈ closedBall z (dist y z), x ∈ disk ∧
        Real.sqrt (q x) * dist y z ≤ K * Real.exp (-w z / 2)) :
    ∀ z ∈ disk, w z < 0 := by
  intro z hz
  by_contra! h
  let S := {x : Plane // x ∈ disk ∧ 0 ≤ w x}
  let f : S → S := fun x =>
    let H := hs x x.property.1 x.property.2
    ⟨H.choose, H.choose_spec.1, (add_nonneg x.property.2 hd.le).trans H.choose_spec.2.1⟩
  let v : ℕ → S := fun n => f^[n] ⟨z,hz,h⟩
  let u : ℕ → Plane := fun n => v n
  have he (n : ℕ) : u (n+1) = (f (v n)).val := by
    unfold u v
    rw [Function.iterate_succ_apply']
  have hu (n) : u n ∈ disk := (v n).property.1
  have hw (n) : w (u n) + d ≤ w (u (n+1)) := by
    rw [he n]
    exact (hs (v n) (v n).property.1 (v n).property.2).choose_spec.2.1
  have hp (n) : ∀ x ∈ closedBall (u n) (dist (u (n+1)) (u n)), x ∈ disk ∧
      Real.sqrt (q x) * dist (u (n+1)) (u n) ≤ K * Real.exp (-w (u n) / 2) := by
    rw [he n]
    exact (hs (v n) (v n).property.1 (v n).property.2).choose_spec.2.2
  have hr := regular_of_smooth hq
  have hC := chain_cost hr hu (w := fun n => w (u n)) hK hd hw hp
  obtain ⟨x,hx,hlim⟩ := hq.2.2 u hu hC
  have ht : Tendsto (fun n => w (u n)) atTop (𝓝 (w x)) :=
    (hc x hx).tendsto.comp (disk_tendsto hr hu hx hlim)
  have H : w x + d ≤ w x := le_of_tendsto_of_tendsto
    (ht.add (tendsto_const_nhds (x := d))) (ht.comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall hw)
  linarith

theorem height_neg {a b : ℝ} {q : Plane → ℝ} (h : Pinched a b q)
    (hq : smoothMetric q) : ∀ z ∈ disk, height a b q z < 0 := by
  have ha := h.apos
  have hL := h.factor_pos
  have hd : 0 < increment a b := by unfold increment; positivity
  have hc (x) (hx : x ∈ disk) : ContinuousAt (height a b q) x :=
    (((h.equation hx).1.continuousAt.div_const _).sub continuousAt_const).sub continuousAt_const
  exact no_escape hq hc (show 0 < 2 / Real.sqrt a by positivity) hd (fun _ hx => h.step hx)

theorem coarse_lower : CoarseLower := by
  intro a b hb hab
  have ha := hb.trans_le hab
  let C := ceiling a b
  let E := Real.exp (C - 4194304 * (16 + C))
  have he : 0 < E := Real.exp_pos _
  refine ⟨4 * a / E, by positivity, ?_⟩
  intro q hq hk x hx
  have h : Pinched a b q := ⟨hb,hab,regular_of_smooth hq,
    fun y hy => (hk y hy).1, fun y hy => (hk y hy).2⟩
  have hq' := h.reg.2 x hx
  have hg := gap_pos hx
  have h₁ : E ≤ a * q x * gap 1 x ^ 2 := by
    rw [← Real.log_le_log_iff he (by positivity), h.log_identity hx]
    unfold E C
    rw [Real.log_exp]
    have h₂ := height_neg h hq x hx
    unfold height at h₂
    linarith
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ he]
  linarith

end DiskProof
end

/-! Completeness yields the sharp model bound by comparison. The coarse bound already suffices for convergence. -/

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

/-- A common lower constant suffices, even when it is much worse than the curvature bound. -/
theorem convergence {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {q : ℕ → Plane → ℝ} {r : Plane → ℝ}
    (hq : ∀ n, Trapped a b (q n)) (hr : Trapped a b r)
    (hk : smoothLocalLimit (fun n => curvature (q n)) (curvature r)) :
    smoothLocalLimit q r := by
  have su : ∀ n, Smooth (q n) := fun n _ hx =>
    (hq n).reg.1.contDiffAt (diskOpen.mem_nhds hx)
  have sv : Smooth r := fun _ hx => hr.reg.1.contDiffAt (diskOpen.mem_nhds hx)
  have hj := (jets_iff_smooth (fun n => smooth_curvature (hq n).reg)
    (smooth_curvature hr.reg)).mpr hk
  exact (jets_iff_smooth su sv).mp (metric_jets ha hb hq hr hk hj)

/-- The analytic argument uses completeness only through the bound supplied here. -/
theorem reduction (lower : CoarseLower) :
    ∀ (a b : ℝ), 0 < b → b ≤ a →
    ∀ (q : ℕ → Plane → ℝ) (q₀ : Plane → ℝ),
      (∀ n, smoothMetric (q n)) → smoothMetric q₀ →
      (∀ n, ∀ x ∈ disk, -a ≤ curvature (q n) x ∧ curvature (q n) x ≤ -b) →
      (∀ x ∈ disk, -a ≤ curvature q₀ x ∧ curvature q₀ x ≤ -b) →
      smoothLocalLimit (fun n => curvature (q n)) (curvature q₀) →
      smoothLocalLimit q q₀ := by
  intro a b hb hab q r hq hr hqn hrn hk
  obtain ⟨A, hA, H⟩ := lower a b hb hab
  exact convergence hA hb (fun n => ⟨regular_of_smooth (hq n), fun x hx => (hqn n x hx).2,
    H _ (hq n) (hqn n)⟩)
    ⟨regular_of_smooth hr, fun x hx => (hrn x hx).2, H _ hr hrn⟩ hk

end DiskProof
end

open Set Filter Metric InnerProductSpace OMA.S_mo_472424
open scoped Topology ContDiff RealInnerProductSpace Laplacian
noncomputable section
namespace DiskProof

/-- The constant curvature reference metric on the disk. -/
def model (a : ℝ) (x : Plane) := 4 / (a * gap 1 x ^ 2)

theorem model_regular {a : ℝ} (ha : 0 < a) : Regular (model a) := by
  have hc : ContDiff ℝ ∞ (gap 1) :=
    contDiff_const.sub (contDiff_norm_sq (𝕜 := ℝ) (E := Plane))
  constructor
  · exact contDiffOn_const.div (contDiffOn_const.mul (hc.contDiffOn.pow 2))
      (fun x hx => (mul_pos ha (pow_pos (gap_pos hx) 2)).ne')
  · intro x hx
    exact div_pos (by norm_num) (mul_pos ha (pow_pos (gap_pos hx) 2))

theorem model_curvature {a : ℝ} (ha : 0 < a) {x : Plane} (hx : x ∈ disk) :
    curvature (model a) x = -a := by
  let c := fun _ : Plane => Real.log (4 / a)
  have hc : ContDiffAt ℝ 2 c x := contDiffAt_const
  have hb : ContDiffAt ℝ 2 ((2 : ℝ) • barrier 1) x :=
    (contDiffAt_const (c := (2 : ℝ))).mul (barrier_smooth hx)
  have he : (fun y => Real.log (model a y)) =ᶠ[𝓝 x] c - (2 : ℝ) • barrier 1 := by
    filter_upwards [diskOpen.eventually_mem hx] with y hy
    have hg := gap_pos hy
    simp only [model, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c, barrier]
    rw [← div_div, Real.log_div (by positivity) (by positivity), Real.log_pow]
    norm_num
  have H := lap_log (model_regular ha) hx
  rw [(laplacian_congr_nhds he).eq_of_nhds, hc.laplacian_sub hb, laplacian_smul (2 : ℝ) (barrier_smooth hx),
    lap_barrier hx, smul_eq_mul] at H
  have h₁ : Δ c x = 0 := by simp [c, laplacian_const]
  rw [h₁, one_pow, mul_one, neg_div] at H
  have hp := (model_regular ha).2 x hx
  have hm : a * model a x = 4 / gap 1 x ^ 2 := by
    unfold model
    have hg := gap_pos hx
    field_simp
  apply (mul_right_cancel₀ hp.ne')
  linarith

theorem ordered {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {q r : Plane → ℝ}
    (hq : Trapped a b q) (hr : Trapped a b r)
    (hk : ∀ x ∈ disk, curvature q x ≤ curvature r x) {x : Plane} (hx : x ∈ disk) :
    q x ≤ r x := by
  rw [← Real.log_le_log_iff (hq.reg.2 x hx) (hr.reg.2 x hx)]
  by_contra! h
  have he : 0 < diffLog q r x := sub_pos.mpr h
  obtain ⟨R,hR,δ,hδ,H⟩ := stability ha hb isCompact_singleton (singleton_subset_iff.mpr hx) he
  exact lt_irrefl _ (H q r hq hr (fun y hy =>
    (sub_nonpos.mpr (hk y (subdisk hR hy))).trans hδ.le) x rfl)

/-- The complete metric dominates the model with curvature $-a$. -/
theorem ahlfors_lower {a b : ℝ} {q : Plane → ℝ} (hb : 0 < b) (hab : b ≤ a)
    (hq : smoothMetric q)
    (hk : ∀ x ∈ disk, -a ≤ curvature q x ∧ curvature q x ≤ -b)
    {x : Plane} (hx : x ∈ disk) : 4 / (a * gap 1 x ^ 2) ≤ q x := by
  have ha := hb.trans_le hab
  obtain ⟨A, hA, H⟩ := coarse_lower a b hb hab
  have h₁ : Trapped (max a A) b (model a) := by
    refine ⟨model_regular ha, fun y hy => by rw [model_curvature ha hy]; linarith, ?_⟩
    intro y hy
    have hg := gap_pos hy
    calc
      _ = a * model a y := by unfold model; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) ((model_regular ha).2 y hy).le
  have h₂ : Trapped (max a A) b q :=
    ⟨regular_of_smooth hq, fun y hy => (hk y hy).2,
      fun y hy => (H q hq hk y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hq.2.1 y hy).le)⟩
  exact ordered (ha.trans_le (le_max_left _ _)) hb h₁ h₂
    (fun y hy => by rw [model_curvature ha hy]; exact (hk y hy).1) hx

end DiskProof
end

theorem OMA.P45proj_mo_472424.mainProof : type_of% @OMA.S_mo_472424.main :=
  DiskProof.reduction DiskProof.coarse_lower

theorem OMA.solution : OMA.R_mo_472424_R1.H2 := fun a b hb hba q q₀ h1 h2 h3 h4 h5 _ => OMA.P45proj_mo_472424.mainProof a b hb hba q q₀ h1 h2 h3 h4 h5
