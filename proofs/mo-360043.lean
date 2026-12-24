import OMAStatements.S_mo_360043
import Mathlib

namespace TubeBoundary

open Filter MeasureTheory Set OMA.S_mo_360043
open scoped ContDiff SchwartzMap InnerProductSpace Topology LineDeriv FourierTransform

noncomputable section

variable {n : ℕ} {C : Set (RealSpace n)} {f : ComplexSpace n → ℂ} {k : ℕ}

structure Hyp (C : Set (RealSpace n)) (f : ComplexSpace n → ℂ) (k : ℕ) : Prop where
  ne : C.Nonempty
  op : IsOpen C
  cvx : Convex ℝ C
  rad : RadialCone C
  an : AnalyticOnNhd ℂ f (tube C)
  bd : ∀ x y, y ∈ C → y ≠ 0 → ‖f (tubePoint x y)‖ ≤ 1 / ‖y‖ ^ k
  h0 : (0 : RealSpace n) ∉ C

def Dd (w : RealSpace n) (j : ℕ) (ψ : 𝓢(RealSpace n, ℂ)) : 𝓢(RealSpace n, ℂ) :=
  (fun χ : 𝓢(RealSpace n, ℂ) => ∂_{w} χ)^[j] ψ

def S1 (w : RealSpace n) (m : ℕ) (ψ : 𝓢(RealSpace n, ℂ)) : ℝ :=
  ∑ j ∈ Finset.range m, ∫ x, ‖Dd w j ψ x‖

def IsBV (C : Set (RealSpace n)) (f : ComplexSpace n → ℂ)
    (u : TemperedDistribution (RealSpace n) ℂ) : Prop :=
  ∀ φ : 𝓢(RealSpace n, ℂ), Tendsto (fun y => boundaryPairing f y φ) (𝓝[C] 0) (𝓝 (u φ))

def RapidOn (u : TemperedDistribution (RealSpace n) ℂ) (S V : Set (RealSpace n)) : Prop :=
  ∀ (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ), tsupport ψ ⊆ S →
    ∀ N : ℕ, ∃ M : ℝ, ∀ ξ ∈ V, (1 + ‖ξ‖) ^ N * ‖localizedFourier u ψ hψ ξ‖ ≤ M

theorem S1_nonneg (w : RealSpace n) (m : ℕ) (ψ : 𝓢(RealSpace n, ℂ)) : 0 ≤ S1 w m ψ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

theorem hcs_deriv {ψ : 𝓢(RealSpace n, ℂ)} (hψ : HasCompactSupport ψ) (w : RealSpace n) :
    HasCompactSupport (∂_{w} ψ : 𝓢(RealSpace n, ℂ)) :=
  hψ.of_isClosed_subset (isClosed_tsupport _) (SchwartzMap.tsupport_lineDerivOp_subset w ψ)

theorem Hyp.add_mem (h : Hyp C f k) {y v : RealSpace n} (hy : y ∈ C) (hv : v ∈ C) {s : ℝ}
    (hs : 0 ≤ s) : y + s • v ∈ C := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa using hy
  have h1 := h.cvx hy (h.rad v hv s hs) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  have h2 := h.rad _ h1 2 (by norm_num)
  have e : (2:ℝ) • ((1/2:ℝ) • y + (1/2:ℝ) • (s • v)) = y + s • v := by
    rw [smul_add, smul_smul, smul_smul]; norm_num
  rwa [e] at h2

theorem Hyp.neBot (h : Hyp C f k) : (𝓝[C] (0 : RealSpace n)).NeBot := by
  obtain ⟨v, hv⟩ := h.ne
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have ht : Tendsto (fun s : ℝ => s • v) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 ((0:ℝ) • v)) :=
      (continuous_id.smul continuous_const).tendsto _
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht (eventually_mem_nhdsWithin.mono fun s hs => h.rad v hv s hs)

theorem tube_mem_tube {x y : RealSpace n} (hy : y ∈ C) : tubePoint x y ∈ tube C := by
  have e : (WithLp.toLp 2 (fun j => (tubePoint x y j).im) : RealSpace n) = y := by
    ext j
    simp [tubePoint]
  change (WithLp.toLp 2 (fun j => (tubePoint x y j).im) : RealSpace n) ∈ C
  rwa [e]

theorem tube_continuous_tubePoint :
    Continuous (fun p : RealSpace n × RealSpace n => tubePoint p.1 p.2) := by
  unfold tubePoint
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fun_prop

theorem tube_continuousAt (han : AnalyticOnNhd ℂ f (tube C))
    {x y : RealSpace n} (hy : y ∈ C) : ContinuousAt (fun y' => f (tubePoint x y')) y :=
  ContinuousAt.comp (f := fun y' => tubePoint x y') (han _ (tube_mem_tube hy)).continuousAt
    (tube_continuous_tubePoint.comp (Continuous.prodMk_right x)).continuousAt

theorem tube_continuous (han : AnalyticOnNhd ℂ f (tube C))
    {y : RealSpace n} (hy : y ∈ C) : Continuous (fun x => f (tubePoint x y)) :=
  continuous_iff_continuousAt.2 fun _ =>
    ContinuousAt.comp (f := fun x' => tubePoint x' y) (han _ (tube_mem_tube hy)).continuousAt
      (tube_continuous_tubePoint.comp (Continuous.prodMk_left y)).continuousAt

theorem tube_eq_univ (hop : IsOpen C) (hrad : RadialCone C) (h0 : (0 : RealSpace n) ∈ C)
    (y : RealSpace n) : y ∈ C := by
  have ht : Tendsto (fun s : ℝ => s • y) (𝓝 0) (𝓝 ((0:ℝ) • y)) :=
    (continuous_id.smul continuous_const).tendsto _
  rw [zero_smul] at ht
  have h1 : ∀ᶠ s in 𝓝[>] (0:ℝ), s • y ∈ C :=
    (ht.eventually (hop.mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := (h1.and eventually_mem_nhdsWithin).exists
  have hs0' : (0:ℝ) < s := hs0
  have h2 := hrad _ hs s⁻¹ (inv_pos.2 hs0')
  rwa [inv_smul_smul₀ hs0'.ne'] at h2

theorem tube_tubePoint_line (x e : RealSpace n) (l : ℂ) :
    tubePoint x 0 + l • tubePoint e 0 = tubePoint (x + l.re • e) (l.im • e) := by
  ext j
  simp only [tubePoint, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_add, Complex.ofReal_mul]
  conv_lhs => rw [← Complex.re_add_im l]
  ring

theorem tube_norm_sphere {l : ℂ} {R : ℝ} (hl : ‖l‖ = R) :
    ‖l ^ 2 - (R : ℂ) ^ 2‖ = 2 * R * |l.im| := by
  have h1 : l ^ 2 - (R : ℂ) ^ 2 = l * (l - (starRingEnd ℂ) l) := by
    rw [mul_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hl]
    push_cast
    ring
  rw [h1, Complex.sub_conj, norm_mul, norm_mul, Complex.norm_I, mul_one, hl, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_two]
  ring

theorem tube_line_zero {h : ℂ → ℂ} (hk : k ≠ 0) (hh : Differentiable ℂ h)
    (hb : ∀ l : ℂ, l.im ≠ 0 → ‖h l‖ ≤ 1 / |l.im| ^ k) {r : ℝ} (hr : 0 < r) :
    h (r * Complex.I) = 0 := by
  have key : ∀ R : ℝ, r < R → ‖h (r * Complex.I)‖ ≤ (2 / R) ^ k := by
    intro R hR
    have hR0 : 0 < R := hr.trans hR
    have hg : Differentiable ℂ (fun l : ℂ => h l * (l ^ 2 - (R : ℂ) ^ 2) ^ k) :=
      hh.mul (((differentiable_id.pow 2).sub_const _).pow k)
    have hs : ∀ l ∈ frontier (Metric.ball (0:ℂ) R),
        ‖h l * (l ^ 2 - (R : ℂ) ^ 2) ^ k‖ ≤ (2 * R) ^ k := by
      intro l hl
      rw [frontier_ball (0:ℂ) hR0.ne', mem_sphere_zero_iff_norm] at hl
      rw [norm_mul, norm_pow, tube_norm_sphere hl]
      by_cases hi : l.im = 0
      · rw [hi, abs_zero, mul_zero, zero_pow hk, mul_zero]
        positivity
      · have hi' : 0 < |l.im| ^ k := pow_pos (abs_pos.2 hi) k
        have h1 := hb l hi
        rw [le_div_iff₀ hi'] at h1
        rw [mul_pow (2 * R)]
        calc ‖h l‖ * ((2 * R) ^ k * |l.im| ^ k) = (‖h l‖ * |l.im| ^ k) * (2 * R) ^ k := by ring
          _ ≤ 1 * (2 * R) ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (2 * R) ^ k := one_mul _
    have hm : (r * Complex.I : ℂ) ∈ closure (Metric.ball (0:ℂ) R) := by
      refine subset_closure ?_
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr]
      exact hR
    have h2 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hg.diffContOnCl hs hm
    have h3 : ((r * Complex.I : ℂ)) ^ 2 - (R : ℂ) ^ 2 = ((-(r ^ 2 + R ^ 2) : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]
      push_cast
      ring
    rw [norm_mul, norm_pow, h3, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)] at h2
    have h4 : (R ^ 2) ^ k ≤ (r ^ 2 + R ^ 2) ^ k :=
      pow_le_pow_left₀ (sq_nonneg R) (le_add_of_nonneg_left (sq_nonneg r)) k
    have h5 : ‖h (r * Complex.I)‖ * (R ^ 2) ^ k ≤ (2 * R) ^ k :=
      (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)).trans h2
    have h6 : (2 * R) ^ k = (2 / R) ^ k * (R ^ 2) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [h6] at h5
    exact le_of_mul_le_mul_right h5 (by positivity)
  have hlim : Tendsto (fun R : ℝ => (2 / R) ^ k) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_id (α := ℝ))).pow k
    rwa [zero_pow hk] at this
  have h7 : ‖h (r * Complex.I)‖ ≤ 0 :=
    ge_of_tendsto hlim ((eventually_gt_atTop r).mono key)
  exact norm_le_zero_iff.1 h7

theorem const_of_zero_mem (hn : 0 < n) (hop : IsOpen C) (hrad : RadialCone C)
    (han : AnalyticOnNhd ℂ f (tube C))
    (hbd : ∀ x y, y ∈ C → y ≠ 0 → ‖f (tubePoint x y)‖ ≤ 1 / ‖y‖ ^ k)
    (h0 : (0 : RealSpace n) ∈ C) : ∃ a : ℂ, ∀ x y, y ≠ 0 → f (tubePoint x y) = a := by
  have hC := tube_eq_univ hop hrad h0
  have hf : Differentiable ℂ f := fun z => (han z (hC _)).differentiableAt
  rcases eq_or_ne k 0 with rfl | hk
  · have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hb : ∀ x y, ‖f (tubePoint x y)‖ ≤ 1 := by
      intro x y
      have hcl : IsClosed {y : RealSpace n | ‖f (tubePoint x y)‖ ≤ 1} :=
        isClosed_le (continuous_iff_continuousAt.2 fun y' =>
          tube_continuousAt han (hC y')).norm continuous_const
      have hsub : ({0}ᶜ : Set (RealSpace n)) ⊆ {y : RealSpace n | ‖f (tubePoint x y)‖ ≤ 1} :=
        fun y' hy' => by simpa using hbd x y' (hC y') hy'
      exact hcl.closure_subset_iff.2 hsub (dense_compl_singleton (0 : RealSpace n) y)
    have hz : ∀ z : ComplexSpace n, ∃ x y, z = tubePoint x y := fun z =>
      ⟨WithLp.toLp 2 fun j => (z j).re, WithLp.toLp 2 fun j => (z j).im, by
        ext j
        simp only [tubePoint]
        rw [mul_comm, Complex.re_add_im]⟩
    refine ⟨f 0, fun x y _ => hf.apply_eq_apply_of_bounded
      (isBounded_iff_forall_norm_le.2 ⟨1, ?_⟩) _ _⟩
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, y, rfl⟩ := hz z
    exact hb x y
  · refine ⟨0, fun x y hy => ?_⟩
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hh : Differentiable ℂ (fun l : ℂ => f (tubePoint x 0 + l • tubePoint (‖y‖⁻¹ • y) 0)) :=
      hf.comp ((differentiable_id.smul_const _).const_add _)
    have hu : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
    have h1 := tube_line_zero hk hh (fun l hl => by
      have h2 := hbd (x + l.re • (‖y‖⁻¹ • y)) (l.im • (‖y‖⁻¹ • y)) (hC _)
        (smul_ne_zero hl (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)))
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at h2
      rw [tube_tubePoint_line]
      exact h2) hy0
    rw [tube_tubePoint_line] at h1
    have h3 : ((‖y‖ : ℂ) * Complex.I).re = 0 := by simp
    have h4 : ((‖y‖ : ℂ) * Complex.I).im = ‖y‖ := by simp
    rwa [h3, h4, zero_smul, add_zero, smul_inv_smul₀ hy0.ne'] at h1

theorem integrable_F (h : Hyp C f k) {y : RealSpace n} (hy : y ∈ C) (ψ : 𝓢(RealSpace n, ℂ)) :
    Integrable (fun x => f (tubePoint x y) * ψ x) := by
  have hy0 : y ≠ 0 := fun e => h.h0 (e ▸ hy)
  exact (SchwartzMap.integrable ψ).bdd_mul (tube_continuous h.an hy).aestronglyMeasurable
    (Eventually.of_forall fun x => h.bd x y hy hy0)

def deriv_L (n : ℕ) : RealSpace n →L[ℝ] ComplexSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 (fun j => (w j : ℂ))
      map_add' := fun a b => by
        ext j
        simp only [PiLp.add_apply, Complex.ofReal_add]
      map_smul' := fun c a => by
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
          Complex.real_smul] }

theorem deriv_L_apply (w : RealSpace n) (j : Fin n) : deriv_L n w j = (w j : ℂ) := rfl

theorem deriv_tp (x y : RealSpace n) : tubePoint x y = deriv_L n x + Complex.I • deriv_L n y := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, deriv_L_apply, smul_eq_mul]
  rfl

theorem deriv_line (x y w : RealSpace n) (c : ℂ) :
    tubePoint x y + c • deriv_L n w = tubePoint (x + c.re • w) (y + c.im • w) := by
  ext j
  simp only [deriv_tp, PiLp.add_apply, PiLp.smul_apply, deriv_L_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination (w j : ℂ) * (Complex.re_add_im c).symm

theorem deriv_mem (x : RealSpace n) {y : RealSpace n} (hy : y ∈ C) : tubePoint x y ∈ tube C := by
  have e : (WithLp.toLp 2 (fun j => (tubePoint x y j).im) : RealSpace n) = y := by
    ext j
    have : tubePoint x y j = (x j : ℂ) + Complex.I * (y j : ℂ) := rfl
    simp [this]
  change (WithLp.toLp 2 (fun j => (tubePoint x y j).im) : RealSpace n) ∈ C
  rwa [e]

theorem deriv_diff (h : Hyp C f k) (x : RealSpace n) {y : RealSpace n} (hy : y ∈ C) :
    HasFDerivAt f (fderiv ℂ f (tubePoint x y)) (tubePoint x y) :=
  (h.an _ (deriv_mem x hy)).differentiableAt.hasFDerivAt

theorem deriv_cont_tp (y : RealSpace n) : Continuous (fun x => tubePoint x y) := by
  simp only [deriv_tp]
  exact (deriv_L n).continuous.add continuous_const

theorem deriv_deriv_x (h : Hyp C f k) (x : RealSpace n) {y : RealSpace n} (hy : y ∈ C) :
    HasFDerivAt (fun x => f (tubePoint x y))
      (((fderiv ℂ f (tubePoint x y)).restrictScalars ℝ).comp (deriv_L n)) x := by
  have h1 : HasFDerivAt (fun x => tubePoint x y) (deriv_L n) x := by
    simp only [deriv_tp]
    exact (deriv_L n).hasFDerivAt.add_const _
  exact ((deriv_diff h x hy).restrictScalars ℝ).comp x h1

theorem deriv_deriv_t (h : Hyp C f k) (x y w : RealSpace n) (s : ℝ) (hy : y + s • w ∈ C) :
    HasDerivAt (fun t : ℝ => f (tubePoint x (y + t • w)))
      (Complex.I * fderiv ℂ f (tubePoint x (y + s • w)) (deriv_L n w)) s := by
  have h1 : HasDerivAt (fun t : ℝ => tubePoint x (y + t • w)) (Complex.I • deriv_L n w) s := by
    have e : (fun t : ℝ => tubePoint x (y + t • w)) =
        fun t : ℝ => tubePoint x y + t • (Complex.I • deriv_L n w) := by
      funext t
      rw [deriv_tp, deriv_tp, map_add, map_smul, smul_add, smul_comm Complex.I t, add_assoc]
    rw [e]
    have := ((hasDerivAt_id s).smul_const (Complex.I • deriv_L n w)).const_add (tubePoint x y)
    rwa [one_smul] at this
  have h2 := ((deriv_diff h x hy).restrictScalars ℝ).comp_hasDerivAt s h1
  refine h2.congr_deriv ?_
  rw [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]

theorem deriv_bound (h : Hyp C f k) {y : RealSpace n} (hy : y ∈ C) (w : RealSpace n) :
    ∃ ρ > (0:ℝ), ∃ K : ℝ, ∀ r : ℝ, |r| < ρ → y + r • w ∈ C ∧
      ∀ x, ‖fderiv ℂ f (tubePoint x (y + r • w)) (deriv_L n w)‖ ≤ K := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 fun e => h.h0 (e ▸ hy)
  have hc : Continuous (fun r : ℝ => y + r • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hO : IsOpen (C ∩ {z : RealSpace n | ‖y‖ / 2 < ‖z‖}) :=
    h.op.inter (isOpen_lt continuous_const continuous_norm)
  have hm : (0:ℝ) ∈ (fun r : ℝ => y + r • w) ⁻¹' (C ∩ {z : RealSpace n | ‖y‖ / 2 < ‖z‖}) := by
    change y + (0:ℝ) • w ∈ C ∩ {z : RealSpace n | ‖y‖ / 2 < ‖z‖}
    rw [zero_smul, add_zero]
    exact ⟨hy, half_lt_self hy0⟩
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 (hO.preimage hc) 0 hm
  have hin : ∀ r : ℝ, |r| < δ → y + r • w ∈ C ∧ ‖y‖ / 2 < ‖y + r • w‖ := fun r hr =>
    hδs (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])
  refine ⟨δ / 2, half_pos hδ, 1 / (‖y‖ / 2) ^ k / (δ / 2), fun r hr =>
    ⟨(hin r (hr.trans (half_lt_self hδ))).1, fun x => ?_⟩⟩
  have him : ∀ c ∈ Metric.closedBall (0:ℂ) (δ / 2), |r + c.im| < δ := by
    intro c hc
    rw [mem_closedBall_zero_iff] at hc
    have h1 := abs_add_le r c.im
    have h2 := (Complex.abs_im_le_norm c).trans hc
    linarith
  have hpt : ∀ c : ℂ, tubePoint x (y + r • w) + c • deriv_L n w =
      tubePoint (x + c.re • w) (y + (r + c.im) • w) := by
    intro c
    rw [deriv_line, add_smul, add_assoc]
  have hder : ∀ c ∈ Metric.closedBall (0:ℂ) (δ / 2),
      HasDerivAt (fun c : ℂ => f (tubePoint x (y + r • w) + c • deriv_L n w))
        (fderiv ℂ f (tubePoint x (y + r • w) + c • deriv_L n w) (deriv_L n w)) c := by
    intro c hc
    have h1 : HasDerivAt (fun c : ℂ => tubePoint x (y + r • w) + c • deriv_L n w)
        (deriv_L n w) c := by
      have := ((hasDerivAt_id c).smul_const (deriv_L n w)).const_add (tubePoint x (y + r • w))
      rwa [one_smul] at this
    have h2 := deriv_diff h (x + c.re • w) (hin _ (him c hc)).1
    rw [← hpt c] at h2
    exact h2.comp_hasDerivAt c h1
  have hdc : DiffContOnCl ℂ (fun c : ℂ => f (tubePoint x (y + r • w) + c • deriv_L n w))
      (Metric.ball 0 (δ / 2)) :=
    DifferentiableOn.diffContOnCl_ball (U := Metric.closedBall (0:ℂ) (δ / 2))
      (fun c hc => (hder c hc).differentiableAt.differentiableWithinAt) subset_rfl
  have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hδ) hdc
    (C := 1 / (‖y‖ / 2) ^ k) (fun c hc => by
      have hc' := him c (Metric.sphere_subset_closedBall hc)
      obtain ⟨h1, h2⟩ := hin _ hc'
      rw [hpt c]
      refine (h.bd _ _ h1 fun e => h.h0 (e ▸ h1)).trans ?_
      exact one_div_le_one_div_of_le (pow_pos (half_pos hy0) k)
        (pow_le_pow_left₀ (half_pos hy0).le h2.le k))
  rw [(hder 0 (Metric.mem_closedBall_self (half_pos hδ).le)).deriv, zero_smul, add_zero] at key
  exact key

theorem hasDerivAt_F (h : Hyp C f k) (y w : RealSpace n) (s : ℝ) (hy : y + s • w ∈ C)
    (ψ : 𝓢(RealSpace n, ℂ)) :
    HasDerivAt (fun t : ℝ => boundaryPairing f (y + t • w) ψ)
      (-Complex.I * boundaryPairing f (y + s • w) (∂_{w} ψ)) s := by
  obtain ⟨ρ, hρ, K, hK⟩ := deriv_bound h hy w
  have hK' : ∀ t ∈ Metric.ball s ρ, y + t • w ∈ C ∧
      ∀ x, ‖fderiv ℂ f (tubePoint x (y + t • w)) (deriv_L n w)‖ ≤ K := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have e : y + s • w + (t - s) • w = y + t • w := by
      rw [add_assoc, ← add_smul, add_sub_cancel]
    have := hK (t - s) ht
    rwa [e] at this
  have hG : Continuous (fun x => fderiv ℂ f (tubePoint x (y + s • w)) (deriv_L n w)) :=
    (h.an.fderiv.continuousOn.comp_continuous (deriv_cont_tp _)
      fun x => deriv_mem x hy).clm_apply continuous_const
  have hψi : Integrable (fun x => ψ x) := ψ.integrable
  obtain ⟨hi, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (RealSpace n)))
    (F := fun (t : ℝ) x => f (tubePoint x (y + t • w)) * ψ x)
    (F' := fun (t : ℝ) x =>
      Complex.I * fderiv ℂ f (tubePoint x (y + t • w)) (deriv_L n w) * ψ x)
    (bound := fun x => K * ‖ψ x‖) (x₀ := s) (Metric.ball_mem_nhds s hρ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds s hρ) fun t ht =>
      (integrable_F h (hK' t ht).1 ψ).aestronglyMeasurable)
    (integrable_F h hy ψ)
    ((continuous_const.mul hG).mul ψ.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x t ht => by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_right ((hK' t ht).2 x) (norm_nonneg _))
    (hψi.norm.const_mul K)
    (Eventually.of_forall fun x t ht => (deriv_deriv_t h x y w t (hK' t ht).1).mul_const (ψ x))
  refine hd.congr_deriv ?_
  have hfd : ∀ x, fderiv ℝ (fun x => f (tubePoint x (y + s • w))) x w =
      fderiv ℂ f (tubePoint x (y + s • w)) (deriv_L n w) := fun x => by
    rw [(deriv_deriv_x h x hy).fderiv]
    rfl
  have hi' : Integrable (fun x =>
      fderiv ℝ (fun x => f (tubePoint x (y + s • w))) x w * ψ x) := by
    refine (hi.const_mul (-Complex.I)).congr (Eventually.of_forall fun x => ?_)
    simp only [hfd]
    linear_combination (-(fderiv ℂ f (tubePoint x (y + s • w)) (deriv_L n w) * ψ x)) *
      Complex.I_mul_I
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (RealSpace n)))
    (f := fun x => f (tubePoint x (y + s • w))) (g := fun x => ψ x) (v := w) hi'
    (integrable_F h hy (∂_{w} ψ)) (integrable_F h hy ψ)
    (fun x _ => (deriv_deriv_x h x hy).differentiableAt)
    (fun x _ => ψ.differentiableAt)
  have e1 : boundaryPairing f (y + s • w) (∂_{w} ψ) =
      ∫ x, f (tubePoint x (y + s • w)) * fderiv ℝ (fun x => ψ x) x w := rfl
  rw [e1, key, neg_mul_neg, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hfd]
  ring

theorem tendsto_L1 (h : Hyp C f k) {y₀ : RealSpace n} (hy : y₀ ∈ C) (ψ : 𝓢(RealSpace n, ℂ)) :
    Tendsto (fun y => ∫ x, ‖f (tubePoint x y) - f (tubePoint x y₀)‖ * ‖ψ x‖)
      (𝓝 y₀) (𝓝 0) := by
  have hy0 : 0 < ‖y₀‖ := norm_pos_iff.2 fun e => h.h0 (e ▸ hy)
  have hC : ∀ᶠ y in 𝓝 y₀, y ∈ C := h.op.mem_nhds hy
  have hN : ∀ᶠ y in 𝓝 y₀, ‖y₀‖ / 2 < ‖y‖ :=
    continuous_norm.continuousAt.eventually (lt_mem_nhds (half_lt_self hy0))
  have hb : ∀ y ∈ C, ‖y₀‖ / 2 < ‖y‖ → ∀ x, ‖f (tubePoint x y)‖ ≤ 1 / (‖y₀‖ / 2) ^ k := by
    intro y hyC hy2 x
    have hy1 : y ≠ 0 := norm_pos_iff.1 ((half_pos hy0).trans hy2)
    exact (h.bd x y hyC hy1).trans (one_div_le_one_div_of_le (pow_pos (half_pos hy0) k)
      (pow_le_pow_left₀ (half_pos hy0).le hy2.le k))
  have key := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := 𝓝 y₀)
    (F := fun y x => ‖f (tubePoint x y) - f (tubePoint x y₀)‖ * ‖ψ x‖) (f := fun _ => (0:ℝ))
    (fun x => (1 / (‖y₀‖ / 2) ^ k + 1 / (‖y₀‖ / 2) ^ k) * ‖ψ x‖)
    (hC.mono fun y hyC => (((tube_continuous h.an hyC).sub (tube_continuous h.an hy)).norm.mul
      ψ.continuous.norm).aestronglyMeasurable)
    ((hC.and hN).mono fun y hyC => Eventually.of_forall fun x => by
      rw [norm_mul, norm_norm, norm_norm]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
        (add_le_add (hb y hyC.1 hyC.2 x) (hb y₀ hy (half_lt_self hy0) x))) (norm_nonneg _))
    ((SchwartzMap.integrable ψ).norm.const_mul _)
    (Eventually.of_forall fun x => by
      have h1 : Tendsto (fun y => f (tubePoint x y)) (𝓝 y₀) (𝓝 (f (tubePoint x y₀))) :=
        tube_continuousAt h.an hy
      have h2 := ((h1.sub_const (f (tubePoint x y₀))).norm).mul_const ‖ψ x‖
      rwa [sub_self, norm_zero, zero_mul] at h2)
  rwa [integral_zero] at key

theorem exists_dir (h : Hyp C f k) :
    ∃ v ∈ C, ∃ c > (0:ℝ), ∀ y ∈ C, ∀ s : ℝ, 0 ≤ s → c * s ≤ ‖y + s • v‖ := by
  obtain ⟨l, hl⟩ := geometric_hahn_banach_open_point h.cvx h.op h.h0
  obtain ⟨v, hv⟩ := h.ne
  simp only [map_zero] at hl
  have hv' := hl v hv
  have hn : 0 < ‖l‖ := norm_pos_iff.2 (by rintro rfl; simp at hv')
  refine ⟨v, hv, -l v / ‖l‖, div_pos (by linarith) hn, fun y hy s hs => ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  have h1 := l.le_opNorm (y + s • v)
  rw [Real.norm_eq_abs] at h1
  have h2 := (neg_le_abs _).trans h1
  rw [map_add, map_smul, smul_eq_mul] at h2
  have := hl y hy
  nlinarith

theorem bv_taylor (g : ℕ → ℝ → ℂ) (s t : ℝ)
    (hd : ∀ j, HasDerivAt (g j) (-Complex.I * g (j + 1) t) t) (m : ℕ) :
    HasDerivAt (fun r : ℝ => ∑ j ∈ Finset.range (m + 1),
        (-Complex.I) ^ j / (j.factorial : ℂ) * (((s - r : ℝ) : ℂ) ^ j * g j r))
      ((-Complex.I) ^ (m + 1) / (m.factorial : ℂ) * (((s - t : ℝ) : ℂ) ^ m * g (m + 1) t)) t := by
  have hl : HasDerivAt (fun r : ℝ => ((s - r : ℝ) : ℂ)) (-1) t := by
    have := ((hasDerivAt_id t).const_sub s).ofReal_comp
    simpa using this
  induction m with
  | zero => simpa using hd 0
  | succ m ih =>
    have h1 := ((hl.pow (m + 1)).mul (hd (m + 1))).const_mul
      ((-Complex.I) ^ (m + 1) / ((m + 1).factorial : ℂ))
    refine ((ih.add h1).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
    · exact Finset.sum_range_succ _ _
    · have h2 : ((m + 1).factorial : ℂ) = ((m : ℂ) + 1) * m.factorial := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have h3 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
      have h4 : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
      rw [h2, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      generalize ((s - t : ℝ) : ℂ) = z
      field_simp
      ring

theorem bv_coeff (i j : ℕ) : ‖(-Complex.I) ^ i / (j.factorial : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_pow, norm_neg, Complex.norm_I, one_pow, Complex.norm_natCast]
  exact div_le_one_of_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos j)) (Nat.cast_nonneg _)

theorem scalar_reg (k : ℕ) (g : ℕ → ℝ → ℂ) (A : ℕ → ℝ)
    (hd : ∀ j, ∀ s ∈ Ioc (0:ℝ) 1, HasDerivAt (g j) (-Complex.I * g (j + 1) s) s)
    (hb : ∀ j, ∀ s ∈ Ioc (0:ℝ) 1, ‖g j s‖ ≤ A j / s ^ k) :
    ∀ s ∈ Ioc (0:ℝ) 1, ‖g 0 s‖ ≤ ∑ j ∈ Finset.range (k + 2), A j := by
  intro s hs
  have h01 : ∀ t ∈ Icc s 1, t ∈ Ioc (0:ℝ) 1 := fun t ht => ⟨hs.1.trans_le ht.1, ht.2⟩
  have hb1 : ∀ j, ‖g j 1‖ ≤ A j := fun j => by
    have := hb j 1 ⟨one_pos, le_rfl⟩
    rwa [one_pow, div_one] at this
  have hA : ∀ j, 0 ≤ A j := fun j => (norm_nonneg _).trans (hb1 j)
  have hP := norm_image_sub_le_of_norm_deriv_le_segment' (C := A (k + 1))
    (fun t ht => (bv_taylor g s t (fun j => hd j t (h01 t ht)) k).hasDerivWithinAt)
    (fun t ht => by
      have ht' : t ∈ Ioc (0:ℝ) 1 := h01 t (Ico_subset_Icc_self ht)
      have hz : ‖((s - t : ℝ) : ℂ) ^ k‖ ≤ t ^ k := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) k
        · linarith [hs.1]
        · linarith [ht.1, ht'.1]
      have hk : 0 < t ^ k := pow_pos ht'.1 k
      rw [norm_mul, norm_mul]
      calc _ ≤ 1 * (t ^ k * (A (k + 1) / t ^ k)) :=
            mul_le_mul (bv_coeff _ _) (mul_le_mul hz (hb _ t ht') (norm_nonneg _) hk.le)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
        _ = A (k + 1) := by rw [one_mul, mul_div_cancel₀ _ hk.ne'])
    1 (right_mem_Icc.2 hs.2)
  have e0 : ∑ j ∈ Finset.range (k + 1),
      (-Complex.I) ^ j / (j.factorial : ℂ) * (((s - s : ℝ) : ℂ) ^ j * g j s) = g 0 s := by
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => ?_]
    · simp
    · rw [sub_self, Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero j), zero_mul, mul_zero]
  have e1 : ‖∑ j ∈ Finset.range (k + 1),
      (-Complex.I) ^ j / (j.factorial : ℂ) * (((s - 1 : ℝ) : ℂ) ^ j * g j 1)‖
        ≤ ∑ j ∈ Finset.range (k + 1), A j := by
    refine norm_sum_le_of_le _ fun j _ => ?_
    have hz : ‖((s - 1 : ℝ) : ℂ) ^ j‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      refine pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
      · linarith [hs.1]
      · linarith [hs.2]
    rw [norm_mul, norm_mul]
    calc _ ≤ 1 * (1 * A j) :=
          mul_le_mul (bv_coeff _ _) (mul_le_mul hz (hb1 j) (norm_nonneg _) zero_le_one)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = A j := by rw [one_mul, one_mul]
  rw [e0] at hP
  have h2 := norm_sub_norm_le (g 0 s) (∑ j ∈ Finset.range (k + 1),
    (-Complex.I) ^ j / (j.factorial : ℂ) * (((s - 1 : ℝ) : ℂ) ^ j * g j 1))
  rw [norm_sub_rev] at h2
  have h3 : A (k + 1) * (1 - s) ≤ A (k + 1) :=
    mul_le_of_le_one_right (hA _) (by linarith [hs.1])
  rw [Finset.sum_range_succ]
  linarith

theorem bv_norm_le (h : Hyp C f k) {y : RealSpace n} (hy : y ∈ C) {r : ℝ} (hr : 0 < r)
    (hry : r ≤ ‖y‖) (ψ : 𝓢(RealSpace n, ℂ)) :
    ‖boundaryPairing f y ψ‖ ≤ 1 / r ^ k * ∫ x, ‖ψ x‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (ψ.integrable.norm.const_mul _)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ((h.bd x y hy ?_).trans ?_) (norm_nonneg _)
  · exact norm_pos_iff.1 (hr.trans_le hry)
  · exact one_div_le_one_div_of_le (pow_pos hr k) (pow_le_pow_left₀ hr.le hry k)

theorem unif_bound (h : Hyp C f k) :
    ∃ v ∈ C, ∃ A : ℝ, 0 ≤ A ∧ ∀ y ∈ C, ∀ ψ : 𝓢(RealSpace n, ℂ),
      ‖boundaryPairing f y ψ‖ ≤ A * S1 v (k + 2) ψ := by
  obtain ⟨v, hv, c, hc, hcs⟩ := exists_dir h
  refine ⟨v, hv, 1 / c ^ k, by positivity, fun y hy ψ => ?_⟩
  obtain ⟨s, hs, hsC⟩ : ∃ s ∈ Ioc (0:ℝ) 1, y - s • v ∈ C := by
    have ht : Tendsto (fun s : ℝ => y - s • v) (𝓝[>] 0) (𝓝 y) := by
      have h1 : Tendsto (fun s : ℝ => y - s • v) (𝓝 0) (𝓝 (y - (0:ℝ) • v)) :=
        (continuous_const.sub (continuous_id.smul continuous_const)).tendsto _
      rw [zero_smul, sub_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    obtain ⟨s, h1, h2⟩ := ((ht.eventually (h.op.mem_nhds hy)).and
      (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
    exact ⟨s, h2, h1⟩
  have hr : ‖boundaryPairing f (y - s • v + s • v) (Dd v 0 ψ)‖
      ≤ ∑ j ∈ Finset.range (k + 2), 1 / c ^ k * ∫ x, ‖Dd v j ψ x‖ :=
    scalar_reg k (fun j t => boundaryPairing f (y - s • v + t • v) (Dd v j ψ))
      (fun j => 1 / c ^ k * ∫ x, ‖Dd v j ψ x‖)
      (fun j t ht => by
        have h1 := hasDerivAt_F h (y - s • v) v t (h.add_mem hsC hv ht.1.le) (Dd v j ψ)
        have e : (∂_{v} (Dd v j ψ) : 𝓢(RealSpace n, ℂ)) = Dd v (j + 1) ψ :=
          (Function.iterate_succ_apply' _ _ _).symm
        rwa [e] at h1)
      (fun j t ht => by
        refine (bv_norm_le h (h.add_mem hsC hv ht.1.le) (mul_pos hc ht.1)
          (hcs _ hsC t ht.1.le) _).trans_eq ?_
        rw [mul_pow, one_div_mul_eq_div, one_div_mul_eq_div, div_div]) s hs
  rw [sub_add_cancel, ← Finset.mul_sum] at hr
  exact hr

theorem lip_F (h : Hyp C f k) {v : RealSpace n} (hv : v ∈ C) {A : ℝ}
    (hA : ∀ y ∈ C, ∀ ψ : 𝓢(RealSpace n, ℂ), ‖boundaryPairing f y ψ‖ ≤ A * S1 v (k + 2) ψ)
    {y : RealSpace n} (hy : y ∈ C) {s : ℝ} (hs : 0 ≤ s) (ψ : 𝓢(RealSpace n, ℂ)) :
    ‖boundaryPairing f (y + s • v) ψ - boundaryPairing f y ψ‖
      ≤ A * S1 v (k + 2) (∂_{v} ψ) * s := by
  have hd : ∀ t ∈ Icc (0:ℝ) s, HasDerivWithinAt (fun t : ℝ => boundaryPairing f (y + t • v) ψ)
      (-Complex.I * boundaryPairing f (y + t • v) (∂_{v} ψ)) (Icc 0 s) t := fun t ht =>
    (hasDerivAt_F h y v t (h.add_mem hy hv ht.1) ψ).hasDerivWithinAt
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd (C := A * S1 v (k + 2) (∂_{v} ψ))
    (fun t ht => by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact hA _ (h.add_mem hy hv ht.1) _) s (right_mem_Icc.2 hs)
  simpa using this

theorem bv_bp_add_smul (h : Hyp C f k) {y : RealSpace n} (hy : y ∈ C)
    (P Q : 𝓢(RealSpace n, ℂ)) (c : ℂ) :
    boundaryPairing f y (P + c • Q) = boundaryPairing f y P + c * boundaryPairing f y Q := by
  unfold boundaryPairing
  rw [← integral_const_mul,
    ← integral_add (integrable_F h hy P) ((integrable_F h hy Q).const_mul c)]
  congr 1
  ext x
  change f (tubePoint x y) * (P x + c * Q x) = _
  ring

theorem bv_cont (h : Hyp C f k) {y₀ : RealSpace n} (hy : y₀ ∈ C) (φ : 𝓢(RealSpace n, ℂ)) :
    Tendsto (fun y => boundaryPairing f y φ) (𝓝 y₀) (𝓝 (boundaryPairing f y₀ φ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_L1 h hy φ)
  filter_upwards [h.op.mem_nhds hy] with y hyC
  unfold boundaryPairing
  rw [← integral_sub (integrable_F h hyC φ) (integrable_F h hy φ)]
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun x => ?_))
  change ‖f (tubePoint x y) * φ x - f (tubePoint x y₀) * φ x‖ = _
  rw [← sub_mul, norm_mul]

theorem bv_lim (h : Hyp C f k) {v : RealSpace n} (hv : v ∈ C) (φ : 𝓢(RealSpace n, ℂ)) {B : ℝ}
    (hB : 0 ≤ B) (hL : ∀ y ∈ C, ∀ s : ℝ, 0 ≤ s →
      ‖boundaryPairing f (y + s • v) φ - boundaryPairing f y φ‖ ≤ B * s) :
    ∃ l : ℂ, Tendsto (fun y => boundaryPairing f y φ) (𝓝[C] 0) (𝓝 l) := by
  have := h.neBot
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨s, hs, hBs⟩ : ∃ s : ℝ, 0 < s ∧ B * s ≤ ε / 4 := by
    refine ⟨ε / (4 * (B + 1)), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have ht : Tendsto (fun y : RealSpace n => y + s • v) (𝓝[C] 0) (𝓝 (s • v)) := by
    have h1 : Tendsto (fun y : RealSpace n => y + s • v) (𝓝 0) (𝓝 (0 + s • v)) :=
      (continuous_id.add continuous_const).tendsto _
    rw [zero_add] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ y in 𝓝[C] (0 : RealSpace n),
      dist (boundaryPairing f (y + s • v) φ) (boundaryPairing f (s • v) φ) < ε / 4 :=
    Metric.tendsto_nhds.1 ((bv_cont h (h.rad v hv s hs) φ).comp ht) (ε / 4) (by linarith)
  refine ⟨_, image_mem_map (inter_mem he self_mem_nhdsWithin), ?_⟩
  rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩ _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
  have e1 := hL y hy2 s hs.le
  have e2 := hL z hz2 s hs.le
  rw [← dist_eq_norm] at e1 e2
  rw [dist_comm] at e1
  rw [Set.mem_ofPred_eq] at hy1 hz1
  have t1 := dist_triangle4 (boundaryPairing f y φ) (boundaryPairing f (y + s • v) φ)
    (boundaryPairing f (z + s • v) φ) (boundaryPairing f z φ)
  have t2 := dist_triangle_right (boundaryPairing f (y + s • v) φ)
    (boundaryPairing f (z + s • v) φ) (boundaryPairing f (s • v) φ)
  linarith

theorem bv_S1_cont (v : RealSpace n) (m : ℕ) :
    Continuous (fun ψ : 𝓢(RealSpace n, ℂ) => S1 v m ψ) := by
  unfold S1
  refine continuous_finsetSum _ fun j _ => ?_
  have h1 : Continuous (fun ψ : 𝓢(RealSpace n, ℂ) => Dd v j ψ) :=
    (LineDeriv.lineDerivOpCLM ℂ 𝓢(RealSpace n, ℂ) v).continuous.iterate j
  have h2 : Continuous (fun ψ : 𝓢(RealSpace n, ℂ) => ‖(Dd v j ψ).toLp 1 volume‖) :=
    (SchwartzMap.continuous_toLp.comp h1).norm
  simpa only [SchwartzMap.norm_toLp_one] using h2

theorem bv_S1_zero (v : RealSpace n) (m : ℕ) : S1 v m (0 : 𝓢(RealSpace n, ℂ)) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : Dd v j (0 : 𝓢(RealSpace n, ℂ)) = 0 :=
    Function.iterate_fixed (LineDeriv.lineDerivOp_zero v) j
  rw [h1]
  exact (integral_congr_ae (Eventually.of_forall fun _ => norm_zero)).trans (integral_zero _ _)

theorem exists_u (h : Hyp C f k) :
    ∃ u : TemperedDistribution (RealSpace n) ℂ, IsBV C f u := by
  obtain ⟨v, hv, A, hA, hb⟩ := unif_bound h
  have := h.neBot
  choose U hU using fun φ : 𝓢(RealSpace n, ℂ) =>
    bv_lim h hv φ (mul_nonneg hA (S1_nonneg v (k + 2) (∂_{v} φ)))
      (fun y hy s hs => lip_F h hv hb hy hs φ)
  have hadd : ∀ (c : ℂ) (P Q : 𝓢(RealSpace n, ℂ)), U (P + c • Q) = U P + c * U Q :=
    fun c P Q => tendsto_nhds_unique_of_eventuallyEq (hU _)
      ((hU P).add ((hU Q).const_mul c))
      (eventually_mem_nhdsWithin.mono fun y hy => bv_bp_add_smul h hy P Q c)
  have hle : ∀ φ, ‖U φ‖ ≤ A * S1 v (k + 2) φ := fun φ =>
    le_of_tendsto (hU φ).norm (eventually_mem_nhdsWithin.mono fun y hy => hb y hy φ)
  have h0 : U 0 = 0 := by
    have h1 := hle 0
    rw [bv_S1_zero, mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  let L : 𝓢(RealSpace n, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := U
      map_add' := fun P Q => by
        have h1 := hadd 1 P Q
        rwa [one_smul, one_mul] at h1
      map_smul' := fun c Q => by
        have h1 := hadd c 0 Q
        rwa [zero_add, h0, zero_add] at h1 }
  have hL : Continuous L := by
    refine continuous_of_tendsto_nhds_zero L ?_
    have h1 : Tendsto (fun φ : 𝓢(RealSpace n, ℂ) => A * S1 v (k + 2) φ) (𝓝 0) (𝓝 0) := by
      have h2 := ((bv_S1_cont v (k + 2)).const_mul A).tendsto (0 : 𝓢(RealSpace n, ℂ))
      rwa [bv_S1_zero, mul_zero] at h2
    exact squeeze_zero_norm hle h1
  exact ⟨ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ ⟨L, hL⟩, hU⟩

theorem test_mod_apply (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ) (ξ x : RealSpace n) :
    modulatedTest ψ hψ ξ x = ψ x * fourierPhase ξ x := rfl

theorem test_norm_phase (ξ x : RealSpace n) : ‖fourierPhase ξ x‖ = 1 := by
  have e : -2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, x⟫_ℝ : ℂ)
      = ((-2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [fourierPhase, e, Complex.norm_exp_ofReal_mul_I]

theorem test_norm_mod (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ) (ξ x : RealSpace n) :
    ‖modulatedTest ψ hψ ξ x‖ = ‖ψ x‖ := by
  rw [test_mod_apply, norm_mul, test_norm_phase, mul_one]

theorem test_phase_deriv (ξ x : RealSpace n) :
    HasFDerivAt (fourierPhase ξ)
      (fourierPhase ξ x • ((-2 * (Real.pi : ℂ) * Complex.I) •
        (Complex.ofRealCLM.comp (innerSL ℝ ξ)))) x := by
  have h1 : HasFDerivAt (fun x : RealSpace n => ((⟪ξ, x⟫_ℝ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ ξ)) x :=
    (Complex.ofRealCLM.comp (innerSL ℝ ξ)).hasFDerivAt
  exact (h1.const_mul _).cexp

theorem deriv_mod (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ) (w ξ : RealSpace n) :
    (∂_{w} (modulatedTest ψ hψ ξ) : 𝓢(RealSpace n, ℂ)) =
      modulatedTest (∂_{w} ψ) (hcs_deriv hψ w) ξ
        + (-2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)) • modulatedTest ψ hψ ξ := by
  ext x
  have h : HasFDerivAt (modulatedTest ψ hψ ξ : RealSpace n → ℂ)
      (ψ x • (fourierPhase ξ x • ((-2 * (Real.pi : ℂ) * Complex.I) •
        (Complex.ofRealCLM.comp (innerSL ℝ ξ)))) + fourierPhase ξ x • fderiv ℝ ψ x) x :=
    (ψ.differentiableAt (x := x)).hasFDerivAt.mul (test_phase_deriv ξ x)
  have hw : (Complex.ofRealCLM.comp (innerSL ℝ ξ)) w = ((⟪ξ, w⟫_ℝ : ℝ) : ℂ) := rfl
  change (∂_{w} (modulatedTest ψ hψ ξ) : 𝓢(RealSpace n, ℂ)) x =
    (∂_{w} ψ : 𝓢(RealSpace n, ℂ)) x * fourierPhase ξ x
      + (-2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)) * (ψ x * fourierPhase ξ x)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, h.fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  simp only [add_apply, smul_apply, hw, smul_eq_mul]
  ring

theorem test_Dd_succ (w : RealSpace n) (j : ℕ) (ψ : 𝓢(RealSpace n, ℂ)) :
    Dd w (j + 1) ψ = Dd w j (∂_{w} ψ) := rfl

theorem test_Dd_add_smul (w : RealSpace n) (j : ℕ) (c : ℂ) :
    ∀ P Q : 𝓢(RealSpace n, ℂ), Dd w j (P + c • Q) = Dd w j P + c • Dd w j Q := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    intro P Q
    rw [test_Dd_succ, test_Dd_succ, test_Dd_succ, LineDeriv.lineDerivOp_add,
      LineDeriv.lineDerivOp_smul, ih]

theorem test_norm_coef (ξ w : RealSpace n) :
    ‖-2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)‖ ≤ 2 * Real.pi * ‖w‖ * ‖ξ‖ := by
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, mul_one, mul_assoc _ ‖w‖,
    mul_comm ‖w‖]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm ξ w) (by positivity)

theorem test_iter (w : RealSpace n) (j : ℕ) :
    ∀ (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ), ∃ B : ℝ, 0 ≤ B ∧
      ∀ ξ, ∫ x, ‖Dd w j (modulatedTest ψ hψ ξ) x‖ ≤ B * (1 + ‖ξ‖) ^ j := by
  induction j with
  | zero =>
    intro ψ hψ
    refine ⟨∫ x, ‖ψ x‖, integral_nonneg fun _ => norm_nonneg _, fun ξ => ?_⟩
    rw [pow_zero, mul_one]
    exact (integral_congr_ae (Eventually.of_forall fun x => test_norm_mod ψ hψ ξ x)).le
  | succ j ih =>
    intro ψ hψ
    obtain ⟨B1, h1, H1⟩ := ih (∂_{w} ψ) (hcs_deriv hψ w)
    obtain ⟨B2, h2, H2⟩ := ih ψ hψ
    have hp : 0 ≤ 2 * Real.pi * ‖w‖ := by positivity
    refine ⟨B1 + 2 * Real.pi * ‖w‖ * B2, add_nonneg h1 (mul_nonneg hp h2), fun ξ => ?_⟩
    set P := Dd w j (modulatedTest (∂_{w} ψ) (hcs_deriv hψ w) ξ)
    set Q := Dd w j (modulatedTest ψ hψ ξ)
    set c : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)
    have e : Dd w (j + 1) (modulatedTest ψ hψ ξ) = P + c • Q := by
      rw [test_Dd_succ, deriv_mod, test_Dd_add_smul]
    have hPi : Integrable (fun x => ‖P x‖) := P.integrable.norm
    have hQi : Integrable (fun x => ‖c‖ * ‖Q x‖) := Q.integrable.norm.const_mul _
    have hle : ∫ x, ‖(P + c • Q) x‖ ≤ (∫ x, ‖P x‖) + ‖c‖ * ∫ x, ‖Q x‖ := by
      rw [← integral_const_mul, ← integral_add hPi hQi]
      refine integral_mono (P + c • Q).integrable.norm (hPi.add hQi) fun x => ?_
      change ‖P x + c • Q x‖ ≤ ‖P x‖ + ‖c‖ * ‖Q x‖
      exact (norm_add_le _ _).trans (by rw [norm_smul])
    rw [e]
    have hX : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
    have t1 : B1 * (1 + ‖ξ‖) ^ j ≤ B1 * (1 + ‖ξ‖) ^ (j + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (Nat.le_succ j)) h1
    have hc' : ‖c‖ ≤ 2 * Real.pi * ‖w‖ * (1 + ‖ξ‖) :=
      (test_norm_coef ξ w).trans (mul_le_mul_of_nonneg_left (by linarith) hp)
    have t2 : ‖c‖ * ∫ x, ‖Q x‖ ≤
        2 * Real.pi * ‖w‖ * (1 + ‖ξ‖) * (B2 * (1 + ‖ξ‖) ^ j) :=
      mul_le_mul hc' (H2 ξ) (integral_nonneg fun _ => norm_nonneg _)
        (mul_nonneg hp (zero_le_one.trans hX))
    calc ∫ x, ‖(P + c • Q) x‖ ≤ (∫ x, ‖P x‖) + ‖c‖ * ∫ x, ‖Q x‖ := hle
      _ ≤ B1 * (1 + ‖ξ‖) ^ (j + 1)
          + 2 * Real.pi * ‖w‖ * (1 + ‖ξ‖) * (B2 * (1 + ‖ξ‖) ^ j) :=
        add_le_add ((H1 ξ).trans t1) t2
      _ = (B1 + 2 * Real.pi * ‖w‖ * B2) * (1 + ‖ξ‖) ^ (j + 1) := by ring

theorem S1_mod (w : RealSpace n) (m : ℕ) (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ, S1 w m (modulatedTest ψ hψ ξ) ≤ B * (1 + ‖ξ‖) ^ m := by
  choose B hB hS using fun j => test_iter w j ψ hψ
  refine ⟨∑ j ∈ Finset.range m, B j, Finset.sum_nonneg fun j _ => hB j, fun ξ => ?_⟩
  rw [S1, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => (hS j ξ).trans (mul_le_mul_of_nonneg_left ?_ (hB j))
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Finset.mem_range.1 hj).le

theorem bp_add_smul (h : Hyp C f k) {y : RealSpace n} (hy : y ∈ C) (P Q : 𝓢(RealSpace n, ℂ))
    (c : ℂ) :
    boundaryPairing f y (P + c • Q) = boundaryPairing f y P + c * boundaryPairing f y Q := by
  unfold boundaryPairing
  rw [← integral_const_mul,
    ← integral_add (integrable_F h hy P) ((integrable_F h hy Q).const_mul c)]
  congr 1
  ext x
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem hasDerivAt_mod (h : Hyp C f k) (y w ξ : RealSpace n) (s : ℝ) (hy : y + s • w ∈ C)
    (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ) :
    HasDerivAt (fun t : ℝ => boundaryPairing f (y + t • w) (modulatedTest ψ hψ ξ))
      (-((2 * Real.pi * ⟪ξ, w⟫_ℝ : ℝ) : ℂ)
          * boundaryPairing f (y + s • w) (modulatedTest ψ hψ ξ)
        + -Complex.I * boundaryPairing f (y + s • w)
            (modulatedTest (∂_{w} ψ) (hcs_deriv hψ w) ξ)) s := by
  refine (hasDerivAt_F h y w s hy (modulatedTest ψ hψ ξ)).congr_deriv ?_
  rw [deriv_mod, bp_add_smul h hy]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem test_deriv_sum (w : RealSpace n) (ψ : 𝓢(RealSpace n, ℂ)) (x : RealSpace n) :
    (∂_{w} ψ : 𝓢(RealSpace n, ℂ)) x =
      ∑ j : Fin n, (w j : ℂ) * (∂_{EuclideanSpace.single j (1:ℝ)} ψ : 𝓢(RealSpace n, ℂ)) x := by
  have hw : w = ∑ j : Fin n, w j • EuclideanSpace.single j (1:ℝ) := by
    have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at this
    exact this.symm
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  conv_lhs => rw [hw]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Complex.real_smul]

theorem dir_sum (h : Hyp C f k) {y : RealSpace n} (hy : y ∈ C) (w ξ : RealSpace n)
    (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ) :
    boundaryPairing f y (modulatedTest (∂_{w} ψ) (hcs_deriv hψ w) ξ) =
      ∑ j : Fin n, (w j : ℂ) * boundaryPairing f y
        (modulatedTest (∂_{EuclideanSpace.single j (1:ℝ)} ψ) (hcs_deriv hψ _) ξ) := by
  unfold boundaryPairing
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (integrable_F h hy _).const_mul _]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [test_mod_apply]
  rw [test_deriv_sum w ψ x, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem poly_F (h : Hyp C f k) (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ C, ∀ ξ,
      ‖boundaryPairing f y (modulatedTest ψ hψ ξ)‖ ≤ M * (1 + ‖ξ‖) ^ (k + 2) := by
  obtain ⟨v, _, A, hA, hb⟩ := unif_bound h
  obtain ⟨B, hB, hS⟩ := S1_mod v (k + 2) ψ hψ
  refine ⟨A * B, mul_nonneg hA hB, fun y hy ξ => (hb y hy _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hS ξ) hA

theorem poly_u (h : Hyp C f k) {u : TemperedDistribution (RealSpace n) ℂ} (hu : IsBV C f u)
    (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ, ‖localizedFourier u ψ hψ ξ‖ ≤ M * (1 + ‖ξ‖) ^ (k + 2) := by
  obtain ⟨M, hM, hb⟩ := poly_F h ψ hψ
  have := h.neBot
  exact ⟨M, hM, fun ξ => le_of_tendsto (hu (modulatedTest ψ hψ ξ)).norm
    (eventually_mem_nhdsWithin.mono fun y hy => hb y hy ξ)⟩

theorem test_S1_shift (v : RealSpace n) (m : ℕ) (ψ : 𝓢(RealSpace n, ℂ)) :
    S1 v m (∂_{v} ψ) ≤ S1 v (m + 1) ψ := by
  rw [S1, S1, Finset.sum_range_succ']
  exact le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _)

theorem test_diff_le (h : Hyp C f k) {y y₀ : RealSpace n} (hy : y ∈ C) (hy₀ : y₀ ∈ C)
    (φ : 𝓢(RealSpace n, ℂ)) (hφ : HasCompactSupport φ) (ξ : RealSpace n) :
    ‖boundaryPairing f y (modulatedTest φ hφ ξ) - boundaryPairing f y₀ (modulatedTest φ hφ ξ)‖
      ≤ ∫ x, ‖f (tubePoint x y) - f (tubePoint x y₀)‖ * ‖φ x‖ := by
  unfold boundaryPairing
  rw [← integral_sub (integrable_F h hy _) (integrable_F h hy₀ _)]
  refine (norm_integral_le_integral_norm _).trans
    (integral_congr_ae (Eventually.of_forall fun x => ?_)).le
  change ‖f (tubePoint x y) * modulatedTest φ hφ ξ x
    - f (tubePoint x y₀) * modulatedTest φ hφ ξ x‖ = _
  rw [← sub_mul, norm_mul, test_norm_mod]

theorem test_tendsto_shift (h : Hyp C f k) {y₀ : RealSpace n} (hy₀ : y₀ ∈ C)
    (φ : 𝓢(RealSpace n, ℂ)) :
    Tendsto (fun y => ∫ x, ‖f (tubePoint x (y + y₀)) - f (tubePoint x y₀)‖ * ‖φ x‖)
      (𝓝[C] 0) (𝓝 0) := by
  have h1 : Tendsto (fun y : RealSpace n => y + y₀) (𝓝[C] 0) (𝓝 y₀) := by
    have h2 : Tendsto (fun y : RealSpace n => y + y₀) (𝓝 0) (𝓝 (0 + y₀)) :=
      (continuous_id.add continuous_const).tendsto 0
    rw [zero_add] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  exact (tendsto_L1 h hy₀ φ).comp h1

theorem low_freq (h : Hyp C f k) {u : TemperedDistribution (RealSpace n) ℂ} (hu : IsBV C f u)
    (φ : 𝓢(RealSpace n, ℂ)) (hφ : HasCompactSupport φ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[C] 0, ∀ ξ, ‖ξ‖ ≤ R →
      ‖boundaryPairing f y (modulatedTest φ hφ ξ) - localizedFourier u φ hφ ξ‖ ≤ ε := by
  obtain ⟨v, hv, A, hA, hb⟩ := unif_bound h
  obtain ⟨B, hB, hS⟩ := S1_mod v (k + 3) φ hφ
  have hne := h.neBot
  set K : ℝ := A * (B * (1 + |R|) ^ (k + 3))
  have hK0 : 0 ≤ K := by positivity
  have h1 : ∀ y ∈ C, ∀ s : ℝ, 0 ≤ s → ∀ ξ, ‖ξ‖ ≤ R →
      ‖boundaryPairing f (y + s • v) (modulatedTest φ hφ ξ)
        - boundaryPairing f y (modulatedTest φ hφ ξ)‖ ≤ K * s := by
    intro y hy s hs ξ hξ
    refine (lip_F h hv hb hy hs _).trans (mul_le_mul_of_nonneg_right ?_ hs)
    refine mul_le_mul_of_nonneg_left (((test_S1_shift v (k + 2) _).trans (hS ξ)).trans ?_) hA
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hB
    linarith [le_abs_self R]
  set s : ℝ := ε / (4 * (K + 1)) with hs
  have hs0 : 0 < s := div_pos hε (by linarith)
  have hKs : K * s ≤ ε / 4 := by
    rw [hs, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hsv : s • v ∈ C := h.rad v hv s hs0
  have hT := test_tendsto_shift h hsv φ
  have h2 : ∀ ξ, ‖ξ‖ ≤ R →
      ‖boundaryPairing f (s • v) (modulatedTest φ hφ ξ) - localizedFourier u φ hφ ξ‖ ≤ K * s := by
    intro ξ hξ
    have t1 : Tendsto (fun y => boundaryPairing f (y + s • v) (modulatedTest φ hφ ξ)) (𝓝[C] 0)
        (𝓝 (boundaryPairing f (s • v) (modulatedTest φ hφ ξ))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hT
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact test_diff_le h (h.add_mem hy hv hs0.le) hsv φ hφ ξ
    refine le_of_tendsto (t1.sub (hu (modulatedTest φ hφ ξ))).norm ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact h1 y hy s hs0.le ξ hξ
  filter_upwards [self_mem_nhdsWithin, hT.eventually_lt_const (by linarith : (0:ℝ) < ε / 4)]
    with y hy hyT ξ hξ
  have a1 := h1 y hy s hs0.le ξ hξ
  have a2 := (test_diff_le h (h.add_mem hy hv hs0.le) hsv φ hφ ξ).trans hyT.le
  have a3 := h2 ξ hξ
  rw [norm_sub_rev] at a1
  have e := norm_add₃_le
    (a := boundaryPairing f y (modulatedTest φ hφ ξ)
      - boundaryPairing f (y + s • v) (modulatedTest φ hφ ξ))
    (b := boundaryPairing f (y + s • v) (modulatedTest φ hφ ξ)
      - boundaryPairing f (s • v) (modulatedTest φ hφ ξ))
    (c := boundaryPairing f (s • v) (modulatedTest φ hφ ξ) - localizedFourier u φ hφ ξ)
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at e
  linarith

theorem conv_integrable (Ψ : 𝓢(RealSpace n, ℂ)) (K : ℕ) :
    Integrable (fun ζ : RealSpace n => (1 + ‖ζ‖) ^ K * ‖Ψ ζ‖) := by
  have e : (fun ζ : RealSpace n => (1 + ‖ζ‖) ^ K * ‖Ψ ζ‖) =
      fun ζ => ∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ) * (‖ζ‖ ^ i * ‖Ψ ζ‖) := by
    funext ζ
    rw [add_comm (1 : ℝ), add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one]
    ring
  rw [e]
  exact integrable_finsetSum _ fun i _ => (Ψ.integrable_pow_mul volume i).const_mul _

theorem conv_key {r s t δ M₀ M₁ G : ℝ} {N m : ℕ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h1 : r ≤ s + t) (h2 : s ≤ r + t) (hG : 0 ≤ G)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hp : G ≤ M₀ * (1 + s) ^ m)
    (hn : t ≤ δ * r → (1 + s) ^ N * G ≤ M₁) :
    (1 + r) ^ N * G ≤ (M₁ + M₀ * (1 / δ) ^ (N + m)) * (1 + t) ^ (N + 2 * m) := by
  have hr1 : 0 ≤ 1 + r := by linarith
  have hs1 : 0 ≤ 1 + s := by linarith
  have ht1 : 1 ≤ 1 + t := by linarith
  have ht0 : 0 ≤ 1 + t := by linarith
  have hd : 0 ≤ 1 / δ := (one_div_pos.2 hδ).le
  rw [add_mul]
  rcases le_or_gt t (δ * r) with h | h
  · have a1 : 1 + r ≤ (1 + s) * (1 + t) := by
      have := mul_nonneg hs ht
      linarith
    have a2 : (1 + r) ^ N ≤ (1 + s) ^ N * (1 + t) ^ N := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hr1 a1 N
    have a3 : (1 + t) ^ N ≤ (1 + t) ^ (N + 2 * m) := pow_le_pow_right₀ ht1 (Nat.le_add_right _ _)
    have a4 : 0 ≤ M₀ * (1 / δ) ^ (N + m) * (1 + t) ^ (N + 2 * m) :=
      mul_nonneg (mul_nonneg hM₀ (pow_nonneg hd _)) (pow_nonneg ht0 _)
    calc (1 + r) ^ N * G ≤ (1 + s) ^ N * (1 + t) ^ N * G := mul_le_mul_of_nonneg_right a2 hG
      _ = (1 + s) ^ N * G * (1 + t) ^ N := by ring
      _ ≤ M₁ * (1 + t) ^ N := mul_le_mul_of_nonneg_right (hn h) (pow_nonneg ht0 _)
      _ ≤ M₁ * (1 + t) ^ (N + 2 * m) := mul_le_mul_of_nonneg_left a3 hM₁
      _ ≤ _ := le_add_of_nonneg_right a4
  · have a1 : 1 + r ≤ 1 / δ * (1 + t) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hδ]
      linarith
    have a2 : 1 + s ≤ 1 / δ * (1 + t) ^ 2 := by
      have b1 : 1 + s ≤ (1 + r) * (1 + t) := by
        have := mul_nonneg hr ht
        linarith
      calc 1 + s ≤ (1 + r) * (1 + t) := b1
        _ ≤ 1 / δ * (1 + t) * (1 + t) := mul_le_mul_of_nonneg_right a1 ht0
        _ = _ := by ring
    have a3 : (1 + r) ^ N ≤ (1 / δ * (1 + t)) ^ N := pow_le_pow_left₀ hr1 a1 N
    have a4 : (1 + s) ^ m ≤ (1 / δ * (1 + t) ^ 2) ^ m := pow_le_pow_left₀ hs1 a2 m
    have a5 : G ≤ M₀ * (1 / δ * (1 + t) ^ 2) ^ m :=
      hp.trans (mul_le_mul_of_nonneg_left a4 hM₀)
    have a6 : 0 ≤ (1 / δ * (1 + t)) ^ N := pow_nonneg (mul_nonneg hd ht0) _
    calc (1 + r) ^ N * G ≤ (1 / δ * (1 + t)) ^ N * (M₀ * (1 / δ * (1 + t) ^ 2) ^ m) :=
          mul_le_mul a3 a5 hG a6
      _ = M₀ * (1 / δ) ^ (N + m) * (1 + t) ^ (N + 2 * m) := by
          rw [mul_pow, mul_pow, ← pow_mul, pow_add, pow_add]
          ring
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hM₁ (pow_nonneg ht0 _))

theorem conv_decay (g : RealSpace n → ℂ) (V : Set (RealSpace n)) (hVo : IsOpen V)
    (hVr : RadialCone V) (M₀ : ℝ) (m : ℕ) (hpoly : ∀ η, ‖g η‖ ≤ M₀ * (1 + ‖η‖) ^ m)
    (hdec : ∀ N : ℕ, ∃ M : ℝ, ∀ η ∈ V, (1 + ‖η‖) ^ N * ‖g η‖ ≤ M)
    {ξ₀ : RealSpace n} (hξ₀ : ξ₀ ∈ V) :
    ∃ δ > (0:ℝ), ∀ (Ψ : 𝓢(RealSpace n, ℂ)) (N : ℕ), ∃ M : ℝ, ∀ ξ, ξ ≠ 0 →
      ‖‖ξ‖⁻¹ • ξ - ξ₀‖ < δ → (1 + ‖ξ‖) ^ N * ‖∫ ζ, Ψ ζ * g (ξ - ζ)‖ ≤ M := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hVo ξ₀ hξ₀
  have hM₀ : 0 ≤ M₀ := by
    have h := (norm_nonneg _).trans (hpoly 0)
    rwa [norm_zero, add_zero, one_pow, mul_one] at h
  have hδ : 0 < min 1 (ρ / 2) := lt_min one_pos (half_pos hρ)
  refine ⟨min 1 (ρ / 2), hδ, fun Ψ N => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hdec N
  have hM₁0 : 0 ≤ M₁ :=
    (mul_nonneg (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _) (norm_nonneg _)).trans
      (hM₁ ξ₀ hξ₀)
  refine ⟨(M₁ + M₀ * (1 / min 1 (ρ / 2)) ^ (N + m)) *
    ∫ ζ : RealSpace n, (1 + ‖ζ‖) ^ (N + 2 * m) * ‖Ψ ζ‖, fun ξ hξ hd => ?_⟩
  have hr : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hP : 0 < (1 + ‖ξ‖) ^ N := pow_pos (by linarith) N
  have hkey : ∀ ζ : RealSpace n, (1 + ‖ξ‖) ^ N * ‖g (ξ - ζ)‖ ≤
      (M₁ + M₀ * (1 / min 1 (ρ / 2)) ^ (N + m)) * (1 + ‖ζ‖) ^ (N + 2 * m) := by
    intro ζ
    refine conv_key hr.le (norm_nonneg (ξ - ζ)) (norm_nonneg ζ) hδ (min_le_left _ _)
      (norm_le_norm_sub_add ξ ζ) (norm_sub_le ξ ζ) (norm_nonneg _) hM₀ hM₁0 (hpoly _)
      fun h => hM₁ _ ?_
    have h1 : ‖ξ‖⁻¹ • (ξ - ζ) ∈ V := by
      apply hball
      rw [mem_ball_iff_norm]
      have e : ‖ξ‖⁻¹ • (ξ - ζ) - ξ₀ = (‖ξ‖⁻¹ • ξ - ξ₀) - ‖ξ‖⁻¹ • ζ := by
        rw [smul_sub]
        abel
      have h2 : ‖‖ξ‖⁻¹ • ζ‖ ≤ min 1 (ρ / 2) := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hr, mul_comm]
        exact h
      have h3 : min 1 (ρ / 2) ≤ ρ / 2 := min_le_right _ _
      rw [e]
      have h4 := norm_sub_le (‖ξ‖⁻¹ • ξ - ξ₀) (‖ξ‖⁻¹ • ζ)
      linarith
    have h5 := hVr _ h1 ‖ξ‖ hr
    rwa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at h5
  have hb : ‖∫ ζ, Ψ ζ * g (ξ - ζ)‖ ≤ ∫ ζ : RealSpace n,
      (M₁ + M₀ * (1 / min 1 (ρ / 2)) ^ (N + m)) / (1 + ‖ξ‖) ^ N *
        ((1 + ‖ζ‖) ^ (N + 2 * m) * ‖Ψ ζ‖) := by
    refine norm_integral_le_of_norm_le ((conv_integrable Ψ (N + 2 * m)).const_mul _)
      (Eventually.of_forall fun ζ => ?_)
    have h1 := (le_div_iff₀' hP).2 (hkey ζ)
    rw [norm_mul]
    calc ‖Ψ ζ‖ * ‖g (ξ - ζ)‖ ≤ ‖Ψ ζ‖ * ((M₁ + M₀ * (1 / min 1 (ρ / 2)) ^ (N + m)) *
          (1 + ‖ζ‖) ^ (N + 2 * m) / (1 + ‖ξ‖) ^ N) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by ring
  rw [integral_const_mul, div_mul_eq_mul_div] at hb
  exact (le_div_iff₀' hP).1 hb

theorem fourier_continuous_phase (ξ : RealSpace n) :
    Continuous fun p : RealSpace n × RealSpace n => fourierPhase (ξ - p.2) p.1 := by
  unfold fourierPhase
  fun_prop

theorem fourier_norm_phase (ξ x : RealSpace n) : ‖fourierPhase ξ x‖ = 1 := by
  unfold fourierPhase
  have e : -2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, x⟫_ℝ : ℂ)
      = ((-2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

theorem fourier_phase_sub (ξ ζ x : RealSpace n) :
    fourierPhase (ξ - ζ) x
      = Complex.exp (((2 * Real.pi * ⟪ζ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) * fourierPhase ξ x := by
  unfold fourierPhase
  rw [← Complex.exp_add, inner_sub_left]
  congr 1
  push_cast
  ring

theorem fourier_modulated_apply (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ)
    (ξ x : RealSpace n) : modulatedTest ψ hψ ξ x = ψ x * fourierPhase ξ x :=
  rfl

theorem fourier_inversion (ψ : 𝓢(RealSpace n, ℂ)) (x : RealSpace n) :
    ψ x = ∫ ζ, Complex.exp (((2 * Real.pi * ⟪ζ, x⟫_ℝ : ℝ) : ℂ) * Complex.I)
      * (𝓕 ψ : 𝓢(RealSpace n, ℂ)) ζ := by
  have e : (𝓕⁻ (𝓕 ψ : 𝓢(RealSpace n, ℂ)) : 𝓢(RealSpace n, ℂ)) = ψ :=
    FourierTransform.fourierInv_fourier_eq ψ
  have e' := congrArg (fun g : 𝓢(RealSpace n, ℂ) => g x) e
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', smul_eq_mul] at e'
  exact e'.symm

theorem fourier_integrable (h : Hyp C f k) {y : RealSpace n} (hy : y ∈ C)
    (Ψ χ : 𝓢(RealSpace n, ℂ)) (hχ : HasCompactSupport χ) (ξ : RealSpace n) :
    Integrable (Function.uncurry fun x ζ : RealSpace n =>
      Ψ ζ * (f (tubePoint x y) * modulatedTest χ hχ (ξ - ζ) x))
      ((volume : Measure (RealSpace n)).prod (volume : Measure (RealSpace n))) := by
  have h1 : Integrable (fun p : RealSpace n × RealSpace n =>
      f (tubePoint p.1 y) * χ p.1 * Ψ p.2)
      ((volume : Measure (RealSpace n)).prod (volume : Measure (RealSpace n))) :=
    (integrable_F h hy χ).mul_prod Ψ.integrable
  refine (h1.mul_bdd (c := 1) (fourier_continuous_phase ξ).aestronglyMeasurable
    (Eventually.of_forall fun p => (fourier_norm_phase _ _).le)).congr
    (Eventually.of_forall fun p => ?_)
  simp only [Function.uncurry, fourier_modulated_apply]
  ring

theorem fourier_F (h : Hyp C f k) {y : RealSpace n} (hy : y ∈ C) (ψ χ : 𝓢(RealSpace n, ℂ))
    (hψ : HasCompactSupport ψ) (hχ : HasCompactSupport χ) (he : ∀ x, ψ x * χ x = ψ x)
    (ξ : RealSpace n) :
    boundaryPairing f y (modulatedTest ψ hψ ξ) =
      ∫ ζ, (𝓕 ψ : 𝓢(RealSpace n, ℂ)) ζ * boundaryPairing f y (modulatedTest χ hχ (ξ - ζ)) := by
  unfold boundaryPairing
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap (fourier_integrable h hy (𝓕 ψ : 𝓢(RealSpace n, ℂ)) χ hχ ξ)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : ∀ ζ, (𝓕 ψ : 𝓢(RealSpace n, ℂ)) ζ
        * (f (tubePoint x y) * modulatedTest χ hχ (ξ - ζ) x)
      = f (tubePoint x y) * χ x * fourierPhase ξ x
        * (Complex.exp (((2 * Real.pi * ⟪ζ, x⟫_ℝ : ℝ) : ℂ) * Complex.I)
          * (𝓕 ψ : 𝓢(RealSpace n, ℂ)) ζ) := by
    intro ζ
    rw [fourier_modulated_apply, fourier_phase_sub]
    ring
  simp only [e]
  rw [integral_const_mul, ← fourier_inversion ψ x, fourier_modulated_apply]
  calc f (tubePoint x y) * (ψ x * fourierPhase ξ x)
      = f (tubePoint x y) * (ψ x * χ x * fourierPhase ξ x) := by rw [he x]
    _ = f (tubePoint x y) * χ x * fourierPhase ξ x * ψ x := by ring

theorem fourier_weight (m : ℕ) (ξ ζ : RealSpace n) :
    (1 + ‖ξ - ζ‖) ^ m ≤ (1 + ‖ξ‖) ^ m * (2 ^ (m - 1) * (1 + ‖ζ‖ ^ m)) := by
  have h1 : 1 + ‖ξ - ζ‖ ≤ (1 + ‖ξ‖) * (1 + ‖ζ‖) := by
    have := norm_sub_le ξ ζ
    have := mul_nonneg (norm_nonneg ξ) (norm_nonneg ζ)
    linarith
  have h2 : (1 + ‖ζ‖) ^ m ≤ 2 ^ (m - 1) * (1 + ‖ζ‖ ^ m) := by
    simpa using add_pow_le zero_le_one (norm_nonneg ζ) m
  calc (1 + ‖ξ - ζ‖) ^ m ≤ ((1 + ‖ξ‖) * (1 + ‖ζ‖)) ^ m :=
        pow_le_pow_left₀ (by positivity) h1 m
    _ = (1 + ‖ξ‖) ^ m * (1 + ‖ζ‖) ^ m := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem fourier_u (h : Hyp C f k) {u : TemperedDistribution (RealSpace n) ℂ} (hu : IsBV C f u)
    (ψ χ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ) (hχ : HasCompactSupport χ)
    (he : ∀ x, ψ x * χ x = ψ x) (ξ : RealSpace n) :
    localizedFourier u ψ hψ ξ =
      ∫ ζ, (𝓕 ψ : 𝓢(RealSpace n, ℂ)) ζ * localizedFourier u χ hχ (ξ - ζ) := by
  have hne := h.neBot
  obtain ⟨M, hM, hb⟩ := poly_F h χ hχ
  have hint : Integrable fun ζ : RealSpace n =>
      M * (1 + ‖ξ‖) ^ (k + 2) * 2 ^ (k + 2 - 1)
        * (‖(𝓕 ψ : 𝓢(RealSpace n, ℂ)) ζ‖
          + ‖ζ‖ ^ (k + 2) * ‖(𝓕 ψ : 𝓢(RealSpace n, ℂ)) ζ‖) :=
    ((𝓕 ψ : 𝓢(RealSpace n, ℂ)).integrable.norm.add
      ((𝓕 ψ : 𝓢(RealSpace n, ℂ)).integrable_pow_mul volume (k + 2))).const_mul _
  have hR : Tendsto (fun y => ∫ ζ, (𝓕 ψ : 𝓢(RealSpace n, ℂ)) ζ
      * boundaryPairing f y (modulatedTest χ hχ (ξ - ζ))) (𝓝[C] 0)
      (𝓝 (∫ ζ, (𝓕 ψ : 𝓢(RealSpace n, ℂ)) ζ * localizedFourier u χ hχ (ξ - ζ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hint ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      refine (fourier_integrable h hy (𝓕 ψ : 𝓢(RealSpace n, ℂ)) χ hχ
        ξ).integral_prod_right.aestronglyMeasurable.congr (Eventually.of_forall fun ζ => ?_)
      exact integral_const_mul ((𝓕 ψ : 𝓢(RealSpace n, ℂ)) ζ)
        fun x => f (tubePoint x y) * modulatedTest χ hχ (ξ - ζ) x
    · filter_upwards [self_mem_nhdsWithin] with y hy
      refine Eventually.of_forall fun ζ => ?_
      rw [norm_mul]
      calc ‖(𝓕 ψ : 𝓢(RealSpace n, ℂ)) ζ‖
            * ‖boundaryPairing f y (modulatedTest χ hχ (ξ - ζ))‖
          ≤ ‖(𝓕 ψ : 𝓢(RealSpace n, ℂ)) ζ‖ * (M * ((1 + ‖ξ‖) ^ (k + 2)
              * (2 ^ (k + 2 - 1) * (1 + ‖ζ‖ ^ (k + 2))))) :=
            mul_le_mul_of_nonneg_left ((hb y hy (ξ - ζ)).trans
              (mul_le_mul_of_nonneg_left (fourier_weight (k + 2) ξ ζ) hM)) (norm_nonneg _)
        _ = _ := by ring
    · exact Eventually.of_forall fun ζ =>
        (hu (modulatedTest χ hχ (ξ - ζ))).const_mul _
  refine tendsto_nhds_unique (hu (modulatedTest ψ hψ ξ)) (hR.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (fourier_F h hy ψ χ hψ hχ he ξ).symm

theorem local_decay (h : Hyp C f k) {u : TemperedDistribution (RealSpace n) ℂ} (hu : IsBV C f u)
    {x ξ₀ : RealSpace n} (hr : RegularAt u x ξ₀) :
    ∃ U : Set (RealSpace n), IsOpen U ∧ x ∈ U ∧ ∃ δ > (0:ℝ),
      ∀ (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ), tsupport ψ ⊆ U → ∀ N : ℕ,
        ∃ M : ℝ, ∀ ξ, ξ ≠ 0 → ‖‖ξ‖⁻¹ • ξ - ξ₀‖ < δ →
          (1 + ‖ξ‖) ^ N * ‖localizedFourier u ψ hψ ξ‖ ≤ M := by
  obtain ⟨χ, hχ, V, h1, hV, hVo, hVr, _, hdec⟩ := hr
  obtain ⟨M₀, _, hp⟩ := poly_u h hu χ hχ
  obtain ⟨δ, hδ, hc⟩ := conv_decay (localizedFourier u χ hχ) V hVo hVr M₀ (k + 2) hp hdec hV
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 h1
  refine ⟨U, hUo, hxU, δ, hδ, fun ψ hψ hs N => ?_⟩
  obtain ⟨M, hM⟩ := hc (𝓕 ψ : 𝓢(RealSpace n, ℂ)) N
  refine ⟨M, fun ξ h0 hξ => ?_⟩
  rw [fourier_u h hu ψ χ hψ hχ (fun z => ?_) ξ]
  · exact hM ξ h0 hξ
  · by_cases hz : z ∈ tsupport ψ
    · rw [hU z (hs hz), mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

theorem cover_exists_le {ι : Type*} (t : Finset ι) (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i) :
    ∃ d > (0:ℝ), ∀ i ∈ t, d ≤ δ i := by
  have h1 : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i ∈ t, d ≤ δ i :=
    (Filter.eventually_all_finset t).2 fun i _ =>
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_le_nhds (hδ i))
  obtain ⟨d, hd, hd0⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨d, hd0, hd⟩

theorem cover_split {ι : Type} [Fintype ι] {S : Set (RealSpace n)} (hS : IsClosed S)
    (U : ι → Set (RealSpace n)) (hUo : ∀ i, IsOpen (U i)) (hSU : S ⊆ ⋃ i, U i)
    (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ) (hs : tsupport ψ ⊆ S) :
    ∃ (P : ι → 𝓢(RealSpace n, ℂ)) (hP : ∀ i, HasCompactSupport (P i)),
      (∀ i, tsupport (P i) ⊆ U i) ∧
        ∀ ξ, modulatedTest ψ hψ ξ = ∑ i, modulatedTest (P i) (hP i) ξ := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ (RealSpace n)) hS U hUo hSU
  have hc : ∀ i, HasCompactSupport ((fun x => ((ρ i x : ℝ) : ℂ)) * (ψ : RealSpace n → ℂ)) :=
    fun i => hψ.mul_left
  have hd : ∀ i, ContDiff ℝ ∞ ((fun x => ((ρ i x : ℝ) : ℂ)) * (ψ : RealSpace n → ℂ)) :=
    fun i => (Complex.ofRealCLM.contDiff.comp (ρ i).contMDiff.contDiff).mul ψ.smooth'
  refine ⟨fun i => (hc i).toSchwartzMap (hd i), hc, fun i => ?_, fun ξ => ?_⟩
  · refine (tsupport_mul_subset_left (f := fun x => ((ρ i x : ℝ) : ℂ))
      (g := (ψ : RealSpace n → ℂ))).trans (subset_trans ?_ (hρ i))
    refine closure_mono fun x hx => ?_
    rw [Function.mem_support] at hx ⊢
    exact fun e => hx (by rw [e, Complex.ofReal_zero])
  · ext x
    rw [_root_.sum_apply]
    change ψ x * fourierPhase ξ x = ∑ i, ((ρ i x : ℝ) : ℂ) * ψ x * fourierPhase ξ x
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    by_cases hx : x ∈ tsupport ψ
    · have h1 := ρ.sum_eq_one (hs hx)
      rw [finsum_eq_sum_of_fintype] at h1
      rw [← Complex.ofReal_sum, h1, Complex.ofReal_one, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

theorem cover_dir (h : Hyp C f k) {u : TemperedDistribution (RealSpace n) ℂ} (hu : IsBV C f u)
    {S : Set (RealSpace n)} (hS : IsCompact S) {ξ₀ : RealSpace n}
    (hreg : ∀ x ∈ S, RegularAt u x ξ₀) :
    ∃ δ > (0:ℝ), ∀ (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ), tsupport ψ ⊆ S →
      ∀ N : ℕ, ∃ M : ℝ, ∀ ξ, ξ ≠ 0 → ‖‖ξ‖⁻¹ • ξ - ξ₀‖ < δ →
        (1 + ‖ξ‖) ^ N * ‖localizedFourier u ψ hψ ξ‖ ≤ M := by
  choose U hUo hxU δ hδ hdec using fun x : S => local_decay h hu (hreg x.1 x.2)
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover U hUo
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨d, hd, hdt⟩ := cover_exists_le t δ hδ
  have ht' : S ⊆ ⋃ i : t, U i.1 := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  refine ⟨d, hd, fun ψ hψ hs N => ?_⟩
  obtain ⟨P, hP, hPU, hsum⟩ := cover_split hS.isClosed (fun i : t => U i.1)
    (fun i => hUo i.1) ht' ψ hψ hs
  choose M hM using fun i : t => hdec i.1 (P i) (hP i) (hPU i) N
  refine ⟨∑ i, M i, fun ξ h0 hξ => ?_⟩
  have e : localizedFourier u ψ hψ ξ = ∑ i, localizedFourier u (P i) (hP i) ξ := by
    unfold localizedFourier
    rw [hsum ξ, map_sum]
  rw [e]
  calc (1 + ‖ξ‖) ^ N * ‖∑ i, localizedFourier u (P i) (hP i) ξ‖
      ≤ (1 + ‖ξ‖) ^ N * ∑ i, ‖localizedFourier u (P i) (hP i) ξ‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ i, (1 + ‖ξ‖) ^ N * ‖localizedFourier u (P i) (hP i) ξ‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ i, M i :=
        Finset.sum_le_sum fun i _ => hM i ξ h0 (hξ.trans_le (hdt i.1 i.2))

theorem u_rapid (h : Hyp C f k) {u : TemperedDistribution (RealSpace n) ℂ} (hu : IsBV C f u)
    {S V : Set (RealSpace n)} (hS : IsCompact S) (hVr : RadialCone V)
    (hVc : IsClosed (V ∪ {0})) (hV0 : 0 ∉ V) (hreg : ∀ x ∈ S, ∀ ξ ∈ V, RegularAt u x ξ) :
    RapidOn u S V := by
  have hT : IsCompact ((V ∪ {0}) ∩ Metric.sphere (0 : RealSpace n) 1) :=
    (isCompact_sphere (0 : RealSpace n) 1).inter_left hVc
  have hTV : ∀ ξ ∈ (V ∪ {0}) ∩ Metric.sphere (0 : RealSpace n) 1, ξ ∈ V := by
    rintro ξ ⟨hξ | hξ, h1⟩
    · exact hξ
    · rw [mem_singleton_iff.1 hξ, mem_sphere_zero_iff_norm, norm_zero] at h1
      exact absurd h1 zero_ne_one
  choose δ hδ hdec using fun ξ₀ : ((V ∪ {0}) ∩ Metric.sphere (0 : RealSpace n) 1 : Set _) =>
    cover_dir h hu hS (fun x hx => hreg x hx ξ₀.1 (hTV ξ₀.1 ξ₀.2))
  obtain ⟨t, ht⟩ := hT.elim_finite_subcover (fun ξ₀ => Metric.ball ξ₀.1 (δ ξ₀))
    (fun _ => Metric.isOpen_ball)
    fun ξ hξ => mem_iUnion.2 ⟨⟨ξ, hξ⟩, Metric.mem_ball_self (hδ ⟨ξ, hξ⟩)⟩
  intro ψ hψ hs N
  choose M hM using fun ξ₀ => hdec ξ₀ ψ hψ hs N
  refine ⟨∑ i ∈ t, |M i|, fun ξ hξ => ?_⟩
  have h0 : ξ ≠ 0 := fun e => hV0 (e ▸ hξ)
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 h0
  have hmem : ‖ξ‖⁻¹ • ξ ∈ (V ∪ {0}) ∩ Metric.sphere (0 : RealSpace n) 1 := by
    refine ⟨Or.inl (hVr ξ hξ _ (inv_pos.2 hn)), ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  obtain ⟨i, hi, hb⟩ := mem_iUnion₂.1 (ht hmem)
  rw [mem_ball_iff_norm] at hb
  exact (hM i ξ h0 hb).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) hi))

theorem ode_bound {G H : ℝ → ℂ} {a B s t : ℝ} (ha : 0 < a) (hst : s ≤ t)
    (hG : ∀ r ∈ Icc s t, HasDerivAt G (-(a : ℂ) * G r + H r) r)
    (hH : ∀ r ∈ Icc s t, ‖H r‖ ≤ B) :
    ‖G t‖ ≤ Real.exp (-(a * (t - s))) * ‖G s‖ + B / a := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hH s ⟨le_rfl, hst⟩)
  have hE : ∀ r : ℝ, HasDerivAt (fun r : ℝ => Real.exp (a * r)) (a * Real.exp (a * r)) r := by
    intro r
    have := ((hasDerivAt_id r).const_mul a).exp
    simpa [mul_comm] using this
  have hP : ∀ r ∈ Icc s t, HasDerivAt (fun r : ℝ => ((Real.exp (a * r) : ℝ) : ℂ) * G r)
      (((Real.exp (a * r) : ℝ) : ℂ) * H r) r := by
    intro r hr
    have := (hE r).ofReal_comp.mul (hG r hr)
    refine this.congr_deriv ?_
    push_cast
    ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun r : ℝ => ((Real.exp (a * r) : ℝ) : ℂ) * G r)
    (f' := fun r : ℝ => ((Real.exp (a * r) : ℝ) : ℂ) * H r) (a := s) (b := t)
    (B := fun r => Real.exp (a * s) * ‖G s‖ + B / a * (Real.exp (a * r) - Real.exp (a * s)))
    (B' := fun r => B / a * (a * Real.exp (a * r)))
    (fun r hr => (hP r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hP r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt)
    (by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), sub_self,
        mul_zero, add_zero]
      exact le_rfl)
    (fun r => (((hE r).sub_const _).const_mul _).const_add _)
    (fun r hr => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have e : B / a * (a * Real.exp (a * r)) = Real.exp (a * r) * B := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (hH r ⟨hr.1, hr.2.le⟩) (Real.exp_nonneg _))
    (right_mem_Icc.2 hst)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)] at key
  have hpos := Real.exp_pos (a * t)
  have e1 : Real.exp (-(a * (t - s))) = Real.exp (a * s) / Real.exp (a * t) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [e1]
  have hBa : 0 ≤ B / a := div_nonneg hB ha.le
  have hes := Real.exp_nonneg (a * s)
  have : Real.exp (a * t) * ‖G t‖ ≤ Real.exp (a * s) * ‖G s‖ + B / a * Real.exp (a * t) := by
    nlinarith [mul_nonneg hBa hes]
  calc ‖G t‖ = Real.exp (a * t) * ‖G t‖ / Real.exp (a * t) := by field_simp
    _ ≤ (Real.exp (a * s) * ‖G s‖ + B / a * Real.exp (a * t)) / Real.exp (a * t) := by gcongr
    _ = _ := by field_simp

theorem decay_low {X g M : ℝ} (j p : ℕ) (hX0 : 0 ≤ X) (hX2 : X ≤ 2) (hM : 0 ≤ M)
    (hg : g ≤ M * X ^ p) : X ^ j * g ≤ 2 ^ j * M * X ^ p := by
  calc X ^ j * g ≤ X ^ j * (M * X ^ p) := mul_le_mul_of_nonneg_left hg (pow_nonneg hX0 j)
    _ ≤ 2 ^ j * (M * X ^ p) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hX0 hX2 j)
        (mul_nonneg hM (pow_nonneg hX0 p))
    _ = 2 ^ j * M * X ^ p := (mul_assoc _ _ _).symm

theorem decay_exp (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ X : ℝ, 0 ≤ X → ∀ a, δ * X ≤ a → X ^ m * Real.exp (-a) ≤ E := by
  have hf : (0:ℝ) < m.factorial := Nat.cast_pos.2 m.factorial_pos
  refine ⟨(m.factorial : ℝ) / δ ^ m, (div_pos hf (pow_pos hδ m)).le, fun X hX a ha => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (δ * X) (mul_nonneg hδ.le hX) m
  rw [div_le_iff₀ hf] at h1
  have h2 : X ^ m * δ ^ m ≤ m.factorial * Real.exp a := by
    calc X ^ m * δ ^ m = (δ * X) ^ m := by rw [mul_pow, mul_comm]
      _ ≤ Real.exp (δ * X) * m.factorial := h1
      _ ≤ Real.exp a * m.factorial := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ha) hf.le
      _ = m.factorial * Real.exp a := mul_comm _ _
  rw [le_div_iff₀ (pow_pos hδ m)]
  calc X ^ m * Real.exp (-a) * δ ^ m = X ^ m * δ ^ m * Real.exp (-a) := by ring
    _ ≤ m.factorial * Real.exp a * Real.exp (-a) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = m.factorial := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem decay_rate {δ t c : ℝ} (hδ : 0 < δ) (ht : 1 ≤ t) (hc : δ * t ≤ c) :
    δ * (1 + t) ≤ 2 * Real.pi * c := by
  have h0 : 0 ≤ c := (mul_nonneg hδ.le (zero_le_one.trans ht)).trans hc
  have h1 : δ * 1 ≤ δ * t := mul_le_mul_of_nonneg_left ht hδ.le
  have h2 : 1 * c ≤ Real.pi * c :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) h0
  linarith

theorem decay_div {δ X a T : ℝ} (j : ℕ) (hδ : 0 < δ) (hX : 0 < X) (ha : δ * X ≤ a) (hT : 0 ≤ T) :
    X ^ (j + 1) * (T / X ^ j / a) ≤ T / δ := by
  have hq : 0 < X ^ j := pow_pos hX j
  calc X ^ (j + 1) * (T / X ^ j / a) ≤ X ^ (j + 1) * (T / X ^ j / (δ * X)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (div_nonneg hT hq.le) (mul_pos hδ hX) ha)
          (pow_nonneg hX.le _)
    _ = T / δ := by
        rw [pow_succ]
        field_simp

theorem decay_cancel {X g M : ℝ} (N p : ℕ) (hX : 0 < X) (hg : X ^ (N + p) * g ≤ M * X ^ p) :
    X ^ N * g ≤ M := by
  refine le_of_mul_le_mul_right ?_ (pow_pos hX p)
  calc X ^ N * g * X ^ p = X ^ (N + p) * g := by rw [pow_add]; ring
    _ ≤ M * X ^ p := hg

theorem decay_dir (h : Hyp C f k) {y : RealSpace n} (hy : y ∈ C) {w : RealSpace n} (hw : ‖w‖ ≤ 2)
    (ξ : RealSpace n) (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ) {q K : ℝ} (hq : 0 ≤ q)
    {M : Fin n → ℝ}
    (hM : ∀ i, q * ‖boundaryPairing f y
      (modulatedTest (∂_{EuclideanSpace.single i (1:ℝ)} ψ) (hcs_deriv hψ _) ξ)‖ ≤ M i * K) :
    q * ‖boundaryPairing f y (modulatedTest (∂_{w} ψ) (hcs_deriv hψ w) ξ)‖
      ≤ 2 * (∑ i, M i) * K := by
  rw [dir_sum h hy w ξ ψ hψ]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq).trans ?_
  rw [Finset.mul_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, Complex.norm_real, mul_left_comm]
  exact (mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le w i).trans hw)
    (mul_nonneg hq (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left (hM i) zero_le_two)

theorem decay_A (h : Hyp C f k) {u : TemperedDistribution (RealSpace n) ℂ} (hu : IsBV C f u)
    {S V : Set (RealSpace n)} (hur : RapidOn u S V) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    ∀ (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ), tsupport ψ ⊆ S →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ θ ∈ C, ‖θ‖ ≤ 1 → ∀ s : ℝ, 0 < s → ∀ ξ ∈ V, δ * ‖ξ‖ ≤ ⟪θ, ξ⟫_ℝ →
        (1 + ‖ξ‖) ^ j * ‖boundaryPairing f (s • θ) (modulatedTest ψ hψ ξ)‖
          ≤ M * (1 + ‖ξ‖) ^ (k + 2) := by
  induction j with
  | zero =>
    intro ψ hψ _
    obtain ⟨M, hM, hb⟩ := poly_F h ψ hψ
    refine ⟨M, hM, fun θ hθ _ s hs ξ _ _ => ?_⟩
    rw [pow_zero, one_mul]
    exact hb _ (h.rad θ hθ s hs) ξ
  | succ j ih =>
    intro ψ hψ hsupp
    obtain ⟨M₀, hM₀, hb⟩ := poly_F h ψ hψ
    obtain ⟨L, hL⟩ := hur ψ hψ hsupp (j + 1)
    choose M hM hi using fun i : Fin n =>
      ih (∂_{EuclideanSpace.single i (1:ℝ)} ψ) (hcs_deriv hψ _)
        ((SchwartzMap.tsupport_lineDerivOp_subset _ ψ).trans hsupp)
    have hS : 0 ≤ 2 * ∑ i, M i := mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => hM i)
    have hS' : 0 ≤ (2 * ∑ i, M i) / δ := div_nonneg hS hδ.le
    have hM₀' : 0 ≤ 2 ^ (j + 1) * M₀ := mul_nonneg (pow_nonneg zero_le_two _) hM₀
    refine ⟨2 ^ (j + 1) * M₀ + |L| + (2 * ∑ i, M i) / δ,
      add_nonneg (add_nonneg hM₀' (abs_nonneg L)) hS', fun θ hθ hθ1 s hs ξ hξV hξ => ?_⟩
    have hX : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg ξ)
    have hX0 : 0 < 1 + ‖ξ‖ := zero_lt_one.trans_le hX
    have hP : 1 ≤ (1 + ‖ξ‖) ^ (k + 2) := one_le_pow₀ hX
    have hP0 : 0 ≤ (1 + ‖ξ‖) ^ (k + 2) := zero_le_one.trans hP
    have t1 := mul_nonneg hM₀' hP0
    have t2 := mul_nonneg (abs_nonneg L) hP0
    have t3 := mul_nonneg hS' hP0
    rw [add_mul, add_mul]
    rcases le_total ‖ξ‖ 1 with hc | hc
    · have := decay_low (j + 1) (k + 2) hX0.le (by linarith) hM₀ (hb _ (h.rad θ hθ s hs) ξ)
      linarith
    have ha : δ * (1 + ‖ξ‖) ≤ 2 * Real.pi * ⟪θ, ξ⟫_ℝ := decay_rate hδ hc hξ
    have ha0 : 0 < 2 * Real.pi * ⟪θ, ξ⟫_ℝ := (mul_pos hδ hX0).trans_le ha
    have hq : 0 < (1 + ‖ξ‖) ^ j := pow_pos hX0 j
    have hG : ∀ r : ℝ, 0 < r → HasDerivAt
        (fun r : ℝ => boundaryPairing f (r • θ) (modulatedTest ψ hψ ξ))
        (-((2 * Real.pi * ⟪θ, ξ⟫_ℝ : ℝ) : ℂ)
            * boundaryPairing f (r • θ) (modulatedTest ψ hψ ξ)
          + -Complex.I * boundaryPairing f (r • θ)
              (modulatedTest (∂_{θ} ψ) (hcs_deriv hψ θ) ξ)) r := by
      intro r hr
      have h1 := hasDerivAt_mod h 0 θ ξ r (by rw [zero_add]; exact h.rad θ hθ r hr) ψ hψ
      simp only [zero_add] at h1
      rw [real_inner_comm] at h1
      exact h1
    have hH : ∀ r : ℝ, 0 < r → ‖-Complex.I * boundaryPairing f (r • θ)
        (modulatedTest (∂_{θ} ψ) (hcs_deriv hψ θ) ξ)‖
          ≤ 2 * (∑ i, M i) * (1 + ‖ξ‖) ^ (k + 2) / (1 + ‖ξ‖) ^ j := by
      intro r hr
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, le_div_iff₀' hq]
      exact decay_dir h (h.rad θ hθ r hr) (hθ1.trans one_le_two) ξ ψ hψ hq.le
        fun i => hi i θ hθ hθ1 r hr ξ hξV hξ
    have hlim : Tendsto (fun r : ℝ => boundaryPairing f (r • θ) (modulatedTest ψ hψ ξ))
        (𝓝[>] 0) (𝓝 (localizedFourier u ψ hψ ξ)) := by
      refine (hu (modulatedTest ψ hψ ξ)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h1 : Tendsto (fun r : ℝ => r • θ) (𝓝 0) (𝓝 ((0:ℝ) • θ)) :=
          (continuous_id.smul continuous_const).tendsto _
        rw [zero_smul] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun r hr => h.rad θ hθ r hr
    have key : ‖boundaryPairing f (s • θ) (modulatedTest ψ hψ ξ)‖
        ≤ ‖localizedFourier u ψ hψ ξ‖
          + 2 * (∑ i, M i) * (1 + ‖ξ‖) ^ (k + 2) / (1 + ‖ξ‖) ^ j
            / (2 * Real.pi * ⟪θ, ξ⟫_ℝ) := by
      refine ge_of_tendsto (hlim.norm.add_const _) ?_
      filter_upwards [Ioc_mem_nhdsGT hs] with r₀ hr₀
      refine (ode_bound ha0 hr₀.2 (fun r hr => hG r (hr₀.1.trans_le hr.1))
        (fun r hr => hH r (hr₀.1.trans_le hr.1))).trans (add_le_add ?_ le_rfl)
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      exact neg_nonpos.2 (mul_nonneg ha0.le (sub_nonneg.2 hr₀.2))
    have e1 : (1 + ‖ξ‖) ^ (j + 1) * ‖localizedFourier u ψ hψ ξ‖ ≤ |L| * (1 + ‖ξ‖) ^ (k + 2) :=
      ((hL ξ hξV).trans (le_abs_self L)).trans (le_mul_of_one_le_right (abs_nonneg L) hP)
    have e2 := decay_div j hδ hX0 ha (mul_nonneg hS hP0)
    have e3 := mul_le_mul_of_nonneg_left key (pow_nonneg hX0.le (j + 1))
    rw [mul_add] at e3
    have e4 : 2 * (∑ i, M i) * (1 + ‖ξ‖) ^ (k + 2) / δ
        = 2 * (∑ i, M i) / δ * (1 + ‖ξ‖) ^ (k + 2) := mul_div_right_comm _ _ _
    linarith

theorem decay_B (h : Hyp C f k) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    ∀ (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ η ∈ C, ‖η‖ ≤ 2 → ∀ y ∈ C, ∀ ξ, ⟪η, ξ⟫_ℝ ≤ -(δ * ‖ξ‖) →
        (1 + ‖ξ‖) ^ j * ‖boundaryPairing f y (modulatedTest ψ hψ ξ)‖
          ≤ M * (1 + ‖ξ‖) ^ (k + 2) := by
  induction j with
  | zero =>
    intro ψ hψ
    obtain ⟨M, hM, hb⟩ := poly_F h ψ hψ
    refine ⟨M, hM, fun η _ _ y hy ξ _ => ?_⟩
    rw [pow_zero, one_mul]
    exact hb y hy ξ
  | succ j ih =>
    intro ψ hψ
    obtain ⟨M₀, hM₀, hb⟩ := poly_F h ψ hψ
    obtain ⟨E, hE, he⟩ := decay_exp (j + 1) hδ
    choose M hM hi using fun i : Fin n =>
      ih (∂_{EuclideanSpace.single i (1:ℝ)} ψ) (hcs_deriv hψ _)
    have hS : 0 ≤ 2 * ∑ i, M i := mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => hM i)
    have hS' : 0 ≤ (2 * ∑ i, M i) / δ := div_nonneg hS hδ.le
    have hM₀' : 0 ≤ 2 ^ (j + 1) * M₀ := mul_nonneg (pow_nonneg zero_le_two _) hM₀
    have hEM : 0 ≤ E * M₀ := mul_nonneg hE hM₀
    refine ⟨2 ^ (j + 1) * M₀ + E * M₀ + (2 * ∑ i, M i) / δ,
      add_nonneg (add_nonneg hM₀' hEM) hS', fun η hη hη2 y hy ξ hξ => ?_⟩
    have hX : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg ξ)
    have hX0 : 0 < 1 + ‖ξ‖ := zero_lt_one.trans_le hX
    have hP0 : 0 ≤ (1 + ‖ξ‖) ^ (k + 2) := pow_nonneg hX0.le _
    have t1 := mul_nonneg hM₀' hP0
    have t2 := mul_nonneg hEM hP0
    have t3 := mul_nonneg hS' hP0
    rw [add_mul, add_mul]
    rcases le_total ‖ξ‖ 1 with hc | hc
    · have := decay_low (j + 1) (k + 2) hX0.le (by linarith) hM₀ (hb y hy ξ)
      linarith
    have ha : δ * (1 + ‖ξ‖) ≤ 2 * Real.pi * -⟪η, ξ⟫_ℝ := decay_rate hδ hc (le_neg_of_le_neg hξ)
    have ha0 : 0 < 2 * Real.pi * -⟪η, ξ⟫_ℝ := (mul_pos hδ hX0).trans_le ha
    have hq : 0 < (1 + ‖ξ‖) ^ j := pow_pos hX0 j
    have hmem : ∀ r ∈ Icc (0:ℝ) 1, y + (1 - r) • η ∈ C := fun r hr =>
      h.add_mem hy hη (sub_nonneg.2 hr.2)
    have hG : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt
        (fun r : ℝ => boundaryPairing f (y + (1 - r) • η) (modulatedTest ψ hψ ξ))
        (-((2 * Real.pi * -⟪η, ξ⟫_ℝ : ℝ) : ℂ)
            * boundaryPairing f (y + (1 - r) • η) (modulatedTest ψ hψ ξ)
          + Complex.I * boundaryPairing f (y + (1 - r) • η)
              (modulatedTest (∂_{η} ψ) (hcs_deriv hψ η) ξ)) r := by
      intro r hr
      have h1 := (hasDerivAt_mod h y η ξ (1 - r) (hmem r hr) ψ hψ).comp_const_sub 1 r
      rw [real_inner_comm] at h1
      refine h1.congr_deriv ?_
      push_cast
      ring
    have hH : ∀ r ∈ Icc (0:ℝ) 1, ‖Complex.I * boundaryPairing f (y + (1 - r) • η)
        (modulatedTest (∂_{η} ψ) (hcs_deriv hψ η) ξ)‖
          ≤ 2 * (∑ i, M i) * (1 + ‖ξ‖) ^ (k + 2) / (1 + ‖ξ‖) ^ j := by
      intro r hr
      rw [norm_mul, Complex.norm_I, one_mul, le_div_iff₀' hq]
      exact decay_dir h (hmem r hr) hη2 ξ ψ hψ hq.le
        fun i => hi i η hη hη2 _ (hmem r hr) ξ hξ
    have key := ode_bound ha0 zero_le_one hG hH
    simp only [sub_self, zero_smul, add_zero, sub_zero, mul_one, one_smul] at key
    have hyη : y + η ∈ C := by
      have := h.add_mem hy hη zero_le_one
      rwa [one_smul] at this
    have e1 := mul_le_mul (he _ hX0.le _ ha) (hb _ hyη ξ) (norm_nonneg _) hE
    have e2 := decay_div j hδ hX0 ha (mul_nonneg hS hP0)
    have e3 := mul_le_mul_of_nonneg_left key (pow_nonneg hX0.le (j + 1))
    rw [mul_add, ← mul_assoc] at e3
    rw [← mul_assoc E] at e1
    have e4 : 2 * (∑ i, M i) * (1 + ‖ξ‖) ^ (k + 2) / δ
        = 2 * (∑ i, M i) / δ * (1 + ‖ξ‖) ^ (k + 2) := mul_div_right_comm _ _ _
    linarith

theorem caseA (h : Hyp C f k) {u : TemperedDistribution (RealSpace n) ℂ} (hu : IsBV C f u)
    {S V : Set (RealSpace n)} (hV0 : 0 ∉ V) (hur : RapidOn u S V) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∀ (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ), tsupport ψ ⊆ S →
      ∃ M : ℝ, ∀ θ ∈ C, ‖θ‖ ≤ 1 → ∀ s : ℝ, 0 < s → ∀ ξ ∈ V, δ * ‖ξ‖ ≤ ⟪θ, ξ⟫_ℝ →
        (1 + ‖ξ‖) ^ N * ‖boundaryPairing f (s • θ) (modulatedTest ψ hψ ξ)‖ ≤ M := by
  intro ψ hψ hs
  obtain ⟨M, _, hM⟩ := decay_A h hu hur hδ (N + (k + 2)) ψ hψ hs
  exact ⟨M, fun θ hθ hθ1 s hs ξ hξV hξ => decay_cancel N (k + 2)
    (zero_lt_one.trans_le (le_add_of_nonneg_right (norm_nonneg ξ)))
    (hM θ hθ hθ1 s hs ξ hξV hξ)⟩

theorem caseB (h : Hyp C f k) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∀ (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ),
      ∃ M : ℝ, ∀ η ∈ C, ‖η‖ ≤ 2 → ∀ y ∈ C, ∀ ξ, ⟪η, ξ⟫_ℝ ≤ -(δ * ‖ξ‖) →
        (1 + ‖ξ‖) ^ N * ‖boundaryPairing f y (modulatedTest ψ hψ ξ)‖ ≤ M := by
  intro ψ hψ
  obtain ⟨M, _, hM⟩ := decay_B h hδ (N + (k + 2)) ψ hψ
  exact ⟨M, fun η hη hη2 y hy ξ hξ => decay_cancel N (k + 2)
    (zero_lt_one.trans_le (le_add_of_nonneg_right (norm_nonneg ξ))) (hM η hη hη2 y hy ξ hξ)⟩

theorem F_rapid (h : Hyp C f k) {u : TemperedDistribution (RealSpace n) ℂ} (hu : IsBV C f u)
    {D S V : Set (RealSpace n)} (hD : ProperSubcone D C) (hV0 : 0 ∉ V) (hur : RapidOn u S V)
    (N : ℕ) (ψ : 𝓢(RealSpace n, ℂ)) (hψ : HasCompactSupport ψ) (hs : tsupport ψ ⊆ S) :
    ∃ M : ℝ, ∀ y ∈ D \ {0}, ∀ ξ ∈ V,
      (1 + ‖ξ‖) ^ N * ‖boundaryPairing f y (modulatedTest ψ hψ ξ)‖ ≤ M := by
  have hK : IsCompact (closure {y ∈ D | ‖y‖ = 1}) :=
    (isCompact_sphere (0 : RealSpace n) 1).of_isClosed_subset isClosed_closure
      (closure_minimal (fun y hy => by simpa using hy.2) Metric.isClosed_sphere)
  obtain ⟨r, hr, hrC⟩ := hK.exists_cthickening_subset_open h.op hD.2.2
  set δ : ℝ := min (r / 2) (1 / 2) with hδd
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδr : 2 * δ ≤ r := by linarith [min_le_left (r / 2) (1 / 2 : ℝ)]
  have hδ1 : 2 * δ ≤ 1 := by linarith [min_le_right (r / 2) (1 / 2 : ℝ)]
  obtain ⟨M1, h1⟩ := caseA h hu hV0 hur hδ N ψ hψ hs
  obtain ⟨M2, h2⟩ := caseB h hδ N ψ hψ
  refine ⟨max M1 M2, fun y hy ξ hξ => ?_⟩
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy.2
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 fun e => hV0 (e ▸ hξ)
  set θ : RealSpace n := ‖y‖⁻¹ • y with hθ
  have hθ1 : ‖θ‖ = 1 := by
    rw [hθ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
  have hθD : θ ∈ D := hD.1 y hy.1 _ (inv_pos.2 hy0)
  have hyθ : ‖y‖ • θ = y := by rw [hθ, smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]
  rcases le_or_gt (δ * ‖ξ‖) ⟪θ, ξ⟫_ℝ with hc | hc
  · have := h1 θ (hD.2.1 hθD) hθ1.le ‖y‖ hy0 ξ hξ hc
    rw [hyθ] at this
    exact this.trans (le_max_left _ _)
  · have hn1 : ‖(2 * δ * ‖ξ‖⁻¹) • ξ‖ = 2 * δ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hξ0.ne',
        mul_one]
    refine (h2 (θ - (2 * δ * ‖ξ‖⁻¹) • ξ) (hrC ?_) ?_ y (hD.2.1 hy.1) ξ ?_).trans
      (le_max_right _ _)
    · refine Metric.mem_cthickening_of_dist_le _ θ r _ (subset_closure ⟨hθD, hθ1⟩) ?_
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, hn1]
      exact hδr
    · linarith [norm_sub_le θ ((2 * δ * ‖ξ‖⁻¹) • ξ)]
    · rw [inner_sub_left, real_inner_smul_left ξ ξ, real_inner_self_eq_norm_sq]
      have : 2 * δ * ‖ξ‖⁻¹ * ‖ξ‖ ^ 2 = 2 * δ * ‖ξ‖ := by field_simp
      rw [this]
      linarith

theorem main_zero (hn : 0 < n) (hop : IsOpen C) (hrad : RadialCone C)
    (han : AnalyticOnNhd ℂ f (tube C))
    (hbd : ∀ x y, y ∈ C → y ≠ 0 → ‖f (tubePoint x y)‖ ≤ 1 / ‖y‖ ^ k)
    (h0 : (0 : RealSpace n) ∈ C) :
    ∃ u : TemperedDistribution (RealSpace n) ℂ, ∀ y, y ≠ 0 → ∀ φ : 𝓢(RealSpace n, ℂ),
      boundaryPairing f y φ = u φ := by
  obtain ⟨a, ha⟩ := const_of_zero_mem hn hop hrad han hbd h0
  refine ⟨ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
    (a • SchwartzMap.integralCLM ℂ (volume : Measure (RealSpace n))), fun y hy φ => ?_⟩
  have : boundaryPairing f y φ = a * ∫ x, φ x := by
    unfold boundaryPairing
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [ha x y hy])
  rw [this]
  change _ = a * SchwartzMap.integralCLM ℂ volume φ
  rw [SchwartzMap.integralCLM_apply]

theorem main' : type_of% @OMA.S_mo_360043.main := by
  intro n hn C f k hne hop hcvx hrad han hbd
  by_cases h0 : (0 : RealSpace n) ∈ C
  · obtain ⟨u, hu⟩ := main_zero hn hop hrad han hbd h0
    refine ⟨u, fun D _ => ⟨fun φ => ?_, ?_⟩⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hu y hy.2 φ).symm
    · intro φ hφ V _ _ _ _ N ε hε
      filter_upwards [self_mem_nhdsWithin] with y hy ξ _
      have : boundaryPairing f y (modulatedTest φ hφ ξ) - localizedFourier u φ hφ ξ = 0 :=
        sub_eq_zero.2 (hu y hy.2 _)
      rw [this, norm_zero, mul_zero]
      exact hε.le
  have h : Hyp C f k := ⟨hne, hop, hcvx, hrad, han, hbd, h0⟩
  obtain ⟨u, hu⟩ := exists_u h
  refine ⟨u, fun D hD => ?_⟩
  have hle : 𝓝[D \ {0}] (0 : RealSpace n) ≤ 𝓝[C] 0 :=
    nhdsWithin_mono _ fun y hy => hD.2.1 hy.1
  refine ⟨fun φ => (hu φ).mono_left hle, ?_⟩
  intro φ hφ V hV hVc hV0 hdis N ε hε
  have hreg : ∀ x ∈ tsupport φ, ∀ ξ ∈ V, RegularAt u x ξ := by
    intro x hx ξ hξ
    by_contra hc
    exact Set.disjoint_left.1 hdis (Set.mk_mem_prod hx hξ) ⟨fun e => hV0 (e ▸ hξ), hc⟩
  have hur := u_rapid h hu hφ.isCompact hV hVc hV0 hreg
  obtain ⟨M1, h1⟩ := hur φ hφ subset_rfl (N + 1)
  obtain ⟨M2, h2⟩ := F_rapid h hu hD hV0 hur (N + 1) φ hφ subset_rfl
  set R : ℝ := |(M1 + M2) / ε| with hR
  have hR0 : 0 ≤ R := abs_nonneg _
  have hp : 0 < (1 + R) ^ N := by positivity
  filter_upwards [hle (low_freq h hu φ hφ R (div_pos hε hp)), self_mem_nhdsWithin]
    with y hy hyD ξ hξ
  rcases le_or_gt ‖ξ‖ R with hc | hc
  · calc _ ≤ (1 + R) ^ N * (ε / (1 + R) ^ N) := by
          gcongr
          exact hy ξ hc
      _ = ε := by field_simp
  · have e1 := h1 ξ hξ
    have e2 := h2 y hyD ξ hξ
    have hq : 0 < 1 + ‖ξ‖ := by positivity
    have e3 : (1 + ‖ξ‖) ^ (N + 1) *
        ‖boundaryPairing f y (modulatedTest φ hφ ξ) - localizedFourier u φ hφ ξ‖ ≤ M1 + M2 := by
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
      rw [mul_add]
      linarith
    have e4 : M1 + M2 ≤ ε * (1 + ‖ξ‖) := by
      have := (le_abs_self ((M1 + M2) / ε)).trans hc.le
      rw [div_le_iff₀ hε] at this
      nlinarith
    rw [pow_succ] at e3
    refine le_of_mul_le_mul_right (a := 1 + ‖ξ‖) ?_ hq
    calc _ = _ := by ring
      _ ≤ _ := e3.trans e4

end

end TubeBoundary

theorem OMA.solution : type_of% @OMA.S_mo_360043.main := TubeBoundary.main'
