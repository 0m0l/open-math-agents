import OMAStatements.S_mo_264144
import Mathlib

/-!
# Self-similar traces of curves rolling inside themselves

The curvature comparison at contact forces strict convexity. The tangent and radial
angles then give positive traversal of the trace and bounded drift of its arc-length
phase. Averaging the support, speed and signed-area identities forces the trace
scale to equal one minus the rolling scale. Equality of the supports at every
phase makes the material radii perpendicular to the tangent, so the boundary
has constant distance from the material marker.
-/

-- Credit: @RiverMint78


/-! ## Turning number and strict tangent support -/

section

section

open Complex Filter Set
open scoped ComplexConjugate Interval

namespace RollingAngle

/-- A differentiable unit complex tangent has only angular velocity. -/
theorem unit_tangent_derivative {T V : ℝ → ℂ}
    (hT : ∀ x, HasDerivAt T (V x) x) (hunit : ∀ x, ‖T x‖ = 1) (x : ℝ) :
    let κ := (V x * conj (T x)).im
    HasDerivAt T ((κ : ℂ) * I * T x) x := by
  have hunitMul (y : ℝ) : T y * conj (T y) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hunit]
    simp
  have hconj' := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hT x)
  have hconj : HasDerivAt (fun y => conj (T y)) (conj (V x)) x := by
    simpa only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, Function.comp_def] using hconj'
  have hp := (hT x).mul hconj
  have hval : V x * conj (T x) + T x * conj (V x) = 0 := by
    have hp' := hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (hunitMul y).symm)
    exact hp'.unique (hasDerivAt_const x (1 : ℂ))
  have hz : (V x * conj (T x)).re = 0 := by
    have hh := congrArg Complex.re hval
    simp only [add_re, mul_re, conj_re, conj_im, zero_re] at hh ⊢
    linarith
  have heq : V x * conj (T x) = ((V x * conj (T x)).im : ℂ) * I := by
    apply Complex.ext <;> simp [mul_re, mul_im, hz]
  dsimp only
  apply (hT x).congr_deriv
  rw [← heq, mul_assoc, mul_comm (conj (T x)) (T x), hunitMul x, mul_one]

/-- Integrating the angular velocity lifts the unit tangent to a real angle. -/
theorem exists_angle_lift {T : ℝ → ℂ} {κ : ℝ → ℝ}
    (hT : ∀ x, HasDerivAt T ((κ x : ℂ) * I * T x) x)
    (hunit : ∀ x, ‖T x‖ = 1) (hκ : Continuous κ) :
    ∃ θ : ℝ → ℝ, (∀ x, HasDerivAt θ (κ x) x) ∧
      ∀ x, T x = exp ((θ x : ℂ) * I) := by
  let θ (x : ℝ) := (T 0).arg + ∫ y in 0..x, κ y
  have hdθ (x : ℝ) : HasDerivAt θ (κ x) x := by
    exact (intervalIntegral.integral_hasDerivAt_right (hκ.intervalIntegrable 0 x)
      hκ.aestronglyMeasurable.stronglyMeasurableAtFilter hκ.continuousAt).const_add (T 0).arg
  let g (x : ℝ) := exp (-(θ x : ℂ) * I) * T x
  have hdg (x : ℝ) : HasDerivAt g (0 : ℂ) x := by
    have hinner : HasDerivAt (fun y => -(θ y : ℂ) * I) (-(κ x : ℂ) * I) x :=
      ((hdθ x).ofReal_comp.neg).mul_const I
    have hexp : HasDerivAt (fun y => exp (-(θ y : ℂ) * I))
        ( (-(κ x : ℂ) * I) * exp (-(θ x : ℂ) * I)) x := by
      exact hinner.cexp.congr_deriv (mul_comm _ _)
    exact (hexp.mul (hT x)).congr_deriv (by ring)
  have hg (x : ℝ) : g x = g 0 :=
    is_const_of_deriv_eq_zero (fun y => (hdg y).differentiableAt)
      (fun y => (hdg y).deriv) x 0
  have hθ0 : θ 0 = (T 0).arg := by simp [θ]
  have hT0 : T 0 = exp (((T 0).arg : ℂ) * I) := by
    simpa [hunit] using (norm_mul_exp_arg_mul_I (T 0)).symm
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    rw [hθ0]
    conv_lhs => arg 2; rw [hT0]
    rw [← exp_add]
    simp
  refine ⟨θ, hdθ, fun x => ?_⟩
  have hx := (hg x).trans hg0
  dsimp only [g] at hx
  calc
    T x = exp ((θ x : ℂ) * I) * (exp (-(θ x : ℂ) * I) * T x) := by
      rw [← mul_assoc, ← exp_add]
      simp
    _ = exp ((θ x : ℂ) * I) := by rw [hx, mul_one]

end RollingAngle

end
section

open Complex Filter Set MeasureTheory
open scoped Topology Interval ComplexConjugate

namespace RollingTurning

noncomputable def avg (T : ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, T (z.1 + t * (z.2 - z.1))

theorem continuous_avg {T : ℝ → ℂ} (hT : Continuous T) : Continuous (avg T) := by
  unfold avg
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun z : (ℝ × ℝ) × ℝ =>
    T (z.1.1 + z.2 * (z.1.2 - z.1.1)))
  fun_prop

@[simp] theorem avg_diagonal (T : ℝ → ℂ) (x : ℝ) : avg T (x, x) = T x := by
  simp [avg]

theorem smul_avg {c T : ℝ → ℂ} (hT : Continuous T) (hc : ∀ x, HasDerivAt c (T x) x)
    (x y : ℝ) : (y - x) • avg T (x, y) = c y - c x := by
  have hlin (t : ℝ) : HasDerivAt (fun u : ℝ => x + u * (y-x)) (y - x) t := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const (y-x)).const_add x
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => c (x + u * (y-x)))
      ((y-x) • T (x + t * (y-x))) t :=
    (hc _).scomp t (hlin t)
  have hcont : Continuous (fun t : ℝ => (y-x) • T (x + t * (y-x))) := by fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => hd t) (hcont.intervalIntegrable _ _)
  simpa [avg, intervalIntegral.integral_smul] using hh

theorem avg_eq_div {c T : ℝ → ℂ} (hT : Continuous T) (hc : ∀ x, HasDerivAt c (T x) x)
    {x y : ℝ} (hne : x ≠ y) :
    avg T (x, y) = (c y - c x) / ((y-x : ℝ) : ℂ) := by
  apply (eq_div_iff (show ((y-x : ℝ) : ℂ) ≠ 0 by exact_mod_cast sub_ne_zero.mpr hne.symm)).2
  simpa only [real_smul, mul_comm] using smul_avg hT hc x y

/-- The difference of the two smooth divided differences extends the secant over
both the diagonal and the opposite corner of the triangle. -/
noncomputable def secant (T : ℝ → ℂ) (L : ℝ) (z : ℝ × ℝ) : ℂ :=
  avg T z - avg T (z.1, z.2 - L)

theorem continuous_secant {T : ℝ → ℂ} {L : ℝ} (hT : Continuous T) :
    Continuous (secant T L) :=
  (continuous_avg hT).sub ((continuous_avg hT).comp
    (continuous_fst.prodMk (continuous_snd.sub continuous_const)))

theorem secant_diagonal {c T : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hT : Continuous T) (hc : ∀ x, HasDerivAt c (T x) x)
    (hp : Function.Periodic c L) (x : ℝ) : secant T L (x, x) = T x := by
  rw [secant, avg_diagonal, avg_eq_div hT hc (show x ≠ x-L by linarith)]
  rw [hp.sub_eq x, sub_self, zero_div, sub_zero]

theorem secant_corner {c T : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hT : Continuous T) (hc : ∀ x, HasDerivAt c (T x) x)
    (hp : Function.Periodic c L) : secant T L (0, L) = -T 0 := by
  rw [secant, avg_eq_div hT hc hL.ne, hp.eq, sub_self, zero_div, sub_self,
    avg_diagonal, zero_sub]

theorem secant_eq {c T : ℝ → ℂ} {L x y : ℝ}
    (hT : Continuous T) (hc : ∀ x, HasDerivAt c (T x) x)
    (hp : Function.Periodic c L) (hxy : x < y) (hxyL : y - x < L) :
    secant T L (x, y) =
      ((1/(y-x) + 1/(L-(y-x)) : ℝ) : ℂ) * (c y - c x) := by
  rw [secant, avg_eq_div hT hc hxy.ne, avg_eq_div hT hc (show x ≠ y-L by linarith),
    hp.sub_eq y]
  simp only [ofReal_add, ofReal_div, ofReal_one]
  have hd : ((y - x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hxy.ne'
  have hd' : ((L - (y - x) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hxyL.ne'
  have hsub : ((y - L - x : ℝ) : ℂ) = -((L - (y - x) : ℝ) : ℂ) := by
    simp only [ofReal_sub]
    ring
  rw [hsub, div_neg]
  field_simp [hd, hd']
  ring

/-- Ordered pairs of phases in one closed period. -/
def triangle (L : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ L}

theorem convex_triangle (L : ℝ) : Convex ℝ (triangle L) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx₁, hx₂, hx₃⟩
  rcases hy with ⟨hy₁, hy₂, hy₃⟩
  change 0 ≤ a*x.1 + b*y.1 ∧ a*x.1 + b*y.1 ≤ a*x.2 + b*y.2 ∧
    a*x.2 + b*y.2 ≤ L
  exact ⟨add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hy₁),
    add_le_add (mul_le_mul_of_nonneg_left hx₂ ha) (mul_le_mul_of_nonneg_left hy₂ hb),
    calc
      a*x.2 + b*y.2 ≤ a*L + b*L :=
        add_le_add (mul_le_mul_of_nonneg_left hx₃ ha) (mul_le_mul_of_nonneg_left hy₃ hb)
      _ = L := by rw [← add_mul, hab, one_mul]⟩

theorem secant_ne_zero {c T : ℝ → ℂ} {L : ℝ}
    (hL : 0 < L) (hT : Continuous T) (hc : ∀ x, HasDerivAt c (T x) x)
    (hp : Function.Periodic c L) (hinj : InjOn c (Ico 0 L))
    (hTne : ∀ t, T t ≠ 0) (z : triangle L) : secant T L z ≠ 0 := by
  rcases z with ⟨⟨x,y⟩, hx, hxy, hy⟩
  change secant T L (x,y) ≠ 0
  change 0 ≤ x at hx
  change x ≤ y at hxy
  change y ≤ L at hy
  rcases hxy.eq_or_lt with rfl | hlt
  · rw [secant_diagonal hL hT hc hp]
    exact hTne x
  have hd : y-x ≤ L := by linarith
  rcases hd.eq_or_lt with hfull | hshort
  · have hx' : x=0 := by linarith
    have hy' : y=L := by linarith
    rw [hx', hy', secant_corner hL hT hc hp]
    exact neg_ne_zero.mpr (hTne 0)
  rw [secant_eq hT hc hp hlt hshort]
  apply mul_ne_zero
  · exact_mod_cast (add_pos (one_div_pos.mpr (sub_pos.mpr hlt))
      (one_div_pos.mpr (sub_pos.mpr hshort))).ne'
  apply sub_ne_zero.mpr
  by_cases hyL : y < L
  · exact fun he => hlt.ne (hinj ⟨hx, hlt.trans hyL⟩ ⟨hx.trans hlt.le, hyL⟩ he.symm)
  · have hyL' : y=L := le_antisymm hy (le_of_not_gt hyL)
    have hx0 : 0 < x := by linarith
    rw [hyL', hp.eq]
    exact fun he => hx0.ne (hinj ⟨le_rfl, hL⟩ ⟨hx, hlt.trans_le hy⟩ he)

theorem secant_edge_eq_neg {c T : ℝ → ℂ} {L y : ℝ} (hL : 0 < L)
    (hT : Continuous T) (hc : ∀ x, HasDerivAt c (T x) x)
    (hp : Function.Periodic c L) (hTp : Function.Periodic T L)
    (hy : y ∈ Icc 0 L) : secant T L (y, L) = -secant T L (0,y) := by
  obtain ⟨hy0, hyL⟩ := hy
  rcases hy0.eq_or_lt with hy0' | hy0'
  · subst y
    rw [secant_corner hL hT hc hp, secant_diagonal hL hT hc hp]
  rcases hyL.eq_or_lt with hyL' | hyL'
  · subst y
    rw [secant_diagonal hL hT hc hp, secant_corner hL hT hc hp, neg_neg, hTp.eq]
  rw [secant_eq hT hc hp hyL' (by linarith),
    secant_eq hT hc hp hy0' (by linarith), hp.eq, sub_zero, sub_sub_cancel]
  simp only [ofReal_add, ofReal_div, ofReal_one]
  ring

/-- A continuous angle starting at zero whose sine is nonnegative on a connected domain
has range contained in the first closed upper semicircle of angles. -/
private theorem first_semicircle {α : Type*} [TopologicalSpace α] [PreconnectedSpace α]
    (f : α → ℝ) (hf : Continuous f) (x₀ : α) (hf0 : f x₀ = 0)
    (hs : ∀ x, 0 ≤ Real.sin (f x)) (x : α) : f x ∈ Icc 0 Real.pi := by
  have hrange : IsPreconnected (range f) := isPreconnected_range hf
  have h0 : (0 : ℝ) ∈ range f := ⟨x₀,hf0⟩
  have hx : f x ∈ range f := mem_range_self x
  constructor
  · by_contra! hneg
    let y := max (f x) (-Real.pi / 2)
    have hy₁ : f x ≤ y := le_max_left _ _
    have hy₂ : y < 0 := max_lt_iff.mpr ⟨hneg, by linarith [Real.pi_pos]⟩
    have hy₃ : -Real.pi < y :=
      (show -Real.pi < -Real.pi / 2 by linarith [Real.pi_pos]).trans_le (le_max_right _ _)
    obtain ⟨t, ht⟩ := hrange.ordConnected.out hx h0 ⟨hy₁,hy₂.le⟩
    exact (not_lt_of_ge (ht ▸ hs t)) (Real.sin_neg_of_neg_of_neg_pi_lt hy₂ hy₃)
  · by_contra! hpos
    let y := min (f x) (3 * Real.pi / 2)
    have hy₁ : y ≤ f x := min_le_left _ _
    have hy₂ : Real.pi < y := lt_min hpos (by linarith [Real.pi_pos])
    have hy₃ : y < 2 * Real.pi :=
      (min_le_right (f x) (3 * Real.pi / 2)).trans_lt (by linarith [Real.pi_pos])
    obtain ⟨t, ht⟩ := hrange.ordConnected.out h0 hx
      ⟨Real.pi_pos.le.trans hy₂.le, hy₁⟩
    have hp := Real.sin_pos_of_pos_of_lt_pi
      (show 0 < y-Real.pi by linarith) (show y-Real.pi < Real.pi by linarith)
    have hsin := Real.sin_add_pi (y-Real.pi)
    rw [sub_add_cancel] at hsin
    have hst := hs t
    rw [ht] at hst
    linarith

/-- On the ordered phase triangle, the nonzero secants admit a continuous logarithm. -/
theorem secant_log_lift {c T : ℝ → ℂ} {L : ℝ}
    (hL : 0 < L) (hT : Continuous T) (hc : ∀ x, HasDerivAt c (T x) x)
    (hp : Function.Periodic c L) (hinj : InjOn c (Ico 0 L))
    (hTne : ∀ x, T x ≠ 0) :
    ∃ F : C(triangle L, ℂ),
      F ⟨(0,0), le_rfl, le_rfl, hL.le⟩ = 0 ∧
      ∀ z, exp (F z) = secant T L z / T 0 := by
  let a₀ : triangle L := ⟨(0,0), le_rfl, le_rfl, hL.le⟩
  have hconv := convex_triangle L
  let _ : ContractibleSpace (triangle L) := hconv.contractibleSpace ⟨_, a₀.property⟩
  let _ : LocallyPathConnectedSpace (triangle L) := hconv.locallyPathConnectedSpace
  let f : C(triangle L, {w : ℂ // w ≠ 0}) :=
    ⟨fun z => ⟨secant T L z / T 0, div_ne_zero (secant_ne_zero hL hT hc hp hinj hTne z) (hTne 0)⟩,
      ((continuous_secant hT).comp continuous_subtype_val |>.div_const (T 0)).subtype_mk _⟩
  have he : (⟨exp 0, exp_ne_zero 0⟩ : {w : ℂ // w ≠ 0}) = f a₀ := by
    ext
    change exp 0 = secant T L (0,0) / T 0
    rw [secant_diagonal hL hT hc hp, div_self (hTne 0), exp_zero]
  obtain ⟨F, hF, _⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts f a₀ 0 he
  refine ⟨F,hF.1, fun z => ?_⟩
  exact congrArg Subtype.val (congr_fun hF.2 z)

abbrev firstEdge {L : ℝ} (y : Icc (0 : ℝ) L) : triangle L :=
  ⟨(0,y), le_rfl, y.property.1, y.property.2⟩

abbrev lastEdge {L : ℝ} (y : Icc (0 : ℝ) L) : triangle L :=
  ⟨(y,L), y.property.1, y.property.2, le_rfl⟩

abbrev diagonal {L : ℝ} (y : Icc (0 : ℝ) L) : triangle L :=
  ⟨(y,y), y.property.1, le_rfl, y.property.2⟩

/-- The lift of the secant along the two boundary edges makes one complete turn,
when the first edge starts in the closed upper half-plane. -/
theorem diagonal_log_end {c T : ℝ → ℂ} {L : ℝ}
    (hL : 0 < L) (hT : Continuous T) (hc : ∀ x, HasDerivAt c (T x) x)
    (hp : Function.Periodic c L) (hTp : Function.Periodic T L)
    (hT0 : T 0 ≠ 0)
    (hleft : ∀ y ∈ Icc 0 L, 0 ≤ ((c y - c 0)/T 0).im)
    {F : C(triangle L, ℂ)}
    (hF0 : F ⟨(0,0),le_rfl,le_rfl,hL.le⟩ = 0)
    (hF : ∀ z, exp (F z) = secant T L z / T 0) :
    F ⟨(L,L),hL.le,le_rfl,le_rfl⟩ = 2 * Real.pi * I := by
  let U := Icc (0 : ℝ) L
  let b₀ : U := ⟨0,le_rfl,hL.le⟩
  let b₁ : U := ⟨L,hL.le,le_rfl⟩
  let first : U → ℂ := fun x => F (firstEdge x)
  let last : U → ℂ := fun x => F (lastEdge x)
  have hfirst : Continuous first :=
    F.continuous.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)
  have hlast : Continuous last :=
    F.continuous.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
  have hz : first b₀ = 0 := hF0
  have hE (y : U) : exp (first y) = secant T L (0,y) / T 0 := hF (firstEdge y)
  have hEl (y : U) : exp (last y) = secant T L (y,L) / T 0 := hF (lastEdge y)
  have him (y : U) : 0 ≤ (exp (first y)).im := by
    rw [hE]
    rcases y.property with ⟨hyn, hyL⟩
    rcases hyn.eq_or_lt with he | hyp
    · rw [← he, secant_diagonal hL hT hc hp, div_self hT0, one_im]
    rcases hyL.eq_or_lt with he | hyl
    · rw [he, secant_corner hL hT hc hp, neg_div, div_self hT0, neg_im, one_im, neg_zero]
    rw [secant_eq hT hc hp hyp (by linarith), sub_zero, mul_div_assoc]
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    apply mul_nonneg
    · exact add_nonneg (one_div_nonneg.mpr hyp.le) (one_div_nonneg.mpr (sub_nonneg.mpr hyl.le))
    · exact hleft _ y.property
  have hsin (y : U) : 0 ≤ Real.sin (first y).im := by
    have hi := him y
    rw [Complex.exp_im] at hi
    exact nonneg_of_mul_nonneg_right hi (Real.exp_pos _)
  let ist : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hbound : (first b₁).im ∈ Icc 0 Real.pi :=
    first_semicircle (fun z : U => (first z).im) (continuous_im.comp hfirst) b₀
      (by rw [hz, zero_im]) hsin b₁
  have hexp_one : exp (first b₁) = -1 := by
    rw [hE]
    change secant T L (0,L) / T 0 = -1
    rw [secant_corner hL hT hc hp, neg_div, div_self hT0]
  have hone : first b₁ = (Real.pi : ℂ) * I := by
    obtain ⟨n,hn⟩ := exp_eq_exp_iff_exists_int.mp (hexp_one.trans exp_pi_mul_I.symm)
    have hi := congrArg Complex.im hn
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_im, I_re, intCast_re, intCast_im] at hi
    norm_num at hi
    have hlow : (-1 : ℝ) < (n : ℝ) := by
      nlinarith [hbound.1, Real.pi_pos]
    have hupp : (n : ℝ) ≤ 0 := by
      nlinarith [hbound.2, Real.pi_pos]
    have hni : (-1 : ℤ) < n := by exact_mod_cast hlow
    have hni' : n ≤ 0 := by exact_mod_cast hupp
    rw [show n = 0 by omega] at hn
    simpa using hn
  have hmatch : (fun y : U => last y - (Real.pi : ℂ) * I) = first := by
    apply isCoveringMap_exp.eq_of_comp_eq (a := b₀)
      (hlast.sub continuous_const) hfirst
    · funext y
      apply Subtype.ext
      change exp (last y - (Real.pi : ℂ) * I) = exp (first y)
      rw [exp_sub, exp_pi_mul_I, hEl, hE, secant_edge_eq_neg hL hT hc hp hTp y.property,
        neg_div, div_neg, div_one, neg_neg]
    change first b₁ - (Real.pi : ℂ) * I = first b₀
    rw [hone, hz, sub_self]
  have h := congr_fun hmatch b₁
  change F ⟨(L,L),hL.le,le_rfl,le_rfl⟩ - (Real.pi : ℂ) * I = first b₁ at h
  rw [hone] at h
  calc
    F ⟨(L,L),hL.le,le_rfl,le_rfl⟩ = (Real.pi : ℂ) * I + (Real.pi : ℂ) * I :=
      sub_eq_iff_eq_add.mp h
    _ = 2 * Real.pi * I := by ring

/-- The tangent angle of a regular Jordan curve makes one positive turn under the
specified supporting-half-plane condition at the starting point. -/
theorem angle_turns_one {c T : ℝ → ℂ} {θ : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hT : Continuous T) (hc : ∀ x, HasDerivAt c (T x) x)
    (hp : Function.Periodic c L) (hTp : Function.Periodic T L)
    (hinj : InjOn c (Ico 0 L))
    (hleft : ∀ y ∈ Icc 0 L, 0 ≤ ((c y - c 0)/T 0).im)
    (hθ : Continuous θ) (hangle : ∀ x, T x = exp ((θ x : ℂ) * I)) :
    θ L = θ 0 + 2 * Real.pi := by
  have hTne (x : ℝ) : T x ≠ 0 := by rw [hangle]; exact exp_ne_zero _
  obtain ⟨F,hF0,hF⟩ := secant_log_lift hL hT hc hp hinj hTne
  let U := Icc (0 : ℝ) L
  let b₀ : U := ⟨0,le_rfl,hL.le⟩
  let b₁ : U := ⟨L,hL.le,le_rfl⟩
  let ist : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let d : U → ℂ := fun x => F (diagonal x)
  have hd : Continuous d := F.continuous.comp
    ((continuous_subtype_val.prodMk continuous_subtype_val).subtype_mk _)
  let l : U → ℂ := fun x => ((θ x - θ 0 : ℝ) : ℂ) * I
  have hl : Continuous l := by
    dsimp only [l]
    fun_prop
  have he : d = l := by
    refine isCoveringMap_exp.eq_of_comp_eq hd hl ?_ b₀ ?_
    · funext y
      apply Subtype.ext
      change exp (F (diagonal y)) = exp (((θ y - θ 0 : ℝ) : ℂ) * I)
      rw [hF, secant_diagonal hL hT hc hp]
      rw [hangle y, hangle 0, ← exp_sub, ofReal_sub, sub_mul]
    · change F ⟨(0,0),le_rfl,le_rfl,hL.le⟩ = ((θ 0 - θ 0 : ℝ) : ℂ) * I
      rw [hF0, sub_self, ofReal_zero, zero_mul]
  have h := congr_fun he b₁
  change F ⟨(L,L),hL.le,le_rfl,le_rfl⟩ = ((θ L - θ 0 : ℝ) : ℂ) * I at h
  rw [diagonal_log_end hL hT hc hp hTp (hTne 0) hleft hF0 hF] at h
  have hi := congrArg Complex.im h
  norm_num [mul_im] at hi
  linarith

/-- The derivative of a periodic differentiable function has the same period. -/
theorem tangent_periodic {c T : ℝ → ℂ} {L : ℝ}
    (hc : ∀ x, HasDerivAt c (T x) x) (hp : Function.Periodic c L) :
    Function.Periodic T L := by
  intro x
  have hlin : HasDerivAt (fun y : ℝ => y + L) 1 x := by
    simpa only [id_eq] using (hasDerivAt_id x).add_const L
  have hd := (hc (x+L)).scomp x hlin
  have hd' : HasDerivAt c (T (x + L)) x := by
    have hd0 : HasDerivAt (fun y => c (y+L)) (T (x+L)) x := by
      simpa only [Function.comp_def, one_smul] using hd
    rw [hp.funext] at hd0
    exact hd0
  exact hd'.unique (hc x)

/-- A continuous lift of a periodic unit complex tangent has the same angular
increment starting at each point. -/
theorem angle_shift {T : ℝ → ℂ} {θ : ℝ → ℝ} {L : ℝ}
    (hT : Function.Periodic T L) (hθ : Continuous θ)
    (hangle : ∀ x, T x = exp ((θ x : ℂ) * I))
    (hperiod : θ L = θ 0 + 2 * Real.pi) (x : ℝ) :
    θ (x + L) = θ x + 2 * Real.pi := by
  let f (y : ℝ) := (θ (y+L) : ℂ) * I
  let g (y : ℝ) := ((θ y + 2 * Real.pi : ℝ) : ℂ) * I
  have hf : Continuous f := by
    dsimp only [f]
    fun_prop
  have hg : Continuous g := by
    dsimp only [g]
    fun_prop
  have he : f = g := by
    refine isCoveringMap_exp.eq_of_comp_eq hf hg ?_ 0 ?_
    · funext y
      apply Subtype.ext
      change exp ((θ (y+L) : ℂ) * I) = exp (((θ y + 2 * Real.pi : ℝ) : ℂ) * I)
      rw [← hangle, hT, hangle, ofReal_add, ofReal_mul, ofReal_ofNat, add_mul, exp_add,
        exp_two_pi_mul_I, mul_one]
    · simp [f,g,hperiod]
  have hi := congrArg Complex.im (congr_fun he x)
  simpa only [f,g,mul_im,ofReal_re,ofReal_im,I_im,I_re,mul_one,mul_zero,add_zero] using hi

end RollingTurning

end
section

open Filter Set
open scoped Topology

namespace RollingComparison

/-- A continuous positive-period function achieves its global minimum. -/
private theorem periodic_min {f : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hc : Continuous f) (hp : Function.Periodic f L) :
    ∃ y, ∀ x, f y ≤ f x := by
  obtain ⟨y, _, hy⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) L)).exists_isMinOn
      ⟨0, le_rfl, hL.le⟩ hc.continuousOn
  refine ⟨y, fun x => ?_⟩
  have hlo := (le_div_iff₀ hL).mp (Int.floor_le (x / L))
  have hhi := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x / L))
  have hz : x - (⌊x / L⌋ : ℝ) * L ∈ Icc (0 : ℝ) L :=
    ⟨by linarith, by nlinarith⟩
  exact (hy hz).trans_eq (hp.sub_int_mul_eq ⌊x / L⌋)

/-- Local curvature comparison in a rolling motion forces strict positivity unless the
curvature vanishes identically. -/
theorem pos_of_rolling_comparison {f : ℝ → ℝ} {L s b : ℝ}
    (hL : 0 < L) (hs : 0 < s) (hs' : s < 1)
    (hc : Continuous f) (hp : Function.Periodic f L)
    (hcomp : ∀ r, s * f r ≤ f (b + r / s))
    (hn : ∃ x, f x ≠ 0) : ∀ x, 0 < f x := by
  obtain ⟨y, hy⟩ := periodic_min hL hc hp
  have harg : b + s * (y - b) / s = y := by
    field_simp
    ring
  have hnonneg : 0 ≤ f y := by
    have hstep := hcomp (s * (y - b))
    rw [harg] at hstep
    have hle := mul_le_mul_of_nonneg_left (hy (s * (y - b))) hs.le
    by_contra! hneg
    nlinarith
  have hnonneg' (x : ℝ) : 0 ≤ f x := hnonneg.trans (hy x)
  by_contra! h
  obtain ⟨z, hz⟩ := h
  have hzero : f z = 0 := le_antisymm hz (hnonneg' z)
  let a := -(s * b) / (1 - s)
  have ha : s * (a - b) = a := by
    dsimp [a]
    field_simp [ne_of_gt (sub_pos.mpr hs')]
    ring
  have hback (x : ℝ) (hx : f x = 0) : f (s * (x - b)) = 0 := by
    have harg' : b + s * (x - b) / s = x := by
      field_simp
      ring
    have hstep := hcomp (s * (x - b))
    rw [harg', hx] at hstep
    exact le_antisymm (nonpos_of_mul_nonpos_right hstep hs) (hnonneg' _)
  have hgrid (n : ℕ) (k : ℤ) : f (a + s ^ n * (z + (k : ℝ) * L - a)) = 0 := by
    induction n with
    | zero =>
      simp only [pow_zero, one_mul, add_sub_cancel]
      exact (hp.int_mul k z).trans hzero
    | succ n ih =>
      rw [show a + s ^ (n + 1) * (z + (k : ℝ) * L - a) =
          s * ((a + s ^ n * (z + (k : ℝ) * L - a)) - b) by
        rw [pow_succ]
        linear_combination -ha]
      exact hback _ ih
  obtain ⟨x, hx⟩ := hn
  let q (n : ℕ) := (x - a - s ^ n * (z - a)) / (s ^ n * L)
  let g (n : ℕ) := a + s ^ n * (z + (⌊q n⌋ : ℝ) * L - a)
  have hg (n : ℕ) : f (g n) = 0 := hgrid n ⌊q n⌋
  have hclose (n : ℕ) : dist (g n) x ≤ s ^ n * L := by
    have hpos : 0 < s ^ n * L := mul_pos (pow_pos hs n) hL
    have hlo : (⌊q n⌋ : ℝ) * (s ^ n * L) ≤ x - a - s ^ n * (z - a) :=
      (le_div_iff₀ hpos).mp (Int.floor_le (q n))
    have hhi : x - a - s ^ n * (z - a) < ((⌊q n⌋ : ℝ) + 1) * (s ^ n * L) :=
      (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one (q n))
    have hle : g n ≤ x := by dsimp [g]; nlinarith
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
    dsimp [g]
    nlinarith
  have hpow : Tendsto (fun n : ℕ => s ^ n * L) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs.le hs').mul_const L
  have hlim : Tendsto g atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) hclose hpow
  have hfx : Tendsto (fun n => f (g n)) atTop (𝓝 (f x)) := hc.continuousAt.tendsto.comp hlim
  apply hx
  exact tendsto_nhds_unique hfx (by simpa only [hg] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

end RollingComparison

end
section

open Complex Filter Set

namespace RollingTangent

open scoped Topology ComplexConjugate

/-- For a curve whose tangent angle increases by one turn over a period, the
tangent at a point supports the entire curve strictly away from that point. -/
theorem strict_tangent_support
    {c : ℝ → ℂ} {θ : ℝ → ℝ} {L r x : ℝ}
    (hc : ∀ t, HasDerivAt c (exp ((θ t : ℂ) * I)) t)
    (hm : StrictMono θ) (ht : θ (r + L) = θ r + 2 * Real.pi)
    (hclosed : c (r + L) = c r)
    (hrx : r < x) (hxr : x < r + L) :
    0 < (conj (exp ((θ r : ℂ) * I)) * (c x - c r)).im := by
  let f (z : ℝ) := (conj (exp ((θ r : ℂ) * I)) * (c z - c r)).im
  have hd (z : ℝ) : HasDerivAt f (Real.sin (θ z - θ r)) z := by
    have h := (hc z).sub_const (c r) |>.const_mul (conj (exp ((θ r : ℂ) * I)))
    have hh := imCLM.hasFDerivAt.comp_hasDerivAt z h
    have htr :
        conj (exp ((θ r : ℂ) * I)) * exp ((θ z : ℂ) * I) =
          exp (((θ z - θ r : ℝ) : ℂ) * I) := by
      rw [← exp_conj, ← exp_add]
      congr 1
      simp
      ring
    simpa only [f, Function.comp_def, imCLM_apply, htr, exp_ofReal_mul_I_im] using hh
  have fleft : f r = 0 := by simp [f]
  have fright : f (r + L) = 0 := by simp [f, hclosed]
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun z => (hd z).continuousAt
  by_cases hx : θ x ≤ θ r + Real.pi
  · have hfmono : StrictMonoOn f (Icc r x) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn
      intro y hy
      rw [interior_Icc] at hy
      rw [(hd y).deriv]
      exact Real.sin_pos_of_pos_of_lt_pi
        (sub_pos.mpr (hm hy.1)) (by linarith [hm hy.2])
    change 0 < f x
    rw [← fleft]
    exact hfmono ⟨le_rfl, hrx.le⟩ ⟨hrx.le, le_rfl⟩ hrx
  · have hfanti : StrictAntiOn f (Icc x (r + L)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn
      intro y hy
      rw [interior_Icc] at hy
      rw [(hd y).deriv]
      have hs := Real.sin_add_pi (θ y - θ r - Real.pi)
      rw [sub_add_cancel] at hs
      rw [hs]
      have hp := Real.sin_pos_of_pos_of_lt_pi
        (show 0 < θ y - θ r - Real.pi by linarith [lt_of_not_ge hx, hm hy.1])
        (show θ y - θ r - Real.pi < Real.pi by linarith [hm hy.2])
      linarith
    change 0 < f x
    rw [← fright]
    exact hfanti ⟨le_rfl, hxr.le⟩ ⟨hxr.le, le_rfl⟩ hxr

/-- The no-slip tangent relation determines the prescribed roller rotation, and
its derivative gives the derivative of the material marker trajectory. -/
theorem marker_hasDerivAt
    {c T R : ℝ → ℂ} {κ : ℝ → ℝ} {s b r : ℝ} {p : ℂ}
    (hs : s ≠ 0)
    (hc : ∀ x, HasDerivAt c (T x) x)
    (hT : ∀ x, HasDerivAt T ((κ x : ℂ) * I * T x) x)
    (hTne : ∀ x, T x ≠ 0)
    (hR : ∀ x, R x * T (b + x / s) = T x) :
    let A := fun x : ℝ => c x + R x * (p - (s : ℂ) * c (b + x / s))
    HasDerivAt A
      (((κ (b + r / s) / s - κ r : ℝ) : ℂ) * I * (c r - A r)) r := by
  let u (x : ℝ) := b + x / s
  have hu : HasDerivAt u (1 / s) r := by
    simpa only [u, id_eq] using ((hasDerivAt_id r).div_const s).const_add b
  have hcu : HasDerivAt (c ∘ u) ((1 / s : ℝ) • T (u r)) r :=
    (hc (u r)).scomp r hu
  have htu : HasDerivAt (T ∘ u) ((1 / s : ℝ) • ((κ (u r) : ℂ) * I * T (u r))) r :=
    (hT (u r)).scomp r hu
  have hre (x : ℝ) : R x = T x / T (u x) :=
    (eq_div_iff (hTne (u x))).mpr (hR x)
  have hr' := (hT r).div htu (hTne (u r))
  have hfunc : R = T / (T ∘ u) := funext hre
  have hval :
      ((κ r - κ (u r) / s : ℝ) : ℂ) * I * R r =
        ((κ r : ℂ) * I * T r * T (u r) -
          T r * ((1 / s : ℝ) • ((κ (u r) : ℂ) * I * T (u r)))) / T (u r) ^ 2 := by
    simp only [real_smul, ofReal_div, ofReal_one, ofReal_sub]
    rw [hre r]
    field_simp [hTne (u r), show (s : ℂ) ≠ 0 by exact_mod_cast hs]
  have hdR : HasDerivAt R (((κ r - κ (u r) / s : ℝ) : ℂ) * I * R r) r := by
    rw [hval, hfunc]
    exact hr'
  have hz : HasDerivAt (fun x => p - (s : ℂ) * c (u x)) (-T (u r)) r := by
    have hp' := (hcu.const_mul (s : ℂ)).const_sub p
    have he : -((s : ℂ) * ((1 / s : ℝ) • T (u r))) = -T (u r) := by
      simp only [real_smul, ofReal_div, ofReal_one]
      field_simp [show (s : ℂ) ≠ 0 by exact_mod_cast hs]
    rw [← he]
    exact hp'
  have ha := (hc r).add (hdR.mul hz)
  have htarget :
      ((κ (u r) / s - κ r : ℝ) : ℂ) * I *
          (c r - (c r + R r * (p - (s : ℂ) * c (u r)))) =
      T r + (((κ r - κ (u r) / s : ℝ) : ℂ) * I * R r * (p - (s : ℂ) * c (u r)) +
          R r * -T (u r)) := by
    rw [show T r = R r * T (u r) from (hR r).symm]
    simp only [ofReal_sub]
    ring
  dsimp only
  change HasDerivAt (c + R * fun x => p - (s : ℂ) * c (u x)) _ r
  rw [htarget]
  exact ha

/-- An outward normal characterizes a projection onto a support half-plane. Two
points satisfying the mutual support conditions for the same source coincide. -/
theorem eq_of_mutual_support {x a b : ℂ}
    (ha : (conj (x - a) * (b - a)).re ≤ 0)
    (hb : (conj (x - b) * (a - b)).re ≤ 0) : a = b := by
  have he :
      (conj (x - a) * (b - a)).re + (conj (x - b) * (a - b)).re =
        (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
    simp only [mul_re, conj_re, conj_im, sub_re, sub_im]
    ring
  have hre : a.re - b.re = 0 := by
    by_contra! h
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg (a.im - b.im)]
  have him : a.im - b.im = 0 := by
    by_contra! h
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg (a.re - b.re)]
  exact Complex.ext (sub_eq_zero.mp hre) (sub_eq_zero.mp him)

theorem periodic_of_support_projection {c A : ℝ → ℂ} {B : Set ℂ} {L : ℝ}
    (hp : Function.Periodic c L) (hA : ∀ r, A r ∈ B)
    (hproj : ∀ r y, y ∈ B → (conj (c r - A r) * (y - A r)).re ≤ 0) :
    Function.Periodic A L := by
  intro r
  apply eq_of_mutual_support (x := c r)
  · simpa only [hp r] using hproj (r + L) (A r) (hA r)
  · exact hproj r (A (r + L)) (hA (r + L))

/-- In an entire periodic curve with increasing once-turning tangent angle,
a tangent supporting half-plane meets the curve only at its tangent point. -/
theorem tangent_support_and_unique
    {c : ℝ → ℂ} {θ : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hp : Function.Periodic c L)
    (hc : ∀ t, HasDerivAt c (exp ((θ t : ℂ) * I)) t)
    (hm : StrictMono θ) (ht : ∀ r, θ (r + L) = θ r + 2 * Real.pi)
    (r x : ℝ) :
    0 ≤ (conj (exp ((θ r : ℂ) * I)) * (c x - c r)).im ∧
      ((conj (exp ((θ r : ℂ) * I)) * (c x - c r)).im = 0 ↔ c x = c r) := by
  let y := x - (⌊(x-r)/L⌋ : ℝ) * L
  have hlo := (le_div_iff₀ hL).mp (Int.floor_le ((x-r)/L))
  have hhi := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one ((x-r)/L))
  have hyr : r ≤ y := by dsimp [y]; linarith
  have hyL : y < r+L := by dsimp [y]; nlinarith
  have hcy : c y = c x := hp.sub_int_mul_eq ⌊(x-r)/L⌋
  rw [← hcy]
  rcases hyr.eq_or_lt with he | hlt
  · rw [← he, sub_self, mul_zero, zero_im]
    simp
  have hpos := strict_tangent_support hc hm (ht r) (hp r) hlt hyL
  refine ⟨hpos.le, ⟨fun h => (hpos.ne' h).elim, ?_⟩⟩
  intro h
  rw [h, sub_self, mul_zero, zero_im]

end RollingTangent

end
section

open Complex Filter Set
open scoped ComplexConjugate

namespace RollingSupport

/-- A ray that avoids a closed curve witnesses unboundedness of its complementary
component. The curve itself need not be assumed closed for this observation. -/
theorem unbounded_component_of_unit_ray {C : Set ℂ} {q w : ℂ}
    (hw : ‖w‖ = 1) (havoid : ∀ t : ℝ, 0 ≤ t → q+t • w ∈ Cᶜ) :
    ¬ Bornology.IsBounded (connectedComponentIn Cᶜ q) := by
  let f (t : ℝ) := q+t • w
  let ray := f '' Ici (0 : ℝ)
  have hf : Continuous f := by
    dsimp only [f]
    fun_prop
  have hcon : IsPreconnected ray := isPreconnected_Ici.image f hf.continuousOn
  have hq : q ∈ ray := ⟨0, mem_Ici.mpr le_rfl, by simp [f]⟩
  have hsub : ray ⊆ Cᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    exact havoid t ht
  have hcc : ray ⊆ connectedComponentIn Cᶜ q :=
    hcon.subset_connectedComponentIn hq hsub
  intro hb
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall q).mp (hb.subset hcc)
  let t := |R| + 1
  have ht : 0 ≤ t := by dsimp [t]; linarith [abs_nonneg R]
  have hle := hR (show f t ∈ ray from ⟨t, ht, rfl⟩)
  rw [Metric.mem_closedBall, dist_eq_norm] at hle
  change ‖q + t • w - q‖ ≤ R at hle
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hw, mul_one] at hle
  dsimp [t] at hle
  linarith [le_abs_self R]

/-- Any point in a bounded complementary component lies strictly on the inward side
of a supporting tangent to a plane curve. -/
theorem det_pos_of_bounded_complement {C : Set ℂ} {q a T : ℂ}
    (hT : ‖T‖ = 1) (hC : ∀ z ∈ C, 0 ≤ (conj T * (z-a)).im)
    (hq : q ∉ C) (hb : Bornology.IsBounded (connectedComponentIn Cᶜ q)) :
    0 < (conj T * (q-a)).im := by
  by_contra! hneg
  let w := -I*T
  have hw : ‖w‖ = 1 := by simp [w, hT]
  apply unbounded_component_of_unit_ray hw _ hb
  intro t ht
  by_cases he : t = 0
  · simpa only [he, zero_smul, add_zero, mem_compl_iff] using hq
  have ht' := lt_of_le_of_ne ht (Ne.symm he)
  intro hmem
  have hm := hC _ hmem
  have hunit : conj T * T = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hT]
    simp
  have hid : conj T * (q + t • w - a) =
      conj T * (q-a) + (t : ℂ) * (-I) := by
    rw [real_smul]
    dsimp [w]
    calc
      _ = conj T * (q-a) + (t : ℂ) * (-I) * (conj T*T) := by ring
      _ = _ := by rw [hunit, mul_one]
  rw [hid] at hm
  simp only [add_im, mul_im, ofReal_re, ofReal_im, neg_im, I_im, neg_re, I_re] at hm hneg
  linarith

end RollingSupport

end

end

/-! ## Orientation from the complementary components -/

section

open Function Set Bornology
open scoped ComplexConjugate

namespace RollingSides

def offset (c T : ℝ → ℂ) (r v : ℝ) : ℂ := c r+(v : ℂ)*Complex.I*T r

/-- Small offsets with the same sign all belong to one component of the complement. -/
theorem same_component {c T : ℝ → ℂ} {ε r s u v : ℝ}
    (hc : Continuous c) (hT : Continuous T)
    (hoff : ∀ r v, v ≠ 0 → |v| < ε → offset c T r v ∉ range c)
    (hu : |u| < ε) (hv : |v| < ε) (hsgn : 0 < u*v) :
    connectedComponentIn (range c)ᶜ (offset c T r u) =
      connectedComponentIn (range c)ᶜ (offset c T s v) := by
  let K : Set (ℝ×ℝ) := univ ×ˢ uIcc u v
  let F : ℝ×ℝ → ℂ := fun p => offset c T p.1 p.2
  have hFc : Continuous F := by
    unfold F offset
    fun_prop
  have hK : IsPreconnected K := isPreconnected_univ.prod isPreconnected_Icc
  have himg : F '' K ⊆ (range c)ᶜ := by
    rintro _ ⟨p, hp, rfl⟩
    have haux : p.2 ∈ uIcc u v := hp.2
    rw [uIcc, mem_Icc] at haux
    have hbu := abs_lt.mp hu
    have hbv := abs_lt.mp hv
    have hpos : p.2 ≠ 0 := by
      rcases mul_pos_iff.mp hsgn with h | h
      · exact ne_of_gt ((lt_min h.1 h.2).trans_le haux.1)
      · exact ne_of_lt (haux.2.trans_lt (max_lt h.1 h.2))
    have hbound : |p.2| < ε :=
      abs_lt.mpr ⟨(lt_min hbu.1 hbv.1).trans_le haux.1,
        haux.2.trans_lt (max_lt hbu.2 hbv.2)⟩
    exact hoff p.1 p.2 hpos hbound
  have h₁ : offset c T r u ∈ F '' K := ⟨(r,u),⟨mem_univ _,left_mem_uIcc⟩,rfl⟩
  have h₂ : offset c T s v ∈ F '' K := ⟨(s,v),⟨mem_univ _,right_mem_uIcc⟩,rfl⟩
  exact connectedComponentIn_eq
    ((hK.image F hFc.continuousOn).subset_connectedComponentIn h₁ himg h₂)

private theorem chord_is_normal {c T : ℝ → ℂ} {q : ℂ} {r : ℝ}
    (hd : HasDerivAt c (T r) r) (hn : ‖T r‖ = 1)
    (hq : q ≠ c r) (hm : ∀ y, ‖q-c r‖ ≤ ‖q-c y‖) :
    ∃ w : ℝ, w ≠ 0 ∧ q = offset c T r w := by
  let Z : ℝ → ℂ := fun x => q-c x
  have hZ : HasDerivAt Z (-T r) r := hd.const_sub q
  have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hZ
  have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hZ
  let g : ℝ → ℝ := fun x => Complex.normSq (Z x)
  have hder : HasDerivAt g (-2*(conj (T r)*Z r).re) r := by
    have h := (hRe.mul hRe).add (hIm.mul hIm)
    change HasDerivAt (fun x => (Z x).re*(Z x).re+(Z x).im*(Z x).im) _ r at h
    convert h using 1
    · ext x
      exact Complex.normSq_apply (Z x)
    · simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Function.comp_apply]
      ring
  have hmin : IsLocalMin g r := by
    apply Filter.Eventually.of_forall
    intro y
    simp only [g,Z,Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm y) _
  have hz : (conj (T r)*Z r).re = 0 := by
    have h := hmin.hasDerivAt_eq_zero hder
    linarith only [h]
  let w : ℝ := (conj (T r)*Z r).im
  have hcoord : conj (T r)*Z r = (w : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [w, hz, Complex.mul_re, Complex.mul_im]
  have hone : T r*conj (T r) = 1 := by rw [Complex.mul_conj',hn]; norm_num
  have hwq : q = offset c T r w := by
    unfold offset
    have h : Z r = (w : ℂ)*Complex.I*T r := by
      calc
        Z r = T r*(conj (T r)*Z r) := by rw [← mul_assoc,hone,one_mul]
        _ = _ := by rw [hcoord]; ring
    dsimp [Z] at h
    linear_combination h
  refine ⟨w,?_,hwq⟩
  intro hw
  apply hq
  simpa [offset,hw] using hwq

/-- The nearest curve point to an exterior point is reached along its normal.
Every proper point of the nearest-point segment belongs to the same component. -/
theorem exists_offset_in_same_component {c T : ℝ → ℂ} {q : ℂ} {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hc : Continuous c) (hp : Periodic c L)
    (hT : ∀ r, ‖T r‖ = 1) (hd : ∀ r, HasDerivAt c (T r) r) (hq : q ∉ range c) :
    ∃ r v, v ≠ 0 ∧ |v| < ε ∧
      connectedComponentIn (range c)ᶜ q =
        connectedComponentIn (range c)ᶜ (offset c T r v) := by
  have hK := hp.compact_of_continuous hL.ne' hc
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn (range_nonempty c)
    ((continuous_const.sub continuous_id).norm.continuousOn (s := range c))
  obtain ⟨r,rfl⟩ := hz
  have hmin' (y : ℝ) : ‖q-c r‖ ≤ ‖q-c y‖ := hmin (mem_range_self y)
  have hne : q ≠ c r := fun e => hq ⟨r,e.symm⟩
  obtain ⟨w, hw, hwq⟩ := chord_is_normal (hd r) (hT r) hne hmin'
  let F : ℝ → ℂ := fun x => c r+(x : ℂ)*(q-c r)
  have hFc : Continuous F := by dsimp [F]; fun_prop
  have hqF : F 1 = q := by simp [F]
  have hseg : F '' Ioc (0 : ℝ) 1 ⊆ (range c)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩
    rintro ⟨y,hy⟩
    have h := hmin' y
    rw [hy]
      at h
    have hdiff : q-F x = ((1-x : ℝ) : ℂ)*(q-c r) := by
      dsimp [F]
      push_cast
      ring
    rw [hdiff,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hx.2)] at h
    have hD : 0 < ‖q-c r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact (not_le_of_gt (by nlinarith only [mul_pos hx.1 hD])) h
  let a : ℝ := min (1/2) (ε/(2*|w|))
  have hwp : 0 < |w| := abs_pos.mpr hw
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have habs : |a*w| < ε := by
    rw [abs_mul, abs_of_pos ha]
    have hle : a*|w| ≤ ε/2 := by
      calc
        a*|w| ≤ (ε/(2*|w|))*|w| := mul_le_mul_of_nonneg_right (min_le_right _ _) hwp.le
        _ = ε/2 := by field_simp [hwp.ne']
    linarith only [hle,hε]
  have hoff : F a = offset c T r (a*w) := by
    unfold F offset
    have hq' : q-c r = (w : ℂ)*Complex.I*T r := by rw [hwq,offset,add_sub_cancel_left]
    rw [hq',Complex.ofReal_mul]
    ring
  refine ⟨r,a*w,mul_ne_zero ha.ne' hw,habs,?_⟩
  have hc' : IsPreconnected (F '' Ioc (0 : ℝ) 1) :=
    isPreconnected_Ioc.image F hFc.continuousOn
  have hq' : q ∈ F '' Ioc (0 : ℝ) 1 := ⟨1,⟨by norm_num,le_rfl⟩,hqF⟩
  exact connectedComponentIn_eq
    (hc'.subset_connectedComponentIn hq' hseg ⟨a,⟨ha,ha1⟩,hoff⟩)

/-- A rightmost phase determines a normal pointing toward a whole exterior ray. -/
theorem exists_rightmost_outside {c T : ℝ → ℂ} {L : ℝ}
    (hL : 0 < L) (hc : Continuous c) (hp : Periodic c L)
    (hT : ∀ r, ‖T r‖ = 1) (hd : ∀ r, HasDerivAt c (T r) r) :
    ∃ (r σ : ℝ), |σ| = 1 ∧ (σ : ℂ)*T r = Complex.I ∧
      (∀ y, (c y).re ≤ (c r).re) ∧
      ∀ (a : ℝ), 0 < a →
        ¬ IsBounded (connectedComponentIn (range c)ᶜ (offset c T r (-σ*a))) := by
  have hK := hp.compact_of_continuous hL.ne' hc
  obtain ⟨z,hz,hmax⟩ :=
    hK.exists_isMaxOn (range_nonempty c) Complex.continuous_re.continuousOn
  obtain ⟨r,rfl⟩ := hz
  have hmax' (y : ℝ) : (c y).re ≤ (c r).re := hmax (mem_range_self y)
  have hloc : IsLocalMax (fun x => (c x).re) r := Filter.Eventually.of_forall hmax'
  have hD := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hd r)
  have hzero : (T r).re = 0 := hloc.hasDerivAt_eq_zero hD
  let σ := (T r).im
  have hsq : σ^2 = 1 := by
    have hh := Complex.normSq_eq_norm_sq (T r)
    rw [Complex.normSq_apply, hzero, hT, zero_mul, zero_add, one_pow] at hh
    exact (pow_two σ).trans hh
  have hs : |σ| = 1 := by
    have hh := sq_abs σ
    rw [hsq] at hh
    nlinarith only [hh,abs_nonneg σ]
  have ht : (σ : ℂ)*T r = Complex.I := by
    apply Complex.ext
    · simp [Complex.mul_re,hzero]
    · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
        zero_mul,add_zero]
      exact (pow_two σ).symm.trans hsq
  refine ⟨r,σ,hs,ht,hmax',?_⟩
  intro a ha hb
  let F : ℝ → ℂ := fun x => c r+(x : ℂ)
  have hFc : Continuous F := by dsimp [F]; fun_prop
  have hoff : offset c T r (-σ*a) = F a := by
    unfold offset F
    have h : ((-σ*a : ℝ) : ℂ)*Complex.I*T r =
        -(a : ℂ)*Complex.I*((σ : ℂ)*T r) := by push_cast; ring
    rw [h,ht,mul_assoc,Complex.I_mul_I,mul_neg_one,neg_neg]
  rw [hoff] at hb
  have hseg : F '' Ioi (0 : ℝ) ⊆ (range c)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩
    rintro ⟨y,hy⟩
    have he : (c y).re = (c r).re+x := by simpa [F] using congrArg Complex.re hy
    have hx' : 0 < x := hx
    linarith only [hmax' y, he,hx']
  have hcomp : F '' Ioi (0 : ℝ) ⊆ connectedComponentIn (range c)ᶜ (F a) :=
    (isPreconnected_Ioi.image F hFc.continuousOn).subset_connectedComponentIn
      ⟨a,ha,rfl⟩ hseg
  obtain ⟨B,hB⟩ := hb.exists_norm_le
  let x := |B|+|(c r).re|+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hb' : ‖F x‖ ≤ B := hB _ (hcomp ⟨x,hx,rfl⟩)
  have hre : (F x).re ≤ ‖F x‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hr : (F x).re = (c r).re+x := by simp [F]
  dsimp [x] at hr
  linarith only [hb',hre,hr,le_abs_self B,neg_abs_le (c r).re]

/-- A bounded complementary component fixes the inward sign of every small
normal offset, including at a rightmost boundary phase. -/
theorem oriented_offsets {c T : ℝ → ℂ} {q : ℂ} {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hc : Continuous c) (hTc : Continuous T)
    (hp : Periodic c L) (hT : ∀ r, ‖T r‖ = 1) (hd : ∀ r, HasDerivAt c (T r) r)
    (hq : q ∉ range c) (hbounded : IsBounded (connectedComponentIn (range c)ᶜ q))
    (hoff : ∀ r v, v ≠ 0 → |v| < ε → offset c T r v ∉ range c) :
    ∃ (r₀ σ : ℝ), |σ| = 1 ∧ (σ : ℂ)*T r₀ = Complex.I ∧
      (∀ r, (c r).re ≤ (c r₀).re) ∧
      ∀ (r a : ℝ), 0 < a → a < ε →
        IsBounded (connectedComponentIn (range c)ᶜ (offset c T r (σ*a))) ∧
        ¬ IsBounded (connectedComponentIn (range c)ᶜ (offset c T r (-σ*a))) := by
  obtain ⟨r₀,σ,hσ,hT₀,hmax,houtside⟩ := exists_rightmost_outside hL hc hp hT hd
  obtain ⟨r₁,v,hv,hvsmall,heq⟩ := exists_offset_in_same_component hL hε hc hp hT hd hq
  have hb : IsBounded (connectedComponentIn (range c)ᶜ (offset c T r₁ v)) :=
    heq ▸ hbounded
  have hsv : 0 < σ*v := by
    have hs : σ ≠ 0 := by intro e; rw [e,abs_zero] at hσ; norm_num at hσ
    by_contra hn
    have hvneg : σ*v < 0 := lt_of_le_of_ne (le_of_not_gt hn) (mul_ne_zero hs hv)
    let k : ℝ := ε/2
    have hk : 0 < k := by dsimp [k]; positivity
    have hka : |-σ*k| < ε := by
      rw [abs_mul,abs_neg,hσ,one_mul,abs_of_pos hk]
      exact half_lt_self hε
    have hsgn : 0 < v*(-σ*k) := by
      have he : v*(-σ*k) = -(σ*v)*k := by ring
      rw [he]
      exact mul_pos (neg_pos.mpr hvneg) hk
    have he := same_component (r := r₁) (s := r₀) hc hTc hoff hvsmall hka hsgn
    exact houtside k hk (he ▸ hb)
  refine ⟨r₀,σ,hσ,hT₀,hmax,?_⟩
  intro r a ha hlt
  have hpos : |σ*a| < ε := by simpa only [abs_mul,hσ,one_mul,abs_of_pos ha] using hlt
  have hneg : |-σ*a| < ε := by simpa only [abs_mul,abs_neg,hσ,one_mul,abs_of_pos ha] using hlt
  have hsgn : 0 < v*(σ*a) := by
    rw [show v*(σ*a) = (σ*v)*a by ring]
    exact mul_pos hsv ha
  have e₁ := same_component (r := r₁) (s := r) hc hTc hoff hvsmall hpos hsgn
  have hsne : -σ*a ≠ 0 := by
    apply abs_pos.mp
    simpa only [abs_mul,abs_neg,hσ,one_mul,abs_of_pos ha] using ha
  have e₂ := same_component (r := r₀) (s := r) hc hTc hoff hneg hneg
    (by simpa only [pow_two] using (sq_pos_of_ne_zero hsne))
  exact ⟨e₁ ▸ hb,e₂ ▸ houtside a ha⟩

end RollingSides

end

/-! ## Uniform normal offsets and local graph order -/

section

open Function Set Filter
open scoped ComplexConjugate Topology

namespace RollingCollar

/-- The real component of a displacement along a given unit tangent. -/
def tangentCoordinate (T z : ℂ) : ℝ := (conj T*z).re

private theorem conjugate_mul_of_unit {T : ℂ} (hT : ‖T‖ = 1) : conj T*T = 1 := by
  rw [mul_comm, Complex.mul_conj', hT]
  norm_num

private theorem tangent_inner_pos {T U : ℂ} (hT : ‖T‖ = 1) (hclose : ‖U-T‖ < 1) :
    0 < tangentCoordinate T U := by
  have hnorm : ‖conj T*(U-T)‖ < 1 := by
    simpa only [norm_mul, Complex.norm_conj, hT, one_mul] using hclose
  have hre : |(conj T*(U-T)).re| < 1 :=
    (Complex.abs_re_le_norm _).trans_lt hnorm
  have hdiff : (conj T*(U-T)).re = tangentCoordinate T U-1 := by
    rw [mul_sub, conjugate_mul_of_unit hT, Complex.sub_re, Complex.one_re]
    rfl
  rw [hdiff, abs_lt] at hre
  linarith only [hre.1]

/-- A short arc has strictly increasing tangent coordinate uniformly over a full period. -/
theorem exists_uniform_tangent_chart {c T : ℝ → ℂ} {L : ℝ}
    (hL : 0 < L) (hc : Continuous c) (hT : Continuous T)
    (hderiv : ∀ x, HasDerivAt c (T x) x) (hunit : ∀ x, ‖T x‖ = 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ L/2 ∧
      ∀ r ∈ Icc (0 : ℝ) L,
        StrictMonoOn (fun x => tangentCoordinate (T r) (c x)) (Ioo (r-δ) (r+δ)) := by
  have huni : UniformContinuousOn T (Icc (-L) (2*L)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hT.continuousOn
  obtain ⟨ε, hε, hclose⟩ := Metric.uniformContinuousOn_iff.mp huni 1 zero_lt_one
  let δ : ℝ := min ε (L/2)
  have hδ : 0 < δ := lt_min hε (by positivity)
  have hδL : δ ≤ L/2 := min_le_right _ _
  refine ⟨δ,hδ,hδL,?_⟩
  intro r hr
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact ((Complex.continuous_re.comp (continuous_const.mul hc)).continuousOn)
  · intro z hz
    rw [interior_Ioo] at hz
    have hdist : dist z r < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith only [hz.1, min_le_left ε (L/2)],
        by linarith only [hz.2, min_le_left ε (L/2)]⟩
    have hmz : z ∈ Icc (-L) (2*L) :=
      ⟨by linarith only [hz.1, hδL, hr.1, hL],
       by linarith only [hz.2, hδL, hr.2, hL]⟩
    have hmr : r ∈ Icc (-L) (2*L) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have htangent : ‖T z-T r‖ < 1 := by
      simpa only [dist_eq_norm] using hclose z hmz r hmr hdist
    have hD := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z
      ((hderiv z).const_mul (conj (T r)))
    have hD' : HasDerivAt (fun x => tangentCoordinate (T r) (c x))
        (tangentCoordinate (T r) (T z)) z := hD
    rw [hD'.deriv]
    exact tangent_inner_pos (hunit r) htangent

private theorem value_mod {E : Type*} {f : ℝ → E} {L : ℝ}
    (hL : 0 < L) (hf : Periodic f L) (a x : ℝ) :
    f (toIcoMod hL a x) = f x := by
  have h := (hf.zsmul (toIcoDiv hL a x)) (toIcoMod hL a x)
  rw [toIcoMod_add_toIcoDiv_zsmul] at h
  exact h.symm

/-- The only equal phases of an embedded periodic curve differ by full periods. -/
theorem eq_phase_iff {E : Type*} {c : ℝ → E} {L : ℝ}
    (hL : 0 < L) (hc : Periodic c L) (hInj : InjOn c (Ico 0 L)) (r y : ℝ) :
    c r = c y ↔ ∃ n : ℤ, y = r+n • L := by
  constructor
  · intro h
    have hmod : toIcoMod hL 0 r = toIcoMod hL 0 y := by
      apply hInj (toIcoMod_mem_Ico' hL r) (toIcoMod_mem_Ico' hL y)
      rw [value_mod hL hc, value_mod hL hc, h]
    refine ⟨toIcoDiv hL 0 y-toIcoDiv hL 0 r,?_⟩
    calc
      y = toIcoMod hL 0 y + toIcoDiv hL 0 y • L := (toIcoMod_add_toIcoDiv_zsmul _ _ _).symm
      _ = (toIcoMod hL 0 r + toIcoDiv hL 0 r • L) +
          (toIcoDiv hL 0 y-toIcoDiv hL 0 r) • L := by rw [hmod, sub_zsmul]; abel
      _ = _ := by rw [toIcoMod_add_toIcoDiv_zsmul]
  · rintro ⟨n,rfl⟩
    exact ((hc.zsmul n) r).symm

private theorem tangentCoordinate_offset {T : ℂ} (hT : ‖T‖ = 1) (z : ℂ) (v : ℝ) :
    tangentCoordinate T (z+(v : ℂ)*Complex.I*T) = tangentCoordinate T z := by
  unfold tangentCoordinate
  rw [mul_add, show conj T*((v : ℂ)*Complex.I*T) =
      ((v : ℂ)*Complex.I)*(conj T*T) from by ring,
      conjugate_mul_of_unit hT, mul_one]
  simp [Complex.mul_re]

/-- Phase-separated points stay a uniformly positive distance apart. -/
theorem uniform_phase_separation {c : ℝ → ℂ} {L δ : ℝ}
    (hL : 0 < L) (hc : Continuous c) (hcp : Periodic c L) (hInj : InjOn c (Ico 0 L))
    (hδ : 0 < δ) (hδL : δ ≤ L/2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Icc (0 : ℝ) L,
      ∀ t ∈ Icc (-L/2) (L/2), δ ≤ |t| → ε ≤ ‖c (r+t)-c r‖ := by
  let K : Set (ℝ × ℝ) := Icc 0 L ×ˢ (Icc (-L/2) (L/2) ∩ {t | δ ≤ |t|})
  let d : ℝ × ℝ → ℝ := fun p => ‖c (p.1+p.2)-c p.1‖
  have hK : IsCompact K := by
    exact isCompact_Icc.prod (isCompact_Icc.inter_right (isClosed_Ici.preimage continuous_abs))
  have hne : K.Nonempty := by
    refine ⟨(0,L/2),⟨⟨le_rfl,hL.le⟩,⟨by linarith,le_rfl⟩,?_⟩⟩
    change δ ≤ |L/2|
    rw [abs_of_nonneg (by positivity)]
    exact hδL
  have hdc : Continuous d := (hc.comp (continuous_fst.add continuous_snd) |>.sub
    (hc.comp continuous_fst)).norm
  have hpos (p : ℝ×ℝ) (hp : p ∈ K) : 0 < d p := by
    apply norm_pos_iff.mpr
    intro hz
    have he : c p.1 = c (p.1+p.2) := (sub_eq_zero.mp hz).symm
    obtain ⟨n, hn⟩ := (eq_phase_iff hL hcp hInj _ _).mp he
    have ht : p.2 = (n : ℝ)*L := by
      rw [zsmul_eq_mul] at hn
      linarith only [hn]
    have hbig : δ ≤ |p.2| := hp.2.2
    have hsmall : |p.2| ≤ L/2 := by
      have hb := hp.2.1
      exact abs_le.mpr ⟨by linarith only [hb.1],hb.2⟩
    have hnzero : n ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero, zero_mul] at ht
      rw [ht,abs_zero] at hbig
      exact hδ.not_ge hbig
    have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hnzero
    have hprod := mul_le_mul_of_nonneg_right habs hL.le
    rw [ht, abs_mul, abs_of_pos hL] at hsmall
    linarith only [hprod, hsmall, hL]
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hdc.continuousOn
  exact ⟨d p,hpos p hp,fun r hr t ht hsep => hmin (show (r,t) ∈ K from
    ⟨hr,ht,hsep⟩)⟩

/-- Nonzero sufficiently small normal offsets avoid every point of the curve.
No injectivity of the whole two-parameter normal map is needed. -/
theorem exists_uniform_normal_offset {c T : ℝ → ℂ} {L : ℝ}
    (hL : 0 < L) (hc : Continuous c) (hT : Continuous T)
    (hcp : Periodic c L) (hTp : Periodic T L) (hInj : InjOn c (Ico 0 L))
    (hderiv : ∀ x, HasDerivAt c (T x) x) (hunit : ∀ x, ‖T x‖ = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r v : ℝ, v ≠ 0 → |v| < ε →
      c r+(v : ℂ)*Complex.I*T r ∉ range c := by
  obtain ⟨δ, hδ, hδL, hmono⟩ := exists_uniform_tangent_chart hL hc hT hderiv hunit
  obtain ⟨ε,hε,hsep⟩ := uniform_phase_separation hL hc hcp hInj hδ hδL
  refine ⟨ε,hε,?_⟩
  intro r v hv hnear
  rintro ⟨y, hy⟩
  let r₀ := toIcoMod hL 0 r
  let t := toIcoMod hL (-L/2) (y-r₀)
  have hr₀ : r₀ ∈ Icc (0 : ℝ) L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL r)
  have ht₀ : t ∈ Icc (-L/2) (L/2) := by
    have ht' := toIcoMod_mem_Ico hL (-L/2) (y-r₀)
    exact ⟨ht'.1,by linarith only [ht'.2]⟩
  have hry : c (r₀+t) = c y := by
    let n := toIcoDiv hL (-L/2) (y-r₀)
    have h₀ : t+n • L = y-r₀ := toIcoMod_add_toIcoDiv_zsmul _ _ _
    have h₁ : r₀+t+n • L = y := by linarith only [h₀]
    rw [← h₁]
    exact ((hcp.zsmul n) (r₀+t)).symm
  have he : c (r₀+t) = c r₀+(v : ℂ)*Complex.I*T r₀ := by
    rw [hry, value_mod hL hcp 0 r, value_mod hL hTp 0 r]
    exact hy
  by_cases hshort : |t| < δ
  · have hδ' := abs_lt.mp hshort
    have hpx : r₀+t ∈ Ioo (r₀-δ) (r₀+δ) := ⟨by linarith only [hδ'.1],by linarith only [hδ'.2]⟩
    have hpr : r₀ ∈ Ioo (r₀-δ) (r₀+δ) := ⟨by linarith,by linarith⟩
    have hproj : tangentCoordinate (T r₀) (c (r₀+t)) =
        tangentCoordinate (T r₀) (c r₀) := by
      rw [he, tangentCoordinate_offset (hunit r₀)]
    have hte := (hmono r₀ hr₀).injOn hpx hpr hproj
    have hv' : ((v : ℂ)*Complex.I*T r₀) = 0 := by
      rw [hte] at he
      have hz := congrArg (fun z : ℂ => z-c r₀) he.symm
      simpa only [add_sub_cancel_left,sub_self] using hz
    have hnrm := congrArg norm hv'
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, hunit,
      mul_one, norm_zero, abs_eq_zero] at hnrm
    exact hv hnrm
  · have hd : ‖c (r₀+t)-c r₀‖ = |v| := by
      rw [he, add_sub_cancel_left]
      simp [Complex.norm_real, Real.norm_eq_abs, hunit]
    have hn := hsep r₀ hr₀ t ht₀ (le_of_not_gt hshort)
    rw [hd] at hn
    exact hnear.not_ge hn

/-- Offsetting the local graph in a fixed normal direction reaches the
same complementary component as the corresponding offset of its base point. -/
theorem fixed_normal_chart {c T : ℝ → ℂ} {L r : ℝ}
    (hL : 0 < L) (hc : Continuous c) (hTc : Continuous T)
    (hcp : Periodic c L) (hInj : InjOn c (Ico 0 L))
    (hderiv : ∀ x, HasDerivAt c (T x) x) (hunit : ∀ x, ‖T x‖ = 1)
    (hr : r ∈ Icc (0 : ℝ) L) :
    ∃ η : ℝ, 0 < η ∧ ∀ x v, |x-r| < η → v ≠ 0 → |v| < η →
      c x+(v : ℂ)*Complex.I*T r ∉ range c ∧
      connectedComponentIn (range c)ᶜ (c r+(v : ℂ)*Complex.I*T r) =
        connectedComponentIn (range c)ᶜ (c x+(v : ℂ)*Complex.I*T r) := by
  obtain ⟨δ,hδ,hδL,hmono⟩ := exists_uniform_tangent_chart hL hc hTc hderiv hunit
  obtain ⟨ε,hε,hsep⟩ := uniform_phase_separation hL hc hcp hInj hδ hδL
  obtain ⟨a,ha,hclose⟩ :=
    Metric.continuousAt_iff.mp hc.continuousAt (ε/2) (by positivity)
  let η := min δ (min a (ε/2))
  have hη : 0 < η := lt_min hδ (lt_min ha (by positivity))
  have hηδ : η ≤ δ := min_le_left _ _
  have hηa : η ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hηε : η ≤ ε/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η,hη,?_⟩
  intro x v hx hv hvsmall
  let F : ℝ → ℂ := fun z => c z+(v : ℂ)*Complex.I*T r
  have hF : Continuous F := hc.add continuous_const
  have hoff : F '' uIcc r x ⊆ (range c)ᶜ := by
    rintro z ⟨y,hy,rfl⟩ ⟨u,hu⟩
    have hm := abs_lt.mp hx
    have hnear : |y-r| < η := by
      have hr' : r-η < r ∧ r < r+η := by constructor <;> linarith only [hη]
      have hx' : r-η < x ∧ x < r+η := by constructor <;> linarith only [hm.1,hm.2]
      have hlo := (lt_min hr'.1 hx'.1).trans_le hy.1
      have hhi := hy.2.trans_lt (max_lt hr'.2 hx'.2)
      exact abs_lt.mpr ⟨by linarith only [hlo],by linarith only [hhi]⟩
    let t := toIcoMod hL (-L/2) (u-r)
    have ht : t ∈ Icc (-L/2) (L/2) := by
      have ht' := toIcoMod_mem_Ico hL (-L/2) (u-r)
      exact ⟨ht'.1,by linarith only [ht'.2]⟩
    have he : c (r+t) = F y := by
      let n := toIcoDiv hL (-L/2) (u-r)
      have hn : t+n • L = u-r := toIcoMod_add_toIcoDiv_zsmul _ _ _
      have hn' : r+t+n • L = u := by linarith only [hn]
      rw [← hu,← hn']
      exact ((hcp.zsmul n) (r+t)).symm
    have hn₁ : ‖c y-c r‖ < ε/2 := by
      rw [← dist_eq_norm]
      apply hclose
      rw [Real.dist_eq]
      exact hnear.trans_le hηa
    have hn₂ : ‖(v : ℂ)*Complex.I*T r‖ < ε/2 := by
      simpa [Complex.norm_real,Real.norm_eq_abs,hunit] using hvsmall.trans_le hηε
    have hn : ‖c (r+t)-c r‖ < ε := by
      rw [he,show F y-c r = (c y-c r)+(v : ℂ)*Complex.I*T r by unfold F; ring]
      exact (norm_add_le _ _).trans_lt (by linarith only [hn₁,hn₂])
    have hts : |t| < δ := by
      by_contra htbad
      exact hn.not_ge (hsep r hr t ht (le_of_not_gt htbad))
    have hym : y ∈ Ioo (r-δ) (r+δ) := by
      have h := abs_lt.mp (hnear.trans_le hηδ)
      exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
    have htm : r+t ∈ Ioo (r-δ) (r+δ) := by
      have h := abs_lt.mp hts
      exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
    have hp : tangentCoordinate (T r) (c (r+t)) = tangentCoordinate (T r) (c y) := by
      rw [he]
      exact tangentCoordinate_offset (hunit r) (c y) v
    have heq := (hmono r hr).injOn htm hym hp
    rw [heq] at he
    have hvzero := congrArg (fun z : ℂ => z-c y) he.symm
    simp only [F,add_sub_cancel_left,sub_self] at hvzero
    have hm' := congrArg norm hvzero
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,hunit,
      mul_one,norm_zero,abs_eq_zero] at hm'
    exact hv hm'
  have hleft : F r ∈ F '' uIcc r x := ⟨r,left_mem_uIcc,rfl⟩
  have hright : F x ∈ F '' uIcc r x := ⟨x,right_mem_uIcc,rfl⟩
  refine ⟨hoff hright,connectedComponentIn_eq ?_⟩
  exact (isPreconnected_Icc.image F hF.continuousOn).subset_connectedComponentIn
    hleft hoff hright

/-- Close points belonging to the curve or a bounded complementary component
lie on or above the local graph, measured in the inward normal direction. -/
theorem inward_graph_height {c T : ℝ → ℂ} {L r ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hc : Continuous c) (hTc : Continuous T)
    (hcp : Periodic c L) (hInj : InjOn c (Ico 0 L))
    (hderiv : ∀ x, HasDerivAt c (T x) x) (hunit : ∀ x, ‖T x‖ = 1)
    (hr : r ∈ Icc (0 : ℝ) L)
    (hout : ∀ a, 0 < a → a < ε →
      ¬ Bornology.IsBounded (connectedComponentIn (range c)ᶜ
        (c r+((-a : ℝ) : ℂ)*Complex.I*T r))) :
    ∃ η : ℝ, 0 < η ∧ ∀ x p, |x-r| < η →
      (conj (T r)*(p-c x)).re = 0 → |(conj (T r)*(p-c x)).im| < η →
      (p ∈ range c ∨ Bornology.IsBounded (connectedComponentIn (range c)ᶜ p)) →
      0 ≤ (conj (T r)*(p-c x)).im := by
  obtain ⟨η,hη,hchart⟩ := fixed_normal_chart hL hc hTc hcp hInj hderiv hunit hr
  refine ⟨min η ε, lt_min hη hε,?_⟩
  intro x p hx hp hsmall hin
  let v := (conj (T r)*(p-c x)).im
  by_contra hn
  have hv : v < 0 := lt_of_not_ge hn
  have hcoord : conj (T r)*(p-c x) = (v : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [v, hp, Complex.mul_re, Complex.mul_im]
  have hq : p = c x+(v : ℂ)*Complex.I*T r := by
    have he : p-c x = (v : ℂ)*Complex.I*T r := by
      calc
        _ = (conj (T r)*(p-c x))*T r := by
          rw [show (conj (T r)*(p-c x))*T r = (conj (T r)*T r)*(p-c x) by ring,
            conjugate_mul_of_unit (hunit r),one_mul]
        _ = _ := by rw [hcoord]
    linear_combination he
  obtain ⟨hno,hcomp⟩ := hchart x v (hx.trans_le (min_le_left _ _)) hv.ne
    (hsmall.trans_le (min_le_left _ _))
  have hve : -v < ε := by
    rw [← abs_of_neg hv]
    exact hsmall.trans_le (min_le_right _ _)
  have hbad := hout (-v) (neg_pos.mpr hv) hve
  rw [neg_neg,hcomp,← hq] at hbad
  exact hin.elim (fun h => hno (hq ▸ h)) hbad

/-- The local graph height comparison is independent of the chosen representative of a phase. -/
theorem inward_graph_height_at_phase {c T : ℝ → ℂ} {L r ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hc : Continuous c) (hTc : Continuous T)
    (hcp : Periodic c L) (hTp : Periodic T L) (hInj : InjOn c (Ico 0 L))
    (hderiv : ∀ x, HasDerivAt c (T x) x) (hunit : ∀ x, ‖T x‖ = 1)
    (hout : ∀ a, 0 < a → a < ε →
      ¬ Bornology.IsBounded (connectedComponentIn (range c)ᶜ
        (c r+((-a : ℝ) : ℂ)*Complex.I*T r))) :
    ∃ η : ℝ, 0 < η ∧ ∀ x p, |x-r| < η →
      (conj (T r)*(p-c x)).re = 0 → |(conj (T r)*(p-c x)).im| < η →
      (p ∈ range c ∨ Bornology.IsBounded (connectedComponentIn (range c)ᶜ p)) →
      0 ≤ (conj (T r)*(p-c x)).im := by
  let r₀ := toIcoMod hL 0 r
  let n := toIcoDiv hL 0 r
  have hr : r₀ ∈ Icc (0 : ℝ) L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL r)
  have hrep : r₀+n • L = r := toIcoMod_add_toIcoDiv_zsmul _ _ _
  have hc₀ : c r₀ = c r := value_mod hL hcp 0 r
  have hT₀ : T r₀ = T r := value_mod hL hTp 0 r
  have ho₀ : ∀ a, 0 < a → a < ε →
      ¬ Bornology.IsBounded (connectedComponentIn (range c)ᶜ
        (c r₀+((-a : ℝ) : ℂ)*Complex.I*T r₀)) := by
    intro a ha hb
    simpa only [hc₀,hT₀] using hout a ha hb
  obtain ⟨η,hη,hchart⟩ := inward_graph_height hL hε hc hTc hcp hInj hderiv hunit hr ho₀
  refine ⟨η,hη,?_⟩
  intro x p hx hp hsmall hin
  let x₀ := x-n • L
  have he : x₀-r₀=x-r := by dsimp [x₀]; linarith only [hrep]
  have hc' : c x₀ = c x := by
    have hp' := (hcp.zsmul n) x₀
    have hrep' : x₀+n • L = x := by dsimp [x₀]; linarith
    rw [hrep'] at hp'
    exact hp'.symm
  simpa only [hT₀,hc'] using hchart x₀ p (by rwa [he])
    (by rwa [hc',hT₀]) (by rwa [hc',hT₀]) hin

/-- If two continuous choices of nearby phases have equal tangent coordinates,
a curve on the bounded side has greater normal coordinate. -/
theorem eventual_graph_order {c T A : ℝ → ℂ} {φ ψ : ℝ → ℝ} {L r ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hc : Continuous c) (hTc : Continuous T)
    (hcp : Periodic c L) (hTp : Periodic T L) (hInj : InjOn c (Ico 0 L))
    (hderiv : ∀ x, HasDerivAt c (T x) x) (hunit : ∀ x, ‖T x‖ = 1)
    (hout : ∀ a, 0 < a → a < ε →
      ¬ Bornology.IsBounded (connectedComponentIn (range c)ᶜ
        (c r+((-a : ℝ) : ℂ)*Complex.I*T r)))
    (hφ : ContinuousAt φ 0) (hφ₀ : φ 0=r) (hψ : ContinuousAt ψ 0)
    (hA : ContinuousAt A (ψ 0)) (hA₀ : A (ψ 0)=c r)
    (hproj : ∀ᶠ z in 𝓝 0, (conj (T r)*(A (ψ z)-c (φ z))).re = 0)
    (hin : ∀ᶠ z in 𝓝 0, A (ψ z) ∈ range c ∨
      Bornology.IsBounded (connectedComponentIn (range c)ᶜ (A (ψ z)))) :
    ∀ᶠ z in 𝓝 0, 0 ≤ (conj (T r)*(A (ψ z)-c (φ z))).im := by
  obtain ⟨η,hη,hchart⟩ :=
    inward_graph_height_at_phase hL hε hc hTc hcp hTp hInj hderiv hunit hout
  have hcφ : ContinuousAt (fun z => c (φ z)) 0 := hc.continuousAt.comp hφ
  have hAψ : ContinuousAt (fun z => A (ψ z)) 0 := hA.comp hψ
  have hφlim : Tendsto (fun z => |φ z-r|) (𝓝 0) (𝓝 0) := by
    have h := (hφ.sub continuousAt_const : ContinuousAt (fun z => φ z-r) 0).abs
    simpa only [ContinuousAt,Pi.sub_apply,hφ₀,sub_self,abs_zero] using h
  have hIm : ContinuousAt (fun z => |(conj (T r)*(A (ψ z)-c (φ z))).im|) 0 :=
    (Complex.continuous_im.continuousAt.comp (continuousAt_const.mul (hAψ.sub hcφ))).abs
  have hImLim : Tendsto (fun z => |(conj (T r)*(A (ψ z)-c (φ z))).im|)
      (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,hφ₀,hA₀,sub_self,mul_zero,Complex.zero_im,abs_zero] using hIm
  filter_upwards [hφlim.eventually (gt_mem_nhds hη),hImLim.eventually (gt_mem_nhds hη),
    hproj,hin] with z hz₁ hz₂ hz₃ hz₄
  exact hchart (φ z) (A (ψ z)) hz₁ hz₃ hz₂ hz₄

end RollingCollar

end

/-! ## Curvature comparison in local coordinates -/

section

open Filter Set
open scoped ComplexConjugate ContDiff Topology

namespace RollingCurvature

/-- A function with vanishing first and strictly negative second derivative at zero
lies below its value at zero on a right neighborhood. -/
theorem eventually_lt_of_second_deriv_neg {f : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt f 0 0) (hff : HasDerivAt (deriv f) a 0) (ha : a < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f 0 := by
  have hslope := hff.tendsto_slope_zero_right.eventually_lt_const ha
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv f t < 0 := by
    filter_upwards [hslope, self_mem_nhdsWithin] with t ht hp
    change 0 < t at hp
    have hh : t⁻¹ * deriv f t < 0 := by
      simpa [zero_add, hf.deriv, smul_eq_mul] using ht
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hp.le) h)) hh
  obtain ⟨b, hb, hB⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  refine ⟨b, hb, ?_⟩
  intro x hx
  have hcont : ContinuousOn f (Icc 0 x) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      exact hf.continuousAt.continuousWithinAt
    · have hneg' : deriv f t < 0 := hB ⟨h, ht.2.trans_lt hx.2⟩
      exact (differentiableAt_of_deriv_ne_zero hneg'.ne).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn f (Icc 0 x) := strictAntiOn_of_deriv_neg (convex_Icc 0 x)
    hcont fun t ht => by
      rw [interior_Icc] at ht
      exact hB ⟨ht.1, ht.2.trans hx.2⟩
  exact hanti ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1

/-- A canonical smooth graph is obtained by using the first coordinate as local parameter. -/
structure LocalGraph (x y : ℝ → ℝ) (a : ℝ) where
  inverse : ℝ → ℝ
  zero : inverse 0 = 0
  continuousAt : ContinuousAt inverse 0
  rightInverse : ∀ᶠ t in 𝓝 (0 : ℝ), x (inverse t) = t
  leftInverse : ∀ᶠ t in 𝓝 (0 : ℝ), inverse (x t) = t
  smooth : ContDiffAt ℝ 2 (y ∘ inverse) 0
  first : HasDerivAt (y ∘ inverse) 0 0
  second : HasDerivAt (deriv (y ∘ inverse)) a 0

/-- If the horizontal speed is one and the vertical speed is zero at the base point,
the second derivative of the graph is exactly the second vertical parameter derivative. -/
noncomputable def localGraph {x y : ℝ → ℝ} {a : ℝ}
    (hx : ContDiffAt ℝ 2 x 0) (hy : ContDiffAt ℝ 2 y 0)
    (hx0 : x 0 = 0) (hx1 : HasDerivAt x 1 0)
    (hy1 : HasDerivAt y 0 0) (hy2 : HasDerivAt (deriv y) a 0) :
    LocalGraph x y a := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
  have he : (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) = e.toContinuousLinearMap := by
    ext
    simp [e]
  have hxF : HasFDerivAt x (e : ℝ →L[ℝ] ℝ) 0 := by
    rw [← he]
    exact hx1.hasFDerivAt
  have hn : (2 : ℕ∞ω) ≠ 0 := by norm_num
  let g : ℝ → ℝ := hx.localInverse hxF hn
  have hs : HasStrictFDerivAt x (e : ℝ →L[ℝ] ℝ) 0 :=
    hx.hasStrictFDerivAt' hxF hn
  have hg0 : g 0 = 0 := by
    simpa only [hx0] using hx.localInverse_apply_image hxF hn
  have hg : ContDiffAt ℝ 2 g 0 := by
    simpa only [hx0] using hx.to_localInverse hxF hn
  have hg1 : HasDerivAt g 1 0 := by
    have h := hs.to_localInverse.hasFDerivAt.hasDerivAt
    change HasDerivAt g 1 (x 0) at h
    rwa [hx0] at h
  have hf : HasDerivAt (y ∘ g) 0 0 := by
    have hy' : HasDerivAt y 0 (g 0) := by rw [hg0]; exact hy1
    simpa using hy'.comp 0 hg1
  have hgy : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (y ∘ g) t = deriv y (g t) * deriv g t := by
    have hge := hg.eventually (by simp)
    have hye : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 y (g t) :=
      hg1.continuousAt.tendsto.eventually (by simpa only [hg0] using hy.eventually (by simp))
    filter_upwards [hge, hye] with t ht hu
    exact ((hu.differentiableAt hn).hasDerivAt.comp t
      (ht.differentiableAt hn).hasDerivAt).deriv
  have hsnd : HasDerivAt (deriv (y ∘ g)) a 0 := by
    have hy2' : HasDerivAt (deriv y) a (g 0) := by rw [hg0]; exact hy2
    have hdg := (hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by decide)
    have h := (hy2'.comp 0 hg1).mul hdg.hasDerivAt
    have hh : HasDerivAt (fun t => deriv y (g t) * deriv g t) a 0 := by
      change HasDerivAt (fun t => deriv y (g t) * deriv g t)
        (a * 1 * deriv g 0 + deriv y (g 0) * deriv (deriv g) 0) 0 at h
      rwa [hg0, hg1.deriv, hy1.deriv, mul_one, mul_one, zero_mul, add_zero] at h
    exact hh.congr_of_eventuallyEq hgy
  have hsmooth : ContDiffAt ℝ 2 (y ∘ g) 0 := by
    exact (show ContDiffAt ℝ 2 y (g 0) by rw [hg0]; exact hy).comp 0 hg
  refine ⟨g, hg0, hg1.continuousAt, ?_, ?_, hsmooth, hf, hsnd⟩
  · have h := hs.eventually_right_inverse
    change ∀ᶠ t in 𝓝 (x 0), x (g t) = t at h
    rwa [hx0] at h
  · exact hs.eventually_left_inverse

/-- When one graph is locally above another at a common tangent point, its second
vertical parameter derivative is at least as large. -/
theorem compare {x₁ y₁ x₂ y₂ : ℝ → ℝ} {a₁ a₂ : ℝ}
    (g₁ : LocalGraph x₁ y₁ a₁) (g₂ : LocalGraph x₂ y₂ a₂)
    (heq : y₁ 0 = y₂ 0)
    (hge : ∀ᶠ t in 𝓝[>] (0 : ℝ), y₁ (g₁.inverse t) ≤ y₂ (g₂.inverse t)) :
    a₁ ≤ a₂ := by
  let f : ℝ → ℝ := (y₂ ∘ g₂.inverse) - (y₁ ∘ g₁.inverse)
  have h0 : f 0 = 0 := by simp [f, g₁.zero, g₂.zero, heq]
  have hf : HasDerivAt f 0 0 := by
    simpa only [f, sub_zero] using g₂.first.sub g₁.first
  have hff : HasDerivAt (deriv f) (a₂ - a₁) 0 := by
    have hd₁ : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (y₁ ∘ g₁.inverse) t := by
      filter_upwards [g₁.smooth.eventually (by simp)] with t ht
      exact ht.differentiableAt (by simp)
    have hd₂ : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (y₂ ∘ g₂.inverse) t := by
      filter_upwards [g₂.smooth.eventually (by simp)] with t ht
      exact ht.differentiableAt (by simp)
    apply (g₂.second.sub g₁.second).congr_of_eventuallyEq
    filter_upwards [hd₁, hd₂] with t ht₁ ht₂
    exact (ht₂.hasDerivAt.sub ht₁.hasDerivAt).deriv
  by_contra! h
  have hneg := eventually_lt_of_second_deriv_neg hf hff (sub_neg.mpr h)
  obtain ⟨t, ht, hlt⟩ := (hge.and hneg).exists
  exact (not_lt_of_ge (sub_nonneg.mpr ht)) (h0 ▸ hlt)

/-- The local graph coordinates of a complex plane curve in the frame of its
unit tangent at zero. -/
noncomputable def curveGraph {c : ℝ → ℂ} {p T K : ℂ}
    (hc : ContDiffAt ℝ 2 c 0) (hp : c 0 = p) (hT : ‖T‖ = 1)
    (hc' : HasDerivAt c T 0) (hc'' : HasDerivAt (deriv c) K 0) :
    LocalGraph (fun t => (conj T * (c t - p)).re)
      (fun t => (conj T * (c t - p)).im) (conj T * K).im := by
  let z (t : ℝ) := conj T * (c t - p)
  have hz : ContDiffAt ℝ 2 z 0 := contDiffAt_const.mul (hc.sub contDiffAt_const)
  have hx : ContDiffAt ℝ 2 (fun t => (z t).re) 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp 0 hz
  have hy : ContDiffAt ℝ 2 (fun t => (z t).im) 0 :=
    Complex.imCLM.contDiff.contDiffAt.comp 0 hz
  have hz0 : z 0 = 0 := by simp [z, hp]
  have hx0 : (z 0).re = 0 := by rw [hz0, Complex.zero_re]
  have hTT : conj T * T = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hT, one_pow,
      Complex.ofReal_one]
  have hz' : HasDerivAt z 1 0 := by
    have h := (hc'.sub_const p).const_mul (conj T)
    rwa [hTT] at h
  have hx' : HasDerivAt (fun t => (z t).re) 1 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hz'
  have hy' : HasDerivAt (fun t => (z t).im) 0 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hz'
  have heq : deriv (fun t => (z t).im) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => (conj T * deriv c t).im) := by
    filter_upwards [hc.eventually (by simp)] with t ht
    have ht' := ((ht.differentiableAt (by simp)).hasDerivAt.sub_const p).const_mul (conj T)
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ht').deriv
  have hproj : HasDerivAt (fun t => (conj T * deriv c t).im) (conj T * K).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hc''.const_mul (conj T))
  exact localGraph hx hy hx0 hx' hy' (hproj.congr_of_eventuallyEq heq)

end RollingCurvature

end

/-! ## Curvature comparison for the rolling motion -/

section

open Function Set Filter
open scoped ComplexConjugate ContDiff Topology

namespace RollingContact

/-- The curvature comparison at one tangent contact, from local graph order. -/
theorem compare_at_contact {c T C : ℝ → ℂ} {r L ε : ℝ} {K₁ K₂ : ℂ}
    (hL : 0 < L) (hε : 0 < ε) (hc : ContDiff ℝ 2 c) (hTc : Continuous T)
    (hcp : Periodic c L) (hTp : Periodic T L) (hInj : InjOn c (Ico 0 L))
    (hderiv : ∀ x, HasDerivAt c (T x) x) (hunit : ∀ x, ‖T x‖ = 1)
    (hout : ∀ a, 0 < a → a < ε →
      ¬ Bornology.IsBounded (connectedComponentIn (range c)ᶜ
        (c r+((-a : ℝ) : ℂ)*Complex.I*T r)))
    (h₂s : ContDiffAt ℝ 2 C 0) (h₂₀ : C 0=c r) (h₂d : HasDerivAt C (T r) 0)
    (h₁dd : HasDerivAt T K₁ r) (h₂dd : HasDerivAt (deriv C) K₂ 0)
    (hcover : ∀ x, C x ∈ range c ∨
      Bornology.IsBounded (connectedComponentIn (range c)ᶜ (C x))) :
    (conj (T r)*K₁).im ≤ (conj (T r)*K₂).im := by
  let S : ℝ → ℂ := fun z => c (r+z)
  have hshift (x : ℝ) : HasDerivAt (fun z : ℝ => r+z) 1 x :=
    (hasDerivAt_id x).const_add r
  have hs : ContDiffAt ℝ 2 S 0 := (hc.comp (contDiff_const.add contDiff_id)).contDiffAt
  have hs₀ : S 0=c r := by simp [S]
  have hds (x : ℝ) : HasDerivAt S (T (r+x)) x := by
    simpa only [S, Function.comp_def, one_smul] using (hderiv (r+x)).scomp x (hshift x)
  have hs' : HasDerivAt S (T r) 0 := by simpa only [add_zero] using hds 0
  have hds' : deriv S = (fun z => T (r+z)) := funext fun z => (hds z).deriv
  have hs'' : HasDerivAt (deriv S) K₁ 0 := by
    rw [hds']
    have h := h₁dd
    rw [← add_zero r] at h
    simpa only [Function.comp_def, one_smul] using h.scomp 0 (hshift 0)
  let g₁ := RollingCurvature.curveGraph hs hs₀ (hunit r) hs' hs''
  let g₂ := RollingCurvature.curveGraph h₂s h₂₀ (hunit r) h₂d h₂dd
  let φ : ℝ → ℝ := fun z => r+g₁.inverse z
  let ψ := g₂.inverse
  have hφ : ContinuousAt φ 0 := continuousAt_const.add g₁.continuousAt
  have hφ₀ : φ 0=r := by simp only [φ,g₁.zero,add_zero]
  have hψ : ContinuousAt ψ 0 := g₂.continuousAt
  have hψ₀ : ψ 0=0 := g₂.zero
  have hA : ContinuousAt C (ψ 0) := by rw [hψ₀]; exact h₂s.continuousAt
  have hA₀ : C (ψ 0)=c r := by rw [hψ₀,h₂₀]
  have hid (x y : ℂ) : conj (T r)*(x-y)=
      conj (T r)*(x-c r)-conj (T r)*(y-c r) := by ring
  have hproj : ∀ᶠ z in 𝓝 (0 : ℝ), (conj (T r)*(C (ψ z)-c (φ z))).re = 0 := by
    filter_upwards [g₁.rightInverse,g₂.rightInverse] with z hz₁ hz₂
    rw [hid, Complex.sub_re]
    change (conj (T r)*(C (g₂.inverse z)-c r)).re-
      (conj (T r)*(S (g₁.inverse z)-c r)).re = 0
    rw [hz₂,hz₁,sub_self]
  have horder := RollingCollar.eventual_graph_order hL hε hc.continuous hTc hcp hTp hInj
    hderiv hunit hout hφ hφ₀ hψ hA hA₀ hproj (Filter.Eventually.of_forall (fun z => hcover (ψ z)))
  have hOrder' : ∀ᶠ z in 𝓝 (0 : ℝ),
      (conj (T r)*(S (g₁.inverse z)-c r)).im ≤ (conj (T r)*(C (g₂.inverse z)-c r)).im := by
    filter_upwards [horder] with z hz
    apply sub_nonneg.mp
    rw [← Complex.sub_im, ← hid]
    exact hz
  have hzero : (conj (T r)*(S 0-c r)).im = (conj (T r)*(C 0-c r)).im := by
    rw [hs₀,h₂₀]
  exact RollingCurvature.compare g₁ g₂ hzero (hOrder'.filter_mono nhdsWithin_le_nhds)

/-- The rolling curvature comparison in the inward orientation. -/
theorem compare_rolling {c T R : ℝ → ℂ} {κ : ℝ → ℝ} {L s b ε : ℝ}
    (hL : 0 < L) (hs : 0 < s) (hε : 0 < ε) (hc : ContDiff ℝ 2 c)
    (hTc : Continuous T) (hcp : Periodic c L) (hTp : Periodic T L)
    (hInj : InjOn c (Ico 0 L))
    (hd : ∀ x, HasDerivAt c (T x) x) (hunit : ∀ x, ‖T x‖ = 1)
    (hTd : ∀ x, HasDerivAt T ((κ x : ℂ)*Complex.I*T x) x)
    (houtside : ∀ r a, 0 < a → a < ε →
      ¬ Bornology.IsBounded (connectedComponentIn (range c)ᶜ
        (c r+((-a : ℝ) : ℂ)*Complex.I*T r)))
    (halign : ∀ r, R r*T (b+r/s)=T r)
    (hin : ∀ r x, (let p := c r+R r*((s : ℂ)*c x-(s : ℂ)*c (b+r/s))
      p ∈ range c ∨ Bornology.IsBounded (connectedComponentIn (range c)ᶜ p))) :
    ∀ r, s*κ r ≤ κ (b+r/s) := by
  intro r
  let u := b+r/s
  let C : ℝ → ℂ := fun x => c r+R r*((s : ℂ)*c (u+x/s)-(s : ℂ)*c u)
  have hC₀ : C 0=c r := by simp [C]
  have hf : ContDiff ℝ 2 (fun x : ℝ => u+x/s) :=
    contDiff_const.add (contDiff_id.div_const _)
  have hC : ContDiff ℝ 2 C :=
    contDiff_const.add (contDiff_const.mul ((contDiff_const.mul (hc.comp hf)).sub contDiff_const))
  have hp (x : ℝ) : HasDerivAt (fun y : ℝ => u+y/s) s⁻¹ x := by
    simpa only [id_eq, one_div] using ((hasDerivAt_id x).div_const s).const_add u
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hD (x : ℝ) : HasDerivAt C (R r*T (u+x/s)) x := by
    have h₁ := (hd (u+x/s)).scomp x (hp x)
    have h₂ : (s : ℂ)*(s⁻¹ • T (u+x/s)) = T (u+x/s) := by
      simp only [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hsC, one_mul]
    have hd' : HasDerivAt (fun y => (s : ℂ)*c (u+y/s)) (T (u+x/s)) x := by
      simpa only [Function.comp_def, h₂] using h₁.const_mul (s : ℂ)
    exact ((hd'.sub_const ((s : ℂ)*c u)).const_mul (R r)).const_add (c r)
  have hC' : HasDerivAt C (T r) 0 := by
    simpa only [zero_div,add_zero,halign r,u] using hD 0
  have hC'' : HasDerivAt (deriv C) (((κ u/s : ℝ) : ℂ)*Complex.I*T r) 0 := by
    rw [show deriv C = (fun x => R r*T (u+x/s)) from funext fun x => (hD x).deriv]
    have h := ((hTd (u+0/s)).scomp 0 (hp 0)).const_mul (R r)
    have h' : R r*(s⁻¹ • ((κ u : ℂ)*Complex.I*T u)) =
        (((κ u/s : ℝ) : ℂ)*Complex.I*T r) := by
      rw [← halign r]
      simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,u,div_eq_mul_inv]
      ring
    simpa only [zero_div,add_zero,Function.comp_def,h'] using h
  have hi : ∀ x, C x ∈ range c ∨ Bornology.IsBounded (connectedComponentIn (range c)ᶜ (C x)) :=
    fun x => hin r (u+x/s)
  have hcmp := compare_at_contact hL hε hc hTc hcp hTp hInj hd hunit (houtside r)
    hC.contDiffAt hC₀ hC' (hTd r) hC'' hi
  have hproj (z : ℝ) : (conj (T r)*((z : ℂ)*Complex.I*T r)).im = z := by
    have hprod : conj (T r)*T r = 1 := by
      rw [mul_comm,Complex.mul_conj',hunit]; norm_num
    rw [show conj (T r)*((z : ℂ)*Complex.I*T r) =
      ((z : ℂ)*Complex.I)*(conj (T r)*T r) by ring, hprod,mul_one]
    simp [Complex.mul_im]
  rw [hproj,hproj] at hcmp
  exact (mul_comm _ _).trans_le ((le_div_iff₀ hs).mp hcmp)

end RollingContact

end

/-! ## Arc-length reparametrization -/

section

open Complex Filter Set
open scoped ContDiff

namespace RollingReparam

open OMA.S_mo_264144

def phase (α σ x : ℝ) : ℝ := α + σ*x

def curve (c : ℝ → ℂ) (α σ : ℝ) : ℝ → ℂ := c ∘ phase α σ

noncomputable def start (s b α σ : ℝ) : ℝ := σ * (b + α/s - α)

private theorem sigma_square {σ : ℝ} (hσ : |σ| = 1) : σ * σ = 1 := by
  have h := sq_abs σ
  rw [hσ] at h
  simpa only [one_pow, pow_two, one_mul] using h.symm

theorem phase_surjective {α σ : ℝ} (hσ : |σ|=1) : Function.Surjective (phase α σ) := by
  intro x
  refine ⟨σ*(x-α), ?_⟩
  rw [phase, ← mul_assoc, sigma_square hσ, one_mul]
  ring

theorem range_comp_phase {β : Type*} {f : ℝ → β} {α σ : ℝ} (hσ : |σ|=1) :
    range (f ∘ phase α σ) = range f :=
  (phase_surjective (α := α) hσ).range_comp f

theorem phase_inner {s b α σ x : ℝ} (hs : s ≠ 0) (hσ : |σ|=1) :
    phase α σ (start s b α σ + x/s) = b + phase α σ x/s := by
  unfold phase start
  rw [mul_add, ← mul_assoc, sigma_square hσ, one_mul]
  field_simp
  ring

/-- A periodic parametrization injective on one fundamental half-open interval
is injective for any pair of arguments whose difference is less than its period. -/
theorem eq_of_periodic_near {β : Type*} {f : ℝ → β} {L x y : ℝ}
    (hL : 0 < L) (hp : Function.Periodic f L) (hinj : InjOn f (Ico 0 L))
    (hn : |x-y| < L) (he : f x=f y) : x=y := by
  let rep (z : ℝ) := z - (⌊z/L⌋ : ℝ) * L
  have hrep (z : ℝ) : rep z ∈ Ico 0 L := by
    have hlo := (le_div_iff₀ hL).mp (Int.floor_le (z/L))
    have hhi := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (z/L))
    dsimp [rep]
    exact ⟨by linarith, by nlinarith⟩
  have heq : f (rep x) = f (rep y) := by
    change f (x - (⌊x/L⌋ : ℝ) * L) = f (y - (⌊y/L⌋ : ℝ) * L)
    rw [hp.sub_int_mul_eq, hp.sub_int_mul_eq, he]
  have harg := hinj (hrep x) (hrep y) heq
  dsimp [rep] at harg
  let n := ⌊x/L⌋ - ⌊y/L⌋
  have hz : x-y = (n : ℝ)*L := by
    dsimp only [n]
    push_cast
    linarith
  by_contra! hne
  have hn0 : n ≠ 0 := by
    intro hzero
    rw [hzero, Int.cast_zero, zero_mul] at hz
    exact hne (sub_eq_zero.mp hz)
  have hge : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hn0
  rw [hz, abs_mul, abs_of_pos hL] at hn
  nlinarith

theorem deriv_curve {c : ℝ → ℂ} {α σ : ℝ}
    (hc : Differentiable ℝ c) (x : ℝ) :
    deriv (curve c α σ) x = (σ : ℂ) * deriv c (phase α σ x) := by
  have hlin : HasDerivAt (phase α σ) σ x := by
    change HasDerivAt (fun r : ℝ => α + σ*r) σ x
    simpa only [id_eq,mul_one] using HasDerivAt.const_add α ((hasDerivAt_id x).const_mul σ)
  have hh := (hc (phase α σ x)).hasDerivAt.scomp x hlin
  exact hh.deriv.trans (by rw [real_smul])

theorem boundary_curve {c : ℝ → ℂ} {L α σ : ℝ}
    (hc : IsBoundary c L) (hσ : |σ|=1) : IsBoundary (curve c α σ) L := by
  obtain ⟨hL, hsm, hp, hinj, hnorm⟩ := hc
  have hdiff := hsm.differentiable (by simp)
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · exact hsm.comp (show ContDiff ℝ ∞ (phase α σ) from by unfold phase; fun_prop)
  · intro r
    change c (α + σ*(r+L)) = c (α+σ*r)
    rw [mul_add, ← add_assoc]
    rcases (mul_self_eq_mul_self_iff.mp (show σ*σ=1*1 by rw [sigma_square hσ, one_mul])) with h | h
    · rw [h, one_mul, one_mul, hp]
    · rw [h, neg_one_mul, neg_one_mul, ← sub_eq_add_neg, hp.sub_eq]
  · intro x hx y hy he
    have hn : |phase α σ x - phase α σ y| < L := by
      rw [show phase α σ x - phase α σ y = σ*(x-y) by simp only [phase]; ring,
        abs_mul, hσ, one_mul]
      exact abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hy.1, hx.2]⟩
    have hh := eq_of_periodic_near hL hp hinj hn he
    have hσnz : σ ≠ 0 := by intro h; simp [h] at hσ
    apply mul_left_cancel₀ hσnz
    dsimp [phase] at hh
    linarith
  · intro r
    rw [deriv_curve hdiff, norm_mul, norm_real, Real.norm_eq_abs, hσ, one_mul, hnorm]

theorem placement_curve {c rotation : ℝ → ℂ} {s b α σ r : ℝ} {p : ℂ}
    (hs : s ≠ 0) (hσ : |σ|=1) :
    placement (curve c α σ) s (start s b α σ) (rotation ∘ phase α σ) r p =
      placement c s b rotation (phase α σ r) p := by
  simp only [placement, curve, Function.comp_apply, phase_inner hs hσ]

theorem rollsInside_curve {c rotation : ℝ → ℂ} {L s b α σ : ℝ}
    (hc : IsBoundary c L) (hroll : RollsInside c s b rotation)
    (hs : s ≠ 0) (hσ : |σ|=1) :
    RollsInside (curve c α σ) s (start s b α σ) (rotation ∘ phase α σ) := by
  unfold RollsInside at hroll ⊢
  dsimp only at hroll ⊢
  intro r
  have h := hroll (phase α σ r)
  have hdiff := hc.2.1.differentiable (by simp)
  refine ⟨h.1, ?_, ?_⟩
  · simp only [Function.comp_apply, deriv_curve hdiff, phase_inner hs hσ]
    calc
      rotation (phase α σ r) * ((σ : ℂ) * deriv c (b + phase α σ r/s)) =
          (σ : ℂ) * (rotation (phase α σ r) * deriv c (b + phase α σ r/s)) := by ring
      _ = (σ : ℂ) * deriv c (phase α σ r) := by rw [h.2.1]
  · have hinner :
        range (fun u => (s : ℂ) * curve c α σ u) = range (fun u => (s : ℂ) * c u) :=
      range_comp_phase (f := fun u => (s : ℂ) * c u) hσ
    have houter : range (curve c α σ) = range c := range_comp_phase hσ
    rw [hinner, houter]
    have hp' : placement (curve c α σ) s (start s b α σ) (rotation ∘ phase α σ) r =
        placement c s b rotation (phase α σ r) := funext fun _ => placement_curve hs hσ
    rw [hp']
    exact h.2.2

theorem trace_curve {c rotation : ℝ → ℂ} {s b α σ : ℝ} {p : ℂ}
    (hs : s ≠ 0) (hσ : |σ|=1) :
    range (fun r => placement (curve c α σ) s (start s b α σ) (rotation ∘ phase α σ) r p) =
      range (fun r => placement c s b rotation r p) := by
  simp_rw [placement_curve hs hσ]
  exact range_comp_phase (f := fun r => placement c s b rotation r p) hσ

/-- Divide the registered material marker by the scale to put it inside the unscaled
curve without choosing a geometric definition of the interior. -/
theorem inside_div_scale {c : ℝ → ℂ} {s : ℝ} {p : ℂ} (hs : s ≠ 0)
    (hp : p ∈ inside (range (fun u => (s : ℂ) * c u))) :
    p/(s : ℂ) ∈ inside (range c) := by
  let f (z : ℂ) := (s : ℂ) * z
  let q := p/(s : ℂ)
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hf : Continuous f := continuous_const.mul continuous_id
  have hfq : f q = p := by
    dsimp [f,q]
    field_simp
  have hfavoid : MapsTo f (range c)ᶜ (range (fun u => (s : ℂ) * c u))ᶜ := by
    rintro x hx ⟨u,hu⟩
    exact hx ⟨u, mul_left_cancel₀ hsC hu⟩
  have hq : q ∉ range c := by
    rintro ⟨u,hu⟩
    exact hp.1 ⟨u, by change f (c u) = p; rw [hu]; exact hfq⟩
  refine ⟨hq, ?_⟩
  have hsub :
      f '' connectedComponentIn (range c)ᶜ q ⊆
        connectedComponentIn (range (fun u => (s : ℂ) * c u))ᶜ p := by
    apply (isPreconnected_connectedComponentIn.image _ hf.continuousOn).subset_connectedComponentIn
    · exact ⟨q, mem_connectedComponentIn hq, hfq⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact hfavoid (connectedComponentIn_subset _ _ hx)
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hp.2
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨M/‖(s : ℂ)‖, fun z hz => ?_⟩
  have hM' := hM _ (hsub ⟨z,hz,rfl⟩)
  rw [le_div_iff₀ (norm_pos_iff.mpr hsC)]
  simpa only [f,norm_mul,mul_comm] using hM'

@[simp] theorem curve_zero {c : ℝ → ℂ} {α σ : ℝ} :
    curve c α σ 0 = c α := by simp [curve,phase]

theorem oriented_start {c : ℝ → ℂ} {L α σ : ℝ}
    (hc : IsBoundary c L) (hT : (σ : ℂ)*deriv c α = I)
    (hmax : ∀ r, (c r).re ≤ (c α).re) :
    deriv (curve c α σ) 0 = I ∧
      ∀ r, 0 ≤ ((curve c α σ r - curve c α σ 0) / deriv (curve c α σ) 0).im := by
  have hd := hc.2.1.differentiable (by simp)
  have hzero : deriv (curve c α σ) 0 = I := by
    rw [deriv_curve hd]
    simpa [phase] using hT
  refine ⟨hzero, fun r => ?_⟩
  rw [hzero, curve_zero, div_eq_mul_inv, inv_I]
  simpa [curve, mul_im, sub_re] using sub_nonneg.mpr (hmax (phase α σ r))

theorem offset_curve {c : ℝ → ℂ} {α σ x v : ℝ} (hc : Differentiable ℝ c) :
    curve c α σ x + (v : ℂ)*I*deriv (curve c α σ) x =
      c (phase α σ x) + ((σ*v : ℝ) : ℂ)*I*deriv c (phase α σ x) := by
  rw [deriv_curve hc]
  simp only [curve, Function.comp_apply, ofReal_mul]
  ring

end RollingReparam

end

/-! ## Normalization and positive curvature -/

section

open Function Set Filter
open scoped ComplexConjugate ContDiff Topology

namespace RollingSetup

open OMA.S_mo_264144

/-- Orient and shift a rolling motion to a phase having positive tangent angle
increment and inward normal on the left. -/
theorem exists_normalized_motion
    {c R : ℝ → ℂ} {L s b : ℝ} {p : ℂ}
    (hb : IsBoundary c L) (hs : 0 < s) (hroll : RollsInside c s b R)
    (hp : p ∈ inside (range (fun u => (s : ℂ)*c u))) :
    ∃ (C Q : ℝ → ℂ) (B : ℝ) (ε : ℝ),
      IsBoundary C L ∧ RollsInside C s B Q ∧ 0 < ε ∧ range C = range c ∧
      range (fun r => placement C s B Q r p) = range (fun r => placement c s b R r p) ∧
      (∀ r, 0 ≤ ((C r-C 0)/deriv C 0).im) ∧
      (∀ r a, 0 < a → a < ε →
        ¬ Bornology.IsBounded (connectedComponentIn (range C)ᶜ
          (C r+((-a : ℝ) : ℂ)*Complex.I*deriv C r))) := by
  obtain ⟨hL,hc,hpc,hinj,hunit⟩ := hb
  have hd (x : ℝ) : HasDerivAt c (deriv c x) x :=
    (hc.differentiable (by simp) x).hasDerivAt
  have hTc := hc.continuous_deriv (by simp)
  have hTp := RollingTurning.tangent_periodic hd hpc
  obtain ⟨ε,hε,hoff⟩ := RollingCollar.exists_uniform_normal_offset hL hc.continuous hTc
    hpc hTp hinj hd hunit
  have hin := RollingReparam.inside_div_scale hs.ne' hp
  obtain ⟨α,σ,hσ,hT₀,hmax,hside⟩ := RollingSides.oriented_offsets hL hε hc.continuous hTc
    hpc hunit hd hin.1 hin.2 hoff
  let C := RollingReparam.curve c α σ
  let Q := R ∘ RollingReparam.phase α σ
  let B := RollingReparam.start s b α σ
  have hb : IsBoundary c L := ⟨hL,hc,hpc,hinj,hunit⟩
  have hrange : range C = range c := RollingReparam.range_comp_phase hσ
  refine ⟨C,Q,B,ε, RollingReparam.boundary_curve hb hσ,
    RollingReparam.rollsInside_curve hb hroll hs.ne' hσ, hε, hrange,
    RollingReparam.trace_curve hs.ne' hσ, (RollingReparam.oriented_start hb hT₀ hmax).2, ?_⟩
  intro r a ha hsmall
  rw [hrange]
  change ¬ Bornology.IsBounded (connectedComponentIn (range c)ᶜ
    (RollingReparam.curve c α σ r+((-a : ℝ) : ℂ)*Complex.I*deriv (RollingReparam.curve c α σ) r))
  rw [RollingReparam.offset_curve (hc.differentiable (by simp)),
    show σ*(-a) = -σ*a by ring]
  exact (hside _ _ ha hsmall).2

/-- Construct the positive periodic curvature and once-turning tangent lift
directly from the normalized registered rolling hypotheses. -/
theorem positive_curvature_and_lift
    {c R : ℝ → ℂ} {L s b ε : ℝ}
    (hb : IsBoundary c L) (hs : 0 < s) (hs₁ : s < 1) (hε : 0 < ε)
    (hroll : RollsInside c s b R)
    (hleft : ∀ r, 0 ≤ ((c r-c 0)/deriv c 0).im)
    (hout : ∀ r a, 0 < a → a < ε →
      ¬ Bornology.IsBounded (connectedComponentIn (range c)ᶜ
        (c r+((-a : ℝ) : ℂ)*Complex.I*deriv c r))) :
    ∃ κ θ : ℝ → ℝ,
      Continuous κ ∧ Periodic κ L ∧ (∀ r, 0 < κ r) ∧
      (∀ r, HasDerivAt (deriv c) ((κ r : ℂ)*Complex.I*deriv c r) r) ∧
      (∀ r, s*κ r ≤ κ (b+r/s)) ∧
      (∀ r, HasDerivAt θ (κ r) r) ∧
      (∀ r, deriv c r = Complex.exp ((θ r : ℂ)*Complex.I)) ∧
      (∀ r, θ (r+L)=θ r+2*Real.pi) ∧ StrictMono θ ∧
      (∫ x in (0 : ℝ)..L, κ x) = 2*Real.pi := by
  obtain ⟨hL,hc,hpc,hinj,hunit⟩ := hb
  let T := deriv c
  let V := deriv T
  have hd (x : ℝ) : HasDerivAt c (T x) x :=
    (hc.differentiable (by simp) x).hasDerivAt
  have hTs : ContDiff ℝ ∞ T := (contDiff_infty_iff_deriv.mp hc).2
  have hTc : Continuous T := hTs.continuous
  have hVc : Continuous V := hTs.continuous_deriv (by simp)
  have hV (x : ℝ) : HasDerivAt T (V x) x :=
    (hTs.differentiable (by simp) x).hasDerivAt
  have hpT := RollingTurning.tangent_periodic hd hpc
  have hpV := RollingTurning.tangent_periodic hV hpT
  let κ : ℝ → ℝ := fun x => (V x * conj (T x)).im
  have hκ : Continuous κ := by dsimp only [κ]; fun_prop
  have hpκ : Periodic κ L := by intro x; dsimp only [κ]; rw [hpV x,hpT x]
  have hdT : ∀ x, HasDerivAt T ((κ x : ℂ)*Complex.I*T x) x :=
    RollingAngle.unit_tangent_derivative hV hunit
  obtain ⟨θ,hdθ,hangle⟩ := RollingAngle.exists_angle_lift hdT hunit hκ
  have hθ : Continuous θ := continuous_iff_continuousAt.mpr fun x => (hdθ x).continuousAt
  have hturn := RollingTurning.angle_turns_one hL hTc hd hpc hpT hinj (fun r _ => hleft r)
    hθ hangle
  have hnonzero : ∃ r, κ r ≠ 0 := by
    by_contra! hz
    have he := is_const_of_deriv_eq_zero (fun x => (hdθ x).differentiableAt)
      (fun x => (hdθ x).deriv.trans (hz x)) L 0
    linarith only [he,hturn,Real.pi_pos]
  have hco : ContDiff ℝ 2 c := hc.of_le (by decide)
  have hR (r : ℝ) : R r*T (b+r/s)=T r := (hroll r).2.1
  have hcov : ∀ r x,
      (let z := c r+R r*((s : ℂ)*c x-(s : ℂ)*c (b+r/s))
       z ∈ range c ∨ Bornology.IsBounded (connectedComponentIn (range c)ᶜ z)) := by
    intro r x
    let z := (s : ℂ)*c x
    have h := (hroll r).2.2
    have h' : placement c s b R r z ∈ range c ∪ inside (range c) :=
      h ⟨z,Or.inl ⟨x,rfl⟩,rfl⟩
    exact h'.elim Or.inl (fun h => Or.inr h.2)
  have hcmp := RollingContact.compare_rolling hL hs hε hco hTc hpc hpT hinj hd hunit hdT
    hout hR hcov
  have hpos := RollingComparison.pos_of_rolling_comparison hL hs hs₁ hκ hpκ hcmp hnonzero
  have hinc := RollingTurning.angle_shift hpT hθ hangle hturn
  have hm : StrictMono θ := strictMono_of_deriv_pos fun x => by rw [(hdθ x).deriv]; exact hpos x
  have hint : (∫ x in (0 : ℝ)..L, κ x) = 2*Real.pi := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdθ x)
      (hκ.intervalIntegrable 0 L), hturn, add_sub_cancel_left]
  exact ⟨κ,θ,hκ,hpκ,hpos,hdT,hcmp,hdθ,hangle,hinc,hm,hint⟩

end RollingSetup

end

/-! ## Lifting a homothetic trace to a real phase -/

section

open Complex Filter Set
open scoped Topology ComplexConjugate

namespace RollingPhase

/-- A continuous injective periodic enumeration of its image has a continuous phase lift
for every curve in that image. -/
theorem exists_continuous_phase {c A : ℝ → ℂ} {L : ℝ}
    (hL : 0 < L) (hc : Continuous c) (hp : Function.Periodic c L)
    (hinj : InjOn c (Ico 0 L)) (hA : Continuous A) (hmem : ∀ x, A x ∈ range c) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ ∀ x, c (ψ x) = A x := by
  let hfact : Fact (0<L) := ⟨hL⟩
  let Q := AddCircle L
  let f₀ : Q → ℂ := hp.lift
  have hfcoe (x : ℝ) : f₀ (x : Q) = c x := hp.lift_coe x
  have hcont : Continuous f₀ := by
    have hquo : Topology.IsQuotientMap ((↑) : ℝ → Q) := isQuotientMap_quotient_mk'
    exact hquo.continuous_iff.mpr (by simpa only [Function.comp_def,hfcoe] using hc)
  let rep := AddCircle.equivIco L (0 : ℝ)
  have hrep (u : Q) : ((rep u : ℝ) : Q) = u := AddCircle.coe_equivIco
  have hrep' (u : Q) : (rep u : ℝ) ∈ Ico 0 L := by
    simpa only [zero_add] using (rep u).property
  have hfmem (u : Q) : f₀ u ∈ range c :=
    ⟨(rep u : ℝ), (hfcoe _).symm.trans (congrArg f₀ (hrep u))⟩
  let f (u : Q) : range c := ⟨f₀ u,hfmem u⟩
  have hfcont : Continuous f := hcont.subtype_mk _
  have hfinj : Function.Injective f := by
    intro u v h
    have hh : c (rep u : ℝ) = c (rep v : ℝ) := by
      rw [← hfcoe, ← hfcoe, hrep, hrep]
      exact congrArg Subtype.val h
    have he := hinj (hrep' u) (hrep' v) hh
    rw [← hrep u, ← hrep v, he]
  have hfsurj : Function.Surjective f := by
    rintro ⟨z,⟨x,hx⟩⟩
    exact ⟨(x : Q),Subtype.ext ((hfcoe _).trans hx)⟩
  let e : Q ≃ range c := Equiv.ofBijective f ⟨hfinj,hfsurj⟩
  let eh : Q ≃ₜ range c := hfcont.homeoOfEquivCompactToT2 (f := e)
  let liftA : C(ℝ,Q) :=
    ⟨fun x => eh.symm ⟨A x,hmem x⟩, eh.continuous_symm.comp (hA.subtype_mk hmem)⟩
  obtain ⟨x₀,hx₀⟩ := QuotientAddGroup.mk_surjective (liftA 0)
  obtain ⟨F,hF,_⟩ := (AddCircle.isCoveringMap_coe L).existsUnique_continuousMap_lifts
    liftA 0 x₀ hx₀
  refine ⟨F, F.continuous, fun x => ?_⟩
  have h := congr_fun hF.2 x
  have h' : f (F x : Q) = ⟨A x,hmem x⟩ := by
    change ((F x : ℝ) : Q) = eh.symm ⟨A x,hmem x⟩ at h
    have eh_apply (u : Q) : eh u = f u := rfl
    rw [← eh_apply]
    exact eh.eq_symm_apply.mp h
  exact (hfcoe _).symm.trans (congrArg Subtype.val h')

/-- A continuous phase lift of a differentiable homothetic trace of a unit-speed curve
is differentiable. A tangent scalar projection has nonzero forward derivative; the
inverse derivative follows without choosing a local inverse. -/
theorem phase_differentiable {c T A V : ℝ → ℂ} {a : ℂ} {t : ℝ} {ψ : ℝ → ℝ}
    (ht : t ≠ 0) (hc : ∀ x, HasDerivAt c (T x) x)
    (hT : ∀ x, ‖T x‖=1) (hA : ∀ x, HasDerivAt A (V x) x)
    (hl : Continuous ψ) (he : ∀ x, A x = a + (t : ℂ)*c (ψ x)) (x : ℝ) :
    HasDerivAt ψ ((conj (T (ψ x))*V x).re / t) x := by
  let η := conj (T (ψ x))
  let f (y : ℝ) : ℝ := (η * (a + (t : ℂ)*c y)).re
  let g (y : ℝ) : ℝ := (η * A y).re
  have hnorm : η * T (ψ x) = 1 := by
    dsimp only [η]
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hT, one_pow, ofReal_one]
  have hf' := (((hc (ψ x)).const_mul (t : ℂ)).const_add a).const_mul η
  have hf₁ := reCLM.hasFDerivAt.comp_hasDerivAt (ψ x) hf'
  have hf : HasDerivAt f t (ψ x) := by
    have hv : (η * ((t : ℂ)*T (ψ x))).re = t := by
      rw [show η * ((t : ℂ)*T (ψ x)) = (t : ℂ)*(η * T (ψ x)) by ring,
        hnorm, mul_one, ofReal_re]
    simpa only [f, Function.comp_def, reCLM_apply, hv] using hf₁
  have hg' := reCLM.hasFDerivAt.comp_hasDerivAt x ((hA x).const_mul η)
  have hg : HasDerivAt g ((η * V x).re) x := by
    simpa only [g, Function.comp_def, reCLM_apply] using hg'
  exact HasDerivAt.of_comp_left (hl.continuousAt (x := x)) hf hg ht
    (Filter.Eventually.of_forall fun y => by simp only [Function.comp_apply,f,g,he y])

/-- A differentiable trace contained in a positive homothetic image has a differentiable
real phase. It is enough to know the registered range containment. -/
theorem exists_differentiable_phase
    {c T A V : ℝ → ℂ} {L t : ℝ} {a : ℂ}
    (hL : 0 < L) (ht : t ≠ 0) (hc : ∀ x, HasDerivAt c (T x) x)
    (hT : ∀ x, ‖T x‖=1) (hp : Function.Periodic c L)
    (hinj : InjOn c (Ico 0 L)) (hA : ∀ x, HasDerivAt A (V x) x)
    (hmem : ∀ x, A x ∈ range (fun u => a+(t : ℂ)*c u)) :
    ∃ ψ : ℝ → ℝ, (∀ x, A x = a+(t : ℂ)*c (ψ x)) ∧
      ∀ x, HasDerivAt ψ ((conj (T (ψ x))*V x).re / t) x := by
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hcontC : Continuous c := continuous_iff_continuousAt.mpr fun x => (hc x).continuousAt
  have hcontA : Continuous A := continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt
  let B (x : ℝ) := (A x-a)/(t : ℂ)
  have hcontB : Continuous B := (hcontA.sub continuous_const).div_const _
  have hB (x : ℝ) : B x ∈ range c := by
    obtain ⟨w,hw⟩ := hmem x
    refine ⟨w, ?_⟩
    change c w = (A x-a)/(t : ℂ)
    change a+(t : ℂ)*c w = A x at hw
    rw [← hw, add_sub_cancel_left, mul_div_cancel_left₀ _ htC]
  obtain ⟨ψ,hψ,hr⟩ := exists_continuous_phase hL hcontC hp hinj hcontB hB
  have hphase (x : ℝ) : A x = a+(t : ℂ)*c (ψ x) := by
    rw [hr x]
    change A x = a+(t : ℂ)*((A x-a)/(t : ℂ))
    field_simp
    ring
  exact ⟨ψ,hphase,phase_differentiable ht hc hT hA hψ hphase⟩

/-- Differentiate the registered homothetic trace identity along its real phase. -/
theorem velocity_eq {c T A V : ℝ → ℂ} {ψ : ℝ → ℝ} {a : ℂ} {t d x : ℝ}
    (hc : ∀ y, HasDerivAt c (T y) y) (hA : HasDerivAt A (V x) x)
    (hψ : HasDerivAt ψ d x) (he : ∀ y, A y = a+(t : ℂ)*c (ψ y)) :
    V x = (t*d : ℝ) • T (ψ x) := by
  have hd := (((hc (ψ x)).scomp x hψ).const_mul (t : ℂ)).const_add a
  have hfun : A = (fun y => a+(t : ℂ)*c (ψ y)) := funext he
  rw [hfun] at hA
  calc
    V x = (t : ℂ)*(d • T (ψ x)) := hA.unique hd
    _ = (t*d : ℝ) • T (ψ x) := by simp only [real_smul, ofReal_mul, mul_assoc]

end RollingPhase

end

/-! ## Positive traversal and bounded phase drift -/

section

open Complex Filter Set
open scoped Topology

namespace RollingTraceSign

/-- A nowhere stationary angle lift that advances somewhere advances everywhere. -/
theorem positive_rate_of_advance {α v : ℝ → ℝ} (hv : Continuous v)
    (hα : ∀ r, HasDerivAt α (v r) r) (hne : ∀ r, v r ≠ 0)
    (hadvance : ∃ a b : ℝ, a < b ∧ α a < α b) : ∀ r, 0 < v r := by
  intro r
  by_contra! hr
  have hrv : v r < 0 := lt_of_le_of_ne hr (hne r)
  have hall (t : ℝ) : v t < 0 := by
    by_contra! ht
    obtain ⟨u, hu⟩ := intermediate_value_univ r t hv
      (show (0 : ℝ) ∈ Icc (v r) (v t) from ⟨hrv.le, ht⟩)
    exact hne u hu
  have hanti : StrictAnti α := strictAnti_of_deriv_neg fun t => by
    rw [(hα t).deriv]
    exact hall t
  obtain ⟨a, b, hab, hab'⟩ := hadvance
  exact hab'.not_gt (hanti hab)

/-- Any local plateau must have two endpoints approached by nonzero values, if all
closed zero intervals have a uniform finite length bound. -/
theorem endpoints_of_not_dense {D : ℝ → ℝ} {P : ℝ}
    (hD : Continuous D) (hP : 0 < P)
    (hbound : ∀ a b, a < b → (∀ t ∈ Icc a b, D t = 0) → b - a < P)
    (hnd : ¬ Dense {t | D t ≠ 0}) :
    ∃ a b : ℝ, a < b ∧ (∀ t ∈ Icc a b, D t = 0) ∧
      a ∈ closure {t | D t ≠ 0} ∧ b ∈ closure {t | D t ≠ 0} := by
  classical
  let C : Set ℝ := closure {t | D t ≠ 0}
  have hC : IsClosed C := isClosed_closure
  have hn' : ¬ ∀ r : ℝ, r ∈ C := hnd
  push Not at hn'
  obtain ⟨r, hr⟩ := hn'
  let A := C ∩ Iic r
  let B := C ∩ Ici r
  have hA : A.Nonempty := by
    by_contra h
    have hzero (t : ℝ) (ht : t ∈ Icc (r - P) r) : D t = 0 := by
      by_contra! hne
      exact h ⟨t, subset_closure hne, ht.2⟩
    have hb := hbound (r-P) r (by linarith) hzero
    linarith
  have hB : B.Nonempty := by
    by_contra h
    have hzero (t : ℝ) (ht : t ∈ Icc r (r + P)) : D t = 0 := by
      by_contra! hne
      exact h ⟨t, subset_closure hne, ht.1⟩
    have hb := hbound r (r+P) (by linarith) hzero
    linarith
  have hAa : BddAbove A := ⟨r, fun _ ht => ht.2⟩
  have hBb : BddBelow B := ⟨r, fun _ ht => ht.2⟩
  let a := sSup A
  let b := sInf B
  have ha : a ∈ A := by
    rw [← (show IsClosed A from hC.inter isClosed_Iic).closure_eq]
    exact csSup_mem_closure hA hAa
  have hb : b ∈ B := by
    rw [← (show IsClosed B from hC.inter isClosed_Ici).closure_eq]
    exact csInf_mem_closure hB hBb
  have har : a < r := lt_of_le_of_ne ha.2 fun h => hr (h ▸ ha.1)
  have hrb : r < b := lt_of_le_of_ne hb.2 fun h => hr (h.symm ▸ hb.1)
  have hab : a < b := har.trans hrb
  have hz : EqOn D (fun _ => 0) (Ioo a b) := by
    intro t ht
    change D t = 0
    by_contra! hne
    have htc : t ∈ C := subset_closure hne
    rcases le_total t r with htr | htr
    · exact ht.1.not_ge (le_csSup hAa (show t ∈ A from ⟨htc, htr⟩))
    · exact ht.2.not_ge (csInf_le hBb (show t ∈ B from ⟨htc, htr⟩))
  have hz' := hz.closure hD continuous_const
  rw [closure_Ioo hab.ne] at hz'
  exact ⟨a, b, hab, hz', ha.1, hb.1⟩

/-- Ruling out a zero plateau with both endpoints approached by nonzero values
gives density of nonzero values under a uniform plateau length bound. -/
theorem dense_of_no_plateau {D : ℝ → ℝ} {P : ℝ}
    (hD : Continuous D) (hP : 0 < P)
    (hbound : ∀ a b, a < b → (∀ t ∈ Icc a b, D t = 0) → b - a < P)
    (hends : ∀ a b, a < b → (∀ t ∈ Icc a b, D t = 0) →
      a ∈ closure {t | D t ≠ 0} → b ∈ closure {t | D t ≠ 0} → False) :
    Dense {t | D t ≠ 0} := by
  by_contra h
  obtain ⟨a, b, hab, hz, ha, hb⟩ := endpoints_of_not_dense hD hP hbound h
  exact hends a b hab hz ha hb

/-- Derivative of a complex unit direction represented by a real angle. -/
theorem hasDerivAt_unit_direction {α : ℝ → ℝ} {v t : ℝ} (h : HasDerivAt α v t) :
    HasDerivAt (fun r => exp ((α r : ℂ) * I))
      ((v : ℂ) * I * exp ((α t : ℂ) * I)) t := by
  have hc := h.ofReal_comp
  have hlin := hc.mul_const I
  have he := ((hasDerivAt_exp ((α t : ℂ) * I)).hasFDerivAt.restrictScalars ℝ)
    |>.comp_hasDerivAt t hlin
  exact he

/-- The two candidate tangent directions have the same angular rate as the normal.
Squaring their complex unit vectors eliminates the sign. -/
theorem angle_rates_eq_of_tangent {α β : ℝ → ℝ} {u v r : ℝ}
    (hα : HasDerivAt α u r) (hβ : HasDerivAt β v r)
    (htan : ∀ᶠ t in 𝓝 r, exp ((β t : ℂ) * I) = I * exp ((α t : ℂ) * I) ∨
      exp ((β t : ℂ) * I) = -(I * exp ((α t : ℂ) * I))) :
    u = v := by
  let A (t : ℝ) := exp ((α t : ℂ) * I)
  let B (t : ℝ) := exp ((β t : ℂ) * I)
  have heq : (fun t => B t ^ 2) =ᶠ[𝓝 r] (fun t => -(A t ^ 2)) := by
    filter_upwards [htan] with t ht
    change B t = I * A t ∨ B t = -(I * A t) at ht
    rcases ht with ht | ht
    · rw [ht, mul_pow, pow_two I, I_mul_I, neg_one_mul]
    · rw [ht, neg_sq, mul_pow, pow_two I, I_mul_I, neg_one_mul]
  have h₁ := (hasDerivAt_unit_direction hα).pow 2 |>.neg
  have h₂ := (hasDerivAt_unit_direction hβ).pow 2
  have hd := ((h₁.congr_of_eventuallyEq heq).unique h₂)
  have hval : B r ^ 2 = -(A r ^ 2) := heq.eq_of_nhds
  change -(2 * A r ^ (2 - 1) * ((u : ℂ) * I * A r)) =
    2 * B r ^ (2 - 1) * ((v : ℂ) * I * B r) at hd
  have hcancel : (((u : ℂ) - (v : ℂ)) * (2 * I * A r ^ 2)) = 0 := by
    have hd' : -(2 * (u : ℂ) * I * A r ^ 2) = 2 * (v : ℂ) * I * B r ^ 2 := by
      calc
        _ = -(2 * A r ^ ((2 : ℕ) - 1) * ((u : ℂ) * I * A r)) := by ring
        _ = 2 * B r ^ ((2 : ℕ) - 1) * ((v : ℂ) * I * B r) := hd
        _ = _ := by ring
    rw [hval] at hd'
    linear_combination -hd'
  have hn : (2 * I * A r ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (pow_ne_zero _ (exp_ne_zero _))
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_right hn))

/-- A complex tangent equation determines the absolute speed. -/
theorem abs_speed_eq {α β σ m : ℝ} (hm : 0 ≤ m)
    (h : (σ : ℂ) * exp ((β : ℂ) * I) = (m : ℂ) * (I * exp ((α : ℂ) * I))) :
    |σ| = m := by
  have hn := congrArg norm h
  simpa [norm_mul, norm_real, norm_exp_ofReal_mul_I, Real.norm_eq_abs, abs_of_nonneg hm]
    using hn

/-- A positive normal speed forces one of the two possible signed tangent directions. -/
theorem tangent_eq_or_neg {α β σ m : ℝ} (hm : 0 < m)
    (h : (σ : ℂ) * exp ((β : ℂ) * I) = (m : ℂ) * (I * exp ((α : ℂ) * I))) :
    exp ((β : ℂ) * I) = I * exp ((α : ℂ) * I) ∨
      exp ((β : ℂ) * I) = -(I * exp ((α : ℂ) * I)) := by
  have habs := abs_speed_eq hm.le h
  have hmC := Complex.ofReal_ne_zero.mpr hm.ne'
  rcases le_total 0 σ with hp | hn
  · rw [abs_of_nonneg hp] at habs
    rw [habs] at h
    exact Or.inl (mul_left_cancel₀ hmC h)
  · rw [abs_of_nonpos hn] at habs
    rw [show σ = -m by linarith, ofReal_neg, neg_mul] at h
    have hh : (m : ℂ) * exp ((β : ℂ) * I) = (m : ℂ) * -(I * exp ((α : ℂ) * I)) := by
      rw [mul_neg, ← h, neg_neg]
    exact Or.inr (mul_left_cancel₀ hmC hh)

/-- A real angular lift whose period increments are positive, up to a bounded
perturbation, advances somewhere. -/
theorem advance_of_bounded_difference {α θ : ℝ → ℝ} {L δ B : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hθ : ∀ r, θ (r + L) = θ r + δ)
    (hB : ∀ r, |α r - θ r| ≤ B) :
    ∃ a b : ℝ, a < b ∧ α a < α b := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * B / δ) 0)
  have hn0 : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have hnB : 2 * B / δ < n := (le_max_left _ _).trans_lt hn
  have hh (k : ℕ) : θ ((k : ℝ) * L) = θ 0 + k * δ := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [Nat.cast_succ, add_mul, one_mul, hθ, hk]
      ring
  have ha := abs_le.mp (hB 0)
  have hb := abs_le.mp (hB (n * L))
  rw [hh] at hb
  refine ⟨0, n * L, mul_pos hn0 hL, ?_⟩
  linarith [(div_lt_iff₀ hδ).mp hnB, ha.2, hb.1]

/-- Positive speed points traverse the target in its positive direction, and the
contact angle has positive derivative even at zero speed points. -/
theorem positive_trace_rates {α β va vb D W S K : ℝ → ℝ}
    (hva : Continuous va) (hD : Continuous D) (hnD : ∀ r, 0 ≤ D r)
    (hW : ∀ r, 0 < W r) (hK : ∀ r, 0 < K r)
    (hα : ∀ r, HasDerivAt α (va r) r) (hβ : ∀ r, HasDerivAt β (vb r) r)
    (hvb : ∀ r, vb r = K r * S r)
    (htrace : ∀ r, (S r : ℂ) * exp ((β r : ℂ) * I) =
      ((D r * W r : ℝ) : ℂ) * (I * exp ((α r : ℂ) * I)))
    (hzero : ∀ r, D r = 0 → 0 < va r)
    (hadvance : ∃ a b : ℝ, a < b ∧ α a < α b) :
    (∀ r, 0 < va r) ∧
      ∀ r, 0 < D r → 0 < S r ∧ exp ((β r : ℂ) * I) = I * exp ((α r : ℂ) * I) := by
  have hrates (r : ℝ) (hr : 0 < D r) : va r = vb r := by
    apply angle_rates_eq_of_tangent (hα r) (hβ r)
    have he : ∀ᶠ t in 𝓝 r, 0 < D t :=
      (isOpen_lt continuous_const hD).mem_nhds hr
    filter_upwards [he] with t ht
    exact tangent_eq_or_neg (mul_pos ht (hW t)) (htrace t)
  have hne (r : ℝ) : va r ≠ 0 := by
    rcases (hnD r).eq_or_lt with hz | hp
    · exact (hzero r hz.symm).ne'
    have hs : |S r| = D r * W r := abs_speed_eq (mul_nonneg (hnD r) (hW r).le) (htrace r)
    have hS : S r ≠ 0 := by
      intro h
      rw [h, abs_zero] at hs
      exact (mul_pos hp (hW r)).ne' hs.symm
    rw [hrates r hp, hvb]
    exact mul_ne_zero (hK r).ne' hS
  have hpos := positive_rate_of_advance hva hα hne hadvance
  refine ⟨hpos, fun r hr => ?_⟩
  have hSr : 0 < S r := by
    have h := hpos r
    rw [hrates r hr, hvb] at h
    by_contra! hn
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (hK r).le hn)
  have heq := abs_speed_eq (mul_nonneg (hnD r) (hW r).le) (htrace r)
  rw [abs_of_pos hSr] at heq
  have ht := htrace r
  rw [← heq] at ht
  exact ⟨hSr, mul_left_cancel₀ (ofReal_ne_zero.mpr hSr.ne') ht⟩

/-- Constant parts of the trace and rotation cannot contain a whole inner lap,
and equality of the support directions at the endpoints of a shorter stall
forces equality of the two outer contact points. -/
theorem dense_of_ray_uniqueness {D : ℝ → ℝ} {outer trace rot z w N : ℝ → ℂ} {P L : ℝ}
    (hD : Continuous D) (hP : 0 < P) (hPL : P < L)
    (houter : ∀ a b, a < b → b - a < L → outer a ≠ outer b)
    (htraceRot : ∀ a b, a < b → (∀ t ∈ Icc a b, D t = 0) →
      trace a = trace b ∧ rot a = rot b)
    (hper : ∀ r, z (r + P) = z r)
    (hw : ∀ r, w r = rot r * z r) (hout : ∀ r, outer r = trace r + w r)
    (hrot : ∀ r, ‖rot r‖ = 1) (hwc : Continuous w) (hwne : ∀ r, w r ≠ 0)
    (hNc : Continuous N) (hN : ∀ a b, trace a = trace b → N a = N b)
    (hNw : ∀ r, D r ≠ 0 → N r = w r / (‖w r‖ : ℂ))
    (hray : ∀ a b, z a / (‖z a‖ : ℂ) = z b / (‖z b‖ : ℂ) → z a = z b) :
    Dense {r | D r ≠ 0} := by
  have hbound (a b : ℝ) (_hab : a < b) (hz : ∀ t ∈ Icc a b, D t = 0) : b - a < P := by
    by_contra! h
    have hsub : Icc a (a + P) ⊆ Icc a b := Icc_subset_Icc_right (by linarith)
    have ⟨ht, hR⟩ := htraceRot a (a + P) (by linarith) (fun t ht => hz t (hsub ht))
    have hsame : outer a = outer (a + P) := by
      rw [hout, hout, hw, hw, hper, ht, hR]
    exact houter a (a + P) (by linarith) (by linarith) hsame
  apply dense_of_no_plateau hD hP hbound
  intro a b hab hz ha hb
  have hn : EqOn N (fun r => w r / (‖w r‖ : ℂ)) {r | D r ≠ 0} := fun r hr => hNw r hr
  have hnc : Continuous (fun r => w r / (‖w r‖ : ℂ)) :=
    hwc.div (continuous_ofReal.comp hwc.norm) (fun r =>
      ofReal_ne_zero.mpr fun hr => hwne r (norm_eq_zero.mp hr))
  have hn' := hn.closure hNc hnc
  have ⟨ht, hR⟩ := htraceRot a b hab hz
  have hdirs : w a / (‖w a‖ : ℂ) = w b / (‖w b‖ : ℂ) :=
    (hn' ha).symm.trans ((hN a b ht).trans (hn' hb))
  have hnorm (r : ℝ) : w r / (‖w r‖ : ℂ) = rot r * (z r / (‖z r‖ : ℂ)) := by
    rw [hw, norm_mul, hrot, one_mul, mul_div_assoc]
  rw [hnorm, hnorm, ← hR] at hdirs
  have hRne : rot a ≠ 0 := by
    intro h
    have hr := hrot a
    rw [h, norm_zero] at hr
    norm_num at hr
  have hzz := hray a b (mul_left_cancel₀ hRne hdirs)
  have hsame : outer a = outer b := by rw [hout, hout, hw, hw, ht, hR, hzz]
  exact houter a b hab ((hbound a b hab hz).trans hPL) hsame

/-- Functions with zero derivative on a closed interval agree at its endpoints. -/
theorem eq_endpoints_of_deriv_zero {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ r ∈ Icc a b, HasDerivAt f 0 r) : f a = f b := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hf r hr).hasDerivWithinAt) (fun _ _ => norm_zero.le)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  have hz : ‖f b - f a‖ = 0 := le_antisymm (by simpa using h) (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

/-- Once the nonzero-speed points are dense, continuity extends their tangent
identity to all points. A zero speed would then make the contact angle stationary. -/
theorem positive_speed_of_dense {α β va vb D W S K : ℝ → ℝ}
    (hdense : Dense {r | D r ≠ 0})
    (hnD : ∀ r, 0 ≤ D r)
    (hα : ∀ r, HasDerivAt α (va r) r) (hβ : ∀ r, HasDerivAt β (vb r) r)
    (hvb : ∀ r, vb r = K r * S r)
    (htrace : ∀ r, (S r : ℂ) * exp ((β r : ℂ) * I) =
      ((D r * W r : ℝ) : ℂ) * (I * exp ((α r : ℂ) * I)))
    (hva : ∀ r, 0 < va r)
    (hpos : ∀ r, 0 < D r → exp ((β r : ℂ) * I) = I * exp ((α r : ℂ) * I)) :
    ∀ r, 0 < D r := by
  have hαc : Continuous α := continuous_iff_continuousAt.mpr fun r => (hα r).continuousAt
  have hβc : Continuous β := continuous_iff_continuousAt.mpr fun r => (hβ r).continuousAt
  have hc₁ : Continuous (fun r => exp ((β r : ℂ) * I)) :=
    continuous_exp.comp ((continuous_ofReal.comp hβc).mul continuous_const)
  have hc₂ : Continuous (fun r => I * exp ((α r : ℂ) * I)) :=
    continuous_const.mul (continuous_exp.comp ((continuous_ofReal.comp hαc).mul continuous_const))
  have heq : EqOn (fun r => exp ((β r : ℂ) * I)) (fun r => I * exp ((α r : ℂ) * I))
      {r | D r ≠ 0} := fun r hr => hpos r (lt_of_le_of_ne (hnD r) (Ne.symm hr))
  have htan (r : ℝ) := heq.closure hc₁ hc₂ (hdense r)
  intro r
  rcases (hnD r).eq_or_lt with hz | hp
  · have hrates := angle_rates_eq_of_tangent (hα r) (hβ r)
      (Eventually.of_forall fun t => Or.inl (htan t))
    have hs' := htrace r
    rw [← hz, zero_mul, ofReal_zero, zero_mul] at hs'
    have hS := (mul_eq_zero.mp hs').resolve_right (exp_ne_zero _)
    have h := hva r
    rw [hrates, hvb, ofReal_eq_zero.mp hS, mul_zero] at h
    exact False.elim ((lt_irrefl _) h)
  · exact hp

end RollingTraceSign

open Complex Filter Set
open scoped ComplexConjugate Topology

namespace RollingPolar

/-- The radius vector in the moving tangent frame. -/
def radial (c T : ℝ → ℂ) (q : ℂ) (r : ℝ) : ℂ :=
  conj (T r) * (c r - q)

theorem unit_mul_conj {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, h, one_pow, ofReal_one]

theorem radial_derivative {c T : ℝ → ℂ} {κ : ℝ → ℝ} {q : ℂ} {r : ℝ}
    (hc : HasDerivAt c (T r) r)
    (hT : HasDerivAt T ((κ r : ℂ) * I * T r) r) (hu : ‖T r‖ = 1) :
    HasDerivAt (radial c T q) (-(κ r : ℂ) * I * radial c T q r + 1) r := by
  have hd := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hT
  have hTc : HasDerivAt (fun t => conj (T t)) (-(κ r : ℂ) * I * conj (T r)) r := by
    change HasDerivAt (fun t => conj (T t)) (conj ((κ r : ℂ) * I * T r)) r at hd
    apply hd.congr_deriv
    simp [map_mul]
  have hm := hTc.mul (hc.sub_const q)
  apply hm.congr_deriv
  change -(κ r : ℂ) * I * conj (T r) * (c r - q) + conj (T r) * T r =
    -(κ r : ℂ) * I * radial c T q r + 1
  rw [mul_comm (conj (T r)) (T r), unit_mul_conj hu, radial]
  ring

theorem radius_arg_derivative {c T : ℝ → ℂ} {κ : ℝ → ℝ} {q : ℂ} {r : ℝ}
    (hc : HasDerivAt c (T r) r)
    (hT : HasDerivAt T ((κ r : ℂ) * I * T r) r) (hu : ‖T r‖ = 1)
    (hIm : (radial c T q r).im < 0) :
    HasDerivAt (fun t => (radial c T q t).arg)
      ((radial c T q r)⁻¹.im - κ r) r := by
  let z := radial c T q r
  have hz : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hIm.ne)
  have hne : z ≠ 0 := slitPlane_ne_zero hz
  have hd := (radial_derivative hc hT hu (q := q)).clog_real hz
  have him := imCLM.hasFDerivAt.comp_hasDerivAt r hd
  have hsplit : (-(κ r : ℂ) * I * z + 1) / z = -(κ r : ℂ) * I + z⁻¹ := by
    field_simp
  change HasDerivAt (fun t => (log (radial c T q t)).im)
    (((-(κ r : ℂ) * I * z + 1) / z).im) r at him
  simp only [log_im, hsplit, add_im, mul_im, neg_re, ofReal_re, I_im, mul_one, neg_im,
    ofReal_im, I_re, mul_zero, add_zero] at him
  exact him.congr_deriv (by ring)

theorem inv_im_pos {z : ℂ} (h : z.im < 0) : 0 < z⁻¹.im := by
  rw [inv_im]
  exact div_pos (neg_pos.mpr h) (normSq_pos.mpr fun hz => by subst z; simp at h)

/-- The polar angle about an interior point is the tangent angle plus the
principal argument of the radius vector in that tangent frame. -/
noncomputable def angle (c T : ℝ → ℂ) (q : ℂ) (θ : ℝ → ℝ) (r : ℝ) : ℝ :=
  θ r + (radial c T q r).arg

theorem angle_derivative {c T : ℝ → ℂ} {κ θ : ℝ → ℝ} {q : ℂ} {r : ℝ}
    (hc : HasDerivAt c (T r) r)
    (hT : HasDerivAt T ((κ r : ℂ) * I * T r) r) (hu : ‖T r‖ = 1)
    (hθ : HasDerivAt θ (κ r) r) (hIm : (radial c T q r).im < 0) :
    HasDerivAt (angle c T q θ) (radial c T q r)⁻¹.im r :=
  (hθ.add (radius_arg_derivative hc hT hu hIm)).congr_deriv (by ring)

theorem angle_strictMono {c T : ℝ → ℂ} {κ θ : ℝ → ℝ} {q : ℂ}
    (hc : ∀ r, HasDerivAt c (T r) r)
    (hT : ∀ r, HasDerivAt T ((κ r : ℂ) * I * T r) r) (hu : ∀ r, ‖T r‖ = 1)
    (hθ : ∀ r, HasDerivAt θ (κ r) r) (hIm : ∀ r, (radial c T q r).im < 0) :
    StrictMono (angle c T q θ) := by
  apply strictMono_of_deriv_pos
  intro r
  rw [(angle_derivative (hc r) (hT r) (hu r) (hθ r) (hIm r)).deriv]
  exact inv_im_pos (hIm r)

theorem angle_shift {c T : ℝ → ℂ} {θ : ℝ → ℝ} {q : ℂ} {L δ : ℝ}
    (hc : ∀ r, c (r + L) = c r) (hT : ∀ r, T (r + L) = T r)
    (hθ : ∀ r, θ (r+L) = θ r + δ) (r : ℝ) :
    angle c T q θ (r + L) = angle c T q θ r + δ := by
  simp only [angle, radial, hc, hT, hθ]
  ring

theorem lifted_direction {T z : ℂ} {θ s : ℝ}
    (hT : T = exp ((θ : ℂ) * I)) (hu : ‖T‖ = 1) (hs : 0 < s) (hz : z ≠ 0) :
    exp (((θ + z.arg : ℝ) : ℂ) * I) =
      ((s : ℂ) * T * z) / (‖(s : ℂ) * T * z‖ : ℂ) := by
  have hnorm : ‖(s : ℂ) * T * z‖ = s * ‖z‖ := by
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hs.le, hu, mul_one]
  rw [hnorm, ofReal_mul]
  apply (eq_div_iff (mul_ne_zero (ofReal_ne_zero.mpr hs.ne')
    (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))).mpr
  rw [ofReal_add, add_mul, exp_add, ← hT]
  calc
    _ = (s : ℂ) * T * ((‖z‖ : ℂ) * exp ((z.arg : ℂ) * I)) := by ring
    _ = _ := by rw [norm_mul_exp_arg_mul_I]

theorem angle_direction {c T : ℝ → ℂ} {θ : ℝ → ℝ} {q : ℂ} {r : ℝ}
    (hu : ‖T r‖ = 1) (hθ : T r = exp ((θ r : ℂ) * I))
    (hIm : (radial c T q r).im < 0) :
    exp (((angle c T q θ r : ℝ) : ℂ) * I) = (c r - q) / (‖c r - q‖ : ℂ) := by
  have hz : radial c T q r ≠ 0 := slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inr hIm.ne))
  have h := lifted_direction hθ hu (s := 1) (by norm_num) hz
  have he : T r * radial c T q r = c r - q := by
    rw [radial, ← mul_assoc, unit_mul_conj hu, one_mul]
  simpa only [angle, ofReal_one, one_mul, he] using h

/-- The angle of the moving contact radius, with phase shift and change of speed
on the inner boundary. -/
noncomputable def traceAngle (c T : ℝ → ℂ) (q : ℂ) (θ : ℝ → ℝ) (b s r : ℝ) : ℝ :=
  θ r + (radial c T q (b + r / s)).arg

theorem traceAngle_derivative {c T : ℝ → ℂ} {κ θ : ℝ → ℝ} {q : ℂ} {b s r : ℝ}
    (hc : ∀ r, HasDerivAt c (T r) r)
    (hT : ∀ r, HasDerivAt T ((κ r : ℂ) * I * T r) r) (hu : ∀ r, ‖T r‖ = 1)
    (hθ : HasDerivAt θ (κ r) r) (hIm : ∀ r, (radial c T q r).im < 0) :
    HasDerivAt (traceAngle c T q θ b s)
      ((radial c T q (b + r / s))⁻¹.im / s - (κ (b + r / s) / s - κ r)) r := by
  let u (t : ℝ) := b + t / s
  have hu' : HasDerivAt u (1 / s) r := by
    simpa only [id_eq] using ((hasDerivAt_id r).div_const s).const_add b
  have hz := radius_arg_derivative (hc (u r)) (hT (u r)) (hu (u r)) (hIm (u r))
  have hd := hθ.add (hz.comp r hu')
  apply hd.congr_deriv
  change κ r + (((radial c T q (u r))⁻¹.im - κ (u r)) * (1 / s)) =
    (radial c T q (u r))⁻¹.im / s - (κ (u r) / s - κ r)
  ring

theorem traceAngle_bounded {c T : ℝ → ℂ} {θ : ℝ → ℝ} {q : ℂ} {b s r : ℝ} :
    |traceAngle c T q θ b s r - θ r| ≤ Real.pi := by
  rw [traceAngle, add_sub_cancel_left]
  exact abs_arg_le_pi _

theorem traceAngle_direction {c T : ℝ → ℂ} {θ : ℝ → ℝ} {q : ℂ} {b s r : ℝ}
    (hθ : T r = exp ((θ r : ℂ) * I)) (hu : ‖T r‖ = 1) (hs : 0 < s)
    (hIm : (radial c T q (b + r / s)).im < 0) :
    exp ((traceAngle c T q θ b s r : ℂ) * I) =
      ((s : ℂ) * T r * radial c T q (b + r / s)) /
        (‖(s : ℂ) * T r * radial c T q (b + r / s)‖ : ℂ) :=
  lifted_direction hθ hu hs (slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inr hIm.ne)))

/-- The rate of the lifted trace angle depends continuously on its phase. -/
theorem continuous_trace_rate {c T : ℝ → ℂ} {κ : ℝ → ℝ} {q : ℂ} {b s : ℝ}
    (hc : Continuous c) (hT : Continuous T) (hκ : Continuous κ)
    (hIm : ∀ r, (radial c T q r).im < 0) :
    Continuous (fun r => (radial c T q (b + r / s))⁻¹.im / s -
      (κ (b + r / s) / s - κ r)) := by
  have hr : Continuous (radial c T q) :=
    (continuous_conj.comp hT).mul (hc.sub continuous_const)
  have hu : Continuous (fun r => b + r / s) := by fun_prop
  have hinv : Continuous (fun r => (radial c T q (b + r / s))⁻¹) :=
    (hr.comp hu).inv₀ fun r => slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inr (hIm _).ne))
  exact ((continuous_im.comp hinv).div_const s).sub (((hκ.comp hu).div_const s).sub hκ)

private theorem norm_le_of_support_ray {T x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hinside : (conj T * x).im < 0) (hside : 0 ≤ (conj T * (y - x)).im)
    (hray : x / (‖x‖ : ℂ) = y / (‖y‖ : ℂ)) : ‖y‖ ≤ ‖x‖ := by
  have hcross := (div_eq_div_iff (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
    (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy))).mp hray
  have he : (‖x‖ : ℂ) * (y - x) = ((‖y‖ - ‖x‖ : ℝ) : ℂ) * x := by
    rw [ofReal_sub]
    linear_combination -hcross
  have he' : ‖x‖ * (conj T * (y - x)).im =
      (‖y‖ - ‖x‖) * (conj T * x).im := by
    have ht := congrArg (fun z : ℂ => (conj T * z).im) he
    change (conj T * ((‖x‖ : ℂ) * (y - x))).im =
      (conj T * (((‖y‖ - ‖x‖ : ℝ) : ℂ) * x)).im at ht
    rw [← mul_left_comm (‖x‖ : ℂ), ← mul_left_comm (((‖y‖ - ‖x‖ : ℝ) : ℂ))] at ht
    simpa only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using ht
  have hnonneg : 0 ≤ (‖y‖ - ‖x‖) * (conj T * x).im :=
    he' ▸ mul_nonneg (norm_nonneg x) hside
  by_contra! hlt
  exact (mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hinside).not_ge hnonneg

/-- A support direction separates the interior point strictly from its line.
Consequently any ray from the interior point meets the boundary at most once. -/
theorem ray_unique_of_support {c T : ℝ → ℂ} {q : ℂ}
    (hinside : ∀ r, (radial c T q r).im < 0)
    (hsupport : ∀ r u, 0 ≤ (conj (T r) * (c u - c r)).im)
    {a b : ℝ} (hray : (c a - q) / (‖c a - q‖ : ℂ) =
      (c b - q) / (‖c b - q‖ : ℂ)) : c a - q = c b - q := by
  have hne (r : ℝ) : c r - q ≠ 0 := by
    intro hz
    have hh := hinside r
    simp [radial, hz] at hh
  have hs (r u : ℝ) : 0 ≤ (conj (T r) * ((c u - q) - (c r - q))).im := by
    rw [show (c u - q) - (c r - q) = c u - c r by ring]
    exact hsupport r u
  have ha := norm_le_of_support_ray (hne a) (hne b) (hinside a) (hs a b) hray
  have hb := norm_le_of_support_ray (hne b) (hne a) (hinside b) (hs b a) hray.symm
  rw [le_antisymm hb ha] at hray
  exact (div_left_inj' (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne b)))).mp hray

end RollingPolar

open Complex Filter Set
open scoped ComplexConjugate Topology

namespace RollingRegularity

private theorem normalize_scale (s : ℝ) (z : ℂ) (hs : 0 < s) :
    ((s : ℂ) * z) / (‖(s : ℂ) * z‖ : ℂ) = z / (‖z‖ : ℂ) := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg hs.le, ofReal_mul]
  exact mul_div_mul_left _ _ (ofReal_ne_zero.mpr hs.ne')

private theorem bound_phase_gap {θ φ : ℝ → ℝ} {L δ B : ℝ} (hδ : 0 < δ)
    (hθ : StrictMono θ) (hperiod : ∀ r, θ (r + L) = θ r + δ)
    (hB : ∀ r, |θ (φ r) - θ r| ≤ B) :
    ∃ K : ℝ, ∀ r, |φ r - r| ≤ K := by
  obtain ⟨n, hn⟩ := exists_nat_gt (B / δ)
  have hN : B < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  have hsteps (r : ℝ) (m : ℕ) : θ (r + m * L) = θ r + m * δ := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [Nat.cast_succ, show r+((m : ℝ)+1)*L = (r+m*L)+L by ring, hperiod, hm]
      ring
  refine ⟨(n : ℝ) * L, fun r => abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := hsteps (r - n*L) n
    rw [sub_add_cancel] at h
    have hr : θ (r - n*L) ≤ θ (φ r) := by linarith [(abs_le.mp (hB r)).1]
    linarith [hθ.le_iff_le.mp hr]
  · have hr : θ (φ r) ≤ θ (r + n*L) := by
      rw [hsteps]
      linarith [(abs_le.mp (hB r)).2]
    linarith [hθ.le_iff_le.mp hr]

/-- Once the rolled copy and homothetic phase are expressed in tangent coordinates,
the trace moves positively and its phase stays a bounded distance from outer arclength. -/
theorem positive_phase_and_gap {c T R Y A : ℝ → ℂ} {κ θ φ rate : ℝ → ℝ}
    {L s b t : ℝ} {q a : ℂ}
    (hL : 0 < L) (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t)
    (hc : ∀ r, HasDerivAt c (T r) r)
    (hT : ∀ r, HasDerivAt T ((κ r : ℂ) * I * T r) r)
    (hunit : ∀ r, ‖T r‖ = 1) (hκ : Continuous κ) (hκpos : ∀ r, 0 < κ r)
    (hθ : ∀ r, HasDerivAt θ (κ r) r)
    (hθexp : ∀ r, T r = exp ((θ r : ℂ) * I))
    (hθinc : ∀ r, θ (r + L) = θ r + 2 * Real.pi)
    (hinside : ∀ r, (conj (T r) * (c r - q)).im < 0)
    (hsupp : ∀ r u, 0 ≤ (conj (T r) * (c u - c r)).im)
    (hcper : ∀ r, c (r + L) = c r)
    (houtinj : ∀ x y, x < y → y - x < L → c x ≠ c y)
    (hTfiber : ∀ x y, c x = c y → T x = T y)
    (hRunit : ∀ r, ‖R r‖ = 1)
    (hRtan : ∀ r, R r * T (b + r / s) = T r)
    (hRder : ∀ r, HasDerivAt R (-((κ (b + r / s) / s - κ r : ℝ) : ℂ) * I * R r) r)
    (hY : ∀ r, Y r = R r * (c (b + r / s) - q))
    (hA : ∀ r, A r = c r - (s : ℂ) * Y r)
    (hA' : ∀ r, HasDerivAt A (((κ (b + r / s) - s * κ r : ℝ) : ℂ) * I * Y r) r)
    (hD : ∀ r, 0 ≤ κ (b + r / s) / s - κ r)
    (hφ : ∀ r, HasDerivAt φ (rate r) r)
    (htarget : ∀ r, A r = a + (t : ℂ) * c (φ r)) :
    (∀ r, 0 < rate r) ∧ (∃ K : ℝ, ∀ r, |φ r - r| ≤ K) ∧
      (∀ r, T (φ r) = I * (Y r / (‖Y r‖ : ℂ))) := by
  let u (r : ℝ) := b + r / s
  let D (r : ℝ) := κ (u r) / s - κ r
  let z (r : ℝ) := (s : ℂ) * (c (u r) - q)
  let w (r : ℝ) := (s : ℂ) * Y r
  let S (r : ℝ) := t * rate r
  let α := RollingPolar.traceAngle c T q θ b s
  let β := θ ∘ φ
  let va (r : ℝ) := (RollingPolar.radial c T q (u r))⁻¹.im / s - D r
  let vb (r : ℝ) := κ (φ r) * rate r
  let K (r : ℝ) := κ (φ r) / t
  let W (r : ℝ) := ‖w r‖
  have huc : Continuous u := by dsimp [u]; fun_prop
  have hDc : Continuous D := ((hκ.comp huc).div_const s).sub hκ
  have hcc : Continuous c := continuous_iff_continuousAt.mpr fun r => (hc r).continuousAt
  have hTc : Continuous T := continuous_iff_continuousAt.mpr fun r => (hT r).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun r => (hφ r).continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun r => (hA' r).continuousAt
  have hwA : ∀ r, w r = c r - A r := fun r => by rw [hA]; exact (sub_sub_cancel _ _).symm
  have hwc : Continuous w := by
    rw [show w = fun r => c r - A r from funext hwA]
    exact hcc.sub hAc
  have hz0 (r : ℝ) : c (u r) - q ≠ 0 := by
    intro h
    have hh := hinside (u r)
    simp [h] at hh
  have hRne (r : ℝ) : R r ≠ 0 := by
    intro he
    have h := hRunit r
    rw [he, norm_zero] at h
    norm_num at h
  have hsw (r : ℝ) : w r = R r * z r := by
    dsimp [w, z, u]
    rw [hY]
    ring
  have hwne (r : ℝ) : w r ≠ 0 := by
    rw [hsw]
    exact mul_ne_zero (hRne r) (mul_ne_zero (ofReal_ne_zero.mpr hs.ne') (hz0 r))
  have hW (r : ℝ) : 0 < W r := norm_pos_iff.mpr (hwne r)
  have hRform (r : ℝ) : R r = T r * conj (T (u r)) := by
    rw [← hRtan, mul_assoc, RollingPolar.unit_mul_conj (hunit _), mul_one]
  have hαdir (r : ℝ) : exp ((α r : ℂ) * I) = w r / (‖w r‖ : ℂ) := by
    have h := RollingPolar.traceAngle_direction (c := c) (q := q) (b := b) (s := s)
      (hθexp r) (hunit r) hs (hinside (u r))
    have he : (s : ℂ) * T r * RollingPolar.radial c T q (u r) = w r := by
      dsimp [w]
      rw [hY, hRform, RollingPolar.radial]
      ring
    rw [he] at h
    exact h
  have hα (r : ℝ) : HasDerivAt α (va r) r :=
    RollingPolar.traceAngle_derivative hc hT hunit (hθ r) hinside
  have hva : Continuous va := RollingPolar.continuous_trace_rate hcc hTc hκ hinside
  have hβ (r : ℝ) : HasDerivAt β (vb r) r := (hθ (φ r)).comp r (hφ r)
  have hvb (r : ℝ) : vb r = K r * S r := by
    dsimp [vb, K, S]
    field_simp
  have hAphase (r : ℝ) : HasDerivAt A ((S r : ℂ) * T (φ r)) r := by
    have hp := ((hc (φ r)).scomp r (hφ r)).const_mul (t : ℂ) |>.const_add a
    change HasDerivAt (fun r => a + (t : ℂ) * c (φ r))
      ((t : ℂ) * (rate r • T (φ r))) r at hp
    rw [← show A = fun r => a + (t : ℂ) * c (φ r) from funext htarget] at hp
    apply hp.congr_deriv
    change (t : ℂ) * (rate r • T (φ r)) = ((t * rate r : ℝ) : ℂ) * T (φ r)
    rw [Complex.real_smul, ofReal_mul]
    ring
  have hAroll (r : ℝ) : HasDerivAt A ((D r : ℂ) * I * w r) r := by
    apply (hA' r).congr_deriv
    have he : κ (u r) - s * κ r = D r * s := by dsimp [D]; field_simp
    change (((κ (u r) - s * κ r : ℝ) : ℂ) * I * Y r) =
      (D r : ℂ) * I * ((s : ℂ) * Y r)
    rw [he, ofReal_mul]
    ring
  have htrace (r : ℝ) : (S r : ℂ) * exp ((β r : ℂ) * I) =
      ((D r * W r : ℝ) : ℂ) * (I * exp ((α r : ℂ) * I)) := by
    have he := (hAphase r).unique (hAroll r)
    have hden : (‖w r‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hW r).ne'
    change (S r : ℂ) * exp ((θ (φ r) : ℂ) * I) = _
    rw [← hθexp, he, hαdir, ofReal_mul]
    dsimp [W]
    field_simp
  have hzero (r : ℝ) (hz : D r = 0) : 0 < va r := by
    dsimp [va]
    rw [hz, sub_zero]
    exact div_pos (RollingPolar.inv_im_pos (hinside (u r))) hs
  have hδ : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hadvance : ∃ r v : ℝ, r < v ∧ α r < α v :=
    RollingTraceSign.advance_of_bounded_difference hL hδ hθinc
      (fun _ => RollingPolar.traceAngle_bounded)
  have ⟨hvaPos, hpos⟩ := RollingTraceSign.positive_trace_rates hva hDc hD hW
    (fun r => div_pos (hκpos (φ r)) ht) hα hβ hvb htrace hzero hadvance
  let N (r : ℝ) := -(I * T (φ r))
  have hNw (r : ℝ) (hr : D r ≠ 0) : N r = w r / (‖w r‖ : ℂ) := by
    dsimp [N]
    rw [hθexp]
    change -(I * exp ((β r : ℂ) * I)) = _
    rw [(hpos r (lt_of_le_of_ne (hD r) hr.symm)).2, ← mul_assoc, I_mul_I,
      neg_one_mul, neg_neg, hαdir]
  have hNfiber (r v : ℝ) (he : A r = A v) : N r = N v := by
    rw [htarget, htarget] at he
    have hcv := mul_left_cancel₀ (ofReal_ne_zero.mpr ht.ne') (add_left_cancel he)
    rw [show N r = -(I * T (φ r)) from rfl,
      show N v = -(I * T (φ v)) from rfl, hTfiber _ _ hcv]
  have hper (r : ℝ) : z (r + s * L) = z r := by
    have he : u (r + s * L) = u r + L := by dsimp [u]; field_simp; ring
    dsimp [z]
    rw [he, hcper]
  have hout (r : ℝ) : c r = A r + w r := by rw [hwA]; ring
  have hARconst (r v : ℝ) (hrv : r < v) (he : ∀ k ∈ Icc r v, D k = 0) :
      A r = A v ∧ R r = R v := by
    constructor <;> apply RollingTraceSign.eq_endpoints_of_deriv_zero hrv.le
    · intro k hk
      have hh := hAroll k
      simpa only [he k hk, ofReal_zero, zero_mul] using hh
    · intro k hk
      have hh := hRder k
      change HasDerivAt R (-(D k : ℂ) * I * R k) k at hh
      simpa only [he k hk, ofReal_zero, neg_zero, zero_mul] using hh
  have hZray (r v : ℝ) (he : z r / (‖z r‖ : ℂ) = z v / (‖z v‖ : ℂ)) : z r = z v := by
    dsimp [z] at he ⊢
    rw [normalize_scale s _ hs, normalize_scale s _ hs] at he
    rw [RollingPolar.ray_unique_of_support hinside hsupp he]
  have hNc : Continuous N := (continuous_const.mul (hTc.comp hφc)).neg
  have hdense := RollingTraceSign.dense_of_ray_uniqueness hDc (mul_pos hs hL)
    (by nlinarith [mul_lt_mul_of_pos_right hs1 hL]) houtinj hARconst hper hsw hout
    hRunit hwc hwne hNc hNfiber hNw hZray
  have hDpos := RollingTraceSign.positive_speed_of_dense hdense hD hα hβ hvb htrace hvaPos
    (fun r hr => (hpos r hr).2)
  have hnormal (r : ℝ) : exp ((β r : ℂ) * I) = I * exp ((α r : ℂ) * I) :=
    (hpos r (hDpos r)).2
  have horient (r : ℝ) : T (φ r) = I * (Y r / (‖Y r‖ : ℂ)) := by
    rw [hθexp]
    change exp ((β r : ℂ) * I) = _
    rw [hnormal, hαdir]
    exact congrArg (I * ·) (normalize_scale s (Y r) hs)
  have hrate (r : ℝ) : 0 < rate r := by
    have h := (hpos r (hDpos r)).1
    dsimp [S] at h
    by_contra! hn
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos ht.le hn)
  have hagree (r : ℝ) : va r = vb r :=
    RollingTraceSign.angle_rates_eq_of_tangent (hα r) (hβ r)
      (Eventually.of_forall fun u => Or.inl (hnormal u))
  have hconst (r : ℝ) : β r - α r = β 0 - α 0 := by
    have hh (v : ℝ) : HasDerivAt (fun u => β u - α u) 0 v := by
      have hd := (hβ v).sub (hα v)
      rw [← hagree v, sub_self] at hd
      exact hd
    exact is_const_of_deriv_eq_zero (fun _ => (hh _).differentiableAt)
      (fun _ => (hh _).deriv) r 0
  have hang (r : ℝ) : |θ (φ r) - θ r| ≤ |β 0 - α 0| + Real.pi := by
    change |β r - θ r| ≤ _
    calc
      _ = |(β r - α r) + (α r - θ r)| := by
        congr 1
        ring
      _ ≤ |β r - α r| + |α r - θ r| := abs_add_le _ _
      _ ≤ _ := by
        rw [hconst]
        exact add_le_add le_rfl (show |α r - θ r| ≤ Real.pi from RollingPolar.traceAngle_bounded)
  have hθmono : StrictMono θ := strictMono_of_deriv_pos (fun r => by
    rw [(hθ r).deriv]; exact hκpos r)
  exact ⟨hrate, bound_phase_gap hδ hθmono hθinc hang, horient⟩

end RollingRegularity

end

/-! ## Signed-area differential identities -/

section

open MeasureTheory
open scoped Interval

namespace RollingArea

def det (x y : ℂ) : ℝ := x.re*y.im-x.im*y.re

private theorem continuous_det {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => det (u x) (v x)) := by
  unfold det
  fun_prop

private theorem hasDerivAt_det {u v : ℝ → ℂ} {U V : ℂ} {x : ℝ}
    (hu : HasDerivAt u U x) (hv : HasDerivAt v V x) :
    HasDerivAt (fun z => det (u z) (v z)) (det U (v x)+det (u x) V) x := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hu
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hu
  have hve := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hv
  have hvi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hv
  have h := (hre.mul hvi).sub (him.mul hve)
  change HasDerivAt (fun z => det (u z) (v z)) _ x at h
  convert h using 1
  change det U (v x) + det (u x) V =
    U.re*(v x).im+(u x).re*V.im-(U.im*(v x).re+(u x).im*V.re)
  unfold det
  ring

/-- Integrate the signed area integrand after changing a curve by a second curve.
The final term is the boundary contribution from integration by parts. -/
theorem integral_det_sub {c Y T U : ℝ → ℂ}
    (hc : Continuous c) (hY : Continuous Y) (hT : Continuous T) (hU : Continuous U)
    (hdc : ∀ x, HasDerivAt c (T x) x) (hdY : ∀ x, HasDerivAt Y (U x) x)
    (s a b : ℝ) :
    (∫ x in a..b, det (c x-(s : ℂ)*Y x) (T x-(s : ℂ)*U x)) =
      (∫ x in a..b, det (c x) (T x)) - 2*s*(∫ x in a..b, det (Y x) (T x)) +
        s^2*(∫ x in a..b, det (Y x) (U x)) -
        s*(det (c b) (Y b)-det (c a) (Y a)) := by
  let D₁ : ℝ → ℝ := fun x => det (c x) (T x)
  let D₂ : ℝ → ℝ := fun x => (-2*s)*det (Y x) (T x)
  let D₃ : ℝ → ℝ := fun x => s^2*det (Y x) (U x)
  let D₄ : ℝ → ℝ := fun x => det (T x) (Y x)+det (c x) (U x)
  have h₁ : IntervalIntegrable D₁ volume a b := (continuous_det hc hT).intervalIntegrable a b
  have h₂ : IntervalIntegrable D₂ volume a b :=
    (continuous_const.mul (continuous_det hY hT)).intervalIntegrable a b
  have h₃ : IntervalIntegrable D₃ volume a b :=
    (continuous_const.mul (continuous_det hY hU)).intervalIntegrable a b
  have h₄ : IntervalIntegrable D₄ volume a b :=
    ((continuous_det hT hY).add (continuous_det hc hU)).intervalIntegrable a b
  have hcross : (∫ x in a..b, D₄ x) = det (c b) (Y b)-det (c a) (Y a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_det (hdc x) (hdY x)) h₄
  calc
    _ = ∫ x in a..b, ((D₁ + D₂) + D₃) x - s*D₄ x := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [D₁, D₂, D₃, D₄, Pi.add_apply, det, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      ring
    _ = _ := by
      change (∫ x in a..b, (D₁ x + D₂ x + D₃ x) - s*D₄ x) = _
      rw [intervalIntegral.integral_sub ((h₁.add h₂).add h₃) (h₄.const_mul s)]
      rw [intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂]
      simp only [D₁, D₂, D₃, intervalIntegral.integral_const_mul, hcross]
      ring

end RollingArea

end

/-! ## Means of periodic functions -/

section

open Function MeasureTheory Set
open scoped Interval

namespace RollingPeriodicAverage

/-- Subtracting the period average makes the primitive of a continuous
periodic function itself periodic. -/
theorem periodic_primitive_error {f : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hf : Continuous f) (hp : Periodic f L) :
    Periodic (fun R => (∫ x in (0 : ℝ)..R, f x) -
      (∫ x in (0 : ℝ)..L, f x)/L * R) L := by
  intro R
  dsimp only
  rw [hp.intervalIntegral_add_eq_add 0 R (fun a b => hf.intervalIntegrable a b), zero_add]
  field_simp [hL.ne']
  ring

/-- The integral over a long interval differs from the mean times its
length by a uniformly bounded term. -/
theorem bounded_primitive_error {f : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hf : Continuous f) (hp : Periodic f L) :
    ∃ C : ℝ, ∀ R : ℝ,
      |(∫ x in (0 : ℝ)..R, f x) - (∫ x in (0 : ℝ)..L, f x)/L * R| ≤ C := by
  let g : ℝ → ℝ := fun R => (∫ x in (0 : ℝ)..R, f x) -
    (∫ x in (0 : ℝ)..L, f x)/L * R
  have hper : Periodic g L := periodic_primitive_error hL hf hp
  have hcont : Continuous g :=
    (intervalIntegral.differentiable_integral_of_continuous hf).continuous.sub
      (continuous_const.mul continuous_id)
  obtain ⟨C, hC⟩ := (hper.compact_of_continuous hL.ne' hcont).bddAbove_image
    continuous_abs.continuousOn
  exact ⟨C, fun R => hC (mem_image_of_mem _ (mem_range_self R))⟩

end RollingPeriodicAverage

end

/-! ## The signed-area isoperimetric bound -/

section

open MeasureTheory Set
open scoped Interval

namespace SmoothCurveIsoperimetric

private theorem memLp_Ioc {L : ℝ} {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc 0 L)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := L)).bddAbove_image
    hf.norm.continuousOn
  apply MemLp.of_bound (hf.aestronglyMeasurable) C
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  exact hC (mem_image_of_mem _ (Ioc_subset_Icc_self hx))

/-- The sharp Poincaré inequality on an interval with identified endpoints. -/
theorem wirtinger {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℂ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hfc : Continuous f) (hgc : Continuous f')
    (hends : f L = f 0) (hmean : (∫ x in (0 : ℝ)..L, f x) = 0) :
    (∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2) ≤
      (L/(2*Real.pi))^2 * (∫ x in (0 : ℝ)..L, ‖f' x‖ ^ 2) := by
  have hpoint (n : ℤ) : ‖fourierCoeffOn hL f n‖^2 ≤
      (L/(2*Real.pi))^2 * ‖fourierCoeffOn hL f' n‖^2 := by
    by_cases hn : n = 0
    · subst n
      simp [fourierCoeffOn_eq_integral, hmean]
      positivity
    · have h := congrArg norm
        (fourierCoeffOn_of_hasDerivAt hL hn (fun x _ => hderiv x)
          (hgc.intervalIntegrable 0 L))
      rw [hends, sub_self, mul_zero, zero_sub] at h
      simp only [norm_mul, norm_div, norm_one, norm_neg, Complex.norm_two, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast,
        Complex.ofReal_zero, sub_zero, abs_of_pos hL] at h
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hπ : 0 < 2*Real.pi := by positivity
      have hh : 1/(2*Real.pi*|(n : ℝ)|) ≤ 1/(2*Real.pi) :=
        div_le_div_of_nonneg_left (by norm_num) hπ
          (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left hn1 hπ.le))
      have hnrm : 0 ≤ ‖fourierCoeffOn hL f' n‖ := norm_nonneg _
      have hb : ‖fourierCoeffOn hL f n‖ ≤
          (L/(2*Real.pi)) * ‖fourierCoeffOn hL f' n‖ := by
        rw [h]
        calc
          _ ≤ (1/(2*Real.pi))*(L*‖fourierCoeffOn hL f' n‖) :=
            mul_le_mul_of_nonneg_right hh (mul_nonneg hL.le hnrm)
          _ = _ := by ring
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hb _
  have hf := hasSum_sq_fourierCoeffOn hL (memLp_Ioc hfc)
  have hg := hasSum_sq_fourierCoeffOn hL (memLp_Ioc hgc)
  have hs := Summable.tsum_le_tsum hpoint hf.summable
    (hg.summable.mul_left ((L/(2*Real.pi))^2))
  rw [tsum_mul_left, hf.tsum_eq, hg.tsum_eq] at hs
  simp only [smul_eq_mul, sub_zero] at hs
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hL)
  simpa only [mul_left_comm] using hs

/-- The isoperimetric bound for the signed area of a closed unit-speed curve. -/
theorem signed_area_bound {L : ℝ} (hL : 0 < L) {c T : ℝ → ℂ}
    (hc : Continuous c) (hT : Continuous T) (hderiv : ∀ x, HasDerivAt c (T x) x)
    (hends : c L = c 0) (hunit : ∀ x, ‖T x‖ = 1) :
    2*Real.pi*(∫ x in (0 : ℝ)..L, ((starRingEnd ℂ (c x))*T x).im) ≤ L^2 := by
  let μ : ℂ := L⁻¹ • (∫ x in (0 : ℝ)..L, c x)
  let f : ℝ → ℂ := fun x => c x - μ
  let k : ℝ := L/(2*Real.pi)
  have hk : 0 < k := by dsimp [k]; positivity
  have hf : Continuous f := hc.sub continuous_const
  have hf' (x : ℝ) : HasDerivAt f (T x) x := (hderiv x).sub_const μ
  have hfend : f L = f 0 := by simp only [f, hends]
  have hmean : (∫ x in (0 : ℝ)..L, f x) = 0 := by
    change (∫ x in (0 : ℝ)..L, c x - μ) = 0
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 L)
      (continuous_const.intervalIntegrable 0 L), intervalIntegral.integral_const]
    simp only [sub_zero, μ, smul_smul, mul_inv_cancel₀ hL.ne', one_smul, sub_self]
  have hnorm : (∫ x in (0 : ℝ)..L, ‖f x‖^2) ≤ k^2*L := by
    have h := wirtinger hL hf' hf hT hfend hmean
    simpa [hunit, k] using h
  have ha : (∫ x in (0 : ℝ)..L, ((starRingEnd ℂ (f x))*T x).im) ≤ k*L := by
    let d : ℝ → ℝ := fun x => ((starRingEnd ℂ (f x))*T x).im
    have hd : Continuous d := by fun_prop
    have hpoint (x : ℝ) : 2*d x ≤ k⁻¹ * ‖f x‖^2 + k := by
      have hdet : d x ≤ ‖f x‖ := by
        refine (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans_eq ?_)
        rw [norm_mul, Complex.norm_conj, hunit, mul_one]
      have hv : 0 ≤ k⁻¹ * (‖f x‖-k)^2 := by positivity
      have heq : k⁻¹ * (‖f x‖-k)^2 = k⁻¹ * ‖f x‖^2 - 2*‖f x‖ + k := by
        field_simp [hk.ne']
        ring
      rw [heq] at hv
      linarith only [hdet, hv]
    have hleft : IntervalIntegrable (fun x => 2*d x) volume 0 L :=
      (continuous_const.mul hd).intervalIntegrable 0 L
    have hsq : IntervalIntegrable (fun x => k⁻¹*‖f x‖^2) volume 0 L :=
      (continuous_const.mul (hf.norm.pow 2)).intervalIntegrable 0 L
    have hcst : IntervalIntegrable (fun _ : ℝ => k) volume 0 L :=
      continuous_const.intervalIntegrable 0 L
    have hright : IntervalIntegrable (fun x => k⁻¹*‖f x‖^2+k) volume 0 L :=
      hsq.add hcst
    have h := intervalIntegral.integral_mono_on hL.le hleft hright (fun x _ => hpoint x)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      hsq hcst, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul] at h
    simp only [sub_zero, smul_eq_mul] at h
    have hb := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hk.le)
    have heq : k⁻¹*(k^2*L) = k*L := by field_simp [hk.ne']
    rw [heq] at hb
    change (∫ x in (0 : ℝ)..L, d x) ≤ k*L
    linarith only [h, hb]
  have hTzero : (∫ x in (0 : ℝ)..L, T x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (hT.intervalIntegrable 0 L), hends, sub_self]
  have htranslation : (∫ x in (0 : ℝ)..L, ((starRingEnd ℂ μ)*T x).im) = 0 := by
    change (∫ x in (0 : ℝ)..L, Complex.imCLM ((starRingEnd ℂ μ)*T x)) = 0
    have hi : IntervalIntegrable (fun x => (starRingEnd ℂ μ)*T x) volume 0 L :=
      (continuous_const.mul hT).intervalIntegrable 0 L
    rw [Complex.imCLM.intervalIntegral_comp_comm hi]
    simp [intervalIntegral.integral_const_mul, hTzero]
  have heq :
      (∫ x in (0 : ℝ)..L, ((starRingEnd ℂ (f x))*T x).im) =
      (∫ x in (0 : ℝ)..L, ((starRingEnd ℂ (c x))*T x).im) := by
    simp only [f, map_sub, sub_mul, Complex.sub_im]
    have h₁ : Continuous (fun x => ((starRingEnd ℂ (c x))*T x).im) := by fun_prop
    have h₂ : Continuous (fun x => ((starRingEnd ℂ μ)*T x).im) := by fun_prop
    rw [intervalIntegral.integral_sub (h₁.intervalIntegrable 0 L) (h₂.intervalIntegrable 0 L),
      htranslation, sub_zero]
  rw [heq] at ha
  have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*Real.pi by positivity)
  have hkarg : 2*Real.pi*(k*L) = L^2 := by
    dsimp only [k]
    field_simp [Real.pi_ne_zero]
  exact hb.trans_eq hkarg

end SmoothCurveIsoperimetric

end

/-! ## The variance bound and scale equality -/

section

namespace Mo264144Closing

theorem eq_of_moment_bound
    {L A s t : ℝ} (hA : 0 < A) (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (hst : 1 - s ≤ t)
    (hiso : 4 * Real.pi * A ≤ L ^ 2)
    (hineq : t ^ 2 * (A + s * L ^ 2 / (4 * Real.pi * (1 - s))) ≤ (1 - s) * A) :
    t = 1 - s ∧ L ^ 2 = 4 * Real.pi * A := by
  have hp : 0 < 4 * Real.pi := by positivity
  have hu : 0 < 1 - s := sub_pos.mpr hs'
  have hC : A ≤ L ^ 2 / (4 * Real.pi) :=
    (le_div_iff₀ hp).2 (by simpa only [mul_comm A (4 * Real.pi)] using hiso)
  have hsplit :
      (A + s * L ^ 2 / (4 * Real.pi * (1 - s))) * (1 - s) =
        (1 - s) * A + s * (L ^ 2 / (4 * Real.pi)) := by
    field_simp [Real.pi_ne_zero, ne_of_gt hu]
  have hscaled :
      t ^ 2 * ((1 - s) * A + s * (L ^ 2 / (4 * Real.pi))) ≤ (1 - s) ^ 2 * A := by
    calc
      t ^ 2 * ((1 - s) * A + s * (L ^ 2 / (4 * Real.pi))) =
          (t ^ 2 * (A + s * L ^ 2 / (4 * Real.pi * (1 - s)))) * (1 - s) := by
            rw [← hsplit, mul_assoc (t ^ 2)]
      _ ≤ ((1 - s) * A) * (1 - s) := mul_le_mul_of_nonneg_right hineq hu.le
      _ = (1 - s) ^ 2 * A := by ring
  have hminor : A ≤ (1 - s) * A + s * (L ^ 2 / (4 * Real.pi)) := by
    calc
      A = (1 - s) * A + s * A := by ring
      _ ≤ (1 - s) * A + s * (L ^ 2 / (4 * Real.pi)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hC hs.le) _
  have ht2 : t ^ 2 ≤ (1 - s) ^ 2 :=
    (mul_le_mul_iff_of_pos_right hA).mp
      ((mul_le_mul_of_nonneg_left hminor (sq_nonneg t)).trans hscaled)
  have heq : t = 1 - s := le_antisymm ((sq_le_sq₀ ht.le hu.le).mp ht2) hst
  have hmajor : (1 - s) * A + s * (L ^ 2 / (4 * Real.pi)) ≤ A :=
    (mul_le_mul_iff_of_pos_left (by positivity : 0 < (1 - s) ^ 2)).mp
      (by simpa only [heq] using hscaled)
  have hC' : L ^ 2 / (4 * Real.pi) ≤ A := by
    apply (mul_le_mul_iff_of_pos_left hs).mp
    calc
      s * (L ^ 2 / (4 * Real.pi)) ≤ A - (1 - s) * A := by linarith only [hmajor]
      _ = s * A := by ring
  exact ⟨heq, le_antisymm
    (by simpa only [mul_comm A (4 * Real.pi)] using (div_le_iff₀ hp).mp hC') hiso⟩

theorem moment_bound_of_variance
    {L A s t w M1 M2 : ℝ} (hL : 0 < L) (hs : 0 < s) (hs' : s < 1)
    (hw : w = (2 * Real.pi / L) * (1 / s - 1))
    (hM1 : M1 = t) (hvariance : M1 ^ 2 / w ≤ M2)
    (hmoment : t ^ 2 * A / L = (1 - s) * A / L - M2 / 2) :
    t ^ 2 * (A + s * L ^ 2 / (4 * Real.pi * (1 - s))) ≤ (1 - s) * A := by
  have hu : 0 < 1 - s := sub_pos.mpr hs'
  have hw' : w = 2 * Real.pi * (1 - s) / (L * s) := by
    rw [hw]
    field_simp [ne_of_gt hL, ne_of_gt hs]
  have hcoef : (L / 2) * (t ^ 2 / w) =
      t ^ 2 * (s * L ^ 2 / (4 * Real.pi * (1 - s))) := by
    rw [hw']
    field_simp [Real.pi_ne_zero, ne_of_gt hL, ne_of_gt hs, ne_of_gt hu]
    ring
  have hmul := mul_le_mul_of_nonneg_left (hM1 ▸ hvariance) (show 0 ≤ L / 2 by positivity)
  have hidentity : t ^ 2 * A + (L / 2) * M2 = (1 - s) * A := by
    have hm := congrArg (fun x : ℝ => x * L) hmoment
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hL),
      div_mul_cancel₀ _ (ne_of_gt hL)] at hm
    nlinarith only [hm]
  calc
    t ^ 2 * (A + s * L ^ 2 / (4 * Real.pi * (1 - s))) =
        t ^ 2 * A + (L / 2) * (t ^ 2 / w) := by rw [hcoef]; ring
    _ ≤ t ^ 2 * A + (L / 2) * M2 := add_le_add_right hmul _
    _ = (1 - s) * A := hidentity

theorem moment_bound_of_scaled_variance
    {L A s t w M2 : ℝ} (hL : 0 < L) (hs : 0 < s) (hs' : s < 1)
    (hw : w = 2 * Real.pi * (1 - s) / L)
    (hvariance : t ^ 2 / w ≤ M2)
    (hmoment : t ^ 2 * A / L = (1 - s) * A / L - s * M2 / 2) :
    t ^ 2 * (A + s * L ^ 2 / (4 * Real.pi * (1 - s))) ≤ (1 - s) * A := by
  apply moment_bound_of_variance (w := w / s) (M1 := t) (M2 := s * M2) hL hs hs'
  · rw [hw]
    field_simp [ne_of_gt hL, ne_of_gt hs]
  · rfl
  · rw [div_div_eq_mul_div, mul_comm (t ^ 2) s, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hvariance hs.le
  · exact hmoment

theorem variance_of_quadratic
    {w M1 M2 : ℝ} (hw : 0 < w)
    (h : ∀ x : ℝ, 0 ≤ w * x ^ 2 - 2 * M1 * x + M2) :
    M1 ^ 2 / w ≤ M2 := by
  have hval :
      w * (M1 / w) ^ 2 - 2 * M1 * (M1 / w) + M2 = M2 - M1 ^ 2 / w := by
    field_simp [ne_of_gt hw]
    ring
  have htest := h (M1 / w)
  rw [hval] at htest
  exact sub_nonneg.mp htest

end Mo264144Closing

end

/-! ## Affine and reparametrized means -/

section

open Function MeasureTheory Set
open scoped Interval

namespace RollingMeans

noncomputable abbrev primitive (f : ℝ → ℝ) (R : ℝ) : ℝ := ∫ x in (0 : ℝ)..R, f x

/-- The primitive is linear with a bounded error on the whole real line. -/
def LinearGrowth (F : ℝ → ℝ) (m : ℝ) : Prop :=
  ∃ C : ℝ, ∀ R : ℝ, |F R - m * R| ≤ C

abbrev Mean (f : ℝ → ℝ) (m : ℝ) : Prop := LinearGrowth (primitive f) m

namespace LinearGrowth

theorem congr {F G : ℝ → ℝ} {m : ℝ} (hF : LinearGrowth F m)
    (h : ∀ R, F R = G R) : LinearGrowth G m :=
  (funext h) ▸ hF

theorem bounded {F : ℝ → ℝ} (h : ∃ C : ℝ, ∀ R : ℝ, |F R| ≤ C) :
    LinearGrowth F 0 := by
  simpa [LinearGrowth] using h

theorem add {F G : ℝ → ℝ} {m n : ℝ} (hF : LinearGrowth F m)
    (hG : LinearGrowth G n) : LinearGrowth (fun R => F R + G R) (m + n) := by
  obtain ⟨C, hC⟩ := hF
  obtain ⟨D, hD⟩ := hG
  refine ⟨C + D, fun R => ?_⟩
  calc
    |F R + G R - (m + n) * R| = |(F R - m * R) + (G R - n * R)| := by
      congr 1
      ring
    _ ≤ |F R - m * R| + |G R - n * R| := abs_add_le _ _
    _ ≤ C + D := add_le_add (hC R) (hD R)

theorem const_mul {F : ℝ → ℝ} {m : ℝ} (hF : LinearGrowth F m) (k : ℝ) :
    LinearGrowth (fun R => k * F R) (k * m) := by
  obtain ⟨C, hC⟩ := hF
  refine ⟨|k| * C, fun R => ?_⟩
  calc
    |k * F R - (k * m) * R| = |k * (F R - m * R)| := by
      congr 1
      ring
    _ = |k| * |F R - m * R| := abs_mul _ _
    _ ≤ |k| * C := mul_le_mul_of_nonneg_left (hC R) (abs_nonneg k)

theorem sub {F G : ℝ → ℝ} {m n : ℝ} (hF : LinearGrowth F m)
    (hG : LinearGrowth G n) : LinearGrowth (fun R => F R - G R) (m - n) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hF.add (hG.const_mul (-1))

theorem le {F G : ℝ → ℝ} {m n : ℝ} (hF : LinearGrowth F m)
    (hG : LinearGrowth G n) (hle : ∀ R, 0 ≤ R → F R ≤ G R) : m ≤ n := by
  obtain ⟨C, hC⟩ := hF
  obtain ⟨D, hD⟩ := hG
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  by_contra! h
  let R : ℝ := (C + D + 1) / (m - n)
  have hR : 0 ≤ R := div_nonneg (by linarith only [hC₀, hD₀]) (sub_pos.mpr h).le
  have hmul : (m - n) * R = C + D + 1 := by
    rw [mul_comm, div_mul_cancel₀ _ (sub_pos.mpr h).ne']
  have hlo := (abs_le.mp (hC R)).1
  have hhi := (abs_le.mp (hD R)).2
  have hh := hle R hR
  linarith only [hlo, hhi, hh, hmul]

end LinearGrowth

namespace Mean

theorem periodic {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hf : Continuous f)
    (hp : Periodic f L) : Mean f (primitive f L / L) :=
  RollingPeriodicAverage.bounded_primitive_error hL hf hp

theorem add {f g : ℝ → ℝ} {m n : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hF : Mean f m) (hG : Mean g n) : Mean (fun r => f r + g r) (m + n) :=
  (LinearGrowth.add hF hG).congr fun R =>
    (intervalIntegral.integral_add (hf.intervalIntegrable 0 R) (hg.intervalIntegrable 0 R)).symm

theorem sub {f g : ℝ → ℝ} {m n : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hF : Mean f m) (hG : Mean g n) : Mean (fun r => f r - g r) (m - n) :=
  (LinearGrowth.sub hF hG).congr fun R =>
    (intervalIntegral.integral_sub (hf.intervalIntegrable 0 R) (hg.intervalIntegrable 0 R)).symm

theorem const_mul {f : ℝ → ℝ} {m : ℝ} (hF : Mean f m) (k : ℝ) :
    Mean (fun r => k * f r) (k * m) :=
  (LinearGrowth.const_mul hF k).congr fun _ => by simp only [primitive, intervalIntegral.integral_const_mul]

theorem le {f g : ℝ → ℝ} {m n : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hF : Mean f m) (hG : Mean g n) (h : ∀ x, f x ≤ g x) : m ≤ n :=
  LinearGrowth.le hF hG fun R hR =>
    intervalIntegral.integral_mono_on hR (hf.intervalIntegrable 0 R)
      (hg.intervalIntegrable 0 R) (fun x _ => h x)

theorem nonneg {f : ℝ → ℝ} {m : ℝ} (hF : Mean f m)
    (h : ∀ r, 0 ≤ f r) : 0 ≤ m := by
  have hz : LinearGrowth (fun _ : ℝ => (0 : ℝ)) 0 :=
    LinearGrowth.bounded ⟨0, by simp⟩
  exact LinearGrowth.le hz hF fun R hR => intervalIntegral.integral_nonneg_of_forall hR h

/-- Substitution by a phase close to a linear function changes the mean by its slope. -/
theorem reparam {f φ φ' : ℝ → ℝ} {m v : ℝ}
    (hf : Continuous f) (hF : Mean f m)
    (hφ : ∀ r, HasDerivAt φ (φ' r) r) (hφ' : Continuous φ')
    (hclose : ∃ K : ℝ, ∀ R : ℝ, |φ R - v * R| ≤ K) :
    Mean (fun r => f (φ r) * φ' r) (m * v) := by
  obtain ⟨C, hC⟩ := hF
  obtain ⟨K, hK⟩ := hclose
  refine ⟨C + |m| * K + |primitive f (φ 0)|, fun R => ?_⟩
  have hsubst : primitive (fun r => f (φ r) * φ' r) R =
      primitive f (φ R) - primitive f (φ 0) := by
    change (∫ x in (0 : ℝ)..R, (f ∘ φ) x * φ' x) =
      (∫ x in (0 : ℝ)..φ R, f x) - (∫ x in (0 : ℝ)..φ 0, f x)
    rw [intervalIntegral.integral_comp_mul_deriv (fun x _ => hφ x) hφ'.continuousOn hf]
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (φ 0)) (hf.intervalIntegrable (φ 0) (φ R)))
  rw [hsubst]
  calc
    _ = |((primitive f (φ R) - m * φ R) + m * (φ R - v * R)) -
        primitive f (φ 0)| := by
      congr 1
      ring
    _ ≤ |(primitive f (φ R) - m * φ R) + m * (φ R - v * R)| +
        |primitive f (φ 0)| := abs_sub _ _
    _ ≤ (|primitive f (φ R) - m * φ R| + |m * (φ R - v * R)|) +
        |primitive f (φ 0)| :=
      add_le_add_left (abs_add_le _ _) _
    _ ≤ C + |m| * K + |primitive f (φ 0)| := by
      rw [abs_mul]
      exact add_le_add_left (add_le_add (hC (φ R))
        (mul_le_mul_of_nonneg_left (hK R) (abs_nonneg m))) _

/-- Affine changes of phase preserve the mean for every nonzero slope. -/
theorem affine {f : ℝ → ℝ} {m v : ℝ} (hf : Continuous f) (hF : Mean f m)
    (hv : v ≠ 0) (b : ℝ) : Mean (fun r => f (b + v * r)) m := by
  have h := reparam (φ := fun r : ℝ => b + v * r) (φ' := fun _ => v) hf hF
    (fun r => by simpa only [id_eq, mul_one] using ((hasDerivAt_id r).const_mul v).const_add b) continuous_const
    ⟨|b|, by intro R; rw [add_sub_cancel_right]⟩
  have h' := h.const_mul v⁻¹
  convert h' using 1
  · funext r
    field_simp [hv]
  · field_simp [hv]

end Mean

/-- Averaging the positivity of a weighted square yields the moment bound. -/
theorem variance_of_means {w ρ : ℝ → ℝ} {W M1 M2 : ℝ}
    (hw : Continuous w) (hρ : Continuous ρ) (hw₀ : ∀ r, 0 ≤ w r)
    (hW₀ : 0 < W) (hW : Mean w W)
    (hM1 : Mean (fun r => w r * ρ r) M1)
    (hM2 : Mean (fun r => w r * (ρ r)^2) M2) :
    M1 ^ 2 / W ≤ M2 := by
  apply Mo264144Closing.variance_of_quadratic hW₀
  intro x
  have hc₁ : Continuous (fun r => x^2 * w r) := continuous_const.mul hw
  have hc₂ : Continuous (fun r => 2*x * (w r * ρ r)) :=
    continuous_const.mul (hw.mul hρ)
  have hc₃ : Continuous (fun r => w r * (ρ r)^2) := hw.mul (hρ.pow 2)
  have hq := Mean.add (hc₁.sub hc₂) hc₃
    (Mean.sub hc₁ hc₂ (hW.const_mul (x^2)) (hM1.const_mul (2*x))) hM2
  have hp := Mean.nonneg hq (fun r => by
    have hfact : x^2 * w r - 2*x * (w r * ρ r) + w r * (ρ r)^2 =
        w r * (x - ρ r)^2 := by ring
    change 0 ≤ x^2 * w r - 2*x * (w r * ρ r) + w r * (ρ r)^2
    rw [hfact]
    exact mul_nonneg (hw₀ r) (sq_nonneg _))
  linarith only [hp]

end RollingMeans

end

/-! ## Positivity of signed area -/

section

open Function MeasureTheory Set Complex
open scoped Interval ComplexConjugate

namespace RollingAreaPos

open RollingArea (det)
open RollingMeans (primitive)

/-- Translation by a fixed point does not change the area integral of a closed curve. -/
theorem primitive_det_sub_const {c T : ℝ → ℂ} {q : ℂ} {L : ℝ}
    (hc : Continuous c) (hT : Continuous T) (hdc : ∀ r, HasDerivAt c (T r) r)
    (hclose : c L = c 0) :
    primitive (fun r => det (c r-q) (T r)) L = primitive (fun r => det (c r) (T r)) L := by
  have hT₀ : (∫ x in (0 : ℝ)..L, T x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hdc r)
      (hT.intervalIntegrable 0 L), hclose, sub_self]
  have hq : primitive (fun r => det q (T r)) L = 0 := by
    have hrep (z : ℂ) : det q z = imCLM (conj q*z) := by
      simp only [det, imCLM_apply, mul_im, conj_re, conj_im]
      ring
    simp_rw [primitive, hrep]
    have hi : IntervalIntegrable (fun r => conj q*T r) volume 0 L :=
      (continuous_const.mul hT).intervalIntegrable 0 L
    rw [Complex.imCLM.intervalIntegral_comp_comm hi,
      intervalIntegral.integral_const_mul, hT₀, mul_zero, map_zero]
  have hcT : Continuous (fun r => det (c r) (T r)) := by unfold det; fun_prop
  have hqT : Continuous (fun r => det q (T r)) := by unfold det; fun_prop
  have hdet (r : ℝ) : det (c r-q) (T r) = det (c r) (T r) - det q (T r) := by
    simp only [det, sub_re, sub_im]
    ring
  simp_rw [primitive, hdet]
  rw [intervalIntegral.integral_sub (hcT.intervalIntegrable 0 L) (hqT.intervalIntegrable 0 L)]
  simp only [primitive] at hq
  rw [hq, sub_zero]

/-- A periodic curve with strictly positive support about an interior point
has strictly positive signed area. -/
theorem signed_area_pos {c T : ℝ → ℂ} {q : ℂ} {L : ℝ}
    (hL : 0 < L) (hc : Continuous c) (hT : Continuous T)
    (hdc : ∀ r, HasDerivAt c (T r) r) (hper : Periodic c L)
    (hdet : ∀ r, 0 < det (c r-q) (T r)) :
    0 < primitive (fun r => det (c r) (T r)) L / 2 := by
  have hqc : Continuous (fun r => det (c r-q) (T r)) := by unfold det; fun_prop
  have hclose : c L = c 0 := by simpa only [zero_add] using hper 0
  have hp := intervalIntegral.intervalIntegral_pos_of_pos (hqc.intervalIntegrable 0 L) hdet hL
  change 0 < primitive (fun r => det (c r-q) (T r)) L at hp
  rw [primitive_det_sub_const hc hT hdc hclose] at hp
  exact half_pos hp

end RollingAreaPos

end

/-! ## Length and signed-area means of the trace -/

section

open Function MeasureTheory Set
open scoped Interval

namespace RollingAnalyticAssembly

open RollingMeans
open RollingArea (det)

private theorem continuous_det {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun r => det (f r) (g r)) := by
  unfold det
  fun_prop

private theorem intervalIntegral_det_const_left {T : ℝ → ℂ} (hT : Continuous T)
    {a : ℂ} {L : ℝ} (hzero : (∫ r in (0 : ℝ)..L, T r) = 0) :
    primitive (fun r => det a (T r)) L = 0 := by
  change (∫ r in (0 : ℝ)..L, a.re * (T r).im - a.im * (T r).re) = 0
  have h₁ : Continuous (fun r => a.re * (T r).im) := by fun_prop
  have h₂ : Continuous (fun r => a.im * (T r).re) := by fun_prop
  have him : (∫ r in (0 : ℝ)..L, (T r).im) = 0 := by
    change (∫ r in (0 : ℝ)..L, Complex.imCLM (T r)) = 0
    rw [Complex.imCLM.intervalIntegral_comp_comm (hT.intervalIntegrable 0 L), hzero,
      map_zero]
  have hre : (∫ r in (0 : ℝ)..L, (T r).re) = 0 := by
    change (∫ r in (0 : ℝ)..L, Complex.reCLM (T r)) = 0
    rw [Complex.reCLM.intervalIntegral_comp_comm (hT.intervalIntegrable 0 L), hzero,
      map_zero]
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable 0 L)
    (h₂.intervalIntegrable 0 L), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, him, hre]
  ring

/-- A periodic closed curve has zero mean tangent and its support integrates to
twice the signed area, regardless of the selected origin. -/
theorem period_means {L A : ℝ} (hL : 0 < L) {c T : ℝ → ℂ}
    (hc : Continuous c) (hT : Continuous T) (hdc : ∀ r, HasDerivAt c (T r) r)
    (hpc : Periodic c L) (hpT : Periodic T L)
    (harea : primitive (fun r => det (c r) (T r)) L = 2 * A) :
    Mean (fun r => det (c r) (T r)) (2 * A / L) ∧
    (∀ a : ℂ, Mean (fun r => det a (T r)) 0) ∧
    ∀ q : ℂ, Mean (fun r => det (c r - q) (T r)) (2 * A / L) := by
  have hclose : c L = c 0 := by simpa only [zero_add] using hpc 0
  have hzero : (∫ r in (0 : ℝ)..L, T r) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hdc x) (hT.intervalIntegrable 0 L), hclose, sub_self]
  have hmain := Mean.periodic hL (continuous_det hc hT) (show
    Periodic (fun r => det (c r) (T r)) L from fun r => by simp only [hpc r, hpT r])
  rw [harea] at hmain
  have htrans (a : ℂ) : Mean (fun r => det a (T r)) 0 := by
    have hm := Mean.periodic hL (continuous_det continuous_const hT) (show
      Periodic (fun r => det a (T r)) L from fun r => by simp only [hpT r])
    rw [intervalIntegral_det_const_left hT hzero, zero_div] at hm
    exact hm
  refine ⟨hmain, htrans, fun q => ?_⟩
  have hsub := Mean.sub (continuous_det hc hT) (continuous_det continuous_const hT)
    hmain (htrans q)
  rw [sub_zero] at hsub
  apply LinearGrowth.congr hsub
  intro R
  apply intervalIntegral.integral_congr
  intro x _
  simp only [det, Complex.sub_re, Complex.sub_im]
  ring

/-- Comparing the outer and inner supporting lines and then taking their means
gives the lower bound on the scale of the marker trace. -/
theorem lower_scale_of_support {L A s t : ℝ} (hL : 0 < L) (hA : 0 < A)
    {g p h : ℝ → ℝ} (hg : Continuous g) (hp : Continuous p) (hh : Continuous h)
    (hgM : Mean g 0) (hpM : Mean p (2*A/L)) (hhM : Mean h (2*A/L))
    (hineq : ∀ r, (1-t)*p r ≤ g r + s*h r) :
    1 - s ≤ t := by
  have hM : 0 < 2 * A / L := by positivity
  have h := Mean.le (continuous_const.mul hp) (hg.add (continuous_const.mul hh))
    (hpM.const_mul (1-t)) (Mean.add hg (continuous_const.mul hh) hgM (hhM.const_mul s))
    hineq
  rw [zero_add] at h
  have h' := le_of_mul_le_mul_right h hM
  linarith only [h']

/-- A phase whose difference from the identity is bounded traverses the target
at the expected mean speed and signed area rate. -/
theorem trace_means_of_phase {L A t : ℝ} (hL : 0 < L) (ht : 0 < t)
    {c T : ℝ → ℂ} (hc : Continuous c) (hT : Continuous T)
    (hdc : ∀ r, HasDerivAt c (T r) r)
    (hpc : Periodic c L) (hpT : Periodic T L) (hunit : ∀ r, ‖T r‖ = 1)
    (harea : primitive (fun r => det (c r) (T r)) L = 2*A)
    (a : ℂ) {φ rate : ℝ → ℝ} (hφ : ∀ r, HasDerivAt φ (rate r) r)
    (hrate : Continuous rate) (hrate₀ : ∀ r, 0 ≤ rate r)
    (hb : ∃ K : ℝ, ∀ R : ℝ, |φ R - R| ≤ K) :
    Mean (fun r => ‖(t * rate r) • T (φ r)‖) t ∧
    Mean (fun r => det (a + t • c (φ r)) ((t * rate r) • T (φ r)))
      (t^2 * (2*A/L)) := by
  obtain ⟨hcM, haM, _⟩ := period_means hL hc hT hdc hpc hpT harea
  have hclose : ∃ K : ℝ, ∀ R : ℝ, |φ R - 1 * R| ≤ K := by simpa only [one_mul] using hb
  have hone : Mean (fun _ : ℝ => (1 : ℝ)) 1 := by
    refine ⟨0, ?_⟩
    intro R
    simp [primitive, intervalIntegral.integral_const]
  have hr : Mean rate 1 := by
    simpa only [one_mul] using Mean.reparam continuous_const hone hφ hrate hclose
  have hlen : Mean (fun r => t * rate r) t := by
    simpa only [mul_one] using hr.const_mul t
  refine ⟨LinearGrowth.congr hlen fun R => ?_, ?_⟩
  · apply intervalIntegral.integral_congr
    intro x _
    change t * rate x = ‖(t * rate x) • T (φ x)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.le (hrate₀ x)), hunit (φ x),
      mul_one]
  let f : ℝ → ℝ := fun x => t * det a (T x) + t^2 * det (c x) (T x)
  have hleft : Continuous (fun x => t * det a (T x)) :=
    continuous_const.mul (continuous_det continuous_const hT)
  have hright : Continuous (fun x => t^2 * det (c x) (T x)) :=
    continuous_const.mul (continuous_det hc hT)
  have hf : Continuous f := hleft.add hright
  have hfM : Mean f (t^2 * (2*A/L)) := by
    simpa only [mul_zero, zero_add] using
      Mean.add hleft hright ((haM a).const_mul t) (hcM.const_mul (t^2))
  have hsub : Mean (fun r => f (φ r) * rate r) (t^2 * (2*A/L)) := by
    simpa only [mul_one] using Mean.reparam hf hfM hφ hrate hclose
  apply LinearGrowth.congr hsub
  intro R
  apply intervalIntegral.integral_congr
  intro x _
  simp only [f, det, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul]
  ring

/-- Integration by parts produces the second radial moment. The endpoint
contribution need only be bounded. -/
theorem second_moment_of_area {L A s t : ℝ} (hs : 0 < s)
    {c Y T U : ℝ → ℂ} (hc : Continuous c) (hY : Continuous Y)
    (hT : Continuous T) (hU : Continuous U)
    (hdc : ∀ r, HasDerivAt c (T r) r) (hdY : ∀ r, HasDerivAt Y (U r) r)
    {m₂ : ℝ → ℝ} (hm₂ : Continuous m₂)
    (hcM : Mean (fun r => det (c r) (T r)) (2*A/L))
    (hYM : Mean (fun r => det (Y r) (T r)) (2*A/L))
    (htrace : Mean (fun r => det (c r-(s : ℂ)*Y r) (T r-(s : ℂ)*U r))
      (t^2*(2*A/L)))
    (hinner : ∀ r, det (Y r) (U r) = det (Y r) (T r)/s - m₂ r/s)
    (hb : ∃ C : ℝ, ∀ r, |det (c r) (Y r)| ≤ C) :
    Mean m₂ (2*A*((1-s)-t^2)/(s*L)) := by
  let boundary : ℝ → ℝ := fun R => det (c R) (Y R) - det (c 0) (Y 0)
  have hbM : LinearGrowth boundary 0 := by
    apply LinearGrowth.bounded
    obtain ⟨C, hC⟩ := hb
    refine ⟨C + |det (c 0) (Y 0)|, fun R => ?_⟩
    exact (abs_sub _ _).trans (add_le_add_left (hC R) _)
  have hres := LinearGrowth.const_mul
    (((LinearGrowth.sub hcM (LinearGrowth.const_mul hYM s)).sub htrace).sub
      (LinearGrowth.const_mul hbM s)) s⁻¹
  have hval :
      s⁻¹ * (2*A/L - s*(2*A/L) - t^2*(2*A/L) - s*0) =
        2*A*((1-s)-t^2)/(s*L) := by
    rw [mul_zero, sub_zero]
    ring
  rw [hval] at hres
  apply LinearGrowth.congr hres
  intro R
  have harea := RollingArea.integral_det_sub hc hY hT hU hdc hdY s 0 R
  change primitive (fun r => det (c r-(s : ℂ)*Y r) (T r-(s : ℂ)*U r)) R =
    primitive (fun r => det (c r) (T r)) R -
      2*s*primitive (fun r => det (Y r) (T r)) R +
      s^2*primitive (fun r => det (Y r) (U r)) R - s*boundary R at harea
  have hI :
      primitive (fun r => det (Y r) (U r)) R =
        primitive (fun r => det (Y r) (T r)) R / s - primitive m₂ R / s := by
    unfold primitive
    simp_rw [hinner]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_div,
      intervalIntegral.integral_div]
    · exact ((continuous_det hY hT).div_const _).intervalIntegrable 0 R
    · exact (hm₂.div_const _).intervalIntegrable 0 R
  rw [hI] at harea
  rw [harea]
  field_simp [hs.ne']
  ring

end RollingAnalyticAssembly

end

/-! ## Identifying the trace scale -/

section

open Function MeasureTheory Set
open scoped Interval

namespace RollingDilation

open RollingArea (det)
open RollingMeans RollingAnalyticAssembly

private theorem det_eq_im (x y : ℂ) : det x y = ((starRingEnd ℂ x) * y).im := by
  simp only [det, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem abs_det_le (x y : ℂ) : |det x y| ≤ ‖x‖ * ‖y‖ := by
  rw [det_eq_im]
  exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])

/-- The periodic identities and the trace reparametrization suffice to determine
the dilation and attained isoperimetric ratio. -/
theorem equality_of_rolling_identities
    {L A s t : ℝ} (hL : 0 < L) (hA : 0 < A) (hs : 0 < s) (hs' : s < 1) (ht : 0 < t)
    {c T Y U : ℝ → ℂ} (hc : Continuous c) (hT : Continuous T) (hY : Continuous Y)
    (hU : Continuous U) (hdc : ∀ r, HasDerivAt c (T r) r)
    (hdY : ∀ r, HasDerivAt Y (U r) r)
    (hpc : Periodic c L) (hpT : Periodic T L) (hunit : ∀ r, ‖T r‖ = 1)
    (harea : primitive (fun r => det (c r) (T r)) L = 2*A)
    {κ : ℝ → ℝ} (hκ : Continuous κ) (hpκ : Periodic κ L)
    (hκint : primitive κ L = 2*Real.pi)
    (a q : ℂ) (b : ℝ) {φ rate : ℝ → ℝ} (hφ : ∀ r, HasDerivAt φ (rate r) r)
    (hrate : Continuous rate) (hrate₀ : ∀ r, 0 ≤ rate r)
    (hphase : ∃ K : ℝ, ∀ R : ℝ, |φ R - R| ≤ K)
    (hpos : ∀ r, c r - (s : ℂ)*Y r = a + t • c (φ r))
    (hvel : ∀ r, T r - (s : ℂ)*U r = (t * rate r) • T (φ r))
    (hYnorm : ∀ r, ‖Y r‖ = ‖c (b + s⁻¹*r) - q‖)
    (hcross : ∀ r, det (Y r) (T r) = det (c (b + s⁻¹*r) - q) (T (b + s⁻¹*r)))
    (hsupport : ∀ r, (1-t)*det (c r) (T r) ≤ det a (T r) + s*det (Y r) (T r))
    (hw₀ : ∀ r, 0 ≤ κ (b + s⁻¹*r) - s*κ r)
    (hspeed : ∀ r, ‖T r - (s : ℂ)*U r‖ =
      (κ (b + s⁻¹*r) - s*κ r) * ‖c (b + s⁻¹*r) - q‖)
    (hinner : ∀ r, det (Y r) (U r) =
      det (Y r) (T r)/s - (κ (b + s⁻¹*r) - s*κ r) * ‖c (b + s⁻¹*r) - q‖^2/s) :
    t = 1-s ∧ L^2 = 4*Real.pi*A := by
  let w : ℝ → ℝ := fun r => κ (b + s⁻¹*r) - s*κ r
  let ρ : ℝ → ℝ := fun r => ‖c (b + s⁻¹*r) - q‖
  let W : ℝ := 2*Real.pi*(1-s)/L
  let M₂ : ℝ := 2*A*((1-s)-t^2)/(s*L)
  have hphaseBase : Continuous (fun r : ℝ => b + s⁻¹*r) := by fun_prop
  have hshiftκ : Continuous (fun r => κ (b + s⁻¹*r)) := hκ.comp hphaseBase
  have hw : Continuous w := hshiftκ.sub (continuous_const.mul hκ)
  have hρ : Continuous ρ := ((hc.comp hphaseBase).sub continuous_const).norm
  have hcT : Continuous (fun r => det (c r) (T r)) := by unfold det; fun_prop
  have haT : Continuous (fun r => det a (T r)) := by unfold det; fun_prop
  have hYT : Continuous (fun r => det (Y r) (T r)) := by unfold det; fun_prop
  have hqT : Continuous (fun r => det (c r - q) (T r)) := by unfold det; fun_prop
  obtain ⟨hcM, haM, hqM⟩ := period_means hL hc hT hdc hpc hpT harea
  have hYM : Mean (fun r => det (Y r) (T r)) (2*A/L) := by
    apply LinearGrowth.congr (Mean.affine hqT (hqM q) (inv_ne_zero hs.ne') b)
    intro R
    apply intervalIntegral.integral_congr
    intro r _
    exact (hcross r).symm
  have htlo : 1-s ≤ t :=
    lower_scale_of_support hL hA haT hcT hYT (haM a) hcM hYM hsupport
  have hκM := Mean.periodic hL hκ hpκ
  rw [hκint] at hκM
  have hwM : Mean w W := by
    have h := Mean.sub hshiftκ (continuous_const.mul hκ)
      (Mean.affine hκ hκM (inv_ne_zero hs.ne') b) (hκM.const_mul s)
    have hm : 2 * Real.pi / L - s * (2 * Real.pi / L) = W := by dsimp [W]; ring
    rwa [hm] at h
  have hu : 0 < 1-s := sub_pos.mpr hs'
  have hwpos : 0 < W := by dsimp [W]; positivity
  obtain ⟨hlen, htraceArea⟩ :=
    trace_means_of_phase hL ht hc hT hdc hpc hpT hunit harea a hφ hrate hrate₀ hphase
  have hM1 : Mean (fun r => w r * ρ r) t := by
    apply LinearGrowth.congr hlen
    intro R
    apply intervalIntegral.integral_congr
    intro r _
    change ‖(t * rate r) • T (φ r)‖ = w r * ρ r
    rw [← hvel, hspeed]
  have hta : Mean (fun r => det (c r-(s : ℂ)*Y r) (T r-(s : ℂ)*U r))
      (t^2 * (2*A/L)) := by
    apply LinearGrowth.congr htraceArea
    intro R
    apply intervalIntegral.integral_congr
    intro r _
    change det (a + t • c (φ r)) ((t * rate r) • T (φ r)) =
      det (c r-(s : ℂ)*Y r) (T r-(s : ℂ)*U r)
    rw [hpos, hvel]
  have hb : ∃ C : ℝ, ∀ r, |det (c r) (Y r)| ≤ C := by
    obtain ⟨C, hC⟩ := (hpc.compact_of_continuous hL.ne' hc).bddAbove_image
      continuous_norm.continuousOn
    have hnorm (r : ℝ) : ‖c r‖ ≤ C := hC (mem_image_of_mem _ (mem_range_self r))
    have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hnorm 0)
    refine ⟨C * (C + ‖q‖), fun r => (abs_det_le _ _).trans ?_⟩
    have hy : ‖Y r‖ ≤ C + ‖q‖ := by
      rw [hYnorm]
      exact (norm_sub_le _ _).trans (add_le_add_left (hnorm (b + s⁻¹*r)) _)
    exact mul_le_mul (hnorm r) hy (norm_nonneg _) hC₀
  have hM2 : Mean (fun r => w r * (ρ r)^2) M₂ :=
    second_moment_of_area hs hc hY hT hU hdc hdY (hw.mul (hρ.pow 2)) hcM hYM hta hinner hb
  have hvariance : t^2 / W ≤ M₂ := variance_of_means hw hρ hw₀ hwpos hwM hM1 hM2
  have hmoment : t^2*A/L = (1-s)*A/L - s*M₂/2 := by
    dsimp [M₂]
    field_simp [hL.ne', hs.ne']
    ring
  have hineq : t^2 * (A + s*L^2/(4*Real.pi*(1-s))) ≤ (1-s)*A :=
    Mo264144Closing.moment_bound_of_scaled_variance hL hs hs' (rfl : W = 2*Real.pi*(1-s)/L)
      hvariance hmoment
  have hends : c L = c 0 := by simpa only [zero_add] using hpc 0
  have hiso := SmoothCurveIsoperimetric.signed_area_bound hL hc hT hdc hends hunit
  simp_rw [← det_eq_im] at hiso
  change 2*Real.pi * primitive (fun r => det (c r) (T r)) L ≤ L^2 at hiso
  rw [harea] at hiso
  have hiso' : 4*Real.pi*A ≤ L^2 := by linarith only [hiso]
  exact Mo264144Closing.eq_of_moment_bound hA hs hs' ht htlo hiso' hineq

end RollingDilation

end

/-! ## Periodic recurrence for the support deficit -/

section

open Filter Function MeasureTheory Set
open scoped Interval Topology

namespace RollingZeroDeficit

open RollingMeans

private theorem cluster_periodic_shift {g : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (hg : Continuous g) (hpg : Periodic g P) (x L : ℝ) :
    MapClusterPt (g x) atTop (fun n : ℕ => g (x + (n : ℝ)*L)) := by
  let _ : Fact (0 < P) := ⟨hP⟩
  let G : AddCircle P → ℝ := fun y => hpg.lift ((x : AddCircle P) + y)
  have hLift : Continuous (hpg.lift : AddCircle P → ℝ) :=
    continuous_coinduced_dom.mpr hg
  have hAdd : Continuous (fun y : AddCircle P => (x : AddCircle P) + y) := by fun_prop
  have hGc : Continuous G := hLift.comp hAdd
  have h : MapClusterPt (0 : AddCircle P) atTop (fun n : ℕ => n • (L : AddCircle P)) :=
    mapClusterPt_zero_atTop_nsmul (L : AddCircle P)
  have hh := h.continuousAt_comp hGc.continuousAt
  change MapClusterPt (hpg.lift ((x : AddCircle P) + 0)) atTop
    (fun n : ℕ => hpg.lift ((x : AddCircle P) + n • (L : AddCircle P))) at hh
  simpa only [add_zero, Periodic.lift_coe, ← AddCircle.coe_nsmul, ← AddCircle.coe_add,
    nsmul_eq_mul] using hh

/-- Two continuous periodic contributions with zero combined mean cannot give
a nonzero pointwise nonnegative function. The periods need not be commensurable. -/
theorem zero_of_nonneg_add_periodic
    {f g : ℝ → ℝ} {L P m n : ℝ} (hL : 0 < L) (hP : 0 < P)
    (hf : Continuous f) (hg : Continuous g) (hpf : Periodic f L) (hpg : Periodic g P)
    (hF : Mean f m) (hG : Mean g n) (hmean : m+n = 0)
    (hpos : ∀ r, 0 ≤ f r + g r) :
    ∀ r, f r + g r = 0 := by
  let E₁ : ℝ → ℝ := fun x => primitive f x - m*x
  let E₂ : ℝ → ℝ := fun x => primitive g x - n*x
  let F : ℝ → ℝ := primitive (fun x => f x + g x)
  have hMeanEq {u : ℝ → ℝ} {a b : ℝ} (h₁ : Mean u a) (h₂ : Mean u b) : a = b :=
    le_antisymm (LinearGrowth.le h₁ h₂ (fun _ _ => le_rfl))
      (LinearGrowth.le h₂ h₁ (fun _ _ => le_rfl))
  have hper₁ : Periodic E₁ L := by
    change Periodic (fun x => primitive f x - m*x) L
    rw [hMeanEq hF (Mean.periodic hL hf hpf)]
    exact RollingPeriodicAverage.periodic_primitive_error hL hf hpf
  have hper₂ : Periodic E₂ P := by
    change Periodic (fun x => primitive g x - n*x) P
    rw [hMeanEq hG (Mean.periodic hP hg hpg)]
    exact RollingPeriodicAverage.periodic_primitive_error hP hg hpg
  have hcont₂ : Continuous E₂ :=
    (intervalIntegral.differentiable_integral_of_continuous hg).continuous.sub
      (continuous_const.mul continuous_id)
  have hwrite (x : ℝ) : F x = E₁ x + E₂ x := by
    simp only [F, E₁, E₂, primitive]
    rw [intervalIntegral.integral_add (hf.intervalIntegrable 0 x) (hg.intervalIntegrable 0 x)]
    have hzero : m*x + n*x = 0 := by rw [← add_mul, hmean, zero_mul]
    linarith only [hzero]
  have hfg : Continuous (fun x => f x + g x) := hf.add hg
  have hmon : Monotone F := by
    intro x y hxy
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hfg.intervalIntegrable 0 x)
      (hfg.intervalIntegrable x y)
    have hi := intervalIntegral.integral_nonneg_of_forall (μ := volume) hxy hpos
    change F x + (∫ r in x..y, f r + g r) = F y at hadd
    linarith only [hadd, hi]
  have hback {x y : ℝ} (hxy : x ≤ y) : F y ≤ F x := by
    have hc := cluster_periodic_shift hP hcont₂ hper₂ x L
    have hmap : ContinuousAt (fun z : ℝ => E₁ x + z) (E₂ x) := by fun_prop
    have hc' := hc.continuousAt_comp hmap
    change MapClusterPt (E₁ x + E₂ x) atTop
      ((fun z : ℝ => E₁ x + z) ∘ (fun k : ℕ => E₂ (x+(k : ℝ)*L))) at hc'
    have hseq :
        (fun z : ℝ => E₁ x + z) ∘ (fun k : ℕ => E₂ (x+(k : ℝ)*L)) =
          (fun k : ℕ => F (x+(k : ℝ)*L)) := by
      funext k
      rw [comp_apply, hwrite]
      have hperiod := hper₁.nsmul k x
      rw [nsmul_eq_mul] at hperiod
      rw [hperiod]
    rw [hseq, ← hwrite] at hc'
    have hnat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hTo : Tendsto (fun k : ℕ => x+(k : ℝ)*L) atTop atTop :=
      tendsto_atTop_add_const_left atTop x (hnat.atTop_mul_const hL)
    have hev := hTo.eventually (eventually_ge_atTop y)
    have hEv : ∀ᶠ k : ℕ in atTop, F (x+(k : ℝ)*L) ∈ Ici (F y) :=
      hev.mono fun k hk => hmon hk
    exact isClosed_Ici.mem_of_mapClusterPt hc' hEv
  have hflat : F = fun _ => F 0 := by
    funext x
    rcases le_total x 0 with hx | hx
    · exact le_antisymm (hmon hx) (hback hx)
    · exact le_antisymm (hback hx) (hmon hx)
  intro x
  have hd : HasDerivAt F (f x + g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hfg.intervalIntegrable 0 x)
      hfg.aestronglyMeasurable.stronglyMeasurableAtFilter hfg.continuousAt
  rw [hflat] at hd
  exact hd.unique (hasDerivAt_const x (F 0))

end RollingZeroDeficit

end

/-! ## Sharp support at every outer phase -/

section

open Function MeasureTheory Set
open scoped Interval

namespace RollingSupportEquality

open RollingArea (det)
open RollingMeans RollingAnalyticAssembly

/-- At the optimal dilation the supporting line inequalities are all equalities,
including when the phase ratio is irrational. -/
theorem exact_support {L A s t : ℝ} (hL : 0 < L) (hs : 0 < s)
    {c T Y : ℝ → ℂ} (hc : Continuous c) (hT : Continuous T) (hY : Continuous Y)
    (hdc : ∀ r, HasDerivAt c (T r) r) (hpc : Periodic c L) (hpT : Periodic T L)
    (harea : primitive (fun r => det (c r) (T r)) L = 2*A)
    (a q : ℂ) (b : ℝ)
    (hcross : ∀ r, det (Y r) (T r) = det (c (b + s⁻¹*r) - q) (T (b + s⁻¹*r)))
    (hsupport : ∀ r, (1-t)*det (c r) (T r) ≤ det a (T r) + s*det (Y r) (T r))
    (heq : t = 1-s) :
    ∀ r, det a (T r) + s*det (Y r) (T r) = (1-t)*det (c r) (T r) := by
  let f : ℝ → ℝ := fun r => det a (T r) - (1-t)*det (c r) (T r)
  let g : ℝ → ℝ := fun r => s*det (Y r) (T r)
  have hcT : Continuous (fun r => det (c r) (T r)) := by unfold det; fun_prop
  have haT : Continuous (fun r => det a (T r)) := by unfold det; fun_prop
  have hYT : Continuous (fun r => det (Y r) (T r)) := by unfold det; fun_prop
  have hqT : Continuous (fun r => det (c r - q) (T r)) := by unfold det; fun_prop
  have hf : Continuous f := haT.sub (continuous_const.mul hcT)
  have hg : Continuous g := continuous_const.mul hYT
  have hpf : Periodic f L := fun r => by simp only [f, hpc r, hpT r]
  have hpg : Periodic g (s*L) := by
    intro r
    have hshift : b + s⁻¹*(r+s*L) = (b+s⁻¹*r)+L := by
      field_simp [hs.ne']
      ring
    simp only [g, hcross, hshift, hpc _, hpT _]
  obtain ⟨hcM, haM, hqM⟩ := period_means hL hc hT hdc hpc hpT harea
  have hYM : Mean (fun r => det (Y r) (T r)) (2*A/L) := by
    apply LinearGrowth.congr (Mean.affine hqT (hqM q) (inv_ne_zero hs.ne') b)
    intro R
    apply intervalIntegral.integral_congr
    intro r _
    exact (hcross r).symm
  have hfm : Mean f (0 - (1-t)*(2*A/L)) :=
    Mean.sub haT (continuous_const.mul hcT) (haM a) (hcM.const_mul (1-t))
  have hgm : Mean g (s*(2*A/L)) := hYM.const_mul s
  have hmean : (0-(1-t)*(2*A/L)) + s*(2*A/L) = 0 := by rw [heq]; ring
  have hnon (r : ℝ) : 0 ≤ f r + g r := by
    dsimp only [f, g]
    linarith only [hsupport r]
  have hz := RollingZeroDeficit.zero_of_nonneg_add_periodic hL (mul_pos hs hL) hf hg
    hpf hpg hfm hgm hmean hnon
  intro r
  have hr := hz r
  dsimp only [f, g] at hr
  linarith only [hr]

end RollingSupportEquality

end

/-! ## Determinant identities for rolling -/

section

namespace RollingKinematics

open RollingArea (det)
open Complex

/-- Rotation by a unit complex number preserves the two quantities needed
in the averaged determinant and speed identities. -/
theorem rotated_norm_det {R x V : ℂ} (hR : ‖R‖ = 1) :
    ‖R*x‖ = ‖x‖ ∧ det (R*x) (R*V) = det x V := by
  refine ⟨by rw [norm_mul, hR, one_mul], ?_⟩
  have hsq : normSq R = 1 := by rw [← Complex.sq_norm, hR, one_pow]
  have hrot : det (R*x) (R*V) = normSq R * det x V := by
    simp only [det, mul_re, mul_im, normSq_apply]
    ring
  rw [hrot, hsq, one_mul]

/-- The differentiated marker identity determines the local speed and the
quadratic radial term in the integration-by-parts formula. -/
theorem speed_and_inner_det {s w : ℝ} {T Y U : ℂ} (hs : s ≠ 0) (hw : 0 ≤ w)
    (hrel : T - (s : ℂ)*U = (w : ℂ)*I*Y) :
    ‖T - (s : ℂ)*U‖ = w*‖Y‖ ∧
    det Y U = det Y T / s - w*‖Y‖^2/s := by
  constructor
  · rw [hrel, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hw, norm_I, mul_one]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hU : U = ((s : ℂ)⁻¹ * T) - (((w/s : ℝ) : ℂ)*I*Y) := by
    calc
      U = ((s : ℂ) * U) / (s : ℂ) := by field_simp [hsC]
      _ = (T - (w : ℂ)*I*Y) / (s : ℂ) := by
        rw [← hrel]
        congr 1
        ring
      _ = _ := by
        push_cast
        field_simp [hsC]
  rw [hU, Complex.sq_norm]
  simp only [det, normSq_apply, sub_re, sub_im, mul_re, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, inv_re, inv_im]
  field_simp [hs]
  ring

end RollingKinematics

end

/-! ## Differentiating the rotating displacement -/

section

open Complex

namespace RollingMarkerKinematics

open RollingArea (det)

/-- Applying the tangent quotient and product rule supplies the differentiated
rotating displacement and the pointwise moments used in the area argument. -/
theorem pointwise
    {c T R : ℝ → ℂ} {κ : ℝ → ℝ} {s b : ℝ} (hs : 0 < s) (q : ℂ)
    (hc : ∀ r, HasDerivAt c (T r) r)
    (hDT : ∀ r, HasDerivAt T ((κ r : ℂ)*I*T r) r)
    (hκ : Continuous κ) (hTunit : ∀ r, ‖T r‖ = 1) (hRunit : ∀ r, ‖R r‖ = 1)
    (hroll : ∀ r, R r * T (b+s⁻¹*r) = T r)
    (hw₀ : ∀ r, 0 ≤ κ (b+s⁻¹*r) - s*κ r) :
    let u : ℝ → ℝ := fun r => b+s⁻¹*r
    let w : ℝ → ℝ := fun r => κ (u r)-s*κ r
    let Y : ℝ → ℂ := fun r => R r * (c (u r)-q)
    ∃ U : ℝ → ℂ, Continuous Y ∧ Continuous U ∧
      (∀ r, HasDerivAt Y (U r) r) ∧
      (∀ r, T r - (s : ℂ)*U r = (w r : ℂ)*I*Y r) ∧
      (∀ r, ‖Y r‖ = ‖c (u r)-q‖) ∧
      (∀ r, det (Y r) (T r) = det (c (u r)-q) (T (u r))) ∧
      (∀ r, ‖T r - (s : ℂ)*U r‖ = w r * ‖c (u r)-q‖) ∧
      (∀ r, det (Y r) (U r) = det (Y r) (T r)/s - w r*‖c (u r)-q‖^2/s) := by
  intro u w Y
  let U : ℝ → ℂ := fun r => ((s⁻¹ : ℝ) : ℂ)*T r - ((w r/s : ℝ) : ℂ)*I*Y r
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hTne (x : ℝ) : T x ≠ 0 := by
    intro h
    simpa only [h, norm_zero, zero_ne_one] using hTunit x
  have hu (r : ℝ) : HasDerivAt u s⁻¹ r := by
    simpa only [u, id_eq, mul_one] using
      ((hasDerivAt_id r).const_mul (s⁻¹ : ℝ)).const_add b
  have hcu (r : ℝ) : HasDerivAt (c ∘ u) (s⁻¹ • T (u r)) r :=
    (hc (u r)).scomp r (hu r)
  have hTu (r : ℝ) : HasDerivAt (T ∘ u) (s⁻¹ • ((κ (u r) : ℂ)*I*T (u r))) r :=
    (hDT (u r)).scomp r (hu r)
  have hRval (r : ℝ) : R r = T r / T (u r) :=
    (eq_div_iff (hTne (u r))).mpr (hroll r)
  have hRfun : R = (fun r => T r / T (u r)) := funext hRval
  have hdR (r : ℝ) : HasDerivAt R (((κ r - κ (u r)/s : ℝ) : ℂ)*I*R r) r := by
    have hquot := (hDT r).div (hTu r) (hTne (u r))
    have hval :
        ((κ r - κ (u r)/s : ℝ) : ℂ)*I*R r =
          ((κ r : ℂ)*I*T r*T (u r) -
            T r*(s⁻¹ • ((κ (u r) : ℂ)*I*T (u r)))) / T (u r)^2 := by
      simp only [real_smul, ofReal_inv, ofReal_div, ofReal_sub]
      rw [hRval r]
      field_simp [hTne (u r), hsC]
    rw [hval, hRfun]
    exact hquot
  have hdY (r : ℝ) : HasDerivAt Y (U r) r := by
    have hdiff := (hdR r).mul ((hcu r).sub_const q)
    have hk : κ r - κ (u r)/s = -(w r/s) := by
      dsimp only [w]
      field_simp [hs.ne']
      ring
    have hval : U r =
        (((κ r - κ (u r)/s : ℝ) : ℂ)*I*R r)*(c (u r)-q) +
          R r*(s⁻¹ • T (u r)) := by
      rw [hk]
      simp only [U, Y, ofReal_neg, real_smul]
      rw [← hroll r]
      ring
    rw [hval]
    exact hdiff
  have hrel (r : ℝ) : T r - (s : ℂ)*U r = (w r : ℂ)*I*Y r := by
    simp only [U, ofReal_inv, ofReal_div]
    field_simp [hsC]
    ring
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr fun r => (hdY r).continuousAt
  have hTc : Continuous T := continuous_iff_continuousAt.mpr fun r => (hDT r).continuousAt
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun r => (hu r).continuousAt
  have hwc : Continuous w := (hκ.comp huc).sub (continuous_const.mul hκ)
  have hUc : Continuous U := by dsimp only [U]; fun_prop
  have hrot (r : ℝ) :
      ‖Y r‖ = ‖c (u r)-q‖ ∧ det (Y r) (T r) = det (c (u r)-q) (T (u r)) := by
    have h := RollingKinematics.rotated_norm_det
      (x := c (u r)-q) (V := T (u r)) (hRunit r)
    rw [hroll r] at h
    exact h
  have hmeasure (r : ℝ) :
      ‖T r - (s : ℂ)*U r‖ = w r * ‖c (u r)-q‖ ∧
      det (Y r) (U r) = det (Y r) (T r)/s - w r*‖c (u r)-q‖^2/s := by
    simpa only [(hrot r).1] using
      RollingKinematics.speed_and_inner_det hs.ne' (hw₀ r) (hrel r)
  exact ⟨U, hYc, hUc, hdY, hrel, fun r => (hrot r).1, fun r => (hrot r).2,
    fun r => (hmeasure r).1, fun r => (hmeasure r).2⟩

end RollingMarkerKinematics

end

/-! ## Constant radial distance and the full circle -/

section

open Complex Set
open scoped ComplexConjugate

namespace RollingCircle

/-- A unit-speed curve whose tangent is perpendicular to its radial vector is a circle. -/
theorem range_eq_sphere {c T : ℝ → ℂ} {q : ℂ} (hT : Continuous T)
    (hc : ∀ r, HasDerivAt c (T r) r) (hunit : ∀ r, ‖T r‖ = 1)
    (horth : ∀ r, (conj (T r) * (c r - q)).re = 0) :
    ∃ R : ℝ, 0 < R ∧ range c = Metric.sphere q R := by
  let d (x : ℝ) := c x - q
  have hd (x : ℝ) : HasDerivAt d (T x) x := (hc x).sub_const q
  have hdcont : Continuous d := (show Differentiable ℝ d from
    fun x => (hd x).differentiableAt).continuous
  have hnormSq (x : ℝ) : HasDerivAt (fun t => normSq (d t)) 0 x := by
    have hr : HasDerivAt (fun t => (d t).re) (T x).re x :=
      reCLM.hasFDerivAt.comp_hasDerivAt x (hd x)
    have hi : HasDerivAt (fun t => (d t).im) (T x).im x :=
      imCLM.hasFDerivAt.comp_hasDerivAt x (hd x)
    have hz := (hr.mul hr).add (hi.mul hi)
    have ho : (T x).re * (d x).re + (T x).im * (d x).im = 0 := by
      simpa [d, mul_re] using horth x
    have hzero : (T x).re * (d x).re + (d x).re * (T x).re +
        ((T x).im * (d x).im + (d x).im * (T x).im) = 0 := by linarith
    rw [hzero] at hz
    rw [show (fun t => normSq (d t)) =
      (fun t => (d t).re * (d t).re + (d t).im * (d t).im) from
      funext fun t => normSq_apply (d t)]
    exact hz
  have hnormEq (x : ℝ) : normSq (d x) = normSq (d 0) :=
    is_const_of_deriv_eq_zero (fun t => (hnormSq t).differentiableAt)
      (fun t => (hnormSq t).deriv) x 0
  let R : ℝ := ‖d 0‖
  have hnorm (x : ℝ) : ‖d x‖ = R := by
    have h := hnormEq x
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have hR : 0 < R := by
    by_contra! h
    have hzero' : R = 0 := le_antisymm h (norm_nonneg _)
    have hall (x : ℝ) : d x = 0 := norm_eq_zero.mp ((hnorm x).trans hzero')
    have hd0 : deriv d 0 = 0 := by
      rw [show d = fun _ : ℝ => (0 : ℂ) from funext hall]
      simp
    have hT0 : T 0 = 0 := (hd 0).deriv.symm.trans hd0
    simpa [hT0] using hunit 0
  let g (x : ℝ) := (conj (T x) * d x).im
  have hgre (x : ℝ) : (conj (T x) * d x).re = 0 := horth x
  have hgcont : Continuous g := by
    exact continuous_im.comp ((continuous_conj.comp hT).mul hdcont)
  have hgsq (x : ℝ) : g x ^ 2 = R ^ 2 := by
    have h := normSq_eq_norm_sq (conj (T x) * d x)
    rw [norm_mul, norm_conj, hunit, one_mul, hnorm,
      normSq_apply, hgre, zero_mul, zero_add] at h
    simpa only [pow_two, g] using h
  have hg_ne (x : ℝ) : g x ≠ 0 := by
    intro hz
    have h := hgsq x
    rw [hz, zero_pow (by decide)] at h
    exact (pow_pos hR 2).ne' h.symm
  have hgconst (x : ℝ) : g x = g 0 := by
    have hfactor : (g x - g 0) * (g x + g 0) = 0 := by
      nlinarith only [hgsq x, hgsq 0]
    rcases mul_eq_zero.mp hfactor with h | h
    · exact sub_eq_zero.mp h
    exfalso
    rcases (hg_ne 0).lt_or_gt with hneg | hpos
    · obtain ⟨t, ht⟩ := intermediate_value_univ 0 x hgcont
        (show (0 : ℝ) ∈ Icc (g 0) (g x) from ⟨hneg.le, by linarith⟩)
      exact hg_ne t ht
    · obtain ⟨t, ht⟩ := intermediate_value_univ x 0 hgcont
        (show (0 : ℝ) ∈ Icc (g x) (g 0) from ⟨by linarith, hpos.le⟩)
      exact hg_ne t ht
  have hprod (x : ℝ) : conj (T x) * d x = (g 0 : ℂ) * I := by
    apply Complex.ext
    · simpa using hgre x
    · simpa [g] using hgconst x
  have hTprod (x : ℝ) : T x * conj (T x) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hunit, one_pow, ofReal_one]
  have hradial (x : ℝ) : d x = T x * ((g 0 : ℂ) * I) := by
    rw [← hprod, ← mul_assoc, hTprod, one_mul]
  let a : ℝ := -(g 0)⁻¹
  let k : ℂ := (a : ℂ) * I
  have ha : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hg_ne 0))
  have hk : ((g 0 : ℂ) * I) * k = 1 := by
    dsimp [a, k]
    rw [ofReal_neg, ofReal_inv]
    have hgne : (g 0 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hg_ne 0)
    calc
      (g 0 : ℂ) * I * (-(g 0 : ℂ)⁻¹ * I) =
          -((g 0 : ℂ) * (g 0 : ℂ)⁻¹) * (I * I) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hgne, I_mul_I]; norm_num
  have hODE (x : ℝ) : T x = k * d x := by
    rw [mul_comm k, hradial x, mul_assoc, hk, mul_one]
  let e (x : ℝ) := exp (-(x : ℂ) * k)
  have he (x : ℝ) : HasDerivAt e (-k * e x) x := by
    have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
      have hcast' := ofRealCLM.hasDerivAt (x := x)
      rw [show ofRealCLM (1 : ℝ) = 1 by simp] at hcast'
      exact hcast'
    have hlin : HasDerivAt (fun t : ℝ => -(t : ℂ) * k) (-k) x := by
      simpa using hcast.neg.mul_const k
    have hcomp := ((hasDerivAt_exp (-(x : ℂ) * k)).hasFDerivAt.restrictScalars ℝ)
      |>.comp_hasDerivAt x hlin
    change HasDerivAt e (-k * e x) x at hcomp
    exact hcomp
  have hz (x : ℝ) : HasDerivAt (fun t => e t * d t) 0 x := by
    have h : -k * e x * d x + e x * T x = 0 := by
      rw [hODE]
      ring
    have hmul := (he x).mul (hd x)
    rw [h] at hmul
    exact hmul
  have hexp (x : ℝ) : d x = exp ((x : ℂ) * k) * d 0 := by
    have h := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
      (fun t => (hz t).deriv) x 0
    have h' : exp (-(x : ℂ) * k) * d x = d 0 := by simpa [e] using h
    rw [neg_mul, exp_neg] at h'
    rw [← h', ← mul_assoc, mul_inv_cancel₀ (exp_ne_zero _), one_mul]
  refine ⟨R, hR, Subset.antisymm ?_ ?_⟩
  · rintro z ⟨x, rfl⟩
    rw [Metric.mem_sphere, dist_eq_norm]
    exact hnorm x
  · intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hdne : d 0 ≠ 0 := fun h => hR.ne' (norm_eq_zero.mpr h)
    have hratio : ‖(z - q) / d 0‖ = 1 := by
      rw [norm_div, hz]
      exact div_self hR.ne'
    obtain ⟨angle, hangle⟩ := (Complex.norm_eq_one_iff _).mp hratio
    refine ⟨angle / a, ?_⟩
    have hphase : (((angle / a : ℝ) : ℂ) * k) = (angle : ℂ) * I := by
      rw [show (((angle / a : ℝ) : ℂ) * k) = ((angle / a * a : ℝ) : ℂ) * I by
        simp only [k, ofReal_mul, mul_assoc], div_mul_cancel₀ _ ha]
    have h := hexp (angle / a)
    rw [hphase, hangle, div_mul_cancel₀ _ hdne] at h
    exact sub_left_inj.mp h

end RollingCircle

end

/-! ## From support equality to radial perpendicularity -/

section

open Function Set
open scoped ComplexConjugate Interval

namespace RollingFinish

open RollingArea (det)
open RollingMeans (primitive)

/-- The tangent-height coordinate, written as a signed determinant. -/
theorem height (z a T : ℂ) : (conj T * (z-a)).im = det (a-z) T := by
  simp only [det, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  ring

private theorem det_sub_scaled (x y T : ℂ) (s : ℝ) :
    det (x-(s : ℂ)*y) T = det x T-s*det y T := by
  simp only [det, Complex.sub_re, Complex.sub_im]
  simp [Complex.mul_re, Complex.mul_im]
  ring

private theorem det_add_scaled (a x T : ℂ) (t : ℝ) :
    det (a+t • x) T = det a T+t*det x T := by
  simp only [det, Complex.add_re, Complex.add_im, Complex.real_smul]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Once the trace phase has positive direction and bounded drift, the area and
speed identities force the trace to contact the corresponding tangent at every
outer phase. Thus all rolling radii are perpendicular to their tangents. -/
theorem circle_of_phase {c T Y U R : ℝ → ℂ} {κ φ rate : ℝ → ℝ}
    {L A s t b : ℝ} {a q : ℂ}
    (hL : 0 < L) (hA : 0 < A) (hs : 0 < s) (hs' : s < 1) (ht : 0 < t)
    (hc : Continuous c) (hT : Continuous T) (hY : Continuous Y) (hU : Continuous U)
    (hdc : ∀ r, HasDerivAt c (T r) r) (hdY : ∀ r, HasDerivAt Y (U r) r)
    (hpc : Periodic c L) (hpT : Periodic T L) (hunit : ∀ r, ‖T r‖ = 1)
    (harea : primitive (fun r => det (c r) (T r)) L = 2*A)
    (hκ : Continuous κ) (hpκ : Periodic κ L) (hκint : primitive κ L = 2*Real.pi)
    (hφ : ∀ r, HasDerivAt φ (rate r) r) (hrate : Continuous rate)
    (hrate₀ : ∀ r, 0 ≤ rate r) (hphase : ∃ K : ℝ, ∀ r : ℝ, |φ r-r| ≤ K)
    (hpos : ∀ r, c r-(s : ℂ)*Y r = a+t • c (φ r))
    (hvel : ∀ r, T r-(s : ℂ)*U r = (t*rate r) • T (φ r))
    (hsup : ∀ r x, 0 ≤ (conj (T r)*(c x-c r)).im ∧
      ((conj (T r)*(c x-c r)).im = 0 ↔ c x = c r))
    (hroll : ∀ r, R r*T (b+s⁻¹*r)=T r) (hRunit : ∀ r, ‖R r‖=1)
    (hYval : ∀ r, Y r=R r*(c (b+s⁻¹*r)-q))
    (hrel : ∀ r, T r-(s : ℂ)*U r = ((κ (b+s⁻¹*r)-s*κ r : ℝ) : ℂ)*Complex.I*Y r)
    (hYnorm : ∀ r, ‖Y r‖ = ‖c (b+s⁻¹*r)-q‖)
    (hcross : ∀ r, det (Y r) (T r) = det (c (b+s⁻¹*r)-q) (T (b+s⁻¹*r)))
    (hw₀ : ∀ r, 0 ≤ κ (b+s⁻¹*r)-s*κ r)
    (hspeed : ∀ r, ‖T r-(s : ℂ)*U r‖ =
      (κ (b+s⁻¹*r)-s*κ r)*‖c (b+s⁻¹*r)-q‖)
    (hinner : ∀ r, det (Y r) (U r) = det (Y r) (T r)/s -
      (κ (b+s⁻¹*r)-s*κ r)*‖c (b+s⁻¹*r)-q‖^2/s) :
    ∃ radius : ℝ, 0 < radius ∧ range c = Metric.sphere q radius := by
  have hsub (x y T : ℂ) : det (x-y) T = det x T-det y T := by
    simpa only [Complex.ofReal_one, one_mul] using det_sub_scaled x y T 1
  have hpos_det (r : ℝ) :
      det (c r) (T r)-s*det (Y r) (T r) =
        det a (T r)+t*det (c (φ r)) (T r) := by
    rw [← det_sub_scaled, hpos, det_add_scaled]
  have hsupport (r : ℝ) :
      (1-t)*det (c r) (T r) ≤ det a (T r)+s*det (Y r) (T r) := by
    have h := (hsup r (φ r)).1
    rw [height, hsub] at h
    nlinarith only [hpos_det r, mul_nonneg ht.le h]
  obtain ⟨heq, _⟩ := RollingDilation.equality_of_rolling_identities hL hA hs hs' ht
    hc hT hY hU hdc hdY hpc hpT hunit harea hκ hpκ hκint a q b hφ hrate hrate₀
    hphase hpos hvel hYnorm hcross hsupport hw₀ hspeed hinner
  have he := RollingSupportEquality.exact_support hL hs hc hT hY hdc hpc hpT
    harea a q b hcross hsupport heq
  have hfix (r : ℝ) : c (φ r) = c r := by
    apply (hsup r (φ r)).2.mp
    rw [height, hsub]
    have hmul : t*(det (c r) (T r)-det (c (φ r)) (T r)) = 0 := by
      linarith only [he r, hpos_det r]
    exact (mul_eq_zero.mp hmul).resolve_left ht.ne'
  have hpos' : (fun r => c r-(s : ℂ)*Y r) = (fun r => a+t • c r) :=
    funext fun r => by rw [hpos r, hfix r]
  have hdiff (r : ℝ) : t • T r = ((κ (b+s⁻¹*r)-s*κ r : ℝ) : ℂ)*Complex.I*Y r := by
    have h₁ : HasDerivAt (fun x => c x-(s : ℂ)*Y x) (T r-(s : ℂ)*U r) r :=
      (hdc r).sub ((hdY r).const_mul (s : ℂ))
    have h₂ : HasDerivAt (fun x => a+t • c x) (t • T r) r :=
      ((hdc r).const_smul t).const_add a
    rw [hpos'] at h₁
    exact (h₂.unique h₁).trans (hrel r)
  have horth (r : ℝ) : (conj (T r)*Y r).re = 0 := by
    let w := κ (b+s⁻¹*r)-s*κ r
    have h := hdiff r
    change t • T r = (w : ℂ)*Complex.I*Y r at h
    have hw : w ≠ 0 := by
      intro hz
      have hh := congrArg norm h
      simp [hz, hunit, abs_of_pos ht] at hh
      exact ht.ne' hh
    have hm := congrArg (fun z : ℂ => (conj (T r)*z).im) h
    have hprod : conj (T r)*T r = 1 := by
      rw [mul_comm, Complex.mul_conj', hunit]
      norm_num
    change (conj (T r)*(t • T r)).im = (conj (T r)*((w : ℂ)*Complex.I*Y r)).im at hm
    rw [Complex.real_smul, show conj (T r)*((t : ℂ)*T r) = (t : ℂ)*(conj (T r)*T r) by ring,
      hprod, mul_one, Complex.ofReal_im,
      show conj (T r)*((w : ℂ)*Complex.I*Y r) =
        (w : ℂ)*(Complex.I*(conj (T r)*Y r)) by ring] at hm
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, add_zero, zero_add] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_left hw
  apply RollingCircle.range_eq_sphere hT hdc hunit
  intro x
  let r := s*(x-b)
  have hu : b+s⁻¹*r=x := by
    dsimp [r]
    field_simp [hs.ne']
    ring
  have hRprod : conj (R r)*R r=1 := by
    rw [mul_comm, Complex.mul_conj', hRunit]
    norm_num
  have hz := horth r
  rw [hYval r, ← hroll r, hu, map_mul,
    show conj (R r)*conj (T x)*(R r*(c x-q)) =
      (conj (R r)*R r)*(conj (T x)*(c x-q)) by ring,
    hRprod, one_mul] at hz
  exact hz

end RollingFinish

end

/-! ## Application to the registered hypotheses -/

section

open Function Set
open scoped ComplexConjugate ContDiff Interval

namespace RollingSolution

open OMA.S_mo_264144
open RollingArea (det)
open RollingMeans (primitive)

/-- A tangent-matching rotation is a quotient of the unit tangent vectors. -/
private theorem rotation_derivative
    {T R : ℝ → ℂ} {κ : ℝ → ℝ} {s b : ℝ}
    (hT : ∀ r, HasDerivAt T ((κ r : ℂ)*Complex.I*T r) r)
    (hunit : ∀ r, ‖T r‖=1) (hroll : ∀ r, R r*T (b+r/s)=T r) :
    ∀ r, HasDerivAt R (-((κ (b+r/s)/s-κ r : ℝ) : ℂ)*Complex.I*R r) r := by
  let u (r : ℝ) := b+r/s
  intro r
  have hu (x : ℝ) : HasDerivAt u s⁻¹ x := by
    simpa only [u, id_eq, one_div] using ((hasDerivAt_id x).div_const s).const_add b
  have hTu (x : ℝ) : HasDerivAt (T ∘ u) (s⁻¹ • ((κ (u x) : ℂ)*Complex.I*T (u x))) x :=
    (hT (u x)).scomp x (hu x)
  have hne (x : ℝ) : T (u x) ≠ 0 := fun h => by simpa [h] using hunit (u x)
  have hR (x : ℝ) : R x = T x / T (u x) := (eq_div_iff (hne x)).mpr (hroll x)
  have hder := (hT r).div (hTu r) (hne r)
  have hv : -((κ (u r)/s-κ r : ℝ) : ℂ)*Complex.I*R r =
      ((κ r : ℂ)*Complex.I*T r*T (u r) -
        T r*(s⁻¹ • ((κ (u r) : ℂ)*Complex.I*T (u r)))) / (T (u r))^2 := by
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.real_smul, Complex.ofReal_inv]
    rw [hR]
    field_simp [hne r]
    ring
  change HasDerivAt R (-((κ (u r)/s-κ r : ℝ) : ℂ)*Complex.I*R r) r
  rw [hv, funext hR]
  exact hder

/-- Assemble the argument after choosing inward orientation and straightening
the arc-length origin. -/
theorem normalized
    {c R : ℝ → ℂ} {L s b ε t : ℝ} {p a : ℂ}
    (hb : IsBoundary c L) (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (hε : 0 < ε)
    (hroll : RollsInside c s b R)
    (hleft : ∀ r, 0 ≤ ((c r-c 0)/deriv c 0).im)
    (hout : ∀ r v, 0 < v → v < ε → ¬ Bornology.IsBounded
      (connectedComponentIn (range c)ᶜ (c r+((-v : ℝ) : ℂ)*Complex.I*deriv c r)))
    (hp : p ∈ inside (range (fun x => (s : ℂ)*c x)))
    (htrace : ∀ r, placement c s b R r p ∈ range (fun x => a+(t : ℂ)*c x)) :
    ∃ center : ℂ, ∃ radius : ℝ, 0 < radius ∧ range c = Metric.sphere center radius := by
  obtain ⟨κ,θ,hκ,hpκ,hκpos,hTd,hcmp,hθ,hθexp,hθinc,hθmono,hκint⟩ :=
    RollingSetup.positive_curvature_and_lift hb hs hs' hε hroll hleft hout
  obtain ⟨hL,hc,hpc,hinj,hunit⟩ := hb
  let T := deriv c
  let q := p/(s : ℂ)
  let u (r : ℝ) := b+s⁻¹*r
  let w (r : ℝ) := κ (u r)-s*κ r
  let Y (r : ℝ) := R r*(c (u r)-q)
  let Z (r : ℝ) := c r-(s : ℂ)*Y r
  have hd (r : ℝ) : HasDerivAt c (T r) r := (hc.differentiable (by simp) r).hasDerivAt
  have hTc : Continuous T := hc.continuous_deriv (by simp)
  have hpT := RollingTurning.tangent_periodic hd hpc
  have hθexp' : ∀ r, T r = Complex.exp ((θ r : ℂ)*Complex.I) := hθexp
  have hsup (r x : ℝ) := RollingTangent.tangent_support_and_unique hL hpc
    (fun v => (hθexp' v) ▸ hd v) hθmono hθinc r x
  have hsup' (r x : ℝ) : 0 ≤ (conj (T r)*(c x-c r)).im ∧
      ((conj (T r)*(c x-c r)).im = 0 ↔ c x=c r) := by
    rw [hθexp']
    exact hsup r x
  have hq := RollingReparam.inside_div_scale hs.ne' hp
  have hq' (r : ℝ) : 0 < (conj (T r)*(q-c r)).im :=
    RollingSupport.det_pos_of_bounded_complement (hunit r)
      (by rintro _ ⟨x,rfl⟩; exact (hsup' r x).1) hq.1 hq.2
  have hinside (r : ℝ) : (conj (T r)*(c r-q)).im < 0 := by
    rw [show c r-q = -(q-c r) by ring, mul_neg, Complex.neg_im]
    exact neg_neg_of_pos (hq' r)
  have hdet (r : ℝ) : 0 < det (c r-q) (T r) := by
    rw [← RollingFinish.height]
    exact hq' r
  have harea₀ := RollingAreaPos.signed_area_pos hL hc.continuous hTc hd hpc hdet
  let area := primitive (fun r => det (c r) (T r)) L / 2
  have hareaPos : 0 < area := harea₀
  have harea : primitive (fun r => det (c r) (T r)) L = 2*area := by
    dsimp [area]
    ring
  have hRunit (r : ℝ) : ‖R r‖=1 := (hroll r).1
  have hRtan (r : ℝ) : R r*T (b+r/s) = T r := (hroll r).2.1
  have hRtan' (r : ℝ) : R r*T (u r) = T r := by
    simpa only [u, div_eq_inv_mul] using hRtan r
  have hw₀ (r : ℝ) : 0 ≤ w r := by
    apply sub_nonneg.mpr
    simpa only [w, u, div_eq_inv_mul] using hcmp r
  obtain ⟨U,hY,hU,hdY,hrel,hYnorm,hcross,hspeed,hinner⟩ :=
    RollingMarkerKinematics.pointwise hs q hd hTd hκ hunit hRunit hRtan' hw₀
  let V (r : ℝ) := T r-(s : ℂ)*U r
  have hdZ (r : ℝ) : HasDerivAt Z (V r) r := (hd r).sub ((hdY r).const_mul (s : ℂ))
  have hplacement (r : ℝ) : Z r = placement c s b R r p := by
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hsp : (s : ℂ)*q=p := by
      dsimp [q]
      rw [mul_div_cancel₀ _ hsc]
    simp only [Z,Y,u,placement,div_eq_inv_mul]
    linear_combination R r*hsp
  obtain ⟨φ,htrace',hφ⟩ := RollingPhase.exists_differentiable_phase hL ht.ne'
    hd hunit hpc hinj hdZ (fun r => (hplacement r).symm ▸ htrace r)
  let rate (r : ℝ) := (conj (T (φ r))*V r).re/t
  have hφ' (r : ℝ) : HasDerivAt φ (rate r) r := hφ r
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun r => (hφ' r).continuousAt
  have hrate : Continuous rate := by
    dsimp only [rate, V]
    fun_prop
  have hvel (r : ℝ) : V r = (t*rate r) • T (φ r) :=
    RollingPhase.velocity_eq hd (hdZ r) (hφ' r) htrace'
  have houtinj (x y : ℝ) (hxy : x < y) (hy : y-x < L) : c x ≠ c y := by
    intro he
    have hnear : |x-y| < L := by rw [abs_of_neg (sub_neg.mpr hxy)]; linarith
    exact hxy.ne (RollingReparam.eq_of_periodic_near hL hpc hinj hnear he)
  have hTfiber (x y : ℝ) (hxy : c x=c y) : T x=T y := by
    obtain ⟨n,rfl⟩ := (RollingCollar.eq_phase_iff hL hpc hinj x y).mp hxy
    exact ((hpT.zsmul n) x).symm
  have hRder := rotation_derivative hTd hunit hRtan
  have hD (r : ℝ) : 0 ≤ κ (b+r/s)/s-κ r := by
    apply sub_nonneg.mpr
    exact (le_div_iff₀ hs).mpr (by rw [mul_comm]; exact hcmp r)
  have hA' (r : ℝ) : HasDerivAt Z
      (((κ (b+r/s)-s*κ r : ℝ) : ℂ)*Complex.I*Y r) r := by
    have h := hdZ r
    rw [show V r = (w r : ℂ)*Complex.I*Y r from hrel r] at h
    simpa only [w,u,div_eq_inv_mul] using h
  have hY' (r : ℝ) : Y r = R r*(c (b+r/s)-q) := by simp only [Y,u,div_eq_inv_mul]
  have ⟨hratePos,hphase,_⟩ := RollingRegularity.positive_phase_and_gap
    hL hs hs' ht hd hTd hunit hκ hκpos hθ hθexp' hθinc hinside
    (fun r x => (hsup' r x).1) hpc houtinj hTfiber hRunit hRtan hRder
    hY' (fun _ => rfl) hA' hD hφ' htrace'
  have hpos (r : ℝ) : c r-(s : ℂ)*Y r = a+t • c (φ r) := by
    simpa only [Complex.real_smul] using htrace' r
  obtain ⟨radius,hr,he⟩ := RollingFinish.circle_of_phase hL hareaPos hs hs' ht
    hc.continuous hTc hY hU hd hdY hpc hpT hunit harea hκ hpκ hκint
    hφ' hrate (fun r => (hratePos r).le) hphase hpos hvel hsup' hRtan' hRunit
    (fun _ => rfl) hrel hYnorm hcross hw₀ hspeed hinner
  exact ⟨q,radius,hr,he⟩

/-- A smaller homothetic rolling copy whose interior-marker trace is also
homothetic can roll only on a circle. -/
theorem complete
    (c : ℝ → ℂ) (L s b : ℝ) (R : ℝ → ℂ) (p : ℂ)
    (hb : IsBoundary c L) (hs : 0 < s) (hs' : s < 1) (hroll : RollsInside c s b R)
    (hp : p ∈ inside (range (fun u => (s : ℂ)*c u)))
    (htarget : ∃ (t : ℝ) (a : ℂ), 0 < t ∧ t < 1 ∧
      range (fun r => placement c s b R r p) = range (fun r => a+(t : ℂ)*c r)) :
    ∃ center : ℂ, ∃ radius : ℝ, 0 < radius ∧ range c = Metric.sphere center radius := by
  obtain ⟨t,a,ht,_,htarget⟩ := htarget
  obtain ⟨C,Q,B,ε,hb',hroll',hε,hcurve,htrace,hleft,hout⟩ :=
    RollingSetup.exists_normalized_motion hb hs hroll hp
  have hscaled : ∀ (a : ℂ) (v : ℝ),
      range (fun x => a+(v : ℂ)*C x) = range (fun x => a+(v : ℂ)*c x) := by
    intro a v
    change range ((fun z : ℂ => a+(v : ℂ)*z) ∘ C) =
      range ((fun z : ℂ => a+(v : ℂ)*z) ∘ c)
    rw [range_comp,range_comp,hcurve]
  have hp' : p ∈ inside (range (fun x => (s : ℂ)*C x)) := by
    have hscaled'' := hscaled 0 s
    simp only [zero_add] at hscaled''
    rwa [hscaled'']
  have htrace' (r : ℝ) : placement C s B Q r p ∈ range (fun x => a+(t : ℂ)*C x) := by
    rw [hscaled, ← htarget, ← htrace]
    exact mem_range_self r
  obtain ⟨center,radius,hr,he⟩ := normalized hb' hs hs' ht hε hroll' hleft hout hp' htrace'
  exact ⟨center,radius,hr,hcurve.symm.trans he⟩

end RollingSolution

end

theorem OMA.solution : type_of% @OMA.S_mo_264144.main := by
  exact RollingSolution.complete
