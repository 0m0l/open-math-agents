import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H1_R1
import Mathlib

-- Credit: @longvvy

/-!
# Planar index inequality for signed Coulomb potentials

The planar chart, Hessian tests, and cancellation of local indices are adapted
from aliuyar1234's merged three-charge proof. The derivation extension argument
adapts the Maxwell R9.H1.R2.H1 proof and the construction by @steves83.

For an arbitrary number of sites, both the total charge and the dipole can
vanish. We control the outer index using the potential on large circles.
Where the tangential derivative vanishes, the potential and radial derivative
have opposite signs. This forces the winding of the gradient relative to the
radial direction to be nonnegative.

The sign assertion is proved by considering a hypothetical sequence of
violations. In the field of real sequences modulo an ultrafilter the squared
potential then depends algebraically on the squared radius. A positive branch
of an algebraic curve tending to zero at infinity cannot have positive slope
arbitrarily far out. The proof uses a compact minimum and the intermediate
value theorem after excluding singular fibers.
-/

section

namespace MaxwellIndexCount
variable {n : ℕ}

open Arxiv.«2607.27197» InnerProductSpace Filter Set
open scoped BigOperators Gradient RealInnerProductSpace Topology

abbrev E := EuclideanSpace ℝ (Fin 3)

theorem equilibria_discrete (q : Fin n → ℝ) (a : Fin n → E)
    (hnd : ∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) :
    IsDiscrete (equilibria q a) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  let V := potential q a
  let H := fderiv ℝ (fderiv ℝ V) x
  have hker : H.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra h
    obtain ⟨w, hw⟩ := hnd x hx v h
    apply hw
    simpa [iteratedFDeriv_two_apply, H, V] using congrArg (fun l : E →L[ℝ] ℝ => l w) hv
  have hdim := (toDual ℝ E).toLinearEquiv.finrank_eq
  let L := ContinuousLinearEquiv.ofBijective H hker
    ((LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hdim).mp hker)
  have hs : ContDiffAt ℝ 2 V x := by
    apply ContDiffAt.sum
    intro i _
    exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const
      (fun h => hx.1 ⟨i, h.symm⟩)) (dist_ne_zero.mpr fun h => hx.1 ⟨i, h.symm⟩)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ V) x := hs.fderiv_right (by norm_num)
  have hl : HasStrictFDerivAt (fderiv ℝ V) (L : E →L[ℝ] (E →L[ℝ] ℝ)) x :=
    hd.hasStrictFDerivAt (by norm_num)
  let U := hl.toOpenPartialHomeomorph (fderiv ℝ V)
  have hxU : x ∈ U.source := hl.mem_toOpenPartialHomeomorph_source
  refine ⟨U.source, U.open_source, Set.ext fun y => ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hyU, hy⟩ => U.injOn hyU hxU ?_, fun h => h ▸ ⟨hxU, hx⟩⟩
  change fderiv ℝ V y = fderiv ℝ V x
  exact (toDual ℝ E).symm.injective (hy.2.trans hx.2.symm)

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem norm_sub_derivative {a x : V} (hne : x ≠ a) :
    HasFDerivAt (fun y : V => ‖y - a‖) (‖x - a‖⁻¹ • innerSL ℝ (x - a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hs : HasFDerivAt (fun y : V => ‖y - a‖ ^ 2)
      (2 • innerSL ℝ (x - a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq

  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · simp only [Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp [hn]
    norm_num

end

theorem coulomb_hasGradient (q : ℝ) {a x : E} (hne : x ≠ a) :
    HasGradientAt (fun y : E => q / dist y a)
      ((-q / ‖x - a‖ ^ 3) • (x - a)) x := by
  have hn : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hd := norm_sub_derivative hne
  have hderiv := ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! hderiv using 1
  ext v
  simp [toDual_apply_apply, div_eq_mul_inv, smul_smul]
  field_simp [hn]
  simp

theorem potential_gradient (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : x ∉ Set.range a) :
    HasGradientAt (potential q a) (∑ i, (-q i / ‖x - a i‖ ^ 3) • (x - a i)) x := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  unfold potential
  rw [map_sum]
  exact HasFDerivAt.fun_sum fun i _ =>
    (coulomb_hasGradient (q i) (fun h => hx ⟨i, h.symm⟩)).hasFDerivAt

theorem mem_equilibria_iff (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ x ∉ Set.range a ∧
      (∑ i, (-q i / ‖x - a i‖ ^ 3) • (x - a i)) = 0 := by
  change (_ ∧ _) ↔ _
  exact and_congr_right fun hx => by rw [(potential_gradient q a x hx).gradient]

theorem continuous_sum_at {W : Type*} [NormedAddCommGroup W] {X : Type*} [TopologicalSpace X] {x : X}
    {s : Finset (Fin n)} {f : Fin n → X → W} (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := tendsto_finsetSum _ h

theorem eventually_not_equilibrium_at_site (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (i : Fin n) (hq : q i ≠ 0) :
    ∀ᶠ x in 𝓝 (a i), x ∉ equilibria q a := by
  let f (j : Fin n) (x : E) := (-q j / ‖x - a j‖ ^ 3) • (x - a j)
  let rest (x : E) := ∑ j ∈ Finset.univ.erase i, f j x
  have hc : ContinuousAt rest (a i) := by
    apply continuous_sum_at
    intro j hj
    have hr : ‖a i - a j‖ ≠ 0 := norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (ha.ne (Finset.ne_of_mem_erase hj).symm))
    dsimp [f]
    fun_prop (disch := exact pow_ne_zero _ hr)
  have hc' : ContinuousAt (fun x => ‖rest x‖ * ‖x - a i‖ ^ 2) (a i) :=
    hc.norm.mul ((continuousAt_id.sub continuousAt_const).norm.pow 2)
  have hne : ‖rest (a i)‖ * ‖a i - a i‖ ^ 2 ≠ |q i| := by simpa using (abs_pos.mpr hq).ne
  filter_upwards [hc'.eventually_ne hne] with x hx
  intro he
  obtain ⟨hsrc, hzero⟩ := (mem_equilibria_iff q a x).mp he
  have hn : ‖x - a i‖ ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr fun h => hsrc ⟨i,h.symm⟩)
  have heq : rest x = -f i x := eq_neg_of_add_eq_zero_left
    ((Finset.sum_erase_add Finset.univ (fun j => f j x) (Finset.mem_univ i)).trans hzero)
  apply hx
  rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
  field_simp

theorem equilibria_closed (q : Fin n → ℝ) (a : Fin n → E) (ha : Function.Injective a)
    (hq : ∀ i, q i ≠ 0) : IsClosed (equilibria q a) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  by_cases hx' : x ∈ Set.range a
  · obtain ⟨i, rfl⟩ := hx'
    exact eventually_not_equilibrium_at_site q a ha i (hq i)
  have hc : ContinuousAt (fun x => ∑ i, (-q i / ‖x - a i‖ ^ 3) • (x - a i)) x := by
    apply continuous_sum_at
    intro i _
    have hn : ‖x - a i‖ ≠ 0 := norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr fun h => hx' ⟨i, h.symm⟩)
    fun_prop (disch := exact pow_ne_zero _ hn)
  have hne : (∑ i, (-q i / ‖x - a i‖ ^ 3) • (x - a i)) ≠ 0 :=
    fun h => hx ((mem_equilibria_iff q a x).mpr ⟨hx', h⟩)
  exact (hc.eventually_ne hne).mono fun y hy he => hy ((mem_equilibria_iff q a y).mp he).2

open scoped unitInterval

noncomputable def angleLift (γ : C(unitInterval, Circle)) : C(unitInterval, ℝ) :=
  Circle.isCoveringMap_exp.liftPath γ (γ 0).val.arg (Circle.exp_arg _).symm

noncomputable def angleChange (γ : C(unitInterval, Circle)) : ℝ :=
  angleLift γ 1 - angleLift γ 0

theorem lift_lifts (γ : C(unitInterval, Circle)) :
    Circle.exp ∘ angleLift γ = γ :=
  Circle.isCoveringMap_exp.liftPath_lifts ..

theorem angleChange_of_lift (γ : C(unitInterval, Circle)) (θ : C(unitInterval, ℝ))
    (h : ∀ t, Circle.exp (θ t) = γ t) : angleChange γ = θ 1 - θ 0 := by
  let a := (γ 0).val.arg
  let F : C(unitInterval, ℝ) := ⟨fun t => θ t - θ 0 + a, by fun_prop⟩
  have hF : F = angleLift γ := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr
    refine ⟨funext fun t => ?_, by simp [F, a]⟩
    change Circle.exp (θ t - θ 0 + a) = γ t
    rw [Circle.exp_add, Circle.exp_sub, h, h, Circle.exp_arg]
    simp
  change angleLift γ 1 - angleLift γ 0 = _
  rw [← hF]
  dsimp [F]
  ring

noncomputable def along (F : C(unitInterval × unitInterval, Circle))
    (p : unitInterval → unitInterval × unitInterval) (hp : Continuous p) :=
  F.comp (⟨p,hp⟩ : C(unitInterval, unitInterval × unitInterval))

theorem square_angleChange (F : C(unitInterval × unitInterval, Circle)) :
    angleChange (along F (fun t => (t,0)) (by fun_prop)) -
    angleChange (along F (fun t => (t,1)) (by fun_prop)) +
    (angleChange (along F (fun t => (1,t)) (by fun_prop)) -
     angleChange (along F (fun t => (0,t)) (by fun_prop))) = 0 := by
  let γ := along F (fun t => (0,t)) (by fun_prop)
  have h₀ : ∀ t, F (0,t) = Circle.exp (angleLift γ t) := fun t =>
    (congrFun (lift_lifts γ) t).symm
  let Θ := Circle.isCoveringMap_exp.liftHomotopy F (angleLift γ) h₀
  have hΘ : ∀ z, Circle.exp (Θ z) = F z := fun z =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts F (angleLift γ) h₀) z
  have hedge (p : unitInterval → unitInterval × unitInterval) (hp : Continuous p) :
      angleChange (along F p hp) = Θ (p 1) - Θ (p 0) :=
    angleChange_of_lift _ (Θ.comp ⟨p,hp⟩) fun t => hΘ (p t)
  simp only [hedge]
  ring

theorem angleChange_homotopy (F : C(unitInterval × unitInterval, Circle))
    (h : ∀ t, F (t,0) = F (t,1)) :
    angleChange (along F (fun t => (1,t)) (by fun_prop)) =
    angleChange (along F (fun t => (0,t)) (by fun_prop)) := by
  have he : along F (fun t => (t,0)) (by fun_prop) =
      along F (fun t => (t,1)) (by fun_prop) := ContinuousMap.ext h
  have hh := square_angleChange F
  rw [he, sub_self, zero_add, sub_eq_zero] at hh
  exact hh

theorem angleChange_mul (γ η : C(unitInterval, Circle)) :
    angleChange (γ * η) = angleChange γ + angleChange η := by
  rw [angleChange_of_lift _ (angleLift γ + angleLift η)]
  · simp [angleChange]
    ring
  · intro t
    change Circle.exp (angleLift γ t + angleLift η t) = γ t * η t
    rw [Circle.exp_add]
    exact congrArg₂ (· * ·) (congrFun (lift_lifts γ) t) (congrFun (lift_lifts η) t)

theorem angleChange_model (k : ℤ) (a : ℝ) :
    angleChange (⟨fun t => Circle.exp (a + k * (2 * Real.pi) * (t : ℝ)), by fun_prop⟩ :
      C(unitInterval, Circle)) = k * (2 * Real.pi) := by
  rw [angleChange_of_lift _ (⟨fun t => a + k * (2 * Real.pi) * (t : ℝ), by fun_prop⟩ :
    C(unitInterval, ℝ)) (fun _ => rfl)]
  simp

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def hessTerm (q : ℝ) (d : V) : V →L[ℝ] V :=
  (-q / ‖d‖^3) • ContinuousLinearMap.id ℝ V +
  ((3*q / ‖d‖^5) • innerSL ℝ d).smulRight d

theorem force_derivative (q : ℝ) {a x : V} (hne : x ≠ a) :
    HasFDerivAt (fun y : V => (-q / ‖y-a‖^3) • (y-a)) (hessTerm q (x-a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hd := (norm_sub_derivative hne).pow 3
  have hs := ((hasDerivAt_inv (pow_ne_zero 3 hn)).comp_hasFDerivAt x hd).const_mul (-q)
  have hcoef : HasFDerivAt (fun y : V => -q / ‖y-a‖^3)
      ((3*q / ‖x-a‖^5) • innerSL ℝ (x-a)) x := by
    convert! hs using 1
    ext v
    simp [smul_smul, smul_eq_mul]
    field_simp [hn]
    ring_nf
    simp
  exact hcoef.smul ((hasFDerivAt_id x).sub_const a)

end

theorem potential_hessian (q : Fin n → ℝ) (a : Fin n → E) {x : E} (hx : x ∉ Set.range a)
    (v w : E) : iteratedFDeriv ℝ 2 (potential q a) x ![v,w] =
      ∑ i, ((-q i / ‖x-a i‖^3) * ⟪v,w⟫_ℝ +
        (3*q i / ‖x-a i‖^5) * ⟪x-a i,v⟫_ℝ * ⟪x-a i,w⟫_ℝ) := by
  let F (y : E) := ∑ i, (-q i / ‖y-a i‖^3) • (y-a i)
  have hd : HasFDerivAt F (∑ i, hessTerm (q i) (x-a i)) x :=
    HasFDerivAt.fun_sum fun i _ => force_derivative (q i) (fun h => hx ⟨i,h.symm⟩)
  let D := (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hloc : fderiv ℝ (potential q a) =ᶠ[𝓝 x] D ∘ F := by
    filter_upwards [(Set.finite_range a).isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact (potential_gradient q a y hy).hasFDerivAt.fderiv
  have hb := (D.hasFDerivAt.comp x hd).congr_of_eventuallyEq hloc
  rw [iteratedFDeriv_two_apply, hb.fderiv]
  simp [D, hessTerm, toDual_apply_apply, inner_sub_left, mul_assoc]

theorem planar_hessian_nondegenerate (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : x ∉ Set.range a) (hP : x ∈ affineSpan ℝ (Set.range a))
    (hnd : HasNondegenerateHessianAt (potential q a) x)
    (v : E) (hv : v ∈ (affineSpan ℝ (Set.range a)).direction) (hne : v ≠ 0) :
    ∃ w ∈ (affineSpan ℝ (Set.range a)).direction,
      iteratedFDeriv ℝ 2 (potential q a) x ![v,w] ≠ 0 := by
  let P := affineSpan ℝ (Set.range a)
  obtain ⟨u, hu⟩ := hnd v hne
  obtain ⟨w, hw, z₀, hn, rfl⟩ := P.direction.exists_add_mem_mem_orthogonal u
  refine ⟨w, hw, fun h => hu ?_⟩
  have hn1 : ⟪v,z₀⟫_ℝ = 0 := hn v hv
  have hn2 (i : Fin n) : ⟪x-a i,z₀⟫_ℝ = 0 := hn _ (P.vsub_mem_direction hP
    (subset_affineSpan ℝ _ (Set.mem_range_self i)))
  simpa only [potential_hessian q a hx, inner_add_right, hn1, hn2, add_zero] using h

theorem localMinOn_of_hessian_lower_bound {f : E → ℝ} {x : E} {P : AffineSubspace ℝ E}
    (hx : x ∈ P) (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hz : fderiv ℝ f x = 0)
    {H : E →L[ℝ] (E →L[ℝ] ℝ)} (hh : HasFDerivAt (fderiv ℝ f) H x)
    {c : ℝ} (hc : 0 < c) (hpos : ∀ v ∈ P.direction, c * ‖v‖^2 ≤ H v v) :
    IsLocalMinOn f P x := by
  have hr : ∀ᶠ y in 𝓝 x, y ∈ P → 0 ≤ fderiv ℝ f y (y-x) := by
    filter_upwards [hh.isLittleO.bound hc] with y h hy
    simp only [hz, sub_zero] at h
    let d := y-x
    have hq := hpos d (P.vsub_mem_direction hy hx)
    have hle := (fderiv ℝ f y - H d).le_opNorm d
    have habs := (abs_le.mp (show |(fderiv ℝ f y - H d) d| ≤ _ from hle)).1
    change -_ ≤ fderiv ℝ f y d - H d d at habs
    have hmul := mul_le_mul_of_nonneg_right h (norm_nonneg d)
    change 0 ≤ fderiv ℝ f y d
    change ‖fderiv ℝ f y - H d‖ * ‖d‖ ≤ c * ‖d‖ * ‖d‖ at hmul
    nlinarith
  obtain ⟨r,hr0,hball⟩ := Metric.mem_nhds_iff.mp (hd.and hr)
  apply Filter.mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hr0))
  rintro y ⟨hyP,hy⟩
  let L := AffineMap.lineMap (k := ℝ) x y
  have hL (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : L t ∈ Metric.ball x r :=
    (convex_ball x r).lineMap_mem (Metric.mem_ball_self hr0) hy ht
  have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (f ∘ L) (fderiv ℝ f (L t) (y-x)) t :=
    (hball (hL t ht)).1.hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope (f ∘ L)
    (fun t => fderiv ℝ f (L t) (y-x)) zero_lt_one
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => hder t (Ioo_subset_Icc_self ht))
  have hp := (hball (hL t (Ioo_subset_Icc_self ht))).2 (AffineMap.lineMap_mem t hx hyP)
  have hdiff : L t - x = t • (y-x) := by simp [L, AffineMap.lineMap_apply_module']
  rw [hdiff, map_smul, smul_eq_mul] at hp
  have hs := nonneg_of_mul_nonneg_right hp ht.1
  rw [h] at hs
  simpa [L, Function.comp_def, sub_nonneg] using hs

theorem positive_coercive (K : Submodule ℝ E) (H : E →L[ℝ] (E →L[ℝ] ℝ))
    (hp : ∀ v ∈ K, v ≠ 0 → 0 < H v v) :
    ∃ c > (0 : ℝ), ∀ v ∈ K, c * ‖v‖^2 ≤ H v v := by
  let S := Metric.sphere (0:E) 1 ∩ (K : Set E)
  have hK : IsCompact S := (isCompact_sphere (0:E) 1).inter_right K.closed_of_finiteDimensional
  have hcont : Continuous (fun v : E => H v v) := by fun_prop
  obtain ⟨c,hc,hlow⟩ := hK.exists_forall_le' hcont.continuousOn
    (a := 0) (fun v hv => hp v hv.2 (fun h => by
      have hn : ‖v‖ = 1 := by simpa using hv.1
      simp [h] at hn))
  refine ⟨c,hc,fun v hv => ?_⟩
  by_cases hv0 : v = 0
  · simp [hv0]
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ S := ⟨by simpa [u] using norm_smul_inv_norm (𝕜 := ℝ) hv0, K.smul_mem _ hv⟩
  have heq : ‖v‖ • u = v := by simp [u, smul_smul, norm_ne_zero_iff.mpr hv0]
  calc
    c * ‖v‖^2 ≤ H u u * ‖v‖^2 := by gcongr; exact hlow u hu
    _ = H (‖v‖ • u) (‖v‖ • u) := by simp [smul_eq_mul]; ring
    _ = H v v := by rw [heq]

theorem planar_min_of_positive_hessian (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : x ∈ equilibria q a) (hP : x ∈ affineSpan ℝ (Set.range a))
    (hp : ∀ v ∈ (affineSpan ℝ (Set.range a)).direction, v ≠ 0 →
      0 < iteratedFDeriv ℝ 2 (potential q a) x ![v,v]) :
    IsLocalMinOn (potential q a) (affineSpan ℝ (Set.range a) : Set E) x := by
  let H := fderiv ℝ (fderiv ℝ (potential q a)) x
  obtain ⟨c,hc,hpos⟩ := positive_coercive (affineSpan ℝ (Set.range a)).direction H
    (by simpa [H, iteratedFDeriv_two_apply] using hp)
  have hs : ContDiffAt ℝ 2 (potential q a) x := by
    apply ContDiffAt.sum
    intro i _
    exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const
      (fun h => hx.1 ⟨i, h.symm⟩)) (dist_ne_zero.mpr fun h => hx.1 ⟨i,h.symm⟩)
  apply localMinOn_of_hessian_lower_bound hP _ _ _ hc hpos
  · filter_upwards [(Set.finite_range a).isClosed.isOpen_compl.mem_nhds hx.1] with y hy
    exact (potential_gradient q a y hy).differentiableAt
  · exact (toDual ℝ E).symm.injective (by simpa [gradient] using hx.2)
  · exact (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt

noncomputable def direction {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) (h : ∀ x, f x ≠ 0) :
    C(X, Circle) where
  toFun x := ⟨f x / (‖f x‖ : ℂ), mem_sphere_zero_iff_norm.mpr
    (by simp [norm_ne_zero_iff.mpr (h x)])⟩
  continuous_toFun := Continuous.subtype_mk (f.continuous.div (by fun_prop)
    (fun x => by simpa using norm_ne_zero_iff.mpr (h x))) _

theorem angleChange_perturbation (f g : C(unitInterval, ℂ)) (hf : f 0 = f 1) (hg : g 0 = g 1)
    (h : ∀ t, ‖g t - f t‖ < ‖f t‖) (hf0 : ∀ t, f t ≠ 0) (hg0 : ∀ t, g t ≠ 0) :
    angleChange (direction g hg0) = angleChange (direction f hf0) := by
  let L : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun z => f z.2 + (z.1 : ℝ) • (g z.2 - f z.2), by fun_prop⟩
  have hL (z : unitInterval × unitInterval) : L z ≠ 0 := by
    have hmul : ‖(z.1 : ℝ) • (g z.2 - f z.2)‖ < ‖f z.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg z.1.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) z.1.2.2).trans_lt (h z.2)
    intro hz
    have heq : f z.2 = -((z.1 : ℝ) • (g z.2 - f z.2)) := eq_neg_of_add_eq_zero_left hz
    exact (ne_of_lt hmul) (by simpa using (congrArg norm heq).symm)
  let F := direction L hL
  have hclosed (t : unitInterval) : F (t,0) = F (t,1) := by
    apply Circle.ext
    apply congrArg (fun z : ℂ => z / (‖z‖ : ℂ))
    change f 0 + _ • (g 0 - f 0) = f 1 + _ • (g 1 - f 1)
    rw [hf, hg]
  have h₁ : along F (fun t => (1,t)) (by fun_prop) = direction g hg0 := by
    ext t : 2
    apply congrArg (fun z : ℂ => z / (‖z‖ : ℂ))
    change f t + (1 : ℝ) • (g t - f t) = g t
    simp
  have h₀ : along F (fun t => (0,t)) (by fun_prop) = direction f hf0 := by
    ext t : 2
    apply congrArg (fun z : ℂ => z / (‖z‖ : ℂ))
    change f t + (0 : ℝ) • (g t - f t) = f t
    simp
  simpa only [h₀,h₁] using angleChange_homotopy F hclosed

noncomputable def modelLoop (c : ℂ) (k : ℤ) : C(unitInterval, ℂ) :=
  ⟨fun t => c * ((Circle.exp (k * (2 * Real.pi) * (t : ℝ))) : ℂ), by fun_prop⟩

theorem modelLoop_ne_zero {c : ℂ} (hc : c ≠ 0) (k : ℤ) : ∀ t, modelLoop c k t ≠ 0 :=
  fun _ => mul_ne_zero hc (Circle.coe_ne_zero _)

theorem modelLoop_closed (c : ℂ) (k : ℤ) : modelLoop c k 0 = modelLoop c k 1 := by
  change c * ↑(Circle.exp (_ * (0:ℝ))) = c * ↑(Circle.exp (_ * (1:ℝ)))
  rw [mul_zero, mul_one, Circle.exp_int_mul_two_pi, Circle.exp_zero]

theorem modelLoop_angleChange {c : ℂ} (hc : c ≠ 0) (k : ℤ) :
    angleChange (direction (modelLoop c k) (modelLoop_ne_zero hc k)) = k * (2 * Real.pi) := by
  let c₀ : Circle := ⟨c / (‖c‖ : ℂ), mem_sphere_zero_iff_norm.mpr
    (by simp [norm_ne_zero_iff.mpr hc])⟩
  let a := (c₀ : ℂ).arg
  convert angleChange_model k a using 2
  apply ContinuousMap.ext
  intro t
  apply Circle.ext
  change (c * ↑(Circle.exp _) / ↑‖c * ↑(Circle.exp _)‖ : ℂ) =
    ↑(Circle.exp (a + _))
  rw [norm_mul, Circle.norm_coe, mul_one, Circle.exp_add, Circle.coe_mul,
    show Circle.exp a = c₀ from Circle.exp_arg c₀]
  change _ = (c / (‖c‖ : ℂ)) * _
  ring

theorem angleChange_of_dominant_mode (g : C(unitInterval, ℂ)) (hg : g 0 = g 1)
    {c : ℂ} (hc : c ≠ 0) (k : ℤ) (hg0 : ∀ t, g t ≠ 0)
    (h : ∀ t, ‖g t - modelLoop c k t‖ < ‖modelLoop c k t‖) :
    angleChange (direction g hg0) = k * (2 * Real.pi) :=
  (angleChange_perturbation _ _ (modelLoop_closed c k) hg h _ hg0).trans
    (modelLoop_angleChange hc k)

variable [NeZero n]
def Flat (a : Fin n → E) := Module.finrank ℝ (affineSpan ℝ (range a)).direction = 2

noncomputable def planeAxes (a : Fin n → E) (ha : Flat a) :
    ℂ ≃ₗᵢ[ℝ] (affineSpan ℝ (Set.range a)).direction := by
  let K := (affineSpan ℝ (Set.range a)).direction
  have hr : Module.finrank ℝ K = 2 := ha
  exact Complex.isometryOfOrthonormal ((stdOrthonormalBasis ℝ K).reindex (finCongr hr))

noncomputable def planePoint (a : Fin n → E) (ha : Flat a) (z : ℂ) : E :=
  (planeAxes a ha z : E) + a 0

theorem range_planePoint (a : Fin n → E) (ha : Flat a) :
    Set.range (planePoint a ha) = (affineSpan ℝ (Set.range a) : Set E) := by
  let P := affineSpan ℝ (Set.range a)
  have h₀ : a 0 ∈ P := subset_affineSpan ℝ _ (Set.mem_range_self _)
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact AffineSubspace.vadd_mem_of_mem_direction (planeAxes a ha z).2 h₀
  · intro hx
    let d : P.direction := ⟨x-a 0,P.vsub_mem_direction hx h₀⟩
    refine ⟨(planeAxes a ha).symm d, ?_⟩
    simp [planePoint, d]

theorem planePoint_isometry (a : Fin n → E) (ha : Flat a) :
    Isometry (planePoint a ha) := by
  apply Isometry.of_dist_eq
  intro z w
  rw [planePoint, planePoint, dist_add_right]
  exact (planeAxes a ha).dist_map z w

theorem planar_quadratic_definite {A B C : ℝ} (hd : 0 < A*C-B^2) :
    (∀ x y : ℝ, (x,y) ≠ (0,0) → 0 < A*x^2 + 2*B*x*y + C*y^2) ∨
    (∀ x y : ℝ, (x,y) ≠ (0,0) → A*x^2 + 2*B*x*y + C*y^2 < 0) := by
  have hA : A ≠ 0 := by intro h; rw [h] at hd; nlinarith [sq_nonneg B]
  have hmul (x y : ℝ) (hne : (x,y) ≠ (0,0)) :
      0 < A * (A*x^2 + 2*B*x*y + C*y^2) := by
    have he : A*(A*x^2 + 2*B*x*y+C*y^2) = (A*x+B*y)^2 + (A*C-B^2)*y^2 := by ring
    rw [he]
    by_cases hy : y = 0
    · subst y
      have hx : x ≠ 0 := fun h => hne (by simp [h])
      simpa using sq_pos_of_ne_zero (mul_ne_zero hA hx)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))
  rcases lt_or_gt_of_ne hA with hn | hp
  · exact Or.inr fun x y h => neg_of_mul_pos_right (hmul x y h) hn.le
  · exact Or.inl fun x y h => pos_of_mul_pos_right (hmul x y h) hp.le

omit [NeZero n] in
theorem planar_extr_of_definite_hessian (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : x ∈ equilibria q a) (hP : x ∈ affineSpan ℝ (Set.range a))
    (hp : (∀ v ∈ (affineSpan ℝ (Set.range a)).direction, v ≠ 0 →
          0 < iteratedFDeriv ℝ 2 (potential q a) x ![v,v]) ∨
      (∀ v ∈ (affineSpan ℝ (Set.range a)).direction, v ≠ 0 →
          iteratedFDeriv ℝ 2 (potential q a) x ![v,v] < 0)) :
    IsLocalExtrOn (potential q a) (affineSpan ℝ (Set.range a) : Set E) x := by
  rcases hp with h | h
  · exact Or.inl (planar_min_of_positive_hessian q a hx hP h)
  have heq : potential (-q) a = -(potential q a) := by
    funext y
    simp only [potential, Pi.neg_apply, neg_div, Finset.sum_neg_distrib]
  have hx' : x ∈ equilibria (-q) a := by
    refine ⟨hx.1, ?_⟩
    have hz := hx.2
    change gradient (potential q a) x = 0 at hz
    change gradient (potential (-q) a) x = 0
    simpa [heq, gradient, fderiv_neg] using congrArg Neg.neg hz
  apply Or.inr
  have hm := planar_min_of_positive_hessian (-q) a hx' hP (by
    intro v hv hv0
    simpa [heq, iteratedFDeriv_neg_apply] using h v hv hv0)
  change IsLocalMaxOn (potential q a) _ x
  simpa [heq] using hm.neg

theorem translated_model_angleChange (b c : ℂ) (k : ℤ) (h : ‖b‖ < ‖c‖) :
    let g := ContinuousMap.const unitInterval b + modelLoop c k
    ∃ hg : ∀ t, g t ≠ 0, angleChange (direction g hg) = k * (2 * Real.pi) := by
  intro g
  have hr (t : unitInterval) : ‖modelLoop c k t‖ = ‖c‖ := by
    change ‖c * ((Circle.exp _) : ℂ)‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one]
  have hg (t : unitInterval) : g t ≠ 0 := by
    intro hz
    have he : b = -modelLoop c k t := eq_neg_of_add_eq_zero_left hz
    have hh := congrArg norm he
    rw [norm_neg,hr] at hh
    exact h.ne hh
  refine ⟨hg, angleChange_of_dominant_mode g ?_ (norm_pos_iff.mp ((norm_nonneg _).trans_lt h))
    k hg ?_⟩
  · change b + modelLoop c k 0 = b + modelLoop c k 1
    rw [modelLoop_closed]
  · intro t
    change ‖b + modelLoop c k t - modelLoop c k t‖ < _
    simpa only [add_sub_cancel_right, hr] using h

noncomputable def siteCoordinate (a : Fin n → E) (ha : Flat a) (i : Fin n) : ℂ :=
  (planeAxes a ha).symm ⟨a i-a 0,
    (affineSpan ℝ (Set.range a)).vsub_mem_direction (subset_affineSpan ℝ _ (Set.mem_range_self i))
      (subset_affineSpan ℝ _ (Set.mem_range_self 0))⟩

theorem planePoint_site (a : Fin n → E) (ha : Flat a) (i : Fin n) :
    planePoint a ha (siteCoordinate a ha i) = a i := by
  simp [planePoint, siteCoordinate]

theorem plane_force (q : Fin n → ℝ) (a : Fin n → E) (ha : Flat a) (z : ℂ) :
    (planeAxes a ha (∑ i, (-q i / ‖z-siteCoordinate a ha i‖^3) • (z-siteCoordinate a ha i)) : E) =
    ∑ i, (-q i / ‖planePoint a ha z-a i‖^3) • (planePoint a ha z-a i) := by
  rw [map_sum]
  simp only [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hdiff : (planeAxes a ha (z-siteCoordinate a ha i) : E) = planePoint a ha z-a i := by
    simp [planePoint, siteCoordinate, map_sub]
    abel
  have hd : ‖z-siteCoordinate a ha i‖ = ‖planePoint a ha z-a i‖ := by
    rw [← hdiff]
    exact ((planeAxes a ha).norm_map _).symm
  rw [map_smul, Submodule.coe_smul, hd, hdiff]

theorem plane_equilibrium_iff (q : Fin n → ℝ) (a : Fin n → E) (ha : Flat a)
    (z : ℂ) : planePoint a ha z ∈ equilibria q a ↔ z ∉ Set.range (siteCoordinate a ha) ∧
    (∑ i, (-q i / ‖z-siteCoordinate a ha i‖^3) • (z-siteCoordinate a ha i)) = 0 := by
  rw [mem_equilibria_iff, ← plane_force]
  have hs : planePoint a ha z ∈ Set.range a ↔ z ∈ Set.range (siteCoordinate a ha) := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,(planePoint_isometry a ha).injective ((planePoint_site a ha i).trans hi)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,(planePoint_site a ha i).symm⟩
  rw [hs]
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply (planeAxes a ha).injective
    apply Subtype.ext
    simpa only [map_zero, Submodule.coe_zero] using h
  · intro h
    rw [h, map_zero, Submodule.coe_zero]

omit [NeZero n] in
theorem planar_extr_of_positive_det (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : x ∈ equilibria q a) (hP : x ∈ affineSpan ℝ (Set.range a)) (u v : E)
    (hspan : ∀ w ∈ (affineSpan ℝ (Set.range a)).direction, ∃ s t : ℝ, w = s • u + t • v)
    (hdet : 0 <
      iteratedFDeriv ℝ 2 (potential q a) x ![u,u] * iteratedFDeriv ℝ 2 (potential q a) x ![v,v] -
        (iteratedFDeriv ℝ 2 (potential q a) x ![u,v])^2) :
    IsLocalExtrOn (potential q a) (affineSpan ℝ (Set.range a) : Set E) x := by
  let H := fderiv ℝ (fderiv ℝ (potential q a)) x
  have symm' : iteratedFDeriv ℝ 2 (potential q a) x ![v,u] =
      iteratedFDeriv ℝ 2 (potential q a) x ![u,v] := by
    rw [potential_hessian q a hx.1, potential_hessian q a hx.1]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm v u]
    ring
  have symm : H v u = H u v := by simpa [H, iteratedFDeriv_two_apply] using symm'
  have hp : 0 < H u u * H v v - (H u v)^2 := by
    simpa [H, iteratedFDeriv_two_apply] using hdet
  have quad (s t : ℝ) :
      H (s • u + t • v) (s • u + t • v) =
        H u u * s^2 + 2 * H u v * s*t + H v v * t^2 := by
    simp [map_add, map_smul, smul_eq_mul, symm]
    ring
  apply planar_extr_of_definite_hessian q a hx hP
  rcases planar_quadratic_definite hp with hd | hd
  · left
    intro w hw hw0
    obtain ⟨s,t,rfl⟩ := hspan w hw
    have hn : (s,t) ≠ (0,0) := by rintro h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; simp at hw0
    have hval := hd s t hn
    rw [← quad] at hval
    simpa [H, iteratedFDeriv_two_apply] using hval
  · right
    intro w hw hw0
    obtain ⟨s,t,rfl⟩ := hspan w hw
    have hn : (s,t) ≠ (0,0) := by rintro h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; simp at hw0
    have hval := hd s t hn
    rw [← quad] at hval
    simpa [H, iteratedFDeriv_two_apply] using hval

theorem complex_linear_decomposition (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z = ((L 1 - Complex.I * L Complex.I)/2)*z +
      ((L 1 + Complex.I * L Complex.I)/2)*(starRingEnd ℂ z) := by
  have he : z = z.re • (1:ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [he, map_add, map_smul, map_smul]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem complex_linear_determinant (u v : ℂ) :
    ‖(u - Complex.I * v)/2‖^2 - ‖(u + Complex.I * v)/2‖^2 =
      u.re*v.im - u.im*v.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem chart_linearization (q : Fin n → ℝ) (a : Fin n → E) (ha : Flat a)
    {z : ℂ} (hz : planePoint a ha z ∈ equilibria q a)
    (hnd : HasNondegenerateHessianAt (potential q a) (planePoint a ha z)) :
    ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => ∑ i, (-q i / ‖w-siteCoordinate a ha i‖^3) • (w-siteCoordinate a ha i)) L z ∧
      let D := (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re
      D ≠ 0 ∧ (0 < D → IsLocalExtrOn (potential q a) (affineSpan ℝ (Set.range a) : Set E)
        (planePoint a ha z)) := by
  let s := siteCoordinate a ha
  let x := planePoint a ha z
  let T := planeAxes a ha
  let L := ∑ i, hessTerm (q i) (z-s i)
  have hp : x ∈ affineSpan ℝ (Set.range a) := by
    change x ∈ (affineSpan ℝ (Set.range a) : Set E)
    rw [← range_planePoint _ ha]
    exact ⟨z,rfl⟩
  have hsrc := ((plane_equilibrium_iff q a ha z).mp hz).1
  refine ⟨L, HasFDerivAt.fun_sum (fun i _ => force_derivative (q i) (fun e => hsrc ⟨i,e.symm⟩)),?_⟩
  have hT (u v : ℂ) : ⟪(T u : E),(T v : E)⟫_ℝ = ⟪u,v⟫_ℝ := T.inner_map_map u v
  have hx (i : Fin n) : planePoint a ha z-a i = (T (z-s i) : E) := by
    simp [planePoint,T,s,siteCoordinate,map_sub]
    abel
  have hbil (u v : ℂ) :
      iteratedFDeriv ℝ 2 (potential q a) x ![(T u : E),(T v : E)] = ⟪L u,v⟫_ℝ := by
    rw [potential_hessian _ _ hz.1]
    simp only [L,sum_apply, sum_inner, hx, hT,
      show ∀ w : ℂ, ‖(T w : E)‖ = ‖w‖ from T.norm_map]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hessTerm,add_apply,smul_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
      inner_add_left,real_inner_smul_left,smul_eq_mul,mul_assoc]
  have hs (u v : ℂ) : ⟪L u,v⟫_ℝ = ⟪L v,u⟫_ℝ := by
    rw [← hbil,← hbil,potential_hessian _ _ hz.1,potential_hessian _ _ hz.1]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (T u : E) (T v : E)]
    ring
  have hinj {w : ℂ} (hw : L w = 0) : w = 0 := by
    by_contra h
    have htw : (T w : E) ≠ 0 := by
      intro he
      apply h
      exact T.injective (Subtype.ext (he.trans (by simp)))
    obtain ⟨v,hv,hv'⟩ := planar_hessian_nondegenerate _ _ hz.1 hp hnd _ (T w).2 htw
    let v' := T.symm ⟨v,hv⟩
    have hV : (T v' : E) = v := by simp [v']
    exact hv' (by rw [← hV,hbil,hw,inner_zero_left])
  have hsym : (L 1).im = (L Complex.I).re := by simpa [Complex.inner] using hs 1 Complex.I
  have hrep (w : ℂ) : w = w.re • (1:ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  constructor
  · intro he
    have hcol : L 1 ≠ 0 := fun h => one_ne_zero (hinj h)
    have hkernel (u v : ℝ) (h : u • L 1 + v • L Complex.I = 0) : u = 0 ∧ v = 0 := by
      have H := hinj (w := u • 1 + v • Complex.I) (by simpa only [map_add,map_smul] using h)
      exact ⟨by simpa using congrArg Complex.re H, by simpa using congrArg Complex.im H⟩
    have h1 := hkernel (-(L Complex.I).re) (L 1).re (by
      apply Complex.ext <;> simp <;> nlinarith only [he])
    have h2 := hkernel (-(L Complex.I).im) (L 1).im (by
      apply Complex.ext <;> simp <;> nlinarith only [he])
    exact hcol (Complex.ext (by simpa using h1.2) (by simpa using h2.2))
  · intro hd
    apply planar_extr_of_positive_det q a hz hp (T 1) (T Complex.I)
    · intro w hw
      let v := T.symm ⟨w,hw⟩
      refine ⟨v.re,v.im,?_⟩
      have he := congrArg (fun y : ℂ => (T y : E)) (hrep v)
      simpa only [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul,v,
        LinearIsometryEquiv.apply_symm_apply] using he
    · rw [hbil,hbil,hbil]
      simpa [Complex.inner,hsym,pow_two] using hd

end MaxwellIndexCount

end

section

namespace MaxwellIndexCount
variable {n : ℕ}

open Arxiv.«2607.27197» Filter Set InnerProductSpace
open scoped BigOperators Topology unitInterval RealInnerProductSpace

noncomputable def regularForce (q : Fin n → ℝ) (s : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∑ i, ((-q i) * ∏ j ∈ Finset.univ.erase i, ‖z-s j‖^3) • (z-s i)

theorem regularForce_continuous (q : Fin n → ℝ) (s : Fin n → ℂ) :
    Continuous (regularForce q s) := by
  unfold regularForce
  fun_prop

theorem regularForce_off_sites (q : Fin n → ℝ) (s : Fin n → ℂ) {z : ℂ}
    (hz : z ∉ range s) :
    regularForce q s z = (∏ j, ‖z-s j‖^3) •
      ∑ i, (-q i / ‖z-s i‖^3) • (z-s i) := by
  rw [regularForce, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i), smul_smul]
  congr 1
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hz ⟨i,h.symm⟩)
  field_simp [hn]

theorem regularForce_site (q : Fin n → ℝ) (s : Fin n → ℂ) (i : Fin n) :
    regularForce q s (s i) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = i
  · simp [hj]
  · have he : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ _⟩
    have hh : (∏ k ∈ Finset.univ.erase j, ‖s i - s k‖^3) = 0 :=
      Finset.prod_eq_zero he (by simp)
    simp [hh]

variable [NeZero n]
theorem regularForce_zero_iff (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3))
    (ha : Flat a) (z : ℂ) :
    regularForce q (siteCoordinate a ha) z = 0 ↔
      z ∈ range (siteCoordinate a ha) ∨ planePoint a ha z ∈ equilibria q a := by
  by_cases hz : z ∈ range (siteCoordinate a ha)
  · obtain ⟨i,rfl⟩ := hz
    simp [regularForce_site]
  · rw [regularForce_off_sites _ _ hz, plane_equilibrium_iff, or_iff_right hz,
      and_iff_right hz, smul_eq_zero, or_iff_right]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hz ⟨i,h.symm⟩))

theorem normCube_deriv_zero (b : ℂ) :
    HasFDerivAt (𝕜 := ℝ) (fun z : ℂ => ‖z-b‖^3) 0 b := by
  rw [hasFDerivAt_iff_isLittleO]
  simp only [sub_self, norm_zero, zero_pow (by decide : 3 ≠ 0), sub_zero,
    zero_apply]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have h : ContinuousAt (fun z : ℂ => ‖z-b‖^2) b := by fun_prop
  filter_upwards [h.eventually_lt (g := fun _ => ε) continuousAt_const (by simpa using hε)] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_succ]
  exact mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)

omit [NeZero n] in
theorem regularForce_hasFDerivAt_site (q : Fin n → ℝ) (s : Fin n → ℂ)
    (hs : Function.Injective s) (i : Fin n) :
    HasFDerivAt (regularForce q s)
      (((-q i) * ∏ j ∈ Finset.univ.erase i, ‖s i - s j‖^3) • ContinuousLinearMap.id ℝ ℂ)
      (s i) := by
  classical
  let f (j : Fin n) (z : ℂ) := ((-q j) * ∏ k ∈ Finset.univ.erase j, ‖z-s k‖^3) • (z-s j)
  have own : HasFDerivAt (f i)
      (((-q i) * ∏ j ∈ Finset.univ.erase i, ‖s i - s j‖^3) • ContinuousLinearMap.id ℝ ℂ)
      (s i) := by
    have hc : DifferentiableAt ℝ (fun z : ℂ => (-q i) * ∏ j ∈ Finset.univ.erase i,
        ‖z-s j‖^3) (s i) := by
      apply DifferentiableAt.const_mul
      apply HasFDerivAt.differentiableAt
      apply HasFDerivAt.finsetProd
      intro j hj
      exact (((differentiableAt_id.sub_const _).norm ℝ
        (sub_ne_zero.mpr (hs.ne (Finset.ne_of_mem_erase hj).symm))).pow 3).hasFDerivAt
    simpa only [f,id_eq, sub_self, ContinuousLinearMap.smulRight_zero, add_zero] using hc.hasFDerivAt.fun_smul ((hasFDerivAt_id (𝕜 := ℝ) (s i)).sub_const (s i))
  have other (j : Fin n) (hj : j ≠ i) : HasFDerivAt (𝕜 := ℝ) (f j) 0 (s i) := by
    let B := (Finset.univ.erase j).erase i
    have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ _⟩
    let g (z : ℂ) := ((-q j) * ∏ k ∈ B, ‖z-s k‖^3) • (z-s j)
    have hg : DifferentiableAt ℝ g (s i) := by
      unfold g
      apply DifferentiableAt.smul (c := fun z : ℂ => (-q j) * ∏ k ∈ B, ‖z-s k‖^3) (f := fun z : ℂ => z-s j) _ (differentiableAt_id.sub_const (s j))
      apply DifferentiableAt.const_mul
      apply HasFDerivAt.differentiableAt
      apply HasFDerivAt.finsetProd
      intro k hk
      exact (((differentiableAt_id.sub_const _).norm ℝ
        (sub_ne_zero.mpr (hs.ne (Finset.ne_of_mem_erase hk).symm))).pow 3).hasFDerivAt
    have he : f j = fun z => ‖z-s i‖^3 • g z := by
      funext z
      simp only [f,g,B]
      rw [← Finset.prod_erase_mul _ _ hi, smul_smul]
      congr 1
      ring
    rw [he]
    simpa only [sub_self,norm_zero,zero_pow (by decide : 3 ≠ 0),zero_smul,ContinuousLinearMap.zero_smulRight,add_zero,zero_add] using (normCube_deriv_zero (s i)).fun_smul hg.hasFDerivAt
  have h := own.add (HasFDerivAt.fun_sum (u := Finset.univ.erase i)
    (fun j hj => other j (Finset.ne_of_mem_erase hj)))
  have he : regularForce q s = (f i + fun z => ∑ j ∈ Finset.univ.erase i, f j z) := by
    funext z
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [he]
  simpa only [Finset.sum_const_zero,add_zero] using h

theorem remove_halfPlane_zeros (B : Finset ℂ) (F : C(ℂ,ℂ))
    (hzero : ∀ z, F z = 0 → z ∈ B)
    (hhalf : ∀ b ∈ B, ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ z in 𝓝 b, 0 ≤ ⟪c,F z⟫_ℝ) :
    ∃ G : C(ℂ,ℂ), (∀ z, G z ≠ 0) ∧ ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → G z = F z := by
  classical
  induction B using Finset.induction_on generalizing F with
  | empty =>
    exact ⟨F,fun z hz => Finset.notMem_empty z (hzero z hz),0,fun _ _ => rfl⟩
  | @insert b B hb ih =>
    obtain ⟨c,hc,hh⟩ := hhalf b (Finset.mem_insert_self b B)
    have havoid : ∀ᶠ z in 𝓝 b, z ∉ B :=
      B.finite_toSet.isClosed.isOpen_compl.mem_nhds hb
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hh.and havoid)
    let ρ (z : ℂ) := max 0 (r/2-dist z b)
    let F' : C(ℂ,ℂ) := ⟨fun z => F z + ρ z • c, by dsimp [ρ]; fun_prop⟩
    have houter {z : ℂ} (hz : r/2 ≤ dist z b) : F' z = F z := by
      change F z + max 0 (r/2-dist z b) • c = F z
      rw [max_eq_left (sub_nonpos.mpr hz), zero_smul, add_zero]
    have hzero' (z : ℂ) (hz : F' z = 0) : z ∈ B := by
      by_cases h : r/2 ≤ dist z b
      · rw [houter h] at hz
        rcases Finset.mem_insert.mp (hzero z hz) with rfl | hm
        · simp at h
          linarith
        · exact hm
      · have ht := lt_of_not_ge h
        have hinner := (hball (Metric.mem_ball.mpr (lt_trans ht (by linarith)))).1
        have hρ : 0 < ρ z := lt_of_lt_of_le (sub_pos.mpr ht) (le_max_right _ _)
        have hp := mul_pos hρ (real_inner_self_pos.mpr hc)
        change F z + ρ z • c = 0 at hz
        have he := congrArg (fun w : ℂ => ⟪c,w⟫_ℝ) hz
        simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at he
        linarith
    have hhalf' (d : ℂ) (hd : d ∈ B) :
        ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ z in 𝓝 d, 0 ≤ ⟪c,F' z⟫_ℝ := by
      obtain ⟨v,hv,hv'⟩ := hhalf d (Finset.mem_insert_of_mem hd)
      have hdist : r ≤ dist d b := le_of_not_gt fun h => (hball (Metric.mem_ball.mpr h)).2 hd
      have hn : ∀ᶠ z in 𝓝 d, r/2 < dist z b :=
        continuousAt_const.eventually_lt (continuous_id.dist continuous_const).continuousAt
          (by linarith)
      exact ⟨v,hv, (hv'.and hn).mono fun z h => (houter h.2.le).symm ▸ h.1⟩
    obtain ⟨G,hG,R,hR⟩ := ih F' hzero' hhalf'
    refine ⟨G,hG,max R (‖b‖+r),fun z hz => (hR z (le_of_max_le_left hz)).trans (houter ?_)⟩
    have ht := norm_sub_norm_le z b
    rw [dist_eq_norm]
    linarith [le_of_max_le_right hz]

theorem angleChange_global_field (G : C(ℂ,ℂ)) (hG : ∀ z, G z ≠ 0)
    (γ : C(unitInterval,ℂ)) (hγ : γ 0 = γ 1) :
    angleChange ((direction G hG).comp γ) = 0 := by
  let D := direction G hG
  let H : C(unitInterval × unitInterval,Circle) :=
    D.comp ⟨fun p => (p.1 : ℝ) • γ p.2, by fun_prop⟩
  have hh := angleChange_homotopy H (fun t => by
    change D ((t:ℝ) • γ 0) = D ((t:ℝ) • γ 1)
    rw [hγ])
  have h1 : along H (fun t => (1,t)) (by fun_prop) = D.comp γ := by
    ext t : 1
    change D ((1:ℝ) • γ t) = D (γ t)
    rw [one_smul]
  have h0 : along H (fun t => (0,t)) (by fun_prop) = ContinuousMap.const _ (D 0) := by
    ext t : 1
    change D ((0:ℝ) • γ t) = D 0
    rw [zero_smul]
  rw [h1,h0] at hh
  rw [hh, angleChange_of_lift _ (ContinuousMap.const _ ((D 0 : ℂ).arg))]
  · simp
  · exact fun _ => Circle.exp_arg _

noncomputable def signedCoord (positive : Bool) (z : ℂ) : ℂ :=
  if positive then z else starRingEnd ℂ z

theorem signedCoord_norm (p : Bool) (z : ℂ) : ‖signedCoord p z‖ = ‖z‖ := by
  cases p <;> simp [signedCoord]

theorem signedCoord_continuous (p : Bool) : Continuous (signedCoord p) := by
  cases p <;> unfold signedCoord <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem cancelled_zero_halfPlane (F A : ℂ → ℂ) (b c : ℂ) (p : Bool) (d : ℝ)
    (_hc : c ≠ 0) (hd : d < ‖c‖) (hA : ContinuousAt A b) (hA0 : A b ≠ 0)
    (h : ∀ᶠ z in 𝓝 b, ‖F z - c * signedCoord p (z-b)‖ ≤ d * ‖z-b‖) :
    ∀ᶠ z in 𝓝 b, 0 ≤ ⟪c*A b, F z * starRingEnd ℂ (signedCoord p (z-b)) * A z⟫_ℝ := by
  have hc' : ContinuousAt (fun z => d * ‖A z‖ + ‖c‖ * ‖A z-A b‖) b := by fun_prop
  have hh : d * ‖A b‖ + ‖c‖ * ‖A b-A b‖ < ‖c*A b‖ := by
    simpa [norm_mul] using mul_lt_mul_of_pos_right hd (norm_pos_iff.mpr hA0)
  filter_upwards [h, hc'.eventually_lt continuousAt_const hh] with z hz he
  let w := signedCoord p (z-b)
  let v := c*A b
  let u := F z * starRingEnd ℂ w * A z
  let r := ‖z-b‖
  have hw : ‖w‖ = r := signedCoord_norm _ _
  have hsq : w * starRingEnd ℂ w = ((r^2:ℝ):ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
  have hid : u - (r^2) • v =
      (F z - c*w) * starRingEnd ℂ w * A z + (r^2) • (c*(A z-A b)) := by
    dsimp [u,v]
    simp only [Complex.ofReal_pow] at *
    linear_combination c * A z * hsq
  have hbound : ‖u - (r^2) • v‖ ≤ (r^2) * ‖v‖ := by
    rw [hid]
    calc
      _ ≤ _ := norm_add_le _ _
      _ = ‖F z - c*w‖ * (r*‖A z‖) + r^2*(‖c‖*‖A z-A b‖) := by
        simp [hw, Real.norm_eq_abs, mul_assoc]
      _ ≤ (d*r) * (r*‖A z‖) + r^2*(‖c‖*‖A z-A b‖) :=
        add_le_add_left (mul_le_mul_of_nonneg_right hz (mul_nonneg (norm_nonneg _) (norm_nonneg _))) _
      _ = r^2 * (d*‖A z‖ + ‖c‖*‖A z-A b‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he.le (sq_nonneg r)
  have hh' := (real_inner_le_norm v ((r^2) • v-u)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).le.trans hbound) (norm_nonneg v))
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hh'
  change 0 ≤ ⟪v,u⟫_ℝ
  linarith only [hh']

theorem cancel_signed_zeros (B : Finset ℂ) (p : ℂ → Bool) (F : C(ℂ,ℂ))
    (hz : ∀ z, F z = 0 → z ∈ B)
    (hm : ∀ b ∈ B, ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧
      ∀ᶠ z in 𝓝 b, ‖F z-c*signedCoord (p b) (z-b)‖ ≤ d*‖z-b‖) :
    ∃ G : C(ℂ,ℂ), (∀ z, G z ≠ 0) ∧ ∃ R : ℝ, ∀ z, R ≤ ‖z‖ →
      G z = F z * ∏ b ∈ B, starRingEnd ℂ (signedCoord (p b) (z-b)) := by
  classical
  let K (b z : ℂ) := starRingEnd ℂ (signedCoord (p b) (z-b))
  have hK (b : ℂ) : Continuous (K b) := by
    exact Complex.continuous_conj.comp ((signedCoord_continuous _).comp (continuous_id.sub continuous_const))
  have hn {b z : ℂ} (h : z ≠ b) : K b z ≠ 0 := by
    have hnorm : ‖K b z‖ = ‖z-b‖ := by simp [K,signedCoord_norm]
    exact norm_ne_zero_iff.mp (hnorm ▸ norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  let T : C(ℂ,ℂ) := ⟨fun z => F z * ∏ b ∈ B, K b z, by fun_prop⟩
  apply remove_halfPlane_zeros B T
  · intro z h
    by_contra h'
    exact (mul_ne_zero (fun h => h' (hz z h)) (Finset.prod_ne_zero_iff.mpr
      (fun b hb => hn (b := b) (z := z) (fun e => h' (e.symm ▸ hb))))) h
  · intro b hb
    let A (z : ℂ) := ∏ j ∈ B.erase b, K j z
    obtain ⟨c,d,hc,hd,hm⟩ := hm b hb
    have hA : Continuous A := by dsimp [A]; fun_prop
    have hA0 : A b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
      hn (Finset.ne_of_mem_erase hj).symm
    refine ⟨c*A b,mul_ne_zero hc hA0,?_⟩
    filter_upwards [cancelled_zero_halfPlane F A b c (p b) d hc hd hA.continuousAt hA0 hm] with z h
    convert h using 2
    change F z * ∏ j ∈ B, K j z = F z * K b z * A z
    rw [← Finset.prod_erase_mul _ _ hb]
    dsimp [A]
    ring

noncomputable def loopAngle (f : C(unitInterval,ℂ)) : ℝ := by
  classical exact if h : ∀ t, f t ≠ 0 then angleChange (direction f h) else 0

theorem loopAngle_mul (f g : C(unitInterval,ℂ)) (hf : ∀ t, f t ≠ 0) (hg : ∀ t, g t ≠ 0) :
    loopAngle (f*g) = loopAngle f + loopAngle g := by
  have hfg : ∀ t, (f*g) t ≠ 0 := fun t => mul_ne_zero (hf t) (hg t)
  have he : direction (f*g) hfg = direction f hf * direction g hg := by
    ext t : 2
    change f t * g t / (↑‖f t * g t‖ : ℂ) = f t / ↑‖f t‖ * (g t / ↑‖g t‖)
    rw [norm_mul,Complex.ofReal_mul]
    ring
  simp [loopAngle,hf,hg,he,angleChange_mul]

theorem loopAngle_prod {ι : Type*} (B : Finset ι) (f : ι → C(unitInterval,ℂ))
    (hf : ∀ b ∈ B, ∀ t, f b t ≠ 0) :
    loopAngle (∏ b ∈ B, f b) = ∑ b ∈ B, loopAngle (f b) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty]
    have he : (1 : C(unitInterval,ℂ)) = modelLoop 1 0 := by ext; simp [modelLoop]
    rw [he]
    simp [loopAngle, modelLoop_ne_zero one_ne_zero,modelLoop_angleChange one_ne_zero]
  | @insert a B ha ih =>
    have hB := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha,Finset.sum_insert ha,loopAngle_mul,ih hB]
    · exact hf a (Finset.mem_insert_self _ _)
    · intro t
      simpa using Finset.prod_ne_zero_iff.mpr (fun b hb => hB b hb t)

theorem conjugate_modelLoop (r : ℝ) (t : unitInterval) :
    starRingEnd ℂ (modelLoop (r:ℂ) 1 t) = modelLoop (r:ℂ) (-1) t := by
  change starRingEnd ℂ ((r:ℂ) * ↑(Circle.exp _)) = (r:ℂ) * ↑(Circle.exp _)
  rw [map_mul,Complex.conj_ofReal,← Circle.coe_inv_eq_conj,← Circle.exp_neg]
  congr 3
  push_cast
  ring

theorem cancelFactor_angle (b : ℂ) {r : ℝ} (hr : ‖b‖ < r) (p : Bool) :
    let γ := modelLoop (r:ℂ) 1
    let f : C(unitInterval,ℂ) := ⟨fun t => starRingEnd ℂ (signedCoord p (γ t-b)),
      Complex.continuous_conj.comp ((signedCoord_continuous _).comp (γ.continuous.sub continuous_const))⟩
    (∀ t, f t ≠ 0) ∧ loopAngle f = (if p then (-1:ℤ) else 1) * (2*Real.pi) := by
  intro γ f
  have hr0 := lt_of_le_of_lt (norm_nonneg b) hr
  have aux (v : ℂ) (hv : ‖v‖ = ‖b‖) (k : ℤ)
      (he : f = ContinuousMap.const _ (-v) + modelLoop (r:ℂ) k) :
      (∀ t, f t ≠ 0) ∧ loopAngle f = k * (2*Real.pi) := by
    obtain ⟨hn,hh⟩ := translated_model_angleChange (-v) (r:ℂ) k
      (by simpa [hv,abs_of_pos hr0] using hr)
    rw [he]
    exact ⟨hn,by simpa only [loopAngle, dif_pos hn] using hh⟩
  cases p
  · apply aux b rfl 1
    ext t : 1
    simp [f,signedCoord,γ,sub_eq_add_neg,add_comm]
  · apply aux (starRingEnd ℂ b) (RCLike.norm_conj _) (-1)
    ext t : 1
    simp [f,signedCoord,γ,conjugate_modelLoop,sub_eq_add_neg,add_comm]

theorem signed_index_balance (B : Finset ℂ) (p : ℂ → Bool) (F : C(ℂ,ℂ))
    (hz : ∀ z, F z = 0 → z ∈ B)
    (hm : ∀ b ∈ B, ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧
      ∀ᶠ z in 𝓝 b, ‖F z-c*signedCoord (p b) (z-b)‖ ≤ d*‖z-b‖) :
    ∃ R : ℝ, ∀ r ≥ R, loopAngle (F.comp (modelLoop (r:ℂ) 1)) =
      (∑ b ∈ B, if p b then (1:ℤ) else -1) * (2*Real.pi) := by
  classical
  obtain ⟨G,hG,S,hS⟩ := cancel_signed_zeros B p F hz hm
  let M := ∑ b ∈ B, ‖b‖
  refine ⟨max S (M+1),fun r hr => ?_⟩
  have hM : M+1 ≤ r := le_of_max_le_right hr
  have hpos : 0 < r := by
    have h : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hb (b : ℂ) (hm : b ∈ B) : ‖b‖ < r := by
    have h := Finset.single_le_sum (f := fun z : ℂ => ‖z‖) (fun i _ => norm_nonneg i) hm
    change ‖b‖ ≤ M at h
    linarith
  let γ := modelLoop (r:ℂ) 1
  have hγ (t : unitInterval) : ‖γ t‖ = r := by
    change ‖(r:ℂ) * ((Circle.exp _) : ℂ)‖ = r
    rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
  let K (b : ℂ) : C(unitInterval,ℂ) := ⟨fun t => starRingEnd ℂ (signedCoord (p b) (γ t-b)),
    Complex.continuous_conj.comp ((signedCoord_continuous _).comp (γ.continuous.sub continuous_const))⟩
  have hKn (b : ℂ) (hm : b ∈ B) := (cancelFactor_angle b (hb b hm) (p b)).1
  have hnF (t : unitInterval) : F.comp γ t ≠ 0 := by
    intro he
    have h := hb _ (hz _ he)
    rw [hγ] at h
    exact lt_irrefl _ h
  have hE : G.comp γ = (F.comp γ) * ∏ b ∈ B, K b := by
    ext t : 1
    simpa [K] using hS (γ t) ((hγ t).symm ▸ le_of_max_le_left hr)
  have h0 : loopAngle (G.comp γ) = 0 := by
    rw [loopAngle, dif_pos (show ∀ t, G.comp γ t ≠ 0 from fun t => hG _)]
    exact
      angleChange_global_field G hG γ (modelLoop_closed _ _)
  rw [hE,loopAngle_mul _ _ hnF (fun t => by
    rw [ContinuousMap.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr (fun b hb => hKn b hb t)),loopAngle_prod B K hKn] at h0
  have hi (b : ℂ) (h : b ∈ B) :
      loopAngle (K b) = -((if p b then (1:ℤ) else -1):ℝ) * (2*Real.pi) := by
    rw [(cancelFactor_angle b (hb b h) (p b)).2]
    cases p b <;> norm_num
  rw [Finset.sum_congr rfl hi] at h0
  push_cast
  rw [← Finset.sum_mul, Finset.sum_neg_distrib] at h0
  change loopAngle (F.comp γ) = _
  norm_num at h0 ⊢
  linarith

theorem derivative_dominates_mode (f : ℂ → ℂ) {z : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hf : HasFDerivAt f L z) (hz : f z = 0)
    (D : ℝ) (hD : D = (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re)
    (hn : D ≠ 0) :
    ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧
      ∀ᶠ w in 𝓝 z, ‖f w - c*signedCoord (decide (0<D)) (w-z)‖ ≤ d*‖w-z‖ := by
  let A := (L 1 - Complex.I * L Complex.I)/2
  let B := (L 1 + Complex.I * L Complex.I)/2
  have hAB : ‖A‖^2 - ‖B‖^2 = D := (complex_linear_determinant _ _).trans hD.symm
  have approx (p : Bool) (c e : ℂ) (hgap : ‖e‖ < ‖c‖)
      (hlin : ∀ x, ‖L x - c*signedCoord p x‖ = ‖e‖*‖x‖) :
      ∃ d : ℝ, d < ‖c‖ ∧ ∀ᶠ w in 𝓝 z, ‖f w-c*signedCoord p (w-z)‖ ≤ d*‖w-z‖ := by
    let ε := (‖c‖-‖e‖)/2
    have hε : 0 < ε := half_pos (sub_pos.mpr hgap)
    refine ⟨ε+‖e‖,by dsimp [ε]; linarith,?_⟩
    filter_upwards [hf.isLittleO.bound hε] with w hw
    change ‖f w - f z - L (w-z)‖ ≤ ε*‖w-z‖ at hw
    rw [hz,sub_zero] at hw
    calc
      _ ≤ ‖f w-L (w-z)‖ + ‖L (w-z)-c*signedCoord p (w-z)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (f w) (L (w-z)) (c*signedCoord p (w-z))
      _ ≤ _ := by rw [hlin,add_mul]; exact add_le_add_left hw _
  by_cases hp : 0 < D
  · have hgap : ‖B‖ < ‖A‖ := by nlinarith [norm_nonneg A,norm_nonneg B]
    obtain ⟨d,hd,hh⟩ := approx true A B hgap (fun x => by
      rw [complex_linear_decomposition L x]
      simp [A,B,signedCoord])
    exact ⟨A,d,norm_pos_iff.mp ((norm_nonneg _).trans_lt hgap),hd,by simpa [hp] using hh⟩
  · have hgap : ‖A‖ < ‖B‖ := by nlinarith [norm_nonneg A,norm_nonneg B,lt_of_le_of_ne (le_of_not_gt hp) hn]
    obtain ⟨d,hd,hh⟩ := approx false B A hgap (fun x => by
      rw [complex_linear_decomposition L x]
      simp [A,B,signedCoord])
    exact ⟨B,d,norm_pos_iff.mp ((norm_nonneg _).trans_lt hgap),hd,by simpa [hp] using hh⟩

theorem unit_direction_smul (v : ℂ) (d : ℝ) (hd : 0 < d) :
    (d • v) / (↑‖d • v‖ : ℂ) = v / ↑‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd, Complex.ofReal_mul, Complex.real_smul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hd.ne')

abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem regular_equilibrium_mode (q : Fin n → ℝ) (a : Fin n → Space)
    (ha : Flat a) {z : ℂ} (hz : planePoint a ha z ∈ equilibria q a)
    (hnd : HasNondegenerateHessianAt (potential q a) (planePoint a ha z)) :
    ∃ p : Bool, (p = true → IsLocalExtrOn (potential q a) (affineSpan ℝ (Set.range a) : Set Space)
      (planePoint a ha z)) ∧ ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧
      ∀ᶠ w in 𝓝 z, ‖regularForce q (siteCoordinate a ha) w - c*signedCoord p (w-z)‖ ≤ d*‖w-z‖ := by
  let s := siteCoordinate a ha
  let f (w : ℂ) := ∑ i, (-q i / ‖w-s i‖^3) • (w-s i)
  obtain ⟨hsrc,hzero⟩ := (plane_equilibrium_iff q a ha z).mp hz
  obtain ⟨L,hL,hD,hpos⟩ := chart_linearization q a ha hz hnd
  let D := (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re
  let κ (w : ℂ) := ∏ i, ‖w-s i‖^3
  have hs (i : Fin n) : z ≠ s i := fun e => hsrc ⟨i,e.symm⟩
  have hk : 0 < κ z := Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hs i))) _
  have hκ : DifferentiableAt ℝ κ z := by
    apply HasFDerivAt.differentiableAt
    apply HasFDerivAt.finsetProd
    intro i _
    exact (((differentiableAt_id.sub_const _).norm ℝ (sub_ne_zero.mpr (hs i))).pow 3).hasFDerivAt
  have hder : HasFDerivAt (regularForce q s) (κ z • L) z := by
    have hprod := hκ.hasFDerivAt.smul hL
    simp only [hzero,ContinuousLinearMap.smulRight_zero,add_zero] at hprod
    apply hprod.congr_of_eventuallyEq
    filter_upwards [(Set.finite_range s).isClosed.isOpen_compl.mem_nhds hsrc] with w hw
    exact regularForce_off_sites _ _ hw
  have he : κ z ^2 * D = ((κ z • L) 1).re * ((κ z • L) Complex.I).im -
      ((κ z • L) 1).im * ((κ z • L) Complex.I).re := by
    simp [D,Complex.mul_re,Complex.mul_im]
    ring
  refine ⟨decide (0 < κ z ^2 * D),fun hp => hpos ?_,?_⟩
  · exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hk)).mp (of_decide_eq_true hp)
  · exact derivative_dominates_mode _ hder ((regularForce_zero_iff q a ha z).mpr (Or.inr hz))
      _ he (mul_ne_zero (pow_ne_zero _ hk.ne') hD)

omit [NeZero n] in
theorem regular_site_mode (q : Fin n → ℝ) (s : Fin n → ℂ) (hs : Function.Injective s)
    (i : Fin n) (hq : q i ≠ 0) :
    ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧ ∀ᶠ w in 𝓝 (s i),
      ‖regularForce q s w - c*signedCoord true (w-s i)‖ ≤ d*‖w-s i‖ := by
  let k := (-q i) * ∏ j ∈ Finset.univ.erase i, ‖s i-s j‖^3
  have hk : k ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq) (Finset.prod_ne_zero_iff.mpr fun j hj =>
    pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hs.ne (Finset.ne_of_mem_erase hj).symm))))
  have he : k^2 = ((k • ContinuousLinearMap.id ℝ ℂ) 1).re * ((k • ContinuousLinearMap.id ℝ ℂ) Complex.I).im -
      ((k • ContinuousLinearMap.id ℝ ℂ) 1).im * ((k • ContinuousLinearMap.id ℝ ℂ) Complex.I).re := by
    simp [pow_two]
  simpa only [decide_eq_true (sq_pos_of_ne_zero hk)] using derivative_dominates_mode _
    (regularForce_hasFDerivAt_site q s hs i) (regularForce_site q s i) _ he (pow_ne_zero _ hk)

end MaxwellIndexCount

end

noncomputable section
namespace AtInfinity
open Filter Set Hyperreal Polynomial
open scoped Topology IntermediateField
abbrev L := (hyperfilter ℕ : Filter ℕ)
abbrev H := Germ L ℝ
abbrev seq (x : ℕ → ℝ) : H := x
def incl : ℝ →+* H where
  toFun x := seq (fun _ => x)
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
local instance : Algebra ℝ H := incl.toAlgebra
abbrev Dv := Derivation ℝ H H

open Set KaehlerDifferential

/-- Prescribe the derivative of each element in a transcendence basis. -/
theorem prescribeBasis {ι K : Type} [Field K] [CharZero K] [Algebra ℝ K] {v : ι → K}
    (hv : IsTranscendenceBasis ℝ v) (w : ι → K) :
    ∃ δ : Derivation ℝ K K, ∀ i, δ (v i) = w i := by
  let P := MvPolynomial ι ℝ
  let F := IntermediateField.adjoin ℝ (range v)
  let : Algebra ℝ (FractionRing P) := OreLocalization.instAlgebra
  let : Algebra ℝ F := F.algebra'
  let : SMul ℝ F := (inferInstance : Algebra ℝ F).toSMul
  let e : FractionRing P ≃+* F := hv.1.aevalEquivField.toRingEquiv
  let : Algebra P F := (e.toRingHom.comp (algebraMap P (FractionRing P))).toAlgebra
  let : IsScalarTower ℝ P F := IsScalarTower.of_algebraMap_eq (R := ℝ) (S := P) (A := F)
    (fun r => by
      apply Subtype.ext
      change algebraMap ℝ K r = (e (algebraMap P (FractionRing P) (algebraMap ℝ P r)) : K)
      exact ((hv.1.aevalEquivField_algebraMap_apply_coe _).trans
        ((MvPolynomial.aeval v).commutes r)).symm)
  let eP : FractionRing P ≃ₐ[P] F :=
    { e with commutes' := fun _ => rfl }
  let : IsFractionRing P F := IsLocalization.isLocalization_of_algEquiv _ eP
  let : Algebra.FormallyEtale P F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  let : Algebra.IsAlgebraic F K := hv.isAlgebraic_field
  let : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  let bF := (isBaseChange_of_formallyEtale ℝ P F).basis (mvPolynomialBasis ℝ ι)
  let bK := (isBaseChange_of_formallyEtale ℝ F K).basis bF
  have hb (i : ι) : bK i = D ℝ K (v i) := by
    change ((isBaseChange_of_formallyEtale ℝ F K).basis _) i = _
    rw [IsBaseChange.basis_apply]
    change map ℝ ℝ F K (((isBaseChange_of_formallyEtale ℝ P F).basis _) i) = _
    rw [IsBaseChange.basis_apply, mvPolynomialBasis_apply, map_D, map_D]
    congr 1
    change (e (algebraMap P (FractionRing P) (.X i)) : K) = v i
    exact hv.1.aevalEquivField_algebraMap_apply_coe (.X i) |>.trans (MvPolynomial.aeval_X _ _)
  refine ⟨linearMapEquivDerivation ℝ K (bK.constr K w), fun i => ?_⟩
  change bK.constr K w (D ℝ K (v i)) = w i
  rw [← hb, Module.Basis.constr_basis]

/-- Any prescribed coordinate velocities on an algebraically independent family extend to a
derivation of the ambient field. -/
theorem prescribe {ι K : Type} [Field K] [CharZero K] [Algebra ℝ K] {x : ι → K}
    (hx : AlgebraicIndependent ℝ x) (w : ι → K) :
    ∃ δ : Derivation ℝ K K, ∀ i, δ (x i) = w i := by
  classical
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset (R := ℝ) hx.coe_range
  let f : ι → s := fun i => ⟨x i, hs (mem_range_self _)⟩
  have hf : Function.Injective f := fun i j h => hx.injective (congrArg Subtype.val h)
  let g : s → K := Function.extend f w (fun _ => 0)
  obtain ⟨δ, hδ⟩ := prescribeBasis hb g
  exact ⟨δ, fun i => (hδ (f i)).trans (hf.extend_apply _ _ _)⟩

lemma seqEq {x y : ℕ → ℝ} : seq x = seq y ↔ x =ᶠ[L] y := Germ.coe_eq
lemma seqZero {x : ℕ → ℝ} : seq x = 0 ↔ ∀ᶠ i in L, x i = 0 := Germ.coe_eq (g := fun _ => 0)
lemma seqNe {x : ℕ → ℝ} : seq x ≠ 0 ↔ ∀ᶠ i in L, x i ≠ 0 := by
  rw [Ne,seqZero,← Ultrafilter.frequently_iff_eventually]
  simp
lemma seqPos {x : ℕ → ℝ} : 0 < seq x ↔ ∀ᶠ i in L, 0 < x i := Hyperreal.ofSeq_lt_ofSeq
lemma seqSum {I : Type} [Fintype I] (f : I → ℕ → ℝ) :
    seq (fun l => ∑ i, f i l) = ∑ i, seq (f i) := by
  simpa only [← Finset.sum_apply] using Germ.coe_sum L ℝ f Finset.univ
lemma seqEval (p : ℝ[X]) (x : ℕ → ℝ) :
    seq (fun i => p.eval (x i)) = aeval (seq x) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add,map_add,← hp,← hq]; rfl
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [eval_mul,eval_C,eval_pow,eval_X,map_mul,aeval_C,map_pow,aeval_X]
    rfl

lemma transInf {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) : Transcendental ℝ (seq x) := by
  apply transcendental_iff.mpr
  intro p h
  rw [← seqEval,seqZero] at h
  by_contra hp
  obtain ⟨b,hb⟩ := p.roots.toFinset.finite_toSet.bddAbove
  obtain ⟨i,hi,hi'⟩ := (h.and ((hx.eventually (eventually_gt_atTop b)).filter_mono Nat.hyperfilter_le_atTop)).exists
  exact hi'.not_ge (hb (show x i ∈ p.roots.toFinset from by simp [mem_roots hp,hi]))

lemma diffExists {x : H} (hx : Transcendental ℝ x) : ∃ D : Dv, D x = 1 := by
  obtain ⟨D,hD⟩ := prescribe (algebraicIndependent_iff_transcendental.mpr hx) (fun _ => 1)
  exact ⟨D,hD 0⟩

lemma dep {x y : H} (hx : Transcendental ℝ x)
    (hy : ∀ D : Dv, D x = 0 → D y = 0) : IsAlgebraic ℝ⟮x⟯ y := by
  by_contra h
  have ht : Transcendental ℝ⟮x⟯ y := h
  have hs := (algebraicIndependent_iff_transcendental.mpr hx).option_iff_transcendental y
  have ha : range ![x] = {x} := by ext z; simp
  rw [ha] at hs
  obtain ⟨D,hD⟩ := prescribe (hs.mpr (IntermediateField.transcendental_adjoin_iff.mp ht))
    (fun i => i.elim 1 (fun _ => 0))
  exact one_ne_zero ((hD none).symm.trans (hy D (hD (some 0))))

abbrev K := RatFunc ℝ
def ev {x : H} (hx : Transcendental ℝ x) : K →+* H :=
  (algebraMap ℝ⟮x⟯ H).comp (RatFunc.algEquivOfTranscendental x hx).toRingEquiv.toRingHom

def atXY {x : H} (hx : Transcendental ℝ x) (y : H) : K[X] →+* H :=
  eval₂RingHom (ev hx) y

lemma evPoly {x : H} (hx : Transcendental ℝ x) (p : ℝ[X]) :
    ev hx (algebraMap ℝ[X] K p) = aeval x p := by
  change (RatFunc.algEquivOfTranscendental x hx (algebraMap ℝ[X] K p) : H) = _
  rw [RatFunc.algEquivOfTranscendental_algebraMap]
  simp

@[simp] lemma axC {x : H} (hx : Transcendental ℝ x) (y : H) (a : K) :
    atXY hx y (C a) = ev hx a := eval₂_C ..
@[simp] lemma axX {x : H} (hx : Transcendental ℝ x) (y : H) :
    atXY hx y X = y := eval₂_X ..

lemma poly_dep {x y : H} (hx : Transcendental ℝ x)
    (hy : IsAlgebraic ℝ⟮x⟯ y) : ∃ p : K[X], Irreducible p ∧ atXY hx y p = 0 := by
  obtain ⟨q,hq,h⟩ := hy
  let e := RatFunc.algEquivOfTranscendental x hx
  let : Algebra K H := (ev hx).toAlgebra
  have h0 : IsAlgebraic K y := by
    refine ⟨q.map e.symm.toRingEquiv.toRingHom, fun he => hq
      (Polynomial.map_injective _ e.symm.injective (he.trans (Polynomial.map_zero _).symm)), ?_⟩
    suffices h1 : (aeval y) (q.map e.symm.toRingEquiv.toRingHom) = (aeval y) q from h1.trans h
    clear h hq
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.map_add,map_add,map_add,ha,hb]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,map_mul,aeval_C,map_pow,aeval_X]
      congr 1
      change (e (e.symm a) : H) = (a : H)
      rw [e.apply_symm_apply]
  exact ⟨minpoly K y, minpoly.irreducible (isAlgebraic_iff_isIntegral.mp h0),minpoly.aeval K y⟩

/-- Nonvanishing at one root of an irreducible polynomial persists under any other specialization at a transcendental argument. -/
lemma propagate {x : H} {hx : Transcendental ℝ x} {y : H} {p q : K[X]} (hp : Irreducible p)
    (hz : atXY hx y p = 0) (hq : atXY hx y q ≠ 0) {x' : H}
    {hx' : Transcendental ℝ x'} {y' : H} (hz' : atXY hx' y' p = 0) :
    atXY hx' y' q ≠ 0 := by
  have cop := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ q by
    rintro ⟨r,rfl⟩; simp [hz] at hq)
  intro he
  have h := cop.map (atXY hx' y')
  simp [he,hz'] at h

abbrev Fun := ℝ × ℝ → ℝ
def Rep (p : K[X]) (f : Fun) : Prop :=
  ∀ (u v : ℕ → ℝ) (h : Tendsto u atTop atTop), seq (fun i => f (u i,v i)) =
    atXY (transInf h) (seq v) p

def Jet (f a b : Fun) (x y : ℝ) : Prop :=
  ContinuousAt f (x,y) ∧ ContinuousAt a (x,y) ∧ ContinuousAt b (x,y) ∧
  HasDerivAt (fun t => f (t,y)) (a (x,y)) x ∧ HasDerivAt (fun t => f (x,t)) (b (x,y)) y

/-- Real representatives and first partial derivatives of a polynomial with rational function coefficients. -/
def Model (p : K[X]) : Prop :=
  ∃ (q : K[X]) (f a b : Fun), Rep p f ∧ Rep q a ∧ Rep (derivative p) b ∧
    (∀ᶠ x in atTop, ∀ y, Jet f a b x y) ∧
    ∀ {x : H} (hx : Transcendental ℝ x) (y : H) (D : Dv),
      D (atXY hx y p) = atXY hx y q * D x + atXY hx y (derivative p) * D y

lemma diffPoly (D : Dv) (x : H) (p : ℝ[X]) :
    D (aeval x p) = aeval x (derivative p) * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [derivative_mul,derivative_X_pow,D.leibniz,D.leibniz_pow,D.map_algebraMap,smul_eq_mul]
    ring

lemma model (p : K[X]) : Model p := by
  induction p using Polynomial.induction_on with
  | C r =>
    induction r using RatFunc.induction_on with
    | f u v hv =>
      let d (x : ℝ) := (eval x (derivative u) * eval x v - eval x u * eval x (derivative v)) / eval x v ^ 2
      let w : ℝ[X] →+* K := algebraMap _ _
      refine ⟨C ((w (derivative u) * w v - w u * w (derivative v)) / w v ^ 2),
        fun z => eval z.1 u / eval z.1 v, fun z => d z.1,fun _ => 0,?_,?_,?_,?_,?_⟩
      · intro x y h
        simp only [axC,map_div₀,evPoly,← seqEval]
        rfl
      · intro x y h
        simp only [w,axC,map_div₀,map_sub,map_mul,map_pow,evPoly,← seqEval]
        rfl
      · intro x y h; rw [derivative_C,map_zero]; rfl
      · obtain ⟨c,hc⟩ := v.roots.toFinset.finite_toSet.bddAbove
        filter_upwards [eventually_gt_atTop c] with x hx
        have hn : eval x v ≠ 0 := fun e => hx.not_ge (hc (show x ∈ v.roots.toFinset by simp [mem_roots hv,e]))
        intro y
        refine ⟨?_,?_,continuousAt_const,(u.hasDerivAt x).div (v.hasDerivAt x) hn,hasDerivAt_const y (eval x u / eval x v)⟩
        · exact ((u.continuousAt.comp continuousAt_fst).div (v.continuousAt.comp continuousAt_fst) hn)
        · unfold d
          fun_prop (disch := exact pow_ne_zero _ hn)
      · intro x hx y D
        have hn : aeval x v ≠ 0 := fun e => hv (transcendental_iff.mp hx v e)
        simp only [w,axC,map_div₀,map_sub,map_mul,map_pow,evPoly,derivative_C,map_zero]
        rw [D.leibniz_div,diffPoly,diffPoly]
        simp only [smul_eq_mul,div_eq_mul_inv,inv_pow]
        ring
  | add p r hp hr =>
    obtain ⟨q,f,a,b,hf,ha,hb,he,hd⟩ := hp
    obtain ⟨s,g,c,d,hg,hc,hd',he',hg'⟩ := hr
    refine ⟨q+s,f+g,a+c,b+d,?_,?_,?_,?_,?_⟩
    · intro x y h; rw [map_add,← hf x y h,← hg x y h]; rfl
    · intro x y h; rw [map_add,← ha x y h,← hc x y h]; rfl
    · intro x y h; rw [map_add,map_add,← hb x y h,← hd' x y h]; rfl
    · filter_upwards [he,he'] with x h h'
      intro y
      obtain ⟨h1,h2,h3,h4,h5⟩ := h y
      obtain ⟨g1,g2,g3,g4,g5⟩ := h' y
      exact ⟨h1.add g1,h2.add g2,h3.add g3,h4.add g4,h5.add g5⟩
    · intro x hx y D; simp only [map_add,hd,hg']; ring
  | monomial l r hp =>
    rw [pow_succ,← mul_assoc]
    let p := C r * X^l
    change Model (p * X)
    change Model p at hp
    obtain ⟨q,f,a,b,hf,ha,hb,he,hd⟩ := hp
    refine ⟨q*X,fun z => f z*z.2,fun z => a z*z.2,fun z => b z*z.2+f z,?_,?_,?_,?_,?_⟩
    · intro x y h; rw [map_mul,axX,← hf x y h]; rfl
    · intro x y h; rw [map_mul,axX,← ha x y h]; rfl
    · intro x y h; rw [derivative_mul,derivative_X,mul_one,map_add,map_mul,axX,← hf x y h,← hb x y h]; rfl
    · filter_upwards [he] with x h
      intro y
      obtain ⟨h1,h2,h3,h4,h5⟩ := h y
      refine ⟨h1.mul continuousAt_snd,h2.mul continuousAt_snd,
        (h3.mul continuousAt_snd).add h1,h4.mul_const y,?_⟩
      have h := h5.mul (hasDerivAt_id' y)
      rw [mul_one] at h
      exact h
    · intro x hx y D; simp only [map_mul,axX,D.leibniz,hd,derivative_mul,derivative_X,
        map_add,map_one,smul_eq_mul]; ring

lemma leftSign {g : ℝ → ℝ} {x a : ℝ} (h : HasDerivAt g a x) (hz : g x = 0) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[<] x, g t < 0 := by
  filter_upwards [((hasDerivAt_iff_tendsto_slope_left_right.mp h).1.eventually
    (Ioi_mem_nhds ha)),self_mem_nhdsWithin] with t ht hl
  change 0 < slope g x t at ht
  rw [slope_def_field,hz,sub_zero] at ht
  exact ((div_pos_iff.mp ht).resolve_left (fun h => (sub_neg.mpr hl).not_gt h.2)).1

/-- At a regular point of positive slope the curve also meets a smaller horizontal level to the left. -/
lemma descend {f a b : Fun} {x y R : ℝ} (hr : R < x) (hy : 0 < y)
    (hj : ∀ u ≥ R, ∀ v, Jet f a b u v)
    (hf : f (x,y) = 0) (hn : a (x,y) * b (x,y) < 0) :
    ∃ u ∈ Icc R x, ∃ v ∈ Ioo 0 y, f (u,v) = 0 ∧ a (u,v)*b (u,v) ≤ 0 := by
  obtain ⟨_,ha,hb,hx,hy'⟩ := hj x hr.le y
  let c := a (x,y)
  have hc : c ≠ 0 := left_ne_zero_of_mul hn.ne
  have h1 := leftSign (hx.const_mul c) (by simp [hf]) (mul_self_pos.mpr hc)
  have h2 := leftSign (hy'.const_mul (-c)) (by simp [hf]) (by rw [neg_mul]; exact neg_pos.mpr hn)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp
    ((ha.mul hb).eventually (Iio_mem_nhds hn) : {p | a p*b p < 0} ∈ 𝓝 (x,y))
  obtain ⟨l,hl,hlU⟩ := exists_Ioc_subset_of_mem_nhds hU (exists_lt _)
  obtain ⟨z,hz,hzr,hzl,hzx⟩ := (h1.and (((show ∀ᶠ z in 𝓝 x, R < z from Ioi_mem_nhds hr).filter_mono nhdsWithin_le_nhds).and
    (((show ∀ᶠ z in 𝓝 x, l < z from Ioi_mem_nhds hl).filter_mono nhdsWithin_le_nhds).and (show ∀ᶠ z in 𝓝[<] x, z < x from self_mem_nhdsWithin)))).exists
  have hcont : ContinuousAt (fun v => c*f (z,v)) y :=
    continuousAt_const.mul ((hj z hzr.le y).1.comp (continuousAt_const.prodMk_nhds continuousAt_id))
  obtain ⟨v,hv,hvy,hv0,hvV,hvz⟩ := (h2.and ((show ∀ᶠ v in 𝓝[<] y, v < y from self_mem_nhdsWithin).and
    (((show ∀ᶠ z in 𝓝 y, 0 < z from Ioi_mem_nhds hy).filter_mono nhdsWithin_le_nhds).and
    ((Eventually.filter_mono nhdsWithin_le_nhds (show ∀ᶠ t in 𝓝 y, t ∈ V from hV)).and
      ((hcont.eventually (show ∀ᶠ t in 𝓝 (c*f (z,y)), t < 0 from Iio_mem_nhds hz)).filter_mono nhdsWithin_le_nhds))))).exists
  have hvx : 0 < c*f (x,v) := by simpa only [neg_mul,neg_lt_zero] using hv
  have hcc : ContinuousOn (fun u => c*f (u,v)) (Icc z x) := by
    intro u hu
    exact (continuousAt_const.mul ((hj u (hzr.le.trans hu.1) v).1.comp (f := fun t => (t,v))
      (by fun_prop))).continuousWithinAt
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (show z ≤ x from le_of_lt hzx) hcc
    (show (0:ℝ) ∈ Icc (c*f (z,v)) (c*f (x,v)) from ⟨hvz.le,hvx.le⟩)
  exact ⟨u,⟨hzr.le.trans hu.1,hu.2⟩,v,⟨hv0,hvy⟩,(mul_eq_zero.mp he).resolve_left hc,
    le_of_lt (hUV (show (u,v) ∈ U ×ˢ V from ⟨hlU ⟨hzl.trans_le hu.1,hu.2⟩,hvV⟩))⟩

lemma lower {f a b : Fun} {R : ℝ} (hj : ∀ u ≥ R, ∀ v, Jet f a b u v)
    (hn : ∀ u ≥ R, ∀ v, f (u,v) = 0 → v ≠ 0 ∧ a (u,v) ≠ 0 ∧ b (u,v) ≠ 0) :
    ∃ δ > 0, ∀ u ≥ R, ∀ v ∈ Ioo 0 δ, f (u,v) = 0 → 0 < a (u,v)*b (u,v) := by
  have he : ∀ᶠ v in 𝓝 (0:ℝ), f (R,v) ≠ 0 :=
    ((hj R le_rfl 0).1.comp (continuousAt_const.prodMk_nhds continuousAt_id)).eventually_ne
      (fun h => (hn R le_rfl 0 h).1 rfl)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ,hδ,?_⟩
  intro u hu v hv hzero
  by_contra! hle
  let T := Icc R u ×ˢ Icc 0 v
  let S := {z : ℝ × ℝ | (z ∈ T ∧ f z = 0) ∧ a z * b z ≤ 0}
  have ht : IsCompact T := isCompact_Icc.prod isCompact_Icc
  have hs : IsCompact S := by
    have hc : ContinuousOn f T := fun z hz => (hj _ hz.1.1 _).1.continuousWithinAt
    refine ht.of_isClosed_subset ((ht.isClosed.isClosed_eq hc continuousOn_const).isClosed_le
      (f := fun z => a z*b z) ?_ continuousOn_const) fun _ h => h.1.1
    intro z hz
    obtain ⟨_,ha,hb,_⟩ := hj z.1 hz.1.1.1 z.2
    exact (ha.mul hb).continuousWithinAt
  obtain ⟨⟨x,y⟩,⟨⟨⟨⟨hr,hx⟩,hy⟩,hf⟩,hl⟩,hm⟩ := hs.exists_isMinOn
    ⟨(u,v),⟨⟨⟨hu,le_rfl⟩,hv.1.le,le_rfl⟩,hzero⟩,hle⟩ continuous_snd.continuousOn
  obtain ⟨hy0,ha,hb⟩ := hn x hr y hf
  have hy' : 0 < y := lt_of_le_of_ne hy.1 hy0.symm
  have hr' : R < x := by
    refine lt_of_le_of_ne hr ?_
    rintro rfl
    exact hball (a := y) (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hy'] using
      (show y < δ from hy.2.trans_lt hv.2)) hf
  obtain ⟨z,hz,t,ht,hz',ht'⟩ := descend hr' hy' hj hf (lt_of_le_of_ne hl (mul_ne_zero ha hb))
  exact ht.2.not_ge (hm (a := (z,t))
    ⟨⟨⟨⟨hz.1,hz.2.trans hx⟩,ht.1.le,ht.2.le.trans hy.2⟩,hz'⟩,ht'⟩)

lemma bound {u v : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    (hv : Tendsto v atTop (𝓝 0)) (hp : 0 < seq v)
    (hy : ∀ D : Dv, D (seq u) = 0 → D (seq v) = 0)
    (D : Dv) (hD : D (seq u) = 1) (hd : 0 < D (seq v)) : False := by
  have hx := transInf hu
  obtain ⟨p,hi,hz⟩ := poly_dep hx (dep hx hy)
  obtain ⟨q,f,a,b,hf,ha,hb,hj,hdiff⟩ := model p
  have hb0 : atXY hx (seq v) (derivative p) ≠ 0 := by
    intro e
    have h := (show IsCoprime p (derivative p) from hi.separable).map (atXY hx (seq v))
    simp [e,hz] at h
  have h0 := hdiff hx (seq v) D
  rw [hz,map_zero,hD,mul_one] at h0
  have ha0 := eq_neg_of_add_eq_zero_left h0.symm
  have hn : ∀ᶠ x in atTop, ∀ y : ℝ, f (x,y) = 0 → y ≠ 0 ∧ a (x,y) ≠ 0 ∧ b (x,y) ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨z,hz',he⟩ := exists_seq_forall_of_frequently h
    choose w hw hh using he
    have h1 : atXY (transInf hz') (seq w) p = 0 :=
      (hf z w hz').symm.trans (seqZero.mpr (Eventually.of_forall hw))
    have hv' := propagate hi hz (q := X) (by rw [axX]; exact hp.ne') h1
    have ha' := propagate hi hz (q := q)
      (by rw [ha0]; exact neg_ne_zero.mpr (mul_ne_zero hb0 hd.ne')) h1
    have hb' := propagate hi hz hb0 h1
    rw [axX,seqNe] at hv'
    rw [← ha z w hz',seqNe] at ha'
    rw [← hb z w hz',seqNe] at hb'
    obtain ⟨i,hv'',ha'',hb''⟩ := (hv'.and (ha'.and hb')).exists
    exact hb'' (hh i hv'' ha'')
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hj.and hn)
  obtain ⟨δ,hδ,hδ'⟩ := lower (R:=R) (fun x h => (hR x h).1) (fun x h => (hR x h).2)
  rw [← hf u v hu,seqZero] at hz
  have hle : 0 < seq (fun i => a (u i,v i)*b (u i,v i)) := by
    apply seqPos.mpr
    filter_upwards [hz,seqPos.mp hp,(hu.eventually (eventually_ge_atTop R)).filter_mono
      Nat.hyperfilter_le_atTop,(hv.eventually (Iio_mem_nhds hδ)).filter_mono Nat.hyperfilter_le_atTop]
      with i hi hvi hui hδi
    exact hδ' _ hui _ ⟨hvi,hδi⟩ hi
  change 0 < seq (fun i => a (u i,v i)) * seq (fun i => b (u i,v i)) at hle
  rw [ha u v hu,hb u v hu,ha0,neg_mul,mul_right_comm] at hle
  exact (not_lt_of_ge (mul_nonneg (mul_self_nonneg _) hd.le)) (neg_pos.mp hle)

open MaxwellIndexCount InnerProductSpace
open scoped RealInnerProductSpace
variable {n : ℕ}

def fld (q : Fin n → ℝ) (s : Fin n → ℂ) (z : ℂ) :=
  ∑ i, (-q i / ‖z-s i‖^3) • (z-s i)
def pot (q : Fin n → ℝ) (s : Fin n → ℂ) (z : ℂ) := ∑ i, q i / ‖z-s i‖
def mat (q : Fin n → ℝ) (s : Fin n → ℂ) (z : ℂ) :=
  ∑ i, hessTerm (q i) (z-s i)

def Moves (D : Dv) (z v : ℕ → ℂ) : Prop :=
  D (seq fun i => (z i).re) = seq (fun i => (v i).re) ∧
  D (seq fun i => (z i).im) = seq (fun i => (v i).im)

variable {D : Dv} {z v : ℕ → ℂ}
lemma constD (D : Dv) (r : ℝ) : D (seq fun _ => r) = 0 := D.map_algebraMap r

lemma moves (D : Dv) (z : ℕ → ℂ) : ∃ v, Moves D z v := by
  obtain ⟨a,ha⟩ := Hyperreal.ofSeq_surjective (D (seq fun i => (z i).re))
  obtain ⟨b,hb⟩ := Hyperreal.ofSeq_surjective (D (seq fun i => (z i).im))
  exact ⟨fun i => ⟨a i,b i⟩,ha.symm,hb.symm⟩

lemma Moves.sub (h : Moves D z v) (c : ℂ) : Moves D (fun i => z i-c) v := by
  constructor
  · change D (seq (fun i => (z i).re) - seq (fun _ => c.re)) = _
    rw [map_sub,constD,sub_zero,h.1]
  · change D (seq (fun i => (z i).im) - seq (fun _ => c.im)) = _
    rw [map_sub,constD,sub_zero,h.2]

lemma innerC (u v : ℂ) : ⟪u,v⟫_ℝ = u.re*v.re + u.im*v.im := by
  simp [Complex.inner,Complex.mul_re]; ring

lemma Moves.normSq (h : Moves D z v) :
    D (seq (fun i => ‖z i‖^2)) = 2 * seq (fun i => ⟪z i,v i⟫_ℝ) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,innerC]
  let X := seq fun i => (z i).re
  let Y := seq fun i => (z i).im
  change D (X*X+Y*Y) = 2 * (X * seq (fun i => (v i).re) + Y * seq (fun i => (v i).im))
  rw [map_add,D.leibniz,D.leibniz,← h.1,← h.2]
  simp only [smul_eq_mul,X,Y]
  ring

lemma Moves.term (h : Moves D z v) (hn : ∀ᶠ i in L, z i ≠ 0) (r : ℝ) :
    D (seq (fun i => r / ‖z i‖)) =
      seq (fun i => ⟪(-r / ‖z i‖^3) • z i,v i⟫_ℝ) ∧
    Moves D (fun i => (-r / ‖z i‖^3) • z i) (fun i => hessTerm r (z i) (v i)) := by
  let R := seq (fun i => ‖z i‖)
  let A := seq (fun i => ⟪z i,v i⟫_ℝ)
  let c := seq (fun _ => r)
  have hr : R ≠ 0 := seqNe.mpr (hn.mono fun i hi => norm_ne_zero_iff.mpr hi)
  have hd : D R = A / R := by
    have h2 : D (R^2) = 2*A := h.normSq
    rw [pow_two,D.leibniz,smul_eq_mul] at h2
    field_simp
    linear_combination h2 / 2
  have hc : D c = 0 := constD D r
  have hk : D (-c / R^3) = 3*c / R^5 * A := by
    rw [D.leibniz_div,map_neg,hc,D.leibniz_pow,hd]
    simp only [smul_eq_mul]
    norm_num
    field_simp
  constructor
  · simp only [real_inner_smul_left]
    change D (c / R) = -c / R^3 * A
    rw [D.leibniz_div,hc,hd]
    simp only [smul_eq_mul]
    field_simp
    ring
  · unfold Moves
    simp only [hessTerm,_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    constructor
    · change D (-c / R^3 * seq (fun i => (z i).re)) = -c / R^3 * seq (fun i => (v i).re) +
        (3*c/R^5*A) * seq (fun i => (z i).re)
      rw [D.leibniz,hk,h.1,smul_eq_mul,smul_eq_mul,mul_comm _ (3*c/R^5*A)]
    · change D (-c / R^3 * seq (fun i => (z i).im)) = -c / R^3 * seq (fun i => (v i).im) +
        (3*c/R^5*A) * seq (fun i => (z i).im)
      rw [D.leibniz,hk,h.2,smul_eq_mul,smul_eq_mul,mul_comm _ (3*c/R^5*A)]

lemma Moves.field (h : Moves D z v) (q : Fin n → ℝ) (s : Fin n → ℂ)
    (hn : ∀ j, ∀ᶠ i in L, z i ≠ s j) :
    D (seq fun i => pot q s (z i)) = seq (fun i => ⟪fld q s (z i),v i⟫_ℝ) ∧
    Moves D (fun i => fld q s (z i)) (fun i => mat q s (z i) (v i)) := by
  have he (j) := (h.sub (s j)).term ((hn j).mono fun _ h => sub_ne_zero.mpr h) (q j)
  constructor
  · simp only [pot,fld,sum_inner,seqSum,map_sum]
    exact Finset.sum_congr rfl fun j _ => (he j).1
  · simp only [Moves,fld,mat,_root_.sum_apply,Complex.re_sum,Complex.im_sum,seqSum,map_sum]
    exact ⟨Finset.sum_congr rfl fun j _ => (he j).2.1,Finset.sum_congr rfl fun j _ => (he j).2.2⟩

def radial (q : Fin n → ℝ) (s : Fin n → ℂ) (z : ℂ) := ⟪fld q s z,z⟫_ℝ
def tangent (q : Fin n → ℝ) (s : Fin n → ℂ) (z : ℂ) := ⟪fld q s z,Complex.I*z⟫_ℝ

lemma plane_id (f z v : ℂ) (ht : ⟪f,Complex.I*z⟫_ℝ = 0) :
    ‖z‖^2 * ⟪f,v⟫_ℝ = ⟪f,z⟫_ℝ * ⟪z,v⟫_ℝ := by
  simp only [innerC,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.I_mul_re,Complex.I_mul_im] at *
  linear_combination (z.re*v.im-z.im*v.re)*ht

def NonSing (q : Fin n → ℝ) (s : Fin n → ℂ) :=
  ∀ z, z ∉ range s → fld q s z = 0 → ∀ u, mat q s z u = 0 → u = 0

/-- At angular critical points on all sufficiently large circles the potential decreases in absolute value in the outward direction. -/
lemma far (q : Fin n → ℝ) (s : Fin n → ℂ) (hn : NonSing q s) :
    ∀ᶠ r in atTop, ∀ z : ℂ, ‖z‖ = r → tangent q s z = 0 → radial q s z * pot q s z < 0 := by
  by_contra h
  push Not at h
  obtain ⟨r,hr,hh⟩ := exists_seq_forall_of_frequently h
  choose z hz ht hle using hh
  have hs : ∀ᶠ i in L, z i ∉ range s := by
    have h1 : ∀ᶠ i in L, ∀ j, ‖s j‖ < r i :=
      eventually_all.mpr fun j => (hr.eventually (eventually_gt_atTop _)).filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [h1] with i hi
    rintro ⟨j,hj⟩
    exact (hi j).ne (hj ▸ hz i)
  have hs' (j) : ∀ᶠ i in L, z i ≠ s j := hs.mono fun _ h e => h ⟨j,e.symm⟩
  let u (i : ℕ) := ‖z i‖^2
  let w (i : ℕ) := pot q s (z i)
  let a (i : ℕ) := radial q s (z i)
  have hu : Tendsto u atTop atTop := by
    simp only [u,hz]; exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hr
  have hpos : 0 < seq u := seqPos.mpr ((hu.eventually (eventually_gt_atTop 0)).filter_mono Nat.hyperfilter_le_atTop)
  have hw : Tendsto w atTop (𝓝 0) := by
    have ht' (j) : Tendsto (fun i => q j / ‖z i-s j‖) atTop (𝓝 0) := by
      apply tendsto_const_nhds.div_atTop
      apply tendsto_atTop_mono (f := fun i => r i - ‖s j‖)
      · intro i; rw [← hz]; exact norm_sub_norm_le _ _
      · apply tendsto_atTop.2; intro c
        filter_upwards [hr.eventually (eventually_ge_atTop (c + ‖s j‖))] with i hi
        exact le_sub_iff_add_le.mpr hi
    simpa [w,pot] using tendsto_finsetSum Finset.univ (fun j _ => ht' j)
  have rel (D : Dv) : 2 * seq u * D (seq w) = seq a * D (seq u) := by
    obtain ⟨v,hv⟩ := moves D z
    rw [(hv.field q s hs').1,hv.normSq,mul_assoc,mul_left_comm (seq a)]
    congr 1
    exact seqEq.mpr (Eventually.of_forall fun i => plane_id _ _ _ (ht i))
  obtain ⟨D,hD⟩ := diffExists (transInf hu)
  have ha : seq a ≠ 0 := by
    intro he
    have hf : ∀ᶠ i in L, fld q s (z i) = 0 := by
      filter_upwards [seqZero.mp he,seqPos.mp hpos] with i hi hi'
      have hh := plane_id (fld q s (z i)) (z i) (fld q s (z i)) (ht i)
      change ⟪fld q s (z i),z i⟫_ℝ = 0 at hi
      rw [hi,zero_mul,real_inner_self_eq_norm_sq] at hh
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left hi'.ne'))
    obtain ⟨v,hv⟩ := moves D z
    obtain ⟨h1,h2⟩ := (hv.field q s hs').2
    dsimp only at h1 h2
    rw [seqZero.mpr (hf.mono fun _ h => by simp [h]),map_zero] at h1
    rw [seqZero.mpr (hf.mono fun _ h => by simp [h]),map_zero] at h2
    have hv0 : ∀ᶠ i in L, v i = 0 := by
      filter_upwards [hf,hs,seqZero.mp h1.symm,seqZero.mp h2.symm] with i hi hi' h1 h2
      exact hn _ hi' hi _ (Complex.ext h1 h2)
    have h' := hv.normSq
    rw [hD,seqZero.mpr (hv0.mono fun i h => by simp [h]),mul_zero] at h'
    exact one_ne_zero h'
  have hrD := rel D
  rw [hD,mul_one] at hrD
  have hnw : seq w ≠ 0 := by intro e; rw [e,map_zero,mul_zero] at hrD; exact ha hrD.symm
  have hmul : 0 < seq a * seq w := lt_of_le_of_ne (Hyperreal.ofSeq_le_ofSeq.mpr
    (Eventually.of_forall hle)) (mul_ne_zero ha hnw).symm
  apply bound (v := fun i => w i^2) hu (by simpa using hw.pow 2) (sq_pos_of_ne_zero hnw) _ D hD
  · change 0 < D (seq w ^ 2)
    rw [pow_two,D.leibniz,smul_eq_mul]
    rw [← hrD,mul_assoc] at hmul
    have hh := pos_of_mul_pos_right hmul (by positivity)
    rw [mul_comm] at hh
    exact add_pos hh hh
  · intro d hd
    have h' := rel d
    rw [hd,mul_zero] at h'
    change d (seq w ^ 2) = 0
    simp [pow_two,d.leibniz,(mul_eq_zero.mp h').resolve_left (by positivity)]

end AtInfinity
end

open Filter Set Real
open scoped Topology unitInterval
namespace MaxwellIndexCount
lemma halfTurn (f : C(unitInterval,ℝ)) (h : f 1 ≤ f 0 - 2 * π) :
    ∃ (c : ℝ) (a b : unitInterval), a ≤ b ∧
      Real.sin (f a) = 0 ∧ Real.sin (f b) = 0 ∧
      Real.cos (f a) = c ∧ Real.cos (f b) = -c ∧
      ∀ t ∈ Icc a b, c * Real.sin (f t) ≤ 0 := by
  let k := ⌊f 0 / π⌋
  let A := (k:ℝ) * π
  have ha : A ≤ f 0 := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
  have hb : f 1 ≤ A-π := by
    have h1 := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (f 0 / π))
    unfold A k; linarith
  have hh : A-π ≤ A := by linarith [Real.pi_pos]
  obtain ⟨d,_,hd⟩ := intermediate_value_Icc' (show (0:unitInterval) ≤ 1 from zero_le_one)
    f.continuous.continuousOn (show A-π ∈ Icc (f 1) (f 0) from ⟨hb,hh.trans ha⟩)
  obtain ⟨b,hb',hmin⟩ := (isClosed_eq f.continuous (continuous_const (y:= A-π))).isCompact.exists_isMinOn
    ⟨d,hd⟩ continuous_id.continuousOn
  change f b = A-π at hb'
  obtain ⟨e,he,he'⟩ := intermediate_value_Icc' (show (0:unitInterval) ≤ b from bot_le)
    f.continuous.continuousOn (show A ∈ Icc (f b) (f 0) from ⟨hb'.trans_le hh,ha⟩)
  obtain ⟨a,⟨ha',ha''⟩,hmax⟩ := (isCompact_Icc.inter_right (isClosed_eq f.continuous
    (continuous_const (y:=A)))).exists_isMaxOn ⟨e,he,he'⟩ continuous_id.continuousOn
  change f a = A at ha''
  have hsin : Real.sin A = 0 := Real.sin_int_mul_pi k
  refine ⟨Real.cos A,a,b,ha'.2,by rw [ha'',hsin],by rw [hb',Real.sin_sub_pi,hsin,neg_zero],
    by rw [ha''],by rw [hb',Real.cos_sub_pi],?_⟩
  intro t ht
  have hlo : A-π ≤ f t := by
    by_contra! hlt
    obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc' ht.1 f.continuous.continuousOn
      (show A-π ∈ Icc (f t) (f a) from ⟨hlt.le,hh.trans_eq ha''.symm⟩)
    have hbt : b ≤ t := le_trans (hmin (a := w) hw') hw.2
    exact hlt.ne ((le_antisymm ht.2 hbt) ▸ hb')
  have hhi : f t ≤ A := by
    by_contra! hlt
    obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc' ht.2 f.continuous.continuousOn
      (show A ∈ Icc (f b) (f t) from ⟨hb'.trans_le hh,hlt.le⟩)
    have hta : t ≤ a := hw.1.trans (hmax (a := w) ⟨⟨bot_le,hw.2⟩,hw'⟩)
    exact hlt.ne ((le_antisymm ht.1 hta) ▸ ha''.symm)
  have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hhi)
    (show A-f t ≤ π by linarith)
  rw [Real.sin_sub,hsin,zero_mul,zero_sub] at hpos
  exact neg_nonneg.mp hpos

open AtInfinity InnerProductSpace
open scoped RealInnerProductSpace
variable {n : ℕ}
noncomputable def path (r t : ℝ) : ℂ := (r:ℂ) * ↑(Circle.exp (2*π*t))

lemma path_loop (r : ℝ) (t : unitInterval) : modelLoop (r:ℂ) 1 t = path r t := by
  simp [path,modelLoop]

lemma path_norm {r : ℝ} (hr : 0 < r) (t : ℝ) : ‖path r t‖ = r := by
  rw [path,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]

lemma path_der (r t : ℝ) :
    HasDerivAt (path r) ((2*π:ℝ) • (Complex.I * path r t)) t := by
  have h := (((((hasDerivAt_id' t).const_mul (2*π)).ofReal_comp).mul_const Complex.I).cexp).const_mul (r:ℂ)
  unfold path
  simp only [Circle.coe_exp]
  convert! h using 1
  simp [Complex.real_smul]
  ring

lemma path_pot_der (q : Fin n → ℝ) (s : Fin n → ℂ) (r t : ℝ)
    (hs : path r t ∉ range s) :
    HasDerivAt (fun u => pot q s (path r u)) (2*π*tangent q s (path r t)) t := by
  have hF : HasFDerivAt (pot q s) (innerSL ℝ (fld q s (path r t))) (path r t) := by
    unfold pot fld
    rw [map_sum]
    apply HasFDerivAt.fun_sum
    intro i _
    have hi : path r t ≠ s i := fun h => hs ⟨i,h.symm⟩
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hi)
    have hd := norm_sub_derivative hi
    have hderiv := ((hasDerivAt_inv hn).comp_hasFDerivAt (path r t) hd).const_mul (q i)
    convert! hderiv using 1
    ext v
    simp only [map_smul,_root_.smul_apply,innerSL_apply_apply,
      smul_eq_mul,div_eq_mul_inv,smul_smul,neg_mul]
    field_simp [hn]
  have h := hF.comp_hasDerivAt t (path_der r t)
  rw [map_smul,smul_eq_mul,innerSL_apply_apply] at h
  exact h

lemma nonSing_chart [NeZero n] (q : Fin n → ℝ) (a : Fin n → E) (ha : Flat a)
    (hnd : ∀ x ∈ Arxiv.«2607.27197».equilibria q a,
      Arxiv.«2607.27197».HasNondegenerateHessianAt (Arxiv.«2607.27197».potential q a) x) :
    NonSing q (siteCoordinate a ha) := by
  intro z hz hzero u hu
  have he := (plane_equilibrium_iff q a ha z).mpr ⟨hz,hzero⟩
  obtain ⟨A,hA,hD,_⟩ := chart_linearization q a ha he (hnd _ he)
  have hB : HasFDerivAt (fld q (siteCoordinate a ha)) (mat q (siteCoordinate a ha) z) z :=
    HasFDerivAt.fun_sum fun i _ => force_derivative (q i) (fun e => hz ⟨i,e.symm⟩)
  rw [← hA.unique hB] at hu
  have h : u.re • A 1 + u.im • A Complex.I = 0 := by
    rw [← map_smul,← map_smul,← map_add,show u.re • (1:ℂ) + u.im • Complex.I = u by
      apply Complex.ext <;> simp,hu]
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,
    Complex.zero_re,Complex.zero_im] at hr hi
  apply Complex.ext
  · rw [Complex.zero_re]
    apply (mul_eq_zero.mp _).resolve_left hD
    linear_combination (A Complex.I).im * hr - (A Complex.I).re * hi
  · rw [Complex.zero_im]
    apply (mul_eq_zero.mp _).resolve_left hD
    linear_combination (A 1).re * hi - (A 1).im * hr

lemma outer_pos (q : Fin n → ℝ) (s : Fin n → ℂ) (hn : NonSing q s) :
    let F : C(ℂ,ℂ) := ⟨regularForce q s,regularForce_continuous q s⟩
    ∀ᶠ r : ℝ in atTop, 0 < loopAngle (F.comp (modelLoop (r:ℂ) 1)) := by
  intro F
  filter_upwards [far q s hn, eventually_gt_atTop (0:ℝ),
    eventually_all.mpr (fun i => eventually_gt_atTop ‖s i‖)] with r hf hr hS
  let γ := modelLoop (r:ℂ) 1
  let G := F.comp γ
  let J := modelLoop (r:ℂ) (-1)
  have hγ (t : unitInterval) : γ t = path r t := path_loop r t
  have hs (t : ℝ) : path r t ∉ range s := by
    rintro ⟨i,hi⟩
    exact (hS i).ne ((congrArg norm hi).trans (path_norm hr t))
  have hj := modelLoop_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (-1)
  let κ (t : unitInterval) := ∏ i, ‖γ t-s i‖^3
  have hk (t) : 0 < κ t := Finset.prod_pos fun i _ =>
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => hs t ⟨i,e.symm.trans (hγ t)⟩))) _
  have hG (t) : G t = κ t • fld q s (γ t) :=
    regularForce_off_sites q s (by rw [hγ]; exact hs t)
  have hg (t) : G t ≠ 0 := by
    rw [hG]
    apply smul_ne_zero (hk t).ne'
    intro he
    have h := hf (γ t) (by rw [hγ,path_norm hr]) (by simp [tangent,he])
    simp [radial,he] at h
  let W := J*G
  have hw (t) : W t ≠ 0 := mul_ne_zero (hj t) (hg t)
  let θ := angleLift (direction W hw)
  have angle (t : unitInterval) :
      cos (θ t) = κ t * radial q s (γ t) / ‖W t‖ ∧
      sin (θ t) = κ t * tangent q s (γ t) / ‖W t‖ := by
    have hθ : Circle.exp (θ t) = direction W hw t := congrFun (lift_lifts _) t
    have hθ' : (Circle.exp (θ t) : ℂ) = W t / ↑‖W t‖ :=
      congrArg (fun z : Circle => (z:ℂ)) hθ
    have hcon : J t = starRingEnd ℂ (γ t) := by
      change (r:ℂ) * ↑(Circle.exp (((-1:ℤ):ℝ)*(2*π)*(t:ℝ))) =
        starRingEnd ℂ (modelLoop (r:ℂ) 1 t)
      rw [path_loop]
      simp [path,Circle.coe_exp,← Complex.exp_conj,map_ofNat,Complex.exp_neg]
    have he : W t = starRingEnd ℂ (γ t) * (κ t • fld q s (γ t)) := by
      change J t * G t = _
      rw [hcon,hG]
    rw [Circle.coe_exp] at hθ'
    rw [← Complex.exp_ofReal_mul_I_re,← Complex.exp_ofReal_mul_I_im,hθ',
      Complex.div_ofReal_re,Complex.div_ofReal_im]
    constructor <;> congr 1 <;> rw [he] <;>
      simp [radial,tangent,Complex.mul_re,Complex.mul_im] <;> ring
  by_contra! hbad
  change loopAngle G ≤ 0 at hbad
  have hd : θ 1 ≤ θ 0 - 2*π := by
    have he := loopAngle_mul J G hj hg
    have hJ : loopAngle J = -(2*π) := by
      rw [loopAngle,dif_pos hj,modelLoop_angleChange (Complex.ofReal_ne_zero.mpr hr.ne')]; simp
    rw [hJ] at he
    change loopAngle W = _ at he
    rw [loopAngle,dif_pos hw] at he
    change θ 1 - θ 0 = _ at he
    linarith
  obtain ⟨c,a,b,hab,ha,hb,hca,hcb,hsg⟩ := halfTurn θ hd
  let V (t : ℝ) := pot q s (path r t)
  have hz (t : unitInterval) (ht : sin (θ t) = 0) : cos (θ t) * V t < 0 := by
    have hm := (angle t).2.symm.trans ht
    have hzero := (mul_eq_zero.mp ((div_eq_zero_iff.mp hm).resolve_right
      (norm_ne_zero_iff.mpr (hw t)))).resolve_left (hk t).ne'
    have h := hf (γ t) (by rw [hγ,path_norm hr]) hzero
    rw [(angle t).1,div_mul_eq_mul_div,mul_assoc,show V t = pot q s (γ t) by rw [hγ]]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hk t) h) (norm_pos_iff.mpr (hw t))
  have hder (t : ℝ) : HasDerivAt (fun u => c * V u) (c*(2*π*tangent q s (path r t))) t :=
    (path_pot_der q s r t (hs t)).const_mul c
  have hmono : AntitoneOn (fun u => c * V u) (Icc (a:ℝ) (b:ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    obtain ⟨ht1,ht2⟩ := interior_subset ht
    let u : unitInterval := ⟨t,a.property.1.trans ht1,ht2.trans b.property.2⟩
    have h := hsg u ⟨ht1,ht2⟩
    rw [(angle u).2,← mul_div_assoc,mul_left_comm] at h
    have h2 : c * tangent q s (γ u) ≤ 0 := by
      by_contra! hpos
      exact h.not_gt (div_pos (mul_pos (hk u) hpos) (norm_pos_iff.mpr (hw u)))
    rw [hγ] at h2
    rw [(hder t).deriv,mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
  have h1 := hz a ha
  have h2 := hz b hb
  rw [hca] at h1
  rw [hcb,neg_mul] at h2
  exact (not_le_of_gt (h1.trans (neg_lt_zero.mp h2))) (hmono
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)

theorem encard_bound_of_signed_sum (n : ℕ) {X : Type*} (Z : Finset X) (extr : Set X)
    (pos : X → Prop) [DecidablePred pos] (hpos : ∀ x ∈ Z, pos x → x ∈ extr)
    (hindex : (1 - (n:ℤ)) ≤ ∑ x ∈ Z, (if pos x then (1 : ℤ) else -1)) :
    (Z.card : ℕ∞) ≤ 2 * extr.encard + ((n-1:ℕ) : ℕ∞) := by
  classical
  let A := Z.filter pos
  let B := Z.filter (fun x => ¬ pos x)
  have hsplit : A.card + B.card = Z.card := Finset.card_filter_add_card_filter_not ..
  have hsum : (∑ x ∈ Z, (if pos x then (1 : ℤ) else -1)) = A.card - (B.card : ℤ) := by
    rw [Finset.sum_ite]
    simp [A, B, sub_eq_add_neg]
  have hb : Z.card ≤ 2 * A.card + (n-1) := by omega
  have hA : (A.card : ℕ∞) ≤ extr.encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    apply Set.encard_le_encard
    intro x hx
    obtain ⟨hx',hp⟩ := Finset.mem_filter.mp hx
    exact hpos x hx' hp
  calc
    (Z.card : ℕ∞) ≤ ((2 * A.card + (n-1) : ℕ) : ℕ∞) := by exact_mod_cast hb
    _ = 2 * (A.card : ℕ∞) + ((n-1:ℕ) : ℕ∞) := by norm_cast
    _ ≤ 2 * extr.encard + ((n-1:ℕ) : ℕ∞) := by gcongr

open Arxiv.«2607.27197»
theorem index_count_bound [NeZero n] (q : Fin n → ℝ) (a : Fin n → E)
    (hin : Function.Injective a) (ha : Flat a) (hq : ∀ i, q i ≠ 0)
    (hnd : ∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) :
    let P := (affineSpan ℝ (Set.range a) : Set E)
    (equilibria q a ∩ P).encard ≤
      2 * {x | x ∈ equilibria q a ∩ P ∧ IsLocalExtrOn (potential q a) P x}.encard +
        ((n-1 : ℕ) : ℕ∞) := by
  classical
  intro P
  let s := siteCoordinate a ha
  let φ := planePoint a ha
  let X := {x | x ∈ equilibria q a ∩ P ∧ IsLocalExtrOn (potential q a) P x}
  have hφ := (planePoint_isometry a ha).injective
  have hs : Function.Injective s := by
    intro i j he
    apply hin
    simpa only [s,planePoint_site] using congrArg (planePoint a ha) he
  have hn := nonSing_chart q a ha hnd
  have hc : (φ ⁻¹' equilibria q a).Finite := by
    have hd := (equilibria_discrete q a hnd).preimage
      (planePoint_isometry a ha).continuous.continuousOn hφ
    obtain ⟨M,hM⟩ := eventually_atTop.mp (far q s hn)
    have hb : Bornology.IsBounded (φ ⁻¹' equilibria q a) := by
      apply (Metric.isBounded_iff_subset_closedBall 0).mpr
      refine ⟨M, fun z hz => ?_⟩
      rw [Metric.mem_closedBall,dist_zero_right]
      by_contra! h
      have he : fld q s z = 0 := ((plane_equilibrium_iff q a ha z).mp hz).2
      have hh := hM ‖z‖ h.le z rfl (by simp [tangent,he])
      simp [radial,he] at hh
    exact (Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨(equilibria_closed q a hin hq).preimage (planePoint_isometry a ha).continuous,hb⟩).finite hd
  let C := hc.toFinset
  let Z := C.image φ
  let S := Finset.univ.image s
  let B := S ∪ C
  let F : C(ℂ,ℂ) := ⟨regularForce q s,regularForce_continuous _ _⟩
  have hC (z : ℂ) : z ∈ C ↔ φ z ∈ equilibria q a := by simp [C,φ]
  have hS (z : ℂ) : z ∈ S ↔ z ∈ range s := by simp [S,Set.mem_range]
  have dis : Disjoint S C := Finset.disjoint_left.mpr fun z hz he =>
    ((plane_equilibrium_iff q a ha z).mp ((hC z).mp he)).1 ((hS z).mp hz)
  have hP (z : ℂ) : φ z ∈ P := by rw [show P = range φ from (range_planePoint a ha).symm]; exact ⟨z,rfl⟩
  have him : equilibria q a ∩ P = (Z : Set E) := by
    ext x
    simp only [Set.mem_inter_iff,Finset.mem_coe,Finset.mem_image,Z,hC]
    symm
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,hP z⟩
    · rintro ⟨hz,hp⟩
      rw [show P = range φ from (range_planePoint a ha).symm] at hp
      obtain ⟨z,rfl⟩ := hp
      exact ⟨z,hz,rfl⟩
  have hmode (z : ℂ) (hb : z ∈ B) : ∃ p : Bool, (p = true → z ∈ S ∨ φ z ∈ X) ∧
      ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧ ∀ᶠ w in 𝓝 z,
      ‖F w - c*signedCoord p (w-z)‖ ≤ d*‖w-z‖ := by
    rcases Finset.mem_union.mp hb with hz | hz
    · obtain ⟨i,rfl⟩ := (hS z).mp hz
      exact ⟨true,fun _ => Or.inl hz,regular_site_mode q s hs i (hq i)⟩
    · have he := (hC z).mp hz
      obtain ⟨p,hp,hh⟩ := regular_equilibrium_mode q a ha he (hnd _ he)
      exact ⟨p,fun ht => Or.inr ⟨⟨he,hP z⟩,hp ht⟩,hh⟩
  let p (z : ℂ) := if hb : z ∈ B then (hmode z hb).choose else false
  have hspec (z : ℂ) (hb : z ∈ B) := (hmode z hb).choose_spec
  have hz (z : ℂ) (he : F z = 0) : z ∈ B := by
    simpa only [B,Finset.mem_union,hS,hC] using (regularForce_zero_iff q a ha z).mp he
  obtain ⟨R,hR⟩ := signed_index_balance B p F hz (fun z hb => by simpa [p,hb] using (hspec z hb).2)
  obtain ⟨r,hr,ho⟩ := ((eventually_ge_atTop R).and
    (outer_pos q s hn)).exists
  change 0 < loopAngle (F.comp (modelLoop (r:ℂ) 1)) at ho
  rw [hR r hr] at ho
  let v (z : ℂ) : ℤ := if p z then 1 else -1
  have htotal : (1:ℤ) ≤ ∑ z ∈ B, v z := by
    have hh : (0:ℝ) < (↑(∑ z ∈ B, v z):ℝ) :=
      pos_of_mul_pos_left ho (by positivity : (0:ℝ) ≤ 2*Real.pi)
    have hh' : (0:ℤ) < ∑ z ∈ B, v z := by exact_mod_cast hh
    omega
  have hsumS : ∑ z ∈ S, v z ≤ (n:ℤ) := calc
    _ ≤ ∑ _z ∈ S, (1:ℤ) := Finset.sum_le_sum fun z _ => by dsimp [v]; split <;> decide
    _ = (n:ℤ) := by simp [S,Finset.card_image_of_injective _ hs]
  have hsumC : ∑ z ∈ C, v z ≤ ∑ z ∈ C, (if φ z ∈ X then (1:ℤ) else -1) := by
    apply Finset.sum_le_sum
    intro z he
    by_cases hx : φ z ∈ X
    · simp only [hx,if_true,v]; split <;> decide
    · have hb : z ∈ B := Finset.mem_union_right _ he
      have hn : p z ≠ true := by
        intro ht
        have ht' : (hmode z hb).choose = true := by simpa [p,hb] using ht
        exact ((hspec z hb).1 ht').elim (fun hs => Finset.disjoint_left.mp dis hs he) hx
      simp [v,hx,hn]
  rw [show B = S ∪ C from rfl,Finset.sum_union dis] at htotal
  conv_lhs => rw [him, Set.encard_coe_eq_coe_finsetCard]
  apply encard_bound_of_signed_sum n Z X (fun x => x ∈ X) (fun _ _ h => h)
  unfold Z
  rw [Finset.sum_image (fun _ _ _ _ h => hφ h)]
  change (1-(n:ℤ)) ≤ ∑ z ∈ C, (if φ z ∈ X then (1:ℤ) else -1)
  omega

end MaxwellIndexCount

open MaxwellIndexCount
theorem flat_of_span (n : ℕ) (hn : 0 < n) (a : Fin n → E) (hc : ¬ Collinear ℝ (range a))
    (hp : affineSpan ℝ (range a) ≠ ⊤) : Flat a := by
  have hne : (affineSpan ℝ (range a) : Set E).Nonempty :=
    ⟨_,subset_affineSpan ℝ _ (mem_range_self (⟨0,hn⟩ : Fin n))⟩
  have hlt := Submodule.finrank_lt (mt (AffineSubspace.direction_eq_top_iff_of_nonempty hne).mp hp)
  rw [finrank_euclideanSpace_fin,direction_affineSpan] at hlt
  rw [collinear_iff_finrank_le_one] at hc
  unfold Flat
  rw [direction_affineSpan]
  omega

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H1_R1.H1 := by
  intro n hn q a hi hq hm hc hp
  let : NeZero n := ⟨hn.ne'⟩
  exact index_count_bound q a hi (flat_of_span n hn a hc hp) hq hm

