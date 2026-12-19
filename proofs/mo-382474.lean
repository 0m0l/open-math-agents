import OMAStatements.S_mo_382474

/-!
The Fourier transform turns the curl equations into compatibility with coordinate
multiplication. A cutoff radial integral and a smooth exterior multiplier give a
common primitive for the transposed coordinate multipliers.
-/

open MeasureTheory Filter Set Topology
open scoped ContDiff FourierTransform

namespace OMA.P_mo_382474

open S_mo_382474

noncomputable section

section RadialIntegral

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private def radial (a : ℕ) (g : E → F) (x : E) : F :=
  ∫ t : ℝ in 0..1, t ^ a • g (t • x)

-- Differentiation under the compact parameter integral, as in MO 288487.
omit [CompleteSpace F] in
private lemma hasFDerivAt_radial {g : E → F} (hg : ContDiff ℝ ∞ g) (a : ℕ) (x : E) :
    HasFDerivAt (radial a g) (radial (a + 1) (fderiv ℝ g) x) x := by
  have hcont : Continuous fun p : E × ℝ => p.2 ^ a • g (p.2 • p.1) := by
    fun_prop (disch := exact hg.continuous)
  have hdcont : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hcont' : Continuous fun p : E × ℝ => p.2 ^ (a + 1) • fderiv ℝ g (p.2 • p.1) := by
    fun_prop
  let s := Metric.closedBall x 1
  have hs : s ∈ 𝓝 x := Metric.closedBall_mem_nhds x zero_lt_one
  obtain ⟨p, _, hp⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (α := ℝ) (a := 0) (b := 1))).exists_isMaxOn
    (⟨(x, 0), Metric.mem_closedBall_self zero_le_one, by simp⟩) hcont'.norm.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun y t => t ^ a • g (t • y)) (F' := fun y t => t ^ (a + 1) • fderiv ℝ g (t • y))
    (bound := fun _ => ‖p.2 ^ (a + 1) • fderiv ℝ g (p.2 • p.1)‖) hs ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun y =>
      (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hcont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hcont'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one]
    refine Eventually.of_forall fun t ht y hy => ?_
    exact isMaxOn_iff.mp hp (y, t) ⟨hy, Ioc_subset_Icc_self ht⟩
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t y _ => ?_
    have hd := (hg.differentiable (by simp) (t • y)).hasFDerivAt
    have hl := (t • ContinuousLinearMap.id ℝ E).hasFDerivAt (x := y)
    simpa [Function.comp_def, ContinuousLinearMap.comp_smulₛₗ, smul_smul, pow_succ, Pi.smul_def] using
      (hd.comp y hl).const_smul (t ^ a)

omit [CompleteSpace F] in
private lemma fderiv_radial {g : E → F} (hg : ContDiff ℝ ∞ g) (a : ℕ) :
    fderiv ℝ (radial a g) = radial (a + 1) (fderiv ℝ g) :=
  funext fun x => (hasFDerivAt_radial hg a x).fderiv

private lemma contDiff_radial {g : E → F} (hg : ContDiff ℝ ∞ g) (a : ℕ) :
    ContDiff ℝ ∞ (radial a g) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing a F with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop (disch := exact hg.continuous)) 0 1
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv, fderiv_radial hg]
    exact ⟨fun x => (hasFDerivAt_radial hg a x).differentiableAt, by simp,
      ih (hg.fderiv_right (by simp)) _⟩

private lemma norm_iteratedFDeriv_radial_le (n : ℕ) {g : E → F}
    (hg : ContDiff ℝ ∞ g) (a : ℕ) (x : E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y, ‖iteratedFDeriv ℝ n g y‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (radial a g) x‖ ≤ C := by
  induction n generalizing a F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at h ⊢
    unfold radial
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := C) (f := fun t => t ^ a • g (t • x))
    simpa using hb (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
      exact (mul_le_mul_of_nonneg_left (h _) (pow_nonneg ht.1.le _)).trans
        (by simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ ht.1.le ht.2) hC))
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv, fderiv_radial hg]
    exact ih (hg.fderiv_right (by simp)) (a + 1) (fun y => by
      rw [norm_iteratedFDeriv_fderiv]
      exact h y)

end RadialIntegral

private abbrev Tests := SchwartzMap Space ℂ
private abbrev Functional := Tests →L[ℝ] ℝ

-- Multiplication by a Schwartz cutoff makes the radial average Schwartz.
private def radialSchwartz (c : Tests) (a : ℕ) : Tests →L[ℝ] Tests := by
  refine SchwartzMap.mkCLM (fun (f : Tests) x => c x * radial a f x) ?_ ?_ ?_ ?_
  · intro f g x
    have hc (v : Tests) : Continuous (fun t : ℝ => t ^ a • v (t • x)) := by
      fun_prop (disch := exact v.continuous)
    simp only [radial, add_apply, smul_add]
    rw [intervalIntegral.integral_add ((hc f).intervalIntegrable 0 1) ((hc g).intervalIntegrable 0 1), mul_add]
  · intro r f x
    simp only [radial, smul_apply, RingHom.id_apply,
      smul_comm (_ ^ a : ℝ) r, intervalIntegral.integral_smul, mul_smul_comm]
  · intro f
    exact (c.smooth _).mul (contDiff_radial (f.smooth _) a)
  · rintro ⟨k, n⟩
    refine ⟨Finset.Iic (0, n), ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * SchwartzMap.seminorm ℝ k i c, by positivity, ?_⟩
    intro f x
    let C := (Finset.Iic (0, n)).sup (schwartzSeminormFamily ℝ Space ℂ) f
    have hc (i : ℕ) : ‖x‖ ^ k * ‖iteratedFDeriv ℝ i c x‖ ≤ SchwartzMap.seminorm ℝ k i c :=
      SchwartzMap.le_seminorm ℝ k i c x
    have hf (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i (radial a f) x‖ ≤ C := by
      apply norm_iteratedFDeriv_radial_le i (f.smooth _) a x (by positivity)
      intro y
      apply (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f i y).trans
      exact Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℝ Space ℂ)
        (b := (0, i)) (by simp [hi])) f
    change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => c y * radial a f y) x‖ ≤ _ * C
    apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le (c.smooth _)
      (contDiff_radial (f.smooth _) a) x (mod_cast le_top)) (by positivity)).trans
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ = (n.choose i : ℝ) * (‖x‖ ^ k * ‖iteratedFDeriv ℝ i c x‖) *
          ‖iteratedFDeriv ℝ (n - i) (radial a f) x‖ := by ring
      _ ≤ _ := by
        gcongr
        · exact hc i
        · exact hf _ (Nat.sub_le _ _)

private lemma radialSchwartz_apply (c : Tests) (a : ℕ) (f : Tests) (x : Space) :
    radialSchwartz c a f x = c x * radial a f x := rfl

private def bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private lemma bump_zero : bump 0 = 1 :=
  bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)

private def radiusSq (x : Space) : ℝ := ‖x‖ ^ 2

private lemma radiusSq_temperate : radiusSq.HasTemperateGrowth :=
  Function.hasTemperateGrowth_norm_sq Space

private def cutoff (x : Space) : ℝ := bump (radiusSq x)

private def cutoffTest : Tests := by
  refine HasCompactSupport.toSchwartzMap (f := fun x => (cutoff x : ℂ)) ?_ ?_
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 2)
    intro x hx
    contrapose hx
    rw [Function.notMem_support, Complex.ofReal_eq_zero]
    apply bump.zero_of_le_dist
    simp only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖), radiusSq]
    have h : 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    change (2 : ℝ) ≤ ‖x‖ ^ 2
    nlinarith
  · exact Complex.ofRealCLM.contDiff.comp (bump.contDiff.comp radiusSq_temperate.1)

@[simp] private lemma cutoffTest_apply (x : Space) : cutoffTest x = (cutoff x : ℂ) := rfl

private lemma bump_smooth : ContDiff ℝ ∞ (bump : ℝ → ℝ) := bump.contDiff

private lemma bump_deriv_smooth : ContDiff ℝ ∞ (deriv (bump : ℝ → ℝ)) :=
  ContDiff.deriv' (by simpa using bump_smooth)

-- The integral extends `(1 - bump s) / s` smoothly across zero.
private def exteriorWeight (s : ℝ) : ℝ :=
  -radial 0 (deriv (bump : ℝ → ℝ)) s

private lemma exteriorWeight_temperate : exteriorWeight.HasTemperateGrowth := by
  have hd := bump_deriv_smooth
  let d := bump.hasCompactSupport.deriv.toSchwartzMap hd
  apply Function.HasTemperateGrowth.neg
  refine ⟨contDiff_radial hd 0, fun n => ⟨0, SchwartzMap.seminorm ℝ 0 n d, fun s => ?_⟩⟩
  rw [pow_zero, mul_one]
  exact norm_iteratedFDeriv_radial_le n hd 0 s (apply_nonneg _ _)
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ d n)

private lemma radius_mul_exteriorWeight (s : ℝ) : s * exteriorWeight s = 1 - bump s := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => bump (t • s)) (s * deriv (bump : ℝ → ℝ) (t • s)) t := by
    intro t
    have hb := (bump_smooth.differentiable (by simp) (t • s)).hasDerivAt
    simpa [smul_eq_mul, mul_comm, Function.comp_def] using hb.comp t ((hasDerivAt_id' t).mul_const s)
  have hc : Continuous (fun t : ℝ => s * deriv (bump : ℝ → ℝ) (t • s)) := by
    have := bump_deriv_smooth.continuous
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul, one_smul, zero_smul, bump_zero] at h
  simp only [exteriorWeight, radial, pow_zero, one_smul, mul_neg]
  linarith

private def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

private def coord (i : Fin 3) : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i

@[simp] private lemma coord_apply (i : Fin 3) (x : Space) : coord i x = x i := rfl

private lemma sum_coord_axis (x : Space) : ∑ i, coord i x • axis i = x := by
  ext j
  simp [axis, Pi.single_apply, mul_ite]

private def direction (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin 3) :
    SchwartzMap Space F →L[ℝ] SchwartzMap Space F :=
  (SchwartzMap.evalCLM ℝ Space F (axis i)).comp (SchwartzMap.fderivCLM ℝ Space F)

@[simp] private lemma direction_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (f : SchwartzMap Space F) (x : Space) :
    direction F i f x = fderiv ℝ f x (axis i) := rfl

private def multiply (g : Space → ℝ) : Tests →L[ℝ] Tests := SchwartzMap.smulLeftCLM ℂ g

private lemma multiply_apply {g : Space → ℝ} (hg : g.HasTemperateGrowth) (f : Tests) (x : Space) :
    multiply g f x = g x • f x := SchwartzMap.smulLeftCLM_apply_apply hg f x

private def coordinateMul (i : Fin 3) : Tests →L[ℝ] Tests := multiply (coord i)

@[simp] private lemma coordinateMul_apply (i : Fin 3) (f : Tests) (x : Space) :
    coordinateMul i f x = coord i x • f x := multiply_apply (coord i).hasTemperateGrowth f x

private def exterior (i : Fin 3) : Tests →L[ℝ] Tests :=
  multiply (fun x => exteriorWeight (radiusSq x) * coord i x)

@[simp] private lemma exterior_apply (i : Fin 3) (f : Tests) (x : Space) :
    exterior i f x = (exteriorWeight (radiusSq x) * coord i x) • f x :=
  multiply_apply ((exteriorWeight_temperate.comp radiusSq_temperate).mul (coord i).hasTemperateGrowth) f x

private def homotopy (a : ℕ) (i : Fin 3) : Tests →L[ℝ] Tests :=
  (radialSchwartz cutoffTest a).comp (direction ℂ i) + exterior i

@[simp] private lemma homotopy_apply (a : ℕ) (i : Fin 3) (f : Tests) (x : Space) :
    homotopy a i f x = cutoff x • radial a (direction ℂ i f) x +
      (exteriorWeight (radiusSq x) * coord i x) • f x := by
  change radialSchwartz cutoffTest a (direction ℂ i f) x + exterior i f x = _
  rw [exterior_apply, radialSchwartz_apply, Complex.real_smul]
  rfl

private lemma direction_coordinateMul (i j : Fin 3) (f : Tests) (x : Space) :
    direction ℂ i (coordinateMul j f) x =
      coord j (axis i) • f x + coord j x • direction ℂ i f x := by
  have h := (coord j).hasFDerivAt.smul (f.hasFDerivAt x)
  have heq : (coordinateMul j f : Space → ℂ) = fun y => coord j y • f y :=
    funext (coordinateMul_apply j f)
  rw [direction_apply, heq]
  change fderiv ℝ (⇑(coord j) • ⇑f) x (axis i) = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, direction_apply, add_comm]

private lemma homotopy_coordinateMul (i j : Fin 3) (f : Tests) :
    homotopy 0 i (coordinateMul j f) = coord j (axis i) • radialSchwartz cutoffTest 0 f +
      coordinateMul j (homotopy 1 i f) := by
  ext1 x
  have h (t : ℝ) : direction ℂ i (coordinateMul j f) (t • x) =
      coord j (axis i) • f (t • x) + coord j x • (t • direction ℂ i f (t • x)) := by
    rw [direction_coordinateMul, (coord j).map_smul, smul_eq_mul, smul_smul, mul_comm t, ← smul_smul]
  have hrad : radial 0 (direction ℂ i (coordinateMul j f)) x =
      coord j (axis i) • radial 0 f x + coord j x • radial 1 (direction ℂ i f) x := by
    simp only [radial, pow_zero, pow_one, one_smul]
    simp_rw [h]
    have h₁ : Continuous (fun t : ℝ => coord j (axis i) • f (t • x)) := by
      fun_prop (disch := exact f.continuous)
    have h₂ : Continuous (fun t : ℝ => coord j x • (t • direction ℂ i f (t • x))) := by
      have := (direction ℂ i f).continuous
      fun_prop
    rw [intervalIntegral.integral_add (h₁.intervalIntegrable 0 1) (h₂.intervalIntegrable 0 1),
      intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  simp only [homotopy_apply, coordinateMul_apply, add_apply, smul_apply, radialSchwartz_apply,
    hrad, cutoffTest_apply, ← Complex.real_smul, smul_add]
  rw [smul_comm (cutoff x) (coord j (axis i)), smul_comm (cutoff x) (coord j x),
    smul_comm (exteriorWeight (radiusSq x) * coord i x) (coord j x), add_assoc]

private lemma radial_euler (f : Tests) (x : Space) :
    radial 0 f x + ∑ i, coord i x • radial 1 (direction ℂ i f) x = f x := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => t • f (t • x))
      (f (t • x) + ∑ i, coord i x • (t • direction ℂ i f (t • x))) t := by
    have hcomp : HasDerivAt (fun t : ℝ => f (t • x)) (fderiv ℝ f (t • x) x) t := by
      simpa only [Function.comp_def, one_smul] using
        (f.hasFDerivAt (t • x)).comp_hasDerivAt t ((hasDerivAt_id' t).smul_const x)
    have h := (hasDerivAt_id' t).smul hcomp
    have hsum : (∑ i, coord i x • t • direction ℂ i f (t • x)) =
        t • fderiv ℝ f (t • x) x := by
      calc
        _ = ∑ i, t • (fderiv ℝ f (t • x) (coord i x • axis i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [direction_apply, map_smul, smul_comm (coord i x) t]
        _ = _ := by rw [← Finset.smul_sum, ← map_sum, sum_coord_axis]
    rw [hsum]
    change HasDerivAt ((fun t : ℝ => t) • (fun t : ℝ => f (t • x))) _ t
    simpa only [one_smul, add_comm] using h
  have hf : Continuous (fun t : ℝ => f (t • x)) := by fun_prop (disch := exact f.continuous)
  have hg (i : Fin 3) : Continuous (fun t : ℝ => coord i x • (t • direction ℂ i f (t • x))) := by
    have := (direction ℂ i f).continuous
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((hf.add (continuous_finsetSum _ fun i _ => hg i)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add (hf.intervalIntegrable 0 1)
    ((continuous_finsetSum _ fun i _ => hg i).intervalIntegrable 0 1),
    intervalIntegral.integral_finsetSum (fun i _ => (hg i).intervalIntegrable 0 1)] at hint
  simpa only [radial, pow_zero, one_smul, pow_one, intervalIntegral.integral_smul,
    zero_smul, sub_zero] using hint

private lemma homotopy_identity (f : Tests) :
    radialSchwartz cutoffTest 0 f + ∑ i, coordinateMul i (homotopy 1 i f) = f := by
  ext1 x
  simp only [add_apply, sum_apply, coordinateMul_apply, homotopy_apply, radialSchwartz_apply,
    cutoffTest_apply, ← Complex.real_smul, smul_add, Finset.sum_add_distrib,
    smul_comm (coord _ _) (cutoff _), ← Finset.smul_sum]
  rw [← add_assoc, ← smul_add, radial_euler]
  simp_rw [smul_smul, mul_left_comm (coord _ _) (exteriorWeight _), ← Finset.sum_smul,
    ← Finset.mul_sum, ← pow_two]
  have hq : (∑ i, (coord i x) ^ 2) = radiusSq x := (EuclideanSpace.real_norm_sq_eq x).symm
  rw [hq, mul_comm (exteriorWeight _), radius_mul_exteriorWeight, ← add_smul]
  simp [cutoff]

-- The two homotopy identities give a primitive for the transposed coordinate multipliers.
private lemma coordinate_potential (T : Fin 3 → Functional)
    (hT : ∀ i j g, T i (coordinateMul j g) = T j (coordinateMul i g)) :
    ∃ U : Functional, ∀ j g, U (coordinateMul j g) = T j g := by
  refine ⟨∑ i, (T i).comp (homotopy 0 i), ?_⟩
  intro j f
  simp only [sum_apply, ContinuousLinearMap.comp_apply, homotopy_coordinateMul,
    map_add, map_smul, Finset.sum_add_distrib]
  have hsum : (∑ i, T i (coordinateMul j (homotopy 1 i f))) =
      T j (∑ i, coordinateMul i (homotopy 1 i f)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hT i j _
  have hdiag : (∑ i, coord j (axis i) • T i (radialSchwartz cutoffTest 0 f)) =
      T j (radialSchwartz cutoffTest 0 f) := by
    simp [axis]
  rw [hsum, hdiag, ← map_add, homotopy_identity]

private def fourier : Tests ≃L[ℝ] Tests := FourierTransform.fourierCLE ℝ Tests

private def fourierFactor : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)

private lemma fourierFactor_ne : fourierFactor ≠ 0 := by
  simp [fourierFactor, Real.pi_ne_zero, Complex.I_ne_zero]

open scoped LineDeriv in
private lemma direction_fourier (i : Fin 3) (f : Tests) :
    direction ℂ i (fourier f) = fourier (fourierFactor • coordinateMul i f) := by
  change ∂_{axis i} (𝓕 f) = 𝓕 (fourierFactor • coordinateMul i f)
  rw [SchwartzMap.lineDerivOp_fourier_eq]
  have hcoord : (fun x : Space => inner ℝ x (axis i)) = ⇑(coord i) := by
    funext x
    simp [axis, EuclideanSpace.inner_single_right]
  rw [hcoord]
  rfl

private lemma coordinateMul_complex_smul (i : Fin 3) (c : ℂ) (g : Tests) :
    coordinateMul i (c • g) = c • coordinateMul i g := by
  ext1 x
  simp only [coordinateMul_apply, smul_apply, smul_comm (coord i x) c]

private lemma direction_postcomp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin 3) (L : E →L[ℝ] F)
    (g : SchwartzMap Space E) :
    direction F i (SchwartzMap.postcompCLM L g) =
      SchwartzMap.postcompCLM L (direction E i g) := by
  ext1 x
  simp only [direction_apply, SchwartzMap.postcompCLM_apply]
  exact congrArg (fun l : Space →L[ℝ] F => l (axis i))
    (L.hasFDerivAt.comp x (g.hasFDerivAt x)).fderiv

private lemma curl_compatibility (f : VectorDistribution) (hf : curl f = 0) (i j : Fin 3)
    (g : SchwartzMap Space ℝ) : f i (direction ℝ j g) = f j (direction ℝ i g) := by
  have h₀ : partialDerivative 1 (f 2) = partialDerivative 2 (f 1) :=
    sub_eq_zero.mp (congrFun hf 0)
  have h₁ : partialDerivative 2 (f 0) = partialDerivative 0 (f 2) :=
    sub_eq_zero.mp (congrFun hf 1)
  have h₂ : partialDerivative 0 (f 1) = partialDerivative 1 (f 0) :=
    sub_eq_zero.mp (congrFun hf 2)
  have h : partialDerivative j (f i) = partialDerivative i (f j) := by
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact h₀
      | exact h₀.symm
      | exact h₁
      | exact h₁.symm
      | exact h₂
      | exact h₂.symm
  exact neg_injective (congrArg (fun t : ScalarDistribution => t g) h)

private def complexScale (c : ℂ) : Tests →L[ℝ] Tests := c • ContinuousLinearMap.id ℝ Tests

private lemma realPart_ofReal (g : SchwartzMap Space ℝ) :
    SchwartzMap.postcompCLM Complex.reCLM (SchwartzMap.postcompCLM Complex.ofRealCLM g) = g := by
  ext1 x
  simp [SchwartzMap.postcompCLM_apply]

private theorem tempered_poincare (f : VectorDistribution) (hf : curl f = 0) :
    ∃ u : ScalarDistribution, gradient u = f := by
  let T (i : Fin 3) : Functional :=
    (f i).comp ((SchwartzMap.postcompCLM Complex.reCLM).comp fourier.toContinuousLinearMap)
  have hT (i j : Fin 3) (g : Tests) : T i (coordinateMul j g) = T j (coordinateMul i g) := by
    have h := curl_compatibility f hf i j
      (SchwartzMap.postcompCLM Complex.reCLM (fourier (fourierFactor⁻¹ • g)))
    simp only [direction_postcomp, direction_fourier, coordinateMul_complex_smul,
      smul_smul, mul_inv_cancel₀ fourierFactor_ne, one_smul] at h
    exact h
  obtain ⟨U, hU⟩ := coordinate_potential T hT
  let fromReal := SchwartzMap.postcompCLM (E := Space) Complex.ofRealCLM
  refine ⟨-(U.comp ((complexScale fourierFactor⁻¹).comp
    (fourier.symm.toContinuousLinearMap.comp fromReal))), ?_⟩
  funext i
  ext g
  change -(-U (fourierFactor⁻¹ • fourier.symm (fromReal (direction ℝ i g)))) = f i g
  have hD : direction ℂ i (fromReal g) =
      fourier (fourierFactor • coordinateMul i (fourier.symm (fromReal g))) := by
    conv_lhs => rw [← fourier.apply_symm_apply (fromReal g)]
    exact direction_fourier i _
  have hreal : fromReal (direction ℝ i g) = direction ℂ i (fromReal g) :=
    (direction_postcomp i Complex.ofRealCLM g).symm
  rw [neg_neg, hreal, hD, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
    inv_mul_cancel₀ fourierFactor_ne, one_smul, hU]
  change f i (SchwartzMap.postcompCLM Complex.reCLM (fourier (fourier.symm (fromReal g)))) = f i g
  rw [ContinuousLinearEquiv.apply_symm_apply, realPart_ofReal]

end
end OMA.P_mo_382474

theorem OMA.solution : type_of% @OMA.S_mo_382474.main :=
  OMA.P_mo_382474.tempered_poincare
