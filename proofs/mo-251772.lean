import OMAStatements.S_mo_251772
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_251772
open scoped BigOperators Manifold ContDiff

namespace OMA.Mo251772

noncomputable section

section Algebra

variable {A : Type*} [CommRing A] [Algebra ℝ A]

private abbrev delta (a : A) (D : Module.End ℝ A) : Module.End ℝ A :=
  OMA.S_mo_251772.comm D (mulOp a)

private lemma mul_apply (a f : A) : mulOp a f = a * f := rfl

private lemma mul_nsmul_id (n : ℕ) : mulOp (n • (1 : A)) = n • (1 : Module.End ℝ A) := by
  ext f
  simp [mul_apply, nsmul_eq_mul]

private lemma comm_mul (D E F : Module.End ℝ A) :
    OMA.S_mo_251772.comm (D * E) F = D * OMA.S_mo_251772.comm E F + OMA.S_mo_251772.comm D F * E := by
  change D * E * F - F * (D * E) = D * (E * F - F * E) + (D * F - F * D) * E
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private def commAdd (F : Module.End ℝ A) : Module.End ℝ A →+ Module.End ℝ A where
  toFun D := OMA.S_mo_251772.comm D F
  map_zero' := by change 0 * F - F * 0 = 0; simp
  map_add' D E := by
    change (D + E) * F - F * (D + E) = D * F - F * D + (E * F - F * E)
    simp only [add_mul, mul_add]
    abel

private lemma comm_m (a b : A) : OMA.S_mo_251772.comm (mulOp a) (mulOp b) = 0 := by
  ext f
  simp [OMA.S_mo_251772.comm, mul_apply, mul_left_comm]

private lemma comm_swap (a b : A) (D : Module.End ℝ A) : delta a (delta b D) = delta b (delta a D) := by
  have h : mulOp b * mulOp a = mulOp a * mulOp b := sub_eq_zero.mp (comm_m b a)
  change (D * mulOp b - mulOp b * D) * mulOp a - mulOp a * (D * mulOp b - mulOp b * D) =
    (D * mulOp a - mulOp a * D) * mulOp b - mulOp b * (D * mulOp a - mulOp a * D)
  simp only [sub_mul, mul_sub, mul_assoc, h]
  rw [← mul_assoc (mulOp a) (mulOp b) D, ← mul_assoc (mulOp b) (mulOp a) D, h]
  abel

private lemma comm_der (B : Derivation ℝ A A) (a : A) :
    delta a B.toLinearMap = mulOp (B a) := by
  ext f
  simp [OMA.S_mo_251772.comm, mul_apply, B.leibniz, smul_eq_mul, mul_comm, Derivation.coeFn_coe]

private lemma low_succ (q : ℕ) (D : Module.End ℝ A) :
    OrderLT (q + 1) D ↔ ∀ a : A, OrderLT q (delta a D) := by
  cases q with
  | succ q => rfl
  | zero =>
    change (∃ a : A, D = mulOp a) ↔ ∀ a : A, delta a D = 0
    refine ⟨?_, ?_⟩
    · rintro ⟨a, rfl⟩ b
      exact comm_m a b
    · intro h
      refine ⟨D 1, ?_⟩
      ext f
      have hh := DFunLike.congr_fun (h f) 1
      simpa [OMA.S_mo_251772.comm, mul_apply, mul_comm, sub_eq_zero] using hh

private lemma low_sub (q : ℕ) (D E : Module.End ℝ A) (hD : OrderLT q D) (hE : OrderLT q E) :
    OrderLT q (D - E) := by
  induction q generalizing D E with
  | zero => change D = 0 at hD; change E = 0 at hE; simp [OrderLT, hD, hE]
  | succ q ih =>
    rw [low_succ] at hD hE ⊢
    intro a
    change OrderLT q (commAdd (mulOp a) (D - E))
    rw [map_sub]
    exact ih _ _ (hD a) (hE a)

private def firstDer (D : Module.End ℝ A) (h : OrderLT 2 D) : Derivation ℝ A A where
  toLinearMap := D - mulOp (D 1)
  map_one_eq_zero' := by simp [mul_apply]
  leibniz' a b := by
    have hc : delta a D = mulOp ((delta a D) 1) := by
      obtain ⟨c, hc⟩ := (low_succ 1 D).mp h a
      rw [hc, mul_apply, mul_one]
    have hb := DFunLike.congr_fun hc b
    simp only [OMA.S_mo_251772.comm, LinearMap.sub_apply, LinearMap.comp_apply, mul_apply, mul_one] at hb
    simp only [LinearMap.sub_apply, mul_apply, smul_eq_mul]
    rw [sub_eq_iff_eq_add.mp hb]
    ring

private lemma firstDer_comm (D : Module.End ℝ A) (h : OrderLT 2 D) (a : A) :
    delta a D = mulOp (firstDer D h a) := by
  obtain ⟨c, hc⟩ := (low_succ 1 D).mp h a
  have hc' := DFunLike.congr_fun hc 1
  simp only [OMA.S_mo_251772.comm, LinearMap.sub_apply, LinearMap.comp_apply, mul_apply, mul_one] at hc'
  rw [hc, ← hc']
  change mulOp (D a - a * D 1) = mulOp (D a - mulOp (D 1) a)
  rw [mul_apply, mul_comm a]

variable {ι : Type*} [Fintype ι] (a : ι → A) (b : ι → Derivation ℝ A A)

private def contraction (f : A) (D : Module.End ℝ A) : Module.End ℝ A :=
  ∑ i, mulOp (b i f) * delta (a i) D

private def degreeOp (D : Module.End ℝ A) : Module.End ℝ A :=
  ∑ i, (b i).toLinearMap * delta (a i) D

private lemma comm_sum_mul (x : A) (P Q : ι → Module.End ℝ A) :
    delta x (∑ i, P i * Q i) = ∑ i, (P i * delta x (Q i) + delta x (P i) * Q i) := by
  change commAdd (mulOp x) (∑ i, P i * Q i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => comm_mul _ _ _

private lemma comm_contraction (f x : A) (D : Module.End ℝ A) :
    delta x (contraction a b f D) = contraction a b f (delta x D) := by
  unfold contraction
  rw [comm_sum_mul]
  simp only [comm_m, zero_mul, add_zero, comm_swap x]

private lemma comm_degreeOp (x : A) (D : Module.End ℝ A) :
    delta x (degreeOp a b D) = degreeOp a b (delta x D) + contraction a b x D := by
  unfold degreeOp contraction
  rw [comm_sum_mul]
  simp only [comm_der, comm_swap x, Finset.sum_add_distrib]

/-- Contracting a commutator with the frame agrees with the commutator by the
given function, modulo operators of one lower order. -/
private lemma contraction_low
    (frame : ∀ (X : Derivation ℝ A A) (f : A), ∑ i, b i f * X (a i) = X f)
    (q : ℕ) (f : A) (D : Module.End ℝ A) (h : OrderLT (q + 2) D) :
    OrderLT q (contraction a b f D - delta f D) := by
  induction q generalizing D with
  | zero =>
    change contraction a b f D - delta f D = 0
    simp only [sub_eq_zero, contraction, firstDer_comm D h]
    ext g
    simp only [LinearMap.sum_apply, Module.End.mul_apply, mul_apply, ← mul_assoc,
      ← Finset.sum_mul, frame]
  | succ q ih =>
    rw [low_succ]
    intro x
    change OrderLT q (commAdd (mulOp x) (contraction a b f D - delta f D))
    rw [map_sub]
    change OrderLT q (delta x (contraction a b f D) - delta x (delta f D))
    rw [comm_contraction, comm_swap x]
    exact ih (delta x D) ((low_succ _ _).mp h x)

/-- After taking a commutator the induction contributes one fewer degree,
and the frame contraction supplies the missing commutator. -/
private lemma degree_low
    (frame : ∀ (X : Derivation ℝ A A) (f : A), ∑ i, b i f * X (a i) = X f)
    (q : ℕ) (D : Module.End ℝ A) (h : OrderLT (q + 1) D) :
    OrderLT q (q • D - degreeOp a b D) := by
  induction q generalizing D with
  | zero =>
    obtain ⟨c, rfl⟩ := h
    simp [OrderLT, degreeOp, comm_m]
  | succ q ih =>
    rw [low_succ]
    intro x
    change OrderLT q (commAdd (mulOp x) ((q + 1) • D - degreeOp a b D))
    rw [map_sub, map_nsmul]
    change OrderLT q ((q + 1) • delta x D - delta x (degreeOp a b D))
    rw [comm_degreeOp, succ_nsmul]
    have he : q • delta x D + delta x D - (degreeOp a b (delta x D) + contraction a b x D) =
        (q • delta x D - degreeOp a b (delta x D)) - (contraction a b x D - delta x D) := by abel
    rw [he]
    exact low_sub _ _ _ (ih _ ((low_succ _ _).mp h x)) (contraction_low a b frame q x D h)

private lemma trace_comm (n : ℕ) (trace : ∑ i, b i (a i) = n • (1 : A)) :
    ∑ i, delta (a i) (b i).toLinearMap = n • (1 : Module.End ℝ A) := by
  ext f
  simp only [comm_der, LinearMap.sum_apply, mul_apply, ← Finset.sum_mul, trace]
  rw [← mul_apply, mul_nsmul_id]

private lemma comm_sum_degree (n : ℕ) (trace : ∑ i, b i (a i) = n • (1 : A)) (D : Module.End ℝ A) :
    (∑ i, delta (a i) ((b i).toLinearMap * D)) = n • D + degreeOp a b D := by
  simp only [comm_mul, Finset.sum_add_distrib, degreeOp, ← Finset.sum_mul, trace_comm a b n trace,
    nsmul_eq_mul, mul_one, add_comm]

end Algebra

open Set Filter MeasureTheory
open scoped Topology ENNReal Interval

private abbrev segmentMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

section Integration

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [NormedSpace ℝ E] [NormedSpace ℝ V] [CompleteSpace V] in
private lemma uniform_bound (G : E × ℝ → V) (hG : Continuous G) (x : E) :
    ∃ C : ℝ, ∀ᵐ t ∂segmentMeasure, ∀ y ∈ Metric.closedBall x 1, ‖G (y, t)‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).bddAbove_image
      hG.norm.continuousOn
  refine ⟨C, (ae_restrict_mem measurableSet_Ioc).mono fun t ht y hy => ?_⟩
  exact hC ⟨(y, t), ⟨hy, Ioc_subset_Icc_self ht⟩, rfl⟩

private lemma integral_contDiff_nat (k : ℕ) {G : E × ℝ → V} (hG : ContDiff ℝ k G) :
    ContDiff ℝ k (fun x => ∫ t, G (x, t) ∂segmentMeasure) := by
  induction k generalizing V with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero] at hG ⊢
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨C, hC⟩ := uniform_bound _ hG x
    exact continuousAt_of_dominated
      (.of_forall fun y => (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.mem_of_superset (Metric.closedBall_mem_nhds x zero_lt_one)
        (fun y hy => hC.mono fun t ht => ht y hy))
      (integrable_const C)
      (.of_forall fun t => (hG.comp (continuous_id.prodMk continuous_const)).continuousAt)
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv] at ⊢
    let L := ContinuousLinearMap.inl ℝ E ℝ
    let G' : E × ℝ → E →L[ℝ] V := fun p => (fderiv ℝ G p).comp L
    have hG' : ContDiff ℝ k G' :=
      ((ContinuousLinearMap.compL ℝ E (E × ℝ) V).flip L).contDiff.comp
        (hG.fderiv_right (by simp))
    have hd (x : E) : HasFDerivAt (fun y => ∫ t, G (y, t) ∂segmentMeasure)
        (∫ t, G' (x, t) ∂segmentMeasure) x := by
      obtain ⟨C, hC⟩ := uniform_bound G' hG'.continuous x
      have hDiff := hG.differentiable (by simp)
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := segmentMeasure)
        (F := fun y t => G (y, t)) (F' := fun y t => G' (y, t))
        (Metric.closedBall_mem_nhds x zero_lt_one) ?_ ?_ ?_ ?_ (integrable_const C) ?_
      · exact .of_forall fun y =>
          (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · exact ((hG.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          |>.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      · exact (hG'.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · exact hC
      · refine .of_forall fun t y _ => ?_
        have hpair : HasFDerivAt (fun x : E => (x, t)) L y :=
          (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
        exact (hDiff (y, t)).hasFDerivAt.comp y hpair
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    have hh : fderiv ℝ (fun y => ∫ t, G (y, t) ∂segmentMeasure) =
        fun y => ∫ t, G' (y, t) ∂segmentMeasure := funext fun y => (hd y).fderiv
    rw [hh]
    exact ih hG'

private lemma integral_smooth {G : E × ℝ → V} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun x => ∫ t, G (x, t) ∂segmentMeasure) := by
  rw [contDiff_infty] at hG ⊢
  exact fun k => integral_contDiff_nat k (hG k)

end Integration

private abbrev CoordSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev euclideanBasis (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

section Euclidean

variable {n : ℕ}

/-- The fundamental theorem of calculus along a segment gives smooth coefficients
for the difference from a fixed point. -/
private lemma smooth_difference (g : CoordSpace n → ℝ) (hg : ContDiff ℝ ∞ g) (z : CoordSpace n) :
    ∃ c : Fin n → CoordSpace n → ℝ, (∀ j, ContDiff ℝ ∞ (c j)) ∧
      (∀ j, c j z = fderiv ℝ g z (euclideanBasis n j)) ∧
      ∀ y, g y - g z = ∑ j, (y j - z j) * c j y := by
  let path : CoordSpace n × ℝ → CoordSpace n := fun p => z + p.2 • (p.1 - z)
  have hpath : ContDiff ℝ ∞ path :=
    contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))
  let G (j : Fin n) (p : CoordSpace n × ℝ) := fderiv ℝ g (path p) (euclideanBasis n j)
  have hG (j : Fin n) : ContDiff ℝ ∞ (G j) :=
    (ContinuousLinearMap.apply ℝ ℝ (euclideanBasis n j)).contDiff.comp
      ((hg.fderiv_right (by simp)).comp hpath)
  refine ⟨fun j y => ∫ t, G j (y, t) ∂segmentMeasure, fun j => integral_smooth (hG j), ?_, ?_⟩
  · intro j
    simp [G, path, segmentMeasure]
  · intro y
    have hder (t : ℝ) : HasDerivAt (fun t => g (path (y, t)))
        (fderiv ℝ g (path (y, t)) (y - z)) t := by
      have hp : HasDerivAt (fun t => path (y, t)) (y - z) t := by
        simpa [path] using ((hasDerivAt_id t).smul_const (y - z)).const_add z
      exact ((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hp
    have hcont : Continuous fun t => fderiv ℝ g (path (y, t)) (y - z) :=
      (ContinuousLinearMap.apply ℝ ℝ (y - z)).continuous.comp
        ((hg.continuous_fderiv (by simp)).comp
          (hpath.continuous.comp (continuous_const.prodMk continuous_id)))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hder t) (hcont.intervalIntegrable (μ := volume) 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one] at hFTC
    have hzero : path (y, 0) = z := by simp [path]
    have hone : path (y, 1) = y := by simp [path]
    change (∫ t, fderiv ℝ g (path (y, t)) (y - z) ∂segmentMeasure) =
      g (path (y, 1)) - g (path (y, 0)) at hFTC
    rw [hzero, hone] at hFTC
    rw [← hFTC]
    have hpoint (t : ℝ) : fderiv ℝ g (path (y, t)) (y - z) =
        ∑ j : Fin n, (y j - z j) * G j (y, t) := by
      conv_lhs => arg 2; rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (y - z)]
      simp [G, EuclideanSpace.basisFun_repr, smul_eq_mul]
    change (∫ t, fderiv ℝ g (path (y, t)) (y - z) ∂segmentMeasure) = _
    simp_rw [hpoint]
    rw [integral_finsetSum]
    · simp [integral_const_mul]
    · intro j _
      exact (((hG j).continuous.comp
        (continuous_const.prodMk continuous_id)).const_mul _
        |>.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

end Euclidean

private abbrev realModel (n : ℕ) := modelWithCornersSelf ℝ (CoordSpace n)

private abbrev ChartMap (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (CoordSpace n) M] :=
  C^∞⟮realModel n, M; realModel n, CoordSpace n⟯

private abbrev euclideanChart (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (CoordSpace n) M] (p : M) := chartAt (CoordSpace n) p

section Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (CoordSpace n) M]
  [IsManifold (realModel n) ∞ M]

private abbrev valueAt (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordSpace n) M]
    (x : M) : Functions n M →+* ℝ :=
  ContMDiffMap.evalRingHom x

private def coord (F : ChartMap n M) (j : Fin n) : Functions n M :=
  ⟨fun x => F x j, (PiLp.proj 2 (β := fun _ : Fin n => ℝ) j).contDiff.contMDiff.comp F.contMDiff⟩

private lemma deriv_germ (X : Derivation ℝ (Functions n M) (Functions n M)) {x : M} {f g : Functions n M}
    (h : (f : M → ℝ) =ᶠ[𝓝 x] g) : X f x = X g x := by
  obtain ⟨β, hβ, -⟩ :=
    ((SmoothBumpFunction.nhds_basis_support (I := realModel n) h).mem_iff).mp (show (univ : Set M) ∈ 𝓝 x from univ_mem)
  let u : Functions n M := ⟨β, β.contMDiff⟩
  have he : u * f = u * g := by
    ext y
    change β y * f y = β y * g y
    by_cases hy : y ∈ Function.support β
    · rw [hβ (subset_tsupport _ hy)]
    · simp [Function.notMem_support.mp hy]
  have hX := congrArg (fun v : Functions n M => v x) (congrArg X he)
  rw [X.leibniz, X.leibniz] at hX
  change β x * X f x + f x * X u x = β x * X g x + g x * X u x at hX
  have heq : f x = g x := h.eq_of_nhds
  rw [β.eq_one, heq, one_mul, one_mul] at hX
  exact add_right_cancel hX

omit [T2Space M] [IsManifold (realModel n) ∞ M] in
private lemma deriv_comp (X : Derivation ℝ (Functions n M) (Functions n M)) (F : ChartMap n M) (x : M)
    (g : CoordSpace n → ℝ) (hg : ContDiff ℝ ∞ g) :
    X (⟨g ∘ F, hg.contMDiff.comp F.contMDiff⟩ : Functions n M) x =
      ∑ j : Fin n, fderiv ℝ g (F x) (euclideanBasis n j) * X (coord F j) x := by
  obtain ⟨c, hc, hcz, he⟩ := smooth_difference g hg (F x)
  let c' (j : Fin n) : Functions n M := ⟨c j ∘ F, (hc j).contMDiff.comp F.contMDiff⟩
  let k : Functions n M := algebraMap ℝ (Functions n M) (g (F x))
  let k' (j : Fin n) : Functions n M := algebraMap ℝ (Functions n M) (F x j)
  let f : Functions n M := ⟨g ∘ F, hg.contMDiff.comp F.contMDiff⟩
  have hf : f = k + ∑ j, (coord F j - k' j) * c' j := by
    ext y
    have H := he (F y)
    change valueAt n y f = valueAt n y (k + ∑ j, (coord F j - k' j) * c' j)
    rw [map_add, map_sum]
    change g (F y) = g (F x) + ∑ j, (F y j - F x j) * c j (F y)
    linarith
  change X f x = _
  rw [hf, map_add, X.map_algebraMap, zero_add, map_sum]
  change valueAt n x (∑ j, X ((coord F j - k' j) * c' j)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [X.leibniz, map_sub, X.map_algebraMap, sub_zero]
  change (F x j - F x j) * X (c' j) x + c j (F x) * X (coord F j) x = _
  rw [sub_self, zero_mul, zero_add, hcz]

omit [T2Space M] in
private lemma chartForm_smooth (p : M) (f : Functions n M) :
    ContDiffOn ℝ ∞ (f ∘ (euclideanChart n p).symm) (euclideanChart n p).target := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact f.contMDiff.comp_contMDiffOn contMDiffOn_chart_symm

omit [T2Space M] in
/-- A smooth function on a chart has a global Euclidean representative near each chart point. -/
private lemma chartForm_extend (p : M) (f : Functions n M) {z : CoordSpace n} (hz : z ∈ (euclideanChart n p).target) :
    ∃ g : CoordSpace n → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 z] f ∘ (euclideanChart n p).symm := by
  obtain ⟨β, hβ, -⟩ := ((SmoothBumpFunction.nhds_basis_support (I := realModel n)
    ((euclideanChart n p).open_target.mem_nhds hz)).mem_iff).mp (show (univ : Set (CoordSpace n)) ∈ 𝓝 z from univ_mem)
  refine ⟨fun y => β y • f ((euclideanChart n p).symm y), ?_, ?_⟩
  · apply contMDiff_iff_contDiff.mp
    apply contMDiff_of_tsupport
    intro y hy
    refine β.contMDiffAt.smul ?_
    have hy' := hβ (tsupport_smul_subset_left (β : CoordSpace n → ℝ)
      (f ∘ (euclideanChart n p).symm) hy)
    exact ((chartForm_smooth p f y hy').contDiffAt
      ((euclideanChart n p).open_target.mem_nhds hy')).contMDiffAt
  · filter_upwards [β.eventuallyEq_one] with y hy
    change β y = 1 at hy
    simp [hy]

private def chartDerivative (p : M) (j : Fin n) (f : Functions n M) (x : M) : ℝ :=
  fderiv ℝ (f ∘ (euclideanChart n p).symm) (euclideanChart n p x) (euclideanBasis n j)

/-- A global system of cutoff coordinates gives the chain rule on the chart where it agrees
with the chart coordinates. -/
private lemma deriv_chart (X : Derivation ℝ (Functions n M) (Functions n M)) (p : M) (F : ChartMap n M) (f : Functions n M)
    {x : M} (hx : x ∈ (euclideanChart n p).source) (hF : (F : M → CoordSpace n) =ᶠ[𝓝 x] euclideanChart n p) :
    X f x = ∑ j : Fin n, chartDerivative p j f x * X (coord F j) x := by
  let C := euclideanChart n p
  obtain ⟨g, hg, hge⟩ := chartForm_extend p f (C.map_source hx)
  let f' : Functions n M := ⟨g ∘ F, hg.contMDiff.comp F.contMDiff⟩
  have hFx : F x = C x := hF.eq_of_nhds
  have hcomp : (f' : M → ℝ) =ᶠ[𝓝 x] f := by
    have hcont : Tendsto F (𝓝 x) (𝓝 (C x)) := hFx ▸ F.contMDiff.continuous.continuousAt
    filter_upwards [hF, hcont.eventually hge, C.open_source.mem_nhds hx] with y hy hg' hyS
    change F y = C y at hy
    change g (F y) = f y
    change g (F y) = f (C.symm (F y)) at hg'
    rw [hg', hy, C.left_inv hyS]
  rw [← deriv_germ X hcomp]
  change X (⟨g ∘ F, hg.contMDiff.comp F.contMDiff⟩ : Functions n M) x = _
  rw [deriv_comp X F x g hg, hFx, hge.fderiv_eq]
  rfl

omit [T2Space M] in
private lemma chartForm_hasFDerivAt (p : M) (f : Functions n M) {x : M}
    (hx : x ∈ (euclideanChart n p).source) :
    HasFDerivAt (f ∘ (euclideanChart n p).symm)
      (fderiv ℝ (f ∘ (euclideanChart n p).symm) (euclideanChart n p x)) (euclideanChart n p x) := by
  have hz := (euclideanChart n p).map_source hx
  exact (((chartForm_smooth p f _ hz).contDiffAt
    ((euclideanChart n p).open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt

/-- Weighting a coordinate vector field by a function supported in the chart
extends it to a global derivation. -/
private def weightedPartial (p : M) (j : Fin n) (ρ : Functions n M)
    (hρ : tsupport (ρ : M → ℝ) ⊆ (euclideanChart n p).source) : Derivation ℝ (Functions n M) (Functions n M) where
  toLinearMap :=
    { toFun := fun f => ⟨fun x => ρ x • chartDerivative p j f x, by
        apply contMDiff_of_tsupport
        intro x hx
        have hx' := hρ (tsupport_smul_subset_left (ρ : M → ℝ) (chartDerivative p j f) hx)
        have hchart : ContMDiffAt (realModel n) (realModel n) ∞ (euclideanChart n p) x :=
          (contMDiffOn_chart x hx').contMDiffAt ((euclideanChart n p).open_source.mem_nhds hx')
        have hs := (euclideanChart n p).open_target
        have hdiff := (chartForm_smooth p f).fderiv_of_isOpen hs (m := ∞) (by simp)
        have hAt := (hdiff _ ((euclideanChart n p).map_source hx')).contDiffAt
          (hs.mem_nhds ((euclideanChart n p).map_source hx'))
        exact ρ.contMDiff.contMDiffAt.smul
          (((ContinuousLinearMap.apply ℝ ℝ (euclideanBasis n j)).contDiff.contDiffAt.comp _ hAt).contMDiffAt.comp x
            hchart)⟩
      map_add' := by
        intro f g
        ext x
        change ρ x • chartDerivative p j (f + g) x =
          ρ x • chartDerivative p j f x + ρ x • chartDerivative p j g x
        by_cases hx : x ∈ (euclideanChart n p).source
        · have hd := ((chartForm_hasFDerivAt p f hx).add (chartForm_hasFDerivAt p g hx)).fderiv
          change fderiv ℝ (⇑(f + g) ∘ (euclideanChart n p).symm) (euclideanChart n p x) = _ at hd
          simp only [chartDerivative]
          rw [hd, add_apply, smul_add]
        · have hz : ρ x = 0 := Function.notMem_support.mp
            (fun h => hx (hρ (subset_tsupport _ h)))
          simp [hz]
      map_smul' := by
        intro r f
        ext x
        change ρ x • chartDerivative p j (r • f) x = r • (ρ x • chartDerivative p j f x)
        by_cases hx : x ∈ (euclideanChart n p).source
        · have hd := ((chartForm_hasFDerivAt p f hx).const_smul r).fderiv
          change fderiv ℝ (⇑(r • f) ∘ (euclideanChart n p).symm) (euclideanChart n p x) = _ at hd
          simp only [chartDerivative]
          rw [hd, smul_apply, smul_comm]
        · have hz : ρ x = 0 := Function.notMem_support.mp
            (fun h => hx (hρ (subset_tsupport _ h)))
          simp [hz] }
  map_one_eq_zero' := by
    ext x
    change ρ x • fderiv ℝ (fun _ : CoordSpace n => (1 : ℝ)) (euclideanChart n p x) (euclideanBasis n j) = 0
    simp
  leibniz' := by
    intro f g
    ext x
    change ρ x • chartDerivative p j (f * g) x =
      f x * (ρ x • chartDerivative p j g x) + g x * (ρ x • chartDerivative p j f x)
    by_cases hx : x ∈ (euclideanChart n p).source
    · have hd := ((chartForm_hasFDerivAt p f hx).mul (chartForm_hasFDerivAt p g hx)).fderiv
      have hh := DFunLike.congr_fun hd (euclideanBasis n j)
      simp only [add_apply, smul_apply,
        Function.comp_apply, (euclideanChart n p).left_inv hx] at hh
      change chartDerivative p j (f * g) x =
        f x • chartDerivative p j g x + g x • chartDerivative p j f x at hh
      rw [hh]
      simp only [smul_eq_mul]
      ring
    · have hz : ρ x = 0 := Function.notMem_support.mp
        (fun h => hx (hρ (subset_tsupport _ h)))
      simp [hz]

omit [T2Space M] [IsManifold (realModel n) ∞ M] in
private lemma chartDerivative_coord (p : M) (F : ChartMap n M) (j : Fin n) {x : M}
    (hx : x ∈ (euclideanChart n p).source) (hF : (F : M → CoordSpace n) =ᶠ[𝓝 x] euclideanChart n p) :
    chartDerivative p j (coord F j) x = 1 := by
  let C := euclideanChart n p
  let L : CoordSpace n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) j
  have hc : ContinuousAt C.symm (C x) :=
    (C.continuousOn_symm _ (C.map_source hx)).continuousAt (C.open_target.mem_nhds (C.map_source hx))
  have hs : Tendsto C.symm (𝓝 (C x)) (𝓝 x) := by
    change Tendsto C.symm (𝓝 (C x)) (𝓝 (C.symm (C x))) at hc
    simpa only [C.left_inv hx] using hc
  have he : ((coord F j : Functions n M) ∘ C.symm) =ᶠ[𝓝 (C x)] L := by
    filter_upwards [hs.eventually hF, C.open_target.mem_nhds (C.map_source hx)] with y hy hyT
    change F (C.symm y) j = y j
    rw [show F (C.symm y) = C (C.symm y) from hy, C.right_inv hyT]
  change fderiv ℝ (⇑(coord F j) ∘ C.symm) (C x) (euclideanBasis n j) = 1
  rw [he.fderiv_eq, L.fderiv]
  simp [L, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

/-- A partition of unity weights the local coordinate frames so their combined
contraction is the identity and their combined trace is the dimension. -/
private lemma finite_frame [CompactSpace M] :
    ∃ (N : ℕ) (a : Fin N → (Functions n M)) (b : Fin N → Derivation ℝ (Functions n M) (Functions n M)),
      (∑ i, b i (a i)) = n • (1 : Functions n M) ∧
      ∀ (X : Derivation ℝ (Functions n M) (Functions n M)) (f : Functions n M), (∑ i, b i f * X (a i)) = X f := by
  classical
  have hb (p : M) : Nonempty (SmoothBumpFunction (realModel n) p) := by
    obtain ⟨β, -, -⟩ := ((SmoothBumpFunction.nhds_basis_support (I := realModel n)
      (show (univ : Set M) ∈ 𝓝 p from univ_mem)).mem_iff).mp univ_mem
    exact ⟨β⟩
  let β (p : M) := Classical.choice (hb p)
  let F (p : M) : ChartMap n M :=
    ⟨fun x => β p x • euclideanChart n p x, (β p).contMDiff_smul contMDiffOn_chart⟩
  let U (p : M) : Set M := interior {x | β p x = 1} ∩ (euclideanChart n p).source
  have hU (p : M) : U p ∈ 𝓝 p :=
    inter_mem (interior_mem_nhds.mpr (β p).eventuallyEq_one)
      ((euclideanChart n p).open_source.mem_nhds (mem_chart_source (CoordSpace n) p))
  have hlocal (p x : M) (hx : x ∈ U p) : (F p : M → CoordSpace n) =ᶠ[𝓝 x] euclideanChart n p := by
    filter_upwards [isOpen_interior.mem_nhds hx.1] with y hy
    change β p y • euclideanChart n p y = euclideanChart n p y
    have hy' : y ∈ {x | β p x = 1} := interior_subset hy
    rw [show β p y = 1 from hy', one_smul]
  obtain ⟨ι, B, hB⟩ := SmoothBumpCovering.exists_isSubordinate (realModel n) isClosed_univ
    (fun p (_ : p ∈ univ) => hU p)
  let _ : Fintype ι := B.fintype
  let P := B.toSmoothPartitionOfUnity
  let ρ (i : ι) : Functions n M := ⟨P i, (P i).contMDiff⟩
  have hρ (i : ι) : tsupport (ρ i : M → ℝ) ⊆ U (B.c i) := hB.toSmoothPartitionOfUnity i
  have hsum (x : M) : ∑ i, ρ i x = 1 := by
    change ∑ i, P i x = 1
    rw [← finsum_eq_sum_of_fintype]
    exact P.sum_eq_one (mem_univ x)
  let a (ij : ι × Fin n) : Functions n M := coord (F (B.c ij.1)) ij.2
  let b (ij : ι × Fin n) : Derivation ℝ (Functions n M) (Functions n M) :=
    weightedPartial (B.c ij.1) ij.2 (ρ ij.1) (fun _ hx => (hρ _ hx).2)
  have equal_trace (ij : ι × Fin n) (x : M) : b ij (a ij) x = ρ ij.1 x := by
    change ρ ij.1 x • chartDerivative (B.c ij.1) ij.2 (a ij) x = ρ ij.1 x
    by_cases hx : ρ ij.1 x = 0
    · simp [hx]
    · have hUx := hρ ij.1 (subset_tsupport _ (Function.mem_support.mpr hx))
      rw [chartDerivative_coord _ _ _ hUx.2 (hlocal _ _ hUx), smul_eq_mul, mul_one]
  have equal_frame (i : ι) (x : M) (X : Derivation ℝ (Functions n M) (Functions n M)) (f : Functions n M) :
      ∑ j : Fin n, b (i, j) f x * X (a (i, j)) x = ρ i x * X f x := by
    change (∑ j : Fin n, (ρ i x • chartDerivative (B.c i) j f x) *
      X (coord (F (B.c i)) j) x) = _
    simp only [smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    by_cases hx : ρ i x = 0
    · simp [hx]
    · have hUx := hρ i (subset_tsupport _ (Function.mem_support.mpr hx))
      rw [deriv_chart X (B.c i) (F (B.c i)) f hUx.2 (hlocal _ _ hUx)]
  have trace : ∑ ij, b ij (a ij) = n • (1 : Functions n M) := by
    ext x
    change valueAt n x (∑ ij, b ij (a ij)) = valueAt n x (n • (1 : Functions n M))
    simp only [map_sum, map_nsmul, map_one]
    change (∑ ij, b ij (a ij) x) = n • (1 : ℝ)
    rw [Fintype.sum_prod_type]
    simp only [equal_trace, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.smul_sum, hsum]
  have frame (X : Derivation ℝ (Functions n M) (Functions n M)) (f : Functions n M) : ∑ ij, b ij f * X (a ij) = X f := by
    ext x
    change valueAt n x (∑ ij, b ij f * X (a ij)) = valueAt n x (X f)
    simp only [map_sum, map_mul]
    change (∑ ij, b ij f x * X (a ij) x) = X f x
    rw [Fintype.sum_prod_type]
    simp only [equal_frame, ← Finset.sum_mul, hsum, one_mul]
  let eqv := (Fintype.equivFin (ι × Fin n)).symm
  exact ⟨_, a ∘ eqv, b ∘ eqv, (eqv.sum_comp fun ij => b ij (a ij)).trans trace,
    fun X f => (eqv.sum_comp fun ij => b ij f * X (a ij)).trans (frame X f)⟩

end Manifold

end
end OMA.Mo251772

open OMA.Mo251772

theorem OMA.solution : type_of% @OMA.S_mo_251772.main := by
  intro n M _ _ _ _ _ _
  obtain ⟨N, a, b, trace, frame⟩ := finite_frame (n := n) (M := M)
  refine ⟨N, a, b, trace_comm a b n trace, ?_⟩
  intro q D hD
  have h : OrderLT (q + 1) D := by
    cases q with
    | zero => exact hD.1
    | succ q => exact hD.1
  refine ⟨q • D - degreeOp a b D, degree_low a b frame q D h, ?_⟩
  change (n + q) • D =
    (∑ i, OMA.S_mo_251772.comm ((b i).toLinearMap * D) (mulOp (a i))) +
      (q • D - degreeOp a b D)
  rw [comm_sum_degree a b n trace D, add_nsmul]
  abel
