import OMAStatements.S_mo_165929
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Problem: Topology of fibers of operators under smooth convergence
-- Credit: @yxchen-leo
-- Source: https://mathoverflow.net/questions/165929
-- Source: https://lefttosolve.com/p/mo-165929

/-!
# A common graph neighborhood for perturbed level sets

This proves the local stability statement formulated by @samuelmichelich
for Alessandro Gentile's question. The parameter space and the domain
of the original functions may be incomplete.

* Work on a fixed closed ball in the **target**. A half-contraction
  gives a solution in the open ball. The error at a trial point bounds
  its distance to this solution, proving uniqueness and continuity.
* To get a continuously differentiable section, differentiate the
  triangular map sending (v,w) to (v,Q(v,w)). Its derivative has an
  explicit left inverse using the inverse of the vertical block alone.
* Choose the cylinder before perturbing the function. Its image in
  the original domain is bounded. Use uniform convergence of derivatives
  there for the contraction and uniform convergence of values for the
  graph estimate. No derivative with respect to time is needed.
-/

noncomputable section
namespace FiberControl
open Classical Filter Topology Set Metric
open scoped ContDiff NNReal
variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ F] in
/-- A uniform half-contraction on a ball. The error at any trial point
controls its distance to the selected zero. -/
theorem half_root {s : ℝ} (hs : 0 < s) (T : F → F)
    (h0 : dist (T 0) 0 < s / 2)
    (hl : LipschitzOnWith (1 / 2) T (closedBall 0 s)) :
    ∃ z ∈ ball (0 : F) s, T z = z ∧
      ∀ w ∈ closedBall (0 : F) s, dist w z ≤ 2 * dist w (T w) := by
  have zero : (0 : F) ∈ closedBall 0 s := mem_closedBall_self hs.le
  have bd (u : F) (hu : u ∈ closedBall 0 s) (v : F) (hv : v ∈ closedBall 0 s) :
      dist (T u) (T v) ≤ 1 / 2 * dist u v := by
    simpa using hl.dist_le_mul u hu v hv
  have into : MapsTo T (closedBall 0 s) (ball 0 s) := by
    intro u hu
    have hu' := mem_closedBall.mp hu
    exact mem_ball.mpr (lt_of_le_of_lt (dist_triangle _ (T 0) _) (by linarith [bd u hu 0 zero]))
  have hh : MapsTo T (closedBall 0 s) (closedBall 0 s) :=
    fun _ hu => ball_subset_closedBall (into hu)
  have hc : ContractingWith (1 / 2) (hh.restrict T _ _) :=
    ⟨by norm_num, fun u v => hl u.property v.property⟩
  obtain ⟨z, hz, hz', _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hh hc zero (edist_ne_top _ _)
  change T z = z at hz'
  refine ⟨z, hz' ▸ into hz, hz', ?_⟩
  intro w hw
  have h := bd w hw z hz
  rw [hz'] at h
  linarith [dist_triangle w (T w) z]

/-- The derivative in the second variable, with the first fixed. -/
def vertical (D : (V × F) →L[ℝ] F) : F →L[ℝ] F :=
  D.comp (ContinuousLinearMap.inr ℝ V F)

/-- A common product neighborhood where the residual is a contraction. -/
structure Patch (Q : V × F → F) (a : F) (U : Set V) (s : ℝ) : Prop where
  positive : 0 < s
  smooth : ContDiff ℝ 1 Q
  small : ∀ v ∈ U, dist (Q (v, 0)) a < s / 2
  close : ∀ v ∈ U, ∀ w ∈ closedBall (0 : F) s,
    ‖1 - vertical (fderiv ℝ Q (v, w))‖ ≤ 1 / 2

theorem Patch.root {Q : V × F → F} {a : F} {U : Set V} {s : ℝ}
    (p : Patch Q a U s) {v : V} (hv : v ∈ U) :
    ∃ z ∈ ball (0 : F) s, Q (v, z) = a ∧
      ∀ w ∈ closedBall (0 : F) s, dist w z ≤ 2 * dist (Q (v, w)) a := by
  let T : F → F := fun w => w - (Q (v, w) - a)
  have hd (w : F) :
      HasFDerivAt T (1 - vertical (fderiv ℝ Q (v, w))) w := by
    have hf := (p.smooth.differentiable one_ne_zero (v, w)).hasFDerivAt
    exact (hasFDerivAt_id w).sub
      ((hf.comp w (hasFDerivAt_prodMk_right v w)).sub_const a)
  have hl : LipschitzOnWith (1 / 2) T (closedBall 0 s) := by
    apply (convex_closedBall (0 : F) s).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun w _ => (hd w).hasFDerivWithinAt)
    intro w hw
    apply NNReal.coe_le_coe.mp
    simpa using p.close v hv w hw
  have eq (w : F) : dist w (T w) = dist (Q (v, w)) a := by
    rw [show T w = w - (Q (v, w) - a) from rfl, dist_self_sub_right, dist_eq_norm]
  have h0 : dist (T 0) 0 < s / 2 := by
    rw [dist_comm, eq]
    exact p.small v hv
  obtain ⟨z, hz, hfix, hb⟩ := half_root p.positive T h0 hl
  refine ⟨z, hz, ?_, fun w hw => ?_⟩
  · exact sub_eq_zero.mp (by simpa only [T, sub_eq_self] using hfix)
  · rw [← eq]
    exact hb w hw

/-- Select the solution by its a posteriori bound. -/
def sectionAt (Q : V × F → F) (a : F) (s : ℝ) (v : V) : F :=
  Classical.epsilon (fun z => z ∈ ball (0 : F) s ∧ Q (v, z) = a ∧
    ∀ w ∈ closedBall (0 : F) s, dist w z ≤ 2 * dist (Q (v, w)) a)

theorem Patch.spec {Q : V × F → F} {a : F} {U : Set V} {s : ℝ}
    (p : Patch Q a U s) {v : V} (hv : v ∈ U) :
    sectionAt Q a s v ∈ ball (0 : F) s ∧ Q (v, sectionAt Q a s v) = a ∧
      ∀ w ∈ closedBall (0 : F) s, dist w (sectionAt Q a s v) ≤ 2 * dist (Q (v, w)) a := by
  exact Classical.epsilon_spec (p.root hv)

theorem Patch.iff {Q : V × F → F} {a : F} {U : Set V} {s : ℝ}
    (p : Patch Q a U s) {v : V} (hv : v ∈ U) {w : F} (hw : w ∈ ball (0 : F) s) :
    Q (v, w) = a ↔ w = sectionAt Q a s v := by
  constructor
  · intro he
    have h := (p.spec hv).2.2 w (ball_subset_closedBall hw)
    rw [he, dist_self, mul_zero] at h
    exact dist_le_zero.mp h
  · rintro rfl
    exact (p.spec hv).2.1

theorem Patch.cont {Q : V × F → F} {a : F} {U : Set V} {s : ℝ}
    (p : Patch Q a U s) (hu : IsOpen U) {v : V} (hv : v ∈ U) :
    ContinuousAt (sectionAt Q a s) v := by
  let z := sectionAt Q a s v
  have hz : z ∈ closedBall (0 : F) s := ball_subset_closedBall (p.spec hv).1
  have hk : Tendsto (fun u => Q (u, z)) (𝓝 v) (𝓝 a) := by
    have hc : Continuous (fun u => Q (u, z)) :=
      p.smooth.continuous.comp (continuous_id.prodMk continuous_const)
    exact (show Q (v, z) = a from (p.spec hv).2.1) ▸ hc.continuousAt.tendsto
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp
    ((hu.eventually_mem hv).and (hk.eventually (ball_mem_nhds a (half_pos hε))))
  refine ⟨δ, hδ, ?_⟩
  intro u h
  obtain ⟨hU, hb⟩ := he h
  rw [dist_comm]
  exact lt_of_le_of_lt ((p.spec hU).2.2 z hz) (by linarith [mem_ball.mp hb])

theorem Patch.unit {Q : V × F → F} {a : F} {U : Set V} {s : ℝ}
    (p : Patch Q a U s) {v : V} (hv : v ∈ U) :
    IsUnit (vertical (fderiv ℝ Q (v, sectionAt Q a s v))) := by
  let B := vertical (fderiv ℝ Q (v, sectionAt Q a s v))
  have h : ‖1 - B‖ < 1 := lt_of_le_of_lt
    (p.close v hv _ (ball_subset_closedBall (p.spec hv).1)) (by norm_num)
  have u : IsUnit (1 - (1 - B)) := (Units.oneSub _ h).isUnit
  rw [sub_sub_self] at u
  exact u

/-- Inverting the triangular derivative only calls for inversion on F. -/
def correction (D : (V × F) →L[ℝ] F) : (V × F) →L[ℝ] V × F :=
  (ContinuousLinearMap.fst ℝ V F).prod
    ((Ring.inverse (vertical D)).comp
      (ContinuousLinearMap.snd ℝ V F -
       D.comp ((ContinuousLinearMap.inl ℝ V F).comp (ContinuousLinearMap.fst ℝ V F))))

def slope (D : (V × F) →L[ℝ] F) : V →L[ℝ] F :=
  (Ring.inverse (vertical D)).comp (-(D.comp (ContinuousLinearMap.inl ℝ V F)))

omit [CompleteSpace F] in
theorem left_correction {D : (V × F) →L[ℝ] F} (hu : IsUnit (vertical D)) :
    Function.LeftInverse (correction D) ((ContinuousLinearMap.fst ℝ V F).prod D) := by
  rintro ⟨v, w⟩
  refine Prod.ext rfl ?_
  change Ring.inverse (vertical D) (D (v, w) - D (v, 0)) = w
  have e : D (v, w) - D (v, 0) = vertical D w := by
    rw [← map_sub]
    simp [vertical]
  rw [e, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu]
  rfl

theorem continuous_slope {D : (V × F) →L[ℝ] F} (hu : IsUnit (vertical D)) :
    ContinuousAt slope D := by
  have hi : ContinuousAt Ring.inverse (vertical D) := by
    obtain ⟨u, he⟩ := hu
    rw [← he]
    exact NormedRing.inverse_continuousAt u
  have hv : ContinuousAt vertical D :=
    continuousAt_id.clm_comp continuousAt_const
  exact (hi.comp hv).clm_comp (continuousAt_id.clm_comp continuousAt_const).neg

/-- Differentiate the graph using the triangular system. Neither V nor the
kernel in the application is assumed complete. -/
theorem Patch.deriv {Q : V × F → F} {a : F} {U : Set V} {s : ℝ}
    (p : Patch Q a U s) (hu : IsOpen U) {v : V} (hv : v ∈ U) :
    HasFDerivAt (sectionAt Q a s) (slope (fderiv ℝ Q (v, sectionAt Q a s v))) v := by
  let G : V → V × F := fun u => (u, sectionAt Q a s u)
  have hc : ContinuousAt G v := continuousAt_id.prodMk (p.cont hu hv)
  have he : (fun x : V × F => (x.1, Q x)) ∘ G =ᶠ[𝓝 v] (fun u => (u, a)) := by
    filter_upwards [hu.eventually_mem hv] with u hv'
    exact Prod.ext rfl (p.spec hv').2.1
  have hd := (p.smooth.differentiable one_ne_zero (G v)).hasFDerivAt
  have ht := HasFDerivAt.of_comp_of_leftInverse hc (hasFDerivAt_fst.prodMk hd)
    (hasFDerivAt_prodMk_left v a) he (left_correction (p.unit hv))
  have ee (D : (V × F) →L[ℝ] F) :
      slope D = (ContinuousLinearMap.snd ℝ V F).comp
        ((correction D).comp (ContinuousLinearMap.inl ℝ V F)) := by
    ext w
    simp [correction, slope]
  rw [ee]
  exact ht.snd

theorem Patch.regular {Q : V × F → F} {a : F} {U : Set V} {s : ℝ}
    (p : Patch Q a U s) (hu : IsOpen U) :
    ContDiffOn ℝ 1 (sectionAt Q a s) U := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen hu, contDiffOn_zero]
  refine ⟨fun v hv => (p.deriv hu hv).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  have hd : ContinuousOn
      (fun v => slope (fderiv ℝ Q (v, sectionAt Q a s v))) U := by
    intro v hv
    have hc : ContinuousAt (fun u => (u, sectionAt Q a s u)) v :=
      continuousAt_id.prodMk (p.cont hu hv)
    have hg : ContinuousAt (fun u => fderiv ℝ Q (u, sectionAt Q a s u)) v :=
      (p.smooth.continuous_fderiv one_ne_zero).continuousAt.comp hc
    exact ((continuous_slope (p.unit hv)).comp
      (f := fun u => fderiv ℝ Q (u, sectionAt Q a s u)) hg).continuousWithinAt
  exact hd.congr fun _ hv => (p.deriv hu hv).fderiv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine coordinates. The parameter map need not be injective. -/
def point (x : E) (A : V →L[ℝ] E) (L : F →L[ℝ] E) (p : V × F) : E :=
  x + (A.coprod L) p

omit [CompleteSpace F] in
theorem point_zero (x : E) (A : V →L[ℝ] E) (L : F →L[ℝ] E) :
    point x A L (0, 0) = x := by
  simp [point]

omit [CompleteSpace F] in
theorem point_smooth (x : E) (A : V →L[ℝ] E) (L : F →L[ℝ] E) :
    ContDiff ℝ 1 (point x A L) := by
  exact contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun _ => A.coprod L, continuous_const, fun _ => (A.coprod L).hasFDerivAt.const_add x⟩

omit [CompleteSpace F] in
theorem vertical_eq (x : E) (A : V →L[ℝ] E) (L : F →L[ℝ] E) {g : E → F}
    (hg : ContDiff ℝ 1 g) (p : V × F) :
    vertical (fderiv ℝ (g ∘ point x A L) p) =
      (fderiv ℝ g (point x A L p)).comp L := by
  have hd : HasFDerivAt (point x A L) (A.coprod L) p :=
    (A.coprod L).hasFDerivAt.const_add x
  rw [((hg.differentiable one_ne_zero _).hasFDerivAt.comp p hd).fderiv]
  ext w
  simp [vertical]

omit [CompleteSpace F] in
theorem near_identity {D : E →L[ℝ] F} {L : F →L[ℝ] E}
    (hi : D.comp L = ContinuousLinearMap.id ℝ F) :
    ∃ δ > (0 : ℝ), ∀ B : E →L[ℝ] F, dist B D < δ → ‖1 - B.comp L‖ ≤ 1 / 2 := by
  have hc : Continuous (fun B : E →L[ℝ] F => ‖1 - B.comp L‖) :=
    (continuous_const.sub (continuous_id.clm_comp continuous_const)).norm
  have he : ∀ᶠ B in 𝓝 D, ‖1 - B.comp L‖ < 1 / 2 := by
    apply hc.continuousAt.eventually (gt_mem_nhds _)
    change ‖1 - D.comp L‖ < 1 / 2
    rw [show D.comp L = 1 from hi, sub_self, norm_zero]
    norm_num
  obtain ⟨δ, hd, h⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨δ, hd, fun B hb => (h hb).le⟩

omit [CompleteSpace F] in
theorem pull_smooth (x : E) (A : V →L[ℝ] E) (L : F →L[ℝ] E) {g : E → F}
    (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (g ∘ point x A L) := by
  have hp := (point_smooth x A L).continuous
  refine contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun p => (fderiv ℝ g (point x A L p)).comp (A.coprod L), ?_, ?_⟩
  · exact ((hg.continuous_fderiv one_ne_zero).comp hp).clm_comp continuous_const
  · intro p
    exact (hg.differentiable one_ne_zero _).hasFDerivAt.comp p
      ((A.coprod L).hasFDerivAt.const_add x)

omit [CompleteSpace F] in
/-- Choose a common cylinder before perturbing the map. -/
theorem cylinder (x : E) (A : V →L[ℝ] E) (L : F →L[ℝ] E) {g : E → F}
    (hg : ContDiff ℝ 1 g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
      (∀ v ∈ ball (0 : V) r, ∀ w ∈ closedBall (0 : F) s,
        point x A L (v, w) ∈ closedBall (0 : E) (‖x‖ + 1) ∧
        dist (fderiv ℝ g (point x A L (v, w))) (fderiv ℝ g x) < δ / 2) ∧
      ∀ v ∈ ball (0 : V) r, dist (g (point x A L (v, 0))) (g x) < s / 4 := by
  have hp := (point_smooth x A L).continuous
  have ht : Tendsto (point x A L) (𝓝 (0, 0)) (𝓝 x) := by
    simpa only [point_zero] using (hp.tendsto (0, 0))
  have he := ht.eventually (isOpen_ball.mem_nhds
    (show x ∈ ball (0 : E) (‖x‖ + 1) by simp))
  have hd := ((hg.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp ht).eventually
    (ball_mem_nhds _ (half_pos hδ))
  obtain ⟨s, hs, hb⟩ := nhds_basis_closedBall.eventually_iff.mp (he.and hd)
  have hc : Continuous (fun v => g (point x A L (v, 0))) :=
    hg.continuous.comp (hp.comp (continuous_id.prodMk continuous_const))
  have hc0 : Tendsto (fun v => g (point x A L (v, 0))) (𝓝 0) (𝓝 (g x)) := by
    simpa only [point_zero] using (hc.tendsto 0)
  obtain ⟨r, hr, hf⟩ := Metric.eventually_nhds_iff.mp
    (hc0.eventually (ball_mem_nhds _ (div_pos hs (by norm_num : (0 : ℝ) < 4))))
  refine ⟨min r s, s, lt_min hr hs, hs, ?_, ?_⟩
  · intro v hv w hw
    have hh : (v, w) ∈ closedBall ((0 : V), (0 : F)) s := by
      rw [mem_closedBall, Prod.dist_eq]
      exact max_le ((lt_min_iff.mp (mem_ball.mp hv)).2.le) (mem_closedBall.mp hw)
    exact ⟨ball_subset_closedBall (hb hh).1, (hb hh).2⟩
  · exact fun _ hv => hf (lt_min_iff.mp (mem_ball.mp hv)).1

omit [CompleteSpace F] in
/-- One cylinder works for all maps in a fixed spatial C¹ neighborhood. -/
theorem robust (x : E) (A : V →L[ℝ] E) (L : F →L[ℝ] E) {g : E → F}
    (hg : ContDiff ℝ 1 g)
    (hi : (fderiv ℝ g x).comp L = ContinuousLinearMap.id ℝ F) :
    ∃ r s ε : ℝ, 0 < r ∧ 0 < s ∧ 0 < ε ∧
      (∀ v ∈ ball (0 : V) r, ∀ w ∈ closedBall (0 : F) s,
        point x A L (v, w) ∈ closedBall (0 : E) (‖x‖ + 1)) ∧
      ∀ q : E → F, ContDiff ℝ 1 q →
        (∀ z ∈ closedBall (0 : E) (‖x‖ + 1), dist (g z) (q z) < ε) →
        (∀ z ∈ closedBall (0 : E) (‖x‖ + 1),
          dist (fderiv ℝ g z) (fderiv ℝ q z) < ε) →
        Patch (q ∘ point x A L) (g x) (ball 0 r) s := by
  obtain ⟨δ, hδ, hb⟩ := near_identity hi
  obtain ⟨r, s, hr, hs, hc, hv⟩ := cylinder x A L hg hδ
  refine ⟨r, s, min (s / 4) (δ / 2), hr, hs, lt_min (div_pos hs (by norm_num)) (half_pos hδ),
    fun v h w hw => (hc v h w hw).1, ?_⟩
  intro q hq h0 h1
  refine ⟨hs, pull_smooth x A L hq, ?_, ?_⟩
  · intro v h
    let y := point x A L (v, 0)
    have hy := (hc v h 0 (mem_closedBall_self hs.le)).1
    have hq' : dist (q y) (g y) < s / 4 := by
      rw [dist_comm]
      exact (lt_min_iff.mp (h0 y hy)).1
    have hg' : dist (g y) (g x) < s / 4 := hv v h
    exact lt_of_le_of_lt (dist_triangle (q y) (g y) (g x)) (by linarith)
  · intro v h w hw
    rw [vertical_eq x A L hq]
    apply hb
    let y := point x A L (v, w)
    have hq' : dist (fderiv ℝ q y) (fderiv ℝ g y) < δ / 2 := by
      rw [dist_comm]
      exact (lt_min_iff.mp (h1 y (hc v h w hw).1)).2
    exact lt_of_le_of_lt (dist_triangle _ (fderiv ℝ g y) _)
      (by linarith [(hc v h w hw).2])

/-- Uniform convergence of graphs on a fixed parameter ball. -/
theorem stable (x : E) (A : V →L[ℝ] E) (L : F →L[ℝ] E) {g : E → F}
    {f : ℝ → E → F} (hg : ContDiff ℝ 1 g)
    (hf : ∀ t : ℝ, 0 < t → ContDiff ℝ 1 (f t))
    (hc : ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn f g (𝓝[>] (0 : ℝ)) (closedBall 0 R) ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (f t)) (fderiv ℝ g)
        (𝓝[>] (0 : ℝ)) (closedBall 0 R))
    (hi : (fderiv ℝ g x).comp L = ContinuousLinearMap.id ℝ F) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
      Patch (g ∘ point x A L) (g x) (ball 0 r) s ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Patch (f t ∘ point x A L) (g x) (ball 0 r) s) ∧
      TendstoUniformlyOn (fun t => sectionAt (f t ∘ point x A L) (g x) s)
        (sectionAt (g ∘ point x A L) (g x) s) (𝓝[>] (0 : ℝ)) (ball 0 r) := by
  obtain ⟨r, s, ε, hr, hs, hε, hb, hp⟩ := robust x A L hg hi
  obtain ⟨hu, hd⟩ := hc (‖x‖ + 1) (by linarith [norm_nonneg x])
  have pg := hp g hg (fun _ _ => by rwa [dist_self]) (fun _ _ => by rwa [dist_self])
  have pf : ∀ᶠ t in 𝓝[>] (0 : ℝ), Patch (f t ∘ point x A L) (g x) (ball 0 r) s := by
    filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformlyOn_iff.mp hu ε hε,
      Metric.tendstoUniformlyOn_iff.mp hd ε hε] with t ht h₀ h₁
    exact hp _ (hf t ht) h₀ h₁
  refine ⟨r, s, hr, hs, pg, pf, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro η hη
  filter_upwards [pf, Metric.tendstoUniformlyOn_iff.mp hu (η / 2) (half_pos hη)] with t pt h
  intro v hv
  let w := sectionAt (g ∘ point x A L) (g x) s v
  have hw : w ∈ closedBall (0 : F) s := ball_subset_closedBall (pg.spec hv).1
  have he : g (point x A L (v, w)) = g x := (pg.spec hv).2.1
  have ht := h _ (hb v hv w hw)
  rw [he, dist_comm] at ht
  exact lt_of_le_of_lt ((pt.spec hv).2.2 w hw)
    (show 2 * dist (f t (point x A L (v, w))) (g x) < η by linarith)

open OMA.S_mo_165929

theorem as_graph (K : Submodule ℝ E) (L : F →L[ℝ] E) (x : E) (a : F)
    {r s : ℝ} {q : E → F} (p : Patch (q ∘ point x K.subtypeL L) a (ball 0 r) s) :
    IsLocalFiberGraph K L x a r s q (sectionAt (q ∘ point x K.subtypeL L) a s) := by
  refine ⟨p.regular isOpen_ball, ?_⟩
  intro v hv
  refine ⟨(p.spec hv).1, ?_⟩
  intro w hw
  have he : point x K.subtypeL L (v, w) = x + (v : E) + L w := by
    simp [point, add_assoc]
  rw [← he]
  exact p.iff hv hw

end FiberControl
end

open FiberControl Filter Metric Topology

theorem OMA.solution : type_of% @OMA.S_mo_165929.main := by
  constructor
  · intro E _ _
    refine ⟨?_, ?_⟩
    · intro R _
      constructor
      · rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℝ) hε)] with t ht
        intro y _
        exact (dist_comm (0 : ℝ) t).trans_lt (mem_ball.mp ht)
      · rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        exact Eventually.of_forall fun t y _ => by simpa using hε
    · intro t ht
      ext y
      simp [ht.ne']
  · intro E F _ _ _ _ _ f g x L hg hf hc hi
    let K := (fderiv ℝ g x).toLinearMap.ker
    obtain ⟨r, s, hr, hs, pg, pf, hu⟩ := stable x K.subtypeL L hg hf hc hi
    refine ⟨r, s, sectionAt (g ∘ point x K.subtypeL L) (g x) s,
      fun t => sectionAt (f t ∘ point x K.subtypeL L) (g x) s,
      hr, hs, ?_, as_graph _ _ _ _ pg, ?_, hu⟩
    · apply ((pg.iff (mem_ball_self hr) (mem_ball_self hs)).mp _).symm
      simp only [Function.comp_apply, point_zero]
    · exact pf.mono fun t ht => as_graph _ _ _ _ ht
