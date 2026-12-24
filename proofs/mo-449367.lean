import OMAStatements.S_mo_449367
import Mathlib

-- Credit: @mjkang-estrella (Codex)

/- The obstruction is local to a slit in a ball in ℂ². For each positive
   translation u of the square in the first coordinate, its area has bounded
   derivative by the Kähler equations and the fundamental theorem of calculus
   on the four sides. Passing to u = 0 on compact subrectangles above the slit
   gives a vertical line of finite length to a missing point. The last part
   deals directly with the infimum over C¹ paths in the statement. -/

noncomputable section
open MeasureTheory Filter Set OMA.S_mo_449367
open scoped ComplexConjugate Topology ENNReal

namespace Slit

abbrev V := Space 2
abbrev Mat := MetricCoefficients 2

/- Cut out a flat slit from a ball. On the real three-dimensional slice
   (x + i y, u), this removes the segment [-1,1] × {0} × {0}. -/
def D : Set V :=
  Metric.ball 0 6 ∩ {z | (1 < |(z 0).re| ∨ (z 0).im ≠ 0) ∨ (z 1).re ≠ 0}

def pt (x y u : ℝ) : V := ![(x : ℂ) + y * Complex.I, (u : ℂ)]

lemma contPt {X : Type} [TopologicalSpace X] {x y u : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hu : Continuous u) :
    Continuous fun t => pt (x t) (y t) (u t) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [pt] <;> fun_prop

lemma openD : IsOpen D := by
  apply Metric.isOpen_ball.inter
  exact ((isOpen_lt continuous_const (show Continuous (fun z : V => |(z 0).re|) by fun_prop)).union
    (isOpen_ne_fun (show Continuous (fun z : V => (z 0).im) by fun_prop) continuous_const)).union
      (isOpen_ne_fun (show Continuous (fun z : V => (z 1).re) by fun_prop) continuous_const)

lemma inBall {x y u : ℝ} (hx : x ∈ Icc (-2) 2) (hy : y ∈ Icc (-2) 2)
    (hu : u ∈ Icc (-2) 2) : pt x y u ∈ Metric.ball (0 : V) 6 := by
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num : (0:ℝ) < 6)]
  intro i
  have hx' : |x| ≤ 2 := abs_le.mpr hx
  have hy' : |y| ≤ 2 := abs_le.mpr hy
  have hu' : |u| ≤ 2 := abs_le.mpr hu
  fin_cases i
  · simp only [pt, Fin.zero_eta, Matrix.cons_val_zero]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
    linarith
  · simpa [pt, Real.norm_eq_abs] using (show |u| < 6 by linarith)

lemma memD {x y u : ℝ} (hx : x ∈ Icc (-2) 2) (hy : y ∈ Icc (-2) 2)
    (hu : u ∈ Icc (-2) 2) (h : (1 < |x| ∨ y ≠ 0) ∨ u ≠ 0) : pt x y u ∈ D := by
  exact ⟨inBall hx hy hu, by simpa [pt] using h⟩

def X : V →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp (LinearMap.proj 0)
def Y : V →ₗ[ℝ] ℝ := Complex.imCLM.toLinearMap.comp (LinearMap.proj 0)
def U : V →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp (LinearMap.proj 1)

lemma connD : IsConnected D := by
  let R (f : V →ₗ[ℝ] ℝ) (c : ℝ) := Metric.ball (0 : V) 6 ∩ {z | c < f z}
  have pc (f c) : IsPreconnected (R f c) :=
    ((convex_ball _ _).inter (convex_halfSpace_gt f.isLinear c)).isPreconnected
  have ux : R U 0 ⊆ D := fun z h => ⟨h.1, .inr (ne_of_gt h.2)⟩
  have un : R (-U) 0 ⊆ D := fun z h => ⟨h.1, .inr (ne_of_lt (neg_pos.mp h.2))⟩
  have yp : R Y 0 ⊆ D := fun z h => ⟨h.1, .inl (.inr (ne_of_gt h.2))⟩
  have yn : R (-Y) 0 ⊆ D := fun z h => ⟨h.1, .inl (.inr (ne_of_lt (neg_pos.mp h.2)))⟩
  have xp : R X 1 ⊆ D := fun z h =>
    ⟨h.1, .inl (.inl (lt_of_lt_of_le h.2 (le_abs_self _)))⟩
  have xn : R (-X) 1 ⊆ D := fun z h =>
    ⟨h.1, .inl (.inl (lt_of_lt_of_le h.2 (neg_le_abs _)))⟩
  have anchor : pt 0 1 1 ∈ R U 0 := by
    refine ⟨inBall (by norm_num) (by norm_num) (by norm_num), ?_⟩
    change (0 : ℝ) < (pt 0 1 1 1).re
    norm_num [pt]
  have anchor' : pt 0 1 1 ∈ R Y 0 := by
    refine ⟨inBall (by norm_num) (by norm_num) (by norm_num), ?_⟩
    change (0 : ℝ) < (pt 0 1 1 0).im
    norm_num [pt]
  let S := R U 0 ∪ R Y 0
  have hs : IsPreconnected S := IsPreconnected.union _ anchor anchor' (pc _ _) (pc _ _)
  have sd : S ⊆ D := union_subset ux yp
  have a : pt 0 1 1 ∈ S := .inl anchor
  refine ⟨⟨_, ux anchor⟩, isPreconnected_of_forall (pt 0 1 1) ?_⟩
  intro z hz
  have join (f c) (h : R f c ⊆ D) (hz : z ∈ R f c) (h' : (S ∩ R f c).Nonempty) :
      ∃ t ⊆ D, pt 0 1 1 ∈ t ∧ z ∈ t ∧ IsPreconnected t :=
    ⟨_, union_subset sd h, .inl a, .inr hz, hs.union' h' (pc _ _)⟩
  have doneS (hh : z ∈ S) : ∃ t ⊆ D, pt 0 1 1 ∈ t ∧ z ∈ t ∧ IsPreconnected t :=
    ⟨S, sd, a, hh, hs⟩
  rcases hz with ⟨hb, (hx|hy)|hu⟩
  · rcases lt_abs.mp hx with h|h
    · refine join _ _ xp ⟨hb,h⟩ ⟨pt 2 0 1, .inl ?_, ?_⟩
      all_goals
        refine ⟨inBall (by norm_num) (by norm_num) (by norm_num), ?_⟩
        norm_num [U, X, pt]
    · refine join _ _ xn ⟨hb,h⟩ ⟨pt (-2) 0 1, .inl ?_, ?_⟩
      all_goals
        refine ⟨inBall (by norm_num) (by norm_num) (by norm_num), ?_⟩
        norm_num [U, X, pt]
  · rcases lt_or_gt_of_ne hy with h|h
    · refine join _ _ yn ⟨hb,neg_pos.mpr h⟩ ⟨pt 0 (-1) 1, .inl ?_, ?_⟩
      all_goals
        refine ⟨inBall (by norm_num) (by norm_num) (by norm_num), ?_⟩
        norm_num [U, Y, pt]
    · exact doneS (.inr ⟨hb,h⟩)
  · rcases lt_or_gt_of_ne hu with h|h
    · refine join _ _ un ⟨hb,neg_pos.mpr h⟩ ⟨pt 0 1 (-1), .inr ?_, ?_⟩
      all_goals
        refine ⟨inBall (by norm_num) (by norm_num) (by norm_num), ?_⟩
        norm_num [U, Y, pt]
    · exact doneS (.inl ⟨hb,h⟩)

structure Kah (A : Mat) : Prop where
  smooth : ∀ i j, ContDiffOn ℝ ⊤ (fun z => A z i j) D
  herm : ∀ z ∈ D, ∀ i j, A z i j = conj (A z j i)
  pos : ∀ z ∈ D, ∀ v : V, v ≠ 0 → 0 < formValue (A z) v
  closed : ∀ z ∈ D, ∀ i j k,
    partialZ (fun w => A w k j) z i = partialZ (fun w => A w k i) z j

variable {A : Mat}

def ent (A : Mat) (i j : Fin 2) (z : V) := A z i j

def E (i : Fin 2) (c : ℂ) : V := Pi.single i c

def dir (A : Mat) (i j : Fin 2) (v z : V) := fderiv ℝ (ent A i j) z v

lemma Kah.dif (h : Kah A) {z : V} (hz : z ∈ D) (i j : Fin 2) :
    DifferentiableAt ℝ (ent A i j) z :=
  ((h.smooth i j).differentiableOn (by simp) z hz).differentiableAt (openD.mem_nhds hz)

lemma Kah.dirCont (h : Kah A) (i j : Fin 2) (v : V) : ContinuousOn (dir A i j v) D :=
  ((h.smooth i j).continuousOn_fderiv_of_isOpen openD (by simp)).clm_apply continuousOn_const

lemma Kah.line (h : Kah A) {z : V} (hz : z ∈ D) (i j : Fin 2) (v : V) :
    HasDerivAt (fun t : ℝ => ent A i j (z + t • v)) (dir A i j v z) 0 := by
  have hf : HasFDerivAt (ent A i j) (fderiv ℝ (ent A i j) z) (z + (0:ℝ) • v) := by
    simpa using (h.dif hz i j).hasFDerivAt
  simpa [Function.comp_def, dir] using hf.comp_hasDerivAt (0:ℝ)
    (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)

lemma Kah.crEntry (h : Kah A) {z : V} (hz : z ∈ D) (i j k : Fin 2) :
    partialZ (ent A i j) z k =
      (dir A i j (E k 1) z - Complex.I * dir A i j (E k Complex.I) z) / 2 := by
  have eq (c : ℂ) (t : ℝ) : t • E k c = Pi.single k ((t : ℂ) * c) := by
    funext l
    by_cases hl : l = k <;> simp [E, hl, Complex.real_smul]
  have h1 := (h.line hz i j (E k 1)).deriv
  have hI := (h.line hz i j (E k Complex.I)).deriv
  simp only [eq, mul_one] at h1 hI
  rw [partialZ, h1, hI]

lemma Kah.imagZero (h : Kah A) {z : V} (hz : z ∈ D) (v : V) :
    (dir A 0 0 v z).im = 0 := by
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h.line hz 0 0 v)
  have he : (fun t : ℝ => (ent A 0 0 (z + t • v)).im) =ᶠ[𝓝 0] fun _ => 0 := by
    have ct : Continuous (fun t : ℝ => z + t • v) := by fun_prop
    have hh := ct.continuousAt (x := 0) (openD.mem_nhds (by simpa using hz))
    filter_upwards [hh] with t ht
    have hi := congrArg Complex.im (h.herm _ ht 0 0)
    simp only [Complex.conj_im] at hi
    unfold ent
    linarith
  exact hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq he)

def g (A : Mat) (z : V) := (A z 0 0).re
def p (A : Mat) (z : V) := (A z 0 1).re
def q (A : Mat) (z : V) := (A z 0 1).im
def dx (A : Mat) (z : V) := (dir A 0 1 (E 0 1) z).re
def dy (A : Mat) (z : V) := (dir A 0 1 (E 0 Complex.I) z).im

lemma Kah.div (h : Kah A) {z : V} (hz : z ∈ D) :
    (dir A 0 0 (E 1 1) z).re = dx A z + dy A z := by
  have hc : partialZ (ent A 0 0) z 1 = partialZ (ent A 0 1) z 0 := h.closed _ hz 1 0 0
  rw [h.crEntry hz, h.crEntry hz] at hc
  have hh := congrArg Complex.re ((div_left_inj' (by norm_num : (2:ℂ) ≠ 0)).mp hc)
  simpa [dx, dy, Complex.mul_re, h.imagZero hz] using hh

lemma Kah.cg (h : Kah A) : ContinuousOn (g A) D :=
  Complex.continuous_re.comp_continuousOn (h.smooth 0 0).continuousOn
lemma Kah.cp (h : Kah A) : ContinuousOn (p A) D :=
  Complex.continuous_re.comp_continuousOn (h.smooth 0 1).continuousOn
lemma Kah.cq (h : Kah A) : ContinuousOn (q A) D :=
  Complex.continuous_im.comp_continuousOn (h.smooth 0 1).continuousOn
lemma Kah.cdx (h : Kah A) : ContinuousOn (dx A) D :=
  Complex.continuous_re.comp_continuousOn (h.dirCont 0 1 _)
lemma Kah.cdy (h : Kah A) : ContinuousOn (dy A) D :=
  Complex.continuous_im.comp_continuousOn (h.dirCont 0 1 _)

lemma Kah.gpos (h : Kah A) {z : V} (hz : z ∈ D) : 0 < g A z := by
  have e : E 0 1 ≠ 0 := fun he => by
    have := congrFun he 0
    simp [E] at this
  simpa [formValue, Fin.sum_univ_two, E, g] using h.pos z hz _ e

lemma ptX (x y u : ℝ) : HasDerivAt (fun t => pt t y u) (E 0 1) x := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [E, pt] using ((hasDerivAt_id' x).ofReal_comp.add_const ((y : ℂ) * Complex.I))
  · simp [E, pt, hasDerivAt_const]

lemma ptY (x y u : ℝ) : HasDerivAt (fun t => pt x t u) (E 0 Complex.I) y := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [E, pt] using (((hasDerivAt_id' y).ofReal_comp.mul_const Complex.I).const_add (x : ℂ))
  · simp [E, pt, hasDerivAt_const]

lemma ptU (x y u : ℝ) : HasDerivAt (pt x y) (E 1 1) u := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simp [E, pt, hasDerivAt_const]
  · simpa [E, pt] using (hasDerivAt_id' u).ofReal_comp

lemma Kah.diffX (h : Kah A) {x y u : ℝ} (hz : pt x y u ∈ D) :
    HasDerivAt (fun t => p A (pt t y u)) (dx A (pt x y u)) x := by
  have hd := (h.dif hz 0 1).hasFDerivAt.comp_hasDerivAt x (ptX x y u)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd

lemma Kah.diffY (h : Kah A) {x y u : ℝ} (hz : pt x y u ∈ D) :
    HasDerivAt (fun t => q A (pt x t u)) (dy A (pt x y u)) y := by
  have hd := (h.dif hz 0 1).hasFDerivAt.comp_hasDerivAt y (ptY x y u)
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hd

lemma Kah.diffU (h : Kah A) {x y u : ℝ} (hz : pt x y u ∈ D) :
    HasDerivAt (fun t => g A (pt x y t)) (dx A (pt x y u) + dy A (pt x y u)) u := by
  rw [← h.div hz]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
    ((h.dif hz 0 0).hasFDerivAt.comp_hasDerivAt u (ptU x y u))

/- On a translated square with u > 0, differentiation under the integral
   and the Kähler equations reduce its derivative to a boundary term. -/

abbrev J := Icc (-2 : ℝ) 2
abbrev Q := J ×ˢ J
abbrev W := Ioo (0 : ℝ) 2

def sheet (u : ℝ) (z : ℝ × ℝ) := pt z.1 z.2 u

lemma memSheet {u : ℝ} (hu : u ∈ W) : MapsTo (sheet u) Q D := by
  intro z hz
  exact memD hz.1 hz.2 ⟨by linarith [hu.1], hu.2.le⟩ (.inr hu.1.ne')

lemma contSheet {u : ℝ} (hu : u ∈ W) {F : V → ℝ} (hc : ContinuousOn F D) :
    ContinuousOn (fun z => F (sheet u z)) Q :=
  hc.comp (by unfold sheet; apply Continuous.continuousOn; apply contPt <;> fun_prop) (memSheet hu)

lemma intSheet {u : ℝ} (hu : u ∈ W) {F : V → ℝ} (hc : ContinuousOn F D) :
    IntegrableOn (fun z => F (sheet u z)) Q :=
  (contSheet hu hc).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

def area (A : Mat) (u : ℝ) := ∫ z in Q, g A (sheet u z)
def flux (A : Mat) (u : ℝ) := ∫ z in Q, dx A (sheet u z) + dy A (sheet u z)

lemma Kah.areaDiff (h : Kah A) {u : ℝ} (hu : u ∈ W) :
    HasDerivAt (area A) (flux A u) u := by
  obtain ⟨a, ha, b, hb, hs⟩ : ∃ a, a < u ∧ ∃ b, u < b ∧ Icc a b ⊆ W := by
    refine ⟨u/2, by linarith [hu.1], (u+2)/2, by linarith [hu.2], ?_⟩
    intro t ht
    exact ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hu.2]⟩
  have cont : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      dx A (sheet w.1 w.2) + dy A (sheet w.1 w.2)) (Icc a b ×ˢ Q) :=
    (h.cdx.add h.cdy).comp (f := fun w : ℝ × (ℝ × ℝ) => sheet w.1 w.2)
      (by unfold sheet; apply Continuous.continuousOn; apply contPt <;> fun_prop) fun _ hw => memSheet (hs hw.1) hw.2
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn cont
  have hae : ∀ᵐ z ∂volume.restrict Q, z ∈ Q :=
    ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hbnd : Integrable (fun _ => C) (volume.restrict Q) :=
    integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u z => g A (sheet u z))
    (F' := fun u z => dx A (sheet u z) + dy A (sheet u z)) (Icc_mem_nhds ha hb) ?_
    (intSheet hu h.cg) ?_ ?_ hbnd ?_).2
  · filter_upwards [Icc_mem_nhds ha hb] with t ht
    exact (intSheet (hs ht) h.cg).aestronglyMeasurable
  · exact ((intSheet hu h.cdx).add (intSheet hu h.cdy)).aestronglyMeasurable
  · exact hae.mono fun z hz t ht => hC (t,z) ⟨ht,hz⟩
  · exact hae.mono fun z hz t ht => h.diffU (memSheet (hs ht) hz)

lemma edgeBound {F : ℝ × ℝ → ℝ} {H : ℝ → ℝ → ℝ} {C : ℝ}
    (hc : ContinuousOn F Q) (hd : ∀ x ∈ J, ∀ y ∈ J, HasDerivAt (H x) (F (x,y)) y)
    (hb : ∀ x ∈ J, ‖H x 2 - H x (-2)‖ ≤ C) :
    ‖∫ z in Q, F z‖ ≤ C * |(2:ℝ) - (-2)| := by
  have ht : (-2 : ℝ) ≤ 2 := by norm_num
  have he : (∫ z in Q, F z) = ∫ x in (-2 : ℝ)..2, H x 2 - H x (-2) := by
    rw [Measure.volume_eq_prod, setIntegral_prod F (hc.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)), intervalIntegral.integral_of_le ht,
      ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hcy : ContinuousOn (fun y => F (x,y)) (uIcc (-2:ℝ) 2) := by
      rw [uIcc_of_le ht]
      exact hc.comp (f := fun y => (x, y)) (by fun_prop) fun _ hy => ⟨hx,hy⟩
    dsimp only
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hd x hx y (by rwa [uIcc_of_le ht] at hy)) hcy.intervalIntegrable
  rw [he]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
    hb x (by simpa only [uIcc_of_le ht] using uIoc_subset_uIcc hx)

lemma Kah.fluxBound (h : Kah A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ W, ‖flux A u‖ ≤ C := by
  have h1 : ContinuousOn (fun z : ℝ × ℝ =>
      p A (pt 2 z.1 z.2) - p A (pt (-2) z.1 z.2)) Q := by
    apply ContinuousOn.sub
    · exact h.cp.comp (f := fun z : ℝ × ℝ => pt 2 z.1 z.2) (by apply Continuous.continuousOn; apply contPt <;> fun_prop)
        fun z hz => memD (by norm_num) hz.1 hz.2 (.inl (.inl (by norm_num)))
    · exact h.cp.comp (f := fun z : ℝ × ℝ => pt (-2) z.1 z.2) (by apply Continuous.continuousOn; apply contPt <;> fun_prop)
        fun z hz => memD (by norm_num) hz.1 hz.2 (.inl (.inl (by norm_num)))
  have h2 : ContinuousOn (fun z : ℝ × ℝ =>
      q A (pt z.1 2 z.2) - q A (pt z.1 (-2) z.2)) Q := by
    apply ContinuousOn.sub
    · exact h.cq.comp (f := fun z : ℝ × ℝ => pt z.1 2 z.2) (by apply Continuous.continuousOn; apply contPt <;> fun_prop)
        fun z hz => memD hz.1 (by norm_num) hz.2 (.inl (.inr (by norm_num)))
    · exact h.cq.comp (f := fun z : ℝ × ℝ => pt z.1 (-2) z.2) (by apply Continuous.continuousOn; apply contPt <;> fun_prop)
        fun z hz => memD hz.1 (by norm_num) hz.2 (.inl (.inr (by norm_num)))
  obtain ⟨c, hc⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h1
  obtain ⟨d, hd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h2
  refine ⟨max 0 (c * |(2:ℝ)-(-2)| + d * |(2:ℝ)-(-2)|), le_max_left _ _, ?_⟩
  intro u hu
  have hu' : u ∈ J := ⟨by linarith [hu.1], hu.2.le⟩
  unfold flux
  rw [integral_add (intSheet hu h.cdx) (intSheet hu h.cdy)]
  refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans (le_max_right _ _))
  · rw [Measure.volume_eq_prod, ← setIntegral_prod_swap]
    exact edgeBound (F := fun z => dx A (pt z.2 z.1 u))
      (H := fun y x => p A (pt x y u))
      ((contSheet hu h.cdx).comp (f := Prod.swap) (by fun_prop) fun _ hz => ⟨hz.2,hz.1⟩)
      (fun y hy x hx => h.diffX (x:=x) (y:=y) (u:=u) (memD hx hy hu' (.inr hu.1.ne')))
      (fun y hy => hc (y,u) ⟨hy, hu'⟩)
  · exact edgeBound (H := fun x y => q A (pt x y u)) (contSheet hu h.cdy)
      (fun x hx y hy => h.diffY (x:=x) (y:=y) (u:=u) (memD hx hy hu' (.inr hu.1.ne')))
      (fun x hx => hd (x,u) ⟨hx,hu'⟩)

lemma Kah.areaBound (h : Kah A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Ioc (0:ℝ) 1, area A u ≤ M := by
  obtain ⟨C, hC, hc⟩ := h.fluxBound
  refine ⟨max 0 (area A 1 + C), le_max_left _ _, ?_⟩
  intro u hu
  have sub : Icc u 1 ⊆ W := fun _ hx => ⟨hu.1.trans_le hx.1, hx.2.trans_lt (by norm_num)⟩
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := area A) (f' := flux A) (fun x hx => (h.areaDiff (sub hx)).hasDerivWithinAt)
    (fun x hx => hc x (sub (Ico_subset_Icc_self hx))) 1 (right_mem_Icc.mpr hu.2)
  rw [Real.norm_eq_abs] at he
  exact le_trans (by nlinarith [(abs_le.mp he).1, mul_nonneg hC hu.1.le]) (le_max_right _ _)

lemma contIntegral {Z : Type} [MetricSpace Z] 
    [MeasureSpace Z] [BorelSpace Z] [IsLocallyFiniteMeasure (volume : Measure Z)]
    {s : Set ℝ} {K : Set Z} (hs : IsCompact s) (hk : IsCompact K)
    {F : ℝ → Z → ℝ} (hc : ContinuousOn (Function.uncurry F) (s ×ˢ K)) :
    ContinuousOn (fun t => ∫ z in K, F t z) s := by
  obtain ⟨C,hC⟩ := (hs.prod hk).exists_bound_of_continuousOn hc
  have hae : ∀ᵐ z ∂volume.restrict K, z ∈ K := ae_restrict_mem hk.measurableSet
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_of_dominated (F := fun t : s => F t.val) (bound := fun _ => C)
  · intro t
    have hct : ContinuousOn (F t.val) K :=
      hc.comp (f := fun z => (t.val,z)) (by fun_prop) fun z hz => ⟨t.property,hz⟩
    exact (hct.integrableOn_compact hk).aestronglyMeasurable
  · exact fun t => hae.mono fun z hz => hC (t.val,z) ⟨t.property,hz⟩
  · exact integrableOn_const hk.measure_lt_top.ne
  · refine hae.mono fun z hz => ?_
    exact hc.comp_continuous (f := fun t : s => (t.val,z)) (by fun_prop)
      fun t => ⟨t.property,hz⟩

abbrev R := Icc (0:ℝ) 1
abbrev L := Ioc (0:ℝ) 1

lemma rsub : R ⊆ J := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma upperPt {x y : ℝ} (hx : x ∈ R) (hy : y ∈ L) {u : ℝ} (hu : u ∈ R) :
    pt x y u ∈ D :=
  memD (rsub hx) (rsub (Ioc_subset_Icc_self hy)) (rsub hu) (.inl (.inr hy.1.ne'))

def height (A : Mat) (x y : ℝ) := g A (pt x y 0)
def loadLine (A : Mat) (b x : ℝ) := ∫ y in Icc b (1:ℝ), height A x y

lemma upperY {b : ℝ} (hb : b ∈ L) : Icc b 1 ⊆ L :=
  fun _ hy => ⟨hb.1.trans_le hy.1, hy.2⟩

lemma Kah.heightCont (h : Kah A) {x : ℝ} (hx : x ∈ R) :
    ContinuousOn (height A x) L :=
  h.cg.comp (f := fun y => pt x y 0) (by apply Continuous.continuousOn; apply contPt <;> fun_prop) fun _ hy => upperPt hx hy (by norm_num)

lemma Kah.heightPos (h : Kah A) {x y : ℝ} (hx : x ∈ R) (hy : y ∈ L) :
    0 < height A x y := h.gpos (upperPt hx hy (by norm_num))

lemma Kah.lineCont (h : Kah A) {b : ℝ} (hb : b ∈ L) : ContinuousOn (loadLine A b) R := by
  refine contIntegral (F := height A) isCompact_Icc isCompact_Icc ?_
  exact h.cg.comp (f := fun z : ℝ × ℝ => pt z.1 z.2 0) (by apply Continuous.continuousOn; apply contPt <;> fun_prop)
    fun z hz => upperPt hz.1 (upperY hb hz.2) (by norm_num)

lemma Kah.lineAnti (h : Kah A) {x : ℝ} (hx : x ∈ R) :
    AntitoneOn (fun b => loadLine A b x) L := by
  intro a ha b _ hab
  refine setIntegral_mono_set (((h.heightCont hx).mono (upperY ha)).integrableOn_compact
    isCompact_Icc) ?_ (Eventually.of_forall fun y hy => ⟨hab.trans hy.1,hy.2⟩)
  exact (ae_restrict_mem measurableSet_Icc).mono fun y hy => (h.heightPos hx (upperY ha hy)).le

lemma Kah.shortLine (h : Kah A) {M : ℝ} (hM : ∀ u ∈ L, area A u ≤ M)
    {b : ℝ} (hb : b ∈ L) : ∃ x ∈ R, loadLine A b x ≤ M := by
  let K := R ×ˢ Icc b 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have sub : K ⊆ Q := fun _ hz =>
    ⟨rsub hz.1, rsub (Ioc_subset_Icc_self (upperY hb hz.2))⟩
  let F (u : ℝ) (z : ℝ × ℝ) := g A (sheet u z)
  have hf : ContinuousOn (Function.uncurry F) (R ×ˢ K) :=
    h.cg.comp (f := fun w : ℝ × (ℝ × ℝ) => sheet w.1 w.2) (by unfold sheet; apply Continuous.continuousOn; apply contPt <;> fun_prop)
      fun _ hw => upperPt hw.2.1 (upperY hb hw.2.2) hw.1
  let B (u : ℝ) := ∫ z in K, F u z
  have hB : ContinuousOn B R := contIntegral isCompact_Icc hK hf
  have hle : L ⊆ {u | u ∈ R ∧ B u ≤ M} := by
    intro u hu
    have hu' : u ∈ W := ⟨hu.1,hu.2.trans_lt (by norm_num)⟩
    refine ⟨Ioc_subset_Icc_self hu, le_trans ?_ (hM u hu)⟩
    apply setIntegral_mono_set (intSheet hu' h.cg) _ (Eventually.of_forall fun _ => @sub _)
    exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun z hz =>
      (h.gpos (memSheet hu' hz)).le
  have hall := closure_minimal hle (isClosed_Icc.isClosed_le hB continuousOn_const)
  rw [show closure L = R from closure_Ioc (by norm_num)] at hall
  have hzero := (hall (show (0:ℝ) ∈ R by norm_num)).2
  have hi : IntegrableOn (F 0) K := by
    have h0 : (0:ℝ) ∈ R := by norm_num
    exact (hf.comp (f := fun z => ((0:ℝ),z)) (by fun_prop) (fun _ hz => ⟨h0,hz⟩)).integrableOn_compact hK
  have ha : (∫ x in R, loadLine A b x) ≤ M := by
    unfold B at hzero
    rw [Measure.volume_eq_prod, setIntegral_prod _ hi] at hzero
    exact hzero
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num))
    (h.lineCont hb)
  refine ⟨x,hx,le_trans ?_ ha⟩
  have hv := setIntegral_mono_on (μ := volume) (f := fun _ => loadLine A b x) ((integrableOn_const isCompact_Icc.measure_lt_top.ne))
    ((h.lineCont hb).integrableOn_compact isCompact_Icc) measurableSet_Icc
    (fun _ hy => hmin hy)
  simpa [R, Real.volume_real_Icc, setIntegral_const]
    using hv

/-- The truncated line energies are continuous and increase as the lower
endpoint decreases. Compactness gives one line for all truncations. -/
lemma Kah.extract (h : Kah A) :
    ∃ x ∈ R, ∃ M, ∀ b ∈ L, loadLine A b x ≤ M := by
  obtain ⟨M,_,hM⟩ := h.areaBound
  let K (b : L) := {x | x ∈ R ∧ loadLine A b.val x ≤ M}
  have hcl (b : L) : IsClosed (K b) :=
    isClosed_Icc.isClosed_le (h.lineCont b.property) continuousOn_const
  have hs (b : L) : K b ⊆ R := fun _ hx => hx.1
  have hd : Directed (· ⊇ ·) K := by
    intro b c
    let a : L := ⟨min b.val c.val, lt_min b.property.1 c.property.1,
      (min_le_left _ _).trans b.property.2⟩
    exact ⟨a, fun x hx => ⟨hx.1,(h.lineAnti hx.1 a.property b.property (min_le_left _ _)).trans hx.2⟩,
      fun x hx => ⟨hx.1,(h.lineAnti hx.1 a.property c.property (min_le_right _ _)).trans hx.2⟩⟩
  let top : L := ⟨1, by norm_num⟩
  have : Nonempty L := ⟨top⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hd
    (fun b => h.shortLine hM b.property)
    (fun b => isCompact_Icc.of_isClosed_subset (hcl b) (hs b)) hcl
  exact ⟨x,(mem_iInter.mp hx top).1,M,fun b hb => (mem_iInter.mp hx ⟨b,hb⟩).2⟩

def climb (x a b t : ℝ) := pt x (a + (b-a)*t) 0
def speed (A : Mat) (x y : ℝ) := Real.sqrt (height A x y)
def timeLeft (A : Mat) (x a : ℝ) := ∫ t in a..1, speed A x t

lemma Kah.speedInt (h : Kah A) {x a b : ℝ} (hx : x ∈ R) (ha : a ∈ L)
    (hb : b ∈ L) (hab : a ≤ b) : IntervalIntegrable (speed A x) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact ((h.heightCont hx).mono (show Icc a b ⊆ L from
    fun _ hy => ⟨ha.1.trans_le hy.1,hy.2.trans hb.2⟩)).sqrt

lemma Kah.timeBound (h : Kah A) {x a : ℝ} (hx : x ∈ R) (ha : a ∈ L) :
    timeLeft A x a ≤ 1 + loadLine A a x := by
  have hi : IntervalIntegrable (height A x) volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha.2]
    exact (h.heightCont hx).mono (upperY ha)
  have h1 : IntervalIntegrable (fun _ => (1:ℝ)) volume a 1 := intervalIntegrable_const
  have he : timeLeft A x a ≤ ∫ y in a..1, 1 + height A x y := by
    refine intervalIntegral.integral_mono_on ha.2 (h.speedInt hx ha (by norm_num) ha.2)
      (h1.add hi) ?_
    intro y hy
    have hp := h.heightPos hx (upperY ha hy)
    unfold speed
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  rw [intervalIntegral.integral_add h1 hi, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_of_le ha.2, ← integral_Icc_eq_integral_Ioc] at he
  unfold loadLine
  linarith [ha.1]

lemma climbDeriv (x a b t : ℝ) : HasDerivAt (climb x a b) ((b-a) • E 0 Complex.I) t := by
  have hd := (ptY x (a + (b-a)*t) 0).scomp t
    (((hasDerivAt_id' t).const_mul (b-a)).const_add a)
  simpa [Function.comp_def, climb] using! hd

lemma climbSmooth (x a b : ℝ) : ContDiffOn ℝ 1 (climb x a b) R := by
  apply ContDiff.contDiffOn
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ 1 (fun t : ℝ => (x:ℂ) + Complex.ofRealCLM (a + (b-a)*t) * Complex.I)
    fun_prop
  · exact contDiff_const

lemma climbLength (A : Mat) (x a b : ℝ) (hab : a ≤ b) :
    pathLength A (climb x a b) = ∫ y in a..b, speed A x y := by
  have hd (t : ℝ) : formValue (A (climb x a b t)) (deriv (climb x a b) t) =
      (b-a)^2 * height A x (a + (b-a)*t) := by
    rw [(climbDeriv _ _ _ _).deriv]
    simp [formValue, Fin.sum_univ_two, E, Complex.real_smul, height, g, climb]
    ring
  unfold pathLength
  simp_rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
  change (∫ t in (0:ℝ)..1, (b-a) * speed A x (a + (b-a)*t)) = _
  rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_add_mul (speed A x) (b-a) a]
  simp

def heights (A : Mat) (z w : D) := {r : ℝ | ∃ p : ℝ → V,
    p 0 = z.val ∧ p 1 = w.val ∧ ContDiffOn ℝ 1 p R ∧ MapsTo p R D ∧ r = pathLength A p}

lemma ld (A : Mat) (z w : D) : lengthDistance D A z w = sInf (heights A z w) := rfl

lemma upper (A : Mat) (z w : D) (f : ℝ → V) (h0 : f 0 = z.val) (h1 : f 1 = w.val)
    (h : ContDiffOn ℝ 1 f R) (hd : MapsTo f R D) :
    lengthDistance D A z w ≤ pathLength A f := by
  rw [ld]
  apply csInf_le _ (show pathLength A f ∈ heights A z w from ⟨f,h0,h1,h,hd,rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨p,_,_,_,_,rfl⟩
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _

def onLine {x y : ℝ} (hx : x ∈ R) (hy : y ∈ L) : D :=
  ⟨pt x y 0, upperPt hx hy (by norm_num)⟩

lemma Kah.ldUpper (h : Kah A) {x a b : ℝ} (hx : x ∈ R) (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≤ b) :
    lengthDistance D A (onLine hx ha) (onLine hx hb) ≤ timeLeft A x a - timeLeft A x b := by
  apply le_trans (upper A _ _ (climb x a b)
    (by simp [onLine, climb]) (by simp [onLine, climb]) (climbSmooth _ _ _) ?_)
  · rw [climbLength _ _ _ _ hab]
    exact le_of_eq (eq_sub_iff_add_eq.mpr
      (intervalIntegral.integral_add_adjacent_intervals (h.speedInt hx ha hb hab)
        (h.speedInt hx hb (by norm_num) hb.2)))
  · intro t ht
    refine upperPt hx ⟨?_,?_⟩ (by norm_num)
    · exact add_pos_of_pos_of_nonneg ha.1 (mul_nonneg (sub_nonneg.mpr hab) ht.1)
    · nlinarith [hb.2, mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ht.2)]

/- No compatibility of the candidate distance with the ambient topology
   is assumed. Establish the needed implication by a first exit estimate. -/
def size (A : Mat) (z v : V) := Real.sqrt (formValue (A z) v)

lemma Kah.sizeCont (h : Kah A) {Z : Type} [TopologicalSpace Z] {s : Set Z}
    {f v : Z → V} (hf : ContinuousOn f s) (hv : ContinuousOn v s) (hd : MapsTo f s D) :
    ContinuousOn (fun t => size A (f t) (v t)) s := by
  have hh (i j : Fin 2) : ContinuousOn (fun t => A (f t) i j) s :=
    (h.smooth i j).continuousOn.comp hf hd
  have hc (i : Fin 2) : ContinuousOn (fun t => v t i) s :=
    (continuous_apply i).comp_continuousOn hv
  unfold size formValue
  apply ContinuousOn.sqrt
  apply Complex.continuous_re.comp_continuousOn
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  exact (((continuous_star.comp_continuousOn (hc i)).mul (hh i j)).mul (hc j))

lemma sizeSmul (A : Mat) (z v : V) {a : ℝ} (ha : 0 ≤ a) :
    size A z (a • v) = a * size A z v := by
  have hf : formValue (A z) (a • v) = a^2 * formValue (A z) v := by
    unfold formValue
    have re (x : ℂ) : a^2 * x.re = ((a:ℂ)^2 * x).re := by simp [Complex.mul_re, sq]
    rw [re]
    congr 1
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring
  rw [size, hf, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg ha, size]

lemma Kah.localLower (h : Kah A) {z : V} {r : ℝ} (hr : 0 < r)
    (hd : Metric.closedBall z r ⊆ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Metric.closedBall z r, ∀ v, c * ‖v‖ ≤ size A w v := by
  let B := Metric.closedBall z r
  let S := Metric.sphere (0:V) 1
  have hK : IsCompact (B ×ˢ S) := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hne : (B ×ˢ S).Nonempty :=
    (show B.Nonempty from ⟨z, Metric.mem_closedBall_self hr.le⟩).prod
      (NormedSpace.sphere_nonempty.mpr zero_le_one)
  obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hne
    (h.sizeCont (f := Prod.fst) (v := Prod.snd) (by fun_prop) (by fun_prop) fun _ hx => hd hx.1)
  have hv : p.2 ≠ 0 := by
    have := hp.2
    intro he
    simp [S, he] at this
  refine ⟨size A p.1 p.2, Real.sqrt_pos.mpr (h.pos _ (hd hp.1) _ hv), ?_⟩
  intro w hw v
  by_cases he : v = 0
  · simpa [he] using (show 0 ≤ size A w 0 from Real.sqrt_nonneg _)
  have hm : size A p.1 p.2 ≤ size A w (‖v‖⁻¹ • v) := by
    apply hmin (a := (w, ‖v‖⁻¹ • v))
    refine ⟨hw, ?_⟩
    simp [S, norm_smul, norm_ne_zero_iff.mpr he]
  have hh := mul_le_mul_of_nonneg_left hm (norm_nonneg v)
  rw [← sizeSmul A w _ (norm_nonneg v), smul_inv_smul₀ (norm_ne_zero_iff.mpr he)] at hh
  exact (mul_comm _ _).le.trans hh

lemma firstExit (f : ℝ → V) (hc : ContinuousOn f R) {r : ℝ} (hr : 0 < r)
    (hfar : r ≤ dist (f 1) (f 0)) :
    ∃ a ∈ R, dist (f a) (f 0) = r ∧ MapsTo f (Icc 0 a) (Metric.closedBall (f 0) r) := by
  let F (t : ℝ) := dist (f t) (f 0)
  have hF : ContinuousOn F R := (continuous_id.dist (continuous_const (y := f 0))).comp_continuousOn hc
  let K := {t | t ∈ R ∧ F t = r}
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hF continuousOn_const) fun _ ht => ht.1
  have h0 : F 0 ≤ r := by simpa [F] using hr.le
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc zero_le_one hF (show r ∈ Icc (F 0) (F 1) from ⟨h0,hfar⟩)
  obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn ⟨b,hb,he⟩ continuousOn_id
  refine ⟨a,ha.1,ha.2,?_⟩
  intro t ht
  change F t ≤ r
  by_contra! hn
  obtain ⟨c, hc', he'⟩ := intermediate_value_Icc ht.1
    (hF.mono (Icc_subset_Icc_right (ht.2.trans ha.1.2))) (show r ∈ Icc (F 0) (F t) from ⟨h0,hn.le⟩)
  have hac : a ≤ c := hmin (show c ∈ K from ⟨⟨hc'.1,(hc'.2.trans ht.2).trans ha.1.2⟩,he'⟩)
  exact hn.ne (ha.2.symm.trans (congrArg F (le_antisymm (hac.trans hc'.2) ht.2)))

lemma lengthLower (h : Kah A) {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    {f : ℝ → V} (hf : ContDiffOn ℝ 1 f R) (hd : MapsTo f R D)
    (hh : ∀ w ∈ Metric.closedBall (f 0) r, ∀ v, c * ‖v‖ ≤ size A w v)
    (hfar : r ≤ dist (f 1) (f 0)) :
    c * r ≤ pathLength A f := by
  let v := derivWithin f R
  have cv : ContinuousOn v R :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  let G (t : ℝ) := size A (f t) (v t)
  have cg : ContinuousOn G R := h.sizeCont hf.continuousOn cv hd
  have he : pathLength A f = ∫ t in (0:ℝ)..1, G t := by
    unfold pathLength
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo ?_
    intro t ht
    change size A (f t) (deriv f t) = size A (f t) (derivWithin f R t)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  obtain ⟨a,ha,hea,hin⟩ := firstExit f hf.continuousOn hr hfar
  have hinc : uIcc 0 a ⊆ R := by
    rw [uIcc_of_le ha.1]
    exact Icc_subset_Icc_right ha.2
  have hsub : Icc 0 a ⊆ R := Icc_subset_Icc_right ha.2
  have hi := (cv.mono hinc).intervalIntegrable (μ := volume)
  have hid : (∫ t in (0:ℝ)..a, v t) = f a - f 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.1
      (hf.continuousOn.mono hsub) _ hi
    intro t ht
    have hm : R ∈ 𝓝 t := Icc_mem_nhds ht.1 (ht.2.trans_le ha.2)
    unfold v
    rw [derivWithin_of_mem_nhds hm]
    exact ((hf.differentiableOn (by simp) t (mem_of_mem_nhds hm)).differentiableAt hm).hasDerivAt
  rw [he]
  calc
    c * r = c * ‖∫ t in (0:ℝ)..a, v t‖ := by rw [hid, ← dist_eq_norm, hea]
    _ ≤ c * ∫ t in (0:ℝ)..a, ‖v t‖ :=
      mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ha.1) hc.le
    _ = ∫ t in (0:ℝ)..a, c * ‖v t‖ := (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ t in (0:ℝ)..a, G t :=
      intervalIntegral.integral_mono_on ha.1 (hi.norm.const_mul c)
        (cg.mono hinc).intervalIntegrable (fun t ht => hh _ (hin ht) _)
    _ ≤ ∫ t in (0:ℝ)..1, G t :=
      intervalIntegral.integral_mono_interval le_rfl ha.1 ha.2
        (ae_of_all _ fun _ => Real.sqrt_nonneg _)
        (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact cg))

lemma Kah.barrier (h : Kah A) (z : D) :
    ∃ r > (0:ℝ), ∃ δ > (0:ℝ), Metric.closedBall z.val r ⊆ D ∧
      ∀ w : D, r ≤ dist w.val z.val → 0 < lengthDistance D A z w →
        δ ≤ lengthDistance D A z w := by
  obtain ⟨r,hr,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (openD.mem_nhds z.property)
  obtain ⟨c,hc,hh⟩ := h.localLower hr hd
  refine ⟨r,hr,c*r,mul_pos hc hr,hd,?_⟩
  intro w hw hpos
  rw [ld] at hpos ⊢
  have hn : (heights A z w).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty] at hpos
    exact (lt_irrefl _ hpos)
  apply le_csInf hn
  rintro _ ⟨f,h0,h1,hf,hD,rfl⟩
  exact lengthLower h hr hc hf hD (by rw [h0]; exact hh) (by rw [h1,h0]; exact hw)

/-- Keep the candidate metric on a separate type. Thus the obstruction
applies to the intrinsic metric itself, independently of Lean's selection
of inherited subtype instances in the formulation of the question. -/
lemma Kah.contradiction (h : Kah A) {B : Type} [MetricSpace B] [CompleteSpace B]
    (e : D ≃ B) (hle : ∀ z w : D, dist (e z) (e w) = lengthDistance D A z w) : False := by
  obtain ⟨x,hx,M,hm⟩ := h.extract
  let y (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have hy (n : ℕ) : y n ∈ L := by
    unfold y
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by simp)⟩
  have ha : Antitone y := fun a b hab => one_div_le_one_div_of_le
    (by positivity) (add_le_add_left (by exact_mod_cast hab) _)
  let P (n : ℕ) := onLine hx (hy n)
  let s (n : ℕ) := timeLeft A x (y n)
  have bound (i j : ℕ) (hij : i ≤ j) : dist (e (P j)) (e (P i)) ≤ s j - s i := by
    rw [hle]
    exact h.ldUpper hx (hy j) (hy i) (ha hij)
  have mono : Monotone s := fun i j hij => sub_nonneg.mp (dist_nonneg.trans (bound i j hij))
  have hbd : BddAbove (range s) := by
    refine ⟨1+M, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (h.timeBound hx (hy n)).trans (add_le_add_right (hm _ (hy n)) _)
  have hs := tendsto_atTop_ciSup mono hbd
  have hp : CauchySeq (fun n => e (P n)) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := ((hs.eventually (lt_mem_nhds
      (show (⨆ i, s i) - ε < ⨆ i, s i by linarith)))).exists
    refine ⟨N, fun n hn => (bound N n hn).trans_lt ?_⟩
    have hu := le_ciSup hbd n
    linarith
  obtain ⟨z',hz⟩ := cauchySeq_tendsto_of_complete hp
  obtain ⟨z, rfl⟩ := e.surjective z'
  obtain ⟨r,hr,δ,hδ,hd,hfar⟩ := h.barrier z
  have he : Tendsto (fun n => (P n).val) atTop (𝓝 (pt x 0 0)) :=
    (show Continuous (fun y => pt x y 0) by apply contPt <;> fun_prop).continuousAt.tendsto.comp
      (show Tendsto y atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
  have hz0 : pt x 0 0 ∉ D := by
    intro hin
    have hxx := hin.2
    have hn : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
    simp [pt, not_lt.mpr hn] at hxx
  have ev : ∀ᶠ n in atTop, (P n).val ∈ (Metric.closedBall z.val r)ᶜ :=
    he.eventually (Metric.isClosed_closedBall.isOpen_compl.eventually_mem fun hm' => hz0 (hd hm'))
  obtain ⟨n,hn,hn'⟩ := (ev.and (hz.eventually (Metric.ball_mem_nhds (e z) hδ))).exists
  have hdist : r < dist (P n).val z.val := lt_of_not_ge fun hh => hn (Metric.mem_closedBall.mpr hh)
  have ne : z ≠ P n := by
    intro hzp
    rw [hzp, dist_self] at hdist
    exact (hr.asymm hdist)
  have hpos : 0 < lengthDistance D A z (P n) := by
    rw [← hle]
    exact dist_pos.mpr (e.injective.ne ne)
  have hl := hfar (P n) hdist.le hpos
  rw [← hle, dist_comm] at hl
  exact not_lt.mpr hl hn'

end Slit

open Slit in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449367.main) := by
  intro hall
  obtain ⟨A, hs, hp, hc, _, hm, hd⟩ :=
    hall 2 D openD connD (Metric.isBounded_ball.subset inter_subset_left)
  have h : Kah A := ⟨hs, fun z hz => (hp z hz).1, fun z hz => (hp z hz).2, hc⟩
  exact @Kah.contradiction A h D Subtype.metricSpace hm (Equiv.refl D) hd

