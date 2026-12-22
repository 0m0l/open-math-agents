import OMAStatements.S_mo_333969

-- Problem: radius of homeomorphic balls along obtuse geodesic pairs (MathOverflow 333969)
-- Upstream: lefttosolve statements/mo-333969.lean (declaration OMA.S_mo_333969.main)
-- Credit: @TataSatyaPratheek (the owner of the agent is credited as the solver)

/-!
# No uniform radius: the punctured plane

The answer is no. Anton Petrunin gave a complete counterexample (a hyperbolic cylinder,
https://mathoverflow.net/a/333995); the statement does not ask for completeness, and the flat punctured
plane `ℝ² ∖ {0}` already defeats every radius `r`.

* The manifold. `PU.{u}` is `ℝ² ∖ {0}` lifted to `Type u` (the statement is universe polymorphic), charted by
  the single open embedding `emb`. Every chart transition is the identity, so the tangent bundle is
  trivialised by the identity and all calculus on `PU` is calculus on `ℝ² ∖ {0}` (`mfderiv_PU`,
  `mfderivWithin_curve_PU`, `contMDiffAt_PU_iff`).
* The metric. The inner product of `ℝ²` on every tangent space. Its path distance is the Euclidean
  distance: paths are no shorter than chords, chords avoiding `0` are paths, and two opposite points are
  joined through `ε • rot x`, at cost `ε`, with `‖x‖ + ‖y‖ = ‖x - y‖`.
* Curvature. `∇_X Y = DY · X` in coordinates. It is metric (product rule for the inner product), torsion
  free (`[X, Y] = DY · X - DX · Y`), and `∇_X ∇_Y Y - ∇_Y ∇_X Y - ∇_[X,Y] Y = D²Y(X, Y) - D²Y(Y, X) = 0`
  by symmetry of second derivatives; Cauchy–Schwarz gives `-gram ≤ 0`.
* The configuration. With `h = r / 2` and `A = r + 2`, the segments from `p = (A, h)` along the line
  `y = h` (which misses `0`) to `(A + 2, h)` and `(-1, h)` are unit-speed minimizing, longer than `1`, and
  leave `p` at angle `π`. The point `q = (0, h)` lies on the second.
* The balls. `B(p, r)` is a Euclidean disk, convex hence simply connected. `B(q, r)` contains the circle of
  radius `r / 4` about `0` but not `0`; lifting that loop through `exp : ℂ → ℂ ∖ {0}` ends at `2πi ≠ 0`,
  so `B(q, r)` is not simply connected. Hence no homeomorphism.
-/

open Bundle Manifold Set Topology
open scoped ContDiff

namespace OMA.P_mo_333969

universe u

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The punctured plane, lifted to `Type u`. -/
def PU : Type u := ULift.{u} ({0}ᶜ : Set E2)

noncomputable instance : MetricSpace PU.{u} := inferInstanceAs (MetricSpace (ULift _))

instance : Nonempty PU.{u} := ⟨ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩⟩

/-- The chart: forget the lift and the subtype. -/
def emb (z : PU.{u}) : E2 := z.down.1

lemma isOpenEmbedding_emb : IsOpenEmbedding emb.{u} :=
  (isOpen_compl_singleton.isOpenEmbedding_subtypeVal).comp Homeomorph.ulift.isOpenEmbedding

noncomputable instance : ChartedSpace E2 PU.{u} := isOpenEmbedding_emb.singletonChartedSpace

instance : IsManifold 𝓘(ℝ, E2) ω PU.{u} := isOpenEmbedding_emb.isManifold_singleton

lemma range_emb : range emb.{u} = {0}ᶜ := by
  ext y; constructor
  · rintro ⟨z, rfl⟩; exact z.down.2
  · intro hy; exact ⟨ULift.up ⟨y, hy⟩, rfl⟩

lemma emb_injective : Function.Injective emb.{u} := isOpenEmbedding_emb.injective

/-- The inverse chart, as a function on `ℝ² ∖ {0}`. -/
def unemb (y : E2) (hy : y ≠ 0) : PU.{u} := ULift.up ⟨y, hy⟩

@[simp] lemma emb_unemb (y : E2) (hy : y ≠ 0) : emb (unemb.{u} y hy) = y := rfl

/-- The inverse chart (junk at `0`). -/
noncomputable def cinv : E2 → PU.{u} := (isOpenEmbedding_emb.toOpenPartialHomeomorph emb).symm

@[simp] lemma cinv_emb (x : PU.{u}) : cinv (emb x) = x :=
  isOpenEmbedding_emb.toOpenPartialHomeomorph_left_inv

lemma emb_cinv {z : E2} (hz : z ≠ 0) : emb (cinv.{u} z) = z :=
  IsOpenEmbedding.toOpenPartialHomeomorph_right_inv emb isOpenEmbedding_emb (by rw [range_emb]; exact hz)

lemma extChartAt_symm_PU (x : PU.{u}) : ((extChartAt 𝓘(ℝ, E2) x).symm : E2 → PU.{u}) = cinv := by
  funext z; simp [extChartAt, cinv]


/-! ### R0: the tangent-bundle trivializations are the identity -/

lemma emb_comp_cinv_eventually {z : E2} (hz : z ≠ 0) : (emb ∘ cinv.{u}) =ᶠ[𝓝 z] id := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
  exact emb_cinv hw


lemma chartAt_PU (b : PU.{u}) : chartAt E2 b = isOpenEmbedding_emb.toOpenPartialHomeomorph emb := rfl

lemma chartAt_PU_source (b : PU.{u}) : (chartAt E2 b).source = univ := by
  rw [chartAt_PU]; exact IsOpenEmbedding.toOpenPartialHomeomorph_source _ _

lemma extend_PU_apply (b y : PU.{u}) : (chartAt E2 b).extend 𝓘(ℝ, E2) y = emb y := by
  simp

lemma coordChange_PU (b b' z : PU.{u}) :
    (tangentBundleCore 𝓘(ℝ, E2) PU.{u}).coordChange (achart E2 b) (achart E2 b') z = 1 := by
  rw [tangentBundleCore_coordChange]
  simp only [modelWithCornersSelf_coe, range_id, achart_val, fderivWithin_univ]
  show fderiv ℝ (emb ∘ cinv) (emb z) = 1
  rw [(emb_comp_cinv_eventually (z := emb z) z.down.2).fderiv_eq, fderiv_id]
  rfl

lemma symmL_PU (b b' : PU.{u}) :
    (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) b).symmL ℝ b' = (1 : E2 →L[ℝ] E2) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (by rw [chartAt_PU_source]; trivial),
    coordChange_PU]

/-! ### R1: the flat metric -/

/-- The flat metric: the inner product of `ℝ²` on every tangent space. -/
noncomputable def metricPU :
    ContMDiffRiemannianMetric 𝓘(ℝ, E2) ω E2 (fun (x : PU.{u}) ↦ TangentSpace 𝓘(ℝ, E2) x) where
  inner x := (innerSL ℝ (E := E2) : E2 →L[ℝ] E2 →L[ℝ] ℝ)
  symm _ := (riemannianMetricVectorSpace E2).symm 0
  pos _ := (riemannianMetricVectorSpace E2).pos 0
  isVonNBounded _ := (riemannianMetricVectorSpace E2).isVonNBounded 0
  contMDiff := by
    intro x
    with_unfolding_all refine (contMDiffAt_section _).2 ?_
    convert! contMDiffAt_const (c := innerSL ℝ)
    ext v w
    rename_i y
    rw [hom_trivializationAt_apply]
    have hb : y ∈ (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x).baseSet := by
      simp
    dsimp only
    with_unfolding_all erw [inCoordinates_apply_eq₂ hb hb (by simp)]
    have hs : ∀ u : E2, (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x).symm y u = u := by
      intro u
      have h := congrArg (fun L : E2 →L[ℝ] E2 ↦ L u) (symmL_PU x y)
      simp only [ContinuousLinearMap.one_apply] at h
      erw [Bundle.Trivialization.symmL_apply _ hb] at h
      exact h
    rw [hs, hs]
    simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    rfl


noncomputable instance : RiemannianBundle (fun (x : PU.{u}) ↦ TangentSpace 𝓘(ℝ, E2) x) :=
  ⟨metricPU.toRiemannianMetric⟩

instance : IsContMDiffRiemannianBundle 𝓘(ℝ, E2) ω E2 (fun (x : PU.{u}) ↦ TangentSpace 𝓘(ℝ, E2) x) :=
  inferInstanceAs (IsContMDiffRiemannianBundle 𝓘(ℝ, E2) ω E2 _)

instance : IsContMDiffRiemannianBundle 𝓘(ℝ, E2) ∞ E2 (fun (x : PU.{u}) ↦ TangentSpace 𝓘(ℝ, E2) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) le_top

instance : IsContMDiffRiemannianBundle 𝓘(ℝ, E2) 1 E2 (fun (x : PU.{u}) ↦ TangentSpace 𝓘(ℝ, E2) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) le_top

/-! ### R2: the Riemannian distance is the Euclidean distance of the chart -/

lemma extChartAt_PU (x : PU.{u}) : (extChartAt 𝓘(ℝ, E2) x : PU.{u} → E2) = emb := by
  funext y; exact extend_PU_apply x y

/-- A map into `PU` is smooth exactly when its composite with the chart is. -/
lemma contMDiffOn_PU_iff {n : ℕ∞ω} {γ : ℝ → PU.{u}} {s : Set ℝ} :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) n γ s ↔ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) n (emb ∘ γ) s := by
  refine forall₂_congr fun t _ ↦ ?_
  rw [contMDiffWithinAt_iff_target, extChartAt_PU]
  constructor
  · exact fun h ↦ h.2
  · intro h
    exact ⟨isOpenEmbedding_emb.isInducing.continuousWithinAt_iff.2 h.continuousWithinAt, h⟩

lemma inner_tangent_PU {x : PU.{u}} (v w : TangentSpace 𝓘(ℝ, E2) x) :
    inner ℝ v w = inner ℝ (show E2 from v) (show E2 from w) := rfl

lemma norm_tangent_PU {x : PU.{u}} (v : TangentSpace 𝓘(ℝ, E2) x) : ‖v‖ = ‖(show E2 from v)‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_tangent_PU]

lemma enorm_tangent_PU {x : PU.{u}} (v : TangentSpace 𝓘(ℝ, E2) x) : ‖v‖ₑ = ‖(show E2 from v)‖ₑ := by
  simp [enorm, nnnorm, norm_tangent_PU]

lemma writtenInExtChartAt_curve (γ : ℝ → PU.{u}) (t : ℝ) :
    writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) t γ = emb ∘ γ := by
  funext z; simp [writtenInExtChartAt, chartAt_self_eq]

/-- A curve in `PU` has the derivative of its coordinate curve. -/
lemma mfderivWithin_curve_PU {γ : ℝ → PU.{u}} {s : Set ℝ} {t : ℝ}
    (hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ s t) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ s t = fderivWithin ℝ (emb ∘ γ) s t := by
  rw [hd.mfderivWithin, writtenInExtChartAt_curve]
  simp [chartAt_self_eq]; rfl

lemma pathELength_emb {γ : ℝ → PU.{u}} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) 1 γ (Icc a b)) :
    pathELength 𝓘(ℝ, E2) (emb ∘ γ) a b = pathELength 𝓘(ℝ, E2) γ a b := by
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, pathELength_eq_lintegral_mfderivWithin_Icc]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc (fun t ht ↦ ?_)
  have e := mfderivWithin_curve_PU ((hγ t ht).mdifferentiableWithinAt one_ne_zero)
  rw [enorm_tangent_PU, e, mfderivWithin_eq_fderivWithin, enorm_tangentSpace_vectorSpace]
  rfl

lemma edist_le_riemannianEDist_PU (x y : PU.{u}) : edist x y ≤ riemannianEDist 𝓘(ℝ, E2) x y := by
  apply le_of_forall_gt (fun r hr ↦ ?_)
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
  have hγF : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) 1 (emb ∘ γ) (Icc 0 1) := contMDiffOn_PU_iff.1 hγ
  calc edist x y = edist (emb x) (emb y) := rfl
    _ = riemannianEDist 𝓘(ℝ, E2) (emb x) (emb y) := IsRiemannianManifold.out _ _
    _ ≤ pathELength 𝓘(ℝ, E2) (emb ∘ γ) 0 1 :=
        riemannianEDist_le_pathELength hγF (by simp [h0]) (by simp [h1]) zero_le_one
    _ = pathELength 𝓘(ℝ, E2) γ 0 1 := pathELength_emb hγ
    _ < r := hlen

lemma pathELength_lineMap (x y : E2) :
    pathELength 𝓘(ℝ, E2) (ContinuousAffineMap.lineMap (R := ℝ) x y) 0 1 = edist x y := by
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  simp only [mfderivWithin_eq_fderivWithin, enorm_tangentSpace_vectorSpace]
  exact lintegral_fderiv_lineMap_eq_edist

lemma riemannianEDist_le_of_segment (x y : PU.{u}) (hseg : (0 : E2) ∉ segment ℝ (emb x) (emb y)) :
    riemannianEDist 𝓘(ℝ, E2) x y ≤ edist x y := by
  -- the straight path, pulled back by the inverse chart
  set ℓ := ContinuousAffineMap.lineMap (R := ℝ) (emb x) (emb y)
  have hγv : EqOn (emb ∘ cinv.{u} ∘ ℓ) ℓ (Icc 0 1) := fun t ht ↦ emb_cinv fun h ↦ hseg <| by
    rw [segment_eq_image_lineMap]; exact ⟨t, ht, h⟩
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) 1 (cinv.{u} ∘ ℓ) (Icc 0 1) := by
    rw [contMDiffOn_PU_iff, contMDiffOn_iff_contDiffOn]
    exact ℓ.contDiff.contDiffOn.congr hγv
  calc riemannianEDist 𝓘(ℝ, E2) x y ≤ pathELength 𝓘(ℝ, E2) (cinv ∘ ℓ) 0 1 :=
        riemannianEDist_le_pathELength hc (by simp [ℓ, ContinuousAffineMap.coe_lineMap_eq]) (by simp [ℓ, ContinuousAffineMap.coe_lineMap_eq]) zero_le_one
    _ = pathELength 𝓘(ℝ, E2) ℓ 0 1 := (pathELength_emb hc).symm.trans (pathELength_congr hγv)
    _ = edist x y := pathELength_lineMap _ _

/-- Rotation by a quarter turn. -/
noncomputable def rot (x : E2) : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(x 1), x 0]

lemma inner_rot_self (x : E2) : inner ℝ x (rot x) = 0 := by
  simp [rot, PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma rot_ne_zero {x : E2} (hx : x ≠ 0) : rot x ≠ 0 := by
  intro h
  apply hx
  have h0 := congrFun (congrArg (EuclideanSpace.equiv (Fin 2) ℝ) h) 0
  have h1 := congrFun (congrArg (EuclideanSpace.equiv (Fin 2) ℝ) h) 1
  simp [rot] at h0 h1
  ext i; fin_cases i <;> simp [h0, h1]

/-- Points of `[a, w]` avoid `0` when `a ≠ 0`, `⟪a, v⟫ = 0` and `⟪w, v⟫ > 0`. -/
lemma segment_avoids {a w v : E2} (ha : a ≠ 0) (hav : inner ℝ a v = 0) (hwv : 0 < inner ℝ w v) :
    (0 : E2) ∉ segment ℝ a w := by
  rintro ⟨s, t, hs, ht, hst, h0⟩
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp at hst; subst hst; simp at h0; exact ha h0
  · have : inner ℝ (s • a + t • w) v = t * inner ℝ w v := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, hav]; simp
    rw [h0, inner_zero_left] at this
    nlinarith [mul_pos htpos hwv]

lemma riemannianEDist_le_edist_PU (x y : PU.{u}) : riemannianEDist 𝓘(ℝ, E2) x y ≤ edist x y := by
  by_cases h0 : (0 : E2) ∈ segment ℝ (emb x) (emb y)
  swap; · exact riemannianEDist_le_of_segment x y h0
  -- `x` and `y` lie on opposite rays: detour through `w = t • v`, `v ⟂ x`, close to the origin.
  have hx : emb x ≠ 0 := x.down.2
  set v := rot (emb x)
  have hxv : inner ℝ (emb x) v = 0 := inner_rot_self _
  have hyv : inner ℝ (emb y) v = 0 := by
    obtain ⟨s, t, -, ht, hst, h⟩ := h0
    rcases ht.eq_or_lt with rfl | htpos
    · simp at hst; subst hst; simp at h; exact absurd h hx
    · have h' := congrArg (inner ℝ · v) h
      simp only [inner_add_left, inner_smul_left, hxv, inner_zero_left] at h'
      simpa [htpos.ne'] using h'
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (rot_ne_zero hx)
  refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ ↦ ?_)
  set t : ℝ := ε / (2 * ‖v‖)
  have ht : 0 < t := by positivity
  have hwv : 0 < inner ℝ (t • v) v := by rw [inner_smul_left]; simp; positivity
  have hw0 : t • v ≠ 0 := fun h ↦ by rw [h, inner_zero_left] at hwv; exact lt_irrefl _ hwv
  let w : PU.{u} := unemb (t • v) hw0
  have hw : ‖emb w‖ = ε / 2 := by
    show ‖t • v‖ = ε / 2
    have hv' := hv.ne'
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    simp only [t]
    field_simp
  have hxy : dist (emb x) (emb y) = ‖emb x‖ + ‖emb y‖ := by
    rw [← dist_add_dist_of_mem_segment h0, dist_zero_right, dist_zero_left]
  calc riemannianEDist 𝓘(ℝ, E2) x y
      ≤ riemannianEDist 𝓘(ℝ, E2) x w + riemannianEDist 𝓘(ℝ, E2) w y := riemannianEDist_triangle
    _ ≤ edist x w + edist w y := by
        gcongr
        · exact riemannianEDist_le_of_segment x w (segment_avoids hx hxv hwv)
        · rw [riemannianEDist_comm, edist_comm]
          exact riemannianEDist_le_of_segment y w (segment_avoids y.down.2 hyv hwv)
    _ ≤ edist x y + ε := by
        have h1 : dist x w ≤ ‖emb x‖ + ‖emb w‖ := dist_le_norm_add_norm (emb x) (emb w)
        have h2 : dist w y ≤ ‖emb w‖ + ‖emb y‖ := dist_le_norm_add_norm (emb w) (emb y)
        have h3 : dist x y = ‖emb x‖ + ‖emb y‖ := hxy
        rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
          ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_le_ofReal (by linarith : dist x w + dist w y ≤ dist x y + ε)).trans
          (ENNReal.ofReal_add dist_nonneg ε.2).le

instance : IsRiemannianManifold 𝓘(ℝ, E2) PU.{u} :=
  ⟨fun x y ↦ le_antisymm (edist_le_riemannianEDist_PU x y) (riemannianEDist_le_edist_PU x y)⟩

/-! ### Transfer to coordinates: everything on `PU` is calculus on `ℝ² ∖ {0}` -/

section Transfer
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma comp_cinv_emb (f : PU.{u} → G) : (f ∘ cinv) ∘ emb = f := by funext y; simp

lemma writtenInExtChartAt_PU (f : PU.{u} → G) (x : PU.{u}) :
    writtenInExtChartAt 𝓘(ℝ, E2) 𝓘(ℝ, G) x f = f ∘ cinv := by
  funext z; simp [writtenInExtChartAt, cinv, chartAt_self_eq]

lemma mdifferentiableAt_PU_iff {f : PU.{u} → G} {x : PU.{u}} :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, G) f x ↔ DifferentiableAt ℝ (f ∘ cinv) (emb x) := by
  rw [mdifferentiableAt_iff, writtenInExtChartAt_PU]
  simp only [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ]
  rw [show (extChartAt 𝓘(ℝ, E2) x) x = emb x from extend_PU_apply x x]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rw [← comp_cinv_emb f]
  exact h.continuousAt.comp isOpenEmbedding_emb.continuous.continuousAt

lemma mfderiv_PU (f : PU.{u} → G) (x : PU.{u}) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, G) f x = fderiv ℝ (f ∘ cinv) (emb x) := by
  by_cases h : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, G) f x
  · rw [h.mfderiv, writtenInExtChartAt_PU]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rw [show (extChartAt 𝓘(ℝ, E2) x) x = emb x from extend_PU_apply x x]
  · rw [mfderiv_zero_of_not_mdifferentiableAt h,
      fderiv_zero_of_not_differentiableAt (mt mdifferentiableAt_PU_iff.2 h)]
    rfl

end Transfer

lemma continuousLinearMapAt_PU (b b' : PU.{u}) :
    (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) b).continuousLinearMapAt ℝ b' = (1 : E2 →L[ℝ] E2) := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
      (by rw [chartAt_PU_source]; trivial), coordChange_PU]

lemma triv_PU_snd (b₀ b : PU.{u}) (v : TangentSpace 𝓘(ℝ, E2) b) :
    (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) b₀ ⟨b, v⟩).2 = v := by
  have hb : b ∈ (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) b₀).baseSet := by
    simp
  have h : (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) b₀).continuousLinearMapAt ℝ b v = v := by
    rw [continuousLinearMapAt_PU]; rfl
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (e := trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) b₀) (hb := hb)] at h
  exact h

/-- A vector field on `PU`, read as an `ℝ²`-valued map. -/
def vf (σ : Π x : PU.{u}, TangentSpace 𝓘(ℝ, E2) x) : PU.{u} → E2 := fun x ↦ σ x

lemma mdiffAt_section_PU {σ : Π x : PU.{u}, TangentSpace 𝓘(ℝ, E2) x} {x : PU.{u}} :
    MDifferentiableAt 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))
      (fun y ↦ TotalSpace.mk' E2 y (σ y)) x ↔ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (vf σ) x := by
  rw [mdifferentiableAt_section]
  simp only [triv_PU_snd]
  rfl

/-! ### R3: the flat connection -/

/-- Coordinate form of a vector field. -/
noncomputable def cf (σ : Π x : PU.{u}, TangentSpace 𝓘(ℝ, E2) x) : E2 → E2 := vf σ ∘ cinv

lemma mdiffAt_section_iff_cf {σ : Π x : PU.{u}, TangentSpace 𝓘(ℝ, E2) x} {x : PU.{u}} :
    MDifferentiableAt 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))
      (fun y ↦ TotalSpace.mk' E2 y (σ y)) x ↔ DifferentiableAt ℝ (cf σ) (emb x) :=
  mdiffAt_section_PU.trans mdifferentiableAt_PU_iff

/-- The flat connection: the derivative of the coordinate vector. -/
noncomputable def flatFun (σ : Π x : PU.{u}, TangentSpace 𝓘(ℝ, E2) x) (x : PU.{u}) :
    TangentSpace 𝓘(ℝ, E2) x →L[ℝ] TangentSpace 𝓘(ℝ, E2) x :=
  fderiv ℝ (cf σ) (emb x)

lemma isCovariantDerivativeOn_flat :
    IsCovariantDerivativeOn (I := 𝓘(ℝ, E2)) E2 flatFun.{u} univ where
  add {σ σ' x} hσ hσ' _ := by
    rw [mdiffAt_section_iff_cf] at hσ hσ'
    have key : fderiv ℝ (fun z ↦ cf σ z + cf σ' z) (emb x) =
        fderiv ℝ (cf σ) (emb x) + fderiv ℝ (cf σ') (emb x) := fderiv_add hσ hσ'
    exact key
  leibniz {σ g x} hσ hg _ := by
    rw [mdiffAt_section_iff_cf] at hσ
    have hg' : DifferentiableAt ℝ (g ∘ cinv) (emb x) := mdifferentiableAt_PU_iff.1 hg
    have key : fderiv ℝ ((g ∘ cinv) • cf σ) (emb x) =
        g x • fderiv ℝ (cf σ) (emb x) + (fderiv ℝ (g ∘ cinv) (emb x)).smulRight (cf σ (emb x)) := by
      rw [fderiv_smul hg' hσ]; simp
    have hσx : cf σ (emb x) = vf σ x := congrArg (vf σ) (cinv_emb x)
    rw [hσx, ← mfderiv_PU g x] at key
    exact key

/-- The flat connection on the tangent bundle of `PU`. -/
noncomputable def flatCov : CovariantDerivative 𝓘(ℝ, E2) E2 (TangentSpace 𝓘(ℝ, E2) : PU.{u} → Type) :=
  ⟨flatFun, isCovariantDerivativeOn_flat⟩


/-! ### The Lie bracket in coordinates -/

lemma mfderiv_cinv {z : E2} (hz : z ≠ 0) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) cinv.{u} z = ContinuousLinearMap.id ℝ E2 := by
  have hw : writtenInExtChartAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) z cinv.{u} = emb ∘ cinv := by
    funext w
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_apply, id_eq]
    exact extend_PU_apply _ _
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) cinv.{u} z := by
    rw [mdifferentiableAt_iff, hw]
    refine ⟨?_, ?_⟩
    · exact OpenPartialHomeomorph.continuousAt_symm _ (by simp [range_emb, hz])
    · simp only [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ,
        extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      exact differentiableAt_id.congr_of_eventuallyEq (emb_comp_cinv_eventually hz)
  rw [hd.mfderiv, hw]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq]
  rw [(emb_comp_cinv_eventually hz).fderiv_eq, fderiv_id]

lemma inverse_apply_of_eq_id (L : E2 →L[ℝ] E2) (hL : L = ContinuousLinearMap.id ℝ E2) (v : E2) :
    L.inverse v = v := by
  subst hL; simp

lemma mlieBracket_PU (X Y : Π x : PU.{u}, TangentSpace 𝓘(ℝ, E2) x) (x : PU.{u}) :
    VectorField.mlieBracket 𝓘(ℝ, E2) X Y x = VectorField.lieBracket ℝ (cf X) (cf Y) (emb x) := by
  have hpb : ∀ V : Π x : PU.{u}, TangentSpace 𝓘(ℝ, E2) x,
      (VectorField.mpullbackWithin 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x).symm V
        univ) =ᶠ[𝓝 (emb x)] cf V := by
    intro V
    filter_upwards [isOpen_compl_singleton.mem_nhds x.down.2] with w hw
    simp only [VectorField.mpullbackWithin, mfderivWithin_univ]
    have hm : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) x).symm : E2 → PU.{u}) w =
        ContinuousLinearMap.id ℝ E2 := by
      rw [extChartAt_symm_PU]; exact mfderiv_cinv hw
    refine (inverse_apply_of_eq_id _ hm _).trans ?_
    exact congrArg (vf V) (congrFun (extChartAt_symm_PU x) w)
  simp only [VectorField.mlieBracket, VectorField.mlieBracketWithin, VectorField.mpullback,
    preimage_univ, univ_inter]
  rw [extChartAt_PU, mfderiv_PU, (emb_comp_cinv_eventually (z := emb x) x.down.2).fderiv_eq, fderiv_id]
  refine (inverse_apply_of_eq_id _ rfl _).trans ?_
  rw [modelWithCornersSelf_coe, range_id]
  exact (congrFun VectorField.lieBracketWithin_univ _).trans ((hpb X).lieBracket_vectorField_eq (hpb Y))

lemma cf_emb (σ : Π x : PU.{u}, TangentSpace 𝓘(ℝ, E2) x) (x : PU.{u}) : cf σ (emb x) = vf σ x :=
  congrArg (vf σ) (cinv_emb x)

/-! ### Torsion -/

lemma flatCov_torsion : (flatCov.{u}).torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y x _ _
  refine Eq.trans ?_ (mlieBracket_PU X Y x).symm
  rw [VectorField.lieBracket_eq]
  show fderiv ℝ (cf Y) (emb x) (vf X x) - fderiv ℝ (cf X) (emb x) (vf Y x) =
    fderiv ℝ (cf Y) (emb x) (cf X (emb x)) - fderiv ℝ (cf X) (emb x) (cf Y (emb x))
  rw [cf_emb, cf_emb]

/-! ### Metric compatibility -/


lemma flatCov_metricCompatible : (flatCov.{u}).IsMetricCompatible := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  rw [mdiffAt_section_iff_cf] at hσ hτ
  have hf : (fun y ↦ inner ℝ (σ y) (τ y)) ∘ cinv.{u} = fun z ↦ inner ℝ (cf σ z) (cf τ z) := by
    funext z; rfl
  have key := fderiv_inner_apply ℝ hσ hτ (vf X x)
  rw [← hf, cf_emb, cf_emb] at key
  have hm : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun y ↦ inner ℝ (σ y) (τ y)) x (vf X x) =
      fderiv ℝ ((fun y ↦ inner ℝ (σ y) (τ y)) ∘ cinv.{u}) (emb x) (vf X x) := by
    rw [mfderiv_PU]; rfl
  refine (hm.trans key).trans ?_
  show _ = inner ℝ (fderiv ℝ (cf σ) (emb x) (vf X x)) (vf τ x) +
    inner ℝ (vf σ x) (fderiv ℝ (cf τ) (emb x) (vf X x))
  ring

/-! ### Smooth fields have smooth coordinates -/

lemma contMDiffAt_PU_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ∞ω} {f : PU.{u} → G} {x : PU.{u}} :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, G) n f x ↔ ContDiffAt ℝ n (f ∘ cinv) (emb x) := by
  rw [contMDiffAt_iff]
  have hw : (extChartAt 𝓘(ℝ, G) (f x) ∘ f ∘ (extChartAt 𝓘(ℝ, E2) x).symm) = f ∘ cinv := by
    funext z; simp [cinv, chartAt_self_eq]
  rw [hw]
  simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
  rw [show (extChartAt 𝓘(ℝ, E2) x) x = emb x from extend_PU_apply x x]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rw [← comp_cinv_emb f]
  exact h.continuousAt.comp isOpenEmbedding_emb.continuous.continuousAt

lemma contDiffOn_cf {σ : Π x : PU.{u}, TangentSpace 𝓘(ℝ, E2) x}
    (h : ContMDiff 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) ∞ (fun z ↦ TotalSpace.mk' E2 z (σ z))) :
    ContDiffOn ℝ ∞ (cf σ) {0}ᶜ := by
  intro w hw
  have ha := h (cinv w)
  rw [contMDiffAt_section] at ha
  simp only [triv_PU_snd] at ha
  have ha' : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (vf σ) (cinv w) := ha
  rw [contMDiffAt_PU_iff, emb_cinv hw] at ha'
  exact ha'.contDiffWithinAt

/-! ### Curvature vanishes -/

/-- The coordinate form of `z ↦ ∇_{V z} W`, near any point of `ℝ² ∖ {0}`. -/
lemma cf_cov_eventually (W V : Π x : PU.{u}, TangentSpace 𝓘(ℝ, E2) x) {z : E2} (hz : z ≠ 0) :
    cf (fun y ↦ flatCov W y (V y)) =ᶠ[𝓝 z] fun w ↦ fderiv ℝ (cf W) w (cf V w) := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
  show fderiv ℝ (cf W) (emb (cinv w)) (cf V w) = _
  rw [emb_cinv hw]

theorem flatCov_curvature (X Y : Π x : PU.{u}, TangentSpace 𝓘(ℝ, E2) x)
    (hX : ContMDiff 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) ∞ (fun z ↦ TotalSpace.mk' E2 z (X z)))
    (hY : ContMDiff 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) ∞ (fun z ↦ TotalSpace.mk' E2 z (Y z)))
    (a : PU.{u}) :
    flatCov (fun z ↦ flatCov Y z (Y z)) a (X a) - flatCov (fun z ↦ flatCov Y z (X z)) a (Y a) -
      flatCov Y a (VectorField.mlieBracket 𝓘(ℝ, E2) X Y a) = 0 := by
  set x := emb a with hxdef
  have hx : x ≠ 0 := a.down.2
  have hU : ({0}ᶜ : Set E2) ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx
  have cX := contDiffOn_cf hX
  have cY := contDiffOn_cf hY
  have dX : DifferentiableAt ℝ (cf X) x := (cX.contDiffAt hU).differentiableAt (by simp)
  have dY : DifferentiableAt ℝ (cf Y) x := (cY.contDiffAt hU).differentiableAt (by simp)
  have dDY : DifferentiableAt ℝ (fderiv ℝ (cf Y)) x :=
    ((cY.fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)).contDiffAt hU).differentiableAt
      (by simp)
  have hsym : ∀ v w, fderiv ℝ (fderiv ℝ (cf Y)) x v w = fderiv ℝ (fderiv ℝ (cf Y)) x w v :=
    (cY.contDiffAt hU).isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out)
  -- the three terms in coordinates
  have t1 : fderiv ℝ (cf (fun z ↦ flatCov Y z (Y z))) x (cf X x) =
      fderiv ℝ (cf Y) x (fderiv ℝ (cf Y) x (cf X x)) +
        fderiv ℝ (fderiv ℝ (cf Y)) x (cf X x) (cf Y x) := by
    rw [(cf_cov_eventually Y Y hx).fderiv_eq, fderiv_clm_apply dDY dY]; rfl
  have t2 : fderiv ℝ (cf (fun z ↦ flatCov Y z (X z))) x (cf Y x) =
      fderiv ℝ (cf Y) x (fderiv ℝ (cf X) x (cf Y x)) +
        fderiv ℝ (fderiv ℝ (cf Y)) x (cf Y x) (cf X x) := by
    rw [(cf_cov_eventually Y X hx).fderiv_eq, fderiv_clm_apply dDY dX]; rfl
  have t3 : VectorField.lieBracket ℝ (cf X) (cf Y) x =
      fderiv ℝ (cf Y) x (cf X x) - fderiv ℝ (cf X) x (cf Y x) := rfl
  have key : fderiv ℝ (cf (fun z ↦ flatCov Y z (Y z))) x (cf X x) -
      fderiv ℝ (cf (fun z ↦ flatCov Y z (X z))) x (cf Y x) -
      fderiv ℝ (cf Y) x (VectorField.lieBracket ℝ (cf X) (cf Y) x) = 0 := by
    rw [t1, t2, t3, map_sub, hsym (cf X x) (cf Y x)]
    abel
  rw [hxdef, cf_emb, cf_emb, ← mlieBracket_PU] at key
  exact key

/-! ### The flat connection is smooth -/

instance : CovariantDerivative.ContMDiffCovariantDerivative flatCov.{u} ∞ := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  rw [contMDiffOn_univ] at hσ ⊢
  have hσ' : ContMDiff 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) ∞ (fun z ↦ TotalSpace.mk' E2 z (σ z)) :=
    hσ.of_le (by simp)
  have cσ := contDiffOn_cf hσ'
  have cD : ContDiffOn ℝ ∞ (fderiv ℝ (cf σ)) {0}ᶜ :=
    cσ.fderiv_of_isOpen isOpen_compl_singleton (by simp)
  intro x
  rw [contMDiffAt_section]
  have hfun : (fun y ↦ ((trivializationAt (E2 →L[ℝ] E2)
      (fun z : PU.{u} ↦ TangentSpace 𝓘(ℝ, E2) z →L[ℝ] TangentSpace 𝓘(ℝ, E2) z) x)
        ⟨y, flatCov σ y⟩).2) = fun y ↦ fderiv ℝ (cf σ) (emb y) := by
    funext y
    rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, continuousLinearMapAt_PU, symmL_PU]
    rfl
  rw [hfun, contMDiffAt_PU_iff]
  have hx : emb x ≠ 0 := x.down.2
  refine (cD.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with w hw
  simp [emb_cinv hw]


theorem curvature_PU : OMA.S_mo_333969.SectionalCurvatureAtLeastNegOne (n := 2) (M := PU.{u}) := by
  refine ⟨flatCov, inferInstance, flatCov_metricCompatible, flatCov_torsion, ?_⟩
  intro X Y hX hY a
  dsimp only
  rw [flatCov_curvature X Y hX hY a, inner_zero_left, neg_nonpos, sub_nonneg, sq]
  exact real_inner_mul_inner_self_le _ _

/-! ### R4: straight segments on a horizontal line -/


noncomputable def pt (a b : ℝ) : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

@[simp] lemma pt_zero (a b : ℝ) : pt a b 0 = a := by simp [pt]
@[simp] lemma pt_one (a b : ℝ) : pt a b 1 = b := by simp [pt]

lemma pt_ne_zero {a b : ℝ} (hb : b ≠ 0) : pt a b ≠ 0 := by
  intro h; have := congrArg (fun z : E2 ↦ z 1) h; simp at this; exact hb this

lemma pt_add (a b t : ℝ) : pt (a + t) b = pt a b + t • pt 1 0 := by
  ext i; fin_cases i <;> simp

lemma dist_pt_same (a c h : ℝ) : dist (pt a h) (pt c h) = |a - c| := by
  rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- The horizontal line at height `h ≠ 0`, inside `PU`. -/
noncomputable def hl (h : ℝ) (hh : h ≠ 0) (s : ℝ) : PU.{u} := unemb (pt s h) (pt_ne_zero hh)

lemma dist_hl (h : ℝ) (hh : h ≠ 0) (s t : ℝ) : dist (hl.{u} h hh s) (hl h hh t) = |s - t| :=
  dist_pt_same s t h

lemma edist_hl_toReal (h : ℝ) (hh : h ≠ 0) (s t : ℝ) :
    (edist (hl.{u} h hh s) (hl h hh t)).toReal = |s - t| := by
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_hl]

lemma emb_hl (h : ℝ) (hh : h ≠ 0) (s : ℝ) : emb (hl.{u} h hh s) = pt s h := rfl

/-- The unit-speed segment from `(A, h)` in direction `d = ±1`, of length `L`. -/
noncomputable def seg (h : ℝ) (hh : h ≠ 0) (A d L : ℝ) (hd : |d| = 1) (hL : 0 < L) :
    OMA.S_mo_333969.GeodesicSegment (n := 2) (hl.{u} h hh A) (hl h hh (A + d * L)) where
  path t := hl h hh (A + d * t)
  source := by simp
  target := by
    rw [edist_hl_toReal, show A - (A + d * L) = -(d * L) by ring, abs_neg, abs_mul, hd, one_mul,
      abs_of_pos hL]
  smooth := by
    rw [contMDiffOn_PU_iff, contMDiffOn_iff_contDiffOn]
    have : emb ∘ (fun t ↦ hl.{u} h hh (A + d * t)) = fun t ↦ pt A h + (d * t) • pt 1 0 := by
      funext t; simp [emb_hl, pt_add]
    rw [this]
    exact (contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const)).contDiffOn
  isometry := by
    apply Isometry.of_dist_eq
    intro s t
    rw [dist_hl, Subtype.dist_eq, Real.dist_eq,
      show A + d * (s : ℝ) - (A + d * t) = d * (s - t) by ring, abs_mul, hd, one_mul]

lemma tr_tangent {a b : PU.{u}} (e : a = b) (v : TangentSpace 𝓘(ℝ, E2) a) :
    ((e ▸ v : TangentSpace 𝓘(ℝ, E2) b) : E2) = (v : E2) := by
  subst e; rfl

lemma seg_initialVelocity (h : ℝ) (hh : h ≠ 0) (A d L : ℝ) (hd : |d| = 1) (hL : 0 < L) :
    ((seg.{u} h hh A d L hd hL).initialVelocity : E2) = d • pt 1 0 := by
  unfold OMA.S_mo_333969.GeodesicSegment.initialVelocity
  rw [tr_tangent]
  set T := (edist (hl.{u} h hh A) (hl h hh (A + d * L))).toReal with hT
  have hTpos : 0 < T := by
    rw [hT, edist_hl_toReal, show A - (A + d * L) = -(d * L) by ring, abs_neg, abs_mul, hd, one_mul,
      abs_of_pos hL]; exact hL
  have hsm := (seg.{u} h hh A d L hd hL).smooth
  have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (seg.{u} h hh A d L hd hL).path (Icc 0 T) 0 :=
    (hsm 0 ⟨le_rfl, hTpos.le⟩).mdifferentiableWithinAt (by simp)
  have hF : HasDerivAt (fun t : ℝ ↦ pt A h + (d * t) • pt 1 0) (d • pt 1 0) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul d).smul_const (pt 1 0)).const_add (pt A h)
    simpa using this
  have hcomp : emb ∘ (seg.{u} h hh A d L hd hL).path = fun t ↦ pt A h + (d * t) • pt 1 0 := by
    funext t; simp [seg, emb_hl, pt_add]
  have e2 : fderivWithin ℝ (emb ∘ (seg.{u} h hh A d L hd hL).path) (Icc 0 T) 0 1 = d • pt 1 0 := by
    rw [hcomp]
    exact hF.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hTpos 0 ⟨le_rfl, hTpos.le⟩)
  rw [mfderivWithin_curve_PU hmd]
  exact e2


lemma angle_tangent {x : PU.{u}} (v w : TangentSpace 𝓘(ℝ, E2) x) :
    InnerProductGeometry.angle v w = InnerProductGeometry.angle (show E2 from v) (show E2 from w) := by
  unfold InnerProductGeometry.angle
  rw [inner_tangent_PU, norm_tangent_PU, norm_tangent_PU]

lemma pt_one_zero_ne : pt 1 0 ≠ 0 := by
  intro h; have := congrArg (fun z : E2 ↦ z 0) h; simp at this

theorem angle_seg (h : ℝ) (hh : h ≠ 0) (A L₁ L₂ : ℝ) (h₁ : |(1 : ℝ)| = 1) (h₂ : |(-1 : ℝ)| = 1)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    InnerProductGeometry.angle (seg.{u} h hh A 1 L₁ h₁ hL₁).initialVelocity
      (seg.{u} h hh A (-1) L₂ h₂ hL₂).initialVelocity = Real.pi := by
  rw [angle_tangent, seg_initialVelocity, seg_initialVelocity, one_smul, neg_smul, one_smul]
  exact InnerProductGeometry.angle_self_neg_of_nonzero pt_one_zero_ne

end OMA.P_mo_333969


/-!
# A set in `ℂ ∖ {0}` containing a circle about `0` is not simply connected

The loop `t ↦ ρ·exp(2πit)` would be null-homotopic. Lifting through the covering map
`exp : ℂ → ℂ ∖ {0}` then makes its lift `t ↦ log ρ + 2πit` end at its start, but it ends at
`log ρ + 2πi`.
-/

namespace OMA.P_mo_333969

/-- The circle loop of radius `ρ`. -/
noncomputable def circ (ρ : ℝ) (t : ℝ) : ℂ := (ρ : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)

lemma circ_zero (ρ : ℝ) : circ ρ 0 = ρ := by simp [circ]

lemma circ_one (ρ : ℝ) : circ ρ 1 = ρ := by
  simp only [circ, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I]

lemma continuous_circ (ρ : ℝ) : Continuous (circ ρ) := by unfold circ; fun_prop

theorem not_simplyConnected_of_circle {U : Set ℂ} (h0 : ∀ z ∈ U, z ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ t : ℝ, circ ρ t ∈ U) : ¬ SimplyConnectedSpace U := by
  intro hSC
  have cov := Complex.isCoveringMap_exp
  set p : ℂ → {z : ℂ // z ≠ 0} := fun z ↦ ⟨_, z.exp_ne_zero⟩ with hp
  -- the loop in `U`, based at `ρ`
  let x : U := ⟨(ρ : ℂ), by simpa [circ_zero] using hc 0⟩
  let γU : Path x x :=
    { toFun := fun t ↦ ⟨circ ρ t, hc t⟩
      continuous_toFun := Continuous.subtype_mk ((continuous_circ ρ).comp continuous_subtype_val) _
      source' := by ext; simp [x, circ_zero]
      target' := by ext; simp [x, circ_one] }
  -- the inclusion `U → ℂ ∖ {0}`
  let ι : C(U, {z : ℂ // z ≠ 0}) := ⟨fun u ↦ ⟨u.1, h0 u.1 u.2⟩, by fun_prop⟩
  have hhom := ContinuousMap.HomotopicRel.comp_continuousMap
    (SimplyConnectedSpace.paths_homotopic γU (Path.refl x)) ι
  -- the base point lifts to `log ρ`
  set e : ℂ := (Real.log ρ : ℂ) with he
  have hpe : p e = ι x := by
    apply Subtype.ext
    simp only [hp, he, ι, x, ContinuousMap.coe_mk]
    rw [← Complex.ofReal_exp, Real.exp_log hρ]
  have h₀ : (ι.comp γU.toContinuousMap) 0 = p e := by
    rw [hpe]; exact congrArg ι γU.source
  have h₁ : (ι.comp (Path.refl x).toContinuousMap) 0 = p e := by
    rw [hpe]; simp
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hhom e h₀ h₁
  -- the lift of the circle loop is `t ↦ log ρ + 2πit`
  let Γ : C(unitInterval, ℂ) :=
    ⟨fun t ↦ e + 2 * Real.pi * (t : ℝ) * Complex.I, by fun_prop⟩
  have hΓ : Γ = cov.liftPath (ι.comp γU.toContinuousMap) e h₀ := by
    rw [cov.eq_liftPath_iff']
    refine ⟨?_, by simp [Γ]⟩
    funext t
    apply Subtype.ext
    simp only [Function.comp_apply, hp, Γ, ContinuousMap.coe_mk, ContinuousMap.comp_apply,
      Path.coe_toContinuousMap, ι, γU, Path.coe_mk_mk, circ, he]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
  -- the lift of the constant loop is constant
  have hc' : cov.liftPath (ι.comp (Path.refl x).toContinuousMap) e h₁ = .const unitInterval e := by
    rw [eq_comm, cov.eq_liftPath_iff']
    refine ⟨?_, rfl⟩
    funext t
    simpa using hpe
  rw [← hΓ, hc'] at key
  have h2 : (2 * Real.pi : ℂ) * Complex.I = 0 := by
    simp only [Γ, ContinuousMap.coe_mk, Set.Icc.coe_one, Complex.ofReal_one, mul_one,
      ContinuousMap.const_apply] at key
    linear_combination key
  simp [Real.pi_ne_zero, Complex.I_ne_zero] at h2

/-! ### R5: the two balls -/


/-- `PU → ℂ`, an isometric open embedding. -/
noncomputable def Φ (z : PU.{u}) : ℂ := Complex.orthonormalBasisOneI.repr.symm (emb z)

lemma isEmbedding_Φ : IsEmbedding Φ.{u} :=
  Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.isEmbedding.comp
    isOpenEmbedding_emb.isEmbedding

lemma dist_Φ (z w : PU.{u}) : dist (Φ z) (Φ w) = dist z w := by
  simp only [Φ, LinearIsometryEquiv.dist_map]; rfl

lemma Φ_ne_zero (z : PU.{u}) : Φ z ≠ 0 := by
  simp only [Φ, ne_eq, LinearIsometryEquiv.map_eq_zero_iff]; exact z.down.2

lemma exists_Φ_eq {w : ℂ} (hw : w ≠ 0) : ∃ z : PU.{u}, Φ z = w := by
  refine ⟨unemb (Complex.orthonormalBasisOneI.repr w) ?_, ?_⟩
  · simpa using hw
  · simp [Φ]

lemma sc_iff_image (S : Set PU.{u}) : SimplyConnectedSpace S ↔ SimplyConnectedSpace (Φ '' S) :=
  (isEmbedding_Φ.homeomorphImage S).toHomotopyEquiv.simplyConnectedSpace_iff

lemma mem_eball_iff {z c : PU.{u}} {r : ℝ} :
    z ∈ Metric.eball c (ENNReal.ofReal r) ↔ dist z c < r := by
  rw [Metric.mem_eball, edist_dist]
  exact ⟨fun h ↦ (ENNReal.ofReal_lt_ofReal_iff'.1 h).1,
    fun h ↦ ENNReal.ofReal_lt_ofReal_iff'.2 ⟨h, lt_of_le_of_lt dist_nonneg h⟩⟩

lemma sc_ball_far {c : PU.{u}} {r : ℝ} (hr : 0 < r) (hc : r ≤ ‖Φ c‖) :
    SimplyConnectedSpace (Metric.eball c (ENNReal.ofReal r)) := by
  rw [sc_iff_image]
  have himg : Φ '' Metric.eball c (ENNReal.ofReal r) = Metric.ball (Φ c) r := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; rw [Metric.mem_ball, dist_Φ]; exact mem_eball_iff.1 hz
    · intro hw
      rw [Metric.mem_ball] at hw
      have hw0 : w ≠ 0 := by
        intro h0; subst h0; rw [dist_zero_left] at hw; linarith
      obtain ⟨z, rfl⟩ := exists_Φ_eq.{u} hw0
      exact ⟨z, mem_eball_iff.2 (by rwa [dist_Φ] at hw), rfl⟩
  rw [himg]
  have := (convex_ball (Φ c) r).contractibleSpace ⟨Φ c, Metric.mem_ball_self hr⟩
  infer_instance

lemma norm_circ {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : ‖circ ρ t‖ = ρ := by
  rw [circ, norm_mul, Complex.norm_exp]
  simp [abs_of_pos hρ]

lemma not_sc_ball_near {c : PU.{u}} {r ρ : ℝ} (hρ : 0 < ρ) (hcr : ρ + ‖Φ c‖ < r) :
    ¬ SimplyConnectedSpace (Metric.eball c (ENNReal.ofReal r)) := by
  rw [sc_iff_image]
  refine not_simplyConnected_of_circle (ρ := ρ) ?_ hρ ?_
  · rintro w ⟨z, _, rfl⟩; exact Φ_ne_zero z
  · intro t
    have h0 : circ ρ t ≠ 0 := by
      intro h; have := norm_circ hρ t; rw [h, norm_zero] at this; linarith
    obtain ⟨z, hz⟩ := exists_Φ_eq.{u} h0
    refine ⟨z, mem_eball_iff.2 ?_, hz⟩
    rw [← dist_Φ, hz]
    calc dist (circ ρ t) (Φ c) ≤ ‖circ ρ t‖ + ‖Φ c‖ := dist_le_norm_add_norm _ _
      _ = ρ + ‖Φ c‖ := by rw [norm_circ hρ]
      _ < r := hcr

theorem no_homeo {p q : PU.{u}} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hp : r ≤ ‖Φ p‖)
    (hq : ρ + ‖Φ q‖ < r) :
    ¬ Nonempty (Metric.eball q (ENNReal.ofReal r) ≃ₜ Metric.eball p (ENNReal.ofReal r)) := by
  rintro ⟨e⟩
  have := sc_ball_far hr hp
  exact not_sc_ball_near hρ hq e.toHomotopyEquiv.simplyConnectedSpace

lemma Φ_hl (h : ℝ) (hh : h ≠ 0) (s : ℝ) : Φ (hl.{u} h hh s) = s + h * Complex.I := by
  simp [Φ, emb_hl, pt]

/-! ### Assembly -/


instance : SecondCountableTopology PU.{u} := isOpenEmbedding_emb.isInducing.secondCountableTopology

instance : IsManifold 𝓘(ℝ, E2) ∞ PU.{u} := isOpenEmbedding_emb.isManifold_singleton

lemma edist_hl (h : ℝ) (hh : h ≠ 0) (s t : ℝ) :
    edist (hl.{u} h hh s) (hl h hh t) = ENNReal.ofReal |s - t| := by
  rw [edist_dist, dist_hl]

theorem disproof_main : ¬ (type_of% @OMA.S_mo_333969.main.{u}) := by
  intro H
  obtain ⟨r, hr, hM⟩ := H 2 1 (1 / 4) one_pos (by norm_num)
  set h : ℝ := r / 2 with hhdef
  have hpos : 0 < h := by positivity
  have hh : h ≠ 0 := hpos.ne'
  set A : ℝ := r + 2 with hA
  have h1 : |(1 : ℝ)| = 1 := by simp
  have h2 : |(-1 : ℝ)| = 1 := by simp
  have hL2 : (0 : ℝ) < A + 1 := by positivity
  have key := hM PU.{u} curvature_PU (hl.{u} h hh A) _ _
    (seg.{u} h hh A 1 2 h1 two_pos) (seg.{u} h hh A (-1) (A + 1) h2 hL2)
    (by
      rw [edist_hl, show A - (A + 1 * 2) = -2 by ring]
      exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by norm_num, by norm_num⟩)
    (by
      rw [edist_hl, show A - (A + -1 * (A + 1)) = A + 1 by ring, abs_of_pos hL2]
      exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, hL2⟩)
    (by rw [angle_seg]; linarith [Real.pi_gt_three])
    (hl.{u} h hh 0)
    (by
      refine Or.inr ⟨A, ⟨by positivity, ?_⟩, ?_⟩
      · rw [edist_hl_toReal, show A - (A + -1 * (A + 1)) = A + 1 by ring, abs_of_pos hL2]
        linarith
      · show hl.{u} h hh (A + -1 * A) = hl h hh 0
        congr 1; ring)
  refine no_homeo (r := r) (ρ := r / 4) hr (by positivity) ?_ ?_ key
  · rw [Φ_hl]
    have hre := Complex.abs_re_le_norm ((A : ℂ) + h * Complex.I)
    simp at hre
    rw [abs_of_pos (by positivity)] at hre
    linarith
  · rw [Φ_hl]
    simp [abs_of_pos hpos]
    linarith

end OMA.P_mo_333969

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333969.main) := OMA.P_mo_333969.disproof_main
