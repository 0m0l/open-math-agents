import OMAStatements.S_mse_89895

/-!
# Generic simplicial panels for a Hilbert-space epigraph

Problem: https://math.stackexchange.com/questions/89895/panel-structure-on-epi-f
Credit: @Cameron-Lyons

The main step is simultaneous over all supporting hyperplanes. Given a
direction d, a ball and an accuracy, pick a unit vector e orthogonal to d
and to the finitely many coordinates controlling the old perturbation on
a slightly larger ball. Add a uniformly small term proportional to
⟪e,x⟫ ⟪d,x⟫², clipped outside that ball. At contact with a plane of slope p,
comparison with x ± t e forces ⟪d,x⟫² to agree approximately with an
affine function of ⟪e,x⟫ and ⟪p,e⟫. This survives a uniform error much
smaller than t². Baire category and polarization give affine density.

The other ingredient is control of the closed hull. Nearly touching
sequences are precompact by projection onto finitely many coordinates.
This permits a separating functional on the contacts to tilt the original
supporting plane, ruling out additional points in the closed face.
-/

noncomputable section
namespace HilbertPanels

open Filter Topology Set OMA.S_mse_89895
open scoped RealInnerProductSpace BoundedContinuousFunction Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ## The uniform parameter space and fresh directions -/

section

lemma pcont (u : Perturbation H) : Continuous (potential u) :=
  (continuous_norm.pow 2).add u.val.continuous

lemma value_dist (u v : Perturbation H) (x : H) :
    |u.val x - v.val x| ≤ dist u v := by
  rw [← Real.dist_eq]
  exact BoundedContinuousFunction.dist_coe_le_dist x

lemma value_bound (u : Perturbation H) (x : H) : |u.val x| ≤ ‖u.val‖ := by
  rw [← Real.norm_eq_abs]
  exact u.val.norm_coe_le_norm x

lemma inner_up (v x : H) : ⟪v, x⟫ ≤ ‖v‖ * ‖x‖ :=
  (le_abs_self _).trans (abs_real_inner_le_norm _ _)

lemma perturbation_closed :
    IsClosed {u : H →ᵇ ℝ | OnBalls u} := by
  apply isClosed_of_closure_subset
  intro u hu R hR ε hε
  obtain ⟨v, hv, hd⟩ := Metric.mem_closure_iff.mp hu (ε/3) (by positivity)
  obtain ⟨s, hs⟩ := hv R hR (ε/3) (by positivity)
  have h (x : H) : |u x - v x| < ε/3 := by
    rw [← Real.dist_eq]
    exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt hd
  refine ⟨s, fun x y hx hy eq => ?_⟩
  have hm := abs_lt.mp (hs x y hx hy eq)
  have h1 := abs_lt.mp (h x)
  have h2 := abs_lt.mp (h y)
  rw [abs_lt]
  constructor <;> linarith

lemma perturbation_complete : CompleteSpace (Perturbation H) :=
  @IsClosed.completeSpace_coe _ _ _ _ perturbation_closed

/-- A uniformly small continuous change depending on finitely many linear
coordinates remains in the parameter space. -/
lemma add_cylinder (u : Perturbation H) (w : H → ℝ) (hw : Continuous w)
    (s : Finset H) (hs : ∀ x y : H, (∀ v ∈ s, ⟪v, x⟫ = ⟪v, y⟫) → w x = w y)
    {δ : ℝ} (hδ : 0 ≤ δ) (hb : ∀ x, |w x| ≤ δ) :
    ∃ v : Perturbation H, dist v u ≤ δ ∧ ∀ x, v.val x = u.val x + w x := by
  let z : H →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨w, hw⟩ (2*δ)
    (by
      intro x y
      change dist (w x) (w y) ≤ _
      rw [Real.dist_eq, abs_le]
      have hx := abs_le.mp (hb x)
      have hy := abs_le.mp (hb y)
      constructor <;> linarith)
  have hz : OnBalls (u.val + z) := by
    intro R hR ε hε
    obtain ⟨t, ht⟩ := u.property R hR ε hε
    refine ⟨s ∪ t, fun x y hx hy eq => ?_⟩
    change |u.val x + w x - (u.val y + w y)| < ε
    rw [hs x y (fun v hv => eq v (Finset.mem_union_left _ hv)), add_sub_add_right_eq_sub]
    exact ht x y hx hy (fun v hv => eq v (Finset.mem_union_right _ hv))
  refine ⟨⟨u.val + z, hz⟩, ?_, fun _ => rfl⟩
  change dist (u.val + z) u.val ≤ δ
  apply (BoundedContinuousFunction.dist_le hδ).mpr
  intro x
  change dist (u.val x + w x) (u.val x) ≤ δ
  simpa only [Real.dist_eq, add_sub_cancel_left] using hb x

lemma fresh (hinf : ¬ FiniteDimensional ℝ H) (s : Finset H) :
    ∃ e : H, ‖e‖ = 1 ∧ ∀ d ∈ s, ⟪d, e⟫ = 0 := by
  let V := Submodule.span ℝ (s : Set H)
  have hV : V ≠ ⊤ := by
    intro ht
    have h : FiniteDimensional ℝ V := by unfold V; infer_instance
    rw [ht] at h
    exact hinf (Module.Finite.of_surjective
      (Submodule.topEquiv (R := ℝ) (M := H)).toLinearMap Submodule.topEquiv.surjective)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show Vᗮ ≠ ⊥ from fun h => hV (Submodule.orthogonal_eq_bot_iff.mp h))
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr hv0
  · intro d hd
    rw [real_inner_smul_right, (V.mem_orthogonal v).mp hv d (Submodule.subset_span hd), mul_zero]

end

/-! ## Support along every vertical line -/

section

lemma epi_mem {F : H → ℝ} {x : H} {t : ℝ} (h : F x ≤ t) :
    (x, t) ∈ epiHull F :=
  subset_closedConvexHull (s := {z : H × ℝ | F z.1 ≤ z.2}) h

lemma on_hull {F : H → ℝ} {p : H} {b : ℝ} (h : minorant F p b) :
    ∀ z ∈ epiHull F, ⟪p, z.1⟫ + b ≤ z.2 := by
  have sub : {z : H × ℝ | F z.1 ≤ z.2} ⊆ {z | ⟪p, z.1⟫ + b ≤ z.2} :=
    fun z hz => (h z.1).trans hz
  have hc : Convex ℝ {z : H × ℝ | ⟪p, z.1⟫ + b ≤ z.2} := by
    rintro ⟨x,r⟩ hx ⟨y,s⟩ hy a d ha hd had
    change ⟪p, x⟫ + b ≤ r at hx
    change ⟪p, y⟫ + b ≤ s at hy
    change ⟪p, a • x + d • y⟫ + b ≤ a * r + d * s
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hd,
      congrArg (fun r => r * b) had]
  have cl : IsClosed {z : H × ℝ | ⟪p, z.1⟫ + b ≤ z.2} :=
    isClosed_le (by fun_prop) continuous_snd
  exact fun _ hz => closedConvexHull_min sub hc cl hz

lemma bottom_mem (u : Perturbation H) (x : H) :
    ∃ r : ℝ, (x, r) ∈ epiHull (potential u) ∧
      (x, r) ∉ interior (epiHull (potential u)) ∧
      ∀ t, (x, t) ∈ epiHull (potential u) → r ≤ t := by
  let A := epiHull (potential u)
  let S := {t | (x,t) ∈ A}
  have hc : IsClosed A := isClosed_closedConvexHull
  have hS : IsClosed S := hc.preimage (Continuous.prodMk_right x)
  have hb : minorant (potential u) 0 (-‖u.val‖) := by
    intro y
    simp only [inner_zero_left, zero_add, potential]
    linarith [(abs_le.mp (value_bound u y)).1, sq_nonneg ‖y‖]
  have hB : BddBelow S := by
    refine ⟨-‖u.val‖, fun t ht => ?_⟩
    simpa using on_hull hb (x,t) ht
  have hn : S.Nonempty := ⟨potential u x, epi_mem le_rfl⟩
  refine ⟨sInf S, hS.csInf_mem hn hB, ?_, fun _ ht => csInf_le hB ht⟩
  intro hi
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    ((Continuous.prodMk_right (Y := ℝ) x).continuousAt
      (mem_interior_iff_mem_nhds.mp hi) : S ∈ 𝓝 (sInf S))
  have h : sInf S - ε/2 ∈ S := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    linarith)
  linarith [csInf_le hB h]

/-- A lower boundary point has a supporting plane whose last coefficient
is nonzero, since the original function is finite everywhere. -/
lemma supporting [CompleteSpace H] {F : H → ℝ} (hc : Continuous F)
    (x : H) (r : ℝ) (h : (x,r) ∉ interior (epiHull F)) :
    ∃ p : H, ∃ b : ℝ, minorant F p b ∧ ⟪p,x⟫ + b = r := by
  have hne : (interior (epiHull F)).Nonempty := by
    let A : Set (H × ℝ) := {z | F z.1 < z.2}
    have hopen : IsOpen A := isOpen_lt (hc.comp continuous_fst) continuous_snd
    have hsub : A ⊆ epiHull F := fun z hz => epi_mem (le_of_lt hz)
    exact ⟨(x,F x+1), interior_maximal hsub hopen (by
      change F x < F x + 1
      linarith)⟩
  obtain ⟨L,hL,hs⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (show Convex ℝ (epiHull F) from convex_closedConvexHull) h hne
  let l : H →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ H ℝ)
  let a := L (0,1)
  have eq (y : H) (t : ℝ) : L (y,t) = l y + t*a := by
    change _ = L (y,0) + t * L (0,1)
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  have hneg : a < 0 := by
    have ht := hs (x, max (F x) r + 1) (epi_mem (by linarith [le_max_left (F x) r]))
    rw [eq,eq] at ht
    have hle : a ≤ 0 := by
      by_contra! ha
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right (F x) r) ha.le]
    refine lt_of_le_of_ne hle ?_
    intro ha
    have hm (y : H) : l y ≤ l x := by
      have hv := hs (y,F y) (epi_mem le_rfl)
      simpa [eq,ha] using hv
    apply hL
    apply ContinuousLinearMap.ext
    rintro ⟨y,t⟩
    have h1 := hm (x+y)
    have h2 := hm (x-y)
    rw [map_add] at h1
    rw [map_sub] at h2
    change L (y,t) = 0
    rw [eq,ha]
    linarith
  let p := (-a)⁻¹ • (InnerProductSpace.toDual ℝ H).symm l
  refine ⟨p, r - ⟪p,x⟫, ?_, by ring⟩
  intro y
  have hv := hs (y,F y) (epi_mem le_rfl)
  rw [eq,eq] at hv
  have hpos : 0 < -a := neg_pos.mpr hneg
  have he (z : H) : (-a) * ⟪p,z⟫ = l z := by
    dsimp only [p]
    rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, mul_inv_cancel_left₀ hpos.ne']
  apply le_of_mul_le_mul_left _ hpos
  linarith only [he y,he x,hv]

lemma coverage [CompleteSpace H] (u : Perturbation H) (z : H × ℝ)
    (hz : z ∈ epiHull (potential u)) :
    ∃ (p : H) (b : ℝ), minorant (potential u) p b ∧
      z.1 ∈ panel (potential u) p b ∧ ⟪p, z.1⟫ + b ≤ z.2 := by
  obtain ⟨r,hr,hi,hmin⟩ := bottom_mem u z.1
  obtain ⟨p,b,hb,he⟩ := supporting (pcont u) z.1 r hi
  refine ⟨p,b,hb,?_,he.le.trans (hmin z.2 hz)⟩
  change (z.1, ⟪p, z.1⟫ + b) ∈ epiHull (potential u)
  rwa [he]

end

/-! ## Compactness of contact sets and near-minimizing sequences -/

section

def gap (u : Perturbation H) (p : H) (b : ℝ) (x : H) : ℝ :=
  potential u x - (⟪p,x⟫ + b)

lemma gap_cont (u : Perturbation H) (p : H) (b : ℝ) :
    Continuous (gap u p b) :=
  (pcont u).sub (by fun_prop)

lemma gap_coercive (u : Perturbation H) (p : H) (b : ℝ) (x : H) :
    ‖x‖ ^ 2 ≤ 2 * gap u p b x + (2 * ‖u.val‖ + ‖p‖ ^ 2 + 2*b) := by
  unfold gap potential
  nlinarith only [sq_nonneg (‖x‖ - ‖p‖), inner_up p x, (abs_le.mp (value_bound u x)).1]

/-- Finite-dimensional projections preserve the linear tilt and barely
change the perturbation. Thus every nearly minimizing point is close to
a fixed compact ball in a finite-dimensional subspace. -/
lemma gap_cover (u : Perturbation H) {p : H} {b : ℝ} (hm : minorant (potential u) p b)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ T : Set H, T.Finite ∧
      ∀ x, gap u p b x ≤ δ → ∃ y ∈ T, dist x y < ε := by
  let δ := ε^2 / 8
  have hδ : 0 < δ := by unfold δ; positivity
  let C := 2*δ + (2 * ‖u.val‖ + ‖p‖ ^ 2 + 2*b)
  let R := |C| + 1
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨s,hs⟩ := u.property R hR δ hδ
  let V := Submodule.span ℝ (↑(insert p s : Finset H) : Set H)
  have : FiniteDimensional ℝ V := by unfold V; infer_instance
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  let B : Set H := (fun y : V => (y : H)) '' Metric.closedBall (0 : V) R
  have hB : IsCompact B := (isCompact_closedBall _ _).image continuous_subtype_val
  obtain ⟨T,hT,hcov⟩ := Metric.totallyBounded_iff.mp hB.totallyBounded (ε/2) (by positivity)
  refine ⟨δ,hδ,T,hT,?_⟩
  intro x hx
  have hxn : ‖x‖ ≤ R := by
    have hsq : ‖x‖ ^ 2 ≤ C := by
      dsimp only [C]
      linarith only [gap_coercive u p b x,hx]
    unfold R
    nlinarith only [hsq, le_abs_self C, sq_nonneg (‖x‖-1), sq_nonneg ‖x‖]
  obtain ⟨y,hy,z,hz,rfl⟩ := V.exists_add_mem_mem_orthogonal x
  have ho := (V.mem_orthogonal z).mp hz
  have hsq : ‖y+z‖^2 = ‖y‖^2 + ‖z‖^2 := by
    rw [norm_add_sq_real, ho y hy]
    ring
  have hyn : ‖y‖ ≤ R := by nlinarith [norm_nonneg (y+z),sq_nonneg ‖z‖]
  have hdiff := hs (y+z) y hxn hyn (by
    intro d hd
    have hdV : d ∈ V := Submodule.subset_span (Finset.mem_insert_of_mem hd)
    rw [inner_add_right,ho d hdV,add_zero])
  have hp : p ∈ V := Submodule.subset_span (Finset.mem_insert_self _ _)
  have hnear : dist (y+z) y < ε/2 := by
    rw [dist_eq_norm, add_sub_cancel_left]
    have hmy := hm y
    unfold gap potential at hx
    unfold potential at hmy
    rw [inner_add_right, ho p hp] at hx
    have hsmall : ‖z‖ ^ 2 < δ + δ := by
      linarith only [hsq, hx, hmy, (abs_lt.mp hdiff).1]
    dsimp only [δ] at hsmall
    nlinarith [norm_nonneg z]
  have hmem : y ∈ B := by
    refine ⟨⟨y,hy⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hyn
  obtain ⟨t,ht,hyt⟩ := Set.mem_iUnion₂.mp (hcov hmem)
  rw [Metric.mem_ball] at hyt
  exact ⟨t,ht,by linarith [dist_triangle (y+z) y t]⟩

variable [CompleteSpace H]

lemma contacts_compact (u : Perturbation H) {p : H} {b : ℝ} (hm : minorant (potential u) p b) :
    IsCompact (contacts (potential u) p b) := by
  have hc : IsClosed (contacts (potential u) p b) := isClosed_eq (pcont u) (by fun_prop)
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨Metric.totallyBounded_iff.mpr ?_,hc.isComplete⟩
  intro ε hε
  obtain ⟨δ,hδ,T,hT,ht⟩ := gap_cover u hm ε hε
  refine ⟨T,hT,fun x hx => Set.mem_iUnion₂.mpr ?_⟩
  have hg : gap u p b x ≤ δ := by
    change potential u x = ⟪p,x⟫ + b at hx
    rw [gap, hx, sub_self]
    exact hδ.le
  obtain ⟨t,htT,hxt⟩ := ht x hg
  exact ⟨t,htT,hxt⟩

lemma gap_subseq (u : Perturbation H) {p : H} {b : ℝ} (hm : minorant (potential u) p b)
    (x : ℕ → H) (hx : Tendsto (fun n => gap u p b (x n)) atTop (𝓝 0)) :
    ∃ y ∈ contacts (potential u) p b, ∃ φ : ℕ → ℕ, Tendsto (x ∘ φ) atTop (𝓝 y) := by
  have ht : TotallyBounded (range x) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨δ,hδ,T,hT,hc⟩ := gap_cover u hm ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hx.eventually (ge_mem_nhds hδ))
    refine ⟨T ∪ x '' Iio N,hT.union ((finite_Iio _).image _),?_⟩
    rintro _ ⟨n,rfl⟩
    apply Set.mem_iUnion₂.mpr
    rcases lt_or_ge n N with h|h
    · exact ⟨x n, Or.inr ⟨n,h,rfl⟩, Metric.mem_ball_self hε⟩
    · obtain ⟨y,hy,hy'⟩ := hc (x n) (hN n h)
      exact ⟨y,Or.inl hy,hy'⟩
  have hcl : IsCompact (closure (range x)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨ht.closure,isClosed_closure.isComplete⟩
  obtain ⟨y,_,φ,hφ,hy⟩ := hcl.tendsto_subseq (x := x) (fun n => subset_closure (mem_range_self n))
  refine ⟨y, ?_, φ,hy⟩
  have h0 : gap u p b y = 0 := tendsto_nhds_unique
    ((gap_cont u p b).continuousAt.tendsto.comp hy) (hx.comp hφ.tendsto_atTop)
  exact sub_eq_zero.mp h0

lemma gap_threshold (u : Perturbation H) {p : H} {b : ℝ} (hm : minorant (potential u) p b)
    (q : H) (a : ℝ) (hs : ∀ y ∈ contacts (potential u) p b, ⟪q,y⟫ < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, gap u p b x ≤ δ → ⟪q,x⟫ ≤ a := by
  by_contra! bad
  choose x hgap high using fun n : ℕ => bad (1/((n:ℝ)+1)) (by positivity)
  have hx : Tendsto (fun n => gap u p b (x n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => sub_nonneg.mpr (hm (x n))) hgap
  obtain ⟨y,hy,φ,hφ⟩ := gap_subseq u hm x hx
  exact (hs y hy).not_ge (ge_of_tendsto (tendsto_const_nhds.inner hφ)
    (Eventually.of_forall (fun n => (high (φ n)).le)))

end

/-! ## Generation of the entire supporting face -/

section

lemma hull_contacts_sub (F : H → ℝ) (p : H) (b : ℝ) :
    closedConvexHull ℝ (contacts F p b) ⊆ panel F p b := by
  have hs : contacts F p b ⊆ panel F p b := fun _ hx => epi_mem (le_of_eq hx)
  apply closedConvexHull_min hs
  · intro x hx y hy a d ha hd had
    change (x, ⟪p,x⟫ + b) ∈ epiHull F at hx
    change (y, ⟪p,y⟫ + b) ∈ epiHull F at hy
    have hz := (show Convex ℝ (epiHull F) from convex_closedConvexHull) hx hy ha hd had
    change (a • x + d • y, a * (⟪p,x⟫ + b) + d * (⟪p,y⟫ + b)) ∈ epiHull F at hz
    change (a • x + d • y, ⟪p, a • x + d • y⟫ + b) ∈ epiHull F
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    convert hz using 2
    linarith only [congrArg (fun r => r * b) had]
  · exact (show IsClosed (epiHull F) from isClosed_closedConvexHull).preimage
      (show Continuous (fun x : H => (x, ⟪p,x⟫ + b)) by fun_prop)

variable [CompleteSpace H]

/-- A strict separating inequality on the contacts can be added with
small positive coefficient to the affine minorant. The cost away from
the contacts is absorbed by the quadratic gap. -/
lemma tilt (u : Perturbation H) {p : H} {b : ℝ} (hm : minorant (potential u) p b)
    (q : H) (a : ℝ) (hs : ∀ y ∈ contacts (potential u) p b, ⟪q,y⟫ < a) :
    ∃ t : ℝ, 0 < t ∧ minorant (potential u) (p + t • q) (b - t*a) := by
  obtain ⟨δ,hδ,ht⟩ := gap_threshold u hm q a hs
  let C := (2 * ‖u.val‖ + ‖p‖ ^ 2 + 2*b) + ‖q‖ ^ 2 - a
  let L := 2 + |C|/δ
  have hL : 0 < L := by unfold L; positivity
  have hbound (x : H) : ⟪q,x⟫ - a ≤ L * gap u p b x := by
    have hg : 0 ≤ gap u p b x := sub_nonneg.mpr (hm x)
    rcases le_or_gt (gap u p b x) δ with h|h
    · exact (sub_nonpos.mpr (ht x h)).trans (mul_nonneg hL.le hg)
    · have h1 : ⟪q,x⟫ - a ≤ 2 * gap u p b x + C := by
        unfold C
        nlinarith only [inner_up q x, gap_coercive u p b x,
          sq_nonneg (‖q‖ - ‖x‖), sq_nonneg ‖q‖, sq_nonneg ‖x‖]
      have h2 : |C| ≤ |C|/δ * gap u p b x := by
        calc
          |C| = |C|/δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h.le (by positivity)
      unfold L
      linarith only [h1,h2,le_abs_self C]
  refine ⟨L⁻¹,inv_pos.mpr hL,fun x => ?_⟩
  have he := mul_le_mul_of_nonneg_left (hbound x) (inv_pos.mpr hL).le
  rw [inv_mul_cancel_left₀ hL.ne'] at he
  unfold gap at he
  rw [inner_add_left, real_inner_smul_left]
  linarith only [he]

lemma panel_eq (u : Perturbation H) {p : H} {b : ℝ} (hm : minorant (potential u) p b) :
    panel (potential u) p b = closedConvexHull ℝ (contacts (potential u) p b) := by
  refine Set.Subset.antisymm ?_ (hull_contacts_sub _ _ _)
  intro x hx
  by_contra bad
  obtain ⟨L,a,hL,ha⟩ := geometric_hahn_banach_closed_point
    convex_closedConvexHull isClosed_closedConvexHull bad
  let q := (InnerProductSpace.toDual ℝ H).symm L
  have eq (y : H) : ⟪q,y⟫ = L y := InnerProductSpace.toDual_symm_apply
  obtain ⟨t,ht,hm'⟩ := tilt u hm q a (by
    intro y hy
    rw [eq]
    exact hL y (subset_closedConvexHull hy))
  have hc := on_hull hm' (x, ⟪p,x⟫ + b) hx
  change ⟪p + t • q,x⟫ + (b-t*a) ≤ ⟪p,x⟫ + b at hc
  rw [inner_add_left,real_inner_smul_left,eq] at hc
  linarith only [hc, mul_lt_mul_of_pos_left ha ht]

lemma panel_compact (u : Perturbation H) {p : H} {b : ℝ} (hm : minorant (potential u) p b) :
    IsCompact (panel (potential u) p b) := by
  rw [panel_eq u hm, closedConvexHull_eq_closure_convexHull]
  exact isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(contacts_compact u hm).totallyBounded.convexHull.closure,isClosed_closure.isComplete⟩

end

/-! ## Existence of a nonsingleton panel -/

section

/-- A strict midpoint gap will ensure at least one genuine panel even
though singleton contact sets also satisfy the simplex criterion. -/
def dents (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Set (Perturbation H) :=
  {u | ∃ x : H, potential u x + potential u (-x) < 2 * potential u 0}

lemma dents_open : IsOpen (dents H) := by
  rw [Metric.isOpen_iff]
  rintro u ⟨x,hx⟩
  let r := (2 * potential u 0 - (potential u x + potential u (-x)))/4
  have hr : 0 < r := by unfold r; linarith
  refine ⟨r, hr, fun v hv => ⟨x,?_⟩⟩
  have h (y : H) : |potential v y - potential u y| < r := by
    unfold potential
    rw [add_sub_add_left_eq_sub]
    exact (value_dist v u y).trans_lt hv
  have h1 := (abs_lt.mp (h x)).2
  have h2 := (abs_lt.mp (h (-x))).2
  have h3 := (abs_lt.mp (h 0)).1
  unfold r at *
  linarith

lemma dents_dense (hinf : ¬ FiniteDimensional ℝ H) : Dense (dents H) := by
  rw [Metric.dense_iff]
  intro u r hr
  let δ := min (r/2) (1/2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ 1/2 := min_le_right _ _
  obtain ⟨s,hs⟩ := u.property 1 one_pos (δ/4) (by positivity)
  obtain ⟨e,he,ho⟩ := fresh hinf s
  let w := fun x : H => max (δ - |⟪e,x⟫|) 0
  have hb (x : H) : |w x| ≤ δ := by
    unfold w
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (abs_nonneg _)) hδ.le
  obtain ⟨v,hv,heq⟩ := add_cylinder u w (by unfold w; fun_prop) {e}
    (by intro x y h; unfold w; rw [h e (by simp)]) hδ.le hb
  have hrd : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let x := δ • e
  have hn : ‖x‖ = δ := by simp [x,norm_smul,he,abs_of_pos hδ]
  have hz (d : H) (hd : d ∈ s) : ⟪d,x⟫ = 0 := by
    simp [x,real_inner_smul_right,ho d hd]
  have h1 := (abs_lt.mp (hs x 0 (by rw [hn]; linarith) (by simp)
    (by intro d h; rw [hz d h,inner_zero_right]))).2
  have h2 := (abs_lt.mp (hs (-x) 0 (by rw [norm_neg,hn]; linarith) (by simp)
    (by intro d h; rw [inner_neg_right,hz d h,neg_zero,inner_zero_right]))).2
  have he' : ⟪e,x⟫ = δ := by simp [x,real_inner_smul_right,he]
  have hw0 : w 0 = δ := by simp [w,max_eq_left hδ.le]
  have hw : w x = 0 := by simp [w,he',abs_of_pos hδ]
  have hw' : w (-x) = 0 := by simp [w,inner_neg_right,he',abs_of_pos hδ]
  refine ⟨v, hv.trans_lt hrd, x, ?_⟩
  simp only [potential,norm_neg,hn,norm_zero,heq,hw0,hw,hw']
  nlinarith

lemma nonsingleton [CompleteSpace H] (u : Perturbation H) (hd : u ∈ dents H) :
    ∃ (p : H) (b : ℝ), minorant (potential u) p b ∧
      (contacts (potential u) p b).Nontrivial := by
  obtain ⟨x,hx⟩ := hd
  obtain ⟨p,b,hm,hp,_⟩ := coverage u (0,potential u 0) (epi_mem le_rfl)
  refine ⟨p,b,hm,?_⟩
  by_contra bad
  have hs := Set.not_nontrivial_iff.mp bad
  rw [panel_eq u hm] at hp
  have he := closedConvexHull_min (Set.Subset.refl _) hs.convex hs.isClosed hp
  change potential u 0 = ⟪p,0⟫ + b at he
  have h1 := hm x
  have h2 := hm (-x)
  rw [inner_neg_right] at h2
  rw [inner_zero_right] at he
  linarith

end

/-! ## Affine approximation of squares by a transverse perturbation -/

section

/-- Affine approximation on every contact set inside the specified ball.
The approximating affine functional may depend on the supporting plane. -/
def tests (d : H) (R ε : ℝ) : Set (Perturbation H) :=
  {u | ∀ (p : H) (b : ℝ), minorant (potential u) p b →
    ∃ (v : H) (c : ℝ), ∀ x ∈ contacts (potential u) p b, ‖x‖ ≤ R →
      |⟪d,x⟫^2 - (⟪v,x⟫ + c)| < ε}

lemma perturb_along (u : Perturbation H) (d e : H) (he : ‖e‖ = 1)
    {B r ρ : ℝ} (hB : 0 < B) (hr : 0 < r) (hρ : 0 < ρ)
    (hsmall : ρ * B * (‖d‖ * B)^2 ≤ r) :
    ∃ v : Perturbation H, dist v u ≤ r ∧ ∀ x : H, ‖x‖ ≤ B →
      v.val x = u.val x + ρ * ⟪e,x⟫ * ⟪d,x⟫^2 := by
  let w := fun x : H => ρ * ⟪e,x⟫ * ⟪d,x⟫^2
  let z := fun x : H => max (-r) (min r (w x))
  have hb (x : H) : |z x| ≤ r :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  obtain ⟨v,hv,heq⟩ := add_cylinder u z (by unfold z w; fun_prop) {d,e}
    (by intro x y h; unfold z w; rw [h d (by simp), h e (by simp)]) hr.le hb
  refine ⟨v,hv,fun x hx => ?_⟩
  have he' : |⟪e,x⟫| ≤ B := by
    simpa only [he,one_mul] using (abs_real_inner_le_norm e x).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg e))
  have hd' := (abs_real_inner_le_norm d x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg d))
  have hw : |w x| ≤ r := by
    unfold w
    rw [abs_mul,abs_mul,abs_of_pos hρ,abs_pow]
    exact le_trans (by gcongr) hsmall
  obtain ⟨hlo,hhi⟩ := abs_le.mp hw
  rw [heq]
  unfold z
  rw [min_eq_right hhi,max_eq_right hlo]

/-- Compare a contact with its translate by s e. The old perturbation
varies by less than η and the two errors in the uniform norm cost η each. -/
lemma directional (u v z : Perturbation H) (d e : H) (he : ‖e‖ = 1)
    (ho : ⟪d,e⟫ = 0) (B ρ η : ℝ)
    (hv : ∀ x : H, ‖x‖ ≤ B → v.val x = u.val x + ρ * ⟪e,x⟫ * ⟪d,x⟫^2)
    (hz : dist z v < η) {p : H} {b : ℝ} (hm : minorant (potential z) p b)
    (x : H) (hx : x ∈ contacts (potential z) p b) (s : ℝ)
    (h1 : ‖x‖ ≤ B) (h2 : ‖x+s • e‖ ≤ B) (h3 : |u.val (x+s • e) - u.val x| < η) :
    0 < s^2 + s*(2*⟪e,x⟫ + ρ*⟪d,x⟫^2 - ⟪p,e⟫) + 3*η := by
  have hz1 := (abs_lt.mp ((value_dist z v x).trans_lt hz)).1
  have hz2 := (abs_lt.mp ((value_dist z v (x+s • e)).trans_lt hz)).2
  rw [hv x h1] at hz1
  rw [hv _ h2,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    ho,real_inner_self_eq_norm_sq,he] at hz2
  change potential z x = ⟪p,x⟫ + b at hx
  have h4 := hm (x+s • e)
  unfold potential at h4 hx
  rw [inner_add_right,real_inner_smul_right,norm_add_sq_real,real_inner_smul_right,
    real_inner_comm e x,norm_smul,he,Real.norm_eq_abs,mul_one,sq_abs] at h4
  linarith only [hz1,hz2,(abs_lt.mp h3).2,h4,hx]

lemma slope_estimate {ε t ρ A X P : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (he : 2*t ≤ ρ*ε)
    (hp : 0 < t^2 + t*(2*X + ρ*A - P) + 3*(t^2/4))
    (hn : 0 < (-t)^2 + (-t)*(2*X + ρ*A - P) + 3*(t^2/4)) :
    |A - ((-2/ρ)*X + P/ρ)| < ε := by
  have hlo : -(ρ*ε) < 2*X + ρ*A - P := by
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [hp,mul_le_mul_of_nonneg_left he ht.le,sq_nonneg t]
  have hhi : 2*X + ρ*A - P < ρ*ε := by
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [hn,mul_le_mul_of_nonneg_left he ht.le,sq_nonneg t]
  rw [abs_lt]
  constructor <;> field_simp <;> linarith

lemma tests_dense (hinf : ¬ FiniteDimensional ℝ H) (d : H)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) : Dense (interior (tests d R ε)) := by
  rw [Metric.dense_iff]
  intro u r hr
  let B := R+1
  have hB : 0 < B := by unfold B; linarith
  let C := B * (‖d‖ * B)^2
  have hC : 0 ≤ C := by unfold C; positivity
  let ρ := (r/2)/(C+1)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hsmall : ρ * B * (‖d‖ * B)^2 ≤ r/2 := by
    rw [mul_assoc]
    change ρ * C ≤ _
    calc
      _ ≤ ρ * (C+1) := by gcongr; linarith
      _ = _ := div_mul_cancel₀ _ (by positivity)
  let t := min 1 (ρ*ε/2)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : 2*t ≤ ρ*ε := by linarith [show t ≤ ρ*ε/2 from min_le_right _ _]
  let η := t^2/4
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨S,hS⟩ := u.property B hB η hη
  obtain ⟨e,he,ho⟩ := fresh hinf (insert d S)
  obtain ⟨v,hv,heq⟩ := perturb_along u d e he hB (half_pos hr) hρ hsmall
  refine ⟨v, hv.trans_lt (half_lt_self hr), mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨η,hη,?_⟩)⟩
  intro z hz p b hm
  refine ⟨(-2/ρ) • e, ⟪p,e⟫/ρ, ?_⟩
  intro x hx hxn
  have hxb : ‖x‖ ≤ B := by unfold B; linarith
  have step (s : ℝ) (hs : |s| ≤ 1) :
      0 < s^2 + s*(2*⟪e,x⟫ + ρ*⟪d,x⟫^2 - ⟪p,e⟫) + 3*η := by
    have hb : ‖x+s • e‖ ≤ B := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,he,mul_one]
      exact add_le_add hxn hs
    apply directional u v z d e he (ho d (Finset.mem_insert_self _ _)) B ρ η heq hz hm x hx s hxb hb
    refine hS _ _ hb hxb ?_
    intro w hw
    rw [inner_add_right,real_inner_smul_right,ho w (Finset.mem_insert_of_mem hw),mul_zero,add_zero]
  rw [real_inner_smul_left]
  exact slope_estimate hρ ht ht2 (step t (by rwa [abs_of_pos ht]))
    (step (-t) (by rwa [abs_neg,abs_of_pos ht]))

end

/-! ## The simplex criterion via Stone–Weierstrass -/

section

def affineForms (K : Set H) : Submodule ℝ C(↥K, ℝ) where
  carrier := {f | ∃ (v : H) (c : ℝ), ∀ x : K, f x = ⟪v, (x : H)⟫ + c}
  zero_mem' := ⟨0,0, fun x => by simp⟩
  add_mem' := by
    rintro f g ⟨u,a,hu⟩ ⟨v,b,hv⟩
    refine ⟨u+v,a+b,fun x => ?_⟩
    rw [ContinuousMap.add_apply,hu,hv,inner_add_left]
    ring
  smul_mem' := by
    rintro r f ⟨v,b,hv⟩
    refine ⟨r • v,r*b,fun x => ?_⟩
    rw [ContinuousMap.smul_apply,hv,real_inner_smul_left,smul_eq_mul,mul_add]

def squareTest (K : Set H) (v : H) : C(↥K, ℝ) :=
  ⟨fun x => ⟪v, (x : H)⟫^2, by fun_prop⟩

lemma square_cont (K : Set H) : Continuous (squareTest K) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : H × K => ⟪q.1,(q.2 : H)⟫^2)
  fun_prop

variable {K : Set H} [CompactSpace K]

/-- Polarization modulo the subspace of affine restrictions. -/
lemma affine_mul
    (h : ∀ d, squareTest K d ∈ (affineForms K).topologicalClosure)
    {f g : C(↥K, ℝ)} (hf : f ∈ affineForms K) (hg : g ∈ affineForms K) :
    f * g ∈ (affineForms K).topologicalClosure := by
  obtain ⟨v,a,he⟩ := hf
  obtain ⟨w,b,he'⟩ := hg
  let P := (1/2 : ℝ) • (squareTest K (v+w) - squareTest K v - squareTest K w)
  have hp : P ∈ (affineForms K).topologicalClosure :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ (h _) (h _)) (h _))
  have ha : f*g - P ∈ affineForms K := by
    refine ⟨b • v + a • w, a*b,fun x => ?_⟩
    simp only [P,ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
      smul_eq_mul,he,he',squareTest,ContinuousMap.coe_mk,inner_add_left,real_inner_smul_left]
    ring
  simpa only [sub_add_cancel] using
    (affineForms K).topologicalClosure.add_mem ((affineForms K).le_topologicalClosure ha) hp

lemma closed_mul
    (h : ∀ d, squareTest K d ∈ (affineForms K).topologicalClosure)
    {f g : C(↥K, ℝ)} (hf : f ∈ (affineForms K).topologicalClosure)
    (hg : g ∈ (affineForms K).topologicalClosure) :
    f * g ∈ (affineForms K).topologicalClosure := by
  let A := affineForms K
  have H1 (w : C(↥K, ℝ)) (hw : w ∈ A) : w * g ∈ A.topologicalClosure := by
    have sub : (A : Set C(↥K, ℝ)) ⊆ (fun v => w*v) ⁻¹' (A.topologicalClosure : Set C(↥K, ℝ)) :=
      fun _ hv => affine_mul h hw hv
    exact closure_minimal sub
      (A.isClosed_topologicalClosure.preimage (continuous_const.mul continuous_id)) hg
  have sub : (A : Set C(↥K, ℝ)) ⊆ (fun v => v*g) ⁻¹' (A.topologicalClosure : Set C(↥K, ℝ)) :=
    fun _ hv => H1 _ hv
  exact closure_minimal sub
    (A.isClosed_topologicalClosure.preimage (continuous_id.mul continuous_const)) hf

lemma simplex_of_tests (hK : IsCompact K)
    (h : ∀ d, squareTest K d ∈ (affineForms K).topologicalClosure) :
    simplexVertices K := by
  let A := affineForms K
  let B : Subalgebra ℝ C(↥K, ℝ) := {
    carrier := (A.topologicalClosure : Set C(↥K, ℝ))
    add_mem' := fun hf hg => A.topologicalClosure.add_mem hf hg
    mul_mem' := fun hf hg => closed_mul h hf hg
    zero_mem' := A.topologicalClosure.zero_mem
    one_mem' := A.le_topologicalClosure (show (1 : C(↥K, ℝ)) ∈ affineForms K from
      ⟨0,1,fun x => by simp⟩)
    algebraMap_mem' := fun r => A.le_topologicalClosure
      (show (algebraMap ℝ C(↥K, ℝ) r) ∈ affineForms K from
        ⟨0,r,fun x => by rw [inner_zero_left,zero_add]; rfl⟩) }
  have sep : B.SeparatesPoints := by
    intro x y hxy
    let d := (x : H) - y
    let f : C(↥K, ℝ) := ⟨fun z => ⟪d,(z : H)⟫, by fun_prop⟩
    have hf : f ∈ A := ⟨d,0,fun z => by rw [add_zero]; rfl⟩
    refine ⟨f,⟨f,A.le_topologicalClosure hf,rfl⟩,fun eq => hxy ?_⟩
    have hz : ⟪d,d⟫ = 0 := by
      conv => lhs; rhs; unfold d
      rw [inner_sub_right]
      exact sub_eq_zero.mpr eq
    exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hz))
  have hclosed : IsClosed (B : Set C(↥K, ℝ)) := A.isClosed_topologicalClosure
  refine ⟨hK,fun g ε hε => ?_⟩
  have hg : g ∈ closure (A : Set C(↥K, ℝ)) :=
    Subalgebra.topologicalClosure_minimal (le_refl B) hclosed
      (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints B sep g)
  obtain ⟨f,⟨v,c,hv⟩,hfg⟩ := Metric.mem_closure_iff.mp hg ε hε
  refine ⟨v,c,fun x => ?_⟩
  rw [← hv x, ← Real.dist_eq]
  exact (ContinuousMap.dist_apply_le_dist x).trans_lt hfg

end

/-! ## One dense Gδ for all supporting planes -/

section

variable [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

open TopologicalSpace

def good (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SeparableSpace H] (i : ℕ × ℕ × ℕ) : Set (Perturbation H) :=
  interior (tests (denseSeq H i.1) (i.2.1 : ℝ) (1/((i.2.2 : ℝ)+1)))

lemma simplex_contacts (u : Perturbation H) (hu : u ∈ ⋂ i, good H i)
    {p : H} {b : ℝ} (hm : minorant (potential u) p b) :
    simplexVertices (contacts (potential u) p b) := by
  let K := contacts (potential u) p b
  have hK : IsCompact K := contacts_compact u hm
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply simplex_of_tests hK
  intro d
  apply (denseRange_denseSeq H).induction_on
    (p := fun v => squareTest K v ∈ (affineForms K).topologicalClosure) d
  · exact (affineForms K).isClosed_topologicalClosure.preimage (square_cont K)
  intro i
  change squareTest K (denseSeq H i) ∈ closure (affineForms K : Set C(↥K, ℝ))
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨m,hm'⟩ := exists_nat_gt R
  have hu' : u ∈ tests (denseSeq H i) (m : ℝ) (1/((n : ℝ)+1)) :=
    interior_subset (Set.mem_iInter.mp hu (i,m,n))
  obtain ⟨v,c,hc⟩ := hu' p b hm
  let f : C(↥K, ℝ) := ⟨fun y => ⟪v, (y : H)⟫ + c, by fun_prop⟩
  refine ⟨f, ⟨v,c,fun _ => rfl⟩, lt_of_le_of_lt ?_ hn⟩
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro x
  rw [Real.dist_eq]
  exact (hc x x.property ((hR x x.property).trans hm'.le)).le

theorem generic_panels (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ G : Set (Perturbation H), IsGδ G ∧ Dense G ∧ ∀ u ∈ G, hasPanels (potential u) := by
  have : CompleteSpace (Perturbation H) := perturbation_complete
  have hopen (i) : IsOpen (good H i) := isOpen_interior
  have hdense (i) : Dense (good H i) := by
    unfold good
    exact tests_dense hinf _ (by positivity) (by positivity)
  refine ⟨dents H ∩ ⋂ i, good H i, dents_open.isGδ.inter (IsGδ.iInter fun i => (hopen i).isGδ),
    (dents_dense hinf).inter_of_isOpen_left (dense_iInter_of_isOpen hopen hdense) dents_open,?_⟩
  rintro u ⟨hu,hg⟩
  exact ⟨coverage u,fun _ _ hm =>
    ⟨panel_compact u hm,panel_eq u hm,simplex_contacts u hg hm⟩,nonsingleton u hu⟩

end

end HilbertPanels

end

theorem OMA.solution : type_of% @OMA.S_mse_89895.main := by
  intro H inst ips complete sep hinf
  exact HilbertPanels.generic_panels hinf
