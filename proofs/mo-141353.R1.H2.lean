import OMAReductions.R_mo_141353_R1

namespace ConnectedNullHull

open Set Metric MeasureTheory TopologicalSpace
open scoped Pointwise Topology

private theorem mem_frontier_near_of_mem_and_notMem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Set E} {x y z : E} {ε : ℝ}
    (hy : y ∈ ball x ε) (hz : z ∈ ball x ε) (yin : y ∈ A) (zout : z ∉ A) :
    ∃ a ∈ frontier A, dist a x < ε := by
  by_contra! noPoint
  have separated : ball x ε ⊆ interior A ∪ (closure A)ᶜ := by
    intro a close
    by_cases hac : a ∈ closure A
    · refine Or.inl ?_
      by_contra hInterior
      exact (not_lt_of_ge (noPoint a ⟨hac, hInterior⟩)) (mem_ball.mp close)
    · exact Or.inr hac
  have disjoint : Disjoint (interior A) (closure A)ᶜ :=
    Set.disjoint_left.mpr fun _ h h' => h' (subset_closure (interior_subset h))
  have alternatives := IsPreconnected.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    disjoint separated (convex_ball x ε).isPreconnected
  rcases alternatives with inside | outside
  · exact zout (interior_subset (inside hz))
  · exact (outside hy) (subset_closure yin)

/-- Two-sided approximation of closed sets by metric neighborhoods implies
pointwise approximation of their frontiers from the approximating sets. -/
theorem frontier_eventually_approximated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (closed : IsClosed S) (A : ℕ → Set E)
    (inner : ∀ ε > 0, ∀ᶠ n in Filter.atTop, S ⊆ thickening ε (A n))
    (outer : ∀ ε > 0, ∀ᶠ n in Filter.atTop, A n ⊆ cthickening ε S) :
    ∀ x ∈ frontier S, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∃ y ∈ frontier (A n), dist y x < ε := by
  intro x hx ε positive
  have closures : x ∈ closure S ∩ closure Sᶜ := by rwa [← frontier_eq_closure_inter_closure]
  have xS : x ∈ S := closed.closure_eq ▸ closures.1
  obtain ⟨z, zout, zclose⟩ := Metric.mem_closure_iff.mp closures.2 ε positive
  have escape : ∃ δ > 0, z ∉ cthickening δ S := by
    by_contra! noEscape
    have inS : z ∈ closure S := by
      rw [closure_eq_iInter_cthickening]
      exact mem_iInter₂.mpr noEscape
    exact zout (closed.closure_eq ▸ inS)
  obtain ⟨δ, δpos, zfar⟩ := escape
  filter_upwards [inner ε positive, outer δ δpos] with n near far
  obtain ⟨y, yin, yclose⟩ := mem_thickening_iff.mp (near xS)
  exact mem_frontier_near_of_mem_and_notMem (mem_ball.mpr (dist_comm y x ▸ yclose))
    (mem_ball.mpr (dist_comm z x ▸ zclose)) yin (fun h => zfar (far h))

/-- Compact convex sets admit arbitrary two-sided approximation by convex
hulls of finite subsets of any dense set. -/
theorem finite_hull_approximation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C D : Set E} (compact : IsCompact C) (convex : Convex ℝ C) (dense : Dense D)
    {ε : ℝ} (positive : 0 < ε) :
    ∃ F : Finset E, (F : Set E) ⊆ D ∧
      C ⊆ thickening ε (convexHull ℝ (F : Set E)) ∧
      convexHull ℝ (F : Set E) ⊆ thickening ε C := by
  classical
  let Near := D ∩ thickening ε C
  have covered : C ⊆ ⋃ y : Near, ball (y : E) ε := by
    intro x hx
    obtain ⟨y, hy, close⟩ := Metric.mem_closure_iff.mp (dense x) ε positive
    have close' : dist y x < ε := dist_comm y x ▸ close
    exact mem_iUnion.mpr ⟨⟨y, hy, mem_thickening_iff.mpr ⟨x, hx, close'⟩⟩, mem_ball.mpr close⟩
  obtain ⟨indices, covers⟩ := compact.elim_finite_subcover (fun y : Near => ball (y : E) ε)
    (fun _ => isOpen_ball) covered
  let F : Finset E := indices.image Subtype.val
  have inside : (F : Set E) ⊆ Near := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact i.property
  refine ⟨F, inside.trans inter_subset_left, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, close⟩ := mem_iUnion₂.mp (covers hx)
    exact mem_thickening_iff.mpr ⟨i, subset_convexHull ℝ _ (Finset.mem_image_of_mem _ hi),
      mem_ball.mp close⟩
  · exact convexHull_min (inside.trans inter_subset_right) (convex.thickening ε)

/-- Contraction before choosing the vertices gives dense-vertex approximants
with the same upper diameter bound as the target compact convex set. -/
theorem finite_hull_approximation_diam_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C D : Set E} (compact : IsCompact C) (convex : Convex ℝ C) (dense : Dense D)
    (diamC : diam C ≤ 1) {ε : ℝ} (positive : 0 < ε) :
    ∃ F : Finset E, (F : Set E) ⊆ D ∧ diam (convexHull ℝ (F : Set E)) ≤ 1 ∧
      C ⊆ thickening ε (convexHull ℝ (F : Set E)) ∧
      convexHull ℝ (F : Set E) ⊆ cthickening ε C := by
  obtain ⟨R₀, bounds⟩ := (isBounded_iff_subset_closedBall (0 : E)).mp compact.isBounded
  let R := max 1 R₀
  have Rpos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have normBound (x : E) (hx : x ∈ C) : ‖x‖ ≤ R := by
    have bound := mem_closedBall.mp (bounds hx)
    exact (by simpa only [dist_zero_right] using bound : ‖x‖ ≤ R₀).trans (le_max_right _ _)
  let a := min (1 / 2 : ℝ) (ε / (4 * R))
  let r := 1 - a
  have apos : 0 < a := lt_min (by norm_num) (div_pos positive (by positivity))
  have rpos : 0 < r := by
    have bound : a ≤ 1 / 2 := min_le_left _ _
    dsimp only [r]
    linarith
  have displacement (x : E) (hx : x ∈ C) : dist (r • x) x ≤ ε / 4 := by
    calc
      dist (r • x) x = ‖(r - 1) • x‖ := by
        rw [dist_eq_norm]
        congr 1
        simpa only [one_smul] using (sub_smul r (1 : ℝ) x).symm
      _ = a * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        rw [show r - 1 = -a by dsimp only [r]; ring, abs_neg, abs_of_nonneg apos.le]
      _ ≤ (ε / (4 * R)) * R := mul_le_mul (min_le_right _ _) (normBound x hx)
        (norm_nonneg _) (by positivity)
      _ = ε / 4 := by field_simp
  let δ := min (ε / 4) (a / 4)
  have δpos : 0 < δ := lt_min (by positivity) (by positivity)
  have δle : δ ≤ ε / 4 := min_le_left _ _
  have δleA : δ ≤ a / 4 := min_le_right _ _
  have scaledCompact : IsCompact (r • C) := compact.image (continuous_const_smul r)
  obtain ⟨F, vertices, inner, outer⟩ :=
    finite_hull_approximation scaledCompact (convex.smul r) dense δpos
  have scaledDiam : diam (r • C) ≤ r := by
    rw [diam_smul₀, Real.norm_eq_abs, abs_of_nonneg rpos.le]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left diamC rpos.le
  have diamF : diam (convexHull ℝ (F : Set E)) ≤ 1 := by
    apply diam_le_of_forall_dist_le zero_le_one
    intro u hu v hv
    obtain ⟨x, hx, ux⟩ := mem_thickening_iff.mp (outer hu)
    obtain ⟨y, hy, vy⟩ := mem_thickening_iff.mp (outer hv)
    have xy : dist x y ≤ r := (dist_le_diam_of_mem scaledCompact.isBounded hx hy).trans scaledDiam
    have bound := dist_triangle4 u x y v
    rw [dist_comm y v] at bound
    dsimp only [r] at xy
    linarith
  refine ⟨F, vertices, diamF, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, close⟩ := mem_thickening_iff.mp (inner (smul_mem_smul_set hx))
    refine mem_thickening_iff.mpr ⟨y, hy, ?_⟩
    have triangle := dist_triangle x (r • x) y
    have shift := displacement x hx
    rw [dist_comm (r • x) x] at shift
    linarith
  · intro y hy
    obtain ⟨z, hz, close⟩ := mem_thickening_iff.mp (outer hy)
    obtain ⟨x, hx, rfl⟩ := hz
    apply mem_cthickening_of_dist_le y x ε C hx
    have triangle := dist_triangle y (r • x) x
    linarith [displacement x hx]

end ConnectedNullHull

open Set Metric Filter
open scoped Topology

theorem OMA.solution : OMA.R_mo_141353_R1.H2 := by
  intro C compact convex diamC
  let Plane := EuclideanSpace ℝ (Fin 2)
  let rational (q : Fin 2 → ℚ) : Plane := WithLp.toLp 2 (fun i => (q i : ℝ))
  have regular : DenseRange (fun q : Fin 2 → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have onto : Function.Surjective (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) :=
    (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.surjective
  have dense : DenseRange rational :=
    onto.denseRange.comp regular (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))
  let tolerance (n : ℕ) : ℝ := (1 / 2) ^ n
  have pos (n : ℕ) : 0 < tolerance n := pow_pos (by norm_num) _
  have tends : Tendsto tolerance atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have choices (n : ℕ) :=
    ConnectedNullHull.finite_hull_approximation_diam_one compact convex dense diamC (pos n)
  choose F allowed diamF near far using choices
  refine ⟨F, fun n => ⟨allowed n, diamF n⟩, ?_⟩
  let P (n : ℕ) := convexHull ℝ (F n : Set Plane)
  apply ConnectedNullHull.frontier_eventually_approximated compact.isClosed P
  · intro ε positive
    filter_upwards [tends.eventually_lt_const positive] with n small
    exact (near n).trans (thickening_mono small.le (P n))
  · intro ε positive
    filter_upwards [tends.eventually_lt_const positive] with n small
    exact (far n).trans (cthickening_mono small.le C)
