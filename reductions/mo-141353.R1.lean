import OMAStatements.S_mo_141353

namespace ConnectedNullHull

open Set Metric MeasureTheory TopologicalSpace
open scoped Pointwise Topology

/-- Compact connected null stages with tails arbitrarily close to a given
compact null set give a compact connected null closure. -/
theorem null_hull_of_stages {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]
    (μ : Measure X) {K : Set X} (hK : IsCompact K) (nullK : μ K = 0)
    (F : ℕ → Set X) (compactF : ∀ n, IsCompact (F n)) (connectedF : ∀ n, IsConnected (F n))
    (nullF : ∀ n, μ (F n) = 0) (increasing : Monotone F)
    (dense : K ⊆ closure (⋃ n, F n))
    (tails : ∀ ε > 0, ∃ n, (⋃ i, F i) ⊆ F n ∪ cthickening ε K) :
    ∃ C : Set X, K ⊆ C ∧ IsCompact C ∧ IsConnected C ∧ μ C = 0 := by
  have closeTail (ε : ℝ) (positive : 0 < ε) :
      ∃ n, closure (⋃ i, F i) ⊆ F n ∪ cthickening ε K := by
    obtain ⟨n, stage⟩ := tails ε positive
    exact ⟨n, closure_minimal stage ((compactF n).isClosed.union isClosed_cthickening)⟩
  have inside : closure (⋃ i, F i) ⊆ (⋃ i, F i) ∪ K := by
    intro x hx
    by_cases already : x ∈ ⋃ i, F i
    · exact Or.inl already
    · refine Or.inr ?_
      rw [← hK.isClosed.closure_eq, closure_eq_iInter_cthickening]
      refine mem_iInter₂.mpr fun ε positive => ?_
      obtain ⟨n, subset⟩ := closeTail ε positive
      exact (subset hx).resolve_left (fun hn => already (mem_iUnion.mpr ⟨n, hn⟩))
  obtain ⟨n, bounded⟩ := closeTail 1 zero_lt_one
  refine ⟨closure (⋃ i, F i), dense, ?_, ?_, ?_⟩
  · exact ((compactF n).union hK.cthickening).of_isClosed_subset isClosed_closure bounded
  · apply IsConnected.closure
    exact IsConnected.iUnion_of_chain connectedF fun i => by
      obtain ⟨x, hx⟩ := (connectedF i).nonempty
      exact ⟨x, hx, increasing (Nat.le_succ i) hx⟩
  · exact measure_mono_null inside (measure_union_null (measure_iUnion_null nullF) nullK)

/-- A compact null set can be enlarged to a compact connected null set when
pairs can be joined by small compact connected null sets. -/
theorem null_hull_of_bridges {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]
    (μ : Measure X) {K : Set X} (hK : IsCompact K) (nonempty : K.Nonempty) (nullK : μ K = 0)
    (B : X → X → Set X)
    (endpoints : ∀ x y, x ∈ B x y ∧ y ∈ B x y)
    (boundedB : ∀ x y, B x y ⊆ closedBall x (dist x y))
    (compactB : ∀ x y, IsCompact (B x y)) (connectedB : ∀ x y, IsConnected (B x y))
    (nullB : ∀ x y, μ (B x y) = 0) :
    ∃ C : Set X, K ⊆ C ∧ IsCompact C ∧ IsConnected C ∧ μ C = 0 := by
  classical
  let _ : Nonempty K := nonempty.to_subtype
  let _ : SeparableSpace K := hK.isSeparable.separableSpace
  obtain ⟨sequence, dense⟩ := exists_dense_seq (α := K)
  let d (n : ℕ) : X := sequence n
  have near (x : K) (ε : ℝ) (positive : 0 < ε) : ∃ n, d n ∈ ball (x : X) ε := by
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp dense x ε positive
    exact ⟨i, mem_ball.mpr (dist_comm (d i) x ▸ hi)⟩
  have uniform (ε : ℝ) (positive : 0 < ε) :
      ∃ N : ℕ, ∀ x ∈ K, ∃ i ≤ N, dist x (d i) < ε := by
    have covered : K ⊆ ⋃ i, ball (d i) ε := by
      intro x hx
      obtain ⟨i, hi⟩ := near ⟨x, hx⟩ ε positive
      exact mem_iUnion.mpr ⟨i, by simpa only [mem_ball, dist_comm] using hi⟩
    obtain ⟨indices, covers⟩ := hK.elim_finite_subcover (fun i => ball (d i) ε)
      (fun _ => isOpen_ball) covered
    refine ⟨indices.sup id, fun x hx => ?_⟩
    obtain ⟨i, hi, close⟩ := mem_iUnion₂.mp (covers hx)
    exact ⟨i, Finset.le_sup (f := id) hi, close⟩
  have nearest (n : ℕ) : ∃ i ≤ n, ∀ j ≤ n,
      dist (d (n + 1)) (d i) ≤ dist (d (n + 1)) (d j) := by
    obtain ⟨i, hi, minimum⟩ := Finset.exists_min_image (Finset.range (n + 1))
      (fun j => dist (d (n + 1)) (d j)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
    exact ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi), fun j hj =>
      minimum j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  choose parent earlier minimizes using nearest
  let F : ℕ → Set X := fun n => Nat.rec (B (d 0) (d 0))
    (fun i previous => previous ∪ B (d (parent i)) (d (i + 1))) n
  have monotoneF : Monotone F := monotone_nat_of_le_succ (fun _ => subset_union_left)
  have vertices (n : ℕ) : ∀ i ≤ n, d i ∈ F n := by
    induction n with
    | zero =>
      intro i hi
      rw [Nat.eq_zero_of_le_zero hi]
      exact (endpoints _ _).1
    | succ n ih =>
      intro i hi
      rcases lt_or_eq_of_le hi with smaller | rfl
      · exact Or.inl (ih i (Nat.le_of_lt_succ smaller))
      · exact Or.inr (endpoints _ _).2
  have compactF (n : ℕ) : IsCompact (F n) := by
    induction n with
    | zero => exact compactB ..
    | succ n ih => exact ih.union (compactB ..)
  have connectedF (n : ℕ) : IsConnected (F n) := by
    induction n with
    | zero => exact connectedB ..
    | succ n ih =>
      exact IsConnected.union ⟨d (parent n), vertices n _ (earlier n), (endpoints _ _).1⟩
        ih (connectedB ..)
  have nullF (n : ℕ) : μ (F n) = 0 := by
    induction n with
    | zero => exact nullB ..
    | succ n ih => exact measure_union_null ih (nullB ..)
  apply null_hull_of_stages μ hK nullK F compactF connectedF nullF monotoneF
  · intro x hx
    refine Metric.mem_closure_iff.mpr fun ε positive => ?_
    obtain ⟨i, hi⟩ := near ⟨x, hx⟩ ε positive
    exact ⟨d i, mem_iUnion.mpr ⟨i, vertices i i le_rfl⟩, by
      simpa only [mem_ball, dist_comm] using hi⟩
  · intro ε positive
    obtain ⟨N, cover⟩ := uniform ε positive
    refine ⟨N, iUnion_subset fun n => ?_⟩
    have after (i : ℕ) (large : N ≤ i) : B (d (parent i)) (d (i + 1)) ⊆ cthickening ε K := by
      obtain ⟨j, hj, hjclose⟩ := cover (d (i + 1)) (sequence (i + 1)).property
      have radius : dist (d (parent i)) (d (i + 1)) ≤ ε := by
        rw [dist_comm]
        exact ((minimizes i j (hj.trans large)).trans hjclose.le)
      intro x hx
      exact mem_cthickening_of_dist_le x (d (parent i)) ε K (sequence (parent i)).property
        ((boundedB _ _ hx).trans radius)
    induction n with
    | zero => exact (monotoneF (Nat.zero_le N)).trans subset_union_left
    | succ n ih =>
      by_cases small : n + 1 ≤ N
      · exact (monotoneF small).trans subset_union_left
      · exact union_subset ih ((after n (by omega)).trans subset_union_right)

/-- In a real normed space of finite dimension at least two, a compact null
set is contained in a compact connected null set for the same Haar measure. -/
theorem compact_connected_null_enlargement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (dimension : 1 < Module.finrank ℝ E)
    {K : Set E} (hK : IsCompact K) (nonempty : K.Nonempty) (nullK : μ K = 0) :
    ∃ C : Set E, K ⊆ C ∧ IsCompact C ∧ IsConnected C ∧ μ C = 0 := by
  apply null_hull_of_bridges μ hK nonempty nullK (segment ℝ)
  · exact fun x y => ⟨left_mem_segment ℝ x y, right_mem_segment ℝ x y⟩
  · exact segment_subset_closedBall_left
  · intro x y
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  · exact fun x y => (convex_segment x y).isConnected ⟨x, left_mem_segment ℝ x y⟩
  · intro x y
    apply measure_mono_null (subset_affineSpan ℝ (segment ℝ x y))
    apply Measure.addHaar_affineSubspace
    have rankBound : Module.finrank ℝ (vectorSpan ℝ (segment ℝ x y)) ≤ 1 := by
      rw [vectorSpan_segment]
      exact finrank_span_le_card ({y - x} : Set E)
    have proper : vectorSpan ℝ (segment ℝ x y) < ⊤ :=
      Submodule.lt_top_of_finrank_lt_finrank (rankBound.trans_lt dimension)
    intro equality
    apply proper.ne
    rw [← direction_affineSpan, equality, AffineSubspace.direction_top]

/-- Compactness also gives a limiting translate when each target point can
be approximated by points from all sufficiently late members of the sequence. -/
theorem limit_translate_of_eventual_approx {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {K S : Set E} (hK : IsCompact K) (A : ℕ → Set E)
    (copies : ∀ n, ∃ t : E, ∀ x ∈ A n, t + x ∈ K)
    (approx : ∀ x ∈ S, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∃ y ∈ A n, dist y x < ε) :
    ∃ t : E, ∀ x ∈ S, t + x ∈ K := by
  by_cases nonempty : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := nonempty
    choose t ht using copies
    have invariantDist (u a b : E) : dist (u + a) (u + b) = dist a b := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    have bounded : ∀ᶠ n in Filter.atTop, t n + x₀ ∈ cthickening 1 K := by
      filter_upwards [approx x₀ hx₀ 1 zero_lt_one] with n near
      obtain ⟨y, hy, close⟩ := near
      exact mem_cthickening_of_dist_le _ (t n + y) 1 K (ht n y hy)
        (by simpa only [invariantDist, dist_comm x₀ y] using close.le)
    obtain ⟨z, _, φ, ordered, limit⟩ := (hK.cthickening (r := 1)).tendsto_subseq' bounded.frequently
    have along : Filter.Tendsto φ Filter.atTop Filter.atTop := ordered.tendsto_atTop
    have limT : Filter.Tendsto (fun n => t (φ n)) Filter.atTop (𝓝 (z - x₀)) := by
      simpa only [Function.comp_apply, add_sub_cancel_right] using
        limit.sub (tendsto_const_nhds (x := x₀))
    refine ⟨z - x₀, fun x hx => hK.isClosed.closure_eq ▸ Metric.mem_closure_iff.mpr ?_⟩
    intro ε positive
    have half : 0 < ε / 2 := by positivity
    obtain ⟨n, shifted, ⟨y, hy, nearby⟩⟩ :=
      ((Metric.tendsto_nhds.mp limT _ half).and (along.eventually (approx x hx _ half))).exists
    refine ⟨t (φ n) + y, ht (φ n) y hy, ?_⟩
    rw [dist_comm]
    have triangle := dist_add_add_le (t (φ n)) y (z - x₀) x
    linarith
  · exact ⟨0, fun x hx => (nonempty ⟨x, hx⟩).elim⟩

end ConnectedNullHull

namespace OMA.R_mo_141353_R1

open Set Metric MeasureTheory Filter

/-- A compact null set contains translates of all bounded-diameter rational
polygonal frontiers. Connectivity is omitted from this construction. -/
def H1 : Prop :=
  let Plane := EuclideanSpace ℝ (Fin 2)
  let rationalPoints : Set Plane := Set.range (fun q : Fin 2 → ℚ => WithLp.toLp 2 (fun i => (q i : ℝ)))
  ∃ K : Set Plane, IsCompact K ∧ K.Nonempty ∧ volume K = 0 ∧
    ∀ F : Finset Plane, (F : Set Plane) ⊆ rationalPoints →
      diam (convexHull ℝ (F : Set Plane)) ≤ 1 →
      ∃ v : Plane, (· + v) '' frontier (convexHull ℝ (F : Set Plane)) ⊆ K

/-- Rational polygons of diameter at most one approximate every point on
the boundary of a compact convex planar set of diameter at most one. -/
def H2 : Prop :=
  let Plane := EuclideanSpace ℝ (Fin 2)
  let rationalPoints : Set Plane := Set.range (fun q : Fin 2 → ℚ => WithLp.toLp 2 (fun i => (q i : ℝ)))
  ∀ C : Set Plane, IsCompact C → Convex ℝ C → diam C ≤ 1 →
    ∃ F : ℕ → Finset Plane,
      (∀ n, (F n : Set Plane) ⊆ rationalPoints ∧ diam (convexHull ℝ (F n : Set Plane)) ≤ 1) ∧
      ∀ x ∈ frontier C, ∀ ε > 0, ∀ᶠ n in atTop,
        ∃ y ∈ frontier (convexHull ℝ (F n : Set Plane)), dist y x < ε

theorem main : H1 → H2 → type_of% @OMA.S_mo_141353.main := by
  intro construction approximation
  let Plane := EuclideanSpace ℝ (Fin 2)
  obtain ⟨K, compactK, nonemptyK, nullK, polygons⟩ := construction
  have dimension : 1 < Module.finrank ℝ Plane := by
    rw [finrank_euclideanSpace_fin]
    decide
  obtain ⟨L, subsetL, compactL, connectedL, nullL⟩ :=
    ConnectedNullHull.compact_connected_null_enlargement volume dimension compactK nonemptyK nullK
  refine ⟨L, compactL, connectedL, nullL, fun C compactC convexC diamC => ?_⟩
  obtain ⟨F, allowed, near⟩ := approximation C compactC convexC diamC
  let A (n : ℕ) := frontier (convexHull ℝ (F n : Set Plane))
  have copies (n : ℕ) : ∃ t : Plane, ∀ x ∈ A n, t + x ∈ K := by
    obtain ⟨t, inside⟩ := polygons (F n) (allowed n).1 (allowed n).2
    refine ⟨t, fun x hx => ?_⟩
    exact add_comm x t ▸ inside (mem_image_of_mem _ hx)
  obtain ⟨t, inside⟩ := ConnectedNullHull.limit_translate_of_eventual_approx compactK A copies near
  refine ⟨t, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change x + t ∈ L
  rw [add_comm x t]
  exact subsetL (inside x hx)

end OMA.R_mo_141353_R1
