import OMAStatements.S_oeis_a222068

-- Reduction oeis-a222068.R1 of A222068: Decimal expansion of (1/16)*Pi^2.
-- Credit: @nixhound
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a222068_R1

open OMA.S_oeis_a222068 MeasureTheory

/-- Sharp point-count bound for a finite packing on a flat cubic torus of side T. -/
def H1 : Prop := ∀ (T : ℝ), 0 < T → ∀ F : Finset (EuclideanSpace ℝ (Fin 4)),
  (∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 4 → ℤ, (x ≠ y ∨ k ≠ 0) →
    2 ≤ dist x (y + WithLp.toLp 2 (fun i => T * (k i : ℝ)))) →
  8 * (F.card : ℝ) ≤ T ^ 4

/-- A packing of upper density greater than d admits a finite cubical sample
which retains density greater than d after adding a collar of total width 2. -/
def H2 : Prop := ∀ C : Set (EuclideanSpace ℝ (Fin 4)), IsSpherePacking 4 C →
  ∀ d : ℝ, 0 < d → d < upperDensity 4 C →
  ∃ (L : ℝ) (F : Finset (EuclideanSpace ℝ (Fin 4))), 0 ≤ L ∧
    IsSpherePacking 4 (F : Set (EuclideanSpace ℝ (Fin 4))) ∧
    (∀ x ∈ F, ∀ i, 0 ≤ x i ∧ x i ≤ L) ∧
    d * (L + 2) ^ 4 < (F.card : ℝ) * (Real.pi ^ 2 / 2)

lemma collar_separation {L : ℝ} (hL : 0 ≤ L) {F : Finset (EuclideanSpace ℝ (Fin 4))}
    (hp : IsSpherePacking 4 (F : Set (EuclideanSpace ℝ (Fin 4))))
    (hc : ∀ x ∈ F, ∀ i, 0 ≤ x i ∧ x i ≤ L)
    (x : EuclideanSpace ℝ (Fin 4)) (hx : x ∈ F) (y : EuclideanSpace ℝ (Fin 4))
    (hy : y ∈ F) (k : Fin 4 → ℤ) (hne : x ≠ y ∨ k ≠ 0) :
    2 ≤ dist x (y + WithLp.toLp 2 (fun i => (L + 2) * (k i : ℝ))) := by
  by_cases hk : k = 0
  · subst k
    have hz : (WithLp.toLp 2 (fun i : Fin 4 => (L + 2) * (((0 : Fin 4 → ℤ) i : ℤ) : ℝ)) : EuclideanSpace ℝ (Fin 4)) = 0 := by
      ext i
      simp
    rw [hz, add_zero]
    exact hp x hx y hy (hne.resolve_right (by simp))
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  apply le_trans _ (PiLp.dist_apply_le x (y + WithLp.toLp 2 (fun j => (L+2) * (k j : ℝ))) i)
  change 2 ≤ |x i - (y i + (L+2) * (k i : ℝ))|
  obtain ⟨hx0, hxL⟩ := hc x hx i
  obtain ⟨hy0, hyL⟩ := hc y hy i
  rcases lt_or_gt_of_ne hi with hn | hp'
  · have hm : (k i : ℝ) ≤ -1 := by exact_mod_cast (show k i ≤ -1 by omega)
    have ht := mul_le_mul_of_nonneg_left hm (show 0 ≤ L+2 by linarith)
    exact le_trans (by linarith) (le_abs_self _)
  · have hm : (1 : ℝ) ≤ k i := by exact_mod_cast (show 1 ≤ k i by omega)
    have ht := mul_le_mul_of_nonneg_left hm (show 0 ≤ L+2 by linarith)
    exact le_trans (by linarith) (neg_le_abs _)

-- The D₄ construction and supremum argument below are adapted from the
-- project's reductions/wp-sphere-packing.R1.lean, restricted to dimension four.
lemma isSpherePacking_span {n : ℕ} (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hmin : ∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 2 ≤ ‖x‖) :
    IsSpherePacking n (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n))) := by
  intro x hx y hy hxy
  rw [dist_eq_norm]
  exact hmin (x - y) (Submodule.sub_mem _ hx hy) (sub_ne_zero.mpr hxy)

/-- Lattice point count at a fixed radius `R`, in measure form: with `N` the number of lattice
points of norm at most `R - 1`, one has `vol B(0, R - 1 - δ) ≤ N * covol` and
`N * vol B₁ ≤ vol ((⋃ balls) ∩ B(0, R))`. -/
lemma key_estimate {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E)
    (hmin : ∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 2 ≤ ‖x‖) (R : ℝ) :
    μ (Metric.ball (0 : E) (R - 1 - ∑ i, ‖b i‖)) * μ (Metric.ball (0 : E) 1) ≤
      μ ((⋃ x ∈ (Submodule.span ℤ (Set.range b) : Set E), Metric.ball x 1) ∩ Metric.ball 0 R) *
        μ (ZSpan.fundamentalDomain b) := by
  classical
  have hfin : (Metric.closedBall (0 : E) (R - 1) ∩
      (Submodule.span ℤ (Set.range b) : Set E)).Finite :=
    ZSpan.setFinite_inter b Metric.isBounded_closedBall
  have hTmem : ∀ x, x ∈ hfin.toFinset ↔ ‖x‖ ≤ R - 1 ∧ x ∈ Submodule.span ℤ (Set.range b) := by
    intro x
    simp
  have h1 : (hfin.toFinset.card : ENNReal) * μ (Metric.ball (0 : E) 1) ≤
      μ ((⋃ x ∈ (Submodule.span ℤ (Set.range b) : Set E), Metric.ball x 1) ∩ Metric.ball 0 R) := by
    have hdisj : (hfin.toFinset : Set E).PairwiseDisjoint (fun x => Metric.ball x (1 : ℝ)) := by
      intro x hx y hy hxy
      apply Metric.ball_disjoint_ball
      rw [dist_eq_norm]
      have := hmin (x - y) (Submodule.sub_mem _ ((hTmem x).1 hx).2 ((hTmem y).1 hy).2)
        (sub_ne_zero.mpr hxy)
      linarith
    have hsum : μ (⋃ x ∈ hfin.toFinset, Metric.ball x 1) =
        ∑ x ∈ hfin.toFinset, μ (Metric.ball x 1) :=
      measure_biUnion_finset hdisj (fun x _ => measurableSet_ball)
    have hsub : (⋃ x ∈ hfin.toFinset, Metric.ball x 1) ⊆
        (⋃ x ∈ (Submodule.span ℤ (Set.range b) : Set E), Metric.ball x 1) ∩ Metric.ball 0 R := by
      intro y hy
      simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hy
      obtain ⟨x, hx, hxy⟩ := hy
      obtain ⟨hx1, hx2⟩ := (hTmem x).1 hx
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop]
        exact ⟨x, hx2, hxy⟩
      · rw [Metric.mem_ball, dist_zero_right]
        have : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
        rw [dist_eq_norm] at hxy
        linarith
    calc (hfin.toFinset.card : ENNReal) * μ (Metric.ball (0 : E) 1)
        = ∑ x ∈ hfin.toFinset, μ (Metric.ball x 1) := by
          simp [Measure.addHaar_ball_center]
      _ = μ (⋃ x ∈ hfin.toFinset, Metric.ball x 1) := hsum.symm
      _ ≤ _ := measure_mono hsub
  have h2 : μ (Metric.ball (0 : E) (R - 1 - ∑ i, ‖b i‖)) ≤
      (hfin.toFinset.card : ENNReal) * μ (ZSpan.fundamentalDomain b) := by
    have hsub : Metric.ball (0 : E) (R - 1 - ∑ i, ‖b i‖) ⊆
        ⋃ x ∈ hfin.toFinset, (fun y => -x + y) ⁻¹' (ZSpan.fundamentalDomain b) := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]
      refine ⟨(ZSpan.floor b y : E), ?_, ?_⟩
      · rw [hTmem]
        refine ⟨?_, (ZSpan.floor b y).2⟩
        have hf : ‖ZSpan.fract b y‖ ≤ ∑ i, ‖b i‖ := ZSpan.norm_fract_le b y
        have h3 : (ZSpan.floor b y : E) = y - ZSpan.fract b y := by
          rw [ZSpan.fract_apply]; abel
        rw [h3]
        have := norm_sub_le y (ZSpan.fract b y)
        linarith
      · have h3 : -(ZSpan.floor b y : E) + y = ZSpan.fract b y := by
          rw [ZSpan.fract_apply]; abel
        rw [h3]
        exact ZSpan.fract_mem_fundamentalDomain b y
    calc μ (Metric.ball (0 : E) (R - 1 - ∑ i, ‖b i‖))
        ≤ μ (⋃ x ∈ hfin.toFinset, (fun y => -x + y) ⁻¹' (ZSpan.fundamentalDomain b)) :=
          measure_mono hsub
      _ ≤ ∑ x ∈ hfin.toFinset, μ ((fun y => -x + y) ⁻¹' (ZSpan.fundamentalDomain b)) :=
          measure_biUnion_finset_le _ _
      _ = (hfin.toFinset.card : ENNReal) * μ (ZSpan.fundamentalDomain b) := by
          simp [measure_preimage_add]
  calc μ (Metric.ball (0 : E) (R - 1 - ∑ i, ‖b i‖)) * μ (Metric.ball (0 : E) 1)
      ≤ (hfin.toFinset.card : ENNReal) * μ (ZSpan.fundamentalDomain b) *
          μ (Metric.ball (0 : E) 1) := by gcongr
    _ = (hfin.toFinset.card : ENNReal) * μ (Metric.ball (0 : E) 1) *
          μ (ZSpan.fundamentalDomain b) := by ring
    _ ≤ _ := by gcongr

/-- The upper density of a lattice packing of unit balls is at least `vol B₁ / covol`. -/
lemma density_ge {n : ℕ} (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hmin : ∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 2 ≤ ‖x‖) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal /
      (volume (ZSpan.fundamentalDomain b)).toReal ≤
      upperDensity n (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n))) := by
  have hVpos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hcpos : 0 < (volume (ZSpan.fundamentalDomain b)).toReal :=
    ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b)
      (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hδ0 : 0 ≤ ∑ i, ‖b i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  generalize hV : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal = V at *
  generalize hc : (volume (ZSpan.fundamentalDomain b)).toReal = c at *
  generalize hδ : ∑ i, ‖b i‖ = δ at *
  have hlim : Filter.Tendsto (fun R : ℝ => V / c * ((R - 1 - δ) / R) ^ n) Filter.atTop
      (nhds (V / c)) := by
    have h1 : Filter.Tendsto (fun R : ℝ => (R - 1 - δ) / R) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun R : ℝ => 1 - (1 + δ) / R) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)
      rw [sub_zero] at h0
      refine h0.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with R hR
      field_simp
      ring
    have := (h1.pow n).const_mul (V / c)
    simpa using this
  unfold upperDensity
  rw [← hlim.limsup_eq]
  refine Filter.limsup_le_limsup ?_ hlim.isBoundedUnder_ge.isCoboundedUnder_le ?_
  · filter_upwards [Filter.eventually_gt_atTop (1 + δ)] with R hR
    have hR0 : 0 < R := by linarith
    have hr0 : 0 < R - 1 - δ := by linarith
    have key := key_estimate volume b hmin R
    rw [hδ] at key
    have hballR : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) =
        ENNReal.ofReal (R ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [Measure.addHaar_ball_of_pos volume 0 hR0, finrank_euclideanSpace_fin]
    have hballr : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R - 1 - δ)) =
        ENNReal.ofReal ((R - 1 - δ) ^ n) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [Measure.addHaar_ball_of_pos volume 0 hr0, finrank_euclideanSpace_fin]
    have hfin : volume ((⋃ x ∈ (Submodule.span ℤ (Set.range b) :
        Set (EuclideanSpace ℝ (Fin n))), Metric.ball x 1) ∩ Metric.ball 0 R) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
    have key' := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin
      (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne) key
    rw [hballr, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr0.le n), hV, hc] at key'
    show V / c * ((R - 1 - δ) / R) ^ n ≤ _ / _
    rw [hballR, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR0.le n), hV]
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    calc V * (R - 1 - δ) ^ n * (R ^ n * V) = ((R - 1 - δ) ^ n * V * V) * R ^ n := by ring
      _ ≤ _ * R ^ n := mul_le_mul_of_nonneg_right key' (pow_nonneg hR0.le n)
      _ = _ := by ring
  · refine Filter.isBoundedUnder_of ⟨1, fun R => ?_⟩
    apply div_le_one_of_le₀
    · exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
    · exact ENNReal.toReal_nonneg

/-! ### Even Gram matrices: minimal norm, bases and covolumes -/

/-- If the Gram matrix of the generators has entries in `2ℤ`, so do all inner products of
lattice vectors. -/
lemma inner_mem_two_int {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : ι → E)
    (hG : ∀ i j, ∃ m : ℤ, inner ℝ (b i) (b j) = 2 * (m : ℝ))
    {x y : E} (hx : x ∈ Submodule.span ℤ (Set.range b))
    (hy : y ∈ Submodule.span ℤ (Set.range b)) :
    ∃ m : ℤ, inner ℝ x y = 2 * (m : ℝ) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact hG i j
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨m, hm⟩ := hy
      obtain ⟨k, hk⟩ := hz
      exact ⟨m + k, by rw [inner_add_right, hm, hk]; push_cast; ring⟩
    | smul a y _ hy =>
      obtain ⟨m, hm⟩ := hy
      exact ⟨a * m, by
        rw [← Int.cast_smul_eq_zsmul ℝ a y, inner_smul_right, hm]; push_cast; ring⟩
  | zero => exact ⟨0, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨k, hk⟩ := hz
    exact ⟨m + k, by rw [inner_add_left, hm, hk]; push_cast; ring⟩
  | smul a x _ hx =>
    obtain ⟨m, hm⟩ := hx
    exact ⟨a * m, by
      rw [← Int.cast_smul_eq_zsmul ℝ a x, real_inner_smul_left, hm]; push_cast; ring⟩

/-- If moreover the diagonal of the Gram matrix lies in `4ℤ`, every lattice vector has squared
norm in `4ℤ`. -/
lemma norm_sq_mem_four_int {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ι → E)
    (hG : ∀ i j, ∃ m : ℤ, inner ℝ (b i) (b j) = 2 * (m : ℝ))
    (hD : ∀ i, ∃ m : ℤ, inner ℝ (b i) (b i) = 4 * (m : ℝ))
    {x : E} (hx : x ∈ Submodule.span ℤ (Set.range b)) :
    ∃ m : ℤ, ‖x‖ ^ 2 = 4 * (m : ℝ) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨m, hm⟩ := hD i
    exact ⟨m, by rw [← real_inner_self_eq_norm_sq, hm]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨m, hm⟩ := ihx
    obtain ⟨k, hk⟩ := ihy
    obtain ⟨l, hl⟩ := inner_mem_two_int b hG hx hy
    exact ⟨m + l + k, by rw [norm_add_sq_real, hm, hk, hl]; push_cast; ring⟩
  | smul a x hx ihx =>
    obtain ⟨m, hm⟩ := ihx
    exact ⟨a ^ 2 * m, by
      rw [← Int.cast_smul_eq_zsmul ℝ a x, norm_smul, mul_pow, hm, Real.norm_eq_abs, sq_abs]
      push_cast; ring⟩

/-- Under the same assumptions, nonzero lattice vectors have norm at least `2`. -/
lemma two_le_norm {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ι → E)
    (hG : ∀ i j, ∃ m : ℤ, inner ℝ (b i) (b j) = 2 * (m : ℝ))
    (hD : ∀ i, ∃ m : ℤ, inner ℝ (b i) (b i) = 4 * (m : ℝ))
    {x : E} (hx : x ∈ Submodule.span ℤ (Set.range b)) (hx0 : x ≠ 0) : 2 ≤ ‖x‖ := by
  obtain ⟨m, hm⟩ := norm_sq_mem_four_int b hG hD hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hm0 : (0 : ℝ) < m := by nlinarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by exact_mod_cast hm0 : (0 : ℤ) < m)
  by_contra h
  push Not at h
  nlinarith

/-- The rows of a real matrix with nonzero determinant form a basis of Euclidean space whose
fundamental domain has volume `|det|`. -/
lemma exists_basis_of_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hdet : M.det ≠ 0) :
    ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ i, b i = WithLp.toLp 2 (M i)) ∧
      volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal |M.det| := by
  have hli : LinearIndependent ℝ M.row :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det M).mpr hdet.isUnit)
  have hli' : LinearIndependent ℝ
      (fun i => (WithLp.toLp 2 (M i) : EuclideanSpace ℝ (Fin n))) :=
    hli.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ hli' (by simp), fun i => by simp, ?_⟩
  rw [ZSpan.measure_fundamentalDomain _ volume (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  have h1 : volume (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
    simpa using (EuclideanSpace.basisFun (Fin n) ℝ).volume_parallelepiped
  rw [h1, mul_one, Module.Basis.det_apply]
  congr 2
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Module.Basis.toMatrix_apply]

/-- A generator matrix `M` with `M * Mᵀ = 2 • N`, `N` integral with even diagonal, gives a packing
of unit balls of upper density at least `vol B₁ / |det M|`. -/
lemma exists_packing {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin n) ℤ)
    (hdet : M.det ≠ 0)
    (hG : ∀ i j, ∑ k, M i k * M j k = 2 * (N i j : ℝ))
    (hD : ∀ i, (2 : ℤ) ∣ N i i) :
    ∃ C : Set (EuclideanSpace ℝ (Fin n)), IsSpherePacking n C ∧
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / |M.det| ≤
        upperDensity n C := by
  obtain ⟨b, hb, hvol⟩ := exists_basis_of_det_ne_zero M hdet
  have hinner : ∀ i j, inner ℝ (b i) (b j) = 2 * (N i j : ℝ) := by
    intro i j
    rw [hb, hb, EuclideanSpace.inner_toLp_toLp, ← hG i j]
    simp [dotProduct, mul_comm]
  have hmin : ∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 2 ≤ ‖x‖ := fun x hx hx0 =>
    two_le_norm b (fun i j => ⟨N i j, hinner i j⟩) (fun i => by
      obtain ⟨m, hm⟩ := hD i
      exact ⟨m, by rw [hinner, hm]; push_cast; ring⟩) hx hx0
  refine ⟨_, isSpherePacking_span b hmin, ?_⟩
  have := density_ge b hmin
  rwa [hvol, ENNReal.toReal_ofReal (abs_nonneg _)] at this

lemma vol_ball4 :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal = Real.pi ^ 2 / 2 := by
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
  simp [Nat.factorial]
  positivity

lemma density_eq {n : ℕ} {v : ℝ}
    (hub : ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsSpherePacking n C → upperDensity n C ≤ v)
    (hlb : ∃ C : Set (EuclideanSpace ℝ (Fin n)), IsSpherePacking n C ∧ v ≤ upperDensity n C) :
    spherePackingDensity n = v := by
  obtain ⟨C, hC, hv⟩ := hlb
  unfold spherePackingDensity
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨C, hC, le_antisymm hv (hub C hC)⟩
  · rintro d ⟨C', hC', rfl⟩
    exact hub C' hC'

/-- Dimension 4: the lattice generated by `(1,1,1,1)`, `2e₂`, `2e₃`, `2e₄`. -/
lemma packing4 : ∃ C : Set (EuclideanSpace ℝ (Fin 4)),
    IsSpherePacking 4 C ∧ Real.pi ^ 2 / 16 ≤ upperDensity 4 C := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      M = !![1, 1, 1, 1; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2] := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 4) (Fin 4) ℤ,
      N = !![2, 1, 1, 1; 1, 2, 0, 0; 1, 0, 2, 0; 1, 0, 0, 2] := ⟨_, rfl⟩
  have hdet : M.det = 8 := by
    have htri : M.IsUpperTriangular := by
      intro i j hij
      subst hM
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rw [Matrix.det_of_isUpperTriangular htri, hM]
    simp [Fin.prod_univ_succ]
    norm_num
  have hG : ∀ i j, ∑ k, M i k * M j k = 2 * (N i j : ℝ) := by
    intro i j
    subst hM hN
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ]
  have hD : ∀ i, (2 : ℤ) ∣ N i i := by
    intro i
    subst hN
    fin_cases i <;> simp
  obtain ⟨C, hC, h⟩ := exists_packing M N (by rw [hdet]; norm_num) hG hD
  refine ⟨C, hC, ?_⟩
  rw [hdet, vol_ball4] at h
  calc Real.pi ^ 2 / 16 = Real.pi ^ 2 / 2 / |(8 : ℝ)| := by
        rw [abs_of_pos (by norm_num)]; ring
    _ ≤ _ := h


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a222068.main := by
  intro torus sample
  apply density_eq _ packing4
  intro C hC
  by_contra! h
  obtain ⟨L, F, hL, hp, hc, hcount⟩ := sample C hC _ (by positivity) h
  have ht := torus (L + 2) (by linarith) F (collar_separation hL hp hc)
  have hs := mul_le_mul_of_nonneg_left ht (sq_nonneg Real.pi)
  nlinarith

end OMA.R_oeis_a222068_R1
