import OMAStatements.S_oeis_a222069

-- Credit: @nixhound
namespace OMA.R_oeis_a222069_R1
open OMA.S_oeis_a222069 MeasureTheory Filter

/-- Finite cube packing bound, expressed as centers per unit volume. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ L : ℝ, 0 < L ∧ ∃ m : ℕ, 6 ≤ m ∧
    ∀ F : Finset (EuclideanSpace ℝ (Fin 5)),
      (∀ y ∈ F, ∀ i, y i ∈ Set.Icc 0 L ∧ ∃ z : ℤ, y i = z / (m : ℝ)) →
      (∀ y ∈ F, ∀ w ∈ F, y ≠ w → 2 - 10/(m : ℝ) ≤ dist y w) →
      (F.card : ℝ) ≤ (Real.sqrt 2/16 + δ) * L^5

/-- Averaging translated cubes inside a large window. No separation assumption is required. -/
def H2 : Prop :=
  ∀ L η : ℝ, 0 < L → 0 < η → ∀ᶠ r : ℝ in atTop, ∀ F : Finset (EuclideanSpace ℝ (Fin 5)),
    (F : Set _) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) (r + 1) →
    ∃ G ⊆ F, ∃ a : EuclideanSpace ℝ (Fin 5),
      (∀ x ∈ G, ∀ i, x i ∈ Set.Icc (a i) (a i + L)) ∧
      (F.card : ℝ) * L ^ 5 ≤
        ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1)).toReal + η) *
          r ^ 5 * (G.card : ℝ)

-- The lattice lower bound and supremum argument below are from @eskrishnaram-ai's
-- merged wp-sphere-packing.R1, specialized to this statement's namespace.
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
lemma vol_ball5 :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1)).toReal = 8 * Real.pi ^ 2 / 15 := by
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 2) (by simp)]
  simp [Nat.doubleFactorial]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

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

lemma packing5 : ∃ C : Set (EuclideanSpace ℝ (Fin 5)),
    IsSpherePacking 5 C ∧ Real.pi ^ 2 * Real.sqrt 2 / 30 ≤ upperDensity 5 C := by
  obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, s = Real.sqrt 2 ∧ s * s = 2 :=
    ⟨_, rfl, Real.mul_self_sqrt (by norm_num)⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 5) (Fin 5) ℝ,
      M = !![s, s, 0, 0, 0; 0, s, s, 0, 0; 0, 0, s, s, 0; 0, 0, 0, s, s;
        0, 0, 0, 0, 2 * s] := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 5) (Fin 5) ℤ,
      N = !![2, 1, 0, 0, 0; 1, 2, 1, 0, 0; 0, 1, 2, 1, 0; 0, 0, 1, 2, 2;
        0, 0, 0, 2, 4] := ⟨_, rfl⟩
  have hdet : M.det = 8 * s := by
    have htri : M.IsUpperTriangular := by
      intro i j hij
      subst hM
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rw [Matrix.det_of_isUpperTriangular htri, hM]
    simp [Fin.prod_univ_succ]
    linear_combination (2 * s * (s * s + 2)) * hs2
  have hG : ∀ i j, ∑ k, M i k * M j k = 2 * (N i j : ℝ) := by
    intro i j
    subst hM hN
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ] <;> linarith [hs2]
  have hD : ∀ i, (2 : ℤ) ∣ N i i := by
    intro i
    subst hN
    fin_cases i <;> simp
  obtain ⟨C, hC, h⟩ := exists_packing M N (by rw [hdet]; positivity) hG hD
  refine ⟨C, hC, ?_⟩
  rw [hdet, vol_ball5, abs_of_pos (by positivity)] at h
  calc Real.pi ^ 2 * Real.sqrt 2 / 30 = 8 * Real.pi ^ 2 / 15 / (8 * s) := by
        rw [← hs, eq_div_iff (by positivity)]
        linear_combination (4 / 15 * Real.pi ^ 2) * hs2
    _ ≤ _ := h

/-- Rounding to the grid inside the translated box loses at most 5/m at each endpoint. -/
lemma grid_transfer (δ L : ℝ) (m : ℕ) (hm : 6 ≤ m)
    (bound : ∀ F : Finset (EuclideanSpace ℝ (Fin 5)),
      (∀ y ∈ F, ∀ i, y i ∈ Set.Icc 0 L ∧ ∃ z : ℤ, y i = z / (m : ℝ)) →
      (∀ y ∈ F, ∀ w ∈ F, y ≠ w → 2 - 10/(m : ℝ) ≤ dist y w) →
      (F.card : ℝ) ≤ (Real.sqrt 2/16 + δ) * L^5)
    (G : Finset (EuclideanSpace ℝ (Fin 5))) (pack : IsSpherePacking 5 (G : Set _))
    (a : EuclideanSpace ℝ (Fin 5)) (box : ∀ x ∈ G, ∀ i, x i ∈ Set.Icc (a i) (a i+L)) :
    (G.card : ℝ) ≤ (Real.sqrt 2/16 + δ) * L^5 := by
  classical
  let E := EuclideanSpace ℝ (Fin 5)
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let q (x : E) : E := WithLp.toLp 2 (fun i => (⌊(m:ℝ)*(x i-a i)⌋ : ℝ)/(m:ℝ))
  have err (x : E) : dist (x-a) (q x) ≤ 5/(m:ℝ) := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc (∑ i, ‖(x-a-q x).ofLp i‖ ^ 2) ≤ ∑ _i : Fin 5, (1/(m:ℝ))^2 := by
           apply Finset.sum_le_sum
           intro i _
           change |x i-a i-(⌊(m:ℝ)*(x i-a i)⌋ : ℝ)/(m:ℝ)|^2 ≤ _
           rw [sq_abs]
           have lo : (⌊(m:ℝ)*(x i-a i)⌋ : ℝ)/(m:ℝ) ≤ x i-a i := (div_le_iff₀ hm').2 (by simpa [mul_comm] using Int.floor_le ((m:ℝ)*(x i-a i)))
           have hi : x i-a i-(⌊(m:ℝ)*(x i-a i)⌋ : ℝ)/(m:ℝ) ≤ 1/(m:ℝ) := by
             rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hm']
             linarith [Int.lt_floor_add_one ((m:ℝ)*(x i-a i)), mul_comm (x i-a i) (m:ℝ)]
           exact pow_le_pow_left₀ (sub_nonneg.mpr lo) hi 2
         _ ≤ _ := by simp; field_simp; norm_num
  have sep (x) (hx : x ∈ G) (y) (hy : y ∈ G) (hne : x ≠ y) :
      2-10/(m:ℝ) ≤ dist (q x) (q y) := by
    have h := dist_triangle (x-a) (q x) (y-a)
    have h' := dist_triangle (q x) (q y) (y-a)
    rw [dist_sub_right] at h
    rw [dist_comm (q y) (y-a)] at h'
    have chain : (2:ℝ) ≤ 5/(m:ℝ) + (dist (q x) (q y) + 5/(m:ℝ)) :=
      (pack x hx y hy hne).trans (h.trans (add_le_add (err x) (h'.trans (add_le_add le_rfl (err y)))))
    apply sub_le_iff_le_add.mpr
    convert chain using 1 <;> ring
  have inj : Set.InjOn q (G : Set _) := by
    intro x hx y hy he
    by_contra hne
    have h := sep x hx y hy hne
    rw [he, dist_self] at h
    have hpos : 10/(m:ℝ) < 2 := (div_lt_iff₀ hm').2 (by exact_mod_cast (show 10 < 2*m by omega))
    linarith
  rw [← Finset.card_image_of_injOn inj]
  apply bound
  · intro y hy i
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have hz : 0 ≤ ⌊(m:ℝ)*(x i-a i)⌋ := Int.floor_nonneg.mpr (mul_nonneg hm'.le
      (sub_nonneg.mpr (box x hx i).1))
    have hz' : 0 ≤ (⌊(m:ℝ)*(x i-a i)⌋ : ℝ) := by exact_mod_cast hz
    refine ⟨⟨div_nonneg hz' hm'.le, ?_⟩, _, rfl⟩
    change (⌊(m:ℝ)*(x i-a i)⌋ : ℝ)/(m:ℝ) ≤ L
    apply (div_le_iff₀ hm').2
    exact (Int.floor_le _).trans (by nlinarith [mul_nonneg hm'.le (sub_nonneg.mpr (box x hx i).2)])
  · intro y hy w hw hne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    exact sep x hx z hz (fun e => hne (congrArg q e))

lemma finite_truncation (C : Set (EuclideanSpace ℝ (Fin 5))) (hC : IsSpherePacking 5 C) (r : ℝ) :
    (C ∩ Metric.closedBall 0 r).Finite := by
  have ht : TotallyBounded (C ∩ Metric.closedBall 0 r) :=
    (isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin 5))) r).totallyBounded.subset Set.inter_subset_right
  obtain ⟨t, hts, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded ht 1 one_pos
  apply htf.subset
  intro x hx
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ t, dist x y < 1 := by simpa using hcov hx
  by_contra h
  have hne : x ≠ y := fun e => h (e ▸ hy)
  linarith [hC x hx.1 y (hts hy).1 hne]

lemma finite_window (C : Set (EuclideanSpace ℝ (Fin 5))) (hC : IsSpherePacking 5 C) (r : ℝ) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin 5)), (↑F : Set _) ⊆ C ∧ (↑F : Set _) ⊆ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 5))) (r+1) ∧
      (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball 0 r)).toReal ≤
        (F.card : ℝ) * (volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin 5))) 1)).toReal := by
  classical
  let h := finite_truncation C hC (r+1)
  let F := h.toFinset
  have hF : (F : Set _) = C ∩ Metric.closedBall 0 (r+1) := h.coe_toFinset
  refine ⟨F, hF ▸ Set.inter_subset_left, hF ▸ Set.inter_subset_right, ?_⟩
  have hs : ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball 0 r) ⊆ ⋃ x ∈ F, Metric.ball x 1 := by
    rintro y ⟨hy, hyr⟩
    simp only [Set.mem_iUnion, exists_prop] at hy ⊢
    obtain ⟨x,hx,hyx⟩ := hy
    refine ⟨x, ?_, hyx⟩
    change x ∈ (F : Set _)
    rw [hF]
    refine ⟨hx, ?_⟩
    have := dist_triangle_left x 0 y
    rw [Metric.mem_ball] at hyr hyx
    rw [Metric.mem_closedBall]
    linarith
  have hdis : (F : Set (EuclideanSpace ℝ (Fin 5))).PairwiseDisjoint (fun x : (EuclideanSpace ℝ (Fin 5)) => Metric.ball x (1:ℝ)) := by
    intro x hx y hy hxy
    apply Metric.ball_disjoint_ball
    simpa only [one_add_one_eq_two] using hC x (hF ▸ hx).1 y (hF ▸ hy).1 hxy
  have hm := measure_mono (μ := volume) hs
  rw [measure_biUnion_finset hdis (fun _ _ => measurableSet_ball)] at hm
  simp only [Measure.addHaar_ball_center volume, Finset.sum_const, nsmul_eq_mul] at hm
  simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono (ENNReal.mul_ne_top
    (by simp) measure_ball_lt_top.ne) hm

lemma upper_of_finite_counts
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ F : Finset (EuclideanSpace ℝ (Fin 5)),
      IsSpherePacking 5 (F : Set (EuclideanSpace ℝ (Fin 5))) →
      (F : Set (EuclideanSpace ℝ (Fin 5))) ⊆ Metric.closedBall 0 (r+1) →
      (F.card : ℝ) ≤ (Real.pi ^ 2 * Real.sqrt 2 / 30 + ε) * r ^ 5) :
    ∀ C, IsSpherePacking 5 C → upperDensity 5 C ≤ Real.pi ^ 2 * Real.sqrt 2 / 30 := by
  intro C hC
  refine le_of_forall_pos_le_add fun ε hε => ?_
  unfold upperDensity
  apply Filter.limsup_le_of_le
  · exact Filter.isCoboundedUnder_le_of_le _ (x := 0)
      (fun _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  filter_upwards [hc ε hε, eventually_gt_atTop (0:ℝ)] with r hcount hr
  obtain ⟨F, hFC, hFr, hV⟩ := finite_window C hC r
  have hpack : IsSpherePacking 5 (F : Set (EuclideanSpace ℝ (Fin 5))) :=
    fun x hx y hy => hC x (hFC hx) y (hFC hy)
  have hcard := hcount F hpack hFr
  have hball := Measure.addHaar_ball_of_pos volume (0 : (EuclideanSpace ℝ (Fin 5))) hr
  rw [hball, finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hunit : 0 < (volume (Metric.ball (0:(EuclideanSpace ℝ (Fin 5))) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  apply (div_le_iff₀ (by positivity)).2
  calc _ ≤ _ := hV
       _ ≤ _ := mul_le_mul_of_nonneg_right hcard hunit.le
       _ = _ := by ring


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a222069.main := by
  intro hc ha
  rw [mul_comm (Real.sqrt 2)]
  apply density_eq _ packing5
  apply upper_of_finite_counts
  intro ε hε
  let V := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1)).toReal
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  let δ := ε / (2 * V)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let k := Real.sqrt 2/16 + δ
  have hk : 0 < k := by dsimp [k]; positivity
  let η := ε / (2 * k)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨L,hL,m,hm,hgrid⟩ := hc δ hδ
  filter_upwards [ha L η hL hη, eventually_gt_atTop (0:ℝ)] with r hav hr
  intro F hF hFr
  obtain ⟨G,hGF,a,hbox,havg⟩ := hav F hFr
  have hG : IsSpherePacking 5 (G : Set _) := fun x hx y hy => hF x (hGF hx) y (hGF hy)
  have hn := grid_transfer δ L m hm hgrid G hG a hbox
  have hcancel : (V + η) * k = Real.pi ^ 2 * Real.sqrt 2 / 30 + ε := by
    have e1 : η * k = ε / 2 := by dsimp [η]; field_simp
    have e2 : V * δ = ε / 2 := by dsimp [δ]; field_simp
    rw [add_mul, e1]
    change V * (Real.sqrt 2/16 + δ) + _ = _
    rw [mul_add, e2]
    dsimp [V]
    rw [vol_ball5]
    ring
  apply le_of_mul_le_mul_right (a := L ^ 5) _ (by positivity)
  calc (F.card : ℝ) * L ^ 5 ≤ (V+η) * r ^ 5 * G.card := havg
    _ ≤ (V+η) * r ^ 5 * (k * L ^ 5) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = ((V+η)*k) * r ^ 5 * L ^ 5 := by ring
    _ = _ := by rw [hcancel]

end OMA.R_oeis_a222069_R1
