import OMAReductions.R_arxiv_2308_03925_R1

open MeasureTheory Filter
open scoped Pointwise Topology
open OMA.S_arxiv_2308_03925 (Ambient packingDensity)
open OMA.R_arxiv_2308_03925_R1 (finite_inter_closedBall_of_pairwise_sep)

namespace PeriodicCubes

-- Credit: @minimumnz https://github.com/lefttosolve2/open-math-agents/blob/8a02ae3ab936b1ab402b04c7f52a980a31356d7b/reductions/arxiv-2308.03925.R1.lean#L13 (via LTS Wiki)
private def cubeSet (t : ℝ) : Set Ambient :=
  {x | ∀ i : Fin 48, |x i| ≤ t / 2}

-- Credit: @minimumnz https://github.com/lefttosolve2/open-math-agents/blob/8a02ae3ab936b1ab402b04c7f52a980a31356d7b/reductions/arxiv-2308.03925.R1.lean#L16 (via LTS Wiki)
private def packedSet (X : Set Ambient) (r : ℝ) : Set Ambient :=
  ⋃ x ∈ X, Metric.closedBall x r

-- Credit: @minimumnz https://github.com/lefttosolve2/open-math-agents/blob/8a02ae3ab936b1ab402b04c7f52a980a31356d7b/reductions/arxiv-2308.03925.R1.lean#L19 (via LTS Wiki)
private noncomputable def densityRatio (X : Set Ambient) (r t : ℝ) : ℝ :=
  volume.real (packedSet X r ∩ cubeSet t) / volume.real (cubeSet t)

-- Credit: @minimumnz https://github.com/lefttosolve2/open-math-agents/blob/8a02ae3ab936b1ab402b04c7f52a980a31356d7b/reductions/arxiv-2308.03925.R1.lean#L30 (via LTS Wiki)
private lemma finrank_ambient : Module.finrank ℝ Ambient = 48 := by
  simp [Ambient]

-- Credit: @minimumnz https://github.com/lefttosolve2/open-math-agents/blob/8a02ae3ab936b1ab402b04c7f52a980a31356d7b/reductions/arxiv-2308.03925.R1.lean#L33 (via LTS Wiki)
private lemma coord_abs_le_norm (x : Ambient) (i : Fin 48) :
    |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le (p := 2) x i

-- Credit: @minimumnz https://github.com/lefttosolve2/open-math-agents/blob/8a02ae3ab936b1ab402b04c7f52a980a31356d7b/reductions/arxiv-2308.03925.R1.lean#L37 (via LTS Wiki)
private lemma norm_le_sum_coords (x : Ambient) :
    ‖x‖ ≤ ∑ i : Fin 48, |x i| := by
  rw [EuclideanSpace.norm_eq]
  have h0 : 0 ≤ ∑ i : Fin 48, |x i| :=
    Finset.sum_nonneg (fun i _ => abs_nonneg (x i))
  rw [← Real.sqrt_sq h0]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (∑ i : Fin 48, |x i|) ^ 2 =
      ∑ i : Fin 48, ∑ j : Fin 48, |x i| * |x j| := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
  rw [hsq]
  have hdiag : ∑ i : Fin 48, ‖x i‖ ^ 2 =
      ∑ i : Fin 48, ∑ j : Fin 48, (if j = i then |x i| * |x j| else 0) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [Real.norm_eq_abs, sq]
  rw [hdiag]
  refine Finset.sum_le_sum ?_
  intro i _
  refine Finset.sum_le_sum ?_
  intro j _
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

-- Credit: @minimumnz https://github.com/lefttosolve2/open-math-agents/blob/8a02ae3ab936b1ab402b04c7f52a980a31356d7b/reductions/arxiv-2308.03925.R1.lean#L65 (via LTS Wiki)
private lemma ball_half_subset_unitCube :
    Metric.ball (0 : Ambient) (1 / 2) ⊆ cubeSet 1 := by
  intro x hx i
  have hnorm : ‖x‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  exact le_of_lt (lt_of_le_of_lt (coord_abs_le_norm x i) hnorm)

-- Credit: @minimumnz https://github.com/lefttosolve2/open-math-agents/blob/8a02ae3ab936b1ab402b04c7f52a980a31356d7b/reductions/arxiv-2308.03925.R1.lean#L71 (via LTS Wiki)
private lemma cubeSet_subset_ball (t : ℝ) (_ht : 0 ≤ t) :
    cubeSet t ⊆ Metric.ball (0 : Ambient) (24 * t + 1) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  have hsum : ∑ i : Fin 48, |x i| ≤ ∑ _i : Fin 48, (t / 2) :=
    Finset.sum_le_sum (fun i _ => hx i)
  have hval : (∑ _i : Fin 48, (t / 2)) = 24 * t := by
    simp
    ring
  have hle := le_trans (norm_le_sum_coords x) (hval ▸ hsum)
  linarith

-- Credit: @minimumnz https://github.com/lefttosolve2/open-math-agents/blob/8a02ae3ab936b1ab402b04c7f52a980a31356d7b/reductions/arxiv-2308.03925.R1.lean#L83 (via LTS Wiki)
private lemma volume_cubeSet_ne_top (t : ℝ) :
    volume (cubeSet t) ≠ ⊤ := by
  by_cases ht : 0 ≤ t
  · exact ne_of_lt (lt_of_le_of_lt (measure_mono (cubeSet_subset_ball t ht)) measure_ball_lt_top)
  · have hempty : cubeSet t = ∅ := by
      ext x
      simp only [cubeSet, Set.mem_empty_iff_false, iff_false]
      intro hall
      have h0 : |x 0| ≤ t / 2 := hall 0
      have habs : 0 ≤ |x 0| := abs_nonneg _
      linarith
    simp [hempty]

-- Credit: @minimumnz https://github.com/lefttosolve2/open-math-agents/blob/8a02ae3ab936b1ab402b04c7f52a980a31356d7b/reductions/arxiv-2308.03925.R1.lean#L101 (via LTS Wiki)
private lemma cubeSet_eq_smul_unitCube {t : ℝ} (ht : 0 < t) :
    cubeSet t = t • cubeSet 1 := by
  ext x
  constructor
  · intro hx
    refine ⟨t⁻¹ • x, ?_, smul_inv_smul₀ (ne_of_gt ht) x⟩
    intro i
    have hxi : |(t⁻¹ • x) i| = t⁻¹ * |x i| := by
      change |t⁻¹ * x i| = t⁻¹ * |x i|
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht)]
    rw [hxi]
    have h1 := mul_le_mul_of_nonneg_left (hx i) (le_of_lt (inv_pos.mpr ht))
    have h2 : t⁻¹ * (t / 2) = 1 / 2 := by
      field_simp [ne_of_gt ht]
    linarith
  · rintro ⟨y, hy, rfl⟩ i
    have hyi : |(t • y) i| = t * |y i| := by
      change |t * y i| = t * |y i|
      rw [abs_mul, abs_of_pos ht]
    rw [hyi]
    have h1 := mul_le_mul_of_nonneg_left (hy i) (le_of_lt ht)
    linarith

-- Credit: @minimumnz https://github.com/lefttosolve2/open-math-agents/blob/8a02ae3ab936b1ab402b04c7f52a980a31356d7b/reductions/arxiv-2308.03925.R1.lean#L124 (via LTS Wiki)
private lemma volume_real_unitCube_pos :
    0 < volume.real (cubeSet 1) := by
  have hball_ne_zero : volume (Metric.ball (0 : Ambient) (1 / 2)) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hcube_ne_zero : volume (cubeSet 1) ≠ 0 :=
    fun h0 => hball_ne_zero (measure_mono_null ball_half_subset_unitCube h0)
  rw [measureReal_def]
  exact ENNReal.toReal_pos hcube_ne_zero (volume_cubeSet_ne_top 1)

-- Credit: @minimumnz https://github.com/lefttosolve2/open-math-agents/blob/8a02ae3ab936b1ab402b04c7f52a980a31356d7b/reductions/arxiv-2308.03925.R1.lean#L133 (via LTS Wiki)
private lemma volume_real_smul (c : ℝ) (hc : 0 ≤ c) (S : Set Ambient) :
    volume.real (c • S) = c ^ (Module.finrank ℝ Ambient) * volume.real S := by
  simp only [measureReal_def, Measure.addHaar_smul]
  rw [abs_of_nonneg (pow_nonneg hc _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hc _)]

-- Credit: @minimumnz https://github.com/lefttosolve2/open-math-agents/blob/8a02ae3ab936b1ab402b04c7f52a980a31356d7b/reductions/arxiv-2308.03925.R1.lean#L139 (via LTS Wiki)
private lemma volume_real_cubeSet {t : ℝ} (ht : 0 < t) :
    volume.real (cubeSet t) = t ^ (Module.finrank ℝ Ambient) * volume.real (cubeSet 1) := by
  rw [cubeSet_eq_smul_unitCube ht, volume_real_smul t (le_of_lt ht)]

-- Credit: @minimumnz https://github.com/lefttosolve2/open-math-agents/blob/8a02ae3ab936b1ab402b04c7f52a980a31356d7b/reductions/arxiv-2308.03925.R1.lean#L189 (via LTS Wiki)
private lemma densityRatio_nonneg (X : Set Ambient) (r t : ℝ) :
    0 ≤ densityRatio X r t :=
  div_nonneg measureReal_nonneg measureReal_nonneg

private lemma ratio_le (X : Set Ambient) (r t : ℝ) : densityRatio X r t ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono Set.inter_subset_right (volume_cubeSet_ne_top t))
    measureReal_nonneg

private noncomputable def shift (T : ℝ) (z : Fin 48 → ℤ) : Ambient :=
  WithLp.toLp 2 fun i => T * z i

private def copies (A : Set Ambient) (T : ℝ) : Set Ambient :=
  {x | ∃ a ∈ A, ∃ z, x = a + shift T z}

private lemma periodic (A : Set Ambient) (T : ℝ) (y : Ambient) (hy : y ∈ copies A T)
    (i : Fin 48) :
    y + T • EuclideanSpace.single i (1 : ℝ) ∈ copies A T ∧
    y - T • EuclideanSpace.single i (1 : ℝ) ∈ copies A T := by
  obtain ⟨a, ha, z, rfl⟩ := hy
  constructor
  · refine ⟨a, ha, fun j => z j + if j = i then 1 else 0, ?_⟩
    ext j
    change a j + T * z j + T * (EuclideanSpace.single i (1 : ℝ)) j =
      a j + T * ((z j + if j = i then 1 else 0 : ℤ) : ℝ)
    rw [EuclideanSpace.single, PiLp.single_apply]
    split <;> push_cast <;> ring
  · refine ⟨a, ha, fun j => z j - if j = i then 1 else 0, ?_⟩
    ext j
    change a j + T * z j - T * (EuclideanSpace.single i (1 : ℝ)) j =
      a j + T * ((z j - if j = i then 1 else 0 : ℤ) : ℝ)
    rw [EuclideanSpace.single, PiLp.single_apply]
    split <;> push_cast <;> ring

private lemma gap {a b : Ambient} {s T : ℝ} (ha : a ∈ cubeSet s) (hb : b ∈ cubeSet s)
    (hT : 0 < T) {z w : Fin 48 → ℤ} (hne : z ≠ w) :
    T - s ≤ dist (a + shift T z) (b + shift T w) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rw [dist_eq_norm]
  apply le_trans _ (coord_abs_le_norm _ i)
  change T - s ≤ |a i + T * z i - (b i + T * w i)|
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp (ha i)
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp (hb i)
  rcases lt_or_gt_of_ne hi with h|h
  · apply le_trans _ (neg_le_abs _)
    have hh : (z i : ℝ) + 1 ≤ w i := by exact_mod_cast Int.add_one_le_of_lt h
    linarith [mul_le_mul_of_nonneg_left hh hT.le]
  · apply le_trans _ (le_abs_self _)
    have hh : (w i : ℝ) + 1 ≤ z i := by exact_mod_cast Int.add_one_le_of_lt h
    linarith [mul_le_mul_of_nonneg_left hh hT.le]

private lemma measurable_cube (t : ℝ) : MeasurableSet (cubeSet t) := by
  unfold cubeSet
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 48 => ℝ) i).abs continuous_const).measurableSet

private abbrev Grid (n : ℕ) := Fin 48 → Fin (2*n+1)

private def offset {n : ℕ} (k : Grid n) (i : Fin 48) : ℤ := (k i).val - (n : ℤ)

private lemma block {A : Set Ambient} (hA : A.Finite) {r t T : ℝ}
    (hT : 0 < T) (ht : t < T) (n : ℕ) :
    volume.real (packedSet A r ∩ cubeSet t) / volume.real (cubeSet T) ≤
      densityRatio (copies A T) r ((2*(n : ℝ)+1)*T) := by
  classical
  let S := packedSet A r ∩ cubeSet t
  let B := packedSet (copies A T) r ∩ cubeSet ((2*(n : ℝ)+1)*T)
  let v := fun k : Grid n => shift T (offset k)
  let F := fun k : Grid n => (fun x => x - v k) ⁻¹' S
  have hm : MeasurableSet S :=
    (hA.measurableSet_biUnion (fun a _ => measurableSet_closedBall)).inter (measurable_cube t)
  have hB : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_cubeSet_ne_top _) (measure_mono Set.inter_subset_right)
  have sub : ∀ k, F k ⊆ B := by
    intro k x hx
    change x - v k ∈ S at hx
    constructor
    · obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx.1
      refine Set.mem_iUnion₂.mpr ⟨a + v k, ⟨a, ha, offset k, rfl⟩, ?_⟩
      rw [Metric.mem_closedBall, ← dist_sub_right x (a + v k) (v k), add_sub_cancel_right]
      exact hxa
    · intro i
      have hi := hx.2 i
      change |x i - T * (offset k i : ℝ)| ≤ t / 2 at hi
      have lo : -(n : ℝ) ≤ offset k i := by
        exact_mod_cast (show -(n : ℤ) ≤ offset k i by unfold offset; omega)
      have up : (offset k i : ℝ) ≤ n := by
        exact_mod_cast (show offset k i ≤ (n : ℤ) by unfold offset; omega)
      rw [abs_le] at hi ⊢
      constructor <;> linarith [mul_le_mul_of_nonneg_left lo hT.le,
        mul_le_mul_of_nonneg_left up hT.le]
  have hd : Pairwise (fun k l => Disjoint (F k) (F l)) := by
    intro k l hkl
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    change x - v k ∈ S at hx
    change x - v l ∈ S at hy
    have ne : offset k ≠ offset l := by
      intro h
      apply hkl
      funext i
      apply Fin.ext
      have e := congrFun h i
      unfold offset at e
      omega
    have g := gap hx.2 hy.2 hT ne
    change T - t ≤ dist (x - v k + v k) (x - v l + v l) at g
    simp only [sub_add_cancel, dist_self] at g
    linarith
  have bound : volume.real (⋃ k, F k) ≤ volume.real B :=
    measureReal_mono (Set.iUnion_subset sub) hB
  rw [measureReal_iUnion_fintype hd
    (fun k => hm.preimage (measurable_id.sub measurable_const))
    (fun k => ne_top_of_le_ne_top hB (measure_mono (sub k)))] at bound
  have eq : ∀ k, volume.real (F k) = volume.real S :=
    fun k => (measurePreserving_sub_right volume (v k)).measureReal_preimage hm.nullMeasurableSet
  simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Grid,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] at bound
  let c := 2*(n : ℝ)+1
  have hc : 0 < c := by unfold c; positivity
  have scale : volume.real (cubeSet (c*T)) = c^48 * volume.real (cubeSet T) := by
    rw [volume_real_cubeSet (mul_pos hc hT), volume_real_cubeSet hT, finrank_ambient,
      mul_pow, mul_assoc]
  change volume.real S / volume.real (cubeSet T) ≤ volume.real B / volume.real (cubeSet (c*T))
  rw [scale, ← mul_div_mul_left (volume.real S) _ (pow_ne_zero 48 hc.ne')]
  exact div_le_div_of_nonneg_right bound (mul_nonneg (pow_nonneg hc.le _) measureReal_nonneg)

private lemma block_limit {A : Set Ambient} (hA : A.Finite) {r t T : ℝ}
    (hT : 0 < T) (ht : t < T) :
    volume.real (packedSet A r ∩ cubeSet t) / volume.real (cubeSet T) ≤
      packingDensity (copies A T) r := by
  change _ ≤ limsup (densityRatio (copies A T) r) atTop
  refine le_limsup_of_frequently_le ?_ ⟨1, eventually_map.mpr (Eventually.of_forall (ratio_le _ _))⟩
  rw [frequently_atTop]
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt (b / T)
  exact ⟨_, (div_le_iff₀ hT).mp (by linarith [Nat.cast_nonneg (α := ℝ) n] :
    b / T ≤ 2*(n : ℝ)+1), block hA hT ht n⟩

private lemma retained {X : Set Ambient} {r t : ℝ} :
    packedSet X r ∩ cubeSet t ⊆ packedSet (X ∩ cubeSet (t+2*r)) r ∩ cubeSet t := by
  rintro x ⟨hx, hxt⟩
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
  refine ⟨Set.mem_iUnion₂.mpr ⟨a, ⟨ha, ?_⟩, hxa⟩, hxt⟩
  intro i
  have h : |x i - a i| ≤ r :=
    (coord_abs_le_norm (x-a) i).trans (by rw [← dist_eq_norm]; exact hxa)
  rw [abs_le] at h ⊢
  constructor <;> linarith [abs_le.mp (hxt i)]

private lemma scale_ratio (S : Set Ambient) {t T : ℝ} (ht : 0 < t) (hT : 0 < T) :
    volume.real S / volume.real (cubeSet t) * (t/T)^48 =
      volume.real S / volume.real (cubeSet T) := by
  rw [volume_real_cubeSet ht, volume_real_cubeSet hT, finrank_ambient, div_pow,
    div_mul_div_comm, mul_assoc, mul_comm (volume.real (cubeSet 1)), mul_comm (volume.real S),
    mul_div_mul_left _ _ (pow_ne_zero 48 ht.ne')]

private lemma choose_side (X : Set Ambient) (r ε : ℝ) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ packingDensity X r ≤ densityRatio X r t * (t/(t+4*r))^48 + ε := by
  have lim : Tendsto (fun t : ℝ => (1 - 4*r/(t+4*r))^48) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := 4*r)).div_atTop
      (tendsto_atTop_add_const_right atTop (4*r) tendsto_id)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h).pow 48
  have ev := lim.eventually (lt_mem_nhds (show 1 - ε/2 < 1 by linarith))
  have fr : ∃ᶠ t in atTop, packingDensity X r - ε/2 < densityRatio X r t :=
    frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop (densityRatio_nonneg X r))
      (show packingDensity X r - ε/2 < packingDensity X r by linarith)
  obtain ⟨t, h, hlim, ht, hp⟩ := (fr.and_eventually
    (ev.and ((eventually_gt_atTop 0).and (eventually_gt_atTop (-(4*r)))))).exists
  have eq : t / (t+4*r) = 1 - 4*r/(t+4*r) := by
    have hn : t+4*r ≠ 0 := by linarith
    apply eq_sub_of_add_eq
    rw [← add_div, div_self hn]
  refine ⟨t, ht, ?_⟩
  rw [eq]
  change 1 - ε/2 < (1 - 4*r/(t+4*r))^48 at hlim
  linarith [mul_le_mul_of_nonneg_left hlim.le (densityRatio_nonneg X r t),
    mul_le_mul_of_nonneg_right (ratio_le X r t) he.le]

end PeriodicCubes

open PeriodicCubes

theorem OMA.solution : OMA.R_arxiv_2308_03925_R1.H1 := by
  intro X hX ε he
  let r := Real.sqrt 6 / 2
  have hr : 0 < r := by unfold r; positivity
  have h2 : 2*r = Real.sqrt 6 := by unfold r; ring
  obtain ⟨t, ht, h⟩ := choose_side X r ε he
  let A := X ∩ cubeSet (t+2*r)
  let T := t+4*r
  have hT : 0 < T := by unfold T; positivity
  have hA : A.Finite := by
    apply (finite_inter_closedBall_of_pairwise_sep hr (X := X) (by rw [h2]; exact hX)
      (24*(t+2*r)+1)).subset
    exact Set.inter_subset_inter_right X ((cubeSet_subset_ball _ (by positivity)).trans
      Metric.ball_subset_closedBall)
  refine ⟨copies A T, T, hT, periodic A T, ?_, ?_⟩
  · rintro _ ⟨a, ha, z, rfl⟩ _ ⟨b, hb, w, rfl⟩ hne
    by_cases hz : z = w
    · subst w
      rw [dist_add_right]
      exact hX ha.1 hb.1 (fun e => hne (by rw [e]))
    · exact le_trans (by unfold T; linarith : Real.sqrt 6 ≤ T - (t+2*r))
        (gap ha.2 hb.2 hT hz)
  · apply h.trans
    apply add_le_add_left
    unfold densityRatio
    rw [scale_ratio _ ht hT]
    refine le_trans ?_ (block_limit (r := r) (t := t) hA hT (by unfold T; linarith))
    exact div_le_div_of_nonneg_right (measureReal_mono retained
      (ne_top_of_le_ne_top (volume_cubeSet_ne_top t) (measure_mono Set.inter_subset_right)))
      measureReal_nonneg
