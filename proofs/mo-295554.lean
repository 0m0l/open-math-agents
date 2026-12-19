import OMAStatements.S_mo_295554

namespace OMA.S_mo_295554.Aux

open Filter Topology Metric

/-! ### Generic facts -/

lemma not_tb_of_not_compact {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : X →L[ℝ] Y) (hT : ¬ IsCompactOperator T) :
    ¬ TotallyBounded (T '' closedBall (0 : X) 1) := by
  intro h
  apply hT
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (T : X →ₗ[ℝ] Y) one_pos).2 ?_
  exact h.closure.isCompact_of_isClosed isClosed_closure

/-- A non-compact operator moves some pair of points of the unit ball far apart while a given
finite-rank map keeps them close. -/
lemma gh {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : X →L[ℝ] Y) (hT : ¬ IsCompactOperator T) :
    ∃ δ > 0, ∀ (ι : Type) [Fintype ι] (φ : X →L[ℝ] (ι → ℝ)) (ε : ℝ), 0 < ε →
      ∃ u : X, ‖u‖ ≤ 2 ∧ δ ≤ ‖T u‖ ∧ ‖φ u‖ < ε := by
  have hTB := not_tb_of_not_compact T hT
  obtain ⟨δ, hδ, hcov⟩ : ∃ δ > 0, ∀ t : Set Y, t.Finite →
      ¬ (T '' closedBall (0 : X) 1 ⊆ ⋃ y ∈ t, ball y δ) := by
    by_contra hcon
    apply hTB
    refine Metric.totallyBounded_iff.2 fun ε hε => ?_
    by_contra hne
    exact hcon ⟨ε, hε, fun t ht hsub => hne ⟨t, ht, hsub⟩⟩
  refine ⟨δ, hδ, fun ι _ φ ε hε => ?_⟩
  have hb : Bornology.IsBounded (φ '' closedBall (0 : X) 1) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖φ‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 := φ.le_opNorm x
    have hx' : ‖x‖ ≤ 1 := by simpa using hx
    nlinarith [norm_nonneg φ]
  have hφ : TotallyBounded (φ '' closedBall (0 : X) 1) :=
    hb.isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨t, hts, htf, hcovt⟩ := Metric.finite_approx_of_totallyBounded hφ ε hε
  obtain ⟨t', ht'B, ht'f, hcov'⟩ :=
    (Set.exists_subset_image_finite_and
      (p := fun t => φ '' closedBall (0 : X) 1 ⊆ ⋃ y ∈ t, ball y ε)).1 ⟨t, hts, htf, hcovt⟩
  have hnot := hcov (T '' t') (ht'f.image _)
  rw [Set.not_subset] at hnot
  obtain ⟨_, ⟨x, hxB, rfl⟩, hx⟩ := hnot
  have hx2 : ∀ x'' ∈ t', δ ≤ ‖T x - T x''‖ := by
    intro x'' hx''
    by_contra hlt
    push_neg at hlt
    exact hx (Set.mem_biUnion (Set.mem_image_of_mem T hx'')
      (by rw [mem_ball, dist_eq_norm]; exact hlt))
  have hφx : φ x ∈ ⋃ y ∈ φ '' t', ball y ε := hcov' ⟨x, hxB, rfl⟩
  obtain ⟨_, ⟨x', hx't, rfl⟩, hxx'⟩ := Set.mem_iUnion₂.1 hφx
  refine ⟨x - x', ?_, ?_, ?_⟩
  · have h1 : ‖x‖ ≤ 1 := by simpa using hxB
    have h2 : ‖x'‖ ≤ 1 := by simpa using ht'B hx't
    linarith [norm_sub_le x x']
  · rw [map_sub]
    exact hx2 x' hx't
  · rw [mem_ball, dist_eq_norm] at hxx'
    rw [map_sub]
    exact hxx'

/-- Compact operators are strictly singular. -/
lemma ss_of_compact {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (hT : IsCompactOperator T) : StrictlySingular T := by
  intro M hM hinf hbd
  obtain ⟨c, hc, hb⟩ := hbd
  apply hinf
  haveI : CompleteSpace M := hM.completeSpace_coe
  let f : M →L[ℝ] Y := T.comp M.subtypeL
  have hanti : AntilipschitzWith ⟨c⁻¹, inv_nonneg.2 hc.le⟩ f := by
    refine f.antilipschitz_of_bound fun x => ?_
    show ‖x‖ ≤ c⁻¹ * ‖T x‖
    have h1 : c * ‖x‖ ≤ ‖T x‖ := hb x x.2
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    linarith
  have hui : IsUniformInducing f := hanti.isUniformInducing f.uniformContinuous
  have hK : IsCompact (closure (T '' closedBall (0 : X) 1)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := (T : X →ₗ[ℝ] Y)) hT 1
  have hTB : TotallyBounded (f ⁻¹' closure (T '' closedBall (0 : X) 1)) :=
    totallyBounded_preimage hui hK.totallyBounded
  apply FiniteDimensional.of_isCompact_closedBall₀ ℝ one_pos
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closedBall
  refine hTB.subset ?_
  intro x hx
  apply subset_closure
  refine ⟨(x : X), ?_, rfl⟩
  have : ‖x‖ ≤ 1 := by simpa using hx
  simpa using this

/-- Compact operators are strictly cosingular. -/
lemma scs_of_compact {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : X →L[ℝ] Y) (hT : IsCompactOperator T) : StrictlyCosingular T := by
  intro N hN hinf hsurj
  apply hinf
  haveI : IsClosed (N : Set Y) := hN
  let S : X →L[ℝ] Y ⧸ N := N.mkQL.comp T
  have hS : IsCompactOperator S := hT.clm_comp N.mkQL
  have hSs : Function.Surjective S := hsurj
  have hopen := S.isOpenMap hSs
  obtain ⟨K, hK, hKn⟩ := hS
  have hK0 : K ∈ 𝓝 (0 : Y ⧸ N) := by
    have := hopen.image_mem_nhds hKn
    rw [map_zero] at this
    exact Filter.mem_of_superset this (Set.image_preimage_subset _ _)
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1 hK0
  exact FiniteDimensional.of_isCompact_closedBall₀ ℝ (half_pos hr)
    (hK.of_isClosed_subset isClosed_closedBall
      ((closedBall_subset_ball (half_lt_self hr)).trans hrK))

/-- An operator with approximate preimages of controlled norm is onto. -/
lemma surj_of_approx {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ z : F, ∃ x : E, ‖x‖ ≤ C * ‖z‖ ∧ ‖A x - z‖ ≤ ‖z‖ / 2) : Function.Surjective A := by
  choose g hg1 hg2 using h
  intro z
  obtain ⟨zs, hz0, hzs⟩ : ∃ zs : ℕ → F, zs 0 = z ∧ ∀ n, zs (n + 1) = zs n - A (g (zs n)) :=
    ⟨fun n => Nat.rec (motive := fun _ => F) z (fun _ w => w - A (g w)) n, rfl, fun n => rfl⟩
  have hbound : ∀ n, ‖zs n‖ ≤ ‖z‖ * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp [hz0]
    | succ n ih =>
      rw [hzs, norm_sub_rev, pow_succ]
      calc ‖A (g (zs n)) - zs n‖ ≤ ‖zs n‖ / 2 := hg2 _
        _ ≤ ‖z‖ * (1 / 2) ^ n / 2 := by linarith
        _ = ‖z‖ * ((1 / 2) ^ n * (1 / 2)) := by ring
  have hxs : ∀ n, ‖g (zs n)‖ ≤ C * ‖z‖ * (1 / 2) ^ n := by
    intro n
    calc ‖g (zs n)‖ ≤ C * ‖zs n‖ := hg1 _
      _ ≤ C * (‖z‖ * (1 / 2) ^ n) := mul_le_mul_of_nonneg_left (hbound n) hC
      _ = C * ‖z‖ * (1 / 2) ^ n := by ring
  have hsum : Summable (fun n => g (zs n)) :=
    Summable.of_norm_bounded (summable_geometric_two.mul_left (C * ‖z‖)) hxs
  refine ⟨∑' n, g (zs n), ?_⟩
  have h1 : HasSum (fun n => A (g (zs n))) (A (∑' n, g (zs n))) := hsum.hasSum.mapL A
  have hpart : ∀ N, ∑ n ∈ Finset.range N, A (g (zs n)) = z - zs N := by
    intro N
    induction N with
    | zero => simp [hz0]
    | succ N ih => rw [Finset.sum_range_succ, ih, hzs]; abel
  have hz : Tendsto zs atTop (𝓝 0) := by
    apply squeeze_zero_norm hbound
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ‖z‖
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range N, A (g (zs n))) atTop (𝓝 z) := by
    simp_rw [hpart]
    have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => z) atTop (𝓝 z)).sub hz
    simpa using this
  exact tendsto_nhds_unique h1.tendsto_sum_nat h2

/-- Finitely many norm-one functionals almost norm a finite-dimensional subspace. -/
lemma norming {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (E : Submodule ℝ Y) [FiniteDimensional ℝ E] (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset (Y →L[ℝ] ℝ), (∀ f ∈ S, ‖f‖ ≤ 1) ∧ ∀ e ∈ E, ∃ f ∈ S, (1 - ε) * ‖e‖ ≤ f e := by
  classical
  let K : Set Y := (Subtype.val : E → Y) '' sphere (0 : E) 1
  have hK : IsCompact K := (isCompact_sphere 0 1).image continuous_subtype_val
  let U : {f : Y →L[ℝ] ℝ // ‖f‖ ≤ 1} → Set Y := fun f => {y | 1 - ε < f.1 y}
  have hU : ∀ i, IsOpen (U i) := fun i => isOpen_lt continuous_const i.1.continuous
  have hcover : K ⊆ ⋃ i, U i := by
    rintro _ ⟨y, hy, rfl⟩
    have hy1 : ‖(y : Y)‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    obtain ⟨g, hg1, hgy⟩ := exists_dual_vector ℝ (y : Y) (by rw [hy1]; norm_num)
    refine Set.mem_iUnion.2 ⟨⟨g, hg1.le⟩, ?_⟩
    show 1 - ε < g y
    have hgy1 : g (y : Y) = 1 := by rw [hgy, hy1] <;> simp
    rw [hgy1]
    linarith
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hcover
  refine ⟨insert 0 (t.image Subtype.val), ?_, ?_⟩
  · intro f hf
    rw [Finset.mem_insert, Finset.mem_image] at hf
    rcases hf with rfl | ⟨i, -, rfl⟩
    · simp
    · exact i.2
  · intro e he
    by_cases he0 : e = 0
    · exact ⟨0, Finset.mem_insert_self _ _, by simp [he0]⟩
    have hpos : 0 < ‖e‖ := norm_pos_iff.2 he0
    have hne : ‖e‖ ≠ 0 := hpos.ne'
    have hmem : ‖e‖⁻¹ • e ∈ K := by
      refine ⟨⟨‖e‖⁻¹ • e, E.smul_mem _ he⟩, ?_, rfl⟩
      have : ‖‖e‖⁻¹ • e‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
      rw [mem_sphere_zero_iff_norm]
      exact this
    obtain ⟨i, hi, hiU⟩ := Set.mem_iUnion₂.1 (ht hmem)
    refine ⟨i.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi), ?_⟩
    have h1 : 1 - ε < ‖e‖⁻¹ * i.1 e := by
      have : 1 - ε < i.1 (‖e‖⁻¹ • e) := hiU
      rwa [map_smul, smul_eq_mul] at this
    have h2 := mul_lt_mul_of_pos_left h1 hpos
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h2
    linarith

/-- Mazur's lemma for a weakly null sequence bounded away from zero. -/
lemma mazur {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (w : ℕ → Y) (η : ℝ) (hη : 0 < η) (hw : ∀ j, η ≤ ‖w j‖)
    (hweak : ∀ f : Y →L[ℝ] ℝ, Tendsto (fun j => f (w j)) atTop (𝓝 0))
    (E : Submodule ℝ Y) [FiniteDimensional ℝ E] (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n, N ≤ n ∧ ∀ e ∈ E, ∀ t : ℝ, (1 - ε) * ‖e‖ ≤ ‖e + t • w n‖ := by
  obtain ⟨S, hS1, hSE⟩ := norming E (ε / 2) (by positivity)
  have hpos : 0 < ε * η / 4 := by positivity
  have hev : ∀ᶠ j in atTop, N ≤ j ∧ ∀ f ∈ S, |f (w j)| < ε * η / 4 := by
    refine (eventually_ge_atTop N).and ?_
    rw [Filter.eventually_all_finset]
    intro f _
    filter_upwards [Metric.tendsto_nhds.1 (hweak f) _ hpos] with j hj
    simpa [Real.dist_eq] using hj
  obtain ⟨n, hnN, hn⟩ := hev.exists
  refine ⟨n, hnN, fun e he t => ?_⟩
  obtain ⟨f, hfS, hfe⟩ := hSE e he
  have hf1 := hS1 f hfS
  have hfw := hn f hfS
  have hwn := hw n
  have hεe : 0 ≤ ε * ‖e‖ := mul_nonneg hε.le (norm_nonneg e)
  by_cases ht : 2 * ‖e‖ ≤ |t| * η
  · have h1 : ‖t • w n‖ ≤ ‖e + t • w n‖ + ‖e‖ := by
      calc ‖t • w n‖ = ‖(e + t • w n) - e‖ := by rw [add_sub_cancel_left]
        _ ≤ _ := norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs] at h1
    have : |t| * η ≤ |t| * ‖w n‖ := mul_le_mul_of_nonneg_left hwn (abs_nonneg t)
    nlinarith
  · push_neg at ht
    have h2 : f (e + t • w n) ≤ ‖e + t • w n‖ := by
      calc f (e + t • w n) ≤ |f (e + t • w n)| := le_abs_self _
        _ = ‖f (e + t • w n)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f‖ * ‖e + t • w n‖ := f.le_opNorm _
        _ ≤ 1 * ‖e + t • w n‖ := by gcongr
        _ = _ := one_mul _
    rw [map_add, map_smul, smul_eq_mul] at h2
    have h3 : |t * f (w n)| ≤ ε * ‖e‖ / 2 := by
      rw [abs_mul]
      calc |t| * |f (w n)| ≤ |t| * (ε * η / 4) := mul_le_mul_of_nonneg_left hfw.le (abs_nonneg t)
        _ = (|t| * η) * (ε / 4) := by ring
        _ ≤ (2 * ‖e‖) * (ε / 4) := mul_le_mul_of_nonneg_right ht.le (by positivity)
        _ = ε * ‖e‖ / 2 := by ring
    have h4 := neg_abs_le (t * f (w n))
    nlinarith

/-- The recursion that picks a basic subsequence. -/
def stAux (g : ℕ → ℕ → Finset ℕ → ℕ) : ℕ → Finset ℕ × ℕ
  | 0 => (∅, 0)
  | k + 1 => (insert (g k (stAux g k).2 (stAux g k).1) (stAux g k).1,
      g k (stAux g k).2 (stAux g k).1 + 1)

/-- A weakly null sequence bounded away from zero has a basic subsequence. -/
lemma basic_subseq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (w : ℕ → Y) (η : ℝ) (hη : 0 < η) (hw : ∀ j, η ≤ ‖w j‖)
    (hweak : ∀ f : Y →L[ℝ] ℝ, Tendsto (fun j => f (w j)) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ (m : ℕ) (a : ℕ → ℝ) (k : ℕ), k < m →
      |a k| * η ≤ 4 * ‖∑ i ∈ Finset.range m, a i • w (n i)‖ := by
  classical
  have H : ∀ (k N : ℕ) (s : Finset ℕ), ∃ n, N ≤ n ∧
      ∀ e ∈ Submodule.span ℝ (w '' (s : Set ℕ)), ∀ t : ℝ,
        (1 - (1 / 2 : ℝ) ^ (k + 2)) * ‖e‖ ≤ ‖e + t • w n‖ := by
    intro k N s
    haveI : FiniteDimensional ℝ (Submodule.span ℝ (w '' (s : Set ℕ))) :=
      FiniteDimensional.span_of_finite ℝ (s.finite_toSet.image w)
    exact mazur w η hη hw hweak _ _ (by positivity) N
  choose g hgN hg using H
  obtain ⟨n, hn⟩ : ∃ n : ℕ → ℕ, ∀ k, n k = g k (stAux g k).2 (stAux g k).1 := ⟨_, fun k => rfl⟩
  have hst1 : ∀ k, (stAux g k).1 = (Finset.range k).image n := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show insert (g k (stAux g k).2 (stAux g k).1) (stAux g k).1 = _
      rw [← hn, ih, Finset.range_add_one, Finset.image_insert]
  have hst2 : ∀ k, (stAux g (k + 1)).2 = n k + 1 := fun k => by rw [hn]; rfl
  have hmono : StrictMono n := by
    apply strictMono_nat_of_lt_succ
    intro k
    have := hgN (k + 1) (stAux g (k + 1)).2 (stAux g (k + 1)).1
    rw [← hn (k + 1)] at this
    rw [hst2] at this
    omega
  refine ⟨n, hmono, fun m a k hkm => ?_⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Y, ∀ j, P j = ∑ i ∈ Finset.range j, a i • w (n i) :=
    ⟨_, fun j => rfl⟩
  have hPsucc : ∀ j, P (j + 1) = P j + a j • w (n j) := fun j => by
    rw [hP, hP, Finset.sum_range_succ]
  have hPmem : ∀ j, P j ∈ Submodule.span ℝ (w '' ((stAux g j).1 : Set ℕ)) := by
    intro j
    rw [hst1, hP]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨n i, Finset.mem_coe.2 (Finset.mem_image_of_mem n hi), rfl⟩
  have hstep : ∀ j, (1 - (1 / 2 : ℝ) ^ (j + 2)) * ‖P j‖ ≤ ‖P (j + 1)‖ := by
    intro j
    rw [hPsucc, hn j]
    exact hg j _ _ (P j) (hPmem j) (a j)
  have hchain : ∀ k j, k ≤ j → (1 / 2 + (1 / 2 : ℝ) ^ (j + 1)) * ‖P k‖ ≤ ‖P j‖ := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base =>
      have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 2 := by norm_num
      nlinarith [norm_nonneg (P k)]
    | succ j hkj ih =>
      have h1 := hstep j
      have hq0 : (0 : ℝ) ≤ (1 / 2) ^ (j + 2) := by positivity
      have hq1 : (1 / 2 : ℝ) ^ (j + 2) ≤ 1 / 4 := by
        calc (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 4 := by norm_num
      have hrel : (1 / 2 : ℝ) ^ (j + 1) = 2 * (1 / 2) ^ (j + 2) := by ring
      rw [hrel] at ih
      have e1 : (1 - (1 / 2 : ℝ) ^ (j + 2)) * ((1 / 2 + 2 * (1 / 2) ^ (j + 2)) * ‖P k‖)
          ≤ (1 - (1 / 2 : ℝ) ^ (j + 2)) * ‖P j‖ :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have e2 : 0 ≤ (1 / 2 : ℝ) ^ (j + 2) * (1 / 2 - 2 * (1 / 2) ^ (j + 2)) * ‖P k‖ :=
        mul_nonneg (mul_nonneg hq0 (by linarith)) (norm_nonneg _)
      have hfin : (1 / 2 : ℝ) ^ (j + 1 + 1) = (1 / 2) ^ (j + 2) := rfl
      rw [hfin]
      nlinarith
  have hk1 : ‖P k‖ ≤ 2 * ‖P m‖ := by
    have := hchain k m hkm.le
    have : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) * ‖P k‖ := by positivity
    nlinarith
  have hk2 : ‖P (k + 1)‖ ≤ 2 * ‖P m‖ := by
    have := hchain (k + 1) m hkm
    have : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) * ‖P (k + 1)‖ := by positivity
    nlinarith
  have hdiff : |a k| * ‖w (n k)‖ ≤ ‖P (k + 1)‖ + ‖P k‖ := by
    have : a k • w (n k) = P (k + 1) - P k := by rw [hPsucc]; abel
    rw [← Real.norm_eq_abs, ← norm_smul, this]
    exact norm_sub_le _ _
  have hwk := hw (n k)
  have : |a k| * η ≤ |a k| * ‖w (n k)‖ := mul_le_mul_of_nonneg_left hwk (abs_nonneg _)
  rw [← hP m]
  linarith

end OMA.S_mo_295554.Aux

namespace OMA.S_mo_295554.Aux

open Filter Topology Metric

/-! ### The space `l_1(Γ)` -/

section L1

lemma l1_hasSum {Γ : Type*} (f : lp (fun _ : Γ => ℝ) 1) : HasSum (fun i => |f i|) ‖f‖ := by
  have := lp.hasSum_norm (p := 1) (by simp) f
  simpa [Real.norm_eq_abs] using this

lemma l1_sum_le {Γ : Type*} (f : lp (fun _ : Γ => ℝ) 1) (s : Finset Γ) :
    ∑ i ∈ s, |f i| ≤ ‖f‖ :=
  sum_le_hasSum s (fun i _ => abs_nonneg _) (l1_hasSum f)

lemma l1_tail {Γ : Type*} (f : lp (fun _ : Γ => ℝ) 1) (ε : ℝ) (hε : 0 < ε) (F : Finset Γ) :
    ∃ G : Finset Γ, F ⊆ G ∧ ‖f‖ - ε ≤ ∑ i ∈ G, |f i| := by
  have h : Tendsto (fun s : Finset Γ => ∑ i ∈ s, |f i|) atTop (𝓝 ‖f‖) := l1_hasSum f
  obtain ⟨G, hG1, hG2⟩ :=
    ((h.eventually_const_lt (by linarith : ‖f‖ - ε < ‖f‖)).and (eventually_ge_atTop F)).exists
  exact ⟨G, hG2, hG1.le⟩

lemma sg_mul (x : ℝ) : (if 0 ≤ x then (1 : ℝ) else -1) * x = |x| := by
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]; ring

lemma abs_sg (x : ℝ) : |(if 0 ≤ x then (1 : ℝ) else -1)| = 1 := by
  split_ifs <;> simp

lemma lp_not_fd (Γ : Type*) [Infinite Γ] : ¬ FiniteDimensional ℝ (lp (fun _ : Γ => ℝ) 1) := by
  classical
  intro hfd
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℝ)
    (M := lp (fun _ : Γ => ℝ) 1) (fun i : Γ => lp.single 1 i (1 : ℝ))
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (lp.evalCLM ℝ (fun _ : Γ => ℝ) 1 i) hg
  rw [map_sum, map_zero] at h
  have h' : ∀ j ∈ s, lp.evalCLM ℝ (fun _ : Γ => ℝ) 1 i (g j • lp.single 1 j (1 : ℝ)) =
      if i = j then g j else 0 := by
    intro j _
    rw [map_smul]
    show g j • (lp.single 1 j (1 : ℝ) : lp (fun _ : Γ => ℝ) 1) i = _
    rw [lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h', Finset.sum_ite_eq] at h
  simpa [hi] using h

lemma lp_not_iso {Γ : Type*} (hΓ : ∀ f : Γ → (ℕ → ℝ), ¬ Function.Injective f) :
    IsEmpty (lp (fun _ : Γ => ℝ) 1 ≃L[ℝ] lp (fun _ : ℕ => ℝ) 1) := by
  classical
  refine ⟨fun e => hΓ (fun i => ⇑(e (lp.single 1 i (1 : ℝ)))) ?_⟩
  intro i j hij
  have h1 : e (lp.single 1 i (1 : ℝ)) = e (lp.single 1 j 1) := lp.ext hij
  have h2 := congrArg (fun f : lp (fun _ : Γ => ℝ) 1 => f i) (e.injective h1)
  by_contra hne
  simp [hne] at h2

/-- The heart of property II for `l_1(Γ)`: a gliding hump makes `P ∘ T` onto `l_1`. -/
lemma l1_core {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Γ : Type*}
    (T : X →L[ℝ] lp (fun _ : Γ => ℝ) 1) (δ : ℝ) (hδ : 0 < δ) (u : ℕ → X) (E : ℕ → Finset Γ)
    (hu : ∀ j, ‖u j‖ ≤ 2)
    (hE : ∀ l j, l ≠ j → Disjoint (E l) (E j))
    (hm : ∀ j, ‖T (u j)‖ - δ / 4 ≤ ∑ i ∈ E j, |T (u j) i|)
    (hδu : ∀ j, δ ≤ ‖T (u j)‖) : ¬ StrictlyCosingular T := by
  classical
  obtain ⟨mm, hmm_def⟩ : ∃ mm : ℕ → ℝ, ∀ j, mm j = ∑ i ∈ E j, |T (u j) i| := ⟨_, fun j => rfl⟩
  have hmm : ∀ j, 3 * δ / 4 ≤ mm j := fun j => by
    have := hm j; have := hδu j; rw [hmm_def]; linarith
  have hmm_pos : ∀ j, 0 < mm j := fun j => by have := hmm j; linarith
  have hinv : ∀ j, (mm j)⁻¹ ≤ 4 / (3 * δ) := by
    intro j
    calc (mm j)⁻¹ = 1 / mm j := (one_div _).symm
      _ ≤ 1 / (3 * δ / 4) := one_div_le_one_div_of_le (by positivity) (hmm j)
      _ = 4 / (3 * δ) := one_div_div _ _
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → lp (fun _ : Γ => ℝ) 1 → ℝ, ∀ j y,
      ψ j y = (mm j)⁻¹ * ∑ i ∈ E j, (if 0 ≤ T (u j) i then (1 : ℝ) else -1) * y i :=
    ⟨_, fun j y => rfl⟩
  have hψadd : ∀ j y z, ψ j (y + z) = ψ j y + ψ j z := by
    intro j y z
    simp only [hψ, lp.coeFn_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hψsmul : ∀ j (r : ℝ) y, ψ j (r • y) = r * ψ j y := by
    intro j r y
    simp only [hψ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hψbound : ∀ j y, |ψ j y| ≤ 4 / (3 * δ) * ∑ i ∈ E j, |y i| := by
    intro j y
    rw [hψ, abs_mul, abs_inv, abs_of_pos (hmm_pos j)]
    have hs : |∑ i ∈ E j, (if 0 ≤ T (u j) i then (1 : ℝ) else -1) * y i| ≤ ∑ i ∈ E j, |y i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_sg, one_mul]
    calc (mm j)⁻¹ * |∑ i ∈ E j, (if 0 ≤ T (u j) i then (1 : ℝ) else -1) * y i|
        ≤ (mm j)⁻¹ * ∑ i ∈ E j, |y i| :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (hmm_pos j).le)
      _ ≤ 4 / (3 * δ) * ∑ i ∈ E j, |y i| :=
          mul_le_mul_of_nonneg_right (hinv j) (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hψself : ∀ j, ψ j (T (u j)) = 1 := by
    intro j
    rw [hψ]
    have : ∑ i ∈ E j, (if 0 ≤ T (u j) i then (1 : ℝ) else -1) * T (u j) i = mm j := by
      rw [hmm_def]
      exact Finset.sum_congr rfl fun i _ => sg_mul _
    rw [this, inv_mul_cancel₀ (hmm_pos j).ne']
  have hbiU : ∀ (L : Finset ℕ) (y : lp (fun _ : Γ => ℝ) 1),
      ∑ l ∈ L, ∑ i ∈ E l, |y i| = ∑ i ∈ L.biUnion E, |y i| := fun L y =>
    (Finset.sum_biUnion (fun l _ l' _ hne => hE l l' hne)).symm
  have hPsum : ∀ (L : Finset ℕ) (y : lp (fun _ : Γ => ℝ) 1),
      ∑ l ∈ L, |ψ l y| ≤ 4 / (3 * δ) * ‖y‖ := by
    intro L y
    calc ∑ l ∈ L, |ψ l y| ≤ ∑ l ∈ L, 4 / (3 * δ) * ∑ i ∈ E l, |y i| :=
          Finset.sum_le_sum fun l _ => hψbound l y
      _ = 4 / (3 * δ) * ∑ i ∈ L.biUnion E, |y i| := by rw [← Finset.mul_sum, hbiU]
      _ ≤ 4 / (3 * δ) * ‖y‖ := mul_le_mul_of_nonneg_left (l1_sum_le y _) (by positivity)
  have hmem : ∀ y : lp (fun _ : Γ => ℝ) 1, Memℓp (fun l => ψ l y) 1 := by
    intro y
    apply memℓp_gen
    have : Summable (fun l => |ψ l y|) :=
      summable_of_sum_le (fun l => abs_nonneg _) (fun L => hPsum L y)
    simpa [Real.norm_eq_abs] using this
  let PL : lp (fun _ : Γ => ℝ) 1 →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 1 :=
    { toFun := fun y => ⟨fun l => ψ l y, hmem y⟩
      map_add' := fun y z => lp.ext (funext fun l => by
        show ψ l (y + z) = ψ l y + ψ l z
        exact hψadd l y z)
      map_smul' := fun r y => lp.ext (funext fun l => by
        show ψ l (r • y) = r * ψ l y
        exact hψsmul l r y) }
  have hPLbound : ∀ y, ‖PL y‖ ≤ 4 / (3 * δ) * ‖y‖ := by
    intro y
    apply lp.norm_le_of_forall_sum_le (by simp) (by positivity)
    intro L
    show ∑ l ∈ L, ‖ψ l y‖ ^ (1 : ENNReal).toReal ≤ (4 / (3 * δ) * ‖y‖) ^ (1 : ENNReal).toReal
    simpa [Real.norm_eq_abs] using hPsum L y
  obtain ⟨P, hP⟩ : ∃ P : lp (fun _ : Γ => ℝ) 1 →L[ℝ] lp (fun _ : ℕ => ℝ) 1,
      ∀ y l, P y l = ψ l y := ⟨PL.mkContinuous (4 / (3 * δ)) hPLbound, fun y l => rfl⟩
  -- `P (T (u j))` is within `1/3` of the `j`-th unit vector
  have hr : ∀ j, ‖P (T (u j)) - lp.single 1 j (1 : ℝ)‖ ≤ 1 / 3 := by
    intro j
    apply lp.norm_le_of_forall_sum_le (by simp) (by norm_num)
    intro L
    have hcoord : ∀ l, ‖(P (T (u j)) - lp.single 1 j (1 : ℝ) : lp (fun _ : ℕ => ℝ) 1) l‖ ^
        (1 : ENNReal).toReal
        = |ψ l (T (u j)) - (if l = j then 1 else 0)| := by
      intro l
      rw [lp.coeFn_sub, Pi.sub_apply, hP, lp.single_apply, Pi.single_apply, Real.norm_eq_abs]
      simp
    simp_rw [hcoord]
    have hj0 : |ψ j (T (u j)) - (if j = j then 1 else 0)| = 0 := by
      rw [if_pos rfl, hψself, sub_self, abs_zero]
    rw [← Finset.sum_erase L hj0]
    set U := (L.erase j).biUnion E with hU
    have hdisj : Disjoint U (E j) := by
      rw [hU, Finset.disjoint_biUnion_left]
      intro l hl
      exact hE l j (Finset.ne_of_mem_erase hl)
    have hUle : ∑ i ∈ U, |T (u j) i| ≤ δ / 4 := by
      have h1 := l1_sum_le (T (u j)) (U ∪ E j)
      rw [Finset.sum_union hdisj] at h1
      have h2 := hm j
      linarith
    have hfin : (1 / 3 : ℝ) ^ (1 : ENNReal).toReal = 1 / 3 := by simp
    rw [hfin]
    calc ∑ l ∈ L.erase j, |ψ l (T (u j)) - (if l = j then 1 else 0)|
        ≤ ∑ l ∈ L.erase j, 4 / (3 * δ) * ∑ i ∈ E l, |T (u j) i| := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [if_neg (Finset.ne_of_mem_erase hl), sub_zero]
          exact hψbound l _
      _ = 4 / (3 * δ) * ∑ i ∈ U, |T (u j) i| := by rw [← Finset.mul_sum, hbiU]
      _ ≤ 4 / (3 * δ) * (δ / 4) := mul_le_mul_of_nonneg_left hUle (by positivity)
      _ = 1 / 3 := by field_simp
  -- approximate preimages for `P ∘ T`
  have happrox : ∀ b : lp (fun _ : ℕ => ℝ) 1, ∃ x : X,
      ‖x‖ ≤ 2 * ‖b‖ ∧ ‖(P.comp T) x - b‖ ≤ ‖b‖ / 2 := by
    intro b
    have hb := l1_hasSum b
    have hsum : Summable (fun l => b l • u l) := by
      refine Summable.of_norm_bounded (hb.summable.mul_left 2) fun l => ?_
      rw [norm_smul, Real.norm_eq_abs]
      have := hu l
      have := abs_nonneg (b l)
      nlinarith
    refine ⟨∑' l, b l • u l, ?_, ?_⟩
    · refine hsum.hasSum.norm_le_of_bounded (hb.mul_left 2) fun l => ?_
      rw [norm_smul, Real.norm_eq_abs]
      have := hu l
      have := abs_nonneg (b l)
      nlinarith
    · have h1 : HasSum (fun l => b l • (P.comp T) (u l)) ((P.comp T) (∑' l, b l • u l)) := by
        have := hsum.hasSum.mapL (P.comp T)
        simpa only [map_smul] using this
      have e : (fun l => b l • (lp.single 1 l (1 : ℝ) : lp (fun _ : ℕ => ℝ) 1)) =
          fun l => (lp.single 1 l (b l) : lp (fun _ : ℕ => ℝ) 1) := by
        funext l
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      have h2 : HasSum (fun l => b l • (lp.single 1 l (1 : ℝ) : lp (fun _ : ℕ => ℝ) 1)) b := by
        rw [e]
        exact lp.hasSum_single (p := 1) (by simp) b
      have h3 := h1.sub h2
      have h4 : HasSum (fun l => |b l| / 3) (‖b‖ / 3) := hb.div_const 3
      have h5 := h3.norm_le_of_bounded h4 fun l => by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        have := hr l
        calc |b l| * ‖(P.comp T) (u l) - lp.single 1 l 1‖ ≤ |b l| * (1 / 3) :=
              mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = |b l| / 3 := by ring
      linarith [norm_nonneg b]
  have hAs : Function.Surjective (P.comp T) := surj_of_approx (P.comp T) 2 (by norm_num) happrox
  have hPs : Function.Surjective P := fun z => by
    obtain ⟨x, hx⟩ := hAs z
    exact ⟨T x, hx⟩
  intro hscs
  refine hscs (LinearMap.ker (P : lp (fun _ : Γ => ℝ) 1 →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 1))
    P.isClosed_ker ?_ ?_
  · intro hfd
    have e := (P : lp (fun _ : Γ => ℝ) 1 →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 1).quotKerEquivOfSurjective hPs
    exact lp_not_fd ℕ (LinearEquiv.finiteDimensional e)
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨x, hx⟩ := hAs (P y)
    refine ⟨x, ?_⟩
    show Submodule.Quotient.mk (T x) = Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub]
    have : P (T x) = P y := hx
    simp [this]

/-- Property II for `l_1(Γ)`: a non-compact operator into it is not strictly cosingular. -/
lemma l1_not_scs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Γ : Type} (T : X →L[ℝ] lp (fun _ : Γ => ℝ) 1) (hT : ¬ IsCompactOperator T) :
    ¬ StrictlyCosingular T := by
  classical
  obtain ⟨δ, hδ, hgh⟩ := gh T hT
  have hstep : ∀ F : Finset Γ, ∃ u : X, ∃ G : Finset Γ, F ⊆ G ∧ ‖u‖ ≤ 2 ∧ δ ≤ ‖T u‖ ∧
      ∑ i ∈ F, |T u i| ≤ δ / 8 ∧ ‖T u‖ - δ / 8 ≤ ∑ i ∈ G, |T u i| := by
    intro F
    let φ : X →L[ℝ] (F → ℝ) :=
      ContinuousLinearMap.pi fun i : F => (lp.evalCLM ℝ (fun _ : Γ => ℝ) 1 (i : Γ)).comp T
    obtain ⟨u, hu2, huδ, huφ⟩ := hgh F φ (δ / 8 / (F.card + 1)) (by positivity)
    obtain ⟨G, hFG, hG⟩ := l1_tail (T u) (δ / 8) (by positivity) F
    refine ⟨u, G, hFG, hu2, huδ, ?_, hG⟩
    have hi : ∀ i ∈ F, |T u i| ≤ δ / 8 / (F.card + 1) := by
      intro i hi
      have h1 := norm_le_pi_norm (φ u) ⟨i, hi⟩
      have h2 : ‖φ u ⟨i, hi⟩‖ = |T u i| := Real.norm_eq_abs _
      linarith
    calc ∑ i ∈ F, |T u i| ≤ ∑ i ∈ F, δ / 8 / (F.card + 1) := Finset.sum_le_sum hi
      _ = F.card * (δ / 8 / (F.card + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ δ / 8 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ F.card := by positivity
        nlinarith
  choose U G hFG hU2 hUδ hUF hUG using hstep
  obtain ⟨F, hF0, hFs⟩ : ∃ F : ℕ → Finset Γ, F 0 = ∅ ∧ ∀ j, F (j + 1) = G (F j) :=
    ⟨fun j => G^[j] ∅, rfl, fun j => Function.iterate_succ_apply' G j ∅⟩
  have hFmono : Monotone F := monotone_nat_of_le_succ fun j => by rw [hFs]; exact hFG _
  apply l1_core T δ hδ (fun j => U (F j)) (fun j => F (j + 1) \ F j)
  · exact fun j => hU2 _
  · have key : ∀ l j, l < j → Disjoint (F (l + 1) \ F l) (F (j + 1) \ F j) := by
      intro l j hlj
      rw [Finset.disjoint_left]
      intro i hil hij
      have h1 : i ∈ F j := hFmono (Nat.succ_le_of_lt hlj) (Finset.mem_sdiff.1 hil).1
      exact (Finset.mem_sdiff.1 hij).2 h1
    intro l j hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key l j h
    · exact (key j l h).symm
  · intro j
    have h1 := hUG (F j)
    have h2 := hUF (F j)
    have h3 := Finset.sum_sdiff (hFG (F j)) (f := fun i => |T (U (F j)) i|)
    rw [hFs j]
    linarith
  · exact fun j => hUδ _

end L1

end OMA.S_mo_295554.Aux

namespace OMA.S_mo_295554.Aux

open Filter Topology Metric

/-! ### The space `c_0(Γ)` -/

section C0

variable {Γ : Type*} [TopologicalSpace Γ] [DiscreteTopology Γ]

lemma c0_apply_le (x : ZeroAtInftyContinuousMap Γ ℝ) (i : Γ) : |x i| ≤ ‖x‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, ← Real.norm_eq_abs]
  exact x.toBCF.norm_coe_le_norm i

lemma c0_norm_le (x : ZeroAtInftyContinuousMap Γ ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, |x i| ≤ C) : ‖x‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 fun i => by
    rw [Real.norm_eq_abs]
    exact h i

/-- Evaluation at a point, as a continuous linear functional on `c_0(Γ)`. -/
noncomputable def ev0 (i : Γ) : ZeroAtInftyContinuousMap Γ ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun x => by
      show ‖x i‖ ≤ 1 * ‖x‖
      rw [one_mul, Real.norm_eq_abs]
      exact c0_apply_le x i)

lemma ev0_apply (i : Γ) (x : ZeroAtInftyContinuousMap Γ ℝ) : ev0 i x = x i := rfl

lemma c0_finite (x : ZeroAtInftyContinuousMap Γ ℝ) (ε : ℝ) (hε : 0 < ε) :
    {i | ε ≤ |x i|}.Finite := by
  have h := ZeroAtInftyContinuousMapClass.zero_at_infty x
  rw [cocompact_eq_cofinite] at h
  have := (Metric.tendsto_nhds.1 h) ε hε
  rw [Filter.eventually_cofinite] at this
  simpa [Real.dist_eq, not_lt] using this

/-- The unit vector at `i` in `c_0(Γ)`. -/
noncomputable def delta0 [DecidableEq Γ] (i : Γ) : ZeroAtInftyContinuousMap Γ ℝ where
  toFun j := if j = i then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_singleton i).subset ?_
    intro j hj
    by_contra hji
    have hne : j ≠ i := fun h => hji (Set.mem_singleton_iff.2 h)
    exact hj (by simp [hne])

lemma delta0_apply [DecidableEq Γ] (i j : Γ) : delta0 i j = if j = i then 1 else 0 := rfl

lemma c0_not_fd [Infinite Γ] : ¬ FiniteDimensional ℝ (ZeroAtInftyContinuousMap Γ ℝ) := by
  classical
  intro hfd
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℝ)
    (M := ZeroAtInftyContinuousMap Γ ℝ) (fun i : Γ => delta0 i)
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (ev0 i) hg
  rw [map_sum, map_zero] at h
  have h' : ∀ j ∈ s, ev0 i (g j • delta0 j) = if i = j then g j else 0 := by
    intro j _
    rw [map_smul, ev0_apply, delta0_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h', Finset.sum_ite_eq] at h
  simpa [hi] using h

lemma c0_not_iso (hΓ : ∀ f : Γ → (ℕ → ℝ), ¬ Function.Injective f) :
    IsEmpty (ZeroAtInftyContinuousMap Γ ℝ ≃L[ℝ] ZeroAtInftyContinuousMap ℕ ℝ) := by
  classical
  refine ⟨fun e => hΓ (fun i => ⇑(e (delta0 i))) ?_⟩
  intro i j hij
  have h1 : e (delta0 i) = e (delta0 j) := DFunLike.coe_injective hij
  have h2 := congrArg (fun f : ZeroAtInftyContinuousMap Γ ℝ => f i) (e.injective h1)
  by_contra hne
  simp [delta0_apply, hne] at h2

/-- The heart of property I for `c_0(Γ)`. -/
lemma c0_core {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : ZeroAtInftyContinuousMap Γ ℝ →L[ℝ] Y) (δ : ℝ) (hδ : 0 < δ)
    (u : ℕ → ZeroAtInftyContinuousMap Γ ℝ) (D : ℕ → Finset Γ) (ε : ℕ → ℝ)
    (hu2 : ∀ j, ‖u j‖ ≤ 2) (huδ : ∀ j, δ ≤ ‖T (u j)‖)
    (hD : ∀ j i, i ∉ D j → |u j i| ≤ ε j)
    (hDdisj : ∀ l j, l ≠ j → Disjoint (D l) (D j))
    (hεs : ∀ s : Finset ℕ, ∑ j ∈ s, ε j ≤ 1) (hε0 : ∀ j, 0 ≤ ε j) :
    ¬ StrictlySingular T := by
  classical
  -- the `u j` are almost disjoint
  have h3 : ∀ (s : Finset ℕ) (i : Γ), ∑ j ∈ s, |u j i| ≤ 3 := by
    intro s i
    have hcard : (s.filter (fun j => i ∈ D j)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      rw [Finset.mem_filter] at ha hb
      exact Finset.disjoint_left.1 (hDdisj a b hab) ha.2 hb.2
    have hle : ∀ j ∈ s, |u j i| ≤ ε j + (if i ∈ D j then 2 else 0) := by
      intro j _
      split_ifs with h
      · have := (c0_apply_le (u j) i).trans (hu2 j)
        linarith [hε0 j]
      · simpa using hD j i h
    calc ∑ j ∈ s, |u j i| ≤ ∑ j ∈ s, (ε j + (if i ∈ D j then 2 else 0)) := Finset.sum_le_sum hle
      _ = ∑ j ∈ s, ε j + ∑ j ∈ s, (if i ∈ D j then (2 : ℝ) else 0) := Finset.sum_add_distrib
      _ = ∑ j ∈ s, ε j + (s.filter (fun j => i ∈ D j)).card * 2 := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      _ ≤ 1 + 1 * 2 := by
          have hc : ((s.filter (fun j => i ∈ D j)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
          have := hεs s
          nlinarith
      _ = 3 := by norm_num
  -- the images `T (u j)` form a weakly null sequence
  have hweak : ∀ f : Y →L[ℝ] ℝ, Tendsto (fun j => f (T (u j))) atTop (𝓝 0) := by
    intro f
    have hbd : ∀ N, ∑ j ∈ Finset.range N, |f (T (u j))| ≤ ‖f‖ * ‖T‖ * 3 := by
      intro N
      obtain ⟨x, hx⟩ : ∃ x : ZeroAtInftyContinuousMap Γ ℝ,
          x = ∑ j ∈ Finset.range N, (if 0 ≤ f (T (u j)) then (1 : ℝ) else -1) • u j :=
        ⟨_, rfl⟩
      have hxi : ∀ i, x i = ∑ j ∈ Finset.range N,
          (if 0 ≤ f (T (u j)) then (1 : ℝ) else -1) * u j i := by
        intro i
        rw [← ev0_apply, hx, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, ev0_apply, smul_eq_mul]
      have hxn : ‖x‖ ≤ 3 := by
        apply c0_norm_le x 3 (by norm_num)
        intro i
        rw [hxi]
        calc |∑ j ∈ Finset.range N, (if 0 ≤ f (T (u j)) then (1 : ℝ) else -1) * u j i|
            ≤ ∑ j ∈ Finset.range N, |(if 0 ≤ f (T (u j)) then (1 : ℝ) else -1) * u j i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.range N, |u j i| := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [abs_mul, abs_sg, one_mul]
          _ ≤ 3 := h3 _ i
      have hfx : f (T x) = ∑ j ∈ Finset.range N, |f (T (u j))| := by
        rw [hx, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, smul_eq_mul, sg_mul]
      calc ∑ j ∈ Finset.range N, |f (T (u j))| = f (T x) := hfx.symm
        _ ≤ |f (T x)| := le_abs_self _
        _ = ‖f (T x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f‖ * ‖T x‖ := f.le_opNorm _
        _ ≤ ‖f‖ * (‖T‖ * ‖x‖) := by gcongr; exact T.le_opNorm x
        _ ≤ ‖f‖ * (‖T‖ * 3) := by gcongr
        _ = ‖f‖ * ‖T‖ * 3 := by ring
    have hs : Summable (fun j => |f (T (u j))|) :=
      summable_of_sum_range_le (fun j => abs_nonneg _) hbd
    exact squeeze_zero_norm (fun j => le_of_eq (Real.norm_eq_abs _)) hs.tendsto_atTop_zero
  obtain ⟨n, hn, hbasic⟩ := basic_subseq (fun j => T (u j)) δ hδ huδ hweak
  -- the bound on finite combinations
  have hspan : ∀ c : ℕ →₀ ℝ, (∀ k, |c k| * δ ≤ 4 * ‖T (c.sum fun k a => a • u (n k))‖) ∧
      δ / 12 * ‖c.sum fun k a => a • u (n k)‖ ≤ ‖T (c.sum fun k a => a • u (n k))‖ := by
    intro c
    obtain ⟨m, hm⟩ : ∃ m, c.support ⊆ Finset.range m :=
      ⟨c.support.sup id + 1, fun k hk =>
        Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))⟩
    have hx : (c.sum fun k a => a • u (n k)) = ∑ k ∈ Finset.range m, c k • u (n k) := by
      rw [Finsupp.sum]
      exact Finset.sum_subset hm fun k _ hk => by rw [Finsupp.notMem_support_iff.1 hk, zero_smul]
    obtain ⟨x, hxdef⟩ : ∃ x, x = c.sum fun k a => a • u (n k) := ⟨_, rfl⟩
    rw [← hxdef]
    rw [← hxdef] at hx
    have hTx : T x = ∑ k ∈ Finset.range m, c k • T (u (n k)) := by
      rw [hx, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
    have hk : ∀ k, |c k| * δ ≤ 4 * ‖T x‖ := by
      intro k
      by_cases hkm : k < m
      · rw [hTx]; exact hbasic m c k hkm
      · have : c k = 0 := Finsupp.notMem_support_iff.1 fun h => hkm (Finset.mem_range.1 (hm h))
        rw [this, abs_zero, zero_mul]
        positivity
    refine ⟨hk, ?_⟩
    have hck : ∀ k, |c k| ≤ 4 / δ * ‖T x‖ := fun k => by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith [hk k]
    have hxn : ‖x‖ ≤ 12 / δ * ‖T x‖ := by
      apply c0_norm_le x _ (by positivity)
      intro i
      have hxi : x i = ∑ k ∈ Finset.range m, c k * u (n k) i := by
        rw [← ev0_apply, hx, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, ev0_apply, smul_eq_mul]
      rw [hxi]
      have himg : ∑ k ∈ Finset.range m, |u (n k) i| =
          ∑ j ∈ (Finset.range m).image n, |u j i| :=
        (Finset.sum_image (f := fun j => |u j i|) (g := n)
          (fun a _ b _ h => hn.injective h)).symm
      calc |∑ k ∈ Finset.range m, c k * u (n k) i|
          ≤ ∑ k ∈ Finset.range m, |c k * u (n k) i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range m, |c k| * |u (n k) i| :=
            Finset.sum_congr rfl fun k _ => abs_mul _ _
        _ ≤ ∑ k ∈ Finset.range m, 4 / δ * ‖T x‖ * |u (n k) i| :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hck k) (abs_nonneg _)
        _ = 4 / δ * ‖T x‖ * ∑ k ∈ Finset.range m, |u (n k) i| := by rw [Finset.mul_sum]
        _ ≤ 4 / δ * ‖T x‖ * 3 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [himg]
            exact h3 _ i
        _ = 12 / δ * ‖T x‖ := by ring
    calc δ / 12 * ‖x‖ ≤ δ / 12 * (12 / δ * ‖T x‖) :=
          mul_le_mul_of_nonneg_left hxn (by positivity)
      _ = ‖T x‖ := by field_simp
  intro hss
  apply hss (Submodule.span ℝ (Set.range fun k => u (n k))).topologicalClosure
    (Submodule.isClosed_topologicalClosure _)
  · intro hfd
    have hli : LinearIndependent ℝ (fun k => u (n k)) := by
      rw [linearIndependent_iff]
      intro c hc
      simp only [Finsupp.linearCombination_apply] at hc
      ext k
      have h1 := (hspan c).1 k
      rw [hc, map_zero, norm_zero, mul_zero] at h1
      have h2 : |c k| * δ ≥ 0 := by positivity
      have h3 : |c k| = 0 := by
        by_contra hne
        have : 0 < |c k| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
        have : 0 < |c k| * δ := mul_pos this hδ
        linarith
      simpa using h3
    let S := (Submodule.span ℝ (Set.range fun k => u (n k))).topologicalClosure
    let v : ℕ → S := fun k => ⟨u (n k), Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨k, rfl⟩)⟩
    have hv : LinearIndependent ℝ v := LinearIndependent.of_comp S.subtype hli
    exact Module.Finite.not_linearIndependent_of_infinite v hv
  · refine ⟨δ / 12, by positivity, fun x hx => ?_⟩
    have hcl : ((Submodule.span ℝ (Set.range fun k => u (n k))).topologicalClosure :
        Set (ZeroAtInftyContinuousMap Γ ℝ)) ⊆ {x | δ / 12 * ‖x‖ ≤ ‖T x‖} := by
      rw [Submodule.topologicalClosure_coe]
      apply closure_minimal
      · intro x hx
        obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
        exact (hspan c).2
      · exact isClosed_le (continuous_const.mul continuous_norm)
          (continuous_norm.comp T.continuous)
    exact hcl hx

/-- Property I for `c_0(Γ)`: a non-compact operator from it is not strictly singular. -/
lemma c0_not_ss {Γ : Type} [TopologicalSpace Γ] [DiscreteTopology Γ]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : ZeroAtInftyContinuousMap Γ ℝ →L[ℝ] Y) (hT : ¬ IsCompactOperator T) :
    ¬ StrictlySingular T := by
  classical
  obtain ⟨δ, hδ, hgh⟩ := gh T hT
  have hstep : ∀ (F : Finset Γ) (j : ℕ), ∃ u : ZeroAtInftyContinuousMap Γ ℝ,
      ‖u‖ ≤ 2 ∧ δ ≤ ‖T u‖ ∧ ∀ i ∈ F, |u i| < 1 / 2 / 2 ^ j := by
    intro F j
    let φ : ZeroAtInftyContinuousMap Γ ℝ →L[ℝ] (F → ℝ) :=
      ContinuousLinearMap.pi fun i : F => ev0 (i : Γ)
    obtain ⟨u, hu2, huδ, huφ⟩ := hgh F φ (1 / 2 / 2 ^ j) (by positivity)
    refine ⟨u, hu2, huδ, fun i hi => ?_⟩
    have h1 := norm_le_pi_norm (φ u) ⟨i, hi⟩
    have h2 : ‖φ u ⟨i, hi⟩‖ = |u i| := Real.norm_eq_abs _
    linarith
  choose U hU2 hUδ hUF using hstep
  have hfin : ∀ F j, {i | 1 / 2 / 2 ^ j ≤ |U F j i|}.Finite := fun F j =>
    c0_finite _ _ (by positivity)
  obtain ⟨F, hF0, hFs⟩ : ∃ F : ℕ → Finset Γ, F 0 = ∅ ∧
      ∀ j, F (j + 1) = F j ∪ (hfin (F j) j).toFinset :=
    ⟨fun j => Nat.rec (motive := fun _ => Finset Γ) ∅
      (fun j Fj => Fj ∪ (hfin Fj j).toFinset) j, rfl, fun j => rfl⟩
  have hFmono : Monotone F := monotone_nat_of_le_succ fun j => by
    rw [hFs]; exact Finset.subset_union_left
  apply c0_core T δ hδ (fun j => U (F j) j) (fun j => (hfin (F j) j).toFinset)
    (fun j => 1 / 2 / 2 ^ j)
  · exact fun j => hU2 _ _
  · exact fun j => hUδ _ _
  · intro j i hi
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hi
    exact hi.le
  · have key : ∀ l j, l < j →
        Disjoint (hfin (F l) l).toFinset (hfin (F j) j).toFinset := by
      intro l j hlj
      rw [Finset.disjoint_left]
      intro i hil hij
      have h1 : i ∈ F j := by
        apply hFmono (Nat.succ_le_of_lt hlj)
        rw [hFs]
        exact Finset.mem_union_right _ hil
      have h2 := hUF (F j) j i h1
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hij
      linarith
    intro l j hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key l j h
    · exact (key j l h).symm
  · intro s
    exact sum_le_hasSum s (fun j _ => by positivity) (hasSum_geometric_two' 1)
  · intro j
    positivity

end C0

lemma big_not_inj : ∀ f : Set (ℕ → ℝ) → (ℕ → ℝ), ¬ Function.Injective f :=
  fun f => Function.cantor_injective f

lemma big_infinite : Infinite (Set (ℕ → ℝ)) :=
  Infinite.of_injective (fun n : ℕ => ({fun _ => (n : ℝ)} : Set (ℕ → ℝ)))
    (fun a b h => by simpa using congrFun (Set.singleton_injective h) 0)

end OMA.S_mo_295554.Aux

theorem OMA.solution : type_of% @OMA.S_mo_295554.main := by
  letI : TopologicalSpace (Set (ℕ → ℝ)) := ⊥
  haveI : DiscreteTopology (Set (ℕ → ℝ)) := ⟨rfl⟩
  haveI : Infinite (Set (ℕ → ℝ)) := OMA.S_mo_295554.Aux.big_infinite
  refine ⟨⟨ZeroAtInftyContinuousMap (Set (ℕ → ℝ)) ℝ, inferInstance, inferInstance, inferInstance,
    OMA.S_mo_295554.Aux.c0_not_fd,
    OMA.S_mo_295554.Aux.c0_not_iso OMA.S_mo_295554.Aux.big_not_inj, ?_⟩,
    ⟨lp (fun _ : Set (ℕ → ℝ) => ℝ) 1, inferInstance, inferInstance, inferInstance,
    OMA.S_mo_295554.Aux.lp_not_fd _,
    OMA.S_mo_295554.Aux.lp_not_iso OMA.S_mo_295554.Aux.big_not_inj, ?_⟩⟩
  · intro Y _ _ _ T
    refine ⟨OMA.S_mo_295554.Aux.ss_of_compact T, fun h => ?_⟩
    by_contra hc
    exact OMA.S_mo_295554.Aux.c0_not_ss T hc h
  · intro X _ _ _ T
    refine ⟨OMA.S_mo_295554.Aux.scs_of_compact T, fun h => ?_⟩
    by_contra hc
    exact OMA.S_mo_295554.Aux.l1_not_scs T hc h
