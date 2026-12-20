import OMAReductions.R_wp_ehrhart_s_volume_conjecture_R1_H3_R1

-- Step wp-ehrhart-s-volume-conjecture.R1.H3.R1.H1
-- Credit: @ordinarybob

/-!
# Polytopal inner approximation with controlled center of mass and volume

Given a compact convex body `K ⊆ ℝⁿ` containing `Metric.ball 0 r` with center of mass `0`, we choose
shrink factors `t, η ∈ (0, 1)` close to `1` via Bernoulli's inequality, cover the compact set `η • K`
by finitely many small balls, and enclose each ball in a cross-polytope inside `K`. The convex hull
`P` of the union of these cross-polytope vertices satisfies `η • K ⊆ P ⊆ K`, which yields the
desired interior-center, center-norm, and volume bounds.
-/

namespace OMA.P_ehrhartH1

open Set Finset MeasureTheory OMA.S_wp_ehrhart_s_volume_conjecture

private lemma bernoulli_sub {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * δ ≤ (1 - δ) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bernoulli_sub hδ0 hδ1 n
    have h1 : 0 ≤ 1 - δ := by linarith
    have h2 : (1 - (n : ℝ) * δ) * (1 - δ) ≤ (1 - δ) ^ n * (1 - δ) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (n : ℝ) * δ ^ 2 := by positivity
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

private lemma det_smul_id (n : ℕ) (η : ℝ) :
    (η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).det = η ^ n := by
  change LinearMap.det (((η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = η ^ n
  rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, LinearMap.det_smul,
    LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]

private lemma volume_smul_image {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : MeasurableSet K) {η : ℝ} (hη : 0 < η) :
    volume ((fun x : EuclideanSpace ℝ (Fin n) => η • x) '' K) =
      ENNReal.ofReal (η ^ n) * volume K := by
  have hf' : ∀ x ∈ K, HasFDerivWithinAt (fun x : EuclideanSpace ℝ (Fin n) => η • x)
      (η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) K x := by
    intro x _
    exact ((hasFDerivAt_id x).const_smul η).hasFDerivWithinAt
  have hinj : InjOn (fun x : EuclideanSpace ℝ (Fin n) => η • x) K := by
    intro x _ y _ hxy
    exact smul_right_injective _ hη.ne' hxy
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hK hf' hinj]
  simp only [det_smul_id, abs_of_pos (pow_pos hη n), setLIntegral_const]

private noncomputable def crossVerts {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  Finset.univ.image (fun i : Fin n => y + ρ • EuclideanSpace.single i (1 : ℝ)) ∪
  Finset.univ.image (fun i : Fin n => y - ρ • EuclideanSpace.single i (1 : ℝ))

private lemma crossVerts_dist_eq {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ crossVerts y ρ) :
    ‖v - y‖ = ρ := by
  simp only [crossVerts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
  rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
      PiLp.norm_single, norm_one, mul_one]
  · rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
      PiLp.norm_single, norm_one, mul_one]

private lemma euclideanSpace_eq_sum_single {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    u = ∑ i : Fin n, (u i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

private lemma ball_subset_convexHull_crossVerts {n : ℕ} (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    Metric.ball y (ρ / (n : ℝ)) ⊆
      convexHull ℝ (crossVerts y ρ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro z hz
  have hdist : ‖z - y‖ < ρ / (n : ℝ) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  set u : EuclideanSpace ℝ (Fin n) := z - y
  have hsum_le : ∑ i : Fin n, |u i| ≤ (n : ℝ) * ‖u‖ := by
    calc ∑ i : Fin n, |u i|
        ≤ ∑ _i : Fin n, ‖u‖ := Finset.sum_le_sum (fun i _ => by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i)
      _ = (n : ℝ) * ‖u‖ := by simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_lt : ∑ i : Fin n, |u i| < ρ := by
    calc ∑ i : Fin n, |u i| ≤ (n : ℝ) * ‖u‖ := hsum_le
      _ < (n : ℝ) * (ρ / (n : ℝ)) := mul_lt_mul_of_pos_left hdist hn_pos
      _ = ρ := mul_div_cancel₀ ρ hn_pos.ne'
  have hy_mem : y ∈ convexHull ℝ (crossVerts y ρ : Set (EuclideanSpace ℝ (Fin n))) := by
    let i0 : Fin n := ⟨0, hn⟩
    have hp : y + ρ • EuclideanSpace.single i0 (1 : ℝ) ∈
        convexHull ℝ (crossVerts y ρ : Set (EuclideanSpace ℝ (Fin n))) :=
      subset_convexHull ℝ _ (by
        simp only [Finset.mem_coe, crossVerts, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and]
        exact Or.inl ⟨i0, rfl⟩)
    have hm : y - ρ • EuclideanSpace.single i0 (1 : ℝ) ∈
        convexHull ℝ (crossVerts y ρ : Set (EuclideanSpace ℝ (Fin n))) :=
      subset_convexHull ℝ _ (by
        simp only [Finset.mem_coe, crossVerts, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and]
        exact Or.inr ⟨i0, rfl⟩)
    have hmid := (convex_convexHull ℝ (crossVerts y ρ : Set (EuclideanSpace ℝ (Fin n))))
      hp hm (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    convert hmid using 1
    calc y = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • y := by norm_num
      _ = (1 / 2 : ℝ) • (y + ρ • EuclideanSpace.single i0 (1 : ℝ)) +
          (1 / 2 : ℝ) • (y - ρ • EuclideanSpace.single i0 (1 : ℝ)) := by
            rw [add_smul, smul_add, smul_sub]
            abel
  let w : Option (Fin n) → ℝ
    | none => 1 - (∑ i : Fin n, |u i|) / ρ
    | some i => |u i| / ρ
  let pts : Option (Fin n) → EuclideanSpace ℝ (Fin n)
    | none => y
    | some i => if 0 ≤ u i then y + ρ • EuclideanSpace.single i (1 : ℝ)
                else y - ρ • EuclideanSpace.single i (1 : ℝ)
  have hw0 : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ w o := by
    intro o _
    cases o with
    | none =>
      dsimp only [w]
      have : (∑ i : Fin n, |u i|) / ρ ≤ 1 := (div_le_one hρ).mpr hsum_lt.le
      linarith
    | some i =>
      dsimp only [w]
      exact div_nonneg (abs_nonneg _) hρ.le
  have hw1 : ∑ o ∈ (Finset.univ : Finset (Option (Fin n))), w o = 1 := by
    rw [Fintype.sum_option]
    dsimp only [w]
    rw [← Finset.sum_div]
    ring
  have hpts : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))),
      pts o ∈ convexHull ℝ (crossVerts y ρ : Set (EuclideanSpace ℝ (Fin n))) := by
    intro o _
    cases o with
    | none => exact hy_mem
    | some i =>
      dsimp only [pts]
      split_ifs
      · exact subset_convexHull ℝ _ (by
          simp only [Finset.mem_coe, crossVerts, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and]
          exact Or.inl ⟨i, rfl⟩)
      · exact subset_convexHull ℝ _ (by
          simp only [Finset.mem_coe, crossVerts, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and]
          exact Or.inr ⟨i, rfl⟩)
  have hcomb := (convex_convexHull ℝ (crossVerts y ρ : Set (EuclideanSpace ℝ (Fin n)))).sum_mem
    hw0 hw1 hpts
  convert hcomb using 1
  rw [Fintype.sum_option]
  dsimp only [w, pts]
  have hterm : ∀ i : Fin n,
      (|u i| / ρ) • (if 0 ≤ u i then y + ρ • EuclideanSpace.single i (1 : ℝ)
                      else y - ρ • EuclideanSpace.single i (1 : ℝ)) =
      (|u i| / ρ) • y + (u i) • EuclideanSpace.single i (1 : ℝ) := by
    intro i
    split_ifs with hi
    · rw [abs_of_nonneg hi, smul_add, smul_smul, div_mul_cancel₀ _ hρ.ne']
    · have hneg : u i < 0 := not_le.mp hi
      rw [abs_of_neg hneg, smul_sub, smul_smul, div_mul_cancel₀ _ hρ.ne', neg_smul, sub_neg_eq_add]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_div]
  rw [← add_assoc, ← add_smul, sub_add_cancel, one_smul, ← euclideanSpace_eq_sum_single u]
  simp [u]

private lemma exists_polytope_between {n : ℕ} (hn : 0 < n)
    {K : Set (EuclideanSpace ℝ (Fin n))} {r η : ℝ}
    (hr : 0 < r) (hK : Convex ℝ K) (hcompact : IsCompact K)
    (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ interior K)
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
      ((fun x => η • x) '' K) ⊆ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) ∧
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ K := by
  classical
  let Kη : Set (EuclideanSpace ℝ (Fin n)) := (fun x => η • x) '' K
  have hKη_comp : IsCompact Kη := hcompact.image (continuous_const_smul η)
  let ρ : ℝ := (1 - η) * r / 2
  have hρ : 0 < ρ := by
    have : 0 < 1 - η := sub_pos.mpr hη1
    positivity
  have hrad : 0 < ρ / (n : ℝ) := div_pos hρ (Nat.cast_pos.mpr hn)
  have hcov : Kη ⊆ ⋃ y ∈ Kη, Metric.ball y (ρ / (n : ℝ)) := fun y hy =>
    Set.mem_biUnion hy (Metric.mem_ball_self hrad)
  obtain ⟨F, hFKη, hFfin, hFcov⟩ := hKη_comp.elim_finite_subcover_image
    (fun y _ => Metric.isOpen_ball) hcov
  let S : Finset (EuclideanSpace ℝ (Fin n)) := hFfin.toFinset.biUnion (fun y => crossVerts y ρ)
  refine ⟨S, ?_, ?_⟩
  · intro z hz
    have hz' := hFcov hz
    simp only [Set.mem_iUnion] at hz'
    obtain ⟨y, hyF, hzy⟩ := hz'
    have hsub : (crossVerts y ρ : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (S : Set (EuclideanSpace ℝ (Fin n))) := by
      intro v hv
      simp only [S, Finset.mem_coe, Finset.mem_biUnion, Set.Finite.mem_toFinset]
      exact ⟨y, hyF, hv⟩
    exact convexHull_mono hsub (ball_subset_convexHull_crossVerts hn y hρ hzy)
  · apply convexHull_min _ hK
    intro v hv
    simp only [S, Finset.mem_coe, Finset.mem_biUnion, Set.Finite.mem_toFinset] at hv
    obtain ⟨y, hyF, hvy⟩ := hv
    obtain ⟨x, hxK, rfl⟩ := hFKη hyF
    have hdist : ‖v - η • x‖ = ρ := crossVerts_dist_eq (η • x) hρ hvy
    have h1η : 0 < 1 - η := sub_pos.mpr hη1
    let w : EuclideanSpace ℝ (Fin n) := (1 - η)⁻¹ • (v - η • x)
    have hw_ball : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr h1η), hdist]
      dsimp only [ρ]
      have : (1 - η)⁻¹ * ((1 - η) * r / 2) = r / 2 := by
        field_simp [h1η.ne']
      linarith
    have hwK : w ∈ K := interior_subset (hball hw_ball)
    have hv_eq : v = η • x + (1 - η) • w := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ h1η.ne', one_smul, add_sub_cancel]
    rw [hv_eq]
    exact hK hxK hwK hη0.le h1η.le (by ring)

theorem sol : OMA.R_wp_ehrhart_s_volume_conjecture_R1_H3_R1.H1 := by
  intro n K ε r hn hε hr hK hcompact hball hcmK
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hK_meas : MeasurableSet K := hcompact.isClosed.measurableSet
  have hK_fin : volume K < ⊤ := hcompact.measure_lt_top
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K :=
    hball (Metric.mem_ball_self hr)
  have hK_pos : 0 < volume K :=
    Measure.measure_pos_of_nonempty_interior volume ⟨0, h0_int⟩
  set V : ℝ := (volume K).toReal with hV_def
  have hV_pos : 0 < V := ENNReal.toReal_pos hK_pos.ne' hK_fin.ne
  have hV_eq : volume K = ENNReal.ofReal V := (ENNReal.ofReal_toReal hK_fin.ne).symm
  obtain ⟨R, hKR⟩ := hcompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hK_norm : ∀ x ∈ K, ‖x‖ ≤ M := fun x hx => by
    have h1 : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hx
    exact le_trans h1 (le_max_left R 1)
  -- Choose t = 1 - δt close to 1
  let δt : ℝ := min (1 / (2 * (n : ℝ))) (ε / (4 * (n : ℝ) * V))
  have hδt_pos : 0 < δt := lt_min (by positivity) (by positivity)
  have hδt_le_halfn : δt ≤ 1 / (2 * (n : ℝ)) := min_le_left _ _
  have hδt_le_eps : δt ≤ ε / (4 * (n : ℝ) * V) := min_le_right _ _
  have hnδt_le_half : (n : ℝ) * δt ≤ 1 / 2 := by
    calc (n : ℝ) * δt ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hδt_le_halfn hnR.le
      _ = 1 / 2 := by field_simp [hnR.ne']
  have hδt_le_half : δt ≤ 1 / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    nlinarith
  let t : ℝ := 1 - δt
  have ht0 : 0 < t := by dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith
  have ht_pow : 1 - (n : ℝ) * δt ≤ t ^ n := bernoulli_sub hδt_pos.le (by linarith) n
  have hnδt_eps : (n : ℝ) * δt ≤ ε / (4 * V) := by
    calc (n : ℝ) * δt ≤ (n : ℝ) * (ε / (4 * (n : ℝ) * V)) :=
          mul_le_mul_of_nonneg_left hδt_le_eps hnR.le
      _ = ε / (4 * V) := by field_simp [hnR.ne', hV_pos.ne']
  -- Choose η = 1 - δη close to 1
  let cbound : ℝ := min (r / 2) ((1 - t) * r)
  have hcbound_pos : 0 < cbound := lt_min (by positivity) (mul_pos (sub_pos.mpr ht1) hr)
  let δη : ℝ := min (min (1 / (2 * (n : ℝ))) (ε / (4 * (n : ℝ) * V)))
                    (cbound / (4 * M * (n : ℝ)))
  have hδη_pos : 0 < δη :=
    lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδη_le_halfn : δη ≤ 1 / (2 * (n : ℝ)) := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδη_le_eps : δη ≤ ε / (4 * (n : ℝ) * V) := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδη_le_cm : δη ≤ cbound / (4 * M * (n : ℝ)) := min_le_right _ _
  have hnδη_le_half : (n : ℝ) * δη ≤ 1 / 2 := by
    calc (n : ℝ) * δη ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hδη_le_halfn hnR.le
      _ = 1 / 2 := by field_simp [hnR.ne']
  have hδη_le_half : δη ≤ 1 / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    nlinarith
  let η : ℝ := 1 - δη
  have hη_ge_half : 1 / 2 ≤ η := by dsimp [η]; linarith
  have hη0 : 0 < η := by linarith
  have hη1 : η < 1 := by dsimp [η]; linarith
  have hη_pow : 1 - (n : ℝ) * δη ≤ η ^ n := bernoulli_sub hδη_pos.le (by linarith) n
  have hη_pow_ge_half : 1 / 2 ≤ η ^ n := by linarith
  have hη_pow_pos : 0 < η ^ n := by linarith
  have hnδη_eps : (n : ℝ) * δη ≤ ε / (4 * V) := by
    calc (n : ℝ) * δη ≤ (n : ℝ) * (ε / (4 * (n : ℝ) * V)) :=
          mul_le_mul_of_nonneg_left hδη_le_eps hnR.le
      _ = ε / (4 * V) := by field_simp [hnR.ne', hV_pos.ne']
  obtain ⟨S, hηK_sub, hP_sub⟩ := exists_polytope_between hn_pos hr hK hcompact hball hη0 hη1
  set P : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
  have hP_comp : IsCompact P := Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet
  have hP_meas : MeasurableSet P := hP_comp.isClosed.measurableSet
  have hP_fin : volume P < ⊤ := hP_comp.measure_lt_top
  have hball_P : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (η * r) ⊆ interior P := by
    apply interior_maximal _ Metric.isOpen_ball
    intro z hz
    apply hηK_sub
    refine ⟨η⁻¹ • z, interior_subset (hball ?_), by
      dsimp only
      rw [smul_smul, mul_inv_cancel₀ hη0.ne', one_smul]⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη0)]
    have hz' : ‖z‖ < η * r := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact (inv_mul_lt_iff₀ hη0).mpr hz'
  have hvolP_ge : ENNReal.ofReal (η ^ n) * volume K ≤ volume P := by
    rw [← volume_smul_image hK_meas hη0]
    exact measure_mono hηK_sub
  have hvolP_real_ge : η ^ n * V ≤ (volume P).toReal := by
    have h1 := ENNReal.toReal_mono hP_fin.ne hvolP_ge
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη_pow_pos.le] at h1
    exact h1
  have hvolP_real_pos : 0 < (volume P).toReal :=
    lt_of_lt_of_le (mul_pos hη_pow_pos hV_pos) hvolP_real_ge
  have hcm_norm : ‖centerOfMass P‖ < cbound := by
    have hintK : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => x) K volume :=
      continuous_id.continuousOn.integrableOn_compact hcompact
    have hintP : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => x) P volume :=
      hintK.mono_set hP_sub
    have hintD : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => x) (K \ P) volume :=
      hintK.mono_set sdiff_subset
    have hIK0 : ∫ x in K, x = 0 := by
      have h0 : V⁻¹ • ∫ x in K, x = 0 := hcmK
      rcases smul_eq_zero.mp h0 with hv0 | hi0
      · exact absurd (inv_eq_zero.mp hv0) hV_pos.ne'
      · exact hi0
    have hsplit : (∫ x in P, x) + (∫ x in K \ P, x) = 0 := by
      rw [← setIntegral_union disjoint_sdiff_self_right (hK_meas.diff hP_meas) hintP hintD,
        Set.union_sdiff_cancel hP_sub, hIK0]
    have hIP_eq : ∫ x in P, x = -(∫ x in K \ P, x) := eq_neg_of_add_eq_zero_left hsplit
    have hnorm_IP : ‖∫ x in P, x‖ ≤ M * (volume (K \ P)).toReal := by
      rw [hIP_eq, norm_neg]
      calc ‖∫ x in K \ P, x‖
          ≤ ∫ x in K \ P, ‖x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _x in K \ P, M := by
            apply setIntegral_mono_on hintD.norm
              (integrableOn_const (lt_of_le_of_lt (measure_mono sdiff_subset) hK_fin).ne)
              (hK_meas.diff hP_meas)
            intro x hx
            exact hK_norm x hx.1
        _ = (volume (K \ P)).toReal * M := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def]
        _ = M * (volume (K \ P)).toReal := mul_comm _ _
    have hdiff_vol : (volume (K \ P)).toReal ≤ (1 - η ^ n) * V := by
      rw [measure_sdiff hP_sub hP_meas.nullMeasurableSet hP_fin.ne,
        ENNReal.toReal_sub_of_le (measure_mono hP_sub) hK_fin.ne]
      linarith
    rw [centerOfMass, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvolP_real_pos)]
    calc (volume P).toReal⁻¹ * ‖∫ x in P, x‖
        ≤ (volume P).toReal⁻¹ * (M * (volume (K \ P)).toReal) :=
          mul_le_mul_of_nonneg_left hnorm_IP (inv_nonneg.mpr hvolP_real_pos.le)
      _ ≤ (η ^ n * V)⁻¹ * (M * ((1 - η ^ n) * V)) := by
          apply mul_le_mul (inv_anti₀ (mul_pos hη_pow_pos hV_pos) hvolP_real_ge)
            (mul_le_mul_of_nonneg_left hdiff_vol hM_pos.le)
            (mul_nonneg hM_pos.le ENNReal.toReal_nonneg)
            (inv_nonneg.mpr (mul_pos hη_pow_pos hV_pos).le)
      _ = M * (1 - η ^ n) / η ^ n := by
          field_simp [hη_pow_pos.ne', hV_pos.ne']
      _ ≤ M * ((n : ℝ) * δη) / (1 / 2) := by
          have hnum : M * (1 - η ^ n) ≤ M * ((n : ℝ) * δη) :=
            mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
          exact div_le_div₀ (by positivity) hnum (by norm_num) hη_pow_ge_half
      _ = 2 * M * ((n : ℝ) * δη) := by ring
      _ ≤ 2 * M * ((n : ℝ) * (cbound / (4 * M * (n : ℝ)))) := by
          gcongr
      _ = cbound / 2 := by
          field_simp [hM_pos.ne', hnR.ne']; ring
      _ < cbound := half_lt_self hcbound_pos
  refine ⟨S, t, ht0, ht1, hP_sub, ?_, ?_, ?_⟩
  · apply hball_P
    rw [Metric.mem_ball, dist_zero_right]
    have hc1 : cbound ≤ r / 2 := min_le_left _ _
    have hc2 : r / 2 ≤ η * r := by nlinarith
    linarith
  · have hc2 : cbound ≤ (1 - t) * r := min_le_right _ _
    have hnorm_nonneg : 0 ≤ ‖centerOfMass P‖ := norm_nonneg _
    calc t * ‖centerOfMass P‖ ≤ 1 * ‖centerOfMass P‖ := by nlinarith
      _ = ‖centerOfMass P‖ := one_mul _
      _ < cbound := hcm_norm
      _ ≤ (1 - t) * r := hc2
  · have hprod_ge : 1 - ε / (2 * V) ≤ t ^ n * η ^ n := by
      have hη_ge0 : 0 ≤ 1 - (n : ℝ) * δη := by linarith
      have h1 : (1 - (n : ℝ) * δt) * (1 - (n : ℝ) * δη) ≤ t ^ n * η ^ n :=
        mul_le_mul ht_pow hη_pow hη_ge0 (pow_nonneg ht0.le n)
      have h2 : 0 ≤ ((n : ℝ) * δt) * ((n : ℝ) * δη) := by positivity
      have h3 : (1 - (n : ℝ) * δt) * (1 - (n : ℝ) * δη) =
          1 - (n : ℝ) * δt - (n : ℝ) * δη + ((n : ℝ) * δt) * ((n : ℝ) * δη) := by ring
      have h4 : ε / (4 * V) + ε / (4 * V) = ε / (2 * V) := by ring
      linarith
    have hineq : V ≤ t ^ n * η ^ n * V + ε := by
      have h1 : (1 - ε / (2 * V)) * V ≤ t ^ n * η ^ n * V :=
        mul_le_mul_of_nonneg_right hprod_ge hV_pos.le
      have h2 : (1 - ε / (2 * V)) * V = V - ε / 2 := by
        field_simp [hV_pos.ne']
      linarith
    calc volume K = ENNReal.ofReal V := hV_eq
      _ ≤ ENNReal.ofReal (t ^ n * η ^ n * V + ε) := ENNReal.ofReal_le_ofReal hineq
      _ = ENNReal.ofReal (t ^ n) * (ENNReal.ofReal (η ^ n) * ENNReal.ofReal V) + ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_add (by positivity) hε.le, mul_assoc,
            ENNReal.ofReal_mul (pow_nonneg ht0.le n),
            ENNReal.ofReal_mul (pow_nonneg hη0.le n)]
      _ = ENNReal.ofReal (t ^ n) * (ENNReal.ofReal (η ^ n) * volume K) + ENNReal.ofReal ε := by
          rw [← hV_eq]
      _ ≤ ENNReal.ofReal (t ^ n) * volume P + ENNReal.ofReal ε := by
          gcongr

end OMA.P_ehrhartH1

theorem OMA.solution : OMA.R_wp_ehrhart_s_volume_conjecture_R1_H3_R1.H1 := OMA.P_ehrhartH1.sol
