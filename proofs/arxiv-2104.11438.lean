import OMAStatements.S_arxiv_2104_11438

open Filter MeasureTheory Finset

section Helpers

private lemma condExp_sq_add_ge
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {𝒢 : Filtration ℕ mΩ} (m : ℕ) {X D : Ω → ℝ}
    (hXm : StronglyMeasurable[𝒢 m] X) (hX2 : MemLp X 2 P)
    (hD2 : MemLp D 2 P) (hD0 : P[D | 𝒢 m] =ᵐ[P] 0) :
    (fun ω => (X ω) ^ 2) ≤ᵐ[P] P[fun ω => (X ω + D ω) ^ 2 | 𝒢 m] := by
  have hsqX : Integrable (fun ω => (X ω) ^ 2) P := hX2.integrable_sq
  have hsqD : Integrable (fun ω => (D ω) ^ 2) P := hD2.integrable_sq
  have hXD : Integrable (fun ω => X ω * D ω) P := hX2.integrable_mul hD2
  have h2XD : Integrable (fun ω => (2 * X ω) * D ω) P := by
    convert hXD.const_mul 2 using 1
    ext ω; ring
  have hsum1 : Integrable (fun ω => (X ω) ^ 2 + (2 * X ω) * D ω) P := hsqX.add h2XD
  have h_eq : (fun ω => (X ω + D ω) ^ 2) =
      (fun ω => ((X ω) ^ 2 + (2 * X ω) * D ω) + (D ω) ^ 2) := by
    ext ω; ring
  have h_ce_add :
      P[fun ω => (X ω + D ω) ^ 2 | 𝒢 m] =ᵐ[P]
        P[fun ω => (X ω) ^ 2 | 𝒢 m] + P[fun ω => (2 * X ω) * D ω | 𝒢 m] +
          P[fun ω => (D ω) ^ 2 | 𝒢 m] := by
    rw [h_eq]
    have h1 : P[fun ω => ((X ω) ^ 2 + (2 * X ω) * D ω) + (D ω) ^ 2 | 𝒢 m] =ᵐ[P]
        P[fun ω => (X ω) ^ 2 + (2 * X ω) * D ω | 𝒢 m] + P[fun ω => (D ω) ^ 2 | 𝒢 m] := by
      have := condExp_add hsum1 hsqD (𝒢 m)
      simpa only [Pi.add_def] using this
    have h2 : P[fun ω => (X ω) ^ 2 + (2 * X ω) * D ω | 𝒢 m] =ᵐ[P]
        P[fun ω => (X ω) ^ 2 | 𝒢 m] + P[fun ω => (2 * X ω) * D ω | 𝒢 m] := by
      have := condExp_add hsqX h2XD (𝒢 m)
      simpa only [Pi.add_def] using this
    filter_upwards [h1, h2] with ω h1ω h2ω
    simp only [Pi.add_apply] at h1ω h2ω ⊢
    linarith
  have h_ce_X : P[fun ω => (X ω) ^ 2 | 𝒢 m] = fun ω => (X ω) ^ 2 :=
    condExp_of_stronglyMeasurable (𝒢.le m) (hXm.pow 2) hsqX
  have h_ce_2XD : P[fun ω => (2 * X ω) * D ω | 𝒢 m] =ᵐ[P] 0 := by
    have hmul : P[fun ω => (2 * X ω) * D ω | 𝒢 m] =ᵐ[P]
        (fun ω => 2 * X ω) * P[D | 𝒢 m] :=
      condExp_mul_of_stronglyMeasurable_left (hXm.const_mul 2) h2XD (hD2.integrable one_le_two)
    filter_upwards [hmul, hD0] with ω hmω hdω
    simp [Pi.mul_apply, hmω, hdω]
  have h_ce_D : 0 ≤ᵐ[P] P[fun ω => (D ω) ^ 2 | 𝒢 m] :=
    condExp_nonneg (ae_of_all P fun ω => sq_nonneg (D ω))
  filter_upwards [h_ce_add, h_ce_2XD, h_ce_D] with ω haddω h2ω hdω
  simp only [Pi.add_apply, Pi.zero_apply] at haddω h2ω hdω
  rw [haddω, h_ce_X, h2ω]
  linarith

private lemma integral_sq_add_eq
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {𝒢 : Filtration ℕ mΩ} (m : ℕ) {X D : Ω → ℝ}
    (hXm : StronglyMeasurable[𝒢 m] X) (hX2 : MemLp X 2 P)
    (hD2 : MemLp D 2 P) (hD0 : P[D | 𝒢 m] =ᵐ[P] 0) :
    ∫ ω, (X ω + D ω) ^ 2 ∂P = ∫ ω, (X ω) ^ 2 ∂P + ∫ ω, (D ω) ^ 2 ∂P := by
  have hsqX : Integrable (fun ω => (X ω) ^ 2) P := hX2.integrable_sq
  have hsqD : Integrable (fun ω => (D ω) ^ 2) P := hD2.integrable_sq
  have hXD : Integrable (fun ω => X ω * D ω) P := hX2.integrable_mul hD2
  have h2XD : Integrable (fun ω => 2 * (X ω * D ω)) P := hXD.const_mul 2
  have hsum1 : Integrable (fun ω => (X ω) ^ 2 + 2 * (X ω * D ω)) P := hsqX.add h2XD
  have h_cross : ∫ ω, X ω * D ω ∂P = 0 := by
    rw [← integral_condExp (𝒢.le m)]
    have hmul : P[fun ω => X ω * D ω | 𝒢 m] =ᵐ[P] X * P[D | 𝒢 m] :=
      condExp_mul_of_stronglyMeasurable_left hXm hXD (hD2.integrable one_le_two)
    have h0 : P[fun ω => X ω * D ω | 𝒢 m] =ᵐ[P] 0 := by
      filter_upwards [hmul, hD0] with ω hmω hdω
      simp [Pi.mul_apply, hmω, hdω]
    rw [integral_congr_ae h0]
    simp
  have h_eq : (fun ω => (X ω + D ω) ^ 2) =
      (fun ω => ((X ω) ^ 2 + 2 * (X ω * D ω)) + (D ω) ^ 2) := by
    ext ω; ring
  have h1 : ∫ ω, ((X ω) ^ 2 + 2 * (X ω * D ω)) + (D ω) ^ 2 ∂P =
      ∫ ω, ((X ω) ^ 2 + 2 * (X ω * D ω)) ∂P + ∫ ω, (D ω) ^ 2 ∂P :=
    integral_add hsum1 hsqD
  have h2 : ∫ ω, ((X ω) ^ 2 + 2 * (X ω * D ω)) ∂P =
      ∫ ω, (X ω) ^ 2 ∂P + ∫ ω, 2 * (X ω * D ω) ∂P :=
    integral_add hsqX h2XD
  rw [h_eq, h1, h2, integral_const_mul, h_cross]
  ring

private lemma real_mds_maximal_bound
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ}
    (hD_meas : ∀ t, StronglyMeasurable[𝒢 (t + 1)] (D t))
    (hD_lp : ∀ t, MemLp (D t) 2 P)
    (hD_ce : ∀ t, P[D t | 𝒢 t] =ᵐ[P] 0)
    (N : ℕ) {c : ℝ} (hc : 0 < c) :
    P {ω | c ≤ (range (N + 1)).sup' nonempty_range_add_one
        (fun m => (∑ t ∈ range m, D t ω) ^ 2)} ≤
      ENNReal.ofReal (c⁻¹ * ∑ t ∈ range N, ∫ ω, (D t ω) ^ 2 ∂P) := by
  let S : ℕ → Ω → ℝ := fun m ω => ∑ t ∈ range m, D t ω
  have hS_meas : StronglyAdapted 𝒢 S := by
    intro m
    refine Finset.stronglyMeasurable_fun_sum (range m) fun t ht => ?_
    exact (hD_meas t).mono (𝒢.mono (Nat.succ_le_of_lt (mem_range.mp ht)))
  have hS_lp : ∀ m, MemLp (S m) 2 P := fun m =>
    memLp_finsetSum (range m) fun t _ => hD_lp t
  have hsub : Submartingale (fun m ω => (S m ω) ^ 2) 𝒢 P := by
    refine submartingale_nat (fun m => (hS_meas m).pow 2)
      (fun m => (hS_lp m).integrable_sq) fun m => ?_
    have hstep : (fun ω => (S (m + 1) ω) ^ 2) = fun ω => (S m ω + D m ω) ^ 2 := by
      ext ω; simp [S, sum_range_succ]
    rw [hstep]
    exact condExp_sq_add_ge m (hS_meas m) (hS_lp m) (hD_lp m) (hD_ce m)
  have h_orth : ∀ m, ∫ ω, (S m ω) ^ 2 ∂P = ∑ t ∈ range m, ∫ ω, (D t ω) ^ 2 ∂P := by
    intro m
    induction m with
    | zero => simp [S]
    | succ m ih =>
      have hstep : (fun ω => (S (m + 1) ω) ^ 2) = fun ω => (S m ω + D m ω) ^ 2 := by
        ext ω; simp [S, sum_range_succ]
      rw [hstep, integral_sq_add_eq m (hS_meas m) (hS_lp m) (hD_lp m) (hD_ce m), ih, sum_range_succ]
  have hmax := maximal_ineq hsub (fun m ω => sq_nonneg (S m ω)) (ε := Real.toNNReal c) N
  have hcoe : ((Real.toNNReal c : NNReal) : ℝ) = c := Real.coe_toNNReal c hc.le
  have hset_int :
      ∫ ω in {ω | c ≤ (range (N + 1)).sup' nonempty_range_add_one (fun m => (S m ω) ^ 2)},
        (S N ω) ^ 2 ∂P ≤ ∫ ω, (S N ω) ^ 2 ∂P :=
    setIntegral_le_integral (hS_lp N).integrable_sq (ae_of_all P fun ω => sq_nonneg _)
  have hmul : ENNReal.ofReal c *
      P {ω | c ≤ (range (N + 1)).sup' nonempty_range_add_one (fun m => (S m ω) ^ 2)} ≤
      ENNReal.ofReal (∑ t ∈ range N, ∫ ω, (D t ω) ^ 2 ∂P) := by
    have h1 : (Real.toNNReal c : ENNReal) = ENNReal.ofReal c := by
      simp [ENNReal.ofReal]
    rw [← h1]
    calc (Real.toNNReal c : ENNReal) *
          P {ω | c ≤ (range (N + 1)).sup' nonempty_range_add_one (fun m => (S m ω) ^ 2)}
        = (Real.toNNReal c : ENNReal) *
          P {ω | ((Real.toNNReal c : NNReal) : ℝ) ≤
            (range (N + 1)).sup' nonempty_range_add_one (fun m => (S m ω) ^ 2)} := by
            simp [hcoe]
      _ ≤ ENNReal.ofReal
          (∫ ω in {ω | ((Real.toNNReal c : NNReal) : ℝ) ≤
            (range (N + 1)).sup' nonempty_range_add_one (fun m => (S m ω) ^ 2)},
            (S N ω) ^ 2 ∂P) := hmax
      _ ≤ ENNReal.ofReal (∫ ω, (S N ω) ^ 2 ∂P) := by
            refine ENNReal.ofReal_le_ofReal ?_
            simpa [hcoe] using hset_int
      _ = ENNReal.ofReal (∑ t ∈ range N, ∫ ω, (D t ω) ^ 2 ∂P) := by rw [h_orth N]
  calc P {ω | c ≤ (range (N + 1)).sup' nonempty_range_add_one (fun m => (S m ω) ^ 2)}
      = ENNReal.ofReal c⁻¹ *
          (ENNReal.ofReal c *
            P {ω | c ≤ (range (N + 1)).sup' nonempty_range_add_one (fun m => (S m ω) ^ 2)}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
            inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (∑ t ∈ range N, ∫ ω, (D t ω) ^ 2 ∂P) :=
          mul_le_mul_of_nonneg_left hmul bot_le
    _ = ENNReal.ofReal (c⁻¹ * ∑ t ∈ range N, ∫ ω, (D t ω) ^ 2 ∂P) :=
          (ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)).symm

private lemma vec_mds_maximal_bound
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {𝒢 : Filtration ℕ mΩ} {V : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hV_meas : ∀ t, StronglyMeasurable[𝒢 (t + 1)] (V t))
    (hV_lp : ∀ t, MemLp (V t) 2 P)
    (hV_ce : ∀ t, P[V t | 𝒢 t] =ᵐ[P] 0)
    (N : ℕ) {r δ C hn : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hhn : 0 ≤ hn)
    (hV_bd : ∀ t < N, ∫ ω, ‖V t ω‖ ^ 2 ∂P ≤ C * hn) :
    P {ω | δ < |r| * (range (N + 1)).sup' nonempty_range_add_one
        (fun m => ‖∑ t ∈ range m, V t ω‖)} ≤
      ENNReal.ofReal ((d : ℝ) * C / δ ^ 2 * (r ^ 2 * (N : ℝ) * hn)) := by
  by_cases hd : d = 0
  · subst hd
    have hempty : {ω | δ < |r| * (range (N + 1)).sup' nonempty_range_add_one
        (fun m => ‖∑ t ∈ range m, V t ω‖)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have h0 : (range (N + 1)).sup' nonempty_range_add_one
          (fun m => ‖∑ t ∈ range m, V t ω‖) = 0 := by
        apply le_antisymm
        · exact sup'_le _ _ fun m _ => by
            have : ∑ t ∈ range m, V t ω = 0 := Subsingleton.elim _ _
            simp [this]
        · exact le_sup'_of_le _ (mem_range.mpr (Nat.zero_lt_succ N)) (by simp)
      simp [h0, hδ.le]
    simp [hempty]
  by_cases hr : r = 0
  · have hempty : {ω | δ < |r| * (range (N + 1)).sup' nonempty_range_add_one
        (fun m => ‖∑ t ∈ range m, V t ω‖)} = ∅ := by
      ext ω; simp [hr, hδ.le]
    simp [hempty]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  let c : ℝ := δ ^ 2 / ((d : ℝ) * r ^ 2)
  have hc_pos : 0 < c := by positivity
  let proj : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun j => EuclideanSpace.proj j
  have hproj_lp : ∀ (j : Fin d) (t : ℕ), MemLp (fun ω => proj j (V t ω)) 2 P := fun j t =>
    (hV_lp t).norm.mono'
      ((proj j).continuous.comp_aestronglyMeasurable (hV_lp t).aestronglyMeasurable)
      (ae_of_all P fun ω => PiLp.norm_apply_le (V t ω) j)
  have hsub_set :
      {ω | δ < |r| * (range (N + 1)).sup' nonempty_range_add_one
        (fun m => ‖∑ t ∈ range m, V t ω‖)} ⊆
      ⋃ j : Fin d,
        {ω | c ≤ (range (N + 1)).sup' nonempty_range_add_one
          (fun m => (∑ t ∈ range m, proj j (V t ω)) ^ 2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hlt_sup : δ / |r| < (range (N + 1)).sup' nonempty_range_add_one
        (fun m => ‖∑ t ∈ range m, V t ω‖) := by
      rwa [div_lt_iff₀' (abs_pos.mpr hr)]
    obtain ⟨m, hm, hmk⟩ := (lt_sup'_iff _).mp hlt_sup
    have hsq : δ ^ 2 / r ^ 2 < ‖∑ t ∈ range m, V t ω‖ ^ 2 := by
      have h1 : (δ / |r|) ^ 2 < ‖∑ t ∈ range m, V t ω‖ ^ 2 :=
        pow_lt_pow_left₀ hmk (by positivity) (by norm_num)
      simpa [div_pow, sq_abs] using h1
    have hnorm_eq : ‖∑ t ∈ range m, V t ω‖ ^ 2 =
        ∑ j : Fin d, (∑ t ∈ range m, proj j (V t ω)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
      change (proj j) (∑ t ∈ range m, V t ω) = _
      rw [map_sum]
    rw [hnorm_eq] at hsq
    by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnone
    have hsum_le : ∑ j : Fin d, (∑ t ∈ range m, proj j (V t ω)) ^ 2 ≤ (d : ℝ) * c := by
      calc ∑ j : Fin d, (∑ t ∈ range m, proj j (V t ω)) ^ 2
          ≤ ∑ _j : Fin d, c := sum_le_sum fun j _ =>
            (le_sup' (fun m => (∑ t ∈ range m, proj j (V t ω)) ^ 2) hm).trans (hnone j).le
        _ = (d : ℝ) * c := by simp
    have hdc : (d : ℝ) * c = δ ^ 2 / r ^ 2 := by
      dsimp [c]; field_simp
    linarith
  have hcoord : ∀ j : Fin d,
      P {ω | c ≤ (range (N + 1)).sup' nonempty_range_add_one
        (fun m => (∑ t ∈ range m, proj j (V t ω)) ^ 2)} ≤
      ENNReal.ofReal (c⁻¹ * ∑ t ∈ range N, ∫ ω, (proj j (V t ω)) ^ 2 ∂P) := by
    intro j
    refine real_mds_maximal_bound
      (fun t => (proj j).continuous.comp_stronglyMeasurable (hV_meas t))
      (fun t => hproj_lp j t)
      (fun t => ?_) N hc_pos
    have hcomm := (proj j).comp_condExp_comm ((hV_lp t).integrable one_le_two) (m := 𝒢 t)
    have h0 : P[V t | 𝒢 t] =ᵐ[P] 0 := hV_ce t
    filter_upwards [hcomm, h0] with ω hcω h0ω
    simpa [Function.comp_def, h0ω] using hcω.symm
  have hsum_coord :
      ∑ j : Fin d, ∑ t ∈ range N, ∫ ω, (proj j (V t ω)) ^ 2 ∂P =
      ∑ t ∈ range N, ∫ ω, ‖V t ω‖ ^ 2 ∂P := by
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← integral_finsetSum]
    · refine integral_congr_ae (ae_of_all P fun ω => ?_)
      dsimp only
      rw [EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      rfl
    · intro j _
      exact (hproj_lp j t).integrable_sq
  calc P {ω | δ < |r| * (range (N + 1)).sup' nonempty_range_add_one
          (fun m => ‖∑ t ∈ range m, V t ω‖)}
      ≤ P (⋃ j : Fin d,
          {ω | c ≤ (range (N + 1)).sup' nonempty_range_add_one
            (fun m => (∑ t ∈ range m, proj j (V t ω)) ^ 2)}) := measure_mono hsub_set
    _ ≤ ∑ j : Fin d,
          P {ω | c ≤ (range (N + 1)).sup' nonempty_range_add_one
            (fun m => (∑ t ∈ range m, proj j (V t ω)) ^ 2)} := measure_iUnion_fintype_le P _
    _ ≤ ∑ j : Fin d,
          ENNReal.ofReal (c⁻¹ * ∑ t ∈ range N, ∫ ω, (proj j (V t ω)) ^ 2 ∂P) :=
          sum_le_sum fun j _ => hcoord j
    _ = ENNReal.ofReal (∑ j : Fin d, c⁻¹ * ∑ t ∈ range N, ∫ ω, (proj j (V t ω)) ^ 2 ∂P) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ =>
            mul_nonneg (inv_nonneg.mpr hc_pos.le)
              (sum_nonneg fun t _ => integral_nonneg fun ω => sq_nonneg _)).symm
    _ = ENNReal.ofReal (c⁻¹ * ∑ t ∈ range N, ∫ ω, ‖V t ω‖ ^ 2 ∂P) := by
          rw [← mul_sum, hsum_coord]
    _ ≤ ENNReal.ofReal (c⁻¹ * ((N : ℝ) * (C * hn))) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc_pos.le))
          calc ∑ t ∈ range N, ∫ ω, ‖V t ω‖ ^ 2 ∂P
              ≤ ∑ _t ∈ range N, (C * hn) := sum_le_sum fun t ht => hV_bd t (mem_range.mp ht)
            _ = (N : ℝ) * (C * hn) := by simp
    _ = ENNReal.ofReal ((d : ℝ) * C / δ ^ 2 * (r ^ 2 * (N : ℝ) * hn)) := by
          congr 1; dsimp [c]; field_simp

end Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11438.main := by
  intro Ω mΩ P _ d ℱ M τ₁ τ₂ r h C k ℓ A hτ hC hh hr hM_meas hM_lp hM_ce hM_bd
    hA_meas hA_lim hk hℓ
  let a : ℕ → ℕ := fun n => ⌊(n : ℝ) * τ₁ n⌋₊
  let b : ℕ → ℕ := fun n => ⌊(n : ℝ) * τ₂ n⌋₊
  have hab : ∀ n, a n ≤ b n := fun n =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left (hτ n).2.1.le (Nat.cast_nonneg n))
  have hbn : ∀ n, b n ≤ n := fun n => by
    refine Nat.floor_le_of_le ?_
    nlinarith [(hτ n).2.2, (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  let V : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n t ω =>
    if t < b n - a n then M n (a n + 1 + t) ω else 0
  have hmax_lim : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ =>
        P {ω | δ < |r n| * (range (b n - a n + 1)).sup' nonempty_range_add_one
          (fun m => ‖∑ t ∈ range m, V n t ω‖)})
        atTop (nhds 0) := by
    intro δ hδ
    have h_ub : ∀ n : ℕ,
        P {ω | δ < |r n| * (range (b n - a n + 1)).sup' nonempty_range_add_one
          (fun m => ‖∑ t ∈ range m, V n t ω‖)} ≤
        ENNReal.ofReal ((d : ℝ) * C / δ ^ 2 *
          ((r n) ^ 2 * ((b n : ℝ) - (a n : ℝ)) * h n)) := by
      intro n
      let 𝒢 : Filtration ℕ mΩ :=
        { seq := fun m => ℱ n (a n + m)
          mono' := fun _ _ hm => (ℱ n).mono (Nat.add_le_add_left hm (a n))
          le' := fun m => (ℱ n).le (a n + m) }
      have hcast : ((b n - a n : ℕ) : ℝ) = (b n : ℝ) - (a n : ℝ) :=
        Nat.cast_sub (hab n)
      rw [← hcast]
      refine vec_mds_maximal_bound (𝒢 := 𝒢) (V := V n) ?_ ?_ ?_ (b n - a n) hδ hC (hh n) ?_
      · intro t
        by_cases ht : t < b n - a n
        · have hVeq : V n t = M n (a n + 1 + t) := by ext ω; simp [V, ht]
          have hidx : a n + 1 + t = a n + (t + 1) := by omega
          have h1 : 1 ≤ a n + 1 + t := by omega
          have h2 : a n + 1 + t ≤ n := by have := hbn n; omega
          rw [hVeq]
          change StronglyMeasurable[ℱ n (a n + (t + 1))] (M n (a n + 1 + t))
          rw [← hidx]
          exact hM_meas n (a n + 1 + t) h1 h2
        · have hVeq : V n t = fun _ => 0 := by ext ω; simp [V, ht]
          rw [hVeq]
          exact stronglyMeasurable_const
      · intro t
        by_cases ht : t < b n - a n
        · have hVeq : V n t = M n (a n + 1 + t) := by ext ω; simp [V, ht]
          have h1 : 1 ≤ a n + 1 + t := by omega
          have h2 : a n + 1 + t ≤ n := by have := hbn n; omega
          rw [hVeq]
          exact hM_lp n (a n + 1 + t) h1 h2
        · have hVeq : V n t = 0 := by ext ω; simp [V, ht]
          rw [hVeq]
          exact MemLp.zero
      · intro t
        by_cases ht : t < b n - a n
        · have hVeq : V n t = M n (a n + 1 + t) := by ext ω; simp [V, ht]
          have h1 : 1 ≤ a n + 1 + t := by omega
          have h2 : a n + 1 + t ≤ n := by have := hbn n; omega
          have hprev : a n + 1 + t - 1 = a n + t := by omega
          rw [hVeq]
          have hc := hM_ce n (a n + 1 + t) h1 h2
          rwa [hprev] at hc
        · have hVeq : V n t = 0 := by ext ω; simp [V, ht]
          rw [hVeq]
          simp
      · intro t ht
        have hVeq : V n t = M n (a n + 1 + t) := by ext ω; simp [V, ht]
        have h1 : 1 ≤ a n + 1 + t := by omega
        have h2 : a n + 1 + t ≤ n := by have := hbn n; omega
        rw [hVeq]
        exact hM_bd n (a n + 1 + t) h1 h2
    have hrhs_real : Tendsto (fun n : ℕ =>
        (d : ℝ) * C / δ ^ 2 * ((r n) ^ 2 * ((b n : ℝ) - (a n : ℝ)) * h n))
        atTop (nhds 0) := by
      simpa using hr.const_mul ((d : ℝ) * C / δ ^ 2)
    have hrhs : Tendsto (fun n : ℕ =>
        ENNReal.ofReal ((d : ℝ) * C / δ ^ 2 * ((r n) ^ 2 * ((b n : ℝ) - (a n : ℝ)) * h n)))
        atTop (nhds 0) := by
      have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrhs_real
      simpa [Function.comp_def, ENNReal.ofReal_zero] using hcomp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ => bot_le) h_ub
  have hAc_lim : Tendsto (fun n => P (A n)ᶜ) atTop (nhds 0) := by
    have hcomp : (fun n => P (A n)ᶜ) = fun n => 1 - P (A n) := by
      ext n
      rw [measure_compl (hA_meas n) (measure_ne_top P _), measure_univ]
    rw [hcomp]
    have h1 := ENNReal.Tendsto.sub tendsto_const_nhds hA_lim
      (Or.inl ENNReal.one_ne_top)
    simpa using h1
  have hsum_eq : ∀ n ω p, p ≤ b n - a n →
      ∑ t ∈ range p, V n t ω = ∑ i ∈ Icc (a n + 1) (a n + p), M n i ω := by
    intro n ω p hp
    refine sum_bij (fun t _ => a n + 1 + t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_range] at ht
      rw [mem_Icc]; omega
    · intro t₁ _ t₂ _ hEq; omega
    · intro i hi
      rw [mem_Icc] at hi
      refine ⟨i - (a n + 1), mem_range.mpr (by omega), by omega⟩
    · intro t ht
      rw [mem_range] at ht
      dsimp [V]
      rw [if_pos (lt_of_lt_of_le ht hp)]
  constructor
  · intro ε hε
    have h_ub : ∀ n : ℕ,
        P {ω | ε < |r n| * ‖∑ i ∈ Icc (a n + 1) (k n ω), M n i ω‖} ≤
        P {ω | ε < |r n| * (range (b n - a n + 1)).sup' nonempty_range_add_one
          (fun m => ‖∑ t ∈ range m, V n t ω‖)} + P (A n)ᶜ := by
      intro n
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro ω hω
      by_cases hA : ω ∈ A n
      · left
        have hkb : a n < k n ω ∧ k n ω ≤ b n := hk n ω hA
        have hp : k n ω - a n ≤ b n - a n := Nat.sub_le_sub_right hkb.2 (a n)
        have hidx : a n + (k n ω - a n) = k n ω := by omega
        have heq : ∑ i ∈ Icc (a n + 1) (k n ω), M n i ω = ∑ t ∈ range (k n ω - a n), V n t ω := by
          simpa [hidx] using (hsum_eq n ω (k n ω - a n) hp).symm
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [heq] at hω
        refine lt_of_lt_of_le hω (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        exact le_sup' (fun m => ‖∑ t ∈ range m, V n t ω‖) (mem_range.mpr (Nat.lt_succ_of_le hp))
      · right; exact hA
    have hrhs : Tendsto (fun n : ℕ =>
        P {ω | ε < |r n| * (range (b n - a n + 1)).sup' nonempty_range_add_one
          (fun m => ‖∑ t ∈ range m, V n t ω‖)} + P (A n)ᶜ)
        atTop (nhds 0) := by
      simpa using (hmax_lim ε hε).add hAc_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ => bot_le) h_ub
  · intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have h_ub : ∀ n : ℕ,
        P {ω | ε < |r n| * ‖∑ i ∈ Icc (ℓ n ω + 1) (b n), M n i ω‖} ≤
        P {ω | ε / 2 < |r n| * (range (b n - a n + 1)).sup' nonempty_range_add_one
          (fun m => ‖∑ t ∈ range m, V n t ω‖)} + P (A n)ᶜ := by
      intro n
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro ω hω
      by_cases hA : ω ∈ A n
      · left
        have hℓb : a n ≤ ℓ n ω ∧ ℓ n ω < b n := hℓ n ω hA
        have hp : ℓ n ω - a n ≤ b n - a n := Nat.sub_le_sub_right hℓb.2.le (a n)
        have hsplit :
            ∑ i ∈ Icc (ℓ n ω + 1) (b n), M n i ω =
            ∑ i ∈ Icc (a n + 1) (b n), M n i ω - ∑ i ∈ Icc (a n + 1) (ℓ n ω), M n i ω := by
          have hunion : Icc (a n + 1) (b n) =
              Icc (a n + 1) (ℓ n ω) ∪ Icc (ℓ n ω + 1) (b n) := by
            ext i; simp only [mem_Icc, mem_union]; omega
          have hdisj : Disjoint (Icc (a n + 1) (ℓ n ω)) (Icc (ℓ n ω + 1) (b n)) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [mem_Icc] at hi1 hi2; omega
          rw [hunion, sum_union hdisj, add_sub_cancel_left]
        have heq_full : ∑ i ∈ Icc (a n + 1) (b n), M n i ω = ∑ t ∈ range (b n - a n), V n t ω := by
          have hidx : a n + (b n - a n) = b n := by have := hab n; omega
          simpa [hidx] using (hsum_eq n ω (b n - a n) le_rfl).symm
        have heq_pref : ∑ i ∈ Icc (a n + 1) (ℓ n ω), M n i ω = ∑ t ∈ range (ℓ n ω - a n), V n t ω := by
          have hidx : a n + (ℓ n ω - a n) = ℓ n ω := by omega
          simpa [hidx] using (hsum_eq n ω (ℓ n ω - a n) hp).symm
        let supV := (range (b n - a n + 1)).sup' nonempty_range_add_one
          (fun m => ‖∑ t ∈ range m, V n t ω‖)
        have hnorm_le : ‖∑ i ∈ Icc (ℓ n ω + 1) (b n), M n i ω‖ ≤ 2 * supV := by
          rw [hsplit, heq_full, heq_pref]
          calc ‖∑ t ∈ range (b n - a n), V n t ω - ∑ t ∈ range (ℓ n ω - a n), V n t ω‖
              ≤ ‖∑ t ∈ range (b n - a n), V n t ω‖ + ‖∑ t ∈ range (ℓ n ω - a n), V n t ω‖ :=
                norm_sub_le _ _
            _ ≤ supV + supV := add_le_add
                (le_sup' (fun m => ‖∑ t ∈ range m, V n t ω‖) (mem_range.mpr (Nat.lt_succ_self _)))
                (le_sup' (fun m => ‖∑ t ∈ range m, V n t ω‖) (mem_range.mpr (Nat.lt_succ_of_le hp)))
            _ = 2 * supV := by ring
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have h2 : ε < 2 * (|r n| * supV) := by
          have := mul_le_mul_of_nonneg_left hnorm_le (abs_nonneg (r n))
          linarith
        linarith
      · right; exact hA
    have hrhs : Tendsto (fun n : ℕ =>
        P {ω | ε / 2 < |r n| * (range (b n - a n + 1)).sup' nonempty_range_add_one
          (fun m => ‖∑ t ∈ range m, V n t ω‖)} + P (A n)ᶜ)
        atTop (nhds 0) := by
      simpa using (hmax_lim (ε / 2) hε2).add hAc_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ => bot_le) h_ub
