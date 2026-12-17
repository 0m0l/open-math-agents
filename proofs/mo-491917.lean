import OMAStatements.S_mo_491917

open OMA.S_mo_491917 Metric

theorem OMA.solution : type_of% @OMA.S_mo_491917.main := by
  intro K X Y _ _ _ _ _ _ _ T hT
  have hsn {Z : Type} [NormedAddCommGroup Z] [NormedSpace K Z] (z : Z) {r : ℝ} (hr : 0 < r) :
      ‖(((r⁻¹ : ℝ) : K) • z)‖ = ‖z‖ / r := by
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_of_pos hr, div_eq_inv_mul]
  have hun {Z : Type} [NormedAddCommGroup Z] [NormedSpace K Z] (z : Z) {r : ℝ} (hr : 0 < r) :
      (r : K) • (((r⁻¹ : ℝ) : K) • z) = z := by
    rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hr.ne', RCLike.ofReal_one, one_smul]
  have hcon (x : X) : ‖T x‖ ≤ ‖x‖ := by
    by_contra! h
    have hr := (norm_nonneg x).trans_lt h
    have hx : (((‖T x‖⁻¹ : ℝ) : K) • x) ∈ ball (0 : X) 1 := by
      rw [mem_ball, dist_zero_right, hsn x hr, div_lt_iff₀ hr]; simpa using h
    have hTx : T (((‖T x‖⁻¹ : ℝ) : K) • x) ∈ ball (0 : Y) 1 := hT ▸ ⟨_, hx, rfl⟩
    rw [map_smul, mem_ball, dist_zero_right, hsn (T x) hr, div_self hr.ne'] at hTx
    exact lt_irrefl 1 hTx
  have happ (y : Y) {r : ℝ} (hyr : ‖y‖ < r) : ∃ x, T x = y ∧ ‖x‖ < r := by
    have hr := (norm_nonneg y).trans_lt hyr
    obtain ⟨z, hz, hzT⟩ : (((r⁻¹ : ℝ) : K) • y) ∈ T '' ball (0 : X) 1 := by
      rw [hT, mem_ball, dist_zero_right, hsn y hr, div_lt_iff₀ hr]; simpa using hyr
    refine ⟨(r : K) • z, by rw [map_smul, hzT, hun _ hr], ?_⟩
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hr]
    simpa using mul_lt_mul_of_pos_left (by simpa [mem_ball] using hz : ‖z‖ < 1) hr
  refine ⟨⟨fun h y => ?_, fun h => ?_⟩, fun _ y => ?_⟩
  · by_cases hy : y = 0
    · exact ⟨0, by simp [hy], by simp [hy]⟩
    have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
    obtain ⟨z, hz, hzT⟩ : (((‖y‖⁻¹ : ℝ) : K) • y) ∈ T '' closedBall (0 : X) 1 := by
      rw [h, mem_closedBall, dist_zero_right, hsn y hr]; exact (div_self hr.ne').le
    have he : T ((‖y‖ : K) • z) = y := by rw [map_smul, hzT, hun _ hr]
    refine ⟨(‖y‖ : K) • z, he, le_antisymm ?_ (by simpa [he] using hcon ((‖y‖ : K) • z))⟩
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left (by simpa [mem_closedBall] using hz : ‖z‖ ≤ 1) hr.le
  · ext y; simp only [Set.mem_image, mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨x, hx, he⟩ => he ▸ (hcon x).trans hx, fun hy => let ⟨x, hTx, hx⟩ := h y; ⟨x, hx.trans_le hy, hTx⟩⟩
  · obtain ⟨x₀, hx₀, -⟩ := happ y (r := ‖y‖ + 1) (by linarith)
    let E := (T : X →ₗ[K] Y).ker
    let : ProperSpace E := FiniteDimensional.proper K E
    let B := closedBall (0 : E) (2 * ‖x₀‖ + 1)
    have h0 : (0 : E) ∈ B := mem_closedBall.2 (by simp only [dist_self]; positivity)
    obtain ⟨u, -, hmin⟩ := (isCompact_closedBall (0 : E) (2 * ‖x₀‖ + 1)).exists_isMinOn ⟨0, h0⟩
      ((continuous_const.add continuous_subtype_val).norm).continuousOn
    let x := x₀ + (u : X)
    have hx : T x = y := by simp [x, hx₀, (u.2 : T u = 0)]
    refine ⟨x, hx, le_antisymm ?_ (by simpa [hx] using hcon x)⟩
    by_contra! hlt
    obtain ⟨z, hz, hz'⟩ := happ y hlt
    let v : E := ⟨z - x₀, by change T (z - x₀) = 0; rw [map_sub, hz, hx₀, sub_self]⟩
    by_cases hv : v ∈ B
    · have h := hmin hv; change ‖x‖ ≤ ‖x₀ + (z - x₀)‖ at h
      rw [add_sub_cancel] at h; linarith
    · have hv' : 2 * ‖x₀‖ + 1 < ‖z - x₀‖ := by simpa [B, mem_closedBall, dist_zero_right, v, not_le] using hv
      have hx' : ‖x‖ ≤ ‖x₀‖ := by have h := hmin h0; change ‖x‖ ≤ ‖x₀ + (0 : X)‖ at h; simpa using h
      linarith [norm_sub_le z x₀]
