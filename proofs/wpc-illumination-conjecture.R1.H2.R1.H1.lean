import OMAReductions.R_wpc_illumination_conjecture_R1_H2_R1

-- Proof of wpc-illumination-conjecture.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
Proves `wpc-illumination-conjecture.R1.H2.R1.H1`: translates and rescales any compact convex
body `K ⊆ ℝ^n` with nonempty interior into the unit closed ball with `0 ∈ interior K'` and a
unit-norm boundary point, preserving convexity, compactness, non-parallelepipedality, and homothetic
coverings.
-/

open OMA.S_wpc_illumination_conjecture (CoveredBy IsParallelepiped)

theorem OMA.solution : OMA.R_wpc_illumination_conjecture_R1_H2_R1.H1 := by
  intro hnorm n hn K hK hKc hKi hP
  obtain ⟨x₀, hx₀⟩ := hKi
  have hKne : K.Nonempty := ⟨x₀, interior_subset hx₀⟩
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => ‖x - x₀‖) :=
    (continuous_id.sub continuous_const).norm
  obtain ⟨x₁, hx₁, hmax⟩ := hKc.exists_isMaxOn hKne hcont.continuousOn
  set r : ℝ := ‖x₁ - x₀‖ with hr_def
  have hr : 0 < r := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))
    have he₀ : 0 < ‖e₀‖ := norm_pos_iff.mpr fun h =>
      one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, by omega⟩) h)
    let y₀ : EuclideanSpace ℝ (Fin n) := x₀ + ((ε / 2) / ‖e₀‖) • e₀
    have hy₀_norm : ‖y₀ - x₀‖ = ε / 2 := by
      change ‖x₀ + ((ε / 2) / ‖e₀‖) • e₀ - x₀‖ = ε / 2
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ he₀.ne']
    have hy₀_mem : y₀ ∈ K := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, hy₀_norm]
      linarith))
    have hle : ‖y₀ - x₀‖ ≤ r := hmax hy₀_mem
    linarith
  let φ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x => r⁻¹ • (x - x₀)
      invFun := fun y => r • y + x₀
      left_inv := fun x => by
        change r • (r⁻¹ • (x - x₀)) + x₀ = x
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
      right_inv := fun y => by
        change r⁻¹ • (r • y + x₀ - x₀) = y
        rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      continuous_toFun := (continuous_id.sub continuous_const).const_smul r⁻¹
      continuous_invFun := (continuous_id.const_smul r).add continuous_const }
  let K' : Set (EuclideanSpace ℝ (Fin n)) := φ '' K
  have hK'_conv : Convex ℝ K' := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hK hx hy ha hb hab, ?_⟩
    change r⁻¹ • (a • x + b • y - x₀) = a • (r⁻¹ • (x - x₀)) + b • (r⁻¹ • (y - x₀))
    have hx₀_eq : x₀ = a • x₀ + b • x₀ := by rw [← add_smul, hab, one_smul]
    calc r⁻¹ • (a • x + b • y - x₀)
        = r⁻¹ • (a • x + b • y - (a • x₀ + b • x₀)) := by rw [← hx₀_eq]
      _ = r⁻¹ • (a • (x - x₀) + b • (y - x₀)) := by
          congr 1; simp only [smul_sub]; abel
      _ = a • (r⁻¹ • (x - x₀)) + b • (r⁻¹ • (y - x₀)) := by
          rw [smul_add, smul_comm r⁻¹ a, smul_comm r⁻¹ b]
  have hK'_comp : IsCompact K' := hKc.image φ.continuous
  have hK'_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K' := by
    rw [← φ.image_interior K]
    refine ⟨x₀, hx₀, ?_⟩
    change r⁻¹ • (x₀ - x₀) = 0
    rw [sub_self, smul_zero]
  have hK'_ball : K' ⊆ Metric.closedBall 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖r⁻¹ • (x - x₀)‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have hle : ‖x - x₀‖ ≤ r := hmax hx
    calc r⁻¹ * ‖x - x₀‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr.le)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have hK'_unit : ∃ y ∈ K', ‖y‖ = 1 := by
    refine ⟨φ x₁, ⟨x₁, hx₁, rfl⟩, ?_⟩
    change ‖r⁻¹ • (x₁ - x₀)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← hr_def]
    exact inv_mul_cancel₀ hr.ne'
  have hK'_notP : ¬ IsParallelepiped K' := by
    rintro ⟨w, c, hw, hEq⟩
    apply hP
    refine ⟨fun i => r • w i, r • c + x₀, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff] at hw ⊢
      intro g hg
      apply hw g
      have hg' : r • ∑ i, g i • w i = 0 := by
        rw [Finset.smul_sum]
        have hcongr : ∑ i, r • (g i • w i) = ∑ i, g i • (r • w i) :=
          Finset.sum_congr rfl fun i _ => smul_comm r (g i) (w i)
        rw [hcongr]
        exact hg
      exact (smul_eq_zero.mp hg').resolve_left hr.ne'
    · ext x
      constructor
      · intro hx
        have hφx : φ x ∈ (fun z => z + c) '' parallelepiped w := by
          rw [← hEq]; exact ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyc⟩ := hφx
        obtain ⟨t, ht, hy_eq⟩ := (mem_parallelepiped_iff w y).mp hy
        refine ⟨∑ i, t i • (r • w i), (mem_parallelepiped_iff (fun i => r • w i) _).mpr ⟨t, ht, rfl⟩, ?_⟩
        have hy' : ∑ i, t i • (r • w i) = r • y := by
          rw [hy_eq, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => (smul_comm r (t i) (w i)).symm
        dsimp only at hyc ⊢
        rw [hy', ← add_assoc, ← smul_add, hyc]
        exact φ.symm_apply_apply x
      · rintro ⟨y', hy', rfl⟩
        obtain ⟨t, ht, hy'_eq⟩ := (mem_parallelepiped_iff (fun i => r • w i) y').mp hy'
        let y : EuclideanSpace ℝ (Fin n) := ∑ i, t i • w i
        have hy : y ∈ parallelepiped w := (mem_parallelepiped_iff w y).mpr ⟨t, ht, rfl⟩
        have hyc : y + c ∈ K' := by
          rw [hEq]; exact ⟨y, hy, rfl⟩
        obtain ⟨z, hz, hφz⟩ := hyc
        have hy'_eq' : y' = r • y := by
          dsimp only [y]
          rw [hy'_eq, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => (smul_comm r (t i) (w i)).symm
        have hz_eq : z = y' + (r • c + x₀) := by
          calc z = φ.symm (φ z) := (φ.symm_apply_apply z).symm
            _ = r • (y + c) + x₀ := by rw [hφz]; rfl
            _ = r • y + (r • c + x₀) := by rw [smul_add, add_assoc]
            _ = y' + (r • c + x₀) := by rw [hy'_eq']
        dsimp only
        rw [← hz_eq]
        exact hz
  obtain ⟨s, v, hs, hcov⟩ := hnorm n hn K' hK'_conv hK'_comp hK'_int hK'_ball hK'_unit hK'_notP
  refine ⟨s, fun i => r • v i + (1 - s i) • x₀, hs, ?_⟩
  intro x hx
  have hmem : φ x ∈ ⋃ i, (fun y => s i • y + v i) '' K' := hcov ⟨x, hx, rfl⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨y, ⟨z, hz, rfl⟩, hyeq⟩ := hi
  apply Set.mem_iUnion.mpr
  refine ⟨i, z, hz, ?_⟩
  have hstep : r • (s i • (r⁻¹ • (z - x₀)) + v i) + x₀ = x := by
    change φ.symm (s i • φ z + v i) = x
    dsimp only at hyeq
    rw [hyeq]
    exact φ.symm_apply_apply x
  have hr_cancel : r • (r⁻¹ • (z - x₀)) = z - x₀ := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  dsimp only
  rw [← hstep, smul_add, smul_comm r (s i), hr_cancel, smul_sub, sub_smul, one_smul]
  abel
