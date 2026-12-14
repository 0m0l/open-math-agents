import OMAStatements.S_mo_237917

open OMA.S_mo_237917
open scoped ENNReal

/-- Every 2-dimensional real normed space is within Banach-Mazur distance `√10` of `ℓ_2^2`:
take a unit vector `e1`, a norming functional `g`, and a unit vector `e2 ∈ ker g`. -/
private lemma key (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Module.finrank ℝ E = 2) :
    bmDist E (EuclideanSpace ℝ (Fin 2)) ≤ √10 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := E)).1 (by omega)
  set e1 : E := ‖x‖⁻¹ • x
  have ne1 : ‖e1‖ = 1 := norm_smul_inv_norm hx
  obtain ⟨g, hg, hge⟩ := exists_dual_vector ℝ e1 (by rw [ne1]; norm_num)
  have hg1 : g e1 = 1 := by rw [hge, ne1]; simp
  have hker : LinearMap.ker (g : E →ₗ[ℝ] ℝ) ≠ ⊥ := by
    intro h
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 h)
    rw [hE, Module.finrank_self] at this; omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  set e2 : E := ‖y‖⁻¹ • y
  have ne2 : ‖e2‖ = 1 := norm_smul_inv_norm hy0
  have hg2 : g e2 = 0 := by
    rw [LinearMap.mem_ker] at hy
    simp only [e2, map_smul, smul_eq_mul]
    simp [show g y = 0 from hy]
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E :=
    { toFun := fun v => v 0 • e1 + v 1 • e2
      map_add' := by intro u v; simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := by intro c v; simp [smul_add, smul_smul] }
  have hS : ∀ v, S v = v 0 • e1 + v 1 • e2 := fun _ => rfl
  have hinj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, hS] at hv
    have h0 : v 0 = 0 := by simpa [hg1, hg2] using congrArg g hv
    have h1 : v 1 = 0 := by
      rw [h0, zero_smul, zero_add, smul_eq_zero] at hv
      rcases hv with h | h
      · exact h
      · rw [h, norm_zero] at ne2; norm_num at ne2
    ext i; fin_cases i <;> simp [h0, h1]
  let L := S.linearEquivOfInjective hinj (by rw [finrank_euclideanSpace_fin, hE])
  let C := L.toContinuousLinearEquiv
  have hC : ∀ v, C v = v 0 • e1 + v 1 • e2 := fun v => rfl
  have b1 : ‖(C : EuclideanSpace ℝ (Fin 2) →L[ℝ] E)‖ ≤ √2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    rw [ContinuousLinearEquiv.coe_coe, hC, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    calc ‖v 0 • e1 + v 1 • e2‖ ≤ |v 0| + |v 1| := by
          refine (norm_add_le _ _).trans ?_; simp [norm_smul, ne1, ne2]
      _ ≤ √2 * √(‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
          rw [← Real.sqrt_mul (by norm_num)]
          apply Real.le_sqrt_of_sq_le
          simp only [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (|v 0| - |v 1|), sq_abs (v 0), sq_abs (v 1)]
  have b2 : ‖(C.symm : E →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ √5 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    rw [ContinuousLinearEquiv.coe_coe]
    set v := C.symm x
    have hx : x = v 0 • e1 + v 1 • e2 := by rw [← hC, C.apply_symm_apply]
    have ha : |v 0| ≤ ‖x‖ := by
      have h := g.le_opNorm x
      rw [hg, one_mul] at h
      have hgx : g x = v 0 := by rw [hx]; simp [hg1, hg2]
      rwa [hgx, Real.norm_eq_abs] at h
    have hb : |v 1| ≤ 2 * ‖x‖ := by
      have h' : v 1 • e2 = x - v 0 • e1 := by rw [hx]; abel
      have h := congrArg norm h'
      rw [norm_smul, ne2, mul_one, Real.norm_eq_abs] at h
      rw [h]
      calc ‖x - v 0 • e1‖ ≤ ‖x‖ + ‖v 0 • e1‖ := norm_sub_le _ _
        _ = ‖x‖ + |v 0| := by rw [norm_smul, ne1, mul_one, Real.norm_eq_abs]
        _ ≤ 2 * ‖x‖ := by linarith
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, show √5 * ‖x‖ = √(5 * ‖x‖ ^ 2) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]]
    apply Real.sqrt_le_sqrt
    have h0 := mul_self_le_mul_self (abs_nonneg _) ha
    have h1 := mul_self_le_mul_self (abs_nonneg _) hb
    simp only [abs_mul_abs_self] at h0 h1
    nlinarith
  unfold bmDist
  have hmem : ‖(C.symm : E →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ *
      ‖(C.symm.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] E)‖ ∈
      {r : ℝ | ∃ T : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
        r = ‖(T : E →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ *
          ‖(T.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] E)‖} := ⟨C.symm, rfl⟩
  refine (csInf_le ⟨0, ?_⟩ hmem).trans ?_
  · rintro r ⟨T, rfl⟩; positivity
  · rw [ContinuousLinearEquiv.symm_symm, show √10 = √5 * √2 by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num]
    exact mul_le_mul b2 b1 (norm_nonneg _) (Real.sqrt_nonneg _)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237917.main) := by
  intro h
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have h4 := h 4 (by norm_num) 2 (by norm_num)
  have hr : ((2 : ℕ) : ℝ) ^ |(4 : ℝ≥0∞).toReal - 2| = 4 := by
    rw [show |(4 : ℝ≥0∞).toReal - 2| = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hr] at h4
  have hle : dn (lp (fun _ : ℕ => ℝ) 4) 2 ≤ √10 := by
    unfold dn
    by_cases hne : {r : ℝ | ∃ E : Submodule ℝ (lp (fun _ : ℕ => ℝ) 4),
        Module.finrank ℝ E = 2 ∧ r = bmDist E (EuclideanSpace ℝ (Fin 2))}.Nonempty
    · exact csSup_le hne (by rintro r ⟨E, hE, rfl⟩; exact key E hE)
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]; positivity
  have hlt : √10 < 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith
