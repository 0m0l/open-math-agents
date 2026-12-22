import OMAReductions.R_mo_501037_R1

-- Step mo-501037.R1.H1: hypothesis H1 of reduction mo-501037.R1
-- Credit: @qadmium
-- H1 := ∀ (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)],     ∀ (M : Submodule ℝ (Lp01 p)) (H : Submodule ℝ M),       (∃ e : M ≃L[ℝ] lp (fun _ : ℕ => ℝ) 2,         ∀ x : M, x ∈ H ↔ e x 0 = 0) →       Nonempty (M ≃L[ℝ] H)

lemma OMA.shift_range :
    ∃ s : lp (fun _ : ℕ => ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2,
      ∀ x, (∃ y, s y = x) ↔ x 0 = 0 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  let shift : lp (fun _ : ℕ => ℝ) 2 → lp (fun _ : ℕ => ℝ) 2 := fun x =>
    ⟨fun n => Nat.casesOn (motive := fun _ => ℝ) n 0 (fun i => x i), by
      apply memℓp_gen
      apply (summable_nat_add_iff 1).mp
      exact Memℓp.summable hp (lp.memℓp x)⟩
  let s : lp (fun _ : ℕ => ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
    { toFun := shift
      map_add' := by
        intro x y
        apply lp.ext
        funext n
        cases n with
        | zero => exact (zero_add (0 : ℝ)).symm
        | succ i => rfl
      map_smul' := by
        intro c x
        apply lp.ext
        funext n
        cases n with
        | zero => exact (smul_zero c : c • (0 : ℝ) = 0).symm
        | succ i => rfl
      norm_map' := by
        intro x
        change ‖shift x‖ = ‖x‖
        have h0 : shift x 0 = 0 := rfl
        rw [lp.norm_eq_tsum_rpow hp (shift x), lp.norm_eq_tsum_rpow hp x,
          (Memℓp.summable hp (lp.memℓp (shift x))).tsum_eq_zero_add, h0, norm_zero,
          Real.zero_rpow hp.ne', zero_add] }
  refine ⟨s, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    rfl
  · intro hx
    have ht : Memℓp (fun n : ℕ => x (n + 1)) 2 :=
      memℓp_gen ((Memℓp.summable hp (lp.memℓp x)).comp_injective Nat.succ_injective)
    refine ⟨⟨_, ht⟩, lp.ext ?_⟩
    funext n
    cases n with
    | zero => exact hx.symm
    | succ i => rfl

theorem OMA.solution : OMA.R_mo_501037_R1.H1 := by
  intro p _ M H h
  obtain ⟨e, he⟩ := h
  obtain ⟨s, hs⟩ := OMA.shift_range
  have hmap : LinearMap.range s.toLinearMap = H.map e.toLinearEquiv.toLinearMap := by
    ext x
    change (∃ y, s y = x) ↔ ∃ y ∈ H, e y = x
    rw [hs]
    constructor
    · intro hx
      exact ⟨e.symm x, (he _).mpr (by rwa [e.apply_symm_apply]), e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      exact (he y).mp hy
  exact ⟨((e.trans s.equivRange.toContinuousLinearEquiv).trans
    (ContinuousLinearEquiv.ofEq _ _ hmap)).trans (e.submoduleMap H).symm⟩
