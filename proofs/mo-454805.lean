import OMAStatements.S_mo_454805

/-!
Proof for MathOverflow 454805: Weyl's unitarization averaging trick gives a `G`-invariant,
Hermitian, positive-definite sesquilinear form on `V`.
Credit: @yhay81
-/

open OMA.S_mo_454805 in
theorem OMA.solution : type_of% @OMA.S_mo_454805.main := by
  intro G V _ _ _ _ ρ
  refine ⟨?_, ?_, ?_⟩
  · intro h u v
    unfold averagedForm
    have hmul : ∀ g : G, inner ℂ (ρ g (ρ h u)) (ρ g (ρ h v)) =
        inner ℂ (ρ (g * h) u) (ρ (g * h) v) := by
      intro g
      rw [map_mul, Module.End.mul_apply, Module.End.mul_apply]
    simp_rw [hmul]
    exact Equiv.sum_comp (Equiv.mulRight h) (fun g : G => inner ℂ (ρ g u) (ρ g v))
  · intro u v
    unfold averagedForm
    rw [star_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    exact inner_conj_symm (ρ g v) (ρ g u)
  · intro u
    unfold averagedForm
    have hself : ∀ g : G, inner ℂ (ρ g u) (ρ g u) = ((‖ρ g u‖ ^ 2 : ℝ) : ℂ) := by
      intro g
      rw [inner_self_eq_norm_sq_to_K]
      simp
    simp_rw [hself]
    rw [← Complex.ofReal_sum]
    refine ⟨?_, Complex.ofReal_im _, ?_⟩
    · rw [Complex.ofReal_re]
      exact Finset.sum_nonneg fun g _ => sq_nonneg _
    · rw [Complex.ofReal_re]
      constructor
      · intro h0
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => sq_nonneg ‖ρ g u‖)).mp h0
        have h1 : ‖ρ 1 u‖ ^ 2 = 0 := hterm 1 (Finset.mem_univ 1)
        rw [map_one, Module.End.one_apply] at h1
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
      · rintro rfl
        simp
