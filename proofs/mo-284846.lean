import OMAStatements.S_mo_284846

theorem OMA.solution : type_of% @OMA.S_mo_284846.main := by
  intro G _ f
  constructor
  · intro h
    let T := LinearMap.mulRight (MonoidAlgebra ℝ G)ᵐᵒᵖ (MulOpposite.op f)
    obtain ⟨n, hn : ∀ m, n ≤ m → LinearMap.ker (T ^ n) = LinearMap.ker (T ^ m)⟩ :=
      monotone_stabilizes_iff_noetherian.mpr h T.iterateKer
    refine ⟨n, fun m hm => Set.ext fun g => ?_⟩
    change f ^ m * g = 0 ↔ f ^ n * g = 0
    simpa only [T, LinearMap.mem_ker, LinearMap.pow_mulRight, LinearMap.mulRight_apply,
      ← MulOpposite.op_pow, ← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff] using
      SetLike.ext_iff.mp (hn m hm).symm (MulOpposite.op g)
  · intro _ m hm
    let T := LinearMap.mulLeft ℝ f
    -- The dimension formula is adapted from `same_dimension` in mo-453901.lean.
    have hdim : Module.finrank ℝ (MonoidAlgebra ℝ G) = Fintype.card G :=
      Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℝ)
    have hker : LinearMap.ker (T ^ m) = LinearMap.ker (T ^ Fintype.card G) := by
      rw [← hdim]
      exact Module.End.ker_pow_eq_ker_pow_finrank_of_le (hdim.trans_le hm)
    refine Set.ext fun g => ?_
    change f ^ m * g = 0 ↔ f ^ Fintype.card G * g = 0
    simpa only [T, LinearMap.mem_ker, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply] using
      SetLike.ext_iff.mp hker g
