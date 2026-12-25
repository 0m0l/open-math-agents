import OMAStatements.S_mo_396760

open OMA.S_mo_396760

theorem OMA.solution : type_of% @OMA.S_mo_396760.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R S _ _ _ _ _ r u v
    refine ⟨?_, map_mul (Algebra.norm R) u v⟩
    rw [show Algebra.lmul R S (algebraMap R S r) =
      r • LinearMap.id by
        ext x
        exact Algebra.smul_def r x |>.symm]
    simp [LinearMap.det_smul]
  · intro m gX gY Rpi degL degPiL degPiO hm hRH hL hO
    constructor
    · nlinarith
    constructor
    · linarith
    constructor <;> intro h <;> nlinarith
  · intro gX k h
    dsimp
    constructor <;> omega
  · intro K _ E0 E1 E2 E3 _ _ _ _ _ _ _ _ _ _ _ _
      f0 f1 f2 hi hs h01 h12
    have h0 := LinearMap.finrank_range_of_inj hi
    have h1 := LinearMap.finrank_range_add_finrank_ker f1
    have h2 := LinearMap.finrank_range_add_finrank_ker f2
    rw [← h01, h0, h12] at h1
    rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h2
    constructor
    · omega
    · intro h
      omega
  · intro K _ k c
    have hs : Function.Surjective (evalZero K k) := by
      intro x
      refine ⟨⟨Polynomial.C x, ?_⟩, ?_⟩
      · rw [Polynomial.mem_degreeLT]
        exact (Polynomial.degree_C_le).trans_lt (by exact_mod_cast Nat.zero_lt_succ k)
      · simp [evalZero]
    have hdim := LinearMap.finrank_range_add_finrank_ker (evalZero K k)
    have hpoly : Module.finrank K (Polynomial.degreeLT K (k + 1)) = k + 1 := by
      simpa using (Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K (k + 1)))
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, hpoly] at hdim
    have hcoh : (p1H0 (k : ℤ) : ℤ) = (k : ℤ) + 1 := by
      rw [p1H0, if_pos (Int.natCast_nonneg k), Int.toNat_of_nonneg (by omega)]
    refine ⟨hs, by omega, ?_, ?_⟩
    · rw [hcoh, add_mul, one_mul]
    · intro hk hc h
      rw [hcoh, add_mul, one_mul] at h
      have hz : (k : ℤ) * c = 0 := by linarith
      rcases mul_eq_zero.mp hz with hz | hz
      · omega
      · exact hc hz
  · norm_num [p1H0, p1H1, eq_comm]
