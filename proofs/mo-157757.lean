import OMAStatements.S_mo_157757

open Submodule Module

theorem OMA.solution : type_of% @OMA.S_mo_157757.main := by
  intro K R E _ _ _ _ _ _ e I d Q hi hq hs prod rem J
  have kill : Q ≤ LinearMap.ker d := by
    rw [hq]
    apply Submodule.span_le.mpr
    rintro _ ⟨u, v, hu, hv, rfl⟩
    change d (u*v) = 0
    rw [prod, hu, hv, zero_smul, zero_smul, add_zero]
  refine ⟨?_, ?_, inferInstance, ?_⟩
  · intro x hx
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨y, hy, rem _ (by rw [map_sub, hx, hi y hy, sub_zero])
        (by rw [map_sub, he, sub_self])⟩
    · rintro ⟨y, hy, h⟩
      have hd := LinearMap.mem_ker.mp (kill h)
      rw [map_sub, sub_eq_zero] at hd
      exact ⟨y, hy, hd.symm⟩
  · intro z
    obtain ⟨w, rfl⟩ := J.mkQ_surjective z
    obtain ⟨x, rfl⟩ := hs w
    have one : d 1 = 0 := by
      have eq := prod 1 1
      simp only [one_mul, map_one, one_smul] at eq
      exact add_left_cancel (show d 1 + d 1 = d 1 + 0 by rw [← eq, add_zero])
    refine ⟨x - e x • (1 : R), ?_, ?_⟩
    · simp
    · rw [map_sub, map_smul, one, smul_zero, sub_zero]
  · exact Submodule.finrank_quotient_add_finrank J
