import OMAStatements.S_mo_481178
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481178.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _
    have h : ∀ f : Module.Dual ℤ (ZMod 2), f = 0 := by
      intro f
      refine LinearMap.ext fun x => ?_
      have h2 : x + x = 0 := by revert x; decide
      have := congrArg f h2
      rw [map_add, map_zero] at this
      show f x = 0
      omega
    refine ⟨fun d => (Module.evalEquiv R (Fin d → R)).bijective, h, fun e he => ?_⟩
    have : e 1 = e 0 := by
      refine LinearMap.ext fun f => ?_
      rw [h f, map_zero, map_zero]
    exact absurd (he this) (by decide)
  · intro Cl _ Cart K r hr hK hmin m
    have hK' : (r : ℤ) • K ∈ Cart := by rwa [natCast_zsmul]
    constructor
    · intro hm
      have hr0 : (r : ℤ) ≠ 0 := by omega
      have h1 : (m % (r:ℤ)) • K ∈ Cart := by
        rw [Int.emod_def, sub_zsmul, mul_comm, mul_zsmul]
        exact Cart.add_mem hm (Cart.neg_mem (Cart.zsmul_mem hK' _))
      have h2 := Int.emod_nonneg m hr0
      have h3 := Int.emod_lt_of_pos m (show (0:ℤ) < r by omega)
      apply Int.dvd_of_emod_eq_zero
      by_contra h4
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h2
      rw [hk, natCast_zsmul] at h1
      exact hmin k (by omega) (by omega) h1
    · rintro ⟨c, rfl⟩
      rw [mul_comm, mul_zsmul]
      exact Cart.zsmul_mem hK' _
  · intro ι a
    refine ⟨fun h i => (h i).le, fun h i => lt_of_lt_of_le (by norm_num) (h i), fun h i => (h i).le, ?_⟩
    norm_num
  · intro r x hr
    have h : (0:ℚ) < r := by exact_mod_cast hr
    refine ⟨mul_pos_iff_of_pos_left h, ?_, ?_⟩
    · simp [h.ne']
    · exact ⟨fun hh => by nlinarith, fun hh => mul_neg_of_pos_of_neg h hh⟩
