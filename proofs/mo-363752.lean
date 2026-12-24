import OMAStatements.S_mo_363752
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_363752.main := by
  intro R _ _ π hπ C _ _ _ d hdd htf hac
  constructor
  · intro k x hx
    have key : LinearMap.ker (d (2*k+1)) ≤ LinearMap.range (d (2*k)) := by
      apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := Ideal.span {π})
        (IsNoetherian.noetherian _)
      · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_le]
        simpa using hπ
      · intro a ha
        rw [LinearMap.mem_ker] at ha
        obtain ⟨y, w, h⟩ := hac k a 0 (by simp [ha])
        have hy : d (2*k+1) y = 0 := by
          apply htf
          have := congrArg (d (2*k+1)) h
          rw [ha, map_add, map_smul, hdd, add_zero] at this
          exact this.symm
        have m : d (2*k) w + π • y ∈ LinearMap.range (d (2*k)) ⊔ Ideal.span {π} • LinearMap.ker (d (2*k+1)) :=
          Submodule.add_mem_sup ⟨w, rfl⟩
            (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self π) hy)
        rw [add_comm (d (2*k) w), ← h] at m
        exact m
    exact key hx
  · rintro k x _ ⟨y, hy⟩
    obtain ⟨y', w, h⟩ := hac k y x hy
    refine ⟨y', ?_⟩
    have : π • (d (2*k+1) y' - x) = 0 := by
      have e := congrArg (d (2*k+1)) h
      rw [hy, map_add, map_smul, hdd, add_zero] at e
      rw [smul_sub, ← e, sub_self]
    exact sub_eq_zero.mp (htf _ _ this)
