import OMAStatements.S_mo_232708
import Mathlib

-- Problem: mo-232708
-- Upstream: https://mathoverflow.net/questions/232708
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_232708.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ _ V _ _ B h hs hp hn
    constructor
    · apply eq_bot_iff.mpr
      intro x hx
      rw [LinearMap.mem_ker] at hx
      rw [Submodule.mem_bot]
      by_contra hne
      have ht := hn x (by rw [hs, hx, LinearMap.zero_apply]) hne
      rw [hx, LinearMap.zero_apply] at ht
      exact lt_irrefl _ ht
    · intro v
      exact ⟨B h v / B h h, by
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne', sub_self]⟩
  · intro K _ U V _ _ _ _ _ _ p A C L hf hg hl hr
    let e : A ≃ₗ[K] C :=
      { toFun := fun x => ⟨L x, hf x x.property⟩
        invFun := fun y => ⟨L.symm y, hg y y.property⟩
        left_inv := fun x => Subtype.ext (L.symm_apply_apply x)
        right_inv := fun y => Subtype.ext (L.apply_symm_apply y)
        map_add' := fun x y => Subtype.ext (map_add L x.val y.val)
        map_smul' := fun c x => Subtype.ext (map_smul L c x.val) }
    refine ⟨e.finrank_eq, fun x hx h => hl x hx (fun y hy => h _ (hf y hy)), ?_⟩
    intro y hy h
    apply L.symm.injective
    rw [map_zero]
    apply hr _ (hg y hy)
    intro x hx
    rw [L.apply_symm_apply]
    exact h x hx
  · intro K _ A B _ _ _ _ _ _ Φ
    have q : Module.finrank K (A ⧸ LinearMap.ker Φ) =
        Module.finrank K (B ⧸ LinearMap.ker Φ.flip) := by
      rw [(Subspace.quotEquivAnnihilator (LinearMap.ker Φ)).finrank_eq,
        Φ.flip.quotKerEquivRange.finrank_eq, LinearMap.dualAnnihilator_ker_eq_range_flip]
    refine ⟨q, fun h => ?_⟩
    rw [← (LinearMap.ker Φ).finrank_quotient_add_finrank,
      ← (LinearMap.ker Φ.flip).finrank_quotient_add_finrank, q, add_right_inj] at h
    rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero, h]
