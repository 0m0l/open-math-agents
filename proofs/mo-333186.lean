import OMAStatements.S_mo_333186
import Mathlib
-- Credit: @pankajarm

theorem x216w7_ne {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (α : E →ₗ[K] K) (e₀ : E) (h : α e₀ = 1) (v : LinearMap.ker α) : e₀ + (v : E) ≠ 0 := by
  intro h0
  have := congrArg α h0
  rw [map_add, h, LinearMap.mem_ker.mp v.2, map_zero] at this
  rw [add_zero] at this
  exact one_ne_zero this

theorem x216w7_alpha {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (α : E →ₗ[K] K) (e₀ : E) (h : α e₀ = 1) (v : LinearMap.ker α) :
    ∃ a : Kˣ, (Projectivization.mk K (e₀ + (v : E)) (x216w7_ne α e₀ h v)).rep = a • (e₀ + (v : E))
      ∧ α (Projectivization.mk K (e₀ + (v : E)) (x216w7_ne α e₀ h v)).rep = a := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K (e₀ + (v : E)) (x216w7_ne α e₀ h v)
  refine ⟨a, ha.symm, ?_⟩
  rw [← ha, Units.smul_def, map_smul, map_add, h, LinearMap.mem_ker.mp v.2]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_333186.main := by
  intro K E _ _ _ α e₀ h
  refine ⟨{ toFun := fun v => ⟨Projectivization.mk K (e₀ + (v : E)) (x216w7_ne α e₀ h v), ?_⟩
            invFun := fun p => ⟨(α p.1.rep)⁻¹ • p.1.rep - e₀, ?_⟩
            left_inv := ?_
            right_inv := ?_ }⟩
  · obtain ⟨a, -, ha⟩ := x216w7_alpha α e₀ h v
    rw [ha]; exact a.ne_zero
  · rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, inv_mul_cancel₀ p.2, h, sub_self]
  · intro v
    apply Subtype.ext
    obtain ⟨a, h1, h2⟩ := x216w7_alpha α e₀ h v
    simp only
    rw [h2, h1, Units.smul_def, smul_smul, inv_mul_cancel₀ a.ne_zero, one_smul, add_sub_cancel_left]
  · intro p
    apply Subtype.ext
    simp only
    have hr : (α p.1.rep)⁻¹ • p.1.rep ≠ 0 := smul_ne_zero (inv_ne_zero p.2) p.1.rep_nonzero
    have : Projectivization.mk K (e₀ + ((α p.1.rep)⁻¹ • p.1.rep - e₀)) (by simpa using hr)
        = Projectivization.mk K p.1.rep p.1.rep_nonzero := by
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨(α p.1.rep)⁻¹, by simp⟩
    convert this.trans (Projectivization.mk_rep _) using 2
