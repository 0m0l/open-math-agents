import OMAStatements.S_mo_74049
import Mathlib

-- Problem: mo-74049
-- Upstream: https://mathoverflow.net/questions/74049
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_74049.main := by
  intro H k V _ _ _ _ _ _ _ hc
  let A := OMA.S_mo_74049.avgMap H k V
  have formula (v : V) : A v = (Fintype.card H : k)⁻¹ • ∑ x : H, x • v := rfl
  have left (h : H) (v : V) : h • A v = A v := by
    rw [formula, ← smul_comm (Fintype.card H : k)⁻¹ h, Finset.smul_sum]
    simp_rw [← mul_smul]
    exact congrArg (fun w : V => (Fintype.card H : k)⁻¹ • w)
      (Equiv.sum_comp (Equiv.mulLeft h) (fun x : H => x • v))
  have fixed (v : V) (hv : ∀ h : H, h • v = v) : A v = v := by
    rw [formula]
    simp_rw [hv]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      inv_smul_smul₀ hc]
  refine ⟨fun v => fixed (A v) (fun h => left h v), ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨u, rfl⟩ h
      exact left h u
    · exact fun hv => ⟨v, fixed v hv⟩
  · intro h v
    refine ⟨left h v, ?_⟩
    change A (h • v) = A v
    rw [formula, formula]
    simp_rw [← mul_smul]
    exact congrArg (fun w : V => (Fintype.card H : k)⁻¹ • w)
      (Equiv.sum_comp (Equiv.mulRight h) (fun x : H => x • v))
