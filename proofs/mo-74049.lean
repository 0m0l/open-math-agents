import OMAStatements.S_mo_74049

open OMA.S_mo_74049

theorem OMA.solution : type_of% @OMA.S_mo_74049.main := by
  intro H k V _ _ _ _ _ _ _ hcard
  have avg (v : V) : avgMap H k V v = (Fintype.card H : k)⁻¹ • ∑ g : H, g • v := rfl
  have left (h : H) (v : V) : h • avgMap H k V v = avgMap H k V v := by
    rw [avg, ← smul_comm (Fintype.card H : k)⁻¹ h]
    have hsum : h • (∑ g : H, g • v) = ∑ g : H, h • g • v :=
      map_sum (DistribSMul.toAddMonoidHom V h) (fun g : H => g • v) Finset.univ
    rw [hsum]
    simp only [← mul_smul]
    exact congrArg ((Fintype.card H : k)⁻¹ • ·)
      (Equiv.sum_comp (Equiv.mulLeft h) (fun g : H => g • v))
  have fixed (v : V) (hv : ∀ h : H, h • v = v) : avgMap H k V v = v := by
    rw [avg]
    simp only [hv, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  refine ⟨fun v => fixed _ (fun h => left h v), ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨w, rfl⟩ h
      exact left h w
    · exact fun hv => ⟨v, fixed v hv⟩
  · intro h v
    refine ⟨left h v, ?_⟩
    rw [avg, avg]
    simp only [← mul_smul]
    exact congrArg ((Fintype.card H : k)⁻¹ • ·)
      (Equiv.sum_comp (Equiv.mulRight h) (fun g : H => g • v))
