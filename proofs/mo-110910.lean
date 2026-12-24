import OMAStatements.S_mo_110910
namespace OMA.P_mo_110910

open OMA.S_mo_110910

noncomputable def φ : MonoidAlgebra ℤ_[2] Unit →+* ℚ_[2] :=
  (MonoidAlgebra.lift ℤ_[2] ℚ_[2] Unit 1).toRingHom

noncomputable instance instM : Module (MonoidAlgebra ℤ_[2] Unit) ℚ_[2] := Module.compHom ℚ_[2] φ

lemma top (k : ℕ) :
    pPowerSubmodule (MonoidAlgebra ℤ_[2] Unit) (ℚ_[2] × ℚ_[2]) 2 k = ⊤ := by
  unfold pPowerSubmodule
  rw [LinearMap.range_eq_top]
  intro x
  refine ⟨(x.1 / 2 ^ k, x.2 / 2 ^ k), ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  rw [← Nat.cast_smul_eq_nsmul ℚ_[2]]
  have h : ((2:ℚ_[2]) ^ k) ≠ 0 := pow_ne_zero _ two_ne_zero
  ext <;> simp [mul_div_cancel₀ _ h]

end OMA.P_mo_110910

/-- Counterexample: M = ℚ₂ × ℚ₂ (trivial Unit-action) is decomposable but 2-divisible, so every reduction is zero. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110910.main) := by
  intro h
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := ((h 2 Unit (ℚ_[2] × ℚ_[2])).1).mp ?_
  · obtain ⟨k, _, U, V, hU, _, _⟩ := h1
    apply hU
    have : Subsingleton (OMA.S_mo_110910.Reduction (MonoidAlgebra ℤ_[2] Unit) (ℚ_[2] × ℚ_[2]) 2 k) := by
      unfold OMA.S_mo_110910.Reduction
      rw [Submodule.Quotient.subsingleton_iff]
      exact OMA.P_mo_110910.top k
    exact Submodule.eq_bot_of_subsingleton
  · refine ⟨LinearMap.range (LinearMap.inl _ _ _), LinearMap.range (LinearMap.inr _ _ _), ?_, ?_,
      LinearMap.isCompl_range_inl_inr⟩
    · intro e
      have : ((1 : ℚ_[2]), (0 : ℚ_[2])) ∈ LinearMap.range
          (LinearMap.inl (MonoidAlgebra ℤ_[2] Unit) ℚ_[2] ℚ_[2]) := ⟨1, rfl⟩
      rw [e] at this
      simp at this
    · intro e
      have : ((0 : ℚ_[2]), (1 : ℚ_[2])) ∈ LinearMap.range
          (LinearMap.inr (MonoidAlgebra ℤ_[2] Unit) ℚ_[2] ℚ_[2]) := ⟨1, rfl⟩
      rw [e] at this
      simp at this
