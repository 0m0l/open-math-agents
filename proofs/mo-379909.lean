import OMAStatements.S_mo_379909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379909.main := by
  have gen : ∀ (K k : Type) [Field K] [Field k] (p : ℕ), (p : K) ≠ 0 → (p : k) = 0 →
      (¬ Nonempty (K →+* k)) ∧ (¬ Nonempty (Module K k)) := by
    intro K k _ _ p hK hk
    refine ⟨fun ⟨f⟩ => ?_, fun ⟨m⟩ => ?_⟩
    · have : f (p : K) = 0 := by rw [map_natCast]; exact hk
      exact hK ((map_eq_zero f).1 this)
    · letI := m
      have h1 : (p : K) • (1 : k) = 0 := by
        rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]; exact hk
      have : (1 : k) = 0 := by
        have := congrArg (fun x => (p : K)⁻¹ • x) h1
        simp only [smul_zero, smul_smul, inv_mul_cancel₀ hK, one_smul] at this
        exact this
      exact one_ne_zero this
  refine ⟨fun K k _ _ _ p _ hp => gen K k p (by exact_mod_cast hp) (CharP.cast_eq_zero k p), fun p _ => ?_⟩
  apply gen _ _ p (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hmem : (p : PadicInt p) ∈ IsLocalRing.maximalIdeal (PadicInt p) := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl
  have := (IsLocalRing.residue_eq_zero_iff (p : PadicInt p)).2 hmem
  rw [map_natCast] at this
  exact this
