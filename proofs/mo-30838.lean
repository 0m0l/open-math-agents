import OMAStatements.S_mo_30838
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_30838.main := by
  refine ⟨?_, ?_⟩
  · intro R _ _ h
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1:R) ∈ nilradical R := htop ▸ Submodule.mem_top
      rw [mem_nilradical] at h1
      exact not_isNilpotent_one h1
    · intro a b hab
      simp only [mem_nilradical] at *
      obtain ⟨n, hn⟩ := hab
      rw [mul_pow] at hn
      by_cases hb : b ^ n = 0
      · exact Or.inr ⟨n, hb⟩
      · obtain ⟨m, hm⟩ := h (a ^ n) ⟨b ^ n, hb, hn⟩
        exact Or.inl ⟨n * m, by rw [pow_mul, hm]⟩
  · intro hall
    letI : Module ℤᵐᵒᵖ (ZMod 2) := Module.compHom _ (RingEquiv.toOpposite ℤ).symm.toRingHom
    haveI : IsCentralScalar ℤ (ZMod 2) := ⟨fun r m => rfl⟩
    have hnil : ∀ x : TrivSqZeroExt ℤ (ZMod 2), IsNilpotent x ↔ x.fst = 0 := by
      intro x
      constructor
      · intro hx
        exact (hx.map (TrivSqZeroExt.fstHom ℤ ℤ (ZMod 2))).eq_zero
      · intro hx
        refine ⟨2, ?_⟩
        ext <;> simp [pow_two, TrivSqZeroExt.snd_mul, hx]
    have hirr : IrreducibleSpace (PrimeSpectrum (TrivSqZeroExt ℤ (ZMod 2))) := by
      rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
      refine ⟨?_, ?_⟩
      · intro htop
        have h1 : (1 : TrivSqZeroExt ℤ (ZMod 2)) ∈ nilradical _ := htop ▸ Submodule.mem_top
        rw [mem_nilradical, hnil] at h1
        simp at h1
      · intro a b hab
        simp only [mem_nilradical, hnil] at *
        rw [TrivSqZeroExt.fst_mul] at hab
        exact mul_eq_zero.mp hab
    have hnt : Nontrivial (TrivSqZeroExt ℤ (ZMod 2)) := ⟨⟨0, 1, fun h => by
      have := congrArg TrivSqZeroExt.fst h; simp at this⟩⟩
    have := hall (TrivSqZeroExt ℤ (ZMod 2)) hnt hirr (TrivSqZeroExt.inl 2)
      ⟨TrivSqZeroExt.inr 1, fun h => by
        have := congrArg TrivSqZeroExt.snd h; simp at this, by
        rw [TrivSqZeroExt.inl_mul_inr]
        ext
        · simp
        · simp only [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero]
          decide⟩
    rw [hnil] at this
    simp at this
