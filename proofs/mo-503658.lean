import OMAStatements.S_mo_503658
import Mathlib

-- Problem: mo-503658
-- Upstream: https://mathoverflow.net/questions/503658
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_503658
open Polynomial

lemma rev {F : Type} [Field F] (p : F[X]) (hp : p ≠ 0) (a : F) (ha : a ≠ 0) :
    p.reverse.rootMultiplicity a⁻¹ = p.rootMultiplicity a := by
  let _ := invertibleOfNonzero ha
  obtain ⟨q, hq, hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have hn' : ¬ q.reverse.IsRoot a⁻¹ := by
    have e := eval₂_reverse_eq_zero_iff (RingHom.id F) a q
    rw [invOf_eq_inv, eval₂_id, eval₂_id] at e
    exact fun h => hn (dvd_iff_isRoot.mpr (e.mp h))
  have hl : (X - C a).reverse = C (-a) * (X - C a⁻¹) := by
    have hx : (X : F[X]).reverse = 1 := by
      simpa [show (1 : F[X]).reverse = 1 by simpa using reverse_C (1 : F)] using reverse_mul_X (1 : F[X])
    rw [sub_eq_add_neg, ← map_neg, reverse_add_C, hx, natDegree_X, pow_one,
      mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ ha, map_neg, map_neg, map_one]
    ring
  have hpow (n : ℕ) : ((X - C a)^n).reverse = C (-a)^n * (X - C a⁻¹)^n := by
    rw [← mul_pow, ← hl]
    induction n with
    | zero => simp [show (1 : F[X]).reverse = 1 by simpa using reverse_C (1 : F)]
    | succ n ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]
  have hne : p.reverse ≠ 0 := mt reverse_eq_zero.mp hp
  conv_lhs => rw [hq, reverse_mul_of_domain, hpow]
  rw [hq, reverse_mul_of_domain, hpow] at hne
  rw [rootMultiplicity_mul hne, rootMultiplicity_eq_zero hn', add_zero,
    rootMultiplicity_mul (left_ne_zero_of_mul hne), ← map_pow, rootMultiplicity_C,
    zero_add, rootMultiplicity_X_sub_C_pow]

end OMA.Aux_mo_503658

open Module.End LinearMap Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_503658.main := by
  intro F _ V _ _ _ f μ
  refine ⟨finrank_maxGenEigenspace_eq f μ, finrank_genEigenspace_le f μ, ?_, ?_⟩
  · constructor
    · intro h
      have hle := eigenspace_le_genEigenspace (f := f) (μ := μ) (k := 2) (by decide)
      rw [Nat.cast_ofNat] at hle
      apply Eq.symm
      apply Submodule.eq_of_le_of_finrank_le hle
      rw [h]
      simpa using finrank_genEigenspace_le f μ 2
    · intro h
      have he : f.eigenspace μ = f.maxGenEigenspace μ := by
        apply le_antisymm eigenspace_le_maxGenEigenspace
        intro x hx
        obtain ⟨n, hn⟩ := (f.mem_maxGenEigenspace μ x).mp hx
        clear hx
        induction n generalizing x with
        | zero =>
          simp only [pow_zero, Module.End.one_apply] at hn
          exact hn.symm ▸ (f.eigenspace μ).zero_mem
        | succ n ih =>
          rw [pow_succ, Module.End.mul_apply] at hn
          have hy := ih hn
          rw [eigenspace_def, mem_ker] at hy
          rw [← h]
          change x ∈ f.genEigenspace μ (↑(2 : ℕ))
          rw [mem_genEigenspace_nat, mem_ker, pow_two, Module.End.mul_apply]
          exact hy
      rw [he, finrank_maxGenEigenspace_eq]
  · intro hμ
    have hr := OMA.Aux_mo_503658.rev f.charpoly (charpoly_monic f).ne_zero μ hμ
    refine ⟨hr, ?_⟩
    intro M _ _ _ ι hi hf P Q hP hQ
    refine ⟨?_, rootMultiplicity_eq_zero hP, rootMultiplicity_eq_zero hQ⟩
    rw [hr, ← finrank_range_of_inj hi]
    apply le_trans _ (finrank_eigenspace_le f μ)
    apply Submodule.finrank_mono
    rintro _ ⟨x, rfl⟩
    exact mem_eigenspace_iff.mpr (hf x)
