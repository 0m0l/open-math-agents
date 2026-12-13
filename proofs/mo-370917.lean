import OMAStatements.S_mo_370917
import Mathlib

-- MathOverflow 370917, the comment on the divided power algebra. (→) The polynomials p with
-- n! p_n ∈ ℤ for all n contain the generators and are closed under products, since
-- (i+j)! p_i q_j = binom(i+j, i) (i! p_i)(j! q_j). (←) p = Σ_n (n! p_n) · xⁿ/n!, a ℤ-combination
-- of 1 and the generators.

namespace OMA.Proof_mo_370917

open Polynomial OMA.S_mo_370917

theorem main_proof : ∀ p : ℚ[X], p ∈ R ↔ ∀ n : ℕ, ∃ c : ℤ, (n.factorial : ℚ) * p.coeff n = c := by
  intro p
  constructor
  · intro hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      intro n
      rw [coeff_C_mul, coeff_X_pow]
      by_cases h : n = m + 1
      · subst h
        refine ⟨1, ?_⟩
        have : ((m + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        rw [if_pos rfl]
        field_simp
        simp
      · exact ⟨0, by rw [if_neg h]; simp⟩
    | algebraMap z =>
      intro n
      rw [Polynomial.algebraMap_apply, show algebraMap ℤ ℚ z = (z : ℚ) from rfl, coeff_C]
      by_cases h : n = 0
      · subst h; exact ⟨z, by simp⟩
      · exact ⟨0, by rw [if_neg h]; simp⟩
    | add x y _ _ hx hy =>
      intro n
      obtain ⟨a, ha⟩ := hx n
      obtain ⟨b, hb⟩ := hy n
      exact ⟨a + b, by rw [coeff_add, mul_add, ha, hb]; push_cast; ring⟩
    | mul x y _ _ hx hy =>
      choose a ha using hx
      choose b hb using hy
      intro n
      refine ⟨∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ((n.choose ij.1 : ℕ) : ℤ) * a ij.1 * b ij.2, ?_⟩
      rw [coeff_mul, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun ij hij => ?_
      obtain ⟨i, j⟩ := ij
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      subst hij
      have hf := Nat.add_choose_mul_factorial_mul_factorial i j
      have hf2 : (i + j).factorial = (i + j).choose i * i.factorial * j.factorial := by
        rw [Nat.choose_symm_add]; exact hf.symm
      have hf' : ((i + j).factorial : ℚ) =
          ((i + j).choose i : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ) := by
        exact_mod_cast hf2
      simp only
      rw [← ha i, ← hb j, hf']
      ring
  · intro h
    choose c hc using h
    rw [p.as_sum_range_C_mul_X_pow]
    refine Subalgebra.sum_mem _ fun n _ => ?_
    have hfac : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hterm : C (p.coeff n) * X ^ n = c n • (C ((n.factorial : ℚ)⁻¹) * X ^ n) := by
      rw [zsmul_eq_mul, ← mul_assoc, show ((c n : ℤ) : ℚ[X]) = C ((c n : ℚ)) by simp, ← C_mul,
        ← hc n]
      congr 2
      field_simp
    rw [hterm]
    refine Subalgebra.zsmul_mem _ ?_ _
    rcases n with _ | m
    · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, mul_one]
      exact Subalgebra.one_mem _
    · exact Algebra.subset_adjoin ⟨m, rfl⟩

end OMA.Proof_mo_370917

open OMA.Proof_mo_370917 in
theorem OMA.solution : type_of% @OMA.S_mo_370917.main := main_proof
