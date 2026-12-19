import OMAStatements.S_mo_336311

open OMA.S_mo_336311

namespace OMA.P_mo_336311
open Polynomial

lemma irr3 : Irreducible (X ^ 2 + C (3 : ℚ)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_add_C]; simp
  · intro x hx
    simp at hx
    nlinarith [sq_nonneg x]

lemma re_zero (α : ℂ) (h : α ^ 2 + 3 = 0) : α.re = 0 := by
  have h1 : (α ^ 2 + 3).re = 0 := by rw [h]; simp
  have h2 : (α ^ 2 + 3).im = 0 := by rw [h]; simp
  simp [pow_two] at h1 h2
  by_contra hne
  have : α.im = 0 := by
    rcases mul_eq_zero.mp (show α.re * α.im = 0 by linarith) with h | h
    · exact absurd h hne
    · exact h
  rw [this] at h1
  nlinarith [sq_nonneg α.re]

lemma adj_form (γ : ℂ) (a : ℤ) (hγ : γ ^ 2 = -3 * (a : ℂ) ^ 2) (z : ℂ)
    (hz : z ∈ Algebra.adjoin ℤ ({γ} : Set ℂ)) : ∃ m n : ℤ, z = m + n * γ := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨0, 1, by simp [hx]⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, n, rfl⟩ := hx
    obtain ⟨m', n', rfl⟩ := hy
    exact ⟨m + m', n + n', by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, n, rfl⟩ := hx
    obtain ⟨m', n', rfl⟩ := hy
    refine ⟨m * m' - 3 * a ^ 2 * n * n', m * n' + n * m', ?_⟩
    push_cast
    linear_combination (n * n' : ℂ) * hγ

end OMA.P_mo_336311

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_336311.main := by
  refine ⟨X ^ 2 + C (C 3), monic_X_pow_add_C _ (by norm_num), natDegree_X_pow_add_C, ?_,
    ⟨X ^ 2 + C (C 3), by simp <;> exact (map_ofNat C 3).symm⟩, ?_⟩
  · apply Monic.irreducible_of_irreducible_map (Polynomial.evalRingHom (0 : ℚ))
    · exact monic_X_pow_add_C _ (by norm_num)
    · simpa using OMA.P_mo_336311.irr3
  · intro x
    have hp : (X ^ 2 + C (C (3 : ℚ))).map (Polynomial.evalRingHom x) = X ^ 2 + C 3 := by simp
    simp only [hp]
    refine ⟨OMA.P_mo_336311.irr3, ?_⟩
    intro α hα a ha
    have hα2 : α ^ 2 + 3 = 0 := by simpa using hα
    have hre := OMA.P_mo_336311.re_zero α hα2
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    refine ⟨(1 + α) / 2, ?_, ?_, ?_⟩
    · have hγ : (a : ℂ) * α ∈ IntermediateField.adjoin ℚ ({(a : ℂ) * α} : Set ℂ) :=
        IntermediateField.mem_adjoin_simple_self ℚ _
      have hA : (a : ℂ) ∈ IntermediateField.adjoin ℚ ({(a : ℂ) * α} : Set ℂ) := by
        have := (IntermediateField.adjoin ℚ ({(a : ℂ) * α} : Set ℂ)).algebraMap_mem (a : ℚ)
        simpa only [eq_intCast, eq_ratCast, Rat.cast_intCast, Rat.cast_ofNat, map_ofNat] using this
      have hα' : (1 + α) / 2 = (1 + ((a : ℂ) * α) / (a : ℂ)) / 2 := by
        rw [mul_div_cancel_left₀ _ ha']
      have h2 : (2 : ℂ) ∈ IntermediateField.adjoin ℚ ({(a : ℂ) * α} : Set ℂ) := by
        have := (IntermediateField.adjoin ℚ ({(a : ℂ) * α} : Set ℂ)).algebraMap_mem (2 : ℚ)
        simpa only [eq_intCast, eq_ratCast, Rat.cast_intCast, Rat.cast_ofNat, map_ofNat] using this
      rw [hα']
      exact div_mem (add_mem (one_mem _) (div_mem hγ hA)) h2
    · refine ⟨X ^ 2 - X + 1, ?_, ?_⟩
      · have : (X ^ 2 - X + 1 : ℤ[X]) = X ^ 2 + (-X + 1) := by ring
        rw [this]
        apply Monic.add_of_left (monic_X_pow 2)
        refine lt_of_le_of_lt (degree_add_le _ _) ?_
        simp only [degree_neg, degree_X, degree_one]
        rw [degree_X_pow]
        decide
      · simp
        linear_combination hα2 / 4
    · intro hmem
      obtain ⟨m, n, h⟩ := OMA.P_mo_336311.adj_form ((a : ℂ) * α) a
        (by linear_combination (a : ℂ) ^ 2 * hα2) _ hmem
      have := congrArg Complex.re h
      simp [hre] at this
      have h2 : (1 : ℝ) = 2 * m := by linarith
      have h3 : (1 : ℤ) = 2 * m := by exact_mod_cast h2
      omega
