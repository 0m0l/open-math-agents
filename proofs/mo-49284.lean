import OMAStatements.S_mo_49284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_49284.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M _ deg hmul hzero F
    induction h : deg F using Nat.strong_induction_on generalizing F with
    | _ n ih =>
      by_cases h1 : F = 1
      · exact ⟨[], by simp, by simp [h1]⟩
      by_cases hp : OMA.S_mo_49284.IsPrim F
      · exact ⟨[F], by simpa using hp, by simp⟩
      have : ∃ A B : M, F = A * B ∧ A ≠ 1 ∧ B ≠ 1 := by
        by_contra hc
        apply hp
        refine ⟨h1, fun A B hAB => ?_⟩
        by_contra hd
        rw [not_or] at hd
        exact hc ⟨A, B, hAB, hd.1, hd.2⟩
      obtain ⟨A, B, hAB, hA, hB⟩ := this
      have hA' : deg A ≠ 0 := fun h => hA ((hzero A).1 h)
      have hB' : deg B ≠ 0 := fun h => hB ((hzero B).1 h)
      have hs : deg F = deg A + deg B := by rw [hAB, hmul]
      obtain ⟨L1, p1, e1⟩ := ih (deg A) (by omega) A rfl
      obtain ⟨L2, p2, e2⟩ := ih (deg B) (by omega) B rfl
      refine ⟨L1 ++ L2, ?_, by rw [List.prod_append, e1, e2, hAB]⟩
      intro P hP
      rcases List.mem_append.1 hP with h | h
      · exact p1 P h
      · exact p2 P h
  · intro M _ deg h1 hmul L
    induction L with
    | nil => simpa using h1
    | cons a L ih => simp [hmul, ih]
  · intro a b ha hb
    simp [ha, hb]
  · intro a b C₁ C₂ ε h1 h2 ha hb n hn
    have key : ∀ d ∈ n.divisors, ‖a d * b (n / d)‖ ≤ C₁ * C₂ * (n:ℝ) ^ ε := by
      intro d hd
      have hdn := Nat.dvd_of_mem_divisors hd
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hq : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd1
      have e : (d:ℝ) * ((n / d : ℕ) : ℝ) = n := by
        exact_mod_cast Nat.mul_div_cancel' hdn
      rw [norm_mul]
      calc ‖a d‖ * ‖b (n / d)‖ ≤ (C₁ * (d:ℝ)^ε) * (C₂ * ((n/d : ℕ):ℝ)^ε) := by
            apply mul_le_mul (ha d hd1) (hb _ hq) (norm_nonneg _)
            exact mul_nonneg h1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = C₁ * C₂ * (n:ℝ) ^ ε := by
            rw [← e, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum key).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul]; ring
