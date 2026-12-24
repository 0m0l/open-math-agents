import OMAStatements.S_mo_204529

namespace OMA.S_mo_204529.Sol2

theorem ne_k {n k : ℕ} (h : n ≠ k) : ((n : ℂ) - k) ≠ 0 := by
  intro h0
  apply h
  exact_mod_cast sub_eq_zero.mp h0

theorem one_le {n k : ℕ} (h : n ≠ k) : (1 : ℝ) ≤ ‖((n : ℂ) - k)‖ := by
  have e : ((n : ℂ) - k) = (((n : ℤ) - k : ℤ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_intCast]
  have hz : ((n : ℤ) - k) ≠ 0 := by omega
  have := Int.one_le_abs hz
  exact_mod_cast this

end OMA.S_mo_204529.Sol2

open OMA.S_mo_204529.Sol2 in
theorem OMA.solution : type_of% @OMA.S_mo_204529.main := by
  intro k b
  simp only
  have key : b k = 0 → ∃ a : ℕ → ℂ, (fun n : ℕ => ((n : ℂ) - k) * a n) = b ∧ a k = 0 ∧
      ∀ n, ‖a n‖ ≤ ‖b n‖ := by
    intro hb
    refine ⟨fun n => if n = k then 0 else b n / ((n : ℂ) - k), ?_, by simp, ?_⟩
    · funext n
      by_cases h : n = k
      · subst h; simp [hb]
      · simp only [h, if_false]
        field_simp [ne_k h]
    · intro n
      by_cases h : n = k
      · simp [h]
      · simp only [h, if_false]
        rw [norm_div]
        exact div_le_self (norm_nonneg _) (one_le h)
  refine ⟨⟨?_, fun hb => ?_⟩, key⟩
  · rintro ⟨a, ha⟩
    have := congrFun ha k
    simp at this
    exact this.symm
  · obtain ⟨a, ha, -⟩ := key hb
    exact ⟨a, ha⟩
