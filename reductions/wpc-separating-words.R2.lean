import OMAStatements.S_wpc_separating_words

/-!
Splits the separating-words bound `(sep u v : ℝ) ≤ C * Real.log n` across even (`2 ≤ n`, `H1`)
and odd (`3 ≤ n`, `H2`) word lengths with constant `max C₁ C₂`.
-/

namespace OMA.R_wpc_separating_words_R2

open OMA.S_wpc_separating_words

/-- Even word lengths `2 ≤ n`. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → Even n → ∀ u v : List Bool, u.length = n → v.length = n →
    u ≠ v → (sep u v : ℝ) ≤ C * Real.log n

/-- Odd word lengths `3 ≤ n`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → Odd n → ∀ u v : List Bool, u.length = n → v.length = n →
    u ≠ v → (sep u v : ℝ) ≤ C * Real.log n

theorem main : H1 → H2 → type_of% @OMA.S_wpc_separating_words.main := by
  intro h1 h2
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨max C1 C2, fun n hn u v hu hv hne => ?_⟩
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  rcases Nat.even_or_odd n with hev | hodd
  · have ⟨_m_eo, _hm_eo⟩ := hev
    exact le_trans (hC1 n hn hev u v hu hv hne)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn)
  · have ⟨_m_eo, _hm_eo⟩ := hodd
    exact le_trans (hC2 n (by omega) hodd u v hu hv hne)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn)

end OMA.R_wpc_separating_words_R2
