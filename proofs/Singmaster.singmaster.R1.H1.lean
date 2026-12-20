import OMAReductions.R_Singmaster_singmaster_R1

/-! Finiteness follows by bounding both the column and its reflection
using monotonicity in the row of Pascal's triangle. -/

theorem OMA.solution : OMA.R_Singmaster_singmaster_R1.H1 := by
  intro t _
  apply (Set.finite_Iic (2*t, t)).subset
  rintro ⟨n, k⟩ ⟨hk, hkn, h⟩
  have b (j) (hj : j < n) : j + 1 ≤ n.choose j := by simpa using Nat.choose_le_choose j hj
  have h₁ := b k hkn
  have h₂ := b (n-k) (by omega)
  rw [Nat.choose_symm hkn.le] at h₂
  exact ⟨by omega, by omega⟩
