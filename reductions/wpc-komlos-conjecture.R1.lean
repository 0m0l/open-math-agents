import OMAStatements.S_wpc_komlos_conjecture

/-!
Unconditionally resolves `n = 0` and `n = 1` (since `|v 0 j| ≤ ‖v 0‖ ≤ 1`), and splits
`2 ≤ n` across even (`H1`) and odd (`H2`) vector counts with constant `max 1 (max K₁ K₂)`.
-/

namespace OMA.R_wpc_komlos_conjecture_R1

open OMA.S_wpc_komlos_conjecture

/-- Even vector counts `2 ≤ n`. -/
def H1 : Prop :=
  ∃ K : ℝ, ∀ (m n : ℕ), 2 ≤ n → Even n → ∀ (v : Fin n → EuclideanSpace ℝ (Fin m)),
    (∀ i, ‖v i‖ ≤ 1) →
    ∃ ε : Fin n → ℝ, IsSigns ε ∧ ∀ j : Fin m, |∑ i, ε i * v i j| ≤ K

/-- Odd vector counts `3 ≤ n`. -/
def H2 : Prop :=
  ∃ K : ℝ, ∀ (m n : ℕ), 3 ≤ n → Odd n → ∀ (v : Fin n → EuclideanSpace ℝ (Fin m)),
    (∀ i, ‖v i‖ ≤ 1) →
    ∃ ε : Fin n → ℝ, IsSigns ε ∧ ∀ j : Fin m, |∑ i, ε i * v i j| ≤ K

theorem main : H1 → H2 → type_of% @OMA.S_wpc_komlos_conjecture.main := by
  intro h1 h2
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  set K : ℝ := max 1 (max K1 K2)
  have h1le : (1 : ℝ) ≤ K := le_max_left _ _
  have hK1le : K1 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK2le : K2 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨K, fun m n v hv => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun j => ?_⟩
    simp
    linarith
  · by_cases hn1 : n = 1
    · subst hn1
      refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
      simp only [Fin.sum_univ_one, one_mul]
      have hcoord : |v 0 j| ≤ ‖v 0‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v 0) j
      exact le_trans hcoord (le_trans (hv 0) h1le)
    · rcases Nat.even_or_odd n with hev | hodd
      · have ⟨_m_eo, _hm_eo⟩ := hev
        obtain ⟨ε, hε, hbd⟩ := hK1 m n (by omega) hev v hv
        exact ⟨ε, hε, fun j => le_trans (hbd j) hK1le⟩
      · have ⟨_m_eo, _hm_eo⟩ := hodd
        obtain ⟨ε, hε, hbd⟩ := hK2 m n (by omega) hodd v hv
        exact ⟨ε, hε, fun j => le_trans (hbd j) hK2le⟩

end OMA.R_wpc_komlos_conjecture_R1
