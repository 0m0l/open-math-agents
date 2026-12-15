import OMAStatements.S_arxiv_2106_02111

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_02111.main := by
  intro d α t hd hα hda ht0 ht1
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
  obtain ⟨v, hv0, hv⟩ := hdet
  have h1α : (0 : ℝ) < 1 - α := by
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hc : (0 : ℝ) < 1 - 2 * (d : ℝ) * α := by linarith
  have h1t : (0 : ℝ) < 1 - t := by linarith
  have hd0 : (0 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  set c : ℝ := 1 - 2 * (d : ℝ) * α
  set H : ℝ := 2 * (d : ℝ) - 1 + c * t
  set a : ℝ := 2 * (d : ℝ) * c ^ 2 * (1 - α * t) / (1 - α)
  set b : ℝ := α * (1 - c * t)
  set β : ℝ := α ^ 2 / (1 - α) * H
  set γ : ℝ := α / (1 - α) * c * H
  have hrow_inr : ∀ i : Fin (2 * d),
      γ * v (Sum.inl ()) + (b - β) * v (Sum.inr i) + β * ∑ j : Fin (2 * d), v (Sum.inr j) = 0 := by
    intro i
    have hvi := congr_fun hv (Sum.inr i)
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_unique, OMA.S_arxiv_2106_02111.jacobian, Matrix.fromBlocks,
      Matrix.of_apply] at hvi
    have hsplit : ∑ j : Fin (2 * d), (if i = j then b else β) * v (Sum.inr j) =
        (b - β) * v (Sum.inr i) + β * ∑ j : Fin (2 * d), v (Sum.inr j) := by
      have hterm : ∀ j : Fin (2 * d),
          (if i = j then b else β) * v (Sum.inr j) =
            (if i = j then (b - β) * v (Sum.inr j) else 0) + β * v (Sum.inr j) := by
        intro j
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_pos,
        ← Finset.mul_sum]
    change γ * v (Sum.inl ()) + ∑ j : Fin (2 * d), (if i = j then b else β) * v (Sum.inr j) = 0 at hvi
    linarith
  have hbβ : b - β = α * c * (1 - t) / (1 - α) := by
    dsimp only [b, β, H, c]
    field_simp [h1α.ne']
    ring
  have hbβ_pos : 0 < b - β := by
    rw [hbβ]
    positivity
  have hconst : ∀ i k : Fin (2 * d), v (Sum.inr i) = v (Sum.inr k) := by
    intro i k
    have hi := hrow_inr i
    have hk := hrow_inr k
    have hdiff : (b - β) * (v (Sum.inr i) - v (Sum.inr k)) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hzero | hzero
    · exact absurd hzero hbβ_pos.ne'
    · linarith
  have hi0 : 0 < 2 * d := by omega
  let i0 : Fin (2 * d) := ⟨0, hi0⟩
  set x : ℝ := v (Sum.inl ())
  set y : ℝ := v (Sum.inr i0)
  have hy : ∀ i : Fin (2 * d), v (Sum.inr i) = y := fun i => hconst i i0
  have hrow_inl : a * x + 2 * (d : ℝ) * γ * y = 0 := by
    have hvi := congr_fun hv (Sum.inl ())
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_unique, OMA.S_arxiv_2106_02111.jacobian, Matrix.fromBlocks,
      Matrix.of_apply] at hvi
    have hsum : ∑ j : Fin (2 * d), γ * v (Sum.inr j) = 2 * (d : ℝ) * γ * y := by
      simp_rw [hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    change a * x + ∑ j : Fin (2 * d), γ * v (Sum.inr j) = 0 at hvi
    linarith
  have hrow_inr0 : γ * x + (b + (2 * (d : ℝ) - 1) * β) * y = 0 := by
    have hi := hrow_inr i0
    have hsum : ∑ j : Fin (2 * d), v (Sum.inr j) = 2 * (d : ℝ) * y := by
      simp_rw [hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    change γ * x + (b - β) * y + β * ∑ j : Fin (2 * d), v (Sum.inr j) = 0 at hi
    rw [hsum] at hi
    linarith
  set Δ : ℝ := a * (b + (2 * (d : ℝ) - 1) * β) - 2 * (d : ℝ) * γ ^ 2
  have hΔ : Δ = 2 * (d : ℝ) * c ^ 2 * α * (1 - t) / (1 - α) := by
    dsimp only [Δ, a, b, β, γ, H, c]
    field_simp [h1α.ne']
    ring
  have hΔ_pos : 0 < Δ := by
    rw [hΔ]
    positivity
  have hx0 : x = 0 := by
    have hmul : Δ * x = 0 := by
      calc
        Δ * x = (b + (2 * (d : ℝ) - 1) * β) * (a * x + 2 * (d : ℝ) * γ * y) -
            (2 * (d : ℝ) * γ) * (γ * x + (b + (2 * (d : ℝ) - 1) * β) * y) := by
          dsimp only [Δ]; ring
        _ = 0 := by rw [hrow_inl, hrow_inr0]; ring
    rcases mul_eq_zero.mp hmul with hzero | hzero
    · exact absurd hzero hΔ_pos.ne'
    · exact hzero
  have hy0 : y = 0 := by
    have hmul : Δ * y = 0 := by
      calc
        Δ * y = a * (γ * x + (b + (2 * (d : ℝ) - 1) * β) * y) -
            γ * (a * x + 2 * (d : ℝ) * γ * y) := by
          dsimp only [Δ]; ring
        _ = 0 := by rw [hrow_inl, hrow_inr0]; ring
    rcases mul_eq_zero.mp hmul with hzero | hzero
    · exact absurd hzero hΔ_pos.ne'
    · exact hzero
  apply hv0
  ext u
  rcases u with ⟨⟩ | i
  · exact hx0
  · exact (hy i).trans hy0
