import OMAReductions.R_oeis_a300362_R1

-- Step oeis-a300362.R1.H1: hypothesis H1 of reduction oeis-a300362.R1
-- Credit: @scipher888

open OMA.S_oeis_a300362

private lemma repSet_finite (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  have hsub : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} ⊆
      (Set.Iic n) ×ˢ ((Set.Iic n) ×ˢ ((Set.Iic n) ×ˢ (Set.Iic n))) := by
    rintro ⟨x, y, z, w⟩ ⟨hsq, -, -, -, -⟩
    have hx : x ≤ n := by nlinarith
    have hy : y ≤ n := by nlinarith
    have hz : z ≤ n := by nlinarith
    have hw : w ≤ n := by nlinarith
    exact ⟨hx, hy, hz, hw⟩
  exact ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset hsub

private lemma mkP (n x y z w r s k : ℕ)
    (h1 : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2)
    (h2 : x + 2 * y = r * r)
    (h3 : z + 2 * w = 3 * (s * s))
    (h4 : w = k + k) : P n x y z w := by
  refine ⟨h1, ⟨r, h2⟩, ⟨s * s, h3⟩, ⟨s, ?_⟩, ⟨k, h4⟩⟩
  rw [h3, Nat.mul_div_cancel_left _ (by decide)]

private lemma pos_a_of_witness (n x y z w r s k : ℕ)
    (h1 : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2)
    (h2 : x + 2 * y = r * r)
    (h3 : z + 2 * w = 3 * (s * s))
    (h4 : w = k + k) : 0 < a n := by
  unfold a
  exact (Set.ncard_pos (repSet_finite n)).mpr ⟨(x, y, z, w), mkP n x y z w r s k h1 h2 h3 h4⟩

private lemma one_lt_a_of_witnesses (n x₁ y₁ z₁ w₁ r₁ s₁ k₁ x₂ y₂ z₂ w₂ r₂ s₂ k₂ : ℕ)
    (hne : (x₁, y₁, z₁, w₁) ≠ (x₂, y₂, z₂, w₂))
    (h1 : x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 + w₁ ^ 2 = n ^ 2)
    (h2 : x₁ + 2 * y₁ = r₁ * r₁)
    (h3 : z₁ + 2 * w₁ = 3 * (s₁ * s₁))
    (h4 : w₁ = k₁ + k₁)
    (g1 : x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 + w₂ ^ 2 = n ^ 2)
    (g2 : x₂ + 2 * y₂ = r₂ * r₂)
    (g3 : z₂ + 2 * w₂ = 3 * (s₂ * s₂))
    (g4 : w₂ = k₂ + k₂) : 1 < a n := by
  unfold a
  have hsub : ({(x₁, y₁, z₁, w₁), (x₂, y₂, z₂, w₂)} : Set (ℕ × ℕ × ℕ × ℕ)) ⊆
      {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
    rintro t (rfl | rfl)
    · exact mkP n x₁ y₁ z₁ w₁ r₁ s₁ k₁ h1 h2 h3 h4
    · exact mkP n x₂ y₂ z₂ w₂ r₂ s₂ k₂ g1 g2 g3 g4
  have hle := Set.ncard_le_ncard hsub (repSet_finite n)
  rw [Set.ncard_pair hne] at hle
  omega

theorem OMA.solution : OMA.R_oeis_a300362_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pos_a_of_witness 0 0 0 0 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
    · exact pos_a_of_witness 7 1 4 4 4 3 2 2 (by decide) (by decide) (by decide) (by decide)
    · exact pos_a_of_witness 9 9 0 0 0 3 0 0 (by decide) (by decide) (by decide) (by decide)
    · exact pos_a_of_witness 14 4 6 12 0 4 2 0 (by decide) (by decide) (by decide) (by decide)
    · exact pos_a_of_witness 19 2 17 8 2 6 2 1 (by decide) (by decide) (by decide) (by decide)
    · exact pos_a_of_witness 22 4 0 12 18 2 4 9 (by decide) (by decide) (by decide) (by decide)
    · exact pos_a_of_witness 26 8 4 20 14 4 4 7 (by decide) (by decide) (by decide) (by decide)
    · exact pos_a_of_witness 34 4 16 28 10 6 4 5 (by decide) (by decide) (by decide) (by decide)
    · exact pos_a_of_witness 41 38 13 8 2 8 2 1 (by decide) (by decide) (by decide) (by decide)
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pos_a_of_witness 1 1 0 0 0 1 0 0 (by decide) (by decide) (by decide) (by decide)
    · exact pos_a_of_witness 2 0 2 0 0 2 0 0 (by decide) (by decide) (by decide) (by decide)
    · exact pos_a_of_witness 3 0 0 3 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
    · exact pos_a_of_witness 5 4 0 3 0 2 1 0 (by decide) (by decide) (by decide) (by decide)
    · exact pos_a_of_witness 10 0 8 0 6 4 2 3 (by decide) (by decide) (by decide) (by decide)
    · exact pos_a_of_witness 11 2 7 8 2 4 2 1 (by decide) (by decide) (by decide) (by decide)
    · exact pos_a_of_witness 13 4 0 3 12 2 3 6 (by decide) (by decide) (by decide) (by decide)
    · exact pos_a_of_witness 15 9 0 12 0 3 2 0 (by decide) (by decide) (by decide) (by decide)
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_lt_a_of_witnesses 28 0 8 24 12 4 4 6 4 16 16 16 6 4 8 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact one_lt_a_of_witnesses 36 16 24 8 20 8 4 10 36 0 0 0 6 0 0 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact one_lt_a_of_witnesses 56 16 24 48 0 8 4 0 28 4 20 44 6 6 22 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact one_lt_a_of_witnesses 76 8 68 32 8 12 4 4 32 56 40 4 12 4 2 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact one_lt_a_of_witnesses 88 16 0 48 72 4 8 36 44 28 68 20 10 6 10 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact one_lt_a_of_witnesses 104 28 4 100 4 6 6 2 32 16 80 56 8 8 28 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact one_lt_a_of_witnesses 136 16 64 112 40 12 8 20 92 4 100 4 10 6 2 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact one_lt_a_of_witnesses 164 80 88 104 44 16 8 22 128 8 88 52 12 8 26 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
