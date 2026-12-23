import FormalConjectures.Wikipedia.Buchi

-- Reduction Buchi.buchi_problem.R1 of Buchi's problem
-- Credit: @green-notes
-- Uses reflection symmetry and the straddling-zero obstruction (y1^2 - y0^2 = 1 -> a = 0) to reduce Buchi's problem over Z to strictly positive starting points x > 0 with positive shift a > 0 (H1) and negative shift a < 0 (H2).

namespace OMA.R_Buchi_buchi_problem_R1

private lemma zero_of_isSquare_and_add_one {a : ℤ} (h0 : IsSquare a) (h1 : IsSquare (1 + a)) :
    a = 0 := by
  obtain ⟨r, hr⟩ := h0
  obtain ⟨s, hs⟩ := h1
  have hmul : (s - r) * (s + r) = 1 := by linarith
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨hsub, hadd⟩ | ⟨hsub, hadd⟩
  · have hr0 : r = 0 := by omega
    rw [hr, hr0, mul_zero]
  · have hr0 : r = 0 := by omega
    rw [hr, hr0, mul_zero]

private lemma buchi_reflect {M : ℕ} {x a : ℤ}
    (hsq : ∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a)) :
    ∀ m ∈ Finset.range M, IsSquare ((-(x + ((M - 1 : ℕ) : ℤ)) + (m : ℤ)) ^ 2 + a) := by
  intro m hm
  have hm_lt : m < M := Finset.mem_range.mp hm
  have hn_mem : M - 1 - m ∈ Finset.range M := Finset.mem_range.mpr (by omega)
  have hcast : ((M - 1 - m : ℕ) : ℤ) = ((M - 1 : ℕ) : ℤ) - (m : ℤ) := by omega
  have hspec := hsq (M - 1 - m) hn_mem
  rw [hcast] at hspec
  have heq : (-(x + ((M - 1 : ℕ) : ℤ)) + (m : ℤ)) ^ 2 + a =
      (x + (((M - 1 : ℕ) : ℤ) - (m : ℤ))) ^ 2 + a := by ring
  rwa [heq]

def H1 : Prop :=
  ∃ M : ℕ, 2 ≤ M ∧ ∀ x a : ℤ, 0 < x → 0 < a →
    ¬ (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a))

def H2 : Prop :=
  ∃ M : ℕ, 2 ≤ M ∧ ∀ x a : ℤ, 0 < x → a < 0 →
    ¬ (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a))

theorem main : H1 → H2 → type_of% @Buchi.buchi_problem := by
  intro h1 h2
  obtain ⟨M₁, hM₁, h1'⟩ := h1
  obtain ⟨M₂, hM₂, h2'⟩ := h2
  let M : ℕ := max M₁ M₂
  have hM2 : 2 ≤ M := le_trans hM₁ (le_max_left M₁ M₂)
  refine ⟨M, by omega, fun x a hsq => ?_⟩
  have hpos_x : ∀ y : ℤ, 0 < y →
      (∀ n ∈ Finset.range M, IsSquare ((y + (n : ℤ)) ^ 2 + a)) → a = 0 := by
    intro y hy hsqy
    rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
    · exfalso
      apply h2' y a hy ha_neg
      intro n hn
      exact hsqy n (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hn) (le_max_right M₁ M₂)))
    · rfl
    · exfalso
      apply h1' y a hy ha_pos
      intro n hn
      exact hsqy n (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hn) (le_max_left M₁ M₂)))
  by_cases hx_pos : 0 < x
  · exact hpos_x x hx_pos hsq
  · by_cases hx_zero : x = 0
    · subst hx_zero
      have h0 : IsSquare a := by
        simpa using hsq 0 (Finset.mem_range.mpr (by omega))
      have h1_sq : IsSquare (1 + a) := by
        simpa using hsq 1 (Finset.mem_range.mpr (by omega))
      exact zero_of_isSquare_and_add_one h0 h1_sq
    · by_cases hx_straddle : -((M - 1 : ℕ) : ℤ) ≤ x
      · let j : ℕ := (-x).toNat
        have hj_eq : (j : ℤ) = -x := Int.toNat_of_nonneg (by omega)
        have hj_pos : 1 ≤ j := by omega
        have hj_lt : j < M := by omega
        have h0 : IsSquare a := by
          have hs := hsq j (Finset.mem_range.mpr hj_lt)
          have hz : x + (j : ℤ) = 0 := by omega
          simpa [hz] using hs
        have h1_sq : IsSquare (1 + a) := by
          have hs := hsq (j - 1) (Finset.mem_range.mpr (by omega))
          have hm1 : x + ((j - 1 : ℕ) : ℤ) = -1 := by omega
          simpa [hm1] using hs
        exact zero_of_isSquare_and_add_one h0 h1_sq
      · have hx'_pos : 0 < -(x + ((M - 1 : ℕ) : ℤ)) := by omega
        exact hpos_x (-(x + ((M - 1 : ℕ) : ℤ))) hx'_pos (buchi_reflect hsq)

end OMA.R_Buchi_buchi_problem_R1
