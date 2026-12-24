import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R3

-- Reduction Green91.green_91.variants.all_friendly.R1.H1.R3.H3.R1 of step Green91.green_91.variants.all_friendly.R1.H1.R3.H3
-- Credit: @wholien

namespace OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R3_H3_R1

open scoped Classical
open Finset

/-- A one-graph minimum-degree lower bound, with polynomial slack over 4⁻ᵐ. -/
def H1 : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ → ∃ m₀ : ℕ, ∀ m ≥ m₀,
    let r : ℤ := (Nat.ceil (c * Real.sqrt (m : ℝ)) : ℤ)
    let M : ℝ := ((univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun K => ∀ v, (m : ℤ) + r ≤ (K.degree v : ℤ))).card
    (m : ℝ) * 2 ^ ((2 * m).choose 2) ≤ 4 ^ m * M

/-- A single overlap at distance d from the middle. The envelope has width √m
and only asks for inverse-square decay beyond that scale. -/
def H2 : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ k ∈ Icc 1 (m / 2),
    let r : ℤ := (Nat.ceil (c * Real.sqrt (m : ℝ)) : ℤ)
    let M : ℝ := ((univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun K => ∀ v, (m : ℤ) + r ≤ (K.degree v : ℤ))).card
    let d : ℝ := ((m / 2 : ℕ) : ℝ) - k
    let W := Real.sqrt m + d
    (2 : ℝ) ^ ((2 * m).choose 2) * ((m.choose k : ℝ) ^ 2 *
      (((univ : Finset (SimpleGraph (Fin (2 * m)))).filter
        (fun K => (∀ v, (m : ℤ) + r ≤ (K.degree v : ℤ)) ∧
          (∀ v, r ≤ Green91.friendliness K (univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - k)) v +
            if v.1 < 2 * (m - k) then 2 * (k : ℤ) - m else (m : ℤ) - 2 * k))).card : ℝ)) ≤
      C * ((2 * m).choose m : ℝ) * M ^ 2 * (Real.sqrt m / (W * (W + 1)))

lemma envelope (b : ℕ) (s : ℝ) (hs : 0 < s) :
    (∑ k ∈ Icc 1 b, s / ((s + ((b : ℝ) - k)) * (s + ((b : ℝ) - k) + 1))) ≤ 1 := by
  let f (k : ℕ) := s / (s + ((b : ℝ) - k))
  have aux (n : ℕ) (hn : n ≤ b) :
      (∑ k ∈ Icc 1 n, s / ((s + ((b : ℝ) - k)) * (s + ((b : ℝ) - k) + 1))) = f n - f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih (by omega)]
      have hx : 0 < s + ((b : ℝ) - ↑(n + 1 : ℕ)) :=
        add_pos_of_pos_of_nonneg hs (sub_nonneg.mpr (by exact_mod_cast hn))
      unfold f
      rw [show s + ((b : ℝ) - n) = s + ((b : ℝ) - ↑(n + 1 : ℕ)) + 1 by push_cast; ring]
      have hy := add_pos hx zero_lt_one
      field_simp
      ring
  rw [aux b le_rfl]
  have hb : f b = 1 := by simp [f, hs.ne']
  rw [hb]
  exact sub_le_self _ (by simp only [f, Nat.cast_zero, sub_zero]; positivity)

theorem main : H1 → H2 → OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R3.H3 := by
  rintro ⟨a, ha, h₁⟩ ⟨b, hb, h₂⟩
  let c := min a b
  have hc := lt_min ha hb
  obtain ⟨m₁, hM⟩ := h₁ c hc (min_le_left _ _)
  obtain ⟨C, hC, m₂, hK⟩ := h₂ c hc (min_le_right _ _)
  refine ⟨c, hc, C + 2, by positivity, max 4 (max m₁ m₂), ?_⟩
  intro m hm r M
  have hm4 : 4 ≤ m := by omega
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hM0 : 0 ≤ M := by unfold M; positivity
  constructor
  · have hbin : (4 : ℝ) ^ m ≤ (m : ℝ) * ((2 * m).choose m : ℝ) := by
      exact_mod_cast (Nat.four_pow_lt_mul_centralBinom m hm4).le
    have ht : (2 : ℝ) ^ ((2 * m).choose 2) ≤ ((2 * m).choose m : ℝ) * M := by
      apply le_of_mul_le_mul_left _ hmpos
      rw [← mul_assoc]
      exact (hM m (by omega)).trans (mul_le_mul_of_nonneg_right hbin hM0)
    rw [mul_assoc]
    exact lt_of_lt_of_le (show (2 : ℝ) ^ ((2 * m).choose 2) <
      (C + 2) * 2 ^ ((2 * m).choose 2) from lt_mul_of_one_lt_left (by positivity) (by linarith))
      (mul_le_mul_of_nonneg_left ht (by positivity))
  · rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (hK m (by omega))).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_of_le_one_right (by positivity) (envelope (m / 2) (Real.sqrt m) (by positivity))).trans ?_
    gcongr
    linarith

end OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R3_H3_R1
