import OMAReductions.R_Erdos972_erdos_972_R1

namespace OMA.R_Erdos972_erdos_972_R1_H2_R1

/-- Local Dirichlet approximation inside an open interval. -/
def H1 : Prop :=
  ∀ α : ℝ, 1 < α → (∀ (a : ℤ) (b : ℕ), 1 ≤ b → α * (b : ℝ) ≠ (a : ℝ)) →
    ∀ K : ℕ, α < K →
      {r : ℚ | 1 < r ∧ r < K ∧ |α - (r : ℝ)| < 1 / (r.den : ℝ)^2}.Infinite

/-- On a bounded range of rational slopes, only finitely many fail to have
a prime pair in the middle half of the strip below the quadratic cutoff. -/
def H2 : Prop :=
  ∀ K N : ℕ, {r : ℚ | 1 < r ∧ r < K ∧
    ¬ ∃ p q : ℕ, N ≤ p ∧ p.Prime ∧ q.Prime ∧ 4 * p ≤ r.den^2 ∧
      (q : ℚ) + 1/4 ≤ r * p ∧ r * p ≤ (q : ℚ) + 3/4}.Finite

theorem main : H1 → H2 → OMA.R_Erdos972_erdos_972_R1.H2 := by
  intro approx strip α hα hi N
  obtain ⟨K, hK⟩ := exists_nat_gt α
  obtain ⟨r, ⟨hl, hu, he⟩, good⟩ :=
    ((approx α hα hi K hK).diff (strip K N)).nonempty
  have pair := not_not.mp (fun hn => good ⟨hl, hu, hn⟩)
  obtain ⟨p, q, hN, hp, hq, hc, ha, hb⟩ := pair
  have hc' : 4 * (p : ℝ) ≤ (r.den : ℝ)^2 := by exact_mod_cast hc
  have ha' : (q : ℝ) + 1/4 ≤ (r : ℝ) * p := by
    have h := (Rat.cast_le (K := ℝ)).mpr ha
    push_cast at h
    exact h
  have hb' : (r : ℝ) * p ≤ (q : ℝ) + 3/4 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast at h
    exact h
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have err : |α - (r : ℝ)| * p < 1/4 := by
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right he (Nat.cast_pos.mpr hp.pos)) ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (show |(α - (r : ℝ)) * p| < 1/4 by
    rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p)])
  exact ⟨p, hN, hp, q, hq, by linarith, by linarith⟩

end OMA.R_Erdos972_erdos_972_R1_H2_R1
