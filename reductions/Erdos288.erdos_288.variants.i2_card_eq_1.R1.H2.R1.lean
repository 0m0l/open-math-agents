import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1

/-!
A positive reduced fraction satisfying the congruence has numerator at
least one and denominator at most twice its numerator. Thus the sum is
at least half, and its distance below an integer is exactly the reciprocal
of its denominator.

The first bound is accessible by prime counting. A sum of at least half
forces a ≤ (2b + 2)/3 by bounding each term by 1/a. For large b, four
primes between 3b/4 and b suffice, since each occurs in exactly one term
and survives in the denominator. The second bound is the open separation
problem. It involves only the values of sums, with no reduction to lowest
terms or congruence condition.
-/

namespace OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1_H2_R1

/-- Cubic denominator growth for intervals carrying at least half a unit. -/
def H1 : Prop :=
  ∃ B : ℕ+, ∀ a b : ℕ+, a ≤ b → B < b →
    let s := ∑ i ∈ Set.Icc a b, (i⁻¹ : ℚ)
    1 / 2 ≤ s → (b : ℕ) ^ 3 < s.den

/-- Eventual one-sided separation from integers at inverse cubic scale. -/
def H2 : Prop :=
  ∃ B : ℕ+, ∀ a b : ℕ+, a ≤ b → B < b →
    let s := ∑ i ∈ Set.Icc a b, (i⁻¹ : ℚ)
    ∀ z : ℤ, s < z → 1 ≤ ((z : ℚ) - s) * (b : ℚ) ^ 3

section Proof

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1.H2 := by
  rintro ⟨M, growth⟩ ⟨N, gap⟩
  refine ((Set.finite_Iic (max M N)).prod (Set.finite_Iic (max M N))).subset ?_
  rintro ⟨a, b⟩ ⟨hab, h⟩
  change a ≤ b at hab
  suffices hb : b ≤ max M N from ⟨hab.trans hb, hb⟩
  by_contra! hb
  let s := ∑ i ∈ Set.Icc a b, (i⁻¹ : ℚ)
  change (s.den : ℤ) ∣ s.num + 1 at h
  obtain ⟨z, hz⟩ := h
  have hs : 0 < s := by
    apply Finset.sum_pos
    · intro i _
      positivity
    · exact ⟨a, by simp [hab]⟩
  have hd : (0 : ℚ) < s.den := by exact_mod_cast s.den_pos
  have he : s * (s.den : ℚ) = s.num := Rat.mul_den_eq_num s
  have hn : (0 : ℤ) < s.num := by
    exact_mod_cast (he ▸ mul_pos hs hd : (0 : ℚ) < s.num)
  have hle : (s.den : ℤ) ≤ s.num + 1 :=
    Int.le_of_dvd (by omega) ⟨z, hz⟩
  have ht : (s.den : ℚ) ≤ 2 * s.num := by
    exact_mod_cast (show (s.den : ℤ) ≤ 2 * s.num by omega)
  have half : 1 / 2 ≤ s := by
    apply le_of_mul_le_mul_right _ hd
    linarith
  have big : (b : ℚ) ^ 3 < s.den := by
    exact_mod_cast growth a b hab (lt_of_le_of_lt (le_max_left M N) hb) half
  have eq : ((z : ℚ) - s) * s.den = 1 := by
    have hz' : (s.num : ℚ) + 1 = s.den * (z : ℚ) := by exact_mod_cast hz
    linarith
  have pos : 0 < (z : ℚ) - s := pos_of_mul_pos_left (by rw [eq]; norm_num) hd.le
  have lower := gap a b hab (lt_of_le_of_lt (le_max_right M N) hb) z (sub_pos.mp pos)
  exact (mul_lt_mul_of_pos_left big pos).not_ge (eq.le.trans lower)

end Proof

end OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1_H2_R1
