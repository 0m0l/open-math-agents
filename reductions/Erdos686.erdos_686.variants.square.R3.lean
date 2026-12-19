import FormalConjectures.ErdosProblems.«686»

namespace OMA.R_Erdos686_erdos_686_variants_square_R3

-- Credit: @bigdegenenergy.

/-- Two factors suffice for roots of the form `4 * t + 6`, with denominator
starting at `t + 1`. State the identity after clearing the denominator. -/
def H1 : Prop :=
  ∀ t : ℕ, ∃ m : ℕ, t + 2 ≤ m ∧
    (4 * t + 6)^2 * ((t + 1) * (t + 2)) = (m + 1) * (m + 2)

/-- The odd-root remainder. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r % 2 = 1 →
    ∃ k : ℕ, 2 ≤ k ∧ ∃ n m : ℕ, n + k ≤ m ∧
      ((r^2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) /
        (∏ i ∈ Finset.Icc 1 k, (n + i))

/-- The remainder for roots divisible by four. -/
def H3 : Prop :=
  ∀ r : ℕ, 4 ≤ r → r % 4 = 0 →
    ∃ k : ℕ, 2 ≤ k ∧ ∃ n m : ℕ, n + k ≤ m ∧
      ((r^2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) /
        (∏ i ∈ Finset.Icc 1 k, (n + i))

/-- The remaining root congruent to two modulo four is two itself. -/
def H4 : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∃ n m : ℕ, n + k ≤ m ∧
    (4 : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) /
      (∏ i ∈ Finset.Icc 1 k, (n + i))

-- For this witness, m + 1 = 4(t + 1)(t + 2) and m + 2 = (2t + 3)^2.
theorem two_factors_for_roots_mod_four : H1 := by
  intro t
  refine ⟨4 * t^2 + 12 * t + 7, ?_, ?_⟩
  · nlinarith [Nat.zero_le t, Nat.zero_le (t^2)]
  · ring

-- Split the square root into 2, odd, divisible by 4, or 4t + 6.
theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos686.erdos_686.variants.square := by
  rintro h1 h2 h3 h4 N hN ⟨r, rfl⟩
  have hr : 2 ≤ r := by
    by_contra! h
    interval_cases r <;> norm_num at hN
  by_cases hsmall : r = 2
  · subst r
    exact h4
  by_cases hodd : r % 2 = 1
  · simpa only [pow_two] using h2 r (by omega) hodd
  by_cases hdiv : r % 4 = 0
  · simpa only [pow_two] using h3 r (by omega) hdiv
  let t := r / 4 - 1
  have hroot : r = 4 * t + 6 := by
    dsimp [t]
    omega
  obtain ⟨m, hm, he⟩ := h1 t
  refine ⟨2, le_rfl, t, m, hm, ?_⟩
  simp only [Finset.prod_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton]
  rw [eq_div_iff (by positivity), hroot, ← pow_two]
  exact_mod_cast he

end OMA.R_Erdos686_erdos_686_variants_square_R3
