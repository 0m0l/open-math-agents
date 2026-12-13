import FormalConjectures.Mathoverflow.«17560»

-- Credit: @perturbedmuffin

/-!
Simultaneous division of the integer values of the two powers reduces the
exponent by one. The process stops when a base no longer divides its value.
-/

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R2

/-- When the value of the power of two is odd and exceeds one, the power
of three at the same exponent cannot be a natural number. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → ¬ 2 ∣ m →
    ∀ n : ℕ, (3 : ℝ) ^ (Real.log m / Real.log 2) ≠ n

/-- When the value of the power of three is coprime to three and exceeds
one, the power of two at the same exponent cannot be a natural number. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ 3 ∣ n →
    ∀ m : ℕ, (2 : ℝ) ^ (Real.log n / Real.log 3) ≠ m

lemma exponent_eq_log_ratio {a x : ℝ} {m : ℕ} (ha : 1 < a) (hm : a ^ x = m) :
    x = Real.log m / Real.log a := by
  rw [← hm, Real.log_rpow (by linarith : 0 < a)]
  exact (mul_div_cancel_right₀ _ (Real.log_pos ha).ne').symm

theorem main : H1 → H2 → type_of% @Mathoverflow17560.mathoverflow_17560 := by
  intro h1 h2 x hx hx'
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hx'
  suffices descent : ∀ m : ℕ, ∀ x : ℝ, ∀ n : ℕ, (2 : ℝ) ^ x = m →
      (3 : ℝ) ^ x = n → ∃ t : ℕ, x = t from descent m x n hm hn
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x n hm hn
    have log2 := exponent_eq_log_ratio (by norm_num : (1 : ℝ) < 2) hm
    have log3 := exponent_eq_log_ratio (by norm_num : (1 : ℝ) < 3) hn
    have mpos : 0 < m := by
      exact_mod_cast (hm ▸ Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) x)
    have npos : 0 < n := by
      exact_mod_cast (hn ▸ Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) x)
    by_cases mone : m = 1
    · exact ⟨0, by simpa [mone] using log2⟩
    by_cases none : n = 1
    · exact ⟨0, by simpa [none] using log3⟩
    by_cases dm : 2 ∣ m
    · by_cases dn : 3 ∣ n
      · obtain ⟨a, ha⟩ := dm
        obtain ⟨b, hb⟩ := dn
        have htwo : (2 : ℝ) ^ (x - 1) = a := by
          rw [Real.rpow_sub_one (by norm_num), hm, ha]
          push_cast
          ring
        have hthree : (3 : ℝ) ^ (x - 1) = b := by
          rw [Real.rpow_sub_one (by norm_num), hn, hb]
          push_cast
          ring
        obtain ⟨t, ht⟩ := ih a (by omega) (x - 1) b htwo hthree
        exact ⟨t + 1, by push_cast; linarith⟩
      · exact False.elim (h2 n (by omega) dn m (log3 ▸ hm))
    · exact False.elim (h1 m (by omega) dm n (log2 ▸ hn))

end OMA.R_Mathoverflow17560_mathoverflow_17560_R2
