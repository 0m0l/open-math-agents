import OMAStatements.S_oeis_a285004

/-!
# Two-step descent for Spiro's divisor iteration

Only strict first-pair ascents with more than two divisors can contain a
least counterexample. The residual cases separate by the number of divisors
of the first intermediate value.
-/

-- Credit: @kimihiro64

namespace OMA.R_oeis_a285004_R1

open OMA.S_oeis_a285004

private def EventuallyCycles (n : ℕ) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s n (k + p) = s n k

theorem second (n : ℕ) : s n 2 = n + d n - d (n + d n) := by
  simp [s]

theorem shift_two (n k : ℕ) : s n (k + 2) = s (s n 2) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : (k + 2) % 2 = k % 2 := by omega
    rw [show k.succ + 2 = (k + 2).succ by omega]
    conv_lhs => rw [s]
    conv_rhs => rw [s]
    rw [h, ih]

theorem lift_cycle {n : ℕ} (h : EventuallyCycles (s n 2)) : EventuallyCycles n := by
  obtain ⟨N, p, hp, hh⟩ := h
  refine ⟨N + 2, p, hp, ?_⟩
  intro k hk
  have h1 : k - 2 + 2 = k := by omega
  have h2 : (k - 2 + p) + 2 = k + p := by omega
  calc
    s n (k + p) = s (s n 2) (k - 2 + p) := by rw [← h2, shift_two]
    _ = s (s n 2) (k - 2) := hh (k - 2) (by omega)
    _ = s n k := by rw [← shift_two, h1]

theorem two_cycle_iff (n : ℕ) :
    (∀ k : ℕ, s n (k + 2) = s n k) ↔ d (n + d n) = d n := by
  constructor
  · intro h
    have he : s n 2 = n := h 0
    rw [second] at he
    have hd : d (n + d n) ≤ n + d n := Nat.card_divisors_le_self _
    omega
  · intro h k
    have he : s n 2 = n := by rw [second, h]; omega
    rw [shift_two, he]

theorem divisor_lower {m : ℕ} (hm : 2 ≤ m) : 2 ≤ d m := by
  have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
  have h2 : m ∈ m.divisors := Nat.mem_divisors_self m (by omega)
  have h : 1 < m.divisors.card :=
    Finset.one_lt_card_iff.mpr ⟨1, m, h1, h2, by omega⟩
  exact h

theorem least_counterexample_constraints {n : ℕ} (hn : ¬ EventuallyCycles n)
    (hsmall : ∀ m < n, EventuallyCycles m) :
    2 ≤ d (n + d n) ∧ d (n + d n) < d n := by
  have hgt : 2 ≤ n := by
    by_contra! nh
    interval_cases n
    · apply hn
      exact ⟨0, 2, by decide, fun k _ => (two_cycle_iff 0).mpr (by decide) k⟩
    · apply hn
      have hs : s 1 2 = 0 := by decide
      apply lift_cycle
      rw [hs]
      exact ⟨0, 2, by decide, fun k _ => (two_cycle_iff 0).mpr (by decide) k⟩
  have hlow : 2 ≤ d (n + d n) := divisor_lower (by omega)
  refine ⟨hlow, ?_⟩
  by_contra! h
  have he : s n 2 ≤ n := by rw [second]; omega
  rcases lt_or_eq_of_le he with hl | he
  · exact hn (lift_cycle (hsmall (s n 2) hl))
  · apply hn
    have hq : d (n + d n) = d n := by
      rw [second] at he
      omega
    exact ⟨0, 2, by decide, fun k _ => (two_cycle_iff n).mpr hq k⟩

/-- Strict ascents whose intermediate value has exactly two divisors. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < d n → d (n + d n) = 2 →
    ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s n (k + p) = s n k

/-- Strict ascents whose intermediate value has more than two divisors. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < d (n + d n) → d (n + d n) < d n →
    ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s n (k + p) = s n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a285004.main := by
  intro h1 h2 n _
  suffices total : ∀ m, EventuallyCycles m from total n
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_contra he
    obtain ⟨hlow, hlt⟩ := least_counterexample_constraints he ih
    by_cases h : d (m + d m) = 2
    · exact he (h1 m (by omega) h)
    · exact he (h2 m (by omega) hlt)

end OMA.R_oeis_a285004_R1
