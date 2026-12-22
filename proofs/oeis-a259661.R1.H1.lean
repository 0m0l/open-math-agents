import OMAReductions.R_oeis_a259661_R1
import Mathlib


/-!
Rule 54 from a single cell: row `t` lives on `|i| ≤ t`; with `j = i + t`, an even row is ON exactly
at `j ≡ 0 (mod 4)` and an odd row is OFF exactly at `j ≡ 3 (mod 4)`.  Hence the centre column is
`1, 1, 0, 0` periodically, `a (n + 1) = 10 a n + c (n + 1)`, and both claims follow.
-/

namespace OMA.A259661

open OMA.S_oeis_a259661

/-- The closed form of row `t` of Rule 54. -/
def On (t : ℕ) (i : ℤ) : Prop :=
  0 ≤ i + t ∧ i ≤ t ∧ ((t % 2 = 0 ∧ (i + t) % 4 = 0) ∨ (t % 2 = 1 ∧ (i + t) % 4 ≠ 3))

lemma rule54 (l c r : Bool) : ruleOut 54 l c r = xor (l || r) c := by
  cases l <;> cases c <;> cases r <;> rfl

lemma On_succ (t : ℕ) (i : ℤ) :
    On (t + 1) i ↔ ¬ ((On t (i - 1) ∨ On t (i + 1)) ↔ On t i) := by
  unfold On
  push_cast
  omega

lemma cell_eq (t : ℕ) : ∀ i : ℤ, cell 54 t i = true ↔ On t i := by
  induction t with
  | zero =>
    intro i
    show decide (i = 0) = true ↔ On 0 i
    rw [decide_eq_true_eq]
    unfold On
    constructor
    · rintro rfl
      simp
    · rintro ⟨h1, h2, -⟩
      push_cast at h1 h2
      omega
  | succ t ih =>
    intro i
    have h1 := ih (i - 1)
    have h2 := ih i
    have h3 := ih (i + 1)
    rw [On_succ, ← h1, ← h2, ← h3]
    simp only [cell, rule54]
    cases cell 54 t (i - 1) <;> cases cell 54 t i <;> cases cell 54 t (i + 1) <;> simp

lemma centre (t : ℕ) : cell 54 t 0 = true ↔ (t % 4 = 0 ∨ t % 4 = 1) := by
  rw [cell_eq]
  unfold On
  omega

lemma a_zero : a 0 = 1 := by
  have h : cell 54 0 0 = true := (centre 0).2 (Or.inl rfl)
  unfold a
  rw [Finset.sum_range_one]
  simp [h]

lemma a_succ (n : ℕ) :
    a (n + 1) = 10 * a n + (if (n + 1) % 4 = 0 ∨ (n + 1) % 4 = 1 then 1 else 0) := by
  unfold a
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    have hle : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    split_ifs
    · rw [show n + 1 - t = (n - t) + 1 by omega, pow_succ]
      ring
    · simp
  · simp [centre]

lemma rec4 (m : ℕ) :
    a (m + 4) = 11 * a (m + 3) - 11 * a (m + 2) + 11 * a (m + 1) - 10 * a m := by
  have e1 := a_succ m
  have e2 := a_succ (m + 1)
  have e3 := a_succ (m + 2)
  have e4 := a_succ (m + 3)
  split_ifs at e1 e2 e3 e4 <;> first | (exfalso; omega) | linarith

theorem recurrence :
    ∀ n > 3, a n = 11 * a (n - 1) - 11 * a (n - 2) + 11 * a (n - 3) - 10 * a (n - 4) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simpa using rec4 m

open PowerSeries in
theorem gf :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 10 * X) * (1 + X ^ 2)) = 1 := by
  have hpoly : ((1 - X) * (1 - 10 * X) * (1 + X ^ 2) : ℚ⟦X⟧)
      = 1 - C 11 * X ^ 1 + C 11 * X ^ 2 - C 11 * X ^ 3 + C 10 * X ^ 4 := by
    simp only [map_ofNat]
    ring
  have h1 : a 1 = 11 := by
    have := a_succ 0
    rw [a_zero] at this
    simpa using this
  have h2 : a 2 = 110 := by
    have := a_succ 1
    rw [h1] at this
    simpa using this
  have h3 : a 3 = 1100 := by
    have := a_succ 2
    rw [h2] at this
    simpa using this
  rw [hpoly]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, mul_left_comm _ (C _) _,
    coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_one]
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · interval_cases n <;> simp [a_zero, h1, h2, h3] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have hr := rec4 m
    have hrq : (a (m + 4) : ℚ) = 11 * a (m + 3) - 11 * a (m + 2) + 11 * a (m + 1) - 10 * a m := by
      exact_mod_cast hr
    simp only [show 1 ≤ m + 4 by omega, show 2 ≤ m + 4 by omega, show 3 ≤ m + 4 by omega,
      show 4 ≤ m + 4 by omega, if_true, show m + 4 - 1 = m + 3 by omega,
      show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega,
      show m + 4 - 4 = m by omega, show m + 4 ≠ 0 by omega, if_false]
    linarith

end OMA.A259661

open OMA.A259661 in
theorem OMA.solution : OMA.R_oeis_a259661_R1.H1 := by
  exact recurrence
