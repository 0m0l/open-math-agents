import OMAReductions.R_Erdos287_erdos_287_R2

namespace OMA.R_Erdos287_erdos_287_R2_H3_R1

open Erdos287

/-- A prime distribution problem allowing either orientation of a prime
and a doubled prime in the upper half of the interval. -/
def H1 : Prop :=
  ∀ m : ℕ, 38 ≤ m → ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
    (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (x + 1))

/-- Clearing denominators modulo p reduces this to nonempty subset sums
of 6, 3, 2. None is divisible by a prime ≥ 7 other than 11. -/
def H2 : Prop :=
  ∀ (m k : ℕ) (s : Fin k → ℕ), StrictMono s →
    (∀ i : Fin k, 1 < s i ∧ s i ≤ m) →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    ∀ i : Fin k, ¬ (∃ p : ℕ, Nat.Prime p ∧ 7 ≤ p ∧ p ≠ 11 ∧ m < 4 * p ∧ p ∣ (s i))

/-- Finite search over increasing sequences drawn from 2 through 37. -/
def H3 : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s →
    (∀ i : Fin k, 1 < s i ∧ s i ≤ 37) →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 → 3 ≤ max_gap k s

theorem main : H1 → H2 → H3 → OMA.R_Erdos287_erdos_287_R2.H3 := by
  intro hp hex small _ _ k _ hk s hs h0 hsum
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨k - 1, by omega⟩
  have bounds (i : Fin k) : 1 < s i ∧ s i ≤ s b := by
    exact ⟨lt_of_lt_of_le h0 (hs.monotone (by simp [Fin.le_def])),
      hs.monotone (by simp only [Fin.le_def, b]; omega)⟩
  by_cases hm : s b ≤ 37
  · exact small k hk s hs (fun i => ⟨(bounds i).1, (bounds i).2.trans hm⟩) hsum
  obtain ⟨x, hx, hxm, hleft, hright⟩ := hp (s b) (by omega)
  have avoid := hex (s b) k s hs bounds hsum
  have low : s a ≤ k := by
    have ha : (0 : ℝ) < s a := by exact_mod_cast (show 0 < s a from Nat.lt_trans Nat.zero_lt_one (bounds a).1)
    have h : (1 : ℝ) ≤ k * (1 / (s a : ℝ)) := by
      calc
        _ = ∑ i : Fin k, 1 / (s i : ℝ) := hsum.symm
        _ ≤ ∑ _i : Fin k, 1 / (s a : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          apply one_div_le_one_div_of_le ha
          exact_mod_cast hs.monotone (show a ≤ i by simp [a, Fin.le_def])
        _ = _ := by simp
    rw [← mul_div_assoc, mul_one, le_div_iff₀ ha, one_mul] at h
    exact_mod_cast h
  have span (j : ℕ) (hj : j < k) : s a + j ≤ s ⟨j, hj⟩ := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      have h := ih (by omega)
      have ht := hs (show (⟨j, by omega⟩ : Fin k) < ⟨j+1, hj⟩ from Fin.mk_lt_mk.mpr (by omega))
      omega
  have hab : s a + (k - 1) ≤ s b := span _ (by omega)
  have start : s a ≤ x := by omega
  by_contra! hgap
  have stay (j : ℕ) (hj : j < k) : s ⟨j, hj⟩ ≤ x := by
    induction j with
    | zero => exact start
    | succ j ih =>
      have hprev := ih (by omega)
      have ne : s ⟨j, by omega⟩ ≠ x := by
        intro e
        apply avoid ⟨j, by omega⟩
        rw [e]
        exact hleft
      have ne' : s ⟨j+1, hj⟩ ≠ x+1 := by
        intro e
        apply avoid ⟨j+1, hj⟩
        rw [e]
        exact hright
      have step : s ⟨j+1, hj⟩ - s ⟨j, by omega⟩ ≤ max_gap k s := by
        unfold max_gap
        exact Finset.le_sup (f := fun i : Fin (k-1) =>
          s ⟨i.val+1, by omega⟩ - s ⟨i.val, by omega⟩)
          (Finset.mem_univ (⟨j, by omega⟩ : Fin (k-1)))
      omega
  exact hxm.not_ge (stay (k-1) (by omega))

end OMA.R_Erdos287_erdos_287_R2_H3_R1
