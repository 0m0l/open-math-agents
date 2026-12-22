import OMAStatements.S_oeis_a127054
import Mathlib

namespace A127054
open OMA.S_oeis_a127054

def T (m : ℕ) := m * (m + 1) / 2

lemma twice (m : ℕ) : 2 * T m = m * (m + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

lemma step (m : ℕ) : T (m + 1) = T m + m + 1 := by
  nlinarith [twice m, twice (m + 1)]

lemma lower (m : ℕ) : m ≤ T m := by nlinarith [twice m]

-- Locate each positive column between successive triangular numbers.
lemma block (k : ℕ) (hk : 0 < k) : ∃ m r, 0 < r ∧ r ≤ m + 1 ∧ k = T m + r := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨0, 1, by decide, le_rfl, rfl⟩
    | succ k =>
      obtain ⟨m, r, a, b, e⟩ := ih (by omega)
      by_cases h : r < m + 1
      · exact ⟨m, r + 1, by omega, by omega, by omega⟩
      · exact ⟨m + 1, 1, by omega, by omega, by rw [step]; omega⟩

lemma height {m r : ℕ} (a : 0 < r) (b : r ≤ m + 1) : f (T m + r) = m + 1 := by
  unfold f
  have ht := twice m
  have h : 7 ≤ 8 * (T m + r) := by omega
  have e := Nat.sub_add_cancel h
  have h₁ : 2 * m + 1 ≤ Nat.sqrt (8 * (T m + r) - 7) := Nat.le_sqrt.mpr (by nlinarith)
  have h₂ : Nat.sqrt (8 * (T m + r) - 7) < 2 * m + 3 := Nat.sqrt_lt.mpr (by nlinarith)
  omega

lemma row0 (k : ℕ) : B 0 k = 1 := by rw [B]
lemma col0 (n : ℕ) : B (n + 1) 0 = 0 := by rw [B]

lemma recB (n k : ℕ) (hk : 0 < k) :
    B (n + 1) k = B (n + 1) (k - f k) + (n + f k) * B n k := by
  cases k with
  | zero => omega
  | succ k => rw [B]; congr 2; omega

lemma row1 (k : ℕ) : B 1 k = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact col0 0
    obtain ⟨m, r, a, b, e⟩ := block k hk
    have hf := height a b
    rw [← e] at hf
    have := lower m
    rw [recB 0 k hk, ih _ (by omega), row0]
    omega

-- The first difference in a row is the preceding row in the next triangular block.
lemma diff (n : ℕ) : ∀ k, 0 < k → B (n + 1) k = B (n + 1) (k - 1) + B n (k + f k) := by
  induction n with
  | zero => intro k hk; rw [row1, row1, row0]; omega
  | succ n hn =>
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      obtain ⟨m, r, a, b, e⟩ := block k hk
      have hf : f k = m + 1 := e ▸ height a b
      have shift : k + f k = T (m + 1) + r := by rw [step]; omega
      have hs : f (k + f k) = m + 2 := shift ▸ height a (by omega)
      have pred : B (n + 2) (k - 1) = B (n + 2) (k - (m + 1)) + (n + 1 + m) * B (n + 1) (k - 1) := by
        cases m with
        | zero =>
          have : k = 1 := by simp [T] at e; omega
          simp [this, col0]
        | succ m =>
          have ht := step m
          by_cases hr : r = 1
          · have idx : k - 1 = T m + (m + 1) := by omega
            rw [recB (n + 1) (k - 1) (by omega), show f (k - 1) = m + 1 from idx ▸ height (by omega) le_rfl]
            congr 2; omega
          · have u : k - 1 = T (m + 1) + (r - 1) := by omega
            have v : k - (m + 2) = T m + (r - 1) := by omega
            have hu : f (k - 1) = m + 2 := u ▸ height (by omega) (by omega)
            have hv : f (k - (m + 2)) = m + 1 := v ▸ height (by omega) (by omega)
            have h := ih (k - (m + 2)) (by omega) (by omega)
            rw [hv, show k - (m + 2) + (m + 1) = k - 1 by omega,
              show k - (m + 2) - 1 = k - 1 - (m + 2) by omega] at h
            rw [recB (n + 1) (k - 1) (by omega), hu, h]
            ring
      have q := recB n (k + f k) (by omega)
      rw [hs, show k + f k - (m + 2) = k - 1 by omega] at q
      rw [recB (n + 1) k hk, pred, q, hn k hk, hf]
      ring

lemma sumB (n k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), B (n + 1) (i + f i) = B (n + 2) k := by
  induction k with
  | zero => simp [show f 0 = 0 by decide +kernel, col0]
  | succ k ih => rw [Finset.sum_range_succ, ih, diff (n + 1) (k + 1) (by omega)]; rfl

lemma p0 : p 0 := by
  intro t ht h
  change 0 = T t at h
  have := lower t
  omega

lemma between {m j : ℕ} (a : T m < j) (b : j < T (m + 1)) : p j := by
  have mono : Monotone T := fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul h (by omega))
  intro t ht h
  change j = T t at h
  rcases le_or_gt t m with e | e
  · have := mono e; omega
  · have := mono (show m + 1 ≤ t by omega); omega

open Classical in
lemma count (m r : ℕ) (a : 0 < r) (b : r ≤ m + 1) : Nat.count p (T m + r) + m = T m + r := by
  induction m generalizing r with
  | zero =>
    obtain rfl : r = 1 := by omega
    simp [T, Nat.count_succ, p0]
  | succ m ih =>
    induction r with
    | zero => omega
    | succ r hr =>
      rw [← Nat.add_assoc (T (m + 1)) r 1, Nat.count_succ]
      rcases Nat.eq_zero_or_pos r with rfl | h
      · have hn : ¬p (T (m + 1)) := fun h => h (m + 1) (by omega) rfl
        have hi := ih (m + 1) (by omega) le_rfl
        simp only [Nat.add_zero, if_neg hn]
        simp only [← Nat.add_assoc] at hi
        rw [step]
        omega
      · have hp := between (m := m + 1) (j := T (m + 1) + r) (by omega) (by rw [step (m + 1)]; omega)
        rw [if_pos hp]
        have := hr h (by omega)
        omega

lemma nth (i : ℕ) : Nat.nth p i = i + f i := by
  classical
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa [show f 0 = 0 by decide +kernel] using Nat.nth_count p0
  obtain ⟨m, r, a, b, rfl⟩ := block i hi
  have hc := count (m + 1) r a (by omega)
  have hp := between (m := m + 1) (j := T (m + 1) + r) (by omega) (by rw [step (m + 1)]; omega)
  have h := Nat.nth_count hp
  have ht := step m
  rw [show Nat.count p (T (m + 1) + r) = T m + r by omega] at h
  rw [h, height a b]
  omega

lemma rows (n k : ℕ) : A (n + 1) k = A n k + B (n + 1) k := by
  induction n generalizing k with
  | zero => simp [A, row1, Nat.add_comm]
  | succ n ih =>
    change ∑ i ∈ Finset.range (k + 1), A (n + 1) (Nat.nth p i) = _
    simp only [ih, Finset.sum_add_distrib]
    change A (n + 1) k + _ = _
    rw [ih]
    simp only [nth, sumB]

end A127054

theorem OMA.solution : type_of% @OMA.S_oeis_a127054.main := by
  intro n k h
  cases n with
  | zero => omega
  | succ n => exact A127054.rows n k
