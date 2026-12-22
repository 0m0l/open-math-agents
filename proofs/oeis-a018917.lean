import OMAStatements.S_oeis_a018917
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace OMA.S_oeis_a018917

private def b : ℕ → ℤ
  | 0 => 3 | 1 => 5 | 2 => 8 | 3 => 12
  | n + 4 => b (n + 3) + b (n + 2) - b n

private lemma ba (n : ℕ) : b (n + 3) = b (n + 1) + b n + 4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [Nat.add_assoc, Nat.reduceAdd]
    have : b (n + 4) = b (n + 3) + b (n + 2) - b n := rfl
    omega

private lemma bp (n : ℕ) : 0 < b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 3
    · interval_cases n <;> norm_num [b]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have := ba k; have := ih k (by omega); have := ih (k + 1) (by omega); omega

private def c (n : ℕ) : ℤ := b n + 4

private lemma cs (n : ℕ) : c (n + 3) = c (n + 1) + c n := by simp [c, ba]; omega

private lemma cr (n : ℕ) (hn : 4 ≤ n) :
    33 * c n ≤ 25 * c (n + 1) ∧ 3 * c (n + 1) ≤ 4 * c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 7
    · interval_cases n <;> norm_num [c, b]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have := ih k (by omega) (by omega); have := ih (k + 1) (by omega) (by omega)
    have := cs k; have := cs (k + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega

private lemma cl (n : ℕ) (hn : 5 ≤ n) : 28 ≤ c n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => have := (cr n (by omega)).1; omega

private def e (n : ℕ) : ℤ := c (n + 1) ^ 2 - c n * c (n + 2)

private lemma e5 (n : ℕ) : e (n + 5) = e n - e (n + 1) := by
  have es k : e (k + 3) = e k - e (k + 2) := by
    have h0 := cs k; have h1 := cs (k + 1); have h2 := cs (k + 2)
    unfold e; simp only [Nat.add_assoc, Nat.reduceAdd] at *; rw [h2, h1, h0]; ring
  have h0 := es n; have h1 := es (n + 1); have h2 := es (n + 2)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2; omega

private lemma eb (n : ℕ) (hn : 4 ≤ n) : -c n ≤ 3 * e n ∧ 3 * e n ≤ c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 9
    · interval_cases n <;> norm_num [e, c, b]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    have := ih k (by omega) (by omega); have := ih (k + 1) (by omega) (by omega)
    have := e5 k; have := cs k; have := cs (k + 2); have := bp (k + 2)
    simp only [c, Nat.add_assoc, Nat.reduceAdd] at *; omega

private lemma db (n : ℕ) : 0 < b (n + 1) ^ 2 - b n * b (n + 2) ∧ b (n + 1) ^ 2 - b n * b (n + 2) ≤ b n := by
  by_cases h : n < 5
  · interval_cases n <;> norm_num [b]
  have := cr n (by omega); have := cr (n + 1) (by omega)
  have := eb n (by omega); have := cl n (by omega)
  have hr : b (n + 1) ^ 2 - b n * b (n + 2) = e n + 4 * (c n + c (n + 2) - 2 * c (n + 1)) := by
    unfold e c; ring
  simp only [c, Nat.add_assoc, Nat.reduceAdd] at *; omega

private lemma ae (n : ℕ) : (a n : ℤ) = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2
    · interval_cases n <;> rfl
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hi := ih (k + 1) (by omega); have := bp (k + 1)
    have hpow : 1 ≤ a (k + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))
    change (((a (k + 1) ^ 2 - 1) / a k : ℕ) : ℤ) = b (k + 2)
    rw [Int.natCast_ediv, Int.natCast_sub hpow, Int.natCast_pow, hi, ih k (by omega)]
    have ⟨h0, h1⟩ := db k
    rw [Int.ediv_eq_iff_of_pos (bp k), mul_comm (b (k + 2))]; omega

private lemma bpv (n : ℕ) : b (n + 1) - b n = padovan (n + 9) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 3
    · interval_cases n <;> norm_num [b, padovan]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have h0 := ih k (by omega); have h1 := ih (k + 1) (by omega)
    have : b (k + 4) - b (k + 3) = (b (k + 2) - b (k + 1)) + (b (k + 1) - b k) := by
      have := ba k; have := ba (k + 1); simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega
    have hs : padovan (k + 12) = padovan (k + 10) + padovan (k + 9) := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at h1 ⊢; rw [this, h1, h0, hs, Int.natCast_add]

open PowerSeries in
theorem sol :
    (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 4)) ∧
    ((1 - X) * (1 - X ^ 2 - X ^ 3) * PowerSeries.mk (fun n => (a n : ℤ)) = 3 + 2 * X - X ^ 3) ∧
    (∀ n : ℕ, 1 ≤ n → a n = a (n - 1) + padovan (n + 8)) := by
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    simp only [Nat.add_sub_cancel, show k + 4 - 2 = k + 2 by omega, ae]
    rfl
  · simp only [ae]
    rw [show ((1 - X) * (1 - X ^ 2 - X ^ 3) : ℤ⟦X⟧) = 1 - X ^ 1 - X ^ 2 + X ^ 4 by ring,
      show (3 + 2 * X - X ^ 3 : ℤ⟦X⟧) = C 3 + C 2 * X ^ 1 - X ^ 3 by simp]
    ext n
    simp only [sub_mul, add_mul, one_mul, map_add, map_sub,
      coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_C, coeff_X_pow]
    by_cases h : n < 4
    · interval_cases n <;> norm_num [b]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    simp (disch := omega) only [if_pos, if_neg]
    change b (k + 4) - b (k + 3) - b (k + 2) + b k = _
    have : b (k + 4) = b (k + 3) + b (k + 2) - b k := rfl; omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact_mod_cast (by rw [ae, ae, show k + 1 + 8 = k + 9 by omega, ← bpv k]; ring : (a (k + 1) : ℤ) = (a k : ℤ) + (padovan (k + 1 + 8) : ℤ))

end OMA.S_oeis_a018917

theorem OMA.solution : type_of% @OMA.S_oeis_a018917.main := OMA.S_oeis_a018917.sol
