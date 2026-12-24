import OMAStatements.S_oeis_a048590
import Mathlib.Tactic

namespace OMA.S_oeis_a048590

private def u : ℕ → ℕ
  | 0 => 6 | 1 => 8 | 2 => 11 | 3 => 15
  | n + 4 => u (n + 3) + u n

private def b : ℕ → ℕ
  | 0 => 8 | n + 1 => u n + 3

private lemma uz (k : ℕ) : (u (k + 4) : ℤ) = u (k + 3) + u k := by
  exact_mod_cast (rfl : u (k + 4) = u (k + 3) + u k)

private lemma ud (n : ℕ) : 2 * u n ≤ u (n + 3) := by
  match n with
  | 0 | 1 | 2 | 3 => decide
  | k + 4 =>
    have h1 := ud (k + 3); have h2 := ud k
    have h4 : u (k + 4) = u (k + 3) + u k := rfl
    have h7 : u (k + 7) = u (k + 6) + u (k + 3) := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h4 h7 ⊢; omega

private lemma u23 (n : ℕ) : 2 * u (n + 1) ≤ 3 * u n := by
  match n with
  | 0 | 1 | 2 => decide
  | k + 3 =>
    have := ud k; have h4 : u (k + 4) = u (k + 3) + u k := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at h4 ⊢; omega

private def Q (n : ℕ) : ℤ := (u n : ℤ) * u (n + 2) - (u (n + 1) : ℤ) ^ 2

private lemma Q6 (n : ℕ) : Q (n + 6) = Q n + Q (n + 2) - Q (n + 3) - Q (n + 4) := by
  simp only [Q, Nat.add_assoc, Nat.reduceAdd]
  have h4 := uz n; have h5 := uz (n + 1); have h6 := uz (n + 2)
  have h7 := uz (n + 3); have h8 := uz (n + 4)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h5 h6 h7 h8
  rw [h8, h7, h6, h5, h4]; ring

private lemma ab {x y : ℤ} : 4 * |x| ≤ y ↔ -y ≤ 4 * x ∧ 4 * x ≤ y := by
  rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma Qb (k : ℕ) : 4 * |Q (k + 7)| ≤ (u (k + 7) : ℤ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 10
    · interval_cases k <;> decide
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 10 := ⟨k - 10, by omega⟩
    have p0 := ab.1 (ih m (by omega))
    have p1 := ab.1 (ih (m + 1) (by omega))
    have p3 := ab.1 (ih (m + 3) (by omega))
    have p5 := ab.1 (ih (m + 5) (by omega))
    have p6 := ab.1 (ih (m + 6) (by omega))
    have q0 := Q6 (m + 7); have q1 := Q6 (m + 8); have q2 := Q6 (m + 9); have q4 := Q6 (m + 11)
    have h4 := uz (m + 7); have h5 := uz (m + 8); have h6 := uz (m + 9); have h7 := uz (m + 10)
    have h8 := uz (m + 11); have h9 := uz (m + 12); have h10 := uz (m + 13)
    have hm : u (m + 8) ≤ u (m + 9) := by
      have := u23 (m + 5)
      have := uz (m + 5); have := uz (m + 4); simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    exact ab.2 ⟨by omega, by omega⟩

private lemma Db (n : ℕ) :
    0 ≤ (b n : ℤ) * b (n + 2) - (b (n + 1) : ℤ) ^ 2 ∧
      (b n : ℤ) * b (n + 2) - (b (n + 1) : ℤ) ^ 2 < b n := by
  by_cases hn : n < 8
  · interval_cases n <;> decide
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have hq := ab.1 (Qb m)
  have hb0 : (b (m + 8) : ℤ) = u (m + 7) + 3 := rfl
  have hb1 : (b (m + 9) : ℤ) = u (m + 8) + 3 := rfl
  have hb2 : (b (m + 10) : ℤ) = u (m + 9) + 3 := rfl
  have h5 := uz (m + 1); have h8 := uz (m + 4); have h9 := uz (m + 5)
  have h4 := ud (m + 1); have h7 := ud (m + 4)
  have a1 := u23 (m + 1); have a2 := u23 (m + 2); have a3 := u23 (m + 3)
  have h6 := uz (m + 1); have hg := uz (m + 2); have hh := uz (m + 3)
  simp only [Q, Nat.add_assoc, Nat.reduceAdd] at *
  rw [hb0, hb1, hb2]
  have hd : ((u (m + 7) : ℤ) + 3) * (u (m + 9) + 3) - (u (m + 8) + 3 : ℤ) ^ 2 =
      u (m + 7) * u (m + 9) - u (m + 8) ^ 2 + 3 * u (m + 1) := by
    linear_combination 3 * h9 - 3 * h8 + 3 * h5
  omega

private lemma bp (n : ℕ) : 0 < b n := by
  cases n with | zero => decide | succ k => exact Nat.succ_pos _

private lemma abeq (n : ℕ) : a n = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => rfl
    | k + 2 =>
      change ⌈(a (k + 1) : ℚ) ^ 2 / a k⌉₊ = b (k + 2)
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have h2 := bp (k + 2); have h0 : (0 : ℚ) < b k := Nat.cast_pos.2 (bp k)
      obtain ⟨d0, d1⟩ := Db k
      have q0 : (0 : ℚ) ≤ b k * b (k + 2) - (b (k + 1) : ℚ) ^ 2 := by exact_mod_cast d0
      have q1 : (b k : ℚ) * b (k + 2) - (b (k + 1) : ℚ) ^ 2 < b k := by exact_mod_cast d1
      rw [Nat.ceil_eq_iff h2.ne', lt_div_iff₀ h0, div_le_iff₀ h0, Nat.cast_sub h2, Nat.cast_one]
      exact ⟨by linarith, by linarith⟩

end OMA.S_oeis_a048590

theorem OMA.solution : type_of% @OMA.S_oeis_a048590.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  rw [show k + 6 - 1 = k + 5 by omega, show k + 6 - 2 = k + 4 by omega,
    show k + 6 - 4 = k + 2 by omega, show k + 6 - 5 = k + 1 by omega,
    OMA.S_oeis_a048590.abeq, OMA.S_oeis_a048590.abeq, OMA.S_oeis_a048590.abeq,
    OMA.S_oeis_a048590.abeq, OMA.S_oeis_a048590.abeq]
  have hu4 : OMA.S_oeis_a048590.u (k + 4) = OMA.S_oeis_a048590.u (k + 3) + OMA.S_oeis_a048590.u k := rfl
  have hu5 : OMA.S_oeis_a048590.u (k + 5) = OMA.S_oeis_a048590.u (k + 4) + OMA.S_oeis_a048590.u (k + 1) := rfl
  change ((OMA.S_oeis_a048590.u (k + 5) + 3 : ℕ) : ℤ) =
    2 * ((OMA.S_oeis_a048590.u (k + 4) + 3 : ℕ) : ℤ) -
      ((OMA.S_oeis_a048590.u (k + 3) + 3 : ℕ) : ℤ) +
      ((OMA.S_oeis_a048590.u (k + 1) + 3 : ℕ) : ℤ) -
      ((OMA.S_oeis_a048590.u k + 3 : ℕ) : ℤ)
  omega
