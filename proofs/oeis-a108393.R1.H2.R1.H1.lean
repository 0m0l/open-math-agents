import OMAReductions.R_oeis_a108393_R1_H2_R1
import Mathlib

private def PP : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a => PP k a * PP k (a + 2 ^ k)

private lemma dP : ∀ k a d, a ≤ d → d < a + 2 ^ k → d ∣ PP k a
  | 0, a, d, h, l => by
    obtain rfl : d = a := by omega
    exact dvd_rfl
  | k + 1, a, d, h, l => by
    rw [pow_succ] at l
    unfold PP
    rcases Nat.lt_or_ge d (a + 2 ^ k) with c | c
    · exact Dvd.dvd.mul_right (dP k a d h c) _
    · exact Dvd.dvd.mul_left (dP k (a + 2 ^ k) d c (by omega)) _

private abbrev G (k m : ℕ) : Prop :=
  2 ^ k + 1 < m ∧ m < (2 + 2 ^ k) * (2 + 2 ^ k) ∧ Nat.gcd m (PP k 2) = 1

private lemma pg {k m : ℕ} (h : G k m) : m.Prime := by
  obtain ⟨h1, hm, h⟩ := h
  have t := Nat.two_pow_pos k
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, fun d hd hs hdvd => ?_⟩
  have s := Nat.le_sqrt.1 hs
  have l : d < 2 + 2 ^ k := by
    by_contra c
    have := Nat.mul_le_mul (not_lt.1 c) (not_lt.1 c)
    linarith
  have := Nat.dvd_gcd hdvd (dP k 2 d hd l)
  rw [h] at this
  have := Nat.le_of_dvd one_pos this
  omega

private abbrev Q (m : ℕ) : Prop := m = 2 ∨ m = 3 ∨ G 14 m

private lemma pq {m : ℕ} (h : Q m) : m.Prime := by
  rcases h with rfl | rfl | h
  · exact Nat.prime_two
  · exact Nat.prime_three
  all_goals exact pg h

private abbrev B (n : ℕ) : Prop := n = 811 ∨ ∃ h < 41, 0 < h ∧ 2 * h ^ 2 ≤ n ∧ Q (n ^ 2 + 4 * h ^ 2)

private abbrev A (j : ℕ) : Prop := B (6 * j + 503) ∧ B (6 * j + 505)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a108393_R1_H2_R1.H1 := by
  have : ∀ a < 16, ∀ i < 100, A (a * 100 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  have key : ∀ n, B n → n ≠ 811 → ∃ h : ℕ, 0 < h ∧ 2 * h ^ 2 ≤ n ∧ (n ^ 2 + 4 * h ^ 2).Prime := by
    rintro n (rfl | ⟨h, -, a, b, c⟩) e
    · exact absurd rfl e
    · exact ⟨h, a, b, pq c⟩
  intro p h5 hn hp e
  have h2 : ¬ 2 ∣ p := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 d
    omega
  have h3 : ¬ 3 ∣ p := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 d
    omega
  obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ : (∃ j, p = 6 * j + 503) ∨ ∃ j, p = 6 * j + 505 := by
    rcases (by omega : p % 6 = 5 ∨ p % 6 = 1) with c | c
    · exact Or.inl ⟨(p - 503) / 6, by omega⟩
    · exact Or.inr ⟨(p - 505) / 6, by omega⟩
  all_goals
    have h := this (j / 100) (by omega) (j % 100) (Nat.mod_lt _ (by norm_num))
    rw [Nat.div_add_mod'] at h
  · exact key _ h.1 e
  · exact key _ h.2 e
