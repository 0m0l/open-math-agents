import OMAReductions.R_oeis_a088018_R1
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

private abbrev Q (m : ℕ) : Prop := m = 2 ∨ m = 3 ∨ G 1 m ∨ G 3 m ∨ G 6 m

private lemma pq {m : ℕ} (h : Q m) : m.Prime := by
  rcases h with rfl | rfl | h | h | h
  · exact Nat.prime_two
  · exact Nat.prime_three
  all_goals exact pg h

private abbrev A (j : ℕ) : Prop := ∃ k < 150, j + 7 + k + 2 ≤ 2 * (j + 7) ∧ Q (j + 7 + k) ∧ Q (j + 7 + k + 2)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a088018_R1.H1 := by
  have : ∀ a < 10, ∀ i < 100, A (a * 100 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  intro n _ hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 7 := ⟨n - 7, by omega⟩
  have h := this (j / 100) (by omega) (j % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h
  obtain ⟨k, -, a, b, c⟩ := h
  exact ⟨_, by omega, a, pq b, pq c⟩
