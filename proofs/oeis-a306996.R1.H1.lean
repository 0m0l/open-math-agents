import OMAReductions.R_oeis_a306996_R1
import Mathlib

private def rt (m : ℕ) : ℕ :=
  [8192, 4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1].foldl
    (fun r b => if (r + b) * (r + b) ≤ m then r + b else r) 0

private def pr (m : ℕ) : Bool :=
  2 < m && m % 2 != 0 && m < (rt m + 1) * (rt m + 1) &&
    (List.range (rt m / 2)).all fun i => m % (2 * i + 3) != 0

private lemma ps {m : ℕ} (h : pr m = true) : m.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [pr, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    bne_iff_ne] at h
  obtain ⟨⟨⟨h2, ho⟩, hm⟩, h⟩ := h
  refine ⟨by omega, fun d hd hs hdvd => ?_⟩
  have := Nat.le_sqrt.1 hs
  have z := Nat.mod_eq_zero_of_dvd hdvd
  by_cases e : d % 2 = 0
  · have := Nat.mod_mod_of_dvd m (Nat.dvd_of_mod_eq_zero e)
    omega
  · have l : d < rt m + 1 := by nlinarith
    have := h ((d - 3) / 2) (by omega)
    rw [show 2 * ((d - 3) / 2) + 3 = d by omega] at this
    exact this z

private abbrev B (n : ℕ) : Prop :=
  ∃ q < 350, pr q = true ∧ q < n ∧ pr (4 * n + q) = true

private abbrev A (j : ℕ) : Prop := B (6 * j + 5) ∧ B (6 * j + 7)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a306996_R1.H1 := by
  have : ∀ a < 50, ∀ i < 100, A (a * 100 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  have key : ∀ n, B n → 0 < OMA.S_oeis_a306996.countPrimes n := by
    rintro n ⟨q, -, a, b, c⟩
    exact Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_range.2 b, ps a, ps c⟩⟩
  intro p hp h5 hn
  have h2 : ¬ 2 ∣ p := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 d
    omega
  have h3 : ¬ 3 ∣ p := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 d
    omega
  have h := this (p / 6 / 100) (by omega) (p / 6 % 100) (Nat.mod_lt _ (by norm_num))
  have g := this ((p / 6 - 1) / 100) (by omega) ((p / 6 - 1) % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h g
  rcases (by omega : p = 6 * (p / 6) + 5 ∨ p = 6 * (p / 6 - 1) + 7) with e | e
  · rw [e]
    exact key _ h.1
  · rw [e]
    exact key _ g.2
