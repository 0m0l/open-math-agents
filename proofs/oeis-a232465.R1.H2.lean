import OMAReductions.R_oeis_a232465_R1
import Mathlib

private theorem prime_eq_of_card {i p : ℕ} (hp : p.Prime)
    (hc : ((Finset.range p).filter Nat.Prime).card = i) :
    OMA.S_oeis_a232465.prime (i + 1) = p := by
  unfold OMA.S_oeis_a232465.prime
  simp only [Nat.add_sub_cancel]
  rw [← hc, ← Nat.count_eq_card_filter_range]
  exact Nat.nth_count hp

theorem OMA.solution : OMA.R_oeis_a232465_R1.H2 := by
  have hp1 : OMA.S_oeis_a232465.prime 1 = 2 :=
    prime_eq_of_card (by decide) (by decide)
  have hp2 : OMA.S_oeis_a232465.prime 2 = 3 :=
    prime_eq_of_card (by decide) (by decide)
  have hp3 : OMA.S_oeis_a232465.prime 3 = 5 :=
    prime_eq_of_card (by decide) (by decide)
  have hp4 : OMA.S_oeis_a232465.prime 4 = 7 :=
    prime_eq_of_card (by decide) (by decide)
  have hp5 : OMA.S_oeis_a232465.prime 5 = 11 :=
    prime_eq_of_card (by decide) (by decide)
  intro n hn
  have hn' : n = 1 ∨ n = 3 ∨ n = 6 := by
    simpa using hn
  rcases hn' with rfl | rfl | rfl
  · rintro ⟨k, hk1, hk2, _⟩
    omega
  · rintro ⟨k, hk1, hk2, hp⟩
    have hk : k = 1 := by omega
    subst hk
    rw [show (3 - 1 : ℕ) = 2 by decide, hp1, hp2] at hp
    exact absurd hp (by decide)
  · rintro ⟨k, hk1, hk2, hp⟩
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl
    · rw [show (6 - 1 : ℕ) = 5 by decide, hp1, hp5] at hp
      exact absurd hp (by decide)
    · rw [show (6 - 2 : ℕ) = 4 by decide, hp2, hp4] at hp
      exact absurd hp (by decide)
    · rw [show (6 - 3 : ℕ) = 3 by decide, hp3] at hp
      exact absurd hp (by decide)
