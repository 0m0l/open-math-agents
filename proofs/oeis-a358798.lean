import OMAStatements.S_oeis_a358798
import Mathlib

open OMA.S_oeis_a358798

theorem OMA.solution : type_of% @OMA.S_oeis_a358798.main := by
  rintro ⟨a, h1, h2, hR⟩ E hE4 hEv
  choose e he using hR
  have hprime : ∀ i, 1 ≤ i → (a i).Prime := by
    intro i hi
    rcases (show i = 1 ∨ i = 2 ∨ ∃ m, i = m + 3 by
      rcases i with _ | _ | _ | m
      · omega
      · left; rfl
      · right; left; rfl
      · right; right; exact ⟨m, rfl⟩) with h | h | ⟨m, rfl⟩
    · subst h; rw [h1]; exact Nat.prime_two
    · subst h; rw [h2]; exact Nat.prime_three
    · exact (he m).2.1.1
  have hcov : ∀ n, Covered a (n+3) (e n) := by
    intro n
    obtain ⟨_, hor⟩ := (he n).2.1
    rcases hor with h | ⟨i, hi1, hi2, h⟩
    · exact ⟨n+3, n+3, by omega, le_refl _, by omega, le_refl _, h⟩
    · exact ⟨i, n+3, hi1, by omega, by omega, le_refl _, h⟩
  have hlt : ∀ n, e n < e (n+1) := by
    intro n
    have hm : e (n+1) ∈ missing a (n+1+2) := (he (n+1)).1.1
    have hm2 : 4 ≤ e (n+1) ∧ Even (e (n+1)) ∧ ¬ Covered a (n+1+2) (e (n+1)) := hm
    obtain ⟨h4, hev, hnc⟩ := hm2
    have hm' : e (n+1) ∈ missing a (n+2) := by
      show 4 ≤ e (n+1) ∧ Even (e (n+1)) ∧ ¬ Covered a (n+2) (e (n+1))
      refine ⟨h4, hev, ?_⟩
      rintro ⟨i, j, hi1, hi2, hj1, hj2, h⟩
      exact hnc ⟨i, j, hi1, by omega, hj1, by omega, h⟩
    have hle : e n ≤ e (n+1) := (he n).1.2 hm'
    have hne : e n ≠ e (n+1) := by
      intro heq
      apply hnc
      obtain ⟨i, j, hi1, hi2, hj1, hj2, h⟩ := hcov n
      exact ⟨i, j, hi1, by omega, hj1, by omega, by rw [← heq]; exact h⟩
    omega
  have hid : ∀ n, n ≤ e n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih => have := hlt k; omega
  by_contra hcon
  have hmiss : ∀ n, E ∈ missing a (n+2) := by
    intro n
    show 4 ≤ E ∧ Even E ∧ ¬ Covered a (n+2) E
    refine ⟨hE4, hEv, ?_⟩
    rintro ⟨i, j, hi1, hi2, hj1, hj2, h⟩
    exact hcon ⟨a i, a j, hprime i hi1, hprime j hj1, h⟩
  have h3 := (he (E+1)).1.2 (hmiss (E+1))
  have h4 := hid (E+1)
  omega
