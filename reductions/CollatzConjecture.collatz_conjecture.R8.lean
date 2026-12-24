import FormalConjectures.Wikipedia.CollatzConjecture
import Mathlib

-- Reduction CollatzConjecture.collatz_conjecture.R8 of Collatz conjecture
-- Credit: @devin

/-!
# Collatz through the elementary progression `3*k+1`

The first odd term on any positive raw Collatz orbit is either already congruent to `1`
modulo `3`, or its odd-step image `3*x+1` is congruent to `1` modulo `3`.  Thus every
positive orbit hits the arithmetic progression `1+3*k`.  No lifting theorem is needed.

This file proves that elementary sufficiency input.  It isolates the whole remaining
difficulty in the within-family index-descent statements `H1` and `H2`: every positive
index `k` must meet the orbit of an earlier index `j<k`, split off as the only remaining hard classes.  Since the seed value `fam 0 = 1` is
already in the trivial cycle, strong induction on the index then proves Collatz.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R8

open CollatzConjecture

private abbrev Good (n : ℕ) : Prop := ∃ t : ℕ, collatzStep^[t] n = 1

private def fam (k : ℕ) : ℕ := 1 + 3 * k

/-- Within-family index descent on indices congruent to `2 mod 4`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k % 4 = 2 → ∃ j t s : ℕ, j < k ∧
    collatzStep^[t] (fam k) = collatzStep^[s] (fam j)

/-- Within-family index descent on indices congruent to `3 mod 4`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → k % 4 = 3 → ∃ j t s : ℕ, j < k ∧
    collatzStep^[t] (fam k) = collatzStep^[s] (fam j)


lemma meet_mod4_zero (z : ℕ) :
    collatzStep^[3] (fam (4 * z)) = fam (3 * z) := by
  have f0 : fam (4 * z) = 1 + 12 * z := by
    change 1 + 3 * (4 * z) = 1 + 12 * z
    ring
  have s1 : collatzStep (fam (4 * z)) = 4 + 36 * z := by
    rw [f0]
    have ho : ¬ Even (1 + 12 * z) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1 + 12 * z) = 3 * (1 + 12 * z) + 1 := by simp [collatzStep, ho]
      _ = 4 + 36 * z := by ring
  have s2 : collatzStep (4 + 36 * z) = 2 + 18 * z := by
    have he : Even (4 + 36 * z) := ⟨2 + 18 * z, by ring⟩
    calc collatzStep (4 + 36 * z) = (4 + 36 * z) / 2 := by simp [collatzStep, he]
      _ = 2 + 18 * z := by omega
  have s3 : collatzStep (2 + 18 * z) = fam (3 * z) := by
    have he : Even (2 + 18 * z) := ⟨1 + 9 * z, by ring⟩
    calc collatzStep (2 + 18 * z) = (2 + 18 * z) / 2 := by simp [collatzStep, he]
      _ = 1 + 9 * z := by omega
      _ = fam (3 * z) := by
        change 1 + 9 * z = 1 + 3 * (3 * z)
        ring
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
  simp only [Function.iterate_zero, id_eq]
  rw [s1, s2, s3]

lemma meet_mod4_one (z : ℕ) :
    collatzStep^[2] (fam (4 * z + 1)) = fam z := by
  have f0 : fam (4 * z + 1) = 4 + 12 * z := by
    change 1 + 3 * (4 * z + 1) = 4 + 12 * z
    ring
  have s1 : collatzStep (fam (4 * z + 1)) = 2 + 6 * z := by
    rw [f0]
    have he : Even (4 + 12 * z) := ⟨2 + 6 * z, by ring⟩
    calc collatzStep (4 + 12 * z) = (4 + 12 * z) / 2 := by simp [collatzStep, he]
      _ = 2 + 6 * z := by omega
  have s2 : collatzStep (2 + 6 * z) = fam z := by
    have he : Even (2 + 6 * z) := ⟨1 + 3 * z, by ring⟩
    calc collatzStep (2 + 6 * z) = (2 + 6 * z) / 2 := by simp [collatzStep, he]
      _ = 1 + 3 * z := by omega
      _ = fam z := by rfl
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  simp only [Function.iterate_zero, id_eq]
  rw [s1, s2]

lemma iterate_add (a b x : ℕ) :
    collatzStep^[a + b] x = collatzStep^[a] (collatzStep^[b] x) := by
  rw [Function.iterate_add_apply]

lemma cycle_state_gen (x q : ℕ)
    (hx : x = 1 ∨ x = 2 ∨ x = 4) :
    collatzStep^[q] x = 1 ∨ collatzStep^[q] x = 2 ∨ collatzStep^[q] x = 4 := by
  induction q generalizing x with
  | zero => simpa using hx
  | succ q ih =>
      rw [Function.iterate_succ_apply]
      apply ih
      rcases hx with h | h | h <;> subst x
      · right; right; decide
      · left; decide
      · right; left; decide

lemma cycle_state (q : ℕ) :
    collatzStep^[q] 1 = 1 ∨ collatzStep^[q] 1 = 2 ∨ collatzStep^[q] 1 = 4 :=
  cycle_state_gen 1 q (Or.inl rfl)

lemma cycle_tail (q : ℕ) : ∃ u : ℕ, collatzStep^[u] (collatzStep^[q] 1) = 1 := by
  rcases cycle_state q with h | h | h
  · exact ⟨0, by simpa [h]⟩
  · exact ⟨1, by rw [h]; decide⟩
  · exact ⟨2, by rw [h]; decide⟩

lemma good_tail (y s : ℕ) (hy : Good y) :
    ∃ u : ℕ, collatzStep^[u] (collatzStep^[s] y) = 1 := by
  obtain ⟨r, hr⟩ := hy
  by_cases hsr : s ≤ r
  · use r - s
    have split : r = (r - s) + s := by omega
    rw [split, iterate_add] at hr
    exact hr
  · have split : s = (s - r) + r := by omega
    rw [split, iterate_add, hr]
    exact cycle_tail (s - r)

lemma good_of_meet {x y : ℕ} (hy : Good y)
    (meet : ∃ t s : ℕ, collatzStep^[t] x = collatzStep^[s] y) : Good x := by
  obtain ⟨t, s, hts⟩ := meet
  obtain ⟨u, hu⟩ := good_tail y s hy
  use u + t
  rw [iterate_add, hts]
  exact hu

/-- Every positive orbit reaches the progression `1+3*k`, in fact at zero time on the
family side.  The proof repeatedly halves even inputs until the first odd input. -/
lemma hits_family (n : ℕ) (hn : 0 < n) : ∃ k t : ℕ, collatzStep^[t] n = fam k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases even : n % 2 = 0
      · have poshalf : 0 < n / 2 := by omega
        have small : n / 2 < n := by omega
        obtain ⟨k, t, hit⟩ := ih (n / 2) small poshalf
        refine ⟨k, t + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        have step : collatzStep n = n / 2 := by
          have he : Even n := Nat.even_iff.mpr even
          simp [collatzStep, he]
        rw [step, hit]
      · by_cases hitmod : n % 3 = 1
        · refine ⟨(n - 1) / 3, 0, ?_⟩
          simp only [Function.iterate_zero, id_eq]
          change n = 1 + 3 * ((n - 1) / 3)
          omega
        · refine ⟨n, 1, ?_⟩
          rw [Function.iterate_succ_apply]
          have step : collatzStep n = 3 * n + 1 := by
            have ho : ¬ Even n := by rw [Nat.even_iff]; omega
            simp [collatzStep, ho]
          rw [step]
          change 3 * n + 1 = 1 + 3 * n
          omega

lemma family_zero_good : Good (fam 0) := by
  exact ⟨0, by decide⟩

theorem main : H1 → H2 → type_of% @CollatzConjecture.collatz_conjecture := by
  intro descentEven descentOdd n hn
  have family_good : ∀ k : ℕ, Good (fam k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        by_cases hk : k = 0
        · subst k
          exact family_zero_good
        · by_cases easy0 : k % 4 = 0
          · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 4 * z := ⟨k / 4, by omega⟩
            refine good_of_meet (ih (3 * z) (by omega)) ⟨3, 0, ?_⟩
            simp only [Function.iterate_zero, id_eq]
            exact meet_mod4_zero z
          · by_cases easy1 : k % 4 = 1
            · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 4 * z + 1 := ⟨k / 4, by omega⟩
              refine good_of_meet (ih z (by omega)) ⟨2, 0, ?_⟩
              simp only [Function.iterate_zero, id_eq]
              exact meet_mod4_one z
            · by_cases hard2 : k % 4 = 2
              · obtain ⟨j, t, s, hjk, meet⟩ := descentEven k (Nat.pos_of_ne_zero hk) hard2
                exact good_of_meet (ih j hjk) ⟨t, s, meet⟩
              · have hard3 : k % 4 = 3 := by omega
                obtain ⟨j, t, s, hjk, meet⟩ := descentOdd k (Nat.pos_of_ne_zero hk) hard3
                exact good_of_meet (ih j hjk) ⟨t, s, meet⟩
  obtain ⟨k, t, hit⟩ := hits_family n hn
  exact good_of_meet (family_good k) ⟨t, 0, by simpa using hit⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R8
