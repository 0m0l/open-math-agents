import FormalConjectures.Wikipedia.CollatzConjecture
import Mathlib

-- Reduction CollatzConjecture.collatz_conjecture.R12 of Collatz conjecture
-- Credit: @devin

/-!
# Collatz through the accelerated family `3*k+2`

Every odd input `u = 2*v+1` maps in exactly two raw Collatz steps to `3*v+2`, so every
positive orbit hits the arithmetic progression `fam k = 2+3*k` (the seed `fam 0 = 2` lies
in the trivial cycle).  This family is sharply aligned with the odd inverse: if the orbit
of `fam k` ever contains an odd term `u < 2*k+1`, then writing `u = 2*v+1` gives `v < k`
and two further steps land exactly on `fam v`.

For even positive indices this odd-hit condition is automatic: `fam k` is even, its first
odd term `u` is at most `fam k / 2 = (3*k+2)/2 < 2*k+1`, and this file proves that case
constructively.  The whole remaining difficulty is isolated in `H1` and `H2`: odd index descent for the classes `5 mod 8`
and `3 mod 4` (the class `1 mod 8` is resolved constructively after one odd step, since
`72*z+16` is divisible by `8`).  Strong induction on the index then
proves Collatz.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R12

open CollatzConjecture

private abbrev Good (n : ℕ) : Prop := ∃ t : ℕ, collatzStep^[t] n = 1

private def fam (k : ℕ) : ℕ := 2 + 3 * k

/-- Odd-term index descent for positive indices congruent to `5 mod 8` other than `21 mod 32`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k % 8 = 5 → k % 32 ≠ 21 → ∃ u t : ℕ, u % 2 = 1 ∧ u < 2 * k + 1 ∧
    collatzStep^[t] (fam k) = u

/-- Odd-term index descent for positive indices congruent to `3 mod 4` other than `27 mod 32`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → k % 4 = 3 → k % 32 ≠ 27 → ∃ u t : ℕ, u % 2 = 1 ∧ u < 2 * k + 1 ∧
    collatzStep^[t] (fam k) = u

lemma iterate_add (a b x : ℕ) :
    collatzStep^[a + b] x = collatzStep^[a] (collatzStep^[b] x) := by
  rw [Function.iterate_add_apply]

/-- Every positive input reaches a first odd term, the odd part of `x`. -/
lemma first_odd (x : ℕ) (hx : 0 < x) :
    ∃ u t : ℕ, u % 2 = 1 ∧ collatzStep^[t] x = u ∧ x = 2 ^ t * u := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
      by_cases odd : x % 2 = 1
      · exact ⟨x, 0, odd, by simp, by simp⟩
      · have even : x % 2 = 0 := by omega
        have poshalf : 0 < x / 2 := by omega
        have small : x / 2 < x := by omega
        obtain ⟨u, t, hu, hit, hmul⟩ := ih (x / 2) small poshalf
        refine ⟨u, t + 1, hu, ?_, ?_⟩
        · rw [Function.iterate_succ_apply]
          have step : collatzStep x = x / 2 := by
            have he : Even x := Nat.even_iff.mpr even
            simp [collatzStep, he]
          rw [step, hit]
        · have halve : x = 2 * (x / 2) := by omega
          calc x = 2 * (x / 2) := halve
            _ = 2 * (2 ^ t * u) := by rw [hmul]
            _ = 2 ^ (t + 1) * u := by ring

/-- Two raw steps send an odd input `u = 2*v+1` exactly to `fam v`. -/
lemma odd_to_fam (u : ℕ) (hu : u % 2 = 1) :
    collatzStep^[2] u = fam ((u - 1) / 2) := by
  have hu2 : u = 2 * ((u - 1) / 2) + 1 := by omega
  have s1 : collatzStep u = 3 * u + 1 := by
    have ho : ¬ Even u := by rw [Nat.even_iff]; omega
    simp [collatzStep, ho]
  have s2 : collatzStep (3 * u + 1) = 3 * ((u - 1) / 2) + 2 := by
    have he : Even (3 * u + 1) := ⟨3 * ((u - 1) / 2) + 2, by omega⟩
    calc collatzStep (3 * u + 1) = (3 * u + 1) / 2 := by simp [collatzStep, he]
      _ = 3 * ((u - 1) / 2) + 2 := by omega
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  simp only [Function.iterate_zero, id_eq]
  rw [s1, s2]
  change 3 * ((u - 1) / 2) + 2 = 2 + 3 * ((u - 1) / 2)
  ring

/-- An odd hit below `2*k+1` yields a strict within-family index descent. -/
lemma descends_of_odd_hit (k u t : ℕ) (hu : u % 2 = 1) (hub : u < 2 * k + 1)
    (hit : collatzStep^[t] (fam k) = u) :
    ∃ j t' : ℕ, j < k ∧ collatzStep^[t'] (fam k) = fam j := by
  refine ⟨(u - 1) / 2, t + 2, by omega, ?_⟩
  have split : t + 2 = 2 + t := by omega
  rw [split, iterate_add, hit]
  exact odd_to_fam u hu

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

/-- Every positive orbit reaches the progression `2+3*k`: halve even inputs and apply
the accelerated odd step at the first odd input. -/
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
      · exact ⟨(n - 1) / 2, 2, odd_to_fam n (by omega)⟩

/-- Constructive descent for indices congruent to `1 mod 8`: after one odd step the
value `72*z+16` is divisible by `8`, so its first odd term is already small enough. -/
lemma descent_mod8_one (z : ℕ) :
    ∃ j t' : ℕ, j < 8 * z + 1 ∧ collatzStep^[t'] (fam (8 * z + 1)) = fam j := by
  have f0 : fam (8 * z + 1) = 24 * z + 5 := by
    change 2 + 3 * (8 * z + 1) = 24 * z + 5
    ring
  have s1 : collatzStep (fam (8 * z + 1)) = 72 * z + 16 := by
    rw [f0]
    have ho : ¬ Even (24 * z + 5) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (24 * z + 5) = 3 * (24 * z + 5) + 1 := by simp [collatzStep, ho]
      _ = 72 * z + 16 := by ring
  obtain ⟨u, t, hu, hit, hmul⟩ := first_odd (72 * z + 16) (by omega)
  have ht : 3 ≤ t := by
    by_contra h
    push_neg at h
    interval_cases t <;> simp at hmul <;> omega
  have hpow : 8 ≤ 2 ^ t := by
    calc 8 = 2 ^ 3 := by simp
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
  have h8u : 8 * u ≤ 72 * z + 16 := by
    calc 8 * u ≤ 2 ^ t * u := Nat.mul_le_mul_right u hpow
      _ = 72 * z + 16 := hmul.symm
  have hub : u < 2 * (8 * z + 1) + 1 := by omega
  have hit1 : collatzStep^[t + 1] (fam (8 * z + 1)) = u := by
    rw [Function.iterate_succ_apply, s1]
    exact hit
  exact descends_of_odd_hit (8 * z + 1) u (t + 1) hu hub hit1

/-- Constructive descent for even positive indices: the first odd term of `fam k` is
already small enough. -/
lemma even_index_descent (k : ℕ) (hk : 0 < k) (hke : k % 2 = 0) :
    ∃ j t' : ℕ, j < k ∧ collatzStep^[t'] (fam k) = fam j := by
  have hfk : fam k = 2 + 3 * k := rfl
  have xpos : 0 < fam k := by omega
  have xeven : fam k % 2 = 0 := by omega
  obtain ⟨u, t, hu, hit, hmul⟩ := first_odd (fam k) xpos
  have ht : 1 ≤ t := by
    by_contra h
    push_neg at h
    have t0 : t = 0 := by omega
    subst t0
    simp at hmul
    omega
  have hub : u < 2 * k + 1 := by
    have hpow : 2 ≤ 2 ^ t := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
    have h2u : 2 * u ≤ 2 + 3 * k := by
      calc 2 * u ≤ 2 ^ t * u := Nat.mul_le_mul_right u hpow
        _ = fam k := hmul.symm
        _ = 2 + 3 * k := hfk
    omega
  exact descends_of_odd_hit k u t hu hub hit

/-- Constructive descent for indices congruent to `21 mod 32`: exact forced chain. -/
lemma descent_mod32_21 (z : ℕ) :
    ∃ j t' : ℕ, j < 32 * z + 21 ∧ collatzStep^[t'] (fam (32 * z + 21)) = fam j := by
  have st1 : collatzStep (96 * z + 65) = 288 * z + 196 := by
    have ho : ¬ Even (96 * z + 65) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (96 * z + 65) = 3 * (96 * z + 65) + 1 := by simp [collatzStep, ho]
      _ = 288 * z + 196 := by ring
  have st2 : collatzStep (288 * z + 196) = 144 * z + 98 := by
    have he : Even (288 * z + 196) := ⟨144 * z + 98, by ring⟩
    calc collatzStep (288 * z + 196) = (288 * z + 196) / 2 := by simp [collatzStep, he]
      _ = 144 * z + 98 := by omega
  have st3 : collatzStep (144 * z + 98) = 72 * z + 49 := by
    have he : Even (144 * z + 98) := ⟨72 * z + 49, by ring⟩
    calc collatzStep (144 * z + 98) = (144 * z + 98) / 2 := by simp [collatzStep, he]
      _ = 72 * z + 49 := by omega
  have st4 : collatzStep (72 * z + 49) = 216 * z + 148 := by
    have ho : ¬ Even (72 * z + 49) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (72 * z + 49) = 3 * (72 * z + 49) + 1 := by simp [collatzStep, ho]
      _ = 216 * z + 148 := by ring
  have st5 : collatzStep (216 * z + 148) = 108 * z + 74 := by
    have he : Even (216 * z + 148) := ⟨108 * z + 74, by ring⟩
    calc collatzStep (216 * z + 148) = (216 * z + 148) / 2 := by simp [collatzStep, he]
      _ = 108 * z + 74 := by omega
  have st6 : collatzStep (108 * z + 74) = 54 * z + 37 := by
    have he : Even (108 * z + 74) := ⟨54 * z + 37, by ring⟩
    calc collatzStep (108 * z + 74) = (108 * z + 74) / 2 := by simp [collatzStep, he]
      _ = 54 * z + 37 := by omega
  have hit : collatzStep^[6] (fam (32 * z + 21)) = 54 * z + 37 := by
    have f0 : fam (32 * z + 21) = 96 * z + 65 := by
      change 2 + 3 * (32 * z + 21) = 96 * z + 65
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6]

  exact descends_of_odd_hit (32 * z + 21) (54 * z + 37) 6 (by omega) (by omega) hit

/-- Constructive descent for indices congruent to `27 mod 32`: exact forced chain. -/
lemma descent_mod32_27 (z : ℕ) :
    ∃ j t' : ℕ, j < 32 * z + 27 ∧ collatzStep^[t'] (fam (32 * z + 27)) = fam j := by
  have st1 : collatzStep (96 * z + 83) = 288 * z + 250 := by
    have ho : ¬ Even (96 * z + 83) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (96 * z + 83) = 3 * (96 * z + 83) + 1 := by simp [collatzStep, ho]
      _ = 288 * z + 250 := by ring
  have st2 : collatzStep (288 * z + 250) = 144 * z + 125 := by
    have he : Even (288 * z + 250) := ⟨144 * z + 125, by ring⟩
    calc collatzStep (288 * z + 250) = (288 * z + 250) / 2 := by simp [collatzStep, he]
      _ = 144 * z + 125 := by omega
  have st3 : collatzStep (144 * z + 125) = 432 * z + 376 := by
    have ho : ¬ Even (144 * z + 125) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (144 * z + 125) = 3 * (144 * z + 125) + 1 := by simp [collatzStep, ho]
      _ = 432 * z + 376 := by ring
  have st4 : collatzStep (432 * z + 376) = 216 * z + 188 := by
    have he : Even (432 * z + 376) := ⟨216 * z + 188, by ring⟩
    calc collatzStep (432 * z + 376) = (432 * z + 376) / 2 := by simp [collatzStep, he]
      _ = 216 * z + 188 := by omega
  have st5 : collatzStep (216 * z + 188) = 108 * z + 94 := by
    have he : Even (216 * z + 188) := ⟨108 * z + 94, by ring⟩
    calc collatzStep (216 * z + 188) = (216 * z + 188) / 2 := by simp [collatzStep, he]
      _ = 108 * z + 94 := by omega
  have st6 : collatzStep (108 * z + 94) = 54 * z + 47 := by
    have he : Even (108 * z + 94) := ⟨54 * z + 47, by ring⟩
    calc collatzStep (108 * z + 94) = (108 * z + 94) / 2 := by simp [collatzStep, he]
      _ = 54 * z + 47 := by omega
  have hit : collatzStep^[6] (fam (32 * z + 27)) = 54 * z + 47 := by
    have f0 : fam (32 * z + 27) = 96 * z + 83 := by
      change 2 + 3 * (32 * z + 27) = 96 * z + 83
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6]

  exact descends_of_odd_hit (32 * z + 27) (54 * z + 47) 6 (by omega) (by omega) hit

lemma family_zero_good : Good (fam 0) := by
  exact ⟨1, by decide⟩

theorem main : H1 → H2 → type_of% @CollatzConjecture.collatz_conjecture := by
  intro descent5 descent3 n hn
  have family_good : ∀ k : ℕ, Good (fam k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        by_cases hk : k = 0
        · subst k
          exact family_zero_good
        · by_cases evenk : k % 2 = 0
          · obtain ⟨j, t', hjk, meet⟩ := even_index_descent k (Nat.pos_of_ne_zero hk) evenk
            exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
          · by_cases mod81 : k % 8 = 1
            · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 8 * z + 1 := ⟨(k - 1) / 8, by omega⟩
              obtain ⟨j, t', hjk, meet⟩ := descent_mod8_one z
              exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
            · by_cases mod85 : k % 8 = 5
              · by_cases mod3221 : k % 32 = 21
                · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 32 * z + 21 := ⟨(k - 21) / 32, by omega⟩
                  obtain ⟨j, t', hjk, meet⟩ := descent_mod32_21 z
                  exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                · obtain ⟨u, t, hu, hub, hit⟩ := descent5 k (Nat.pos_of_ne_zero hk) mod85 mod3221
                  obtain ⟨j, t', hjk, meet⟩ := descends_of_odd_hit k u t hu hub hit
                  exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
              · have mod3 : k % 4 = 3 := by omega
                by_cases mod3227 : k % 32 = 27
                · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 32 * z + 27 := ⟨(k - 27) / 32, by omega⟩
                  obtain ⟨j, t', hjk, meet⟩ := descent_mod32_27 z
                  exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                · obtain ⟨u, t, hu, hub, hit⟩ := descent3 k (Nat.pos_of_ne_zero hk) mod3 mod3227
                  obtain ⟨j, t', hjk, meet⟩ := descends_of_odd_hit k u t hu hub hit
                  exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
  obtain ⟨k, t, hit⟩ := hits_family n hn
  exact good_of_meet (family_good k) ⟨t, 0, by simpa using hit⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R12
