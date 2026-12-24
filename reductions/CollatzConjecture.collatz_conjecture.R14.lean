import FormalConjectures.Wikipedia.CollatzConjecture
import Mathlib

-- Reduction CollatzConjecture.collatz_conjecture.R14 of Collatz conjecture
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

namespace OMA.R_CollatzConjecture_collatz_conjecture_R14

open CollatzConjecture

private abbrev Good (n : ℕ) : Prop := ∃ t : ℕ, collatzStep^[t] n = 1

private def fam (k : ℕ) : ℕ := 2 + 3 * k

/-- Odd-term index descent for positive indices congruent to `5 mod 8` other than `21 mod 32`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k % 8 = 5 → k % 32 ≠ 21 → k % 64 ≠ 5 → k % 256 ≠ 29 → k % 256 ≠ 93 → k % 256 ≠ 101 → k % 256 ≠ 109 → k % 256 ≠ 165 → k % 256 ≠ 189 → k % 256 ≠ 221 → k % 256 ≠ 229 → ∃ u t : ℕ, u % 2 = 1 ∧ u < 2 * k + 1 ∧
    collatzStep^[t] (fam k) = u

/-- Odd-term index descent for positive indices congruent to `3 mod 4` other than `27 mod 32`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → k % 4 = 3 → k % 32 ≠ 27 → k % 64 ≠ 43 → k % 256 ≠ 3 → k % 256 ≠ 7 → k % 256 ≠ 11 → k % 256 ≠ 47 → k % 256 ≠ 67 → k % 256 ≠ 71 → k % 256 ≠ 87 → k % 256 ≠ 131 → k % 256 ≠ 139 → k % 256 ≠ 147 → k % 256 ≠ 167 → k % 256 ≠ 199 → k % 256 ≠ 203 → k % 256 ≠ 227 → ∃ u t : ℕ, u % 2 = 1 ∧ u < 2 * k + 1 ∧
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

/-- Constructive descent for indices congruent to `5 mod 64`: exact forced chain. -/
lemma descent_mod64_5 (z : ℕ) :
    ∃ j t' : ℕ, j < 64 * z + 5 ∧ collatzStep^[t'] (fam (64 * z + 5)) = fam j := by
  have st1 : collatzStep (192 * z + 17) = 576 * z + 52 := by
    have ho : ¬ Even (192 * z + 17) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (192 * z + 17) = 3 * (192 * z + 17) + 1 := by simp [collatzStep, ho]
      _ = 576 * z + 52 := by ring
  have st2 : collatzStep (576 * z + 52) = 288 * z + 26 := by
    have he : Even (576 * z + 52) := ⟨288 * z + 26, by ring⟩
    calc collatzStep (576 * z + 52) = (576 * z + 52) / 2 := by simp [collatzStep, he]
      _ = 288 * z + 26 := by omega
  have st3 : collatzStep (288 * z + 26) = 144 * z + 13 := by
    have he : Even (288 * z + 26) := ⟨144 * z + 13, by ring⟩
    calc collatzStep (288 * z + 26) = (288 * z + 26) / 2 := by simp [collatzStep, he]
      _ = 144 * z + 13 := by omega
  have st4 : collatzStep (144 * z + 13) = 432 * z + 40 := by
    have ho : ¬ Even (144 * z + 13) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (144 * z + 13) = 3 * (144 * z + 13) + 1 := by simp [collatzStep, ho]
      _ = 432 * z + 40 := by ring
  have st5 : collatzStep (432 * z + 40) = 216 * z + 20 := by
    have he : Even (432 * z + 40) := ⟨216 * z + 20, by ring⟩
    calc collatzStep (432 * z + 40) = (432 * z + 40) / 2 := by simp [collatzStep, he]
      _ = 216 * z + 20 := by omega
  have st6 : collatzStep (216 * z + 20) = 108 * z + 10 := by
    have he : Even (216 * z + 20) := ⟨108 * z + 10, by ring⟩
    calc collatzStep (216 * z + 20) = (216 * z + 20) / 2 := by simp [collatzStep, he]
      _ = 108 * z + 10 := by omega
  have st7 : collatzStep (108 * z + 10) = 54 * z + 5 := by
    have he : Even (108 * z + 10) := ⟨54 * z + 5, by ring⟩
    calc collatzStep (108 * z + 10) = (108 * z + 10) / 2 := by simp [collatzStep, he]
      _ = 54 * z + 5 := by omega
  have hit : collatzStep^[7] (fam (64 * z + 5)) = 54 * z + 5 := by
    have f0 : fam (64 * z + 5) = 192 * z + 17 := by
      change 2 + 3 * (64 * z + 5) = 192 * z + 17
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7]
  exact descends_of_odd_hit (64 * z + 5) (54 * z + 5) 7 (by omega) (by omega) hit

/-- Constructive descent for indices congruent to `43 mod 64`: exact forced chain. -/
lemma descent_mod64_43 (z : ℕ) :
    ∃ j t' : ℕ, j < 64 * z + 43 ∧ collatzStep^[t'] (fam (64 * z + 43)) = fam j := by
  have st1 : collatzStep (192 * z + 131) = 576 * z + 394 := by
    have ho : ¬ Even (192 * z + 131) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (192 * z + 131) = 3 * (192 * z + 131) + 1 := by simp [collatzStep, ho]
      _ = 576 * z + 394 := by ring
  have st2 : collatzStep (576 * z + 394) = 288 * z + 197 := by
    have he : Even (576 * z + 394) := ⟨288 * z + 197, by ring⟩
    calc collatzStep (576 * z + 394) = (576 * z + 394) / 2 := by simp [collatzStep, he]
      _ = 288 * z + 197 := by omega
  have st3 : collatzStep (288 * z + 197) = 864 * z + 592 := by
    have ho : ¬ Even (288 * z + 197) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (288 * z + 197) = 3 * (288 * z + 197) + 1 := by simp [collatzStep, ho]
      _ = 864 * z + 592 := by ring
  have st4 : collatzStep (864 * z + 592) = 432 * z + 296 := by
    have he : Even (864 * z + 592) := ⟨432 * z + 296, by ring⟩
    calc collatzStep (864 * z + 592) = (864 * z + 592) / 2 := by simp [collatzStep, he]
      _ = 432 * z + 296 := by omega
  have st5 : collatzStep (432 * z + 296) = 216 * z + 148 := by
    have he : Even (432 * z + 296) := ⟨216 * z + 148, by ring⟩
    calc collatzStep (432 * z + 296) = (432 * z + 296) / 2 := by simp [collatzStep, he]
      _ = 216 * z + 148 := by omega
  have st6 : collatzStep (216 * z + 148) = 108 * z + 74 := by
    have he : Even (216 * z + 148) := ⟨108 * z + 74, by ring⟩
    calc collatzStep (216 * z + 148) = (216 * z + 148) / 2 := by simp [collatzStep, he]
      _ = 108 * z + 74 := by omega
  have st7 : collatzStep (108 * z + 74) = 54 * z + 37 := by
    have he : Even (108 * z + 74) := ⟨54 * z + 37, by ring⟩
    calc collatzStep (108 * z + 74) = (108 * z + 74) / 2 := by simp [collatzStep, he]
      _ = 54 * z + 37 := by omega
  have hit : collatzStep^[7] (fam (64 * z + 43)) = 54 * z + 37 := by
    have f0 : fam (64 * z + 43) = 192 * z + 131 := by
      change 2 + 3 * (64 * z + 43) = 192 * z + 131
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7]
  exact descends_of_odd_hit (64 * z + 43) (54 * z + 37) 7 (by omega) (by omega) hit

lemma descent_mod256_3 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 3 ∧ collatzStep^[t'] (fam (256 * z + 3)) = fam j := by
  have st1 : collatzStep (768 * z + 11) = 2304 * z + 34 := by
    have ho : ¬ Even (768 * z + 11) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 11) = 3 * (768 * z + 11) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 34 := by ring
  have st2 : collatzStep (2304 * z + 34) = 1152 * z + 17 := by
    have he : Even (2304 * z + 34) := ⟨1152 * z + 17, by ring⟩
    calc collatzStep (2304 * z + 34) = (2304 * z + 34) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 17 := by omega
  have st3 : collatzStep (1152 * z + 17) = 3456 * z + 52 := by
    have ho : ¬ Even (1152 * z + 17) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 17) = 3 * (1152 * z + 17) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 52 := by ring
  have st4 : collatzStep (3456 * z + 52) = 1728 * z + 26 := by
    have he : Even (3456 * z + 52) := ⟨1728 * z + 26, by ring⟩
    calc collatzStep (3456 * z + 52) = (3456 * z + 52) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 26 := by omega
  have st5 : collatzStep (1728 * z + 26) = 864 * z + 13 := by
    have he : Even (1728 * z + 26) := ⟨864 * z + 13, by ring⟩
    calc collatzStep (1728 * z + 26) = (1728 * z + 26) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 13 := by omega
  have st6 : collatzStep (864 * z + 13) = 2592 * z + 40 := by
    have ho : ¬ Even (864 * z + 13) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (864 * z + 13) = 3 * (864 * z + 13) + 1 := by simp [collatzStep, ho]
      _ = 2592 * z + 40 := by ring
  have st7 : collatzStep (2592 * z + 40) = 1296 * z + 20 := by
    have he : Even (2592 * z + 40) := ⟨1296 * z + 20, by ring⟩
    calc collatzStep (2592 * z + 40) = (2592 * z + 40) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 20 := by omega
  have st8 : collatzStep (1296 * z + 20) = 648 * z + 10 := by
    have he : Even (1296 * z + 20) := ⟨648 * z + 10, by ring⟩
    calc collatzStep (1296 * z + 20) = (1296 * z + 20) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 10 := by omega
  have st9 : collatzStep (648 * z + 10) = 324 * z + 5 := by
    have he : Even (648 * z + 10) := ⟨324 * z + 5, by ring⟩
    calc collatzStep (648 * z + 10) = (648 * z + 10) / 2 := by simp [collatzStep, he]
      _ = 324 * z + 5 := by omega
  have hit : collatzStep^[9] (fam (256 * z + 3)) = 324 * z + 5 := by
    have f0 : fam (256 * z + 3) = 768 * z + 11 := by
      change 2 + 3 * (256 * z + 3) = 768 * z + 11
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9]
  exact descends_of_odd_hit (256 * z + 3) (324 * z + 5) 9 (by omega) (by omega) hit

lemma descent_mod256_7 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 7 ∧ collatzStep^[t'] (fam (256 * z + 7)) = fam j := by
  have st1 : collatzStep (768 * z + 23) = 2304 * z + 70 := by
    have ho : ¬ Even (768 * z + 23) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 23) = 3 * (768 * z + 23) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 70 := by ring
  have st2 : collatzStep (2304 * z + 70) = 1152 * z + 35 := by
    have he : Even (2304 * z + 70) := ⟨1152 * z + 35, by ring⟩
    calc collatzStep (2304 * z + 70) = (2304 * z + 70) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 35 := by omega
  have st3 : collatzStep (1152 * z + 35) = 3456 * z + 106 := by
    have ho : ¬ Even (1152 * z + 35) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 35) = 3 * (1152 * z + 35) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 106 := by ring
  have st4 : collatzStep (3456 * z + 106) = 1728 * z + 53 := by
    have he : Even (3456 * z + 106) := ⟨1728 * z + 53, by ring⟩
    calc collatzStep (3456 * z + 106) = (3456 * z + 106) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 53 := by omega
  have st5 : collatzStep (1728 * z + 53) = 5184 * z + 160 := by
    have ho : ¬ Even (1728 * z + 53) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1728 * z + 53) = 3 * (1728 * z + 53) + 1 := by simp [collatzStep, ho]
      _ = 5184 * z + 160 := by ring
  have st6 : collatzStep (5184 * z + 160) = 2592 * z + 80 := by
    have he : Even (5184 * z + 160) := ⟨2592 * z + 80, by ring⟩
    calc collatzStep (5184 * z + 160) = (5184 * z + 160) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 80 := by omega
  have st7 : collatzStep (2592 * z + 80) = 1296 * z + 40 := by
    have he : Even (2592 * z + 80) := ⟨1296 * z + 40, by ring⟩
    calc collatzStep (2592 * z + 80) = (2592 * z + 80) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 40 := by omega
  have st8 : collatzStep (1296 * z + 40) = 648 * z + 20 := by
    have he : Even (1296 * z + 40) := ⟨648 * z + 20, by ring⟩
    calc collatzStep (1296 * z + 40) = (1296 * z + 40) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 20 := by omega
  have st9 : collatzStep (648 * z + 20) = 324 * z + 10 := by
    have he : Even (648 * z + 20) := ⟨324 * z + 10, by ring⟩
    calc collatzStep (648 * z + 20) = (648 * z + 20) / 2 := by simp [collatzStep, he]
      _ = 324 * z + 10 := by omega
  have st10 : collatzStep (324 * z + 10) = 162 * z + 5 := by
    have he : Even (324 * z + 10) := ⟨162 * z + 5, by ring⟩
    calc collatzStep (324 * z + 10) = (324 * z + 10) / 2 := by simp [collatzStep, he]
      _ = 162 * z + 5 := by omega
  have hit : collatzStep^[10] (fam (256 * z + 7)) = 162 * z + 5 := by
    have f0 : fam (256 * z + 7) = 768 * z + 23 := by
      change 2 + 3 * (256 * z + 7) = 768 * z + 23
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10]
  exact descends_of_odd_hit (256 * z + 7) (162 * z + 5) 10 (by omega) (by omega) hit

lemma descent_mod256_11 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 11 ∧ collatzStep^[t'] (fam (256 * z + 11)) = fam j := by
  have st1 : collatzStep (768 * z + 35) = 2304 * z + 106 := by
    have ho : ¬ Even (768 * z + 35) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 35) = 3 * (768 * z + 35) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 106 := by ring
  have st2 : collatzStep (2304 * z + 106) = 1152 * z + 53 := by
    have he : Even (2304 * z + 106) := ⟨1152 * z + 53, by ring⟩
    calc collatzStep (2304 * z + 106) = (2304 * z + 106) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 53 := by omega
  have st3 : collatzStep (1152 * z + 53) = 3456 * z + 160 := by
    have ho : ¬ Even (1152 * z + 53) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 53) = 3 * (1152 * z + 53) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 160 := by ring
  have st4 : collatzStep (3456 * z + 160) = 1728 * z + 80 := by
    have he : Even (3456 * z + 160) := ⟨1728 * z + 80, by ring⟩
    calc collatzStep (3456 * z + 160) = (3456 * z + 160) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 80 := by omega
  have st5 : collatzStep (1728 * z + 80) = 864 * z + 40 := by
    have he : Even (1728 * z + 80) := ⟨864 * z + 40, by ring⟩
    calc collatzStep (1728 * z + 80) = (1728 * z + 80) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 40 := by omega
  have st6 : collatzStep (864 * z + 40) = 432 * z + 20 := by
    have he : Even (864 * z + 40) := ⟨432 * z + 20, by ring⟩
    calc collatzStep (864 * z + 40) = (864 * z + 40) / 2 := by simp [collatzStep, he]
      _ = 432 * z + 20 := by omega
  have st7 : collatzStep (432 * z + 20) = 216 * z + 10 := by
    have he : Even (432 * z + 20) := ⟨216 * z + 10, by ring⟩
    calc collatzStep (432 * z + 20) = (432 * z + 20) / 2 := by simp [collatzStep, he]
      _ = 216 * z + 10 := by omega
  have st8 : collatzStep (216 * z + 10) = 108 * z + 5 := by
    have he : Even (216 * z + 10) := ⟨108 * z + 5, by ring⟩
    calc collatzStep (216 * z + 10) = (216 * z + 10) / 2 := by simp [collatzStep, he]
      _ = 108 * z + 5 := by omega
  have hit : collatzStep^[8] (fam (256 * z + 11)) = 108 * z + 5 := by
    have f0 : fam (256 * z + 11) = 768 * z + 35 := by
      change 2 + 3 * (256 * z + 11) = 768 * z + 35
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8]
  exact descends_of_odd_hit (256 * z + 11) (108 * z + 5) 8 (by omega) (by omega) hit

lemma descent_mod256_29 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 29 ∧ collatzStep^[t'] (fam (256 * z + 29)) = fam j := by
  have st1 : collatzStep (768 * z + 89) = 2304 * z + 268 := by
    have ho : ¬ Even (768 * z + 89) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 89) = 3 * (768 * z + 89) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 268 := by ring
  have st2 : collatzStep (2304 * z + 268) = 1152 * z + 134 := by
    have he : Even (2304 * z + 268) := ⟨1152 * z + 134, by ring⟩
    calc collatzStep (2304 * z + 268) = (2304 * z + 268) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 134 := by omega
  have st3 : collatzStep (1152 * z + 134) = 576 * z + 67 := by
    have he : Even (1152 * z + 134) := ⟨576 * z + 67, by ring⟩
    calc collatzStep (1152 * z + 134) = (1152 * z + 134) / 2 := by simp [collatzStep, he]
      _ = 576 * z + 67 := by omega
  have st4 : collatzStep (576 * z + 67) = 1728 * z + 202 := by
    have ho : ¬ Even (576 * z + 67) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (576 * z + 67) = 3 * (576 * z + 67) + 1 := by simp [collatzStep, ho]
      _ = 1728 * z + 202 := by ring
  have st5 : collatzStep (1728 * z + 202) = 864 * z + 101 := by
    have he : Even (1728 * z + 202) := ⟨864 * z + 101, by ring⟩
    calc collatzStep (1728 * z + 202) = (1728 * z + 202) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 101 := by omega
  have st6 : collatzStep (864 * z + 101) = 2592 * z + 304 := by
    have ho : ¬ Even (864 * z + 101) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (864 * z + 101) = 3 * (864 * z + 101) + 1 := by simp [collatzStep, ho]
      _ = 2592 * z + 304 := by ring
  have st7 : collatzStep (2592 * z + 304) = 1296 * z + 152 := by
    have he : Even (2592 * z + 304) := ⟨1296 * z + 152, by ring⟩
    calc collatzStep (2592 * z + 304) = (2592 * z + 304) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 152 := by omega
  have st8 : collatzStep (1296 * z + 152) = 648 * z + 76 := by
    have he : Even (1296 * z + 152) := ⟨648 * z + 76, by ring⟩
    calc collatzStep (1296 * z + 152) = (1296 * z + 152) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 76 := by omega
  have st9 : collatzStep (648 * z + 76) = 324 * z + 38 := by
    have he : Even (648 * z + 76) := ⟨324 * z + 38, by ring⟩
    calc collatzStep (648 * z + 76) = (648 * z + 76) / 2 := by simp [collatzStep, he]
      _ = 324 * z + 38 := by omega
  have st10 : collatzStep (324 * z + 38) = 162 * z + 19 := by
    have he : Even (324 * z + 38) := ⟨162 * z + 19, by ring⟩
    calc collatzStep (324 * z + 38) = (324 * z + 38) / 2 := by simp [collatzStep, he]
      _ = 162 * z + 19 := by omega
  have hit : collatzStep^[10] (fam (256 * z + 29)) = 162 * z + 19 := by
    have f0 : fam (256 * z + 29) = 768 * z + 89 := by
      change 2 + 3 * (256 * z + 29) = 768 * z + 89
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10]
  exact descends_of_odd_hit (256 * z + 29) (162 * z + 19) 10 (by omega) (by omega) hit

lemma descent_mod256_47 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 47 ∧ collatzStep^[t'] (fam (256 * z + 47)) = fam j := by
  have st1 : collatzStep (768 * z + 143) = 2304 * z + 430 := by
    have ho : ¬ Even (768 * z + 143) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 143) = 3 * (768 * z + 143) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 430 := by ring
  have st2 : collatzStep (2304 * z + 430) = 1152 * z + 215 := by
    have he : Even (2304 * z + 430) := ⟨1152 * z + 215, by ring⟩
    calc collatzStep (2304 * z + 430) = (2304 * z + 430) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 215 := by omega
  have st3 : collatzStep (1152 * z + 215) = 3456 * z + 646 := by
    have ho : ¬ Even (1152 * z + 215) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 215) = 3 * (1152 * z + 215) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 646 := by ring
  have st4 : collatzStep (3456 * z + 646) = 1728 * z + 323 := by
    have he : Even (3456 * z + 646) := ⟨1728 * z + 323, by ring⟩
    calc collatzStep (3456 * z + 646) = (3456 * z + 646) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 323 := by omega
  have st5 : collatzStep (1728 * z + 323) = 5184 * z + 970 := by
    have ho : ¬ Even (1728 * z + 323) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1728 * z + 323) = 3 * (1728 * z + 323) + 1 := by simp [collatzStep, ho]
      _ = 5184 * z + 970 := by ring
  have st6 : collatzStep (5184 * z + 970) = 2592 * z + 485 := by
    have he : Even (5184 * z + 970) := ⟨2592 * z + 485, by ring⟩
    calc collatzStep (5184 * z + 970) = (5184 * z + 970) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 485 := by omega
  have st7 : collatzStep (2592 * z + 485) = 7776 * z + 1456 := by
    have ho : ¬ Even (2592 * z + 485) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2592 * z + 485) = 3 * (2592 * z + 485) + 1 := by simp [collatzStep, ho]
      _ = 7776 * z + 1456 := by ring
  have st8 : collatzStep (7776 * z + 1456) = 3888 * z + 728 := by
    have he : Even (7776 * z + 1456) := ⟨3888 * z + 728, by ring⟩
    calc collatzStep (7776 * z + 1456) = (7776 * z + 1456) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 728 := by omega
  have st9 : collatzStep (3888 * z + 728) = 1944 * z + 364 := by
    have he : Even (3888 * z + 728) := ⟨1944 * z + 364, by ring⟩
    calc collatzStep (3888 * z + 728) = (3888 * z + 728) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 364 := by omega
  have st10 : collatzStep (1944 * z + 364) = 972 * z + 182 := by
    have he : Even (1944 * z + 364) := ⟨972 * z + 182, by ring⟩
    calc collatzStep (1944 * z + 364) = (1944 * z + 364) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 182 := by omega
  have st11 : collatzStep (972 * z + 182) = 486 * z + 91 := by
    have he : Even (972 * z + 182) := ⟨486 * z + 91, by ring⟩
    calc collatzStep (972 * z + 182) = (972 * z + 182) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 91 := by omega
  have hit : collatzStep^[11] (fam (256 * z + 47)) = 486 * z + 91 := by
    have f0 : fam (256 * z + 47) = 768 * z + 143 := by
      change 2 + 3 * (256 * z + 47) = 768 * z + 143
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11]
  exact descends_of_odd_hit (256 * z + 47) (486 * z + 91) 11 (by omega) (by omega) hit

lemma descent_mod256_67 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 67 ∧ collatzStep^[t'] (fam (256 * z + 67)) = fam j := by
  have st1 : collatzStep (768 * z + 203) = 2304 * z + 610 := by
    have ho : ¬ Even (768 * z + 203) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 203) = 3 * (768 * z + 203) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 610 := by ring
  have st2 : collatzStep (2304 * z + 610) = 1152 * z + 305 := by
    have he : Even (2304 * z + 610) := ⟨1152 * z + 305, by ring⟩
    calc collatzStep (2304 * z + 610) = (2304 * z + 610) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 305 := by omega
  have st3 : collatzStep (1152 * z + 305) = 3456 * z + 916 := by
    have ho : ¬ Even (1152 * z + 305) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 305) = 3 * (1152 * z + 305) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 916 := by ring
  have st4 : collatzStep (3456 * z + 916) = 1728 * z + 458 := by
    have he : Even (3456 * z + 916) := ⟨1728 * z + 458, by ring⟩
    calc collatzStep (3456 * z + 916) = (3456 * z + 916) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 458 := by omega
  have st5 : collatzStep (1728 * z + 458) = 864 * z + 229 := by
    have he : Even (1728 * z + 458) := ⟨864 * z + 229, by ring⟩
    calc collatzStep (1728 * z + 458) = (1728 * z + 458) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 229 := by omega
  have st6 : collatzStep (864 * z + 229) = 2592 * z + 688 := by
    have ho : ¬ Even (864 * z + 229) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (864 * z + 229) = 3 * (864 * z + 229) + 1 := by simp [collatzStep, ho]
      _ = 2592 * z + 688 := by ring
  have st7 : collatzStep (2592 * z + 688) = 1296 * z + 344 := by
    have he : Even (2592 * z + 688) := ⟨1296 * z + 344, by ring⟩
    calc collatzStep (2592 * z + 688) = (2592 * z + 688) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 344 := by omega
  have st8 : collatzStep (1296 * z + 344) = 648 * z + 172 := by
    have he : Even (1296 * z + 344) := ⟨648 * z + 172, by ring⟩
    calc collatzStep (1296 * z + 344) = (1296 * z + 344) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 172 := by omega
  have st9 : collatzStep (648 * z + 172) = 324 * z + 86 := by
    have he : Even (648 * z + 172) := ⟨324 * z + 86, by ring⟩
    calc collatzStep (648 * z + 172) = (648 * z + 172) / 2 := by simp [collatzStep, he]
      _ = 324 * z + 86 := by omega
  have st10 : collatzStep (324 * z + 86) = 162 * z + 43 := by
    have he : Even (324 * z + 86) := ⟨162 * z + 43, by ring⟩
    calc collatzStep (324 * z + 86) = (324 * z + 86) / 2 := by simp [collatzStep, he]
      _ = 162 * z + 43 := by omega
  have hit : collatzStep^[10] (fam (256 * z + 67)) = 162 * z + 43 := by
    have f0 : fam (256 * z + 67) = 768 * z + 203 := by
      change 2 + 3 * (256 * z + 67) = 768 * z + 203
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10]
  exact descends_of_odd_hit (256 * z + 67) (162 * z + 43) 10 (by omega) (by omega) hit

lemma descent_mod256_71 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 71 ∧ collatzStep^[t'] (fam (256 * z + 71)) = fam j := by
  have st1 : collatzStep (768 * z + 215) = 2304 * z + 646 := by
    have ho : ¬ Even (768 * z + 215) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 215) = 3 * (768 * z + 215) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 646 := by ring
  have st2 : collatzStep (2304 * z + 646) = 1152 * z + 323 := by
    have he : Even (2304 * z + 646) := ⟨1152 * z + 323, by ring⟩
    calc collatzStep (2304 * z + 646) = (2304 * z + 646) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 323 := by omega
  have st3 : collatzStep (1152 * z + 323) = 3456 * z + 970 := by
    have ho : ¬ Even (1152 * z + 323) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 323) = 3 * (1152 * z + 323) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 970 := by ring
  have st4 : collatzStep (3456 * z + 970) = 1728 * z + 485 := by
    have he : Even (3456 * z + 970) := ⟨1728 * z + 485, by ring⟩
    calc collatzStep (3456 * z + 970) = (3456 * z + 970) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 485 := by omega
  have st5 : collatzStep (1728 * z + 485) = 5184 * z + 1456 := by
    have ho : ¬ Even (1728 * z + 485) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1728 * z + 485) = 3 * (1728 * z + 485) + 1 := by simp [collatzStep, ho]
      _ = 5184 * z + 1456 := by ring
  have st6 : collatzStep (5184 * z + 1456) = 2592 * z + 728 := by
    have he : Even (5184 * z + 1456) := ⟨2592 * z + 728, by ring⟩
    calc collatzStep (5184 * z + 1456) = (5184 * z + 1456) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 728 := by omega
  have st7 : collatzStep (2592 * z + 728) = 1296 * z + 364 := by
    have he : Even (2592 * z + 728) := ⟨1296 * z + 364, by ring⟩
    calc collatzStep (2592 * z + 728) = (2592 * z + 728) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 364 := by omega
  have st8 : collatzStep (1296 * z + 364) = 648 * z + 182 := by
    have he : Even (1296 * z + 364) := ⟨648 * z + 182, by ring⟩
    calc collatzStep (1296 * z + 364) = (1296 * z + 364) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 182 := by omega
  have st9 : collatzStep (648 * z + 182) = 324 * z + 91 := by
    have he : Even (648 * z + 182) := ⟨324 * z + 91, by ring⟩
    calc collatzStep (648 * z + 182) = (648 * z + 182) / 2 := by simp [collatzStep, he]
      _ = 324 * z + 91 := by omega
  have hit : collatzStep^[9] (fam (256 * z + 71)) = 324 * z + 91 := by
    have f0 : fam (256 * z + 71) = 768 * z + 215 := by
      change 2 + 3 * (256 * z + 71) = 768 * z + 215
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9]
  exact descends_of_odd_hit (256 * z + 71) (324 * z + 91) 9 (by omega) (by omega) hit

lemma descent_mod256_87 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 87 ∧ collatzStep^[t'] (fam (256 * z + 87)) = fam j := by
  have st1 : collatzStep (768 * z + 263) = 2304 * z + 790 := by
    have ho : ¬ Even (768 * z + 263) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 263) = 3 * (768 * z + 263) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 790 := by ring
  have st2 : collatzStep (2304 * z + 790) = 1152 * z + 395 := by
    have he : Even (2304 * z + 790) := ⟨1152 * z + 395, by ring⟩
    calc collatzStep (2304 * z + 790) = (2304 * z + 790) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 395 := by omega
  have st3 : collatzStep (1152 * z + 395) = 3456 * z + 1186 := by
    have ho : ¬ Even (1152 * z + 395) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 395) = 3 * (1152 * z + 395) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 1186 := by ring
  have st4 : collatzStep (3456 * z + 1186) = 1728 * z + 593 := by
    have he : Even (3456 * z + 1186) := ⟨1728 * z + 593, by ring⟩
    calc collatzStep (3456 * z + 1186) = (3456 * z + 1186) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 593 := by omega
  have st5 : collatzStep (1728 * z + 593) = 5184 * z + 1780 := by
    have ho : ¬ Even (1728 * z + 593) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1728 * z + 593) = 3 * (1728 * z + 593) + 1 := by simp [collatzStep, ho]
      _ = 5184 * z + 1780 := by ring
  have st6 : collatzStep (5184 * z + 1780) = 2592 * z + 890 := by
    have he : Even (5184 * z + 1780) := ⟨2592 * z + 890, by ring⟩
    calc collatzStep (5184 * z + 1780) = (5184 * z + 1780) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 890 := by omega
  have st7 : collatzStep (2592 * z + 890) = 1296 * z + 445 := by
    have he : Even (2592 * z + 890) := ⟨1296 * z + 445, by ring⟩
    calc collatzStep (2592 * z + 890) = (2592 * z + 890) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 445 := by omega
  have st8 : collatzStep (1296 * z + 445) = 3888 * z + 1336 := by
    have ho : ¬ Even (1296 * z + 445) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1296 * z + 445) = 3 * (1296 * z + 445) + 1 := by simp [collatzStep, ho]
      _ = 3888 * z + 1336 := by ring
  have st9 : collatzStep (3888 * z + 1336) = 1944 * z + 668 := by
    have he : Even (3888 * z + 1336) := ⟨1944 * z + 668, by ring⟩
    calc collatzStep (3888 * z + 1336) = (3888 * z + 1336) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 668 := by omega
  have st10 : collatzStep (1944 * z + 668) = 972 * z + 334 := by
    have he : Even (1944 * z + 668) := ⟨972 * z + 334, by ring⟩
    calc collatzStep (1944 * z + 668) = (1944 * z + 668) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 334 := by omega
  have st11 : collatzStep (972 * z + 334) = 486 * z + 167 := by
    have he : Even (972 * z + 334) := ⟨486 * z + 167, by ring⟩
    calc collatzStep (972 * z + 334) = (972 * z + 334) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 167 := by omega
  have hit : collatzStep^[11] (fam (256 * z + 87)) = 486 * z + 167 := by
    have f0 : fam (256 * z + 87) = 768 * z + 263 := by
      change 2 + 3 * (256 * z + 87) = 768 * z + 263
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11]
  exact descends_of_odd_hit (256 * z + 87) (486 * z + 167) 11 (by omega) (by omega) hit

lemma descent_mod256_93 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 93 ∧ collatzStep^[t'] (fam (256 * z + 93)) = fam j := by
  have st1 : collatzStep (768 * z + 281) = 2304 * z + 844 := by
    have ho : ¬ Even (768 * z + 281) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 281) = 3 * (768 * z + 281) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 844 := by ring
  have st2 : collatzStep (2304 * z + 844) = 1152 * z + 422 := by
    have he : Even (2304 * z + 844) := ⟨1152 * z + 422, by ring⟩
    calc collatzStep (2304 * z + 844) = (2304 * z + 844) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 422 := by omega
  have st3 : collatzStep (1152 * z + 422) = 576 * z + 211 := by
    have he : Even (1152 * z + 422) := ⟨576 * z + 211, by ring⟩
    calc collatzStep (1152 * z + 422) = (1152 * z + 422) / 2 := by simp [collatzStep, he]
      _ = 576 * z + 211 := by omega
  have st4 : collatzStep (576 * z + 211) = 1728 * z + 634 := by
    have ho : ¬ Even (576 * z + 211) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (576 * z + 211) = 3 * (576 * z + 211) + 1 := by simp [collatzStep, ho]
      _ = 1728 * z + 634 := by ring
  have st5 : collatzStep (1728 * z + 634) = 864 * z + 317 := by
    have he : Even (1728 * z + 634) := ⟨864 * z + 317, by ring⟩
    calc collatzStep (1728 * z + 634) = (1728 * z + 634) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 317 := by omega
  have st6 : collatzStep (864 * z + 317) = 2592 * z + 952 := by
    have ho : ¬ Even (864 * z + 317) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (864 * z + 317) = 3 * (864 * z + 317) + 1 := by simp [collatzStep, ho]
      _ = 2592 * z + 952 := by ring
  have st7 : collatzStep (2592 * z + 952) = 1296 * z + 476 := by
    have he : Even (2592 * z + 952) := ⟨1296 * z + 476, by ring⟩
    calc collatzStep (2592 * z + 952) = (2592 * z + 952) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 476 := by omega
  have st8 : collatzStep (1296 * z + 476) = 648 * z + 238 := by
    have he : Even (1296 * z + 476) := ⟨648 * z + 238, by ring⟩
    calc collatzStep (1296 * z + 476) = (1296 * z + 476) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 238 := by omega
  have st9 : collatzStep (648 * z + 238) = 324 * z + 119 := by
    have he : Even (648 * z + 238) := ⟨324 * z + 119, by ring⟩
    calc collatzStep (648 * z + 238) = (648 * z + 238) / 2 := by simp [collatzStep, he]
      _ = 324 * z + 119 := by omega
  have hit : collatzStep^[9] (fam (256 * z + 93)) = 324 * z + 119 := by
    have f0 : fam (256 * z + 93) = 768 * z + 281 := by
      change 2 + 3 * (256 * z + 93) = 768 * z + 281
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9]
  exact descends_of_odd_hit (256 * z + 93) (324 * z + 119) 9 (by omega) (by omega) hit

lemma descent_mod256_101 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 101 ∧ collatzStep^[t'] (fam (256 * z + 101)) = fam j := by
  have st1 : collatzStep (768 * z + 305) = 2304 * z + 916 := by
    have ho : ¬ Even (768 * z + 305) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 305) = 3 * (768 * z + 305) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 916 := by ring
  have st2 : collatzStep (2304 * z + 916) = 1152 * z + 458 := by
    have he : Even (2304 * z + 916) := ⟨1152 * z + 458, by ring⟩
    calc collatzStep (2304 * z + 916) = (2304 * z + 916) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 458 := by omega
  have st3 : collatzStep (1152 * z + 458) = 576 * z + 229 := by
    have he : Even (1152 * z + 458) := ⟨576 * z + 229, by ring⟩
    calc collatzStep (1152 * z + 458) = (1152 * z + 458) / 2 := by simp [collatzStep, he]
      _ = 576 * z + 229 := by omega
  have st4 : collatzStep (576 * z + 229) = 1728 * z + 688 := by
    have ho : ¬ Even (576 * z + 229) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (576 * z + 229) = 3 * (576 * z + 229) + 1 := by simp [collatzStep, ho]
      _ = 1728 * z + 688 := by ring
  have st5 : collatzStep (1728 * z + 688) = 864 * z + 344 := by
    have he : Even (1728 * z + 688) := ⟨864 * z + 344, by ring⟩
    calc collatzStep (1728 * z + 688) = (1728 * z + 688) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 344 := by omega
  have st6 : collatzStep (864 * z + 344) = 432 * z + 172 := by
    have he : Even (864 * z + 344) := ⟨432 * z + 172, by ring⟩
    calc collatzStep (864 * z + 344) = (864 * z + 344) / 2 := by simp [collatzStep, he]
      _ = 432 * z + 172 := by omega
  have st7 : collatzStep (432 * z + 172) = 216 * z + 86 := by
    have he : Even (432 * z + 172) := ⟨216 * z + 86, by ring⟩
    calc collatzStep (432 * z + 172) = (432 * z + 172) / 2 := by simp [collatzStep, he]
      _ = 216 * z + 86 := by omega
  have st8 : collatzStep (216 * z + 86) = 108 * z + 43 := by
    have he : Even (216 * z + 86) := ⟨108 * z + 43, by ring⟩
    calc collatzStep (216 * z + 86) = (216 * z + 86) / 2 := by simp [collatzStep, he]
      _ = 108 * z + 43 := by omega
  have hit : collatzStep^[8] (fam (256 * z + 101)) = 108 * z + 43 := by
    have f0 : fam (256 * z + 101) = 768 * z + 305 := by
      change 2 + 3 * (256 * z + 101) = 768 * z + 305
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8]
  exact descends_of_odd_hit (256 * z + 101) (108 * z + 43) 8 (by omega) (by omega) hit

lemma descent_mod256_109 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 109 ∧ collatzStep^[t'] (fam (256 * z + 109)) = fam j := by
  have st1 : collatzStep (768 * z + 329) = 2304 * z + 988 := by
    have ho : ¬ Even (768 * z + 329) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 329) = 3 * (768 * z + 329) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 988 := by ring
  have st2 : collatzStep (2304 * z + 988) = 1152 * z + 494 := by
    have he : Even (2304 * z + 988) := ⟨1152 * z + 494, by ring⟩
    calc collatzStep (2304 * z + 988) = (2304 * z + 988) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 494 := by omega
  have st3 : collatzStep (1152 * z + 494) = 576 * z + 247 := by
    have he : Even (1152 * z + 494) := ⟨576 * z + 247, by ring⟩
    calc collatzStep (1152 * z + 494) = (1152 * z + 494) / 2 := by simp [collatzStep, he]
      _ = 576 * z + 247 := by omega
  have st4 : collatzStep (576 * z + 247) = 1728 * z + 742 := by
    have ho : ¬ Even (576 * z + 247) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (576 * z + 247) = 3 * (576 * z + 247) + 1 := by simp [collatzStep, ho]
      _ = 1728 * z + 742 := by ring
  have st5 : collatzStep (1728 * z + 742) = 864 * z + 371 := by
    have he : Even (1728 * z + 742) := ⟨864 * z + 371, by ring⟩
    calc collatzStep (1728 * z + 742) = (1728 * z + 742) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 371 := by omega
  have st6 : collatzStep (864 * z + 371) = 2592 * z + 1114 := by
    have ho : ¬ Even (864 * z + 371) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (864 * z + 371) = 3 * (864 * z + 371) + 1 := by simp [collatzStep, ho]
      _ = 2592 * z + 1114 := by ring
  have st7 : collatzStep (2592 * z + 1114) = 1296 * z + 557 := by
    have he : Even (2592 * z + 1114) := ⟨1296 * z + 557, by ring⟩
    calc collatzStep (2592 * z + 1114) = (2592 * z + 1114) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 557 := by omega
  have st8 : collatzStep (1296 * z + 557) = 3888 * z + 1672 := by
    have ho : ¬ Even (1296 * z + 557) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1296 * z + 557) = 3 * (1296 * z + 557) + 1 := by simp [collatzStep, ho]
      _ = 3888 * z + 1672 := by ring
  have st9 : collatzStep (3888 * z + 1672) = 1944 * z + 836 := by
    have he : Even (3888 * z + 1672) := ⟨1944 * z + 836, by ring⟩
    calc collatzStep (3888 * z + 1672) = (3888 * z + 1672) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 836 := by omega
  have st10 : collatzStep (1944 * z + 836) = 972 * z + 418 := by
    have he : Even (1944 * z + 836) := ⟨972 * z + 418, by ring⟩
    calc collatzStep (1944 * z + 836) = (1944 * z + 836) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 418 := by omega
  have st11 : collatzStep (972 * z + 418) = 486 * z + 209 := by
    have he : Even (972 * z + 418) := ⟨486 * z + 209, by ring⟩
    calc collatzStep (972 * z + 418) = (972 * z + 418) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 209 := by omega
  have hit : collatzStep^[11] (fam (256 * z + 109)) = 486 * z + 209 := by
    have f0 : fam (256 * z + 109) = 768 * z + 329 := by
      change 2 + 3 * (256 * z + 109) = 768 * z + 329
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11]
  exact descends_of_odd_hit (256 * z + 109) (486 * z + 209) 11 (by omega) (by omega) hit

lemma descent_mod256_131 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 131 ∧ collatzStep^[t'] (fam (256 * z + 131)) = fam j := by
  have st1 : collatzStep (768 * z + 395) = 2304 * z + 1186 := by
    have ho : ¬ Even (768 * z + 395) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 395) = 3 * (768 * z + 395) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 1186 := by ring
  have st2 : collatzStep (2304 * z + 1186) = 1152 * z + 593 := by
    have he : Even (2304 * z + 1186) := ⟨1152 * z + 593, by ring⟩
    calc collatzStep (2304 * z + 1186) = (2304 * z + 1186) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 593 := by omega
  have st3 : collatzStep (1152 * z + 593) = 3456 * z + 1780 := by
    have ho : ¬ Even (1152 * z + 593) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 593) = 3 * (1152 * z + 593) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 1780 := by ring
  have st4 : collatzStep (3456 * z + 1780) = 1728 * z + 890 := by
    have he : Even (3456 * z + 1780) := ⟨1728 * z + 890, by ring⟩
    calc collatzStep (3456 * z + 1780) = (3456 * z + 1780) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 890 := by omega
  have st5 : collatzStep (1728 * z + 890) = 864 * z + 445 := by
    have he : Even (1728 * z + 890) := ⟨864 * z + 445, by ring⟩
    calc collatzStep (1728 * z + 890) = (1728 * z + 890) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 445 := by omega
  have st6 : collatzStep (864 * z + 445) = 2592 * z + 1336 := by
    have ho : ¬ Even (864 * z + 445) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (864 * z + 445) = 3 * (864 * z + 445) + 1 := by simp [collatzStep, ho]
      _ = 2592 * z + 1336 := by ring
  have st7 : collatzStep (2592 * z + 1336) = 1296 * z + 668 := by
    have he : Even (2592 * z + 1336) := ⟨1296 * z + 668, by ring⟩
    calc collatzStep (2592 * z + 1336) = (2592 * z + 1336) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 668 := by omega
  have st8 : collatzStep (1296 * z + 668) = 648 * z + 334 := by
    have he : Even (1296 * z + 668) := ⟨648 * z + 334, by ring⟩
    calc collatzStep (1296 * z + 668) = (1296 * z + 668) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 334 := by omega
  have st9 : collatzStep (648 * z + 334) = 324 * z + 167 := by
    have he : Even (648 * z + 334) := ⟨324 * z + 167, by ring⟩
    calc collatzStep (648 * z + 334) = (648 * z + 334) / 2 := by simp [collatzStep, he]
      _ = 324 * z + 167 := by omega
  have hit : collatzStep^[9] (fam (256 * z + 131)) = 324 * z + 167 := by
    have f0 : fam (256 * z + 131) = 768 * z + 395 := by
      change 2 + 3 * (256 * z + 131) = 768 * z + 395
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9]
  exact descends_of_odd_hit (256 * z + 131) (324 * z + 167) 9 (by omega) (by omega) hit

lemma descent_mod256_139 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 139 ∧ collatzStep^[t'] (fam (256 * z + 139)) = fam j := by
  have st1 : collatzStep (768 * z + 419) = 2304 * z + 1258 := by
    have ho : ¬ Even (768 * z + 419) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 419) = 3 * (768 * z + 419) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 1258 := by ring
  have st2 : collatzStep (2304 * z + 1258) = 1152 * z + 629 := by
    have he : Even (2304 * z + 1258) := ⟨1152 * z + 629, by ring⟩
    calc collatzStep (2304 * z + 1258) = (2304 * z + 1258) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 629 := by omega
  have st3 : collatzStep (1152 * z + 629) = 3456 * z + 1888 := by
    have ho : ¬ Even (1152 * z + 629) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 629) = 3 * (1152 * z + 629) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 1888 := by ring
  have st4 : collatzStep (3456 * z + 1888) = 1728 * z + 944 := by
    have he : Even (3456 * z + 1888) := ⟨1728 * z + 944, by ring⟩
    calc collatzStep (3456 * z + 1888) = (3456 * z + 1888) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 944 := by omega
  have st5 : collatzStep (1728 * z + 944) = 864 * z + 472 := by
    have he : Even (1728 * z + 944) := ⟨864 * z + 472, by ring⟩
    calc collatzStep (1728 * z + 944) = (1728 * z + 944) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 472 := by omega
  have st6 : collatzStep (864 * z + 472) = 432 * z + 236 := by
    have he : Even (864 * z + 472) := ⟨432 * z + 236, by ring⟩
    calc collatzStep (864 * z + 472) = (864 * z + 472) / 2 := by simp [collatzStep, he]
      _ = 432 * z + 236 := by omega
  have st7 : collatzStep (432 * z + 236) = 216 * z + 118 := by
    have he : Even (432 * z + 236) := ⟨216 * z + 118, by ring⟩
    calc collatzStep (432 * z + 236) = (432 * z + 236) / 2 := by simp [collatzStep, he]
      _ = 216 * z + 118 := by omega
  have st8 : collatzStep (216 * z + 118) = 108 * z + 59 := by
    have he : Even (216 * z + 118) := ⟨108 * z + 59, by ring⟩
    calc collatzStep (216 * z + 118) = (216 * z + 118) / 2 := by simp [collatzStep, he]
      _ = 108 * z + 59 := by omega
  have hit : collatzStep^[8] (fam (256 * z + 139)) = 108 * z + 59 := by
    have f0 : fam (256 * z + 139) = 768 * z + 419 := by
      change 2 + 3 * (256 * z + 139) = 768 * z + 419
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8]
  exact descends_of_odd_hit (256 * z + 139) (108 * z + 59) 8 (by omega) (by omega) hit

lemma descent_mod256_147 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 147 ∧ collatzStep^[t'] (fam (256 * z + 147)) = fam j := by
  have st1 : collatzStep (768 * z + 443) = 2304 * z + 1330 := by
    have ho : ¬ Even (768 * z + 443) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 443) = 3 * (768 * z + 443) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 1330 := by ring
  have st2 : collatzStep (2304 * z + 1330) = 1152 * z + 665 := by
    have he : Even (2304 * z + 1330) := ⟨1152 * z + 665, by ring⟩
    calc collatzStep (2304 * z + 1330) = (2304 * z + 1330) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 665 := by omega
  have st3 : collatzStep (1152 * z + 665) = 3456 * z + 1996 := by
    have ho : ¬ Even (1152 * z + 665) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 665) = 3 * (1152 * z + 665) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 1996 := by ring
  have st4 : collatzStep (3456 * z + 1996) = 1728 * z + 998 := by
    have he : Even (3456 * z + 1996) := ⟨1728 * z + 998, by ring⟩
    calc collatzStep (3456 * z + 1996) = (3456 * z + 1996) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 998 := by omega
  have st5 : collatzStep (1728 * z + 998) = 864 * z + 499 := by
    have he : Even (1728 * z + 998) := ⟨864 * z + 499, by ring⟩
    calc collatzStep (1728 * z + 998) = (1728 * z + 998) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 499 := by omega
  have st6 : collatzStep (864 * z + 499) = 2592 * z + 1498 := by
    have ho : ¬ Even (864 * z + 499) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (864 * z + 499) = 3 * (864 * z + 499) + 1 := by simp [collatzStep, ho]
      _ = 2592 * z + 1498 := by ring
  have st7 : collatzStep (2592 * z + 1498) = 1296 * z + 749 := by
    have he : Even (2592 * z + 1498) := ⟨1296 * z + 749, by ring⟩
    calc collatzStep (2592 * z + 1498) = (2592 * z + 1498) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 749 := by omega
  have st8 : collatzStep (1296 * z + 749) = 3888 * z + 2248 := by
    have ho : ¬ Even (1296 * z + 749) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1296 * z + 749) = 3 * (1296 * z + 749) + 1 := by simp [collatzStep, ho]
      _ = 3888 * z + 2248 := by ring
  have st9 : collatzStep (3888 * z + 2248) = 1944 * z + 1124 := by
    have he : Even (3888 * z + 2248) := ⟨1944 * z + 1124, by ring⟩
    calc collatzStep (3888 * z + 2248) = (3888 * z + 2248) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 1124 := by omega
  have st10 : collatzStep (1944 * z + 1124) = 972 * z + 562 := by
    have he : Even (1944 * z + 1124) := ⟨972 * z + 562, by ring⟩
    calc collatzStep (1944 * z + 1124) = (1944 * z + 1124) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 562 := by omega
  have st11 : collatzStep (972 * z + 562) = 486 * z + 281 := by
    have he : Even (972 * z + 562) := ⟨486 * z + 281, by ring⟩
    calc collatzStep (972 * z + 562) = (972 * z + 562) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 281 := by omega
  have hit : collatzStep^[11] (fam (256 * z + 147)) = 486 * z + 281 := by
    have f0 : fam (256 * z + 147) = 768 * z + 443 := by
      change 2 + 3 * (256 * z + 147) = 768 * z + 443
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11]
  exact descends_of_odd_hit (256 * z + 147) (486 * z + 281) 11 (by omega) (by omega) hit

lemma descent_mod256_165 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 165 ∧ collatzStep^[t'] (fam (256 * z + 165)) = fam j := by
  have st1 : collatzStep (768 * z + 497) = 2304 * z + 1492 := by
    have ho : ¬ Even (768 * z + 497) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 497) = 3 * (768 * z + 497) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 1492 := by ring
  have st2 : collatzStep (2304 * z + 1492) = 1152 * z + 746 := by
    have he : Even (2304 * z + 1492) := ⟨1152 * z + 746, by ring⟩
    calc collatzStep (2304 * z + 1492) = (2304 * z + 1492) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 746 := by omega
  have st3 : collatzStep (1152 * z + 746) = 576 * z + 373 := by
    have he : Even (1152 * z + 746) := ⟨576 * z + 373, by ring⟩
    calc collatzStep (1152 * z + 746) = (1152 * z + 746) / 2 := by simp [collatzStep, he]
      _ = 576 * z + 373 := by omega
  have st4 : collatzStep (576 * z + 373) = 1728 * z + 1120 := by
    have ho : ¬ Even (576 * z + 373) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (576 * z + 373) = 3 * (576 * z + 373) + 1 := by simp [collatzStep, ho]
      _ = 1728 * z + 1120 := by ring
  have st5 : collatzStep (1728 * z + 1120) = 864 * z + 560 := by
    have he : Even (1728 * z + 1120) := ⟨864 * z + 560, by ring⟩
    calc collatzStep (1728 * z + 1120) = (1728 * z + 1120) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 560 := by omega
  have st6 : collatzStep (864 * z + 560) = 432 * z + 280 := by
    have he : Even (864 * z + 560) := ⟨432 * z + 280, by ring⟩
    calc collatzStep (864 * z + 560) = (864 * z + 560) / 2 := by simp [collatzStep, he]
      _ = 432 * z + 280 := by omega
  have st7 : collatzStep (432 * z + 280) = 216 * z + 140 := by
    have he : Even (432 * z + 280) := ⟨216 * z + 140, by ring⟩
    calc collatzStep (432 * z + 280) = (432 * z + 280) / 2 := by simp [collatzStep, he]
      _ = 216 * z + 140 := by omega
  have st8 : collatzStep (216 * z + 140) = 108 * z + 70 := by
    have he : Even (216 * z + 140) := ⟨108 * z + 70, by ring⟩
    calc collatzStep (216 * z + 140) = (216 * z + 140) / 2 := by simp [collatzStep, he]
      _ = 108 * z + 70 := by omega
  have st9 : collatzStep (108 * z + 70) = 54 * z + 35 := by
    have he : Even (108 * z + 70) := ⟨54 * z + 35, by ring⟩
    calc collatzStep (108 * z + 70) = (108 * z + 70) / 2 := by simp [collatzStep, he]
      _ = 54 * z + 35 := by omega
  have hit : collatzStep^[9] (fam (256 * z + 165)) = 54 * z + 35 := by
    have f0 : fam (256 * z + 165) = 768 * z + 497 := by
      change 2 + 3 * (256 * z + 165) = 768 * z + 497
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9]
  exact descends_of_odd_hit (256 * z + 165) (54 * z + 35) 9 (by omega) (by omega) hit

lemma descent_mod256_167 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 167 ∧ collatzStep^[t'] (fam (256 * z + 167)) = fam j := by
  have st1 : collatzStep (768 * z + 503) = 2304 * z + 1510 := by
    have ho : ¬ Even (768 * z + 503) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 503) = 3 * (768 * z + 503) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 1510 := by ring
  have st2 : collatzStep (2304 * z + 1510) = 1152 * z + 755 := by
    have he : Even (2304 * z + 1510) := ⟨1152 * z + 755, by ring⟩
    calc collatzStep (2304 * z + 1510) = (2304 * z + 1510) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 755 := by omega
  have st3 : collatzStep (1152 * z + 755) = 3456 * z + 2266 := by
    have ho : ¬ Even (1152 * z + 755) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 755) = 3 * (1152 * z + 755) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 2266 := by ring
  have st4 : collatzStep (3456 * z + 2266) = 1728 * z + 1133 := by
    have he : Even (3456 * z + 2266) := ⟨1728 * z + 1133, by ring⟩
    calc collatzStep (3456 * z + 2266) = (3456 * z + 2266) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 1133 := by omega
  have st5 : collatzStep (1728 * z + 1133) = 5184 * z + 3400 := by
    have ho : ¬ Even (1728 * z + 1133) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1728 * z + 1133) = 3 * (1728 * z + 1133) + 1 := by simp [collatzStep, ho]
      _ = 5184 * z + 3400 := by ring
  have st6 : collatzStep (5184 * z + 3400) = 2592 * z + 1700 := by
    have he : Even (5184 * z + 3400) := ⟨2592 * z + 1700, by ring⟩
    calc collatzStep (5184 * z + 3400) = (5184 * z + 3400) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 1700 := by omega
  have st7 : collatzStep (2592 * z + 1700) = 1296 * z + 850 := by
    have he : Even (2592 * z + 1700) := ⟨1296 * z + 850, by ring⟩
    calc collatzStep (2592 * z + 1700) = (2592 * z + 1700) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 850 := by omega
  have st8 : collatzStep (1296 * z + 850) = 648 * z + 425 := by
    have he : Even (1296 * z + 850) := ⟨648 * z + 425, by ring⟩
    calc collatzStep (1296 * z + 850) = (1296 * z + 850) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 425 := by omega
  have st9 : collatzStep (648 * z + 425) = 1944 * z + 1276 := by
    have ho : ¬ Even (648 * z + 425) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (648 * z + 425) = 3 * (648 * z + 425) + 1 := by simp [collatzStep, ho]
      _ = 1944 * z + 1276 := by ring
  have st10 : collatzStep (1944 * z + 1276) = 972 * z + 638 := by
    have he : Even (1944 * z + 1276) := ⟨972 * z + 638, by ring⟩
    calc collatzStep (1944 * z + 1276) = (1944 * z + 1276) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 638 := by omega
  have st11 : collatzStep (972 * z + 638) = 486 * z + 319 := by
    have he : Even (972 * z + 638) := ⟨486 * z + 319, by ring⟩
    calc collatzStep (972 * z + 638) = (972 * z + 638) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 319 := by omega
  have hit : collatzStep^[11] (fam (256 * z + 167)) = 486 * z + 319 := by
    have f0 : fam (256 * z + 167) = 768 * z + 503 := by
      change 2 + 3 * (256 * z + 167) = 768 * z + 503
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11]
  exact descends_of_odd_hit (256 * z + 167) (486 * z + 319) 11 (by omega) (by omega) hit

lemma descent_mod256_189 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 189 ∧ collatzStep^[t'] (fam (256 * z + 189)) = fam j := by
  have st1 : collatzStep (768 * z + 569) = 2304 * z + 1708 := by
    have ho : ¬ Even (768 * z + 569) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 569) = 3 * (768 * z + 569) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 1708 := by ring
  have st2 : collatzStep (2304 * z + 1708) = 1152 * z + 854 := by
    have he : Even (2304 * z + 1708) := ⟨1152 * z + 854, by ring⟩
    calc collatzStep (2304 * z + 1708) = (2304 * z + 1708) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 854 := by omega
  have st3 : collatzStep (1152 * z + 854) = 576 * z + 427 := by
    have he : Even (1152 * z + 854) := ⟨576 * z + 427, by ring⟩
    calc collatzStep (1152 * z + 854) = (1152 * z + 854) / 2 := by simp [collatzStep, he]
      _ = 576 * z + 427 := by omega
  have st4 : collatzStep (576 * z + 427) = 1728 * z + 1282 := by
    have ho : ¬ Even (576 * z + 427) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (576 * z + 427) = 3 * (576 * z + 427) + 1 := by simp [collatzStep, ho]
      _ = 1728 * z + 1282 := by ring
  have st5 : collatzStep (1728 * z + 1282) = 864 * z + 641 := by
    have he : Even (1728 * z + 1282) := ⟨864 * z + 641, by ring⟩
    calc collatzStep (1728 * z + 1282) = (1728 * z + 1282) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 641 := by omega
  have st6 : collatzStep (864 * z + 641) = 2592 * z + 1924 := by
    have ho : ¬ Even (864 * z + 641) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (864 * z + 641) = 3 * (864 * z + 641) + 1 := by simp [collatzStep, ho]
      _ = 2592 * z + 1924 := by ring
  have st7 : collatzStep (2592 * z + 1924) = 1296 * z + 962 := by
    have he : Even (2592 * z + 1924) := ⟨1296 * z + 962, by ring⟩
    calc collatzStep (2592 * z + 1924) = (2592 * z + 1924) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 962 := by omega
  have st8 : collatzStep (1296 * z + 962) = 648 * z + 481 := by
    have he : Even (1296 * z + 962) := ⟨648 * z + 481, by ring⟩
    calc collatzStep (1296 * z + 962) = (1296 * z + 962) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 481 := by omega
  have st9 : collatzStep (648 * z + 481) = 1944 * z + 1444 := by
    have ho : ¬ Even (648 * z + 481) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (648 * z + 481) = 3 * (648 * z + 481) + 1 := by simp [collatzStep, ho]
      _ = 1944 * z + 1444 := by ring
  have st10 : collatzStep (1944 * z + 1444) = 972 * z + 722 := by
    have he : Even (1944 * z + 1444) := ⟨972 * z + 722, by ring⟩
    calc collatzStep (1944 * z + 1444) = (1944 * z + 1444) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 722 := by omega
  have st11 : collatzStep (972 * z + 722) = 486 * z + 361 := by
    have he : Even (972 * z + 722) := ⟨486 * z + 361, by ring⟩
    calc collatzStep (972 * z + 722) = (972 * z + 722) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 361 := by omega
  have hit : collatzStep^[11] (fam (256 * z + 189)) = 486 * z + 361 := by
    have f0 : fam (256 * z + 189) = 768 * z + 569 := by
      change 2 + 3 * (256 * z + 189) = 768 * z + 569
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11]
  exact descends_of_odd_hit (256 * z + 189) (486 * z + 361) 11 (by omega) (by omega) hit

lemma descent_mod256_199 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 199 ∧ collatzStep^[t'] (fam (256 * z + 199)) = fam j := by
  have st1 : collatzStep (768 * z + 599) = 2304 * z + 1798 := by
    have ho : ¬ Even (768 * z + 599) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 599) = 3 * (768 * z + 599) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 1798 := by ring
  have st2 : collatzStep (2304 * z + 1798) = 1152 * z + 899 := by
    have he : Even (2304 * z + 1798) := ⟨1152 * z + 899, by ring⟩
    calc collatzStep (2304 * z + 1798) = (2304 * z + 1798) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 899 := by omega
  have st3 : collatzStep (1152 * z + 899) = 3456 * z + 2698 := by
    have ho : ¬ Even (1152 * z + 899) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 899) = 3 * (1152 * z + 899) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 2698 := by ring
  have st4 : collatzStep (3456 * z + 2698) = 1728 * z + 1349 := by
    have he : Even (3456 * z + 2698) := ⟨1728 * z + 1349, by ring⟩
    calc collatzStep (3456 * z + 2698) = (3456 * z + 2698) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 1349 := by omega
  have st5 : collatzStep (1728 * z + 1349) = 5184 * z + 4048 := by
    have ho : ¬ Even (1728 * z + 1349) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1728 * z + 1349) = 3 * (1728 * z + 1349) + 1 := by simp [collatzStep, ho]
      _ = 5184 * z + 4048 := by ring
  have st6 : collatzStep (5184 * z + 4048) = 2592 * z + 2024 := by
    have he : Even (5184 * z + 4048) := ⟨2592 * z + 2024, by ring⟩
    calc collatzStep (5184 * z + 4048) = (5184 * z + 4048) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 2024 := by omega
  have st7 : collatzStep (2592 * z + 2024) = 1296 * z + 1012 := by
    have he : Even (2592 * z + 2024) := ⟨1296 * z + 1012, by ring⟩
    calc collatzStep (2592 * z + 2024) = (2592 * z + 2024) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 1012 := by omega
  have st8 : collatzStep (1296 * z + 1012) = 648 * z + 506 := by
    have he : Even (1296 * z + 1012) := ⟨648 * z + 506, by ring⟩
    calc collatzStep (1296 * z + 1012) = (1296 * z + 1012) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 506 := by omega
  have st9 : collatzStep (648 * z + 506) = 324 * z + 253 := by
    have he : Even (648 * z + 506) := ⟨324 * z + 253, by ring⟩
    calc collatzStep (648 * z + 506) = (648 * z + 506) / 2 := by simp [collatzStep, he]
      _ = 324 * z + 253 := by omega
  have hit : collatzStep^[9] (fam (256 * z + 199)) = 324 * z + 253 := by
    have f0 : fam (256 * z + 199) = 768 * z + 599 := by
      change 2 + 3 * (256 * z + 199) = 768 * z + 599
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9]
  exact descends_of_odd_hit (256 * z + 199) (324 * z + 253) 9 (by omega) (by omega) hit

lemma descent_mod256_203 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 203 ∧ collatzStep^[t'] (fam (256 * z + 203)) = fam j := by
  have st1 : collatzStep (768 * z + 611) = 2304 * z + 1834 := by
    have ho : ¬ Even (768 * z + 611) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 611) = 3 * (768 * z + 611) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 1834 := by ring
  have st2 : collatzStep (2304 * z + 1834) = 1152 * z + 917 := by
    have he : Even (2304 * z + 1834) := ⟨1152 * z + 917, by ring⟩
    calc collatzStep (2304 * z + 1834) = (2304 * z + 1834) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 917 := by omega
  have st3 : collatzStep (1152 * z + 917) = 3456 * z + 2752 := by
    have ho : ¬ Even (1152 * z + 917) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 917) = 3 * (1152 * z + 917) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 2752 := by ring
  have st4 : collatzStep (3456 * z + 2752) = 1728 * z + 1376 := by
    have he : Even (3456 * z + 2752) := ⟨1728 * z + 1376, by ring⟩
    calc collatzStep (3456 * z + 2752) = (3456 * z + 2752) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 1376 := by omega
  have st5 : collatzStep (1728 * z + 1376) = 864 * z + 688 := by
    have he : Even (1728 * z + 1376) := ⟨864 * z + 688, by ring⟩
    calc collatzStep (1728 * z + 1376) = (1728 * z + 1376) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 688 := by omega
  have st6 : collatzStep (864 * z + 688) = 432 * z + 344 := by
    have he : Even (864 * z + 688) := ⟨432 * z + 344, by ring⟩
    calc collatzStep (864 * z + 688) = (864 * z + 688) / 2 := by simp [collatzStep, he]
      _ = 432 * z + 344 := by omega
  have st7 : collatzStep (432 * z + 344) = 216 * z + 172 := by
    have he : Even (432 * z + 344) := ⟨216 * z + 172, by ring⟩
    calc collatzStep (432 * z + 344) = (432 * z + 344) / 2 := by simp [collatzStep, he]
      _ = 216 * z + 172 := by omega
  have st8 : collatzStep (216 * z + 172) = 108 * z + 86 := by
    have he : Even (216 * z + 172) := ⟨108 * z + 86, by ring⟩
    calc collatzStep (216 * z + 172) = (216 * z + 172) / 2 := by simp [collatzStep, he]
      _ = 108 * z + 86 := by omega
  have st9 : collatzStep (108 * z + 86) = 54 * z + 43 := by
    have he : Even (108 * z + 86) := ⟨54 * z + 43, by ring⟩
    calc collatzStep (108 * z + 86) = (108 * z + 86) / 2 := by simp [collatzStep, he]
      _ = 54 * z + 43 := by omega
  have hit : collatzStep^[9] (fam (256 * z + 203)) = 54 * z + 43 := by
    have f0 : fam (256 * z + 203) = 768 * z + 611 := by
      change 2 + 3 * (256 * z + 203) = 768 * z + 611
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9]
  exact descends_of_odd_hit (256 * z + 203) (54 * z + 43) 9 (by omega) (by omega) hit

lemma descent_mod256_221 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 221 ∧ collatzStep^[t'] (fam (256 * z + 221)) = fam j := by
  have st1 : collatzStep (768 * z + 665) = 2304 * z + 1996 := by
    have ho : ¬ Even (768 * z + 665) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 665) = 3 * (768 * z + 665) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 1996 := by ring
  have st2 : collatzStep (2304 * z + 1996) = 1152 * z + 998 := by
    have he : Even (2304 * z + 1996) := ⟨1152 * z + 998, by ring⟩
    calc collatzStep (2304 * z + 1996) = (2304 * z + 1996) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 998 := by omega
  have st3 : collatzStep (1152 * z + 998) = 576 * z + 499 := by
    have he : Even (1152 * z + 998) := ⟨576 * z + 499, by ring⟩
    calc collatzStep (1152 * z + 998) = (1152 * z + 998) / 2 := by simp [collatzStep, he]
      _ = 576 * z + 499 := by omega
  have st4 : collatzStep (576 * z + 499) = 1728 * z + 1498 := by
    have ho : ¬ Even (576 * z + 499) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (576 * z + 499) = 3 * (576 * z + 499) + 1 := by simp [collatzStep, ho]
      _ = 1728 * z + 1498 := by ring
  have st5 : collatzStep (1728 * z + 1498) = 864 * z + 749 := by
    have he : Even (1728 * z + 1498) := ⟨864 * z + 749, by ring⟩
    calc collatzStep (1728 * z + 1498) = (1728 * z + 1498) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 749 := by omega
  have st6 : collatzStep (864 * z + 749) = 2592 * z + 2248 := by
    have ho : ¬ Even (864 * z + 749) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (864 * z + 749) = 3 * (864 * z + 749) + 1 := by simp [collatzStep, ho]
      _ = 2592 * z + 2248 := by ring
  have st7 : collatzStep (2592 * z + 2248) = 1296 * z + 1124 := by
    have he : Even (2592 * z + 2248) := ⟨1296 * z + 1124, by ring⟩
    calc collatzStep (2592 * z + 2248) = (2592 * z + 2248) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 1124 := by omega
  have st8 : collatzStep (1296 * z + 1124) = 648 * z + 562 := by
    have he : Even (1296 * z + 1124) := ⟨648 * z + 562, by ring⟩
    calc collatzStep (1296 * z + 1124) = (1296 * z + 1124) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 562 := by omega
  have st9 : collatzStep (648 * z + 562) = 324 * z + 281 := by
    have he : Even (648 * z + 562) := ⟨324 * z + 281, by ring⟩
    calc collatzStep (648 * z + 562) = (648 * z + 562) / 2 := by simp [collatzStep, he]
      _ = 324 * z + 281 := by omega
  have hit : collatzStep^[9] (fam (256 * z + 221)) = 324 * z + 281 := by
    have f0 : fam (256 * z + 221) = 768 * z + 665 := by
      change 2 + 3 * (256 * z + 221) = 768 * z + 665
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9]
  exact descends_of_odd_hit (256 * z + 221) (324 * z + 281) 9 (by omega) (by omega) hit

lemma descent_mod256_227 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 227 ∧ collatzStep^[t'] (fam (256 * z + 227)) = fam j := by
  have st1 : collatzStep (768 * z + 683) = 2304 * z + 2050 := by
    have ho : ¬ Even (768 * z + 683) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 683) = 3 * (768 * z + 683) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 2050 := by ring
  have st2 : collatzStep (2304 * z + 2050) = 1152 * z + 1025 := by
    have he : Even (2304 * z + 2050) := ⟨1152 * z + 1025, by ring⟩
    calc collatzStep (2304 * z + 2050) = (2304 * z + 2050) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 1025 := by omega
  have st3 : collatzStep (1152 * z + 1025) = 3456 * z + 3076 := by
    have ho : ¬ Even (1152 * z + 1025) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 1025) = 3 * (1152 * z + 1025) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 3076 := by ring
  have st4 : collatzStep (3456 * z + 3076) = 1728 * z + 1538 := by
    have he : Even (3456 * z + 3076) := ⟨1728 * z + 1538, by ring⟩
    calc collatzStep (3456 * z + 3076) = (3456 * z + 3076) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 1538 := by omega
  have st5 : collatzStep (1728 * z + 1538) = 864 * z + 769 := by
    have he : Even (1728 * z + 1538) := ⟨864 * z + 769, by ring⟩
    calc collatzStep (1728 * z + 1538) = (1728 * z + 1538) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 769 := by omega
  have st6 : collatzStep (864 * z + 769) = 2592 * z + 2308 := by
    have ho : ¬ Even (864 * z + 769) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (864 * z + 769) = 3 * (864 * z + 769) + 1 := by simp [collatzStep, ho]
      _ = 2592 * z + 2308 := by ring
  have st7 : collatzStep (2592 * z + 2308) = 1296 * z + 1154 := by
    have he : Even (2592 * z + 2308) := ⟨1296 * z + 1154, by ring⟩
    calc collatzStep (2592 * z + 2308) = (2592 * z + 2308) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 1154 := by omega
  have st8 : collatzStep (1296 * z + 1154) = 648 * z + 577 := by
    have he : Even (1296 * z + 1154) := ⟨648 * z + 577, by ring⟩
    calc collatzStep (1296 * z + 1154) = (1296 * z + 1154) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 577 := by omega
  have st9 : collatzStep (648 * z + 577) = 1944 * z + 1732 := by
    have ho : ¬ Even (648 * z + 577) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (648 * z + 577) = 3 * (648 * z + 577) + 1 := by simp [collatzStep, ho]
      _ = 1944 * z + 1732 := by ring
  have st10 : collatzStep (1944 * z + 1732) = 972 * z + 866 := by
    have he : Even (1944 * z + 1732) := ⟨972 * z + 866, by ring⟩
    calc collatzStep (1944 * z + 1732) = (1944 * z + 1732) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 866 := by omega
  have st11 : collatzStep (972 * z + 866) = 486 * z + 433 := by
    have he : Even (972 * z + 866) := ⟨486 * z + 433, by ring⟩
    calc collatzStep (972 * z + 866) = (972 * z + 866) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 433 := by omega
  have hit : collatzStep^[11] (fam (256 * z + 227)) = 486 * z + 433 := by
    have f0 : fam (256 * z + 227) = 768 * z + 683 := by
      change 2 + 3 * (256 * z + 227) = 768 * z + 683
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11]
  exact descends_of_odd_hit (256 * z + 227) (486 * z + 433) 11 (by omega) (by omega) hit

lemma descent_mod256_229 (z : ℕ) :
    ∃ j t' : ℕ, j < 256 * z + 229 ∧ collatzStep^[t'] (fam (256 * z + 229)) = fam j := by
  have st1 : collatzStep (768 * z + 689) = 2304 * z + 2068 := by
    have ho : ¬ Even (768 * z + 689) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (768 * z + 689) = 3 * (768 * z + 689) + 1 := by simp [collatzStep, ho]
      _ = 2304 * z + 2068 := by ring
  have st2 : collatzStep (2304 * z + 2068) = 1152 * z + 1034 := by
    have he : Even (2304 * z + 2068) := ⟨1152 * z + 1034, by ring⟩
    calc collatzStep (2304 * z + 2068) = (2304 * z + 2068) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 1034 := by omega
  have st3 : collatzStep (1152 * z + 1034) = 576 * z + 517 := by
    have he : Even (1152 * z + 1034) := ⟨576 * z + 517, by ring⟩
    calc collatzStep (1152 * z + 1034) = (1152 * z + 1034) / 2 := by simp [collatzStep, he]
      _ = 576 * z + 517 := by omega
  have st4 : collatzStep (576 * z + 517) = 1728 * z + 1552 := by
    have ho : ¬ Even (576 * z + 517) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (576 * z + 517) = 3 * (576 * z + 517) + 1 := by simp [collatzStep, ho]
      _ = 1728 * z + 1552 := by ring
  have st5 : collatzStep (1728 * z + 1552) = 864 * z + 776 := by
    have he : Even (1728 * z + 1552) := ⟨864 * z + 776, by ring⟩
    calc collatzStep (1728 * z + 1552) = (1728 * z + 1552) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 776 := by omega
  have st6 : collatzStep (864 * z + 776) = 432 * z + 388 := by
    have he : Even (864 * z + 776) := ⟨432 * z + 388, by ring⟩
    calc collatzStep (864 * z + 776) = (864 * z + 776) / 2 := by simp [collatzStep, he]
      _ = 432 * z + 388 := by omega
  have st7 : collatzStep (432 * z + 388) = 216 * z + 194 := by
    have he : Even (432 * z + 388) := ⟨216 * z + 194, by ring⟩
    calc collatzStep (432 * z + 388) = (432 * z + 388) / 2 := by simp [collatzStep, he]
      _ = 216 * z + 194 := by omega
  have st8 : collatzStep (216 * z + 194) = 108 * z + 97 := by
    have he : Even (216 * z + 194) := ⟨108 * z + 97, by ring⟩
    calc collatzStep (216 * z + 194) = (216 * z + 194) / 2 := by simp [collatzStep, he]
      _ = 108 * z + 97 := by omega
  have hit : collatzStep^[8] (fam (256 * z + 229)) = 108 * z + 97 := by
    have f0 : fam (256 * z + 229) = 768 * z + 689 := by
      change 2 + 3 * (256 * z + 229) = 768 * z + 689
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8]
  exact descends_of_odd_hit (256 * z + 229) (108 * z + 97) 8 (by omega) (by omega) hit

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
                · by_cases mod645 : k % 64 = 5
                  · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 64 * z + 5 := ⟨(k - 5) / 64, by omega⟩
                    obtain ⟨j, t', hjk, meet⟩ := descent_mod64_5 z
                    exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                  · by_cases m256_29 : k % 256 = 29
                    · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 29 := ⟨(k - 29) / 256, by omega⟩
                      obtain ⟨j, t', hjk, meet⟩ := descent_mod256_29 z
                      exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                    · by_cases m256_93 : k % 256 = 93
                      · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 93 := ⟨(k - 93) / 256, by omega⟩
                        obtain ⟨j, t', hjk, meet⟩ := descent_mod256_93 z
                        exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                      · by_cases m256_101 : k % 256 = 101
                        · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 101 := ⟨(k - 101) / 256, by omega⟩
                          obtain ⟨j, t', hjk, meet⟩ := descent_mod256_101 z
                          exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                        · by_cases m256_109 : k % 256 = 109
                          · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 109 := ⟨(k - 109) / 256, by omega⟩
                            obtain ⟨j, t', hjk, meet⟩ := descent_mod256_109 z
                            exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                          · by_cases m256_165 : k % 256 = 165
                            · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 165 := ⟨(k - 165) / 256, by omega⟩
                              obtain ⟨j, t', hjk, meet⟩ := descent_mod256_165 z
                              exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                            · by_cases m256_189 : k % 256 = 189
                              · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 189 := ⟨(k - 189) / 256, by omega⟩
                                obtain ⟨j, t', hjk, meet⟩ := descent_mod256_189 z
                                exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                              · by_cases m256_221 : k % 256 = 221
                                · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 221 := ⟨(k - 221) / 256, by omega⟩
                                  obtain ⟨j, t', hjk, meet⟩ := descent_mod256_221 z
                                  exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                · by_cases m256_229 : k % 256 = 229
                                  · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 229 := ⟨(k - 229) / 256, by omega⟩
                                    obtain ⟨j, t', hjk, meet⟩ := descent_mod256_229 z
                                    exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                  · obtain ⟨u, t, hu, hub, hit⟩ := descent5 k (Nat.pos_of_ne_zero hk) mod85 mod3221 mod645 m256_29 m256_93 m256_101 m256_109 m256_165 m256_189 m256_221 m256_229
                                    obtain ⟨j, t', hjk, meet⟩ := descends_of_odd_hit k u t hu hub hit
                                    exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
              · have mod3 : k % 4 = 3 := by omega
                by_cases mod3227 : k % 32 = 27
                · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 32 * z + 27 := ⟨(k - 27) / 32, by omega⟩
                  obtain ⟨j, t', hjk, meet⟩ := descent_mod32_27 z
                  exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                · by_cases mod6443 : k % 64 = 43
                  · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 64 * z + 43 := ⟨(k - 43) / 64, by omega⟩
                    obtain ⟨j, t', hjk, meet⟩ := descent_mod64_43 z
                    exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                  · by_cases m256_3 : k % 256 = 3
                    · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 3 := ⟨(k - 3) / 256, by omega⟩
                      obtain ⟨j, t', hjk, meet⟩ := descent_mod256_3 z
                      exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                    · by_cases m256_7 : k % 256 = 7
                      · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 7 := ⟨(k - 7) / 256, by omega⟩
                        obtain ⟨j, t', hjk, meet⟩ := descent_mod256_7 z
                        exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                      · by_cases m256_11 : k % 256 = 11
                        · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 11 := ⟨(k - 11) / 256, by omega⟩
                          obtain ⟨j, t', hjk, meet⟩ := descent_mod256_11 z
                          exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                        · by_cases m256_47 : k % 256 = 47
                          · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 47 := ⟨(k - 47) / 256, by omega⟩
                            obtain ⟨j, t', hjk, meet⟩ := descent_mod256_47 z
                            exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                          · by_cases m256_67 : k % 256 = 67
                            · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 67 := ⟨(k - 67) / 256, by omega⟩
                              obtain ⟨j, t', hjk, meet⟩ := descent_mod256_67 z
                              exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                            · by_cases m256_71 : k % 256 = 71
                              · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 71 := ⟨(k - 71) / 256, by omega⟩
                                obtain ⟨j, t', hjk, meet⟩ := descent_mod256_71 z
                                exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                              · by_cases m256_87 : k % 256 = 87
                                · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 87 := ⟨(k - 87) / 256, by omega⟩
                                  obtain ⟨j, t', hjk, meet⟩ := descent_mod256_87 z
                                  exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                · by_cases m256_131 : k % 256 = 131
                                  · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 131 := ⟨(k - 131) / 256, by omega⟩
                                    obtain ⟨j, t', hjk, meet⟩ := descent_mod256_131 z
                                    exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                  · by_cases m256_139 : k % 256 = 139
                                    · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 139 := ⟨(k - 139) / 256, by omega⟩
                                      obtain ⟨j, t', hjk, meet⟩ := descent_mod256_139 z
                                      exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                    · by_cases m256_147 : k % 256 = 147
                                      · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 147 := ⟨(k - 147) / 256, by omega⟩
                                        obtain ⟨j, t', hjk, meet⟩ := descent_mod256_147 z
                                        exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                      · by_cases m256_167 : k % 256 = 167
                                        · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 167 := ⟨(k - 167) / 256, by omega⟩
                                          obtain ⟨j, t', hjk, meet⟩ := descent_mod256_167 z
                                          exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                        · by_cases m256_199 : k % 256 = 199
                                          · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 199 := ⟨(k - 199) / 256, by omega⟩
                                            obtain ⟨j, t', hjk, meet⟩ := descent_mod256_199 z
                                            exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                          · by_cases m256_203 : k % 256 = 203
                                            · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 203 := ⟨(k - 203) / 256, by omega⟩
                                              obtain ⟨j, t', hjk, meet⟩ := descent_mod256_203 z
                                              exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                            · by_cases m256_227 : k % 256 = 227
                                              · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 256 * z + 227 := ⟨(k - 227) / 256, by omega⟩
                                                obtain ⟨j, t', hjk, meet⟩ := descent_mod256_227 z
                                                exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                              · obtain ⟨u, t, hu, hub, hit⟩ := descent3 k (Nat.pos_of_ne_zero hk) mod3 mod3227 mod6443 m256_3 m256_7 m256_11 m256_47 m256_67 m256_71 m256_87 m256_131 m256_139 m256_147 m256_167 m256_199 m256_203 m256_227
                                                obtain ⟨j, t', hjk, meet⟩ := descends_of_odd_hit k u t hu hub hit
                                                exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
  obtain ⟨k, t, hit⟩ := hits_family n hn
  exact good_of_meet (family_good k) ⟨t, 0, by simpa using hit⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R14
