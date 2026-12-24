import FormalConjectures.Wikipedia.CollatzConjecture
import Mathlib

-- Reduction CollatzConjecture.collatz_conjecture.R16 of Collatz conjecture
-- Credit: @devin

/-!
# Collatz through the accelerated family `3*k+2` with constructive congruence peels

Every odd input `u = 2*v+1` maps in exactly two raw Collatz steps to `3*v+2`, so every
positive orbit hits the arithmetic progression `fam k = 2+3*k` (the seed `fam 0 = 2` lies
in the trivial cycle).  If the orbit of `fam k` ever contains an odd term `u < 2*k+1` then
writing `u = 2*v+1` gives `v < k` and two further steps land exactly on `fam v`.

This file proves constructive descent for even indices, the class `1 mod 8`, and an explicit
list of residue classes up to modulus 512 whose forced parity patterns contract below the
threshold within finitely many exact affine steps.  The remaining difficulty is isolated in
`H1` and `H2`: odd-index descent for the unpeeled classes `5 mod 8` and `3 mod 4`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R16

open CollatzConjecture

private abbrev Good (n : ℕ) : Prop := ∃ t : ℕ, collatzStep^[t] n = 1

private def fam (k : ℕ) : ℕ := 2 + 3 * k

/-- Odd-term index descent for positive indices congruent to `5 mod 8` outside all constructively peeled classes. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k % 8 = 5 → k % 32 ≠ 21 → k % 64 ≠ 5 → k % 256 ≠ 29 → k % 256 ≠ 93 → k % 256 ≠ 101 → k % 256 ≠ 109 → k % 256 ≠ 165 → k % 256 ≠ 189 → k % 256 ≠ 221 → k % 256 ≠ 229 → k % 512 ≠ 61 → k % 512 ≠ 293 → k % 512 ≠ 413 → k % 512 ≠ 493 → k % 1024 ≠ 157 → k % 1024 ≠ 237 → k % 1024 ≠ 317 → k % 1024 ≠ 549 → k % 1024 ≠ 685 → k % 1024 ≠ 765 → k % 1024 ≠ 973 → ∃ u t : ℕ, u % 2 = 1 ∧ u < 2 * k + 1 ∧
    collatzStep^[t] (fam k) = u

/-- Odd-term index descent for positive indices congruent to `3 mod 4` outside all constructively peeled classes. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → k % 4 = 3 → k % 32 ≠ 27 → k % 64 ≠ 43 → k % 256 ≠ 3 → k % 256 ≠ 7 → k % 256 ≠ 11 → k % 256 ≠ 47 → k % 256 ≠ 67 → k % 256 ≠ 71 → k % 256 ≠ 87 → k % 256 ≠ 131 → k % 256 ≠ 139 → k % 256 ≠ 147 → k % 256 ≠ 167 → k % 256 ≠ 199 → k % 256 ≠ 203 → k % 256 ≠ 227 → k % 512 ≠ 19 → k % 512 ≠ 99 → k % 512 ≠ 135 → k % 512 ≠ 175 → k % 512 ≠ 215 → k % 512 ≠ 295 → k % 512 ≠ 331 → k % 512 ≠ 451 → k % 1024 ≠ 39 → k % 1024 ≠ 143 → k % 1024 ≠ 195 → k % 1024 ≠ 275 → k % 1024 ≠ 355 → k % 1024 ≠ 407 → k % 1024 ≠ 431 → k % 1024 ≠ 487 → k % 1024 ≠ 587 → k % 1024 ≠ 695 → k % 1024 ≠ 723 → k % 1024 ≠ 799 → k % 1024 ≠ 803 → k % 1024 ≠ 879 → k % 1024 ≠ 903 → k % 1024 ≠ 983 → k % 1024 ≠ 1011 → ∃ u t : ℕ, u % 2 = 1 ∧ u < 2 * k + 1 ∧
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

lemma descent_mod512_19 (z : ℕ) :
    ∃ j t' : ℕ, j < 512 * z + 19 ∧ collatzStep^[t'] (fam (512 * z + 19)) = fam j := by
  have st1 : collatzStep (1536 * z + 59) = 4608 * z + 178 := by
    have ho : ¬ Even (1536 * z + 59) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1536 * z + 59) = 3 * (1536 * z + 59) + 1 := by simp [collatzStep, ho]
      _ = 4608 * z + 178 := by ring
  have st2 : collatzStep (4608 * z + 178) = 2304 * z + 89 := by
    have he : Even (4608 * z + 178) := ⟨2304 * z + 89, by ring⟩
    calc collatzStep (4608 * z + 178) = (4608 * z + 178) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 89 := by omega
  have st3 : collatzStep (2304 * z + 89) = 6912 * z + 268 := by
    have ho : ¬ Even (2304 * z + 89) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2304 * z + 89) = 3 * (2304 * z + 89) + 1 := by simp [collatzStep, ho]
      _ = 6912 * z + 268 := by ring
  have st4 : collatzStep (6912 * z + 268) = 3456 * z + 134 := by
    have he : Even (6912 * z + 268) := ⟨3456 * z + 134, by ring⟩
    calc collatzStep (6912 * z + 268) = (6912 * z + 268) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 134 := by omega
  have st5 : collatzStep (3456 * z + 134) = 1728 * z + 67 := by
    have he : Even (3456 * z + 134) := ⟨1728 * z + 67, by ring⟩
    calc collatzStep (3456 * z + 134) = (3456 * z + 134) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 67 := by omega
  have st6 : collatzStep (1728 * z + 67) = 5184 * z + 202 := by
    have ho : ¬ Even (1728 * z + 67) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1728 * z + 67) = 3 * (1728 * z + 67) + 1 := by simp [collatzStep, ho]
      _ = 5184 * z + 202 := by ring
  have st7 : collatzStep (5184 * z + 202) = 2592 * z + 101 := by
    have he : Even (5184 * z + 202) := ⟨2592 * z + 101, by ring⟩
    calc collatzStep (5184 * z + 202) = (5184 * z + 202) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 101 := by omega
  have st8 : collatzStep (2592 * z + 101) = 7776 * z + 304 := by
    have ho : ¬ Even (2592 * z + 101) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2592 * z + 101) = 3 * (2592 * z + 101) + 1 := by simp [collatzStep, ho]
      _ = 7776 * z + 304 := by ring
  have st9 : collatzStep (7776 * z + 304) = 3888 * z + 152 := by
    have he : Even (7776 * z + 304) := ⟨3888 * z + 152, by ring⟩
    calc collatzStep (7776 * z + 304) = (7776 * z + 304) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 152 := by omega
  have st10 : collatzStep (3888 * z + 152) = 1944 * z + 76 := by
    have he : Even (3888 * z + 152) := ⟨1944 * z + 76, by ring⟩
    calc collatzStep (3888 * z + 152) = (3888 * z + 152) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 76 := by omega
  have st11 : collatzStep (1944 * z + 76) = 972 * z + 38 := by
    have he : Even (1944 * z + 76) := ⟨972 * z + 38, by ring⟩
    calc collatzStep (1944 * z + 76) = (1944 * z + 76) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 38 := by omega
  have st12 : collatzStep (972 * z + 38) = 486 * z + 19 := by
    have he : Even (972 * z + 38) := ⟨486 * z + 19, by ring⟩
    calc collatzStep (972 * z + 38) = (972 * z + 38) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 19 := by omega
  have hit : collatzStep^[12] (fam (512 * z + 19)) = 486 * z + 19 := by
    have f0 : fam (512 * z + 19) = 1536 * z + 59 := by
      change 2 + 3 * (512 * z + 19) = 1536 * z + 59
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12]
  exact descends_of_odd_hit (512 * z + 19) (486 * z + 19) 12 (by omega) (by omega) hit

lemma descent_mod512_61 (z : ℕ) :
    ∃ j t' : ℕ, j < 512 * z + 61 ∧ collatzStep^[t'] (fam (512 * z + 61)) = fam j := by
  have st1 : collatzStep (1536 * z + 185) = 4608 * z + 556 := by
    have ho : ¬ Even (1536 * z + 185) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1536 * z + 185) = 3 * (1536 * z + 185) + 1 := by simp [collatzStep, ho]
      _ = 4608 * z + 556 := by ring
  have st2 : collatzStep (4608 * z + 556) = 2304 * z + 278 := by
    have he : Even (4608 * z + 556) := ⟨2304 * z + 278, by ring⟩
    calc collatzStep (4608 * z + 556) = (4608 * z + 556) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 278 := by omega
  have st3 : collatzStep (2304 * z + 278) = 1152 * z + 139 := by
    have he : Even (2304 * z + 278) := ⟨1152 * z + 139, by ring⟩
    calc collatzStep (2304 * z + 278) = (2304 * z + 278) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 139 := by omega
  have st4 : collatzStep (1152 * z + 139) = 3456 * z + 418 := by
    have ho : ¬ Even (1152 * z + 139) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 139) = 3 * (1152 * z + 139) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 418 := by ring
  have st5 : collatzStep (3456 * z + 418) = 1728 * z + 209 := by
    have he : Even (3456 * z + 418) := ⟨1728 * z + 209, by ring⟩
    calc collatzStep (3456 * z + 418) = (3456 * z + 418) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 209 := by omega
  have st6 : collatzStep (1728 * z + 209) = 5184 * z + 628 := by
    have ho : ¬ Even (1728 * z + 209) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1728 * z + 209) = 3 * (1728 * z + 209) + 1 := by simp [collatzStep, ho]
      _ = 5184 * z + 628 := by ring
  have st7 : collatzStep (5184 * z + 628) = 2592 * z + 314 := by
    have he : Even (5184 * z + 628) := ⟨2592 * z + 314, by ring⟩
    calc collatzStep (5184 * z + 628) = (5184 * z + 628) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 314 := by omega
  have st8 : collatzStep (2592 * z + 314) = 1296 * z + 157 := by
    have he : Even (2592 * z + 314) := ⟨1296 * z + 157, by ring⟩
    calc collatzStep (2592 * z + 314) = (2592 * z + 314) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 157 := by omega
  have st9 : collatzStep (1296 * z + 157) = 3888 * z + 472 := by
    have ho : ¬ Even (1296 * z + 157) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1296 * z + 157) = 3 * (1296 * z + 157) + 1 := by simp [collatzStep, ho]
      _ = 3888 * z + 472 := by ring
  have st10 : collatzStep (3888 * z + 472) = 1944 * z + 236 := by
    have he : Even (3888 * z + 472) := ⟨1944 * z + 236, by ring⟩
    calc collatzStep (3888 * z + 472) = (3888 * z + 472) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 236 := by omega
  have st11 : collatzStep (1944 * z + 236) = 972 * z + 118 := by
    have he : Even (1944 * z + 236) := ⟨972 * z + 118, by ring⟩
    calc collatzStep (1944 * z + 236) = (1944 * z + 236) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 118 := by omega
  have st12 : collatzStep (972 * z + 118) = 486 * z + 59 := by
    have he : Even (972 * z + 118) := ⟨486 * z + 59, by ring⟩
    calc collatzStep (972 * z + 118) = (972 * z + 118) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 59 := by omega
  have hit : collatzStep^[12] (fam (512 * z + 61)) = 486 * z + 59 := by
    have f0 : fam (512 * z + 61) = 1536 * z + 185 := by
      change 2 + 3 * (512 * z + 61) = 1536 * z + 185
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12]
  exact descends_of_odd_hit (512 * z + 61) (486 * z + 59) 12 (by omega) (by omega) hit

lemma descent_mod512_99 (z : ℕ) :
    ∃ j t' : ℕ, j < 512 * z + 99 ∧ collatzStep^[t'] (fam (512 * z + 99)) = fam j := by
  have st1 : collatzStep (1536 * z + 299) = 4608 * z + 898 := by
    have ho : ¬ Even (1536 * z + 299) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1536 * z + 299) = 3 * (1536 * z + 299) + 1 := by simp [collatzStep, ho]
      _ = 4608 * z + 898 := by ring
  have st2 : collatzStep (4608 * z + 898) = 2304 * z + 449 := by
    have he : Even (4608 * z + 898) := ⟨2304 * z + 449, by ring⟩
    calc collatzStep (4608 * z + 898) = (4608 * z + 898) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 449 := by omega
  have st3 : collatzStep (2304 * z + 449) = 6912 * z + 1348 := by
    have ho : ¬ Even (2304 * z + 449) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2304 * z + 449) = 3 * (2304 * z + 449) + 1 := by simp [collatzStep, ho]
      _ = 6912 * z + 1348 := by ring
  have st4 : collatzStep (6912 * z + 1348) = 3456 * z + 674 := by
    have he : Even (6912 * z + 1348) := ⟨3456 * z + 674, by ring⟩
    calc collatzStep (6912 * z + 1348) = (6912 * z + 1348) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 674 := by omega
  have st5 : collatzStep (3456 * z + 674) = 1728 * z + 337 := by
    have he : Even (3456 * z + 674) := ⟨1728 * z + 337, by ring⟩
    calc collatzStep (3456 * z + 674) = (3456 * z + 674) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 337 := by omega
  have st6 : collatzStep (1728 * z + 337) = 5184 * z + 1012 := by
    have ho : ¬ Even (1728 * z + 337) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1728 * z + 337) = 3 * (1728 * z + 337) + 1 := by simp [collatzStep, ho]
      _ = 5184 * z + 1012 := by ring
  have st7 : collatzStep (5184 * z + 1012) = 2592 * z + 506 := by
    have he : Even (5184 * z + 1012) := ⟨2592 * z + 506, by ring⟩
    calc collatzStep (5184 * z + 1012) = (5184 * z + 1012) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 506 := by omega
  have st8 : collatzStep (2592 * z + 506) = 1296 * z + 253 := by
    have he : Even (2592 * z + 506) := ⟨1296 * z + 253, by ring⟩
    calc collatzStep (2592 * z + 506) = (2592 * z + 506) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 253 := by omega
  have st9 : collatzStep (1296 * z + 253) = 3888 * z + 760 := by
    have ho : ¬ Even (1296 * z + 253) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1296 * z + 253) = 3 * (1296 * z + 253) + 1 := by simp [collatzStep, ho]
      _ = 3888 * z + 760 := by ring
  have st10 : collatzStep (3888 * z + 760) = 1944 * z + 380 := by
    have he : Even (3888 * z + 760) := ⟨1944 * z + 380, by ring⟩
    calc collatzStep (3888 * z + 760) = (3888 * z + 760) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 380 := by omega
  have st11 : collatzStep (1944 * z + 380) = 972 * z + 190 := by
    have he : Even (1944 * z + 380) := ⟨972 * z + 190, by ring⟩
    calc collatzStep (1944 * z + 380) = (1944 * z + 380) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 190 := by omega
  have st12 : collatzStep (972 * z + 190) = 486 * z + 95 := by
    have he : Even (972 * z + 190) := ⟨486 * z + 95, by ring⟩
    calc collatzStep (972 * z + 190) = (972 * z + 190) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 95 := by omega
  have hit : collatzStep^[12] (fam (512 * z + 99)) = 486 * z + 95 := by
    have f0 : fam (512 * z + 99) = 1536 * z + 299 := by
      change 2 + 3 * (512 * z + 99) = 1536 * z + 299
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12]
  exact descends_of_odd_hit (512 * z + 99) (486 * z + 95) 12 (by omega) (by omega) hit

lemma descent_mod512_135 (z : ℕ) :
    ∃ j t' : ℕ, j < 512 * z + 135 ∧ collatzStep^[t'] (fam (512 * z + 135)) = fam j := by
  have st1 : collatzStep (1536 * z + 407) = 4608 * z + 1222 := by
    have ho : ¬ Even (1536 * z + 407) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1536 * z + 407) = 3 * (1536 * z + 407) + 1 := by simp [collatzStep, ho]
      _ = 4608 * z + 1222 := by ring
  have st2 : collatzStep (4608 * z + 1222) = 2304 * z + 611 := by
    have he : Even (4608 * z + 1222) := ⟨2304 * z + 611, by ring⟩
    calc collatzStep (4608 * z + 1222) = (4608 * z + 1222) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 611 := by omega
  have st3 : collatzStep (2304 * z + 611) = 6912 * z + 1834 := by
    have ho : ¬ Even (2304 * z + 611) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2304 * z + 611) = 3 * (2304 * z + 611) + 1 := by simp [collatzStep, ho]
      _ = 6912 * z + 1834 := by ring
  have st4 : collatzStep (6912 * z + 1834) = 3456 * z + 917 := by
    have he : Even (6912 * z + 1834) := ⟨3456 * z + 917, by ring⟩
    calc collatzStep (6912 * z + 1834) = (6912 * z + 1834) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 917 := by omega
  have st5 : collatzStep (3456 * z + 917) = 10368 * z + 2752 := by
    have ho : ¬ Even (3456 * z + 917) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3456 * z + 917) = 3 * (3456 * z + 917) + 1 := by simp [collatzStep, ho]
      _ = 10368 * z + 2752 := by ring
  have st6 : collatzStep (10368 * z + 2752) = 5184 * z + 1376 := by
    have he : Even (10368 * z + 2752) := ⟨5184 * z + 1376, by ring⟩
    calc collatzStep (10368 * z + 2752) = (10368 * z + 2752) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 1376 := by omega
  have st7 : collatzStep (5184 * z + 1376) = 2592 * z + 688 := by
    have he : Even (5184 * z + 1376) := ⟨2592 * z + 688, by ring⟩
    calc collatzStep (5184 * z + 1376) = (5184 * z + 1376) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 688 := by omega
  have st8 : collatzStep (2592 * z + 688) = 1296 * z + 344 := by
    have he : Even (2592 * z + 688) := ⟨1296 * z + 344, by ring⟩
    calc collatzStep (2592 * z + 688) = (2592 * z + 688) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 344 := by omega
  have st9 : collatzStep (1296 * z + 344) = 648 * z + 172 := by
    have he : Even (1296 * z + 344) := ⟨648 * z + 172, by ring⟩
    calc collatzStep (1296 * z + 344) = (1296 * z + 344) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 172 := by omega
  have st10 : collatzStep (648 * z + 172) = 324 * z + 86 := by
    have he : Even (648 * z + 172) := ⟨324 * z + 86, by ring⟩
    calc collatzStep (648 * z + 172) = (648 * z + 172) / 2 := by simp [collatzStep, he]
      _ = 324 * z + 86 := by omega
  have st11 : collatzStep (324 * z + 86) = 162 * z + 43 := by
    have he : Even (324 * z + 86) := ⟨162 * z + 43, by ring⟩
    calc collatzStep (324 * z + 86) = (324 * z + 86) / 2 := by simp [collatzStep, he]
      _ = 162 * z + 43 := by omega
  have hit : collatzStep^[11] (fam (512 * z + 135)) = 162 * z + 43 := by
    have f0 : fam (512 * z + 135) = 1536 * z + 407 := by
      change 2 + 3 * (512 * z + 135) = 1536 * z + 407
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11]
  exact descends_of_odd_hit (512 * z + 135) (162 * z + 43) 11 (by omega) (by omega) hit

lemma descent_mod512_175 (z : ℕ) :
    ∃ j t' : ℕ, j < 512 * z + 175 ∧ collatzStep^[t'] (fam (512 * z + 175)) = fam j := by
  have st1 : collatzStep (1536 * z + 527) = 4608 * z + 1582 := by
    have ho : ¬ Even (1536 * z + 527) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1536 * z + 527) = 3 * (1536 * z + 527) + 1 := by simp [collatzStep, ho]
      _ = 4608 * z + 1582 := by ring
  have st2 : collatzStep (4608 * z + 1582) = 2304 * z + 791 := by
    have he : Even (4608 * z + 1582) := ⟨2304 * z + 791, by ring⟩
    calc collatzStep (4608 * z + 1582) = (4608 * z + 1582) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 791 := by omega
  have st3 : collatzStep (2304 * z + 791) = 6912 * z + 2374 := by
    have ho : ¬ Even (2304 * z + 791) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2304 * z + 791) = 3 * (2304 * z + 791) + 1 := by simp [collatzStep, ho]
      _ = 6912 * z + 2374 := by ring
  have st4 : collatzStep (6912 * z + 2374) = 3456 * z + 1187 := by
    have he : Even (6912 * z + 2374) := ⟨3456 * z + 1187, by ring⟩
    calc collatzStep (6912 * z + 2374) = (6912 * z + 2374) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 1187 := by omega
  have st5 : collatzStep (3456 * z + 1187) = 10368 * z + 3562 := by
    have ho : ¬ Even (3456 * z + 1187) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3456 * z + 1187) = 3 * (3456 * z + 1187) + 1 := by simp [collatzStep, ho]
      _ = 10368 * z + 3562 := by ring
  have st6 : collatzStep (10368 * z + 3562) = 5184 * z + 1781 := by
    have he : Even (10368 * z + 3562) := ⟨5184 * z + 1781, by ring⟩
    calc collatzStep (10368 * z + 3562) = (10368 * z + 3562) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 1781 := by omega
  have st7 : collatzStep (5184 * z + 1781) = 15552 * z + 5344 := by
    have ho : ¬ Even (5184 * z + 1781) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (5184 * z + 1781) = 3 * (5184 * z + 1781) + 1 := by simp [collatzStep, ho]
      _ = 15552 * z + 5344 := by ring
  have st8 : collatzStep (15552 * z + 5344) = 7776 * z + 2672 := by
    have he : Even (15552 * z + 5344) := ⟨7776 * z + 2672, by ring⟩
    calc collatzStep (15552 * z + 5344) = (15552 * z + 5344) / 2 := by simp [collatzStep, he]
      _ = 7776 * z + 2672 := by omega
  have st9 : collatzStep (7776 * z + 2672) = 3888 * z + 1336 := by
    have he : Even (7776 * z + 2672) := ⟨3888 * z + 1336, by ring⟩
    calc collatzStep (7776 * z + 2672) = (7776 * z + 2672) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 1336 := by omega
  have st10 : collatzStep (3888 * z + 1336) = 1944 * z + 668 := by
    have he : Even (3888 * z + 1336) := ⟨1944 * z + 668, by ring⟩
    calc collatzStep (3888 * z + 1336) = (3888 * z + 1336) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 668 := by omega
  have st11 : collatzStep (1944 * z + 668) = 972 * z + 334 := by
    have he : Even (1944 * z + 668) := ⟨972 * z + 334, by ring⟩
    calc collatzStep (1944 * z + 668) = (1944 * z + 668) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 334 := by omega
  have st12 : collatzStep (972 * z + 334) = 486 * z + 167 := by
    have he : Even (972 * z + 334) := ⟨486 * z + 167, by ring⟩
    calc collatzStep (972 * z + 334) = (972 * z + 334) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 167 := by omega
  have hit : collatzStep^[12] (fam (512 * z + 175)) = 486 * z + 167 := by
    have f0 : fam (512 * z + 175) = 1536 * z + 527 := by
      change 2 + 3 * (512 * z + 175) = 1536 * z + 527
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12]
  exact descends_of_odd_hit (512 * z + 175) (486 * z + 167) 12 (by omega) (by omega) hit

lemma descent_mod512_215 (z : ℕ) :
    ∃ j t' : ℕ, j < 512 * z + 215 ∧ collatzStep^[t'] (fam (512 * z + 215)) = fam j := by
  have st1 : collatzStep (1536 * z + 647) = 4608 * z + 1942 := by
    have ho : ¬ Even (1536 * z + 647) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1536 * z + 647) = 3 * (1536 * z + 647) + 1 := by simp [collatzStep, ho]
      _ = 4608 * z + 1942 := by ring
  have st2 : collatzStep (4608 * z + 1942) = 2304 * z + 971 := by
    have he : Even (4608 * z + 1942) := ⟨2304 * z + 971, by ring⟩
    calc collatzStep (4608 * z + 1942) = (4608 * z + 1942) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 971 := by omega
  have st3 : collatzStep (2304 * z + 971) = 6912 * z + 2914 := by
    have ho : ¬ Even (2304 * z + 971) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2304 * z + 971) = 3 * (2304 * z + 971) + 1 := by simp [collatzStep, ho]
      _ = 6912 * z + 2914 := by ring
  have st4 : collatzStep (6912 * z + 2914) = 3456 * z + 1457 := by
    have he : Even (6912 * z + 2914) := ⟨3456 * z + 1457, by ring⟩
    calc collatzStep (6912 * z + 2914) = (6912 * z + 2914) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 1457 := by omega
  have st5 : collatzStep (3456 * z + 1457) = 10368 * z + 4372 := by
    have ho : ¬ Even (3456 * z + 1457) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3456 * z + 1457) = 3 * (3456 * z + 1457) + 1 := by simp [collatzStep, ho]
      _ = 10368 * z + 4372 := by ring
  have st6 : collatzStep (10368 * z + 4372) = 5184 * z + 2186 := by
    have he : Even (10368 * z + 4372) := ⟨5184 * z + 2186, by ring⟩
    calc collatzStep (10368 * z + 4372) = (10368 * z + 4372) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 2186 := by omega
  have st7 : collatzStep (5184 * z + 2186) = 2592 * z + 1093 := by
    have he : Even (5184 * z + 2186) := ⟨2592 * z + 1093, by ring⟩
    calc collatzStep (5184 * z + 2186) = (5184 * z + 2186) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 1093 := by omega
  have st8 : collatzStep (2592 * z + 1093) = 7776 * z + 3280 := by
    have ho : ¬ Even (2592 * z + 1093) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2592 * z + 1093) = 3 * (2592 * z + 1093) + 1 := by simp [collatzStep, ho]
      _ = 7776 * z + 3280 := by ring
  have st9 : collatzStep (7776 * z + 3280) = 3888 * z + 1640 := by
    have he : Even (7776 * z + 3280) := ⟨3888 * z + 1640, by ring⟩
    calc collatzStep (7776 * z + 3280) = (7776 * z + 3280) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 1640 := by omega
  have st10 : collatzStep (3888 * z + 1640) = 1944 * z + 820 := by
    have he : Even (3888 * z + 1640) := ⟨1944 * z + 820, by ring⟩
    calc collatzStep (3888 * z + 1640) = (3888 * z + 1640) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 820 := by omega
  have st11 : collatzStep (1944 * z + 820) = 972 * z + 410 := by
    have he : Even (1944 * z + 820) := ⟨972 * z + 410, by ring⟩
    calc collatzStep (1944 * z + 820) = (1944 * z + 820) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 410 := by omega
  have st12 : collatzStep (972 * z + 410) = 486 * z + 205 := by
    have he : Even (972 * z + 410) := ⟨486 * z + 205, by ring⟩
    calc collatzStep (972 * z + 410) = (972 * z + 410) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 205 := by omega
  have hit : collatzStep^[12] (fam (512 * z + 215)) = 486 * z + 205 := by
    have f0 : fam (512 * z + 215) = 1536 * z + 647 := by
      change 2 + 3 * (512 * z + 215) = 1536 * z + 647
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12]
  exact descends_of_odd_hit (512 * z + 215) (486 * z + 205) 12 (by omega) (by omega) hit

lemma descent_mod512_293 (z : ℕ) :
    ∃ j t' : ℕ, j < 512 * z + 293 ∧ collatzStep^[t'] (fam (512 * z + 293)) = fam j := by
  have st1 : collatzStep (1536 * z + 881) = 4608 * z + 2644 := by
    have ho : ¬ Even (1536 * z + 881) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1536 * z + 881) = 3 * (1536 * z + 881) + 1 := by simp [collatzStep, ho]
      _ = 4608 * z + 2644 := by ring
  have st2 : collatzStep (4608 * z + 2644) = 2304 * z + 1322 := by
    have he : Even (4608 * z + 2644) := ⟨2304 * z + 1322, by ring⟩
    calc collatzStep (4608 * z + 2644) = (4608 * z + 2644) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 1322 := by omega
  have st3 : collatzStep (2304 * z + 1322) = 1152 * z + 661 := by
    have he : Even (2304 * z + 1322) := ⟨1152 * z + 661, by ring⟩
    calc collatzStep (2304 * z + 1322) = (2304 * z + 1322) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 661 := by omega
  have st4 : collatzStep (1152 * z + 661) = 3456 * z + 1984 := by
    have ho : ¬ Even (1152 * z + 661) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 661) = 3 * (1152 * z + 661) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 1984 := by ring
  have st5 : collatzStep (3456 * z + 1984) = 1728 * z + 992 := by
    have he : Even (3456 * z + 1984) := ⟨1728 * z + 992, by ring⟩
    calc collatzStep (3456 * z + 1984) = (3456 * z + 1984) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 992 := by omega
  have st6 : collatzStep (1728 * z + 992) = 864 * z + 496 := by
    have he : Even (1728 * z + 992) := ⟨864 * z + 496, by ring⟩
    calc collatzStep (1728 * z + 992) = (1728 * z + 992) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 496 := by omega
  have st7 : collatzStep (864 * z + 496) = 432 * z + 248 := by
    have he : Even (864 * z + 496) := ⟨432 * z + 248, by ring⟩
    calc collatzStep (864 * z + 496) = (864 * z + 496) / 2 := by simp [collatzStep, he]
      _ = 432 * z + 248 := by omega
  have st8 : collatzStep (432 * z + 248) = 216 * z + 124 := by
    have he : Even (432 * z + 248) := ⟨216 * z + 124, by ring⟩
    calc collatzStep (432 * z + 248) = (432 * z + 248) / 2 := by simp [collatzStep, he]
      _ = 216 * z + 124 := by omega
  have st9 : collatzStep (216 * z + 124) = 108 * z + 62 := by
    have he : Even (216 * z + 124) := ⟨108 * z + 62, by ring⟩
    calc collatzStep (216 * z + 124) = (216 * z + 124) / 2 := by simp [collatzStep, he]
      _ = 108 * z + 62 := by omega
  have st10 : collatzStep (108 * z + 62) = 54 * z + 31 := by
    have he : Even (108 * z + 62) := ⟨54 * z + 31, by ring⟩
    calc collatzStep (108 * z + 62) = (108 * z + 62) / 2 := by simp [collatzStep, he]
      _ = 54 * z + 31 := by omega
  have hit : collatzStep^[10] (fam (512 * z + 293)) = 54 * z + 31 := by
    have f0 : fam (512 * z + 293) = 1536 * z + 881 := by
      change 2 + 3 * (512 * z + 293) = 1536 * z + 881
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10]
  exact descends_of_odd_hit (512 * z + 293) (54 * z + 31) 10 (by omega) (by omega) hit

lemma descent_mod512_295 (z : ℕ) :
    ∃ j t' : ℕ, j < 512 * z + 295 ∧ collatzStep^[t'] (fam (512 * z + 295)) = fam j := by
  have st1 : collatzStep (1536 * z + 887) = 4608 * z + 2662 := by
    have ho : ¬ Even (1536 * z + 887) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1536 * z + 887) = 3 * (1536 * z + 887) + 1 := by simp [collatzStep, ho]
      _ = 4608 * z + 2662 := by ring
  have st2 : collatzStep (4608 * z + 2662) = 2304 * z + 1331 := by
    have he : Even (4608 * z + 2662) := ⟨2304 * z + 1331, by ring⟩
    calc collatzStep (4608 * z + 2662) = (4608 * z + 2662) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 1331 := by omega
  have st3 : collatzStep (2304 * z + 1331) = 6912 * z + 3994 := by
    have ho : ¬ Even (2304 * z + 1331) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2304 * z + 1331) = 3 * (2304 * z + 1331) + 1 := by simp [collatzStep, ho]
      _ = 6912 * z + 3994 := by ring
  have st4 : collatzStep (6912 * z + 3994) = 3456 * z + 1997 := by
    have he : Even (6912 * z + 3994) := ⟨3456 * z + 1997, by ring⟩
    calc collatzStep (6912 * z + 3994) = (6912 * z + 3994) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 1997 := by omega
  have st5 : collatzStep (3456 * z + 1997) = 10368 * z + 5992 := by
    have ho : ¬ Even (3456 * z + 1997) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3456 * z + 1997) = 3 * (3456 * z + 1997) + 1 := by simp [collatzStep, ho]
      _ = 10368 * z + 5992 := by ring
  have st6 : collatzStep (10368 * z + 5992) = 5184 * z + 2996 := by
    have he : Even (10368 * z + 5992) := ⟨5184 * z + 2996, by ring⟩
    calc collatzStep (10368 * z + 5992) = (10368 * z + 5992) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 2996 := by omega
  have st7 : collatzStep (5184 * z + 2996) = 2592 * z + 1498 := by
    have he : Even (5184 * z + 2996) := ⟨2592 * z + 1498, by ring⟩
    calc collatzStep (5184 * z + 2996) = (5184 * z + 2996) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 1498 := by omega
  have st8 : collatzStep (2592 * z + 1498) = 1296 * z + 749 := by
    have he : Even (2592 * z + 1498) := ⟨1296 * z + 749, by ring⟩
    calc collatzStep (2592 * z + 1498) = (2592 * z + 1498) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 749 := by omega
  have st9 : collatzStep (1296 * z + 749) = 3888 * z + 2248 := by
    have ho : ¬ Even (1296 * z + 749) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1296 * z + 749) = 3 * (1296 * z + 749) + 1 := by simp [collatzStep, ho]
      _ = 3888 * z + 2248 := by ring
  have st10 : collatzStep (3888 * z + 2248) = 1944 * z + 1124 := by
    have he : Even (3888 * z + 2248) := ⟨1944 * z + 1124, by ring⟩
    calc collatzStep (3888 * z + 2248) = (3888 * z + 2248) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 1124 := by omega
  have st11 : collatzStep (1944 * z + 1124) = 972 * z + 562 := by
    have he : Even (1944 * z + 1124) := ⟨972 * z + 562, by ring⟩
    calc collatzStep (1944 * z + 1124) = (1944 * z + 1124) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 562 := by omega
  have st12 : collatzStep (972 * z + 562) = 486 * z + 281 := by
    have he : Even (972 * z + 562) := ⟨486 * z + 281, by ring⟩
    calc collatzStep (972 * z + 562) = (972 * z + 562) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 281 := by omega
  have hit : collatzStep^[12] (fam (512 * z + 295)) = 486 * z + 281 := by
    have f0 : fam (512 * z + 295) = 1536 * z + 887 := by
      change 2 + 3 * (512 * z + 295) = 1536 * z + 887
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12]
  exact descends_of_odd_hit (512 * z + 295) (486 * z + 281) 12 (by omega) (by omega) hit

lemma descent_mod512_331 (z : ℕ) :
    ∃ j t' : ℕ, j < 512 * z + 331 ∧ collatzStep^[t'] (fam (512 * z + 331)) = fam j := by
  have st1 : collatzStep (1536 * z + 995) = 4608 * z + 2986 := by
    have ho : ¬ Even (1536 * z + 995) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1536 * z + 995) = 3 * (1536 * z + 995) + 1 := by simp [collatzStep, ho]
      _ = 4608 * z + 2986 := by ring
  have st2 : collatzStep (4608 * z + 2986) = 2304 * z + 1493 := by
    have he : Even (4608 * z + 2986) := ⟨2304 * z + 1493, by ring⟩
    calc collatzStep (4608 * z + 2986) = (4608 * z + 2986) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 1493 := by omega
  have st3 : collatzStep (2304 * z + 1493) = 6912 * z + 4480 := by
    have ho : ¬ Even (2304 * z + 1493) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2304 * z + 1493) = 3 * (2304 * z + 1493) + 1 := by simp [collatzStep, ho]
      _ = 6912 * z + 4480 := by ring
  have st4 : collatzStep (6912 * z + 4480) = 3456 * z + 2240 := by
    have he : Even (6912 * z + 4480) := ⟨3456 * z + 2240, by ring⟩
    calc collatzStep (6912 * z + 4480) = (6912 * z + 4480) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 2240 := by omega
  have st5 : collatzStep (3456 * z + 2240) = 1728 * z + 1120 := by
    have he : Even (3456 * z + 2240) := ⟨1728 * z + 1120, by ring⟩
    calc collatzStep (3456 * z + 2240) = (3456 * z + 2240) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 1120 := by omega
  have st6 : collatzStep (1728 * z + 1120) = 864 * z + 560 := by
    have he : Even (1728 * z + 1120) := ⟨864 * z + 560, by ring⟩
    calc collatzStep (1728 * z + 1120) = (1728 * z + 1120) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 560 := by omega
  have st7 : collatzStep (864 * z + 560) = 432 * z + 280 := by
    have he : Even (864 * z + 560) := ⟨432 * z + 280, by ring⟩
    calc collatzStep (864 * z + 560) = (864 * z + 560) / 2 := by simp [collatzStep, he]
      _ = 432 * z + 280 := by omega
  have st8 : collatzStep (432 * z + 280) = 216 * z + 140 := by
    have he : Even (432 * z + 280) := ⟨216 * z + 140, by ring⟩
    calc collatzStep (432 * z + 280) = (432 * z + 280) / 2 := by simp [collatzStep, he]
      _ = 216 * z + 140 := by omega
  have st9 : collatzStep (216 * z + 140) = 108 * z + 70 := by
    have he : Even (216 * z + 140) := ⟨108 * z + 70, by ring⟩
    calc collatzStep (216 * z + 140) = (216 * z + 140) / 2 := by simp [collatzStep, he]
      _ = 108 * z + 70 := by omega
  have st10 : collatzStep (108 * z + 70) = 54 * z + 35 := by
    have he : Even (108 * z + 70) := ⟨54 * z + 35, by ring⟩
    calc collatzStep (108 * z + 70) = (108 * z + 70) / 2 := by simp [collatzStep, he]
      _ = 54 * z + 35 := by omega
  have hit : collatzStep^[10] (fam (512 * z + 331)) = 54 * z + 35 := by
    have f0 : fam (512 * z + 331) = 1536 * z + 995 := by
      change 2 + 3 * (512 * z + 331) = 1536 * z + 995
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10]
  exact descends_of_odd_hit (512 * z + 331) (54 * z + 35) 10 (by omega) (by omega) hit

lemma descent_mod512_413 (z : ℕ) :
    ∃ j t' : ℕ, j < 512 * z + 413 ∧ collatzStep^[t'] (fam (512 * z + 413)) = fam j := by
  have st1 : collatzStep (1536 * z + 1241) = 4608 * z + 3724 := by
    have ho : ¬ Even (1536 * z + 1241) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1536 * z + 1241) = 3 * (1536 * z + 1241) + 1 := by simp [collatzStep, ho]
      _ = 4608 * z + 3724 := by ring
  have st2 : collatzStep (4608 * z + 3724) = 2304 * z + 1862 := by
    have he : Even (4608 * z + 3724) := ⟨2304 * z + 1862, by ring⟩
    calc collatzStep (4608 * z + 3724) = (4608 * z + 3724) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 1862 := by omega
  have st3 : collatzStep (2304 * z + 1862) = 1152 * z + 931 := by
    have he : Even (2304 * z + 1862) := ⟨1152 * z + 931, by ring⟩
    calc collatzStep (2304 * z + 1862) = (2304 * z + 1862) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 931 := by omega
  have st4 : collatzStep (1152 * z + 931) = 3456 * z + 2794 := by
    have ho : ¬ Even (1152 * z + 931) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 931) = 3 * (1152 * z + 931) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 2794 := by ring
  have st5 : collatzStep (3456 * z + 2794) = 1728 * z + 1397 := by
    have he : Even (3456 * z + 2794) := ⟨1728 * z + 1397, by ring⟩
    calc collatzStep (3456 * z + 2794) = (3456 * z + 2794) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 1397 := by omega
  have st6 : collatzStep (1728 * z + 1397) = 5184 * z + 4192 := by
    have ho : ¬ Even (1728 * z + 1397) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1728 * z + 1397) = 3 * (1728 * z + 1397) + 1 := by simp [collatzStep, ho]
      _ = 5184 * z + 4192 := by ring
  have st7 : collatzStep (5184 * z + 4192) = 2592 * z + 2096 := by
    have he : Even (5184 * z + 4192) := ⟨2592 * z + 2096, by ring⟩
    calc collatzStep (5184 * z + 4192) = (5184 * z + 4192) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 2096 := by omega
  have st8 : collatzStep (2592 * z + 2096) = 1296 * z + 1048 := by
    have he : Even (2592 * z + 2096) := ⟨1296 * z + 1048, by ring⟩
    calc collatzStep (2592 * z + 2096) = (2592 * z + 2096) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 1048 := by omega
  have st9 : collatzStep (1296 * z + 1048) = 648 * z + 524 := by
    have he : Even (1296 * z + 1048) := ⟨648 * z + 524, by ring⟩
    calc collatzStep (1296 * z + 1048) = (1296 * z + 1048) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 524 := by omega
  have st10 : collatzStep (648 * z + 524) = 324 * z + 262 := by
    have he : Even (648 * z + 524) := ⟨324 * z + 262, by ring⟩
    calc collatzStep (648 * z + 524) = (648 * z + 524) / 2 := by simp [collatzStep, he]
      _ = 324 * z + 262 := by omega
  have st11 : collatzStep (324 * z + 262) = 162 * z + 131 := by
    have he : Even (324 * z + 262) := ⟨162 * z + 131, by ring⟩
    calc collatzStep (324 * z + 262) = (324 * z + 262) / 2 := by simp [collatzStep, he]
      _ = 162 * z + 131 := by omega
  have hit : collatzStep^[11] (fam (512 * z + 413)) = 162 * z + 131 := by
    have f0 : fam (512 * z + 413) = 1536 * z + 1241 := by
      change 2 + 3 * (512 * z + 413) = 1536 * z + 1241
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11]
  exact descends_of_odd_hit (512 * z + 413) (162 * z + 131) 11 (by omega) (by omega) hit

lemma descent_mod512_451 (z : ℕ) :
    ∃ j t' : ℕ, j < 512 * z + 451 ∧ collatzStep^[t'] (fam (512 * z + 451)) = fam j := by
  have st1 : collatzStep (1536 * z + 1355) = 4608 * z + 4066 := by
    have ho : ¬ Even (1536 * z + 1355) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1536 * z + 1355) = 3 * (1536 * z + 1355) + 1 := by simp [collatzStep, ho]
      _ = 4608 * z + 4066 := by ring
  have st2 : collatzStep (4608 * z + 4066) = 2304 * z + 2033 := by
    have he : Even (4608 * z + 4066) := ⟨2304 * z + 2033, by ring⟩
    calc collatzStep (4608 * z + 4066) = (4608 * z + 4066) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 2033 := by omega
  have st3 : collatzStep (2304 * z + 2033) = 6912 * z + 6100 := by
    have ho : ¬ Even (2304 * z + 2033) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2304 * z + 2033) = 3 * (2304 * z + 2033) + 1 := by simp [collatzStep, ho]
      _ = 6912 * z + 6100 := by ring
  have st4 : collatzStep (6912 * z + 6100) = 3456 * z + 3050 := by
    have he : Even (6912 * z + 6100) := ⟨3456 * z + 3050, by ring⟩
    calc collatzStep (6912 * z + 6100) = (6912 * z + 6100) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 3050 := by omega
  have st5 : collatzStep (3456 * z + 3050) = 1728 * z + 1525 := by
    have he : Even (3456 * z + 3050) := ⟨1728 * z + 1525, by ring⟩
    calc collatzStep (3456 * z + 3050) = (3456 * z + 3050) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 1525 := by omega
  have st6 : collatzStep (1728 * z + 1525) = 5184 * z + 4576 := by
    have ho : ¬ Even (1728 * z + 1525) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1728 * z + 1525) = 3 * (1728 * z + 1525) + 1 := by simp [collatzStep, ho]
      _ = 5184 * z + 4576 := by ring
  have st7 : collatzStep (5184 * z + 4576) = 2592 * z + 2288 := by
    have he : Even (5184 * z + 4576) := ⟨2592 * z + 2288, by ring⟩
    calc collatzStep (5184 * z + 4576) = (5184 * z + 4576) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 2288 := by omega
  have st8 : collatzStep (2592 * z + 2288) = 1296 * z + 1144 := by
    have he : Even (2592 * z + 2288) := ⟨1296 * z + 1144, by ring⟩
    calc collatzStep (2592 * z + 2288) = (2592 * z + 2288) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 1144 := by omega
  have st9 : collatzStep (1296 * z + 1144) = 648 * z + 572 := by
    have he : Even (1296 * z + 1144) := ⟨648 * z + 572, by ring⟩
    calc collatzStep (1296 * z + 1144) = (1296 * z + 1144) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 572 := by omega
  have st10 : collatzStep (648 * z + 572) = 324 * z + 286 := by
    have he : Even (648 * z + 572) := ⟨324 * z + 286, by ring⟩
    calc collatzStep (648 * z + 572) = (648 * z + 572) / 2 := by simp [collatzStep, he]
      _ = 324 * z + 286 := by omega
  have st11 : collatzStep (324 * z + 286) = 162 * z + 143 := by
    have he : Even (324 * z + 286) := ⟨162 * z + 143, by ring⟩
    calc collatzStep (324 * z + 286) = (324 * z + 286) / 2 := by simp [collatzStep, he]
      _ = 162 * z + 143 := by omega
  have hit : collatzStep^[11] (fam (512 * z + 451)) = 162 * z + 143 := by
    have f0 : fam (512 * z + 451) = 1536 * z + 1355 := by
      change 2 + 3 * (512 * z + 451) = 1536 * z + 1355
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11]
  exact descends_of_odd_hit (512 * z + 451) (162 * z + 143) 11 (by omega) (by omega) hit

lemma descent_mod512_493 (z : ℕ) :
    ∃ j t' : ℕ, j < 512 * z + 493 ∧ collatzStep^[t'] (fam (512 * z + 493)) = fam j := by
  have st1 : collatzStep (1536 * z + 1481) = 4608 * z + 4444 := by
    have ho : ¬ Even (1536 * z + 1481) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1536 * z + 1481) = 3 * (1536 * z + 1481) + 1 := by simp [collatzStep, ho]
      _ = 4608 * z + 4444 := by ring
  have st2 : collatzStep (4608 * z + 4444) = 2304 * z + 2222 := by
    have he : Even (4608 * z + 4444) := ⟨2304 * z + 2222, by ring⟩
    calc collatzStep (4608 * z + 4444) = (4608 * z + 4444) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 2222 := by omega
  have st3 : collatzStep (2304 * z + 2222) = 1152 * z + 1111 := by
    have he : Even (2304 * z + 2222) := ⟨1152 * z + 1111, by ring⟩
    calc collatzStep (2304 * z + 2222) = (2304 * z + 2222) / 2 := by simp [collatzStep, he]
      _ = 1152 * z + 1111 := by omega
  have st4 : collatzStep (1152 * z + 1111) = 3456 * z + 3334 := by
    have ho : ¬ Even (1152 * z + 1111) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1152 * z + 1111) = 3 * (1152 * z + 1111) + 1 := by simp [collatzStep, ho]
      _ = 3456 * z + 3334 := by ring
  have st5 : collatzStep (3456 * z + 3334) = 1728 * z + 1667 := by
    have he : Even (3456 * z + 3334) := ⟨1728 * z + 1667, by ring⟩
    calc collatzStep (3456 * z + 3334) = (3456 * z + 3334) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 1667 := by omega
  have st6 : collatzStep (1728 * z + 1667) = 5184 * z + 5002 := by
    have ho : ¬ Even (1728 * z + 1667) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (1728 * z + 1667) = 3 * (1728 * z + 1667) + 1 := by simp [collatzStep, ho]
      _ = 5184 * z + 5002 := by ring
  have st7 : collatzStep (5184 * z + 5002) = 2592 * z + 2501 := by
    have he : Even (5184 * z + 5002) := ⟨2592 * z + 2501, by ring⟩
    calc collatzStep (5184 * z + 5002) = (5184 * z + 5002) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 2501 := by omega
  have st8 : collatzStep (2592 * z + 2501) = 7776 * z + 7504 := by
    have ho : ¬ Even (2592 * z + 2501) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2592 * z + 2501) = 3 * (2592 * z + 2501) + 1 := by simp [collatzStep, ho]
      _ = 7776 * z + 7504 := by ring
  have st9 : collatzStep (7776 * z + 7504) = 3888 * z + 3752 := by
    have he : Even (7776 * z + 7504) := ⟨3888 * z + 3752, by ring⟩
    calc collatzStep (7776 * z + 7504) = (7776 * z + 7504) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 3752 := by omega
  have st10 : collatzStep (3888 * z + 3752) = 1944 * z + 1876 := by
    have he : Even (3888 * z + 3752) := ⟨1944 * z + 1876, by ring⟩
    calc collatzStep (3888 * z + 3752) = (3888 * z + 3752) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 1876 := by omega
  have st11 : collatzStep (1944 * z + 1876) = 972 * z + 938 := by
    have he : Even (1944 * z + 1876) := ⟨972 * z + 938, by ring⟩
    calc collatzStep (1944 * z + 1876) = (1944 * z + 1876) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 938 := by omega
  have st12 : collatzStep (972 * z + 938) = 486 * z + 469 := by
    have he : Even (972 * z + 938) := ⟨486 * z + 469, by ring⟩
    calc collatzStep (972 * z + 938) = (972 * z + 938) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 469 := by omega
  have hit : collatzStep^[12] (fam (512 * z + 493)) = 486 * z + 469 := by
    have f0 : fam (512 * z + 493) = 1536 * z + 1481 := by
      change 2 + 3 * (512 * z + 493) = 1536 * z + 1481
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12]
  exact descends_of_odd_hit (512 * z + 493) (486 * z + 469) 12 (by omega) (by omega) hit

lemma descent_mod1024_39 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 39 ∧ collatzStep^[t'] (fam (1024 * z + 39)) = fam j := by
  have st1 : collatzStep (3072 * z + 119) = 9216 * z + 358 := by
    have ho : ¬ Even (3072 * z + 119) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 119) = 3 * (3072 * z + 119) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 358 := by ring
  have st2 : collatzStep (9216 * z + 358) = 4608 * z + 179 := by
    have he : Even (9216 * z + 358) := ⟨4608 * z + 179, by ring⟩
    calc collatzStep (9216 * z + 358) = (9216 * z + 358) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 179 := by omega
  have st3 : collatzStep (4608 * z + 179) = 13824 * z + 538 := by
    have ho : ¬ Even (4608 * z + 179) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 179) = 3 * (4608 * z + 179) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 538 := by ring
  have st4 : collatzStep (13824 * z + 538) = 6912 * z + 269 := by
    have he : Even (13824 * z + 538) := ⟨6912 * z + 269, by ring⟩
    calc collatzStep (13824 * z + 538) = (13824 * z + 538) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 269 := by omega
  have st5 : collatzStep (6912 * z + 269) = 20736 * z + 808 := by
    have ho : ¬ Even (6912 * z + 269) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (6912 * z + 269) = 3 * (6912 * z + 269) + 1 := by simp [collatzStep, ho]
      _ = 20736 * z + 808 := by ring
  have st6 : collatzStep (20736 * z + 808) = 10368 * z + 404 := by
    have he : Even (20736 * z + 808) := ⟨10368 * z + 404, by ring⟩
    calc collatzStep (20736 * z + 808) = (20736 * z + 808) / 2 := by simp [collatzStep, he]
      _ = 10368 * z + 404 := by omega
  have st7 : collatzStep (10368 * z + 404) = 5184 * z + 202 := by
    have he : Even (10368 * z + 404) := ⟨5184 * z + 202, by ring⟩
    calc collatzStep (10368 * z + 404) = (10368 * z + 404) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 202 := by omega
  have st8 : collatzStep (5184 * z + 202) = 2592 * z + 101 := by
    have he : Even (5184 * z + 202) := ⟨2592 * z + 101, by ring⟩
    calc collatzStep (5184 * z + 202) = (5184 * z + 202) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 101 := by omega
  have st9 : collatzStep (2592 * z + 101) = 7776 * z + 304 := by
    have ho : ¬ Even (2592 * z + 101) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2592 * z + 101) = 3 * (2592 * z + 101) + 1 := by simp [collatzStep, ho]
      _ = 7776 * z + 304 := by ring
  have st10 : collatzStep (7776 * z + 304) = 3888 * z + 152 := by
    have he : Even (7776 * z + 304) := ⟨3888 * z + 152, by ring⟩
    calc collatzStep (7776 * z + 304) = (7776 * z + 304) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 152 := by omega
  have st11 : collatzStep (3888 * z + 152) = 1944 * z + 76 := by
    have he : Even (3888 * z + 152) := ⟨1944 * z + 76, by ring⟩
    calc collatzStep (3888 * z + 152) = (3888 * z + 152) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 76 := by omega
  have st12 : collatzStep (1944 * z + 76) = 972 * z + 38 := by
    have he : Even (1944 * z + 76) := ⟨972 * z + 38, by ring⟩
    calc collatzStep (1944 * z + 76) = (1944 * z + 76) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 38 := by omega
  have st13 : collatzStep (972 * z + 38) = 486 * z + 19 := by
    have he : Even (972 * z + 38) := ⟨486 * z + 19, by ring⟩
    calc collatzStep (972 * z + 38) = (972 * z + 38) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 19 := by omega
  have hit : collatzStep^[13] (fam (1024 * z + 39)) = 486 * z + 19 := by
    have f0 : fam (1024 * z + 39) = 3072 * z + 119 := by
      change 2 + 3 * (1024 * z + 39) = 3072 * z + 119
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13]
  exact descends_of_odd_hit (1024 * z + 39) (486 * z + 19) 13 (by omega) (by omega) hit

lemma descent_mod1024_143 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 143 ∧ collatzStep^[t'] (fam (1024 * z + 143)) = fam j := by
  have st1 : collatzStep (3072 * z + 431) = 9216 * z + 1294 := by
    have ho : ¬ Even (3072 * z + 431) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 431) = 3 * (3072 * z + 431) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 1294 := by ring
  have st2 : collatzStep (9216 * z + 1294) = 4608 * z + 647 := by
    have he : Even (9216 * z + 1294) := ⟨4608 * z + 647, by ring⟩
    calc collatzStep (9216 * z + 1294) = (9216 * z + 1294) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 647 := by omega
  have st3 : collatzStep (4608 * z + 647) = 13824 * z + 1942 := by
    have ho : ¬ Even (4608 * z + 647) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 647) = 3 * (4608 * z + 647) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 1942 := by ring
  have st4 : collatzStep (13824 * z + 1942) = 6912 * z + 971 := by
    have he : Even (13824 * z + 1942) := ⟨6912 * z + 971, by ring⟩
    calc collatzStep (13824 * z + 1942) = (13824 * z + 1942) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 971 := by omega
  have st5 : collatzStep (6912 * z + 971) = 20736 * z + 2914 := by
    have ho : ¬ Even (6912 * z + 971) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (6912 * z + 971) = 3 * (6912 * z + 971) + 1 := by simp [collatzStep, ho]
      _ = 20736 * z + 2914 := by ring
  have st6 : collatzStep (20736 * z + 2914) = 10368 * z + 1457 := by
    have he : Even (20736 * z + 2914) := ⟨10368 * z + 1457, by ring⟩
    calc collatzStep (20736 * z + 2914) = (20736 * z + 2914) / 2 := by simp [collatzStep, he]
      _ = 10368 * z + 1457 := by omega
  have st7 : collatzStep (10368 * z + 1457) = 31104 * z + 4372 := by
    have ho : ¬ Even (10368 * z + 1457) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (10368 * z + 1457) = 3 * (10368 * z + 1457) + 1 := by simp [collatzStep, ho]
      _ = 31104 * z + 4372 := by ring
  have st8 : collatzStep (31104 * z + 4372) = 15552 * z + 2186 := by
    have he : Even (31104 * z + 4372) := ⟨15552 * z + 2186, by ring⟩
    calc collatzStep (31104 * z + 4372) = (31104 * z + 4372) / 2 := by simp [collatzStep, he]
      _ = 15552 * z + 2186 := by omega
  have st9 : collatzStep (15552 * z + 2186) = 7776 * z + 1093 := by
    have he : Even (15552 * z + 2186) := ⟨7776 * z + 1093, by ring⟩
    calc collatzStep (15552 * z + 2186) = (15552 * z + 2186) / 2 := by simp [collatzStep, he]
      _ = 7776 * z + 1093 := by omega
  have st10 : collatzStep (7776 * z + 1093) = 23328 * z + 3280 := by
    have ho : ¬ Even (7776 * z + 1093) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (7776 * z + 1093) = 3 * (7776 * z + 1093) + 1 := by simp [collatzStep, ho]
      _ = 23328 * z + 3280 := by ring
  have st11 : collatzStep (23328 * z + 3280) = 11664 * z + 1640 := by
    have he : Even (23328 * z + 3280) := ⟨11664 * z + 1640, by ring⟩
    calc collatzStep (23328 * z + 3280) = (23328 * z + 3280) / 2 := by simp [collatzStep, he]
      _ = 11664 * z + 1640 := by omega
  have st12 : collatzStep (11664 * z + 1640) = 5832 * z + 820 := by
    have he : Even (11664 * z + 1640) := ⟨5832 * z + 820, by ring⟩
    calc collatzStep (11664 * z + 1640) = (11664 * z + 1640) / 2 := by simp [collatzStep, he]
      _ = 5832 * z + 820 := by omega
  have st13 : collatzStep (5832 * z + 820) = 2916 * z + 410 := by
    have he : Even (5832 * z + 820) := ⟨2916 * z + 410, by ring⟩
    calc collatzStep (5832 * z + 820) = (5832 * z + 820) / 2 := by simp [collatzStep, he]
      _ = 2916 * z + 410 := by omega
  have st14 : collatzStep (2916 * z + 410) = 1458 * z + 205 := by
    have he : Even (2916 * z + 410) := ⟨1458 * z + 205, by ring⟩
    calc collatzStep (2916 * z + 410) = (2916 * z + 410) / 2 := by simp [collatzStep, he]
      _ = 1458 * z + 205 := by omega
  have hit : collatzStep^[14] (fam (1024 * z + 143)) = 1458 * z + 205 := by
    have f0 : fam (1024 * z + 143) = 3072 * z + 431 := by
      change 2 + 3 * (1024 * z + 143) = 3072 * z + 431
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13, st14]
  exact descends_of_odd_hit (1024 * z + 143) (1458 * z + 205) 14 (by omega) (by omega) hit

lemma descent_mod1024_157 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 157 ∧ collatzStep^[t'] (fam (1024 * z + 157)) = fam j := by
  have st1 : collatzStep (3072 * z + 473) = 9216 * z + 1420 := by
    have ho : ¬ Even (3072 * z + 473) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 473) = 3 * (3072 * z + 473) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 1420 := by ring
  have st2 : collatzStep (9216 * z + 1420) = 4608 * z + 710 := by
    have he : Even (9216 * z + 1420) := ⟨4608 * z + 710, by ring⟩
    calc collatzStep (9216 * z + 1420) = (9216 * z + 1420) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 710 := by omega
  have st3 : collatzStep (4608 * z + 710) = 2304 * z + 355 := by
    have he : Even (4608 * z + 710) := ⟨2304 * z + 355, by ring⟩
    calc collatzStep (4608 * z + 710) = (4608 * z + 710) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 355 := by omega
  have st4 : collatzStep (2304 * z + 355) = 6912 * z + 1066 := by
    have ho : ¬ Even (2304 * z + 355) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2304 * z + 355) = 3 * (2304 * z + 355) + 1 := by simp [collatzStep, ho]
      _ = 6912 * z + 1066 := by ring
  have st5 : collatzStep (6912 * z + 1066) = 3456 * z + 533 := by
    have he : Even (6912 * z + 1066) := ⟨3456 * z + 533, by ring⟩
    calc collatzStep (6912 * z + 1066) = (6912 * z + 1066) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 533 := by omega
  have st6 : collatzStep (3456 * z + 533) = 10368 * z + 1600 := by
    have ho : ¬ Even (3456 * z + 533) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3456 * z + 533) = 3 * (3456 * z + 533) + 1 := by simp [collatzStep, ho]
      _ = 10368 * z + 1600 := by ring
  have st7 : collatzStep (10368 * z + 1600) = 5184 * z + 800 := by
    have he : Even (10368 * z + 1600) := ⟨5184 * z + 800, by ring⟩
    calc collatzStep (10368 * z + 1600) = (10368 * z + 1600) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 800 := by omega
  have st8 : collatzStep (5184 * z + 800) = 2592 * z + 400 := by
    have he : Even (5184 * z + 800) := ⟨2592 * z + 400, by ring⟩
    calc collatzStep (5184 * z + 800) = (5184 * z + 800) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 400 := by omega
  have st9 : collatzStep (2592 * z + 400) = 1296 * z + 200 := by
    have he : Even (2592 * z + 400) := ⟨1296 * z + 200, by ring⟩
    calc collatzStep (2592 * z + 400) = (2592 * z + 400) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 200 := by omega
  have st10 : collatzStep (1296 * z + 200) = 648 * z + 100 := by
    have he : Even (1296 * z + 200) := ⟨648 * z + 100, by ring⟩
    calc collatzStep (1296 * z + 200) = (1296 * z + 200) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 100 := by omega
  have st11 : collatzStep (648 * z + 100) = 324 * z + 50 := by
    have he : Even (648 * z + 100) := ⟨324 * z + 50, by ring⟩
    calc collatzStep (648 * z + 100) = (648 * z + 100) / 2 := by simp [collatzStep, he]
      _ = 324 * z + 50 := by omega
  have st12 : collatzStep (324 * z + 50) = 162 * z + 25 := by
    have he : Even (324 * z + 50) := ⟨162 * z + 25, by ring⟩
    calc collatzStep (324 * z + 50) = (324 * z + 50) / 2 := by simp [collatzStep, he]
      _ = 162 * z + 25 := by omega
  have hit : collatzStep^[12] (fam (1024 * z + 157)) = 162 * z + 25 := by
    have f0 : fam (1024 * z + 157) = 3072 * z + 473 := by
      change 2 + 3 * (1024 * z + 157) = 3072 * z + 473
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12]
  exact descends_of_odd_hit (1024 * z + 157) (162 * z + 25) 12 (by omega) (by omega) hit

lemma descent_mod1024_195 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 195 ∧ collatzStep^[t'] (fam (1024 * z + 195)) = fam j := by
  have st1 : collatzStep (3072 * z + 587) = 9216 * z + 1762 := by
    have ho : ¬ Even (3072 * z + 587) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 587) = 3 * (3072 * z + 587) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 1762 := by ring
  have st2 : collatzStep (9216 * z + 1762) = 4608 * z + 881 := by
    have he : Even (9216 * z + 1762) := ⟨4608 * z + 881, by ring⟩
    calc collatzStep (9216 * z + 1762) = (9216 * z + 1762) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 881 := by omega
  have st3 : collatzStep (4608 * z + 881) = 13824 * z + 2644 := by
    have ho : ¬ Even (4608 * z + 881) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 881) = 3 * (4608 * z + 881) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 2644 := by ring
  have st4 : collatzStep (13824 * z + 2644) = 6912 * z + 1322 := by
    have he : Even (13824 * z + 2644) := ⟨6912 * z + 1322, by ring⟩
    calc collatzStep (13824 * z + 2644) = (13824 * z + 2644) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 1322 := by omega
  have st5 : collatzStep (6912 * z + 1322) = 3456 * z + 661 := by
    have he : Even (6912 * z + 1322) := ⟨3456 * z + 661, by ring⟩
    calc collatzStep (6912 * z + 1322) = (6912 * z + 1322) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 661 := by omega
  have st6 : collatzStep (3456 * z + 661) = 10368 * z + 1984 := by
    have ho : ¬ Even (3456 * z + 661) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3456 * z + 661) = 3 * (3456 * z + 661) + 1 := by simp [collatzStep, ho]
      _ = 10368 * z + 1984 := by ring
  have st7 : collatzStep (10368 * z + 1984) = 5184 * z + 992 := by
    have he : Even (10368 * z + 1984) := ⟨5184 * z + 992, by ring⟩
    calc collatzStep (10368 * z + 1984) = (10368 * z + 1984) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 992 := by omega
  have st8 : collatzStep (5184 * z + 992) = 2592 * z + 496 := by
    have he : Even (5184 * z + 992) := ⟨2592 * z + 496, by ring⟩
    calc collatzStep (5184 * z + 992) = (5184 * z + 992) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 496 := by omega
  have st9 : collatzStep (2592 * z + 496) = 1296 * z + 248 := by
    have he : Even (2592 * z + 496) := ⟨1296 * z + 248, by ring⟩
    calc collatzStep (2592 * z + 496) = (2592 * z + 496) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 248 := by omega
  have st10 : collatzStep (1296 * z + 248) = 648 * z + 124 := by
    have he : Even (1296 * z + 248) := ⟨648 * z + 124, by ring⟩
    calc collatzStep (1296 * z + 248) = (1296 * z + 248) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 124 := by omega
  have st11 : collatzStep (648 * z + 124) = 324 * z + 62 := by
    have he : Even (648 * z + 124) := ⟨324 * z + 62, by ring⟩
    calc collatzStep (648 * z + 124) = (648 * z + 124) / 2 := by simp [collatzStep, he]
      _ = 324 * z + 62 := by omega
  have st12 : collatzStep (324 * z + 62) = 162 * z + 31 := by
    have he : Even (324 * z + 62) := ⟨162 * z + 31, by ring⟩
    calc collatzStep (324 * z + 62) = (324 * z + 62) / 2 := by simp [collatzStep, he]
      _ = 162 * z + 31 := by omega
  have hit : collatzStep^[12] (fam (1024 * z + 195)) = 162 * z + 31 := by
    have f0 : fam (1024 * z + 195) = 3072 * z + 587 := by
      change 2 + 3 * (1024 * z + 195) = 3072 * z + 587
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12]
  exact descends_of_odd_hit (1024 * z + 195) (162 * z + 31) 12 (by omega) (by omega) hit

lemma descent_mod1024_237 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 237 ∧ collatzStep^[t'] (fam (1024 * z + 237)) = fam j := by
  have st1 : collatzStep (3072 * z + 713) = 9216 * z + 2140 := by
    have ho : ¬ Even (3072 * z + 713) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 713) = 3 * (3072 * z + 713) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 2140 := by ring
  have st2 : collatzStep (9216 * z + 2140) = 4608 * z + 1070 := by
    have he : Even (9216 * z + 2140) := ⟨4608 * z + 1070, by ring⟩
    calc collatzStep (9216 * z + 2140) = (9216 * z + 2140) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 1070 := by omega
  have st3 : collatzStep (4608 * z + 1070) = 2304 * z + 535 := by
    have he : Even (4608 * z + 1070) := ⟨2304 * z + 535, by ring⟩
    calc collatzStep (4608 * z + 1070) = (4608 * z + 1070) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 535 := by omega
  have st4 : collatzStep (2304 * z + 535) = 6912 * z + 1606 := by
    have ho : ¬ Even (2304 * z + 535) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2304 * z + 535) = 3 * (2304 * z + 535) + 1 := by simp [collatzStep, ho]
      _ = 6912 * z + 1606 := by ring
  have st5 : collatzStep (6912 * z + 1606) = 3456 * z + 803 := by
    have he : Even (6912 * z + 1606) := ⟨3456 * z + 803, by ring⟩
    calc collatzStep (6912 * z + 1606) = (6912 * z + 1606) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 803 := by omega
  have st6 : collatzStep (3456 * z + 803) = 10368 * z + 2410 := by
    have ho : ¬ Even (3456 * z + 803) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3456 * z + 803) = 3 * (3456 * z + 803) + 1 := by simp [collatzStep, ho]
      _ = 10368 * z + 2410 := by ring
  have st7 : collatzStep (10368 * z + 2410) = 5184 * z + 1205 := by
    have he : Even (10368 * z + 2410) := ⟨5184 * z + 1205, by ring⟩
    calc collatzStep (10368 * z + 2410) = (10368 * z + 2410) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 1205 := by omega
  have st8 : collatzStep (5184 * z + 1205) = 15552 * z + 3616 := by
    have ho : ¬ Even (5184 * z + 1205) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (5184 * z + 1205) = 3 * (5184 * z + 1205) + 1 := by simp [collatzStep, ho]
      _ = 15552 * z + 3616 := by ring
  have st9 : collatzStep (15552 * z + 3616) = 7776 * z + 1808 := by
    have he : Even (15552 * z + 3616) := ⟨7776 * z + 1808, by ring⟩
    calc collatzStep (15552 * z + 3616) = (15552 * z + 3616) / 2 := by simp [collatzStep, he]
      _ = 7776 * z + 1808 := by omega
  have st10 : collatzStep (7776 * z + 1808) = 3888 * z + 904 := by
    have he : Even (7776 * z + 1808) := ⟨3888 * z + 904, by ring⟩
    calc collatzStep (7776 * z + 1808) = (7776 * z + 1808) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 904 := by omega
  have st11 : collatzStep (3888 * z + 904) = 1944 * z + 452 := by
    have he : Even (3888 * z + 904) := ⟨1944 * z + 452, by ring⟩
    calc collatzStep (3888 * z + 904) = (3888 * z + 904) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 452 := by omega
  have st12 : collatzStep (1944 * z + 452) = 972 * z + 226 := by
    have he : Even (1944 * z + 452) := ⟨972 * z + 226, by ring⟩
    calc collatzStep (1944 * z + 452) = (1944 * z + 452) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 226 := by omega
  have st13 : collatzStep (972 * z + 226) = 486 * z + 113 := by
    have he : Even (972 * z + 226) := ⟨486 * z + 113, by ring⟩
    calc collatzStep (972 * z + 226) = (972 * z + 226) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 113 := by omega
  have hit : collatzStep^[13] (fam (1024 * z + 237)) = 486 * z + 113 := by
    have f0 : fam (1024 * z + 237) = 3072 * z + 713 := by
      change 2 + 3 * (1024 * z + 237) = 3072 * z + 713
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13]
  exact descends_of_odd_hit (1024 * z + 237) (486 * z + 113) 13 (by omega) (by omega) hit

lemma descent_mod1024_275 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 275 ∧ collatzStep^[t'] (fam (1024 * z + 275)) = fam j := by
  have st1 : collatzStep (3072 * z + 827) = 9216 * z + 2482 := by
    have ho : ¬ Even (3072 * z + 827) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 827) = 3 * (3072 * z + 827) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 2482 := by ring
  have st2 : collatzStep (9216 * z + 2482) = 4608 * z + 1241 := by
    have he : Even (9216 * z + 2482) := ⟨4608 * z + 1241, by ring⟩
    calc collatzStep (9216 * z + 2482) = (9216 * z + 2482) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 1241 := by omega
  have st3 : collatzStep (4608 * z + 1241) = 13824 * z + 3724 := by
    have ho : ¬ Even (4608 * z + 1241) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 1241) = 3 * (4608 * z + 1241) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 3724 := by ring
  have st4 : collatzStep (13824 * z + 3724) = 6912 * z + 1862 := by
    have he : Even (13824 * z + 3724) := ⟨6912 * z + 1862, by ring⟩
    calc collatzStep (13824 * z + 3724) = (13824 * z + 3724) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 1862 := by omega
  have st5 : collatzStep (6912 * z + 1862) = 3456 * z + 931 := by
    have he : Even (6912 * z + 1862) := ⟨3456 * z + 931, by ring⟩
    calc collatzStep (6912 * z + 1862) = (6912 * z + 1862) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 931 := by omega
  have st6 : collatzStep (3456 * z + 931) = 10368 * z + 2794 := by
    have ho : ¬ Even (3456 * z + 931) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3456 * z + 931) = 3 * (3456 * z + 931) + 1 := by simp [collatzStep, ho]
      _ = 10368 * z + 2794 := by ring
  have st7 : collatzStep (10368 * z + 2794) = 5184 * z + 1397 := by
    have he : Even (10368 * z + 2794) := ⟨5184 * z + 1397, by ring⟩
    calc collatzStep (10368 * z + 2794) = (10368 * z + 2794) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 1397 := by omega
  have st8 : collatzStep (5184 * z + 1397) = 15552 * z + 4192 := by
    have ho : ¬ Even (5184 * z + 1397) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (5184 * z + 1397) = 3 * (5184 * z + 1397) + 1 := by simp [collatzStep, ho]
      _ = 15552 * z + 4192 := by ring
  have st9 : collatzStep (15552 * z + 4192) = 7776 * z + 2096 := by
    have he : Even (15552 * z + 4192) := ⟨7776 * z + 2096, by ring⟩
    calc collatzStep (15552 * z + 4192) = (15552 * z + 4192) / 2 := by simp [collatzStep, he]
      _ = 7776 * z + 2096 := by omega
  have st10 : collatzStep (7776 * z + 2096) = 3888 * z + 1048 := by
    have he : Even (7776 * z + 2096) := ⟨3888 * z + 1048, by ring⟩
    calc collatzStep (7776 * z + 2096) = (7776 * z + 2096) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 1048 := by omega
  have st11 : collatzStep (3888 * z + 1048) = 1944 * z + 524 := by
    have he : Even (3888 * z + 1048) := ⟨1944 * z + 524, by ring⟩
    calc collatzStep (3888 * z + 1048) = (3888 * z + 1048) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 524 := by omega
  have st12 : collatzStep (1944 * z + 524) = 972 * z + 262 := by
    have he : Even (1944 * z + 524) := ⟨972 * z + 262, by ring⟩
    calc collatzStep (1944 * z + 524) = (1944 * z + 524) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 262 := by omega
  have st13 : collatzStep (972 * z + 262) = 486 * z + 131 := by
    have he : Even (972 * z + 262) := ⟨486 * z + 131, by ring⟩
    calc collatzStep (972 * z + 262) = (972 * z + 262) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 131 := by omega
  have hit : collatzStep^[13] (fam (1024 * z + 275)) = 486 * z + 131 := by
    have f0 : fam (1024 * z + 275) = 3072 * z + 827 := by
      change 2 + 3 * (1024 * z + 275) = 3072 * z + 827
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13]
  exact descends_of_odd_hit (1024 * z + 275) (486 * z + 131) 13 (by omega) (by omega) hit

lemma descent_mod1024_317 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 317 ∧ collatzStep^[t'] (fam (1024 * z + 317)) = fam j := by
  have st1 : collatzStep (3072 * z + 953) = 9216 * z + 2860 := by
    have ho : ¬ Even (3072 * z + 953) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 953) = 3 * (3072 * z + 953) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 2860 := by ring
  have st2 : collatzStep (9216 * z + 2860) = 4608 * z + 1430 := by
    have he : Even (9216 * z + 2860) := ⟨4608 * z + 1430, by ring⟩
    calc collatzStep (9216 * z + 2860) = (9216 * z + 2860) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 1430 := by omega
  have st3 : collatzStep (4608 * z + 1430) = 2304 * z + 715 := by
    have he : Even (4608 * z + 1430) := ⟨2304 * z + 715, by ring⟩
    calc collatzStep (4608 * z + 1430) = (4608 * z + 1430) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 715 := by omega
  have st4 : collatzStep (2304 * z + 715) = 6912 * z + 2146 := by
    have ho : ¬ Even (2304 * z + 715) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2304 * z + 715) = 3 * (2304 * z + 715) + 1 := by simp [collatzStep, ho]
      _ = 6912 * z + 2146 := by ring
  have st5 : collatzStep (6912 * z + 2146) = 3456 * z + 1073 := by
    have he : Even (6912 * z + 2146) := ⟨3456 * z + 1073, by ring⟩
    calc collatzStep (6912 * z + 2146) = (6912 * z + 2146) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 1073 := by omega
  have st6 : collatzStep (3456 * z + 1073) = 10368 * z + 3220 := by
    have ho : ¬ Even (3456 * z + 1073) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3456 * z + 1073) = 3 * (3456 * z + 1073) + 1 := by simp [collatzStep, ho]
      _ = 10368 * z + 3220 := by ring
  have st7 : collatzStep (10368 * z + 3220) = 5184 * z + 1610 := by
    have he : Even (10368 * z + 3220) := ⟨5184 * z + 1610, by ring⟩
    calc collatzStep (10368 * z + 3220) = (10368 * z + 3220) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 1610 := by omega
  have st8 : collatzStep (5184 * z + 1610) = 2592 * z + 805 := by
    have he : Even (5184 * z + 1610) := ⟨2592 * z + 805, by ring⟩
    calc collatzStep (5184 * z + 1610) = (5184 * z + 1610) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 805 := by omega
  have st9 : collatzStep (2592 * z + 805) = 7776 * z + 2416 := by
    have ho : ¬ Even (2592 * z + 805) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2592 * z + 805) = 3 * (2592 * z + 805) + 1 := by simp [collatzStep, ho]
      _ = 7776 * z + 2416 := by ring
  have st10 : collatzStep (7776 * z + 2416) = 3888 * z + 1208 := by
    have he : Even (7776 * z + 2416) := ⟨3888 * z + 1208, by ring⟩
    calc collatzStep (7776 * z + 2416) = (7776 * z + 2416) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 1208 := by omega
  have st11 : collatzStep (3888 * z + 1208) = 1944 * z + 604 := by
    have he : Even (3888 * z + 1208) := ⟨1944 * z + 604, by ring⟩
    calc collatzStep (3888 * z + 1208) = (3888 * z + 1208) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 604 := by omega
  have st12 : collatzStep (1944 * z + 604) = 972 * z + 302 := by
    have he : Even (1944 * z + 604) := ⟨972 * z + 302, by ring⟩
    calc collatzStep (1944 * z + 604) = (1944 * z + 604) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 302 := by omega
  have st13 : collatzStep (972 * z + 302) = 486 * z + 151 := by
    have he : Even (972 * z + 302) := ⟨486 * z + 151, by ring⟩
    calc collatzStep (972 * z + 302) = (972 * z + 302) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 151 := by omega
  have hit : collatzStep^[13] (fam (1024 * z + 317)) = 486 * z + 151 := by
    have f0 : fam (1024 * z + 317) = 3072 * z + 953 := by
      change 2 + 3 * (1024 * z + 317) = 3072 * z + 953
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13]
  exact descends_of_odd_hit (1024 * z + 317) (486 * z + 151) 13 (by omega) (by omega) hit

lemma descent_mod1024_355 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 355 ∧ collatzStep^[t'] (fam (1024 * z + 355)) = fam j := by
  have st1 : collatzStep (3072 * z + 1067) = 9216 * z + 3202 := by
    have ho : ¬ Even (3072 * z + 1067) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 1067) = 3 * (3072 * z + 1067) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 3202 := by ring
  have st2 : collatzStep (9216 * z + 3202) = 4608 * z + 1601 := by
    have he : Even (9216 * z + 3202) := ⟨4608 * z + 1601, by ring⟩
    calc collatzStep (9216 * z + 3202) = (9216 * z + 3202) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 1601 := by omega
  have st3 : collatzStep (4608 * z + 1601) = 13824 * z + 4804 := by
    have ho : ¬ Even (4608 * z + 1601) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 1601) = 3 * (4608 * z + 1601) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 4804 := by ring
  have st4 : collatzStep (13824 * z + 4804) = 6912 * z + 2402 := by
    have he : Even (13824 * z + 4804) := ⟨6912 * z + 2402, by ring⟩
    calc collatzStep (13824 * z + 4804) = (13824 * z + 4804) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 2402 := by omega
  have st5 : collatzStep (6912 * z + 2402) = 3456 * z + 1201 := by
    have he : Even (6912 * z + 2402) := ⟨3456 * z + 1201, by ring⟩
    calc collatzStep (6912 * z + 2402) = (6912 * z + 2402) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 1201 := by omega
  have st6 : collatzStep (3456 * z + 1201) = 10368 * z + 3604 := by
    have ho : ¬ Even (3456 * z + 1201) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3456 * z + 1201) = 3 * (3456 * z + 1201) + 1 := by simp [collatzStep, ho]
      _ = 10368 * z + 3604 := by ring
  have st7 : collatzStep (10368 * z + 3604) = 5184 * z + 1802 := by
    have he : Even (10368 * z + 3604) := ⟨5184 * z + 1802, by ring⟩
    calc collatzStep (10368 * z + 3604) = (10368 * z + 3604) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 1802 := by omega
  have st8 : collatzStep (5184 * z + 1802) = 2592 * z + 901 := by
    have he : Even (5184 * z + 1802) := ⟨2592 * z + 901, by ring⟩
    calc collatzStep (5184 * z + 1802) = (5184 * z + 1802) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 901 := by omega
  have st9 : collatzStep (2592 * z + 901) = 7776 * z + 2704 := by
    have ho : ¬ Even (2592 * z + 901) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2592 * z + 901) = 3 * (2592 * z + 901) + 1 := by simp [collatzStep, ho]
      _ = 7776 * z + 2704 := by ring
  have st10 : collatzStep (7776 * z + 2704) = 3888 * z + 1352 := by
    have he : Even (7776 * z + 2704) := ⟨3888 * z + 1352, by ring⟩
    calc collatzStep (7776 * z + 2704) = (7776 * z + 2704) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 1352 := by omega
  have st11 : collatzStep (3888 * z + 1352) = 1944 * z + 676 := by
    have he : Even (3888 * z + 1352) := ⟨1944 * z + 676, by ring⟩
    calc collatzStep (3888 * z + 1352) = (3888 * z + 1352) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 676 := by omega
  have st12 : collatzStep (1944 * z + 676) = 972 * z + 338 := by
    have he : Even (1944 * z + 676) := ⟨972 * z + 338, by ring⟩
    calc collatzStep (1944 * z + 676) = (1944 * z + 676) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 338 := by omega
  have st13 : collatzStep (972 * z + 338) = 486 * z + 169 := by
    have he : Even (972 * z + 338) := ⟨486 * z + 169, by ring⟩
    calc collatzStep (972 * z + 338) = (972 * z + 338) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 169 := by omega
  have hit : collatzStep^[13] (fam (1024 * z + 355)) = 486 * z + 169 := by
    have f0 : fam (1024 * z + 355) = 3072 * z + 1067 := by
      change 2 + 3 * (1024 * z + 355) = 3072 * z + 1067
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13]
  exact descends_of_odd_hit (1024 * z + 355) (486 * z + 169) 13 (by omega) (by omega) hit

lemma descent_mod1024_407 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 407 ∧ collatzStep^[t'] (fam (1024 * z + 407)) = fam j := by
  have st1 : collatzStep (3072 * z + 1223) = 9216 * z + 3670 := by
    have ho : ¬ Even (3072 * z + 1223) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 1223) = 3 * (3072 * z + 1223) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 3670 := by ring
  have st2 : collatzStep (9216 * z + 3670) = 4608 * z + 1835 := by
    have he : Even (9216 * z + 3670) := ⟨4608 * z + 1835, by ring⟩
    calc collatzStep (9216 * z + 3670) = (9216 * z + 3670) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 1835 := by omega
  have st3 : collatzStep (4608 * z + 1835) = 13824 * z + 5506 := by
    have ho : ¬ Even (4608 * z + 1835) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 1835) = 3 * (4608 * z + 1835) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 5506 := by ring
  have st4 : collatzStep (13824 * z + 5506) = 6912 * z + 2753 := by
    have he : Even (13824 * z + 5506) := ⟨6912 * z + 2753, by ring⟩
    calc collatzStep (13824 * z + 5506) = (13824 * z + 5506) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 2753 := by omega
  have st5 : collatzStep (6912 * z + 2753) = 20736 * z + 8260 := by
    have ho : ¬ Even (6912 * z + 2753) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (6912 * z + 2753) = 3 * (6912 * z + 2753) + 1 := by simp [collatzStep, ho]
      _ = 20736 * z + 8260 := by ring
  have st6 : collatzStep (20736 * z + 8260) = 10368 * z + 4130 := by
    have he : Even (20736 * z + 8260) := ⟨10368 * z + 4130, by ring⟩
    calc collatzStep (20736 * z + 8260) = (20736 * z + 8260) / 2 := by simp [collatzStep, he]
      _ = 10368 * z + 4130 := by omega
  have st7 : collatzStep (10368 * z + 4130) = 5184 * z + 2065 := by
    have he : Even (10368 * z + 4130) := ⟨5184 * z + 2065, by ring⟩
    calc collatzStep (10368 * z + 4130) = (10368 * z + 4130) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 2065 := by omega
  have st8 : collatzStep (5184 * z + 2065) = 15552 * z + 6196 := by
    have ho : ¬ Even (5184 * z + 2065) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (5184 * z + 2065) = 3 * (5184 * z + 2065) + 1 := by simp [collatzStep, ho]
      _ = 15552 * z + 6196 := by ring
  have st9 : collatzStep (15552 * z + 6196) = 7776 * z + 3098 := by
    have he : Even (15552 * z + 6196) := ⟨7776 * z + 3098, by ring⟩
    calc collatzStep (15552 * z + 6196) = (15552 * z + 6196) / 2 := by simp [collatzStep, he]
      _ = 7776 * z + 3098 := by omega
  have st10 : collatzStep (7776 * z + 3098) = 3888 * z + 1549 := by
    have he : Even (7776 * z + 3098) := ⟨3888 * z + 1549, by ring⟩
    calc collatzStep (7776 * z + 3098) = (7776 * z + 3098) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 1549 := by omega
  have st11 : collatzStep (3888 * z + 1549) = 11664 * z + 4648 := by
    have ho : ¬ Even (3888 * z + 1549) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3888 * z + 1549) = 3 * (3888 * z + 1549) + 1 := by simp [collatzStep, ho]
      _ = 11664 * z + 4648 := by ring
  have st12 : collatzStep (11664 * z + 4648) = 5832 * z + 2324 := by
    have he : Even (11664 * z + 4648) := ⟨5832 * z + 2324, by ring⟩
    calc collatzStep (11664 * z + 4648) = (11664 * z + 4648) / 2 := by simp [collatzStep, he]
      _ = 5832 * z + 2324 := by omega
  have st13 : collatzStep (5832 * z + 2324) = 2916 * z + 1162 := by
    have he : Even (5832 * z + 2324) := ⟨2916 * z + 1162, by ring⟩
    calc collatzStep (5832 * z + 2324) = (5832 * z + 2324) / 2 := by simp [collatzStep, he]
      _ = 2916 * z + 1162 := by omega
  have st14 : collatzStep (2916 * z + 1162) = 1458 * z + 581 := by
    have he : Even (2916 * z + 1162) := ⟨1458 * z + 581, by ring⟩
    calc collatzStep (2916 * z + 1162) = (2916 * z + 1162) / 2 := by simp [collatzStep, he]
      _ = 1458 * z + 581 := by omega
  have hit : collatzStep^[14] (fam (1024 * z + 407)) = 1458 * z + 581 := by
    have f0 : fam (1024 * z + 407) = 3072 * z + 1223 := by
      change 2 + 3 * (1024 * z + 407) = 3072 * z + 1223
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13, st14]
  exact descends_of_odd_hit (1024 * z + 407) (1458 * z + 581) 14 (by omega) (by omega) hit

lemma descent_mod1024_431 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 431 ∧ collatzStep^[t'] (fam (1024 * z + 431)) = fam j := by
  have st1 : collatzStep (3072 * z + 1295) = 9216 * z + 3886 := by
    have ho : ¬ Even (3072 * z + 1295) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 1295) = 3 * (3072 * z + 1295) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 3886 := by ring
  have st2 : collatzStep (9216 * z + 3886) = 4608 * z + 1943 := by
    have he : Even (9216 * z + 3886) := ⟨4608 * z + 1943, by ring⟩
    calc collatzStep (9216 * z + 3886) = (9216 * z + 3886) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 1943 := by omega
  have st3 : collatzStep (4608 * z + 1943) = 13824 * z + 5830 := by
    have ho : ¬ Even (4608 * z + 1943) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 1943) = 3 * (4608 * z + 1943) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 5830 := by ring
  have st4 : collatzStep (13824 * z + 5830) = 6912 * z + 2915 := by
    have he : Even (13824 * z + 5830) := ⟨6912 * z + 2915, by ring⟩
    calc collatzStep (13824 * z + 5830) = (13824 * z + 5830) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 2915 := by omega
  have st5 : collatzStep (6912 * z + 2915) = 20736 * z + 8746 := by
    have ho : ¬ Even (6912 * z + 2915) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (6912 * z + 2915) = 3 * (6912 * z + 2915) + 1 := by simp [collatzStep, ho]
      _ = 20736 * z + 8746 := by ring
  have st6 : collatzStep (20736 * z + 8746) = 10368 * z + 4373 := by
    have he : Even (20736 * z + 8746) := ⟨10368 * z + 4373, by ring⟩
    calc collatzStep (20736 * z + 8746) = (20736 * z + 8746) / 2 := by simp [collatzStep, he]
      _ = 10368 * z + 4373 := by omega
  have st7 : collatzStep (10368 * z + 4373) = 31104 * z + 13120 := by
    have ho : ¬ Even (10368 * z + 4373) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (10368 * z + 4373) = 3 * (10368 * z + 4373) + 1 := by simp [collatzStep, ho]
      _ = 31104 * z + 13120 := by ring
  have st8 : collatzStep (31104 * z + 13120) = 15552 * z + 6560 := by
    have he : Even (31104 * z + 13120) := ⟨15552 * z + 6560, by ring⟩
    calc collatzStep (31104 * z + 13120) = (31104 * z + 13120) / 2 := by simp [collatzStep, he]
      _ = 15552 * z + 6560 := by omega
  have st9 : collatzStep (15552 * z + 6560) = 7776 * z + 3280 := by
    have he : Even (15552 * z + 6560) := ⟨7776 * z + 3280, by ring⟩
    calc collatzStep (15552 * z + 6560) = (15552 * z + 6560) / 2 := by simp [collatzStep, he]
      _ = 7776 * z + 3280 := by omega
  have st10 : collatzStep (7776 * z + 3280) = 3888 * z + 1640 := by
    have he : Even (7776 * z + 3280) := ⟨3888 * z + 1640, by ring⟩
    calc collatzStep (7776 * z + 3280) = (7776 * z + 3280) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 1640 := by omega
  have st11 : collatzStep (3888 * z + 1640) = 1944 * z + 820 := by
    have he : Even (3888 * z + 1640) := ⟨1944 * z + 820, by ring⟩
    calc collatzStep (3888 * z + 1640) = (3888 * z + 1640) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 820 := by omega
  have st12 : collatzStep (1944 * z + 820) = 972 * z + 410 := by
    have he : Even (1944 * z + 820) := ⟨972 * z + 410, by ring⟩
    calc collatzStep (1944 * z + 820) = (1944 * z + 820) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 410 := by omega
  have st13 : collatzStep (972 * z + 410) = 486 * z + 205 := by
    have he : Even (972 * z + 410) := ⟨486 * z + 205, by ring⟩
    calc collatzStep (972 * z + 410) = (972 * z + 410) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 205 := by omega
  have hit : collatzStep^[13] (fam (1024 * z + 431)) = 486 * z + 205 := by
    have f0 : fam (1024 * z + 431) = 3072 * z + 1295 := by
      change 2 + 3 * (1024 * z + 431) = 3072 * z + 1295
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13]
  exact descends_of_odd_hit (1024 * z + 431) (486 * z + 205) 13 (by omega) (by omega) hit

lemma descent_mod1024_487 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 487 ∧ collatzStep^[t'] (fam (1024 * z + 487)) = fam j := by
  have st1 : collatzStep (3072 * z + 1463) = 9216 * z + 4390 := by
    have ho : ¬ Even (3072 * z + 1463) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 1463) = 3 * (3072 * z + 1463) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 4390 := by ring
  have st2 : collatzStep (9216 * z + 4390) = 4608 * z + 2195 := by
    have he : Even (9216 * z + 4390) := ⟨4608 * z + 2195, by ring⟩
    calc collatzStep (9216 * z + 4390) = (9216 * z + 4390) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 2195 := by omega
  have st3 : collatzStep (4608 * z + 2195) = 13824 * z + 6586 := by
    have ho : ¬ Even (4608 * z + 2195) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 2195) = 3 * (4608 * z + 2195) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 6586 := by ring
  have st4 : collatzStep (13824 * z + 6586) = 6912 * z + 3293 := by
    have he : Even (13824 * z + 6586) := ⟨6912 * z + 3293, by ring⟩
    calc collatzStep (13824 * z + 6586) = (13824 * z + 6586) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 3293 := by omega
  have st5 : collatzStep (6912 * z + 3293) = 20736 * z + 9880 := by
    have ho : ¬ Even (6912 * z + 3293) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (6912 * z + 3293) = 3 * (6912 * z + 3293) + 1 := by simp [collatzStep, ho]
      _ = 20736 * z + 9880 := by ring
  have st6 : collatzStep (20736 * z + 9880) = 10368 * z + 4940 := by
    have he : Even (20736 * z + 9880) := ⟨10368 * z + 4940, by ring⟩
    calc collatzStep (20736 * z + 9880) = (20736 * z + 9880) / 2 := by simp [collatzStep, he]
      _ = 10368 * z + 4940 := by omega
  have st7 : collatzStep (10368 * z + 4940) = 5184 * z + 2470 := by
    have he : Even (10368 * z + 4940) := ⟨5184 * z + 2470, by ring⟩
    calc collatzStep (10368 * z + 4940) = (10368 * z + 4940) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 2470 := by omega
  have st8 : collatzStep (5184 * z + 2470) = 2592 * z + 1235 := by
    have he : Even (5184 * z + 2470) := ⟨2592 * z + 1235, by ring⟩
    calc collatzStep (5184 * z + 2470) = (5184 * z + 2470) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 1235 := by omega
  have st9 : collatzStep (2592 * z + 1235) = 7776 * z + 3706 := by
    have ho : ¬ Even (2592 * z + 1235) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2592 * z + 1235) = 3 * (2592 * z + 1235) + 1 := by simp [collatzStep, ho]
      _ = 7776 * z + 3706 := by ring
  have st10 : collatzStep (7776 * z + 3706) = 3888 * z + 1853 := by
    have he : Even (7776 * z + 3706) := ⟨3888 * z + 1853, by ring⟩
    calc collatzStep (7776 * z + 3706) = (7776 * z + 3706) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 1853 := by omega
  have st11 : collatzStep (3888 * z + 1853) = 11664 * z + 5560 := by
    have ho : ¬ Even (3888 * z + 1853) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3888 * z + 1853) = 3 * (3888 * z + 1853) + 1 := by simp [collatzStep, ho]
      _ = 11664 * z + 5560 := by ring
  have st12 : collatzStep (11664 * z + 5560) = 5832 * z + 2780 := by
    have he : Even (11664 * z + 5560) := ⟨5832 * z + 2780, by ring⟩
    calc collatzStep (11664 * z + 5560) = (11664 * z + 5560) / 2 := by simp [collatzStep, he]
      _ = 5832 * z + 2780 := by omega
  have st13 : collatzStep (5832 * z + 2780) = 2916 * z + 1390 := by
    have he : Even (5832 * z + 2780) := ⟨2916 * z + 1390, by ring⟩
    calc collatzStep (5832 * z + 2780) = (5832 * z + 2780) / 2 := by simp [collatzStep, he]
      _ = 2916 * z + 1390 := by omega
  have st14 : collatzStep (2916 * z + 1390) = 1458 * z + 695 := by
    have he : Even (2916 * z + 1390) := ⟨1458 * z + 695, by ring⟩
    calc collatzStep (2916 * z + 1390) = (2916 * z + 1390) / 2 := by simp [collatzStep, he]
      _ = 1458 * z + 695 := by omega
  have hit : collatzStep^[14] (fam (1024 * z + 487)) = 1458 * z + 695 := by
    have f0 : fam (1024 * z + 487) = 3072 * z + 1463 := by
      change 2 + 3 * (1024 * z + 487) = 3072 * z + 1463
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13, st14]
  exact descends_of_odd_hit (1024 * z + 487) (1458 * z + 695) 14 (by omega) (by omega) hit

lemma descent_mod1024_549 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 549 ∧ collatzStep^[t'] (fam (1024 * z + 549)) = fam j := by
  have st1 : collatzStep (3072 * z + 1649) = 9216 * z + 4948 := by
    have ho : ¬ Even (3072 * z + 1649) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 1649) = 3 * (3072 * z + 1649) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 4948 := by ring
  have st2 : collatzStep (9216 * z + 4948) = 4608 * z + 2474 := by
    have he : Even (9216 * z + 4948) := ⟨4608 * z + 2474, by ring⟩
    calc collatzStep (9216 * z + 4948) = (9216 * z + 4948) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 2474 := by omega
  have st3 : collatzStep (4608 * z + 2474) = 2304 * z + 1237 := by
    have he : Even (4608 * z + 2474) := ⟨2304 * z + 1237, by ring⟩
    calc collatzStep (4608 * z + 2474) = (4608 * z + 2474) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 1237 := by omega
  have st4 : collatzStep (2304 * z + 1237) = 6912 * z + 3712 := by
    have ho : ¬ Even (2304 * z + 1237) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2304 * z + 1237) = 3 * (2304 * z + 1237) + 1 := by simp [collatzStep, ho]
      _ = 6912 * z + 3712 := by ring
  have st5 : collatzStep (6912 * z + 3712) = 3456 * z + 1856 := by
    have he : Even (6912 * z + 3712) := ⟨3456 * z + 1856, by ring⟩
    calc collatzStep (6912 * z + 3712) = (6912 * z + 3712) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 1856 := by omega
  have st6 : collatzStep (3456 * z + 1856) = 1728 * z + 928 := by
    have he : Even (3456 * z + 1856) := ⟨1728 * z + 928, by ring⟩
    calc collatzStep (3456 * z + 1856) = (3456 * z + 1856) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 928 := by omega
  have st7 : collatzStep (1728 * z + 928) = 864 * z + 464 := by
    have he : Even (1728 * z + 928) := ⟨864 * z + 464, by ring⟩
    calc collatzStep (1728 * z + 928) = (1728 * z + 928) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 464 := by omega
  have st8 : collatzStep (864 * z + 464) = 432 * z + 232 := by
    have he : Even (864 * z + 464) := ⟨432 * z + 232, by ring⟩
    calc collatzStep (864 * z + 464) = (864 * z + 464) / 2 := by simp [collatzStep, he]
      _ = 432 * z + 232 := by omega
  have st9 : collatzStep (432 * z + 232) = 216 * z + 116 := by
    have he : Even (432 * z + 232) := ⟨216 * z + 116, by ring⟩
    calc collatzStep (432 * z + 232) = (432 * z + 232) / 2 := by simp [collatzStep, he]
      _ = 216 * z + 116 := by omega
  have st10 : collatzStep (216 * z + 116) = 108 * z + 58 := by
    have he : Even (216 * z + 116) := ⟨108 * z + 58, by ring⟩
    calc collatzStep (216 * z + 116) = (216 * z + 116) / 2 := by simp [collatzStep, he]
      _ = 108 * z + 58 := by omega
  have st11 : collatzStep (108 * z + 58) = 54 * z + 29 := by
    have he : Even (108 * z + 58) := ⟨54 * z + 29, by ring⟩
    calc collatzStep (108 * z + 58) = (108 * z + 58) / 2 := by simp [collatzStep, he]
      _ = 54 * z + 29 := by omega
  have hit : collatzStep^[11] (fam (1024 * z + 549)) = 54 * z + 29 := by
    have f0 : fam (1024 * z + 549) = 3072 * z + 1649 := by
      change 2 + 3 * (1024 * z + 549) = 3072 * z + 1649
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11]
  exact descends_of_odd_hit (1024 * z + 549) (54 * z + 29) 11 (by omega) (by omega) hit

lemma descent_mod1024_587 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 587 ∧ collatzStep^[t'] (fam (1024 * z + 587)) = fam j := by
  have st1 : collatzStep (3072 * z + 1763) = 9216 * z + 5290 := by
    have ho : ¬ Even (3072 * z + 1763) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 1763) = 3 * (3072 * z + 1763) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 5290 := by ring
  have st2 : collatzStep (9216 * z + 5290) = 4608 * z + 2645 := by
    have he : Even (9216 * z + 5290) := ⟨4608 * z + 2645, by ring⟩
    calc collatzStep (9216 * z + 5290) = (9216 * z + 5290) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 2645 := by omega
  have st3 : collatzStep (4608 * z + 2645) = 13824 * z + 7936 := by
    have ho : ¬ Even (4608 * z + 2645) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 2645) = 3 * (4608 * z + 2645) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 7936 := by ring
  have st4 : collatzStep (13824 * z + 7936) = 6912 * z + 3968 := by
    have he : Even (13824 * z + 7936) := ⟨6912 * z + 3968, by ring⟩
    calc collatzStep (13824 * z + 7936) = (13824 * z + 7936) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 3968 := by omega
  have st5 : collatzStep (6912 * z + 3968) = 3456 * z + 1984 := by
    have he : Even (6912 * z + 3968) := ⟨3456 * z + 1984, by ring⟩
    calc collatzStep (6912 * z + 3968) = (6912 * z + 3968) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 1984 := by omega
  have st6 : collatzStep (3456 * z + 1984) = 1728 * z + 992 := by
    have he : Even (3456 * z + 1984) := ⟨1728 * z + 992, by ring⟩
    calc collatzStep (3456 * z + 1984) = (3456 * z + 1984) / 2 := by simp [collatzStep, he]
      _ = 1728 * z + 992 := by omega
  have st7 : collatzStep (1728 * z + 992) = 864 * z + 496 := by
    have he : Even (1728 * z + 992) := ⟨864 * z + 496, by ring⟩
    calc collatzStep (1728 * z + 992) = (1728 * z + 992) / 2 := by simp [collatzStep, he]
      _ = 864 * z + 496 := by omega
  have st8 : collatzStep (864 * z + 496) = 432 * z + 248 := by
    have he : Even (864 * z + 496) := ⟨432 * z + 248, by ring⟩
    calc collatzStep (864 * z + 496) = (864 * z + 496) / 2 := by simp [collatzStep, he]
      _ = 432 * z + 248 := by omega
  have st9 : collatzStep (432 * z + 248) = 216 * z + 124 := by
    have he : Even (432 * z + 248) := ⟨216 * z + 124, by ring⟩
    calc collatzStep (432 * z + 248) = (432 * z + 248) / 2 := by simp [collatzStep, he]
      _ = 216 * z + 124 := by omega
  have st10 : collatzStep (216 * z + 124) = 108 * z + 62 := by
    have he : Even (216 * z + 124) := ⟨108 * z + 62, by ring⟩
    calc collatzStep (216 * z + 124) = (216 * z + 124) / 2 := by simp [collatzStep, he]
      _ = 108 * z + 62 := by omega
  have st11 : collatzStep (108 * z + 62) = 54 * z + 31 := by
    have he : Even (108 * z + 62) := ⟨54 * z + 31, by ring⟩
    calc collatzStep (108 * z + 62) = (108 * z + 62) / 2 := by simp [collatzStep, he]
      _ = 54 * z + 31 := by omega
  have hit : collatzStep^[11] (fam (1024 * z + 587)) = 54 * z + 31 := by
    have f0 : fam (1024 * z + 587) = 3072 * z + 1763 := by
      change 2 + 3 * (1024 * z + 587) = 3072 * z + 1763
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11]
  exact descends_of_odd_hit (1024 * z + 587) (54 * z + 31) 11 (by omega) (by omega) hit

lemma descent_mod1024_685 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 685 ∧ collatzStep^[t'] (fam (1024 * z + 685)) = fam j := by
  have st1 : collatzStep (3072 * z + 2057) = 9216 * z + 6172 := by
    have ho : ¬ Even (3072 * z + 2057) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 2057) = 3 * (3072 * z + 2057) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 6172 := by ring
  have st2 : collatzStep (9216 * z + 6172) = 4608 * z + 3086 := by
    have he : Even (9216 * z + 6172) := ⟨4608 * z + 3086, by ring⟩
    calc collatzStep (9216 * z + 6172) = (9216 * z + 6172) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 3086 := by omega
  have st3 : collatzStep (4608 * z + 3086) = 2304 * z + 1543 := by
    have he : Even (4608 * z + 3086) := ⟨2304 * z + 1543, by ring⟩
    calc collatzStep (4608 * z + 3086) = (4608 * z + 3086) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 1543 := by omega
  have st4 : collatzStep (2304 * z + 1543) = 6912 * z + 4630 := by
    have ho : ¬ Even (2304 * z + 1543) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2304 * z + 1543) = 3 * (2304 * z + 1543) + 1 := by simp [collatzStep, ho]
      _ = 6912 * z + 4630 := by ring
  have st5 : collatzStep (6912 * z + 4630) = 3456 * z + 2315 := by
    have he : Even (6912 * z + 4630) := ⟨3456 * z + 2315, by ring⟩
    calc collatzStep (6912 * z + 4630) = (6912 * z + 4630) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 2315 := by omega
  have st6 : collatzStep (3456 * z + 2315) = 10368 * z + 6946 := by
    have ho : ¬ Even (3456 * z + 2315) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3456 * z + 2315) = 3 * (3456 * z + 2315) + 1 := by simp [collatzStep, ho]
      _ = 10368 * z + 6946 := by ring
  have st7 : collatzStep (10368 * z + 6946) = 5184 * z + 3473 := by
    have he : Even (10368 * z + 6946) := ⟨5184 * z + 3473, by ring⟩
    calc collatzStep (10368 * z + 6946) = (10368 * z + 6946) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 3473 := by omega
  have st8 : collatzStep (5184 * z + 3473) = 15552 * z + 10420 := by
    have ho : ¬ Even (5184 * z + 3473) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (5184 * z + 3473) = 3 * (5184 * z + 3473) + 1 := by simp [collatzStep, ho]
      _ = 15552 * z + 10420 := by ring
  have st9 : collatzStep (15552 * z + 10420) = 7776 * z + 5210 := by
    have he : Even (15552 * z + 10420) := ⟨7776 * z + 5210, by ring⟩
    calc collatzStep (15552 * z + 10420) = (15552 * z + 10420) / 2 := by simp [collatzStep, he]
      _ = 7776 * z + 5210 := by omega
  have st10 : collatzStep (7776 * z + 5210) = 3888 * z + 2605 := by
    have he : Even (7776 * z + 5210) := ⟨3888 * z + 2605, by ring⟩
    calc collatzStep (7776 * z + 5210) = (7776 * z + 5210) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 2605 := by omega
  have st11 : collatzStep (3888 * z + 2605) = 11664 * z + 7816 := by
    have ho : ¬ Even (3888 * z + 2605) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3888 * z + 2605) = 3 * (3888 * z + 2605) + 1 := by simp [collatzStep, ho]
      _ = 11664 * z + 7816 := by ring
  have st12 : collatzStep (11664 * z + 7816) = 5832 * z + 3908 := by
    have he : Even (11664 * z + 7816) := ⟨5832 * z + 3908, by ring⟩
    calc collatzStep (11664 * z + 7816) = (11664 * z + 7816) / 2 := by simp [collatzStep, he]
      _ = 5832 * z + 3908 := by omega
  have st13 : collatzStep (5832 * z + 3908) = 2916 * z + 1954 := by
    have he : Even (5832 * z + 3908) := ⟨2916 * z + 1954, by ring⟩
    calc collatzStep (5832 * z + 3908) = (5832 * z + 3908) / 2 := by simp [collatzStep, he]
      _ = 2916 * z + 1954 := by omega
  have st14 : collatzStep (2916 * z + 1954) = 1458 * z + 977 := by
    have he : Even (2916 * z + 1954) := ⟨1458 * z + 977, by ring⟩
    calc collatzStep (2916 * z + 1954) = (2916 * z + 1954) / 2 := by simp [collatzStep, he]
      _ = 1458 * z + 977 := by omega
  have hit : collatzStep^[14] (fam (1024 * z + 685)) = 1458 * z + 977 := by
    have f0 : fam (1024 * z + 685) = 3072 * z + 2057 := by
      change 2 + 3 * (1024 * z + 685) = 3072 * z + 2057
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13, st14]
  exact descends_of_odd_hit (1024 * z + 685) (1458 * z + 977) 14 (by omega) (by omega) hit

lemma descent_mod1024_695 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 695 ∧ collatzStep^[t'] (fam (1024 * z + 695)) = fam j := by
  have st1 : collatzStep (3072 * z + 2087) = 9216 * z + 6262 := by
    have ho : ¬ Even (3072 * z + 2087) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 2087) = 3 * (3072 * z + 2087) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 6262 := by ring
  have st2 : collatzStep (9216 * z + 6262) = 4608 * z + 3131 := by
    have he : Even (9216 * z + 6262) := ⟨4608 * z + 3131, by ring⟩
    calc collatzStep (9216 * z + 6262) = (9216 * z + 6262) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 3131 := by omega
  have st3 : collatzStep (4608 * z + 3131) = 13824 * z + 9394 := by
    have ho : ¬ Even (4608 * z + 3131) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 3131) = 3 * (4608 * z + 3131) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 9394 := by ring
  have st4 : collatzStep (13824 * z + 9394) = 6912 * z + 4697 := by
    have he : Even (13824 * z + 9394) := ⟨6912 * z + 4697, by ring⟩
    calc collatzStep (13824 * z + 9394) = (13824 * z + 9394) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 4697 := by omega
  have st5 : collatzStep (6912 * z + 4697) = 20736 * z + 14092 := by
    have ho : ¬ Even (6912 * z + 4697) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (6912 * z + 4697) = 3 * (6912 * z + 4697) + 1 := by simp [collatzStep, ho]
      _ = 20736 * z + 14092 := by ring
  have st6 : collatzStep (20736 * z + 14092) = 10368 * z + 7046 := by
    have he : Even (20736 * z + 14092) := ⟨10368 * z + 7046, by ring⟩
    calc collatzStep (20736 * z + 14092) = (20736 * z + 14092) / 2 := by simp [collatzStep, he]
      _ = 10368 * z + 7046 := by omega
  have st7 : collatzStep (10368 * z + 7046) = 5184 * z + 3523 := by
    have he : Even (10368 * z + 7046) := ⟨5184 * z + 3523, by ring⟩
    calc collatzStep (10368 * z + 7046) = (10368 * z + 7046) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 3523 := by omega
  have st8 : collatzStep (5184 * z + 3523) = 15552 * z + 10570 := by
    have ho : ¬ Even (5184 * z + 3523) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (5184 * z + 3523) = 3 * (5184 * z + 3523) + 1 := by simp [collatzStep, ho]
      _ = 15552 * z + 10570 := by ring
  have st9 : collatzStep (15552 * z + 10570) = 7776 * z + 5285 := by
    have he : Even (15552 * z + 10570) := ⟨7776 * z + 5285, by ring⟩
    calc collatzStep (15552 * z + 10570) = (15552 * z + 10570) / 2 := by simp [collatzStep, he]
      _ = 7776 * z + 5285 := by omega
  have st10 : collatzStep (7776 * z + 5285) = 23328 * z + 15856 := by
    have ho : ¬ Even (7776 * z + 5285) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (7776 * z + 5285) = 3 * (7776 * z + 5285) + 1 := by simp [collatzStep, ho]
      _ = 23328 * z + 15856 := by ring
  have st11 : collatzStep (23328 * z + 15856) = 11664 * z + 7928 := by
    have he : Even (23328 * z + 15856) := ⟨11664 * z + 7928, by ring⟩
    calc collatzStep (23328 * z + 15856) = (23328 * z + 15856) / 2 := by simp [collatzStep, he]
      _ = 11664 * z + 7928 := by omega
  have st12 : collatzStep (11664 * z + 7928) = 5832 * z + 3964 := by
    have he : Even (11664 * z + 7928) := ⟨5832 * z + 3964, by ring⟩
    calc collatzStep (11664 * z + 7928) = (11664 * z + 7928) / 2 := by simp [collatzStep, he]
      _ = 5832 * z + 3964 := by omega
  have st13 : collatzStep (5832 * z + 3964) = 2916 * z + 1982 := by
    have he : Even (5832 * z + 3964) := ⟨2916 * z + 1982, by ring⟩
    calc collatzStep (5832 * z + 3964) = (5832 * z + 3964) / 2 := by simp [collatzStep, he]
      _ = 2916 * z + 1982 := by omega
  have st14 : collatzStep (2916 * z + 1982) = 1458 * z + 991 := by
    have he : Even (2916 * z + 1982) := ⟨1458 * z + 991, by ring⟩
    calc collatzStep (2916 * z + 1982) = (2916 * z + 1982) / 2 := by simp [collatzStep, he]
      _ = 1458 * z + 991 := by omega
  have hit : collatzStep^[14] (fam (1024 * z + 695)) = 1458 * z + 991 := by
    have f0 : fam (1024 * z + 695) = 3072 * z + 2087 := by
      change 2 + 3 * (1024 * z + 695) = 3072 * z + 2087
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13, st14]
  exact descends_of_odd_hit (1024 * z + 695) (1458 * z + 991) 14 (by omega) (by omega) hit

lemma descent_mod1024_723 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 723 ∧ collatzStep^[t'] (fam (1024 * z + 723)) = fam j := by
  have st1 : collatzStep (3072 * z + 2171) = 9216 * z + 6514 := by
    have ho : ¬ Even (3072 * z + 2171) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 2171) = 3 * (3072 * z + 2171) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 6514 := by ring
  have st2 : collatzStep (9216 * z + 6514) = 4608 * z + 3257 := by
    have he : Even (9216 * z + 6514) := ⟨4608 * z + 3257, by ring⟩
    calc collatzStep (9216 * z + 6514) = (9216 * z + 6514) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 3257 := by omega
  have st3 : collatzStep (4608 * z + 3257) = 13824 * z + 9772 := by
    have ho : ¬ Even (4608 * z + 3257) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 3257) = 3 * (4608 * z + 3257) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 9772 := by ring
  have st4 : collatzStep (13824 * z + 9772) = 6912 * z + 4886 := by
    have he : Even (13824 * z + 9772) := ⟨6912 * z + 4886, by ring⟩
    calc collatzStep (13824 * z + 9772) = (13824 * z + 9772) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 4886 := by omega
  have st5 : collatzStep (6912 * z + 4886) = 3456 * z + 2443 := by
    have he : Even (6912 * z + 4886) := ⟨3456 * z + 2443, by ring⟩
    calc collatzStep (6912 * z + 4886) = (6912 * z + 4886) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 2443 := by omega
  have st6 : collatzStep (3456 * z + 2443) = 10368 * z + 7330 := by
    have ho : ¬ Even (3456 * z + 2443) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3456 * z + 2443) = 3 * (3456 * z + 2443) + 1 := by simp [collatzStep, ho]
      _ = 10368 * z + 7330 := by ring
  have st7 : collatzStep (10368 * z + 7330) = 5184 * z + 3665 := by
    have he : Even (10368 * z + 7330) := ⟨5184 * z + 3665, by ring⟩
    calc collatzStep (10368 * z + 7330) = (10368 * z + 7330) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 3665 := by omega
  have st8 : collatzStep (5184 * z + 3665) = 15552 * z + 10996 := by
    have ho : ¬ Even (5184 * z + 3665) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (5184 * z + 3665) = 3 * (5184 * z + 3665) + 1 := by simp [collatzStep, ho]
      _ = 15552 * z + 10996 := by ring
  have st9 : collatzStep (15552 * z + 10996) = 7776 * z + 5498 := by
    have he : Even (15552 * z + 10996) := ⟨7776 * z + 5498, by ring⟩
    calc collatzStep (15552 * z + 10996) = (15552 * z + 10996) / 2 := by simp [collatzStep, he]
      _ = 7776 * z + 5498 := by omega
  have st10 : collatzStep (7776 * z + 5498) = 3888 * z + 2749 := by
    have he : Even (7776 * z + 5498) := ⟨3888 * z + 2749, by ring⟩
    calc collatzStep (7776 * z + 5498) = (7776 * z + 5498) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 2749 := by omega
  have st11 : collatzStep (3888 * z + 2749) = 11664 * z + 8248 := by
    have ho : ¬ Even (3888 * z + 2749) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3888 * z + 2749) = 3 * (3888 * z + 2749) + 1 := by simp [collatzStep, ho]
      _ = 11664 * z + 8248 := by ring
  have st12 : collatzStep (11664 * z + 8248) = 5832 * z + 4124 := by
    have he : Even (11664 * z + 8248) := ⟨5832 * z + 4124, by ring⟩
    calc collatzStep (11664 * z + 8248) = (11664 * z + 8248) / 2 := by simp [collatzStep, he]
      _ = 5832 * z + 4124 := by omega
  have st13 : collatzStep (5832 * z + 4124) = 2916 * z + 2062 := by
    have he : Even (5832 * z + 4124) := ⟨2916 * z + 2062, by ring⟩
    calc collatzStep (5832 * z + 4124) = (5832 * z + 4124) / 2 := by simp [collatzStep, he]
      _ = 2916 * z + 2062 := by omega
  have st14 : collatzStep (2916 * z + 2062) = 1458 * z + 1031 := by
    have he : Even (2916 * z + 2062) := ⟨1458 * z + 1031, by ring⟩
    calc collatzStep (2916 * z + 2062) = (2916 * z + 2062) / 2 := by simp [collatzStep, he]
      _ = 1458 * z + 1031 := by omega
  have hit : collatzStep^[14] (fam (1024 * z + 723)) = 1458 * z + 1031 := by
    have f0 : fam (1024 * z + 723) = 3072 * z + 2171 := by
      change 2 + 3 * (1024 * z + 723) = 3072 * z + 2171
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13, st14]
  exact descends_of_odd_hit (1024 * z + 723) (1458 * z + 1031) 14 (by omega) (by omega) hit

lemma descent_mod1024_765 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 765 ∧ collatzStep^[t'] (fam (1024 * z + 765)) = fam j := by
  have st1 : collatzStep (3072 * z + 2297) = 9216 * z + 6892 := by
    have ho : ¬ Even (3072 * z + 2297) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 2297) = 3 * (3072 * z + 2297) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 6892 := by ring
  have st2 : collatzStep (9216 * z + 6892) = 4608 * z + 3446 := by
    have he : Even (9216 * z + 6892) := ⟨4608 * z + 3446, by ring⟩
    calc collatzStep (9216 * z + 6892) = (9216 * z + 6892) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 3446 := by omega
  have st3 : collatzStep (4608 * z + 3446) = 2304 * z + 1723 := by
    have he : Even (4608 * z + 3446) := ⟨2304 * z + 1723, by ring⟩
    calc collatzStep (4608 * z + 3446) = (4608 * z + 3446) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 1723 := by omega
  have st4 : collatzStep (2304 * z + 1723) = 6912 * z + 5170 := by
    have ho : ¬ Even (2304 * z + 1723) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2304 * z + 1723) = 3 * (2304 * z + 1723) + 1 := by simp [collatzStep, ho]
      _ = 6912 * z + 5170 := by ring
  have st5 : collatzStep (6912 * z + 5170) = 3456 * z + 2585 := by
    have he : Even (6912 * z + 5170) := ⟨3456 * z + 2585, by ring⟩
    calc collatzStep (6912 * z + 5170) = (6912 * z + 5170) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 2585 := by omega
  have st6 : collatzStep (3456 * z + 2585) = 10368 * z + 7756 := by
    have ho : ¬ Even (3456 * z + 2585) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3456 * z + 2585) = 3 * (3456 * z + 2585) + 1 := by simp [collatzStep, ho]
      _ = 10368 * z + 7756 := by ring
  have st7 : collatzStep (10368 * z + 7756) = 5184 * z + 3878 := by
    have he : Even (10368 * z + 7756) := ⟨5184 * z + 3878, by ring⟩
    calc collatzStep (10368 * z + 7756) = (10368 * z + 7756) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 3878 := by omega
  have st8 : collatzStep (5184 * z + 3878) = 2592 * z + 1939 := by
    have he : Even (5184 * z + 3878) := ⟨2592 * z + 1939, by ring⟩
    calc collatzStep (5184 * z + 3878) = (5184 * z + 3878) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 1939 := by omega
  have st9 : collatzStep (2592 * z + 1939) = 7776 * z + 5818 := by
    have ho : ¬ Even (2592 * z + 1939) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2592 * z + 1939) = 3 * (2592 * z + 1939) + 1 := by simp [collatzStep, ho]
      _ = 7776 * z + 5818 := by ring
  have st10 : collatzStep (7776 * z + 5818) = 3888 * z + 2909 := by
    have he : Even (7776 * z + 5818) := ⟨3888 * z + 2909, by ring⟩
    calc collatzStep (7776 * z + 5818) = (7776 * z + 5818) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 2909 := by omega
  have st11 : collatzStep (3888 * z + 2909) = 11664 * z + 8728 := by
    have ho : ¬ Even (3888 * z + 2909) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3888 * z + 2909) = 3 * (3888 * z + 2909) + 1 := by simp [collatzStep, ho]
      _ = 11664 * z + 8728 := by ring
  have st12 : collatzStep (11664 * z + 8728) = 5832 * z + 4364 := by
    have he : Even (11664 * z + 8728) := ⟨5832 * z + 4364, by ring⟩
    calc collatzStep (11664 * z + 8728) = (11664 * z + 8728) / 2 := by simp [collatzStep, he]
      _ = 5832 * z + 4364 := by omega
  have st13 : collatzStep (5832 * z + 4364) = 2916 * z + 2182 := by
    have he : Even (5832 * z + 4364) := ⟨2916 * z + 2182, by ring⟩
    calc collatzStep (5832 * z + 4364) = (5832 * z + 4364) / 2 := by simp [collatzStep, he]
      _ = 2916 * z + 2182 := by omega
  have st14 : collatzStep (2916 * z + 2182) = 1458 * z + 1091 := by
    have he : Even (2916 * z + 2182) := ⟨1458 * z + 1091, by ring⟩
    calc collatzStep (2916 * z + 2182) = (2916 * z + 2182) / 2 := by simp [collatzStep, he]
      _ = 1458 * z + 1091 := by omega
  have hit : collatzStep^[14] (fam (1024 * z + 765)) = 1458 * z + 1091 := by
    have f0 : fam (1024 * z + 765) = 3072 * z + 2297 := by
      change 2 + 3 * (1024 * z + 765) = 3072 * z + 2297
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13, st14]
  exact descends_of_odd_hit (1024 * z + 765) (1458 * z + 1091) 14 (by omega) (by omega) hit

lemma descent_mod1024_799 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 799 ∧ collatzStep^[t'] (fam (1024 * z + 799)) = fam j := by
  have st1 : collatzStep (3072 * z + 2399) = 9216 * z + 7198 := by
    have ho : ¬ Even (3072 * z + 2399) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 2399) = 3 * (3072 * z + 2399) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 7198 := by ring
  have st2 : collatzStep (9216 * z + 7198) = 4608 * z + 3599 := by
    have he : Even (9216 * z + 7198) := ⟨4608 * z + 3599, by ring⟩
    calc collatzStep (9216 * z + 7198) = (9216 * z + 7198) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 3599 := by omega
  have st3 : collatzStep (4608 * z + 3599) = 13824 * z + 10798 := by
    have ho : ¬ Even (4608 * z + 3599) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 3599) = 3 * (4608 * z + 3599) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 10798 := by ring
  have st4 : collatzStep (13824 * z + 10798) = 6912 * z + 5399 := by
    have he : Even (13824 * z + 10798) := ⟨6912 * z + 5399, by ring⟩
    calc collatzStep (13824 * z + 10798) = (13824 * z + 10798) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 5399 := by omega
  have st5 : collatzStep (6912 * z + 5399) = 20736 * z + 16198 := by
    have ho : ¬ Even (6912 * z + 5399) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (6912 * z + 5399) = 3 * (6912 * z + 5399) + 1 := by simp [collatzStep, ho]
      _ = 20736 * z + 16198 := by ring
  have st6 : collatzStep (20736 * z + 16198) = 10368 * z + 8099 := by
    have he : Even (20736 * z + 16198) := ⟨10368 * z + 8099, by ring⟩
    calc collatzStep (20736 * z + 16198) = (20736 * z + 16198) / 2 := by simp [collatzStep, he]
      _ = 10368 * z + 8099 := by omega
  have st7 : collatzStep (10368 * z + 8099) = 31104 * z + 24298 := by
    have ho : ¬ Even (10368 * z + 8099) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (10368 * z + 8099) = 3 * (10368 * z + 8099) + 1 := by simp [collatzStep, ho]
      _ = 31104 * z + 24298 := by ring
  have st8 : collatzStep (31104 * z + 24298) = 15552 * z + 12149 := by
    have he : Even (31104 * z + 24298) := ⟨15552 * z + 12149, by ring⟩
    calc collatzStep (31104 * z + 24298) = (31104 * z + 24298) / 2 := by simp [collatzStep, he]
      _ = 15552 * z + 12149 := by omega
  have st9 : collatzStep (15552 * z + 12149) = 46656 * z + 36448 := by
    have ho : ¬ Even (15552 * z + 12149) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (15552 * z + 12149) = 3 * (15552 * z + 12149) + 1 := by simp [collatzStep, ho]
      _ = 46656 * z + 36448 := by ring
  have st10 : collatzStep (46656 * z + 36448) = 23328 * z + 18224 := by
    have he : Even (46656 * z + 36448) := ⟨23328 * z + 18224, by ring⟩
    calc collatzStep (46656 * z + 36448) = (46656 * z + 36448) / 2 := by simp [collatzStep, he]
      _ = 23328 * z + 18224 := by omega
  have st11 : collatzStep (23328 * z + 18224) = 11664 * z + 9112 := by
    have he : Even (23328 * z + 18224) := ⟨11664 * z + 9112, by ring⟩
    calc collatzStep (23328 * z + 18224) = (23328 * z + 18224) / 2 := by simp [collatzStep, he]
      _ = 11664 * z + 9112 := by omega
  have st12 : collatzStep (11664 * z + 9112) = 5832 * z + 4556 := by
    have he : Even (11664 * z + 9112) := ⟨5832 * z + 4556, by ring⟩
    calc collatzStep (11664 * z + 9112) = (11664 * z + 9112) / 2 := by simp [collatzStep, he]
      _ = 5832 * z + 4556 := by omega
  have st13 : collatzStep (5832 * z + 4556) = 2916 * z + 2278 := by
    have he : Even (5832 * z + 4556) := ⟨2916 * z + 2278, by ring⟩
    calc collatzStep (5832 * z + 4556) = (5832 * z + 4556) / 2 := by simp [collatzStep, he]
      _ = 2916 * z + 2278 := by omega
  have st14 : collatzStep (2916 * z + 2278) = 1458 * z + 1139 := by
    have he : Even (2916 * z + 2278) := ⟨1458 * z + 1139, by ring⟩
    calc collatzStep (2916 * z + 2278) = (2916 * z + 2278) / 2 := by simp [collatzStep, he]
      _ = 1458 * z + 1139 := by omega
  have hit : collatzStep^[14] (fam (1024 * z + 799)) = 1458 * z + 1139 := by
    have f0 : fam (1024 * z + 799) = 3072 * z + 2399 := by
      change 2 + 3 * (1024 * z + 799) = 3072 * z + 2399
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13, st14]
  exact descends_of_odd_hit (1024 * z + 799) (1458 * z + 1139) 14 (by omega) (by omega) hit

lemma descent_mod1024_803 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 803 ∧ collatzStep^[t'] (fam (1024 * z + 803)) = fam j := by
  have st1 : collatzStep (3072 * z + 2411) = 9216 * z + 7234 := by
    have ho : ¬ Even (3072 * z + 2411) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 2411) = 3 * (3072 * z + 2411) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 7234 := by ring
  have st2 : collatzStep (9216 * z + 7234) = 4608 * z + 3617 := by
    have he : Even (9216 * z + 7234) := ⟨4608 * z + 3617, by ring⟩
    calc collatzStep (9216 * z + 7234) = (9216 * z + 7234) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 3617 := by omega
  have st3 : collatzStep (4608 * z + 3617) = 13824 * z + 10852 := by
    have ho : ¬ Even (4608 * z + 3617) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 3617) = 3 * (4608 * z + 3617) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 10852 := by ring
  have st4 : collatzStep (13824 * z + 10852) = 6912 * z + 5426 := by
    have he : Even (13824 * z + 10852) := ⟨6912 * z + 5426, by ring⟩
    calc collatzStep (13824 * z + 10852) = (13824 * z + 10852) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 5426 := by omega
  have st5 : collatzStep (6912 * z + 5426) = 3456 * z + 2713 := by
    have he : Even (6912 * z + 5426) := ⟨3456 * z + 2713, by ring⟩
    calc collatzStep (6912 * z + 5426) = (6912 * z + 5426) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 2713 := by omega
  have st6 : collatzStep (3456 * z + 2713) = 10368 * z + 8140 := by
    have ho : ¬ Even (3456 * z + 2713) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3456 * z + 2713) = 3 * (3456 * z + 2713) + 1 := by simp [collatzStep, ho]
      _ = 10368 * z + 8140 := by ring
  have st7 : collatzStep (10368 * z + 8140) = 5184 * z + 4070 := by
    have he : Even (10368 * z + 8140) := ⟨5184 * z + 4070, by ring⟩
    calc collatzStep (10368 * z + 8140) = (10368 * z + 8140) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 4070 := by omega
  have st8 : collatzStep (5184 * z + 4070) = 2592 * z + 2035 := by
    have he : Even (5184 * z + 4070) := ⟨2592 * z + 2035, by ring⟩
    calc collatzStep (5184 * z + 4070) = (5184 * z + 4070) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 2035 := by omega
  have st9 : collatzStep (2592 * z + 2035) = 7776 * z + 6106 := by
    have ho : ¬ Even (2592 * z + 2035) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2592 * z + 2035) = 3 * (2592 * z + 2035) + 1 := by simp [collatzStep, ho]
      _ = 7776 * z + 6106 := by ring
  have st10 : collatzStep (7776 * z + 6106) = 3888 * z + 3053 := by
    have he : Even (7776 * z + 6106) := ⟨3888 * z + 3053, by ring⟩
    calc collatzStep (7776 * z + 6106) = (7776 * z + 6106) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 3053 := by omega
  have st11 : collatzStep (3888 * z + 3053) = 11664 * z + 9160 := by
    have ho : ¬ Even (3888 * z + 3053) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3888 * z + 3053) = 3 * (3888 * z + 3053) + 1 := by simp [collatzStep, ho]
      _ = 11664 * z + 9160 := by ring
  have st12 : collatzStep (11664 * z + 9160) = 5832 * z + 4580 := by
    have he : Even (11664 * z + 9160) := ⟨5832 * z + 4580, by ring⟩
    calc collatzStep (11664 * z + 9160) = (11664 * z + 9160) / 2 := by simp [collatzStep, he]
      _ = 5832 * z + 4580 := by omega
  have st13 : collatzStep (5832 * z + 4580) = 2916 * z + 2290 := by
    have he : Even (5832 * z + 4580) := ⟨2916 * z + 2290, by ring⟩
    calc collatzStep (5832 * z + 4580) = (5832 * z + 4580) / 2 := by simp [collatzStep, he]
      _ = 2916 * z + 2290 := by omega
  have st14 : collatzStep (2916 * z + 2290) = 1458 * z + 1145 := by
    have he : Even (2916 * z + 2290) := ⟨1458 * z + 1145, by ring⟩
    calc collatzStep (2916 * z + 2290) = (2916 * z + 2290) / 2 := by simp [collatzStep, he]
      _ = 1458 * z + 1145 := by omega
  have hit : collatzStep^[14] (fam (1024 * z + 803)) = 1458 * z + 1145 := by
    have f0 : fam (1024 * z + 803) = 3072 * z + 2411 := by
      change 2 + 3 * (1024 * z + 803) = 3072 * z + 2411
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13, st14]
  exact descends_of_odd_hit (1024 * z + 803) (1458 * z + 1145) 14 (by omega) (by omega) hit

lemma descent_mod1024_879 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 879 ∧ collatzStep^[t'] (fam (1024 * z + 879)) = fam j := by
  have st1 : collatzStep (3072 * z + 2639) = 9216 * z + 7918 := by
    have ho : ¬ Even (3072 * z + 2639) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 2639) = 3 * (3072 * z + 2639) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 7918 := by ring
  have st2 : collatzStep (9216 * z + 7918) = 4608 * z + 3959 := by
    have he : Even (9216 * z + 7918) := ⟨4608 * z + 3959, by ring⟩
    calc collatzStep (9216 * z + 7918) = (9216 * z + 7918) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 3959 := by omega
  have st3 : collatzStep (4608 * z + 3959) = 13824 * z + 11878 := by
    have ho : ¬ Even (4608 * z + 3959) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 3959) = 3 * (4608 * z + 3959) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 11878 := by ring
  have st4 : collatzStep (13824 * z + 11878) = 6912 * z + 5939 := by
    have he : Even (13824 * z + 11878) := ⟨6912 * z + 5939, by ring⟩
    calc collatzStep (13824 * z + 11878) = (13824 * z + 11878) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 5939 := by omega
  have st5 : collatzStep (6912 * z + 5939) = 20736 * z + 17818 := by
    have ho : ¬ Even (6912 * z + 5939) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (6912 * z + 5939) = 3 * (6912 * z + 5939) + 1 := by simp [collatzStep, ho]
      _ = 20736 * z + 17818 := by ring
  have st6 : collatzStep (20736 * z + 17818) = 10368 * z + 8909 := by
    have he : Even (20736 * z + 17818) := ⟨10368 * z + 8909, by ring⟩
    calc collatzStep (20736 * z + 17818) = (20736 * z + 17818) / 2 := by simp [collatzStep, he]
      _ = 10368 * z + 8909 := by omega
  have st7 : collatzStep (10368 * z + 8909) = 31104 * z + 26728 := by
    have ho : ¬ Even (10368 * z + 8909) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (10368 * z + 8909) = 3 * (10368 * z + 8909) + 1 := by simp [collatzStep, ho]
      _ = 31104 * z + 26728 := by ring
  have st8 : collatzStep (31104 * z + 26728) = 15552 * z + 13364 := by
    have he : Even (31104 * z + 26728) := ⟨15552 * z + 13364, by ring⟩
    calc collatzStep (31104 * z + 26728) = (31104 * z + 26728) / 2 := by simp [collatzStep, he]
      _ = 15552 * z + 13364 := by omega
  have st9 : collatzStep (15552 * z + 13364) = 7776 * z + 6682 := by
    have he : Even (15552 * z + 13364) := ⟨7776 * z + 6682, by ring⟩
    calc collatzStep (15552 * z + 13364) = (15552 * z + 13364) / 2 := by simp [collatzStep, he]
      _ = 7776 * z + 6682 := by omega
  have st10 : collatzStep (7776 * z + 6682) = 3888 * z + 3341 := by
    have he : Even (7776 * z + 6682) := ⟨3888 * z + 3341, by ring⟩
    calc collatzStep (7776 * z + 6682) = (7776 * z + 6682) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 3341 := by omega
  have st11 : collatzStep (3888 * z + 3341) = 11664 * z + 10024 := by
    have ho : ¬ Even (3888 * z + 3341) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3888 * z + 3341) = 3 * (3888 * z + 3341) + 1 := by simp [collatzStep, ho]
      _ = 11664 * z + 10024 := by ring
  have st12 : collatzStep (11664 * z + 10024) = 5832 * z + 5012 := by
    have he : Even (11664 * z + 10024) := ⟨5832 * z + 5012, by ring⟩
    calc collatzStep (11664 * z + 10024) = (11664 * z + 10024) / 2 := by simp [collatzStep, he]
      _ = 5832 * z + 5012 := by omega
  have st13 : collatzStep (5832 * z + 5012) = 2916 * z + 2506 := by
    have he : Even (5832 * z + 5012) := ⟨2916 * z + 2506, by ring⟩
    calc collatzStep (5832 * z + 5012) = (5832 * z + 5012) / 2 := by simp [collatzStep, he]
      _ = 2916 * z + 2506 := by omega
  have st14 : collatzStep (2916 * z + 2506) = 1458 * z + 1253 := by
    have he : Even (2916 * z + 2506) := ⟨1458 * z + 1253, by ring⟩
    calc collatzStep (2916 * z + 2506) = (2916 * z + 2506) / 2 := by simp [collatzStep, he]
      _ = 1458 * z + 1253 := by omega
  have hit : collatzStep^[14] (fam (1024 * z + 879)) = 1458 * z + 1253 := by
    have f0 : fam (1024 * z + 879) = 3072 * z + 2639 := by
      change 2 + 3 * (1024 * z + 879) = 3072 * z + 2639
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13, st14]
  exact descends_of_odd_hit (1024 * z + 879) (1458 * z + 1253) 14 (by omega) (by omega) hit

lemma descent_mod1024_903 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 903 ∧ collatzStep^[t'] (fam (1024 * z + 903)) = fam j := by
  have st1 : collatzStep (3072 * z + 2711) = 9216 * z + 8134 := by
    have ho : ¬ Even (3072 * z + 2711) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 2711) = 3 * (3072 * z + 2711) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 8134 := by ring
  have st2 : collatzStep (9216 * z + 8134) = 4608 * z + 4067 := by
    have he : Even (9216 * z + 8134) := ⟨4608 * z + 4067, by ring⟩
    calc collatzStep (9216 * z + 8134) = (9216 * z + 8134) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 4067 := by omega
  have st3 : collatzStep (4608 * z + 4067) = 13824 * z + 12202 := by
    have ho : ¬ Even (4608 * z + 4067) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 4067) = 3 * (4608 * z + 4067) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 12202 := by ring
  have st4 : collatzStep (13824 * z + 12202) = 6912 * z + 6101 := by
    have he : Even (13824 * z + 12202) := ⟨6912 * z + 6101, by ring⟩
    calc collatzStep (13824 * z + 12202) = (13824 * z + 12202) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 6101 := by omega
  have st5 : collatzStep (6912 * z + 6101) = 20736 * z + 18304 := by
    have ho : ¬ Even (6912 * z + 6101) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (6912 * z + 6101) = 3 * (6912 * z + 6101) + 1 := by simp [collatzStep, ho]
      _ = 20736 * z + 18304 := by ring
  have st6 : collatzStep (20736 * z + 18304) = 10368 * z + 9152 := by
    have he : Even (20736 * z + 18304) := ⟨10368 * z + 9152, by ring⟩
    calc collatzStep (20736 * z + 18304) = (20736 * z + 18304) / 2 := by simp [collatzStep, he]
      _ = 10368 * z + 9152 := by omega
  have st7 : collatzStep (10368 * z + 9152) = 5184 * z + 4576 := by
    have he : Even (10368 * z + 9152) := ⟨5184 * z + 4576, by ring⟩
    calc collatzStep (10368 * z + 9152) = (10368 * z + 9152) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 4576 := by omega
  have st8 : collatzStep (5184 * z + 4576) = 2592 * z + 2288 := by
    have he : Even (5184 * z + 4576) := ⟨2592 * z + 2288, by ring⟩
    calc collatzStep (5184 * z + 4576) = (5184 * z + 4576) / 2 := by simp [collatzStep, he]
      _ = 2592 * z + 2288 := by omega
  have st9 : collatzStep (2592 * z + 2288) = 1296 * z + 1144 := by
    have he : Even (2592 * z + 2288) := ⟨1296 * z + 1144, by ring⟩
    calc collatzStep (2592 * z + 2288) = (2592 * z + 2288) / 2 := by simp [collatzStep, he]
      _ = 1296 * z + 1144 := by omega
  have st10 : collatzStep (1296 * z + 1144) = 648 * z + 572 := by
    have he : Even (1296 * z + 1144) := ⟨648 * z + 572, by ring⟩
    calc collatzStep (1296 * z + 1144) = (1296 * z + 1144) / 2 := by simp [collatzStep, he]
      _ = 648 * z + 572 := by omega
  have st11 : collatzStep (648 * z + 572) = 324 * z + 286 := by
    have he : Even (648 * z + 572) := ⟨324 * z + 286, by ring⟩
    calc collatzStep (648 * z + 572) = (648 * z + 572) / 2 := by simp [collatzStep, he]
      _ = 324 * z + 286 := by omega
  have st12 : collatzStep (324 * z + 286) = 162 * z + 143 := by
    have he : Even (324 * z + 286) := ⟨162 * z + 143, by ring⟩
    calc collatzStep (324 * z + 286) = (324 * z + 286) / 2 := by simp [collatzStep, he]
      _ = 162 * z + 143 := by omega
  have hit : collatzStep^[12] (fam (1024 * z + 903)) = 162 * z + 143 := by
    have f0 : fam (1024 * z + 903) = 3072 * z + 2711 := by
      change 2 + 3 * (1024 * z + 903) = 3072 * z + 2711
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12]
  exact descends_of_odd_hit (1024 * z + 903) (162 * z + 143) 12 (by omega) (by omega) hit

lemma descent_mod1024_973 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 973 ∧ collatzStep^[t'] (fam (1024 * z + 973)) = fam j := by
  have st1 : collatzStep (3072 * z + 2921) = 9216 * z + 8764 := by
    have ho : ¬ Even (3072 * z + 2921) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 2921) = 3 * (3072 * z + 2921) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 8764 := by ring
  have st2 : collatzStep (9216 * z + 8764) = 4608 * z + 4382 := by
    have he : Even (9216 * z + 8764) := ⟨4608 * z + 4382, by ring⟩
    calc collatzStep (9216 * z + 8764) = (9216 * z + 8764) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 4382 := by omega
  have st3 : collatzStep (4608 * z + 4382) = 2304 * z + 2191 := by
    have he : Even (4608 * z + 4382) := ⟨2304 * z + 2191, by ring⟩
    calc collatzStep (4608 * z + 4382) = (4608 * z + 4382) / 2 := by simp [collatzStep, he]
      _ = 2304 * z + 2191 := by omega
  have st4 : collatzStep (2304 * z + 2191) = 6912 * z + 6574 := by
    have ho : ¬ Even (2304 * z + 2191) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (2304 * z + 2191) = 3 * (2304 * z + 2191) + 1 := by simp [collatzStep, ho]
      _ = 6912 * z + 6574 := by ring
  have st5 : collatzStep (6912 * z + 6574) = 3456 * z + 3287 := by
    have he : Even (6912 * z + 6574) := ⟨3456 * z + 3287, by ring⟩
    calc collatzStep (6912 * z + 6574) = (6912 * z + 6574) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 3287 := by omega
  have st6 : collatzStep (3456 * z + 3287) = 10368 * z + 9862 := by
    have ho : ¬ Even (3456 * z + 3287) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3456 * z + 3287) = 3 * (3456 * z + 3287) + 1 := by simp [collatzStep, ho]
      _ = 10368 * z + 9862 := by ring
  have st7 : collatzStep (10368 * z + 9862) = 5184 * z + 4931 := by
    have he : Even (10368 * z + 9862) := ⟨5184 * z + 4931, by ring⟩
    calc collatzStep (10368 * z + 9862) = (10368 * z + 9862) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 4931 := by omega
  have st8 : collatzStep (5184 * z + 4931) = 15552 * z + 14794 := by
    have ho : ¬ Even (5184 * z + 4931) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (5184 * z + 4931) = 3 * (5184 * z + 4931) + 1 := by simp [collatzStep, ho]
      _ = 15552 * z + 14794 := by ring
  have st9 : collatzStep (15552 * z + 14794) = 7776 * z + 7397 := by
    have he : Even (15552 * z + 14794) := ⟨7776 * z + 7397, by ring⟩
    calc collatzStep (15552 * z + 14794) = (15552 * z + 14794) / 2 := by simp [collatzStep, he]
      _ = 7776 * z + 7397 := by omega
  have st10 : collatzStep (7776 * z + 7397) = 23328 * z + 22192 := by
    have ho : ¬ Even (7776 * z + 7397) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (7776 * z + 7397) = 3 * (7776 * z + 7397) + 1 := by simp [collatzStep, ho]
      _ = 23328 * z + 22192 := by ring
  have st11 : collatzStep (23328 * z + 22192) = 11664 * z + 11096 := by
    have he : Even (23328 * z + 22192) := ⟨11664 * z + 11096, by ring⟩
    calc collatzStep (23328 * z + 22192) = (23328 * z + 22192) / 2 := by simp [collatzStep, he]
      _ = 11664 * z + 11096 := by omega
  have st12 : collatzStep (11664 * z + 11096) = 5832 * z + 5548 := by
    have he : Even (11664 * z + 11096) := ⟨5832 * z + 5548, by ring⟩
    calc collatzStep (11664 * z + 11096) = (11664 * z + 11096) / 2 := by simp [collatzStep, he]
      _ = 5832 * z + 5548 := by omega
  have st13 : collatzStep (5832 * z + 5548) = 2916 * z + 2774 := by
    have he : Even (5832 * z + 5548) := ⟨2916 * z + 2774, by ring⟩
    calc collatzStep (5832 * z + 5548) = (5832 * z + 5548) / 2 := by simp [collatzStep, he]
      _ = 2916 * z + 2774 := by omega
  have st14 : collatzStep (2916 * z + 2774) = 1458 * z + 1387 := by
    have he : Even (2916 * z + 2774) := ⟨1458 * z + 1387, by ring⟩
    calc collatzStep (2916 * z + 2774) = (2916 * z + 2774) / 2 := by simp [collatzStep, he]
      _ = 1458 * z + 1387 := by omega
  have hit : collatzStep^[14] (fam (1024 * z + 973)) = 1458 * z + 1387 := by
    have f0 : fam (1024 * z + 973) = 3072 * z + 2921 := by
      change 2 + 3 * (1024 * z + 973) = 3072 * z + 2921
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13, st14]
  exact descends_of_odd_hit (1024 * z + 973) (1458 * z + 1387) 14 (by omega) (by omega) hit

lemma descent_mod1024_983 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 983 ∧ collatzStep^[t'] (fam (1024 * z + 983)) = fam j := by
  have st1 : collatzStep (3072 * z + 2951) = 9216 * z + 8854 := by
    have ho : ¬ Even (3072 * z + 2951) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 2951) = 3 * (3072 * z + 2951) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 8854 := by ring
  have st2 : collatzStep (9216 * z + 8854) = 4608 * z + 4427 := by
    have he : Even (9216 * z + 8854) := ⟨4608 * z + 4427, by ring⟩
    calc collatzStep (9216 * z + 8854) = (9216 * z + 8854) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 4427 := by omega
  have st3 : collatzStep (4608 * z + 4427) = 13824 * z + 13282 := by
    have ho : ¬ Even (4608 * z + 4427) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 4427) = 3 * (4608 * z + 4427) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 13282 := by ring
  have st4 : collatzStep (13824 * z + 13282) = 6912 * z + 6641 := by
    have he : Even (13824 * z + 13282) := ⟨6912 * z + 6641, by ring⟩
    calc collatzStep (13824 * z + 13282) = (13824 * z + 13282) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 6641 := by omega
  have st5 : collatzStep (6912 * z + 6641) = 20736 * z + 19924 := by
    have ho : ¬ Even (6912 * z + 6641) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (6912 * z + 6641) = 3 * (6912 * z + 6641) + 1 := by simp [collatzStep, ho]
      _ = 20736 * z + 19924 := by ring
  have st6 : collatzStep (20736 * z + 19924) = 10368 * z + 9962 := by
    have he : Even (20736 * z + 19924) := ⟨10368 * z + 9962, by ring⟩
    calc collatzStep (20736 * z + 19924) = (20736 * z + 19924) / 2 := by simp [collatzStep, he]
      _ = 10368 * z + 9962 := by omega
  have st7 : collatzStep (10368 * z + 9962) = 5184 * z + 4981 := by
    have he : Even (10368 * z + 9962) := ⟨5184 * z + 4981, by ring⟩
    calc collatzStep (10368 * z + 9962) = (10368 * z + 9962) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 4981 := by omega
  have st8 : collatzStep (5184 * z + 4981) = 15552 * z + 14944 := by
    have ho : ¬ Even (5184 * z + 4981) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (5184 * z + 4981) = 3 * (5184 * z + 4981) + 1 := by simp [collatzStep, ho]
      _ = 15552 * z + 14944 := by ring
  have st9 : collatzStep (15552 * z + 14944) = 7776 * z + 7472 := by
    have he : Even (15552 * z + 14944) := ⟨7776 * z + 7472, by ring⟩
    calc collatzStep (15552 * z + 14944) = (15552 * z + 14944) / 2 := by simp [collatzStep, he]
      _ = 7776 * z + 7472 := by omega
  have st10 : collatzStep (7776 * z + 7472) = 3888 * z + 3736 := by
    have he : Even (7776 * z + 7472) := ⟨3888 * z + 3736, by ring⟩
    calc collatzStep (7776 * z + 7472) = (7776 * z + 7472) / 2 := by simp [collatzStep, he]
      _ = 3888 * z + 3736 := by omega
  have st11 : collatzStep (3888 * z + 3736) = 1944 * z + 1868 := by
    have he : Even (3888 * z + 3736) := ⟨1944 * z + 1868, by ring⟩
    calc collatzStep (3888 * z + 3736) = (3888 * z + 3736) / 2 := by simp [collatzStep, he]
      _ = 1944 * z + 1868 := by omega
  have st12 : collatzStep (1944 * z + 1868) = 972 * z + 934 := by
    have he : Even (1944 * z + 1868) := ⟨972 * z + 934, by ring⟩
    calc collatzStep (1944 * z + 1868) = (1944 * z + 1868) / 2 := by simp [collatzStep, he]
      _ = 972 * z + 934 := by omega
  have st13 : collatzStep (972 * z + 934) = 486 * z + 467 := by
    have he : Even (972 * z + 934) := ⟨486 * z + 467, by ring⟩
    calc collatzStep (972 * z + 934) = (972 * z + 934) / 2 := by simp [collatzStep, he]
      _ = 486 * z + 467 := by omega
  have hit : collatzStep^[13] (fam (1024 * z + 983)) = 486 * z + 467 := by
    have f0 : fam (1024 * z + 983) = 3072 * z + 2951 := by
      change 2 + 3 * (1024 * z + 983) = 3072 * z + 2951
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13]
  exact descends_of_odd_hit (1024 * z + 983) (486 * z + 467) 13 (by omega) (by omega) hit

lemma descent_mod1024_1011 (z : ℕ) :
    ∃ j t' : ℕ, j < 1024 * z + 1011 ∧ collatzStep^[t'] (fam (1024 * z + 1011)) = fam j := by
  have st1 : collatzStep (3072 * z + 3035) = 9216 * z + 9106 := by
    have ho : ¬ Even (3072 * z + 3035) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3072 * z + 3035) = 3 * (3072 * z + 3035) + 1 := by simp [collatzStep, ho]
      _ = 9216 * z + 9106 := by ring
  have st2 : collatzStep (9216 * z + 9106) = 4608 * z + 4553 := by
    have he : Even (9216 * z + 9106) := ⟨4608 * z + 4553, by ring⟩
    calc collatzStep (9216 * z + 9106) = (9216 * z + 9106) / 2 := by simp [collatzStep, he]
      _ = 4608 * z + 4553 := by omega
  have st3 : collatzStep (4608 * z + 4553) = 13824 * z + 13660 := by
    have ho : ¬ Even (4608 * z + 4553) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (4608 * z + 4553) = 3 * (4608 * z + 4553) + 1 := by simp [collatzStep, ho]
      _ = 13824 * z + 13660 := by ring
  have st4 : collatzStep (13824 * z + 13660) = 6912 * z + 6830 := by
    have he : Even (13824 * z + 13660) := ⟨6912 * z + 6830, by ring⟩
    calc collatzStep (13824 * z + 13660) = (13824 * z + 13660) / 2 := by simp [collatzStep, he]
      _ = 6912 * z + 6830 := by omega
  have st5 : collatzStep (6912 * z + 6830) = 3456 * z + 3415 := by
    have he : Even (6912 * z + 6830) := ⟨3456 * z + 3415, by ring⟩
    calc collatzStep (6912 * z + 6830) = (6912 * z + 6830) / 2 := by simp [collatzStep, he]
      _ = 3456 * z + 3415 := by omega
  have st6 : collatzStep (3456 * z + 3415) = 10368 * z + 10246 := by
    have ho : ¬ Even (3456 * z + 3415) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (3456 * z + 3415) = 3 * (3456 * z + 3415) + 1 := by simp [collatzStep, ho]
      _ = 10368 * z + 10246 := by ring
  have st7 : collatzStep (10368 * z + 10246) = 5184 * z + 5123 := by
    have he : Even (10368 * z + 10246) := ⟨5184 * z + 5123, by ring⟩
    calc collatzStep (10368 * z + 10246) = (10368 * z + 10246) / 2 := by simp [collatzStep, he]
      _ = 5184 * z + 5123 := by omega
  have st8 : collatzStep (5184 * z + 5123) = 15552 * z + 15370 := by
    have ho : ¬ Even (5184 * z + 5123) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (5184 * z + 5123) = 3 * (5184 * z + 5123) + 1 := by simp [collatzStep, ho]
      _ = 15552 * z + 15370 := by ring
  have st9 : collatzStep (15552 * z + 15370) = 7776 * z + 7685 := by
    have he : Even (15552 * z + 15370) := ⟨7776 * z + 7685, by ring⟩
    calc collatzStep (15552 * z + 15370) = (15552 * z + 15370) / 2 := by simp [collatzStep, he]
      _ = 7776 * z + 7685 := by omega
  have st10 : collatzStep (7776 * z + 7685) = 23328 * z + 23056 := by
    have ho : ¬ Even (7776 * z + 7685) := by
      rw [Nat.even_iff]
      omega
    calc collatzStep (7776 * z + 7685) = 3 * (7776 * z + 7685) + 1 := by simp [collatzStep, ho]
      _ = 23328 * z + 23056 := by ring
  have st11 : collatzStep (23328 * z + 23056) = 11664 * z + 11528 := by
    have he : Even (23328 * z + 23056) := ⟨11664 * z + 11528, by ring⟩
    calc collatzStep (23328 * z + 23056) = (23328 * z + 23056) / 2 := by simp [collatzStep, he]
      _ = 11664 * z + 11528 := by omega
  have st12 : collatzStep (11664 * z + 11528) = 5832 * z + 5764 := by
    have he : Even (11664 * z + 11528) := ⟨5832 * z + 5764, by ring⟩
    calc collatzStep (11664 * z + 11528) = (11664 * z + 11528) / 2 := by simp [collatzStep, he]
      _ = 5832 * z + 5764 := by omega
  have st13 : collatzStep (5832 * z + 5764) = 2916 * z + 2882 := by
    have he : Even (5832 * z + 5764) := ⟨2916 * z + 2882, by ring⟩
    calc collatzStep (5832 * z + 5764) = (5832 * z + 5764) / 2 := by simp [collatzStep, he]
      _ = 2916 * z + 2882 := by omega
  have st14 : collatzStep (2916 * z + 2882) = 1458 * z + 1441 := by
    have he : Even (2916 * z + 2882) := ⟨1458 * z + 1441, by ring⟩
    calc collatzStep (2916 * z + 2882) = (2916 * z + 2882) / 2 := by simp [collatzStep, he]
      _ = 1458 * z + 1441 := by omega
  have hit : collatzStep^[14] (fam (1024 * z + 1011)) = 1458 * z + 1441 := by
    have f0 : fam (1024 * z + 1011) = 3072 * z + 3035 := by
      change 2 + 3 * (1024 * z + 1011) = 3072 * z + 3035
      ring
    rw [f0]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id_eq]
    rw [st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13, st14]
  exact descends_of_odd_hit (1024 * z + 1011) (1458 * z + 1441) 14 (by omega) (by omega) hit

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
              · by_cases m32_21 : k % 32 = 21
                · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 32 * z + 21 := ⟨(k - 21) / 32, by omega⟩
                  obtain ⟨j, t', hjk, meet⟩ := descent_mod32_21 z
                  exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                · by_cases m64_5 : k % 64 = 5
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
                                  · by_cases m512_61 : k % 512 = 61
                                    · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 512 * z + 61 := ⟨(k - 61) / 512, by omega⟩
                                      obtain ⟨j, t', hjk, meet⟩ := descent_mod512_61 z
                                      exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                    · by_cases m512_293 : k % 512 = 293
                                      · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 512 * z + 293 := ⟨(k - 293) / 512, by omega⟩
                                        obtain ⟨j, t', hjk, meet⟩ := descent_mod512_293 z
                                        exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                      · by_cases m512_413 : k % 512 = 413
                                        · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 512 * z + 413 := ⟨(k - 413) / 512, by omega⟩
                                          obtain ⟨j, t', hjk, meet⟩ := descent_mod512_413 z
                                          exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                        · by_cases m512_493 : k % 512 = 493
                                          · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 512 * z + 493 := ⟨(k - 493) / 512, by omega⟩
                                            obtain ⟨j, t', hjk, meet⟩ := descent_mod512_493 z
                                            exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                          · by_cases m1024_157 : k % 1024 = 157
                                            · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 157 := ⟨(k - 157) / 1024, by omega⟩
                                              obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_157 z
                                              exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                            · by_cases m1024_237 : k % 1024 = 237
                                              · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 237 := ⟨(k - 237) / 1024, by omega⟩
                                                obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_237 z
                                                exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                              · by_cases m1024_317 : k % 1024 = 317
                                                · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 317 := ⟨(k - 317) / 1024, by omega⟩
                                                  obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_317 z
                                                  exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                · by_cases m1024_549 : k % 1024 = 549
                                                  · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 549 := ⟨(k - 549) / 1024, by omega⟩
                                                    obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_549 z
                                                    exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                  · by_cases m1024_685 : k % 1024 = 685
                                                    · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 685 := ⟨(k - 685) / 1024, by omega⟩
                                                      obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_685 z
                                                      exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                    · by_cases m1024_765 : k % 1024 = 765
                                                      · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 765 := ⟨(k - 765) / 1024, by omega⟩
                                                        obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_765 z
                                                        exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                      · by_cases m1024_973 : k % 1024 = 973
                                                        · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 973 := ⟨(k - 973) / 1024, by omega⟩
                                                          obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_973 z
                                                          exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                        · obtain ⟨u, t, hu, hub, hit⟩ := descent5 k (Nat.pos_of_ne_zero hk) mod85 m32_21 m64_5 m256_29 m256_93 m256_101 m256_109 m256_165 m256_189 m256_221 m256_229 m512_61 m512_293 m512_413 m512_493 m1024_157 m1024_237 m1024_317 m1024_549 m1024_685 m1024_765 m1024_973
                                                          obtain ⟨j, t', hjk, meet⟩ := descends_of_odd_hit k u t hu hub hit
                                                          exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
              · have mod3 : k % 4 = 3 := by omega
                by_cases m32_27 : k % 32 = 27
                · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 32 * z + 27 := ⟨(k - 27) / 32, by omega⟩
                  obtain ⟨j, t', hjk, meet⟩ := descent_mod32_27 z
                  exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                · by_cases m64_43 : k % 64 = 43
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
                                              · by_cases m512_19 : k % 512 = 19
                                                · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 512 * z + 19 := ⟨(k - 19) / 512, by omega⟩
                                                  obtain ⟨j, t', hjk, meet⟩ := descent_mod512_19 z
                                                  exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                · by_cases m512_99 : k % 512 = 99
                                                  · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 512 * z + 99 := ⟨(k - 99) / 512, by omega⟩
                                                    obtain ⟨j, t', hjk, meet⟩ := descent_mod512_99 z
                                                    exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                  · by_cases m512_135 : k % 512 = 135
                                                    · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 512 * z + 135 := ⟨(k - 135) / 512, by omega⟩
                                                      obtain ⟨j, t', hjk, meet⟩ := descent_mod512_135 z
                                                      exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                    · by_cases m512_175 : k % 512 = 175
                                                      · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 512 * z + 175 := ⟨(k - 175) / 512, by omega⟩
                                                        obtain ⟨j, t', hjk, meet⟩ := descent_mod512_175 z
                                                        exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                      · by_cases m512_215 : k % 512 = 215
                                                        · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 512 * z + 215 := ⟨(k - 215) / 512, by omega⟩
                                                          obtain ⟨j, t', hjk, meet⟩ := descent_mod512_215 z
                                                          exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                        · by_cases m512_295 : k % 512 = 295
                                                          · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 512 * z + 295 := ⟨(k - 295) / 512, by omega⟩
                                                            obtain ⟨j, t', hjk, meet⟩ := descent_mod512_295 z
                                                            exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                          · by_cases m512_331 : k % 512 = 331
                                                            · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 512 * z + 331 := ⟨(k - 331) / 512, by omega⟩
                                                              obtain ⟨j, t', hjk, meet⟩ := descent_mod512_331 z
                                                              exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                            · by_cases m512_451 : k % 512 = 451
                                                              · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 512 * z + 451 := ⟨(k - 451) / 512, by omega⟩
                                                                obtain ⟨j, t', hjk, meet⟩ := descent_mod512_451 z
                                                                exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                              · by_cases m1024_39 : k % 1024 = 39
                                                                · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 39 := ⟨(k - 39) / 1024, by omega⟩
                                                                  obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_39 z
                                                                  exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                · by_cases m1024_143 : k % 1024 = 143
                                                                  · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 143 := ⟨(k - 143) / 1024, by omega⟩
                                                                    obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_143 z
                                                                    exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                  · by_cases m1024_195 : k % 1024 = 195
                                                                    · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 195 := ⟨(k - 195) / 1024, by omega⟩
                                                                      obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_195 z
                                                                      exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                    · by_cases m1024_275 : k % 1024 = 275
                                                                      · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 275 := ⟨(k - 275) / 1024, by omega⟩
                                                                        obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_275 z
                                                                        exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                      · by_cases m1024_355 : k % 1024 = 355
                                                                        · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 355 := ⟨(k - 355) / 1024, by omega⟩
                                                                          obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_355 z
                                                                          exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                        · by_cases m1024_407 : k % 1024 = 407
                                                                          · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 407 := ⟨(k - 407) / 1024, by omega⟩
                                                                            obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_407 z
                                                                            exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                          · by_cases m1024_431 : k % 1024 = 431
                                                                            · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 431 := ⟨(k - 431) / 1024, by omega⟩
                                                                              obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_431 z
                                                                              exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                            · by_cases m1024_487 : k % 1024 = 487
                                                                              · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 487 := ⟨(k - 487) / 1024, by omega⟩
                                                                                obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_487 z
                                                                                exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                              · by_cases m1024_587 : k % 1024 = 587
                                                                                · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 587 := ⟨(k - 587) / 1024, by omega⟩
                                                                                  obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_587 z
                                                                                  exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                                · by_cases m1024_695 : k % 1024 = 695
                                                                                  · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 695 := ⟨(k - 695) / 1024, by omega⟩
                                                                                    obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_695 z
                                                                                    exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                                  · by_cases m1024_723 : k % 1024 = 723
                                                                                    · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 723 := ⟨(k - 723) / 1024, by omega⟩
                                                                                      obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_723 z
                                                                                      exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                                    · by_cases m1024_799 : k % 1024 = 799
                                                                                      · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 799 := ⟨(k - 799) / 1024, by omega⟩
                                                                                        obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_799 z
                                                                                        exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                                      · by_cases m1024_803 : k % 1024 = 803
                                                                                        · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 803 := ⟨(k - 803) / 1024, by omega⟩
                                                                                          obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_803 z
                                                                                          exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                                        · by_cases m1024_879 : k % 1024 = 879
                                                                                          · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 879 := ⟨(k - 879) / 1024, by omega⟩
                                                                                            obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_879 z
                                                                                            exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                                          · by_cases m1024_903 : k % 1024 = 903
                                                                                            · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 903 := ⟨(k - 903) / 1024, by omega⟩
                                                                                              obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_903 z
                                                                                              exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                                            · by_cases m1024_983 : k % 1024 = 983
                                                                                              · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 983 := ⟨(k - 983) / 1024, by omega⟩
                                                                                                obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_983 z
                                                                                                exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                                              · by_cases m1024_1011 : k % 1024 = 1011
                                                                                                · obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = 1024 * z + 1011 := ⟨(k - 1011) / 1024, by omega⟩
                                                                                                  obtain ⟨j, t', hjk, meet⟩ := descent_mod1024_1011 z
                                                                                                  exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
                                                                                                · obtain ⟨u, t, hu, hub, hit⟩ := descent3 k (Nat.pos_of_ne_zero hk) mod3 m32_27 m64_43 m256_3 m256_7 m256_11 m256_47 m256_67 m256_71 m256_87 m256_131 m256_139 m256_147 m256_167 m256_199 m256_203 m256_227 m512_19 m512_99 m512_135 m512_175 m512_215 m512_295 m512_331 m512_451 m1024_39 m1024_143 m1024_195 m1024_275 m1024_355 m1024_407 m1024_431 m1024_487 m1024_587 m1024_695 m1024_723 m1024_799 m1024_803 m1024_879 m1024_903 m1024_983 m1024_1011
                                                                                                  obtain ⟨j, t', hjk, meet⟩ := descends_of_odd_hit k u t hu hub hit
                                                                                                  exact good_of_meet (ih j hjk) ⟨t', 0, by simpa using meet⟩
  obtain ⟨k, t, hit⟩ := hits_family n hn
  exact good_of_meet (family_good k) ⟨t, 0, by simpa using hit⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R16
