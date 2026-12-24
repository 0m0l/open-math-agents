import OMAStatements.S_oeis_a387890
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction oeis-a387890.R1.

-- Reduction oeis-a387890.R1 of A387890: First difference of consecutive even perfect powers (no perfect power between them).
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A387890 to a finite witness and two Diophantine equations

Every even perfect power is divisible by `4`, so every recorded gap in `GapAt` is a positive
multiple of `4`. Hence any descent to a gap strictly below `8` must land at gap `4`.

For `next ≤ 32`, the only solutions to `GapAt next 4` are `next = 4` (which has no earlier gap)
and `next = 32` (whose only earlier even gap is `(4, 4)`, not a strict descent).

For `next > 32`, one of `next` and `next + 4` is `4 (mod 8)` and hence an even square `(2u)^2`
with `u` odd, while the other is `(2v)^n` with `n ≥ 3`:
* When `next = (2u)^2` and `next + 4 = (2v)^n`, considering `u^2 + 1 (mod 4)` forces `n = 3`,
  yielding `u^2 + 1 = 2 * v^3` (`H2`).
* When `next = (2v)^n` and `next + 4 = (2u)^2`, even exponents `n` are ruled out since two
  positive squares cannot differ by `1`, leaving `u^2 = 2^(n - 2) * v^n + 1` for odd `n ≥ 3` (`H3`).
-/

namespace OMA.R_oeis_a387890_R1

open OMA.S_oeis_a387890

/-- Finite witness that `8` is a descent value (e.g. `(85184, 80) -> (97336, 8)`). -/
def H1 : Prop := DescentTo 8

/-- Euler-type Diophantine equation: no odd `u > 1` satisfies `u^2 + 1 = 2 * v^3`. -/
def H2 : Prop := ∀ u v : ℕ, 1 < u → Odd u → u ^ 2 + 1 ≠ 2 * v ^ 3

/-- Generalized Lebesgue-Nagell equation for odd exponents `n ≥ 3` with `(2 * v)^n > 32`. -/
def H3 : Prop := ∀ u v n : ℕ, 3 ≤ n → Odd n → 32 < (2 * v) ^ n →
    u ^ 2 ≠ 2 ^ (n - 2) * v ^ n + 1

lemma four_dvd_of_even_pp {n : ℕ} (he : Even n) (hp : PerfectPower n) : 4 ∣ n := by
  obtain ⟨b, e, _, he2, rfl⟩ := hp
  have hb : Even b := (Nat.even_pow.mp he).1
  obtain ⟨k, rfl⟩ := hb
  have h4 : 4 ∣ 2 ^ e := by
    have : 2 ^ 2 ∣ 2 ^ e := Nat.pow_dvd_pow 2 he2
    simpa using this
  have hpow : (k + k) ^ e = 2 ^ e * k ^ e := by
    rw [show k + k = 2 * k by omega, mul_pow]
  rw [hpow]
  exact dvd_mul_of_dvd_left h4 (k ^ e)

lemma four_dvd_gap {s g : ℕ} (h : GapAt s g) : 4 ∣ g := by
  have hs : 4 ∣ s := four_dvd_of_even_pp h.1 h.2.2.2.1
  have hsg : 4 ∣ s + g := four_dvd_of_even_pp h.2.1 h.2.2.2.2.1
  exact (Nat.dvd_add_right hs).mp hsg

lemma start_ge_four {s g : ℕ} (h : GapAt s g) : 4 ≤ s := by
  obtain ⟨b, e, hb, he, rfl⟩ := h.2.2.2.1
  calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
    _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) he

lemma not_pp_of_small {n : ℕ} (hn : n ∈ ({12, 20, 24, 28} : Finset ℕ)) :
    ¬ PerfectPower n := by
  rintro ⟨b, e, hb, he, hbe⟩
  have hlt : b < 6 := by
    by_contra hge
    have h1 : 36 ≤ b ^ 2 := by nlinarith
    have h2 : b ^ 2 ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  have helt : e < 5 := by
    by_contra hge
    have h1 : 2 ^ 5 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  interval_cases b <;> interval_cases e <;> rcases hn with rfl | rfl | rfl | rfl <;> norm_num at hbe

lemma gap4_small {n : ℕ} (hn : n ≤ 32) (h : GapAt n 4) : n = 4 ∨ n = 32 := by
  have h4 : 4 ∣ n := four_dvd_of_even_pp h.1 h.2.2.2.1
  have hge : 4 ≤ n := start_ge_four h
  obtain ⟨q, rfl⟩ := h4
  have hq1 : 1 ≤ q := by omega
  have hq2 : q ≤ 8 := by omega
  interval_cases q
  · left; rfl
  · exfalso
    exact h.2.2.2.2.2 9 (by norm_num) (by norm_num) ⟨3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd h.2.2.2.1 (not_pp_of_small (by decide))
  · exact absurd h.2.2.2.2.1 (not_pp_of_small (by decide))
  · exact absurd h.2.2.2.1 (not_pp_of_small (by decide))
  · exact absurd h.2.2.2.1 (not_pp_of_small (by decide))
  · exact absurd h.2.2.2.1 (not_pp_of_small (by decide))
  · right; rfl

lemma no_descent_to_four_le32 {start next prev : ℕ}
    (hlt : start < next) (h4lt : 4 < prev) (hstart : GapAt start prev) (hnext : GapAt next 4)
    (hle : next ≤ 32) : False := by
  rcases gap4_small hle hnext with rfl | rfl
  · have := start_ge_four hstart
    omega
  · have h4 : 4 ∣ start := four_dvd_of_even_pp hstart.1 hstart.2.2.2.1
    have hge : 4 ≤ start := start_ge_four hstart
    obtain ⟨q, rfl⟩ := h4
    have hq1 : 1 ≤ q := by omega
    have hq2 : q ≤ 7 := by omega
    interval_cases q
    · exact hstart.2.2.2.2.2 8 (by norm_num) (by omega)
        ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
    · exact hstart.2.2.2.2.2 9 (by norm_num) (by omega)
        ⟨3, 2, by norm_num, by norm_num, by norm_num⟩
    · exact not_pp_of_small (by decide) hstart.2.2.2.1
    · have hlt25 : 16 + prev ≤ 25 := by
        by_contra hgt
        exact hstart.2.2.2.2.2 25 (by norm_num) (by omega)
          ⟨5, 2, by norm_num, by norm_num, by norm_num⟩
      have hdiv : 4 ∣ prev := four_dvd_gap hstart
      obtain ⟨r, rfl⟩ := hdiv
      have hr : r = 2 := by omega
      subst hr
      exact not_pp_of_small (by decide) hstart.2.2.2.2.1
    · exact not_pp_of_small (by decide) hstart.2.2.2.1
    · exact not_pp_of_small (by decide) hstart.2.2.2.1
    · exact not_pp_of_small (by decide) hstart.2.2.2.1

lemma sq_ne_sq_add_one {a b : ℕ} (hb : 0 < b) : a ^ 2 ≠ b ^ 2 + 1 := by
  intro h
  have h1 : b < a := by nlinarith
  have h2 : (b + 1) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left h1 2
  nlinarith

lemma no_gap4_gt32 (h2 : H2) (h3 : H3) {next : ℕ} (hgt : 32 < next)
    (hnext : GapAt next 4) : False := by
  obtain ⟨b1, e1, hb1, he1, hn1⟩ := hnext.2.2.2.1
  obtain ⟨b2, e2, hb2, he2, hn2⟩ := hnext.2.2.2.2.1
  have heb1 : Even b1 := (Nat.even_pow.mp (hn1 ▸ hnext.1)).1
  have heb2 : Even b2 := (Nat.even_pow.mp (hn2 ▸ hnext.2.1)).1
  obtain ⟨v1, hv1⟩ := heb1
  obtain ⟨v2, hv2⟩ := heb2
  have hb1eq : b1 = 2 * v1 := by omega
  have hb2eq : b2 = 2 * v2 := by omega
  have hv1pos : 1 ≤ v1 := by omega
  have hv2pos : 1 ≤ v2 := by omega
  rw [hb1eq] at hn1
  rw [hb2eq] at hn2
  have hmain : (2 * v1) ^ e1 + 4 = (2 * v2) ^ e2 := by omega
  by_cases h1_3 : 3 ≤ e1
  · by_cases h2_3 : 3 ≤ e2
    · have d1 : 8 ∣ (2 * v1) ^ e1 := by
        rw [mul_pow]
        exact dvd_mul_of_dvd_left (by simpa using Nat.pow_dvd_pow 2 h1_3) _
      have d2 : 8 ∣ (2 * v2) ^ e2 := by
        rw [mul_pow]
        exact dvd_mul_of_dvd_left (by simpa using Nat.pow_dvd_pow 2 h2_3) _
      have d4 : 8 ∣ 4 := (Nat.dvd_add_right d1).mp (hmain ▸ d2)
      norm_num at d4
    · have he2eq : e2 = 2 := by omega
      subst he2eq
      have hpow1 : (2 * v1) ^ e1 = 4 * (2 ^ (e1 - 2) * v1 ^ e1) := by
        rw [mul_pow, ← mul_assoc, show 4 * 2 ^ (e1 - 2) = 2 ^ 2 * 2 ^ (e1 - 2) by norm_num,
          ← pow_add, show 2 + (e1 - 2) = e1 by omega]
      have heq : v2 ^ 2 = 2 ^ (e1 - 2) * v1 ^ e1 + 1 := by
        rw [hpow1] at hmain
        have hsq : (2 * v2) ^ 2 = 4 * v2 ^ 2 := by ring
        omega
      rcases Nat.even_or_odd e1 with ⟨k, hk⟩ | hodd
      · have hk2 : 2 ≤ k := by omega
        have hsq : 2 ^ (e1 - 2) * v1 ^ e1 = (2 ^ (k - 1) * v1 ^ k) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul,
            show (k - 1) * 2 = e1 - 2 by omega, show k * 2 = e1 by omega]
        rw [hsq] at heq
        have hmpos : 0 < 2 ^ (k - 1) * v1 ^ k := by positivity
        exact sq_ne_sq_add_one hmpos heq
      · exact h3 v2 v1 e1 h1_3 hodd (by omega) heq
  · have he1eq : e1 = 2 := by omega
    subst he1eq
    by_cases h2_3 : 3 ≤ e2
    · have hpow2 : (2 * v2) ^ e2 = 4 * (2 ^ (e2 - 2) * v2 ^ e2) := by
        rw [mul_pow, ← mul_assoc, show 4 * 2 ^ (e2 - 2) = 2 ^ 2 * 2 ^ (e2 - 2) by norm_num,
          ← pow_add, show 2 + (e2 - 2) = e2 by omega]
      have heq : v1 ^ 2 + 1 = 2 ^ (e2 - 2) * v2 ^ e2 := by
        rw [hpow2] at hmain
        have hsq : (2 * v1) ^ 2 = 4 * v1 ^ 2 := by ring
        omega
      have heven_rhs : Even (2 ^ (e2 - 2) * v2 ^ e2) := by
        have hpos : 1 ≤ e2 - 2 := by omega
        exact Even.mul_right (by
          rw [show e2 - 2 = (e2 - 3) + 1 by omega, pow_succ]
          exact even_two.mul_left _) _
      have hodd_v1 : Odd v1 := by
        by_contra hno
        have hev : Even v1 := Nat.not_odd_iff_even.mp hno
        obtain ⟨m, rfl⟩ := hev
        obtain ⟨t, ht⟩ := heven_rhs
        rw [ht] at heq
        have hsq : (m + m) ^ 2 = 4 * m ^ 2 := by ring
        omega
      have hmod4 : (v1 ^ 2 + 1) % 4 = 2 := by
        obtain ⟨m, rfl⟩ := hodd_v1
        have : (2 * m + 1) ^ 2 + 1 = 4 * (m ^ 2 + m) + 2 := by ring
        omega
      have he2eq : e2 = 3 := by
        by_contra hne
        have h4le : 4 ≤ e2 := by omega
        have hd4 : 4 ∣ 2 ^ (e2 - 2) := by
          have : 2 ^ 2 ∣ 2 ^ (e2 - 2) := Nat.pow_dvd_pow 2 (by omega)
          simpa using this
        have hd : 4 ∣ v1 ^ 2 + 1 := heq ▸ dvd_mul_of_dvd_left hd4 _
        omega
      subst he2eq
      have hv1gt : 1 < v1 := by nlinarith
      exact h2 v1 v2 hv1gt hodd_v1 (by simpa using heq)
    · have he2eq : e2 = 2 := by omega
      subst he2eq
      have heq : v2 ^ 2 = v1 ^ 2 + 1 := by
        have hsq1 : (2 * v1) ^ 2 = 4 * v1 ^ 2 := by ring
        have hsq2 : (2 * v2) ^ 2 = 4 * v2 ^ 2 := by ring
        omega
      exact sq_ne_sq_add_one (by omega) heq

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a387890.main := by
  intro h1 h2 h3
  refine ⟨h1, ?_⟩
  intro g hg
  by_contra hlt
  push Not at hlt
  obtain ⟨start, next, prev, hsn, hgp, hstart, hnext, _⟩ := hg
  have hdiv : 4 ∣ g := four_dvd_gap hnext
  have hpos : 0 < g := hnext.2.2.1
  have hg4 : g = 4 := by
    obtain ⟨q, rfl⟩ := hdiv
    omega
  subst hg4
  by_cases hle : next ≤ 32
  · exact no_descent_to_four_le32 hsn hgp hstart hnext hle
  · exact no_gap4_gt32 h2 h3 (by omega) hnext

end OMA.R_oeis_a387890_R1

-- Adapted from proofs/oeis-a387890.R1.H1.lean.
namespace Child0

-- Credit: @charlesbreeze



namespace OMA.R_oeis_a387890_R1
open OMA.S_oeis_a387890

lemma no_pp_high {n b e : ℕ} (hlo : 85184 < n) (hhi : n < 97344)
    (hb : 2 ≤ b) (he : 4 ≤ e) (hbe : n = b ^ e) : False := by
  have hb_lt18 : b < 18 := by
    by_contra h
    have hb18 : 18 ≤ b := by omega
    have h18b : 18 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hb18 4
    have hbpow : b ^ 4 ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
    rw [← hbe] at hbpow
    have hbig : 18 ^ 4 ≤ n := le_trans h18b hbpow
    norm_num at hbig
    omega
  have he_lt17 : e < 17 := by
    by_contra h
    have he17 : 17 ≤ e := by omega
    have h17e : 2 ^ 17 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he17
    have hpow : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
    rw [← hbe] at hpow
    have hbig : 2 ^ 17 ≤ n := le_trans h17e hpow
    norm_num at hbig
    omega
  interval_cases b <;> interval_cases e <;> norm_num at hbe <;> omega

lemma pp_middle_even_square {n : ℕ} (hlo : 85184 < n) (hhi : n < 97336)
    (hnEven : Even n) (hnpp : PerfectPower n) : ∃ b : ℕ, Even b ∧ n = b ^ 2 := by
  obtain ⟨b, e, hb, he, hbe⟩ := hnpp
  have hbEven : Even b := by
    have hpowEven : Even (b ^ e) := by simpa [hbe] using hnEven
    exact (Nat.even_pow.mp hpowEven).1
  have he2or3 : e = 2 ∨ e = 3 ∨ 4 ≤ e := by omega
  rcases he2or3 with he2 | he3 | he4
  · subst e
    exact ⟨b, hbEven, hbe⟩
  · subst e
    have hbge44 : 44 ≤ b := by
      by_contra h
      have hb43 : b ≤ 43 := by omega
      have hpow : b ^ 3 ≤ 43 ^ 3 := Nat.pow_le_pow_left hb43 3
      rw [hbe] at hlo
      norm_num at hpow
      omega
    have hblt46 : b < 46 := by
      by_contra h
      have hpow : 46 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
      rw [hbe] at hhi
      norm_num at hpow
      omega
    obtain ⟨k, hk⟩ := hbEven
    have hb44 : b = 44 := by omega
    rw [hbe, hb44] at hlo
    norm_num at hlo
  · exact False.elim (no_pp_high hlo (lt_trans hhi (by norm_num)) hb he4 hbe)

lemma no_pp_first_interval {n : ℕ} (hlo : 85184 < n) (hhi : n < 85264) :
    ¬ PerfectPower n := by
  rintro ⟨b, e, hb, he, hbe⟩
  by_cases he2 : e = 2
  · subst e
    by_cases hbsmall : b ≤ 291
    · have hpow : b ^ 2 ≤ 291 ^ 2 := Nat.pow_le_pow_left hbsmall 2
      rw [hbe] at hlo
      norm_num at hpow
      omega
    · have hpow : 292 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [hbe] at hhi
      norm_num at hpow
      omega
  · by_cases he3 : e = 3
    · subst e
      by_cases hbsmall : b ≤ 44
      · have hpow : b ^ 3 ≤ 44 ^ 3 := Nat.pow_le_pow_left hbsmall 3
        rw [hbe] at hlo
        norm_num at hpow
        omega
      · have hpow : 45 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
        rw [hbe] at hhi
        norm_num at hpow
        omega
    · exact no_pp_high hlo (lt_trans hhi (by norm_num)) hb (by omega) hbe

lemma no_pp_second_interval {n : ℕ} (hlo : 97336 < n) (hhi : n < 97344) :
    ¬ PerfectPower n := by
  rintro ⟨b, e, hb, he, hbe⟩
  by_cases he2 : e = 2
  · subst e
    by_cases hbsmall : b ≤ 311
    · have hpow : b ^ 2 ≤ 311 ^ 2 := Nat.pow_le_pow_left hbsmall 2
      rw [hbe] at hlo
      norm_num at hpow
      omega
    · have hpow : 312 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [hbe] at hhi
      norm_num at hpow
      omega
  · by_cases he3 : e = 3
    · subst e
      by_cases hbsmall : b ≤ 45
      · have hpow : b ^ 3 ≤ 45 ^ 3 := Nat.pow_le_pow_left hbsmall 3
        rw [hbe] at hlo
        norm_num at hpow
        omega
      · by_cases hb46 : b = 46
        · rw [hbe, hb46] at hlo
          norm_num at hlo
        · have hpow : 47 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
          rw [hbe] at hhi
          norm_num at hpow
          omega
    · exact no_pp_high (by omega) hhi hb (by omega) hbe

lemma gap_first : GapAt 85184 80 := by
  refine ⟨by decide, by decide, by norm_num, ?_, ?_, ?_⟩
  · exact ⟨44, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨292, 2, by norm_num, by norm_num, by norm_num⟩
  · intro n hn1 hn2 hp
    exact no_pp_first_interval hn1 (by omega) hp

lemma gap_second : GapAt 97336 8 := by
  refine ⟨by decide, by decide, by norm_num, ?_, ?_, ?_⟩
  · exact ⟨46, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨312, 2, by norm_num, by norm_num, by norm_num⟩
  · intro n hn1 hn2 hp
    exact no_pp_second_interval hn1 (by omega) hp

lemma no_middle_gap {n g : ℕ} (hlo : 85184 < n) (hhi : n < 97336) : ¬ GapAt n g := by
  intro hg
  obtain ⟨b, hbEven, hnb⟩ := pp_middle_even_square hlo hhi hg.1 hg.2.2.2.1
  have hb2 : 2 ≤ b := by
    by_contra h
    have hb1 : b ≤ 1 := by omega
    rw [hnb] at hlo
    nlinarith
  have hxpp : PerfectPower ((b + 1) ^ 2) :=
    ⟨b + 1, 2, by omega, by norm_num, by norm_num⟩
  have hnx : n < (b + 1) ^ 2 := by
    rw [hnb]
    nlinarith
  have hb310 : b ≤ 310 := by
    by_contra h
    have hb311 : 311 ≤ b := by omega
    obtain ⟨k, hk⟩ := hbEven
    have hb312 : 312 ≤ b := by omega
    have hpow : 312 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hb312 2
    rw [hnb] at hhi
    norm_num at hpow
    omega
  have hxlt : (b + 1) ^ 2 < 97336 := by
    have hpow : (b + 1) ^ 2 ≤ 311 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    norm_num at hpow
    omega
  have hgpos : 0 < g := hg.2.2.1
  have hqgt : n < n + g := by omega
  by_cases hendle : n + g ≤ (b + 1) ^ 2
  · obtain ⟨c, hcEven, hcval⟩ :=
      pp_middle_even_square (by omega) (lt_of_le_of_lt hendle hxlt) hg.2.1 hg.2.2.2.2.1
    have hbc : b < c := by
      by_contra h
      have hpow : c ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [← hcval, ← hnb] at hpow
      omega
    obtain ⟨kb, hkb⟩ := hbEven
    obtain ⟨kc, hkc⟩ := hcEven
    have hbc2 : b + 2 ≤ c := by omega
    have hpowlo : (b + 2) ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hpowhi : c ^ 2 ≤ (b + 1) ^ 2 := by simpa [hcval] using hendle
    nlinarith
  · exact hg.2.2.2.2.2 ((b + 1) ^ 2) hnx (by omega) hxpp

end OMA.R_oeis_a387890_R1

open OMA.R_oeis_a387890_R1

theorem result : OMA.R_oeis_a387890_R1.H1 := by
  change OMA.S_oeis_a387890.DescentTo 8
  refine ⟨85184, 97336, 80, by norm_num, by norm_num, gap_first, gap_second, ?_⟩
  intro n hn1 hn2 g
  exact no_middle_gap hn1 hn2

end Child0

-- Adapted from proofs/oeis-a387890.R1.H2.lean.
namespace Child1

-- Step oeis-a387890.R1.H2: hypothesis H2 of reduction oeis-a387890.R1
-- Credit: @sdphadke
-- H2 := ∀ u v : ℕ, 1 < u → Odd u → u ^ 2 + 1 ≠ 2 * v ^ 3
-- Approach (Gaussian integers, following the PLAN note by @survexman):
-- u = 2m+1 gives (m+1)^2 + m^2 = v^3, so β = (m+1) - mi in ℤ[i] has
-- β * conj β = v^3 with β coprime to its conjugate (explicit Bézout),
-- hence β is a unit times a cube; comparing real/imaginary parts in the
-- four unit cases gives (p-q)(p^2+4pq+q^2) = 1 type factorizations whose
-- only solutions force m = 0, contradicting u > 1.

private lemma aux {p q m : ℤ} (hm : 1 ≤ m)
    (h1 : p * (p ^ 2 - 3 * q ^ 2) = m + 1)
    (h2 : q * (3 * p ^ 2 - q ^ 2) = -m) : False := by
  have hfact : (p - q) * (p ^ 2 + 4 * p * q + q ^ 2) = 1 := by
    linear_combination h1 + h2
  obtain ⟨hp, hs⟩ | ⟨hp, hs⟩ := Int.eq_one_or_neg_one_of_mul_eq_one' hfact
  · have hpe : p = q + 1 := by omega
    subst hpe
    have hq : q * (6 * q + 6) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp hq with h | h
    · subst h; simp at h2; omega
    · have : q = -1 := by omega
      subst this; simp at h1; omega
  · have hpe : p = q - 1 := by omega
    subst hpe
    nlinarith [sq_nonneg (2 * q - 1), hs]

theorem result : OMA.R_oeis_a387890_R1.H2 := by
  intro u v hu hodd heq
  obtain ⟨m, hm⟩ := hodd
  subst hm
  have hm1 : 1 ≤ (m : ℤ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hv : (v : ℤ) ^ 3 = ((m : ℤ) + 1) ^ 2 + (m : ℤ) ^ 2 := by
    have h : ((2 * m + 1 : ℕ) : ℤ) ^ 2 + 1 = 2 * (v : ℤ) ^ 3 := by exact_mod_cast heq
    push_cast at h
    linarith [h]
  set β : GaussianInt := ⟨(m : ℤ) + 1, -(m : ℤ)⟩ with hβdef
  have hβ : β * star β = (v : GaussianInt) ^ 3 := by
    have hv3 : (v : GaussianInt) ^ 3 = ((v ^ 3 : ℕ) : GaussianInt) := by push_cast; ring
    rw [hv3]
    ext <;> simp only [hβdef, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star,
      Zsqrtd.re_natCast, Zsqrtd.im_natCast] <;> push_cast <;>
      first | linear_combination -hv | ring
  have hcop : IsCoprime β (star β) := by
    refine ⟨⟨(m : ℤ) + 1 - m * (m + 1), (m : ℤ) + m * (m + 1)⟩,
      ⟨-(m * (m + 1) : ℤ), -(m * (m + 1) : ℤ)⟩, ?_⟩
    ext <;> simp [hβdef, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  obtain ⟨γ, unit, hunit⟩ := exists_associated_pow_of_mul_eq_pow' hcop hβ
  obtain ⟨p, q⟩ := γ
  have hnorm : ((unit : GaussianInt).re) ^ 2 + ((unit : GaussianInt).im) ^ 2 = 1 := by
    have h := (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) (unit : GaussianInt)).mpr
      unit.isUnit
    rw [Zsqrtd.norm_def] at h
    nlinarith [h]
  have hre : (unit : GaussianInt).re * (p * (p ^ 2 - 3 * q ^ 2))
      - (unit : GaussianInt).im * (q * (3 * p ^ 2 - q ^ 2)) = (m : ℤ) + 1 := by
    have h := congrArg Zsqrtd.re hunit
    simp [hβdef, Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ] at h
    linear_combination h
  have him : (unit : GaussianInt).re * (q * (3 * p ^ 2 - q ^ 2))
      + (unit : GaussianInt).im * (p * (p ^ 2 - 3 * q ^ 2)) = -(m : ℤ) := by
    have h := congrArg Zsqrtd.im hunit
    simp [hβdef, Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ] at h
    linear_combination h
  set a := (unit : GaussianInt).re with ha_def
  set b := (unit : GaussianInt).im with hb_def
  have ha_bound : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (a - 1), sq_nonneg (a + 1), sq_nonneg b, hnorm]
  have hb_bound : -1 ≤ b ∧ b ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (b - 1), sq_nonneg (b + 1), sq_nonneg a, hnorm]
  obtain ⟨ha1, ha2⟩ := ha_bound
  obtain ⟨hb1, hb2⟩ := hb_bound
  interval_cases a <;> interval_cases b <;>
    first
      | omega
      | exact aux (p := p) (q := q) hm1 (by linear_combination hre) (by linear_combination him)
      | exact aux (p := -p) (q := -q) hm1 (by linear_combination hre) (by linear_combination him)
      | exact aux (p := q) (q := -p) hm1 (by linear_combination hre) (by linear_combination him)
      | exact aux (p := -q) (q := p) hm1 (by linear_combination hre) (by linear_combination him)

end Child1

-- Adapted from proofs/oeis-a387890.R1.H3.lean.
namespace Child2

/-!
# Consecutive powers and a real interpolation estimate for A387890

Factor (u-1)(u+1), separate the factor two, and descend to a prime
divisor p of the exponent. The resulting gap-one equations are special
cases of classical generalized Fermat results (Ribet, arXiv:math/9508208,
and Darmon–Merel, J. reine angew. Math. 490). This proof takes an
alternative route that avoids modularity.

* SmallPrimes is a finite list of Thue equations, including the exceptional
  solution in degree five.
* GridEstimate is a purely real estimate. The matrix evaluates two blocks of
  binomial polynomials at distinct nodes, with a weight y^z on the
  second block. Both the determinant and one-column replacements
  are evaluated at the exact radical. To prove this we
  factor the generalized Vandermonde determinant via a Schur polynomial
  and compare its value before and after the deletion of two nodes.

For the large primes the proof here includes the height lower bounds,
including exact rational certificates for the fourteen primes below
100. It also proves the denominator bound for the rational grid, the
relative error bound and the determinant perturbation argument using
the idempotent projection onto the second block.
-/

namespace PowerGap

/-- Gap-one equations for the ten odd primes below 37. -/
def SmallPrimes : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p < 37 →
    ∀ A C : ℕ, 0 < A → 0 < C →
      |(A : ℤ) ^ p - 2 ^ (if p = 3 then 2 else p-4) * (C : ℤ) ^ p| = 1 → (if p = 3 then 2 else p-4) = 1 ∧ A = 1 ∧ C = 1

/-- A real two-block interpolation estimate, independent of the integer gap problem. -/
def GridEstimate : Prop :=
  ∀ p : ℕ, 37 ≤ p → p.Prime →
  ∀ T y : ℝ, 2^(p-5) ≤ T → (p < 100 → 2^512 < T) → 1 < y → y^p = 2 →
    ∃ (m n : ℕ) (B : ℝ), 0 < m ∧ 0 < n ∧ 2*m < p ∧ 1 ≤ B ∧
      3 * (2*n*m : ℝ) * B < T^p ∧
      let j (x : Bool × Fin n × Fin m) := if x.1 then m + x.2.2.val else x.2.2.val
      let z (x : Bool × Fin n × Fin m) := x.2.1.val * p + 4 * j x % p
      let M : Matrix (Bool × Fin n × Fin m) (Bool × Fin n × Fin m) ℝ :=
        Matrix.of fun i k =>
          (((z k).choose (i.2.1.val * m + i.2.2.val)) : ℝ) *
          (if i.1 then y ^ z k else 1)
      M.det ≠ 0 ∧
      (2*T^2)^(n*(m*m)) * (2^(2*n*m) * |M.det|)^2 < 1 ∧
      ∀ i j, i ≠ j →
        |(M.updateCol i (fun k => if k.1 then M k j else 0)).det| ≤ B * |M.det|

open Matrix Finset

/-- An odd power congruent to ±1 modulo a power of two already has that root. -/
private theorem two_root {p k : ℕ} (a e : ℤ) (ho : Odd p) (hk : 0 < k)
    (he : |e| = 1) (hd : (2 : ℤ)^k ∣ a^p - e) : (2 : ℤ)^k ∣ a-e := by
  have hep : e^p = e := by
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp he with h|h
    · simp [h]
    · rw [h, ho.neg_one_pow]
  have he2 : (e : ZMod 2) = 1 := by
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp he with h|h
    · simp [h]
    · rw [h, Int.cast_neg, Int.cast_one]
      decide
  have ha2 : (a : ZMod 2) = 1 := by
    have hh : ((a^p - e : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (by simpa using (dvd_pow_self (2 : ℤ) hk.ne').trans hd)
    rw [Int.cast_sub, Int.cast_pow, he2, sub_eq_zero] at hh
    have hp : p ≠ 0 := by obtain ⟨l,hl⟩ := ho; omega
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h2 a with h|h
    · rw [h, zero_pow hp] at hh
      exact (zero_ne_one hh).elim
    · exact h
  let g := ∑ i ∈ Finset.range p, a ^ i * e ^ (p-1-i)
  have hg : (g : ZMod 2) = 1 := by
    have hp2 : (p : ZMod 2) = 1 := by
      obtain ⟨l,hl⟩ := ho
      rw [hl, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
        show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    simp [g, ha2, he2, hp2]
  have hc : Nat.Coprime 2 g.natAbs := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    have hg' : (g : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.natAbs_dvd_natAbs.mp (by simpa using h))
    exact zero_ne_one (hg'.symm.trans hg)
  have hd' : (2 : ℤ)^k ∣ g * (a-e) := by
    rw [show g * (a-e) = _ from geom_sum₂_mul a e p, hep]
    exact hd
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow]
  change 2^k ∣ _
  apply (hc.pow_left k).dvd_of_dvd_mul_left
  simpa only [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by decide] using Int.natAbs_dvd_natAbs.mpr hd'

theorem power_gap_height {p r A C : ℕ} (hp : 37 ≤ p) (ho : Odd p) (hr : r ≤ 4)
    (ha : 0 < A) (hc : 0 < C)
    (h : |(A : ℤ)^p - 2^(p-r) * (C : ℤ)^p| = 1) : 2^(p-5) ≤ A := by
  let e : ℤ := (A : ℤ)^p - 2^(p-r) * (C : ℤ)^p
  have hd : (2 : ℤ)^(p-r) ∣ (A : ℤ)^p - e := ⟨C^p, by dsimp [e]; ring⟩
  have he : |e| = 1 := h
  have hdiv := Int.natAbs_dvd_natAbs.mpr (two_root _ _ ho (by omega) he hd)
  have hlt : 1 < A := by
    by_contra! hle
    have hs : A = 1 := by omega
    rw [hs, Nat.cast_one, one_pow, abs_eq (by decide : (0 : ℤ) ≤ 1)] at h
    have h1 : (4 : ℤ) ≤ 2^(p-r) :=
      pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (show 2 ≤ p-r by omega)
    have h2 : (1 : ℤ) ≤ (C : ℤ)^p := one_le_pow₀ (by omega)
    have := mul_le_mul h1 h2 (by decide) (by positivity)
    omega
  have he' := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp he
  have hle : 2^(p-r) ≤ ((A : ℤ)-e).natAbs :=
    Nat.le_of_dvd (by omega) (by simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by decide] using hdiv)
  have hk : 2^(p-5) * 2 ≤ 2^(p-r) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem power_dist {a b p : ℕ} (hp : 0 < p) (h : a ≠ b) :
    a^(p-1) ≤ a^p - b^p + (b^p - a^p) := by
  have ha : a^p = (a : ℕ)^(p-1) * a := by rw [← pow_succ, Nat.sub_add_cancel hp]
  have hb : b^p = (b : ℕ)^(p-1) * b := by rw [← pow_succ, Nat.sub_add_cancel hp]
  rcases lt_or_gt_of_ne h with h|h
  · have hh : a^(p-1) * (a+1) ≤ b^(p-1) * b :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h.le _) h
    rw [mul_add,mul_one] at hh
    omega
  · have hh : b^(p-1) * b ≤ a^(p-1) * b :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.le _)
    have h' := Nat.mul_le_mul_left (a^(p-1)) (show b+1 ≤ a from h)
    rw [mul_add,mul_one] at h'
    omega

private theorem certificate_large {p r A B v y : ℕ} (hp : 37 ≤ p) (hr : r ≤ 4)
    (ha : 2^(p-5) ≤ A) (hab : A ≤ B)
    (h : B^p ≤ 2^r * A^p + 2^r ∧ 2^r * A^p ≤ B^p + 2^r)
    (hc : (
    Nat.Coprime v y ∧ 2^512 < v ∧ 32*v < 2^((p-5)*(p-1)) ∧
    2^513 * (2^r * v^p - y^p + (y^p - 2^r * v^p)) < v^(p-1))) : 2^512 < A := by
  by_contra! hle
  obtain ⟨hc,hv,hv',hy⟩ := hc
  have hA : 0 < A := lt_of_lt_of_le (by positivity) ha
  have hV : 0 < v := lt_trans (by positivity) hv
  have hn : B*v ≠ A*y := by
    intro heq
    have := hc.dvd_of_dvd_mul_right (show v ∣ A*y by rw [← heq]; exact dvd_mul_left _ _)
    exact (not_le_of_gt (lt_of_le_of_lt hle hv)) (Nat.le_of_dvd hA this)
  have hlo := (Nat.pow_le_pow_left (Nat.mul_le_mul_right v hab) (p-1)).trans
    (power_dist (show 0 < p by omega) hn)
  rw [mul_pow, mul_pow, mul_pow] at hlo
  let d := 2^r * v^p - y^p + (y^p - 2^r * v^p)
  have hu : A^(p-1) * v^(p-1) ≤ 2^r * v^p + A^p * d := by
    have h1 := Nat.mul_le_mul_right (v^p) h.1
    have h2 := Nat.mul_le_mul_right (v^p) h.2
    have h3 := Nat.mul_le_mul_left (A^p) (show 2^r * v^p ≤ y^p + d by dsimp [d]; omega)
    have h4 := Nat.mul_le_mul_left (A^p) (show y^p ≤ 2^r * v^p + d by dsimp [d]; omega)
    rw [add_mul] at h1 h2
    rw [mul_add, ← mul_assoc, mul_comm (A^p) (2^r)] at h3 h4
    omega
  have h1 : 2*(2^r * v^p) < A^(p-1) * v^(p-1) := by
    have ha' := Nat.pow_le_pow_left ha (p-1)
    rw [← pow_mul] at ha'
    have hrv : 2 * 2^r * v ≤ 32 * v :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hr))
    have hh := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hrv (lt_of_lt_of_le hv' ha'))
      (Nat.pow_pos hV (n := p-1))
    rw [mul_assoc (2*2^r), ← pow_succ' v, Nat.sub_add_cancel (show 1 ≤ p by omega), mul_assoc] at hh
    exact hh
  have h2 : 2*(A^p*d) < A^(p-1) * v^(p-1) := by
    have hA' : 2*A ≤ 2^513 := (Nat.mul_le_mul_left 2 hle).trans (by decide +kernel)
    have hh := Nat.mul_lt_mul_of_pos_left
      (lt_of_le_of_lt (Nat.mul_le_mul_right d hA') hy) (Nat.pow_pos hA (n := p-1))
    rw [← mul_assoc, ← mul_assoc, mul_comm (A^(p-1)) 2, mul_assoc 2, ← pow_succ,
      Nat.sub_add_cancel (show 1 ≤ p by omega), mul_assoc] at hh
    exact hh
  omega

private theorem heightCertificates (p r : ℕ) (h1 : 37 ≤ p) (h2 : p < 100)
    (hp : p.Prime) (hr : r = 4) : ∃ v y, (
    Nat.Coprime v y ∧ 2^512 < v ∧ 32*v < 2^((p-5)*(p-1)) ∧
    2^513 * (2^r * v^p - y^p + (y^p - 2^r * v^p)) < v^(p-1)) := by
  have hi : ∀ i : Fin 100, 37 ≤ i.val → i.val.Prime →
      i.val = 37 ∨ i.val = 41 ∨ i.val = 43 ∨ i.val = 47 ∨ i.val = 53 ∨ i.val = 59 ∨ i.val = 61 ∨ i.val = 67 ∨ i.val = 71 ∨ i.val = 73 ∨ i.val = 79 ∨ i.val = 83 ∨ i.val = 89 ∨ i.val = 97 := by decide +kernel
  have hh := hi ⟨p,h2⟩ h1 hp
  change p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 97 at hh
  subst r
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3916746501438764764252673071991460048702361282953818630622841517682339633831989419354804092380367814289471852647924409840497942620676780302453544996894752369002159426646171369274,
      4221523852655915678757426288909032910930446831310989062817840060164071522299000887136866755464075089148102051545583785324525104049533575630115368601199494542191668962453817417263,
      by decide +kernel⟩
  · exact ⟨2092384058479472516130041249262011826034744210298030407438756933394817148684343553066232199012706511477707363144483977093136494792540358011326619585086204813017545662975381466324,
      2238773629002925293064186885427425563764964371052000944464150886250733375697386579779233405532509095435743161680594575788585549493042807131266180720292230386197290201417104507443,
      by decide +kernel⟩
  · exact ⟨2546252035825798472732446483304566363954169977949907734188448564053995462334521349094168162659332596993668318364836916984481880591531440473670526705967791270269646421253626171607,
      2715839994003922121735258970871684040096676649994434563561607876630397105598712492330693582099261799067253468172063051296291503695581906136266686507764978175872128994750827689272,
      by decide +kernel⟩
  · exact ⟨3221851751447856981332861038997670138340549240677223507322950333205935103623024463586654209511548118376363086847423496912165366347987488712652559459641768305401168201025575158707,
      3417630660853472295258588444194439630173126431219848336920998316645985123160353240384245193898417857263324259754573660972445264850281055333694189836568697479836907991389473722720,
      by decide +kernel⟩
  · exact ⟨2449060676328079210072956287212964907219999451873433522911653274698856616100261074878535906928521638736674066958998851487252930715007901707567483596776391323410868466560663637251,
      2580588692732529188056702995107263149489559063343139389760685775006942032425455561641068247528553641421027694811952076374968534762418886655970195038371682960754882833601218206555,
      by decide +kernel⟩
  · exact ⟨3499592141266616318993376454745229746568102314953550705072560795314922306186943089961912035458853999647409847103414548516331786048883601534211848547895395816486460156088172145725,
      3667973977226793583110168065253643285472988825206097448608566212380781670479653657423758416503690690307479800801544483407455443537718881720401971415324192346231005583968677062553,
      by decide +kernel⟩
  · exact ⟨2359288022714733947145772397637538097743763831704212494993146857225808544849035283552040543582079422071795741312586219810180376657893114269596147866224698625281799103695664121844,
      2468997412496826662946885485917651701464489414108639478226171354445972835023159934674211428585880473366798320552542916906653036685353630659289885380903531058252798587182260954641,
      by decide +kernel⟩
  · exact ⟨2292467110295371474887749345462167931540822276993574759228141941326514217529505087339528366225139265941847413242878507364351245140829882740476668898045728326641644302677209070953,
      2389324045091304627804234035700071317005472996960609130308970088563584360238530540496618894031139994970301154858294531769663781805622237814218342778082779736572638167405910135493,
      by decide +kernel⟩
  · exact ⟨452392998815729921349961550970392466841759287065666564460928126006158100817921906041670091309983594996868526891838949940573686852398809101679194767208811060460995631264804540947,
      470408663564054765206571118200961382032238244431156957489509295726434273465179558099858578496601912795659550962746462784905033363188624256930073822099161371487174230178408526855,
      by decide +kernel⟩
  · exact ⟨3510025425924596170466267994867389123928557678981856201240522204562417080278774451305137689727013610893819346757793454634591106343368247349525524474752836971175798393114994435537,
      3645902552750383756828351080752322136178505919967673824072063395684986551148069702830923005778586504767441459159936885055674358232584091133945034170012640290571775626142796421888,
      by decide +kernel⟩
  · exact ⟨3443612545633111213583817041596858287438812645043652377954168807633979417556977892103322142786725942028206381522234390687433613351516504449516908648541504164740078615986762675089,
      3566615613566399043839208823092132159828194189685836893599749358430689762219714865776490726326151811872078100624232822663029671852181893750476991462650060778620671391782457169756,
      by decide +kernel⟩
  · exact ⟨1849782245650714617753079508550146152817535605413768442868050786052623134925092848414474784365639553632342723333404525775288071923575331360543845976342301507593661553076152680479,
      1912617285345882645976401676091232927128575355244743370306481462136247024586027336747449416684822736116792963150742184256965371680060664346784883024909654464141636471969922526354,
      by decide +kernel⟩
  · exact ⟨3785197808288776352672093108713964721485703359874964022334777974012743766963523502698849046440191148112117869092499825300554293577841457129000768342533412445193799473559577686288,
      3904972843206297850848256119367862461106812748868436800011217023929558010339512852480729569514986683681360442114415420684499119158129548594702487399710752058589373826465936514397,
      by decide +kernel⟩
  · exact ⟨2106957450382643721025924193167622630064532083129590372868608428508491951761690771881390222522255084747844784364807802214664776581575229250203538402749498959153766690571464757541,
      2168050396877346088139037185502624027176564720507612812515150953935754499435735715007131246911562015393064026677222826009844990090865279326301546468716454092874268771276248567855,
      by decide +kernel⟩

/-- The gap equation has no bounded-height solution in the intermediate range. -/
theorem power_gap_height_intermediate {p r A C : ℕ} (hp : 37 ≤ p) (h100 : p < 100)
    (hprime : p.Prime) (hr : r = 4) (ha : 0 < A) (hc : 0 < C)
    (h : |(A : ℤ)^p - 2^(p-r) * (C : ℤ)^p| = 1) : 2^512 < A := by
  have hh : A^p ≤ 2^(p-r) * C^p + 1 ∧ 2^(p-r) * C^p ≤ A^p + 1 := by
    have hh := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp h
    exact_mod_cast (show (A : ℤ)^p ≤ 2^(p-r)*(C : ℤ)^p + 1 ∧
        2^(p-r)*(C : ℤ)^p ≤ (A : ℤ)^p + 1 by omega)
  have he : 2^r * (2^(p-r) * C^p) = (2*C)^p := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), mul_pow]
  have hA := power_gap_height hp (hprime.odd_of_ne_two (by omega)) (show r ≤ 4 by omega) ha hc h
  have hab : A ≤ 2*C := by
    apply (Nat.pow_le_pow_iff_left (show p ≠ 0 by omega)).mp
    rw [← he]
    have h1 : 2 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ r by omega)
    have h2 : 0 < 2^(p-r)*C^p := by positivity
    have := Nat.mul_le_mul_right (2^(p-r)*C^p) h1
    omega
  have h1 := Nat.mul_le_mul_left (2^r) hh.1
  have h2 := Nat.mul_le_mul_left (2^r) hh.2
  rw [mul_add, he, mul_one] at h1 h2
  obtain ⟨v,y,cert⟩ := heightCertificates p r hp h100 hprime hr
  exact certificate_large hp (by omega) hA hab ⟨h2,h1⟩ cert

section Integral
variable {m n : ℕ}

private theorem scale_high {A C : ℝ} (ha : 0 < A) (hc : 0 < C) (l : ℕ) :
    (A/C)^m * (C/A)^(m+l) * A^l = C^l := by
  rw [pow_add, ← mul_assoc, ← mul_pow, show A/C*(C/A) = 1 by field_simp, one_pow, one_mul,
    ← mul_pow, div_mul_cancel₀ _ ha.ne']

private theorem scale_low {A C : ℝ} (ha : 0 < A) (hc : 0 < C) {l : ℕ} (hl : l ≤ m) :
    (A/C)^m * (C/A)^l * C^(m-l) = A^(m-l) := by
  have he : (A/C)^m = (A/C)^(m-l) * (A/C)^l := by rw [← pow_add,Nat.sub_add_cancel hl]
  rw [he, mul_assoc ((A/C)^(m-l)), ← mul_pow, show A/C*(C/A) = 1 by field_simp, one_pow,
    mul_one, ← mul_pow, div_mul_cancel₀ _ hc.ne']

private theorem integral_entry (p r : ℕ) {A C : ℕ} (ha : 0 < A) (hc : 0 < C)
    (i j : (Bool × Fin n × Fin m)) :
    let gridExponent (x : (Bool × Fin n × Fin m)) : ℕ := if x.1 then m + x.2.2.val else x.2.2.val
    let gridNode (p r : ℕ) (x : (Bool × Fin n × Fin m)) : ℕ := x.2.1.val * p + r * gridExponent x % p
    let gridScale (p r : ℕ) (x : (Bool × Fin n × Fin m)) : ℕ := x.2.1.val + gridExponent x - r * gridExponent x / p
    let gridDegree (x : (Bool × Fin n × Fin m)) : ℕ := x.2.1.val * m + x.2.2.val
    let powerGrid (p r : ℕ) (t : ℝ) : Matrix (Bool × Fin n × Fin m) (Bool × Fin n × Fin m) ℝ :=
      Matrix.of fun i j =>
        (((gridNode p r j).choose (gridDegree i)) : ℝ) *
        (if i.1 then 2 ^ gridScale p r j * t ^ gridExponent j else 1)
    let rowFactor (A C : ℝ) (i : (Bool × Fin n × Fin m)) := if i.1 then (A/C)^m else 1
    let colFactor (A C : ℝ) (j : (Bool × Fin n × Fin m)) := if j.1 then A^j.2.2.val else C^(m-j.2.2.val)
    ∃ z : ℤ, (z : ℝ) =
      (diagonal (rowFactor A C) * powerGrid p r ((C:ℝ)/A) * diagonal (colFactor A C)) i j := by
  intro gridExponent gridNode gridScale gridDegree powerGrid rowFactor colFactor
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have ha' : 0 < (A : ℝ) := by exact_mod_cast ha
  have hc' : 0 < (C : ℝ) := by exact_mod_cast hc
  let b := (gridNode p r j).choose (gridDegree i)
  let d := gridScale p r j
  change ∃ z : ℤ, (z : ℝ) = rowFactor A C i * ((b:ℝ) *
      (if i.1 then 2^d * ((C:ℝ)/A)^gridExponent j else 1)) * colFactor A C j
  unfold rowFactor colFactor gridExponent
  cases hi : i.1 <;> cases hj : j.1 <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact ⟨(b:ℤ)*C^(m-j.2.2.val), by push_cast; ring⟩
  · exact ⟨(b:ℤ)*A^j.2.2.val, by push_cast; ring⟩
  · refine ⟨(b:ℤ)*2^d*A^(m-j.2.2.val), ?_⟩
    push_cast
    rw [← scale_low ha' hc' j.2.2.isLt.le]
    ring
  · refine ⟨(b:ℤ)*2^d*C^j.2.2.val, ?_⟩
    push_cast
    rw [← scale_high (m := m) ha' hc' j.2.2.val]
    ring

private theorem scale_pair {A C : ℝ} (hc : 0 < C) (i : Fin n) (j : Fin m) :
    let rowFactor (A C : ℝ) (i : (Bool × Fin n × Fin m)) := if i.1 then (A/C)^m else 1
    let colFactor (A C : ℝ) (j : (Bool × Fin n × Fin m)) := if j.1 then A^j.2.2.val else C^(m-j.2.2.val)
    (rowFactor A C (true,i,j) * colFactor A C (true,i,j)) *
      (rowFactor A C (false,i,j) * colFactor A C (false,i,j)) =
      A^m * (A/C)^j.val := by
  intro rowFactor colFactor
  simp only [rowFactor,colFactor, if_true, Bool.false_eq_true, if_false, one_mul, div_pow]
  have hh : C^m = C^(m-j.val)*C^j.val := by rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
  rw [hh]
  field_simp

private theorem one_block_bound {A C : ℝ} (ha : 0 < A) (hc : 0 < C) (h : A ≤ 2*C) :
    (∏ j : Fin m, A^m * (A/C)^j.val)^2 ≤ (2*A^2)^(m*m) := by
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      prod_pow_eq_pow_sum, mul_pow, ← pow_mul, ← pow_mul, mul_pow]
  have h2 : A/C ≤ 2 := (div_le_iff₀ hc).mpr h
  have he : (∑ j : Fin m, j.val)*2 ≤ m*m := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j), sum_range_id_mul_two]
    exact Nat.mul_le_mul_left m (by omega)
  have he' := (pow_le_pow_left₀ (by positivity : 0 ≤ A/C) h2 _).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he)
  rw [mul_comm (2 ^ (m*m)), ← pow_mul A 2 (m*m), mul_comm 2 (m*m), ← pow_mul (A/C), ← mul_assoc m m 2]
  exact mul_le_mul_of_nonneg_left he' (by positivity)

private theorem scale_total {A C : ℝ} (ha : 0 < A) (hc : 0 < C) (h : A ≤ 2*C) :
    let rowFactor (A C : ℝ) (i : (Bool × Fin n × Fin m)) := if i.1 then (A/C)^m else 1
    let colFactor (A C : ℝ) (j : (Bool × Fin n × Fin m)) := if j.1 then A^j.2.2.val else C^(m-j.2.2.val)
    ((∏ i : (Bool × Fin n × Fin m), rowFactor A C i) * (∏ j : (Bool × Fin n × Fin m), colFactor A C j))^2 ≤
      (2*A^2)^(n*(m*m)) := by
  intro rowFactor colFactor
  rw [← prod_mul_distrib,Fintype.prod_prod_type,Fintype.prod_bool, ← prod_mul_distrib,
      Fintype.prod_prod_type]
  have hs (i : Fin n) (j : Fin m) :
      rowFactor A C (true,i,j) * colFactor A C (true,i,j) *
      (rowFactor A C (false,i,j) * colFactor A C (false,i,j)) = A^m * (A/C)^j.val :=
    scale_pair hc i j
  simp_rw [hs]
  rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm n 2, pow_mul,
      mul_comm n (m*m), pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (one_block_bound ha hc h) _

/-- Clearing whole rows and columns suffices to obtain the sharp integral bound. -/
theorem grid_denominator (p r : ℕ) {A C : ℕ} (ha : 0 < A) (hc : 0 < C) (h : A ≤ 2*C)
    :
    let gridExponent (x : (Bool × Fin n × Fin m)) : ℕ := if x.1 then m + x.2.2.val else x.2.2.val
    let gridNode (p r : ℕ) (x : (Bool × Fin n × Fin m)) : ℕ := x.2.1.val * p + r * gridExponent x % p
    let gridScale (p r : ℕ) (x : (Bool × Fin n × Fin m)) : ℕ := x.2.1.val + gridExponent x - r * gridExponent x / p
    let gridDegree (x : (Bool × Fin n × Fin m)) : ℕ := x.2.1.val * m + x.2.2.val
    let powerGrid (p r : ℕ) (t : ℝ) : Matrix (Bool × Fin n × Fin m) (Bool × Fin n × Fin m) ℝ :=
      Matrix.of fun i j =>
        (((gridNode p r j).choose (gridDegree i)) : ℝ) *
        (if i.1 then 2 ^ gridScale p r j * t ^ gridExponent j else 1)
    (powerGrid p r ((C:ℝ)/A)).det ≠ 0 →
    1 ≤ (2*(A:ℝ)^2)^(n*(m*m)) * |(powerGrid p r ((C:ℝ)/A)).det|^2 := by
  intro gridExponent gridNode gridScale gridDegree powerGrid hd
  let rowFactor (A C : ℝ) (i : (Bool × Fin n × Fin m)) := if i.1 then (A/C)^m else 1
  let colFactor (A C : ℝ) (j : (Bool × Fin n × Fin m)) := if j.1 then A^j.2.2.val else C^(m-j.2.2.val)
  have ha' : 0 < (A : ℝ) := by exact_mod_cast ha
  have hc' : 0 < (C : ℝ) := by exact_mod_cast hc
  have h' : (A : ℝ) ≤ 2*C := by exact_mod_cast h
  have hr : 0 < ∏ i : (Bool × Fin n × Fin m), rowFactor A C i := by
    apply prod_pos
    intro i _
    unfold rowFactor
    split <;> positivity
  have hs : 0 < ∏ i : (Bool × Fin n × Fin m), colFactor A C i := by
    apply prod_pos
    intro i _
    unfold colFactor
    split <;> positivity
  choose z hz using integral_entry (m := m) (n := n) p r ha hc
  let Z := Matrix.of z
  have hZ : (Z.map (fun x => (x : ℝ))) =
      diagonal (rowFactor A C) * powerGrid p r ((C:ℝ)/A) * diagonal (colFactor A C) :=
    Matrix.ext fun i j => hz i j
  have hZd : (Z.det : ℝ) =
      ((∏ i : (Bool × Fin n × Fin m), rowFactor A C i) * (∏ j : (Bool × Fin n × Fin m), colFactor A C j)) *
        (powerGrid p r ((C:ℝ)/A)).det := by
    rw [Int.cast_det,hZ,det_mul,det_mul,det_diagonal,det_diagonal]
    ring
  have hne : (Z.det : ℝ) ≠ 0 := by
    rw [hZd]
    exact mul_ne_zero (mul_pos hr hs).ne' hd
  have hi : Z.det ≠ 0 := by exact_mod_cast hne
  have h1 : (1:ℝ) ≤ |(Z.det : ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |Z.det| by have := abs_pos.mpr hi; omega)
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h1 2
  rw [one_pow,sq_abs,hZd,mul_pow] at hsq
  rw [sq_abs]
  exact hsq.trans (mul_le_mul_of_nonneg_right (scale_total ha' hc' h') (sq_nonneg _))

end Integral

section Perturbation
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Expand the absolute determinant over permutations, then extend the sum to all maps. -/
theorem det_row_bound (M : Matrix ι ι ℝ) :
    |M.det| ≤ ∏ i, ∑ j, |M i j| := by
  classical
  let f : (ι → ι) → ℝ := fun σ => ∏ i, |M i (σ i)|
  let g : Equiv.Perm ι → (ι → ι) := fun σ => σ
  have hg : Function.Injective g := fun _ _ h => Equiv.ext (congrFun h)
  calc
    |M.det| = |∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i)| := by
      rw [← det_transpose, det_apply']
      rfl
    _ ≤ ∑ σ : Equiv.Perm ι, |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i)| :=
      abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm ι, f (g σ) := by
      refine sum_congr rfl fun σ _ => ?_
      dsimp [f,g]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;>
        simp [hs, Finset.abs_prod]
    _ = ∑ σ ∈ univ.image g, f σ := (sum_image hg.injOn).symm
    _ ≤ ∑ σ, f σ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prod_nonneg (fun _ _ => abs_nonneg _))
    _ = _ := (Fintype.prod_sum (κ := fun _ : ι => ι) (fun i j => |M i j|)).symm

/-- A perturbation by a matrix with small absolute row sums preserves invertibility. -/
theorem one_add_det (F : Matrix ι ι ℝ) (h : ∀ i, ∑ j, |F i j| < 1) :
    (1+F).det ≠ 0 ∧ |(1+F).det| ≤ 2 ^ Fintype.card ι := by
  constructor
  · apply det_ne_zero_of_sum_row_lt_diag
    intro i
    simp only [Real.norm_eq_abs, Matrix.add_apply, Matrix.one_apply, if_true]
    have he : ∑ j ∈ univ.erase i, |(if i = j then (1:ℝ) else 0)+F i j| =
        ∑ j ∈ univ.erase i, |F i j| := by
      refine sum_congr rfl fun j hj => ?_
      rw [if_neg (mem_erase.mp hj).1.symm, zero_add]
    rw [he, sum_erase_eq_sub (mem_univ i)]
    linarith [h i, neg_le_abs (F i i), le_abs_self (1+F i i)]
  · apply (det_row_bound _).trans
    calc
      _ ≤ ∏ _i : ι, (2:ℝ) := by
        refine prod_le_prod (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          (fun i _ => ?_)
        calc
          _ ≤ ∑ j, (|(1 : Matrix ι ι ℝ) i j| + |F i j|) :=
            sum_le_sum fun _ _ => abs_add_le _ _
          _ ≤ 2 := by
            rw [sum_add_distrib]
            have h1 : ∑ j, |(1 : Matrix ι ι ℝ) i j| = 1 := by simp [Matrix.one_apply, apply_ite abs]
            linarith [h i]
      _ = _ := by simp

theorem perturb_det (M P : Matrix ι ι ℝ) (δ : ι → ℝ) {B : ℝ}
    (hd : M.det ≠ 0) (hB : 0 < B) (hP : ∀ i, ∑ j, |P i j| < B)
    (hδ : ∀ i, |δ i| * B ≤ 1) :
    (M + M * P * diagonal δ).det ≠ 0 ∧
    |(M + M * P * diagonal δ).det| ≤ 2 ^ Fintype.card ι * |M.det| := by
  have h : ∀ i, ∑ j, |(P * diagonal δ) i j| < 1 := by
    intro i
    apply lt_of_mul_lt_mul_right _ hB.le
    rw [one_mul, sum_mul]
    refine lt_of_le_of_lt (sum_le_sum ?_) (hP i)
    intro j _
    rw [Matrix.mul_diagonal, abs_mul, mul_assoc]
    exact mul_le_of_le_one_right (abs_nonneg _) (hδ j)
  obtain ⟨hne,hle⟩ := one_add_det _ h
  have he : M + M * P * diagonal δ = M * (1 + P * diagonal δ) := by
    rw [mul_add,mul_one,mul_assoc]
  rw [he,det_mul,abs_mul,mul_comm (2 ^ Fintype.card ι)]
  exact ⟨mul_ne_zero hd hne, mul_le_mul_of_nonneg_left hle (abs_nonneg _)⟩

end Perturbation

section Projection
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem sum_bound_erase (f : ι → ℝ) (i : ι) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ j, i ≠ j → f j ≤ c) :
    ∑ j ∈ univ.erase i, f j ≤ (Fintype.card ι : ℝ)*c := by
  calc
    _ ≤ ∑ _j ∈ univ.erase i, c :=
      sum_le_sum (fun j hj => h j (mem_erase.mp hj).1.symm)
    _ ≤ ∑ _j : ι, c :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hc)
    _ = _ := by simp

/-- An idempotent's absolute row sums are controlled by its off-diagonal entries. -/
theorem projection_row (P : Matrix ι ι ℝ) {B : ℝ} (hb : 1 ≤ B)
    (hid : P*P = P) (hoff : ∀ i j, i ≠ j → |P i j| ≤ B) (i : ι) :
    ∑ j, |P i j| ≤ 3 * Fintype.card ι * B := by
  let L : ℝ := Fintype.card ι * B
  have hb' : 0 ≤ B := le_trans zero_le_one hb
  have hbl : B ≤ L := le_mul_of_one_le_left hb'
    (by exact_mod_cast Fintype.card_pos_iff.mpr (Nonempty.intro i))
  have hl : 1 ≤ L := hb.trans hbl
  have he : ∑ j ∈ univ.erase i, P i j * P j i = P i i - P i i ^ 2 := by
    rw [sum_erase_eq_sub (mem_univ i), ← Matrix.mul_apply, hid, sq]
  have hs : P i i ^ 2 - P i i ≤ L^2 := by
    calc
      _ ≤ |P i i - P i i^2| := by rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ (Fintype.card ι : ℝ)*(B*B) := by
        rw [← he]
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_bound_erase _ _ _ (by positivity)
        intro j hj
        rw [abs_mul]
        exact mul_le_mul (hoff i j hj) (hoff j i hj.symm) (abs_nonneg _) hb'
      _ = L * B := by dsimp [L]; ring
      _ ≤ L^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hbl (by linarith)
  have hd : |P i i| ≤ 2*L := by
    by_contra! h
    have hh : 0 < (|P i i|-2*L)*(|P i i|+2*L-1) := by
      exact mul_pos (by linarith) (by linarith)
    nlinarith [sq_abs (P i i), le_abs_self (P i i)]
  have hu := sum_bound_erase (fun j => |P i j|) i B hb' (hoff i)
  rw [sum_erase_eq_sub (mem_univ i)] at hu
  dsimp [L] at hd
  linarith

/-- Cramer's rule transfers one-column determinant bounds to the projection. -/
theorem projected_perturbation (M E : Matrix ι ι ℝ) (δ : ι → ℝ) {B L : ℝ}
    (hd : M.det ≠ 0) (he : E*E = E) (hb : 1 ≤ B)
    (hl : 3 * Fintype.card ι * B < L)
    (hoff : ∀ i j, i ≠ j → |(M.updateCol i (fun k => (E*M) k j)).det| ≤ B * |M.det|)
    (hδ : ∀ i, |δ i| * L ≤ 1) :
    (M + E*M * diagonal δ).det ≠ 0 ∧
    |(M + E*M * diagonal δ).det| ≤ 2 ^ Fintype.card ι * |M.det| := by
  let P := M⁻¹ * (E*M)
  have hx : M*P = E*M := by
    dsimp [P]
    rw [← mul_assoc, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hd), one_mul]
  have hid : P*P=P := by
    calc
      _ = M⁻¹ * (E*(M*P)) := by
        change M⁻¹ * (E*M) * P = _
        rw [mul_assoc, mul_assoc]
      _ = P := by rw [hx, ← mul_assoc E E, he]
  have hp : ∀ i j, i ≠ j → |P i j| ≤ B := by
    intro i j hij
    have ha : M.adjugate * (E*M) = M.det • P := by
      rw [← hx, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul]
    have hm : (M.updateCol i (fun k => (E*M) k j)).det = M.det * P i j := by
      rw [← cramer_apply, cramer_eq_adjugate_mulVec]
      change (M.adjugate * (E*M)) i j = _
      rw [ha]
      rfl
    have hi := hoff i j hij
    rw [hm,abs_mul,mul_comm B] at hi
    exact le_of_mul_le_mul_left hi (abs_pos.mpr hd)
  have hL : 0 < L := lt_of_le_of_lt (by positivity) hl
  have hr : ∀ i, ∑ j, |P i j| < L := fun i =>
    lt_of_le_of_lt (projection_row P hb hid hp i) hl
  rw [← hx]
  exact perturb_det M P δ hd hL hr hδ

end Projection

section
variable {p r m n : ℕ} {y : ℝ}

private theorem grid_power_id (hp : 0 < p) (hr : r ≤ p) (i j : ℕ) :
    p * (i+j-r*j/p) + r*j = i*p + r*j%p + p*j := by
  have hd : r*j/p ≤ j := by
    apply (Nat.div_le_iff_le_mul_add_pred hp).mpr
    exact (Nat.mul_le_mul_right j hr).trans (Nat.le_add_right _ _)
  have he := Nat.mod_add_div (r*j) p
  have hsub : i+j-r*j/p+r*j/p = i+j := Nat.sub_add_cancel (by omega)
  have hs := congrArg (p * ·) hsub
  simp only [mul_add,mul_comm p i] at hs
  omega

private theorem grid_exponent_bound (hm : 2*m < p) (j : (Bool × Fin n × Fin m)) :
    let gridExponent (x : (Bool × Fin n × Fin m)) : ℕ := if x.1 then m + x.2.2.val else x.2.2.val
    gridExponent j ≤ p := by
  intro gridExponent
  unfold gridExponent
  have hj := j.2.2.isLt
  split <;> omega

private theorem radical_power (hp : 0 < p) (hr : r ≤ p) (hy : y^p = 2)
    (j : (Bool × Fin n × Fin m)) :
    let gridExponent (x : (Bool × Fin n × Fin m)) : ℕ := if x.1 then m + x.2.2.val else x.2.2.val
    let gridNode (p r : ℕ) (x : (Bool × Fin n × Fin m)) : ℕ := x.2.1.val * p + r * gridExponent x % p
    let gridScale (p r : ℕ) (x : (Bool × Fin n × Fin m)) : ℕ := x.2.1.val + gridExponent x - r * gridExponent x / p
    (2:ℝ)^gridScale p r j * (y^r/2)^gridExponent j = y^gridNode p r j := by
  intro gridExponent gridNode gridScale
  rw [div_pow, ← mul_div_assoc, div_eq_iff (by positivity), ← hy,
    ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  unfold gridScale gridNode
  exact congrArg (y ^ ·) (grid_power_id hp hr _ _)

private theorem ratio_power (hr : r ≤ p) (hy : y^p = 2) :
    (2:ℝ)^(p-r) * (y^r/2)^p = 1 := by
  rw [div_pow, ← pow_mul, mul_comm r p, pow_mul, hy, ← mul_div_assoc,
      ← pow_add, Nat.sub_add_cancel hr, div_self (by positivity)]

private theorem relative_error {A C c : ℝ} (ha : 0 < A) (hc : 0 < C) (hx : 0 < c)
    (hw : (2:ℝ)^(p-r) * c^p = 1)
    (h : |A^p - 2^(p-r)*C^p| = 1)
    {j : ℕ} (hj : j ≤ p) :
    |((C/A)/c)^j - 1| * A^p ≤ 1 := by
  let q := (C/A)/c
  have hq : 0 < q := by dsimp [q]; positivity
  have he : q^p * A^p = 2^(p-r)*C^p := by
    dsimp [q]
    rw [div_pow,div_pow,div_mul_eq_mul_div,div_mul_cancel₀ _ (pow_pos ha p).ne',div_eq_iff (by positivity)]
    linear_combination -(C^p) * hw
  have h1 : |q^p - 1| * A^p = 1 := by
    calc
      _ = |(q^p - 1) * A^p| := by rw [abs_mul,abs_of_pos (pow_pos ha p)]
      _ = 1 := by rw [sub_mul,one_mul,he,abs_sub_comm]; exact h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg ha.le p)) h1.le
  change |q^j-1| ≤ _
  rcases le_total q 1 with hq1|hq1
  · have h2 := pow_le_pow_of_le_one hq.le hq1 hj
    have h3 := pow_le_one₀ hq.le hq1 (n := j)
    rw [abs_of_nonpos (by linarith : q^j-1 ≤ 0), abs_of_nonpos (by linarith : q^p-1 ≤ 0)]
    linarith
  · have h2 := pow_le_pow_right₀ hq1 hj
    have h3 := one_le_pow₀ hq1 (n := j)
    rw [abs_of_nonneg (by linarith : 0 ≤ q^j-1), abs_of_nonneg (by linarith : 0 ≤ q^p-1)]
    linarith

private theorem grid_perturbation (t : ℝ) (hp : 0 < p) (hr : r ≤ p) (hy : y^p = 2)
    (hy' : 1 < y) :
    let gridExponent (x : (Bool × Fin n × Fin m)) : ℕ := if x.1 then m + x.2.2.val else x.2.2.val
    let gridNode (p r : ℕ) (x : (Bool × Fin n × Fin m)) : ℕ := x.2.1.val * p + r * gridExponent x % p
    let gridScale (p r : ℕ) (x : (Bool × Fin n × Fin m)) : ℕ := x.2.1.val + gridExponent x - r * gridExponent x / p
    let gridDegree (x : (Bool × Fin n × Fin m)) : ℕ := x.2.1.val * m + x.2.2.val
    let powerGrid (p r : ℕ) (t : ℝ) : Matrix (Bool × Fin n × Fin m) (Bool × Fin n × Fin m) ℝ :=
      Matrix.of fun i j =>
        (((gridNode p r j).choose (gridDegree i)) : ℝ) *
        (if i.1 then 2 ^ gridScale p r j * t ^ gridExponent j else 1)
    let gridAlternant (p r : ℕ) (y : ℝ) : Matrix (Bool × Fin n × Fin m) (Bool × Fin n × Fin m) ℝ :=
      Matrix.of fun i j =>
        (((gridNode p r j).choose (gridDegree i)) : ℝ) *
        (if i.1 then y ^ gridNode p r j else 1)
    let gridProjection : Matrix (Bool × Fin n × Fin m) (Bool × Fin n × Fin m) ℝ :=
      diagonal (fun i => if i.1 then 1 else 0)
    powerGrid p r t =
      gridAlternant p r y + gridProjection * gridAlternant p r y *
        diagonal (fun j => (t / (y^r/2))^gridExponent j - 1) := by
  intro gridExponent gridNode gridScale gridDegree powerGrid gridAlternant gridProjection
  ext i j
  unfold gridProjection
  rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [powerGrid, gridAlternant, Matrix.of_apply]
  cases hi : i.1 <;> simp only [Bool.false_eq_true, if_false, if_true, zero_mul,
    add_zero, one_mul]
  have hy0 : 0 < y := by linarith
  have hc : 0 < y^r/2 := by positivity
  rw [← radical_power hp hr hy j,div_pow t]
  field_simp
  ring

private theorem grid_projection_id :
    let gridProjection : Matrix (Bool × Fin n × Fin m) (Bool × Fin n × Fin m) ℝ :=
      diagonal (fun i => if i.1 then 1 else 0)
    gridProjection * gridProjection = gridProjection := by
  intro gridProjection
  unfold gridProjection
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  cases i.1 <;> simp

private theorem large_odd {A C : ℕ} (hr : 0 < r) (hrp : r ≤ p) (hc : 0 < C)
    (h : |(A:ℤ)^p - 2^(p-r)*(C:ℤ)^p| = 1) : A ≤ 2*C := by
  have hh : A^p ≤ 2^(p-r) * C^p + 1 := by
    have hh := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp h
    exact_mod_cast (show (A : ℤ)^p ≤ 2^(p-r)*(C : ℤ)^p + 1 by omega)
  have he : 2^r * (2^(p-r) * C^p) = (2*C)^p := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hrp, mul_pow]
  apply (Nat.pow_le_pow_iff_left (show p ≠ 0 by omega)).mp
  rw [← he]
  have h1 : 2 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have h2 : 0 < 2^(p-r)*C^p := by positivity
  have := Nat.mul_le_mul_right (2^(p-r)*C^p) h1
  omega

/-- For any real height and exact radical, the determinant and one-column estimates
exclude a rational perturbation satisfying the gap equation. -/
theorem power_gap_from_estimate (hp : 37 ≤ p) (hprime : p.Prime)
    (estimate : GridEstimate)
    {A C : ℕ} (ha : 0 < A) (hc : 0 < C) :
    |(A:ℤ)^p - 2^(p-4)*(C:ℤ)^p| ≠ 1 := by
  intro h
  let r : ℕ := 4
  have hr : r = 4 := rfl
  have ha' : 0 < (A:ℝ) := by exact_mod_cast ha
  have hc' : 0 < (C:ℝ) := by exact_mod_cast hc
  have h' : |(A:ℝ)^p - 2^(p-r)*(C:ℝ)^p| = 1 := by exact_mod_cast h
  have hrp : r ≤ p := by omega
  have hp0 : 0 < p := by omega
  let y := (2:ℝ)^(1/(p:ℝ))
  have hy : y^p = 2 := by
    have hp' : (p:ℝ) ≠ 0 := by positivity
    dsimp [y]
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), div_mul_cancel₀ _ hp', Real.rpow_one]
  have hy' : 1 < y := by
    have hy0 : 0 < y := Real.rpow_pos_of_pos (by norm_num) _
    by_contra! hle
    have := pow_le_one₀ hy0.le hle (n := p)
    linarith
  have hmin : (2:ℝ)^(p-5) ≤ A := by
    exact_mod_cast power_gap_height hp (hprime.odd_of_ne_two (by omega)) (show r ≤ 4 by omega) ha hc h
  have hmed : p < 100 → (2:ℝ)^512 < A := by
    intro hlt
    exact_mod_cast power_gap_height_intermediate hp hlt hprime hr ha hc h
  obtain ⟨m,n,B,_,_,hm,hb,hL,hne,hsm,hoff⟩ := estimate p hp hprime A y hmin hmed hy' hy
  let gridExponent (x : (Bool × Fin n × Fin m)) : ℕ := if x.1 then m + x.2.2.val else x.2.2.val
  let gridNode (p r : ℕ) (x : (Bool × Fin n × Fin m)) : ℕ := x.2.1.val * p + r * gridExponent x % p
  let gridScale (p r : ℕ) (x : (Bool × Fin n × Fin m)) : ℕ := x.2.1.val + gridExponent x - r * gridExponent x / p
  let gridDegree (x : (Bool × Fin n × Fin m)) : ℕ := x.2.1.val * m + x.2.2.val
  let powerGrid (p r : ℕ) (t : ℝ) : Matrix (Bool × Fin n × Fin m) (Bool × Fin n × Fin m) ℝ :=
    Matrix.of fun i j =>
      (((gridNode p r j).choose (gridDegree i)) : ℝ) *
      (if i.1 then 2 ^ gridScale p r j * t ^ gridExponent j else 1)
  let gridAlternant (p r : ℕ) (y : ℝ) : Matrix (Bool × Fin n × Fin m) (Bool × Fin n × Fin m) ℝ :=
    Matrix.of fun i j =>
      (((gridNode p r j).choose (gridDegree i)) : ℝ) *
      (if i.1 then y ^ gridNode p r j else 1)
  let gridProjection : Matrix (Bool × Fin n × Fin m) (Bool × Fin n × Fin m) ℝ :=
    diagonal (fun i => if i.1 then 1 else 0)
  let M := gridAlternant p r y
  let E := gridProjection
  let δ : (Bool × Fin n × Fin m) → ℝ := fun j => (((C:ℝ)/A)/(y^r/2))^gridExponent j - 1
  have hh : ∀ i j, i ≠ j → |(M.updateCol i (fun k => (E*M) k j)).det| ≤ B * |M.det| := by
    intro i j hij
    have he : (fun k => (E*M) k j) = fun k => if k.1 then M k j else 0 := by
      funext k
      dsimp [E,gridProjection]
      rw [diagonal_mul]
      cases k.1 <;> simp
    rw [he]
    exact hoff i j hij
  have hδ : ∀ i, |δ i| * (A:ℝ)^p ≤ 1 := by
    have hy0 : 0 < y := by linarith
    exact fun i => relative_error ha' hc' (by positivity) (ratio_power hrp hy) h'
      (grid_exponent_bound hm i)
  have hcN : Fintype.card ((Bool × Fin n × Fin m)) = 2*n*m := by
    simp [mul_assoc]
  have hL' : 3 * Fintype.card ((Bool × Fin n × Fin m)) * B < (A:ℝ)^p := by
    rw [hcN]
    push_cast
    exact hL
  have hΔ := projected_perturbation M E δ hne grid_projection_id hb hL' hh hδ
  have heq : powerGrid p r ((C:ℝ)/A) = M + E*M * diagonal δ :=
    grid_perturbation _ hp0 hrp hy hy'
  rw [← heq, hcN] at hΔ
  have hlow := grid_denominator p r ha hc (large_odd (by omega) hrp hc h) hΔ.1
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hΔ.2 2)
    (show 0 ≤ (2*(A:ℝ)^2)^(n*(m*m)) by positivity)
  exact (not_le_of_gt hsm) (hlow.trans hu)

end

/-- Put the odd factor first. The two coprime factors are p-th powers
after putting all the powers of two on the even factor. -/
private theorem two_factors {p k a b y : ℕ} (hk : 0 < k) (hlt : k < p)
    (ha : 0 < a) (hb : 0 < b) (ho : Odd a) (hc : a.Coprime b)
    (hdiff : |(a : ℤ) - b| = 1) (hm : a * (2 ^ k * b) = y ^ p)
    (gap : ∀ A C : ℕ, 0 < A → 0 < C →
      |(A : ℤ) ^ p - 2 ^ (p-k) * (C : ℤ) ^ p| = 1 → (p-k) = 1 ∧ A = 1 ∧ C = 1) : p-k = 1 ∧ a*b = 2 := by
  have cop : a.Coprime (2^k * b) := ((Nat.coprime_two_right.mpr ho).pow_right k).mul_right hc
  obtain ⟨A, hA⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.gcd_eq_one) hm
  obtain ⟨z, hz⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.symm.gcd_eq_one)
    ((Nat.mul_comm _ _).trans hm)
  have heven : 2 ∣ z ^ p := by
    rw [← hz]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _
  obtain ⟨C, hC⟩ := Nat.prime_two.dvd_of_dvd_pow heven
  have hB : b = 2 ^ (p-k) * C ^ p := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ k by positivity)
    rw [hz, hC, mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
  have hp : p ≠ 0 := by omega
  have hApos : 0 < A := by
    by_contra! h
    rw [show A = 0 by omega, zero_pow hp] at hA
    omega
  have hCpos : 0 < C := by
    by_contra! h
    rw [show C = 0 by omega, zero_pow hp, mul_zero] at hB
    omega
  rw [hA, hB] at hdiff
  push_cast at hdiff
  obtain ⟨hd, h₁, h₂⟩ := gap A C hApos hCpos hdiff
  exact ⟨hd, by simp [hA, hB, hd, h₁, h₂]⟩

private theorem consecutive {p k s y : ℕ} (hk : 0 < k) (hlt : k < p) (hs : 0 < s)
    (hm : 2 ^ k * s * (s+1) = y ^ p) (gap : ∀ A C : ℕ, 0 < A → 0 < C →
      |(A : ℤ) ^ p - 2 ^ (p-k) * (C : ℤ) ^ p| = 1 → (p-k) = 1 ∧ A = 1 ∧ C = 1) :
    p-k = 1 ∧ s * (s+1) = 2 := by
  have hc : s.Coprime (s+1) := Nat.coprime_self_add_right.mpr (by simp)
  have hd : |(s : ℤ) - (↑(s+1 : ℕ) : ℤ)| = 1 := by
    rw [show (s : ℤ) - (↑(s+1 : ℕ) : ℤ) = -1 by omega]
    norm_num
  rcases Nat.even_or_odd s with he | ho
  · have ho : Odd (s+1) := by
      rw [Nat.odd_iff]
      have := Nat.even_iff.mp he
      omega
    rw [mul_comm s]
    exact two_factors hk hlt (by omega) hs ho hc.symm
      ((abs_sub_comm _ _).trans hd) ((mul_comm _ _).trans hm) gap
  · exact two_factors hk hlt hs (by omega) ho hc hd
      ((mul_left_comm _ _ _).trans ((mul_assoc _ _ _).symm.trans hm)) gap

private theorem odd_base {u t : ℕ} (he : 2 ∣ t) (h : u ^ 2 = t+1) : Odd u := by
  rcases Nat.even_or_odd u with hu | hu
  · have he' : Even (u^2) := Nat.even_pow.mpr ⟨hu, by decide⟩
    rw [Nat.even_iff] at he'
    omega
  exact hu

/-- For coefficient 16 the required d is -4 modulo p, with
least positive representative 2 for p = 3 and p-4 otherwise. -/
theorem a387890_H3_small
    (gap : ∀ p : ℕ, p.Prime → Odd p → ∀ A C : ℕ, 0 < A → 0 < C →
      |(A : ℤ) ^ p - 2 ^ (if p = 3 then 2 else p-4) * (C : ℤ) ^ p| = 1 → (if p = 3 then 2 else p-4) = 1 ∧ A = 1 ∧ C = 1) :
    ∀ u v n : ℕ, 3 ≤ n → Odd n → 32 < (2 * v) ^ n →
      u ^ 2 ≠ 2 ^ (n - 2) * v ^ n + 1 := by
  intro u v n hn ho hlarge heq
  have ht : 2 ∣ 2 ^ (n-2) * v ^ n :=
    dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  obtain ⟨s, rfl⟩ := odd_base ht heq
  have hy : 16 * s * (s+1) = (2*v) ^ n := by
    have hh : 4 * (2 ^ (n-2) * v ^ n) = (2*v) ^ n := by
      conv_lhs => rw [show (4 : ℕ) = 2 ^ 2 by decide, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le (by omega : 2 ≤ n)]
      rw [mul_pow]
    rw [← hh]
    nlinarith
  have hs : 0 < s := by
    by_contra! h
    rw [show s = 0 by omega, mul_zero, zero_mul] at hy
    omega
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hpodd : Odd n.minFac := by
    rcases hp.eq_two_or_odd' with h | h
    · have h2 := Nat.minFac_dvd n
      rw [h] at h2
      rw [Nat.odd_iff] at ho
      omega
    exact h
  obtain ⟨j, hj⟩ := Nat.minFac_dvd n
  let y := (2*v)^j
  have hm : 16 * s * (s+1) = y ^ n.minFac := by
    unfold y
    rw [← pow_mul, mul_comm j, ← hj, hy]
  have hg := gap _ hp hpodd
  by_cases h3 : n.minFac = 3
  · rw [h3] at hm
    rw [if_pos h3, h3] at hg
    have he : 2 ∣ y ^ 3 := by
      rw [← hm]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 16) _) _
    obtain ⟨z, hz⟩ := Nat.prime_two.dvd_of_dvd_pow he
    rw [hz, mul_pow] at hm
    have hm' : 2 ^ 1 * s * (s+1) = z ^ 3 := by nlinarith
    have hc := (consecutive (by decide : 0 < 1) (by decide : 1 < 3) hs hm' hg).1
    omega
  · rw [if_neg h3] at hg
    have h5 : 4 < n.minFac := by
      have := hp.two_le
      rw [Nat.odd_iff] at hpodd
      omega
    have hc := (consecutive (by decide : 0 < 4) h5 hs hm hg).2
    nlinarith

theorem from_gaps : SmallPrimes → GridEstimate → OMA.R_oeis_a387890_R1.H3 := by
  intro small large
  apply a387890_H3_small
  intro p hp ho A C ha hc eq
  by_cases h : p < 37
  · exact small p hp ho h A C ha hc eq
  rw [if_neg (by omega : p ≠ 3)] at eq
  exact (power_gap_from_estimate (by omega) hp large ha hc eq).elim

end PowerGap

/-!
# Gap-one equations in degree 3 through 31 for A387890

For the cubic use an explicit generator and lift the middle coefficient
at 3. For each of the other nine primes p, work in the order generated
by the real p-th root of two. It has unit rank (p-1)/2. Independent
vectors from the nonconstant coefficients of p-th powers modulo p²
constrain the possible directions of any further unit. Use the actual
slope of the linear factor modulo p, separating the exceptional direction
in degree five. All certificate arithmetic, including the packing bound
used to speed up the finite polynomial calculations, is proved here.

For background on the classical generalized Fermat results see Ribet
(arXiv:math/9508208) and Darmon–Merel (J. reine angew. Math. 490).
This proof of the small cases does not require modularity.
-/

namespace PowerGap

/- Work in the order with basis 1, θ, θ², where θ³ = 2.
   Its norm-one units are generated by θ−1 and its inverse.
   Modulo powers of three no nontrivial power has zero θ coordinate. -/
namespace Cube

structure R where
  x : ℤ
  y : ℤ
  z : ℤ

instance : One R := ⟨⟨1, 0, 0⟩⟩
instance : Mul R where
  mul a b :=
    ⟨a.x*b.x + 2*(a.y*b.z + a.z*b.y),
     a.x*b.y + a.y*b.x + 2*a.z*b.z,
     a.x*b.z + a.y*b.y + a.z*b.x⟩

@[local simp] private theorem mul_x (a b : R) :
    (a*b).x = a.x*b.x + 2*(a.y*b.z + a.z*b.y) := rfl
@[local simp] private theorem mul_y (a b : R) :
    (a*b).y = a.x*b.y + a.y*b.x + 2*a.z*b.z := rfl
@[local simp] private theorem mul_z (a b : R) :
    (a*b).z = a.x*b.z + a.y*b.y + a.z*b.x := rfl
@[local simp] private theorem one_x : (1 : R).x = 1 := rfl
@[local simp] private theorem one_y : (1 : R).y = 0 := rfl
@[local simp] private theorem one_z : (1 : R).z = 0 := rfl

private theorem coords {a b : R} (h₁ : a.x = b.x) (h₂ : a.y = b.y) (h₃ : a.z = b.z) :
    a = b := by
  cases a; cases b
  simp_all

instance : CommMonoid R where
  mul_one a := by apply coords <;> simp
  one_mul a := by apply coords <;> simp
  mul_assoc a b c := by apply coords <;> simp only [mul_x, mul_y, mul_z] <;> ring
  mul_comm a b := by apply coords <;> simp only [mul_x, mul_y, mul_z] <;> ring

def U : R := ⟨1,1,1⟩
def V : R := ⟨-1,1,0⟩

private theorem uv : U*V = 1 := by apply coords <;> norm_num [U,V]

def norm (a : R) : ℤ := a.x^3 + 2*a.y^3 + 4*a.z^3 - 6*a.x*a.y*a.z

private theorem norm_mul_U (a : R) : norm (a * U) = norm a := by
  simp [norm, U]; ring

private theorem norm_mul_V (a : R) : norm (a * V) = norm a := by
  simp [norm, V]; ring

def eval (t : ℝ) (a : R) : ℝ := a.x + t * a.y + t^2 * a.z

private theorem eval_U (t : ℝ) (ht : t^3 = 2) (a : R) :
    eval t (a * U) = eval t a * (1+t+t^2) := by
  simp [eval,U]
  linear_combination -(a.y + (t+1)*a.z)*ht

private theorem eval_V (t : ℝ) (ht : t^3 = 2) (a : R) :
    eval t (a * V) * (1+t+t^2) = eval t a := by
  rw [← eval_U t ht, mul_assoc, mul_comm V, uv, mul_one]

private theorem norm_formula (t : ℝ) (ht : t^3 = 2) (a : R) (hn : norm a = 1) :
    eval t a * (3*((a.x : ℝ)^2 + t^2*a.y^2 + t^4*a.z^2) - (eval t a)^2) = 2 := by
  have hn' := congrArg (Int.cast : ℤ → ℝ) hn
  simp [norm] at hn'
  unfold eval
  linear_combination 2*hn' + (2*(a.y:ℝ)^3 + 2*(t^3+2)*(a.z:ℝ)^3 -
    6*a.x*a.y*a.z)*ht

def Orbit (a : R) : Prop := ∃ n : ℕ, a = U^n ∨ a = V^n

private theorem orbit_one : Orbit 1 := ⟨0, Or.inl (pow_zero _).symm⟩

private theorem orbit_U {a : R} (ha : Orbit a) : Orbit (a * U) := by
  obtain ⟨n, rfl|rfl⟩ := ha
  · exact ⟨n+1, Or.inl (pow_succ _ _).symm⟩
  cases n with
  | zero => exact ⟨1, Or.inl (by simp)⟩
  | succ n => exact ⟨n, Or.inr (by rw [pow_succ, mul_assoc, mul_comm V, uv, mul_one])⟩

private theorem orbit_V {a : R} (ha : Orbit a) : Orbit (a * V) := by
  obtain ⟨n, rfl|rfl⟩ := ha
  · cases n with
    | zero => exact ⟨1, Or.inr (by simp)⟩
    | succ n => exact ⟨n, Or.inl (by rw [pow_succ, mul_assoc, uv, mul_one])⟩
  exact ⟨n+1, Or.inr (pow_succ _ _).symm⟩

set_option synthInstance.maxSize 8192 in
private theorem orbit_small (a : R) (hn : norm a = 1)
    (hs : a.x^2 + a.y^2 + a.z^2 < 6) : Orbit a := by
  have check : ∀ i j k : Fin 5, let x := (i.val:ℤ)-2; let y := (j.val:ℤ)-2
      let z := (k.val:ℤ)-2
      x^2 + y^2 + z^2 < 6 → x^3 + 2*y^3 + 4*z^3 - 6*x*y*z = 1 →
      (x=1 ∧ y=0 ∧ z=0) ∨ (x=1 ∧ y=1 ∧ z=1) ∨ (x= -1 ∧ y=1 ∧ z=0) := by
    dsimp only
    decide +kernel
  have coord (x : ℤ) (hx : x^2 < 6) : ∃ i : Fin 5, (i.val:ℤ)-2=x := by
    have h₁ : -2 ≤ x := by by_contra! h; nlinarith
    have h₂ : x ≤ 2 := by by_contra! h; nlinarith
    exact ⟨⟨(x+2).toNat, by omega⟩, by simp; omega⟩
  obtain ⟨i, hi⟩ := coord a.x (by nlinarith [sq_nonneg a.y,sq_nonneg a.z])
  obtain ⟨j, hj⟩ := coord a.y (by nlinarith [sq_nonneg a.x,sq_nonneg a.z])
  obtain ⟨k, hk⟩ := coord a.z (by nlinarith [sq_nonneg a.x,sq_nonneg a.y])
  specialize check i j k
  dsimp only at check
  rw [hi, hj, hk] at check
  rcases check hs hn with ⟨hx,hy,hz⟩|⟨hx,hy,hz⟩|⟨hx,hy,hz⟩
  · convert orbit_one using 1
    apply coords <;> simp [hx,hy,hz]
  · exact ⟨1, Or.inl (by apply coords <;> simp [hx,hy,hz,U])⟩
  · exact ⟨1, Or.inr (by apply coords <;> simp [hx,hy,hz,V])⟩

private theorem orbit_normal (t : ℝ) (ht : t^3 = 2) (ht₁ : 1 ≤ t)
    (a : R) (hn : norm a = 1) (hl : 1 ≤ eval t a) (hu : eval t a < 4) :
    Orbit a := by
  let Q := (a.x:ℝ)^2 + t^2*a.y^2 + t^4*a.z^2
  have hf : eval t a * (3*Q - (eval t a)^2) = 2 := norm_formula t ht a hn
  have he : 3*Q - (eval t a)^2 ≤ 2 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 3*Q - (eval t a)^2 by linarith)]
  have hs : Q < 6 := by nlinarith
  have hb : (a.x:ℝ)^2 + (a.y:ℝ)^2 + (a.z:ℝ)^2 < 6 := by
    unfold Q at hs
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ ht₁ (n:=2)) (sq_nonneg (a.y:ℝ)),
      mul_le_mul_of_nonneg_right (one_le_pow₀ ht₁ (n:=4)) (sq_nonneg (a.z:ℝ))]
  exact orbit_small a hn (by exact_mod_cast hb)

private theorem orbit_high (t : ℝ) (ht : t^3 = 2) (ht₁ : 1 ≤ t)
    (ht₂ : 1 + t + t^2 < 4) (a : R) (hn : norm a = 1) (hl : 1 ≤ eval t a) :
    Orbit a := by
  let E := 1+t+t^2
  have he : 1 < E := by unfold E; nlinarith
  obtain ⟨n, hu⟩ := pow_unbounded_of_one_lt (eval t a) he
  induction n generalizing a with
  | zero => simp only [pow_zero] at hu; linarith
  | succ n ih =>
    by_cases h : eval t a < E
    · exact orbit_normal t ht ht₁ a hn hl (h.trans ht₂)
    have h' : E ≤ eval t a := le_of_not_gt h
    have ep : 0 < E := by linarith
    have ee : eval t (a*V)*E = eval t a := eval_V t ht a
    have l : 1 ≤ eval t (a*V) := le_of_mul_le_mul_right (by rw [one_mul, ee]; exact h') ep
    have r : eval t (a*V) < E^n := lt_of_mul_lt_mul_right
      (by rw [ee, ← pow_succ]; exact hu) ep.le
    have hh := orbit_U (ih (a*V) ((norm_mul_V a).trans hn) l r)
    rwa [mul_assoc, mul_comm V, uv, mul_one] at hh

theorem norm_one_orbit (a : R) (hn : norm a = 1) : Orbit a := by
  let t := (2:ℝ)^((↑(3:ℕ):ℝ)⁻¹)
  have ht : t^3 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  have hmono : StrictMono fun x : ℝ => x^3 := (by decide : Odd 3).strictMono_pow
  have ht₁ : 1 ≤ t := le_of_lt (hmono.lt_iff_lt.mp (by norm_num [ht]))
  have ht₂ : t < 13/10 := hmono.lt_iff_lt.mp (by norm_num [ht])
  let E := 1+t+t^2
  have he : 1 < E := by unfold E; nlinarith
  have he' : E < 4 := by unfold E; nlinarith
  have hs : 0 < eval t a := by
    have h := norm_formula t ht a hn
    by_contra! hle
    have hne : 0 ≤ 3*((a.x : ℝ)^2 + t^2*a.y^2 + t^4*a.z^2) - (eval t a)^2 := by
      unfold eval
      linarith only [sq_nonneg ((a.x:ℝ)-t*a.y), sq_nonneg ((a.x:ℝ)-t^2*a.z),
        sq_nonneg (t*a.y-t^2*a.z)]
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hne]
  obtain ⟨n, hu⟩ := pow_unbounded_of_one_lt (1/eval t a) he
  replace hu := (div_lt_iff₀ hs).mp hu
  clear hs
  induction n generalizing a with
  | zero =>
    rw [pow_zero, one_mul] at hu
    exact orbit_high t ht ht₁ he' a hn hu.le
  | succ n ih =>
    rw [pow_succ, mul_assoc, mul_comm E, ← eval_U t ht] at hu
    have hh := orbit_V (ih (a*U) ((norm_mul_U a).trans hn) hu)
    rwa [mul_assoc, uv, mul_one] at hh

/-- The θ coefficient of V^(3n) is 3n modulo 9. -/
private theorem first (n : ℕ) :
    ∃ a b c : ℤ, (V^3)^n = ⟨1+3*a, 3*((n:ℤ)+3*b), 3*c⟩ := by
  have v3 : V^3 = ⟨1,3,-3⟩ := by apply coords <;> norm_num [pow_succ,V]
  induction n with
  | zero =>
    refine ⟨0,0,0,?_⟩
    apply coords <;> norm_num
  | succ n ih =>
    obtain ⟨a,b,c,h⟩ := ih
    refine ⟨a+6*(c-((n:ℤ)+3*b)), a+b-2*c, -1-3*a+3*((n:ℤ)+3*b)+c, ?_⟩
    rw [pow_succ, h, v3]
    apply coords <;> simp <;> ring

def Leading (w : R) : Prop :=
  ∃ D a b c : ℤ, 0 < D ∧ b % 3 ≠ 0 ∧ w = ⟨1+3*a, 3*D*b, 3*D*c⟩

private theorem leading_cube (w : R) (h : Leading w) : Leading (w^3) := by
  obtain ⟨D,a,b,c,hD,hb,rfl⟩ := h
  let x := 1+3*a
  let y := D*b
  let z := D*c
  refine ⟨3*D, a*x^2+a*x+a+18*y^3+36*z^3+36*x*y*z,
    x^2*b+6*x*D*c^2+18*D^2*b^2*c, x^2*c+3*x*D*b^2+18*D^2*b*c^2,
    by positivity, ?_, ?_⟩
  · have h' : x^2*b+6*x*D*c^2+18*D^2*b^2*c =
        b + 3*((2*a+3*a^2)*b+2*x*D*c^2+6*D^2*b^2*c) := by unfold x; ring
    rw [h']
    omega
  · apply coords <;> simp [pow_succ, x, y, z] <;> ring

private theorem leading (n : ℕ) (hn : 0 < n) : Leading ((V^3)^n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n % 3 = 0
    · have h' := leading_cube _ (ih (n/3) (by omega) (by omega))
      rwa [← pow_mul, show n/3*3 = n by omega] at h'
    obtain ⟨a,b,c,h'⟩ := first n
    exact ⟨1,a,(n:ℤ)+3*b,c,by decide,by omega,by simpa using h'⟩

private theorem V_nonzero (n : ℕ) (hn : 0 < n) : (V^n).y ≠ 0 := by
  obtain ⟨a,b,c,h⟩ := first (n/3)
  rcases show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega with h0|h1|h2
  · obtain ⟨D,r,s,t,hD,hs,h'⟩ := leading (n/3) (by omega)
    rw [← pow_mul, show 3*(n/3) = n by omega] at h'
    rw [h']
    exact mul_ne_zero (by positivity) (show s ≠ 0 by omega)
  · have h' : V^n = (V^3)^(n/3)*V := by
      rw [← pow_mul, ← pow_succ, show 3*(n/3)+1 = n by omega]
    rw [h',h]
    simp [V]
    omega
  · have h' : V^n = (V^3)^(n/3)*(V^2) := by
      rw [← pow_mul, ← pow_add, show 3*(n/3)+2 = n by omega]
    rw [h',h]
    norm_num [V,pow_two]
    omega

private theorem U_pos (n : ℕ) :
    0 < (U^n).x ∧ 0 ≤ (U^n).y ∧ 0 ≤ (U^n).z ∧ (0 < n → 0 < (U^n).y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    simp only [mul_x, mul_y, mul_z, show U.x = 1 from rfl, show U.y = 1 from rfl,
      show U.z = 1 from rfl, mul_one]
    omega

theorem no_middle (a : R) (hn : norm a = 1) (hy : a.y = 0) : a = 1 := by
  obtain ⟨n,h|h⟩ := norm_one_orbit a hn
  · rcases n.eq_zero_or_pos with rfl|hn'
    · simpa using h
    · rw [h] at hy
      exact False.elim (((U_pos n).2.2.2 hn').ne' hy)
  · rcases n.eq_zero_or_pos with rfl|hn'
    · simpa using h
    · rw [h] at hy
      exact False.elim (V_nonzero n hn' hy)

end Cube

theorem cubic (A C : ℕ) (hA : 0 < A) (hC : 0 < C)
    (h : |(A : ℤ)^3 - 2^2 * (C : ℤ)^3| = 1) : False := by
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp h with h|h
  · have hn : Cube.norm ⟨A,0,-(C:ℤ)⟩ = 1 := by
      simp only [Cube.norm]; linear_combination h
    have := congrArg Cube.R.z (Cube.no_middle _ hn rfl)
    change -(C : ℤ) = 0 at this
    omega
  · have hn : Cube.norm ⟨-(A:ℤ),0,C⟩ = 1 := by
      simp only [Cube.norm]; linear_combination -h
    have := congrArg Cube.R.x (Cube.no_middle _ hn rfl)
    change -(A : ℤ) = 1 at this
    omega

end PowerGap

namespace Rad
open Polynomial
noncomputable def modulus (p : ℕ) : ℤ[X] := X^p-2
abbrev Order (p : ℕ) := AdjoinRoot (modulus p)
noncomputable abbrev rootU (p : ℕ) : Order p := AdjoinRoot.root (modulus p)
end Rad

namespace Rad
open Polynomial
variable {R S : Type} [CommRing R] [CommRing S]

def leval (x : R) : List ℤ → R
  | [] => 0
  | a::w => (a:R) + x * leval x w

theorem P_root (p : ℕ) : (rootU p)^p = 2 := by
  have h : AdjoinRoot.mk (modulus p) (modulus p) = 0 := AdjoinRoot.mk_self
  unfold modulus at h
  rw [map_sub,map_pow,map_ofNat,sub_eq_zero,AdjoinRoot.mk_X] at h
  exact h

end Rad

namespace Rad
namespace InvCheck
variable {R : Type} [CommRing R]

/-- Coefficients of k f + g, starting at the constant term. -/
def lin (k : ℤ) : List ℤ → List ℤ → List ℤ
  | [], g => g
  | a::f, [] => k*a :: lin k f []
  | a::f, b::g => (k*a+b) :: lin k f g

theorem lin_eq (x : R) (k : ℤ) (f g : List ℤ) :
    leval x (lin k f g) = k * leval x f + leval x g := by
  induction f generalizing g with
  | nil => simp [lin, leval]
  | cons a f ih =>
    cases g <;> simp only [lin, leval, ih, Int.cast_mul, Int.cast_add] <;> ring

def prod (v : List ℤ) : List ℤ → List ℤ
  | [] => []
  | a::u => lin a v (0 :: prod v u)

theorem prod_eq (x : R) (u v : List ℤ) :
    leval x (prod v u) = leval x u * leval x v := by
  induction u with
  | nil => simp [prod, leval]
  | cons a u ih => simp only [prod, lin_eq, leval, ih, Int.cast_zero]; ring
end InvCheck
end Rad
namespace Rad
namespace Cp
open InvCheck
variable {R : Type} [CommRing R]

theorem cut (x : R) (n : ℕ) (u : List ℤ) :
    leval x u = leval x (u.take n) + x^n * leval x (u.drop n) := by
  induction n generalizing u with
  | zero => simp [leval]
  | succ n ih =>
    cases u with
    | nil => simp [leval]
    | cons a u =>
      simp only [leval, List.take_succ_cons, List.drop_succ_cons, pow_succ]
      rw [ih u]
      ring

def red (p : ℕ) (q : List ℤ) : List ℤ → List ℤ
  | [] => []
  | a::u =>
    let t := a :: red p q u
    match t.drop p with
    | [] => t
    | h => lin 1 (prod q h) (t.take p)

theorem red_eq {x : R} {p : ℕ} {q : List ℤ} (hq : leval x q = x^p) (u : List ℤ) :
    leval x (red p q u) = leval x u := by
  induction u with
  | nil => rfl
  | cons a v ih =>
    let t := a :: red p q v
    have ht : leval x t = leval x (a::v) := by simp only [t,leval,ih]
    simp only [red]
    split
    · exact ht
    · rw [← ht, cut x p t, lin_eq, prod_eq, hq]
      dsimp only [t]
      ring

def steps : List Bool → ℕ
  | [] => 1
  | b::d => if b then steps d * 2 + 1 else steps d * 2

def qList (_p : ℕ) : List ℤ := [2]
theorem q_eq {p : ℕ} : leval (rootU p) (qList p) = (rootU p)^p := by
  simp [qList, leval, P_root]
def divList (m : ℤ) : List ℤ → Bool
  | [] => true
  | a::u => a%m == 0 && divList m u

theorem div_eq (x : R) (m : ℤ) (v : List ℤ) (h : divList m v = true) :
    (m:R) ∣ leval x v := by
  induction v with
  | nil => exact dvd_zero _
  | cons a v ih =>
    simp only [divList, Bool.and_eq_true, beq_iff_eq] at h
    exact dvd_add (map_dvd (Int.castRingHom R) (Int.dvd_of_emod_eq_zero h.1)) (dvd_mul_of_dvd_right (ih h.2) _)

def Scalar {R : Type} [CommRing R] (p : ℕ) (x : R) (a : ℤ) (b : R) : Prop :=
  ∃ t : R, x = (a : R) + (p : R) * (b + (p : R) * t)

end Cp
end Rad

namespace Rad

section RankPrime

open NumberField NumberField.InfinitePlace Polynomial

/-- The order generated by the real radical has degree `p` and just one real embedding. -/
theorem field_data_all (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    (modulus p).Monic ∧ (modulus p).natDegree = p ∧ Irreducible (modulus p) ∧
    (∀ x y : ℝ, x ^ p = 2 → y ^ p = 2 → x = y) := by
  have he : modulus p = X ^ p - C (2 : ℤ) := by simp [modulus]
  have hm : (modulus p).Monic := he.symm ▸ monic_X_pow_sub_C _ hp.ne_zero
  have hd : (modulus p).natDegree = p := by rw [he, natDegree_X_pow_sub_C]
  refine ⟨hm, hd, ?_, fun _ _ hx hy =>
    (hp.odd_of_ne_two hp2.ne').pow_injective (hx.trans hy.symm)⟩
  have hP : (Ideal.span ({2} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime two_ne_zero).mpr (by norm_num)
  refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hm.isPrimitive
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    decide
  · intro i hi
    have h : i < p := hd ▸ coe_lt_degree.mp hi
    rw [he, coeff_sub, coeff_X_pow, coeff_C, Ideal.mem_span_singleton]
    simp only [if_neg h.ne]
    split <;> decide
  · rw [← natDegree_pos_iff_degree_pos, hd]
    exact hp.pos
  · rw [he, coeff_sub, coeff_X_pow, coeff_C, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    simp only [if_neg hp.ne_zero.symm, if_true]
    decide

/-- In a free integral module one can divide a nontrivial relation by a prime
until at least one of its coefficients is prime to the chosen prime. -/
private theorem depVector (l : ℕ) (hl : l.Prime) {M : Type} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {n : ℕ} (u : Fin (n+1) → M) (h : Module.finrank ℤ M ≤ n) :
    ∃ c : Fin (n+1) → ℤ, (∃ i, ¬ (l : ℤ) ∣ c i) ∧ ∑ i, c i • u i = 0 := by
  classical
  have hn : ¬ LinearIndependent ℤ u := by
    intro hi
    have := hi.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨f, hf, j, hj⟩ := hn
  have hex : ∃ k : ℕ, ∃ c : Fin (n+1) → ℤ,
      (c j).natAbs = k ∧ c j ≠ 0 ∧ ∑ i, c i • u i = 0 :=
    ⟨_, f, rfl, hj, hf⟩
  obtain ⟨c, hc, hne, hsum⟩ := Nat.find_spec hex
  refine ⟨c, ?_, hsum⟩
  by_contra he
  push Not at he
  choose b hb using he
  have hzero : (l : ℤ) • (∑ i, b i • u i) = 0 := by
    rw [Finset.smul_sum]
    simpa only [hb, mul_smul] using hsum
  have hbzero := (smul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hl.ne_zero)
  have hbj : b j ≠ 0 := by intro h; exact hne (by rw [hb j, h, mul_zero])
  have hmin := Nat.find_min' hex (m := (b j).natAbs) ⟨b, rfl, hbj, hbzero⟩
  rw [← hc, hb, Int.natAbs_mul, Int.natAbs_natCast] at hmin
  exact (not_lt_of_ge hmin) (by simpa using Nat.mul_lt_mul_of_pos_right hl.one_lt (Int.natAbs_pos.mpr hbj))

/-- Dirichlet's theorem bounds the free rank and odd field degree forces
the torsion subgroup of the units to have exponent two. -/
private theorem depUnits (l : ℕ) (hl : l.Prime) {K : Type} [Field K] [NumberField K] {n : ℕ}
    (hdeg : Module.finrank ℚ K = 2*n+1)
    (hreal : ∀ f g : K →+* ℝ, f = g) (W : Fin (n+1) → (𝓞 K)ˣ) :
    ∃ c : Fin (n+1) → ℤ, (∃ i, ¬ (l : ℤ) ∣ c i) ∧ (∏ i, W i ^ c i)^2 = 1 := by
  classical
  have hR : nrRealPlaces K ≤ 1 := by
    apply Fintype.card_le_one_iff.mpr
    intro w v
    apply Subtype.ext
    ext x
    rw [← norm_embedding_of_isReal w.property, ← norm_embedding_of_isReal v.property,
      hreal (embedding_of_isReal w.property) (embedding_of_isReal v.property)]
  have hunit : Units.rank K ≤ n := by
    rw [Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
    have := card_add_two_mul_card_eq_rank K
    omega
  have hrank := (Units.finrank_modTorsion K).le.trans hunit
  let q := QuotientGroup.mk' (Units.torsion K)
  obtain ⟨c, ho, hc⟩ := depVector l hl (fun i => Additive.ofMul (q (W i))) hrank
  refine ⟨c, ho, ?_⟩
  have ht : (∏ i, W i ^ c i) ∈ Units.torsion K := by
    rw [← QuotientGroup.eq_one_iff, ← ofMul_eq_zero, QuotientGroup.mk_prod, ofMul_prod]
    exact hc
  have odd : Odd (Module.finrank ℚ K) := ⟨n, hdeg⟩
  have h1 : (∏ i, W i ^ c i) = 1 ∨ (∏ i, W i ^ c i) = -1 :=
    Units.torsion_eq_one_or_neg_one_of_odd_finrank odd ⟨_, ht⟩
  rcases h1 with h1 | h1 <;> simp [h1]

private theorem depEmb {p : ℕ} (f : Order p →+* ℝ) :
    f (rootU p) ^ p = 2 := by
  let e := f.comp (AdjoinRoot.mk (modulus p))
  have h : e (X ^ p - 2) = 0 := by
    change f (AdjoinRoot.mk (modulus p) (modulus p)) = 0
    rw [AdjoinRoot.mk_self, map_zero]
  rw [map_sub, map_pow, map_ofNat, sub_eq_zero] at h
  exact h

private theorem depUnique {p : ℕ} (hu : ∀ x y : ℝ, x ^ p = 2 → y ^ p = 2 → x = y)
    (f g : Order p →+* ℝ) : f = g := by
  exact AdjoinRoot.ringHom_ext (Subsingleton.elim _ _) (hu _ _ (depEmb f) (depEmb g))

private theorem depDim {p : ℕ} (hm : (modulus p).Monic)
    (hd : (modulus p).natDegree = p) (K : Type) [Field K] [CharZero K]
    [Algebra (Order p) K] [IsFractionRing (Order p) K] : Module.finrank ℚ K = p := by
  have : IsScalarTower ℤ (Order p) K := IsScalarTower.of_algebraMap_eq fun z => by simp
  rw [IsFractionRing.finrank_eq ℤ ℚ (Order p) K, (AdjoinRoot.powerBasis' hm).finrank]
  exact hd

private theorem depMap {p : ℕ} (hm : (modulus p).Monic)
    (K : Type) [Field K] [Algebra (Order p) K] [IsFractionRing (Order p) K] :
    ∃ e : Order p →+* 𝓞 K, Function.Injective e := by
  have : Module.Finite ℤ (Order p) := hm.finite_adjoinRoot
  have : IsScalarTower ℤ (Order p) K := IsScalarTower.of_algebraMap_eq fun z => by simp
  let e : Order p →+* 𝓞 K :=
    { toFun := fun x => ⟨algebraMap (Order p) K x,
        (Algebra.IsIntegral.isIntegral (R := ℤ) x).algebraMap⟩
      map_zero' := RingOfIntegers.ext (map_zero (algebraMap (Order p) K))
      map_one' := RingOfIntegers.ext (map_one (algebraMap (Order p) K))
      map_mul' := fun x y => RingOfIntegers.ext (map_mul (algebraMap (Order p) K) x y)
      map_add' := fun x y => RingOfIntegers.ext (map_add (algebraMap (Order p) K) x y) }
  have hinj : Function.Injective e := by
    intro x y he
    exact IsFractionRing.injective (Order p) K (congrArg (fun z : 𝓞 K => (z : K)) he)
  exact ⟨e, hinj⟩

theorem dep (l : ℕ) (hl : l.Prime) {p n : ℕ} (hp : p = 2*n+1) (hm : (modulus p).Monic)
    (hd : (modulus p).natDegree = p) (hir : Irreducible (modulus p))
    (hu : ∀ x y : ℝ, x ^ p = 2 → y ^ p = 2 → x = y)
    (V : Fin (n+1) → (Order p)ˣ) :
    ∃ c : Fin (n+1) → ℤ, (∃ i, ¬ (l : ℤ) ∣ c i) ∧ (∏ i, V i ^ c i)^2 = 1 := by
  have : IsDomain (Order p) := AdjoinRoot.isDomain_of_prime hir.prime
  have hdeg : (modulus p).degree ≠ 0 := by
    rw [degree_eq_natDegree hm.ne_zero, hd, hp]
    exact_mod_cast Nat.succ_ne_zero (2*n)
  have : CharZero (Order p) := charZero_of_injective_ringHom
    (AdjoinRoot.of.injective_of_degree_ne_zero hdeg)
  let K := FractionRing (Order p)
  have : CharZero K := charZero_of_injective_ringHom (IsFractionRing.injective (Order p) K)
  have hdim : Module.finrank ℚ K = 2*n+1 := (depDim hm hd K).trans hp
  have : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (by rw [hdim]; omega)
  have : NumberField K := NumberField.mk
  have hreal (f g : K →+* ℝ) : f = g := by
    apply IsFractionRing.ringHom_ext (A := Order p)
    exact RingHom.ext_iff.mp (depUnique hu (f.comp (algebraMap (Order p) K))
      (g.comp (algebraMap (Order p) K)))
  obtain ⟨e, hinj⟩ := depMap hm K
  let E := Units.map e.toMonoidHom
  obtain ⟨c, ho, hc⟩ := depUnits l hl hdim hreal (fun i => E (V i))
  refine ⟨c, ho, (Units.map_injective (f := e.toMonoidHom) hinj) ?_⟩
  rw [map_pow, map_prod, map_one]
  simpa only [map_zpow] using hc

end RankPrime

end Rad

namespace Rad
open Polynomial

private theorem coeff_leval_X (l : List ℤ) (j : ℕ) :
    (leval (X : ℤ[X]) l).coeff j = l.getD j 0 := by
  induction l generalizing j with
  | nil => simp [leval]
  | cons a l ih =>
    have ha : (a : ℤ[X]) = C a := by
      simpa only [Int.cast_id] using (map_intCast (C : ℤ →+* ℤ[X]) a).symm
    rw [leval, ha, coeff_add]
    cases j with
    | zero => simp
    | succ j => rw [coeff_C_succ, coeff_X_mul, zero_add, ih, List.getD_cons_succ]

private theorem leval_coord {p : ℕ} (hm : (modulus p).Monic)
    (hd : (modulus p).natDegree = p) (l : List ℤ) (hl : l.length ≤ p) (j : ℕ) :
    ((AdjoinRoot.modByMonicHom hm) (leval (rootU p) l)).coeff j = l.getD j 0 := by
  have he : AdjoinRoot.mk (modulus p) (leval X l) = leval (rootU p) l := by
    clear hl
    induction l with
    | nil => simp [leval]
    | cons a l ih => simp only [leval, map_add, map_intCast, map_mul, AdjoinRoot.mk_X, ih, rootU]
  have hdeg : (leval (X : ℤ[X]) l).degree < (modulus p).degree := by
    rw [degree_eq_natDegree hm.ne_zero, hd, degree_lt_iff_coeff_zero]
    intro i hi
    rw [coeff_leval_X, List.getD_eq_default l 0 (hl.trans hi)]
  rw [← he, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hm).mpr hdeg,
    coeff_leval_X]

theorem coord_indep {p n : ℕ} (hm : (modulus p).Monic) (hd : (modulus p).natDegree = p)
    (L : Fin (n+1) → List ℤ) (hlen : ∀ i, (L i).length ≤ p)
    (hi : ∀ e : Fin (n+1) → ℤ, (∀ j : ℕ, 0 < j → j < p →
      (p : ℤ) ∣ ∑ i, e i * (L i).getD j 0) → ∀ i, (p : ℤ) ∣ e i)
    (e : Fin (n+1) → ℤ) (c : ℤ)
    (h : (p : Order p) ∣ (∑ i, (e i : Order p)*leval (rootU p) (L i)) - (c : Order p)) :
    ∀ i, (p : ℤ) ∣ e i := by
  apply hi e
  intro j hj hjp
  obtain ⟨q,hq⟩ := h
  let F : Order p →ₗ[ℤ] ℤ := (lcoeff ℤ j).comp (AdjoinRoot.modByMonicHom hm)
  have he (l : List ℤ) (hl : l.length ≤ p) : F (leval (rootU p) l) = l.getD j 0 :=
    leval_coord hm hd l hl j
  have hc : F (c : Order p) = 0 := by
    have h1 := he [c] (by simp; omega)
    rw [List.getD_eq_default [c] 0 (by simp; omega)] at h1
    simpa [leval] using h1
  refine ⟨F q, ?_⟩
  have hF := congrArg F hq
  rw [map_sub, hc, sub_zero, map_sum, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at hF
  rw [← hF]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← zsmul_eq_mul, map_zsmul, he _ (hlen i), zsmul_eq_mul, Int.cast_id]

theorem lead_nonunit {p : ℕ} (hm : (modulus p).Monic)
    (hd : (modulus p).natDegree = p) (hp : p.Prime) : ¬ IsUnit (p : Order p) := by
  intro h
  obtain ⟨q,hq⟩ := (show (p : Order p) ∣ 1 from h.dvd)
  let F : Order p →ₗ[ℤ] ℤ := (lcoeff ℤ 0).comp (AdjoinRoot.modByMonicHom hm)
  have h1 : F 1 = 1 := by
    have he : F (leval (rootU p) [1]) = ([1] : List ℤ).getD 0 0 :=
      leval_coord hm hd [1] (by simp; exact hp.pos) 0
    simpa [leval] using he
  have hF := congrArg F hq
  rw [h1, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at hF
  have hp1 : (p : ℤ) ∣ 1 := ⟨F q, hF⟩
  exact hp.not_dvd_one (by exact_mod_cast hp1)

end Rad

namespace Rad
namespace Lead

variable {R : Type} [CommRing R] {p k n : ℕ}

/-- A first-order expansion modulo p^(k+1), with the constant term factored out
of the linear coefficient. -/
def expansion (p k : ℕ) (X A B : R) : Prop :=
  ∃ z : R, X = A + (p : R)^k * (A * B + (p : R) * z)

theorem one : expansion p k (1 : R) 1 0 :=
  ⟨0, by ring⟩

theorem mul {x y a b c d : R} (hk : 0 < k)
    (hx : expansion p k x a b) (hy : expansion p k y c d) :
    expansion p k (x*y) (a*c) (b+d) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨a*v+c*u+(p : R)^l * (a*b+p*u) * (c*d+p*v), ?_⟩
  rw [pow_succ]
  ring

theorem power {x a b : R} (hk : 0 < k)
    (hx : expansion p k x a b) (m : ℕ) :
    expansion p k (x^m) (a^m) ((m : R)*b) := by
  induction m with
  | zero => simpa only [pow_zero, Nat.cast_zero, zero_mul] using (one (R := R) (p := p) (k := k))
  | succ m ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul hk ih hx

theorem products {x a b : Fin (n+1) → R} (hk : 0 < k)
    (hx : ∀ i, expansion p k (x i) (a i) (b i)) (m : Fin (n+1) → ℕ)
    (s : Finset (Fin (n+1))) :
    expansion p k (∏ i ∈ s, x i ^ m i) (∏ i ∈ s, a i ^ m i)
      (∑ i ∈ s, (m i : R)*b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (R := R) (p := p) (k := k))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul hk (power hk (hx i) (m i)) ih

theorem split_powers (V : Fin (n+1) → Rˣ) (e : Fin (n+1) → ℤ)
    (he : (∏ i, V i ^ e i)^2 = 1) :
    (∏ i, (V i : R) ^ (e i*2).toNat) =
    (∏ i, (V i : R) ^ (-(e i*2)).toNat) := by
  have huv : (∏ i, V i ^ (e i*2).toNat) = ∏ i, V i ^ (-(e i*2)).toNat := by
    apply div_eq_one.mp
    rw [← Finset.prod_div_distrib, ← he, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_sub,
      Int.toNat_sub_toNat_neg, zpow_mul]
    norm_num
  let f : Rˣ →* R := ⟨⟨fun u => u.val, rfl⟩, fun _ _ => rfl⟩
  have h := congrArg f huv
  simp only [map_prod, map_pow] at h
  exact h

variable [IsDomain R] [CharZero R]

theorem int_dvd (hp : p.Prime) (hn : ¬ (p : R) ∣ 1) (k : ℕ)
    (m : ℤ) (h : (p : R)^k ∣ (m : R)) : (p : ℤ)^k ∣ m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have hd : (p : R) ∣ (m : R) := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) h
    have hm : (p : ℤ) ∣ m := by
      by_contra hn'
      obtain ⟨x, y, hxy⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hn'
      have hxy' := congrArg (fun z : ℤ => (z : R)) hxy
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at hxy'
      apply hn
      rw [← hxy']
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hd _)
    obtain ⟨t, rfl⟩ := hm
    rw [pow_succ', Int.cast_mul, Int.cast_natCast] at h
    have ht := ih t ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero)).mp h)
    rw [pow_succ']
    exact mul_dvd_mul_left _ ht

theorem equal (hp : p.Prime) (hn : ¬ (p : R) ∣ 1) {X : R}
    {A B : ℤ} {u v : R} (ha : expansion p k X (A : R) u)
    (hb : expansion p k X (B : R) v) :
    (p : ℤ)^k ∣ B - A ∧ ∃ c : ℤ, (p : R) ∣ (A : R)*u - (B : R)*v - (c : R) := by
  obtain ⟨z, hz⟩ := ha
  obtain ⟨w, hw⟩ := hb
  have he : ((B-A : ℤ) : R) = (p : R)^k * ((A:R)*u - (B:R)*v + p*(z-w)) := by
    rw [Int.cast_sub]
    linear_combination hz - hw
  have hd := int_dvd hp hn k (B-A) ⟨_, he⟩
  refine ⟨hd, ?_⟩
  obtain ⟨c, hc⟩ := hd
  rw [hc, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at he
  have hh := mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)) he
  refine ⟨c, w-z, ?_⟩
  rw [hh]
  ring

end Lead

open Lead in
/-- Independence of the leading directions modulo p, up to rational constants,
detects each exponent in a multiplicative relation up to sign. -/
theorem lead_indep {R : Type} [CommRing R] [IsDomain R] [CharZero R] {p n : ℕ}
    (hp : p.Prime) (hp2 : 2 < p)
    (V : Fin (n+1) → Rˣ) (a : Fin (n+1) → ℤ) (b : Fin (n+1) → R)
    (k : ℕ) (hk : 0 < k) (ha : ∀ i, ¬ (p : ℤ) ∣ a i)
    (hv : ∀ i, (V i : R) = ↑(a i) + (p : R)^k * b i)
    (hi : ∀ (e : Fin (n+1) → ℤ) (c : ℤ),
      (p : R) ∣ (∑ i, (e i : R)*b i) - (c : R) → ∀ i, (p : ℤ) ∣ e i)
    (e : Fin (n+1) → ℤ) (he : (∏ i, V i ^ e i)^2 = 1) :
    ∀ i, (p : ℤ) ∣ e i := by
  have hpz := Nat.prime_iff_prime_int.mp hp
  have hn : ¬ (p : R) ∣ 1 := by
    intro h
    have hc : (p : R) ∣ (∑ i, ((1 : ℤ) : R)*b i) - ((0 : ℤ) : R) :=
      (dvd_trans h (one_dvd _))
    exact hpz.not_dvd_one (hi (fun _ => 1) 0 hc 0)
  have hc : ∀ i, ∃ d f : ℤ, d*(p:ℤ)+f*a i=1 :=
    fun i => hpz.coprime_iff_not_dvd.mpr (ha i)
  choose d f hf using hc
  have hf' : ∀ i, ¬ (p:ℤ) ∣ f i := by
    intro i h
    apply hpz.not_dvd_one
    rw [← hf i]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left h _)
  have hex : ∀ i, expansion p k (V i : R) (a i : R) ((f i : R)*b i) := by
    intro i
    refine ⟨(d i : R)*b i, ?_⟩
    have h := congrArg (fun z : ℤ => (z : R)) (hf i)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h
    rw [hv]
    linear_combination -(p : R)^k * b i * h
  let m := fun i => (e i*2).toNat
  let l := fun i => (-(e i*2)).toNat
  let A := ∏ i, a i ^ m i
  let B := ∏ i, a i ^ l i
  have hA : ¬(p:ℤ) ∣ A := by
    intro h
    obtain ⟨i, _, hpow⟩ := (hpz.dvd_finsetProd_iff _).mp h
    exact ha i (hpz.dvd_of_dvd_pow hpow)
  have h₁ := products hk hex m Finset.univ
  have h₂ := products hk hex l Finset.univ
  have heq : (∏ i, (V i : R)^m i) = (∏ i, (V i : R)^l i) := split_powers V e he
  rw [← heq] at h₂
  have ca : (A : R) = ∏ i, (a i : R)^m i := by simp [A, Int.cast_prod]
  have cb : (B : R) = ∏ i, (a i : R)^l i := by simp [B, Int.cast_prod]
  rw [← ca] at h₁
  rw [← cb] at h₂
  obtain ⟨hBA, c, hdiv⟩ := Lead.equal hp hn h₁ h₂
  let w := fun i => (A*(m i:ℤ)-B*(l i:ℤ))*f i
  have hw : (p:R) ∣ (∑ i, (w i:R)*b i) - (c:R) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib] at hdiv
    convert hdiv using 2
    apply Finset.sum_congr rfl
    intro i _
    simp only [w, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    ring
  have hpBA : (p:ℤ) ∣ B - A := dvd_trans (dvd_pow_self _ hk.ne') hBA
  have hp2' : ¬(p : ℤ) ∣ 2 := by
    intro h
    have h' : (p : ℤ) ∣ ((2 : ℕ) : ℤ) := by simpa using h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp h'))
  intro i
  have hcoe : (m i : ℤ) - (l i : ℤ) = e i*2 := Int.toNat_sub_toNat_neg _
  have hprod := (hpz.dvd_or_dvd (hi w c hw i)).resolve_right (hf' i)
  have htarget : (p:ℤ) ∣ A*(e i*2) := by
    rw [← hcoe, show A*((m i : ℤ)-(l i : ℤ)) =
        (A*(m i:ℤ)-B*(l i:ℤ)) + (B-A)*(l i:ℤ) by ring]
    exact dvd_add hprod (dvd_mul_of_dvd_left hpBA (l i : ℤ))
  exact (hpz.dvd_or_dvd ((hpz.dvd_or_dvd htarget).resolve_left hA)).resolve_right hp2'

end Rad


namespace Rad

/-- Only the linear term in the binomial expansion contributes at the next depth. -/
private theorem raise_step {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (x y : R) (k : ℕ) (hk : 0 < k) :
    ∃ t : R, (x + (p : R)^k * y)^p =
        x^p + (p : R)^(k+1) * (x^(p-1) * y + (p : R) * t) := by
  let f (i : ℕ) := ((p : R)^k * y)^i * x^(p-i) * (p.choose i : R)
  have hd : (p : R)^(k+2) ∣ ∑ i ∈ Finset.range (p-1), f (2+i) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    dsimp only [f]
    rw [mul_pow, ← pow_mul]
    by_cases hlt : 2+i < p
    · rw [pow_succ (p : R) (k+1)]
      exact mul_dvd_mul
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (pow_dvd_pow _ (by nlinarith : k+1 ≤ k*(2+i))) _) _)
        (Nat.cast_dvd_cast (hp.dvd_choose_self (by omega) hlt))
    · have h3 : 3 ≤ 2+i := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow _ (by nlinarith : k+2 ≤ k*(2+i))) _) _) _
  obtain ⟨t, ht⟩ := hd
  refine ⟨t, ?_⟩
  rw [add_comm, add_pow]
  change ∑ i ∈ Finset.range (p+1), f i = _
  rw [show p+1 = 2+(p-1) by omega, Finset.sum_range_add, ht]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, f, pow_zero, pow_one,
    Nat.sub_zero, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
  ring

/-- Raising to a prime power lifts congruences modulo that prime to its square. -/
theorem power_lift {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime)
    {x y : R} (h : (p : R) ∣ x-y) : (p : R)^2 ∣ x^p-y^p := by
  obtain ⟨b, hb⟩ := h
  rw [sub_eq_iff_eq_add'.mp hb]
  by_cases hp2 : 2 < p
  · obtain ⟨t, ht⟩ := raise_step hp hp2 y b 1 (by decide)
    rw [pow_one] at ht
    rw [ht, add_sub_cancel_left]
    exact dvd_mul_right _ _
  · have h2 := hp.two_le
    obtain rfl : p = 2 := by omega
    refine ⟨b*y+b^2, ?_⟩
    push_cast
    ring

/-- Record the first nonconstant direction after successive prime powers. -/
theorem raise_lead {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (a : ℤ) (b : R) (ha : ¬ (p : ℤ) ∣ a)
    (k : ℕ) (hk : 0 < k) :
    ∃ (c d : ℤ) (t : R), ¬ (p : ℤ) ∣ c ∧ ¬ (p : ℤ) ∣ d ∧
      ((a : R) + (p : R)*b)^(p^(k-1)) =
        (c : R) + (p : R)^k * ((d : R)*b + (p : R)*t) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  change 1 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨a, 1, 0, ha, hpZ.not_dvd_one, by simp⟩
  | succ k hk ih =>
    obtain ⟨c, d, t, hc, hd, he⟩ := ih
    obtain ⟨s, hs⟩ := raise_step hp hp2 (c : R)
      ((d : R)*b + (p : R)*t) k hk
    refine ⟨c^p, c^(p-1)*d, (c : R)^(p-1)*t + s,
      (fun h => hc (hpZ.dvd_of_dvd_pow h)),
      hpZ.not_dvd_mul (fun h => hc (hpZ.dvd_of_dvd_pow h)) hd, ?_⟩
    rw [show p^(k+1-1) = p^(k-1)*p by
      rw [← pow_succ, show k-1+1 = k by omega, Nat.add_sub_cancel],
      pow_mul, he, hs, Int.cast_mul, Int.cast_pow, Int.cast_pow]
    ring

end Rad


namespace Rad
open Polynomial

/-- The order has unit rank at most n. Having n+1 units with independent leading
directions at a common depth would contradict the resulting integral relation. -/
theorem lead_false {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hpn : p = 2*n+1)
    (k : ℕ) (hk : 0 < k) (B : Fin (n+1) → Order p)
    (hi : ∀ (e : Fin (n+1) → ℤ) (c : ℤ),
      (p : Order p) ∣ (∑ i, (e i : Order p) * B i) - (c : Order p) →
        ∀ i, (p : ℤ) ∣ e i)
    (hv : ∀ i, ∃ (V : (Order p)ˣ) (a d : ℤ) (t : Order p),
      ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ d ∧
        (V : Order p) = (a : Order p) +
          (p : Order p)^k * ((d : Order p) * B i + (p : Order p)*t)) :
    False := by
  obtain ⟨hm, hd, hir, hu⟩ := field_data_all p hp hp2
  have : IsDomain (Order p) := AdjoinRoot.isDomain_of_prime hir.prime
  have hdeg : (modulus p).degree ≠ 0 := by
    rw [degree_eq_natDegree hm.ne_zero, hd, hpn]
    exact_mod_cast Nat.succ_ne_zero (2*n)
  have : CharZero (Order p) := charZero_of_injective_ringHom
    (AdjoinRoot.of.injective_of_degree_ne_zero hdeg)
  choose V a d t ha hd' he using hv
  obtain ⟨e, ⟨j, hj⟩, hrel⟩ := dep p hp hpn hm hd hir hu V
  let b := fun i => (d i : Order p) * B i + (p : Order p) * t i
  apply hj
  refine lead_indep hp hp2 V a b k hk ha he ?_ e hrel j
  intro f c hf i
  have eq : (∑ j, (f j : Order p) * b j) - (c : Order p) =
      (∑ j, (↑(f j * d j) : Order p) * B j) - (c : Order p) +
        (p : Order p) * (∑ j, (f j : Order p)*t j) := by
    rw [sub_add_eq_add_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Int.cast_mul]
    dsimp [b]
    ring
  rw [eq] at hf
  have hdiv := (dvd_add_left (dvd_mul_right (p : Order p) _)).mp hf
  have hprod := hi (fun j => f j * d j) c hdiv i
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hprod).resolve_right (hd' i)

end Rad


namespace Rad

/-- A unit whose first nonconstant direction at depth k is a nonzero multiple of B. -/
def Witness {R : Type} [CommRing R] (p k : ℕ) (B : R) : Prop :=
  ∃ (V : Rˣ) (a d : ℤ) (t : R), ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ d ∧
    (V : R) = (a : R) + (p : R)^k * ((d : R) * B + (p : R)*t)

private theorem scalar_part {R : Type} [CommRing R] {p : ℕ} (hn : ¬ IsUnit (p : R))
    {x y : R} {a : ℤ} (hx : IsUnit x) (he : x = (a : R) + y) (hy : (p : R) ∣ y) :
    ¬ (p : ℤ) ∣ a := by
  intro ha
  have haR : (p : R) ∣ (a : R) := by
    simpa only [Int.cast_natCast] using (Int.cast_dvd_cast (α := R) _ _ ha)
  have hd : (p : R) ∣ x := by rw [he]; exact dvd_add haR hy
  exact hn (isUnit_of_dvd_one (hd.trans hx.dvd))

/-- Raise a verified unit direction to the requested common depth. -/
theorem for_unit {R : Type} [CommRing R] {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hk : 0 < k) (hn : ¬ IsUnit (p : R)) {x B : R} {a : ℤ} (hx : IsUnit x)
    (h : Cp.Scalar p (x^p) a B) : Witness p k B := by
  obtain ⟨t, ht⟩ := h
  have ha := scalar_part hn (hx.pow p) ht (dvd_mul_right _ _)
  obtain ⟨c, d, s, hc, hd, he⟩ := raise_lead hp hp2 a (B + (p : R)*t) ha k hk
  refine ⟨((hx.pow p).pow (p^(k-1))).unit, c, d, (d : R)*t + s, hc, hd, ?_⟩
  rw [IsUnit.unit_spec, ht, he]
  ring

/-- A slope representative up to an invertible scalar modulo p gives the same direction. -/
theorem for_slope {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime)
    (hn : ¬ IsUnit (p : R)) {x y B : R} {a b : ℤ} (hx : IsUnit x)
    (hb : ¬ (p : ℤ) ∣ b) (hd : (p : R) ∣ x - (b : R)*y)
    (h : Cp.Scalar p (y^p) a B) : Witness p 1 B := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨s, hs⟩ := power_lift hp hd
  have he : x^p = ((b^p*a : ℤ) : R) +
      (p : R) * (((b^p : ℤ) : R)*B + (p : R)*((b : R)^p*t + s)) := by
    rw [sub_eq_iff_eq_add'.mp hs, mul_pow, ht, Int.cast_mul, Int.cast_pow]
    ring
  have hc := scalar_part hn (hx.pow p) he (dvd_mul_right _ _)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨(hx.pow p).unit, b^p*a, b^p, (b : R)^p*t + s, hc,
    fun h => hb (hpZ.dvd_of_dvd_pow h), ?_⟩
  rw [IsUnit.unit_spec, pow_one]
  exact he

/-- The depth of a nonzero slope divisible by p is its ordinary integer multiplicity. -/
theorem for_deep {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime)
    (hn : ¬ IsUnit (p : R)) {B : R} {a b : ℤ}
    (hx : IsUnit ((a : R) + (b : R)*B)) (hb : (p : ℤ) ∣ b) (hb0 : b ≠ 0) :
    ∃ k, 0 < k ∧ Witness p k B := by
  have hf : FiniteMultiplicity (p : ℤ) b :=
    Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.ne_one, hb0⟩
  obtain ⟨d, he, hd⟩ := hf.exists_eq_pow_mul_and_not_dvd
  have hbR : (p : R) ∣ (b : R) := by
    simpa only [Int.cast_natCast] using (Int.cast_dvd_cast (α := R) _ _ hb)
  have ha := scalar_part hn hx rfl (dvd_mul_of_dvd_left hbR B)
  refine ⟨multiplicity (p : ℤ) b, multiplicity_pos_of_dvd hb,
    hx.unit, a, d, 0, ha, hd, ?_⟩
  rw [IsUnit.unit_spec]
  have hb' : (b : R) = (p : R)^multiplicity (p : ℤ) b * (d : R) := by
    exact_mod_cast congrArg (Int.castRingHom R) he
  rw [hb']
  ring

end Rad


namespace Rad

/-- Pair a nonconstant coefficient row with an integer functional. -/
private def dirSum : ℕ → List ℤ → List ℤ → ℤ
  | m+1, x::xs, y::ys => x*y + dirSum m xs ys
  | _, _, _ => 0

private def dirTest (p : ℕ) (u d : List ℤ) (v : ℤ) : Bool :=
  (dirSum (p-1) u.tail d - v) % (p : ℤ) == 0

/-- The dual vectors are indexed from degree one. The rows include degree zero. -/
abbrev dirValid (p : ℕ) {n : ℕ} (L D : Fin n → List ℤ) : Prop :=
  ((List.finRange n).all fun i => (List.finRange n).all fun j =>
    dirTest p (L i) (D j) (if i = j then 1 else 0)) = true

/-- A single functional annihilates all fixed rows and pairs to one with the new row. -/
abbrev dirExtra (p : ℕ) {n : ℕ} (L : Fin n → List ℤ) (W d : List ℤ) : Prop :=
  (dirTest p W d 1 && (List.finRange n).all fun i => dirTest p (L i) d 0) = true

private theorem dirSum_eq (m : ℕ) (u d : List ℤ) :
    dirSum m u d = ∑ j ∈ Finset.range m, u.getD j 0 * d.getD j 0 := by
  induction m generalizing u d with
  | zero => simp [dirSum]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    cases u <;> cases d <;> simp [dirSum, ih, add_comm]

private theorem dirTest_iff {p : ℕ} {u d : List ℤ} {v : ℤ} :
    dirTest p u d v = true ↔ (p : ℤ) ∣
      (∑ j ∈ Finset.range (p-1), u.getD (j+1) 0 * d.getD j 0) - v := by
  have ht (j) : u.tail.getD j 0 = u.getD (j+1) 0 := by cases u <;> simp
  simp only [dirTest, dirSum_eq, ht, beq_iff_eq, Int.dvd_iff_emod_eq_zero]

private theorem dir_coord {p n : ℕ} (L : Fin n → List ℤ) (d : List ℤ) (i : Fin n)
    (h : ∀ k, dirTest p (L k) d (if k = i then 1 else 0) = true)
    (e : Fin n → ℤ)
    (he : ∀ j : ℕ, 0 < j → j < p → (p : ℤ) ∣ ∑ k, e k * (L k).getD j 0) :
    (p : ℤ) ∣ e i := by
  have hd : (p : ℤ) ∣ ∑ k, e k *
      (∑ j ∈ Finset.range (p-1), (L k).getD (j+1) 0 * d.getD j 0) := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.dvd_sum fun j hj => ?_
    rw [← Finset.sum_mul]
    exact dvd_mul_of_dvd_left (he _ (Nat.succ_pos j)
      (by have := Finset.mem_range.mp hj; omega)) _
  have hx : (p : ℤ) ∣ ∑ k, e k *
      ((∑ j ∈ Finset.range (p-1), (L k).getD (j+1) 0 * d.getD j 0) -
        if k = i then 1 else 0) :=
    Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (dirTest_iff.mp (h k)) _
  simp only [mul_sub, Finset.sum_sub_distrib] at hx
  simpa using dvd_sub hd hx

theorem dir_check {p n : ℕ} (L D : Fin n → List ℤ) (h : dirValid p L D)
    (e : Fin n → ℤ)
    (he : ∀ j : ℕ, 0 < j → j < p → (p : ℤ) ∣ ∑ i, e i * (L i).getD j 0) :
    ∀ i, (p : ℤ) ∣ e i := by
  intro i
  exact dir_coord L (D i) i (fun k => List.all_eq_true.mp
    (List.all_eq_true.mp h k (List.mem_finRange k)) i (List.mem_finRange i)) e he

theorem dir_check_extend {p n : ℕ} (L D : Fin n → List ℤ) (h : dirValid p L D)
    (W d : List ℤ) (hw : dirExtra p L W d) (e : Fin (n+1) → ℤ)
    (he : ∀ j : ℕ, 0 < j → j < p → (p : ℤ) ∣ ∑ i, e i *
      (Fin.cons (α := fun _ => List ℤ) W L i).getD j 0) :
    ∀ i, (p : ℤ) ∣ e i := by
  obtain ⟨hw, hl⟩ := Bool.and_eq_true_iff.mp hw
  have h0 : (p : ℤ) ∣ e 0 := by
    refine dir_coord _ d 0 ?_ e he
    intro k
    cases k using Fin.cases with
    | zero => simpa only [Fin.cons_zero, if_pos rfl]
    | succ k =>
      rw [Fin.cons_succ, if_neg (Fin.succ_ne_zero k)]
      exact List.all_eq_true.mp hl k (List.mem_finRange k)
  intro i
  cases i using Fin.cases with
  | zero => exact h0
  | succ i =>
    refine dir_check L D h (fun k => e k.succ) ?_ i
    intro j hj hp
    have hs := he j hj hp
    rw [Fin.sum_univ_succ] at hs
    simp only [Fin.cons_zero, Fin.cons_succ] at hs
    exact (dvd_add_right (dvd_mul_of_dvd_left h0 _)).mp hs

end Rad


namespace Rad
namespace Normal
open Cp
variable {p n : ℕ}

def Ext (p : ℕ) {n : ℕ} (L : Fin n → List ℤ) (W : List ℤ) : Prop :=
  W.length ≤ p ∧ ∃ d : List ℤ, dirExtra p L W d

structure Data (p : ℕ) {n : ℕ} (L : Fin n → List ℤ) : Prop where
  hp : p.Prime
  h2 : 2 < p
  pn : p = 2*n+1
  length : ∀ i, (L i).length ≤ p
  dual : ∃ D : Fin n → List ℤ, dirValid p L D
  units : ∀ i, ∃ (v : Order p) (a : ℤ), IsUnit v ∧
             Scalar p (v^p) a (leval (rootU p) (L i))

theorem exclude {L : Fin n → List ℤ} (h : Data p L) {W : List ℤ} (he : Ext p L W)
    (k : ℕ) (hk : 0 < k) (hw : Witness p k (leval (rootU p) W)) : False := by
  obtain ⟨hl,d,hd⟩ := he
  obtain ⟨du,hdu⟩ := h.dual
  obtain ⟨hm,hdeg,_⟩ := field_data_all p h.hp h.h2
  let T := Fin.cons (α := fun _ => List ℤ) W L
  have ht : ∀ i, (T i).length ≤ p := by
    intro i
    cases i using Fin.cases with
    | zero => exact hl
    | succ i => simpa [T] using h.length i
  apply lead_false h.hp h.h2 h.pn k hk (fun i => leval (rootU p) (T i))
    (coord_indep hm hdeg T ht (dir_check_extend L du hdu W d hd))
  intro i
  cases i using Fin.cases with
  | zero => exact hw
  | succ i =>
    obtain ⟨v,a,hv,hb⟩ := h.units i
    have H := for_unit h.hp h.h2 hk (lead_nonunit hm hdeg h.hp) hv hb
    simpa [T,Witness] using H

def theta (p : ℕ) := List.replicate (p-4) (0:ℤ) ++ [1]
def ones (p : ℕ) := List.replicate p (1:ℤ)
def shift (p j : ℕ) := InvCheck.lin (-1) (theta p) [↑j]

def Slope (p : ℕ) {n : ℕ} (L : Fin n → List ℤ) (j : ℕ) :=
  ∃ (c : ℤ) (W : List ℤ), Ext p L W ∧
    Scalar p (leval (rootU p) (shift p j) ^ p) c (leval (rootU p) W)

theorem slope_exists (hp : p.Prime) (a b : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    ∃ j : Fin p, (p : ℤ) ∣ a - b*(j.val : ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  have h : (b : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  let t : ZMod p := a / b
  refine ⟨⟨t.val,t.val_lt⟩, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact sub_eq_zero.mpr (mul_div_cancel₀ _ h).symm

end Normal
end Rad

namespace Rad.Pack

def wt : List ℤ → ℤ
  | [] => 0
  | a::v => |a| + 16 * wt v

def center (B s : ℤ) := (s+B/2)%B-B/2

def unpack (B : ℤ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n+1, s => center B s :: unpack B n ((s+B/2)/B)

namespace ReduceAux
open InvCheck

theorem lin_len (a : ℤ) (u v : List ℤ) :
    (lin a u v).length = max u.length v.length := by
  induction u generalizing v with
  | nil => simp [lin]
  | cons b u ih => cases v <;> simp [lin, ih, Nat.succ_max_succ]

theorem lin_wt (a : ℤ) (u v : List ℤ) :
    wt (lin a u v) ≤ |a| * wt u + wt v := by
  induction u generalizing v with
  | nil => simp [lin, wt]
  | cons b u ih =>
    cases v with
    | nil =>
      simp only [lin, wt, abs_mul]
      have h := ih []
      rw [wt] at h
      linarith
    | cons c v =>
      simp only [lin, wt]
      have h := abs_add_le (a*b) c
      rw [abs_mul] at h
      linarith [ih v]

theorem prod_wt (u v : List ℤ) : wt (prod v u) ≤ wt u * wt v := by
  induction u with
  | nil => simp [prod, wt]
  | cons a u ih =>
    rw [prod, wt]
    refine (lin_wt _ _ _).trans ?_
    rw [wt, abs_zero]
    linarith

theorem wt_nn (u : List ℤ) : 0 ≤ wt u := by
  induction u with
  | nil => exact le_rfl
  | cons b u ih => rw [wt]; positivity

theorem raw_pow (v : List ℤ) (n : ℕ) :
    ∃ u : List ℤ, wt u ≤ (wt v)^n ∧
      ∀ {R : Type} [CommRing R] (x : R), leval x u = (leval x v)^n := by
  induction n with
  | zero =>
    refine ⟨[1], by simp [wt], ?_⟩
    intro R _ x
    simp [leval]
  | succ n ih =>
    obtain ⟨u, hw, he⟩ := ih
    refine ⟨prod v u, ?_, ?_⟩
    · rw [pow_succ]
      exact (prod_wt u v).trans (mul_le_mul_of_nonneg_right hw (wt_nn v))
    · intro R _ x
      rw [prod_eq, he, pow_succ]

theorem wt_append (u : List ℤ) (a : ℤ) :
    wt (u ++ [a]) = wt u + 16^u.length * |a| := by
  induction u with
  | nil => simp [wt]
  | cons b u ih =>
    rw [List.cons_append, wt, ih, wt, List.length_cons, pow_succ]
    ring

theorem leval_append {R : Type} [CommRing R] (x : R) (u : List ℤ) (a : ℤ) :
    leval x (u ++ [a]) = leval x u + x^u.length * (a : R) := by
  induction u with
  | nil => simp [leval]
  | cons b u ih =>
    rw [List.cons_append, leval, ih, leval, List.length_cons, pow_succ]
    ring

/-- In a single Horner step at most the coefficient of degree p needs reduction. -/
theorem shorten {p : ℕ} (q : List ℤ) (hl : q.length ≤ p) (hw : wt q ≤ (16 : ℤ)^p)
    (u : List ℤ) (hu : u.length ≤ p+1) :
    ∃ w : List ℤ, w.length ≤ p ∧ wt w ≤ wt u ∧
      ∀ {R : Type} [CommRing R] (x : R), x^p - leval x q ∣ leval x w - leval x u := by
  by_cases h : u.length ≤ p
  · exact ⟨u, h, le_rfl, by intro R _ x; simp⟩
  have hex : ∃ t a, u = t ++ [a] := by
    induction u using List.reverseRecOn with
    | nil => simp at h
    | append_singleton t a _ => exact ⟨t, a, rfl⟩
  obtain ⟨t,a,rfl⟩ := hex
  have ht : t.length = p := by simp at h hu; omega
  refine ⟨lin a q t, ?_, ?_, ?_⟩
  · rw [lin_len]
    exact max_le hl ht.le
  · rw [wt_append, ht]
    refine (lin_wt _ _ _).trans ?_
    linarith [mul_le_mul_of_nonneg_left hw (abs_nonneg a)]
  · intro R _ x
    rw [lin_eq, leval_append, ht]
    exact ⟨-(a : R), by ring⟩

theorem reduce {p : ℕ} (hp : 0 < p) (q : List ℤ) (hl : q.length ≤ p) (hw : wt q ≤ (16 : ℤ)^p)
    (u : List ℤ) :
    ∃ w : List ℤ, w.length ≤ p ∧ wt w ≤ wt u ∧
      ∀ {R : Type} [CommRing R] (x : R), x^p - leval x q ∣ leval x w - leval x u := by
  induction u with
  | nil => exact ⟨[], hp.le, le_rfl, by intro R _ x; simp⟩
  | cons a u ih =>
    obtain ⟨t, ht, hw', he⟩ := ih
    obtain ⟨w, hwlen, hwt, hdiv⟩ := shorten q hl hw (a::t) (Nat.succ_le_succ ht)
    refine ⟨w, hwlen, hwt.trans ?_, ?_⟩
    · rw [wt, wt]; linarith
    · intro R _ x
      have hh := dvd_add (hdiv x) (dvd_mul_of_dvd_right (he x) x)
      convert hh using 1
      rw [leval, leval]
      ring

end ReduceAux

theorem pack_red {R : Type} [CommRing R] {p : ℕ} (hp : 0 < p) (x : R) (q : List ℤ)
    (hq : leval x q = x^p) (hl : q.length ≤ p) (hw : wt q ≤ (16 : ℤ)^p)
    (B : ℤ) (v : List ℤ) (n : ℕ) :
    ∃ w : List ℤ, w.length ≤ p ∧ wt w ≤ (wt v)^n ∧ leval x w = (leval x v)^n ∧
      (B^p - leval B q) ∣ (leval B w - (leval B v)^n) := by
  obtain ⟨u,hu,he⟩ := ReduceAux.raw_pow v n
  obtain ⟨w,hlen,hwt,hd⟩ := ReduceAux.reduce hp q hl hw u
  refine ⟨w,hlen,hwt.trans hu, ?_, ?_⟩
  · simpa only [hq, sub_self, zero_dvd_iff, sub_eq_zero, he] using hd x
  · simpa only [he] using hd B

private theorem dec_wt_nonneg (w : List ℤ) : 0 ≤ wt w := by
  induction w with
  | nil => simp [wt]
  | cons a w ih => rw [wt]; positivity

private theorem dec_size {p : ℕ} {B : ℤ} (hb : 4 ≤ B)
    (w : List ℤ) (hl : w.length ≤ p) :
    B * |leval B w| ≤ wt w * B^p := by
  have hb₀ : 0 ≤ B := by omega
  induction p generalizing w with
  | zero =>
    have hw : w = [] := by simpa using hl
    simp [hw, wt, leval]
  | succ p ih =>
    cases w with
    | nil => simp [wt, leval]
    | cons a w =>
      have hw : w.length ≤ p := Nat.le_of_succ_le_succ hl
      have hp : 1 ≤ B^p := one_le_pow₀ (by omega)
      have ha := mul_le_mul_of_nonneg_left hp (abs_nonneg a)
      have hv : 0 ≤ wt w * B^p := mul_nonneg (dec_wt_nonneg w) (by omega)
      rw [leval, Int.cast_id, wt, pow_succ, ← mul_assoc, mul_comm _ B]
      apply mul_le_mul_of_nonneg_left _ hb₀
      apply (abs_add_le a (B * leval B w)).trans
      rw [abs_mul, abs_of_nonneg hb₀]
      linarith [ih w hw]

private theorem dec_center {M y s : ℤ} (hy : 2 * |y| < M) (h : M ∣ y - s) :
    center M s = y := by
  have hp := le_abs_self y
  have hn := neg_le_abs y
  have h₀ : 0 ≤ y + M/2 := by omega
  have h₁ : y + M/2 < M := by omega
  rw [center, ((Int.modEq_iff_dvd.mpr h).add_right (M/2)).eq, Int.emod_eq_of_lt h₀ h₁]
  omega

private theorem dec_unpack {R : Type} [CommRing R] {p : ℕ} (x : R) (w : List ℤ)
    (hl : w.length ≤ p) {B : ℤ} (hb : 4 ≤ B) (hw : 4 * wt w < B) :
    leval x (unpack B p (leval B w)) = leval x w := by
  induction p generalizing w with
  | zero =>
    have h : w = [] := by simpa using hl
    simp [h, unpack]
  | succ p ih =>
    cases w with
    | nil =>
      have hz : center B 0 = 0 := dec_center (by simp; omega) (by simp)
      have hd : (0 + B/2)/B = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      have ht : leval x (unpack B p 0) = 0 := ih [] (Nat.zero_le p) hw
      rw [leval, unpack, leval, hz, hd, leval, ht]
      simp
    | cons a w =>
      have hl' : w.length ≤ p := Nat.le_of_succ_le_succ hl
      rw [wt] at hw
      have hw₀ := dec_wt_nonneg w
      have ha₀ := abs_nonneg a
      have ha : 4 * |a| < B := by omega
      have hc : center B (a + B * leval B w) = a :=
        dec_center (by omega) ⟨-leval B w, by ring⟩
      have hd : (a + B * leval B w + B/2)/B = leval B w := by
        have h₁ := le_abs_self a
        have h₂ := neg_le_abs a
        rw [add_right_comm, Int.add_mul_ediv_left _ _ (by omega),
          Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      rw [leval, Int.cast_id, unpack, leval, hc, hd, ih w hl' (by omega), leval]

/-- Recover a short coefficient list from its centered residue, allowing
extra high zero coefficients in the decoded list. -/
theorem pack_dec {R : Type} [CommRing R] {p : ℕ} (x : R) (w : List ℤ)
    (hl : w.length ≤ p) {B M s : ℤ} (hb : 4 ≤ B) (hw : 4 * wt w < B)
    (hm : B^p ≤ 2*M) (hs : M ∣ (leval B w - s)) :
    leval x (unpack B p (center M s)) = leval x w := by
  have hb₀ : 0 < B := by omega
  have he : 4 * |leval B w| < B^p := by
    apply (mul_lt_mul_iff_right₀ hb₀).mp
    have hu := mul_lt_mul_of_pos_right hw (pow_pos hb₀ p)
    linarith [dec_size hb w hl]
  rw [dec_center (by omega) hs]
  exact dec_unpack x w hl hb hw

open Cp
def squarePow (s M : ℤ) : List Bool → ℤ
  | [] => s % M
  | b::d =>
    let t := squarePow s M d
    let u := t*t%M
    if b then u*s%M else u

def modulusAt (p : ℕ) (B : ℤ) := B^p - leval B (qList p)

def result (p : ℕ) (B : ℤ) (d : List Bool) (v : List ℤ) :=
  let M := modulusAt p B
  unpack B p (center M (squarePow (leval B v) M d))

def pass (p : ℕ) (B : ℤ) (d : List Bool) (v : List ℤ) (a : ℤ) (L : List ℤ) :=
  decide (4 * wt v ^ p < B) &&
    divList (p^2) (InvCheck.lin (-1) (InvCheck.lin p L [a]) (result p B d v))

abbrev ready (p : ℕ) (B : ℤ) :=
  (qList p).length ≤ p ∧ wt (qList p) ≤ (16 : ℤ)^p ∧ 4 ≤ B ∧ B^p ≤ 2 * modulusAt p B

theorem squarePow_mod (s M : ℤ) (d : List Bool) :
    squarePow s M d ≡ s^steps d [ZMOD M] := by
  have hm (t : ℤ) : t%M ≡ t [ZMOD M] := Int.emod_emod _ _
  induction d with
  | nil => simpa [steps,squarePow] using hm s
  | cons b d ih =>
    have h := (hm _).trans (ih.mul ih)
    cases b
    · simpa only [squarePow,steps, Bool.false_eq_true, if_false,pow_mul,sq] using h
    · simpa only [squarePow,steps,if_true,pow_succ,pow_mul,sq,pow_zero,one_mul] using
        (hm _).trans (h.mul_right s)


theorem packed_vec {p : ℕ} (hp : 0 < p)
    {d : List Bool} (hd : steps d = p) {B : ℤ} (hB : ready p B)
    {v : List ℤ} {a : ℤ} {L : List ℤ} (ht : pass p B d v a L = true) :
    Scalar p (leval (rootU p) v ^ p) a (leval (rootU p) L) := by
  obtain ⟨hl,hw,hb,hm⟩ := hB
  simp only [pass, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨w,hlen,hwt,he,hdiv⟩ := pack_red hp (rootU p) (qList p) q_eq hl hw B v p
  have hs : squarePow (leval B v) (modulusAt p B) d ≡ leval B w [ZMOD modulusAt p B] := by
    apply (squarePow_mod _ _ _).trans
    rw [hd]
    exact Int.modEq_iff_dvd.mpr hdiv
  have hx : leval (rootU p) (result p B d v) = leval (rootU p) w :=
    pack_dec _ w hlen hb (by linarith [ht.1]) hm (Int.modEq_iff_dvd.mp hs)
  have he' := div_eq (rootU p) _ _ ht.2
  simp only [InvCheck.lin_eq, leval, hx, he, Int.cast_neg,Int.cast_one,Int.cast_natCast,
    Int.cast_pow, mul_zero,add_zero] at he'
  obtain ⟨t,ht⟩ := he'
  exact ⟨t, by linear_combination ht⟩

open InvCheck


abbrev invTest (p : ℕ) (B : ℤ) (u v : List ℤ) :=
  4 * (wt u * wt v) < B ∧ modulusAt p B ∣ leval B u * leval B v - 1

theorem packed_unit {p : ℕ} (hp : 0 < p)
    {B : ℤ} (hB : ready p B) (hb' : 4 < B) (u v : List ℤ)
    (ht : invTest p B u v) : IsUnit (leval (rootU p) u) := by
  obtain ⟨hl,hw,hb,hm⟩ := hB
  obtain ⟨w,hlen,hwt,hd⟩ := ReduceAux.reduce hp (qList p) hl hw (prod v u)
  have he : leval (rootU p) w = leval (rootU p) u * leval (rootU p) v := by
    simpa only [q_eq, sub_self, zero_dvd_iff, sub_eq_zero, prod_eq] using hd (rootU p)
  have hd' : modulusAt p B ∣ leval B w - 1 := by
    have d := hd B
    rw [prod_eq] at d
    have d' : modulusAt p B ∣ leval B w - leval B u * leval B v := d
    simpa only [sub_add_sub_cancel] using dvd_add d' ht.2
  have hx := pack_dec (rootU p) w hlen hb
    (by linarith [ht.1,hwt.trans (ReduceAux.prod_wt u v)]) hm hd'
  have hy := pack_dec (rootU p) [1] (show [1].length ≤ p from hp)
    hb (by simpa [wt] using hb') hm (s := 1) (by simp [leval])
  have hv := (he.symm.trans hx.symm).trans hy
  simp [leval] at hv
  exact ⟨⟨_,_,hv,(mul_comm _ _).trans hv⟩, rfl⟩

end Rad.Pack

namespace Rad.Normal

private theorem theta_power (p : ℕ) :
    leval (rootU p) (theta p) = (rootU p)^(p-4) := by
  unfold theta
  generalize p-4 = d
  induction d with
  | zero => simp [leval]
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append, leval, Int.cast_zero, zero_add, ih, pow_succ']

/-- The gap equation makes the linear factor of the difference of powers a unit. -/
private theorem gap_unit {p A C : ℕ}
    (eq : |(A:ℤ)^p - 2^(p-4)*(C:ℤ)^p| = 1) :
    IsUnit ((A : Order p) - C*leval (rootU p) (theta p)) := by
  have hd := sub_dvd_pow_sub_pow (A : Order p) (C*leval (rootU p) (theta p)) p
  have hv : (leval (rootU p) (theta p))^p = 2^(p-4) := by
    rw [theta_power, ← pow_mul, mul_comm, pow_mul, P_root]
  rw [mul_pow, hv, mul_comm ((C : Order p)^p)] at hd
  apply isUnit_of_dvd_one
  rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp eq with h | h
  · have hh := congrArg (Int.castRingHom (Order p)) h
    rw [map_sub, map_pow, map_natCast, map_mul, map_pow, map_ofNat, map_pow,
        map_natCast, map_one] at hh
    rwa [hh] at hd
  · have hh := congrArg (Int.castRingHom (Order p)) h
    rw [map_sub, map_pow, map_natCast, map_mul, map_pow, map_ofNat, map_pow,
        map_natCast, map_neg, map_one] at hh
    rwa [hh, dvd_neg] at hd

/-- Slope zero is impossible by lifting the residue of C to the prime square. -/
private theorem no_zero {p A C : ℕ} (hp : p.Prime)
    (hzero : ∀ j : Fin p, let v := 2^(p-4)*(j.val:ℤ)^p;
                          (v-1)%((p:ℤ)^2) ≠ 0 ∧ (v+1)%((p:ℤ)^2) ≠ 0)
    (eq : |(A:ℤ)^p - 2^(p-4)*(C:ℤ)^p| = 1) (ha : (p : ℤ) ∣ A) : False := by
  let j : Fin p := ⟨C%p, Nat.mod_lt C hp.pos⟩
  have hC : (p : ℤ) ∣ (C : ℤ) - j.val := by
    apply Int.modEq_iff_dvd.mp
    simpa [j, Int.natCast_emod] using Int.mod_modEq (C : ℤ) p
  have hA := (pow_dvd_pow (p:ℤ) hp.two_le).trans (pow_dvd_pow_of_dvd ha p)
  have hd := dvd_sub hA (dvd_mul_of_dvd_right (power_lift hp hC) ((2 : ℤ)^(p-4)))
  rw [mul_sub, ← sub_add] at hd
  obtain ⟨hm,hp'⟩ := hzero j
  rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp eq with h | h
  · rw [h, add_comm] at hd
    exact hp' (Int.emod_eq_zero_of_dvd hd)
  · rw [h, add_comm, ← sub_eq_add_neg] at hd
    exact hm (Int.emod_eq_zero_of_dvd hd)

/-- At the exceptional slope divide the linear factor by 1 - rootU 5.
The quotient has the all-ones direction when A and C differ. -/
private theorem exc_unit {A C : ℕ}
    (hu : IsUnit ((A : Order 5) - C*leval (rootU 5) (theta 5))) :
    IsUnit (((C:ℤ) : Order 5) + (((C:ℤ) - A : ℤ) : Order 5)*leval (rootU 5) (ones 5)) := by
  have hh : (1 - rootU 5)*leval (rootU 5) (ones 5) = -1 := by
    change (1 - rootU 5)*leval (rootU 5) [1,1,1,1,1] = -1
    simp only [leval, Int.cast_one]
    linear_combination -(P_root 5)
  apply isUnit_of_mul_isUnit_right (x := 1 - rootU 5)
  rw [mul_add, mul_left_comm (1 - rootU 5) _ (leval _ _), hh]
  rw [theta_power, show 5-4 = (1:ℕ) by decide, pow_one] at hu
  push_cast
  convert hu using 1
  ring

theorem no_gap {p n : ℕ} {L : Fin n → List ℤ} (h : Data p L) (hp : 5 ≤ p)
    (hzero : ∀ j : Fin p, let v := 2^(p-4)*(j.val:ℤ)^p;
                          (v-1)%((p:ℤ)^2) ≠ 0 ∧ (v+1)%((p:ℤ)^2) ≠ 0)
    (ht : Ext p L (theta p)) (he : p = 5 → Ext p L (ones p))
    (hs : ∀ i : Fin p, i.val ≠ 0 → ¬(p = 5 ∧ i.val = 1) → Slope p L i.val)
    (A C : ℕ) (ha : 0 < A) (hc : 0 < C)
    (eq : |(A:ℤ)^p - 2^(p-4)*(C:ℤ)^p| = 1) : p-4 = 1 ∧ A = 1 ∧ C = 1 := by
  obtain ⟨hm,hdeg,_⟩ := field_data_all p h.hp (by omega)
  have hn := lead_nonunit hm hdeg h.hp
  have hu := gap_unit eq
  by_cases hpc : (p : ℤ) ∣ C
  · have hx : IsUnit (((A:ℤ) : Order p) + ((-(C:ℤ) : ℤ) : Order p)*leval (rootU p) (theta p)) := by
      simpa only [Int.cast_natCast, Int.cast_neg, neg_mul, sub_eq_add_neg] using hu
    obtain ⟨k,hk,hv⟩ := for_deep (R := Order p) (a := (A:ℤ)) (b := -(C:ℤ))
      (B := leval (rootU p) (theta p)) h.hp hn hx (dvd_neg.mpr hpc) (neg_ne_zero.mpr (by exact_mod_cast hc.ne'))
    exact (exclude h ht k hk hv).elim
  obtain ⟨j,hj⟩ := slope_exists h.hp A C hpc
  have hj0 : j.val ≠ 0 := by
    intro hz
    exact no_zero h.hp hzero eq (by simpa [hz] using hj)
  by_cases hexc : p = 5 ∧ j.val = 1
  · obtain ⟨rfl,hj1⟩ := hexc
    rw [hj1, Int.natCast_one, mul_one] at hj
    by_cases hac : (C : ℤ) = A
    · have hca : C = A := by exact_mod_cast hac
      subst C
      rw [show (A:ℤ)^5 - 2^(5-4)*(A:ℤ)^5 = -((A:ℤ)^5) by ring, abs_neg,
        abs_of_pos (by positivity)] at eq
      have hh : A^5 = 1 := by exact_mod_cast eq
      have hA := Nat.pow_eq_one.mp hh
      omega
    · have hd : ((5:ℕ) : ℤ) ∣ (C:ℤ) - A := by rw [← neg_sub, dvd_neg]; exact hj
      obtain ⟨k,hk,hv⟩ := for_deep (R := Order 5) (a := (C:ℤ)) (b := (C:ℤ) - A)
        (B := leval (rootU 5) (ones 5)) h.hp hn (exc_unit hu) hd (sub_ne_zero.mpr hac)
      exact (exclude h (he rfl) k hk hv).elim
  obtain ⟨c,W,hW,hw⟩ := hs j hj0 hexc
  exfalso
  apply exclude h hW 1 (by decide)
  apply for_slope (R := Order p) (b := (C:ℤ)) (y := leval (rootU p) (shift p j.val)) h.hp hn hu hpc _ hw
  simp only [shift, InvCheck.lin_eq, leval, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    mul_zero, add_zero]
  have hh := Int.cast_dvd_cast (α := Order p) _ _ hj
  push_cast at hh
  convert hh using 1
  ring

end Rad.Normal

namespace Rad.Prime5
open Rad.Normal Rad.Pack Rad.Cp

private def LList : List (List ℤ) := [
  [0,3,2,4,3],
  [0,1,3,2,4]]
private def dualList : List (List ℤ) := [
  [4,2],
  [4,4]]
private def unitList : List (ℤ × List ℤ × List ℤ) := [
  (1,[-1,0,1,1],[-1,0,1,-1,1]),
  (1,[-1,1],[1,1,1,1,1])]
private def slopeList : List (ℤ × List ℤ × List ℤ) := [
  (5,[0,4,1,2,2],[4,1,0,2]),
  (16,[0,4,4,2,3],[3,2,3]),
  (22,[0,4,3,3,4],[4,1,4])]

private def L (i : Fin 2) := LList.getD i.val []
private def dualRow (i : Fin 2) := dualList.getD i.val []
private def U (i : Fin 2) := unitList.getD i.val (0,[],[])
private def S (i : Fin 5) := slopeList.getD (i.val-2) (0,[],[])

private theorem hp : 0 < 5 := by decide
private theorem hd : steps [true,false] = 5 := by decide
private theorem hr : ready 5 (2^63) := by decide +kernel

private theorem units : ∀ i : Fin 2, (L i).length ≤ 5 ∧
    invTest 5 (2^63) (U i).2.1 (U i).2.2 ∧
    pass 5 (2^63) [true,false] (U i).2.1 (U i).1 (L i) = true := by
  decide +kernel

private theorem slopes : ∀ i : Fin 5, i.val ≠ 0 → ¬(5=5 ∧ i.val=1) →
    (S i).2.1.length ≤ 5 ∧ dirExtra 5 L (S i).2.1 (S i).2.2 ∧
    pass 5 (2^63) [true,false] (shift 5 i.val) (S i).1 (S i).2.1 = true := by
  decide +kernel

theorem certificate : ∃ L : Fin 2 → List ℤ, Data 5 L ∧ Ext 5 L (theta 5) ∧
    (5=5 → Ext 5 L (ones 5)) ∧ (∀ i : Fin 5, i.val ≠ 0 →
       ¬(5=5 ∧ i.val=1) → Slope 5 L i.val) := by
  refine ⟨L, ⟨by decide, by decide, by decide, fun i => (units i).1,
    ⟨dualRow,by decide +kernel⟩, ?_⟩, ⟨by decide, [1,4,1], by decide +kernel⟩,
    fun _ => ⟨by decide,[1,4,1],by decide +kernel⟩, ?_⟩
  · intro i
    exact ⟨_,(U i).1,
      packed_unit hp hr (by decide +kernel) _ _ (units i).2.1,
      packed_vec hp hd hr (units i).2.2⟩
  · intro i h0 h1
    have h := slopes i h0 h1
    exact ⟨(S i).1, (S i).2.1, ⟨h.1,(S i).2.2,h.2.1⟩, packed_vec hp hd hr h.2.2⟩

end Rad.Prime5

namespace Rad.Prime7
open Rad.Normal Rad.Pack Rad.Cp

private def LList : List (List ℤ) := [
  [0,6,0,5,6,2,3],
  [0,1,4,5,2,3,6],
  [0,2,6,5,6,0,3]]
private def dualList : List (List ℤ) := [
  [3,3,0,3],
  [2,6,0,5],
  [1,2,0,6]]
private def unitList : List (ℤ × List ℤ × List ℤ) := [
  (1,[1,1,0,0,-1],[-1,1,1,-1,0,1,0]),
  (1,[-1,1],[1,1,1,1,1,1,1]),
  (1,[1,1,0,1,0,1],[1,1,1,0,-1,-1,0])]
private def slopeList : List (ℤ × List ℤ × List ℤ) := [
  (42,[0,2,4,6,4,3,3],[2,6,6]),
  (22,[0,1,1,6,1,3,5],[1,3,3]),
  (23,[0,4,2,6,5,4,1],[5,3,0,0,6]),
  (10,[0,4,2,6,2,3,6],[6,5,0,0,3]),
  (11,[0,1,1,6,6,4,2],[1,3,3]),
  (40,[0,2,4,6,3,4,4],[2,6,6])]

private def L (i : Fin 3) := LList.getD i.val []
private def dualRow (i : Fin 3) := dualList.getD i.val []
private def U (i : Fin 3) := unitList.getD i.val (0,[],[])
private def S (i : Fin 7) := slopeList.getD (i.val-1) (0,[],[])

private theorem hp : 0 < 7 := by decide
private theorem hd : steps [true,true] = 7 := by decide
private theorem hr : ready 7 (2^143) := by decide +kernel

private theorem units : ∀ i : Fin 3, (L i).length ≤ 7 ∧
    invTest 7 (2^143) (U i).2.1 (U i).2.2 ∧
    pass 7 (2^143) [true,true] (U i).2.1 (U i).1 (L i) = true := by
  decide +kernel

private theorem slopes : ∀ i : Fin 7, i.val ≠ 0 → ¬(7=5 ∧ i.val=1) →
    (S i).2.1.length ≤ 7 ∧ dirExtra 7 L (S i).2.1 (S i).2.2 ∧
    pass 7 (2^143) [true,true] (shift 7 i.val) (S i).1 (S i).2.1 = true := by
  decide +kernel

theorem certificate : ∃ L : Fin 3 → List ℤ, Data 7 L ∧ Ext 7 L (theta 7) ∧
    (7=5 → Ext 7 L (ones 7)) ∧ (∀ i : Fin 7, i.val ≠ 0 →
       ¬(7=5 ∧ i.val=1) → Slope 7 L i.val) := by
  refine ⟨L, ⟨by decide, by decide, by decide, fun i => (units i).1,
    ⟨dualRow,by decide +kernel⟩, ?_⟩, ⟨by decide, [5,1,1], by decide +kernel⟩,
    fun h => by contradiction, ?_⟩
  · intro i
    exact ⟨_,(U i).1,
      packed_unit hp hr (by decide +kernel) _ _ (units i).2.1,
      packed_vec hp hd hr (units i).2.2⟩
  · intro i h0 h1
    have h := slopes i h0 h1
    exact ⟨(S i).1, (S i).2.1, ⟨h.1,(S i).2.2,h.2.1⟩, packed_vec hp hd hr h.2.2⟩

end Rad.Prime7

namespace Rad.Prime11
open Rad.Normal Rad.Pack Rad.Cp

private def LList : List (List ℤ) := [
  [0,1,0,7,0,9,10,7,9,8,6],
  [0,10,5,7,8,2,9,3,4,6,1],
  [0,5,1,2,1,8,6,7,3,8,7],
  [0,10,3,2,0,3,10,5,7,4,3],
  [0,9,6,8,6,9,2,4,4,1,6]]
private def dualList : List (List ℤ) := [
  [10,9,9,9,3],
  [4,8,1,3],
  [4,7,3,0,7],
  [4,1,1,10],
  [5,1,0,9,8]]
private def unitList : List (ℤ × List ℤ × List ℤ) := [
  (120,[-1,-1,0,0,0,0,-1],[1,-1,-1,1,1,-1,0,1,0,-1,0]),
  (120,[1,-1],[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]),
  (1,[1,1,0,1,0,1,0,1,0,1],[1,-1,-1,0,1,1,0,-1,-1,0,1]),
  (1,[1,0,1,1,-1,0,0,-1],[-1,0,1,-1,2,-2,2,-2,2,-1,1]),
  (1,[-1,-2,-1,-1,0,1,1,1,1],[1,2,-1,-1,1,1,-1,0,1,0,-1])]
private def slopeList : List (ℤ × List ℤ × List ℤ) := [
  (115,[0,7,5,10,9,4,10,10,5,6,3],[8,1,4,10,0,3]),
  (105,[0,1,1,5,7,9,4,10,9,5,9],[8,1,4,10,0,3]),
  (117,[0,2,4,7,5,5,2,10,1,6,4],[6,9,3,2,0,5]),
  (74,[0,8,9,8,3,1,6,10,3,6,5],[3,10,7,1,0,8]),
  (20,[0,6,3,2,1,3,8,10,4,6,1],[6,9,3,2,0,5]),
  (87,[0,5,3,9,10,3,3,10,4,5,1],[8,1,4,10,0,3]),
  (33,[0,3,9,3,8,1,5,10,3,5,5],[1,7,6,4,0,10]),
  (111,[0,9,4,4,6,5,9,10,1,5,4],[10,4,5,7,0,1]),
  (2,[0,10,1,6,4,9,7,10,9,6,9],[8,1,4,10,0,3]),
  (113,[0,4,5,1,2,4,1,10,5,5,3],[7,5,9,6,0,4])]

private def L (i : Fin 5) := LList.getD i.val []
private def dualRow (i : Fin 5) := dualList.getD i.val []
private def U (i : Fin 5) := unitList.getD i.val (0,[],[])
private def S (i : Fin 11) := slopeList.getD (i.val-1) (0,[],[])

private theorem hp : 0 < 11 := by decide
private theorem hd : steps [true,true,false] = 11 := by decide
private theorem hr : ready 11 (2^399) := by decide +kernel

private theorem units : ∀ i : Fin 5, (L i).length ≤ 11 ∧
    invTest 11 (2^399) (U i).2.1 (U i).2.2 ∧
    pass 11 (2^399) [true,true,false] (U i).2.1 (U i).1 (L i) = true := by
  decide +kernel

private theorem slopes : ∀ i : Fin 11, i.val ≠ 0 → ¬(11=5 ∧ i.val=1) →
    (S i).2.1.length ≤ 11 ∧ dirExtra 11 L (S i).2.1 (S i).2.2 ∧
    pass 11 (2^399) [true,true,false] (shift 11 i.val) (S i).1 (S i).2.1 = true := by
  decide +kernel

theorem certificate : ∃ L : Fin 5 → List ℤ, Data 11 L ∧ Ext 11 L (theta 11) ∧
    (11=5 → Ext 11 L (ones 11)) ∧ (∀ i : Fin 11, i.val ≠ 0 →
       ¬(11=5 ∧ i.val=1) → Slope 11 L i.val) := by
  refine ⟨L, ⟨by decide, by decide, by decide, fun i => (units i).1,
    ⟨dualRow,by decide +kernel⟩, ?_⟩, ⟨by decide, [4,9,7,7,8,0,1], by decide +kernel⟩,
    fun h => by contradiction, ?_⟩
  · intro i
    exact ⟨_,(U i).1,
      packed_unit hp hr (by decide +kernel) _ _ (units i).2.1,
      packed_vec hp hd hr (units i).2.2⟩
  · intro i h0 h1
    have h := slopes i h0 h1
    exact ⟨(S i).1, (S i).2.1, ⟨h.1,(S i).2.2,h.2.1⟩, packed_vec hp hd hr h.2.2⟩

end Rad.Prime11

namespace Rad.Prime13
open Rad.Normal Rad.Pack Rad.Cp

private def LList : List (List ℤ) := [
  [0,1,7,9,10,8,11,2,5,3,4,6,12],
  [0,12,0,9,0,5,0,1,9,5,11,3,6],
  [0,9,2,12,8,10,3,5,7,4,11,1,8],
  [0,12,12,8,3,3,11,2,9,6,4,10,1],
  [0,7,10,4,0,11,11,9,11,2,10,3,10],
  [0,4,2,8,10,3,6,1,10,8,11,12,9]]
private def dualList : List (List ℤ) := [
  [6,11,0,11,9,2],
  [0,5,10,0,3,3],
  [12,4,4,6,3,2],
  [6,9,3,9,1,6],
  [11,12,5,4,1,3],
  [6,0,5,5,0,5]]
private def unitList : List (ℤ × List ℤ × List ℤ) := [
  (1,[-1,1],[1,1,1,1,1,1,1,1,1,1,1,1,1]),
  (168,[-1,-1,0,0,0,0,0,-1],[-1,1,1,-1,-1,1,1,0,-1,0,1,0,-1]),
  (168,[-1,-1,0,-1,0,-1,0,-1,0,-1,0,-1],[-1,-1,-1,0,1,1,0,-1,-1,0,1,1,0]),
  (168,[1,0,-1,-1,1,1,-1,-1,0,1,0,-1],[-1,0,1,1,2,1,1,0,0,-1,-1,-1,-1]),
  (168,[-1,-1,1,0,-2,1,0,-1,0,1,-1,0,1],[1,-1,2,-1,-1,1,-1,1,0,-1,1,-1,0]),
  (168,[-1,1,-2,2,-2,2,-2,2,-1,1,-1],[3,-3,1,1,-3,3,-1,-1,2,-2,1,0,-1])]
private def slopeList : List (ℤ × List ℤ × List ℤ) := [
  (165,[0,3,6,3,9,12,1,9,12,12,12,7,4],[1,8,3,1,3,5,11]),
  (75,[0,4,1,9,5,6,9,2,9,12,8,6,6],[12,5,10,12,10,8,2]),
  (141,[0,9,5,9,1,4,9,3,4,12,12,7,4],[6,9,5,6,5,4,1]),
  (142,[0,1,11,1,10,3,3,12,10,12,1,7,9],[6,9,5,6,5,4,1]),
  (65,[0,10,9,3,6,5,1,6,1,12,8,6,6],[1,8,3,1,3,5,11]),
  (14,[0,12,3,1,2,2,3,5,3,12,8,6,6],[4,7,7,2,8,1,0,2]),
  (145,[0,12,10,1,11,11,3,8,3,12,5,6,7],[5,1,2,5,2,12,3]),
  (94,[0,10,4,3,7,8,1,7,1,12,5,6,7],[5,1,2,5,2,12,3]),
  (17,[0,1,2,1,3,10,3,1,10,12,12,7,4],[1,8,3,1,3,5,11]),
  (18,[0,9,8,9,12,9,9,10,4,12,1,7,9],[5,1,2,5,2,12,3]),
  (84,[0,4,12,9,8,7,9,11,9,12,5,6,7],[4,6,12,4,12,7,5]),
  (163,[0,3,7,3,4,1,1,4,12,12,1,7,9],[2,3,6,2,6,10,9])]

private def L (i : Fin 6) := LList.getD i.val []
private def dualRow (i : Fin 6) := dualList.getD i.val []
private def U (i : Fin 6) := unitList.getD i.val (0,[],[])
private def S (i : Fin 13) := slopeList.getD (i.val-1) (0,[],[])

private theorem hp : 0 < 13 := by decide
private theorem hd : steps [true,false,true] = 13 := by decide
private theorem hr : ready 13 (2^627) := by decide +kernel

private theorem units : ∀ i : Fin 6, (L i).length ≤ 13 ∧
    invTest 13 (2^627) (U i).2.1 (U i).2.2 ∧
    pass 13 (2^627) [true,false,true] (U i).2.1 (U i).1 (L i) = true := by
  decide +kernel

private theorem slopes : ∀ i : Fin 13, i.val ≠ 0 → ¬(13=5 ∧ i.val=1) →
    (S i).2.1.length ≤ 13 ∧ dirExtra 13 L (S i).2.1 (S i).2.2 ∧
    pass 13 (2^627) [true,false,true] (shift 13 i.val) (S i).1 (S i).2.1 = true := by
  decide +kernel

theorem certificate : ∃ L : Fin 6 → List ℤ, Data 13 L ∧ Ext 13 L (theta 13) ∧
    (13=5 → Ext 13 L (ones 13)) ∧ (∀ i : Fin 13, i.val ≠ 0 →
       ¬(13=5 ∧ i.val=1) → Slope 13 L i.val) := by
  refine ⟨L, ⟨by decide, by decide, by decide, fun i => (units i).1,
    ⟨dualRow,by decide +kernel⟩, ?_⟩, ⟨by decide, [10,4,9,10,3,6,0,0,1], by decide +kernel⟩,
    fun h => by contradiction, ?_⟩
  · intro i
    exact ⟨_,(U i).1,
      packed_unit hp hr (by decide +kernel) _ _ (units i).2.1,
      packed_vec hp hd hr (units i).2.2⟩
  · intro i h0 h1
    have h := slopes i h0 h1
    exact ⟨(S i).1, (S i).2.1, ⟨h.1,(S i).2.2,h.2.1⟩, packed_vec hp hd hr h.2.2⟩

end Rad.Prime13

namespace Rad.Prime17
open Rad.Normal Rad.Pack Rad.Cp

private def LList : List (List ℤ) := [
  [0,16,0,6,0,10,0,5,0,16,11,7,5,15,3,4,8],
  [0,16,8,11,4,10,14,12,2,15,5,3,7,13,6,9,1],
  [0,16,8,6,8,14,14,5,15,14,12,13,5,0,3,12,1],
  [0,9,2,9,10,9,15,11,9,3,4,1,16,2,10,12,11],
  [0,5,5,4,8,10,4,0,6,3,0,1,2,14,0,6,3],
  [0,14,3,0,10,10,10,8,2,7,14,9,7,9,5,5,13],
  [0,12,13,7,14,16,12,9,4,3,0,1,6,5,0,5,3],
  [0,12,5,5,5,12,3,1,11,5,11,12,4,12,16,11,0]]
private def dualList : List (List ℤ) := [
  [5,12,16,9,9,5,15,10],
  [11,10,11,7,8,15,7,2],
  [15,6,0,11,14,1,9,9],
  [0,11,5,12,7,2,14,1],
  [3,11,12,1,11,12,5,1],
  [2,13,13,1,16,15,14,6],
  [4,14,13,8,1,5,7,6],
  [5,0,5,12,0,11,12,6]]
private def unitList : List (ℤ × List ℤ × List ℤ) := [
  (288,[-1,-1,0,0,0,0,0,0,0,1],[-1,1,1,-1,-1,1,1,-1,-1,0,1,0,-1,0,1,0,-1]),
  (288,[1,-1],[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]),
  (1,[1,1,1,0,0,0,0,0,0,-1,-1],[-1,1,0,1,1,0,1,-1,0,0,0,1,0,1,0,0,0]),
  (1,[1,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1],[1,-1,-1,0,1,1,0,-1,-1,0,1,1,0,-1,-1,0,1]),
  (288,[1,0,-1,1,0,0,0,1,0,-1,1,0,-1,0,0,0,-1],[-1,0,1,-1,1,0,-2,0,0,0,2,0,-1,0,-1,0,1]),
  (1,[-1,0,0,1,0,1,0,1,0,1,0,1,0,0,-1,-1,-1],[-1,0,2,-1,0,1,1,-1,0,2,-1,0,1,0,0,0,1]),
  (1,[1,1,0,1,0,1,-1,1,0,1,-1,0,0,1],[-1,-1,3,0,-1,1,-1,-1,0,0,1,0,0,1,-1,-1,1]),
  (288,[3,2,-1,-3,-2,-2,0,2,3,1,0,-1,-2,-2,0,1,1],[-3,-4,-5,-5,-5,-4,-2,-1,1,2,3,4,3,3,2,1,0])]
private def slopeList : List (ℤ × List ℤ × List ℤ) := [
  (190,[0,15,9,14,16,10,10,3,4,16,3,11,7,16,12,8,9],[15,5,11,1,0,10,13,12,14]),
  (55,[0,4,1,6,15,11,6,5,16,8,7,14,5,16,5,8,8],[12,4,2,11,0,8,7,13,1]),
  (124,[0,10,7,2,14,3,12,11,2,11,4,2,2,16,14,9,15],[2,12,6,16,0,7,4,5,3]),
  (227,[0,9,2,5,13,7,7,14,13,4,5,7,6,16,12,8,9],[12,4,2,11,0,8,7,13,1]),
  (58,[0,11,6,9,12,14,5,6,15,10,16,8,8,16,14,9,15],[11,15,16,3,0,13,5,2,8]),
  (229,[0,14,14,13,11,5,14,7,8,14,15,1,16,16,3,9,2],[3,1,9,7,0,2,6,16,13]),
  (264,[0,5,5,1,10,12,3,10,9,12,8,13,4,16,3,9,2],[9,3,10,4,0,6,1,14,5]),
  (10,[0,16,4,7,9,6,11,12,1,2,6,12,14,16,5,8,8],[11,15,16,3,0,13,5,2,8]),
  (79,[0,1,13,10,8,6,11,12,1,15,11,5,3,16,5,8,8],[11,15,16,3,0,13,5,2,8]),
  (114,[0,12,12,16,7,12,3,10,9,5,9,4,13,16,3,9,2],[9,3,10,4,0,6,1,14,5]),
  (149,[0,3,3,4,6,5,14,7,8,3,2,16,1,16,3,9,2],[5,13,15,6,0,9,10,4,16]),
  (31,[0,6,11,8,5,14,5,6,15,7,1,9,9,16,14,9,15],[1,6,3,8,0,12,2,11,10]),
  (151,[0,8,15,12,4,7,7,14,13,13,12,10,11,16,12,8,9],[5,13,15,6,0,9,10,4,16]),
  (254,[0,7,10,15,3,3,12,11,2,6,13,15,15,16,14,9,15],[12,4,2,11,0,8,7,13,1]),
  (34,[0,13,16,11,2,11,6,5,16,9,10,3,12,16,5,8,8],[4,7,12,15,0,14,8,10,6]),
  (188,[0,2,8,3,1,10,10,3,4,1,14,6,10,16,12,8,9],[2,12,6,16,0,7,4,5,3])]

private def L (i : Fin 8) := LList.getD i.val []
private def dualRow (i : Fin 8) := dualList.getD i.val []
private def U (i : Fin 8) := unitList.getD i.val (0,[],[])
private def S (i : Fin 17) := slopeList.getD (i.val-1) (0,[],[])

private theorem hp : 0 < 17 := by decide
private theorem hd : steps [true,false,false,false] = 17 := by decide
private theorem hr : ready 17 (2^1092) := by decide +kernel

private theorem units : ∀ i : Fin 8, (L i).length ≤ 17 ∧
    invTest 17 (2^1092) (U i).2.1 (U i).2.2 ∧
    pass 17 (2^1092) [true,false,false,false] (U i).2.1 (U i).1 (L i) = true := by
  decide +kernel

private theorem slopes : ∀ i : Fin 17, i.val ≠ 0 → ¬(17=5 ∧ i.val=1) →
    (S i).2.1.length ≤ 17 ∧ dirExtra 17 L (S i).2.1 (S i).2.2 ∧
    pass 17 (2^1092) [true,false,false,false] (shift 17 i.val) (S i).1 (S i).2.1 = true := by
  decide +kernel

theorem certificate : ∃ L : Fin 8 → List ℤ, Data 17 L ∧ Ext 17 L (theta 17) ∧
    (17=5 → Ext 17 L (ones 17)) ∧ (∀ i : Fin 17, i.val ≠ 0 →
       ¬(17=5 ∧ i.val=1) → Slope 17 L i.val) := by
  refine ⟨L, ⟨by decide, by decide, by decide, fun i => (units i).1,
    ⟨dualRow,by decide +kernel⟩, ?_⟩, ⟨by decide, [16,7,13,2,5,14,12,9,0,0,0,0,1], by decide +kernel⟩,
    fun h => by contradiction, ?_⟩
  · intro i
    exact ⟨_,(U i).1,
      packed_unit hp hr (by decide +kernel) _ _ (units i).2.1,
      packed_vec hp hd hr (units i).2.2⟩
  · intro i h0 h1
    have h := slopes i h0 h1
    exact ⟨(S i).1, (S i).2.1, ⟨h.1,(S i).2.2,h.2.1⟩, packed_vec hp hd hr h.2.2⟩

end Rad.Prime17

namespace Rad.Prime19
open Rad.Normal Rad.Pack Rad.Cp

private def LList : List (List ℤ) := [
  [0,1,10,13,5,4,16,11,12,17,2,7,8,3,15,14,6,9,18],
  [0,18,0,13,0,15,0,11,0,2,1,13,15,8,17,7,16,5,9],
  [0,17,1,6,5,4,3,3,14,17,18,0,4,5,15,17,3,0,10],
  [0,13,3,11,2,3,17,10,15,10,16,10,18,1,14,6,10,2,12],
  [0,6,14,0,12,18,3,6,2,6,17,3,10,4,10,5,11,8,3],
  [0,1,17,7,7,8,10,18,13,15,10,9,18,18,17,5,0,11,14],
  [0,0,4,5,3,1,11,3,6,5,16,18,16,3,4,6,3,18,13],
  [0,0,12,12,3,17,8,18,5,11,9,16,9,13,18,10,17,5,1],
  [0,8,1,15,1,3,13,2,12,1,12,3,18,9,13,16,1,15,6]]
private def dualList : List (List ℤ) := [
  [13,15,14,17,16,11,11,4,1],
  [11,0,12,2,16,9,17,14,9],
  [18,5,3,12,12,6,12,5,14],
  [8,1,7,14,15,0,18,18,13],
  [6,8,17,10,5,0,13,14,2],
  [0,0,14,18,4,7,11,15,18],
  [3,6,14,2,9,13,0,13,14],
  [13,2,12,14,3,0,18,0,16],
  [13,6,15,9,10,17,18,6,1]]
private def unitList : List (ℤ × List ℤ × List ℤ) := [
  (1,[-1,1],[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]),
  (1,[1,1,0,0,0,0,0,0,0,0,1],[-1,1,1,-1,-1,1,1,-1,-1,1,0,-1,0,1,0,-1,0,1,0]),
  (1,[1,1,1,0,0,0,0,0,0,0,1,1],[1,1,0,1,-1,0,-1,-1,0,-1,0,-1,0,0,0,1,0,1,0]),
  (360,[-1,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1],[-1,-1,-1,0,1,1,0,-1,-1,0,1,1,0,-1,-1,0,1,1,0]),
  (360,[1,2,0,-2,-1,1,1,-1,-2,0,1,1,-1,-1,0,1,0,-1,-1],[-1,2,0,-2,1,1,-1,1,1,-2,0,1,-1,0,1,-1,-1,1,0]),
  (360,[1,-1,0,0,1,0,0,0,0,0,0,0,-1,0,0,0,-1],[5,1,-3,-5,-6,-3,0,3,5,4,2,-1,-3,-4,-3,-1,1,3,3]),
  (1,[1,0,-1,1,-2,0,0,-1,1,0,0,1,0,0,1,-1,1],[-1,0,1,-1,1,-2,2,0,-1,1,-1,1,-1,1,0,-1,1,-1,1]),
  (360,[1,1,0,0,0,1,0,-2,0,2,-1,-1,2,1,-2,0,1,-1,-1],[-1,1,-3,1,1,-2,1,-2,-1,2,-1,0,0,-2,1,0,-1,1,-1]),
  (360,[1,0,-1,1,0,-2,3,-2,0,2,-3,3,-1,-1,2,-2,1,0,-1],[5,-6,5,-5,5,-4,3,-3,2,-1,1,0,-1,1,-2,2,-2,3,-3])]
private def slopeList : List (ℤ × List ℤ × List ℤ) := [
  (84,[0,3,9,17,6,6,11,5,11,8,9,18,10,13,10,18,18,10,6],[0,12,4,16,10,2,7,5,6,13]),
  (199,[0,1,1,14,12,4,13,6,6,17,4,9,4,3,11,18,3,9,17],[0,12,4,16,10,2,7,5,6,13]),
  (29,[0,7,11,14,18,4,15,9,4,16,4,6,4,2,7,18,14,9,5],[0,13,17,11,14,18,6,7,16,3]),
  (182,[0,13,17,16,5,9,5,11,5,10,6,14,13,8,14,18,10,10,7],[0,3,1,4,12,10,16,6,11,8]),
  (145,[0,8,7,5,11,4,9,4,9,14,4,15,15,14,18,18,2,10,16],[0,16,18,15,7,9,3,13,8,11]),
  (317,[0,15,16,16,17,9,16,7,16,15,6,3,13,18,2,18,15,10,11],[0,15,5,1,3,12,4,11,17,2]),
  (14,[0,14,6,17,4,6,7,16,7,18,9,8,10,10,13,18,12,10,9],[0,3,1,4,12,10,16,6,11,8]),
  (15,[0,17,4,2,10,6,18,17,1,7,9,7,9,15,4,18,8,9,4],[0,2,7,9,8,13,17,4,1,18]),
  (111,[0,10,5,16,16,9,17,1,17,13,6,2,13,12,3,18,13,10,1],[0,8,9,17,13,14,11,16,4,15]),
  (55,[0,9,5,3,3,9,2,1,17,6,6,17,6,12,16,18,13,9,1],[0,6,2,8,5,1,13,12,3,16]),
  (151,[0,2,4,17,9,6,1,17,1,12,9,12,10,15,15,18,8,10,4],[0,11,10,2,6,5,8,3,15,4]),
  (152,[0,5,6,2,15,6,12,16,7,1,9,11,9,10,6,18,12,9,9],[0,14,11,6,18,15,5,9,7,12]),
  (210,[0,4,16,3,2,9,3,7,16,4,6,16,6,18,17,18,15,9,11],[0,1,13,14,4,16,18,2,10,9]),
  (21,[0,11,7,14,8,4,10,4,9,5,4,4,4,14,1,18,2,9,16],[0,11,10,2,6,5,8,3,15,4]),
  (345,[0,6,17,3,14,9,14,11,5,9,6,5,6,8,5,18,10,9,7],[0,17,12,10,11,6,2,15,18,1]),
  (137,[0,12,11,5,1,4,4,9,4,3,4,13,15,2,12,18,14,10,5],[0,11,10,2,6,5,8,3,15,4]),
  (328,[0,18,1,5,7,4,6,6,6,2,4,10,15,3,8,18,3,10,17],[0,14,11,6,18,15,5,9,7,12]),
  (82,[0,16,9,2,13,6,8,5,11,11,9,1,9,13,9,18,18,9,6],[0,11,10,2,6,5,8,3,15,4])]

private def L (i : Fin 9) := LList.getD i.val []
private def dualRow (i : Fin 9) := dualList.getD i.val []
private def U (i : Fin 9) := unitList.getD i.val (0,[],[])
private def S (i : Fin 19) := slopeList.getD (i.val-1) (0,[],[])

private theorem hp : 0 < 19 := by decide
private theorem hd : steps [true,true,false,false] = 19 := by decide
private theorem hr : ready 19 (2^1372) := by decide +kernel

private theorem units : ∀ i : Fin 9, (L i).length ≤ 19 ∧
    invTest 19 (2^1372) (U i).2.1 (U i).2.2 ∧
    pass 19 (2^1372) [true,true,false,false] (U i).2.1 (U i).1 (L i) = true := by
  decide +kernel

private theorem slopes : ∀ i : Fin 19, i.val ≠ 0 → ¬(19=5 ∧ i.val=1) →
    (S i).2.1.length ≤ 19 ∧ dirExtra 19 L (S i).2.1 (S i).2.2 ∧
    pass 19 (2^1372) [true,true,false,false] (shift 19 i.val) (S i).1 (S i).2.1 = true := by
  decide +kernel

theorem certificate : ∃ L : Fin 9 → List ℤ, Data 19 L ∧ Ext 19 L (theta 19) ∧
    (19=5 → Ext 19 L (ones 19)) ∧ (∀ i : Fin 19, i.val ≠ 0 →
       ¬(19=5 ∧ i.val=1) → Slope 19 L i.val) := by
  refine ⟨L, ⟨by decide, by decide, by decide, fun i => (units i).1,
    ⟨dualRow,by decide +kernel⟩, ?_⟩, ⟨by decide, [8,1,16,12,12,18,5,18,7,0,0,0,0,0,1], by decide +kernel⟩,
    fun h => by contradiction, ?_⟩
  · intro i
    exact ⟨_,(U i).1,
      packed_unit hp hr (by decide +kernel) _ _ (units i).2.1,
      packed_vec hp hd hr (units i).2.2⟩
  · intro i h0 h1
    have h := slopes i h0 h1
    exact ⟨(S i).1, (S i).2.1, ⟨h.1,(S i).2.2,h.2.1⟩, packed_vec hp hd hr h.2.2⟩

end Rad.Prime19

namespace Rad.Prime23
open Rad.Normal Rad.Pack Rad.Cp

private def LList : List (List ℤ) := [
  [0,1,12,8,6,14,4,10,3,18,7,21,2,16,5,20,13,19,9,17,15,11,22],
  [0,1,0,15,0,14,0,13,0,18,0,2,1,8,9,13,18,21,7,3,19,17,12],
  [0,21,12,16,12,14,4,20,20,10,9,2,21,15,5,17,18,19,9,20,8,1,12],
  [0,13,3,20,2,3,5,15,18,22,10,16,14,1,7,4,12,9,17,14,21,16,15],
  [0,1,15,19,9,6,6,9,7,16,2,7,0,2,3,1,9,1,12,6,16,0,0],
  [0,10,8,13,18,11,7,5,15,4,4,20,13,5,21,17,11,0,17,20,2,12,18],
  [0,21,0,20,10,14,16,7,6,3,9,9,11,8,5,17,19,17,0,6,10,18,0],
  [0,0,16,8,5,15,1,11,20,9,20,0,19,10,17,6,4,10,11,21,15,21,22],
  [0,20,4,5,22,6,15,9,12,4,3,13,6,15,15,20,7,0,3,18,1,13,15],
  [0,13,15,5,9,4,21,21,3,8,16,17,21,0,3,10,11,0,10,6,6,18,12],
  [0,10,6,3,16,22,3,5,16,17,4,15,5,1,1,7,19,13,8,8,15,0,22]]
private def dualList : List (List ℤ) := [
  [4,21,2,18,7,10,5,12,10,15,7],
  [7,2,5,8,15,14,9,16,12,9,10],
  [22,0,6,11,10,19,4,20,8,2,6],
  [9,18,13,12,13,8,12,9,6,3,20],
  [20,0,22,22,22,20,13,3,19,7,2],
  [15,9,4,4,19,6,10,13,1,5,20],
  [12,13,14,15,21,1,3,1,13,10,8],
  [7,2,8,4,18,11,16,17,12,18,1],
  [13,20,1,22,16,20,3,10,16,21,21],
  [2,19,3,11,9,14,1,20,21,17,17],
  [6,9,18,3,5,17,21,4,1,16,15]]
private def unitList : List (ℤ × List ℤ × List ℤ) := [
  (1,[-1,1],[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]),
  (528,[-1,-1,0,0,0,0,0,0,0,0,0,0,1],[1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,0,-1,0,1,0,-1,0,1,0,-1,0]),
  (528,[-1,-2,1,1,-1,-1,1,1,-1,-1,1,1,-1,0,1,0,-1,0,1,0,-1,0,1],[1,2,1,1,0,-1,-1,-2,-1,-1,0,1,1,1,1,0,0,-1,-1,-1,-1,0,0]),
  (1,[1,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1],[1,-1,-1,0,1,1,0,-1,-1,0,1,1,0,-1,-1,0,1,1,0,-1,-1,0,1]),
  (528,[1,0,1,1,0,0,1,1,-1,0,0,-1,-1,0,0,-1],[-1,0,-1,-1,1,-2,1,-2,1,-1,0,-1,0,-1,1,-2,1,-1,0,0,-1,0,0]),
  (1,[-1,1,0,0,1,0,-1,0,1,0,-1,0,0,0,0,-1,0,1,0,-1,0,1],[-1,1,1,-1,2,1,-1,3,-1,0,1,-1,0,1,0,0,2,-1,1,1,-1,1,0]),
  (1,[1,0,-2,-2,-2,-1,1,1,1,0,-1,-1,-1,0,1,1,1,0,0,0,0,1,1],[-3,0,2,2,0,-3,-1,1,3,0,-2,-1,0,2,0,0,-1,0,0,0,1,0,0]),
  (528,[1,-2,0,2,-2,-1,1,0,1,0,-2,1,1,-1,0,0,0,1,-1,-1,1],[-3,-2,4,-6,8,-7,5,-4,1,2,-3,5,-6,5,-4,3,0,-2,3,-5,5,-4,3]),
  (1,[1,-2,3,0,-1,3,-1,-1,2,-1,-1,1,-1,-1,1,-1,-1,1,-1,0,1,-1,1],[3,-6,7,-6,6,-3,2,1,-3,4,-5,4,-4,2,0,-1,3,-3,4,-3,2,-1,-1]),
  (528,[1,-2,0,0,2,-1,-1,0,0,1,-1,0,-1,1,1,-1,-1,0,2,-1,-1,0,1],[5,-4,4,-2,2,-1,-1,0,-2,3,-2,4,-4,3,-5,4,-4,5,-4,4,-4,3,-3]),
  (528,[3,3,2,0,1,2,1,-1,-2,0,0,-1,-3,-2,0,0,-1,-2,0,1,1],[5,7,-9,-1,8,-5,-5,8,0,-7,5,3,-7,1,6,-5,-2,6,-2,-5,5,1,-5])]
private def slopeList : List (ℤ × List ℤ × List ℤ) := [
  (481,[0,9,12,6,13,17,2,21,9,6,19,14,3,18,15,22,4,15,2,22,20,11,5],[9,11,14,8,8,11,11,20,2,1,3,13]),
  (206,[0,1,1,9,3,14,8,17,13,18,14,15,1,16,10,11,18,19,18,22,19,11,21],[11,16,12,20,20,16,16,4,5,14,19,21]),
  (69,[0,6,13,12,16,11,18,11,12,13,7,22,12,2,19,15,2,5,3,22,7,11,11],[19,13,4,22,22,13,13,9,17,20,14,7]),
  (438,[0,18,2,2,6,21,9,5,6,8,20,21,8,4,22,17,12,21,1,22,10,11,10],[4,10,19,1,1,10,10,14,6,3,9,16]),
  (508,[0,3,9,13,19,13,19,9,18,4,17,7,7,14,9,9,16,20,6,22,9,12,6],[18,22,5,16,16,22,22,17,4,2,6,3]),
  (417,[0,16,3,18,9,5,3,10,2,16,10,17,4,12,5,19,9,14,4,22,17,11,14],[12,7,11,3,3,7,7,19,18,9,4,2]),
  (303,[0,13,8,16,22,16,17,1,4,3,15,20,17,17,3,13,13,11,12,22,18,12,3],[16,17,7,4,4,17,17,10,1,12,13,18]),
  (350,[0,2,4,3,12,20,13,15,1,1,22,11,18,1,7,20,8,22,9,22,21,11,19],[6,15,17,13,13,15,15,21,9,16,2,1]),
  (121,[0,4,16,1,2,22,1,20,16,9,5,5,2,13,21,5,1,17,16,22,22,11,15],[7,6,16,19,19,6,6,13,22,11,10,5]),
  (214,[0,8,18,8,15,8,7,4,3,12,21,19,10,15,6,16,3,10,8,22,12,12,16],[6,15,17,13,13,15,15,21,9,16,2,1]),
  (146,[0,12,6,4,5,4,11,16,8,2,11,10,14,20,12,2,6,7,13,22,8,12,1],[20,4,3,5,5,4,4,1,7,15,22,11]),
  (285,[0,12,6,4,18,19,12,7,8,2,11,10,9,3,11,21,6,7,13,22,15,11,22],[14,12,9,15,15,12,12,3,21,22,20,10]),
  (217,[0,8,18,8,8,15,16,19,3,12,21,19,13,8,17,7,3,10,8,22,11,11,7],[10,2,13,14,14,2,2,12,15,19,11,17]),
  (310,[0,4,16,1,21,1,22,3,16,9,5,5,21,10,2,18,1,17,16,22,1,12,8],[20,4,3,5,5,4,4,1,7,15,22,11]),
  (81,[0,2,4,3,11,3,10,8,1,1,22,11,5,22,16,3,8,22,9,22,2,12,4],[8,20,15,2,2,20,20,5,12,6,18,9]),
  (128,[0,13,8,16,1,7,6,22,4,3,15,20,6,6,20,10,13,11,12,22,5,11,20],[11,16,12,20,20,16,16,4,5,14,19,21]),
  (14,[0,16,3,18,14,18,20,13,2,16,10,17,19,11,18,4,9,14,4,22,6,12,9],[16,17,7,4,4,17,17,10,1,12,13,18]),
  (452,[0,3,9,13,4,10,4,14,18,4,17,7,16,9,14,14,16,20,6,22,14,11,17],[6,15,17,13,13,15,15,21,9,16,2,1]),
  (522,[0,18,2,2,17,2,14,18,6,8,20,21,15,19,1,6,12,21,1,22,13,12,13],[3,19,20,18,18,19,19,22,16,8,1,12]),
  (362,[0,6,13,12,7,12,5,12,12,13,7,22,11,21,4,8,2,5,3,22,16,12,12],[6,15,17,13,13,15,15,21,9,16,2,1]),
  (225,[0,1,1,9,20,9,15,6,13,18,14,15,22,7,13,12,18,19,18,22,4,12,2],[4,10,19,1,1,10,10,14,6,3,9,16]),
  (479,[0,9,12,6,10,6,21,2,9,6,19,14,20,5,8,1,4,15,2,22,3,12,18],[12,7,11,3,3,7,7,19,18,9,4,2])]

private def L (i : Fin 11) := LList.getD i.val []
private def dualRow (i : Fin 11) := dualList.getD i.val []
private def U (i : Fin 11) := unitList.getD i.val (0,[],[])
private def S (i : Fin 23) := slopeList.getD (i.val-1) (0,[],[])

private theorem hp : 0 < 23 := by decide
private theorem hd : steps [true,true,true,false] = 23 := by decide
private theorem hr : ready 23 (2^2029) := by decide +kernel

private theorem units : ∀ i : Fin 11, (L i).length ≤ 23 ∧
    invTest 23 (2^2029) (U i).2.1 (U i).2.2 ∧
    pass 23 (2^2029) [true,true,true,false] (U i).2.1 (U i).1 (L i) = true := by
  decide +kernel

private theorem slopes : ∀ i : Fin 23, i.val ≠ 0 → ¬(23=5 ∧ i.val=1) →
    (S i).2.1.length ≤ 23 ∧ dirExtra 23 L (S i).2.1 (S i).2.2 ∧
    pass 23 (2^2029) [true,true,true,false] (shift 23 i.val) (S i).1 (S i).2.1 = true := by
  decide +kernel

theorem certificate : ∃ L : Fin 11 → List ℤ, Data 23 L ∧ Ext 23 L (theta 23) ∧
    (23=5 → Ext 23 L (ones 23)) ∧ (∀ i : Fin 23, i.val ≠ 0 →
       ¬(23=5 ∧ i.val=1) → Slope 23 L i.val) := by
  refine ⟨L, ⟨by decide, by decide, by decide, fun i => (units i).1,
    ⟨dualRow,by decide +kernel⟩, ?_⟩, ⟨by decide, [22,11,17,20,11,10,22,20,21,12,3,0,0,0,0,0,0,0,1], by decide +kernel⟩,
    fun h => by contradiction, ?_⟩
  · intro i
    exact ⟨_,(U i).1,
      packed_unit hp hr (by decide +kernel) _ _ (units i).2.1,
      packed_vec hp hd hr (units i).2.2⟩
  · intro i h0 h1
    have h := slopes i h0 h1
    exact ⟨(S i).1, (S i).2.1, ⟨h.1,(S i).2.2,h.2.1⟩, packed_vec hp hd hr h.2.2⟩

end Rad.Prime23

namespace Rad.Prime29
open Rad.Normal Rad.Pack Rad.Cp

private def LList : List (List ℤ) := [
  [0,28,14,19,7,23,24,4,18,16,26,21,12,20,2,27,9,17,8,3,13,11,25,5,6,22,10,15,1],
  [0,1,0,19,0,6,0,4,0,13,0,21,0,9,0,28,19,6,25,16,21,9,2,17,3,18,24,22,15],
  [0,1,15,19,15,17,5,4,18,13,23,16,12,9,27,26,20,11,25,0,21,27,25,7,3,0,24,8,28],
  [0,17,4,6,17,27,16,19,1,2,1,7,8,8,13,7,26,25,15,7,12,5,11,21,4,3,7,20,19],
  [0,25,5,21,26,22,12,21,24,12,10,3,4,13,5,11,20,10,3,21,3,24,19,21,11,5,10,27,25],
  [0,9,15,28,23,22,3,26,11,27,23,1,10,7,24,25,5,26,4,1,26,8,20,7,0,3,19,16,2],
  [0,11,23,27,19,5,4,22,10,16,1,22,8,0,25,10,14,4,1,1,1,3,0,24,15,26,8,3,11],
  [0,9,10,24,16,2,14,10,26,10,20,11,8,15,27,3,11,20,19,7,20,21,17,10,2,19,1,14,27],
  [0,16,27,5,10,7,24,10,26,16,23,12,12,24,9,16,24,16,12,6,17,24,1,15,12,11,1,16,12],
  [0,7,7,22,9,6,7,0,15,28,17,20,25,16,19,4,28,22,17,26,17,24,1,22,20,14,26,17,1],
  [0,18,10,20,14,2,15,11,8,23,6,25,28,22,13,26,28,6,22,20,13,5,28,2,20,19,28,11,2],
  [0,10,6,18,23,28,2,26,7,25,26,17,24,18,25,6,7,9,7,13,10,24,24,3,8,15,10,28,3],
  [0,11,27,8,20,6,1,23,22,23,12,8,0,28,2,12,19,0,20,4,13,24,8,28,0,25,28,18,23],
  [0,14,10,9,18,7,13,18,24,13,17,0,13,11,26,17,18,16,11,27,19,13,6,10,14,1,24,12,7]]
private def dualList : List (List ℤ) := [
  [16,18,11,6,14,7,25,26,23,21,23,13,3,2],
  [4,6,1,22,25,21,18,22,20,21,10,0,27,3],
  [19,16,24,11,4,25,1,6,23,22,17,5,13,1],
  [11,16,28,4,8,24,26,26,17,8,16,24,22,17],
  [0,15,22,7,17,3,8,19,3,1,3,11,24,14],
  [4,25,1,15,4,2,26,16,8,8,4,5,1,3],
  [25,16,22,27,3,4,25,1,8,27,21,0,6,7],
  [4,2,22,15,13,1,15,5,22,16,12,28,23,3],
  [23,22,10,5,22,9,22,3,16,21,7,20,22,21],
  [6,26,0,22,12,8,2,27,28,27,17,21,7,10],
  [9,24,7,17,8,26,17,0,8,3,4,23,2,28],
  [5,26,22,27,23,20,28,10,16,13,13,10,20],
  [16,6,25,2,10,18,4,10,14,22,1,6,24],
  [8,26,16,3,0,12,28,0,27,17,20,7,9]]
private def unitList : List (ℤ × List ℤ × List ℤ) := [
  (840,[1,-1],[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]),
  (1,[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,0,1,0,-1,0,1,0,-1,0,1,0,-1,0,1]),
  (840,[-1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1],[1,-1,0,-1,-1,0,-1,1,0,1,1,0,1,-1,0,0,0,1,0,1,0,0,0,-1,0,-1,0,0,0]),
  (1,[1,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1],[1,-1,-1,0,1,1,0,-1,-1,0,1,1,0,-1,-1,0,1,1,0,-1,-1,0,1,1,0,-1,-1,0,1]),
  (840,[1,-1,0,0,-1,0,1,0,-1,0,1,0,-1,0,1,-1,-1,1,0,-1,0,1,0,-1,0,1,0,-1],[-3,1,-3,1,-2,1,-1,1,1,0,3,-1,3,-1,2,0,1,1,0,1,-1,1,-2,1,-2,0,-1,-1,0]),
  (840,[-1,1,0,0,1,-2,0,0,1,-2,2,-1,0,-1,3,-2,1,-1,1,-2,2,-1,0,-1,1,-1,1],[3,-1,1,1,-2,-1,0,-1,0,2,-1,0,1,-2,0,1,-2,1,1,-2,2,0,-1,2,-1,-1,1,-1,0]),
  (840,[-1,2,2,-3,0,1,2,-1,-3,3,0,0,-2,0,3,-2,-1,0,1,1,-3,1,1,0,-1,-1,2,0,-1],[23,-12,-14,21,-2,-19,15,7,-19,8,13,-17,-1,16,-11,-7,16,-5,-12,13,2,-14,8,7,-13,3,11,-10,-3]),
  (1,[-3,-2,0,4,4,0,-2,-3,2,3,3,0,-3,-1,1,4,2,-1,-2,-1,2,3,1,-1,-2,0,2,2,1],[-5,2,2,4,8,2,0,-1,-6,-5,-1,-2,3,5,2,2,0,-5,-3,-3,-3,2,3,2,4,1,-2,-1,-3]),
  (840,[1,-1,-2,0,1,1,0,0,0,0,-1,-1,1,1,0,-1,0,-1,0,0,1,0,0,-1,0,0,0,0,1],[-1,-1,-3,-7,-4,-4,0,2,1,3,2,4,4,2,0,-3,-3,-3,-2,-2,-2,-1,0,3,3,3,2,0,1]),
  (840,[-1,-1,2,1,0,1,2,2,0,2,1,1,1,2,0,-1,1,0,-1,-2,0,-1,-1,-1,-1,-1,-1,0,-1],[-3,1,-1,0,1,-3,2,-2,1,2,-2,3,-2,1,0,-1,1,-2,1,-1,0,1,-2,2,-1,1,1,-1,1]),
  (840,[5,-5,4,-3,1,-1,1,2,-3,3,-4,4,-3,2,-1,0,0,-1,3,-3,3,-3,2,-1,1,0,-1,1,-2],[5,1,-7,4,2,-5,0,6,-5,0,3,-2,-4,6,-1,-3,2,2,-5,2,2,-3,0,4,-3,-2,3,-1,-2]),
  (840,[-1,-2,0,2,0,0,1,1,-2,-2,1,2,-1,-2,1,3,0,-3,-1,2,1,-2,-1,2,2,-1,-2,0,1],[3,-8,10,-8,0,8,-11,7,0,-6,9,-8,2,6,-10,7,0,-5,6,-5,3,1,-6,8,-4,-3,7,-6,2]),
  (840,[-5,-4,-2,2,0,4,6,3,4,3,1,-3,-1,-4,-5,-3,-2,-2,0,3,1,3,3,2,0,1,-1,-3,-1],[7,-10,-16,-8,8,12,4,-11,-14,-5,9,11,1,-12,-12,-1,10,8,-3,-11,-8,2,8,5,-4,-9,-6,3,7]),
  (840,[1,-3,3,0,1,-3,-2,1,-4,2,0,-1,0,-2,1,-2,1,0,-2,1,-3,0,0,0,1,-1,1,-3,-1],[-3,-1,6,5,-4,-5,2,3,1,-3,-6,1,5,-2,-3,-2,0,5,0,-5,0,2,2,1,-4,-1,4,2,-1])]
private def slopeList : List (ℤ × List ℤ × List ℤ) := [
  (628,[0,24,14,27,20,14,12,12,5,20,21,17,21,27,22,13,26,18,15,12,22,28,18,10,14,28,21,15,6],[19,5,16,8,2,25,12,11,8,6,19,12,6,18,12]),
  (687,[0,4,1,10,11,24,10,25,20,23,6,8,23,7,25,2,10,19,13,26,8,14,8,24,26,28,9,14,14],[14,22,24,12,3,23,18,2,12,9,14,18,9,27,18]),
  (253,[0,6,16,15,2,25,8,20,16,16,13,27,16,1,16,21,18,2,9,18,10,19,15,16,27,28,9,14,14],[23,3,27,28,7,15,13,24,28,21,23,13,21,5,13]),
  (22,[0,20,27,8,22,8,18,11,22,25,10,14,10,19,6,7,15,12,19,8,24,7,10,17,11,28,8,15,23],[19,5,16,8,2,25,12,11,8,6,19,12,6,18,12]),
  (690,[0,25,12,10,13,27,10,19,9,23,15,21,15,3,4,24,10,10,11,26,20,23,8,2,3,28,8,15,23],[18,20,6,3,8,13,19,15,3,24,18,19,24,14,19]),
  (53,[0,1,26,12,4,18,26,3,6,1,12,11,12,11,5,1,27,15,2,10,1,24,26,21,17,28,8,15,23],[18,20,6,3,8,13,19,15,3,24,18,19,24,14,19]),
  (431,[0,23,11,15,24,19,8,8,13,16,11,2,11,12,13,9,18,27,8,18,4,4,15,18,2,28,21,15,6],[12,23,4,2,15,28,3,10,2,16,12,3,16,19,3]),
  (490,[0,13,4,18,15,22,15,6,1,7,7,10,22,6,20,10,8,3,1,27,14,18,27,6,8,28,20,14,15],[4,27,11,20,5,19,1,13,20,15,4,1,15,16,1]),
  (56,[0,16,10,18,6,26,15,14,28,7,26,19,26,14,9,25,8,26,17,27,23,16,27,14,21,28,8,15,23],[6,26,2,1,22,14,16,5,1,8,6,16,8,24,16]),
  (202,[0,9,5,8,26,9,18,13,7,25,25,15,4,4,23,26,15,17,25,8,2,26,10,28,18,28,20,14,15],[5,12,21,25,28,2,23,9,25,26,5,23,26,20,23]),
  (406,[0,22,20,26,17,1,27,24,25,24,5,26,24,20,1,14,12,21,22,15,18,21,12,7,10,28,9,14,14],[2,28,20,10,17,24,15,21,10,22,2,15,22,8,15]),
  (668,[0,5,6,27,8,6,12,28,24,20,20,12,9,5,7,18,26,11,23,12,3,12,18,4,15,28,20,14,15],[5,12,21,25,28,2,23,9,25,26,5,23,26,20,23]),
  (437,[0,7,8,26,28,12,27,2,4,24,27,3,27,21,28,23,12,8,3,15,16,20,12,3,19,28,8,15,23],[24,17,8,4,1,27,6,20,4,3,24,6,3,9,6]),
  (641,[0,28,7,12,19,16,26,7,23,1,28,18,1,16,24,17,27,14,5,10,12,2,26,20,12,28,9,14,14],[24,17,8,4,1,27,6,20,4,3,24,6,3,9,6]),
  (613,[0,28,22,12,10,13,26,22,23,1,1,18,28,13,24,12,27,14,24,10,17,27,26,9,12,28,20,14,15],[24,17,8,4,1,27,6,20,4,3,24,6,3,9,6]),
  (817,[0,7,21,26,1,17,27,27,4,24,2,3,2,8,28,6,12,8,26,15,13,9,12,26,19,28,21,15,6],[15,7,5,17,26,6,11,27,17,20,15,11,20,2,11]),
  (586,[0,5,23,27,21,23,12,1,24,20,9,12,20,24,7,11,26,11,6,12,26,17,18,25,15,28,9,14,14],[18,20,6,3,8,13,19,15,3,24,18,19,24,14,19]),
  (7,[0,22,9,26,12,28,27,5,25,24,24,26,5,9,1,15,12,21,7,15,11,8,12,22,10,28,20,14,15],[18,20,6,3,8,13,19,15,3,24,18,19,24,14,19]),
  (211,[0,9,24,8,3,20,18,16,7,25,4,15,25,25,23,3,15,17,4,8,27,3,10,1,18,28,9,14,14],[19,5,16,8,2,25,12,11,8,6,19,12,6,18,12]),
  (357,[0,16,19,18,23,3,15,15,28,7,3,19,3,15,9,4,8,26,12,27,6,13,27,15,21,28,21,15,6],[25,2,18,9,24,10,28,16,9,14,25,28,14,13,28]),
  (764,[0,13,25,18,14,7,15,23,1,7,22,10,7,23,20,19,8,3,28,27,15,11,27,23,8,28,9,14,14],[13,8,14,7,9,11,25,6,7,27,13,25,27,23,25]),
  (823,[0,23,18,15,5,10,8,21,13,16,18,2,18,17,13,20,18,27,21,18,25,25,15,11,2,28,8,15,23],[21,4,7,18,19,20,27,3,18,28,21,27,28,26,27]),
  (360,[0,1,3,12,25,11,26,26,6,1,17,11,17,18,5,28,27,15,27,10,28,5,26,8,17,28,21,15,6],[28,15,19,24,6,17,7,4,24,18,28,7,18,25,7]),
  (564,[0,25,17,10,16,2,10,10,9,23,14,21,14,26,4,5,10,10,18,26,9,6,8,27,3,28,21,15,6],[6,26,2,1,22,14,16,5,1,8,6,16,8,24,16]),
  (391,[0,20,2,8,7,21,18,18,22,25,19,14,19,10,6,22,15,12,10,8,5,22,10,12,11,28,21,15,6],[15,7,5,17,26,6,11,27,17,20,15,11,20,2,11]),
  (160,[0,6,13,15,27,4,8,9,16,16,16,27,13,28,16,8,18,2,20,18,19,10,15,13,27,28,20,14,15],[14,22,24,12,3,23,18,2,12,9,14,18,9,27,18]),
  (567,[0,4,28,10,18,5,10,4,20,23,23,8,6,22,25,27,10,19,16,26,21,15,8,5,26,28,20,14,15],[8,25,22,11,10,9,2,26,11,1,8,2,1,3,2]),
  (626,[0,24,15,27,9,15,12,17,5,20,8,17,8,2,22,16,26,18,14,12,7,1,18,19,14,28,8,15,23],[15,7,5,17,26,6,11,27,17,20,15,11,20,2,11])]

private def L (i : Fin 14) := LList.getD i.val []
private def dualRow (i : Fin 14) := dualList.getD i.val []
private def U (i : Fin 14) := unitList.getD i.val (0,[],[])
private def S (i : Fin 29) := slopeList.getD (i.val-1) (0,[],[])

private theorem hp : 0 < 29 := by decide
private theorem hd : steps [true,false,true,true] = 29 := by decide
private theorem hr : ready 29 (2^3281) := by decide +kernel

private theorem units : ∀ i : Fin 14, (L i).length ≤ 29 ∧
    invTest 29 (2^3281) (U i).2.1 (U i).2.2 ∧
    pass 29 (2^3281) [true,false,true,true] (U i).2.1 (U i).1 (L i) = true := by
  decide +kernel

private theorem slopes : ∀ i : Fin 29, i.val ≠ 0 → ¬(29=5 ∧ i.val=1) →
    (S i).2.1.length ≤ 29 ∧ dirExtra 29 L (S i).2.1 (S i).2.2 ∧
    pass 29 (2^3281) [true,false,true,true] (shift 29 i.val) (S i).1 (S i).2.1 = true := by
  decide +kernel

theorem certificate : ∃ L : Fin 14 → List ℤ, Data 29 L ∧ Ext 29 L (theta 29) ∧
    (29=5 → Ext 29 L (ones 29)) ∧ (∀ i : Fin 29, i.val ≠ 0 →
       ¬(29=5 ∧ i.val=1) → Slope 29 L i.val) := by
  refine ⟨L, ⟨by decide, by decide, by decide, fun i => (units i).1,
    ⟨dualRow,by decide +kernel⟩, ?_⟩, ⟨by decide, [18,0,7,4,17,18,15,25,10,8,9,15,18,22,0,0,0,0,0,0,0,0,0,0,1], by decide +kernel⟩,
    fun h => by contradiction, ?_⟩
  · intro i
    exact ⟨_,(U i).1,
      packed_unit hp hr (by decide +kernel) _ _ (units i).2.1,
      packed_vec hp hd hr (units i).2.2⟩
  · intro i h0 h1
    have h := slopes i h0 h1
    exact ⟨(S i).1, (S i).2.1, ⟨h.1,(S i).2.2,h.2.1⟩, packed_vec hp hd hr h.2.2⟩

end Rad.Prime29

namespace Rad.Prime31
open Rad.Normal Rad.Pack Rad.Cp

private def LList : List (List ℤ) := [
  [0,1,16,21,8,25,26,9,4,7,28,17,13,12,20,29,2,11,19,18,14,3,24,27,22,5,6,23,10,15,30],
  [0,1,0,10,0,25,0,22,0,7,0,14,0,12,0,2,1,21,6,22,7,17,19,2,11,18,28,4,5,23,16],
  [0,2,30,21,23,6,26,13,8,24,28,17,18,24,22,29,30,0,25,4,14,11,12,0,20,23,25,19,26,0,15],
  [0,21,5,28,3,17,7,3,9,30,26,19,19,4,14,18,24,5,23,6,16,4,9,1,25,12,29,10,27,4,20],
  [0,4,22,7,13,26,2,30,6,25,29,25,17,27,14,12,6,5,11,2,25,29,14,1,17,17,13,29,4,19,4],
  [0,9,3,8,5,13,1,28,7,8,6,16,9,27,13,12,13,11,16,9,29,14,28,2,20,5,2,8,1,4,2],
  [0,22,18,4,14,25,3,7,8,1,18,17,7,24,19,20,7,2,9,5,5,3,20,1,10,28,10,1,20,29,21],
  [0,13,29,16,23,5,15,24,7,24,27,27,28,30,29,15,12,6,14,16,23,11,19,1,16,2,15,1,27,29,25],
  [0,14,26,5,21,0,15,12,0,21,20,19,27,2,16,7,1,12,18,2,12,8,21,2,10,0,14,5,11,16,27],
  [0,6,21,0,27,2,26,10,12,10,18,12,8,7,8,11,18,6,25,16,0,29,16,26,8,0,18,11,23,16,19],
  [0,4,20,9,11,24,16,1,4,18,25,19,10,26,19,21,21,18,2,27,22,30,14,8,1,28,27,17,13,14,28],
  [0,5,18,3,27,23,29,27,14,18,16,8,3,0,29,3,5,26,8,22,0,8,0,0,28,27,18,24,11,19,18],
  [0,15,25,23,12,8,25,0,11,14,28,17,13,26,15,21,25,16,13,16,2,10,28,14,15,22,25,14,27,25,27],
  [0,3,5,21,6,11,11,3,27,17,19,17,27,19,18,19,28,6,12,23,18,18,14,12,1,0,11,21,25,13,4],
  [0,29,30,13,1,12,25,14,7,3,28,19,19,16,14,24,13,9,29,19,8,29,16,1,15,2,8,1,12,19,6]]
private def dualList : List (List ℤ) := [
  [27,9,3,8,9,8,4,18,30,12,3,3,17,5,21],
  [27,4,20,9,6,12,8,3,10,16,17,15,28,23,22],
  [16,21,21,12,27,17,4,17,12,11,7,8,27,27,12],
  [5,11,12,9,17,27,27,2,6,1,22,18,29,12,9],
  [21,6,25,2,25,22,1,23,14,12,4,20,20,19,26],
  [3,12,20,21,18,5,28,6,24,6,16,17,19,11,1],
  [30,9,13,11,3,24,11,23,28,29,5,30,29,26,28],
  [13,21,11,29,2,29,23,21,12,22,16,8,5,28,19],
  [30,5,25,12,23,20,12,12,2,9,21,24,22,23,7],
  [6,8,1,11,15,28,10,17,5,4,3,30,7,20,17],
  [24,8,3,0,25,22,30,20,8,25,0,23,18,22,16],
  [8,15,26,15,26,13,11,27,2,6,3,25,4,1,19],
  [9,20,3,16,30,22,11,29,17,15,7,10,3,1,9],
  [3,15,30,26,24,4,17,16,2,12,9,28,22,29,12],
  [3,1,8,15,11,30,25,3,7,13,19,10,7,18,13]]
private def unitList : List (ℤ × List ℤ × List ℤ) := [
  (1,[-1,1],[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]),
  (960,[-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,0,-1,0,1,0,-1,0,1,0,-1,0,1,0,-1,0]),
  (960,[-1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[-1,-1,0,-1,1,0,1,1,0,1,-1,0,-1,-1,0,-1,0,-1,0,0,0,1,0,1,0,0,0,-1,0,-1,0]),
  (960,[-1,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1],[-1,-1,-1,0,1,1,0,-1,-1,0,1,1,0,-1,-1,0,1,1,0,-1,-1,0,1,1,0,-1,-1,0,1,1,0]),
  (1,[-1,1,0,0,1,0,-1,0,1,0,-1,0,1,0,-1,0,0,0,0,-1,0,1,0,-1,0,1,0,-1,0,1],[-1,-1,1,-1,2,-1,3,-1,3,0,1,1,-1,1,-2,1,-2,1,-1,1,0,1,1,0,2,-1,2,-1,1,-1,0]),
  (960,[1,-2,0,0,-2,1,0,-1,0,0,-1,1,0,0,1,0,1,0,0,0,0,0,1,0,0,1,-1,0,0,-1],[-7,0,6,-2,-6,5,4,-7,0,6,-2,-5,4,2,-4,-1,5,-3,-2,3,1,-4,2,2,-2,-2,4,-1,-3,2,2]),
  (1,[-1,-2,-1,-1,-1,-1,0,1,1,1,1,1,1],[29,-10,-13,27,-18,-3,22,-22,7,15,-23,15,5,-19,19,-3,-13,20,-10,-6,18,-15,2,13,-16,8,7,-15,12,1,-12]),
  (1,[-1,-1,-2,-1,-1,2,2,2,0,-1,-2,-1,-1,1,1,1,1,0,-1,-1,0,0,1,0,0,-1,0,0,1,0,1],[-11,-9,-11,-12,-8,0,5,5,7,11,12,8,2,0,-1,-5,-9,-10,-7,-4,-3,-1,3,7,8,6,5,5,3,-1,-5]),
  (960,[1,-1,2,-2,-2,-1,1,1,0,0,0,2,1,2,-2,0,0,0,0,-2,-1,-1,1,0,0,-1,1,1,1,0,-1],[-7,7,-5,5,-5,2,-4,1,-2,1,-1,0,0,0,1,-2,1,-4,2,-4,4,-3,4,-4,3,-4,3,-4,3,-4,3]),
  (1,[1,1,0,-3,-3,-1,0,0,-1,-1,-1,-2,-3,-1,1,1,1,0,-1,0,1,0,1,3,2,0,0,0,0,1,1],[3,-1,-1,2,0,1,-1,0,2,0,-3,2,0,-2,0,0,0,1,-2,2,2,-2,1,1,-1,0,-1,0,1,-2,0]),
  (960,[-1,-2,-7,1,5,0,1,5,1,-1,-1,-6,-3,1,-2,-2,5,4,1,2,-1,-2,0,-2,-4,2,3,0,1,1,-1],[-1,0,1,-1,4,-2,-1,-4,5,-2,5,-7,6,-7,5,-4,7,-5,2,-5,5,-3,4,-4,4,-5,2,-1,3,-1,-1]),
  (960,[-7,-5,0,7,6,2,-1,-6,-6,-1,1,6,6,2,-1,-4,-5,0,3,4,5,0,-3,-4,-4,-1,3,3,3,0,-4],[11,-1,-9,4,3,-4,1,1,-6,6,4,-10,2,6,-4,-2,2,-2,1,4,-6,-1,7,-3,-4,3,0,-2,3,-2,-3]),
  (960,[-1,0,-1,1,1,-2,0,0,0,2,-2,0,0,-1,3,-2,0,0,-1,3,-2,0,0,-1,2,-1,0,0,-1,1],[3,-4,-1,-3,2,-4,2,1,0,1,3,0,0,3,-2,0,-1,0,-4,2,-3,1,-1,3,-2,4,-1,2,-1,2,-3]),
  (1,[-1,-2,-1,-1,-2,2,4,3,1,0,-1,0,-2,-4,-3,1,2,2,1,1,1,1,-1,-2,-1,0,0,1,1],[3,0,-9,-1,5,-2,0,6,3,-5,2,4,-1,1,7,2,-3,2,1,-3,-1,5,-1,-3,1,-1,-5,-2,3,-2,-2]),
  (1,[1,2,0,3,-4,0,3,-2,2,-1,1,4,-3,0,0,-1,2,-3,0,2,-1,1,-2,0,2,-2,0,-1,0,2,-2],[-7,14,-18,23,-28,30,-26,18,-12,8,-1,-8,16,-20,20,-20,21,-19,13,-6,0,4,-8,14,-18,18,-16,14,-12,9,-3])]
private def slopeList : List (ℤ × List ℤ × List ℤ) := [
  (338,[0,4,16,13,2,19,13,5,16,7,7,3,26,6,18,29,2,26,7,9,7,12,24,30,21,10,3,30,9,15,23],[30,29,2,15,28,9,26,13,8,17,0,23,7,11,30,28]),
  (711,[0,1,1,22,4,25,21,5,2,7,25,6,22,12,9,23,1,11,7,10,7,3,17,15,11,5,12,30,5,15,29],[8,16,15,4,24,21,9,20,29,19,0,2,6,5,8,24]),
  (960,[0,18,14,26,6,24,7,30,20,20,28,23,20,16,30,16,7,22,4,1,27,9,19,10,26,7,11,30,29,16,5],[9,18,13,20,27,12,14,7,21,2,0,10,30,25,9,27]),
  (868,[0,8,2,11,8,28,22,5,8,7,14,12,21,24,20,30,16,13,7,18,7,24,3,23,22,18,17,30,20,15,15],[2,4,27,1,6,13,10,5,15,28,0,16,17,9,2,6]),
  (776,[0,7,18,13,10,19,15,25,28,4,7,13,26,26,28,29,10,26,20,14,20,29,24,6,21,2,15,30,14,15,17],[12,24,7,6,5,16,29,30,28,13,0,3,9,23,12,5]),
  (777,[0,20,28,13,12,12,28,30,18,20,7,15,5,1,15,2,19,26,4,8,27,10,7,5,21,19,13,30,23,16,9],[22,13,18,11,4,19,17,24,10,29,0,21,1,6,22,4]),
  (220,[0,9,19,11,14,28,17,1,9,20,14,29,21,27,4,30,28,13,4,16,4,11,3,22,22,28,22,30,4,15,13],[15,30,1,23,14,20,13,22,4,24,0,27,19,21,15,14]),
  (4,[0,2,4,21,16,14,26,5,1,7,19,24,13,17,10,27,8,21,7,20,7,6,6,27,13,9,6,30,18,15,27],[5,10,21,18,15,17,25,28,22,8,0,9,27,7,5,15]),
  (222,[0,19,20,21,18,14,30,25,25,4,19,11,13,22,19,27,9,21,20,7,20,30,6,24,13,8,30,30,28,15,24],[30,29,2,15,28,9,26,13,8,17,0,23,7,11,30,28]),
  (192,[0,25,5,22,20,25,29,25,19,4,25,26,22,21,14,23,5,11,20,19,20,15,17,3,11,1,29,30,25,15,12],[11,22,9,21,2,25,24,12,5,30,0,26,16,3,11,2]),
  (751,[0,14,10,11,22,3,8,6,14,4,14,21,10,20,24,1,18,13,20,28,11,4,28,14,22,16,23,30,24,16,28],[12,24,7,6,5,16,29,30,28,13,0,3,9,23,12,5]),
  (566,[0,5,25,22,24,6,19,30,10,20,25,30,9,2,23,8,25,11,4,2,27,18,14,18,11,25,21,30,30,16,10],[30,29,2,15,28,9,26,13,8,17,0,23,7,11,30,28]),
  (102,[0,28,9,26,26,24,4,6,7,4,28,22,20,18,6,16,20,22,20,25,11,8,19,19,26,4,27,30,12,16,25],[20,9,22,10,29,6,7,19,26,1,0,5,15,28,20,29]),
  (785,[0,10,7,21,28,14,6,1,5,20,19,27,13,23,2,27,14,21,4,4,4,26,6,11,13,14,26,30,16,15,11],[14,28,3,7,11,29,8,4,12,10,0,19,26,1,14,11]),
  (910,[0,16,8,26,30,24,20,26,4,7,28,17,20,28,26,16,4,22,7,5,24,14,19,2,26,20,24,30,21,16,1],[9,18,13,20,27,12,14,7,21,2,0,10,30,25,9,27]),
  (725,[0,16,8,26,1,7,11,5,4,7,28,17,11,3,5,15,4,22,7,5,7,17,12,29,26,20,24,30,10,15,30],[19,7,24,25,26,15,2,1,3,18,0,28,22,8,19,26]),
  (850,[0,10,7,21,3,17,25,30,5,20,19,27,18,8,29,4,14,21,4,4,27,5,25,20,13,14,26,30,15,16,20],[11,22,9,21,2,25,24,12,5,30,0,26,16,3,11,2]),
  (572,[0,28,9,26,5,7,27,25,7,4,28,22,11,13,25,15,20,22,20,25,20,23,12,12,26,4,27,30,19,15,6],[13,26,5,22,8,7,3,17,20,27,0,11,2,12,13,8]),
  (108,[0,5,25,22,7,25,12,1,10,20,25,30,22,29,8,23,25,11,4,2,4,13,17,13,11,25,21,30,1,15,21],[20,9,22,10,29,6,7,19,26,1,0,5,15,28,20,29]),
  (884,[0,14,10,11,9,28,23,25,14,4,14,21,21,11,7,30,18,13,20,28,20,27,3,17,22,16,23,30,7,15,3],[3,6,25,17,9,4,15,23,7,11,0,24,10,29,3,9]),
  (482,[0,25,5,22,11,6,2,6,19,4,25,26,9,10,17,8,5,11,20,19,11,16,14,28,11,1,29,30,6,16,19],[12,24,7,6,5,16,29,30,28,13,0,3,9,23,12,5]),
  (452,[0,19,20,21,13,17,1,6,25,4,19,11,18,9,12,4,9,21,20,7,11,1,25,7,13,8,30,30,3,16,7],[2,16,5,10,30,10,29,26,1,2,20,16,0,2,27,0,20]),
  (670,[0,2,4,21,15,17,5,26,1,7,19,24,18,14,21,4,8,21,7,20,24,25,25,4,13,9,6,30,13,16,4],[13,26,5,22,8,7,3,17,20,27,0,11,2,12,13,8]),
  (454,[0,9,19,11,17,3,14,30,9,20,14,29,10,4,27,1,28,13,4,16,27,20,28,9,22,28,22,30,27,16,18],[23,15,16,27,7,10,22,11,2,12,0,29,25,26,23,7]),
  (858,[0,20,28,13,19,19,3,1,18,20,7,15,26,30,16,29,19,26,4,8,4,21,24,26,21,19,13,30,8,15,22],[1,2,29,16,3,22,5,18,23,14,0,8,24,20,1,3]),
  (859,[0,7,18,13,21,12,16,6,28,4,7,13,5,5,3,2,10,26,20,14,11,2,7,25,21,2,15,30,17,16,14],[13,26,5,22,8,7,3,17,20,27,0,11,2,12,13,8]),
  (767,[0,8,2,11,23,3,9,26,8,7,14,12,10,7,11,1,16,13,7,18,24,7,28,8,22,18,17,30,11,16,16],[4,8,23,2,12,26,20,10,30,25,0,1,3,18,4,12]),
  (675,[0,18,14,26,25,7,24,1,20,20,28,23,11,15,1,15,7,22,4,1,4,22,12,21,26,7,11,30,2,15,26],[15,30,1,23,14,20,13,22,4,24,0,27,19,21,15,14]),
  (924,[0,1,1,22,27,6,10,26,2,7,25,6,9,19,22,8,1,11,7,10,24,28,14,16,11,5,12,30,26,16,2],[24,17,14,12,10,1,27,29,25,26,0,6,18,15,24,10]),
  (336,[0,4,16,13,29,12,18,26,16,7,7,3,5,25,13,2,2,26,7,9,24,19,7,1,21,10,3,30,22,16,8],[17,3,28,24,20,2,23,27,19,21,0,12,5,30,17,20])]

private def L (i : Fin 15) := LList.getD i.val []
private def dualRow (i : Fin 15) := dualList.getD i.val []
private def U (i : Fin 15) := unitList.getD i.val (0,[],[])
private def S (i : Fin 31) := slopeList.getD (i.val-1) (0,[],[])

private theorem hp : 0 < 31 := by decide
private theorem hd : steps [true,true,true,true] = 31 := by decide
private theorem hr : ready 31 (2^3785) := by decide +kernel

private theorem units : ∀ i : Fin 15, (L i).length ≤ 31 ∧
    invTest 31 (2^3785) (U i).2.1 (U i).2.2 ∧
    pass 31 (2^3785) [true,true,true,true] (U i).2.1 (U i).1 (L i) = true := by
  decide +kernel

private theorem slopes : ∀ i : Fin 31, i.val ≠ 0 → ¬(31=5 ∧ i.val=1) →
    (S i).2.1.length ≤ 31 ∧ dirExtra 31 L (S i).2.1 (S i).2.2 ∧
    pass 31 (2^3785) [true,true,true,true] (shift 31 i.val) (S i).1 (S i).2.1 = true := by
  decide +kernel

theorem certificate : ∃ L : Fin 15 → List ℤ, Data 31 L ∧ Ext 31 L (theta 31) ∧
    (31=5 → Ext 31 L (ones 31)) ∧ (∀ i : Fin 31, i.val ≠ 0 →
       ¬(31=5 ∧ i.val=1) → Slope 31 L i.val) := by
  refine ⟨L, ⟨by decide, by decide, by decide, fun i => (units i).1,
    ⟨dualRow,by decide +kernel⟩, ?_⟩, ⟨by decide, [23,26,1,9,9,28,26,26,9,0,0,16,21,7,30,0,0,0,0,0,0,0,0,0,0,0,1], by decide +kernel⟩,
    fun h => by contradiction, ?_⟩
  · intro i
    exact ⟨_,(U i).1,
      packed_unit hp hr (by decide +kernel) _ _ (units i).2.1,
      packed_vec hp hd hr (units i).2.2⟩
  · intro i h0 h1
    have h := slopes i h0 h1
    exact ⟨(S i).1, (S i).2.1, ⟨h.1,(S i).2.2,h.2.1⟩, packed_vec hp hd hr h.2.2⟩

end Rad.Prime31

theorem PowerGap.small_primes : PowerGap.SmallPrimes := by
  intro p hp ho hlt A C ha hc eq
  have pp : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
      p = 23 ∨ p = 29 ∨ p = 31 := by
    have h : ∀ i : Fin 37, i.val.Prime → i.val % 2 = 1 →
        i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨
        i.val = 19 ∨ i.val = 23 ∨ i.val = 29 ∨ i.val = 31 := by decide +kernel
    exact h ⟨p,hlt⟩ hp (Nat.odd_iff.mp ho)
  rcases pp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (PowerGap.cubic A C ha hc eq).elim
  · obtain ⟨L,h,t,e,s⟩ := Rad.Prime5.certificate
    exact Rad.Normal.no_gap h (by decide) (by decide +kernel) t e s A C ha hc eq
  · obtain ⟨L,h,t,e,s⟩ := Rad.Prime7.certificate
    exact Rad.Normal.no_gap h (by decide) (by decide +kernel) t e s A C ha hc eq
  · obtain ⟨L,h,t,e,s⟩ := Rad.Prime11.certificate
    exact Rad.Normal.no_gap h (by decide) (by decide +kernel) t e s A C ha hc eq
  · obtain ⟨L,h,t,e,s⟩ := Rad.Prime13.certificate
    exact Rad.Normal.no_gap h (by decide) (by decide +kernel) t e s A C ha hc eq
  · obtain ⟨L,h,t,e,s⟩ := Rad.Prime17.certificate
    exact Rad.Normal.no_gap h (by decide) (by decide +kernel) t e s A C ha hc eq
  · obtain ⟨L,h,t,e,s⟩ := Rad.Prime19.certificate
    exact Rad.Normal.no_gap h (by decide) (by decide +kernel) t e s A C ha hc eq
  · obtain ⟨L,h,t,e,s⟩ := Rad.Prime23.certificate
    exact Rad.Normal.no_gap h (by decide) (by decide +kernel) t e s A C ha hc eq
  · obtain ⟨L,h,t,e,s⟩ := Rad.Prime29.certificate
    exact Rad.Normal.no_gap h (by decide) (by decide +kernel) t e s A C ha hc eq
  · obtain ⟨L,h,t,e,s⟩ := Rad.Prime31.certificate
    exact Rad.Normal.no_gap h (by decide) (by decide +kernel) t e s A C ha hc eq

/-!
# Large primes by interpolation

Sort the residues in each period. At exact weights the determinant
is a confluent Vandermonde times a Schur polynomial. The branching
formula gives positivity. Transposing the alternant on a geometric
progression gives a comparison of normalized Schur values for two
different lists of exponents. Two branching steps then control the
loss on deleting two nodes.

Use the comparison to bound the one-column replacements via their
minors, and use periodic spacing to bound the full determinant.
The grid width is twice the parameter m in the final estimate.
The two simultaneous strict inequalities give a contradiction
after the rational perturbation.
-/

section
noncomputable section
namespace Alternant

def mat {k : ℕ} (S : Fin (2*k) → ℕ) (y : ℝ) :
    Matrix (Bool × Fin k) (Fin (2*k)) ℝ :=
  Matrix.of fun i j => ((S j).choose i.2.val : ℝ) * if i.1 then y ^ S j else 1

def index (k : ℕ) : (Bool × Fin k) ≃ Fin (2*k) :=
  (Equiv.prodCongr (Fintype.equivFinOfCardEq (α := Bool) (show Fintype.card Bool = 2 by simp)) (Equiv.refl _)).trans finProdFinEquiv

def matD {k : ℕ} (S : Fin (2*k) → ℕ) (y : ℝ) : Matrix (Fin (2*k)) (Fin (2*k)) ℝ :=
  (mat S y).submatrix (index k).symm id

def block (k : ℕ) (y : ℝ) (i : Fin (2*k)) : ℝ := if i.val < k then 1 else y
end Alternant
end
end

section
noncomputable section

namespace Alternant

variable {n : ℕ}

def vand (X : Fin n → ℝ) : ℝ := ∏ j, ∏ i ∈ Finset.Iio j, (X j-X i)

def branches (S : Fin (n+1) → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun i => Finset.Ico (S i.castSucc) (S i.succ))

def degree (S : Fin (n+1) → ℕ) (Z : Fin n → ℕ) : ℕ :=
  S 0 + ∑ i, (S i.succ - 1 - Z i)

def schur : {n : ℕ} → (Fin n → ℕ) → (Fin n → ℝ) → ℝ
  | 0, _, _ => 1
  | n+1, S, X => ∑ Z ∈ branches S, X (Fin.last n) ^ degree S Z * schur Z (X ∘ Fin.castSucc)

theorem vand_succ (X : Fin (n+1) → ℝ) :
    vand X = vand (X ∘ Fin.castSucc) * ∏ j : Fin n, (X (Fin.last n) - X j.castSucc) := by
  unfold vand
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.prod_Iio_castSucc, Fin.Iio_last_eq_map, Finset.prod_map,
    Fin.coe_castSuccEmb, Function.comp_apply]

theorem mem_branches {S : Fin (n+1) → ℕ} {Z : Fin n → ℕ} :
    Z ∈ branches S ↔ ∀ i, S i.castSucc ≤ Z i ∧ Z i < S i.succ := by
  simp [branches, Fintype.mem_piFinset]

theorem strict_branch {S : Fin (n+1) → ℕ} {Z : Fin n → ℕ}
    (hs : StrictMono S) (hz : Z ∈ branches S) : StrictMono Z := by
  intro i j hij
  have hh : i.succ ≤ j.castSucc := Fin.le_def.mpr hij
  exact lt_of_lt_of_le ((mem_branches.mp hz) i).2
    ((hs.monotone hh).trans ((mem_branches.mp hz) j).1)

open Matrix

/-- Subtract a multiple of each preceding row, so the last column has only one entry. -/
private theorem det_step (S : Fin (n+1) → ℕ) (X : Fin (n+1) → ℝ) (hs : StrictMono S) :
    let x := X (Fin.last n)
    (Matrix.of fun i j => X j ^ S i).det =
      x ^ S 0 * (∏ j : Fin n, (x-X j.castSucc)) *
        (Matrix.of fun i j : Fin n =>
          ∑ z ∈ Finset.Ico (S i.castSucc) (S i.succ),
            X j.castSucc ^ z * x ^ (S i.succ - 1 - z)).det := by
  let x := X (Fin.last n)
  let A := Matrix.of fun i j => X j ^ S i
  let G := Matrix.of fun (i : Fin n) (j : Fin (n+1)) =>
      ∑ z ∈ Finset.Ico (S i.castSucc) (S i.succ), X j ^ z * x ^ (S i.succ - 1 - z)
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Matrix.of (Fin.cons (A 0) (fun i j => (X j-x)*G i j))
  have hd : A.det = B.det := by
    refine det_eq_of_forall_row_eq_smul_add_pred
      (fun i => x ^ (S i.succ - S i.castSucc)) (fun _ => by simp [B]) ?_
    intro i j
    simp only [B, A, G, of_apply, Fin.cons_succ]
    rw [mul_geom_sum₂_Ico _ _ (hs (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).le]
    ring
  have hm : B.submatrix Fin.succ Fin.castSucc =
      Matrix.of (fun i j => (X j.castSucc-x) * G i j.castSucc) := by
    ext i j
    simp [B]
  have hprod : (-1:ℝ)^n * (∏ j : Fin n, (X j.castSucc-x)) =
      ∏ j : Fin n, (x-X j.castSucc) := by
    rw [show (-1:ℝ)^n = ∏ _j : Fin n, (-1:ℝ) by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    ring
  have hrow : (B.submatrix Fin.succ Fin.castSucc).det =
      (∏ j : Fin n, (X j.castSucc-x)) * (Matrix.of fun i j : Fin n => G i j.castSucc).det := by
    rw [hm]
    exact det_mul_row (fun j : Fin n => X j.castSucc-x) (Matrix.of (fun i j => G i j.castSucc))
  dsimp only
  rw [hd, det_succ_column B (Fin.last n), Finset.sum_eq_single 0 _ (by simp)]
  · rw [Fin.succAbove_zero, Fin.succAbove_last, hrow,
      show B 0 (Fin.last n) = x ^ S 0 by simp [B,A,x],
      Fin.val_zero, Fin.val_last, zero_add]
    rw [← hprod]
    simp only [G, of_apply, x]
    ring
  · intro i _ hi
    obtain ⟨j,rfl⟩ := i.eq_succ_of_ne_zero hi
    simp [B,x]

private theorem det_expand (S : Fin (n+1) → ℕ) (X : Fin n → ℝ) (x : ℝ) :
    (Matrix.of fun i j : Fin n =>
        ∑ z ∈ Finset.Ico (S i.castSucc) (S i.succ), X j ^ z * x ^ (S i.succ - 1 - z)).det =
      ∑ Z ∈ branches S, x ^ (∑ i, (S i.succ - 1 - Z i)) *
        (Matrix.of fun i j => X j ^ Z i).det := by
  let f (i : Fin n) (z : ℕ) (j : Fin n) := X j ^ z * x ^ (S i.succ - 1 - z)
  have he := (detRowAlternating (n := Fin n) (R := ℝ)).toMultilinearMap.map_sum_finset
    (α := fun _ => ℕ) f (fun i => Finset.Ico (S i.castSucc) (S i.succ))
  have hs : (fun i => ∑ z ∈ Finset.Ico (S i.castSucc) (S i.succ), f i z) =
      fun i j => ∑ z ∈ Finset.Ico (S i.castSucc) (S i.succ), f i z j := by
    ext i j
    rw [Finset.sum_apply]
  rw [hs] at he
  refine he.trans (Finset.sum_congr rfl ?_)
  intro Z _
  have hf : (Matrix.of fun i j => f i (Z i) j).det =
      (∏ i, x ^ (S i.succ - 1 - Z i)) * (Matrix.of fun i j => X j ^ Z i).det := by
    simp only [f, mul_comm (X _ ^ _)]
    exact det_mul_column (fun i => x ^ (S i.succ - 1 - Z i)) (Matrix.of fun i j => X j ^ Z i)
  rw [Finset.prod_pow_eq_pow_sum] at hf
  exact hf

/-- The branching identity holds even when some of the real variables vanish or coincide. -/
theorem det_schur_all (S : Fin n → ℕ) (X : Fin n → ℝ) (hs : StrictMono S) :
    (Matrix.of fun i j => X j ^ S i).det = vand X * schur S X := by
  induction n with
  | zero => simp [vand, schur]
  | succ n ih =>
    rw [det_step S X hs, vand_succ, schur]
    have he := det_expand S (X ∘ Fin.castSucc) (X (Fin.last n))
    simp only [Function.comp_apply] at he
    rw [he, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Z hZ
    have hu := ih Z (X ∘ Fin.castSucc) (strict_branch hs hZ)
    simp only [Function.comp_apply] at hu
    rw [hu, degree, pow_add]
    ring

theorem det_schur (S : Fin n → ℕ) (X : Fin n → ℝ) (hs : StrictMono S) (_hx : ∀ i, 0 < X i) :
    (Matrix.of fun i j => X j ^ S i).det = vand X * schur S X :=
  det_schur_all S X hs

theorem degree_le {L : ℕ} {S : Fin (n+1) → ℕ} {Z : Fin n → ℕ}
    (hL : ∀ i, S i ≤ L + i.val) (hz : Z ∈ branches S) : degree S Z ≤ L := by
  have hm := mem_branches.mp hz
  have he : ∑ i : Fin n, ((S i.succ - 1 - Z i) + 1 + Z i) =
      ∑ i : Fin n, S i.succ := by
    apply Finset.sum_congr rfl
    intro i _
    have := (hm i).2
    omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at he
  have hsum : ∑ i : Fin n, S i.castSucc ≤ ∑ i, Z i :=
    Finset.sum_le_sum (fun i _ => (hm i).1)
  have he' := (Fin.sum_univ_succ S).symm.trans (Fin.sum_univ_castSucc S)
  have hlast := hL (Fin.last n)
  rw [Fin.val_last] at hlast
  unfold degree
  omega

theorem branch_le {L : ℕ} {S : Fin (n+1) → ℕ} {Z : Fin n → ℕ}
    (hL : ∀ i, S i ≤ L + i.val) (hz : Z ∈ branches S) : ∀ i, Z i ≤ L + i.val := by
  intro i
  have he := lt_of_lt_of_le ((mem_branches.mp hz) i).2 (hL i.succ)
  rw [Fin.val_succ] at he
  omega

theorem schur_pos (S : Fin n → ℕ) (X : Fin n → ℝ) (hs : StrictMono S)
    (hx : ∀ i, 0 < X i) : 0 < schur S X := by
  induction n with
  | zero => simp [schur]
  | succ n ih =>
    rw [schur]
    refine Finset.sum_pos (fun Z hz => mul_pos (pow_pos (hx _) _)
      (ih Z _ (strict_branch hs hz) (fun i => hx i.castSucc))) ?_
    exact ⟨S ∘ Fin.castSucc, mem_branches.mpr fun i => ⟨le_rfl, hs Fin.castSucc_lt_succ⟩⟩

theorem schur_le {L : ℕ} (S : Fin n → ℕ) (X Y R : Fin n → ℝ) (hs : StrictMono S)
    (hL : ∀ i, S i ≤ L + i.val) (hx : ∀ i, 0 < X i) (hy : ∀ i, 0 < Y i)
    (hr : ∀ i, 1 ≤ R i) (h : ∀ i, X i ≤ R i * Y i) :
    schur S X ≤ (∏ i, R i ^ L) * schur S Y := by
  induction n with
  | zero => simp [schur]
  | succ n ih =>
    rw [schur, schur, Finset.mul_sum, Fin.prod_univ_castSucc]
    apply Finset.sum_le_sum
    intro Z hZ
    have hu := strict_branch hs hZ
    have hpre := ih Z (X ∘ Fin.castSucc) (Y ∘ Fin.castSucc) (R ∘ Fin.castSucc)
      hu (branch_le hL hZ) (fun i => hx _) (fun i => hy _) (fun i => hr _) (fun i => h _)
    have hlast : X (Fin.last n) ^ degree S Z ≤
        R (Fin.last n) ^ L * Y (Fin.last n) ^ degree S Z := by
      refine (pow_le_pow_left₀ (hx _).le (h _) _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (hr _) (degree_le hL hZ)) (pow_pos (hy _) _).le
    have hr' : 0 ≤ R (Fin.last n) := zero_le_one.trans (hr _)
    have hy' := (hy (Fin.last n)).le
    refine (mul_le_mul hlast hpre
      (schur_pos Z _ hu (fun i => hx _)).le (by positivity)).trans_eq ?_
    simp only [Function.comp_apply]
    ring

theorem continuous_schur (S : Fin n → ℕ) : Continuous (schur S) := by
  induction n with
  | zero =>
    simp only [show schur S = fun _ => 1 by ext; simp [schur]]
    exact continuous_const
  | succ n ih =>
    change Continuous (fun X => schur S X)
    simp only [schur]
    apply continuous_finsetSum
    intro Z _
    apply Continuous.mul
    · exact (continuous_apply _).pow _
    · exact (ih Z).comp (continuous_pi fun i => continuous_apply i.castSucc)

end Alternant

end
end

section
noncomputable section

namespace Alternant
open Filter Topology
variable {n : ℕ}

private theorem v_pos {X : Fin n → ℝ} (h : StrictMono X) : 0 < vand X :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hi =>
    sub_pos.mpr (h (Finset.mem_Iio.mp hi))

private theorem v_pos_pow {S : Fin n → ℕ} {q : ℝ} (hs : StrictMono S) (hq : 1 < q) :
    0 < vand (fun i => q ^ S i) :=
  v_pos fun _ _ hij => pow_lt_pow_right₀ hq (hs hij)

private theorem v_pos_nat {S : Fin n → ℕ} (hs : StrictMono S) :
    0 < vand (fun i => (S i:ℝ)) :=
  v_pos fun _ _ hij => Nat.cast_lt.mpr (hs hij)

private def vGeom (S : Fin n → ℕ) (q : ℝ) : ℝ :=
  vand (fun i => ∑ j ∈ Finset.range (S i), q ^ j)

private theorem vGeom_one (S : Fin n → ℕ) :
    vGeom S 1 = vand (fun i => (S i:ℝ)) := by
  simp [vGeom]

private theorem vGeom_eq (S : Fin n → ℕ) (q : ℝ) :
    vand (fun i => q ^ S i) = (∏ j : Fin n, ∏ _i ∈ Finset.Iio j, (q-1)) * vGeom S q := by
  unfold vGeom vand
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_sub, mul_geom_sum, mul_geom_sum]
  ring

/-- Cancel the same vanishing factors in both Vandermondes, by geometric summation. -/
theorem tendsto_vand_ratio (S Z : Fin n → ℕ) (hz : StrictMono Z) :
    Tendsto (fun q : ℝ => vand (fun i => q ^ S i) / vand (fun i => q ^ Z i))
      (𝓝[>] 1) (𝓝 (vand (fun i => (S i:ℝ)) / vand (fun i => (Z i:ℝ)))) := by
  have hc (T : Fin n → ℕ) :
      Tendsto (vGeom T) (𝓝[>] 1) (𝓝 (vand (fun i => (T i:ℝ)))) := by
    have hh : Continuous (vGeom T) := by
      unfold vGeom vand
      fun_prop
    rw [← vGeom_one]
    exact (hh.tendsto 1).mono_left nhdsWithin_le_nhds
  apply ((hc S).div (hc Z) (v_pos_nat hz).ne').congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hc' : 0 < (∏ j : Fin n, ∏ _i ∈ Finset.Iio j, (q-1)) :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => sub_pos.mpr hq
  rw [vGeom_eq, vGeom_eq, mul_div_mul_left _ _ hc'.ne']
  rfl

private theorem transpose_powers (S Z : Fin n → ℕ) (q : ℝ)
    (hs : StrictMono S) (hz : StrictMono Z) (hq : 1 < q) :
    vand (fun i => q ^ Z i) * schur S (fun i => q ^ Z i) =
    vand (fun i => q ^ S i) * schur Z (fun i => q ^ S i) := by
  have hp := zero_lt_one.trans hq
  rw [← det_schur S _ hs (fun _ => pow_pos hp _),
    ← det_schur Z _ hz (fun _ => pow_pos hp _), ← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, ← pow_mul, mul_comm]

private theorem schur_initial (X : Fin n → ℝ) :
    schur (fun i : Fin n => i.val) X = 1 := by
  induction n with
  | zero => simp [schur]
  | succ n ih =>
    have hb : branches (fun i : Fin (n+1) => i.val) = {fun i : Fin n => i.val} := by
      ext Z
      rw [mem_branches, Finset.mem_singleton]
      simp only [Fin.val_castSucc, Fin.val_succ]
      constructor
      · intro hh
        ext i
        have := hh i
        omega
      · rintro rfl
        simp
    rw [schur, hb, Finset.sum_singleton, ih]
    simp [degree]

theorem schur_ones (S : Fin n → ℕ) (hs : StrictMono S) :
    schur S (fun _ => 1) = vand (fun i => (S i:ℝ)) / vand (fun i : Fin n => (i.val:ℝ)) := by
  have hval : StrictMono (fun i : Fin n => i.val) := fun _ _ h => h
  have hlim : Tendsto (fun q : ℝ => schur S (fun i => q ^ i.val)) (𝓝[>] 1)
      (𝓝 (schur S (fun _ => 1))) := by
    have ht : Tendsto (fun q : ℝ => fun i : Fin n => q ^ i.val) (𝓝[>] 1)
        (𝓝 (fun _ => 1)) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      have hq : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hq.pow i.val
    exact ((continuous_schur S).tendsto _).comp ht
  refine tendsto_nhds_unique_of_eventuallyEq hlim (tendsto_vand_ratio S _ hval) ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have he := transpose_powers S _ q hs hval hq
  rw [schur_initial, mul_one, mul_comm] at he
  exact (eq_div_iff (v_pos_pow hval hq).ne').mpr he

/-- For distinct variable powers, transposition lets us use the degree bound
on the other index list. The changing Schur polynomial then cancels. -/
private theorem compare_finite (S Z T : Fin n → ℕ) {q y : ℝ} {L : ℕ}
    (hs : StrictMono S) (hz : StrictMono Z) (ht : StrictMono T) (hq : 1 < q)
    (hqL : q^L = y) (hL : ∀ i, T i ≤ L + i.val) :
    schur S (fun i => q ^ T i) * (vand (fun i => q ^ Z i) / vand (fun i => q ^ S i)) ≤
      y ^ (∑ i, (S i - Z i)) * schur Z (fun i => q ^ T i) := by
  have hp := zero_lt_one.trans hq
  have hh := schur_le T (fun i => q ^ S i) (fun i => q ^ Z i)
    (fun i => q ^ (S i - Z i)) ht hL (fun _ => pow_pos hp _) (fun _ => pow_pos hp _)
    (fun _ => one_le_pow₀ hq.le) (fun i => by
      rw [← pow_add]
      exact pow_le_pow_right₀ hq.le (by omega))
  have he : (∏ i, (q ^ (S i - Z i)) ^ L) = y ^ (∑ i, (S i - Z i)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, mul_comm, pow_mul, hqL]
  rw [he] at hh
  apply (mul_le_mul_iff_right₀ (v_pos_pow ht hq)).mp
  calc
    _ = vand (fun i => q ^ Z i) * schur T (fun i => q ^ S i) := by
      rw [← mul_assoc, transpose_powers S T q hs ht hq]
      have hv := v_pos_pow hs hq
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (v_pos_pow hz hq).le
    _ = _ := by
      rw [mul_left_comm (vand (fun i => q ^ T i)), transpose_powers Z T q hz ht hq]
      ring

private theorem close_powers (X : Fin n → ℝ) (y : ℝ) (hy : 1 < y)
    (hm : Monotone X) (hx : ∀ i, X i = 1 ∨ X i = y) :
    ∃ (q : ℕ → ℝ) (T : ℕ → Fin n → ℕ),
      Tendsto q atTop (𝓝[>] 1) ∧
      Tendsto (fun L i => q L ^ T L i) atTop (𝓝 X) ∧
      ∀ L > 0, StrictMono (T L) ∧ 1 < q L ∧ q L ^ L = y ∧
        ∀ i, T L i ≤ L + i.val := by
  let q (L : ℕ) := y ^ (1 / (L:ℝ))
  let T (L : ℕ) (i : Fin n) := (if X i = 1 then 0 else L) + i.val
  have hp := zero_lt_one.trans hy
  have hlim : Tendsto q atTop (𝓝 1) := by
    have hh := ((Real.continuous_const_rpow hp.ne').tendsto 0).comp
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [q, Function.comp_def] using hh
  have hq (L : ℕ) (hL : 0 < L) : 1 < q L :=
    Real.one_lt_rpow hy (by positivity)
  have he (L : ℕ) (hL : 0 < L) : q L ^ L = y := by
    unfold q
    rw [← Real.rpow_mul_natCast hp.le, one_div, inv_mul_cancel₀ (by positivity),
      Real.rpow_one]
  refine ⟨q, T, tendsto_nhdsWithin_iff.mpr ⟨hlim, ?_⟩, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with L hL
    exact hq L hL
  · apply tendsto_pi_nhds.mpr
    intro i
    have hh : Tendsto (fun L => X i * q L ^ i.val) atTop (𝓝 (X i)) := by
      simpa using (hlim.pow i.val).const_mul (X i)
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with L hL
    unfold T
    rw [pow_add]
    by_cases h : X i = 1
    · rw [if_pos h, pow_zero, h]
    · rw [if_neg h, he L hL, (hx i).resolve_left h]
  · intro L hL
    refine ⟨?_, hq L hL, he L hL, fun i => Nat.add_le_add_right (by split <;> omega) _⟩
    intro i j hij
    apply add_lt_add_of_le_of_lt _ (show i.val < j.val from hij)
    split_ifs with hi hj hj
    · exact le_rfl
    · exact Nat.zero_le L
    · have h := hm hij.le
      rw [(hx i).resolve_left hi, hj] at h
      exact (hy.not_ge h).elim
    · exact le_rfl

/-- Comparison of normalized Schur values at the two repeated points.
Perturb both blocks by powers of the same root of y, and pass to the limit. -/
theorem schur_compare (S Z : Fin n → ℕ) (X : Fin n → ℝ) (y : ℝ)
    (hs : StrictMono S) (hz : StrictMono Z) (hy : 1 < y)
    (hm : Monotone X) (hx : ∀ i, X i = 1 ∨ X i = y) :
    schur S X * schur Z (fun _ => 1) ≤
      y ^ (∑ i, (S i - Z i)) * schur Z X * schur S (fun _ => 1) := by
  obtain ⟨q,T,hq,hX,hT⟩ := close_powers X y hy hm hx
  have hh : schur S X * (vand (fun i => (Z i:ℝ)) / vand (fun i => (S i:ℝ))) ≤
      y ^ (∑ i, (S i - Z i)) * schur Z X := by
    refine le_of_tendsto_of_tendsto
      ((((continuous_schur S).tendsto X).comp hX).mul ((tendsto_vand_ratio Z S hs).comp hq))
      ((((continuous_schur Z).tendsto X).comp hX).const_mul _) ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    obtain ⟨ht,hp,he,hb⟩ := hT L hL
    exact compare_finite S Z (T L) hs hz ht hp he hb
  rw [← mul_div_assoc, div_le_iff₀ (v_pos_nat hs)] at hh
  have hval : StrictMono (fun i : Fin n => i.val) := fun _ _ h => h
  rw [schur_ones Z hz, schur_ones S hs, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (v_pos_nat hval).le

end Alternant
end
end

section
noncomputable section

namespace Alternant
open Filter Topology

variable {n : ℕ}

private theorem vand_matrix (X : Fin n → ℝ) : vand X = (Matrix.vandermonde X).det := by
  rw [Matrix.det_vandermonde, vand]
  exact Finset.prod_comm' (by simp)

private theorem perm_inj (S : Fin n → ℕ) (X : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hs : StrictMono S) (hx : Function.Injective X) :
    schur S (X ∘ σ) = schur S X := by
  have hn : vand (X ∘ σ) ≠ 0 := by
    rw [vand_matrix, Matrix.det_vandermonde_ne_zero_iff]
    exact hx.comp σ.injective
  have hv : vand (X ∘ σ) = (σ.sign : ℝ) * vand X := by
    rw [vand_matrix, vand_matrix]
    exact Matrix.det_permute σ (Matrix.vandermonde X)
  apply mul_left_cancel₀ hn
  rw [← det_schur_all S (X ∘ σ) hs, hv, mul_assoc, ← det_schur_all S X hs]
  exact Matrix.det_permute' σ (Matrix.of fun i j => X j ^ S i)

/-- Separate coincident entries by adding a small increasing linear function. -/
theorem schur_perm_mono (S : Fin n → ℕ) (X : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hs : StrictMono S) (hx : Monotone X) : schur S (X ∘ σ) = schur S X := by
  let V (t : ℝ) (i : Fin n) := X i + t * i.val
  have hv : Tendsto V (𝓝[>] 0) (𝓝 X) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hc : Continuous (fun t : ℝ => V t i) := by unfold V; fun_prop
    simpa [V] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (hc.tendsto 0)
  have hw : Tendsto (fun t => V t ∘ σ) (𝓝[>] 0) (𝓝 (X ∘ σ)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hv (σ i)
  apply tendsto_nhds_unique_of_eventuallyEq
    (((continuous_schur S).tendsto _).comp hw) (((continuous_schur S).tendsto _).comp hv)
  refine eventually_nhdsWithin_of_forall (fun t ht => perm_inj S (V t) σ hs ?_)
  apply StrictMono.injective
  intro i j hij
  exact add_lt_add_of_le_of_lt (hx hij.le)
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) ht)

private theorem block_mono_del (k : ℕ) {y : ℝ} (hy : 1 < y) : Monotone (block k y) := by
  intro i j hij
  unfold block
  split_ifs with h₁ h₂ h₃
  · exact le_rfl
  · exact hy.le
  · exact False.elim (by omega)
  · exact le_rfl

private theorem gap_sum {M : ℕ} (S : Fin (n+1) → ℕ) (hs : StrictMono S)
    (hM : ∀ i, S i ≤ M) :
    ∑ i : Fin n, (S i.succ - S i.castSucc) ≤ M := by
  rw [Finset.sum_tsub_distrib _ (fun i _ => (hs Fin.castSucc_lt_succ).le)]
  have he := (Fin.sum_univ_succ S).symm.trans (Fin.sum_univ_castSucc S)
  have := hM (Fin.last n)
  omega

private theorem gap_two {M : ℕ} (S : Fin (n+2) → ℕ) (Z U : Fin n → ℕ)
    (hs : StrictMono S) (hM : ∀ i, S i ≤ M) (hz : ∀ i, Z i ≤ S i.succ.succ)
    (hu : ∀ i, S i.castSucc.castSucc ≤ U i) :
    ∑ i, (Z i - U i) ≤ 2*M := by
  have h₁ := gap_sum (S ∘ Fin.succ) (hs.comp Fin.strictMono_succ) (fun i => hM _)
  have h₂ := gap_sum (S ∘ Fin.castSucc) (hs.comp Fin.strictMono_castSucc) (fun i => hM _)
  rw [two_mul]
  refine le_trans ?_ (Nat.add_le_add h₁ h₂)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Function.comp_apply, Fin.castSucc_succ]
  have := hz i
  have := hu i
  omega

private theorem twice (S : Fin (n+2) → ℕ) (X : Fin (n+2) → ℝ)
    (hx : X (Fin.last n).castSucc = 1) :
    schur S X = ∑ V ∈ branches S, X (Fin.last (n+1)) ^ degree S V *
      ∑ U ∈ branches V, schur U (fun i => X i.castSucc.castSucc) := by
  rw [schur]
  apply Finset.sum_congr rfl
  intro V _
  rw [schur]
  simp [Function.comp_def, hx]

/-- Exchange the extra 1 with the first y so that two successive branches remove
one copy of each evaluation point. -/
private theorem twice_block {k : ℕ} (S : Fin (2*(k+1)) → ℕ)
    (hs : StrictMono S) {y : ℝ} (hy : 1 < y) :
    schur S (block (k+1) y) = ∑ V ∈ branches S, y ^ degree S V *
      ∑ U ∈ branches V, schur U (block k y) := by
  let a : Fin (2*k+2) := ⟨k,by omega⟩
  let b : Fin (2*k+2) := (Fin.last (2*k)).castSucc
  let σ := Equiv.swap a b
  let X : Fin (2*k+2) → ℝ := block (k+1) y ∘ σ
  have ha : X (Fin.last (2*k+1)) = y := by
    simp only [X, σ, Equiv.swap_apply_def, Function.comp_apply, block]
    unfold a b
    split_ifs <;> first | rfl | (simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at *; omega)
  have hb : X (Fin.last (2*k)).castSucc = 1 := by
    change block (k+1) y (Equiv.swap a b b) = 1
    rw [Equiv.swap_apply_right]
    simp [block,a]
  have hc : (fun i : Fin (2*k) => X i.castSucc.castSucc) = block k y := by
    funext i
    simp only [X, σ, Equiv.swap_apply_def, Function.comp_apply, block]
    unfold a b
    split_ifs <;> first | rfl | (simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at *; omega)
  rw [← schur_perm_mono S _ σ hs (block_mono_del _ hy)]
  change schur S X = _
  erw [twice (n := 2*k) S X hb, ha, hc]
  rfl

private theorem twice_one (S : Fin (n+2) → ℕ) :
    schur S (fun _ => 1) = ∑ V ∈ branches S, ∑ U ∈ branches V, schur U (fun _ => 1) := by
  simpa only [one_pow,one_mul] using twice S (fun _ => 1) rfl

private theorem deletion_aux {k M : ℕ} (S : Fin (2*(k+1)) → ℕ) (Z : Fin (2*k) → ℕ)
    (hs : StrictMono S) (hz : StrictMono Z) (hM : ∀ i, S i ≤ M)
    (hzs : ∀ i, Z i ≤ S ⟨i.val + 2, by omega⟩) {y : ℝ} (hy : 1 < y)
    (hc : ∀ U : Fin (2*k) → ℕ, StrictMono U →
      schur Z (block k y) * schur U (fun _ => 1) ≤
        y ^ (∑ i, (Z i - U i)) * schur U (block k y) * schur Z (fun _ => 1)) :
    schur Z (block k y) * schur S (fun _ => 1) ≤
      y^(2*M) * schur S (block (k+1) y) * schur Z (fun _ => 1) := by
  erw [twice_one (n := 2*k) S, twice_block S hs hy, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro V hv
  rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro U hu
  have hU := strict_branch (strict_branch hs hv) hu
  have hsize : ∑ i, (Z i - U i) ≤ 2*M :=
    gap_two S Z U hs hM hzs (fun i =>
      ((mem_branches.mp hv) i.castSucc).1.trans ((mem_branches.mp hu) i).1)
  have hlo : y ^ (∑ i, (Z i - U i)) ≤ y^(2*M) * y ^ degree S V :=
    le_trans (pow_le_pow_right₀ hy.le hsize)
      (le_mul_of_one_le_right (pow_nonneg (by linarith : 0 ≤ y) _) (one_le_pow₀ hy.le))
  have hupos : 0 < schur U (block k y) := by
    apply schur_pos _ _ hU
    intro i
    unfold block
    split <;> linarith
  exact le_trans (hc U hU) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hlo hupos.le)
    (schur_pos Z _ hz (fun _ => zero_lt_one)).le)

theorem deletion {k M : ℕ} (S : Fin (2*(k+1)) → ℕ) (Z : Fin (2*k) → ℕ)
    (hs : StrictMono S) (hz : StrictMono Z) (hM : ∀ i, S i ≤ M)
    (hzs : ∀ i, Z i ≤ S ⟨i.val + 2, by omega⟩) {y : ℝ} (hy : 1 < y) :
    schur Z (block k y) * schur S (fun _ => 1) ≤
      y^(2*M) * schur S (block (k+1) y) * schur Z (fun _ => 1) := by
  refine deletion_aux S Z hs hz hM hzs hy (fun U hu =>
    schur_compare Z U _ y hz hu hy (block_mono_del _ hy) ?_)
  intro i
  simp only [block]
  split <;> simp

end Alternant

end
end

section
noncomputable section

namespace Alternant

open Matrix Finset Filter Topology

variable {k : ℕ}

private def ordBlock (k : ℕ) : (Bool × Fin k) ≃ Fin (2*k) :=
  Equiv.ofBijective
    (fun p => ⟨if p.1 then k+p.2.val else p.2.val, by split <;> omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨a,i⟩ ⟨b,j⟩ h
      have hh := congrArg Fin.val h
      cases a <;> cases b <;> simp at hh ⊢ <;> omega
      , by simp⟩)

private theorem ord_val (p : Bool × Fin k) :
    (ordBlock k p).val = (if p.1 then k+p.2.val else p.2.val) := rfl

private def npoly (x : ℕ → ℝ) (z : ℝ) (d : ℕ) :=
  ∏ i ∈ range d, (z-x i)

private def newton (x : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d=0 then 1 else 0
  | s+1, 0 => x 0 * newton x s 0
  | s+1, d+1 => x (d+1) * newton x s (d+1) + newton x s d

private theorem newton_one (s d : ℕ) :
    newton (fun _ => 1) s d = (s.choose d : ℝ) := by
  induction s generalizing d with
  | zero => cases d <;> simp [newton]
  | succ s ih =>
    cases d with
    | zero => simp [newton, ih]
    | succ d => rw [newton,ih,ih,Nat.choose_succ_succ,Nat.cast_add,one_mul,add_comm]

private theorem newton_step (x : ℕ → ℝ) (z : ℝ) (s d : ℕ) :
    (∑ a ∈ range (d+1), npoly x z a * newton x (s+1) a) =
      z * (∑ a ∈ range (d+1), npoly x z a * newton x s a) -
        npoly x z (d+1) * newton x s d := by
  induction d with
  | zero => simp [npoly,newton]; ring
  | succ d ih =>
    rw [sum_range_succ, ih, sum_range_succ (n := d+1), newton]
    rw [show npoly x z (d+1+1) = npoly x z (d+1)*(z-x (d+1)) from prod_range_succ _ _]
    ring

private theorem newton_eval (x : ℕ → ℝ) (s : ℕ) (i : Fin k) :
    ∑ d : Fin k, npoly x (x i.val) d.val * newton x s d.val = x i.val ^ s := by
  rw [Fin.sum_univ_eq_sum_range (fun d => npoly x (x i.val) d * newton x s d)]
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    have h0 : npoly x (x i.val) (k+1) = 0 :=
      prod_eq_zero (mem_range.mpr i.isLt) (sub_self _)
    induction s with
    | zero => simp [newton, npoly]
    | succ s ih => rw [newton_step, h0, zero_mul, sub_zero, ih, pow_succ']

private theorem nprod (f : ℕ → ℝ) (j : Fin k) :
    (∏ i : Fin k, if i < j then f i.val else 1) = ∏ a ∈ range j.val, f a := by
  rw [← prod_filter]
  refine prod_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  · intro i _ l _ h
    exact Fin.ext h
  · intro i hi
    have hh := mem_range.mp hi
    exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩

private def twin (k : ℕ) (x : ℕ → ℝ) (y : ℝ) (i : Fin (2*k)) : ℝ :=
  (if ((ordBlock k).symm i).1 then y else 1) * x ((ordBlock k).symm i).2.val

private def confl (S : Fin (2*k) → ℕ) (x : ℕ → ℝ) (y : ℝ) :
    Matrix (Fin (2*k)) (Fin (2*k)) ℝ :=
  Matrix.of fun i j =>
    newton x (S j) ((ordBlock k).symm i).2.val *
      if ((ordBlock k).symm i).1 then y ^ S j else 1

private def ncMatrix (k : ℕ) (x : ℕ → ℝ) :
    Matrix (Fin (2*k)) (Fin (2*k)) ℝ :=
  Matrix.of fun i j =>
    if ((ordBlock k).symm i).1 = ((ordBlock k).symm j).1 then
      npoly x (x ((ordBlock k).symm i).2.val) ((ordBlock k).symm j).2.val
    else 0

private theorem nc_mul (S : Fin (2*k) → ℕ) (x : ℕ → ℝ) (y : ℝ) :
    ncMatrix k x * confl S x y =
      Matrix.of (fun i j => twin k x y i ^ S j) := by
  ext i j
  obtain ⟨⟨b,i⟩,rfl⟩ := (ordBlock k).surjective i
  rw [Matrix.mul_apply, ← (ordBlock k).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b
  · simp [ncMatrix,confl,twin,newton_eval]
  · simp [ncMatrix,confl,twin,← mul_assoc,← Finset.sum_mul,newton_eval,mul_pow]
    ring

private theorem nc_det (x : ℕ → ℝ) :
    (ncMatrix k x).det = (∏ j : Fin k, npoly x (x j.val) j.val)^2 := by
  rw [det_of_isLowerTriangular]
  · rw [← (ordBlock k).prod_comp, Fintype.prod_prod_type, Fintype.prod_bool]
    simp [ncMatrix, sq]
  · intro i j hij
    change i < j at hij
    obtain ⟨⟨b,i⟩,rfl⟩ := (ordBlock k).surjective i
    obtain ⟨⟨c,j⟩,rfl⟩ := (ordBlock k).surjective j
    simp only [ncMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
    split
    · rename_i h
      subst c
      rw [Fin.lt_def, ord_val,ord_val] at hij
      have hh : i.val < j.val := by cases b <;> simp at hij <;> exact hij
      exact prod_eq_zero (mem_range.mpr hh) (sub_self _)
    · rfl

private def crossing (k : ℕ) (x : ℕ → ℝ) (y : ℝ) :=
  ∏ j : Fin k, ∏ i : Fin k, (y*x j.val - x i.val)

private theorem vand_first (x : ℕ → ℝ) (y : ℝ) (j : Fin k) :
    (∏ i ∈ Iio (ordBlock k (false,j)),
      (twin k x y (ordBlock k (false,j)) - twin k x y i)) =
    npoly x (x j.val) j.val := by
  let t := ordBlock k (false,j)
  rw [show Iio t = univ.filter (· < t) by ext; simp, prod_filter, ← (ordBlock k).prod_comp,
    Fintype.prod_prod_type, Fintype.prod_bool]
  have h (i : Fin k) : ¬ordBlock k (true,i) < t := by
    dsimp [t]
    rw [Fin.lt_def, ord_val,ord_val]
    simp
    omega
  have he (i : Fin k) : ordBlock k (false,i) < t ↔ i < j := by
    dsimp [t]
    rw [Fin.lt_def, ord_val,ord_val,Fin.lt_def]; simp
  simp only [h,he,if_false,prod_const_one,one_mul,twin, Equiv.symm_apply_apply, Bool.false_eq_true]
  exact nprod (fun i => x j.val - x i) j

private theorem vand_second (x : ℕ → ℝ) (y : ℝ) (j : Fin k) :
    (∏ i ∈ Iio (ordBlock k (true,j)),
      (twin k x y (ordBlock k (true,j)) - twin k x y i)) =
    (y ^ j.val * npoly x (x j.val) j.val) * ∏ i : Fin k, (y*x j.val - x i.val) := by
  let t := ordBlock k (true,j)
  rw [show Iio t = univ.filter (· < t) by ext; simp, prod_filter, ← (ordBlock k).prod_comp,
    Fintype.prod_prod_type, Fintype.prod_bool]
  have h (i : Fin k) : ordBlock k (false,i) < t := by
    dsimp [t]
    rw [Fin.lt_def, ord_val,ord_val]
    simp
    omega
  have he (i : Fin k) : ordBlock k (true,i) < t ↔ i < j := by
    dsimp [t]
    rw [Fin.lt_def, ord_val,ord_val,Fin.lt_def]; simp
  simp only [h,he,if_true,if_false,twin, Equiv.symm_apply_apply,Bool.false_eq_true,one_mul]
  congr 1
  rw [nprod (fun i => y*x j.val-y*x i) j]
  simp only [← mul_sub, prod_mul_distrib, prod_const,card_range,npoly]

private theorem vand_twin (x : ℕ → ℝ) (y : ℝ) :
    vand (twin k x y) = (ncMatrix k x).det * (y ^ (k*(k-1)/2) * crossing k x y) := by
  rw [vand, ← (ordBlock k).prod_comp,Fintype.prod_prod_type,Fintype.prod_bool]
  simp_rw [vand_first,vand_second]
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun i => i) k,sum_range_id, nc_det, crossing]
  ring

private theorem confl_schur_aux (S : Fin (2*k) → ℕ) (x : ℕ → ℝ) (y : ℝ)
    (hs : StrictMono S) (hx : StrictMono x) :
    (confl S x y).det = y ^ (k*(k-1)/2) * crossing k x y * schur S (twin k x y) := by
  have hnc : (ncMatrix k x).det ≠ 0 := by
    rw [nc_det]
    exact pow_ne_zero _ (prod_ne_zero_iff.mpr (fun j _ =>
      prod_ne_zero_iff.mpr (fun i hi => (sub_pos.mpr (hx (mem_range.mp hi))).ne')))
  apply mul_left_cancel₀ hnc
  rw [← det_mul,nc_mul,←det_transpose]
  change (Matrix.of fun i j => twin k x y j ^ S i).det = _
  rw [det_schur_all S (twin k x y) hs, vand_twin, mul_assoc]

private def approach (h : ℝ) (i : ℕ) := 1 + h * (i:ℝ)

private theorem continuous_newton (s d : ℕ) :
    Continuous (fun h => newton (approach h) s d) := by
  induction s generalizing d with
  | zero => simp only [newton]; exact continuous_const
  | succ s ih =>
    cases d with
    | zero =>
      simp only [newton]
      exact Continuous.mul (by unfold approach; fun_prop) (ih 0)
    | succ d =>
      simp only [newton]
      exact Continuous.add (Continuous.mul (by unfold approach; fun_prop) (ih (d+1))) (ih d)

private theorem confl_schur (S : Fin (2*k) → ℕ) (y : ℝ) (hs : StrictMono S) :
    (confl S (fun _ => 1) y).det =
      y ^ (k*(k-1)/2) * (y-1)^(k*k) * schur S (block k y) := by
  let f := fun h => (confl S (approach h) y).det
  let g := fun h => y ^ (k*(k-1)/2) * crossing k (approach h) y *
    schur S (twin k (approach h) y)
  have hf : Continuous f := by
    refine Continuous.matrix_det (A := fun h => confl S (approach h) y) ?_
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_newton _ _).mul continuous_const
  have hg : Continuous g := by
    refine (continuous_const.mul ?_).mul ((continuous_schur S).comp ?_)
    · unfold crossing approach
      fun_prop
    · apply continuous_pi
      intro i
      unfold twin approach
      fun_prop
  have hfg : f =ᶠ[𝓝[>] (0:ℝ)] g := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    apply confl_schur_aux S _ y hs
    intro i j hij
    change 0 < h at hh
    exact add_lt_add_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) hh) _
  have heq : f 0 = g 0 := tendsto_nhds_unique_of_eventuallyEq
    ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((hg.tendsto 0).mono_left nhdsWithin_le_nhds) hfg
  have ht : twin k (fun _ => 1) y = block k y := by
    funext i
    obtain ⟨⟨b,i⟩,rfl⟩ := (ordBlock k).surjective i
    cases b <;> simp [twin,block,ord_val,i.isLt]
  have hc : crossing k (fun _ => 1) y = (y-1)^(k*k) := by
    simp [crossing, pow_mul]
  have ha : approach 0 = fun _ => 1 := by ext; simp [approach]
  simpa only [f,g,ha,ht,hc] using heq

/-- The confluent determinant for two equal blocks. We replace each Vandermonde
basis by its Newton basis before letting the interpolation points coalesce. -/
theorem confluent (S : Fin (2*k) → ℕ) (y : ℝ) (hs : StrictMono S) (hy : 1 < y) :
    |(matD S y).det| = y ^ (k*(k-1)/2) * (y-1)^(k*k) * schur S (block k y) := by
  let σ : Equiv.Perm (Fin (2*k)) := (ordBlock k).symm.trans (index k)
  have he : confl S (fun _ => 1) y = (matD S y).submatrix σ id := by
    ext i j
    simp [confl,matD,mat,newton_one,σ]
  have hp : 0 < schur S (block k y) := schur_pos S _ hs (fun i => by
    unfold block
    split <;> linarith)
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y-1 := by linarith
  have h := congrArg (fun z : ℝ => |z|) (confl_schur S y hs)
  rw [he,det_permute] at h
  change |_ * _| = |_| at h
  rw [abs_of_pos (by positivity : 0 < y ^ (k*(k-1)/2) * (y-1)^(k*k) * schur S (block k y))] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with ht|ht <;> simpa [ht] using h

end Alternant
end
end

section
noncomputable section
namespace Alternant
open Matrix

variable {k : ℕ}

theorem eraseTwo_card (s t : Fin (2*(k+1))) (hst : s ≠ t) :
    ((Finset.univ.erase s).erase t).card = 2*k := by
  rw [Finset.card_erase_of_mem (by simp [hst.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- The order embedding that omits the two replaced columns. -/
def eraseTwo (s t : Fin (2*(k+1))) (hst : s ≠ t) : Fin (2*k) ↪o Fin (2*(k+1)) :=
  ((Finset.univ.erase s).erase t).orderEmbOfFin (eraseTwo_card s t hst)

theorem eraseTwo_mem (s t : Fin (2*(k+1))) (hst : s ≠ t) (j : Fin (2*k)) :
    eraseTwo s t hst j ≠ t ∧ eraseTwo s t hst j ≠ s := by
  simpa only [eraseTwo,Finset.mem_erase,Finset.mem_univ,and_true] using ((Finset.univ.erase s).erase t).orderEmbOfFin_mem
    (eraseTwo_card s t hst) j

theorem eraseTwo_map (s t : Fin (2*(k+1))) (hst : s ≠ t) :
    Finset.univ.map (eraseTwo s t hst).toEmbedding = (Finset.univ.erase s).erase t :=
  Finset.map_orderEmbOfFin_univ _ _

namespace CramerAux

def rowEquiv (k : ℕ) : (Bool ⊕ Fin (2*k)) ≃ (Fin (k+1) × Bool) :=
  Equiv.ofBijective (Sum.elim (fun b => (0,b)) (fun j =>
    (((index k).symm j).2.succ, ((index k).symm j).1))) (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp; omega⟩
      rintro (a|a) (b|b) h
      · simpa using h
      · simp at h
        exact (Fin.succ_ne_zero _ h.1.symm).elim
      · simp at h
      · simp only [Sum.elim_inr, Prod.mk.injEq, Fin.succ_inj] at h
        exact congrArg Sum.inr ((index k).symm.injective (Prod.ext h.2 h.1)))

def colEquiv (s t : Fin (2*(k+1))) (hst : s ≠ t) :
    (Bool ⊕ Fin (2*k)) ≃ Fin (2*(k+1)) :=
  Equiv.ofBijective (Sum.elim (fun b => if b then t else s) (eraseTwo s t hst)) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp; omega⟩
    rintro (a|a) (b|b) h
    · cases a <;> cases b <;> simp_all [Ne.symm hst]
    · cases a
      · exact ((eraseTwo_mem s t hst b).2 h.symm).elim
      · exact ((eraseTwo_mem s t hst b).1 h.symm).elim
    · cases b
      · exact ((eraseTwo_mem s t hst a).2 h).elim
      · exact ((eraseTwo_mem s t hst a).1 h).elim
    · exact congrArg Sum.inr ((eraseTwo s t hst).injective h))

def flip (k : ℕ) : (Fin (k+1) × Bool) ≃ Fin (2*(k+1)) :=
  (Equiv.prodComm _ _).trans (index (k+1))

/-- Multiplying row d by d and adding (d-1-u) times row d-1
pulls out one factor z-u at each node z. -/
def op (k u : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Matrix.of fun i j => Fin.cases (if j=0 then (1:ℝ) else 0)
    (fun d => (if j=d.succ then (d.val:ℝ)+1 else 0) +
      (if j=d.castSucc then (d.val:ℝ)-u else 0)) i

theorem op_det (k u : ℕ) : (op k u).det = (k.factorial:ℝ) := by
  have hl : (op k u).IsLowerTriangular := by
    intro i j h
    change i < j at h
    cases i using Fin.cases with
    | zero => simp [op,ne_of_gt h]
    | succ i =>
      have h' : i.castSucc < j := lt_trans Fin.castSucc_lt_succ h
      simp [op,ne_of_gt h,ne_of_gt h']
  rw [det_of_isLowerTriangular _ hl, Fin.prod_univ_succ]
  have hdiag (i : Fin k) : op k u i.succ i.succ = ((i.val+1:ℕ):ℝ) := by
    simp [op,ne_of_gt (Fin.castSucc_lt_succ (i := i))]
  simp_rw [hdiag]
  rw [show op k u 0 0 = 1 by simp [op], one_mul, ← Nat.cast_prod,
    Fin.prod_univ_eq_prod_range (fun n => n+1), Finset.prod_range_add_one_eq_factorial]

def both (k u : ℕ) := blockDiagonal (fun _ : Bool => op k u)

theorem both_det (k u : ℕ) : (both k u).det = (k.factorial:ℝ)^2 := by
  rw [both,det_blockDiagonal,Fintype.prod_bool,op_det,sq]

theorem both_mul (u : ℕ) (M : Matrix (Fin (k+1) × Bool) (Fin (k+1) × Bool) ℝ)
    (i : Fin (k+1)) (b : Bool) (j : Fin (k+1) × Bool) :
    (both k u * M) (i,b) j = ∑ d, op k u i d * M (d,b) j := by
  rw [mul_apply, Fintype.sum_prod_type]
  cases b <;> simp [both, blockDiagonal_apply]

theorem both_zero (u : ℕ) (M : Matrix (Fin (k+1) × Bool) (Fin (k+1) × Bool) ℝ)
    (b : Bool) (j : Fin (k+1) × Bool) :
    (both k u * M) (0,b) j = M (0,b) j := by
  rw [both_mul]
  simp [op,ite_mul]

theorem both_succ (u : ℕ) (M : Matrix (Fin (k+1) × Bool) (Fin (k+1) × Bool) ℝ)
    (i : Fin k) (b : Bool) (j : Fin (k+1) × Bool) :
    (both k u * M) (i.succ,b) j = ((i.val:ℝ)+1)*M (i.succ,b) j +
      ((i.val:ℝ)-u)*M (i.castSucc,b) j := by
  rw [both_mul]
  simp [op,add_mul,ite_mul,Finset.sum_add_distrib]

theorem choose_step (z d u : ℕ) (c : ℝ) :
    ((d:ℝ)+1)*((z.choose (d+1):ℝ)*c)+((d:ℝ)-u)*((z.choose d:ℝ)*c) =
    ((z.choose d:ℝ)*c)*((z:ℝ)-u) := by
  have h := Nat.add_one_mul_choose_eq z d
  rw [Nat.choose_succ_succ'] at h
  have hh : ((z:ℝ)+1)*(z.choose d:ℝ) = ((z.choose d:ℝ)+z.choose (d+1))*((d:ℝ)+1) := by
    exact_mod_cast h
  linear_combination -c*hh

variable (S : Fin (2*(k+1)) → ℕ) (y : ℝ) (s t : Fin (2*(k+1)))

def repl := (matD S y).updateCol t
  (fun i => if ((index (k+1)).symm i).1 then matD S y i s else 0)

def swapM := (repl S y s t).submatrix (flip k) (flip k)

theorem swap_entry (i : Fin (k+1)) (b : Bool) (j : Fin (2*(k+1))) :
    swapM S y s t (i,b) ((flip k).symm j) =
    if j = t then (if b then ((S s).choose i.val : ℝ)*y^(S s) else 0) else
      ((S j).choose i.val : ℝ)*(if b then y^(S j) else 1) := by
  simp only [swapM, submatrix_apply, Equiv.apply_symm_apply, repl, updateCol_apply]
  have h : (index (k+1)).symm (flip k (i,b)) = (b,i) :=
    (index _).symm_apply_apply _
  simp only [matD,mat, submatrix_apply, of_apply, h, id_eq]
  cases b <;> simp

def transformed := both k (S s) * swapM S y s t

theorem entry_zero (b : Bool) (j : Fin (2*(k+1))) :
    transformed S y s t (0,b) ((flip k).symm j) =
    if j = t then (if b then y^(S s) else 0) else (if b then y^(S j) else 1) := by
  rw [transformed,both_zero,swap_entry]
  simp

theorem entry_succ (i : Fin k) (b : Bool) (j : Fin (2*(k+1))) :
    transformed S y s t (i.succ,b) ((flip k).symm j) =
    if j = t then 0 else
      (((S j).choose i.val : ℝ)*(if b then y^(S j) else 1)) * ((S j:ℝ) - S s) := by
  rw [transformed,both_succ,swap_entry,swap_entry]
  simp only [Fin.val_succ, Fin.val_castSucc]
  by_cases hj : j = t
  · rw [if_pos hj, if_pos hj, if_pos hj]
    cases b
    · simp
    · simpa using choose_step (S s) i.val (S s) (y^(S s))
  · simp only [if_neg hj]
    exact choose_step _ _ _ _

def top (z : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun b c => if b then z else if c then 0 else 1

theorem top_det (z : ℝ) : (top z).det = z := by
  have hl : (top z).IsLowerTriangular := by
    intro i j h
    change i < j at h
    cases i <;> cases j <;> simp_all [top]
    exact ((by decide : ¬ true < false) h).elim
  rw [det_of_isLowerTriangular _ hl, Fintype.prod_bool]
  simp [top]

variable (hst : s ≠ t)

def minorScale (hst : s ≠ t) := fun j : Fin (2*k) => (S (eraseTwo s t hst j):ℝ) - S s

def minor (hst : s ≠ t) :=
  matD (S ∘ eraseTwo s t hst) y * diagonal (minorScale S s t hst)

def cutMatrix (hst : s ≠ t) := (transformed S y s t).submatrix
  (rowEquiv k) ((colEquiv s t hst).trans (flip k).symm)

theorem cut_blocks :
    cutMatrix S y s t hst =
    fromBlocks (top (y^S s)) ((cutMatrix S y s t hst).submatrix Sum.inl Sum.inr)
      0 (minor S y s t hst) := by
  ext i j
  rcases i with b|i <;> rcases j with c|j
  · rw [fromBlocks_apply₁₁]
    change transformed S y s t (0,b) ((flip k).symm (if c then t else s)) = _
    rw [entry_zero]
    cases b <;> cases c <;> simp [top,hst]
  · rw [fromBlocks_apply₁₂]
    rfl
  · rw [fromBlocks_apply₂₁]
    change transformed S y s t (((index k).symm i).2.succ,((index k).symm i).1)
      ((flip k).symm (if c then t else s)) = 0
    rw [entry_succ]
    cases c <;> simp [hst]
  · rw [fromBlocks_apply₂₂]
    change transformed S y s t (((index k).symm i).2.succ,((index k).symm i).1)
      ((flip k).symm (eraseTwo s t hst j)) = _
    rw [entry_succ, if_neg (eraseTwo_mem s t hst j).1, minor, mul_diagonal]
    rfl

theorem cut_det :
    |(cutMatrix S y s t hst).det| = |(repl S y s t).det| * (k.factorial:ℝ)^2 := by
  rw [cutMatrix,abs_det_submatrix_equiv_equiv, transformed, det_mul, swapM,
    det_submatrix_equiv_self,both_det,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]

end CramerAux

open CramerAux in
/-- Removing the node at s and the replaced column t leaves a smaller
alternant with one gap factor for each surviving column. -/
theorem cramer_det {k : ℕ} (S : Fin (2*(k+1)) → ℕ) {y : ℝ} (hy : 1 < y)
    (s t : Fin (2*(k+1))) (hst : s ≠ t) :
    |((matD S y).updateCol t
       (fun i => if ((index (k+1)).symm i).1 then matD S y i s else 0)).det| *
       (k.factorial:ℝ)^2 =
    y^(S s) * (∏ i ∈ (Finset.univ.erase s).erase t, |(S i:ℝ) - S s|) *
      |(matD (S ∘ eraseTwo s t hst) y).det| := by
  have hp := Finset.prod_map Finset.univ (eraseTwo s t hst).toEmbedding
    (fun i => |(S i : ℝ) - S s|)
  rw [eraseTwo_map] at hp
  change |(repl S y s t).det| * (k.factorial:ℝ)^2 = _
  rw [← cut_det S y s t hst, cut_blocks, det_fromBlocks_zero₂₁, top_det,
      minor, det_mul, det_diagonal, abs_mul, abs_mul, Finset.abs_prod,
      abs_of_nonneg (pow_nonneg (show 0 ≤ y by linarith) _), hp]
  change y^S s * (|(matD (S ∘ eraseTwo s t hst) y).det| *
    ∏ j, |minorScale S s t hst j|) =
    y^S s * (∏ j, |minorScale S s t hst j|) * |(matD (S ∘ eraseTwo s t hst) y).det|
  ring

/-- No remaining node moves more than two places to the left. -/
theorem eraseTwo_val_le {k : ℕ} (s t : Fin (2*(k+1))) (hst : s ≠ t)
    (j : Fin (2*k)) : (eraseTwo s t hst j).val ≤ j.val + 2 := by
  suffices hh : ∀ a : ℕ, ∀ i : Fin (2*k), 2*k ≤ i.val+a →
      (eraseTwo s t hst i).val ≤ i.val + 2 from hh (2*k) j (by omega)
  intro a
  induction a with
  | zero => intro i hi; omega
  | succ a ih =>
    intro i hi
    by_cases h : i.val + 1 < 2*k
    · let u : Fin (2*k) := ⟨i.val + 1, h⟩
      have hu : u.val = i.val+1 := rfl
      have hl := (eraseTwo s t hst).strictMono (show i < u from Nat.lt_succ_self _)
      have := ih u (by omega)
      omega
    · omega

theorem eraseTwo_le {k : ℕ} (S : Fin (2*(k+1)) → ℕ) (hs : StrictMono S)
    (s t : Fin (2*(k+1))) (hst : s ≠ t) (i : Fin (2*k)) :
    (S ∘ eraseTwo s t hst) i ≤ S ⟨i.val + 2, by omega⟩ :=
  hs.monotone (eraseTwo_val_le s t hst i)

end Alternant
end
end

section
noncomputable section
namespace Alternant
open Finset

variable {m n : ℕ}

private def vandOn (X : Fin n → ℝ) (U : Finset (Fin n)) : ℝ :=
  ∏ j ∈ U, ∏ i ∈ U, if i < j then X j - X i else 1

private theorem vandOn_full (X : Fin n → ℝ) : vandOn X univ = vand X := by
  apply prod_congr rfl
  intro j _
  rw [← prod_filter, show univ.filter (fun i => i < j) = Iio j by ext; simp]

private theorem vandOn_map (X : Fin n → ℝ) (e : Fin m ↪o Fin n) :
    vandOn X (univ.map e.toEmbedding) = vand (X ∘ e) := by
  rw [← vandOn_full, vandOn, vandOn, prod_map]
  apply prod_congr rfl
  intro j _
  rw [prod_map]
  apply prod_congr rfl
  intro i _
  change (if e i < e j then X (e j) - X (e i) else 1) = _
  simp only [e.lt_iff_lt, Function.comp_apply]

/-- Deleting a node removes exactly one factor for each other node. -/
private theorem vandOn_erase (X : Fin n → ℝ) (h : StrictMono X)
    (U : Finset (Fin n)) (t : Fin n) (ht : t ∈ U) :
    vandOn X U = vandOn X (U.erase t) * ∏ i ∈ U.erase t, |X i - X t| := by
  let F (i j : Fin n) := if i < j then X j - X i else 1
  have E : (∏ i ∈ U, F i t) = ∏ i ∈ U.erase t, F i t := by
    rw [← prod_erase_mul _ _ ht, show F t t = 1 by simp [F], mul_one]
  change (∏ j ∈ U, ∏ i ∈ U, F i j) =
    (∏ j ∈ U.erase t, ∏ i ∈ U.erase t, F i j) * ∏ i ∈ U.erase t, |X i - X t|
  rw [← prod_erase_mul U _ ht, E, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  rw [← prod_erase_mul U _ ht, mul_assoc]
  have hne := (mem_erase.mp hj).1
  rcases hne.lt_or_gt with hjt | htj
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (h hjt))]
    simp [F, hjt, hjt.not_gt]
  · rw [abs_of_pos (sub_pos.mpr (h htj))]
    simp [F, htj, htj.not_gt]

private theorem vandTwo {k : ℕ} (X : Fin (2*(k+1)) → ℝ) (h : StrictMono X)
    (s t : Fin (2*(k+1))) (hst : s ≠ t) :
    vand X = vand (X ∘ eraseTwo s t hst) *
      (∏ i ∈ (univ.erase s).erase t, |X i - X s|) *
      (∏ i ∈ univ.erase t, |X i - X t|) := by
  rw [← vandOn_full, vandOn_erase X h univ t (mem_univ t),
    vandOn_erase X h (univ.erase t) s (by simp [hst]),
    erase_right_comm (a := t) (b := s), ← eraseTwo_map s t hst, vandOn_map]

private theorem vand_succ_id (n : ℕ) :
    vand (fun i : Fin (n+1) => (i.val:ℝ)) =
    vand (fun i : Fin n => (i.val:ℝ)) * (n.factorial:ℝ) := by
  rw [vand_succ]
  apply congrArg (fun r => vand (fun i : Fin n => (i.val:ℝ)) * r)
  calc
    (∏ j : Fin n, (((Fin.last n).val:ℝ) - j.castSucc.val)) =
        ∏ j : Fin n, (((Fin.revPerm j).val + 1:ℕ):ℝ) := by
      apply prod_congr rfl
      intro i _
      rw [Fin.val_last, Fin.val_castSucc, Fin.revPerm_apply, Fin.val_rev,
        show n - (i.val+1) + 1 = n - i.val by omega, Nat.cast_sub i.isLt.le]
    _ = _ := by
      rw [Equiv.prod_comp Fin.revPerm (fun j => ((j.val + 1 : ℕ):ℝ)), ← Nat.cast_prod,
        Fin.prod_univ_eq_prod_range (fun j => j+1), prod_range_add_one_eq_factorial]

/-- At all ones the Schur ratio for a double deletion separates into
the two incident gap products and the last two factorials. -/
theorem ones_delete {k : ℕ} (S : Fin (2*(k+1)) → ℕ) (hs : StrictMono S)
    (s t : Fin (2*(k+1))) (hst : s ≠ t) :
    schur (S ∘ eraseTwo s t hst) (fun _ => 1) *
      (∏ i ∈ (univ.erase s).erase t, |(S i:ℝ)-S s|) *
      (∏ i ∈ univ.erase t, |(S i:ℝ)-S t|) =
    schur S (fun _ => 1) * ((2*k+1).factorial:ℝ) * ((2*k).factorial:ℝ) := by
  have hv := vandTwo (fun i => (S i:ℝ)) (fun _ _ h => Nat.cast_lt.mpr (hs h)) s t hst
  simp only [Function.comp_def] at hv
  have h1 : (0:ℝ) < (2*k+1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0:ℝ) < (2*k).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have he : vand (fun i : Fin (2*(k+1)) => (i.val:ℝ)) =
      vand (fun i : Fin (2*k) => (i.val:ℝ)) *
        ((2*k).factorial:ℝ) * ((2*k+1).factorial:ℝ) := by
    rw [show 2*(k+1) = 2*k+1+1 by omega, vand_succ_id, vand_succ_id]
  rw [schur_ones _ (hs.comp (eraseTwo s t hst).strictMono), schur_ones S hs,
    he, hv, div_mul_eq_mul_div, div_mul_eq_mul_div]
  rw [← div_div, div_mul_cancel₀ _ h1.ne', ← div_div, div_mul_cancel₀ _ h2.ne']
  rfl

end Alternant
end
end

section
namespace Alternant
open Real

namespace Numeric

private lemma l₂ : 0.6931 < log 2 := by linarith only [log_two_gt_d9]
private lemma u₂ : log 2 < 0.694 := by linarith only [log_two_lt_d9]
private lemma p₂ : 0 < log 2 := by linarith only [l₂]

private lemma tangent (x : ℝ) (k : ℕ) (hx : 0 < x) :
    log x ≤ k * log 2 + x / 2^k - 1 := by
  have h := log_le_sub_one_of_pos (show 0 < x / 2^k by positivity)
  rw [log_div hx.ne' (by positivity), log_pow] at h
  linarith

-- Use log(0.4/a) ≤ 0.4/a - 1 and 0.4^3 * 2^4 ≥ 1.
private lemma ratio_log (a : ℝ) (hl : 0.4 ≤ a) (hu : a ≤ 0.45) :
    -0.925 + 2.2 * (a - 0.4) ≤ log a := by
  have ha : 0 < a := by linarith
  have h := log_le_sub_one_of_pos (show 0 < 0.4/a by positivity)
  rw [log_div (by norm_num) ha.ne'] at h
  have hx : 0.4/a ≤ 1 - 2.2*(a-0.4) := by
    rw [div_le_iff₀ ha]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have hh := log_le_log (show (0:ℝ) < 1 by norm_num)
    (show (1:ℝ) ≤ 0.4^3 * 2^4 by norm_num)
  rw [log_one, log_mul (by positivity) (by positivity), log_pow, log_pow] at hh
  norm_num at h hx hh
  linarith only [h,hx,hh,log_two_lt_d9]

private lemma lower_small (x : ℝ) (hx : 23 ≤ x) : 3.12 ≤ log x := by
  have hp : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2^9/x^2 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow, log_pow] at h
  have ht : (2:ℝ)^9/x^2 ≤ 0.98 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  norm_num at h ht
  linarith only [l₂, h, ht]

private lemma lower_large (x : ℝ) (hx : 57 ≤ x) : 4 ≤ log x := by
  have hp : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2^6/x by positivity)
  rw [log_div (by positivity) hp.ne', log_pow] at h
  have ht : (2:ℝ)^6/x ≤ 1.13 := by rw [div_le_iff₀ hp]; linarith
  norm_num at h ht
  linarith only [l₂, h, ht]

-- Writing a = m/p and L = log(m/log 2), the gap is
-- (1-a)L + log a - 2a log 2. Lower-bound L by u, then use the
-- linear estimate on log a. The resulting affine function decreases in a.
private lemma log_gap (p m u : ℝ) (hp : 0 < p) (hm : 0 < m)
    (ha : 0.4 ≤ m/p) (hb : m/p ≤ 0.45) (hu : 3 ≤ u) (hx : u ≤ log (m/log 2)) :
    0.55*u - 1.44 < log (m^2/(p*log 2)) - m/p*log (4*m/log 2) := by
  have h1 : log (m^2/(p*log 2)) = log (m/log 2) + log (m/p) := by
    rw [← log_mul (div_pos hm p₂).ne' (div_pos hm hp).ne']
    congr 1
    ring
  have h2 : log (4*m/log 2) = 2*log 2 + log (m/log 2) := by
    rw [show 4*m/log 2 = 2^2*(m/log 2) by ring,
      log_mul (by norm_num) (div_pos hm p₂).ne', log_pow]
    norm_num
  rw [h1,h2]
  have hl := ratio_log (m/p) ha hb
  nlinarith only [hl, mul_nonneg (show 0 ≤ 1-m/p by linarith) (sub_nonneg.mpr hx),
    mul_nonneg (show 0 ≤ m/p by linarith) (sub_nonneg.mpr u₂.le),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu), hb]

private lemma R_large (p m : ℝ) (hp : 100 ≤ p) (hm : 40 ≤ m) (ha : m/p ≤ 0.45) :
    m/p * log (4*m/log 2) + 0.30 ≤ 0.32 * √p := by
  have hp' : 0 < p := by linarith
  have hs : 10 ≤ √p := by nlinarith [Real.sqrt_nonneg p, Real.sq_sqrt hp'.le]
  have hl : 1 ≤ 4*m/log 2 := by rw [le_div_iff₀ p₂]; linarith [u₂]
  have hv : 4*m/log 2 ≤ 2^9 * (√p/10)^2 := by
    rw [div_le_iff₀ p₂, div_pow, Real.sq_sqrt hp'.le]
    nlinarith [(div_le_iff₀ hp').mp ha, mul_le_mul_of_nonneg_right l₂.le hp'.le]
  have ht := log_le_log (by linarith : 0 < 4*m/log 2) hv
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at ht
  norm_num at ht
  linarith only [ht,hs,u₂,log_le_sub_one_of_pos (show 0 < √p/10 by positivity),
    mul_le_mul_of_nonneg_right ha (log_nonneg hl)]

-- Bound the terms outside the leading logarithm in U plus log(3N).
private lemma overhead (p m n c : ℝ) (hm : 0 < m) (ha : m/p ≤ 0.45)
    (bounds : (120 ≤ n ∧ 37 ≤ p ∧ c = 0.13) ∨ (20 ≤ n ∧ 100 ≤ p ∧ c = 0.30)) :
    2*m*(1+1.5*log n) + 3*n*log 2 + log (3*(m*n)) < c*p*n := by
  have hp : 0 < p := by rcases bounds with h|h <;> linarith
  have hn : 1 ≤ n := by rcases bounds with h|h <;> linarith
  have hn' : 0 < n := by linarith
  have hpn : 2000 ≤ p*n := by
    rcases bounds with ⟨hl,hu,_⟩|⟨hl,hu,_⟩ <;> nlinarith
  have hm' := (div_le_iff₀ hp).mp ha
  have t := tangent (3*(m*n)) 13 (by positivity)
  norm_num at t
  have l3 : log (3*(m*n)) ≤ 0.005*p*n := by
    linarith only [t, mul_le_mul_of_nonneg_right hm' hn'.le, u₂, hpn]
  have hl := mul_le_mul_of_nonneg_right hm'
    (show 0 ≤ 1+1.5*log n by linarith [log_nonneg hn])
  have he := mul_le_mul_of_nonneg_left u₂.le hn'.le
  rcases bounds with ⟨hn₀,hp₀,rfl⟩|⟨hn₀,hp₀,rfl⟩
  · have t1 := tangent n 7 hn'
    norm_num at t1
    have l1 : 1+1.5*log n ≤ 0.069*n := by linarith only [u₂,t1,hn₀]
    linarith only [mul_le_mul_of_nonneg_left l1 hp.le, l3, hl, he,
      mul_le_mul_of_nonneg_right hp₀ hn'.le, hpn]
  · have t1 := tangent n 4 hn'
    norm_num at t1
    have l1 : 1+1.5*log n ≤ 0.278*n := by linarith only [u₂,t1,hn₀]
    linarith only [mul_le_mul_of_nonneg_left l1 hp.le, l3, hl, he,
      mul_le_mul_of_nonneg_right hp₀ hn'.le, hpn]

private lemma extra_small {m n : ℝ} (hm : 16 ≤ m) (hn : 120 ≤ n) :
    log 2/(2*n) + 2*log 2/m + 4*log 2/(m*n) + 2.4/n < 0.113 := by
  have hm' : 0 < m := by linarith
  have hn' : 0 < n := by linarith
  have h1 : log 2/(2*n) ≤ 0.003 := by rw [div_le_iff₀ (by positivity)]; linarith [u₂]
  have h2 : 2*log 2/m ≤ 0.087 := by rw [div_le_iff₀ hm']; linarith [u₂]
  have h3 : 4*log 2/(m*n) ≤ 0.0015 := by rw [div_le_iff₀ (by positivity)]; nlinarith [u₂]
  have h4 : 2.4/n ≤ 0.02 := by rw [div_le_iff₀ hn']; linarith
  linarith only [h1,h2,h3,h4]

private lemma extra_large {m n : ℝ} (hm : 40 ≤ m) (hn : 20 ≤ n) :
    log 2/(2*n) + 2*log 2/m + 4*log 2/(m*n) + 2.4/n < 0.18 := by
  have hm' : 0 < m := by linarith
  have hn' : 0 < n := by linarith
  have h1 : log 2/(2*n) ≤ 0.018 := by rw [div_le_iff₀ (by positivity)]; linarith [u₂]
  have h2 : 2*log 2/m ≤ 0.035 := by rw [div_le_iff₀ hm']; linarith [u₂]
  have h3 : 4*log 2/(m*n) ≤ 0.0035 := by rw [div_le_iff₀ (by positivity)]; nlinarith [u₂]
  have h4 : 2.4/n ≤ 0.12 := by rw [div_le_iff₀ hn']; linarith
  linarith only [h1,h2,h3,h4]

private theorem choose_numeric (p m c H : ℝ) (hp : 37 ≤ p) (hm : 16 ≤ m)
    (ha : 0.4 ≤ m/p) (hb : m/p ≤ 0.45)
    (bounds : (m ≤ 40 ∧ 512 * log 2 ≤ H ∧ c = 0.13) ∨
      (100 ≤ p ∧ p*0.65 ≤ H ∧ c = 0.30)) :
    ∃ n : ℕ, 0 < n ∧
      m*n*log (4*m/log 2) + 2*m*(1+1.5*log n) + 3*n*log 2 + log (3*(m*n)) < p*H ∧
      H/n + log 2/(2*n) + 2*log 2/m + 4*log 2/(m*n) + 2.4/n < log (m^2/(p*log 2)) := by
  let R := m/p*log (4*m/log 2) + c
  have hp' : 0 < p := by linarith
  have hm' : 0 < m := by linarith
  have hc : 0 < c := by rcases bounds with h|h <;> linarith
  have hH : 0 < H := by rcases bounds with h|h <;> linarith [l₂]
  have hl : 0 ≤ log (4*m/log 2) := by
    apply log_nonneg
    rw [le_div_iff₀ p₂]
    linarith [u₂]
  have hR : 0 < R := add_pos_of_nonneg_of_pos
    (mul_nonneg (div_pos hm' hp').le hl) hc
  let n := ⌊H/R⌋₊
  have hL : (n:ℝ)*R ≤ H := (le_div_iff₀ hR).mp (Nat.floor_le (div_pos hH hR).le)
  have hU : H < ((n:ℝ)+1)*R := (div_lt_iff₀ hR).mp (Nat.lt_floor_add_one (H/R))
  -- The floor guarantees a useful lower bound on n in both ranges.
  -- For p ≥ 100 use R² ≤ 0.16H to control the rounding error R/n.
  have window :
      (120 ≤ (n:ℝ) ∧ c = 0.13 ∧ R ≤ 2.64) ∨
      (20 ≤ (n:ℝ) ∧ 100 ≤ p ∧ c = 0.30 ∧ 40 ≤ m ∧ R ≤ 0.20*n) := by
    rcases bounds with ⟨hmu,hHl,hc'⟩ | ⟨hpl,hHl,hc'⟩
    · have hls : log (4*m/log 2) ≤ 8*log 2 := by
        have h1 : 4*m/log 2 ≤ 2^8 := by rw [div_le_iff₀ p₂]; linarith [l₂]
        have h2 := log_le_log (div_pos (by positivity) p₂) h1
        rw [log_pow] at h2
        norm_num at h2
        exact h2
      have hRs : R ≤ 2.64 := by
        unfold R
        linarith only [mul_le_mul_of_nonneg_right hb hl, hls, u₂, hc']
      have hn : 120 ≤ n := Nat.le_floor ((le_div_iff₀ hR).mpr (by
        norm_num
        linarith only [hRs, hHl, l₂]))
      exact .inl ⟨by exact_mod_cast hn, hc', hRs⟩
    · have hml : 40 ≤ m := by linarith [(le_div_iff₀ hp').mp ha]
      have hRl : R ≤ 0.32*√p := by unfold R; rw [hc']; exact R_large p m hpl hml hb
      have hs : 10 ≤ √p := by nlinarith [Real.sqrt_nonneg p, Real.sq_sqrt hp'.le]
      have hn : 20 ≤ n := Nat.le_floor ((le_div_iff₀ hR).mpr (by
        norm_num
        nlinarith only [hRl,hHl,Real.sq_sqrt hp'.le,
          mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg p)]))
      have hn' : 20 ≤ (n:ℝ) := by exact_mod_cast hn
      have hsq : R^2 ≤ 0.16 * H := by
        nlinarith only [pow_le_pow_left₀ hR.le hRl 2, hHl, hp', Real.sq_sqrt hp'.le]
      refine .inr ⟨hn',hpl,hc',hml,?_⟩
      apply le_of_mul_le_mul_right _ hR
      nlinarith only [hsq,hU,mul_le_mul_of_nonneg_right hn' hR.le,hR]
  have hn : 0 < (n:ℝ) := by rcases window with h|h <;> linarith
  refine ⟨n,by exact_mod_cast hn,?_,?_⟩
  · have ho := overhead p m n c hm' hb (by
      rcases window with h|h
      · exact .inl ⟨h.1,hp,h.2.1⟩
      · exact .inr ⟨h.1,h.2.1,h.2.2.1⟩)
    have hmain : m*n*log (4*m/log 2) + c*p*n ≤ p*H := by
      calc
        _ = p * (n*R) := by unfold R; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hL hp'.le
    linarith only [ho,hmain]
  · have hhi : H/n < R + R/n := by
      rw [div_lt_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
      linarith only [hU]
    rcases window with ⟨hn',hc',hRs⟩ | ⟨hn',_,hc',hml,hRl⟩
    · have hu : R/n ≤ 0.023 := (div_le_iff₀ hn).mpr (by linarith only [hRs,hn'])
      have hx := lower_small (m/log 2) ((le_div_iff₀ p₂).mpr (by linarith only [hm,u₂]))
      have gap := log_gap p m 3.12 hp' hm' ha hb (by norm_num) hx
      unfold R at hhi hu
      linarith only [gap,extra_small hm hn',hu,hhi,hc']
    · have hu : R/n ≤ 0.20 := (div_le_iff₀ hn).mpr hRl
      have hx := lower_large (m/log 2) ((le_div_iff₀ p₂).mpr (by linarith only [hml,u₂]))
      have gap := log_gap p m 4 hp' hm' ha hb (by norm_num) hx
      unfold R at hhi hu
      linarith only [gap,extra_large hml hn',hu,hhi,hc']

end Numeric

/-- Choose n for the perturbation estimate and the determinant estimate simultaneously. -/
theorem parameters (p : ℕ) (H : ℝ) (hp : 37 ≤ p)
    (h : (p:ℝ)*0.65 ≤ H ∨ p < 100) (h' : p < 100 → 512 * log 2 ≤ H) :
    ∃ n : ℕ,
      let m : ℕ := 2*((p+4)/5)
      let N : ℕ := m*n
      let U : ℝ := (N:ℝ)*log (4*(m:ℝ)/log 2) + 2*(m:ℝ)*(1+1.5*log n) + 3*(n:ℝ)*log 2
      0 < n ∧ U + log (3*(N:ℝ)) < p*H ∧
      H/n + log 2/(2*(n:ℝ)) + 2*log 2/m + 4*log 2/N + 2.4/n < log ((m:ℝ)^2/(p*log 2)) := by
  let m := 2*((p+4)/5)
  have hp' : (37:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hm : (16:ℝ) ≤ m := by exact_mod_cast (show 16 ≤ m by unfold m; omega)
  have ha : 0.4 ≤ (m:ℝ)/p := by
    rw [le_div_iff₀ hp0]
    have h1 : 2*(p:ℝ) ≤ 5*m := by exact_mod_cast (show 2*p ≤ 5*m by unfold m; omega)
    linarith
  have hb : (m:ℝ)/p ≤ 0.45 := by
    rw [div_le_iff₀ hp0]
    have h1 : 20*(m:ℝ) ≤ 9*p := by exact_mod_cast (show 20*m ≤ 9*p by unfold m; omega)
    linarith
  obtain ⟨n,hn,h₁,h₂⟩ := Numeric.choose_numeric p m (if p < 100 then 0.13 else 0.30)
    H hp' hm ha hb (by
      split_ifs with h100
      · exact .inl ⟨by exact_mod_cast (show m ≤ 40 by unfold m; omega),h' h100,rfl⟩
      · exact .inr ⟨by exact_mod_cast le_of_not_gt h100,h.resolve_right h100,rfl⟩)
  refine ⟨n,hn,?_,?_⟩
  · simpa only [m,Nat.cast_mul] using h₁
  · simpa only [m,Nat.cast_mul] using h₂

end Alternant
end

section
open Finset Real
namespace Alternant

variable {N p m n : ℕ}

private def extVal (S : Fin N → ℕ) (i : ℕ) : ℝ :=
  if h : i < N then (S ⟨i,h⟩ : ℝ) else 0

private lemma extVal_fin (S : Fin N → ℕ) (i : Fin N) : extVal S i.val = (S i : ℝ) := by
  simp [extVal]

/-- Group the pairs by the number of intervening indices. -/
private theorem pair_reindex (f : ℕ → ℕ → ℝ) :
    (∑ j : Fin N, ∑ i ∈ Iio j, f i.val j.val) =
      ∑ l ∈ range N, ∑ i ∈ range (N - 1 - l), f i (l+1+i) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun a _ => ⟨a.1.val - 1 - a.2.val, a.2.val⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j,i⟩ hi
    simp only [mem_sigma, mem_univ, true_and, mem_Iio, mem_range] at *
    omega
  · rintro ⟨j,i⟩ hi ⟨v,u⟩ hu e
    simp only [mem_sigma, mem_univ, true_and, mem_Iio, Sigma.mk.injEq, heq_eq_eq] at *
    have : i = u := Fin.ext e.2
    have : j = v := Fin.ext (by omega)
    simp_all
  · rintro ⟨l,i⟩ hi
    simp only [mem_sigma, mem_range] at hi
    refine ⟨⟨⟨l+1+i, by omega⟩, ⟨i, by omega⟩⟩, ?_, ?_⟩
    · simp [Fin.lt_def]
    · dsimp; rw [show l+1+i-1-i=l by omega]
  · rintro ⟨j,i⟩ hi
    simp only [mem_sigma, mem_univ, true_and, mem_Iio] at hi
    dsimp
    rw [show j.val - 1 - i.val + 1 + i.val = j.val by omega]

/-- Shifting an interval by a steps changes its sum by the difference of two sums
of length a. This also applies when the shifted intervals are disjoint. -/
private theorem dev_sum (E : ℕ → ℝ) (B : ℝ)
    (h : ∀ i j, i < N → j < N → E j - E i ≤ B) (a b : ℕ) (hab : a+b = N) :
    (∑ i ∈ range b, (E (a+i) - E i)) ≤ a * B := by
  have he : (∑ i ∈ range (a+b), E i) = ∑ i ∈ range (b+a), E i := by rw [add_comm]
  rw [sum_range_add, sum_range_add] at he
  calc
    _ = ∑ i ∈ range a, (E (b+i) - E i) := by rw [sum_sub_distrib, sum_sub_distrib]; linarith
    _ ≤ ∑ _i ∈ range a, B := by
      apply sum_le_sum
      intro i hi
      simp only [mem_range] at hi
      exact h _ _ (by omega) (by omega)
    _ = _ := by simp

private theorem scale_bounds (hm : 0 < m) (hp : 0 < p)
    (ha : (0.4 : ℝ) ≤ (m : ℝ)/p) (hb : (m : ℝ)/p ≤ 0.45) :
    1 ≤ (p : ℝ)/m ∧ (p : ℝ)/m ≤ 2.5 := by
  have pm : 0 < (m : ℝ) := by positivity
  have pp : 0 < (p : ℝ) := by positivity
  rw [le_div_iff₀ pp] at ha
  rw [div_le_iff₀ pp] at hb
  rw [le_div_iff₀ pm, div_le_iff₀ pm]
  constructor <;> linarith

private theorem scale_log (x h l : ℝ) (hx : 0 < x) (hh : 0 < h) (hl : 0 < l) :
    log (x / l) ≤ log h + (x - h*l) / (h*l) := by
  have hc := log_le_sub_one_of_pos (show 0 < x / (h*l) by positivity)
  rw [log_div hx.ne' (by positivity), log_mul hh.ne' hl.ne', ← div_self (show h*l ≠ 0 by positivity), ← sub_div] at hc
  rw [log_div hx.ne' hl.ne']
  linarith

/-- Bound the logarithm of the Vandermonde ratio by the linear mesh contribution
plus the error from the two ends of each shifted interval. -/
theorem spacing_upper (S : Fin N → ℕ) (hS : StrictMono S)
    (hN : N = m*n) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (ha : (0.4 : ℝ) ≤ (m : ℝ)/p) (hb : (m : ℝ)/p ≤ 0.45)
    (hd : ∀ i j : Fin N, |((S j : ℝ) - (p : ℝ)/m * j.val) -
      ((S i : ℝ) - (p : ℝ)/m * i.val)| ≤ (p : ℝ) - m) :
    (∑ j : Fin N, ∑ i ∈ Iio j, log (((S j : ℝ) - S i) / ((j.val : ℝ) - i.val))) ≤
      (N : ℝ)^2 / 2 * log ((p : ℝ)/m) + 0.6 * m * N := by

  let h := (p : ℝ) / m
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨hl,hu⟩ := scale_bounds hm hp ha hb
  have hnlog : 0 ≤ log h := log_nonneg hl
  have ht : 0 < N := by rw [hN]; positivity
  let E := fun i => extVal S i - h * i
  have hE (i j : ℕ) (hi : i < N) (hj : j < N) : E j - E i ≤ (p : ℝ) - m := by
    simpa [E, h, extVal, hi, hj] using
      (abs_le.mp (hd ⟨i,hi⟩ ⟨j,hj⟩)).2
  have hpv : (p : ℝ) - m ≤ 0.6 * m * h := by
    have eq : h * m = (p : ℝ) := div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) m)]
  let F := fun i j : ℕ => log ((extVal S j - extVal S i) / ((j : ℝ) - i))
  have hsum : (∑ l ∈ range N, ((N-1-l : ℕ) : ℝ)) * 2 = (N : ℝ) * (N-1) := by
    rw [sum_range_reflect (fun l : ℕ => (l : ℝ))]
    have e := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two N)
    push_cast [Nat.cast_sub (show 1 ≤ N from ht)] at e
    exact e
  have hh2 : 1 ≤ (N : ℝ) := by exact_mod_cast ht
  simp_rw [← extVal_fin S]
  change (∑ j : Fin N, ∑ i ∈ Iio j, F i.val j.val) ≤ _
  rw [pair_reindex]
  calc
    _ ≤ ∑ l ∈ range N, (((N - 1 - l : ℕ) : ℝ) * log h + 0.6 * m) := by
      apply sum_le_sum
      intro l hmem
      have lh := mem_range.mp hmem
      let a := l+1
      let b := N-1-l
      have ha' : 0 < a := by unfold a; omega
      have hab : a+b = N := by unfold a b; omega
      have hdev := dev_sum E _ hE a b hab
      calc
        _ ≤ ∑ i ∈ range b, (log h + (E (a+i) - E i) / (h * a)) := by
          apply sum_le_sum
          intro i hi
          have ib := mem_range.mp hi
          have ia : i < a+i := by omega
          have ij : a+i < N := by omega
          have hx : 0 < extVal S (a+i) - extVal S i := by
            simp only [extVal, dif_pos ij, dif_pos (ia.trans ij), sub_pos, Nat.cast_lt]
            exact hS (show (⟨i,_⟩ : Fin N) < ⟨a+i,_⟩ from ia)
          have e : E (a+i) - E i = (extVal S (a+i) - extVal S i) - h * a := by
            simp only [E, Nat.cast_add]; ring
          change F i (a+i) ≤ _
          unfold F
          rw [e, Nat.cast_add, add_sub_cancel_right]
          exact scale_log _ _ _ hx hh (by positivity)
        _ ≤ _ := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div]
          apply add_le_add (le_refl _)
          rw [div_le_iff₀ (by positivity)]
          apply hdev.trans
          convert mul_le_mul_of_nonneg_left hpv (Nat.cast_nonneg (α := ℝ) a) using 1
          ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
      change _ ≤ (N : ℝ)^2 / 2 * log h + _
      have hbound : (∑ l ∈ range N, ((N-1-l : ℕ) : ℝ)) ≤ (N : ℝ)^2/2 := by linarith
      linarith [mul_le_mul_of_nonneg_right hbound hnlog]

/-- The first m neighbors cost at most one each. Beyond m the error is bounded
by increments of a logarithm so that the total telescopes. -/
private noncomputable def gapCost (m l : ℕ) : ℝ :=
  if l < m then 1 else 1.5 * m * (log ((l : ℝ)+1) - log (l : ℝ))

private theorem sum_gapCost (hm : 0 < m) (hn : 0 < n) (r : ℕ) (hr : r ≤ m*n) :
    (∑ l ∈ range r, gapCost m l) ≤ m * (1 + 1.5 * log (n : ℝ)) := by
  have hmn : m ≤ m*n := Nat.le_mul_of_pos_right _ hn
  calc
    _ ≤ ∑ l ∈ range (m*n), gapCost m l := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hr)
      intro l _ _
      unfold gapCost
      split
      · norm_num
      · have : 0 < l := by omega
        have : log (l : ℝ) ≤ log ((l : ℝ)+1) :=
          log_le_log (by positivity) (by linarith)
        exact mul_nonneg (by positivity) (sub_nonneg.mpr this)
    _ = ∑ _l ∈ range m, (1 : ℝ) +
        ∑ l ∈ Ico m (m*n), 1.5 * m * (log (((l+1 : ℕ)) : ℝ) - log (l : ℝ)) := by
      rw [← sum_range_add_sum_Ico _ hmn]
      congr 1
      · exact sum_congr rfl fun l hl => if_pos (mem_range.mp hl)
      · apply sum_congr rfl
        intro l hl
        simp only [gapCost, if_neg (not_lt.mpr (mem_Ico.mp hl).1), Nat.cast_add, Nat.cast_one]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_range, ← mul_sum, sum_Ico_sub (fun l : ℕ => log (l : ℝ)) hmn,
        Nat.cast_mul, log_mul (by positivity) (by positivity)]
      ring

private theorem index_gap (S : Fin N → ℕ) (hS : StrictMono S)
    {i j : Fin N} (h : i < j) : j.val - i.val ≤ S j - S i := by
  suffices ∀ l : ℕ, ∀ k : Fin N, k.val = i.val + l → S i + l ≤ S k by
    have := this (j.val-i.val) j (by omega)
    omega
  intro l
  induction l with
  | zero =>
    intro k hk
    simp [Fin.ext (show k.val = i.val by omega)]
  | succ l ih =>
    intro k hk
    let u : Fin N := ⟨i.val + l, by omega⟩
    have := ih u rfl
    have := hS (show u < k by simp only [Fin.lt_def, u]; omega)
    omega

private theorem gapCost_point {l : ℕ} (hm : 0 < m)
    (h g : ℝ) (hh : 0 < h) (hh' : h ≤ 2.5) (hg : (l : ℝ)+1 ≤ g)
    (hd : h*((l : ℝ)+1) - g ≤ 1.5 * m) :
    log h + log ((l : ℝ)+1) - log g ≤ gapCost m l := by
  have lg : 0 < (l : ℝ) + 1 := by positivity
  have gp := lg.trans_le hg
  unfold gapCost
  split
  · have hh1 : log h ≤ 1 := le_of_lt ((log_lt_iff_lt_exp hh).mpr (by linarith [exp_one_gt_d9]))
    linarith [log_le_log lg hg]
  · have pl : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
    rw [← log_mul hh.ne' lg.ne', ← log_div (by positivity) gp.ne']
    calc
      _ ≤ h*((l : ℝ)+1) / g - 1 := log_le_sub_one_of_pos (by positivity)
      _ ≤ 1.5 * m / g := by
        have e := div_le_div_of_nonneg_right hd gp.le
        rw [sub_div, div_self gp.ne'] at e
        exact e
      _ ≤ 1.5 * m / ((l : ℝ)+1) := div_le_div_of_nonneg_left (by positivity) lg hg
      _ = 1.5 * m * (1 - (((l : ℝ)+1)/l)⁻¹) := by
        rw [inv_div]; field_simp; ring
      _ ≤ _ := by
        rw [← log_div lg.ne' pl.ne']
        exact mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by positivity)) (by positivity)

private theorem side_bound (hm : 0 < m) (hn : 0 < n) (r : ℕ) (hr : r ≤ m*n)
    (h : ℝ) (hh : 0 < h) (hh' : h ≤ 2.5) (G : ℕ → ℝ)
    (hg : ∀ l < r, (l : ℝ)+1 ≤ G l ∧ h*((l : ℝ)+1) - G l ≤ 1.5 * m) :
    log (r.factorial : ℝ) + r * log h - (∑ l ∈ range r, log (G l)) ≤
      m * (1 + 1.5 * log (n : ℝ)) := by
  have hf (a : ℕ) : ∑ l ∈ range a, log ((l : ℝ)+1) = log (a.factorial : ℝ) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        log_mul (by positivity) (by positivity), add_comm]
  have hs : ∑ l ∈ range r, (log h + log ((l : ℝ)+1) - log (G l)) ≤
      ∑ l ∈ range r, gapCost m l := by
    apply sum_le_sum
    intro l hl
    obtain ⟨hlg, hld⟩ := hg l (mem_range.mp hl)
    exact gapCost_point hm h (G l) hh hh' hlg hld
  rw [sum_sub_distrib, sum_add_distrib, hf, sum_const, card_range, nsmul_eq_mul, add_comm] at hs
  exact hs.trans (sum_gapCost hm hn r hr)

private theorem gap_neighbor (S : Fin N → ℕ) (hS : StrictMono S)
    (h : ℝ) (hd : ∀ i j : Fin N, |((S j : ℝ) - h * j.val) -
      ((S i : ℝ) - h * i.val)| ≤ 1.5 * m)
    (i j : Fin N) (l : ℕ) (hl : j.val = i.val + (l+1)) :
    (l : ℝ)+1 ≤ |(S j : ℝ)-S i| ∧ h*((l : ℝ)+1) - |(S j : ℝ)-S i| ≤ 1.5 * m := by
  have hij : i < j := by omega
  have hs : (S i : ℝ) < S j := by exact_mod_cast hS hij
  rw [abs_of_pos (sub_pos.mpr hs)]
  constructor
  · have := index_gap S hS hij
    have e : l+1 + S i ≤ S j := by omega
    rw [le_sub_iff_add_le]
    exact_mod_cast e
  · have he := (abs_le.mp (hd i j)).1
    rw [hl, Nat.cast_add, Nat.cast_add, Nat.cast_one] at he
    linarith

private theorem left_reindex (t : Fin N) (f : Fin N → ℝ) (g : ℕ → ℝ)
    (hf : ∀ j : Fin N, ∀ l : ℕ, t.val = j.val + (l+1) → f j = g l) :
    (∑ j ∈ Iio t, f j) = ∑ l ∈ range t.val, g l := by
  apply sum_bij (fun j _ => t.val-1-j.val)
  · intro j hj
    rw [mem_Iio] at hj
    rw [mem_range]
    omega
  · intro j hj i hi e
    rw [mem_Iio] at hj hi
    omega
  · intro l hl
    rw [mem_range] at hl
    refine ⟨⟨t.val-1-l, by omega⟩, ?_, ?_⟩
    · simp only [mem_Iio, Fin.lt_def]; omega
    · dsimp; omega
  · intro j hj
    rw [mem_Iio] at hj
    apply hf
    omega

private theorem right_reindex (t : Fin N) (f : Fin N → ℝ) (g : ℕ → ℝ)
    (hf : ∀ j : Fin N, ∀ l : ℕ, j.val = t.val + (l+1) → f j = g l) :
    (∑ j ∈ Ioi t, f j) = ∑ l ∈ range (N-1-t.val), g l := by
  apply sum_bij (fun j _ => j.val-1-t.val)
  · intro j hj
    rw [mem_Ioi] at hj
    rw [mem_range]
    omega
  · intro j hj i hi e
    rw [mem_Ioi] at hj hi
    omega
  · intro l hl
    rw [mem_range] at hl
    refine ⟨⟨t.val+(l+1), by omega⟩, ?_, ?_⟩
    · simp only [mem_Ioi, Fin.lt_def]; omega
    · dsimp; omega
  · intro j hj
    rw [mem_Ioi] at hj
    apply hf
    omega

private theorem choose_log (a b : ℕ) (hb : b ≤ a) :
    log (a.factorial : ℝ) ≤ a * log 2 + log (b.factorial : ℝ) +
      log ((a-b).factorial : ℝ) := by
  have e : (a.factorial : ℝ) = (a.choose b : ℝ) * b.factorial * (a-b).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hb).symm
  have hc : 0 < (a.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hb
  have hu : (a.choose b : ℝ) ≤ (2 : ℝ)^a := by exact_mod_cast Nat.choose_le_two_pow a b
  rw [e, log_mul (by positivity) (by positivity), log_mul hc.ne' (by positivity)]
  have he := log_le_log hc hu
  rw [log_pow] at he
  linarith

/-- Removing a single node costs at most this much in the log Vandermonde ratio. -/
theorem spacing_node (S : Fin N → ℕ) (hS : StrictMono S)
    (hN : N = m*n) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (ha : (0.4 : ℝ) ≤ (m : ℝ)/p) (hb : (m : ℝ)/p ≤ 0.45)
    (hd : ∀ i j : Fin N, |((S j : ℝ) - (p : ℝ)/m * j.val) -
      ((S i : ℝ) - (p : ℝ)/m * i.val)| ≤ (p : ℝ) - m)
    (t : Fin N) :
    log (((N-1).factorial : ℝ) / ∏ j ∈ univ.erase t, |(S j : ℝ) - S t|) ≤
      ((N : ℝ)-1) * log (2 / ((p : ℝ)/m)) + 2 * m * (1 + 1.5 * log (n : ℝ)) := by
  let h := (p : ℝ) / m
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨_,hu⟩ := scale_bounds hm hp ha hb
  have hpv : (p : ℝ) - m ≤ 1.5 * m := by
    have eq : h * m = (p : ℝ) := div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) m)]
  have he (i j : Fin N) : |((S j : ℝ) - h * j.val) -
      ((S i : ℝ) - h * i.val)| ≤ 1.5 * m := (hd i j).trans hpv
  let L := fun l : ℕ => |extVal S (t.val - 1 - l) - (S t : ℝ)|
  let R := fun l : ℕ => |extVal S (t.val + (l+1)) - (S t : ℝ)|
  have hL := side_bound hm hn t.val (by omega) h hh hu L (by
    intro l hl
    let i : Fin N := ⟨t.val-1-l, by omega⟩
    have hi : t.val = i.val + (l+1) := by dsimp [i]; omega
    have e : L l = |(S t : ℝ)-S i| := by
      unfold L
      rw [abs_sub_comm, ← extVal_fin S i]
    rw [e]
    exact gap_neighbor S hS h he i t l hi)
  have hR := side_bound hm hn (N-1-t.val) (by omega) h hh hu R (by
    intro l hl
    let i : Fin N := ⟨t.val+(l+1), by omega⟩
    have e : R l = |(S i : ℝ)-S t| := by
      unfold R
      rw [← extVal_fin S i]
    rw [e]
    exact gap_neighbor S hS h he t i l rfl)
  let f := fun j : Fin N => log |(S j : ℝ) - S t|
  have el : (∑ j ∈ Iio t, f j) = ∑ l ∈ range t.val, log (L l) := by
    apply left_reindex
    intro j l e
    unfold f L
    rw [show t.val-1-l = j.val by omega, extVal_fin]
  have er : (∑ j ∈ Ioi t, f j) = ∑ l ∈ range (N-1-t.val), log (R l) := by
    apply right_reindex
    intro j l e
    unfold f R
    rw [← e, extVal_fin]
  have hu' : univ.erase t = Iio t ∪ Ioi t := by
    ext x
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi, lt_or_lt_iff_ne]
  have d : Disjoint (Iio t) (Ioi t) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (not_lt_of_ge (mem_Iio.mp hi).le) (mem_Ioi.mp hj)
  have gne (j : Fin N) (hj : j ∈ univ.erase t) : |(S j : ℝ) - S t| ≠ 0 := by
    apply abs_ne_zero.mpr
    apply sub_ne_zero.mpr
    exact_mod_cast hS.injective.ne (mem_erase.mp hj).1
  rw [log_div (by positivity) (prod_ne_zero_iff.mpr gne), log_prod gne, hu', sum_union d]
  change log ((N-1).factorial : ℝ) - ((∑ j ∈ Iio t, f j) + ∑ j ∈ Ioi t, f j) ≤ _
  rw [el, er, log_div (by positivity) hh.ne']
  have ht := t.isLt
  have ec := choose_log (N-1) t.val (by omega)
  rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one] at ec
  rw [Nat.cast_sub (show t.val ≤ N-1 by omega), Nat.cast_sub (show 1 ≤ N by omega),
    Nat.cast_one] at hR
  change _ ≤ ((N : ℝ)-1) * (log 2 - log h) + _
  linarith

/-- Product form of the sum appearing in the upper bound. -/
theorem spacing_log_ratio (S : Fin N → ℕ) (hS : StrictMono S) :
    log ((∏ j : Fin N, ∏ i ∈ Iio j, ((S j : ℝ) - S i)) /
      (∏ j : Fin N, ∏ i ∈ Iio j, ((j.val : ℝ) - i.val))) =
    ∑ j : Fin N, ∑ i ∈ Iio j, log (((S j : ℝ) - S i) / ((j.val : ℝ) - i.val)) := by
  have hn (j i : Fin N) (hi : i ∈ Iio j) :
      ((S j : ℝ) - S i) / ((j.val : ℝ) - i.val) ≠ 0 := by
    have hij := mem_Iio.mp hi
    apply div_ne_zero <;> apply (sub_pos.mpr _).ne'
    · exact_mod_cast hS hij
    · exact_mod_cast (show i.val < j.val from hij)
  simp_rw [← prod_div_distrib]
  rw [log_prod (fun j _ => prod_ne_zero_iff.mpr (hn j))]
  exact sum_congr rfl fun j _ => log_prod (hn j)

end Alternant
end

section
namespace Alternant
open Finset Real

namespace Upper

private lemma degree_bound {N M : ℕ} (S : Fin N → ℕ) (hS : StrictMono S)
    (hM : ∀ i, S i < M) (i : Fin N) : S i ≤ M-N+i.val := by
  have move (d : ℕ) (h : i.val + d < N) : S i + d ≤ S ⟨i.val+d,h⟩ := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h' : i.val + d < N := by omega
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih h')
        (hS (show (⟨i.val+d,h'⟩:Fin N) < ⟨i.val + d.succ,h⟩ by rw [Fin.lt_def]; simp)))
  have ht : i.val + (N-1-i.val) < N := by omega
  have := (move _ ht).trans_lt (hM _)
  omega

private lemma block_prod_aux (N k d : ℕ) (hN : N = k+k) (y : ℝ) :
    (∏ i : Fin N, (if i.val < k then (1:ℝ) else y)^d) = y^(k*d) := by
  subst N
  rw [Fin.prod_univ_add]
  simp [Fin.val_castAdd, pow_mul']

private lemma schur_bound {k M : ℕ} (S : Fin (2*k) → ℕ) (hS : StrictMono S)
    (hM : ∀ i, S i < M) {y : ℝ} (hy : 1 < y) :
    log (schur S (block k y)) ≤ k*((M-2*k:ℕ):ℝ)*log y + log (schur S (fun _ => 1)) := by
  have hby (i : Fin (2*k)) : 1 ≤ block k y i := by
    unfold block
    split <;> linarith
  have hp (i : Fin (2*k)) : 0 < block k y i := zero_lt_one.trans_le (hby i)
  have ho : 0 < schur S (fun _ => 1) := schur_pos S _ hS (fun _ => zero_lt_one)
  have hc := schur_le S (block k y) (fun _ => 1) (block k y) hS
    (degree_bound S hS hM) hp (fun _ => zero_lt_one) hby (fun _ => by simp)
  have hprod : (∏ i, block k y i ^ (M-2*k)) = y^(k*(M-2*k)) :=
    block_prod_aux _ k _ (two_mul k) y
  rw [hprod] at hc
  have hlog := log_le_log (schur_pos S _ hS hp) hc
  rw [log_mul (pow_pos (zero_lt_one.trans hy) _).ne' ho.ne', log_pow, Nat.cast_mul] at hlog
  exact hlog

private lemma small_gap {y : ℝ} {p : ℕ} (hy : 1 < y) (hp : 0 < p) (hy2 : y^p = 2) :
    log (y-1) ≤ log y + log (log 2/p) := by
  have hy' := zero_lt_one.trans hy
  have h : log 2 / p = log y := by
    rw [← hy2, log_pow, mul_div_cancel_left₀ _ (by positivity)]
  have he := log_le_sub_one_of_pos (inv_pos.mpr hy')
  rw [log_inv] at he
  rw [h, ← log_mul hy'.ne' (log_pos hy).ne']
  apply log_le_log (sub_pos.mpr hy)
  have h1 := mul_le_mul_of_nonneg_left he hy'.le
  rw [mul_sub, mul_inv_cancel₀ hy'.ne', mul_one] at h1
  linarith

private lemma log_det {p n k : ℕ} (S : Fin (2*k) → ℕ) (hS : StrictMono S)
    (hN : 2*k ≤ n*p) (hp : 0 < p) (hM : ∀ i, S i < n*p)
    {y : ℝ} (hy : 1 < y) (hy2 : y^p = 2) :
    (matD S y).det ≠ 0 ∧ log |(matD S y).det| ≤
      (k:ℝ)*n*log 2 + (k:ℝ)^2*log (log 2/p) + log (schur S (fun _ => 1)) := by
  have hy' := zero_lt_one.trans hy
  have hy1 := sub_pos.mpr hy
  have hs : 0 < schur S (block k y) := schur_pos S _ hS (fun i => by
    unfold block
    split <;> linarith)
  rw [← abs_pos, confluent S y hS hy]
  refine ⟨by positivity, ?_⟩
  rw [log_mul (by positivity) hs.ne',log_mul (by positivity) (by positivity),log_pow,log_pow]
  have hl := schur_bound S hS hM hy
  have hpow : ((k*(k-1)/2:ℕ):ℝ) ≤ (k:ℝ)^2 := by
    exact_mod_cast (show k*(k-1)/2 ≤ k^2 by
      exact (Nat.div_le_self _ _).trans (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  rw [Nat.cast_sub hN, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hl
  have hp2 : (p:ℝ)*log y = log 2 := by rw [← log_pow, hy2]
  rw [Nat.cast_mul]
  linarith only [hl, mul_le_mul_of_nonneg_right hpow (log_pos hy).le,
    mul_le_mul_of_nonneg_left (small_gap hy hp hy2) (sq_nonneg (k:ℝ)),
    congrArg (fun x : ℝ => (k:ℝ)*n*x) hp2]

private lemma scale {m n k H l L : ℝ} (hm : 0 < m) (hn : 0 < n) (hk : k = m*n)
    (h : H/n + l/(2*n) + 2*l/(2*m) + 4*l/(2*k) + 2.4/n < L) :
    n*(m*m)*(l+2*H) + 2*(2*k*l + (k*n*l - k^2*L + 0.6*(2*m)*(2*k))) < 0 := by
  have hk' : 0 < k := hk ▸ mul_pos hm hn
  have hx := mul_neg_of_pos_of_neg (show 0 < 2*k^2 by positivity) (sub_neg.mpr h)
  convert! hx using 1
  rw [hk]
  field_simp
  ring

private lemma combine {p n m k : ℕ} {D T : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) (hN : 2*k = (2*m)*n)
    (hD : 0 < D) (ht : 0 < T)
    (hnum : log T/n + log 2/(2*(n:ℝ)) + 2*log 2/((2*m:ℕ):ℝ) +
      4*log 2/((2*k:ℕ):ℝ) + 2.4/n < log (((2*m:ℕ):ℝ)^2/(p*log 2)))
    (hdet : log D ≤ (k:ℝ)*n*log 2 + (k:ℝ)^2*log (log 2/p) +
      (((2*k:ℕ):ℝ)^2 / 2 * log ((p : ℝ)/((2*m:ℕ):ℝ)) + 0.6 * ((2*m:ℕ):ℝ) * ((2*k:ℕ):ℝ))) :
    (2*T^2)^(n*(m*m)) * (2^(2*k) * D)^2 < 1 := by
  have hmn : k = m*n := by rw [mul_assoc] at hN; omega
  have hk : (k:ℝ) = (m:ℝ)*n := by exact_mod_cast hmn
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  push_cast at hnum hdet
  have hc := scale (by positivity) (by positivity) hk hnum
  have hlog : log (((2:ℝ)*m)^2/(p*log 2)) =
      -(log (log 2/p) + 2*log ((p:ℝ)/(2*m))) := by
    rw [log_div (by positivity) (by positivity),log_pow,log_mul (by positivity) h₂.ne',
      log_div h₂.ne' (by positivity),log_div (by positivity) (by positivity)]
    push_cast
    ring
  rw [hlog] at hc
  rw [← log_lt_log_iff (by positivity) zero_lt_one, log_one,
    log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) hD.ne', log_pow]
  push_cast
  linarith only [hc,hdet]

end Upper

/-- The determinant is nonzero and the numerical estimate forces its square
to be too small to meet the denominator bound. -/
theorem grid_small {p m n k : ℕ} (S : Fin (2*k) → ℕ) (hS : StrictMono S)
    (hN : 2*k = (2*m)*n) (hm : 0 < m) (hn : 0 < n) (hp : 37 ≤ p)
    (ha : (0.4:ℝ) ≤ ((2*m:ℕ):ℝ)/p) (hb : ((2*m:ℕ):ℝ)/p ≤ 0.45)
    (hd : ∀ i j : Fin (2*k), |((S j : ℝ) - (p : ℝ)/((2*m:ℕ):ℝ) * j.val) -
      ((S i : ℝ) - (p : ℝ)/((2*m:ℕ):ℝ) * i.val)| ≤ (p : ℝ) - ((2*m:ℕ):ℝ))
    (hM : ∀ i, S i < n*p) {y T : ℝ} (hy : 1 < y) (hy2 : y^p = 2) (ht : 0 < T)
    (hnum : log T/n + log 2/(2*(n:ℝ)) + 2*log 2/((2*m:ℕ):ℝ) +
      4*log 2/((2*k:ℕ):ℝ) + 2.4/n < log (((2*m:ℕ):ℝ)^2/(p*log 2))) :
    (matD S y).det ≠ 0 ∧ (2*T^2)^(n*(m*m)) * (2^(2*k) * |(matD S y).det|)^2 < 1 := by
  have hp' : 0 < p := by omega
  have hupper : 2*k ≤ n*p := by
    have hm' : 2*m ≤ p := by
      have hp0 : 0 < (p:ℝ) := by positivity
      have hu := (div_le_iff₀ hp0).mp hb
      exact_mod_cast (show ((2*m:ℕ):ℝ) ≤ p by linarith only [hu,hp0])
    rw [hN,mul_comm n]
    exact Nat.mul_le_mul_right n hm'
  obtain ⟨hne,hdet⟩ := Upper.log_det S hS hupper hp' hM hy hy2
  refine ⟨hne, Upper.combine hm hn hp' hN (abs_pos.mpr hne) ht hnum ?_⟩
  apply hdet.trans
  apply add_le_add_right
  rw [schur_ones S hS]
  unfold vand
  rw [spacing_log_ratio S hS]
  exact spacing_upper S hS hN (by positivity) hn hp' ha hb hd

end Alternant
end

section
noncomputable section
namespace Alternant

open Finset

private theorem middle_bound (k : ℕ) :
    ((2*k).factorial : ℝ) ≤ 2^(2*k) * (k.factorial : ℝ)^2 := by
  have he := Nat.choose_mul_factorial_mul_factorial (n := 2*k) (k := k) (by omega)
  rw [show 2*k-k=k by omega, mul_assoc, ← sq] at he
  rw [← he]
  exact_mod_cast Nat.mul_le_mul_right (k.factorial^2) (Nat.choose_le_two_pow (2*k) k)

private theorem off_power {k M p u : ℕ} (hu : u ≤ M) {y : ℝ}
    (hy : 1 < y) (hy2 : y^p = 2) :
    y^u * y^(k*(k-1)/2) * y^(2*M) * (y-1)^(k*k) ≤
      y^(3*M) * y^((k+1)*(k+1-1)/2) *
        (((p:ℝ)/Real.log 2)^(2*k+1) * (y-1)^((k+1)*(k+1))) := by
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y-1 := by linarith
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.log 2 = p * Real.log y := by rw [← Real.log_pow,hy2]
  have hl : 1 ≤ ((p:ℝ)/Real.log 2)*(y-1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL, one_mul]
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy0) (by positivity)
  have he' : (y-1)^(k*k) ≤
      ((p:ℝ)/Real.log 2)^(2*k+1) * (y-1)^((k+1)*(k+1)) := by
    rw [show (k+1)*(k+1) = 2*k+1+k*k by ring,pow_add (y-1), ← mul_assoc, ← mul_pow]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl)
  have ht : k*(k-1)/2 ≤ (k+1)*(k+1-1)/2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  apply mul_le_mul _ he' (by positivity) (by positivity)
  rw [← pow_add, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ hy.le (by omega)

private theorem off_schur_aux {ds dt z u Z U H a b : ℝ}
    (hu : 0 < u) (hs : 0 ≤ ds) (ht : 0 ≤ dt)
    (hy : Z * u ≤ H * U * z) (he : z * ds * dt = u * a * b) :
    ds * Z * dt ≤ H * U * a * b := by
  apply le_of_mul_le_mul_right _ hu
  calc
    _ = Z * u * (ds*dt) := by ring
    _ ≤ H * U * z * (ds*dt) := mul_le_mul_of_nonneg_right hy (mul_nonneg hs ht)
    _ = H * U * (z*ds*dt) := by ring
    _ = _ := by rw [he]; ring

private theorem off_combine {c d f a b ds dt Y Z W X H R T U L : ℝ}
    (hdt : 0 < dt) (hf : 0 < f) (hy : 0 ≤ Y) (hz : 0 ≤ W) (hx : 0 ≤ X)
    (hu : 0 ≤ U) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ R) (hd : 0 ≤ d)
    (hcr : c * f^2 = Y * ds * (W * X * Z)) (hdet : d = T * U)
    (hs : ds * Z * dt ≤ H * U * a * b)
    (hpow : Y * W * H * X ≤ R * T) (hfac : b ≤ L * f^2) :
    c ≤ (a/dt * L * R) * d := by
  apply le_of_mul_le_mul_right _ (show 0 < f^2 * dt by positivity)
  rw [← mul_assoc c, hcr]
  calc
    _ = (Y * W * X) * (ds * Z * dt) := by ring
    _ ≤ (Y * W * X) * (H * U * a * b) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (Y * W * H * X) * (U * a * b) := by ring
    _ ≤ (R * T) * (U * a * b) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = R * d * a * b := by rw [hdet]; ring
    _ ≤ R * d * a * (L * f^2) := by
      exact mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = _ := by field_simp

/-- The off-diagonal Cramer determinants for an arbitrary integral node set. -/
theorem off_bound {k M p : ℕ} (S : Fin (2*(k+1)) → ℕ) (hs : StrictMono S)
    (hM : ∀ i, S i ≤ M) {y : ℝ} (hy : 1 < y) (hy2 : y^p = 2)
    (s t : Fin (2*(k+1))) (hst : s ≠ t) :
    |((matD S y).updateCol t
       (fun i => if ((index _).symm i).1 then matD S y i s else 0)).det| ≤
      ((((2*k+1).factorial:ℝ) / (∏ i ∈ Finset.univ.erase t, |(S i:ℝ)-S t|)) *
      2^(2*k) * ((p:ℝ)/Real.log 2)^(2*k+1) * y^(3*M)) * |(matD S y).det| := by
  let Z := S ∘ eraseTwo s t hst
  have hz : StrictMono Z := hs.comp (eraseTwo s t hst).strictMono
  have hdt : 0 < ∏ i ∈ univ.erase t, |(S i:ℝ)-S t| := by
    refine prod_pos fun i hi => abs_pos.mpr (sub_ne_zero.mpr ?_)
    exact_mod_cast hs.injective.ne (mem_erase.mp hi).1
  have hds : 0 ≤ ∏ i ∈ (univ.erase s).erase t, |(S i:ℝ)-S s| :=
    prod_nonneg (fun _ _ => abs_nonneg _)
  have hsch := off_schur_aux (schur_pos S _ hs (fun _ => zero_lt_one)) hds hdt.le
    (deletion S Z hs hz hM (eraseTwo_le S hs s t hst) hy) (ones_delete S hs s t hst)
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y-1 := by linarith
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hU : 0 < schur S (block (k+1) y) := schur_pos S _ hs (by
    intro i
    unfold block
    split <;> linarith)
  have hf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow := off_power (k := k) (hM s) hy hy2
  rw [show y^(3*M) * y^((k+1)*(k+1-1)/2) * (((p:ℝ)/Real.log 2)^(2*k+1) * (y-1)^((k+1)*(k+1))) =
      (((p:ℝ)/Real.log 2)^(2*k+1) * y^(3*M)) *
        (y^((k+1)*(k+1-1)/2) * (y-1)^((k+1)*(k+1))) by ring] at hpow
  have hcr := cramer_det S hy s t hst
  rw [confluent Z y hz hy] at hcr
  rw [mul_assoc (_ * (2:ℝ)^(2*k)) (((p:ℝ)/Real.log 2)^(2*k+1)) (y^(3*M))]
  refine off_combine hdt hf ?_ ?_ ?_ hU.le ?_ ?_ ?_ (abs_nonneg _) hcr
    (confluent S y hs hy) hsch hpow (middle_bound k) <;> positivity

end Alternant
end
end

section
namespace Alternant
open Finset Real

/-- Combine the spacing estimate with the powers in the off-diagonal minor.
Here r is the number of nodes minus two and w is the width of one block. -/
private theorem off_factor {r p w n : ℕ} (hp : 0 < p) (hw : 0 < w)
    {F : ℝ} (hF : 0 < F)
    (hf : log F ≤ (((r+2 : ℕ) : ℝ)-1) * log (2 / ((p : ℝ)/w)) +
      2 * w * (1 + 1.5 * log (n : ℝ))) :
    F * 2^r * ((p : ℝ)/log 2)^(r+1) * 2^(3*n) ≤
      exp (((r+2 : ℕ) : ℝ) * log (4 * (w : ℝ)/log 2) +
        2 * w * (1 + 1.5 * log (n : ℝ)) + 3 * n * log 2) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hw1 : 1 ≤ (w : ℝ) := by exact_mod_cast hw
  have hpos : 0 ≤ log (4 * (w : ℝ)/log 2) := by
    apply log_nonneg
    rw [le_div_iff₀ hl]
    linarith only [hw1, log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have he : log (2 / ((p : ℝ)/w)) + log 2 + log ((p : ℝ)/log 2) =
      log (4 * (w : ℝ)/log 2) := by
    rw [← log_mul (by positivity) (by positivity), ← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul hF.ne' (by positivity),
    log_pow, log_pow, log_pow]
  push_cast at hf ⊢
  linarith only [hf, hpos, hl, congrArg (fun x : ℝ => ((r : ℝ)+1) * x) he]

/-- Every off-diagonal column replacement has exponential cost bounded
by the quantity used in the perturbation criterion. -/
theorem grid_off {p m n k : ℕ} (S : Fin (2*k) → ℕ) (hS : StrictMono S)
    (hN : 2*k = (2*m)*n) (hm : 0 < m) (hn : 0 < n) (hp : 37 ≤ p)
    (ha : (0.4:ℝ) ≤ ((2*m:ℕ):ℝ)/p) (hb : ((2*m:ℕ):ℝ)/p ≤ 0.45)
    (hd : ∀ i j : Fin (2*k), |((S j : ℝ) - (p : ℝ)/((2*m:ℕ):ℝ) * j.val) -
      ((S i : ℝ) - (p : ℝ)/((2*m:ℕ):ℝ) * i.val)| ≤ (p : ℝ) - ((2*m:ℕ):ℝ))
    (hM : ∀ i, S i < n*p) {y : ℝ} (hy : 1 < y) (hy2 : y^p = 2)
    (s t : Fin (2*k)) (hst : s ≠ t) :
    |((matD S y).updateCol t (fun i => if ((index _).symm i).1 then matD S y i s else 0)).det| ≤
      exp (((2*k:ℕ):ℝ)*log (4*((2*m:ℕ):ℝ)/log 2) +
        2*((2*m:ℕ):ℝ)*(1+1.5*log n) + 3*(n:ℝ)*log 2) * |(matD S y).det| := by
  cases k with
  | zero => exact Fin.elim0 s
  | succ k =>
    have hp0 : 0 < p := by omega
    have hm2 : 0 < 2*m := by positivity
    have hcard : ((2*(k+1):ℕ) : ℝ) = ((2*k+2:ℕ) : ℝ) := by
      exact_mod_cast (show 2*(k+1) = 2*k+2 by omega)
    have hf := spacing_node S hS hN hm2 hn hp0 ha hb hd t
    rw [show 2*(k+1) - 1 = 2*k+1 by omega, hcard] at hf
    have hprod : 0 < ∏ i ∈ univ.erase t, |(S i:ℝ)-S t| := by
      apply prod_pos
      intro i hi
      apply abs_pos.mpr
      apply sub_ne_zero.mpr
      exact_mod_cast hS.injective.ne (mem_erase.mp hi).1
    have hfac := off_factor (r := 2*k) (n := n) hp0 hm2 (by positivity) hf
    have ho := off_bound (M := n*p) S hS (fun i => (hM i).le) hy hy2 s t hst
    rw [show 3 * (n*p) = p * (3*n) by ring, pow_mul y, hy2] at ho
    apply ho.trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [hcard]
    exact hfac

end Alternant
end

section
noncomputable section
namespace Alternant
open Finset
variable {p w n m k : ℕ}

theorem mono_gap {u : Fin w → ℕ} (h : StrictMono u) {i j : Fin w} (hij : i ≤ j) :
    u i + j.val ≤ u j + i.val := by
  obtain ⟨i,hi⟩ := i
  obtain ⟨j,hj⟩ := j
  change i ≤ j at hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have hj' : j < w := by omega
    have := h (show (⟨j,hj'⟩ : Fin w) < ⟨j+1,hj⟩ from Nat.lt_succ_self _)
    have ht := ih hj'
    simp only at ht ⊢
    omega

private theorem residue_deviation {u : Fin w → ℕ} (hu : StrictMono u)
    (hlt : ∀ i, u i < p) (hwp : w ≤ p) (i j : Fin w) :
    |((u j:ℝ) - p/(w:ℝ)*j.val) - ((u i:ℝ) - p/(w:ℝ)*i.val)| ≤ (p:ℝ)-w := by
  have hw : 0 < (w : ℝ) := by exact_mod_cast i.pos
  have hwp' : (w:ℝ) ≤ p := by exact_mod_cast hwp
  have step (a b : Fin w) (hab : a ≤ b) :
      |((u b:ℝ) - p/(w:ℝ)*b.val) - ((u a:ℝ) - p/(w:ℝ)*a.val)| ≤ (p:ℝ)-w := by
    have lower : (u a:ℝ) + b.val ≤ u b + (a.val:ℝ) := by exact_mod_cast mono_gap hu hab
    have upper : (u b:ℝ) + a.val + w ≤ u a + (b.val:ℝ) + p := by
      have hg := mono_gap hu (show (⟨0,a.pos⟩ : Fin w) ≤ a by simp [Fin.le_def])
      have hh := mono_gap hu (show b ≤ (⟨w-1,by omega⟩ : Fin w) by simp [Fin.le_def]; omega)
      have := hlt (⟨w-1,by omega⟩ : Fin w)
      simp only at hg hh
      exact_mod_cast (show u b + a.val + w ≤ u a + b.val + p by omega)
    have hab' : (a.val:ℝ) ≤ b.val := by exact_mod_cast Fin.val_le_of_le hab
    have hb' : (b.val:ℝ) < w := by exact_mod_cast b.isLt
    have hp : (1:ℝ) ≤ p/(w:ℝ) := (one_le_div hw).mpr hwp'
    have hgap := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hab')
    have hgap' := mul_nonneg (sub_nonneg.mpr hp)
      (sub_nonneg.mpr (show (b.val:ℝ) - a.val ≤ w by exact (sub_le_self _ (Nat.cast_nonneg _)).trans hb'.le))
    rw [abs_le]
    constructor <;> linarith [div_mul_cancel₀ (p:ℝ) hw.ne']
  rcases le_total i j with hij|hji
  · exact step i j hij
  · rw [abs_sub_comm]; exact step j i hji

private theorem sort_residues (hp : p.Prime) (hp4 : 4 < p) (hw : w < p) :
    ∃ (u : Fin w → ℕ) (e : Fin w ≃ Fin w), StrictMono u ∧
       (∀ i, u i < p) ∧ (∀ i, u (e i) = 4*i.val%p) := by
  let f (i : Fin w) := 4*i.val%p
  have hf : Function.Injective f := by
    intro i j h
    have hc := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ 4 from
      fun d => (not_le_of_gt hp4) (Nat.le_of_dvd (by decide) d))
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hc
      (show 4*i.val ≡ 4*j.val [MOD p] from h)).eq_of_lt_of_lt (by omega) (by omega))
  let T := univ.image f
  have hT : T.card = w := by simp [T, card_image_of_injective _ hf]
  let g : Fin w ≃ ↥T := Equiv.ofBijective
    (fun i => (⟨f i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩ : ↥T))
    (by
      constructor
      · exact fun _ _ h => hf (congrArg Subtype.val h)
      · intro x
        obtain ⟨i,_,hi⟩ := mem_image.mp x.property
        exact ⟨i,Subtype.ext hi⟩)
  refine ⟨T.orderEmbOfFin hT,g.trans (T.orderIsoOfFin hT).toEquiv.symm,
    (T.orderEmbOfFin hT).strictMono,?_,?_⟩
  · intro i
    obtain ⟨j,_,hj⟩ := mem_image.mp (T.orderEmbOfFin_mem hT i)
    rw [← hj]
    exact Nat.mod_lt _ hp.pos
  · intro i
    exact congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply (g i))

abbrev PairIx (m n : ℕ) := Bool × Fin n × Fin m

def residueIx (x : PairIx m n) : ℕ := if x.1 then m + x.2.2.val else x.2.2.val

def node (p : ℕ) (x : PairIx m n) := x.2.1.val * p + 4 * residueIx x % p

private def pairs (m n : ℕ) : PairIx m n ≃ (Fin n × Fin (2*m)) :=
  Equiv.ofBijective (fun x => (x.2.1, ⟨residueIx x, by unfold residueIx; split <;> omega⟩))
    (by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      constructor
      · rintro ⟨a,i,j⟩ ⟨b,i',j'⟩ h
        cases a <;> cases b <;> simp [residueIx, Fin.ext_iff] at h ⊢ <;> omega
      · simp; ring)

private def layout (m n : ℕ) : Fin n × Fin (2*m) ≃ Fin (2*(n*m)) :=
  finProdFinEquiv.trans (finCongr (by ring))

private theorem layout_val (x : Fin n × Fin (2*m)) :
    (layout m n x).val = x.2.val + (2*m) * x.1.val := by
  simp [layout, finProdFinEquiv_apply_val]

theorem sorted (hp : p.Prime) (hp4 : 4 < p) (hm : 0 < m) (hm2 : 2*m < p) (n : ℕ) :
    ∃ (S : Fin (2*(n*m)) → ℕ) (c : PairIx m n ≃ Fin (2*(n*m))), StrictMono S ∧
      (∀ i, S i < n*p) ∧ (∀ i j,
        |((S j:ℝ) - p/((2*m:ℕ):ℝ)*j.val) - ((S i:ℝ) - p/((2*m:ℕ):ℝ)*i.val)| ≤
          (p:ℝ) - (2*m:ℕ)) ∧ ∀ x, S (c x) = node p x := by
  obtain ⟨u,e,hu,hu',he⟩ := sort_residues hp hp4 hm2
  let S (i : Fin (2*(n*m))) :=
    let x := (layout m n).symm i
    x.1.val * p + u x.2
  have hs (x : Fin n × Fin (2*m)) : S (layout m n x) = x.1.val * p + u x.2 := by
    simp [S]
  let c := (pairs m n).trans ((Equiv.prodCongr (Equiv.refl _) e).trans (layout m n))
  have gap (a b : ℕ) (h : a < b) (j : Fin (2*m)) : a*p + u j < b*p := by
    have := Nat.mul_le_mul_right p (show a+1 ≤ b from h)
    rw [add_mul, one_mul] at this
    exact lt_of_lt_of_le (Nat.add_lt_add_left (hu' j) _) this
  refine ⟨S, c, ?_, ?_, ?_, ?_⟩
  · intro i j
    obtain ⟨x,rfl⟩ := (layout m n).surjective i
    obtain ⟨z,rfl⟩ := (layout m n).surjective j
    rw [hs, hs, Fin.lt_def, layout_val, layout_val]
    intro h
    rcases lt_trichotomy x.1 z.1 with hlt | heq | hgt
    · exact lt_of_lt_of_le (gap _ _ hlt x.2) (Nat.le_add_right _ _)
    · rw [heq] at h ⊢
      exact Nat.add_lt_add_left (hu (show x.2 < z.2 by omega)) _
    · have h' := Nat.mul_le_mul_left (2*m) (show z.1.val+1 ≤ x.1.val from hgt)
      rw [mul_add,mul_one] at h'
      omega
  · intro i
    obtain ⟨x,rfl⟩ := (layout m n).surjective i
    rw [hs]
    exact gap _ _ x.1.isLt x.2
  · have step (x : Fin n × Fin (2*m)) :
        (S (layout m n x) : ℝ) - p/((2*m:ℕ):ℝ)*(layout m n x).val =
        (u x.2:ℝ) - p/((2*m:ℕ):ℝ)*x.2.val := by
      rw [hs, layout_val]
      push_cast
      field_simp
      ring
    intro i j
    obtain ⟨x,rfl⟩ := (layout m n).surjective i
    obtain ⟨z,rfl⟩ := (layout m n).surjective j
    rw [step, step]
    exact residue_deviation hu hu' hm2.le _ _
  · intro x
    change S (layout m n ((pairs m n x).1, e (pairs m n x).2)) = _
    rw [hs]
    simp only [he]
    rfl

private def geomGrid (p m n : ℕ) (y : ℝ) : Matrix (PairIx m n) (PairIx m n) ℝ :=
  Matrix.of fun i j =>
    (((node p j).choose (i.2.1.val*m + i.2.2.val)) : ℝ) * if i.1 then y ^ node p j else 1

private def rows (m n : ℕ) : PairIx m n ≃ Fin (2*(n*m)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans (index (n*m))

private theorem reorder (S : Fin (2*(n*m)) → ℕ) (c : PairIx m n ≃ Fin (2*(n*m)))
    (hs : ∀ x, S (c x) = node p x) (y : ℝ) :
    (matD S y).submatrix (rows m n) c = geomGrid p m n y := by
  ext i j
  simp [matD,mat,geomGrid,rows,hs,finProdFinEquiv_apply_val,Nat.mul_comm m,Nat.add_comm]

private theorem reorder_col (S : Fin (2*(n*m)) → ℕ) (c : PairIx m n ≃ Fin (2*(n*m)))
    (hs : ∀ x, S (c x) = node p x) (y : ℝ) (s t : PairIx m n) :
    ((matD S y).updateCol (c t)
      (fun i => if ((index _).symm i).1 then matD S y i (c s) else 0)).submatrix (rows m n) c =
    (geomGrid p m n y).updateCol t (fun i => if i.1 then geomGrid p m n y i s else 0) := by
  rw [← reorder S c hs]
  ext i j
  by_cases hj : j = t
  · subst j
    simp [rows]
  · simp [hj]

theorem grid_exists (hp : p.Prime) (hp4 : 4 < p) (m n : ℕ) (B T y : ℝ) (hm : 0 < m)
    (hm2 : 2*m < p)
    (h : ∀ S : Fin (2*(n*m)) → ℕ, StrictMono S → (∀ i, S i < n*p) →
        (∀ i j, |((S j:ℝ) - p/((2*m:ℕ):ℝ)*j.val) - ((S i:ℝ) - p/((2*m:ℕ):ℝ)*i.val)| ≤
          (p:ℝ) - (2*m:ℕ)) →
        (matD S y).det ≠ 0 ∧
        (2*T^2)^(n*(m*m)) * (2^(2*(n*m)) * |(matD S y).det|)^2 < 1 ∧
        ∀ s t, s ≠ t → |((matD S y).updateCol t (fun i =>
          if ((index _).symm i).1 then matD S y i s else 0)).det| ≤ B * |(matD S y).det|) :
    let M := geomGrid p m n y
    M.det ≠ 0 ∧
    (2*T^2)^(n*(m*m)) * (2^(2*n*m) * |M.det|)^2 < 1 ∧
    ∀ i j, i ≠ j →
      |(M.updateCol i (fun k => if k.1 then M k j else 0)).det| ≤ B * |M.det| := by
  obtain ⟨S,c,hs,hb,hd,hc⟩ := sorted hp hp4 hm hm2 n
  obtain ⟨hne,hsm,hoff⟩ := h S hs hb hd
  have he := Matrix.abs_det_submatrix_equiv_equiv (rows m n) c (matD S y)
  rw [reorder S c hc] at he
  dsimp only
  refine ⟨fun hz => hne (abs_eq_zero.mp (he.symm.trans (by rw [hz, abs_zero]))), ?_, ?_⟩
  · rwa [he, Nat.mul_assoc 2 n m]
  · intro i j hij
    rw [he, ← reorder_col S c hc, Matrix.abs_det_submatrix_equiv_equiv]
    exact hoff _ _ (c.injective.ne hij.symm)

end Alternant
end
end

section
namespace Alternant
open Real

private theorem numeric_height {p : ℕ} {T : ℝ} (ht : 2^(p-5) ≤ T) :
    (p:ℝ)*0.65 ≤ log T ∨ p < 100 := by
  rcases lt_or_ge p 100 with h|h
  · exact Or.inr h
  left
  have he := log_le_log (by positivity) ht
  rw [log_pow, Nat.cast_sub (by omega : 5 ≤ p)] at he
  have hp' : (100:ℝ) ≤ p := by exact_mod_cast h
  norm_num at he
  linarith only [he, hp', mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (show (0:ℝ) ≤ p-5 by linarith only [hp'])]

private theorem budget {p m n : ℕ} {T : ℝ} (hm : 0 < m) (hn : 0 < n) (ht : 0 < T)
    (U : ℝ)
    (hu : U = ((2*m*n:ℕ):ℝ)*log (4*((2*m:ℕ):ℝ)/log 2) +
      2*((2*m:ℕ):ℝ)*(1+1.5*log n) + 3*(n:ℝ)*log 2)
    (hb : U + log (3*((2*m*n:ℕ):ℝ)) < p*log T) :
    1 ≤ exp U ∧ 3*(2*n*m:ℝ)*exp U < T^p := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  constructor
  · apply one_le_exp_iff.mpr
    have hl : 0 ≤ log (4*((2*m:ℕ):ℝ)/log 2) := by
      apply log_nonneg
      rw [le_div_iff₀ hlog]
      have h : (1:ℝ) ≤ ((2*m:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*m by omega)
      linarith only [h, log_two_lt_d9]
    have hn' : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
    rw [hu]
    positivity
  · apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (exp_pos U).ne', log_exp, log_pow,
      show 2*(n:ℝ)*m = ((2*m*n:ℕ):ℝ) by push_cast; ring, add_comm]
    exact hb

theorem combined {p : ℕ} (hp : 37 ≤ p) {T y : ℝ} (ht : 2^(p-5) ≤ T)
    (ht' : p < 100 → 2^512 < T) (hy : 1 < y) (hy2 : y^p = 2) :
    ∃ (m n : ℕ) (B : ℝ), 0 < m ∧ 0 < n ∧ 2*m < p ∧ 1 ≤ B ∧
      3 * (2*n*m : ℝ) * B < T^p ∧
      ∀ S : Fin (2*(n*m)) → ℕ, StrictMono S → (∀ i, S i < n*p) →
        (∀ i j, |((S j:ℝ) - p/((2*m:ℕ):ℝ)*j.val) -
          ((S i:ℝ) - p/((2*m:ℕ):ℝ)*i.val)| ≤ (p:ℝ) - (2*m:ℕ)) →
        (matD S y).det ≠ 0 ∧
        (2*T^2)^(n*(m*m)) * (2^(2*(n*m)) * |(matD S y).det|)^2 < 1 ∧
        ∀ s t, s ≠ t → |((matD S y).updateCol t
          (fun i => if ((index _).symm i).1 then matD S y i s else 0)).det| ≤
          B * |(matD S y).det| := by
  have ht0 : 0 < T := lt_of_lt_of_le (by positivity) ht
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have he (h : p < 100) : 512 * log 2 ≤ log T := by
    have hl := log_le_log (by positivity) (ht' h).le
    rw [log_pow] at hl
    norm_num at hl
    exact hl
  obtain ⟨n,hn,h₁,h₂⟩ := parameters p (log T) hp (numeric_height ht) he
  let m := (p+4)/5
  have hm : 0 < m := by unfold m; omega
  have ha : (0.4:ℝ) ≤ ((2*m:ℕ):ℝ)/p := by
    rw [le_div_iff₀ hp0]
    have h : 2*(p:ℝ) ≤ 5*((2*m:ℕ):ℝ) := by
      exact_mod_cast (show 2*p ≤ 5*(2*m) by unfold m; omega)
    linarith only [h]
  have hb : ((2*m:ℕ):ℝ)/p ≤ 0.45 := by
    rw [div_le_iff₀ hp0]
    have h : 20*((2*m:ℕ):ℝ) ≤ 9*p := by
      exact_mod_cast (show 20*(2*m) ≤ 9*p by unfold m; omega)
    linarith only [h]
  let U := ((2*m*n:ℕ):ℝ)*log (4*((2*m:ℕ):ℝ)/log 2) +
      2*((2*m:ℕ):ℝ)*(1+1.5*log n) + 3*(n:ℝ)*log 2
  have hu := budget hm hn ht0 U rfl h₁
  refine ⟨m,n,exp U,hm,hn,by unfold m; omega,hu.1,hu.2,?_⟩
  intro S hs hM hd
  have hN : 2*(n*m) = 2*m*n := by ring
  obtain ⟨hne,hsmall⟩ := grid_small S hs hN hm hn hp ha hb hd hM hy hy2 ht0
    (by rw [hN]; exact h₂)
  refine ⟨hne, hsmall, ?_⟩
  intro s t hst
  have hh := grid_off S hs hN hm hn hp ha hb hd hM hy hy2 s t hst
  have hu' : ((2*(n*m):ℕ):ℝ) = ((2*m*n:ℕ):ℝ) := congrArg Nat.cast hN
  rw [hu'] at hh
  exact hh

end Alternant
end

theorem PowerGap.grid_estimate : PowerGap.GridEstimate := by
  intro p hp hprime T y ht ht' hy hy2
  obtain ⟨m,n,B,hm,hn,hm2,hb,hb',h⟩ := Alternant.combined hp ht ht' hy hy2
  exact ⟨m,n,B,hm,hn,hm2,hb,hb',Alternant.grid_exists hprime (by omega) m n B T y hm hm2 h⟩

theorem result : OMA.R_oeis_a387890_R1.H3 :=
  PowerGap.from_gaps PowerGap.small_primes PowerGap.grid_estimate

end Child2

theorem OMA.solution : type_of% @OMA.S_oeis_a387890.main := OMA.R_oeis_a387890_R1.main Child0.result Child1.result Child2.result
