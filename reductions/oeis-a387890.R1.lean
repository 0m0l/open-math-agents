import OMAStatements.S_oeis_a387890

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
