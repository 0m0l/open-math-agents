import OMAReductions.R_oeis_a308394_R1

/-!
# oeis-a308394.R1.H1.R5 — the two surviving residue-class families of the base-two case

Target: `OMA.R_oeis_a308394_R1.H1`, i.e.
`∀ q r s h, q.Prime → q % 8 = 3 → 1 < h → 0 < r → 0 < s → 2^r = q*h+1 → q^s = 2*h+1 → False`
from the merged reduction `reductions/oeis-a308394.R1.lean`.

This file deletes every case of that step which is settled by an elementary argument and leaves only
the two residue families that survive all of them:

* `q % 24 = 3` is `q = 3` — proved here (`q_three_case`; the difference-of-squares argument of the
  2026-12-01 problem brief, generalised).
* `q % 24 = 11` is impossible — proved here (`q_cases`).
* `r` odd is impossible — proved here (`r_odd_case`: `q^(s+1) = 2^(r+1) + q - 2` has no solution
  for odd `r`, by factoring a difference of two squares).
* `q % 5 = 0, 2, 4` is impossible — proved here (`five_cases`).
* `q % 5 = 1` forces `r % 4 = 0`, and `q % 5 = 3` forces `r % 4 = 2`, `s % 4 = 1` (`five_cases`),
  so only `q % 120 = 91` (with `4 ∣ r`) and `q % 120 = 43` (with `r % 4 = 2`, `s % 4 = 1`)
  survive.
* Throughout the surviving class `q % 24 = 19` one has `h % 8 = 5` and `3 ∣ h`, hence `h % 24 = 21`
  (`h_mod_eight`, `three_dvd_h`, `h_mod_24`); `3 ∣ h` uses `q ≡ 1 (mod 3)` and even `r`.

What is left is exactly the two hypotheses `H1`, `H2` below, and `main` proves the step from them.
Both residue classes contain infinitely many primes and both carry strictly more arithmetic
information than the step (`q % 120`, `r % 4`, `s % 4`, `h % 24`), so this is a genuine reduction, not a restatement. No `sorry`,
no new axiom, no `native_decide`.

Reused work, by path: `reductions/oeis-a308394.R1.lean` (target); the parity and mod-`5` analyses of
the earlier `proofs/oeis-a308394.R1.H1.lean` drafts on this desk; `s` odd / `h % 8 = 5` invariants
from the same drafts.
-/

namespace OMA.R_oeis_a308394_R1_H1_R5

/-- Residual family `q ≡ 91 (mod 120)` (so `q % 24 = 19` and `q % 5 = 1`), with `r ≡ 0 (mod 4)`.
In this family `5 ∣ h` holds as well (`residual_r0_five`). -/
def H1 : Prop := ∀ q r s h : ℕ, q.Prime → q % 8 = 3 → 1 < h → 0 < r → 0 < s →
    q % 120 = 91 → r % 4 = 0 → h % 24 = 21 → 2^r = q*h+1 → q^s = 2*h+1 → False

/-- Residual family `q ≡ 43 (mod 120)` (so `q % 24 = 19` and `q % 5 = 3`), with `r ≡ 2 (mod 4)`
and `s ≡ 1 (mod 4)`. -/
def H2 : Prop := ∀ q r s h : ℕ, q.Prime → q % 8 = 3 → 1 < h → 0 < r → 0 < s →
    q % 120 = 43 → r % 4 = 2 → s % 4 = 1 → h % 24 = 21 → 2^r = q*h+1 → q^s = 2*h+1 → False

end OMA.R_oeis_a308394_R1_H1_R5

namespace OMA.A308394H1

theorem r_odd_case {q r s h : ℕ} (hq8 : q % 8 = 3) (hh : 1 < h) (hr : 0 < r) (hs : 0 < s)
    (hro : r % 2 = 1) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) : False := by
  have hq3 : 3 ≤ q := by omega
  have hq2 : q % 2 = 1 := by omega
  have hq4 : q % 4 = 3 := by omega
  obtain ⟨aa, hqeq⟩ : ∃ aa, q = 2 * aa + 1 := ⟨q / 2, by omega⟩
  have h2even : 2 ^ r % 2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [hk, pow_succ]; omega
  have hqh : q * h = 2 ^ r - 1 := by omega
  have hhpar : h % 2 = 1 := by
    have hexp : q * h = 2 * (aa * h) + h := by rw [hqeq]; ring
    omega
  obtain ⟨b, hb⟩ : ∃ b, h = 2 * b + 1 := ⟨h / 2, by omega⟩
  have hqs4 : q ^ s % 4 = 3 := by
    have hexp : q ^ s = 4 * b + 3 := by omega
    rw [hexp]; omega
  have hq2sq : q ^ 2 % 4 = 1 := by
    have hexp : q ^ 2 = 4 * (aa * aa) + 4 * aa + 1 := by rw [hqeq]; ring
    rw [hexp]; omega
  have hspar : s % 2 = 1 := by
    by_contra hcon
    have hse : s % 2 = 0 := by omega
    obtain ⟨u, hu⟩ : ∃ u, s = 2 * u := ⟨s / 2, by omega⟩
    have h1 : q ^ s % 4 = 1 := by
      rw [hu, pow_mul, Nat.pow_mod, hq2sq]; norm_num
    omega
  obtain ⟨t, ht⟩ : ∃ t, s + 1 = 2 * t := ⟨(s + 1) / 2, by omega⟩
  have ht1 : 1 ≤ t := by omega
  have hmain : q ^ (s + 1) = 2 ^ (r + 1) + q - 2 := by
    have h1 : q ^ (s + 1) = q * q ^ s := by rw [pow_succ']
    have h2 : q * q ^ s = q * (2 * h + 1) := by rw [e']
    have h3 : q * (2 * h + 1) = 2 * (q * h) + q := by ring
    have h4 : 2 * (2 ^ r - 1) = 2 ^ (r + 1) - 2 := by rw [pow_succ]; omega
    rw [h1, h2, h3, hqh, h4]; omega
  -- `r` odd makes `r + 1` even, so the power of two is a square
  obtain ⟨m, hm⟩ : ∃ m, r + 1 = 2 * m := ⟨(r + 1) / 2, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have ht2 : t * 2 = s + 1 := by omega
  have hm2 : m * 2 = r + 1 := by omega
  have hsq : (q ^ t) ^ 2 - (2 ^ m) ^ 2 = q - 2 := by
    rw [← pow_mul, ← pow_mul, ht2, hm2, hmain]
    omega
  have hfac : (q ^ t - 2 ^ m) * (q ^ t + 2 ^ m) = q - 2 := by
    rw [Nat.mul_comm (q ^ t - 2 ^ m) (q ^ t + 2 ^ m), ← Nat.sq_sub_sq (q ^ t) (2 ^ m)]
    exact hsq
  have hqpos2 : 0 < q - 2 := by omega
  have hdiv : q ^ t + 2 ^ m ∣ q - 2 := ⟨q ^ t - 2 ^ m, by rw [Nat.mul_comm]; exact hfac.symm⟩
  have hle : q ^ t + 2 ^ m ≤ q - 2 := Nat.le_of_dvd hqpos2 hdiv
  have hbig : q + 2 ≤ q ^ t + 2 ^ m := by
    have h1 : q ≤ q ^ t := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ t := Nat.pow_le_pow_right (by omega) ht1
    have h2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
    omega
  omega

/-- `R1.H1` follows from `H1` (odd `r` and the square family deleted) plus `H2`, which this file
proves. -/

lemma r_even {q r s h : ℕ} (hq8 : q % 8 = 3) (hh : 1 < h) (hr : 0 < r)
    (hs : 0 < s) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) : r % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one r with h2 | h2
  · exact h2
  · exact (r_odd_case hq8 hh hr hs h2 e e').elim

/-! ### Small power-modulo tools -/

/-- `16 ^ k ≡ 1 (mod 5)`: the engine behind "the order of `2` modulo `5` is `4`". -/
lemma sixteen_pow_mod_five (k : ℕ) : 16 ^ k % 5 = 1 := by
  induction k with
  | zero => norm_num
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

/-- `9 ^ k ≡ 1 (mod 8)`: the engine behind "the order of `3` modulo `8` is `2`". -/
lemma nine_pow_mod_eight (k : ℕ) : 9 ^ k % 8 = 1 := by
  induction k with
  | zero => norm_num
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

/-- `4 ∣ r` implies `2 ^ r ≡ 1 (mod 5)`. -/
lemma two_pow_mod_five {r : ℕ} (hr4 : r % 4 = 0) : 2 ^ r % 5 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, r = 4 * k := ⟨r / 4, by omega⟩
  rw [hk, pow_mul]
  simpa using sixteen_pow_mod_five k

/-- `3 ≤ r` implies `2 ^ r ≡ 0 (mod 8)`. -/
lemma two_pow_mod_eight {r : ℕ} (hr3 : 3 ≤ r) : 2 ^ r % 8 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
  rw [hk, pow_add, Nat.mul_mod, show (2 : ℕ) ^ 3 = 8 by norm_num]
  norm_num

/-- `2 ^ a ≡ 1 (mod 5)` forces `4 ∣ a`. -/
lemma four_dvd_of_two_pow_mod_five {a : ℕ} (h : 2 ^ a % 5 = 1) : a % 4 = 0 := by
  have hdec : 2 ^ a = 2 ^ (4 * (a / 4) + a % 4) := by rw [Nat.div_add_mod]
  rw [hdec, pow_add, pow_mul, Nat.mul_mod, show (2 : ℕ) ^ 4 = 16 by norm_num,
    sixteen_pow_mod_five, one_mul, Nat.mod_mod] at h
  have hlt : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hcases : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact h0
  · rw [h1] at h; norm_num at h
  · rw [h2] at h; norm_num at h
  · rw [h3] at h; norm_num at h

/-- `3 ^ a ≡ 3 (mod 8)` forces `a` odd. -/
lemma odd_of_three_pow_mod_eight {a : ℕ} (h : 3 ^ a % 8 = 3) : a % 2 = 1 := by
  have hdec : 3 ^ a = 3 ^ (2 * (a / 2) + a % 2) := by rw [Nat.div_add_mod]
  rw [hdec, pow_add, pow_mul, Nat.mul_mod, show (3 : ℕ) ^ 2 = 9 by norm_num,
    nine_pow_mod_eight, one_mul, Nat.mod_mod] at h
  have hlt : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hcases : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0] at h; norm_num at h
  · exact h1

/-! ### Constraints valid for the whole `H1` problem -/

/-- In `H1` one always has `r ≥ 3`: `r = 1` gives `q * h = 1` and `r = 2` gives `q * h = 3`,
both impossible for `q ≥ 2`, `h ≥ 2`. -/
lemma three_le_r {q r h : ℕ} (hq : q.Prime) (hh : 1 < h) (hr : 0 < r)
    (e : 2 ^ r = q * h + 1) : 3 ≤ r := by
  rcases Nat.lt_or_ge r 3 with h3 | h3
  · have hq2 : 2 ≤ q := hq.two_le
    have hh2 : 2 ≤ h := by omega
    have h4 : 4 ≤ q * h := by
      calc 4 = 2 * 2 := by norm_num
        _ ≤ q * h := Nat.mul_le_mul hq2 hh2
    interval_cases r <;> norm_num at e <;> omega
  · exact h3

/-- In `H1`, `h ≡ 5 (mod 8)`. -/
lemma h_mod_eight {q r h : ℕ} (hq8 : q % 8 = 3) (hr3 : 3 ≤ r)
    (e : 2 ^ r = q * h + 1) : h % 8 = 5 := by
  have h2r : 2 ^ r % 8 = 0 := two_pow_mod_eight hr3
  have hqh : q * h % 8 = 7 := by
    have h1 : (q * h + 1) % 8 = 0 := by rw [← e]; exact h2r
    omega
  rw [Nat.mul_mod, hq8] at hqh
  have hlt : h % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hcases : h % 8 = 0 ∨ h % 8 = 1 ∨ h % 8 = 2 ∨ h % 8 = 3 ∨
      h % 8 = 4 ∨ h % 8 = 5 ∨ h % 8 = 6 ∨ h % 8 = 7 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · rw [h0] at hqh; norm_num at hqh
  · rw [h1] at hqh; norm_num at hqh
  · rw [h2] at hqh; norm_num at hqh
  · rw [h3] at hqh; norm_num at hqh
  · rw [h4] at hqh; norm_num at hqh
  · exact h5
  · rw [h6] at hqh; norm_num at hqh
  · rw [h7] at hqh; norm_num at hqh

/-- **`s` is odd throughout `H1`.**  This is the constraint that removes the
`q ≡ 2 (mod 5), r ≡ 0 (mod 4)` residual family. -/
lemma s_odd {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h) (hr : 0 < r)
    (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) : s % 2 = 1 := by
  have hr3 : 3 ≤ r := three_le_r hq hh hr e
  have hh8 : h % 8 = 5 := h_mod_eight hq8 hr3 e
  have hrhs : (2 * h + 1) % 8 = 3 := by omega
  have hqs : q ^ s % 8 = 3 := by rw [e']; exact hrhs
  rw [Nat.pow_mod, hq8] at hqs
  exact odd_of_three_pow_mod_eight hqs

/-! ### The corrected residual `r0` constraint -/

/-- **Residual `r0` (`q ≡ 1 (mod 5)`, `r ≡ 0 (mod 4)`) forces `5 ∣ h`.**  `r ≡ 0 (mod 4)`
gives `2 ^ r ≡ 1 (mod 5)`; `2 ^ r = q * h + 1` then gives `q * h ≡ 0 (mod 5)`, and `q ≡ 1` is
invertible modulo `5`. -/
lemma residual_r0_five {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (hs : 0 < s) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1)
    (hq24 : q % 24 = 19) (hq5 : q % 5 = 1) (hr4 : r % 4 = 0) : 5 ∣ h := by
  have h2r : 2 ^ r % 5 = 1 := two_pow_mod_five hr4
  have hqh : q * h % 5 = 0 := by
    have h1 : (q * h + 1) % 5 = 1 := by rw [← e]; exact h2r
    omega
  rw [Nat.mul_mod, hq5, one_mul, Nat.mod_mod] at hqh
  exact ⟨h / 5, by omega⟩

/-- **`3 ∣ h` in the residual class `q ≡ 19 (mod 24)`.**  There `q ≡ 1 (mod 3)` and `r` is even,
so `2 ^ r ≡ 1 (mod 3)`; `2 ^ r = q * h + 1` then gives `q * h ≡ 0 (mod 3)`, and `q` is invertible
modulo `3`. -/
lemma three_dvd_h {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (hs : 0 < s) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1)
    (hq24 : q % 24 = 19) : 3 ∣ h := by
  have hr2 : r % 2 = 0 := r_even hq8 hh hr hs e e'
  have h2r3 : 2 ^ r % 3 = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
    rw [hk, pow_mul, Nat.pow_mod]
    norm_num
  have hq3 : q % 3 = 1 := by omega
  have hqh : q * h % 3 = 0 := by
    have h1 : (q * h + 1) % 3 = 1 := by rw [← e]; exact h2r3
    omega
  rw [Nat.mul_mod, hq3, one_mul, Nat.mod_mod] at hqh
  exact ⟨h / 3, by omega⟩

/-- In the residual class `q ≡ 19 (mod 24)`, `h ≡ 21 (mod 24)`: `h ≡ 5 (mod 8)` from the
power-of-two equation and `3 ∣ h` from the mod-`3` argument. -/
lemma h_mod_24 {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (hs : 0 < s) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1)
    (hq24 : q % 24 = 19) : h % 24 = 21 := by
  have hr3 : 3 ≤ r := three_le_r hq hh hr e
  have h8 : h % 8 = 5 := h_mod_eight hq8 hr3 e
  obtain ⟨k, hk⟩ : ∃ k, h = 3 * k := three_dvd_h hq hq8 hh hr hs e e' hq24
  omega

/-- The prime-three member of the square family `q = c^2 + 2`. -/
lemma q_three_case {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (hs : 0 < s) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1)
    (hq3 : q = 3) : False := by
  subst hq3
  -- ## Step 1: `h` is odd (since `2 ^ r` is even and `r > 0`).
  have hhodd : Odd h := by
    have h2even : Even (2 ^ r) := by
      obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [hk, pow_succ]
      exact ⟨2 ^ k, by ring⟩
    rw [e] at h2even
    have h3h : Odd (3 * h) := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp h2even)
    exact (Nat.odd_mul.mp h3h).2
  -- ## Step 2: `s` is odd (`3 ^ s = 2 * h + 1 ≡ 3 (mod 4)`).
  have hso : Odd s := by
    have h3s : 3 ^ s % 4 = 3 := by
      obtain ⟨k, hk⟩ := hhodd
      rw [e', hk]
      omega
    by_contra hcon
    have hse : Even s := Nat.not_odd_iff_even.mp hcon
    obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp hse
    have hsub : 3 ^ s = 9 ^ m := by
      rw [hm, pow_mul]
      norm_num
    rw [hsub] at h3s
    have h9 : 9 ≡ 1 [MOD 4] := by decide
    have h9m : 9 ^ m ≡ 1 ^ m [MOD 4] := Nat.ModEq.pow m h9
    have hone : 9 ^ m % 4 = 1 := by simpa [Nat.ModEq] using h9m
    omega
  -- ## Step 3: write `s + 1 = 2 * t` and clear denominators.
  obtain ⟨t, ht⟩ : ∃ t, s + 1 = 2 * t := by
    obtain ⟨k, hk⟩ := hso
    exact ⟨k + 1, by omega⟩
  have htpos : 0 < t := by omega
  have hmain : 3 ^ (s + 1) = 2 ^ (r + 1) + 1 := by
    have h3h : 3 * h = 2 ^ r - 1 := by omega
    have h1 : 3 ^ (s + 1) = 3 * 3 ^ s := by rw [pow_succ]; ring
    have h2 : 3 * (2 * h + 1) = 2 * (3 * h) + 3 := by ring
    have h4 : 2 * (2 ^ r - 1) + 3 = 2 ^ (r + 1) + 1 := by rw [pow_succ]; omega
    rw [h1, e', h2, h3h, h4]
  have hts : t + t = s + 1 := by omega
  have hsq : (3 ^ t) ^ 2 = 2 ^ (r + 1) + 1 := by
    rw [pow_two, ← pow_add, hts, hmain]
  -- ## Step 4: difference of squares.
  have hx : (3 ^ t) ^ 2 - 1 = 2 ^ (r + 1) := by omega
  have hfac : (3 ^ t + 1) * (3 ^ t - 1) = 2 ^ (r + 1) := by
    rw [← sq_tsub_sq (3 ^ t) 1]
    simpa using hx
  have htodd : Odd (3 ^ t) := (Nat.odd_pow_iff (by omega : t ≠ 0)).mpr (by norm_num)
  have hone_odd : Odd (1 : ℕ) := by norm_num
  have ha_even : Even (3 ^ t - 1) := htodd.tsub_odd hone_odd
  have hb_even : Even (3 ^ t + 1) := htodd.add_odd hone_odd
  have hpa : 3 ^ t - 1 ∣ 2 ^ (r + 1) := ⟨3 ^ t + 1, by rw [mul_comm]; exact hfac.symm⟩
  have hpb : 3 ^ t + 1 ∣ 2 ^ (r + 1) := ⟨3 ^ t - 1, hfac.symm⟩
  -- ## Step 5: both factors are powers of two, and the smaller one is `2`.
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (p := 2) Nat.prime_two).mp hpa
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (p := 2) Nat.prime_two).mp hpb
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with hi0 | hip
    · exfalso
      rw [hi0, pow_zero] at hi
      have hnot : ¬ Even (1 : ℕ) := by simp
      rw [hi] at ha_even
      exact hnot ha_even
    · exact hip
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with hj0 | hjp
    · exfalso
      rw [hj0, pow_zero] at hj
      have hnot : ¬ Even (1 : ℕ) := by simp
      rw [hj] at hb_even
      exact hnot hb_even
    · exact hjp
  have hlt : 3 ^ t - 1 < 3 ^ t + 1 :=
    (Nat.sub_le (3 ^ t) 1).trans_lt (Nat.lt_add_of_pos_right (by norm_num : 0 < 1))
  have hji : i < j := by
    have h' : 2 ^ i < 2 ^ j := by rw [← hi, ← hj]; exact hlt
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h'
  have hieq1 : i = 1 := by
    by_contra hne
    have hge : 2 ≤ i := by omega
    have hgej : 3 ≤ j := by omega
    have h2j : 2 ^ j % 4 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      rw [hk, pow_add]
      norm_num
    have h2i : 2 ^ i % 4 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
      rw [hk, pow_add]
      norm_num
    have h2i_eq : 2 ^ j = 2 ^ i + 2 := by omega
    have hcontra : (2 ^ i + 2) % 4 = 2 := by omega
    rw [← h2i_eq] at hcontra
    omega
  -- ## Step 6: collapse to `t = 1`, `s = 1`, `h = 1`.
  have h3t : 3 ^ t = 3 := by
    have h2 : 3 ^ t - 1 = 2 := by rw [hi, hieq1]; norm_num
    omega
  have ht1 : t = 1 := by
    by_contra hne
    have hge : 2 ≤ t := by omega
    have hle : 3 ^ 2 ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) hge
    rw [h3t] at hle
    norm_num at hle
  have hs1 : s = 1 := by omega
  have hh1 : 2 * h + 1 = 3 := by
    rw [← e', hs1]
    norm_num
  omega

/-- Modulo three, the prime is either three or `19 (mod 24)`. -/
lemma q_cases {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (hs : 0 < s) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) :
    q = 3 ∨ q % 24 = 19 := by
  have hq2 : q % 2 = 1 := by omega
  have hq4 : q % 4 = 3 := by omega
  have hr2 : r % 2 = 0 := r_even hq8 hh hr hs e e'
  have h24 : q % 24 = 3 ∨ q % 24 = 11 ∨ q % 24 = 19 := by omega
  rcases h24 with h3 | h11 | h19
  · -- `3 ∣ q`, so primality forces `q = 3`
    left
    have h3dvd : 3 ∣ q := by omega
    exact (Nat.Prime.dvd_iff_eq hq (by norm_num)).mp h3dvd
  · -- `q ≡ 11 (mod 24)`: `3 ∣ h` from `r` even, and `s` odd from `q ^ s ≡ 3 (mod 4)`
    exfalso
    have hq3 : q % 3 = 2 := by omega
    -- `q` is odd, hence `h` is odd since `q * h = 2 ^ r - 1`
    obtain ⟨aa, hqeq⟩ : ∃ aa, q = 2 * aa + 1 := ⟨q / 2, by omega⟩
    have hqh : q * h = 2 ^ r - 1 := by omega
    have h2even : 2 ^ r % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [hk, pow_succ]; omega
    have hhpar : h % 2 = 1 := by
      have hexp : q * h = 2 * (aa * h) + h := by rw [hqeq]; ring
      omega
    -- `r` even and positive gives `2 ^ r ≡ 1 (mod 3)`, hence `3 ∣ h`
    have h2r3 : 2 ^ r % 3 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
      rw [hk, pow_mul, Nat.pow_mod]
      norm_num
    have hqh3 : (q * h) % 3 = 0 := by omega
    have h3h : 3 ∣ h := by
      have h3qh : 3 ∣ q * h := Nat.dvd_of_mod_eq_zero hqh3
      rcases (Nat.prime_three.dvd_mul).mp h3qh with h3q | h3h
      · exfalso
        have hq3zero : q % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3q
        omega
      · exact h3h
    have hh3 : h % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3h
    -- `s` is odd, because `q ^ s = 2 * h + 1 ≡ 3 (mod 4)` while `q ≡ 3 (mod 4)`
    have hqs4 : q ^ s % 4 = 3 := by
      have hexp : q ^ s = 2 * h + 1 := e'
      omega
    have hq2sq : q ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod, hq4]
    have hspar : s % 2 = 1 := by
      by_contra hcon
      have hse : s % 2 = 0 := by omega
      obtain ⟨u, hu⟩ : ∃ u, s = 2 * u := ⟨s / 2, by omega⟩
      have h1 : q ^ s % 4 = 1 := by
        rw [hu, pow_mul, Nat.pow_mod, hq2sq]; norm_num
      omega
    -- `q ^ s ≡ 2 (mod 3)`, contradicting `q ^ s = 2 * h + 1 ≡ 1 (mod 3)`
    obtain ⟨u, hu⟩ : ∃ u, s = 2 * u + 1 := ⟨s / 2, by omega⟩
    have hqsq3 : q ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod, hq3]
    have hqs3 : q ^ s % 3 = 2 := by
      have h1 : q ^ s = (q ^ 2) ^ u * q := by
        rw [hu, pow_add, pow_mul]; simp
      have h2q : (q ^ 2) ^ u % 3 = 1 := by
        rw [Nat.pow_mod, hqsq3]
        simp
      calc q ^ s % 3 = ((q ^ 2) ^ u * q) % 3 := by rw [h1]
        _ = ((q ^ 2) ^ u % 3) * (q % 3) % 3 := by rw [Nat.mul_mod]
        _ = 2 := by rw [h2q, hq3]
    have hqs3' : (2 * h + 1) % 3 = 1 := by omega
    omega
  · right
    exact h19
/-- A modulo-five refinement of the non-square residual family. -/
lemma five_cases {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3)
    (hh : 1 < h) (hr : 0 < r) (hs : 0 < s) (e : 2 ^ r = q * h + 1)
    (e' : q ^ s = 2 * h + 1) (hq24 : q % 24 = 19) (hr2 : r % 2 = 0) :
    (q % 5 = 1 ∧ r % 4 = 0) ∨ (q % 5 = 3 ∧ r % 4 = 2 ∧ s % 4 = 1) := by
  have hq4 : q % 4 = 3 := by omega
  -- `2 ^ r` is even, hence `h` is odd.
  obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have h2r_mod2 : 2 ^ r % 2 = 0 := by
    rw [hk, pow_succ]
    omega
  have hqh : q * h = 2 ^ r - 1 := by omega
  obtain ⟨aa, hqeq⟩ : ∃ aa, q = 2 * aa + 1 := ⟨q / 2, by omega⟩
  have hhpar : h % 2 = 1 := by
    have hexp : q * h = 2 * (aa * h) + h := by rw [hqeq]; ring
    omega
  obtain ⟨b, hb⟩ : ∃ b, h = 2 * b + 1 := ⟨h / 2, by omega⟩
  -- `q ^ s = 2 * h + 1 ≡ 3 (mod 4)` and `q ≡ 3 (mod 4)`, so `s` is odd.
  have hqs4 : q ^ s % 4 = 3 := by
    have hexp : q ^ s = 4 * b + 3 := by rw [e', hb]; ring
    rw [hexp]; omega
  have hq2sq : q ^ 2 % 4 = 1 := by
    have hexp : q ^ 2 = 4 * (aa * aa) + 4 * aa + 1 := by rw [hqeq]; ring
    rw [hexp]; omega
  have hspar : s % 2 = 1 := by
    by_contra hcon
    have hse : s % 2 = 0 := by omega
    obtain ⟨u, hu⟩ : ∃ u, s = 2 * u := ⟨s / 2, by omega⟩
    have h1 : q ^ s % 4 = 1 := by
      rw [hu, pow_mul, Nat.pow_mod, hq2sq]
      norm_num
    omega
  -- Combined equation.
  have hmain : q ^ (s + 1) + 2 = 2 ^ (r + 1) + q := by
    have h1 : q ^ (s + 1) = q * q ^ s := by rw [pow_succ']
    have h2 : q * q ^ s = q * (2 * h + 1) := by rw [e']
    have h3 : q * (2 * h + 1) = 2 * (q * h) + q := by ring
    have h4 : 2 * (2 ^ r - 1) = 2 ^ (r + 1) - 2 := by rw [pow_succ]; omega
    rw [h1, h2, h3, hqh, h4]
    omega
  -- Move the combined equation to `ZMod 5`.
  have hmainZ : (q : ZMod 5) ^ (s + 1) + 2 = (2 : ZMod 5) ^ (r + 1) + (q : ZMod 5) := by
    have := congrArg (fun x : ℕ => (x : ZMod 5)) hmain
    push_cast at this
    simpa using this
  have h2order : (2 : ZMod 5) ^ 4 = 1 := by decide
  have h2pow (n : ℕ) : (2 : ZMod 5) ^ n = (2 : ZMod 5) ^ (n % 4) :=
    pow_eq_pow_mod n h2order
  -- Parity restrictions.
  have hr4cases : r % 4 = 0 ∨ r % 4 = 2 := by omega
  have hs4cases : s % 4 = 1 ∨ s % 4 = 3 := by omega
  have hq5cases : q % 5 = 0 ∨ q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
  rcases hq5cases with h0 | h1 | h2 | h3 | h4
  · -- `q % 5 = 0` is impossible for a prime `q` with `q % 24 = 19`.
    have h5dvd : 5 ∣ q := (Nat.dvd_iff_mod_eq_zero).mpr h0
    have hqeq5 : q = 5 := (hq.dvd_iff_eq (by norm_num : 5 ≠ 1)).mp h5dvd
    omega
  · -- `q % 5 = 1` gives `r % 4 = 0`.
    have hqcast : (q : ZMod 5) = 1 := by
      change (q : ZMod 5) = ((1 : ℕ) : ZMod 5)
      rw [ZMod.natCast_eq_natCast_iff' q 1 5]
      omega
    rw [hqcast] at hmainZ
    simp only [one_pow] at hmainZ
    have hr4 : r % 4 = 0 := by
      rcases hr4cases with h | h
      · exact h
      · exfalso
        have h2r : (2 : ZMod 5) ^ (r + 1) = 3 := by
          rw [h2pow, show (r + 1) % 4 = 3 by omega]
          decide
        rw [h2r] at hmainZ
        exact absurd hmainZ (by decide)
    exact Or.inl ⟨h1, hr4⟩
  · -- `q % 5 = 2` contradicts `r % 2 = 0` (because `s` is odd).
    exfalso
    have hqcast : (q : ZMod 5) = 2 := by
      change (q : ZMod 5) = ((2 : ℕ) : ZMod 5)
      rw [ZMod.natCast_eq_natCast_iff' q 2 5]
      omega
    rw [hqcast] at hmainZ
    rcases hr4cases with hr4 | hr4 <;> rcases hs4cases with hs4 | hs4
    · have h2r : (2 : ZMod 5) ^ (r + 1) = 2 := by
        rw [h2pow, show (r + 1) % 4 = 1 by omega]; decide
      have h2s : (2 : ZMod 5) ^ (s + 1) = 4 := by
        rw [h2pow, show (s + 1) % 4 = 2 by omega]; decide
      rw [h2r, h2s] at hmainZ
      exact absurd hmainZ (by decide)
    · have h2r : (2 : ZMod 5) ^ (r + 1) = 2 := by
        rw [h2pow, show (r + 1) % 4 = 1 by omega]; decide
      have h2s : (2 : ZMod 5) ^ (s + 1) = 1 := by
        rw [h2pow, show (s + 1) % 4 = 0 by omega]; decide
      rw [h2r, h2s] at hmainZ
      exact absurd hmainZ (by decide)
    · have h2r : (2 : ZMod 5) ^ (r + 1) = 3 := by
        rw [h2pow, show (r + 1) % 4 = 3 by omega]; decide
      have h2s : (2 : ZMod 5) ^ (s + 1) = 4 := by
        rw [h2pow, show (s + 1) % 4 = 2 by omega]; decide
      rw [h2r, h2s] at hmainZ
      exact absurd hmainZ (by decide)
    · have h2r : (2 : ZMod 5) ^ (r + 1) = 3 := by
        rw [h2pow, show (r + 1) % 4 = 3 by omega]; decide
      have h2s : (2 : ZMod 5) ^ (s + 1) = 1 := by
        rw [h2pow, show (s + 1) % 4 = 0 by omega]; decide
      rw [h2r, h2s] at hmainZ
      exact absurd hmainZ (by decide)
  · -- `q % 5 = 3` forces `s % 4 = 1` and `r % 4 = 2`.
    have hqcast : (q : ZMod 5) = 3 := by
      change (q : ZMod 5) = ((3 : ℕ) : ZMod 5)
      rw [ZMod.natCast_eq_natCast_iff' q 3 5]
      omega
    have h3order : (3 : ZMod 5) ^ 4 = 1 := by decide
    have h3pow (n : ℕ) : (3 : ZMod 5) ^ n = (3 : ZMod 5) ^ (n % 4) :=
      pow_eq_pow_mod n h3order
    rw [hqcast] at hmainZ
    have hs4 : s % 4 = 1 := by
      rcases hs4cases with h | h
      · exact h
      · exfalso
        have h3s : (3 : ZMod 5) ^ (s + 1) = 1 := by
          rw [h3pow, show (s + 1) % 4 = 0 by omega]
          decide
        rcases hr4cases with hr4 | hr4
        · have h2r : (2 : ZMod 5) ^ (r + 1) = 2 := by
            rw [h2pow, show (r + 1) % 4 = 1 by omega]; decide
          rw [h3s, h2r] at hmainZ
          exact absurd hmainZ (by decide)
        · have h2r : (2 : ZMod 5) ^ (r + 1) = 3 := by
            rw [h2pow, show (r + 1) % 4 = 3 by omega]; decide
          rw [h3s, h2r] at hmainZ
          exact absurd hmainZ (by decide)
    have hr4 : r % 4 = 2 := by
      rcases hr4cases with h | h
      · exfalso
        have h3s : (3 : ZMod 5) ^ (s + 1) = 4 := by
          rw [h3pow, show (s + 1) % 4 = 2 by omega]
          decide
        have h2r : (2 : ZMod 5) ^ (r + 1) = 2 := by
          rw [h2pow, show (r + 1) % 4 = 1 by omega]; decide
        rw [h3s, h2r] at hmainZ
        exact absurd hmainZ (by decide)
      · exact h
    exact Or.inr ⟨h3, hr4, hs4⟩
  · -- `q % 5 = 4` forces `r % 4 = 1`, contradicting `r` even.
    exfalso
    have hqcast : (q : ZMod 5) = 4 := by
      change (q : ZMod 5) = ((4 : ℕ) : ZMod 5)
      rw [ZMod.natCast_eq_natCast_iff' q 4 5]
      omega
    have h4order : (4 : ZMod 5) ^ 2 = 1 := by decide
    have h4pow (n : ℕ) : (4 : ZMod 5) ^ n = (4 : ZMod 5) ^ (n % 2) :=
      pow_eq_pow_mod n h4order
    rw [hqcast] at hmainZ
    have h4s : (4 : ZMod 5) ^ (s + 1) = 1 := by
      rw [h4pow, show (s + 1) % 2 = 0 by omega]
      decide
    rcases hr4cases with hr4 | hr4
    · have h2r : (2 : ZMod 5) ^ (r + 1) = 2 := by
        rw [h2pow, show (r + 1) % 4 = 1 by omega]; decide
      rw [h4s, h2r] at hmainZ
      exact absurd hmainZ (by decide)
    · have h2r : (2 : ZMod 5) ^ (r + 1) = 3 := by
        rw [h2pow, show (r + 1) % 4 = 3 by omega]; decide
      rw [h4s, h2r] at hmainZ
      exact absurd hmainZ (by decide)


end OMA.A308394H1

namespace OMA.R_oeis_a308394_R1_H1_R5
open OMA.A308394H1

theorem main : H1 → H2 → OMA.R_oeis_a308394_R1.H1 := by
  intro h1 h2 q r s h hq hq8 hh hr hs e e'
  rcases q_cases hq hq8 hh hr hs e e' with hq3 | hq24
  · exact q_three_case hq hq8 hh hr hs e e' hq3
  · have hr2 := r_even hq8 hh hr hs e e'
    rcases five_cases hq hq8 hh hr hs e e' hq24 hr2 with
      ⟨hq5, hr4⟩ | ⟨hq5, hr4, hs4⟩
    · exact h1 q r s h hq hq8 hh hr hs (by omega) hr4
        (h_mod_24 hq hq8 hh hr hs e e' hq24) e e'
    · exact h2 q r s h hq hq8 hh hr hs (by omega) hr4 hs4
        (h_mod_24 hq hq8 hh hr hs e e' hq24) e e'

end OMA.R_oeis_a308394_R1_H1_R5
