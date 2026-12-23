import OMAReductions.R_oeis_a308394_R1

/-!
# oeis-a308394.R1.H1.R7 — the base-two step reduced to two families with the cofactor pinned

Target: `OMA.R_oeis_a308394_R1.H1` (merged reduction `reductions/oeis-a308394.R1.lean`), i.e.
`∀ q r s h, q.Prime → q % 8 = 3 → 1 < h → 0 < r → 0 < s → 2^r = q*h+1 → q^s = 2*h+1 → False`,
the base-`2` branch of the Bennett/Mackenzie "2184" conjecture.

This file proves outright, and then deletes from the hypotheses, everything that the earlier
reductions on this step proved one piece at a time:

* `r` odd is impossible — difference of squares (`r_odd_case`);
* `q % 24 = 3` forces `q = 3` (`q_three_case`), `q % 24 = 11` is impossible (`q_cases`);
* `q % 5 ∈ {0, 2, 4}` is impossible; `q % 5 = 1 ⇒ 4 ∣ r`; `q % 5 = 3 ⇒ r ≡ 2, s ≡ 1 (mod 4)`
  (`five_cases`);
* `h % 8 = 5` (`h_mod_eight`), `3 ∣ h` (`three_dvd_h`), hence `h % 24 = 21` (`h_mod_24`);
* in the `q ≡ 91 (mod 120)` family `5 ∣ h` (`residual_r0_five`), hence `h % 120 = 45`;
* in the `q ≡ 43 (mod 120)` family: `q % 16 = 11`, so **`q % 240 = 43`** (the class `q ≡ 163` dies);
  `h % 16 = 13`, `h % 5 = 1`, so **`h % 240 = 141`**; and **`q % 17 ∈ {3, 12, 15}`**;
* **`s ≠ 1`, hence `3 ≤ s`** (`s_ne_one`, `three_le_s`) — a *structural* exclusion, not a congruence:
  `r = 2u` gives `q·h = (2^u − 1)(2^u + 1)`, so `q` divides one factor; in each branch the cofactor is
  pinned to `h = q b² − 2b` resp. `h = q k² + 2k`, and `s = 1` (i.e. `q = 2h + 1`) then forces
  `q(2b² − 1) = 4b − 1` (impossible for `b ≥ 2`, and `b = 1` gives `h = 1`) resp. `q = 2qk² + 4k + 1 > q`.
  This removes the `s = 1` case that earlier reductions had to carry.

What is left is the two hypotheses `H1`, `H2` below, and `main` proves the step from them. Each is an
infinite family (`q ≡ 91 (mod 120)` resp. `q ≡ 43 (mod 240) ∧ q % 17 ∈ {3,12,15}` contains infinitely
many primes) and each carries strictly more arithmetic information than the step — a pinned cofactor
class, not a re-labelling. No `sorry`, no `native_decide`, no axioms beyond the three standard ones.

Reused work, by path: `reductions/oeis-a308394.R1.lean` (target),
`reductions/oeis-a308394.R1.H1.R5.lean` (the `r`-parity, `q = 3`, mod-`24` and mod-`5` analyses, and the
two family definitions, all reproduced here verbatim so this file stands alone), and the mod-`16`,
mod-`5`, mod-`17` lemmas of the `R1.H1.R5.H2` seed reduction on this desk.
-/

namespace OMA.R_oeis_a308394_R1_H1_R7

/-- Residual family `q ≡ 91 (mod 120)` with `4 ∣ r` and the cofactor pinned to `h ≡ 45 (mod 120)`
(in this family `5 ∣ h` and `h ≡ 21 (mod 24)`). -/
def H1 : Prop := ∀ q r s h : ℕ, q.Prime → q % 8 = 3 → 1 < h → 0 < r → 0 < s →
    q % 120 = 91 → r % 4 = 0 → h % 120 = 45 → 3 ≤ s → 2^r = q*h+1 → q^s = 2*h+1 → False

/-- Residual family `q ≡ 43 (mod 240)`, `r ≡ 2 (mod 4)`, `s ≡ 1 (mod 4)`, cofactor pinned to
`h ≡ 141 (mod 240)`, and `q % 17 ∈ {3, 12, 15}`. -/
def H2 : Prop := ∀ q r s h : ℕ, q.Prime → q % 8 = 3 → 1 < h → 0 < r → 0 < s →
    q % 240 = 43 → r % 4 = 2 → s % 4 = 1 → h % 240 = 141 →
    (q % 17 = 3 ∨ q % 17 = 12 ∨ q % 17 = 15) → 5 ≤ s → 2^r = q*h+1 → q^s = 2*h+1 → False

end OMA.R_oeis_a308394_R1_H1_R7

namespace OMA.A308394R2

/-! ### The `mod 240` and `mod 17` constraints for the `q ≡ 43` family -/

lemma two_pow_mod_eight {r : ℕ} (hr3 : 3 ≤ r) : 2 ^ r % 8 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
  rw [hk, pow_add, Nat.mul_mod, show (2 : ℕ) ^ 3 = 8 by norm_num]
  norm_num

lemma two_pow_mod_sixteen {r : ℕ} (hr4 : 4 ≤ r) : 2 ^ r % 16 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, r = k + 4 := ⟨r - 4, by omega⟩
  rw [hk, pow_add, Nat.mul_mod, show (2 : ℕ) ^ 4 = 16 by norm_num]
  norm_num

/-- For odd `q` with `q ≡ 3 (mod 8)`, `q^2 ≡ 9 (mod 16)`. -/
lemma pow_two_mod_sixteen {q : ℕ} (hq8 : q % 8 = 3) : q ^ 2 % 16 = 9 := by
  have hcases : q % 16 = 3 ∨ q % 16 = 11 := by omega
  rw [pow_two, Nat.mul_mod]
  rcases hcases with h | h
  · rw [h]
  · rw [h]

lemma eighty_one_pow_mod_sixteen (m : ℕ) : 81 ^ m % 16 = 1 := by
  induction m with
  | zero => norm_num
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

/-- `9 ^ t ≡ 9 (mod 16)` for odd `t`. -/
lemma nine_pow_odd_mod_sixteen {t : ℕ} (ht : t % 2 = 1) : 9 ^ t % 16 = 9 := by
  obtain ⟨m, hm⟩ : ∃ m, t = 2 * m + 1 := ⟨t / 2, by omega⟩
  rw [hm, pow_add, pow_mul, show (9 : ℕ) ^ 2 = 81 by norm_num,
    Nat.mul_mod, eighty_one_pow_mod_sixteen]
  norm_num

/-! ### `r ≥ 6` and `h ≡ 5 (mod 8)` -/

/-- In this family `r ≥ 6`: `r ≡ 2 (mod 4)` and `r = 2` gives `q * h = 3 < 4`. -/
lemma six_le_r {q r h : ℕ} (hq : q.Prime) (hh : 1 < h) (hr4 : r % 4 = 2)
    (e : 2 ^ r = q * h + 1) : 6 ≤ r := by
  have hq2 : 2 ≤ q := hq.two_le
  have h4 : 4 ≤ q * h := by
    calc 4 = 2 * 2 := by norm_num
      _ ≤ q * h := Nat.mul_le_mul hq2 (by omega)
  obtain ⟨k, hk⟩ : ∃ k, r = 4 * k + 2 := ⟨r / 4, by omega⟩
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · exfalso
      have hr2 : r = 2 := by omega
      rw [hr2] at e
      norm_num at e
      omega
    · exact hp
  omega

/-- In this family `h ≡ 5 (mod 8)`. -/
lemma h_mod_eight {q r h : ℕ} (hq8 : q % 8 = 3) (hr3 : 3 ≤ r)
    (e : 2 ^ r = q * h + 1) : h % 8 = 5 := by
  have h2r : 2 ^ r % 8 = 0 := two_pow_mod_eight hr3
  have hqh : q * h % 8 = 7 := by
    have h1 : (q * h + 1) % 8 = 0 := by rw [← e]; exact h2r
    omega
  rw [Nat.mul_mod, hq8] at hqh
  set m := h % 8 with hm
  have hlt : m < 8 := by rw [hm]; exact Nat.mod_lt _ (by norm_num)
  interval_cases m <;> omega

/-! ### The key eliminated form and its Pell shape -/

/-- **The eliminated form.**  Multiplying `2^r = q*h+1` by `q` and substituting `q^s = 2*h+1`
gives `q^(s+1) + 2 = 2^(r+1) + q`. -/
lemma main_identity {q r s h : ℕ} (hh : 1 < h) (hr : 0 < r) (e : 2 ^ r = q * h + 1)
    (e' : q ^ s = 2 * h + 1) : q ^ (s + 1) + 2 = 2 ^ (r + 1) + q := by
  have hqh : q * h = 2 ^ r - 1 := by omega
  have h1 : q ^ (s + 1) = q * q ^ s := by rw [pow_succ']
  have h2 : q * q ^ s = q * (2 * h + 1) := by rw [e']
  have h3 : q * (2 * h + 1) = 2 * (q * h) + q := by ring
  have h4 : 2 * (2 ^ r - 1) = 2 ^ (r + 1) - 2 := by rw [pow_succ]; omega
  rw [h1, h2, h3, hqh, h4]
  omega

/-- **Pell form.**  With `s + 1 = 2t` (`t` odd) and `r = 2m`, the eliminated form is
`x^2 - 2*y^2 = q - 2` with `x = q^t`, `y = 2^m`. -/
lemma pell_form {q r s h : ℕ} (hq : q.Prime) (hh : 1 < h) (hr : 0 < r)
    (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) (hs4 : s % 4 = 1)
    (hr4 : r % 4 = 2) :
    ∃ t m : ℕ, s + 1 = 2 * t ∧ r = 2 * m ∧ (q ^ t) ^ 2 = 2 * (2 ^ m) ^ 2 + (q - 2) := by
  have hkey : q ^ (s + 1) = 2 ^ (r + 1) + (q - 2) := by
    have hid := main_identity hh hr e e'
    have hq2 : 2 ≤ q := hq.two_le
    omega
  obtain ⟨t, ht⟩ : ∃ t, s + 1 = 2 * t := ⟨(s + 1) / 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, r = 2 * m := ⟨r / 2, by omega⟩
  refine ⟨t, m, ht, hm, ?_⟩
  have hsq : 2 ^ m * 2 ^ m = 2 ^ r := by
    rw [← pow_add]
    congr 1
    omega
  have hpow : 2 ^ (r + 1) = 2 * (2 ^ m) ^ 2 := by
    rw [pow_succ, pow_two, hsq]
    ring
  have hexp : (q ^ t) ^ 2 = q ^ (s + 1) := by
    rw [pow_two, ← pow_add]
    congr 1
    omega
  rw [hexp, hkey, hpow]

/-! ### The 2-adic constraint `q ≡ 11 (mod 16)`, `h ≡ 13 (mod 16)` -/

/-- **`q ≡ 11 (mod 16)`.**  `q^s = 2h+1` and `h ≡ 5 (mod 8)` give `q^s ≡ 11 (mod 16)`; combined
with the eliminated form (`2^(r+1) ≡ 0 (mod 16)` because `r ≥ 6`) and `s+1 ≡ 2 (mod 4)` this forces
`q ≡ 11 (mod 16)`: for `q ≡ 3 (mod 16)` one would get `q^(s+1) ≡ 3·9^{(s-1)/4} ≠ 9`.  Concretely,
`q^(s+1) = (q^2)^t` with `t` odd and `q^2 ≡ 9 (mod 16)`, so `q^(s+1) ≡ 9 (mod 16)`, whence
`q - 2 ≡ 9 (mod 16)`. -/
lemma q_mod_sixteen {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1)
    (hr4 : r % 4 = 2) (hs4 : s % 4 = 1) : q % 16 = 11 := by
  have hr6 : 6 ≤ r := six_le_r hq hh hr4 e
  have hid := main_identity hh hr e e'
  have hq2 : 2 ≤ q := hq.two_le
  -- `q^2 ≡ 9 (mod 16)`
  have hsq : q ^ 2 % 16 = 9 := pow_two_mod_sixteen hq8
  -- `s + 1 = 2 * t` with `t` odd
  obtain ⟨t, ht⟩ : ∃ t, s + 1 = 2 * t := ⟨(s + 1) / 2, by omega⟩
  have htodd : t % 2 = 1 := by omega
  -- `q^(s+1) ≡ 9 (mod 16)`
  have hL : q ^ (s + 1) % 16 = 9 := by
    rw [ht, pow_mul, Nat.pow_mod, hsq]
    exact nine_pow_odd_mod_sixteen htodd
  -- the eliminated form
  have hsub : q ^ (s + 1) = 2 ^ (r + 1) + (q - 2) := by omega
  have h2r : 2 ^ (r + 1) % 16 = 0 := two_pow_mod_sixteen (by omega)
  have hR : q ^ (s + 1) % 16 = (q - 2) % 16 := by
    rw [hsub, Nat.add_mod, h2r, Nat.zero_add, Nat.mod_mod]
  omega

/-- **`h ≡ 13 (mod 16)`**: `q ≡ 11 (mod 16)` and `q*h = 2^r - 1 ≡ 15 (mod 16)`. -/
lemma h_mod_sixteen {q r h : ℕ} (hq16 : q % 16 = 11) (hr4 : 4 ≤ r)
    (e : 2 ^ r = q * h + 1) : h % 16 = 13 := by
  have h2r : 2 ^ r % 16 = 0 := two_pow_mod_sixteen hr4
  have hqh : q * h % 16 = 15 := by
    have h1 : (q * h + 1) % 16 = 0 := by rw [← e]; exact h2r
    omega
  rw [Nat.mul_mod, hq16] at hqh
  set m := h % 16 with hm
  have hlt : m < 16 := by rw [hm]; exact Nat.mod_lt _ (by norm_num)
  interval_cases m <;> omega

/-! ### Odd-modulus constraints: `3 ∣ h`, `h ≡ 1 (mod 5)` -/

lemma sixteen_pow_mod_five (k : ℕ) : 16 ^ k % 5 = 1 := by
  induction k with
  | zero => norm_num
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih]

/-- `r ≡ 2 (mod 4)` gives `2^r ≡ 4 (mod 5)`. -/
lemma two_pow_mod_five {r : ℕ} (hr4 : r % 4 = 2) : 2 ^ r % 5 = 4 := by
  obtain ⟨k, hk⟩ : ∃ k, r = 4 * k + 2 := ⟨r / 4, by omega⟩
  rw [hk, pow_add, pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num, Nat.mul_mod,
    sixteen_pow_mod_five k, Nat.one_mul]
  norm_num

/-- **`3 ∣ h`**: `r` is even, so `2^r ≡ 1 (mod 3)`, hence `q*h ≡ 0 (mod 3)`, and `q ≡ 1 (mod 3)`
because `q ≡ 19 (mod 24)`. -/
lemma three_dvd_h {q r h : ℕ} (hq3 : q % 3 = 1) (hr2 : r % 2 = 0) (hh : 1 < h)
    (e : 2 ^ r = q * h + 1) : 3 ∣ h := by
  have h2r : 2 ^ r % 3 = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
    rw [hk, pow_mul, Nat.pow_mod]
    norm_num
  have hqh : q * h % 3 = 0 := by
    have h1 : (q * h + 1) % 3 = 1 := by rw [← e]; exact h2r
    omega
  rw [Nat.mul_mod, hq3, Nat.one_mul, Nat.mod_mod] at hqh
  exact Nat.dvd_of_mod_eq_zero hqh

/-- **`h ≡ 1 (mod 5)`**: `r ≡ 2 (mod 4)` gives `2^r ≡ 4 (mod 5)`, so `q*h ≡ 3 (mod 5)`, and
`q ≡ 3 (mod 5)` is invertible. -/
lemma h_mod_five {q r h : ℕ} (hq5 : q % 5 = 3) (hr4 : r % 4 = 2) (hh : 1 < h)
    (e : 2 ^ r = q * h + 1) : h % 5 = 1 := by
  have h2r : 2 ^ r % 5 = 4 := two_pow_mod_five hr4
  have hqh : q * h % 5 = 3 := by
    have h1 : (q * h + 1) % 5 = 4 := by rw [← e]; exact h2r
    omega
  rw [Nat.mul_mod, hq5] at hqh
  set m := h % 5 with hm
  have hlt : m < 5 := by rw [hm]; exact Nat.mod_lt _ (by norm_num)
  interval_cases m <;> omega

/-! ### The combined congruences `q ≡ 43 (mod 240)`, `h ≡ 141 (mod 240)` -/

/-- `q ≡ 43 (mod 240)`: `q ≡ 19 (mod 24)`, `q ≡ 3 (mod 5)`, `q ≡ 11 (mod 16)`. -/
lemma q_mod_240 {q : ℕ} (hq24 : q % 24 = 19) (hq5 : q % 5 = 3) (hq16 : q % 16 = 11) :
    q % 240 = 43 := by
  omega

/-- `h ≡ 141 (mod 240)`: `h ≡ 13 (mod 16)`, `3 ∣ h`, `h ≡ 1 (mod 5)`. -/
lemma h_mod_240 {h : ℕ} (h16 : h % 16 = 13) (h3 : 3 ∣ h) (h5 : h % 5 = 1) :
    h % 240 = 141 := by
  omega

/-! ### The split of `2^r - 1` into two coprime factors, and `q` on exactly one of them -/

/-- `2^r - 1 = (2^(r/2) - 1) * (2^(r/2) + 1)` for even `r`. -/
lemma two_pow_factor {r : ℕ} (hr2 : r % 2 = 0) :
    2 ^ r - 1 = (2 ^ (r / 2) - 1) * (2 ^ (r / 2) + 1) := by
  have hm : r = r / 2 * 2 := by omega
  nth_rewrite 1 [hm]
  rw [pow_mul, Nat.sq_sub_sq (2 ^ (r / 2)) 1]
  ring

/-- **`q` divides exactly one of `2^(r/2) - 1`, `2^(r/2) + 1`.**  The two factors are coprime
(they are odd and differ by `2`), and `q` is an odd prime dividing their product `2^r - 1`. -/
lemma q_dvd_exactly_one {q r h : ℕ} (hq : q.Prime) (hr : 0 < r) (hr2 : r % 2 = 0)
    (e : 2 ^ r = q * h + 1) :
    (q ∣ 2 ^ (r / 2) - 1 ∧ ¬ q ∣ 2 ^ (r / 2) + 1) ∨
      (q ∣ 2 ^ (r / 2) + 1 ∧ ¬ q ∣ 2 ^ (r / 2) - 1) := by
  have hodd : (2 ^ r - 1) % 2 = 1 := by
    have h2r : 2 ^ r % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [hk, pow_succ]; omega
    omega
  have hqh0 : q ∣ 2 ^ r - 1 := ⟨h, by omega⟩
  rw [two_pow_factor hr2] at hqh0
  have hdisj : q ∣ 2 ^ (r / 2) - 1 ∨ q ∣ 2 ^ (r / 2) + 1 := hq.dvd_mul.mp hqh0
  have hnotboth : ¬ (q ∣ 2 ^ (r / 2) - 1 ∧ q ∣ 2 ^ (r / 2) + 1) := by
    rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := h2
    obtain ⟨b, hb⟩ := h1
    have hu : 1 ≤ 2 ^ (r / 2) := Nat.one_le_two_pow
    have hba : q * b ≤ q * a := by omega
    have hba' : b ≤ a := Nat.le_of_mul_le_mul_left hba (by have := hq.two_le; omega)
    have hd : q ∣ 2 := ⟨a - b, by
      have h2eq : 2 = 2 ^ (r / 2) + 1 - (2 ^ (r / 2) - 1) := by omega
      rw [h2eq, ha, hb, ← Nat.mul_sub]⟩
    have hq2 : q = 2 := by
      have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hd
      have := hq.two_le
      omega
    subst hq2
    have hz : (2 ^ r - 1) % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp ⟨h, by omega⟩
    omega
  rcases hdisj with h | h
  · exact Or.inl ⟨h, fun h2 => hnotboth ⟨h, h2⟩⟩
  · exact Or.inr ⟨h, fun h1 => hnotboth ⟨h1, h⟩⟩

/-! ### The `q ∣ 2^(r/2) - 1` branch: `4*k+1 = q*f` -/

/-- **Branch identity for `q ∣ 2^(r/2) - 1`.**  Write `2^(r/2) - 1 = q*k`.  Then
`h = (2^(r/2)+1)*k` and `q^s = 2*h+1 = 2*q*k^2 + 4*k + 1`, so `4*k + 1 = q*f` with
`f = q^(s-1) - 2*k^2`.  (The companion branch `q ∣ 2^(r/2)+1` gives `4*k - 1 = q*f`.) -/
lemma q_dvd_four_mul_add_one {q r s h : ℕ} (hq : q.Prime) (hh : 1 < h) (hr : 0 < r)
    (hs : 0 < s) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) (hr2 : r % 2 = 0)
    (hdvd : q ∣ 2 ^ (r / 2) - 1) :
    ∃ k f : ℕ, 2 ^ (r / 2) - 1 = q * k ∧ 4 * k + 1 = q * f := by
  obtain ⟨k, hk⟩ := hdvd
  have hu : 1 ≤ 2 ^ (r / 2) := Nat.one_le_two_pow
  have hq0 : 0 < q := hq.pos
  have hqh : q * h = 2 ^ r - 1 := by omega
  have hh_eq : h = (2 ^ (r / 2) + 1) * k := by
    have h1 : q * h = (2 ^ (r / 2) - 1) * (2 ^ (r / 2) + 1) := by
      rw [← two_pow_factor hr2]; exact hqh
    have h2 : q * h = q * ((2 ^ (r / 2) + 1) * k) := by
      rw [h1, hk]; ring
    exact Nat.mul_left_cancel hq0 h2
  have hu_eq : 2 ^ (r / 2) + 1 = q * k + 2 := by omega
  have hqs : q ^ s = 2 * ((q * k + 2) * k) + 1 := by
    rw [e', hh_eq, hu_eq]
  have hqs1 : q ^ s = q * q ^ (s - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hmain : q * q ^ (s - 1) = 2 * q * k ^ 2 + (4 * k + 1) := by
    rw [← hqs1, hqs]
    ring
  refine ⟨k, q ^ (s - 1) - 2 * k ^ 2, hk, ?_⟩
  have hmul : q * (2 * k ^ 2) = 2 * q * k ^ 2 := by ring
  rw [Nat.mul_sub, hmul]
  omega

/-! ### The refined single-factor branch: `q² ∣ 4·2^(r/2) ± (q - 4)`

In the branch `q ∣ 2^(r/2) + 1` (resp. `q ∣ 2^(r/2) - 1`) write `2^(r/2) + 1 = q*k` (resp.
`2^(r/2) - 1 = q*k`).  Then `h = k*(2^(r/2) - 1)` (resp. `h = k*(2^(r/2) + 1)`) and the equation
`q^s = 2h+1` gives `q^s = 2qk² ∓ 4k + 1`, so `q ∣ 4k ∓ 1`, i.e. `q² ∣ 4·2^(r/2) + (4 - q)`
(resp. `q² ∣ 4·2^(r/2) + (q - 4)`).  This is a genuine strengthening: it is a congruence modulo
`q²`, not just modulo `q`. -/

/-! ### Odd-prime constraints: the surviving residue tables for `p = 7, 13, 17`

For a prime `p` the eliminated form `q^(s+1) + 2 = 2^(r+1) + q` holds in `ZMod p`.  Since
`r ≡ 2 (mod 4)` and `s ≡ 1 (mod 4)`, the exponents can be reduced modulo `D = lcm(4, p-1)`, and a
finite check (`decide`) then decides exactly which residues `(q, r, s) mod (p, D, D)` survive. -/

/-- `(r % 12) % 4 = 2` when `r % 4 = 2` (used to feed `r % 12` as a `Fin 12`). -/
lemma mod_twelve_mod_four_of {r : ℕ} (h : r % 4 = 2) : r % 12 % 4 = 2 := by
  obtain ⟨t, ht⟩ : ∃ t, r = 4 * t + 2 := ⟨r / 4, by omega⟩
  rw [ht]; omega

/-- `(s % 12) % 4 = 1` when `s % 4 = 1`. -/
lemma mod_twelve_mod_four_of_one {s : ℕ} (h : s % 4 = 1) : s % 12 % 4 = 1 := by
  obtain ⟨t, ht⟩ : ∃ t, s = 4 * t + 1 := ⟨s / 4, by omega⟩
  rw [ht]; omega

/-- **`q ≡ 4 (mod 13)` pins down `r` and `s` modulo 12.**  Since `q ≡ 43 (mod 240)` gives
`q ≡ 4 (mod 13)`, every solution of this family has `r ≡ 10 (mod 12)` and `s ≡ 9 (mod 12)`; in
particular `3 ∣ s` and `r ≡ 1 (mod 3)`. -/
lemma mod13_r_s {q r s h : ℕ} (hq13 : q % 13 = 4) (hh : 1 < h) (hr : 0 < r)
    (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) (hr4 : r % 4 = 2) (hs4 : s % 4 = 1) :
    r % 12 = 10 ∧ s % 12 = 9 := by
  have hid := main_identity hh hr e e'
  have hZ : (q : ZMod 13) ^ (s + 1) + 2 = (2 : ZMod 13) ^ (r + 1) + (q : ZMod 13) := by
    have h := congrArg (fun x : ℕ => (x : ZMod 13)) hid
    push_cast at h
    simpa using h
  have hqc : (q : ZMod 13) = 4 := by
    change (q : ZMod 13) = ((4 : ℕ) : ZMod 13)
    rw [ZMod.natCast_eq_natCast_iff' q 4 13]
    omega
  rw [hqc] at hZ
  have hq12 : (4 : ZMod 13) ^ 12 = 1 := by decide
  have h212 : (2 : ZMod 13) ^ 12 = 1 := by decide
  rw [pow_eq_pow_mod (s + 1) hq12, pow_eq_pow_mod (r + 1) h212] at hZ
  have hs12 : (s + 1) % 12 = s % 12 + 1 := by omega
  have hr12 : (r + 1) % 12 = r % 12 + 1 := by omega
  rw [hs12, hr12] at hZ
  have hkey : ∀ r0 s0 : Fin 12, r0.val % 4 = 2 → s0.val % 4 = 1 →
      ((4 : ZMod 13) ^ (s0.val + 1) + 2 = (2 : ZMod 13) ^ (r0.val + 1) + 4 →
        (r0.val = 10 ∧ s0.val = 9)) := by decide
  exact hkey ⟨r % 12, Nat.mod_lt _ (by norm_num)⟩ ⟨s % 12, Nat.mod_lt _ (by norm_num)⟩
    (mod_twelve_mod_four_of hr4) (mod_twelve_mod_four_of_one hs4) hZ

/-- **`q mod 13 ∈ {3,4,6,7,9,10,11}`**: the residues `1,2,5,8,12 (mod 13)` are impossible (and so is
`0`, as `q = 13` is excluded by `q % 8 = 3`).  The full mod-13 table additionally pins
`(r,s) mod 12` for each surviving residue; for `q ≡ 4 (mod 13)` this is `mod13_r_s` below. -/
lemma q_mod_thirteen {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h) (hr : 0 < r)
    (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) (hr4 : r % 4 = 2) (hs4 : s % 4 = 1) :
    q % 13 = 3 ∨ q % 13 = 4 ∨ q % 13 = 6 ∨ q % 13 = 7 ∨ q % 13 = 9 ∨ q % 13 = 10 ∨
      q % 13 = 11 := by
  have hid := main_identity hh hr e e'
  have hZ : (q : ZMod 13) ^ (s + 1) + 2 = (2 : ZMod 13) ^ (r + 1) + (q : ZMod 13) := by
    have h := congrArg (fun x : ℕ => (x : ZMod 13)) hid
    push_cast at h
    simpa using h
  have hcast : (q : ZMod 13) = ((q % 13 : ℕ) : ZMod 13) := (ZMod.natCast_mod q 13).symm
  rw [hcast] at hZ
  have hne : q % 13 ≠ 0 := by
    rintro h0
    have hd : 13 ∣ q := Nat.dvd_of_mod_eq_zero h0
    have hqeq : q = 13 := (hq.dvd_iff_eq (by norm_num)).mp hd
    rw [hqeq] at hq8; omega
  have hq12 : ((q % 13 : ℕ) : ZMod 13) ^ 12 = 1 := by
    set m := q % 13 with hm
    have hlt : m < 13 := by rw [hm]; exact Nat.mod_lt _ (by norm_num)
    rcases Nat.eq_zero_or_pos m with h0 | hp
    · exact absurd h0 hne
    · interval_cases m <;> decide
  have h212 : (2 : ZMod 13) ^ 12 = 1 := by decide
  have hs12 : (s + 1) % 12 = s % 12 + 1 := by omega
  have hr12 : (r + 1) % 12 = r % 12 + 1 := by omega
  rw [pow_eq_pow_mod (s + 1) hq12, pow_eq_pow_mod (r + 1) h212] at hZ
  rw [hs12, hr12] at hZ
  have hkey : ∀ a : Fin 13, ∀ r0 s0 : Fin 12, r0.val % 4 = 2 → s0.val % 4 = 1 →
      (((a.val : ℕ) : ZMod 13) ^ (s0.val + 1) + 2 = (2 : ZMod 13) ^ (r0.val + 1) +
          ((a.val : ℕ) : ZMod 13) →
        (a.val = 3 ∨ a.val = 4 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 9 ∨ a.val = 10 ∨
          a.val = 11)) := by decide
  have := hkey ⟨q % 13, Nat.mod_lt _ (by norm_num)⟩
    ⟨r % 12, Nat.mod_lt _ (by norm_num)⟩ ⟨s % 12, Nat.mod_lt _ (by norm_num)⟩
    (mod_twelve_mod_four_of hr4) (mod_twelve_mod_four_of_one hs4) hZ
  omega

/-- **`q ≡ 3`, `12` or `15 (mod 17)`.** -/
lemma q_mod_seventeen {q r s h : ℕ} (hq : q.Prime) (hq240 : q % 240 = 43) (hh : 1 < h)
    (hr : 0 < r) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1)
    (hr4 : r % 4 = 2) (hs4 : s % 4 = 1) :
    q % 17 = 3 ∨ q % 17 = 12 ∨ q % 17 = 15 := by
  have hid := main_identity hh hr e e'
  have hZ : (q : ZMod 17) ^ (s + 1) + 2 = (2 : ZMod 17) ^ (r + 1) + (q : ZMod 17) := by
    have h := congrArg (fun x : ℕ => (x : ZMod 17)) hid
    push_cast at h
    simpa using h
  have hne : q % 17 ≠ 0 := by
    rintro h0
    have hd : 17 ∣ q := Nat.dvd_of_mod_eq_zero h0
    have hqeq : q = 17 := (hq.dvd_iff_eq (by norm_num)).mp hd
    rw [hqeq] at hq240; omega
  have hcast : (q : ZMod 17) = ((q % 17 : ℕ) : ZMod 17) := (ZMod.natCast_mod q 17).symm
  rw [hcast] at hZ
  have hq16 : ((q % 17 : ℕ) : ZMod 17) ^ 16 = 1 := by
    set m := q % 17 with hm
    have hlt : m < 17 := by rw [hm]; exact Nat.mod_lt _ (by norm_num)
    have hp : 1 ≤ m := by omega
    interval_cases m <;> decide
  have h216 : (2 : ZMod 17) ^ 16 = 1 := by decide
  rw [pow_eq_pow_mod (s + 1) hq16, pow_eq_pow_mod (r + 1) h216] at hZ
  have hs16 : (s + 1) % 16 = s % 16 + 1 := by omega
  have hr16 : (r + 1) % 16 = r % 16 + 1 := by omega
  rw [hs16, hr16] at hZ
  have hkey : ∀ a : Fin 17, ∀ r0 s0 : Fin 16, r0.val % 4 = 2 → s0.val % 4 = 1 →
      (((a.val : ℕ) : ZMod 17) ^ (s0.val + 1) + 2 = (2 : ZMod 17) ^ (r0.val + 1) +
          ((a.val : ℕ) : ZMod 17) → (a.val = 3 ∨ a.val = 12 ∨ a.val = 15)) := by decide
  have hr4' : r % 16 % 4 = 2 := by
    obtain ⟨t, ht⟩ : ∃ t, r = 4 * t + 2 := ⟨r / 4, by omega⟩
    rw [ht]; omega
  have hs4' : s % 16 % 4 = 1 := by
    obtain ⟨t, ht⟩ : ∃ t, s = 4 * t + 1 := ⟨s / 4, by omega⟩
    rw [ht]; omega
  have := hkey ⟨q % 17, Nat.mod_lt _ (by norm_num)⟩
    ⟨r % 16, Nat.mod_lt _ (by norm_num)⟩ ⟨s % 16, Nat.mod_lt _ (by norm_num)⟩ hr4' hs4' hZ
  omega

/-! ### The mod-32 table relating `t = (s+1)/2` to `q mod 32` -/

lemma four_sq_mod_32 {a : ℕ} (h : a % 8 = 3) : a ^ 2 % 32 = 9 ∨ a ^ 2 % 32 = 25 := by
  have h4 : a % 32 = 3 ∨ a % 32 = 11 ∨ a % 32 = 19 ∨ a % 32 = 27 := by omega
  rw [pow_two, Nat.mul_mod]
  rcases h4 with h' | h' | h' | h' <;> rw [h'] <;> norm_num

/-- **`q ≡ 27 (mod 32)` when `t ≡ 1 (mod 4)`, `q ≡ 11 (mod 32)` when `t ≡ 3 (mod 4)`**, where
`t = (s+1)/2`.  Equivalently: `s ≡ 1 (mod 8) ⟹ q ≡ 27 (mod 32)` and `s ≡ 5 (mod 8) ⟹ q ≡ 11
(mod 32)` (given `s ≡ 1 (mod 4)` and `q ≡ 3 (mod 8)`). -/
lemma q_mod_32 {q r s h t : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h) (hr : 0 < r)
    (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) (hr4 : r % 4 = 2) (hs4 : s % 4 = 1)
    (ht : s + 1 = 2 * t) :
    (t % 4 = 1 → q % 32 = 27) ∧ (t % 4 = 3 → q % 32 = 11) := by
  have hr6 : 6 ≤ r := six_le_r hq hh hr4 e
  have hid := main_identity hh hr e e'
  have hZ : (q : ZMod 32) ^ (s + 1) + 2 = (2 : ZMod 32) ^ (r + 1) + (q : ZMod 32) := by
    have h := congrArg (fun x : ℕ => (x : ZMod 32)) hid
    push_cast at h
    simpa using h
  -- the power of two vanishes modulo 32
  have h2zero : (2 : ZMod 32) ^ (r + 1) = 0 := by
    have h5 : (2 : ZMod 32) ^ 5 = 0 := by decide
    obtain ⟨j, hj⟩ : ∃ j, r + 1 = 5 + j := ⟨r - 4, by omega⟩
    rw [hj, pow_add, h5, zero_mul]
  rw [h2zero] at hZ
  rw [zero_add] at hZ
  -- `t` is odd and `q^(s+1) = (q^2)^t`
  have htodd : t % 2 = 1 := by omega
  have hsq : (q : ZMod 32) ^ (s + 1) = ((q : ZMod 32) ^ 2) ^ t := by
    rw [ht, pow_mul]
  rw [hsq] at hZ
  -- period 4 of `(q^2)`
  have hcast : (q : ZMod 32) = ((q % 32 : ℕ) : ZMod 32) := (ZMod.natCast_mod q 32).symm
  have hper : (((q % 32 : ℕ) : ZMod 32) ^ 2) ^ 4 = 1 := by
    have h4 : q % 32 = 3 ∨ q % 32 = 11 ∨ q % 32 = 19 ∨ q % 32 = 27 := by omega
    rcases h4 with h' | h' | h' | h' <;> rw [h'] <;> decide
  rw [hcast] at hZ
  rw [pow_eq_pow_mod t hper] at hZ
  have hkey : ∀ a : Fin 32, a.val % 8 = 3 → ∀ t0 : Fin 4, t0.val % 2 = 1 →
      ((((a.val : ℕ) : ZMod 32) ^ 2) ^ t0.val + 2 = ((a.val : ℕ) : ZMod 32) →
        ((t0.val = 1 → a.val = 27) ∧ (t0.val = 3 → a.val = 11))) := by decide
  have hq8' : q % 32 % 8 = 3 := by
    obtain ⟨k, hk⟩ : ∃ k, q = 8 * k + 3 := ⟨q / 8, by omega⟩
    rw [hk]; omega
  have htodd' : t % 4 % 2 = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
    rw [hk]; omega
  have hinst := hkey ⟨q % 32, Nat.mod_lt _ (by norm_num)⟩ hq8'
    ⟨t % 4, Nat.mod_lt _ (by norm_num)⟩ htodd' hZ
  exact ⟨fun h1 => hinst.1 (by omega), fun h3 => hinst.2 (by omega)⟩

end OMA.A308394R2

namespace OMA.A308394H1

/-! ### Structural lemma: `s ≠ 1`, hence `3 ≤ s` (no Ramanujan–Nagell needed) -/

set_option maxHeartbeats 1000000 in
lemma s_ne_one {q r s h : ℕ} (hq : q.Prime) (hh : 1 < h) (hr : 0 < r) (hs : 0 < s)
    (hr2 : r % 2 = 0) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) : s ≠ 1 := by
  intro hs1
  subst hs1
  have hq2 : 2 ≤ q := hq.two_le
  have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  have hq1 : q = 2 * h + 1 := by simpa using e'
  -- `q * h = (2^u)^2 - 1`
  obtain ⟨u, hu⟩ : ∃ u, r = 2 * u := ⟨r / 2, by omega⟩
  have hp : 2 ^ r = (2 ^ u) ^ 2 := by rw [hu, Nat.mul_comm 2 u, pow_mul]
  have hu1 : 1 ≤ u := by omega
  have h2u2 : 2 ≤ 2 ^ u := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu1
  have h2u : 1 ≤ 2 ^ u := by omega
  have hqhN : q * h = (2 ^ u) ^ 2 - 1 := by
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega
  have hqhZ : (q : ℤ) * (h : ℤ) = ((2 : ℤ) ^ u) ^ 2 - 1 := by
    have hle : 1 ≤ (2 ^ u) ^ 2 := by
      have h0 : (0:ℕ) < (2 ^ u) ^ 2 := pow_pos (by positivity) 2
      omega
    have hc : (((2 ^ u) ^ 2 - 1 : ℕ) : ℤ) = ((2 : ℤ) ^ u) ^ 2 - 1 := by
      rw [Nat.cast_sub hle]; push_cast; ring
    have := congrArg (fun n : ℕ => (n : ℤ)) hqhN
    push_cast at this
    rw [hc] at this
    exact this
  have hfac : q * h = (2 ^ u + 1) * (2 ^ u - 1) := by
    have h1 : (2 ^ u) ^ 2 - 1 = (2 ^ u + 1) * (2 ^ u - 1) := by
      simpa using Nat.sq_sub_sq (2 ^ u) 1
    rw [hqhN, h1]
  have hdiv : q ∣ (2 ^ u + 1) * (2 ^ u - 1) := ⟨h, hfac.symm⟩
  have hq1Z : (q : ℤ) = 2 * (h : ℤ) + 1 := by exact_mod_cast hq1
  rcases hq.dvd_mul.mp hdiv with hA | hB
  · -- branch A: `2^u + 1 = q * b`
    obtain ⟨b, hb⟩ : ∃ b, 2 ^ u + 1 = q * b := hA
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h0 | h
      · rw [h0, Nat.mul_zero] at hb; omega
      · exact h
    have hxN : 2 ^ u = q * b - 1 := by omega
    have hxZ : ((2 : ℤ) ^ u) = (q : ℤ) * (b : ℤ) - 1 := by
      have hle : 1 ≤ q * b := by nlinarith
      have hc : ((q * b - 1 : ℕ) : ℤ) = (q : ℤ) * (b : ℤ) - 1 := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have := congrArg (fun n : ℕ => (n : ℤ)) hxN
      push_cast at this
      rw [hc] at this
      linarith
    have hhZ : (h : ℤ) = (q : ℤ) * (b : ℤ) ^ 2 - 2 * (b : ℤ) := by
      have hqne : (q : ℤ) ≠ 0 := ne_of_gt hqpos
      have hstep : ((2 : ℤ) ^ u) ^ 2 - 1 = (q : ℤ) * ((q : ℤ) * (b : ℤ) ^ 2 - 2 * (b : ℤ)) := by
        rw [hxZ]; ring
      have hmain : (q : ℤ) * (h : ℤ) = (q : ℤ) * ((q : ℤ) * (b : ℤ) ^ 2 - 2 * (b : ℤ)) := by
        rw [hqhZ, hstep]
      exact mul_left_cancel₀ hqne hmain
    have hkey : (q : ℤ) * (2 * (b : ℤ) ^ 2 - 1) = 4 * (b : ℤ) - 1 := by
      have htmp : 2 * (h : ℤ) + 1 = 2 * ((q : ℤ) * (b : ℤ) ^ 2 - 2 * (b : ℤ)) + 1 := by rw [hhZ]
      have hqq : (q : ℤ) = 2 * ((q : ℤ) * (b : ℤ) ^ 2 - 2 * (b : ℤ)) + 1 := hq1Z.trans htmp
      nlinarith [hqq]
    rcases Nat.lt_or_ge b 2 with hb2 | hb2
    · interval_cases b
      have hq3 : (q : ℤ) = 3 := by nlinarith [hkey]
      have hh1 : (h : ℤ) = 1 := by rw [hhZ, hq3]; norm_num
      have : h = 1 := by exact_mod_cast hh1
      omega
    · have hb2' : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb2
      have hq2' : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
      have hsq : (2 : ℤ) ≤ (b : ℤ) ^ 2 - (b : ℤ) := by nlinarith [hb2']
      nlinarith [hkey, hq2', hsq]
  · -- branch B: `2^u - 1 = q * k`
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ u - 1 = q * k := hB
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h
      · rw [h0, Nat.mul_zero] at hk
        have h1 : 1 ≤ 2 ^ u - 1 := by omega
        omega
      · exact h
    have hxN : 2 ^ u = q * k + 1 := by
      rw [← Nat.sub_add_cancel h2u, hk]
    have hxZ : ((2 : ℤ) ^ u) = (q : ℤ) * (k : ℤ) + 1 := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hxN
      push_cast at this
      linarith
    have hhZ : (h : ℤ) = (q : ℤ) * (k : ℤ) ^ 2 + 2 * (k : ℤ) := by
      have hqne : (q : ℤ) ≠ 0 := ne_of_gt hqpos
      have hstep : ((2 : ℤ) ^ u) ^ 2 - 1 = (q : ℤ) * ((q : ℤ) * (k : ℤ) ^ 2 + 2 * (k : ℤ)) := by
        rw [hxZ]; ring
      have hmain : (q : ℤ) * (h : ℤ) = (q : ℤ) * ((q : ℤ) * (k : ℤ) ^ 2 + 2 * (k : ℤ)) := by
        rw [hqhZ, hstep]
      exact mul_left_cancel₀ hqne hmain
    have hq2' : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
    have hk1' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
    have hk2 : (1 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith [hk1']
    have htmp : 2 * (h : ℤ) + 1 = 2 * ((q : ℤ) * (k : ℤ) ^ 2 + 2 * (k : ℤ)) + 1 := by rw [hhZ]
    have hcontra : (q : ℤ) = 2 * ((q : ℤ) * (k : ℤ) ^ 2 + 2 * (k : ℤ)) + 1 := hq1Z.trans htmp
    nlinarith [hcontra, hq2', hk2]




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

/-- `s ≥ 3`: `s ≠ 1` from the factorisation of `2^r - 1`, and `s` is odd. -/
lemma three_le_s {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h) (hr : 0 < r)
    (hs : 0 < s) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) : 3 ≤ s := by
  have hr2 : r % 2 = 0 := r_even hq8 hh hr hs e e'
  have hsodd : s % 2 = 1 := s_odd hq hq8 hh hr e e'
  have hne : s ≠ 1 := s_ne_one hq hh hr hs hr2 e e'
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


namespace OMA.R_oeis_a308394_R1_H1_R7
open OMA.A308394H1

theorem main : H1 → H2 → OMA.R_oeis_a308394_R1.H1 := by
  intro h1 h2 q r s h hq hq8 hh hr hs e e'
  rcases q_cases hq hq8 hh hr hs e e' with hq3 | hq24
  · exact q_three_case hq hq8 hh hr hs e e' hq3
  · have hr2 : r % 2 = 0 := r_even hq8 hh hr hs e e'
    have h24 : h % 24 = 21 := h_mod_24 hq hq8 hh hr hs e e' hq24
    rcases five_cases hq hq8 hh hr hs e e' hq24 hr2 with
      ⟨hq5, hr4⟩ | ⟨hq5, hr4, hs4⟩
    · -- `q % 5 = 1`, `4 ∣ r`: `5 ∣ h`, so `h % 120 = 45`
      obtain ⟨k, hk⟩ : ∃ k, h = 5 * k := residual_r0_five hq hq8 hh hr hs e e' hq24 hq5 hr4
      have hs3 : 3 ≤ s := three_le_s hq hq8 hh hr hs e e'
      exact h1 q r s h hq hq8 hh hr hs (by omega) hr4 (by omega) hs3 e e'
    · -- `q % 5 = 3`, `r ≡ 2`, `s ≡ 1 (mod 4)`: pin `q` and `h` mod 240, and `q` mod 17
      have hq16 : q % 16 = 11 :=
        OMA.A308394R2.q_mod_sixteen hq hq8 hh hr e e' hr4 hs4
      have hr6 : 6 ≤ r := OMA.A308394R2.six_le_r hq hh hr4 e
      have hh16 : h % 16 = 13 := OMA.A308394R2.h_mod_sixteen hq16 (by omega) e
      have hq3' : q % 3 = 1 := by omega
      have h3h : 3 ∣ h := OMA.A308394R2.three_dvd_h hq3' hr2 hh e
      have h5h : h % 5 = 1 := OMA.A308394R2.h_mod_five hq5 hr4 hh e
      have hq240 : q % 240 = 43 := OMA.A308394R2.q_mod_240 hq24 hq5 hq16
      have hh240 : h % 240 = 141 := OMA.A308394R2.h_mod_240 hh16 h3h h5h
      have hs3 : 3 ≤ s := three_le_s hq hq8 hh hr hs e e'
      have hs5 : 5 ≤ s := by omega
      exact h2 q r s h hq hq8 hh hr hs hq240 hr4 hs4 hh240
        (OMA.A308394R2.q_mod_seventeen hq hq240 hh hr e e' hr4 hs4) hs5 e e'

end OMA.R_oeis_a308394_R1_H1_R7
