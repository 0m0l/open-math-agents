import OMAReductions.R_Erdos699_erdos_699_R3_H2_R1

-- Reduction Erdos699.erdos_699.R3.H2.R1.H4.R1 of step Erdos699.erdos_699.R3.H2.R1.H4
-- Credit: @goldjoshua81-dev

/-!
# Erdős 699: the band `j ≤ i · max(6, 2 log² i)` (C = 2), conditional on Dusart 2010

The step `H4` of `R3.H2.R1` is the remainder `j > i · max(6, log² i)`. This reduction
settles the next band, `i · max(6, log² i) < j ≤ i · max(6, 2 log² i)`, and leaves
`j > i · max(6, 2 log² i)` (`H4` below) as the new remainder.

The route is the one of the parent (counting lemma `n ^ (i - π'(i)) ≤ j ^ i`, a prime in the window
`(n - i, n]`), with the constant `2` in the band. Two published results of P. Dusart,
*Estimates of some functions over primes without R.H.* (2010), arXiv:1002.0442, stay explicit
hypotheses (not in Mathlib): `H1` (Proposition 6.8) and `H2` (Theorem 6.9, bound (6.5)).
`H3` is finite (three parts, below); `H4` is the new remainder.
* `i ≥ 1024`: `H2` gives `n < 25 i log² i` (the constant: `π'(i) (ln 25 + ln(i ln² i)) < i (ln 25 - ln 2)`,
  margin about 0.10 on 2.50), then `H1` or the 112-gap chain (first part of `H3`) gives a prime in `(n - i, n]`.
* `112 ≤ i ≤ 1023`: the finite table (third part of `H3`: `(97 i)^i < (4100 i)^(i - π'(i))`, 912 big-integer facts)
  gives `n < 4100 i`, so `n - i < 4099 i < 25 i · 165 ≤ 25 i log²(n - i)`; then `H1` or the chain.
* `i ≤ 111`: the second part of `H3`, finite (sieve certificate, `n ≤ 105366`).
-/

namespace OMA.R_Erdos699_erdos_699_R3_H2_R1_H4_R1

/-- Dusart 2010, Proposition 6.8 (arXiv:1002.0442). -/
def H1 : Prop := ∀ x : ℝ, 396738 ≤ x →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x * (1 + 1 / (25 * (Real.log x) ^ 2))

/-- Dusart 2010, Theorem 6.9, bound (6.5) (arXiv:1002.0442). -/
def H2 : Prop := ∀ x : ℝ, 1 < x →
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x / Real.log x * (1 + 1.2762 / Real.log x)

/-- Finite: a prime in every window `(x, x + 112]` with `2 ≤ x < 396738`; the band
`j ≤ i · max(6, 2 log² i)` for `i ≤ 111`; and the table `(97 i)^i < (4100 i)^(i - π'(i))` for
`112 ≤ i ≤ 1023`. -/
def H3 : Prop :=
  (∀ x : ℕ, 2 ≤ x → x < 396738 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 112) ∧
  (∀ n i j : ℕ, 1 ≤ i → i ≤ 111 → i < j → j ≤ n / 2 →
    (j : ℝ) ≤ i * max 6 (2 * Real.log i ^ 2) →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) ∧
  (∀ i : ℕ, 112 ≤ i → i ≤ 1023 → (97 * i) ^ i < (4100 * i) ^ (i - Nat.primeCounting' i))

/-- What is left of the step: `j > i · max(6, 2 log² i)`. -/
def H4 : Prop := ∀ n i j : ℕ, 1 ≤ i → 4 * i < j → j ≤ n / 2 →
    (i : ℝ) * max 6 (2 * Real.log i ^ 2) < j →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

open Real Finset
open OMA.R_Erdos699_erdos_699_R3_H2_R1 (counting no_prime_window primeCounting'_le log_25 div_logsq_mono log_112)

theorem log_1024 : (6.9314 : ℝ) ≤ Real.log 1024 := by
  have h : Real.log 1024 = 10 * Real.log 2 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; push_cast; ring
  have := Real.log_two_gt_d9
  rw [h]; linarith


/-- `2 ln L ≤ 2 + 0.2707 L` (tangent bound at `L = e²`). -/
theorem two_log_le' {L : ℝ} (hL : 0 < L) : 2 * Real.log L ≤ 2 + 0.2707 * L := by
  have he := Real.exp_one_gt_d9
  have hep : 0 < Real.exp 2 := Real.exp_pos 2
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have he2 : (7.389 : ℝ) ≤ Real.exp 2 := by rw [h2]; nlinarith
  have h := Real.log_le_sub_one_of_pos (show 0 < L / Real.exp 2 by positivity)
  rw [Real.log_div hL.ne' hep.ne', Real.log_exp] at h
  have : L / Real.exp 2 ≤ 0.13534 * L := by
    rw [div_le_iff₀ hep]; nlinarith
  linarith

/-- The cap claim: `π'(i) · ln(25 i ln²i) < i · (ln 25 − ln 2)` for `i ≥ 1024`. -/
theorem claim2 (hP : H2) {i : ℕ} (hi : 1024 ≤ i) :
    (Nat.primeCounting' i : ℝ) * Real.log (25 * i * Real.log i ^ 2) <
      i * (Real.log 25 - Real.log 2) := by
  have hI : (1024 : ℝ) ≤ i := by exact_mod_cast hi
  have hI0 : (0 : ℝ) < i := by linarith
  set L := Real.log i with hLdef
  have hL : 6.9314 ≤ L := le_trans log_1024 (Real.log_le_log (by norm_num) hI)
  have hL0 : 0 < L := by linarith
  obtain ⟨h25a, h25b⟩ := log_25
  have hX : Real.log (25 * i * L ^ 2) = Real.log 25 + L + 2 * Real.log L := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hI0.ne',
      Real.log_pow]; push_cast; ring
  have hlogL := two_log_le' hL0
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hXpos : 0 < Real.log 25 + L + 2 * Real.log L := by linarith
  have hq1 : (Nat.primeCounting' i : ℝ) ≤ Nat.primeCounting i := by
    exact_mod_cast Nat.monotone_primeCounting' (Nat.le_succ i)
  have hq2 : (Nat.primeCounting i : ℝ) ≤ i / L * (1 + 1.2762 / L) := by
    have := hP (i : ℝ) (by linarith)
    rwa [Nat.floor_natCast] at this
  have hF : 1.2762 / L ≤ 0.1842 := by rw [div_le_iff₀ hL0]; nlinarith
  have hG : (Real.log 25 + 2) / L ≤ 0.76 := by rw [div_le_iff₀ hL0]; nlinarith
  have hF0 : 0 ≤ 1.2762 / L := by positivity
  have hprod : (1 + 1.2762 / L) * ((Real.log 25 + L + 2 * Real.log L) / L) ≤ 2.45 := by
    have e : (Real.log 25 + L + 2 * Real.log L) / L ≤ 1.2707 + (Real.log 25 + 2) / L := by
      rw [div_le_iff₀ hL0, add_mul, div_mul_cancel₀ _ hL0.ne']
      nlinarith
    have g0 : 0 ≤ (Real.log 25 + L + 2 * Real.log L) / L := by positivity
    have e2 : (Real.log 25 + L + 2 * Real.log L) / L ≤ 2.04 := by linarith
    nlinarith
  have hl2 := Real.log_two_lt_d9
  rw [hX]
  calc (Nat.primeCounting' i : ℝ) * (Real.log 25 + L + 2 * Real.log L)
      ≤ (i / L * (1 + 1.2762 / L)) * (Real.log 25 + L + 2 * Real.log L) :=
        mul_le_mul_of_nonneg_right (hq1.trans hq2) hXpos.le
    _ = i * ((1 + 1.2762 / L) * ((Real.log 25 + L + 2 * Real.log L) / L)) := by field_simp
    _ ≤ i * 2.45 := mul_le_mul_of_nonneg_left hprod hI0.le
    _ < i * (Real.log 25 - Real.log 2) := by
      apply mul_lt_mul_of_pos_left _ hI0; linarith

/-- Cap: a counterexample with `i ≥ 1024`, `j ≤ 2 i ln² i` has `n < 25 i ln² i`. -/
theorem capC2 (hP : H2) {n i j : ℕ} (hi : 1024 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hj : (j : ℝ) ≤ i * (2 * Real.log i ^ 2)) (hbad : ¬ (∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j))) :
    (n : ℝ) < 25 * i * Real.log i ^ 2 := by
  by_contra hge
  push Not at hge
  set q := Nat.primeCounting' i
  have hq : q ≤ i := primeCounting'_le i
  have hc := counting (by omega) hij hjn hbad
  have hn0 : 0 < n := by omega
  have hI0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  set L := Real.log i
  have hL : 6.9314 ≤ L := le_trans log_1024 (Real.log_le_log (by norm_num) (by exact_mod_cast hi))
  set X : ℝ := 25 * i * L ^ 2 with hXdef
  have hX0 : 0 < X := by positivity
  have h1 : n ^ q * n ^ (i - q) ≤ n ^ q * j ^ i := by
    rw [← pow_add, Nat.add_sub_cancel' hq]; exact hc
  have h2 : n ^ (i - q) ≤ j ^ i := Nat.le_of_mul_le_mul_left h1 (pow_pos hn0 q)
  have h2r : (n : ℝ) ^ (i - q) ≤ (j : ℝ) ^ i := by exact_mod_cast h2
  have h3 : X ^ (i - q) ≤ (n : ℝ) ^ (i - q) := pow_le_pow_left₀ hX0.le hge _
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have h4 : (j : ℝ) ^ i ≤ (i * (2 * L ^ 2)) ^ i := pow_le_pow_left₀ hj0 hj _
  have h5 : X ^ (i - q) ≤ (i * (2 * L ^ 2)) ^ i := h3.trans (h2r.trans h4)
  have hiL : (0 : ℝ) < i * L ^ 2 := by positivity
  have h6 := Real.log_le_log (by positivity) h5
  rw [Real.log_pow, Real.log_pow] at h6
  have hXlog : Real.log X = Real.log 25 + Real.log (i * L ^ 2) := by
    rw [hXdef, mul_assoc, Real.log_mul (by norm_num) hiL.ne']
  have hYlog : Real.log (i * (2 * L ^ 2)) = Real.log 2 + Real.log (i * L ^ 2) := by
    rw [show (i : ℝ) * (2 * L ^ 2) = 2 * (i * L ^ 2) by ring, Real.log_mul (by norm_num) hiL.ne']
  have hcast : ((i - q : ℕ) : ℝ) = (i : ℝ) - q := by push_cast [hq]; ring
  rw [hcast, hXlog, hYlog] at h6
  have hcl := claim2 hP hi
  rw [show (25 : ℝ) * i * Real.log i ^ 2 = X by rfl, hXlog] at hcl
  have hq0 : (0 : ℝ) ≤ q := by positivity
  nlinarith


theorem large_caseC2 (hD : H1) (hP : H2) (hC : ∀ x : ℕ, 2 ≤ x → x < 396738 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 112)
    {n i j : ℕ} (hi : 1024 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hj : (j : ℝ) ≤ i * (2 * Real.log i ^ 2)) : (∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)) := by
  by_contra hbad
  have hcap := capC2 hP hi hij hjn hj hbad
  set x := n - i with hx
  have hx2 : 2 ≤ x := by omega
  have hxn : x + i = n := by omega
  rcases lt_or_ge x 396738 with hsmall | hbig
  · obtain ⟨p, hp, hxp, hpx⟩ := hC x hx2 hsmall
    exact no_prime_window hij hjn hbad hp hxp (by omega)
  · obtain ⟨p, hp, hxp, hpx⟩ := hD (x : ℝ) (by exact_mod_cast hbig)
    have hxr : (396738 : ℝ) ≤ x := by exact_mod_cast hbig
    have hI0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    set L := Real.log i
    have hL : 6.9314 ≤ L := le_trans log_1024 (Real.log_le_log (by norm_num) (by exact_mod_cast hi))
    set X : ℝ := 25 * i * L ^ 2 with hXdef
    have hxnr : (x : ℝ) + i = n := by exact_mod_cast hxn
    have hxX : (x : ℝ) ≤ X := by linarith
    have he2 : Real.exp 2 ≤ (x : ℝ) := by
      have : Real.exp 2 < 8 := by
        have h1 := Real.exp_one_lt_d9
        have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith [Real.exp_pos 1]
      linarith
    have hmono := div_logsq_mono he2 hxX
    have hlX : L < Real.log X := by
      apply Real.log_lt_log (by positivity)
      have : (1 : ℝ) < 25 * L ^ 2 := by nlinarith
      calc (i : ℝ) = i * 1 := by ring
        _ < i * (25 * L ^ 2) := mul_lt_mul_of_pos_left this hI0
        _ = X := by rw [hXdef]; ring
    have hL0 : 0 < L := by linarith
    have hlXp : 0 < Real.log X := by linarith
    have hX25 : X / Real.log X ^ 2 < 25 * i := by
      rw [div_lt_iff₀ (pow_pos hlXp 2)]
      have : L ^ 2 < Real.log X ^ 2 := by nlinarith
      rw [hXdef]; nlinarith
    have hlx0 : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    have hb : (x : ℝ) * (1 / (25 * Real.log x ^ 2)) < i := by
      have : (x : ℝ) / Real.log x ^ 2 < 25 * i := lt_of_le_of_lt hmono hX25
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at this
      nlinarith
    have hpn : (p : ℝ) < n := by nlinarith
    have hpn' : p ≤ n := by exact_mod_cast hpn.le
    exact no_prime_window hij hjn hbad hp (by exact_mod_cast hxp) hpn'

theorem log_1024_le : Real.log 1024 ≤ 6.9315 := by
  have h : Real.log 1024 = 10 * Real.log 2 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; push_cast; ring
  have := Real.log_two_lt_d9
  rw [h]; linarith

theorem log_396738 : (12.87 : ℝ) ≤ Real.log 396738 := by
  have hn : (2:ℕ) ^ 130 ≤ 396738 ^ 7 := by norm_num
  have h := Real.log_le_log (by norm_num) (show (2:ℝ) ^ 130 ≤ 396738 ^ 7 by exact_mod_cast hn)
  rw [Real.log_pow, Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h; linarith

theorem band_case (hD : H1) (hC : ∀ x : ℕ, 2 ≤ x → x < 396738 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 112) (hT : ∀ i : ℕ, 112 ≤ i → i ≤ 1023 → (97 * i) ^ i < (4100 * i) ^ (i - Nat.primeCounting' i))
    {n i j : ℕ} (hi : 112 ≤ i) (hi2 : i ≤ 1023) (hij : i < j) (hjn : j ≤ n / 2)
    (hj : (j : ℝ) ≤ i * (2 * Real.log i ^ 2)) : (∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)) := by
  by_contra hbad
  have hI0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have hI1 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
  have hlog0 : 0 ≤ Real.log i := Real.log_nonneg hI1
  have hlog : Real.log i ≤ 6.9315 :=
    le_trans (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : i ≤ 1024)))
      log_1024_le
  have hsq : Real.log i ^ 2 ≤ 6.9315 ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
  have hj97 : j ≤ 97 * i := by
    have : (j : ℝ) < 97 * i := by
      have : (i : ℝ) * (2 * Real.log i ^ 2) ≤ i * (2 * 6.9315 ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hI0.le
      nlinarith
    have : j < 97 * i := by exact_mod_cast this
    omega
  set q := Nat.primeCounting' i
  have hq : q ≤ i := primeCounting'_le i
  have hc := counting (by omega) hij hjn hbad
  have hn0 : 0 < n := by omega
  have hn4100 : n < 4100 * i := by
    by_contra hge
    push Not at hge
    have hj' : j ^ i ≤ (97 * i) ^ i := Nat.pow_le_pow_left hj97 i
    have h1 : n ^ q * n ^ (i - q) ≤ n ^ q * (97 * i) ^ i := by
      rw [← pow_add, Nat.add_sub_cancel' hq]; exact le_trans hc (Nat.mul_le_mul_left _ hj')
    have h2 : n ^ (i - q) ≤ (97 * i) ^ i := Nat.le_of_mul_le_mul_left h1 (pow_pos hn0 q)
    have h3 : (4100 * i) ^ (i - q) ≤ n ^ (i - q) := Nat.pow_le_pow_left hge _
    have h4 : (97 * i) ^ i < (4100 * i) ^ (i - q) := hT i hi hi2
    omega
  set x := n - i with hx
  have hx2 : 2 ≤ x := by omega
  have hxn : x + i = n := by omega
  rcases lt_or_ge x 396738 with hsmall | hbig
  · obtain ⟨p, hp, hxp, hpx⟩ := hC x hx2 hsmall
    exact no_prime_window hij hjn hbad hp hxp (by omega)
  · obtain ⟨p, hp, hxp, hpx⟩ := hD (x : ℝ) (by exact_mod_cast hbig)
    have hxr : (396738 : ℝ) ≤ x := by exact_mod_cast hbig
    have hxn4 : (x : ℝ) < 4100 * i := by exact_mod_cast (by omega : x < 4100 * i)
    have hlx : 12.87 ≤ Real.log (x : ℝ) := le_trans log_396738 (Real.log_le_log (by norm_num) hxr)
    have hlx2 : (165 : ℝ) ≤ Real.log x ^ 2 := by nlinarith
    have hb : (x : ℝ) * (1 / (25 * Real.log x ^ 2)) < i := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hxnr : (x : ℝ) + i = n := by exact_mod_cast hxn
    have hpn : (p : ℝ) < n := by nlinarith
    have hpn' : p ≤ n := by exact_mod_cast hpn.le
    exact no_prime_window hij hjn hbad hp (by exact_mod_cast hxp) hpn'

/-- The band `j ≤ i · max(6, 2 log² i)` in gcd form, from `H1`–`H3`. -/
theorem band2 (hD : H1) (hP : H2) (h3 : H3) :
    ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → (j : ℝ) ≤ i * max 6 (2 * Real.log i ^ 2) →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  obtain ⟨hC, hS, hT⟩ := h3
  intro n i j hi hij hjn hj
  rcases lt_or_ge i 112 with h | h
  · exact hS n i j hi (by omega) hij hjn hj
  · have hL : 4.7134 ≤ Real.log i :=
      le_trans log_112 (Real.log_le_log (by norm_num) (by exact_mod_cast h))
    have h6 : (6 : ℝ) ≤ 2 * Real.log i ^ 2 := by nlinarith
    rw [max_eq_right h6] at hj
    rcases lt_or_ge i 1024 with h2 | h2
    · exact band_case hD hC hT h (by omega) hij hjn hj
    · exact large_caseC2 hD hP hC h2 hij hjn hj

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos699_erdos_699_R3_H2_R1.H4 := by
  intro h1 h2 h3 h4 n i j hi hij hjn hbig
  by_cases hb : (j : ℝ) ≤ i * max 6 (2 * Real.log i ^ 2)
  · exact band2 h1 h2 h3 n i j hi (by omega) hjn hb
  · exact h4 n i j hi hij hjn (not_le.mp hb)

end OMA.R_Erdos699_erdos_699_R3_H2_R1_H4_R1
