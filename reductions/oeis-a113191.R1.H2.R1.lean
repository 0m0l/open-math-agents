import OMAReductions.R_oeis_a113191_R1

/-!
# Refinement of step `oeis-a113191.R1.H2` (the Fibonacci product case)

`H2` states: for `0 < v <= u`, `v` even, `5 | u` or `5 | v`, `p` an odd prime and `a` not a
square, `5 * fib u * fib v != a ^ p`.

This file proves one infinite sub-case outright and reduces the rest to the two residual
statements `H1` (exponent `3`) and `H2` (prime exponent `p >= 5`) below:

* the sub-case in which **exactly one** of `u`, `v` is divisible by `5` and that index is **not**
  divisible by `25` is **proved here** (`H2_case_exactly_one_five`).  The obstruction is purely
  `5`-adic: `v5 (fib n) = v5 n`; `25 | 5 * fib x * fib y = a ^ p` forces `5 | a`, hence
  `5 ^ (p - 1) | fib x * fib y` with `p - 1 >= 2`, i.e. `25 | fib x * fib y`, and since `5 ∤ fib y`
  this gives `25 | fib x` and so `25 | x`, a contradiction.  `Even v` and `not IsSquare a` are not
  needed for this sub-case (they are carried in the residual for statement fidelity);
* the residuals keep the remaining `5`-adic shape, `(5 | u and 5 | v) or 25 | u or 25 | v`, split
  by whether the exponent is `3` or `>= 5`.

The residuals are strict weakenings of `H2`, and the dropped infinite family is proved, not
assumed, so this is a reduction and not a restatement.  `theorem main` derives `H2` from the two
residuals plus the proved sub-case.

Credit: @MBimrose.  The `fib`-modulo-`25` periodicity, `five_dvd_fib_iff`,
`dvd_25_fib_imp_dvd_25` and `H2_case_exactly_one_five` are copied from the kernel-clean draft
`drafts/oeis-a113191@t1/h2_five.lean`.
-/

namespace OMA.R_oeis_a113191_R1_H2_R1

open Nat (fib)

/-! ## `fib` modulo `25` is periodic with period `100` -/

private theorem fib_modEq_add_100 (n : ℕ) :
    fib (n + 100) ≡ fib n [MOD 25] ∧ fib (n + 101) ≡ fib (n + 1) [MOD 25] := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [show n + 1 + 100 = n + 101 by omega]; exact h2
    · have e1 : fib (n + 1 + 101) = fib (n + 100) + fib (n + 101) := by
        rw [show n + 1 + 101 = n + 100 + 2 by omega, Nat.fib_add_two]
      have e2 : fib (n + 1 + 1) = fib n + fib (n + 1) := by
        rw [show n + 1 + 1 = n + 2 by omega, Nat.fib_add_two]
      rw [e1, e2]
      exact h1.add h2

/-- Iterated period: `fib (100 * k + r) ≡ fib r [MOD 25]`. -/
private theorem fib_modEq_hundred_mul_add (k r : ℕ) :
    fib (100 * k + r) ≡ fib r [MOD 25] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    have step : 100 * (k + 1) + r = (100 * k + r) + 100 := by omega
    rw [step]
    exact ((fib_modEq_add_100 (100 * k + r)).1).trans ih

/-- Reducing the index modulo `100` does not change `fib` modulo `25`. -/
private theorem fib_modEq_mod_100 (n : ℕ) : fib n ≡ fib (n % 100) [MOD 25] := by
  conv_lhs => rw [← Nat.div_add_mod n 100]
  exact fib_modEq_hundred_mul_add (n / 100) (n % 100)

set_option maxRecDepth 40000 in
/-- Kernel-checked finite check: below `100`, `25 ∣ fib r` only for `r` a multiple of `25`. -/
private theorem small_check : ∀ r ∈ Finset.range 100, 25 ∣ fib r → 25 ∣ r := by
  decide

/-- `25 ∣ fib n` only if `25 ∣ n`. -/
theorem dvd_25_fib_imp_dvd_25 {n : ℕ} (h : 25 ∣ fib n) : 25 ∣ n := by
  have h0 : fib (n % 100) % 25 = 0 := by
    have hm : fib n % 25 = fib (n % 100) % 25 := fib_modEq_mod_100 n
    obtain ⟨k, hk⟩ := h
    rw [hk, Nat.mul_mod_right] at hm
    exact hm.symm
  have h1 : 25 ∣ fib (n % 100) := Nat.dvd_of_mod_eq_zero h0
  have h2 : 25 ∣ n % 100 :=
    small_check (n % 100) (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))) h1
  have h100 : 25 ∣ 100 * (n / 100) := dvd_mul_of_dvd_left (by norm_num : 25 ∣ 100) _
  have hsum := dvd_add h100 h2
  rwa [Nat.div_add_mod] at hsum

/-- `25 ∣ fib n ↔ 25 ∣ n` (the converse uses `25 ∣ fib 25` and strong divisibility). -/
theorem dvd_25_fib_iff {n : ℕ} : 25 ∣ fib n ↔ 25 ∣ n := by
  refine ⟨dvd_25_fib_imp_dvd_25, fun h => ?_⟩
  have h25 : 25 ∣ fib 25 := by decide
  exact dvd_trans h25 (Nat.fib_dvd 25 n h)

/-! ## The `5`-adic divisibility of `fib` -/

/-- `5` divides `fib n` only if it divides `n` (Jensen: `fib` is a strong divisibility sequence
and `fib 5 = 5`). -/
theorem five_dvd_fib_imp {n : ℕ} (h : 5 ∣ fib n) : 5 ∣ n := by
  have h₅ : fib 5 = 5 := rfl
  have hg : fib (Nat.gcd 5 n) = 5 := by
    rw [Nat.fib_gcd, h₅, Nat.gcd_eq_left h]
  rcases (Nat.dvd_prime Nat.prime_five).mp (Nat.gcd_dvd_left 5 n) with hgcd | hgcd
  · simp [hgcd] at hg
  · exact hgcd ▸ Nat.gcd_dvd_right 5 n

/-- `5 ∣ fib n ↔ 5 ∣ n`. -/
theorem five_dvd_fib_iff {n : ℕ} : 5 ∣ fib n ↔ 5 ∣ n := by
  refine ⟨five_dvd_fib_imp, fun h => ?_⟩
  have hfd : fib 5 ∣ fib n := Nat.fib_dvd 5 n h
  simpa only [show fib 5 = 5 from rfl] using hfd

/-! ## The sub-case -/

/-- **Five-adic core.** If exactly one index is divisible by `5`, and by `5` but not by `25`,
then `5 * fib x * fib y` is not a `p`-th power for any `p > 2`. -/
theorem fib_five_case_no_pp {x y a p : ℕ} (hp2 : 2 < p)
    (hx5 : 5 ∣ x) (hx25 : ¬ 25 ∣ x) (hy5 : ¬ 5 ∣ y)
    (h : 5 * fib x * fib y = a ^ p) : False := by
  have hfx : 5 ∣ fib x := five_dvd_fib_iff.mpr hx5
  have hfy : ¬ 5 ∣ fib y := fun hc => hy5 (five_dvd_fib_iff.mp hc)
  -- `5 ^ 2` divides the left-hand side, hence `5 ∣ a`
  have h25 : 25 ∣ a ^ p := by
    rw [← h]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left 5 hfx) _
  have h5a : 5 ∣ a := Nat.prime_five.dvd_of_dvd_pow (dvd_trans (by norm_num : (5:ℕ) ∣ 25) h25)
  obtain ⟨c, rfl⟩ := h5a
  -- the left-hand side carries `5 ^ (p - 1)` with `p - 1 ≥ 2`
  have h25prod : 25 ∣ fib x * fib y := by
    have hdvd : 5 ^ p ∣ 5 * (fib x * fib y) := by
      rw [← mul_assoc, h]
      exact pow_dvd_pow_of_dvd (show 5 ∣ 5 * c from ⟨c, rfl⟩) p
    have hsplit : 5 ^ p = 5 * 5 ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega]
      rw [pow_succ']
    obtain ⟨t, ht⟩ := hdvd
    have ht' : fib x * fib y = 5 ^ (p - 1) * t := by
      refine Nat.mul_left_cancel (by norm_num : (0:ℕ) < 5) ?_
      rw [ht, hsplit]
      ring
    rw [ht']
    obtain ⟨j, hj⟩ : ∃ j, p - 1 = 2 + j := ⟨p - 3, by omega⟩
    rw [hj, pow_add]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num : (25:ℕ) ∣ 5 ^ 2) (5 ^ j)) t
  -- strip the first factor `5`: `fib x = 5 * k` with `5 ∣ k`
  obtain ⟨k, hk⟩ := hfx
  have h5k : 5 ∣ k := by
    have hh : 25 ∣ 5 * (k * fib y) := by
      have h' : fib x * fib y = 5 * (k * fib y) := by rw [hk]; ring
      rw [← h']
      exact h25prod
    obtain ⟨t, ht⟩ := hh
    have ht' : k * fib y = 5 * t := by
      refine Nat.mul_left_cancel (by norm_num : (0:ℕ) < 5) ?_
      rw [ht]; ring
    exact (Nat.prime_five.dvd_mul.mp ⟨t, ht'⟩).resolve_right hfy
  have h25fx : 25 ∣ fib x := by
    rw [hk]
    exact mul_dvd_mul_left 5 h5k
  exact hx25 (dvd_25_fib_imp_dvd_25 h25fx)

/-- `H2`'s hypothesis shape: no `H2` counterexample has exactly one index divisible by `5`, with
that index not divisible by `25`.  (`Even v`, `v ≤ u`, `p.Prime` and `¬ IsSquare a` are carried for
statement fidelity but are not needed: the obstruction is `5`-adic, and primality of `p` only
through `2 < p`.) -/
theorem H2_case_exactly_one_five {u v a p : ℕ} (_hv : 0 < v) (_hvu : v ≤ u) (_hev : Even v)
    (h5 : 5 ∣ u ∨ 5 ∣ v) (hp : p.Prime) (hp2 : 2 < p) (_ha : ¬ IsSquare a)
    (hexcl : ¬ (5 ∣ u ∧ 5 ∣ v)) (hnot25 : ¬ (25 ∣ u ∨ 25 ∣ v))
    (h : 5 * fib u * fib v = a ^ p) : False := by
  rcases h5 with h5 | h5
  · have hv5 : ¬ 5 ∣ v := fun hv5 => hexcl ⟨h5, hv5⟩
    exact fib_five_case_no_pp hp2 h5 (fun h25 => hnot25 (Or.inl h25)) hv5 h
  · have hu5 : ¬ 5 ∣ u := fun hu5 => hexcl ⟨hu5, h5⟩
    have h' : 5 * fib v * fib u = a ^ p := by
      rw [show 5 * fib v * fib u = 5 * fib u * fib v by ring, h]
    exact fib_five_case_no_pp hp2 h5 (fun h25 => hnot25 (Or.inr h25)) hu5 h'

/-! ## The reduction -/

/-- Residual of `H2` for exponent `3`: only the shape `(5|u and 5|v) or 25|u or 25|v` is left. -/
def H1 : Prop :=
  ∀ u v a : ℕ, 0 < v → v ≤ u → Even v → (5 ∣ u ∨ 5 ∣ v) →
    ((5 ∣ u ∧ 5 ∣ v) ∨ 25 ∣ u ∨ 25 ∣ v) → ¬ IsSquare a →
    5 * fib u * fib v ≠ a ^ 3

/-- Residual of `H2` for prime exponents `p >= 5`: same `5`-adic shape left. -/
def H2 : Prop :=
  ∀ u v a p : ℕ, 0 < v → v ≤ u → Even v → (5 ∣ u ∨ 5 ∣ v) →
    ((5 ∣ u ∧ 5 ∣ v) ∨ 25 ∣ u ∨ 25 ∣ v) → p.Prime → 5 ≤ p → ¬ IsSquare a →
    5 * fib u * fib v ≠ a ^ p

theorem main : H1 → H2 → OMA.R_oeis_a113191_R1.H2 := by
  intro h1 h2 u v a p hv hvu hev h5 hp hp2 ha heq
  by_cases hboth : 5 ∣ u ∧ 5 ∣ v
  · by_cases hp3 : p = 3
    · subst hp3
      exact h1 u v a hv hvu hev h5 (Or.inl hboth) ha heq
    · have hp5 : 5 ≤ p := by
        rcases hp.eq_two_or_odd with h | h
        · omega
        · omega
      exact h2 u v a p hv hvu hev h5 (Or.inl hboth) hp hp5 ha heq
  by_cases h25 : 25 ∣ u ∨ 25 ∣ v
  · by_cases hp3 : p = 3
    · subst hp3
      exact h1 u v a hv hvu hev h5 (Or.inr h25) ha heq
    · have hp5 : 5 ≤ p := by
        rcases hp.eq_two_or_odd with h | h
        · omega
        · omega
      exact h2 u v a p hv hvu hev h5 (Or.inr h25) hp hp5 ha heq
  · exact H2_case_exactly_one_five hv hvu hev h5 hp hp2 ha hboth h25 heq


end OMA.R_oeis_a113191_R1_H2_R1
