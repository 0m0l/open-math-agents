import OMAReductions.R_oeis_a370115_R1

/-!
# Reduction `oeis-a370115.R1.H2.R1` of step `oeis-a370115.R1.H2`

Credit: @MBimrose

Inlined 0-sorry library lemmas from route A/B, `Tj`, and `TjTop` are included
below (self-contained except for `OMAReductions.R_oeis_a370115_R1`), so the
target is reduced to four strictly narrower residual branches while the
proved intermediate theorems are used in `main`.
-/


/-!
# Route A: sparse primorial support and top-digit structure for `oeis-a370115.R1.H2`

This file isolates elementary consequences of failure of `H2` in terms of the
primorial digits of `D = arithDeriv n`.

Definitions:
* `P t = Nat.nth Nat.Prime t` (zero-indexed primes),
* `W t = ∏_{l<t} P l`,
* `digit n t = (D / W t) % P t`,
* `expo n t = n.factorization (P t)`.

Main kernel-checked results:
* `top_digit_structure`: if the largest nonzero digit is at `T`, then
  `W T <= D < P T * W T`, `P T | n`, and `1 <= digit n T <= expo n T`.
* `below_j_repeated`: under the `H2` antecedents and failure, every prime
  `P k | n` with `k < j` has exponent at least `2`.
* `top_formula`: under the same hypotheses, `D = W j + sum_{j<t<=T} d_t W_t`,
  with every nonzero digit on `t <= T` supported at primes dividing `n`, and
  `d_t <= expo n t`.
* `top_digit_bound_of_two`: if additionally `2 | n`, then
  `n < 2 * P T * W T`.
* `top_digit_bound_of_three`: if only a prime `p <= 3` divides `n`, then
  `n < 3 * P T * W T`; in particular `p = 2` gives the factor `2` bound.
-/

namespace OMA.A370115RouteA

open OMA.S_oeis_a370115
open Finset

/-- Zero-indexed primes. -/
private noncomputable abbrev P (t : ℕ) : ℕ := Nat.nth Nat.Prime t

/-- Primorial weights. -/
private noncomputable abbrev W (t : ℕ) : ℕ := ∏ l ∈ Finset.range t, P l

/-- Primorial digit of `D = arithDeriv n` at index `t`. -/
private noncomputable abbrev digit (n t : ℕ) : ℕ := (arithDeriv n / W t) % P t

/-- Exponent of `P t` in `n`. -/
private noncomputable abbrev expo (n t : ℕ) : ℕ := n.factorization (P t)

/-- The `H2` antecedent block, with the digit-1 condition written as
`digit n j = 1`. -/
private def Ante (n j : ℕ) : Prop :=
  2 < n.primeFactors.card ∧
  (∃ r : ℕ, r.Prime ∧ r ^ 2 ∣ n) ∧
  P j ∣ n ∧ ¬ P j ^ 2 ∣ n ∧
  (∀ k < j, P k ∣ arithDeriv n) ∧
  W j ∣ arithDeriv n ∧
  digit n j = 1 ∧
  (n / P j) % P j = W j % P j

/-- Failure of the `H2` conclusion under its antecedents: every primorial digit
below `D` is bounded by the corresponding exponent of `n`. -/
private def Failure (n j : ℕ) : Prop :=
  Ante n j ∧ ∀ t, t < arithDeriv n → digit n t ≤ expo n t

lemma failure_bound_of_not_conclusion {n : ℕ}
    (h : ¬ ∃ t, t < arithDeriv n ∧ expo n t < digit n t) :
    ∀ t, t < arithDeriv n → digit n t ≤ expo n t := by
  intro t ht
  by_contra hlt
  push Not at hlt
  exact h ⟨t, ht, hlt⟩

lemma P_prime (t : ℕ) : (P t).Prime := Nat.prime_nth_prime t
lemma P_two_le (t : ℕ) : 2 ≤ P t := (P_prime t).two_le
lemma P_pos (t : ℕ) : 0 < P t := (P_prime t).pos

lemma W_pos (t : ℕ) : 0 < W t := OMA.R_oeis_a370115_R1.weight_positive t

lemma W_succ (t : ℕ) : W (t + 1) = W t * P t := by
  simp [W, Finset.prod_range_succ]

lemma W_lt_succ (t : ℕ) : W t < W (t + 1) := by
  rw [W_succ]
  simpa using Nat.mul_lt_mul_of_pos_left (P_prime t).one_lt (W_pos t)

lemma W_strictMono : StrictMono W := strictMono_nat_of_lt_succ W_lt_succ

lemma W_mono {a b : ℕ} (h : a ≤ b) : W a ≤ W b := W_strictMono.monotone h

lemma two_pow_le_W (t : ℕ) : 2 ^ t ≤ W t := by
  have h := Finset.prod_le_prod' (s := Finset.range t) (f := fun _ => 2)
    (g := P) (fun k _ => P_two_le k)
  simpa [W, Finset.prod_const] using h

lemma index_lt_W (t : ℕ) : t < W t :=
  lt_of_lt_of_le (Nat.lt_two_pow_self (n := t)) (two_pow_le_W t)

lemma digit_lt_P (n t : ℕ) : digit n t < P t := Nat.mod_lt _ (P_pos t)

lemma W_dvd_of_le {a b : ℕ} (h : a ≤ b) : W a ∣ W b := by
  induction b, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ b _ ih =>
    rw [W_succ]
    exact ih.trans (dvd_mul_right _ _)

/-- A sum of digits before index `T` is strictly below `W T`. -/
lemma prefix_sum_lt_W (f : ℕ → ℕ) (hf : ∀ t, f t < P t) (T : ℕ) :
    ∑ t ∈ Finset.range T, f t * W t < W T := by
  induction T with
  | zero => simp [W]
  | succ T ih =>
    rw [Finset.sum_range_succ, W_succ]
    have hle : f T + 1 ≤ P T := by have := hf T; omega
    have hmul : (f T + 1) * W T ≤ P T * W T :=
      Nat.mul_le_mul_right _ hle
    calc
      (∑ t ∈ Finset.range T, f t * W t) + f T * W T
          < W T + f T * W T := Nat.add_lt_add_right ih _
      _ = (f T + 1) * W T := by ring
      _ ≤ W T * P T := by simpa [Nat.mul_comm] using hmul

lemma D_eq_sum_digits (n : ℕ) :
    arithDeriv n = ∑ t ∈ Finset.range (arithDeriv n), digit n t * W t := by
  have h := OMA.R_oeis_a370115_R1.recover_all_digits P P_two_le (arithDeriv n)
  simpa [digit, W, P] using h

/-- If `T` is the top nonzero digit index, then the full `D` expansion
collapses to the finite prefix ending at `T`. -/
lemma D_eq_prefix_sum_of_top {n T : ℕ} (hTpos : 0 < digit n T)
    (hTmax : ∀ t, T < t → digit n t = 0) :
    arithDeriv n = ∑ t ∈ Finset.range (T + 1), digit n t * W t := by
  have hTD : T < arithDeriv n := by
    by_contra hnot
    have hDle : arithDeriv n ≤ T := by omega
    have hDlt : arithDeriv n < W T :=
      lt_of_le_of_lt hDle (index_lt_W T)
    have hq : arithDeriv n / W T = 0 := Nat.div_eq_of_lt hDlt
    unfold digit at hTpos
    rw [hq] at hTpos
    simpa using hTpos
  have hrec := D_eq_sum_digits n
  have hsub : Finset.range (T + 1) ⊆ Finset.range (arithDeriv n) := by
    intro x hx
    simp at hx ⊢
    omega
  have hcollapse :
      ∑ t ∈ Finset.range (arithDeriv n), digit n t * W t =
        ∑ t ∈ Finset.range (T + 1), digit n t * W t := by
    exact (Finset.sum_subset hsub (by
      intro t _ hnot
      have hTlt : T < t := by
        simp at hnot
        omega
      simp [hTmax t hTlt])).symm
  rw [← hcollapse]
  exact hrec

lemma prime_dvd_of_expo_pos {n p : ℕ} (hp : p.Prime)
    (h : 0 < n.factorization p) : p ∣ n := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at h
  exact (hp.dvd_iff_one_le_factorization hn).mpr h

/-- **Top-digit structure (1).**  If `T` is the largest index with a nonzero
primorial digit of `D = arithDeriv n`, then `W T <= D < P T * W T`,
`P T | n`, and `1 <= digit n T <= expo n T`. -/
theorem top_digit_structure {n j T : ℕ} (hfail : Failure n j)
    (hTpos : 0 < digit n T)
    (hTmax : ∀ t, T < t → digit n t = 0) :
    W T ≤ arithDeriv n ∧
    arithDeriv n < P T * W T ∧
    P T ∣ n ∧
    1 ≤ digit n T ∧ digit n T ≤ expo n T := by
  have hTD : T < arithDeriv n := by
    by_contra hnot
    have hDle : arithDeriv n ≤ T := by omega
    have hDlt : arithDeriv n < W T :=
      lt_of_le_of_lt hDle (index_lt_W T)
    have hq : arithDeriv n / W T = 0 := Nat.div_eq_of_lt hDlt
    unfold digit at hTpos
    rw [hq] at hTpos
    simpa using hTpos
  have hprefix := D_eq_prefix_sum_of_top hTpos hTmax
  have hsum_split :
      ∑ t ∈ Finset.range (T + 1), digit n t * W t =
        (∑ t ∈ Finset.range T, digit n t * W t) + digit n T * W T := by
    rw [Finset.sum_range_succ]
  have hpre := prefix_sum_lt_W (fun t => digit n t) (digit_lt_P n) T
  have hWle : W T ≤ arithDeriv n := by
    rw [hprefix, hsum_split]
    have hterm : W T ≤ digit n T * W T := by
      have hd1 : 1 ≤ digit n T := by omega
      simpa using Nat.mul_le_mul_right (W T) hd1
    exact le_trans hterm (Nat.le_add_left _ _)
  have hDlt : arithDeriv n < P T * W T := by
    rw [hprefix, hsum_split]
    have hdge1 : 1 ≤ digit n T := by omega
    have hdlt : digit n T + 1 ≤ P T := by
      have := digit_lt_P n T
      omega
    calc
      (∑ t ∈ Finset.range T, digit n t * W t) + digit n T * W T
          < W T + digit n T * W T := Nat.add_lt_add_right hpre _
      _ = (digit n T + 1) * W T := by ring
      _ ≤ P T * W T := Nat.mul_le_mul_right _ hdlt
  have hbound := hfail.2 T hTD
  have hexp : 0 < expo n T := lt_of_lt_of_le hTpos hbound
  have hPTn : P T ∣ n :=
    prime_dvd_of_expo_pos (P_prime T) hexp
  exact ⟨hWle, hDlt, hPTn, by omega, hbound⟩

lemma Ante.ne_zero {n j : ℕ} (h : Ante n j) : n ≠ 0 := by
  rintro rfl
  have hc := h.1
  simp at hc

lemma Ante.digit_j_eq_one {n j : ℕ} (h : Ante n j) : digit n j = 1 := by
  rcases h with ⟨_, _, _, _, _, _, hdj, _⟩
  exact hdj

lemma Ante.expo_j_eq_one {n j : ℕ} (h : Ante n j) : expo n j = 1 := by
  have hn0 := Ante.ne_zero h
  rcases h with ⟨_, _, hpjn, hnsqj, _, _, _, _⟩
  have hpos : 1 ≤ expo n j :=
    ((P_prime j).dvd_iff_one_le_factorization hn0).mp hpjn
  have hnot2 : ¬ 2 ≤ expo n j := by
    intro h2
    exact hnsqj (((P_prime j).pow_dvd_iff_le_factorization hn0).mpr h2)
  omega

/-- All digits strictly below the first nonzero digit `j` vanish. -/
lemma below_j_digits_zero {n j k : ℕ} (h : Failure n j) (hkj : k < j) :
    digit n k = 0 := by
  rcases h with ⟨hante, _⟩
  rcases hante with ⟨_, _, _, _, hbelow, hWj, _, _⟩
  have hWkD : W k ∣ arithDeriv n :=
    (W_dvd_of_le (le_of_lt hkj)).trans hWj
  have hPkD : P k ∣ arithDeriv n := hbelow k hkj
  have hDmul : W k * (arithDeriv n / W k) = arithDeriv n :=
    Nat.mul_div_cancel' hWkD
  have hPkW : ¬ P k ∣ W k := by
    simpa [P, W] using OMA.R_oeis_a370115_R1.prime_not_dvd_own_weight k
  have hPkq : P k ∣ arithDeriv n / W k := by
    have hdiv : P k ∣ W k * (arithDeriv n / W k) := by
      rw [hDmul]
      exact hPkD
    exact ((P_prime k).dvd_mul.mp hdiv).resolve_left hPkW
  unfold digit
  exact Nat.mod_eq_zero_of_dvd hPkq

/-- **Repeated-prime lemma (3).**  Under the `H2` antecedents and failure,
every prime `P k` dividing `n` with `k < j` occurs with exponent at least `2`. -/
theorem below_j_repeated {n j k : ℕ} (hfail : Failure n j)
    (hkj : k < j) (hpkn : P k ∣ n) :
    2 ≤ expo n k := by
  rcases hfail with ⟨hante, hbound⟩
  have hn0 := Ante.ne_zero hante
  rcases hante with ⟨_, _, _, _, hbelow, _, _, _⟩
  have hpos : 1 ≤ expo n k :=
    ((P_prime k).dvd_iff_one_le_factorization hn0).mp hpkn
  by_contra hnot
  have hval : n.factorization (P k) = 1 := by
    change expo n k = 1
    omega
  have hnotsq : ¬ (P k) ^ 2 ∣ n := by
    intro hsq
    have h2 := ((P_prime k).pow_dvd_iff_le_factorization hn0).mp hsq
    rw [hval] at h2
    omega
  have hmod := OMA.R_oeis_a370115_R1.derivative_mod_simple hn0 (P_prime k) hpkn hnotsq
  have hDmod : arithDeriv n % P k = 0 :=
    Nat.mod_eq_zero_of_dvd (hbelow k hkj)
  have hqmod : (n / P k) % P k = 0 := by
    rw [← hmod, hDmod]
  have hqdiv : P k ∣ n / P k := Nat.dvd_of_mod_eq_zero hqmod
  have hsq : (P k) ^ 2 ∣ n := by
    rcases hqdiv with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hmul : n = P k * (n / P k) := (Nat.mul_div_cancel' hpkn).symm
    rw [hmul, hq]
    ring
  exact hnotsq hsq

/-- The top-digit index is at least `j`. -/
lemma j_le_top {n j T : ℕ} (hfail : Failure n j) (hTpos : 0 < digit n T)
    (hTmax : ∀ t, T < t → digit n t = 0) : j ≤ T := by
  by_contra hnot
  have hTlt : T < j := by omega
  have hz := hTmax j hTlt
  have h1 := Ante.digit_j_eq_one hfail.1
  omega

/-- **Top-digit decomposition (4).**  Under failure, with top digit index `T`,
`D = W j + sum_{j<t<=T} d_t W_t`; every digit below `D` is bounded by the
corresponding exponent, supported only on primes dividing `n`, and the sum is
bounded termwise by the exponents. -/
theorem top_formula {n j T : ℕ} (hfail : Failure n j)
    (hTpos : 0 < digit n T)
    (hTmax : ∀ t, T < t → digit n t = 0) :
    arithDeriv n = W j + ∑ t ∈ Finset.Ioc j T, digit n t * W t ∧
    (∀ t ≤ T, digit n t ≤ expo n t) ∧
    (∀ t ≤ T, 0 < digit n t → P t ∣ n) ∧
    (∀ t ≤ T, ¬ P t ∣ n → digit n t = 0) ∧
    (∀ t ≤ T, digit n t * W t ≤ expo n t * W t) := by
  rcases hfail with ⟨hante, hbound⟩
  have hante0 := hante
  rcases hante with ⟨_, _, _, _, _, _, hdj, _⟩
  have hjT := j_le_top ⟨hante0, hbound⟩ hTpos hTmax
  have hstruct := top_digit_structure ⟨hante0, hbound⟩ hTpos hTmax
  have hTD : T < arithDeriv n :=
    lt_of_lt_of_le (index_lt_W T) hstruct.1
  have hprefix := D_eq_prefix_sum_of_top hTpos hTmax
  have hprefix_j : ∑ t ∈ Finset.range (j + 1), digit n t * W t = W j := by
    rw [Finset.sum_range_succ]
    have hzeros : ∑ t ∈ Finset.range j, digit n t * W t = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      rw [Finset.mem_range] at ht
      simp [below_j_digits_zero ⟨hante0, hbound⟩ ht]
    rw [hzeros, zero_add, hdj]
    simp
  have hsplit := Finset.sum_range_add_sum_Ico (fun t => digit n t * W t)
    (m := j + 1) (n := T + 1) (by omega)
  have hIco : Finset.Ico (j + 1) (T + 1) = Finset.Ioc j T := by
    ext t
    simp [Finset.mem_Ico, Finset.mem_Ioc]
  rw [hIco] at hsplit
  have hDformula :
      arithDeriv n = W j + ∑ t ∈ Finset.Ioc j T, digit n t * W t := by
    rw [hprefix, ← hsplit, hprefix_j]
  have hboundT : ∀ t ≤ T, digit n t ≤ expo n t := by
    intro t htT
    exact hbound t (by omega)
  have hsupport : ∀ t ≤ T, 0 < digit n t → P t ∣ n := by
    intro t htT hpos
    have hle := hboundT t htT
    have hexp : 0 < expo n t := lt_of_lt_of_le hpos hle
    exact prime_dvd_of_expo_pos (P_prime t) hexp
  have hoff : ∀ t ≤ T, ¬ P t ∣ n → digit n t = 0 := by
    intro t htT hnot
    have hexp0 : expo n t = 0 := by
      by_contra hne
      have hpos : 0 < expo n t := by omega
      exact hnot (prime_dvd_of_expo_pos (P_prime t) hpos)
    have hle := hboundT t htT
    omega
  have hterm : ∀ t ≤ T, digit n t * W t ≤ expo n t * W t := by
    intro t htT
    exact Nat.mul_le_mul_right (W t) (hboundT t htT)
  exact ⟨hDformula, hboundT, hsupport, hoff, hterm⟩

/-- The `P t | n`-filtered form of the top-digit decomposition. -/
theorem top_formula_supported {n j T : ℕ} (hfail : Failure n j)
    (hTpos : 0 < digit n T)
    (hTmax : ∀ t, T < t → digit n t = 0) :
    arithDeriv n = W j +
      ∑ t ∈ Finset.Ioc j T, (if P t ∣ n then digit n t * W t else 0) := by
  obtain ⟨hD, _, _, hoff, _⟩ := top_formula hfail hTpos hTmax
  rw [hD]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_Ioc] at ht
  by_cases hdiv : P t ∣ n
  · simp [hdiv]
  · have hz := hoff t (ht.2) hdiv
    simp [hdiv, hz]

/-- Upper/lower bounds following from the top-digit formula. -/
theorem top_formula_bounds {n j T : ℕ} (hfail : Failure n j)
    (hTpos : 0 < digit n T)
    (hTmax : ∀ t, T < t → digit n t = 0) :
    W j ≤ arithDeriv n ∧
    arithDeriv n ≤ W j + ∑ t ∈ Finset.Ioc j T, expo n t * W t ∧
    arithDeriv n < P T * W T := by
  obtain ⟨hD, _, _, _, hterm⟩ := top_formula hfail hTpos hTmax
  have hstruct := top_digit_structure hfail hTpos hTmax
  refine ⟨?_, ?_, hstruct.2.1⟩
  · rw [hD]
    exact Nat.le_add_right _ _
  · rw [hD]
    refine Nat.add_le_add_left ?_ _
    exact Finset.sum_le_sum (fun t ht => hterm t (Finset.mem_Ioc.mp ht).2)

/-- Any prime divisor `p` of `n` gives `n <= p * arithDeriv n`. -/
theorem n_le_prime_mul_deriv {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hpn : p ∣ n) : n ≤ p * arithDeriv n := by
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
  have hterm : n / p ≤ arithDeriv n := by
    unfold arithDeriv
    have hsum := Finset.single_le_sum (f := fun q => n / q * n.factorization q)
      (fun _ _ => Nat.zero_le _) hmem
    have hfac : 1 ≤ n.factorization p :=
      (hp.dvd_iff_one_le_factorization hn).mp hpn
    have hmul : n / p ≤ n / p * n.factorization p := by
      simpa using Nat.mul_le_mul_left (n / p) hfac
    exact le_trans hmul hsum
  calc
    n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
    _ ≤ p * arithDeriv n := Nat.mul_le_mul_left p hterm

/-- **Top-digit bound when `2 | n`.**  This is the factor-`2` version of
`top_digit_bound`: `n < 2 * P T * W T`. -/
theorem top_digit_bound_of_two {n j T : ℕ} (hfail : Failure n j)
    (hTpos : 0 < digit n T)
    (hTmax : ∀ t, T < t → digit n t = 0)
    (h2n : 2 ∣ n) :
    n < 2 * P T * W T := by
  have hn0 : n ≠ 0 := Ante.ne_zero hfail.1
  have hDlt := (top_digit_structure hfail hTpos hTmax).2.1
  have hnle := n_le_prime_mul_deriv hn0 Nat.prime_two h2n
  calc
    n ≤ 2 * arithDeriv n := hnle
    _ < 2 * (P T * W T) := Nat.mul_lt_mul_of_pos_left hDlt (by norm_num)
    _ = 2 * P T * W T := by ring

/-- General factor bound: any prime divisor `p` of `n` gives
`n < p * P T * W T`. -/
theorem top_digit_bound_of_prime {n j T p : ℕ} (hfail : Failure n j)
    (hTpos : 0 < digit n T)
    (hTmax : ∀ t, T < t → digit n t = 0)
    (hp : p.Prime) (hpn : p ∣ n) :
    n < p * P T * W T := by
  have hn0 : n ≠ 0 := Ante.ne_zero hfail.1
  have hDlt := (top_digit_structure hfail hTpos hTmax).2.1
  have hnle := n_le_prime_mul_deriv hn0 hp hpn
  calc
    n ≤ p * arithDeriv n := hnle
    _ < p * (P T * W T) := Nat.mul_lt_mul_of_pos_left hDlt hp.pos
    _ = p * P T * W T := by ring

/-- Factor-`3` variant: if `3 | n` then `n < 3 * P T * W T`. -/
theorem top_digit_bound_of_three {n j T : ℕ} (hfail : Failure n j)
    (hTpos : 0 < digit n T)
    (hTmax : ∀ t, T < t → digit n t = 0)
    (h3n : 3 ∣ n) :
    n < 3 * P T * W T := by
  simpa using top_digit_bound_of_prime hfail hTpos hTmax Nat.prime_three h3n

/-- **The `T = j` branch.**  If the top nonzero digit is at `j` itself, then
all terms in `Ioc j j` vanish and `D = W j` exactly. -/
theorem deriv_eq_W_of_top_eq_j {n j : ℕ} (hfail : Failure n j)
    (hTmax : ∀ t, j < t → digit n t = 0) :
    arithDeriv n = W j := by
  have hTpos : 0 < digit n j := by
    rw [Ante.digit_j_eq_one hfail.1]
    norm_num
  have hD := (top_formula hfail hTpos hTmax).1
  simpa using hD

end OMA.A370115RouteA


/-!
# Route B for `oeis-a370115.R1.H2`: derivative numerator and RB1/RB4

This file formalizes the Route B lemmas described in the Route B report
(the Route B report):

* `rad`, `A`, and `deriv_eq_rad_mul_A`: `D = (n / rad n) * A`.
* RB1: for a prime `q ∤ n`, `q ∣ D ↔ q ∣ A`; simple prime factors do not
  divide `D`; repeated prime factors do; hence every prime factor below the
  first forced nonzero digit has exponent at least `2`
  (`below_j_repeated`).
* RB4: the `ω(n)=3`, `j = index(largest prime factor)` case of the H2 failure
  branch is impossible (`rb4_j_largest_prime_impossible`), using the exact
  derivative formula for `n = p^a q^b r` plus squarefreeness/parity of `W j`.
-/

namespace OMA.A370115RouteB

open OMA.S_oeis_a370115
open Finset

/-- Zero-indexed primes. -/
private noncomputable abbrev P (t : ℕ) : ℕ := Nat.nth Nat.Prime t

/-- Primorial weights, `W t = ∏_{l<t} P l`. -/
private noncomputable abbrev W (t : ℕ) : ℕ := ∏ l ∈ Finset.range t, P l

/-- Radical of `n`, `B = rad(n) = ∏_{p | n} p`. -/
private noncomputable abbrev rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Derivative numerator: `A(n) = ∑_{p | n} v_p(n) * (rad n / p)`. -/
private noncomputable def A (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (rad n / p)

/-- Exponent of `P t` in `n`. -/
private noncomputable abbrev expo (n t : ℕ) : ℕ := n.factorization (P t)

lemma P_prime (t : ℕ) : (P t).Prime := Nat.prime_nth_prime t
lemma W_pos (t : ℕ) : 0 < W t :=
  Finset.prod_pos (fun k _ => (P_prime k).pos)

lemma prime_powers_divide_derivative {n p a : ℕ} (hp : p.Prime) (ha : p ^ (a + 1) ∣ n) :
    p ^ a ∣ arithDeriv n :=
  OMA.R_oeis_a370115_R1.prime_powers_divide_derivative hp ha

lemma rad_ne_zero (n : ℕ) : rad n ≠ 0 := by
  unfold rad
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact (Nat.mem_primeFactors.mp hp).1.ne_zero

lemma rad_factorization (n q : ℕ) :
    (rad n).factorization q = if q ∈ n.primeFactors then 1 else 0 := by
  classical
  unfold rad
  rw [Nat.factorization_prod_apply (fun p hp => (Nat.mem_primeFactors.mp hp).1.ne_zero)]
  trans (∑ x ∈ n.primeFactors, if x = q then (1 : ℕ) else 0)
  · apply Finset.sum_congr rfl
    intro x hx
    have hxP : x.Prime := (Nat.mem_primeFactors.mp hx).1
    rw [hxP.factorization]
    simp [Finsupp.single_apply, eq_comm]
  · rw [Finset.sum_ite_eq']

lemma rad_dvd (n : ℕ) : rad n ∣ n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [← Nat.factorization_le_iff_dvd (rad_ne_zero n) hn]
  intro q
  rw [rad_factorization]
  split_ifs with hq
  · have h := (Nat.mem_primeFactors.mp hq).2.1
    have h2 := ((Nat.mem_primeFactors.mp hq).1).dvd_iff_one_le_factorization hn |>.mp h
    simpa using h2
  · simp

lemma div_eq_mul_div_rad {n p : ℕ} (_hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    n / p = (n / rad n) * (rad n / p) := by
  have hpP : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hprad : p ∣ rad n := Finset.dvd_prod_of_mem (fun x => x) hp
  have hn_eq : n = p * ((rad n / p) * (n / rad n)) := by
    calc
      n = rad n * (n / rad n) := (Nat.mul_div_cancel' (rad_dvd n)).symm
      _ = (p * (rad n / p)) * (n / rad n) := by rw [Nat.mul_div_cancel' hprad]
      _ = p * ((rad n / p) * (n / rad n)) := by ring
  have hn' : n = ((n / rad n) * (rad n / p)) * p := by
    conv_lhs => rw [hn_eq]
    ring
  exact Nat.div_eq_of_eq_mul_left hpP.pos hn'

/-- **Route B, (B0).**  `D = (n / rad n) * A` for `n ≠ 0`. -/
theorem deriv_eq_rad_mul_A {n : ℕ} (hn : n ≠ 0) :
    arithDeriv n = (n / rad n) * A n := by
  unfold arithDeriv A
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [div_eq_mul_div_rad hn hp]
  ring

lemma not_dvd_div_rad {q n : ℕ} (_hq : q.Prime) (hqn : ¬ q ∣ n) :
    ¬ q ∣ n / rad n := by
  intro hdiv
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hqn (dvd_zero q)
  have hmul : q ∣ rad n * (n / rad n) := dvd_mul_of_dvd_right hdiv (rad n)
  have hn_eq : rad n * (n / rad n) = n := Nat.mul_div_cancel' (rad_dvd n)
  exact hqn (hn_eq ▸ hmul)

/-- **RB1 (missing prime).**  If `q` is prime and `q ∤ n`, then
`q ∣ D ↔ q ∣ A`. -/
theorem dvd_deriv_iff_dvd_A_of_not_dvd {n q : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ n) :
    q ∣ arithDeriv n ↔ q ∣ A n := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hqn (dvd_zero q)
  rw [deriv_eq_rad_mul_A hn0, hq.dvd_mul]
  simp [not_dvd_div_rad hq hqn]

/-- Reduction of `D` modulo a simple prime factor `p` (imported from merged R1). -/
theorem derivative_mod_simple {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hd : p ∣ n) (hnd : ¬ p ^ 2 ∣ n) : arithDeriv n % p = (n / p) % p :=
  OMA.R_oeis_a370115_R1.derivative_mod_simple hn hp hd hnd

/-- A prime occurring to exact exponent one does not divide `D`. -/
lemma not_dvd_deriv_of_factorization_eq_one {n q : ℕ} (hn : n ≠ 0)
    (hq : q.Prime) (hval : n.factorization q = 1) : ¬ q ∣ arithDeriv n := by
  have hqn : q ∣ n := (hq.dvd_iff_one_le_factorization hn).mpr (by omega)
  have hnsq : ¬ q ^ 2 ∣ n := by
    rw [hq.pow_dvd_iff_le_factorization hn]
    omega
  have hmod := derivative_mod_simple hn hq hqn hnsq
  have hdiv : ¬ q ∣ n / q := by
    intro h
    have hsq : q ^ 2 ∣ n := by
      rcases h with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hn_eq : n = q * (n / q) := (Nat.mul_div_cancel' hqn).symm
      rw [hn_eq, hm]
      ring
    exact hnsq hsq
  intro hD
  have hDmod : arithDeriv n % q = 0 := Nat.mod_eq_zero_of_dvd hD
  rw [hmod] at hDmod
  exact hdiv (Nat.dvd_of_mod_eq_zero hDmod)

/-- A repeated prime factor of `n` divides `D`. -/
lemma dvd_deriv_of_factorization_two_le {n q : ℕ} (hn : n ≠ 0)
    (hq : q.Prime) (h2 : 2 ≤ n.factorization q) : q ∣ arithDeriv n := by
  have hsq : q ^ 2 ∣ n := (hq.pow_dvd_iff_le_factorization hn).mpr h2
  have h := prime_powers_divide_derivative (a := 1) hq (by simpa using hsq)
  simpa using h

/-- **RB1 (below-j factor repeated).**  Under the H2 antecedent `W j ∣ D`, every
prime factor `P k` of `n` with `k < j` has exponent at least `2`. -/
theorem below_j_repeated {n j k : ℕ} (hn : n ≠ 0) (hkj : k < j)
    (hPkn : P k ∣ n) (hWj : W j ∣ arithDeriv n) :
    2 ≤ n.factorization (P k) := by
  have hPkW : P k ∣ W j := Finset.dvd_prod_of_mem P (mem_range.mpr hkj)
  have hPkD : P k ∣ arithDeriv n := hPkW.trans hWj
  have hpos : 1 ≤ n.factorization (P k) :=
    ((P_prime k).dvd_iff_one_le_factorization hn).mp hPkn
  by_contra hnot
  have hval : n.factorization (P k) = 1 := by omega
  exact not_dvd_deriv_of_factorization_eq_one hn (P_prime k) hval hPkD

lemma weight_valuation (i j : ℕ) :
    (W i).factorization (P j) = if j < i then 1 else 0 :=
  OMA.R_oeis_a370115_R1.weight_valuation i j

/-- Every primorial weight `W j` is squarefree. -/
lemma W_squarefree (j : ℕ) : Squarefree (W j) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hx2
  let l := Nat.count Nat.Prime x
  have hl : P l = x := Nat.nth_count hx
  have hx2' : x ^ 2 ∣ W j := by simpa [pow_two] using hx2
  have h2 := (hx.pow_dvd_iff_le_factorization (W_pos j).ne').mp hx2'
  rw [← hl, weight_valuation] at h2
  split_ifs at h2 <;> omega

/-- Exact arithmetic derivative for `n = p^a q^b r` with distinct primes. -/
lemma arithDeriv_three_rep {p q r a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    arithDeriv (p ^ a * q ^ b * r) =
      p ^ (a - 1) * q ^ (b - 1) * (a * q * r + b * p * r + p * q) := by
  classical
  set n := p ^ a * q ^ b * r
  have hpa : p ^ a ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hqb : q ^ b ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hpn : p ^ a * q ^ b ≠ 0 := mul_ne_zero hpa hqb
  have hpf : n.primeFactors = {p, q, r} := by
    dsimp [n]
    rw [Nat.primeFactors_mul hpn hr.ne_zero, Nat.primeFactors_mul hpa hqb,
      Nat.primeFactors_prime_pow (by omega : a ≠ 0) hp,
      Nat.primeFactors_prime_pow (by omega : b ≠ 0) hq]
    have hrpf : r.primeFactors = {r} := by
      simpa using Nat.primeFactors_prime_pow (k := 1) (by omega) hr
    rw [hrpf]
    ext x
    simp [hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm]
  have hfacp : n.factorization p = a := by
    dsimp [n]
    rw [Nat.factorization_mul hpn hr.ne_zero, Nat.factorization_mul hpa hqb]
    simp [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
      hp.factorization, hq.factorization, hr.factorization,
      Finsupp.single_apply, hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm]
  have hfacq : n.factorization q = b := by
    dsimp [n]
    rw [Nat.factorization_mul hpn hr.ne_zero, Nat.factorization_mul hpa hqb]
    simp [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
      hp.factorization, hq.factorization, hr.factorization,
      Finsupp.single_apply, hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm]
  have hfacr : n.factorization r = 1 := by
    dsimp [n]
    rw [Nat.factorization_mul hpn hr.ne_zero, Nat.factorization_mul hpa hqb]
    simp [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
      hp.factorization, hq.factorization, hr.factorization,
      Finsupp.single_apply, hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm]
  have hpw : p ^ a = p * p ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega]
    rw [pow_succ']
  have hqw : q ^ b = q * q ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega]
    rw [pow_succ']
  have hdivp : n / p = p ^ (a - 1) * q ^ b * r := by
    have heq : n = p * (p ^ (a - 1) * q ^ b * r) := by
      dsimp [n]; rw [hpw]; ring
    rw [heq]
    exact Nat.mul_div_cancel_left _ hp.pos
  have hdivq : n / q = p ^ a * q ^ (b - 1) * r := by
    have heq : n = q * (p ^ a * q ^ (b - 1) * r) := by
      dsimp [n]; rw [hqw]; ring
    rw [heq]
    exact Nat.mul_div_cancel_left _ hq.pos
  have hdivr : n / r = p ^ a * q ^ b := by
    have heq : n = r * (p ^ a * q ^ b) := by
      dsimp [n]; ring
    rw [heq]
    exact Nat.mul_div_cancel_left _ hr.pos
  unfold arithDeriv
  rw [hpf]
  rw [Finset.sum_insert (by simp [hpq, hpr]),
      Finset.sum_insert (by simp [hqr]), Finset.sum_singleton]
  rw [hdivp, hdivq, hdivr, hfacp, hfacq, hfacr, hpw, hqw]
  ring

/-- **RB4.**  The `ω(n)=3` case with `n = p^a q^b r`, `p<q<r`, `a,b ≥ 2`,
`c = 1`, and `D = W_j` where `P j = r` is impossible. -/
theorem rb4_j_largest_prime_impossible {n p q r a b j : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hn : n = p ^ a * q ^ b * r)
    (hj : P j = r)
    (hD : arithDeriv n = W j) : False := by
  have hpqne : p ≠ q := by omega
  have hprne : p ≠ r := by omega
  have hqrne : q ≠ r := by omega
  have hn0 : n ≠ 0 := by
    rw [hn]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
      hr.ne_zero
  have hpa : p ^ a ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _
  have hpb : q ^ b ∣ n := by
    rw [hn]
    exact ⟨p ^ a * r, by ring⟩
  -- Squarefreeness of `D = W j` forces the repeated lower exponents to be `2`.
  have hpaD : p ^ (a - 1) ∣ W j := by
    rw [← hD]
    apply prime_powers_divide_derivative hp
    rwa [show a - 1 + 1 = a by omega]
  have hpbD : q ^ (b - 1) ∣ W j := by
    rw [← hD]
    apply prime_powers_divide_derivative hq
    rwa [show b - 1 + 1 = b by omega]
  have hsfW : Squarefree (W j) := W_squarefree j
  have ha2 : a = 2 := by
    have hle : ¬ 2 ≤ a - 1 := by
      intro h2
      have hsq : p ^ 2 ∣ W j := (Nat.pow_dvd_pow p h2).trans hpaD
      have hpp : p * p ∣ W j := by simpa [pow_two] using hsq
      exact (Nat.squarefree_iff_prime_squarefree.mp hsfW) p hp hpp
    omega
  have hb2 : b = 2 := by
    have hle : ¬ 2 ≤ b - 1 := by
      intro h2
      have hsq : q ^ 2 ∣ W j := (Nat.pow_dvd_pow q h2).trans hpbD
      have hqq : q * q ∣ W j := by simpa [pow_two] using hsq
      exact (Nat.squarefree_iff_prime_squarefree.mp hsfW) q hq hqq
    omega
  have hderiv := arithDeriv_three_rep (p := p) (q := q) (r := r) (a := a) (b := b)
    hp hq hr hpqne hprne hqrne (by omega) (by omega)
  have hWrepr : W j = p * q * (2 * q * r + 2 * p * r + p * q) := by
    rw [← hD, hn, hderiv, ha2, hb2]
    norm_num
  by_cases hp2 : p = 2
  · -- `p = 2` makes `4 ∣ W j`, contradicting squarefreeness.
    have h4 : 2 * 2 ∣ W j := by
      rw [hWrepr, hp2]
      refine ⟨q * (q * r + 2 * r + q), ?_⟩
      ring
    exact (Nat.squarefree_iff_prime_squarefree.mp hsfW) 2 Nat.prime_two h4
  · -- `p` odd makes `W j` odd, but `W j` contains the prime `2`.
    have hpodd : Odd p := hp.odd_of_ne_two hp2
    have hqodd : Odd q := by
      apply hq.odd_of_ne_two
      intro hq2
      rw [hq2] at hpq
      have := hp.two_le
      omega
    have hrodd : Odd r := by
      apply hr.odd_of_ne_two
      intro hr2
      rw [hr2] at hqr
      have hq2 := hq.two_le
      omega
    have hDodd : Odd (W j) := by
      rw [hWrepr]
      have hAodd : Odd (2 * q * r + 2 * p * r + p * q) := by
        have h1 : Even (2 * q * r + 2 * p * r) := by
          have ha1 : Even (2 * q * r) := ⟨q * r, by ring⟩
          have ha2 : Even (2 * p * r) := ⟨p * r, by ring⟩
          exact ha1.add ha2
        exact h1.add_odd (hpodd.mul hqodd)
      exact (hpodd.mul hqodd).mul hAodd
    have hjeq0 : j ≠ 0 := by
      intro hj0
      have hP0 : P 0 = 2 := Nat.nth_prime_zero_eq_two
      rw [hj0, hP0] at hj
      have hpr : 2 ≤ p := hp.two_le
      omega
    have h2dvd : 2 ∣ W j := by
      have h0 : P 0 = 2 := Nat.nth_prime_zero_eq_two
      have h := Finset.dvd_prod_of_mem P (mem_range.mpr (Nat.pos_of_ne_zero hjeq0))
      rwa [h0] at h
    have h2dvd' : 2 ∣ W j := h2dvd
    have hEven : Even (W j) := by
      rcases h2dvd' with ⟨m, hm⟩
      exact ⟨m, by rw [hm]; ring⟩
    exact (Nat.not_even_iff_odd.mpr hDodd) hEven

end OMA.A370115RouteB


/-!
# `oeis-a370115.R1.H2`: failure forces a prime factor above index `j`

For `D = arithDeriv n`, let `P t` be the `t`-th prime (zero-indexed),
`W t = ∏_{l<t} P l`, `digit n t = (D / W t) % P t`, and
`expo n t = n.factorization (P t)`.

Under `OMA.A370115RouteA.Failure n j` (the H2 antecedents together with the
failure bound `digit n t ≤ expo n t` for `t < D`), the largest prime-factor
index of `n` cannot equal `j`: there must be `t > j` with `P t ∣ n`.
Equivalently, if `∀ t > j, ¬ P t ∣ n`, then `Failure n j` is impossible.
This strictly generalizes `OMA.A370115RouteB.rb4_j_largest_prime_impossible`
from `ω(n) = 3` to all `ω(n)`.
-/

namespace OMA.A370115Tj

open Finset
open OMA.S_oeis_a370115
open OMA.A370115RouteA

/-- Under failure and the absence of prime factors above index `j`, all digits
above index `j` vanish. -/
lemma digits_zero_above_j {n j : ℕ} (hfail : Failure n j)
    (hno : ∀ t, j < t → ¬ P t ∣ n) :
    ∀ t, j < t → digit n t = 0 := by
  intro t hjt
  by_cases htD : t < arithDeriv n
  · have hle := hfail.2 t htD
    have hexp0 : expo n t = 0 := by
      by_contra hne
      have hpos : 0 < expo n t := Nat.pos_of_ne_zero hne
      exact hno t hjt (prime_dvd_of_expo_pos (P_prime t) hpos)
    omega
  · have hDle : arithDeriv n ≤ t := by omega
    have hDltW : arithDeriv n < W t := lt_of_le_of_lt hDle (index_lt_W t)
    unfold digit
    rw [Nat.div_eq_of_lt hDltW]
    simp

/-- Under failure and the absence of prime factors above index `j`, `j ≠ 0`. -/
lemma j_ne_zero {n j : ℕ} (hfail : Failure n j)
    (hno : ∀ t, j < t → ¬ P t ∣ n) : j ≠ 0 := by
  intro hj0
  have hcard : 2 < n.primeFactors.card := hfail.1.1
  have hsub : n.primeFactors ⊆ ({2} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqp, hqn, _⟩ := Nat.mem_primeFactors.mp hq
    let t := Nat.count Nat.Prime q
    have hPt : P t = q := Nat.nth_count hqp
    have hPtn : P t ∣ n := by rw [hPt]; exact hqn
    have hnot : ¬ j < t := by
      intro hlt
      exact hno t hlt hPtn
    have ht0 : t = 0 := by omega
    have hq2 : q = 2 := by
      rw [← hPt, ht0]
      exact Nat.nth_prime_zero_eq_two
    simp [hq2]
  have hle := Finset.card_le_card hsub
  have hc : n.primeFactors.card ≤ 1 := by simpa using hle
  omega

/-- Under failure and the absence of prime factors above index `j`, every
prime factor `P t` of `n` with `t < j` has exact exponent `2`. -/
lemma expo_eq_two_of_lt_j {n j t : ℕ} (hfail : Failure n j)
    (hno : ∀ u, j < u → ¬ P u ∣ n) (htj : t < j) (hPtn : P t ∣ n) :
    expo n t = 2 := by
  have hn0 : n ≠ 0 := Ante.ne_zero hfail.1
  have hge2 : 2 ≤ expo n t := below_j_repeated hfail htj hPtn
  have hD_eq : arithDeriv n = W j :=
    deriv_eq_W_of_top_eq_j hfail (digits_zero_above_j hfail hno)
  have hpowN : P t ^ expo n t ∣ n := by
    change P t ^ n.factorization (P t) ∣ n
    exact ((P_prime t).pow_dvd_iff_le_factorization hn0).mpr le_rfl
  have hpowD : P t ^ (expo n t - 1) ∣ arithDeriv n := by
    have he1 : (expo n t - 1) + 1 = expo n t := by omega
    have hpowN' : P t ^ ((expo n t - 1) + 1) ∣ n := by
      rw [he1]
      exact hpowN
    exact OMA.A370115RouteB.prime_powers_divide_derivative (P_prime t) hpowN'
  have hpowW : P t ^ (expo n t - 1) ∣ W j := by
    simpa [hD_eq] using hpowD
  have hfacW : (W j).factorization (P t) = 1 := by
    have hv := OMA.A370115RouteB.weight_valuation j t
    have hv' : (W j).factorization (P t) = if t < j then 1 else 0 := by
      simpa using hv
    rw [hv', if_pos htj]
  have hle_e : expo n t - 1 ≤ (W j).factorization (P t) :=
    ((P_prime t).pow_dvd_iff_le_factorization (W_pos j).ne').mp hpowW
  rw [hfacW] at hle_e
  omega


/-- Under failure and the absence of prime factors above index `j`, `2 ∤ n`. -/
lemma not_two_dvd {n j : ℕ} (hfail : Failure n j)
    (hno : ∀ t, j < t → ¬ P t ∣ n) : ¬ 2 ∣ n := by
  intro h2
  have h0j : 0 < j := Nat.pos_of_ne_zero (j_ne_zero hfail hno)
  have hn0 : n ≠ 0 := Ante.ne_zero hfail.1
  have hD_eq : arithDeriv n = W j :=
    deriv_eq_W_of_top_eq_j hfail (digits_zero_above_j hfail hno)
  have hP0 : P 0 = 2 := Nat.nth_prime_zero_eq_two
  have hP0n : P 0 ∣ n := by
    rw [hP0]
    exact h2
  have e0 : expo n 0 = 2 := expo_eq_two_of_lt_j hfail hno h0j hP0n
  have hfac2 : n.factorization 2 = 2 := by
    simpa [expo, Nat.nth_prime_zero_eq_two] using e0
  have h4n : 4 ∣ n := by
    have hP0sq : (P 0) ^ 2 ∣ n :=
      ((P_prime 0).pow_dvd_iff_le_factorization hn0).mpr (by
        change 2 ≤ expo n 0
        omega)
    simpa [hP0] using hP0sq
  have hD4 : 4 ∣ arithDeriv n := by
    unfold arithDeriv
    apply Finset.dvd_sum
    intro q hq
    obtain ⟨hqp, hqn, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases hq2 : q = 2
    · subst q
      rw [hfac2, Nat.div_mul_cancel h2]
      exact h4n
    · have hq_not4 : ¬ q ∣ 4 := by
        intro hq4
        have hq_le : q ≤ 4 := Nat.le_of_dvd (by norm_num) hq4
        have hq_ge : 2 ≤ q := hqp.two_le
        interval_cases q
        · exact hq2 rfl
        · norm_num at hq4
        · norm_num at hqp
      obtain ⟨m, hm⟩ := h4n
      have hqm : q ∣ m := by
        have hq4m : q ∣ 4 * m := by
          rw [← hm]
          exact hqn
        exact ((hqp.dvd_mul).mp hq4m).resolve_left hq_not4
      obtain ⟨k, hk⟩ := hqm
      have hnq : n / q = 4 * k := by
        rw [hm, hk]
        rw [show 4 * (q * k) = (4 * k) * q by ring]
        exact Nat.mul_div_cancel (4 * k) hqp.pos
      refine ⟨k * n.factorization q, ?_⟩
      rw [hnq]
      ring
  have h4W : 4 ∣ W j := by
    rw [← hD_eq]
    exact hD4
  have hWfac2 : (W j).factorization 2 = 1 := by
    have hv' : (W j).factorization 2 = if 0 < j then 1 else 0 := by
      have hv := OMA.A370115RouteB.weight_valuation j 0
      simpa [Nat.nth_prime_zero_eq_two] using hv
    rw [hv', if_pos h0j]
  have h2sq : 2 ^ 2 ∣ W j := by
    simpa using h4W
  have hge2 : 2 ≤ (W j).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (W_pos j).ne').mp h2sq
  omega


/-- Under failure and the absence of prime factors above index `j`, the
arithmetic derivative `D` is odd (not divisible by `2`). -/
lemma not_two_dvd_deriv {n j : ℕ} (hfail : Failure n j)
    (hno : ∀ t, j < t → ¬ P t ∣ n) (h2n : ¬ 2 ∣ n) :
    ¬ 2 ∣ arithDeriv n := by
  classical
  have h0j : 0 < j := Nat.pos_of_ne_zero (j_ne_zero hfail hno)
  have hn0 : n ≠ 0 := Ante.ne_zero hfail.1
  obtain ⟨_, _, hPjn, _, _, _, _, _⟩ := hfail.1
  have hmemj : P j ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨P_prime j, hPjn, hn0⟩
  let term : ℕ → ℕ := fun q => n / q * n.factorization q
  have harith : arithDeriv n = ∑ q ∈ n.primeFactors, term q := rfl
  have htermj : term (P j) = n / P j := by
    have hfacj : n.factorization (P j) = 1 := by
      simpa [expo] using Ante.expo_j_eq_one hfail.1
    unfold term
    rw [hfacj]
    simp
  have htermj_not2 : ¬ 2 ∣ term (P j) := by
    rw [htermj]
    intro hdiv
    have hmul : 2 ∣ P j * (n / P j) := dvd_mul_of_dvd_right hdiv (P j)
    have hcancel : P j * (n / P j) = n := Nat.mul_div_cancel' hPjn
    exact h2n (hcancel ▸ hmul)
  have hsum_erase_even : 2 ∣ ∑ q ∈ n.primeFactors.erase (P j), term q := by
    apply Finset.dvd_sum
    intro q hq
    obtain ⟨hqne, hqmem⟩ := Finset.mem_erase.mp hq
    obtain ⟨hqp, hqn, _⟩ := Nat.mem_primeFactors.mp hqmem
    let t := Nat.count Nat.Prime q
    have hPt : P t = q := Nat.nth_count hqp
    have hPtn : P t ∣ n := by rw [hPt]; exact hqn
    have hnotjt : ¬ j < t := by
      intro hlt
      exact hno t hlt hPtn
    have htnj : t ≠ j := by
      intro htj
      apply hqne
      rw [← hPt, htj]
    have htj : t < j := by omega
    have hfacq : n.factorization q = 2 := by
      have he := expo_eq_two_of_lt_j hfail hno htj hPtn
      simpa [expo, hPt] using he
    refine ⟨n / q, ?_⟩
    unfold term
    rw [hfacq]
    ring
  have htermj_mod : term (P j) % 2 = 1 := by
    have hlt : term (P j) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hne : term (P j) % 2 ≠ 0 := by
      intro hz
      exact htermj_not2 (Nat.dvd_of_mod_eq_zero hz)
    omega
  intro hD2
  have hDmod : arithDeriv n % 2 = 0 := Nat.mod_eq_zero_of_dvd hD2
  have hsum_mod : (∑ q ∈ n.primeFactors.erase (P j), term q) % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd hsum_erase_even
  have hDsum := Finset.sum_erase_add n.primeFactors term hmemj
  rw [harith, ← hDsum, Nat.add_mod, hsum_mod, htermj_mod] at hDmod
  norm_num at hDmod


/-- **Main theorem (negative form).**  Under H2 antecedents and failure, the
largest prime-factor index of `n` cannot equal `j`: assuming no prime factor
`P t` of `n` has `t > j` gives `False`. -/
theorem failure_no_prime_gt_j {n j : ℕ} (hfail : Failure n j)
    (hno : ∀ t, j < t → ¬ P t ∣ n) : False := by
  have hn2 : ¬ 2 ∣ n := not_two_dvd hfail hno
  have hDodd : ¬ 2 ∣ arithDeriv n := not_two_dvd_deriv hfail hno hn2
  have h0j : 0 < j := Nat.pos_of_ne_zero (j_ne_zero hfail hno)
  have hD_eq : arithDeriv n = W j :=
    deriv_eq_W_of_top_eq_j hfail (digits_zero_above_j hfail hno)
  have h2D : 2 ∣ arithDeriv n := by
    rw [hD_eq]
    have hP0 : P 0 = 2 := Nat.nth_prime_zero_eq_two
    rw [← hP0]
    exact Finset.dvd_prod_of_mem P (Finset.mem_range.mpr h0j)
  exact hDodd h2D

/-- **Main theorem.**  Under H2 antecedents and failure, there exists a prime
factor `P t` of `n` with index `t > j`. -/
theorem failure_exists_prime_gt_j {n j : ℕ} (hfail : Failure n j) :
    ∃ t, j < t ∧ P t ∣ n := by
  by_contra h
  have hno : ∀ t, j < t → ¬ P t ∣ n := by
    intro t hjt hdiv
    exact h ⟨t, hjt, hdiv⟩
  exact failure_no_prime_gt_j hfail hno

end OMA.A370115Tj


/-!
# `oeis-a370115.R1.H2`: the `T = j` top-digit branch with primes above `j`

This file works on the residual `H2_Tj_primorial` of the skeleton
(the residual skeleton).  Unlike the sibling
file `proofs/oeis-a370115.R1.H2.Tj.lean`, we do **not** assume that `n` has no
prime factor `P t` with `t > j`; we only assume that all primorial digits above
index `j` vanish (`htop`).  Under `Failure n j` and `htop`, we show:

* `top_digit_j_below_expo_two`: every prime factor `P t` of `n` with `t < j`
  occurs to exact exponent `2`.
* `top_digit_j_j_ne_zero`: the top-digit index `j` is nonzero.
* `top_digit_j_two_dvd_false`: the remaining open case necessarily satisfies
  `¬ 2 ∣ n`.

The proof patterns adapt `not_two_dvd` and `expo_eq_two_of_lt_j` from
`proofs/oeis-a370115.R1.H2.Tj.lean` (same team), replacing the hypothesis
`hno` ("no prime factor above `j`") by `htop` ("no nonzero digit above `j`").
-/

namespace OMA.A370115TjTop

open Finset
open OMA.S_oeis_a370115
open OMA.A370115RouteA

/-- Under failure and vanishing digits above `j`, every prime factor `P t`
of `n` with `t < j` has exact exponent `2`. -/
theorem top_digit_j_below_expo_two {n j t : ℕ} (hfail : Failure n j)
    (htop : ∀ u, j < u → digit n u = 0) (htj : t < j) (hPtn : P t ∣ n) :
    expo n t = 2 := by
  have hn0 : n ≠ 0 := Ante.ne_zero hfail.1
  have hge2 : 2 ≤ expo n t := below_j_repeated hfail htj hPtn
  have hD_eq : arithDeriv n = W j :=
    deriv_eq_W_of_top_eq_j hfail htop
  have hpowN : P t ^ expo n t ∣ n := by
    change P t ^ n.factorization (P t) ∣ n
    exact ((P_prime t).pow_dvd_iff_le_factorization hn0).mpr le_rfl
  have hpowD : P t ^ (expo n t - 1) ∣ arithDeriv n := by
    have he1 : (expo n t - 1) + 1 = expo n t := by omega
    have hpowN' : P t ^ ((expo n t - 1) + 1) ∣ n := by
      rw [he1]
      exact hpowN
    exact OMA.A370115RouteB.prime_powers_divide_derivative (P_prime t) hpowN'
  have hpowW : P t ^ (expo n t - 1) ∣ W j := by
    simpa [hD_eq] using hpowD
  have hfacW : (W j).factorization (P t) = 1 := by
    have hv := OMA.A370115RouteB.weight_valuation j t
    have hv' : (W j).factorization (P t) = if t < j then 1 else 0 := by
      simpa using hv
    rw [hv', if_pos htj]
  have hle_e : expo n t - 1 ≤ (W j).factorization (P t) :=
    ((P_prime t).pow_dvd_iff_le_factorization (W_pos j).ne').mp hpowW
  rw [hfacW] at hle_e
  omega

/-- Under failure and vanishing digits above `j`, the top-digit index `j`
cannot be `0`: otherwise `D = W 0 = 1`, while the nonsquarefree antecedent
produces a prime `r` dividing `D = 1`. -/
theorem top_digit_j_j_ne_zero {n j : ℕ} (hfail : Failure n j)
    (htop : ∀ t, j < t → digit n t = 0) : j ≠ 0 := by
  intro hj0
  have hD_eq : arithDeriv n = W j :=
    deriv_eq_W_of_top_eq_j hfail htop
  obtain ⟨r, hrp, hr2⟩ := hfail.1.2.1
  have hrD : r ∣ arithDeriv n := by
    have h := OMA.A370115RouteB.prime_powers_divide_derivative
      (a := 1) hrp (by simpa using hr2)
    simpa using h
  have hrW : r ∣ W j := by
    rwa [hD_eq] at hrD
  rw [hj0] at hrW
  simp [W] at hrW
  have := hrp.two_le
  omega

/-- **Main theorem.**  Under failure and vanishing digits above `j`, `n` is
not divisible by `2`.  Thus the `H2_Tj_primorial` residual reduces to the
case `¬ 2 ∣ n` (where prime factors above `j` may still occur). -/
theorem top_digit_j_two_dvd_false {n j : ℕ} (hfail : Failure n j)
    (htop : ∀ t, j < t → digit n t = 0) : ¬ 2 ∣ n := by
  intro h2
  have h0j : 0 < j := Nat.pos_of_ne_zero (top_digit_j_j_ne_zero hfail htop)
  have hn0 : n ≠ 0 := Ante.ne_zero hfail.1
  have hD_eq : arithDeriv n = W j :=
    deriv_eq_W_of_top_eq_j hfail htop
  have hP0 : P 0 = 2 := Nat.nth_prime_zero_eq_two
  have hP0n : P 0 ∣ n := by
    rw [hP0]
    exact h2
  have e0 : expo n 0 = 2 :=
    top_digit_j_below_expo_two hfail htop h0j hP0n
  have hfac2 : n.factorization 2 = 2 := by
    simpa [expo, Nat.nth_prime_zero_eq_two] using e0
  have h4n : 4 ∣ n := by
    have hP0sq : (P 0) ^ 2 ∣ n :=
      ((P_prime 0).pow_dvd_iff_le_factorization hn0).mpr (by
        change 2 ≤ expo n 0
        omega)
    simpa [hP0] using hP0sq
  have hD4 : 4 ∣ arithDeriv n := by
    unfold arithDeriv
    apply Finset.dvd_sum
    intro q hq
    obtain ⟨hqp, hqn, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases hq2 : q = 2
    · subst q
      rw [hfac2, Nat.div_mul_cancel h2]
      exact h4n
    · have hq_not4 : ¬ q ∣ 4 := by
        intro hq4
        have hq_le : q ≤ 4 := Nat.le_of_dvd (by norm_num) hq4
        have hq_ge : 2 ≤ q := hqp.two_le
        interval_cases q
        · exact hq2 rfl
        · norm_num at hq4
        · norm_num at hqp
      obtain ⟨m, hm⟩ := h4n
      have hqm : q ∣ m := by
        have hq4m : q ∣ 4 * m := by
          rw [← hm]
          exact hqn
        exact ((hqp.dvd_mul).mp hq4m).resolve_left hq_not4
      obtain ⟨k, hk⟩ := hqm
      have hnq : n / q = 4 * k := by
        rw [hm, hk]
        rw [show 4 * (q * k) = (4 * k) * q by ring]
        exact Nat.mul_div_cancel (4 * k) hqp.pos
      refine ⟨k * n.factorization q, ?_⟩
      rw [hnq]
      ring
  have h4W : 4 ∣ W j := by
    rw [← hD_eq]
    exact hD4
  have hWfac2 : (W j).factorization 2 = 1 := by
    have hv' : (W j).factorization 2 = if 0 < j then 1 else 0 := by
      have hv := OMA.A370115RouteB.weight_valuation j 0
      simpa [Nat.nth_prime_zero_eq_two] using hv
    rw [hv', if_pos h0j]
  have h2sq : 2 ^ 2 ∣ W j := by
    simpa using h4W
  have hge2 : 2 ≤ (W j).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (W_pos j).ne').mp h2sq
  omega

end OMA.A370115TjTop

namespace OMA.R_oeis_a370115_R1_H2_R1

open OMA.S_oeis_a370115
open OMA.A370115RouteA

/-- Residual 1: top digit at `j` with `n` odd. -/
def H1 : Prop :=
  ∀ n j : ℕ, Ante n j → (∀ t, j < t → digit n t = 0) → ¬ 2 ∣ n →
    ∃ t, t < arithDeriv n ∧ expo n t < digit n t

/-- Residual 2: three prime factors, `P j` minimal. -/
def H2 : Prop :=
  ∀ n j : ℕ, Ante n j → n.primeFactors.card = 3 →
    (∀ p ∈ n.primeFactors, P j ≤ p) →
    ∃ t, t < arithDeriv n ∧ expo n t < digit n t

/-- Residual 3: three prime factors, with a prime factor below `P j` and one
above `P j`. -/
def H3 : Prop :=
  ∀ n j : ℕ, Ante n j → n.primeFactors.card = 3 →
    (∃ p ∈ n.primeFactors, p < P j) →
    (∃ p ∈ n.primeFactors, P j < p) →
    ∃ t, t < arithDeriv n ∧ expo n t < digit n t

/-- Residual 4: at least four prime factors and a nonzero digit above `j`. -/
def H4 : Prop :=
  ∀ n j : ℕ, Ante n j →
    (∃ t, j < t ∧ 0 < digit n t) →
    ∃ t, t < arithDeriv n ∧ expo n t < digit n t

/-- The proved intermediate theorem `failure_exists_prime_gt_j` gives a prime
factor above `P j` under failure. -/
lemma above_of_failure {n j : ℕ} (hfail : Failure n j) :
    ∃ p ∈ n.primeFactors, P j < p := by
  obtain ⟨t, hjt, hdiv⟩ := OMA.A370115Tj.failure_exists_prime_gt_j hfail
  have hn0 : n ≠ 0 := by
    intro hn
    have hcard := hfail.1.1
    subst hn
    simp at hcard
  have hmem : P t ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨P_prime t, hdiv, hn0⟩
  exact ⟨P t, hmem, Nat.nth_strictMono Nat.infinite_setOfPred_prime hjt⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a370115_R1.H2 := by
  intro h1 h2 h3 h4 n j hcard hsq hj hj2 hbelow hWj hdigit hcong
  let hante : Ante n j :=
    ⟨hcard, hsq, hj, hj2, hbelow, hWj, hdigit, hcong⟩
  by_contra hnot
  have hfail : Failure n j := by
    refine ⟨hante, ?_⟩
    intro t ht
    by_contra hlt
    push Not at hlt
    exact hnot ⟨t, ht, hlt⟩
  by_cases htop : ∀ t, j < t → digit n t = 0
  · by_cases h2dvd : 2 ∣ n
    · exact OMA.A370115TjTop.top_digit_j_two_dvd_false hfail htop h2dvd
    · exact hnot (h1 n j hante htop h2dvd)
  · push Not at htop
    obtain ⟨T, hjT, hTne⟩ := htop
    have habove : ∃ p ∈ n.primeFactors, P j < p :=
      above_of_failure hfail
    by_cases hω3 : n.primeFactors.card = 3
    · by_cases hmin : ∀ p ∈ n.primeFactors, P j ≤ p
      · exact hnot (h2 n j hante hω3 hmin)
      · push Not at hmin
        obtain ⟨p, hp, hplt⟩ := hmin
        exact hnot (h3 n j hante hω3 ⟨p, hp, hplt⟩ habove)
    · have hTpos : 0 < digit n T := Nat.pos_of_ne_zero hTne
      exact hnot (h4 n j hante ⟨T, hjT, hTpos⟩)

end OMA.R_oeis_a370115_R1_H2_R1
