/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by Sudharsan Rajendiran (@SudharsanAnimations), PR #60717 (statement commit a4327d705bf74e4c8a21c8e9c43bd67bf948621a), based on OEIS A343327 (https://oeis.org/A343327).
Proof adapted from Shubham Milind Phal (@shubhamphal), lefttosolve2/open-math-agents PR #189392.
Source: https://github.com/shubhamphal/open-math-agents/blob/f4390a7efc53e23a404b725f2592837459f329b6/proofs/oeis-a343327.lean
Source commit: f4390a7efc53e23a404b725f2592837459f329b6
Changes: added attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a343327
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime

/-!
# Natural Ordering of Primes and Complete Fiber Structure of OEIS A343327

We resolve the open conjecture of David James Sycamore (OEIS A343327, 2021) on the self-referential
divisor-count recurrence defined by `a(1) = 1` and
`a(n + 1) = d(a(n)) * #{1 ≤ k ≤ n : d(a(k)) = d(a(n))}`, where `d(m)` denotes the number of
positive divisors of `m`: after the first occurrence `a(3) = 2`, the prime terms of `a` appear in
strictly increasing natural order. We also establish the global structure of the sequence:

1. A sharp multiplicative fourth-moment divisor inequality `25025 * d(n) ^ 4 ≤ 127401984 * n`
   for all `n ≥ 1`, attained at `n = 21621600` (`divisor_fourth_pow_le`).
2. A power-of-two cascade theorem via dyadic exponent completion and an elementary
   Legendre-Chebyshev central-binomial prime-counting bound: for every `m ≥ 10` and `n ≥ 1`, if
   `a(n) ≥ ⌈2 ^ (4 * m) / 5091⌉`, then `2 ^ (m - 1)` appears strictly before index `n`
   (`two_pow_occurs_before_threshold`).
3. Strict monotonicity of prime terms from index `4` onward (`primes_strictly_increasing`),
   existence and uniqueness of every prime occurrence from index `4` onward
   (`existsUnique_prime_occurrence`), and the canonical order isomorphism with the sequence of
   prime numbers (`nth_prime_occurrence_eq_nth_prime`).
4. Composite flanking of every odd prime occurrence and explicit effective two-sided exponential
   bounds `2 ^ ((p - 3) / 2) < primeIndex p ≤ p * 2 ^ (4 * p - 12)`
   (`odd_prime_flanking_and_bounds`).
5. Existence and unconditional strict monotonicity of the first-occurrence index `firstTwoPow e`
   of `2 ^ e` across all `e : ℕ` (`firstTwoPow_spec_and_strictMono`).
6. Infinitude of every divisor-count fiber `d ≥ 2` (`divisor_count_fiber_infinite`), surjectivity
   onto all positive integers (`surjective_pos`), and the exact closed-form multiplicity `d(m) - 1`
   for every `m ≥ 3` and `2` for `m ∈ {1, 2}` (`multiplicity_eq`).
7. Exclusion of prime-power predecessors `q ^ (p - 1)` with `q ≥ 5` for every prime `p ≥ 59`
   (`prime_predecessor_two_or_three_pow`) and confirmation of the predecessor law
   `a(primeIndex p - 1) = 2 ^ (p - 1)` with `primeIndex p - 1 = firstTwoPow (p - 1)` for
   `p ∈ {3, 5, 7}` and every prime `p ≥ 250000` (`prime_predecessor_eq_two_pow`).
-/

namespace OeisA343327

/-! ## Public definitions -/

/-- One-step transition of OEIS A343327 on a reverse-chronological prefix list `l`:
`d(a(n))` times the number of terms of `l` having divisor count `d(a(n))`. -/
def next (l : List ℕ) : ℕ :=
  let t := (l.headD 0).divisors.card
  t * (l.filter fun x => x.divisors.card = t).length

/-- Reverse-chronological prefix list `terms n = [a(n + 1), ..., a(1)]` of OEIS A343327. -/
def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => next (terms n) :: terms n

/-- The 1-indexed sequence OEIS A343327, with convention `a 0 = 0`. -/
def a (n : ℕ) : ℕ := if n = 0 then 0 else (terms (n - 1)).headD 0

/-- The unique index `i ≥ 4` at which a prime `p` occurs in OEIS A343327. -/
noncomputable def primeIndex (p : ℕ) : ℕ := sInf {i : ℕ | 4 ≤ i ∧ a i = p}

/-- The least index `n ≥ 1` at which `2 ^ e` occurs in OEIS A343327. -/
noncomputable def firstTwoPow (e : ℕ) : ℕ := sInf {n : ℕ | 1 ≤ n ∧ a n = 2 ^ e}

/-! ## Finite-product helpers and basic recurrence structure -/

private theorem nat_prod_le_prod {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ s, f x ≤ g x) : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.prod_insert hxt, Finset.prod_insert hxt]
    exact Nat.mul_le_mul (h x (Finset.mem_insert_self x t))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

private theorem nat_prod_le_prod_of_subset {α : Type*} {s t : Finset α}
    (f : α → ℕ) (hst : s ⊆ t) (hpos : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  classical
  rw [← Finset.sdiff_union_of_subset hst, Finset.prod_union Finset.sdiff_disjoint]
  have hone : 1 ≤ ∏ x ∈ t \ s, f x := by
    have hle := nat_prod_le_prod (t \ s) (fun _ => 1) f
      (fun x hx => hpos x (Finset.mem_sdiff.mp hx).1)
    simpa using hle
  simpa using Nat.mul_le_mul_right (∏ x ∈ s, f x) hone

private def dSeq (n : ℕ) : ℕ := (a n).divisors.card

private def cnt (d n : ℕ) : ℕ := ((Finset.Icc 1 n).filter fun k => dSeq k = d).card

private theorem cnt_zero (d : ℕ) : cnt d 0 = 0 := by simp [cnt]

private theorem cnt_succ (d n : ℕ) :
    cnt d (n + 1) = cnt d n + if dSeq (n + 1) = d then 1 else 0 := by
  unfold cnt
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [hIcc, Finset.filter_insert]
  split_ifs <;> simp [Finset.card_insert_of_notMem, hnot]

private theorem cnt_mono (d : ℕ) {m n : ℕ} (h : m ≤ n) : cnt d m ≤ cnt d n :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

private theorem cnt_self_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cnt (dSeq n) n :=
  Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, rfl⟩⟩

private theorem cnt_le_self (d n : ℕ) : cnt d n ≤ n := by
  calc cnt d n ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ = n := by simp

private theorem filter_terms_eq_cnt (d n : ℕ) :
    ((terms n).filter fun x => x.divisors.card = d).length = cnt d (n + 1) := by
  induction n with
  | zero =>
    rw [cnt_succ, cnt_zero]
    have ha1 : dSeq 1 = (1 : ℕ).divisors.card := rfl
    rw [ha1, terms, List.filter_cons, List.filter_nil]
    by_cases h : (1 : ℕ) = d
    · subst h; rfl
    · simp [h]
  | succ m ih =>
    rw [cnt_succ, terms, List.filter_cons]
    have ha : dSeq (m + 2) = (next (terms m)).divisors.card := by simp [dSeq, a, terms]
    rw [ha]
    by_cases h : (next (terms m)).divisors.card = d
    · simp [h, ih, Nat.add_comm]
    · simp [h, ih]

private theorem a_succ_eq {n : ℕ} (hn : 1 ≤ n) : a (n + 1) = dSeq n * cnt (dSeq n) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have ha : a (m + 1) = (terms m).headD 0 := by simp [a]
  have hd : dSeq (m + 1) = ((terms m).headD 0).divisors.card := by simp [dSeq, ha]
  simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, terms, List.headD_cons, next]
  rw [← hd, filter_terms_eq_cnt]

private theorem a_one : a 1 = 1 := rfl

private theorem a_two : a 2 = 1 := rfl

private theorem a_three : a 3 = 2 := rfl

private theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; exact le_rfl
    · have hm1 : 1 ≤ m := by omega
      rw [a_succ_eq hm1]
      have hd : 1 ≤ dSeq m := Finset.card_pos.mpr
        ⟨1, Nat.one_mem_divisors.mpr (by have := ih hm1; omega)⟩
      exact Nat.mul_pos hd (cnt_self_pos hm1)

private theorem a_ge_two {n : ℕ} (hn : 3 ≤ n) : 2 ≤ a n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m = 2
    · subst hm2; norm_num [a_three]
    · have ham : 2 ≤ a m := ih (by omega)
      rw [a_succ_eq (by omega : 1 ≤ m)]
      have hd : 2 ≤ dSeq m := by
        unfold dSeq
        calc 2 = ({1, a m} : Finset ℕ).card := (Finset.card_pair (by omega)).symm
          _ ≤ (a m).divisors.card := Finset.card_le_card fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Nat.one_mem_divisors.mpr (by omega)
              · exact Nat.mem_divisors_self (a m) (by omega)
      exact le_trans hd (Nat.le_mul_of_pos_right _ (cnt_self_pos (by omega)))

private theorem dSeq_ge_two {n : ℕ} (hn : 3 ≤ n) : 2 ≤ dSeq n := by
  have ha : 2 ≤ a n := a_ge_two hn
  unfold dSeq
  calc 2 = ({1, a n} : Finset ℕ).card := (Finset.card_pair (by omega)).symm
    _ ≤ (a n).divisors.card := Finset.card_le_card fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.one_mem_divisors.mpr (by omega)
        · exact Nat.mem_divisors_self (a n) (by omega)

private theorem dSeq_eq_one_iff {n : ℕ} (hn : 1 ≤ n) : dSeq n = 1 ↔ n = 1 ∨ n = 2 := by
  unfold dSeq; rw [Nat.divisors_card_eq_one_iff]
  constructor
  · intro h
    by_cases h3 : 3 ≤ n
    · have := a_ge_two h3; omega
    · omega
  · rintro (rfl | rfl) <;> rfl

private theorem exists_step_of_le_cnt {d n t : ℕ} (ht : 1 ≤ t) (hcnt : t ≤ cnt d n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ dSeq k = d ∧ cnt d k = t ∧ a (k + 1) = d * t := by
  induction n with
  | zero => rw [cnt_zero] at hcnt; omega
  | succ m ih =>
    by_cases hm : t ≤ cnt d m
    · obtain ⟨k, hk1, hkm, hdk, hck, hak⟩ := ih hm
      exact ⟨k, hk1, by omega, hdk, hck, hak⟩
    · have hstep := cnt_succ d m
      by_cases hd : dSeq (m + 1) = d
      · rw [if_pos hd] at hstep
        have heq : cnt d (m + 1) = t := by omega
        exact ⟨m + 1, by omega, le_rfl, hd, heq, by rw [a_succ_eq (by omega), hd, heq]⟩
      · rw [if_neg hd] at hstep; omega

private theorem step_unique {d k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂)
    (hd1 : dSeq k₁ = d) (hd2 : dSeq k₂ = d) (hc : cnt d k₁ = cnt d k₂) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' h2
    have hle := cnt_mono d (by omega : k₁ ≤ u)
    have hs := cnt_succ d u; rw [if_pos hd2] at hs; omega
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' h1
    have hle := cnt_mono d (by omega : k₂ ≤ u)
    have hs := cnt_succ d u; rw [if_pos hd1] at hs; omega

private theorem cnt_prime_pow_lt_of_avoid {q m s u : ℕ} (hq : 1 ≤ q) (hs1 : 1 ≤ s)
    (hsm : s ≤ m - 1) (havoid : ∀ k : ℕ, 1 ≤ k → k ≤ u + 1 → a k ≠ q ^ (m - 1)) :
    cnt (q ^ s) u < q ^ (m - 1 - s) := by
  by_contra hge
  obtain ⟨k, hk1, hku, _, _, hak⟩ :=
    exists_step_of_le_cnt (Nat.one_le_pow _ _ hq) (by omega : q ^ (m - 1 - s) ≤ cnt (q ^ s) u)
  rw [← pow_add, show s + (m - 1 - s) = m - 1 by omega] at hak
  exact havoid (k + 1) (by omega) (by omega) hak

/-! ## Prime occurrence characterization and uniqueness -/

private theorem prime_term_iff {n : ℕ} (hn : 3 ≤ n) :
    (a (n + 1)).Prime ↔ (dSeq n).Prime ∧ cnt (dSeq n) n = 1 := by
  rw [a_succ_eq (by omega)]
  have hd : 2 ≤ dSeq n := dSeq_ge_two hn
  have hc : 1 ≤ cnt (dSeq n) n := cnt_self_pos (by omega)
  constructor
  · intro hp
    rcases hp.isUnit_or_isUnit rfl with hu | hu
    · rw [Nat.isUnit_iff] at hu; omega
    · rw [Nat.isUnit_iff] at hu; rw [hu, mul_one] at hp; exact ⟨hp, hu⟩
  · rintro ⟨hp, hc1⟩; simpa [hc1] using hp

private theorem prime_term_eq_dSeq {n : ℕ} (hn : 3 ≤ n) (hp : (a (n + 1)).Prime) :
    a (n + 1) = dSeq n ∧ cnt (dSeq n) n = 1 := by
  obtain ⟨_, hc1⟩ := (prime_term_iff hn).mp hp
  exact ⟨by rw [a_succ_eq (by omega), hc1, mul_one], hc1⟩

private theorem prime_term_unique {i j : ℕ} (hi : 4 ≤ i) (hj : 4 ≤ j) (hp : (a i).Prime)
    (heq : a i = a j) : i = j := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
  obtain ⟨hi1, hci⟩ := prime_term_eq_dSeq (by omega) hp
  obtain ⟨hj1, hcj⟩ := prime_term_eq_dSeq (by omega) (heq ▸ hp)
  have hduv : dSeq u = dSeq v := by omega
  have huv := step_unique (by omega) (by omega) rfl hduv.symm (by rw [hci, hduv, hcj])
  omega

private theorem eq_prime_pow_of_card_divisors_prime {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hd : n.divisors.card = p) : ∃ q : ℕ, q.Prime ∧ n = q ^ (p - 1) := by
  have hn0 : n ≠ 0 := by omega
  have hgt1 : n ≠ 1 := fun h => by subst h; simp at hd; exact hp.ne_one hd.symm
  obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd hgt1
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqdvd, hn0⟩
  rw [Nat.card_divisors hn0, ← Finset.mul_prod_erase _ _ hqmem] at hd
  have he1 : 2 ≤ n.factorization q + 1 := by
    have := Nat.Prime.factorization_pos_of_dvd hqp hn0 hqdvd; omega
  have heq_p : p = n.factorization q + 1 :=
    (hp.dvd_iff_eq (by omega)).mp ⟨_, hd.symm⟩
  have hpr : ∏ r ∈ n.primeFactors.erase q, (n.factorization r + 1) = 1 := by
    have hmul : p * 1 = p * ∏ r ∈ n.primeFactors.erase q, (n.factorization r + 1) := by
      calc p * 1 = p := mul_one p
        _ = (n.factorization q + 1) *
              ∏ r ∈ n.primeFactors.erase q, (n.factorization r + 1) := hd.symm
        _ = p * ∏ r ∈ n.primeFactors.erase q, (n.factorization r + 1) := by rw [← heq_p]
    exact (Nat.mul_left_cancel hp.pos hmul).symm
  have hrest : n.primeFactors.erase q = ∅ := by
    by_contra hne
    obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hrm := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hr)
    have hr2 : 2 ≤ n.factorization r + 1 := by
      have := Nat.Prime.factorization_pos_of_dvd hrm.1 hn0 hrm.2.1; omega
    have := Nat.le_of_dvd one_pos (hpr ▸ Finset.dvd_prod_of_mem _ hr); omega
  have hpf : n.primeFactors = {q} := by
    ext r; constructor
    · intro hr
      by_cases hrq : r = q
      · simp [hrq]
      · have : r ∈ n.primeFactors.erase q := Finset.mem_erase.mpr ⟨hrq, hr⟩
        simp [hrest] at this
    · intro hr; simp only [Finset.mem_singleton] at hr; rwa [hr]
  refine ⟨q, hqp, ?_⟩
  have hfact := Nat.prod_factorization_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton,
    show n.factorization q = p - 1 by omega] at hfact
  exact hfact.symm

private theorem mul_eq_prime_pow {q e x y : ℕ} (hq : q.Prime) (hx : 2 ≤ x)
    (hxy : x * y = q ^ e) : ∃ r : ℕ, 1 ≤ r ∧ r ≤ e ∧ x = q ^ r ∧ y = q ^ (e - r) := by
  obtain ⟨r, hre, rfl⟩ := (Nat.dvd_prime_pow hq).mp ⟨y, hxy.symm⟩
  have hr1 : 1 ≤ r := by
    by_cases hr0 : r = 0
    · subst hr0; simp at hx
    · omega
  refine ⟨r, hr1, hre, rfl, ?_⟩
  have hmul : q ^ r * y = q ^ r * q ^ (e - r) := by
    rw [hxy, ← pow_add, show r + (e - r) = e by omega]
  exact Nat.mul_left_cancel (Nat.pos_of_ne_zero (pow_ne_zero r hq.ne_zero)) hmul

/-! ## Certified 141-term prefix -/

private def incAt : List ℕ → ℕ → List ℕ
  | [], 0 => [1]
  | [], k + 1 => 0 :: incAt [] k
  | x :: xs, 0 => (x + 1) :: xs
  | x :: xs, k + 1 => x :: incAt xs k

private theorem getD_incAt (cs : List ℕ) (t d : ℕ) :
    (incAt cs t).getD d 0 = (if t = d then 1 else 0) + cs.getD d 0 := by
  induction cs generalizing t d with
  | nil =>
    induction t generalizing d with
    | zero => cases d <;> simp [incAt]
    | succ t ih =>
      cases d with
      | zero => simp [incAt]
      | succ d => simpa [incAt] using ih d
  | cons x xs ih =>
    cases t with
    | zero => cases d <;> simp [incAt, Nat.add_comm]
    | succ t =>
      cases d with
      | zero => simp [incAt]
      | succ d => simpa [incAt] using ih t d

private def StateOk (n h : ℕ) (cs : List ℕ) : Prop :=
  (terms n).headD 0 = h ∧
    ∀ d : ℕ, ((terms n).filter fun x => x.divisors.card = d).length = cs.getD d 0

private theorem stateOk_zero : StateOk 0 1 [0, 1] := by
  refine ⟨rfl, fun d => ?_⟩
  match d with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    simp [terms]

private theorem stateOk_step {n h t h' t' : ℕ} {cs cs' : List ℕ} (hs : StateOk n h cs)
    (ht : h.divisors.card = t) (hh' : t * cs.getD t 0 = h') (ht' : h'.divisors.card = t')
    (hcs : incAt cs t' = cs') : a (n + 2) = h' ∧ StateOk (n + 1) h' cs' := by
  have hnx : next (terms n) = h' := by
    dsimp only [next]; rw [hs.1, ht, hs.2 t, hh']
  refine ⟨by simp [a, terms, hnx], by simp [terms, hnx], fun d => ?_⟩
  rw [← hcs, getD_incAt, terms, List.filter_cons, hnx, ht']
  by_cases hd : t' = d <;> simp [hd, hs.2 d, Nat.add_comm]

private theorem dc_pr {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors, Finset.card_pair hp.one_lt.ne]

private theorem dc_pp {p e c : ℕ} (hp : p.Prime) (hc : e + 1 = c) :
    (p ^ e).divisors.card = c := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, hc]

private theorem dc_mul {u v cu cv c : ℕ} (hcop : Nat.gcd u v = 1)
    (hu : u.divisors.card = cu) (hv : v.divisors.card = cv) (hc : cu * cv = c) :
    (u * v).divisors.card = c := by
  rw [Nat.Coprime.card_divisors_mul hcop, hu, hv, hc]

private theorem hp_2 : Nat.Prime 2 := by norm_num
private theorem hp_3 : Nat.Prime 3 := by norm_num
private theorem hp_5 : Nat.Prime 5 := by norm_num
private theorem hp_7 : Nat.Prime 7 := by norm_num
private theorem hp_11 : Nat.Prime 11 := by norm_num
private theorem hp_13 : Nat.Prime 13 := by norm_num
private theorem hp_17 : Nat.Prime 17 := by norm_num
private theorem hp_19 : Nat.Prime 19 := by norm_num
private theorem hp_23 : Nat.Prime 23 := by norm_num
private theorem hp_29 : Nat.Prime 29 := by norm_num
private theorem hp_31 : Nat.Prime 31 := by norm_num

private theorem dc_1 : (1 : ℕ).divisors.card = 1 := rfl
private theorem dc_2 : (2 : ℕ).divisors.card = 2 := (dc_pr hp_2)
private theorem dc_3 : (3 : ℕ).divisors.card = 2 := (dc_pr hp_3)
private theorem dc_4 : (4 : ℕ).divisors.card = 3 := (dc_pp hp_2 (e := 2) rfl)
private theorem dc_5 : (5 : ℕ).divisors.card = 2 := (dc_pr hp_5)
private theorem dc_6 : (6 : ℕ).divisors.card = 4 :=
  (dc_mul (u := 2) (v := 3) rfl (dc_pr hp_2) (dc_pr hp_3) rfl)
private theorem dc_7 : (7 : ℕ).divisors.card = 2 := (dc_pr hp_7)
private theorem dc_8 : (8 : ℕ).divisors.card = 4 := (dc_pp hp_2 (e := 3) rfl)
private theorem dc_9 : (9 : ℕ).divisors.card = 3 := (dc_pp hp_3 (e := 2) rfl)
private theorem dc_10 : (10 : ℕ).divisors.card = 4 :=
  (dc_mul (u := 2) (v := 5) rfl (dc_pr hp_2) (dc_pr hp_5) rfl)
private theorem dc_12 : (12 : ℕ).divisors.card = 6 :=
  (dc_mul (u := 4) (v := 3) rfl (dc_pp hp_2 (e := 2) rfl) (dc_pr hp_3) rfl)
private theorem dc_14 : (14 : ℕ).divisors.card = 4 :=
  (dc_mul (u := 2) (v := 7) rfl (dc_pr hp_2) (dc_pr hp_7) rfl)
private theorem dc_15 : (15 : ℕ).divisors.card = 4 :=
  (dc_mul (u := 3) (v := 5) rfl (dc_pr hp_3) (dc_pr hp_5) rfl)
private theorem dc_16 : (16 : ℕ).divisors.card = 5 := (dc_pp hp_2 (e := 4) rfl)
private theorem dc_18 : (18 : ℕ).divisors.card = 6 :=
  (dc_mul (u := 2) (v := 9) rfl (dc_pr hp_2) (dc_pp hp_3 (e := 2) rfl) rfl)
private theorem dc_20 : (20 : ℕ).divisors.card = 6 :=
  (dc_mul (u := 4) (v := 5) rfl (dc_pp hp_2 (e := 2) rfl) (dc_pr hp_5) rfl)
private theorem dc_24 : (24 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 8) (v := 3) rfl (dc_pp hp_2 (e := 3) rfl) (dc_pr hp_3) rfl)
private theorem dc_27 : (27 : ℕ).divisors.card = 4 := (dc_pp hp_3 (e := 3) rfl)
private theorem dc_28 : (28 : ℕ).divisors.card = 6 :=
  (dc_mul (u := 4) (v := 7) rfl (dc_pp hp_2 (e := 2) rfl) (dc_pr hp_7) rfl)
private theorem dc_30 : (30 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 2) (v := 15) rfl (dc_pr hp_2)
    (dc_mul (u := 3) (v := 5) rfl (dc_pr hp_3) (dc_pr hp_5) rfl) rfl)
private theorem dc_32 : (32 : ℕ).divisors.card = 6 := (dc_pp hp_2 (e := 5) rfl)
private theorem dc_36 : (36 : ℕ).divisors.card = 9 :=
  (dc_mul (u := 4) (v := 9) rfl (dc_pp hp_2 (e := 2) rfl) (dc_pp hp_3 (e := 2) rfl) rfl)
private theorem dc_40 : (40 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 8) (v := 5) rfl (dc_pp hp_2 (e := 3) rfl) (dc_pr hp_5) rfl)
private theorem dc_42 : (42 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 2) (v := 21) rfl (dc_pr hp_2)
    (dc_mul (u := 3) (v := 7) rfl (dc_pr hp_3) (dc_pr hp_7) rfl) rfl)
private theorem dc_44 : (44 : ℕ).divisors.card = 6 :=
  (dc_mul (u := 4) (v := 11) rfl (dc_pp hp_2 (e := 2) rfl) (dc_pr hp_11) rfl)
private theorem dc_45 : (45 : ℕ).divisors.card = 6 :=
  (dc_mul (u := 9) (v := 5) rfl (dc_pp hp_3 (e := 2) rfl) (dc_pr hp_5) rfl)
private theorem dc_48 : (48 : ℕ).divisors.card = 10 :=
  (dc_mul (u := 16) (v := 3) rfl (dc_pp hp_2 (e := 4) rfl) (dc_pr hp_3) rfl)
private theorem dc_50 : (50 : ℕ).divisors.card = 6 :=
  (dc_mul (u := 2) (v := 25) rfl (dc_pr hp_2) (dc_pp hp_5 (e := 2) rfl) rfl)
private theorem dc_52 : (52 : ℕ).divisors.card = 6 :=
  (dc_mul (u := 4) (v := 13) rfl (dc_pp hp_2 (e := 2) rfl) (dc_pr hp_13) rfl)
private theorem dc_54 : (54 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 2) (v := 27) rfl (dc_pr hp_2) (dc_pp hp_3 (e := 3) rfl) rfl)
private theorem dc_56 : (56 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 8) (v := 7) rfl (dc_pp hp_2 (e := 3) rfl) (dc_pr hp_7) rfl)
private theorem dc_60 : (60 : ℕ).divisors.card = 12 :=
  (dc_mul (u := 4) (v := 15) rfl (dc_pp hp_2 (e := 2) rfl)
    (dc_mul (u := 3) (v := 5) rfl (dc_pr hp_3) (dc_pr hp_5) rfl) rfl)
private theorem dc_64 : (64 : ℕ).divisors.card = 7 := (dc_pp hp_2 (e := 6) rfl)
private theorem dc_66 : (66 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 2) (v := 33) rfl (dc_pr hp_2)
    (dc_mul (u := 3) (v := 11) rfl (dc_pr hp_3) (dc_pr hp_11) rfl) rfl)
private theorem dc_70 : (70 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 2) (v := 35) rfl (dc_pr hp_2)
    (dc_mul (u := 5) (v := 7) rfl (dc_pr hp_5) (dc_pr hp_7) rfl) rfl)
private theorem dc_72 : (72 : ℕ).divisors.card = 12 :=
  (dc_mul (u := 8) (v := 9) rfl (dc_pp hp_2 (e := 3) rfl) (dc_pp hp_3 (e := 2) rfl) rfl)
private theorem dc_78 : (78 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 2) (v := 39) rfl (dc_pr hp_2)
    (dc_mul (u := 3) (v := 13) rfl (dc_pr hp_3) (dc_pr hp_13) rfl) rfl)
private theorem dc_80 : (80 : ℕ).divisors.card = 10 :=
  (dc_mul (u := 16) (v := 5) rfl (dc_pp hp_2 (e := 4) rfl) (dc_pr hp_5) rfl)
private theorem dc_84 : (84 : ℕ).divisors.card = 12 :=
  (dc_mul (u := 4) (v := 21) rfl (dc_pp hp_2 (e := 2) rfl)
    (dc_mul (u := 3) (v := 7) rfl (dc_pr hp_3) (dc_pr hp_7) rfl) rfl)
private theorem dc_88 : (88 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 8) (v := 11) rfl (dc_pp hp_2 (e := 3) rfl) (dc_pr hp_11) rfl)
private theorem dc_90 : (90 : ℕ).divisors.card = 12 :=
  (dc_mul (u := 2) (v := 45) rfl (dc_pr hp_2)
    (dc_mul (u := 9) (v := 5) rfl (dc_pp hp_3 (e := 2) rfl) (dc_pr hp_5) rfl) rfl)
private theorem dc_96 : (96 : ℕ).divisors.card = 12 :=
  (dc_mul (u := 32) (v := 3) rfl (dc_pp hp_2 (e := 5) rfl) (dc_pr hp_3) rfl)
private theorem dc_100 : (100 : ℕ).divisors.card = 9 :=
  (dc_mul (u := 4) (v := 25) rfl (dc_pp hp_2 (e := 2) rfl) (dc_pp hp_5 (e := 2) rfl) rfl)
private theorem dc_102 : (102 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 2) (v := 51) rfl (dc_pr hp_2)
    (dc_mul (u := 3) (v := 17) rfl (dc_pr hp_3) (dc_pr hp_17) rfl) rfl)
private theorem dc_104 : (104 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 8) (v := 13) rfl (dc_pp hp_2 (e := 3) rfl) (dc_pr hp_13) rfl)
private theorem dc_108 : (108 : ℕ).divisors.card = 12 :=
  (dc_mul (u := 4) (v := 27) rfl (dc_pp hp_2 (e := 2) rfl) (dc_pp hp_3 (e := 3) rfl) rfl)
private theorem dc_110 : (110 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 2) (v := 55) rfl (dc_pr hp_2)
    (dc_mul (u := 5) (v := 11) rfl (dc_pr hp_5) (dc_pr hp_11) rfl) rfl)
private theorem dc_112 : (112 : ℕ).divisors.card = 10 :=
  (dc_mul (u := 16) (v := 7) rfl (dc_pp hp_2 (e := 4) rfl) (dc_pr hp_7) rfl)
private theorem dc_114 : (114 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 2) (v := 57) rfl (dc_pr hp_2)
    (dc_mul (u := 3) (v := 19) rfl (dc_pr hp_3) (dc_pr hp_19) rfl) rfl)
private theorem dc_120 : (120 : ℕ).divisors.card = 16 :=
  (dc_mul (u := 8) (v := 15) rfl (dc_pp hp_2 (e := 3) rfl)
    (dc_mul (u := 3) (v := 5) rfl (dc_pr hp_3) (dc_pr hp_5) rfl) rfl)
private theorem dc_128 : (128 : ℕ).divisors.card = 8 := (dc_pp hp_2 (e := 7) rfl)
private theorem dc_132 : (132 : ℕ).divisors.card = 12 :=
  (dc_mul (u := 4) (v := 33) rfl (dc_pp hp_2 (e := 2) rfl)
    (dc_mul (u := 3) (v := 11) rfl (dc_pr hp_3) (dc_pr hp_11) rfl) rfl)
private theorem dc_136 : (136 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 8) (v := 17) rfl (dc_pp hp_2 (e := 3) rfl) (dc_pr hp_17) rfl)
private theorem dc_144 : (144 : ℕ).divisors.card = 15 :=
  (dc_mul (u := 16) (v := 9) rfl (dc_pp hp_2 (e := 4) rfl) (dc_pp hp_3 (e := 2) rfl) rfl)
private theorem dc_152 : (152 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 8) (v := 19) rfl (dc_pp hp_2 (e := 3) rfl) (dc_pr hp_19) rfl)
private theorem dc_156 : (156 : ℕ).divisors.card = 12 :=
  (dc_mul (u := 4) (v := 39) rfl (dc_pp hp_2 (e := 2) rfl)
    (dc_mul (u := 3) (v := 13) rfl (dc_pr hp_3) (dc_pr hp_13) rfl) rfl)
private theorem dc_160 : (160 : ℕ).divisors.card = 12 :=
  (dc_mul (u := 32) (v := 5) rfl (dc_pp hp_2 (e := 5) rfl) (dc_pr hp_5) rfl)
private theorem dc_168 : (168 : ℕ).divisors.card = 16 :=
  (dc_mul (u := 8) (v := 21) rfl (dc_pp hp_2 (e := 3) rfl)
    (dc_mul (u := 3) (v := 7) rfl (dc_pr hp_3) (dc_pr hp_7) rfl) rfl)
private theorem dc_176 : (176 : ℕ).divisors.card = 10 :=
  (dc_mul (u := 16) (v := 11) rfl (dc_pp hp_2 (e := 4) rfl) (dc_pr hp_11) rfl)
private theorem dc_180 : (180 : ℕ).divisors.card = 18 :=
  (dc_mul (u := 4) (v := 45) rfl (dc_pp hp_2 (e := 2) rfl)
    (dc_mul (u := 9) (v := 5) rfl (dc_pp hp_3 (e := 2) rfl) (dc_pr hp_5) rfl) rfl)
private theorem dc_184 : (184 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 8) (v := 23) rfl (dc_pp hp_2 (e := 3) rfl) (dc_pr hp_23) rfl)
private theorem dc_192 : (192 : ℕ).divisors.card = 14 :=
  (dc_mul (u := 64) (v := 3) rfl (dc_pp hp_2 (e := 6) rfl) (dc_pr hp_3) rfl)
private theorem dc_200 : (200 : ℕ).divisors.card = 12 :=
  (dc_mul (u := 8) (v := 25) rfl (dc_pp hp_2 (e := 3) rfl) (dc_pp hp_5 (e := 2) rfl) rfl)
private theorem dc_204 : (204 : ℕ).divisors.card = 12 :=
  (dc_mul (u := 4) (v := 51) rfl (dc_pp hp_2 (e := 2) rfl)
    (dc_mul (u := 3) (v := 17) rfl (dc_pr hp_3) (dc_pr hp_17) rfl) rfl)
private theorem dc_208 : (208 : ℕ).divisors.card = 10 :=
  (dc_mul (u := 16) (v := 13) rfl (dc_pp hp_2 (e := 4) rfl) (dc_pr hp_13) rfl)
private theorem dc_216 : (216 : ℕ).divisors.card = 16 :=
  (dc_mul (u := 8) (v := 27) rfl (dc_pp hp_2 (e := 3) rfl) (dc_pp hp_3 (e := 3) rfl) rfl)
private theorem dc_224 : (224 : ℕ).divisors.card = 12 :=
  (dc_mul (u := 32) (v := 7) rfl (dc_pp hp_2 (e := 5) rfl) (dc_pr hp_7) rfl)
private theorem dc_228 : (228 : ℕ).divisors.card = 12 :=
  (dc_mul (u := 4) (v := 57) rfl (dc_pp hp_2 (e := 2) rfl)
    (dc_mul (u := 3) (v := 19) rfl (dc_pr hp_3) (dc_pr hp_19) rfl) rfl)
private theorem dc_232 : (232 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 8) (v := 29) rfl (dc_pp hp_2 (e := 3) rfl) (dc_pr hp_29) rfl)
private theorem dc_240 : (240 : ℕ).divisors.card = 20 :=
  (dc_mul (u := 16) (v := 15) rfl (dc_pp hp_2 (e := 4) rfl)
    (dc_mul (u := 3) (v := 5) rfl (dc_pr hp_3) (dc_pr hp_5) rfl) rfl)
private theorem dc_248 : (248 : ℕ).divisors.card = 8 :=
  (dc_mul (u := 8) (v := 31) rfl (dc_pp hp_2 (e := 3) rfl) (dc_pr hp_31) rfl)
private theorem dc_252 : (252 : ℕ).divisors.card = 18 :=
  (dc_mul (u := 4) (v := 63) rfl (dc_pp hp_2 (e := 2) rfl)
    (dc_mul (u := 9) (v := 7) rfl (dc_pp hp_3 (e := 2) rfl) (dc_pr hp_7) rfl) rfl)
private theorem dc_256 : (256 : ℕ).divisors.card = 9 := (dc_pp hp_2 (e := 8) rfl)
private theorem dc_264 : (264 : ℕ).divisors.card = 16 :=
  (dc_mul (u := 8) (v := 33) rfl (dc_pp hp_2 (e := 3) rfl)
    (dc_mul (u := 3) (v := 11) rfl (dc_pr hp_3) (dc_pr hp_11) rfl) rfl)
private theorem dc_276 : (276 : ℕ).divisors.card = 12 :=
  (dc_mul (u := 4) (v := 69) rfl (dc_pp hp_2 (e := 2) rfl)
    (dc_mul (u := 3) (v := 23) rfl (dc_pr hp_3) (dc_pr hp_23) rfl) rfl)
private theorem dc_288 : (288 : ℕ).divisors.card = 18 :=
  (dc_mul (u := 32) (v := 9) rfl (dc_pp hp_2 (e := 5) rfl) (dc_pp hp_3 (e := 2) rfl) rfl)

private def prefList : List ℕ :=
  [1, 1, 2, 2, 4, 3, 6, 4, 6, 8, 12, 6, 16, 5, 8, 20, 12, 18, 24, 8, 24, 16, 10, 28, 30, 24, 32,
  36, 9, 9, 12, 42, 40, 48, 10, 32, 48, 20, 54, 56, 64, 7, 10, 36, 18, 60, 12, 66, 72, 24, 80,
  30, 88, 96, 36, 27, 40, 104, 112, 40, 120, 16, 15, 44, 72, 48, 50, 78, 128, 136, 144, 15, 48,
  60, 60, 72, 84, 96, 108, 120, 32, 84, 132, 144, 30, 152, 160, 156, 168, 48, 70, 168, 64, 14,
  52, 90, 180, 18, 96, 192, 14, 56, 176, 80, 90, 204, 216, 80, 100, 36, 45, 102, 184, 192, 28,
  108, 228, 240, 20, 114, 200, 252, 36, 54, 208, 110, 216, 96, 264, 112, 120, 128, 224, 276,
  288, 54, 232, 240, 40, 248, 256]

private theorem prefix_state_71 :
    (∀ i : ℕ, 1 ≤ i → i ≤ 71 → a i = prefList.getD (i - 1) 0) ∧
      StateOk 70 144
        [0, 2, 5, 4, 11, 3, 13, 1, 18, 3, 5, 0, 4, 0, 0, 1, 1] := by
  have h1 : a 1 = 1 := rfl
  have s0 := stateOk_zero
  obtain ⟨h2, s1⟩ := stateOk_step s0 dc_1 rfl dc_1 rfl
  obtain ⟨h3, s2⟩ := stateOk_step s1 dc_1 rfl dc_2 rfl
  obtain ⟨h4, s3⟩ := stateOk_step s2 dc_2 rfl dc_2 rfl
  obtain ⟨h5, s4⟩ := stateOk_step s3 dc_2 rfl dc_4 rfl
  obtain ⟨h6, s5⟩ := stateOk_step s4 dc_4 rfl dc_3 rfl
  obtain ⟨h7, s6⟩ := stateOk_step s5 dc_3 rfl dc_6 rfl
  obtain ⟨h8, s7⟩ := stateOk_step s6 dc_6 rfl dc_4 rfl
  obtain ⟨h9, s8⟩ := stateOk_step s7 dc_4 rfl dc_6 rfl
  obtain ⟨h10, s9⟩ := stateOk_step s8 dc_6 rfl dc_8 rfl
  obtain ⟨h11, s10⟩ := stateOk_step s9 dc_8 rfl dc_12 rfl
  obtain ⟨h12, s11⟩ := stateOk_step s10 dc_12 rfl dc_6 rfl
  obtain ⟨h13, s12⟩ := stateOk_step s11 dc_6 rfl dc_16 rfl
  obtain ⟨h14, s13⟩ := stateOk_step s12 dc_16 rfl dc_5 rfl
  obtain ⟨h15, s14⟩ := stateOk_step s13 dc_5 rfl dc_8 rfl
  obtain ⟨h16, s15⟩ := stateOk_step s14 dc_8 rfl dc_20 rfl
  obtain ⟨h17, s16⟩ := stateOk_step s15 dc_20 rfl dc_12 rfl
  obtain ⟨h18, s17⟩ := stateOk_step s16 dc_12 rfl dc_18 rfl
  obtain ⟨h19, s18⟩ := stateOk_step s17 dc_18 rfl dc_24 rfl
  obtain ⟨h20, s19⟩ := stateOk_step s18 dc_24 rfl dc_8 rfl
  obtain ⟨h21, s20⟩ := stateOk_step s19 dc_8 rfl dc_24 rfl
  obtain ⟨h22, s21⟩ := stateOk_step s20 dc_24 rfl dc_16 rfl
  obtain ⟨h23, s22⟩ := stateOk_step s21 dc_16 rfl dc_10 rfl
  obtain ⟨h24, s23⟩ := stateOk_step s22 dc_10 rfl dc_28 rfl
  obtain ⟨h25, s24⟩ := stateOk_step s23 dc_28 rfl dc_30 rfl
  obtain ⟨h26, s25⟩ := stateOk_step s24 dc_30 rfl dc_24 rfl
  obtain ⟨h27, s26⟩ := stateOk_step s25 dc_24 rfl dc_32 rfl
  obtain ⟨h28, s27⟩ := stateOk_step s26 dc_32 rfl dc_36 rfl
  obtain ⟨h29, s28⟩ := stateOk_step s27 dc_36 rfl dc_9 rfl
  obtain ⟨h30, s29⟩ := stateOk_step s28 dc_9 rfl dc_9 rfl
  obtain ⟨h31, s30⟩ := stateOk_step s29 dc_9 rfl dc_12 rfl
  obtain ⟨h32, s31⟩ := stateOk_step s30 dc_12 rfl dc_42 rfl
  obtain ⟨h33, s32⟩ := stateOk_step s31 dc_42 rfl dc_40 rfl
  obtain ⟨h34, s33⟩ := stateOk_step s32 dc_40 rfl dc_48 rfl
  obtain ⟨h35, s34⟩ := stateOk_step s33 dc_48 rfl dc_10 rfl
  obtain ⟨h36, s35⟩ := stateOk_step s34 dc_10 rfl dc_32 rfl
  obtain ⟨h37, s36⟩ := stateOk_step s35 dc_32 rfl dc_48 rfl
  obtain ⟨h38, s37⟩ := stateOk_step s36 dc_48 rfl dc_20 rfl
  obtain ⟨h39, s38⟩ := stateOk_step s37 dc_20 rfl dc_54 rfl
  obtain ⟨h40, s39⟩ := stateOk_step s38 dc_54 rfl dc_56 rfl
  obtain ⟨h41, s40⟩ := stateOk_step s39 dc_56 rfl dc_64 rfl
  obtain ⟨h42, s41⟩ := stateOk_step s40 dc_64 rfl dc_7 rfl
  obtain ⟨h43, s42⟩ := stateOk_step s41 dc_7 rfl dc_10 rfl
  obtain ⟨h44, s43⟩ := stateOk_step s42 dc_10 rfl dc_36 rfl
  obtain ⟨h45, s44⟩ := stateOk_step s43 dc_36 rfl dc_18 rfl
  obtain ⟨h46, s45⟩ := stateOk_step s44 dc_18 rfl dc_60 rfl
  obtain ⟨h47, s46⟩ := stateOk_step s45 dc_60 rfl dc_12 rfl
  obtain ⟨h48, s47⟩ := stateOk_step s46 dc_12 rfl dc_66 rfl
  obtain ⟨h49, s48⟩ := stateOk_step s47 dc_66 rfl dc_72 rfl
  obtain ⟨h50, s49⟩ := stateOk_step s48 dc_72 rfl dc_24 rfl
  obtain ⟨h51, s50⟩ := stateOk_step s49 dc_24 rfl dc_80 rfl
  obtain ⟨h52, s51⟩ := stateOk_step s50 dc_80 rfl dc_30 rfl
  obtain ⟨h53, s52⟩ := stateOk_step s51 dc_30 rfl dc_88 rfl
  obtain ⟨h54, s53⟩ := stateOk_step s52 dc_88 rfl dc_96 rfl
  obtain ⟨h55, s54⟩ := stateOk_step s53 dc_96 rfl dc_36 rfl
  obtain ⟨h56, s55⟩ := stateOk_step s54 dc_36 rfl dc_27 rfl
  obtain ⟨h57, s56⟩ := stateOk_step s55 dc_27 rfl dc_40 rfl
  obtain ⟨h58, s57⟩ := stateOk_step s56 dc_40 rfl dc_104 rfl
  obtain ⟨h59, s58⟩ := stateOk_step s57 dc_104 rfl dc_112 rfl
  obtain ⟨h60, s59⟩ := stateOk_step s58 dc_112 rfl dc_40 rfl
  obtain ⟨h61, s60⟩ := stateOk_step s59 dc_40 rfl dc_120 rfl
  obtain ⟨h62, s61⟩ := stateOk_step s60 dc_120 rfl dc_16 rfl
  obtain ⟨h63, s62⟩ := stateOk_step s61 dc_16 rfl dc_15 rfl
  obtain ⟨h64, s63⟩ := stateOk_step s62 dc_15 rfl dc_44 rfl
  obtain ⟨h65, s64⟩ := stateOk_step s63 dc_44 rfl dc_72 rfl
  obtain ⟨h66, s65⟩ := stateOk_step s64 dc_72 rfl dc_48 rfl
  obtain ⟨h67, s66⟩ := stateOk_step s65 dc_48 rfl dc_50 rfl
  obtain ⟨h68, s67⟩ := stateOk_step s66 dc_50 rfl dc_78 rfl
  obtain ⟨h69, s68⟩ := stateOk_step s67 dc_78 rfl dc_128 rfl
  obtain ⟨h70, s69⟩ := stateOk_step s68 dc_128 rfl dc_136 rfl
  obtain ⟨h71, s70⟩ := stateOk_step s69 dc_136 rfl dc_144 rfl
  refine ⟨fun i hi1 hi2 => ?_, s70⟩
  match i with
  | 0 => omega
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact h8
  | 9 => exact h9
  | 10 => exact h10
  | 11 => exact h11
  | 12 => exact h12
  | 13 => exact h13
  | 14 => exact h14
  | 15 => exact h15
  | 16 => exact h16
  | 17 => exact h17
  | 18 => exact h18
  | 19 => exact h19
  | 20 => exact h20
  | 21 => exact h21
  | 22 => exact h22
  | 23 => exact h23
  | 24 => exact h24
  | 25 => exact h25
  | 26 => exact h26
  | 27 => exact h27
  | 28 => exact h28
  | 29 => exact h29
  | 30 => exact h30
  | 31 => exact h31
  | 32 => exact h32
  | 33 => exact h33
  | 34 => exact h34
  | 35 => exact h35
  | 36 => exact h36
  | 37 => exact h37
  | 38 => exact h38
  | 39 => exact h39
  | 40 => exact h40
  | 41 => exact h41
  | 42 => exact h42
  | 43 => exact h43
  | 44 => exact h44
  | 45 => exact h45
  | 46 => exact h46
  | 47 => exact h47
  | 48 => exact h48
  | 49 => exact h49
  | 50 => exact h50
  | 51 => exact h51
  | 52 => exact h52
  | 53 => exact h53
  | 54 => exact h54
  | 55 => exact h55
  | 56 => exact h56
  | 57 => exact h57
  | 58 => exact h58
  | 59 => exact h59
  | 60 => exact h60
  | 61 => exact h61
  | 62 => exact h62
  | 63 => exact h63
  | 64 => exact h64
  | 65 => exact h65
  | 66 => exact h66
  | 67 => exact h67
  | 68 => exact h68
  | 69 => exact h69
  | 70 => exact h70
  | 71 => exact h71
  | k + 72 => omega

private theorem a_eq_prefList {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 141) :
    a i = prefList.getD (i - 1) 0 := by
  obtain ⟨hlow, s70⟩ := prefix_state_71
  by_cases hle : i ≤ 71
  · exact hlow i hi1 hle
  obtain ⟨h72, s71⟩ := stateOk_step s70 dc_144 rfl dc_15 rfl
  obtain ⟨h73, s72⟩ := stateOk_step s71 dc_15 rfl dc_48 rfl
  obtain ⟨h74, s73⟩ := stateOk_step s72 dc_48 rfl dc_60 rfl
  obtain ⟨h75, s74⟩ := stateOk_step s73 dc_60 rfl dc_60 rfl
  obtain ⟨h76, s75⟩ := stateOk_step s74 dc_60 rfl dc_72 rfl
  obtain ⟨h77, s76⟩ := stateOk_step s75 dc_72 rfl dc_84 rfl
  obtain ⟨h78, s77⟩ := stateOk_step s76 dc_84 rfl dc_96 rfl
  obtain ⟨h79, s78⟩ := stateOk_step s77 dc_96 rfl dc_108 rfl
  obtain ⟨h80, s79⟩ := stateOk_step s78 dc_108 rfl dc_120 rfl
  obtain ⟨h81, s80⟩ := stateOk_step s79 dc_120 rfl dc_32 rfl
  obtain ⟨h82, s81⟩ := stateOk_step s80 dc_32 rfl dc_84 rfl
  obtain ⟨h83, s82⟩ := stateOk_step s81 dc_84 rfl dc_132 rfl
  obtain ⟨h84, s83⟩ := stateOk_step s82 dc_132 rfl dc_144 rfl
  obtain ⟨h85, s84⟩ := stateOk_step s83 dc_144 rfl dc_30 rfl
  obtain ⟨h86, s85⟩ := stateOk_step s84 dc_30 rfl dc_152 rfl
  obtain ⟨h87, s86⟩ := stateOk_step s85 dc_152 rfl dc_160 rfl
  obtain ⟨h88, s87⟩ := stateOk_step s86 dc_160 rfl dc_156 rfl
  obtain ⟨h89, s88⟩ := stateOk_step s87 dc_156 rfl dc_168 rfl
  obtain ⟨h90, s89⟩ := stateOk_step s88 dc_168 rfl dc_48 rfl
  obtain ⟨h91, s90⟩ := stateOk_step s89 dc_48 rfl dc_70 rfl
  obtain ⟨h92, s91⟩ := stateOk_step s90 dc_70 rfl dc_168 rfl
  obtain ⟨h93, s92⟩ := stateOk_step s91 dc_168 rfl dc_64 rfl
  obtain ⟨h94, s93⟩ := stateOk_step s92 dc_64 rfl dc_14 rfl
  obtain ⟨h95, s94⟩ := stateOk_step s93 dc_14 rfl dc_52 rfl
  obtain ⟨h96, s95⟩ := stateOk_step s94 dc_52 rfl dc_90 rfl
  obtain ⟨h97, s96⟩ := stateOk_step s95 dc_90 rfl dc_180 rfl
  obtain ⟨h98, s97⟩ := stateOk_step s96 dc_180 rfl dc_18 rfl
  obtain ⟨h99, s98⟩ := stateOk_step s97 dc_18 rfl dc_96 rfl
  obtain ⟨h100, s99⟩ := stateOk_step s98 dc_96 rfl dc_192 rfl
  obtain ⟨h101, s100⟩ := stateOk_step s99 dc_192 rfl dc_14 rfl
  obtain ⟨h102, s101⟩ := stateOk_step s100 dc_14 rfl dc_56 rfl
  obtain ⟨h103, s102⟩ := stateOk_step s101 dc_56 rfl dc_176 rfl
  obtain ⟨h104, s103⟩ := stateOk_step s102 dc_176 rfl dc_80 rfl
  obtain ⟨h105, s104⟩ := stateOk_step s103 dc_80 rfl dc_90 rfl
  obtain ⟨h106, s105⟩ := stateOk_step s104 dc_90 rfl dc_204 rfl
  obtain ⟨h107, s106⟩ := stateOk_step s105 dc_204 rfl dc_216 rfl
  obtain ⟨h108, s107⟩ := stateOk_step s106 dc_216 rfl dc_80 rfl
  obtain ⟨h109, s108⟩ := stateOk_step s107 dc_80 rfl dc_100 rfl
  obtain ⟨h110, s109⟩ := stateOk_step s108 dc_100 rfl dc_36 rfl
  obtain ⟨h111, s110⟩ := stateOk_step s109 dc_36 rfl dc_45 rfl
  obtain ⟨h112, s111⟩ := stateOk_step s110 dc_45 rfl dc_102 rfl
  obtain ⟨h113, s112⟩ := stateOk_step s111 dc_102 rfl dc_184 rfl
  obtain ⟨h114, s113⟩ := stateOk_step s112 dc_184 rfl dc_192 rfl
  obtain ⟨h115, s114⟩ := stateOk_step s113 dc_192 rfl dc_28 rfl
  obtain ⟨h116, s115⟩ := stateOk_step s114 dc_28 rfl dc_108 rfl
  obtain ⟨h117, s116⟩ := stateOk_step s115 dc_108 rfl dc_228 rfl
  obtain ⟨h118, s117⟩ := stateOk_step s116 dc_228 rfl dc_240 rfl
  obtain ⟨h119, s118⟩ := stateOk_step s117 dc_240 rfl dc_20 rfl
  obtain ⟨h120, s119⟩ := stateOk_step s118 dc_20 rfl dc_114 rfl
  obtain ⟨h121, s120⟩ := stateOk_step s119 dc_114 rfl dc_200 rfl
  obtain ⟨h122, s121⟩ := stateOk_step s120 dc_200 rfl dc_252 rfl
  obtain ⟨h123, s122⟩ := stateOk_step s121 dc_252 rfl dc_36 rfl
  obtain ⟨h124, s123⟩ := stateOk_step s122 dc_36 rfl dc_54 rfl
  obtain ⟨h125, s124⟩ := stateOk_step s123 dc_54 rfl dc_208 rfl
  obtain ⟨h126, s125⟩ := stateOk_step s124 dc_208 rfl dc_110 rfl
  obtain ⟨h127, s126⟩ := stateOk_step s125 dc_110 rfl dc_216 rfl
  obtain ⟨h128, s127⟩ := stateOk_step s126 dc_216 rfl dc_96 rfl
  obtain ⟨h129, s128⟩ := stateOk_step s127 dc_96 rfl dc_264 rfl
  obtain ⟨h130, s129⟩ := stateOk_step s128 dc_264 rfl dc_112 rfl
  obtain ⟨h131, s130⟩ := stateOk_step s129 dc_112 rfl dc_120 rfl
  obtain ⟨h132, s131⟩ := stateOk_step s130 dc_120 rfl dc_128 rfl
  obtain ⟨h133, s132⟩ := stateOk_step s131 dc_128 rfl dc_224 rfl
  obtain ⟨h134, s133⟩ := stateOk_step s132 dc_224 rfl dc_276 rfl
  obtain ⟨h135, s134⟩ := stateOk_step s133 dc_276 rfl dc_288 rfl
  obtain ⟨h136, s135⟩ := stateOk_step s134 dc_288 rfl dc_54 rfl
  obtain ⟨h137, s136⟩ := stateOk_step s135 dc_54 rfl dc_232 rfl
  obtain ⟨h138, s137⟩ := stateOk_step s136 dc_232 rfl dc_240 rfl
  obtain ⟨h139, s138⟩ := stateOk_step s137 dc_240 rfl dc_40 rfl
  obtain ⟨h140, s139⟩ := stateOk_step s138 dc_40 rfl dc_248 rfl
  obtain ⟨h141, s140⟩ := stateOk_step s139 dc_248 rfl dc_256 rfl
  clear s140
  match i with
  | 0 => omega
  | 72 => exact h72
  | 73 => exact h73
  | 74 => exact h74
  | 75 => exact h75
  | 76 => exact h76
  | 77 => exact h77
  | 78 => exact h78
  | 79 => exact h79
  | 80 => exact h80
  | 81 => exact h81
  | 82 => exact h82
  | 83 => exact h83
  | 84 => exact h84
  | 85 => exact h85
  | 86 => exact h86
  | 87 => exact h87
  | 88 => exact h88
  | 89 => exact h89
  | 90 => exact h90
  | 91 => exact h91
  | 92 => exact h92
  | 93 => exact h93
  | 94 => exact h94
  | 95 => exact h95
  | 96 => exact h96
  | 97 => exact h97
  | 98 => exact h98
  | 99 => exact h99
  | 100 => exact h100
  | 101 => exact h101
  | 102 => exact h102
  | 103 => exact h103
  | 104 => exact h104
  | 105 => exact h105
  | 106 => exact h106
  | 107 => exact h107
  | 108 => exact h108
  | 109 => exact h109
  | 110 => exact h110
  | 111 => exact h111
  | 112 => exact h112
  | 113 => exact h113
  | 114 => exact h114
  | 115 => exact h115
  | 116 => exact h116
  | 117 => exact h117
  | 118 => exact h118
  | 119 => exact h119
  | 120 => exact h120
  | 121 => exact h121
  | 122 => exact h122
  | 123 => exact h123
  | 124 => exact h124
  | 125 => exact h125
  | 126 => exact h126
  | 127 => exact h127
  | 128 => exact h128
  | 129 => exact h129
  | 130 => exact h130
  | 131 => exact h131
  | 132 => exact h132
  | 133 => exact h133
  | 134 => exact h134
  | 135 => exact h135
  | 136 => exact h136
  | 137 => exact h137
  | 138 => exact h138
  | 139 => exact h139
  | 140 => exact h140
  | 141 => exact h141
  | k + 142 => omega

private theorem a_prefix_small :
    a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 2 ∧ a 4 = 2 ∧ a 5 = 4 ∧ a 6 = 3 ∧
      a 10 = 8 ∧ a 13 = 16 ∧ a 14 = 5 ∧ a 27 = 32 ∧ a 41 = 64 ∧
      a 42 = 7 ∧ a 69 = 128 ∧ a 141 = 256 :=
  ⟨rfl, a_eq_prefList (by omega) (by omega), a_eq_prefList (by omega) (by omega),
    a_eq_prefList (by omega) (by omega), a_eq_prefList (by omega) (by omega),
    a_eq_prefList (by omega) (by omega), a_eq_prefList (by omega) (by omega),
    a_eq_prefList (by omega) (by omega), a_eq_prefList (by omega) (by omega),
    a_eq_prefList (by omega) (by omega), a_eq_prefList (by omega) (by omega),
    a_eq_prefList (by omega) (by omega), a_eq_prefList (by omega) (by omega),
    a_eq_prefList (by omega) (by omega)⟩

private def ok42B : ℕ → List ℕ → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | m + 1, x :: xs =>
    let idx := 43 - (m + 1)
    let ok := Nat.ble idx 3 || Nat.beq idx 4 || Nat.beq idx 6 || Nat.beq idx 14 ||
      Nat.beq idx 42 || (Nat.beq (x % 2) 0 && Nat.ble 4 x) ||
      (Nat.beq (x % 3) 0 && Nat.ble 9 x)
    ok && ok42B m xs

private theorem ok42B_getD : ∀ {m : ℕ} {l : List ℕ} {j : ℕ},
    m ≤ 42 → ok42B m l = true → j < m →
      let idx := 43 - m + j
      let x := l.getD j 0
      idx ≤ 3 ∨ idx = 4 ∨ idx = 6 ∨ idx = 14 ∨ idx = 42 ∨
        (x % 2 = 0 ∧ 4 ≤ x) ∨ (x % 3 = 0 ∧ 9 ≤ x)
  | 0, _, _, _, _, hj => by omega
  | _ + 1, [], _, _, h, _ => by simp [ok42B] at h
  | m + 1, _ :: _, 0, _, h, _ => by
    have h1 := (Bool.and_eq_true_iff.mp h).1
    simp only [Nat.add_zero, List.getD_cons_zero, Bool.or_eq_true, Bool.and_eq_true,
      Nat.ble_eq, Nat.beq_eq] at h1 ⊢
    rcases h1 with (((((h0 | h0) | h0) | h0) | h0) | h0) | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl h0))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h0)))))
  | m + 1, _ :: xs, j + 1, hm, h, hj => by
    have ih := @ok42B_getD m xs j (by omega) (Bool.and_eq_true_iff.mp h).2
      (Nat.lt_of_succ_lt_succ hj)
    have heq : 43 - m + j = 43 - (m + 1) + (j + 1) := by omega
    simpa [heq] using ih

private theorem prime_in_4_to_42 {i : ℕ} (h4 : 4 ≤ i) (h42 : i ≤ 42) (hp : (a i).Prime) :
    i = 4 ∨ i = 6 ∨ i = 14 ∨ i = 42 := by
  have hres := @ok42B_getD 42 prefList (i - 1) le_rfl rfl (by omega)
  simp only [show 43 - 42 + (i - 1) = i by omega,
    ← a_eq_prefList (by omega : 1 ≤ i) (by omega : i ≤ 141)] at hres
  rcases hres with h0 | h0 | h0 | h0 | h0 | ⟨hm2, hge⟩ | ⟨hm3, hge⟩
  · omega
  · exact Or.inl h0
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr (Or.inl h0))
  · exact Or.inr (Or.inr (Or.inr h0))
  · have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hm2); omega
  · have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm3); omega

private def twoPowIdx : ℕ → ℕ
  | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 10 | 4 => 13
  | 5 => 27 | 6 => 41 | 7 => 69 | _ => 141

private def allLeB (b : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => Nat.ble x b && allLeB b xs

private theorem getD_le_of_allLeB {b : ℕ} : ∀ {l : List ℕ} {i : ℕ},
    allLeB b l = true → l.getD i 0 ≤ b
  | [], _, _ => Nat.zero_le b
  | _ :: _, 0, h => Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1
  | _ :: xs, i + 1, h => @getD_le_of_allLeB b xs i (Bool.and_eq_true_iff.mp h).2

private theorem a_le_288_of_le_141 {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ 141) : a i ≤ 288 := by
  rw [a_eq_prefList h1 h2]
  exact getD_le_of_allLeB (l := prefList) (i := i - 1) rfl

private def noneEqTakeB (v : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | m + 1, x :: xs => !(Nat.beq x v) && noneEqTakeB v m xs

private theorem getD_ne_of_noneEqTakeB {v : ℕ} : ∀ {m : ℕ} {l : List ℕ} {i : ℕ},
    noneEqTakeB v m l = true → i < m → l.getD i 0 ≠ v
  | 0, _, _, _, hi => by omega
  | _ + 1, [], _, h, _ => by simp [noneEqTakeB] at h
  | _ + 1, x :: _, 0, h, _ => by
    have h1 := (Bool.and_eq_true_iff.mp h).1
    intro heq; subst heq; simp at h1
  | m + 1, _ :: xs, i + 1, h, hi =>
    @getD_ne_of_noneEqTakeB v m xs i (Bool.and_eq_true_iff.mp h).2 (Nat.lt_of_succ_lt_succ hi)

private theorem prefix_twoPow_first {e : ℕ} (he : e ≤ 8) :
    1 ≤ twoPowIdx e ∧ a (twoPowIdx e) = 2 ^ e ∧
      ∀ i : ℕ, 1 ≤ i → i < twoPowIdx e → a i ≠ 2 ^ e := by
  have hchk : ∀ e' m : ℕ, twoPowIdx e' = m + 1 → m ≤ 140 →
      prefList.getD m 0 = 2 ^ e' → noneEqTakeB (2 ^ e') m prefList = true →
      1 ≤ twoPowIdx e' ∧ a (twoPowIdx e') = 2 ^ e' ∧
        ∀ i : ℕ, 1 ≤ i → i < twoPowIdx e' → a i ≠ 2 ^ e' := by
    intro e' m hidx hm hval hall
    refine ⟨by omega, ?_, fun i h1 hlt => ?_⟩
    · rw [hidx, a_eq_prefList (by omega) (by omega), Nat.add_sub_cancel, hval]
    · rw [a_eq_prefList h1 (by omega)]
      exact getD_ne_of_noneEqTakeB hall (by omega)
  match e with
  | 0 => exact hchk 0 0 rfl (by omega) rfl rfl
  | 1 => exact hchk 1 2 rfl (by omega) rfl rfl
  | 2 => exact hchk 2 4 rfl (by omega) rfl rfl
  | 3 => exact hchk 3 9 rfl (by omega) rfl rfl
  | 4 => exact hchk 4 12 rfl (by omega) rfl rfl
  | 5 => exact hchk 5 26 rfl (by omega) rfl rfl
  | 6 => exact hchk 6 40 rfl (by omega) rfl rfl
  | 7 => exact hchk 7 68 rfl (by omega) rfl rfl
  | 8 => exact hchk 8 140 rfl (by omega) rfl rfl
  | k + 9 => omega

/-! ## Sharp fourth-moment divisor inequality -/

private theorem prime_factor_fourth_bound {q e : ℕ} (hq : q.Prime) :
    (if q = 2 then 2 else if q = 3 then 27 else if q = 5 then 25 else
      if q = 7 then 7 else if q = 11 then 11 else if q = 13 then 13 else 1) * (e + 1) ^ 4 ≤
    (if q = 2 then 81 else if q = 3 then 256 else if q = 5 then 81 else
      if q = 7 then 16 else if q = 11 then 16 else if q = 13 then 16 else 1) * q ^ e := by
  have he1_le_two : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k => by
    induction k with
    | zero => norm_num
    | succ m ih =>
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]; omega
  by_cases h2 : q = 2
  · subst h2; simp only [↓reduceIte]
    match e with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => norm_num
    | m + 12 =>
      induction m with
      | zero => norm_num
      | succ k ih =>
        have hstep : (k + 14) ^ 4 ≤ 2 * (k + 13) ^ 4 := by
          have h0 : (k + 14) ^ 4 + (k ^ 4 + 48 * k ^ 3 + 852 * k ^ 2 + 6600 * k + 18706) =
              2 * (k + 13) ^ 4 := by ring
          omega
        calc 2 * (k + 1 + 12 + 1) ^ 4 = 2 * (k + 14) ^ 4 := by ring
          _ ≤ 2 * (2 * (k + 13) ^ 4) := Nat.mul_le_mul_left 2 hstep
          _ = 2 * (2 * (k + 12 + 1) ^ 4) := by ring
          _ ≤ 2 * (81 * 2 ^ (k + 12)) := Nat.mul_le_mul_left 2 ih
          _ = 81 * 2 ^ (k + 1 + 12) := by rw [pow_succ]; ring
  · by_cases h3 : q = 3
    · subst h3; simp only [show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
      match e with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => norm_num
      | m + 7 =>
        induction m with
        | zero => norm_num
        | succ k ih =>
          have hstep : (k + 9) ^ 4 ≤ 3 * (k + 8) ^ 4 := by
            have h0 : (k + 9) ^ 4 +
                (2 * k ^ 4 + 60 * k ^ 3 + 666 * k ^ 2 + 3228 * k + 5727) =
                3 * (k + 8) ^ 4 := by ring
            omega
          calc 27 * (k + 1 + 7 + 1) ^ 4 = 27 * (k + 9) ^ 4 := by ring
            _ ≤ 27 * (3 * (k + 8) ^ 4) := Nat.mul_le_mul_left 27 hstep
            _ = 3 * (27 * (k + 7 + 1) ^ 4) := by ring
            _ ≤ 3 * (256 * 3 ^ (k + 7)) := Nat.mul_le_mul_left 3 ih
            _ = 256 * 3 ^ (k + 1 + 7) := by rw [pow_succ]; ring
    · by_cases h5 : q = 5
      · subst h5; simp only [show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 3 by omega, ↓reduceIte]
        match e with
        | 0 | 1 | 2 | 3 => norm_num
        | m + 4 =>
          induction m with
          | zero => norm_num
          | succ k ih =>
            have hstep : (k + 6) ^ 4 ≤ 5 * (k + 5) ^ 4 := by
              have h0 : (k + 6) ^ 4 +
                  (4 * k ^ 4 + 76 * k ^ 3 + 534 * k ^ 2 + 1636 * k + 1829) =
                  5 * (k + 5) ^ 4 := by ring
              omega
            calc 25 * (k + 1 + 4 + 1) ^ 4 = 25 * (k + 6) ^ 4 := by ring
              _ ≤ 25 * (5 * (k + 5) ^ 4) := Nat.mul_le_mul_left 25 hstep
              _ = 5 * (25 * (k + 4 + 1) ^ 4) := by ring
              _ ≤ 5 * (81 * 5 ^ (k + 4)) := Nat.mul_le_mul_left 5 ih
              _ = 81 * 5 ^ (k + 1 + 4) := by rw [pow_succ]; ring
      · have hlarge : ∀ {r : ℕ}, 7 ≤ r → r ≤ 16 →
            ∀ k : ℕ, r * (k + 1) ^ 4 ≤ 16 * r ^ k := by
          intro r hr hr16 k
          match k with
          | 0 => simp [hr16]
          | 1 => rw [pow_one]; omega
          | m + 2 =>
            induction m with
            | zero =>
              have h81 : 81 ≤ 16 * r := by omega
              calc r * (0 + 2 + 1) ^ 4 = r * 81 := by norm_num
                _ ≤ r * (16 * r) := Nat.mul_le_mul_left r h81
                _ = 16 * r ^ 2 := by ring
            | succ j ih =>
              have hstep : (j + 4) ^ 4 ≤ 7 * (j + 3) ^ 4 := by
                have h0 : (j + 4) ^ 4 +
                    (6 * j ^ 4 + 68 * j ^ 3 + 282 * j ^ 2 + 500 * j + 311) =
                    7 * (j + 3) ^ 4 := by ring
                omega
              calc r * (j + 1 + 2 + 1) ^ 4 = r * (j + 4) ^ 4 := by ring
                _ ≤ r * (7 * (j + 3) ^ 4) := Nat.mul_le_mul_left r hstep
                _ ≤ r * (r * (j + 3) ^ 4) :=
                  Nat.mul_le_mul_left r (Nat.mul_le_mul_right _ hr)
                _ = r * (r * (j + 2 + 1) ^ 4) := by ring
                _ ≤ r * (16 * r ^ (j + 2)) := Nat.mul_le_mul_left r ih
                _ = 16 * r ^ (j + 1 + 2) := by rw [pow_succ]; ring
        by_cases h7 : q = 7
        · subst h7; simpa using hlarge (by omega) (by omega) e
        · by_cases h11 : q = 11
          · subst h11; simpa using hlarge (by omega) (by omega) e
          · by_cases h13 : q = 13
            · subst h13; simpa using hlarge (by omega) (by omega) e
            · have hq16 : 16 ≤ q := by
                have := hq.two_le
                by_contra hlt
                have : q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 12 ∨ q = 14 ∨ q = 15 := by
                  omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  norm_num at hq
              simp only [h2, h3, h5, h7, h11, h13, ↓reduceIte, one_mul]
              calc (e + 1) ^ 4 ≤ (2 ^ e) ^ 4 := Nat.pow_le_pow_left (he1_le_two e) 4
                _ = 16 ^ e := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
                _ ≤ q ^ e := Nat.pow_le_pow_left hq16 e

/-- Sharp multiplicative fourth-moment bound on the divisor function: for every `n ≥ 1`,
`25025 * d(n) ^ 4 ≤ 127401984 * n` (attained at `n = 21621600 = 2^5 * 3^3 * 5^2 * 7 * 11 * 13`). -/
theorem divisor_fourth_pow_le (n : ℕ) (hn : 1 ≤ n) :
    25025 * n.divisors.card ^ 4 ≤ 127401984 * n := by
  have hn0 : n ≠ 0 := by omega
  let den : ℕ → ℕ := fun q =>
    if q = 2 then 2 else if q = 3 then 27 else if q = 5 then 25 else
      if q = 7 then 7 else if q = 11 then 11 else if q = 13 then 13 else 1
  let num : ℕ → ℕ := fun q =>
    if q = 2 then 81 else if q = 3 then 256 else if q = 5 then 81 else
      if q = 7 then 16 else if q = 11 then 16 else if q = 13 then 16 else 1
  let S : Finset ℕ := {2, 3, 5, 7, 11, 13}
  let T : Finset ℕ := n.primeFactors ∪ S
  have hprod : (∏ q ∈ n.primeFactors, den q) * n.divisors.card ^ 4 ≤
      (∏ q ∈ n.primeFactors, num q) * n := by
    have hd : n.divisors.card ^ 4 = ∏ q ∈ n.primeFactors, (n.factorization q + 1) ^ 4 := by
      rw [Nat.card_divisors hn0, Finset.prod_pow]
    have hnf : n = ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
      have hf := (Nat.prod_factorization_pow_eq_self hn0).symm
      rwa [Finsupp.prod, Nat.support_factorization] at hf
    rw [hd, ← Finset.prod_mul_distrib]
    have hrhs : (∏ q ∈ n.primeFactors, num q) * n =
        ∏ q ∈ n.primeFactors, (num q * q ^ n.factorization q) := by
      conv_lhs => arg 2; rw [hnf]
      rw [← Finset.prod_mul_distrib]
    rw [hrhs]
    exact nat_prod_le_prod n.primeFactors _ _ fun q hq =>
      prime_factor_fourth_bound (Nat.prime_of_mem_primeFactors hq)
  have hdiff : ∏ q ∈ T \ n.primeFactors, den q ≤ ∏ q ∈ T \ n.primeFactors, num q :=
    nat_prod_le_prod _ _ _ fun q _ => by dsimp only [den, num]; split_ifs <;> omega
  have hsub : n.primeFactors ⊆ T := Finset.subset_union_left
  have hdenT : ∏ q ∈ T, den q = ∏ q ∈ S, den q := by
    symm; refine Finset.prod_subset Finset.subset_union_right fun q _ hqS => ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hqS
    have : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 11 ∧ q ≠ 13 := by omega
    simp [den, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
  have hnumT : ∏ q ∈ T, num q = ∏ q ∈ S, num q := by
    symm; refine Finset.prod_subset Finset.subset_union_right fun q _ hqS => ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hqS
    have : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 11 ∧ q ≠ 13 := by omega
    simp [num, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
  have hprodS : ∀ f : ℕ → ℕ,
      ∏ q ∈ S, f q = f 2 * (f 3 * (f 5 * (f 7 * (f 11 * f 13)))) := by
    intro f; dsimp [S]
    rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
      Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
      Finset.prod_insert (by norm_num), Finset.prod_singleton]
  have hdenS : ∏ q ∈ S, den q = 1351350 := by
    rw [hprodS]; change 2 * (27 * (25 * (7 * (11 * 13)))) = 1351350; norm_num
  have hnumS : ∏ q ∈ S, num q = 6879707136 := by
    rw [hprodS]; change 81 * (256 * (81 * (16 * (16 * 16)))) = 6879707136; norm_num
  have hbig : 1351350 * n.divisors.card ^ 4 ≤ 6879707136 * n := by
    have hL : 1351350 = (∏ q ∈ T \ n.primeFactors, den q) * ∏ q ∈ n.primeFactors, den q := by
      rw [← hdenS, ← hdenT, ← Finset.prod_union Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hsub]
    have hR : 6879707136 =
        (∏ q ∈ T \ n.primeFactors, num q) * ∏ q ∈ n.primeFactors, num q := by
      rw [← hnumS, ← hnumT, ← Finset.prod_union Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hsub]
    rw [hL, hR, mul_assoc, mul_assoc]
    exact Nat.mul_le_mul hdiff hprod
  omega

private theorem card_divisors_pow_four_le {n : ℕ} (hn : 1 ≤ n) :
    n.divisors.card ^ 4 ≤ 5091 * n := by
  have := divisor_fourth_pow_le n hn; omega

private def thresh (m : ℕ) : ℕ := (2 ^ (4 * m) + 5090) / 5091

private theorem card_divisors_lt_two_pow {m n : ℕ} (hn : 1 ≤ n) (hlt : n < thresh m) :
    n.divisors.card < 2 ^ m := by
  by_contra hge
  have h4 : 2 ^ (4 * m) ≤ n.divisors.card ^ 4 := by
    calc 2 ^ (4 * m) = (2 ^ m) ^ 4 := by rw [← pow_mul, mul_comm]
      _ ≤ n.divisors.card ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have := card_divisors_pow_four_le hn
  unfold thresh at hlt; omega

private theorem thresh_le_of_two_pow_le {m n : ℕ} (hn : 1 ≤ n)
    (hge : 2 ^ m ≤ n.divisors.card) : thresh m ≤ n := by
  by_contra hlt
  exact Nat.not_le.mpr (card_divisors_lt_two_pow hn (Nat.lt_of_not_ge hlt)) hge

/-! ## Elementary Legendre-Chebyshev prime-counting bound -/

private theorem primes_up_to_card_bound {k : ℕ} (hk : 1 ≤ k) :
    4 ^ k ≤ (2 * k) ^ (((Finset.Icc 1 (2 * k)).filter Nat.Prime).card + 1) := by
  have hcb := Nat.four_pow_le_two_mul_self_mul_centralBinom k (by omega)
  have hcb0 : k.centralBinom ≠ 0 := Nat.centralBinom_ne_zero k
  have hfact : k.centralBinom =
      ∏ q ∈ k.centralBinom.primeFactors, q ^ (k.centralBinom.factorization q) := by
    have hf := (Nat.prod_factorization_pow_eq_self hcb0).symm
    rwa [Finsupp.prod, Nat.support_factorization] at hf
  have hsub : k.centralBinom.primeFactors ⊆ (Finset.Icc 1 (2 * k)).filter Nat.Prime := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hle : q ≤ 2 * k := by
      by_contra hgt
      have hpos := Nat.Prime.factorization_pos_of_dvd hqp hcb0
        (Nat.dvd_of_mem_primeFactors hq)
      have hlog : k.centralBinom.factorization q ≤ Nat.log q (2 * k) := by
        rw [Nat.centralBinom_eq_two_mul_choose]; exact Nat.factorization_choose_le_log
      rw [Nat.log_of_lt (by omega)] at hlog; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.pos, hle⟩, hqp⟩
  have hterm : ∀ q ∈ k.centralBinom.primeFactors,
      q ^ (k.centralBinom.factorization q) ≤ 2 * k := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hlog : k.centralBinom.factorization q ≤ Nat.log q (2 * k) := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.factorization_choose_le_log
    exact le_trans (Nat.pow_le_pow_right hqp.pos hlog) (Nat.pow_log_le_self q (by omega))
  have hcb_le : k.centralBinom ≤
      (2 * k) ^ ((Finset.Icc 1 (2 * k)).filter Nat.Prime).card := by
    calc k.centralBinom
        ≤ ∏ q ∈ k.centralBinom.primeFactors, (2 * k) := by
          conv_lhs => rw [hfact]
          exact nat_prod_le_prod _ _ _ hterm
      _ ≤ ∏ _q ∈ (Finset.Icc 1 (2 * k)).filter Nat.Prime, (2 * k) :=
          nat_prod_le_prod_of_subset (fun _ => 2 * k) hsub (fun _ _ => by omega)
      _ = (2 * k) ^ ((Finset.Icc 1 (2 * k)).filter Nat.Prime).card := by
          simp [Finset.prod_const]
  calc 4 ^ k ≤ 2 * k * k.centralBinom := hcb
    _ ≤ 2 * k * (2 * k) ^ ((Finset.Icc 1 (2 * k)).filter Nat.Prime).card :=
      Nat.mul_le_mul_left _ hcb_le
    _ = (2 * k) ^ (((Finset.Icc 1 (2 * k)).filter Nat.Prime).card + 1) := by rw [pow_succ']

private theorem prime_count_ge_of_pow_lt {x t : ℕ} (hx : 2 ≤ x)
    (hlt : (2 * (x / 2)) ^ (t + 1) < 4 ^ (x / 2)) :
    t + 1 ≤ ((Finset.Icc 1 x).filter Nat.Prime).card := by
  set k := x / 2
  have h2 := lt_of_lt_of_le hlt (primes_up_to_card_bound (k := k) (by omega))
  have h3 : t + 1 < ((Finset.Icc 1 (2 * k)).filter Nat.Prime).card + 1 := by
    by_contra hge
    have := Nat.pow_le_pow_right (by omega : 0 < 2 * k) (by omega :
      ((Finset.Icc 1 (2 * k)).filter Nat.Prime).card + 1 ≤ t + 1)
    omega
  have hsub : ((Finset.Icc 1 (2 * k)).filter Nat.Prime).card ≤
      ((Finset.Icc 1 x).filter Nat.Prime).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (by omega)))
  omega

private theorem succ_pow_lt_three_mul_pow {k m : ℕ} (hm : 1 ≤ m) (hkm : m ≤ k) :
    (k + 1) ^ m < 3 * k ^ m := by
  have hfac : ∀ j : ℕ, 1 ≤ j → 2 ^ (j - 1) ≤ j.factorial := fun j hj => by
    induction j with
    | zero => omega
    | succ u ih =>
      by_cases hu : u = 0
      · subst hu; simp
      · calc 2 ^ u = 2 * 2 ^ (u - 1) := by
              conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ']
          _ ≤ (u + 1) * u.factorial := Nat.mul_le_mul (by omega) (ih (by omega))
          _ = (u + 1).factorial := (Nat.factorial_succ u).symm
  have hterm : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      2 ^ m * (k ^ (m - j) * m.choose j) ≤ 2 * 2 ^ (m - j) * k ^ m := by
    intro j hj1 hjm
    have hcf : m.choose j * 2 ^ (j - 1) ≤ k ^ j :=
      calc m.choose j * 2 ^ (j - 1) ≤ m.choose j * j.factorial :=
            Nat.mul_le_mul_left _ (hfac j hj1)
        _ = m.descFactorial j := by
            rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ m ^ j := Nat.descFactorial_le_pow m j
        _ ≤ k ^ j := Nat.pow_le_pow_left hkm j
    have hpow : 2 ^ m = 2 * 2 ^ (m - j) * 2 ^ (j - 1) := by
      calc 2 ^ m = 2 ^ ((m - j) + ((j - 1) + 1)) := by congr 1; omega
        _ = 2 ^ (m - j) * (2 * 2 ^ (j - 1)) := by rw [pow_add, pow_succ']
        _ = 2 * 2 ^ (m - j) * 2 ^ (j - 1) := by ring
    calc 2 ^ m * (k ^ (m - j) * m.choose j)
        = 2 * 2 ^ (m - j) * k ^ (m - j) * (m.choose j * 2 ^ (j - 1)) := by rw [hpow]; ring
      _ ≤ 2 * 2 ^ (m - j) * k ^ (m - j) * k ^ j := Nat.mul_le_mul_left _ hcf
      _ = 2 * 2 ^ (m - j) * k ^ m := by
          rw [mul_assoc, ← pow_add, show m - j + j = m by omega]
  have hgeom : ∀ u : ℕ, ∑ i ∈ Finset.range u, 2 ^ i < 2 ^ u := fun u => by
    induction u with
    | zero => simp
    | succ v ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have hsum : 2 ^ m * (k + 1) ^ m < 2 ^ m * (3 * k ^ m) := by
    rw [add_comm k 1, add_pow]
    simp only [one_pow, one_mul, Nat.cast_id]
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, mul_one,
      mul_add, Finset.mul_sum]
    have hbound : ∑ i ∈ Finset.range m, 2 ^ m * (k ^ (m - (i + 1)) * m.choose (i + 1)) ≤
        ∑ i ∈ Finset.range m, 2 * 2 ^ (m - (i + 1)) * k ^ m :=
      Finset.sum_le_sum fun i hi =>
        hterm (i + 1) (by omega) (by have := Finset.mem_range.mp hi; omega)
    have hrewrite : ∑ i ∈ Finset.range m, 2 * 2 ^ (m - (i + 1)) * k ^ m =
        2 * (∑ i ∈ Finset.range m, 2 ^ i) * k ^ m := by
      rw [← Finset.sum_range_reflect (fun i => 2 ^ i) m, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [show m - (i + 1) = m - 1 - i by omega]
    have hkpos : 0 < k ^ m := Nat.pos_of_ne_zero (pow_ne_zero m (by omega))
    have hlt2 : 2 * (∑ i ∈ Finset.range m, 2 ^ i) * k ^ m < 2 * 2 ^ m * k ^ m :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (hgeom m) (by omega)) hkpos
    calc ∑ i ∈ Finset.range m, 2 ^ m * (k ^ (m - (i + 1)) * m.choose (i + 1)) + 2 ^ m * k ^ m
        ≤ 2 * (∑ i ∈ Finset.range m, 2 ^ i) * k ^ m + 2 ^ m * k ^ m := by
          rw [← hrewrite]; exact Nat.add_le_add_right hbound _
      _ < 2 * 2 ^ m * k ^ m + 2 ^ m * k ^ m := Nat.add_lt_add_right hlt2 _
      _ = 2 ^ m * (3 * k ^ m) := by ring
  exact Nat.lt_of_mul_lt_mul_left hsum

private theorem lc_pow_lt_mono {k₀ k t : ℕ} (ht : t + 1 ≤ k₀) (hkk : k₀ ≤ k)
    (h0 : (2 * k₀) ^ (t + 1) < 4 ^ k₀) : (2 * k) ^ (t + 1) < 4 ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
  induction d with
  | zero => simpa using h0
  | succ u ih =>
    have hstep := succ_pow_lt_three_mul_pow (k := k₀ + u) (m := t + 1) (by omega) (by omega)
    calc (2 * (k₀ + (u + 1))) ^ (t + 1)
        = 2 ^ (t + 1) * (k₀ + u + 1) ^ (t + 1) := by
          rw [← mul_pow, show k₀ + (u + 1) = k₀ + u + 1 by omega]
      _ ≤ 2 ^ (t + 1) * (4 * (k₀ + u) ^ (t + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (2 * (k₀ + u)) ^ (t + 1) := by rw [mul_pow]; ring
      _ < 4 * 4 ^ (k₀ + u) := Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by omega)
      _ = 4 ^ (k₀ + (u + 1)) := by rw [← add_assoc, pow_succ']

private theorem prime_count_ge_of_dyadic {x t r : ℕ} (ht : t + 1 ≤ 2 ^ r)
    (hx : 2 ^ (r + 1) ≤ x) (hbit : (r + 1) * (t + 1) < 2 ^ (r + 1)) :
    t + 1 ≤ ((Finset.Icc 1 x).filter Nat.Prime).card := by
  have hx2 : 2 ≤ x := le_trans
    (calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)) hx
  refine prime_count_ge_of_pow_lt hx2 ?_
  have hk : 2 ^ r ≤ x / 2 := by rw [pow_succ'] at hx; omega
  refine lc_pow_lt_mono ht hk ?_
  calc (2 * 2 ^ r) ^ (t + 1) = (2 ^ (r + 1)) ^ (t + 1) := by congr 1; rw [pow_succ']
    _ = 2 ^ ((r + 1) * (t + 1)) := (pow_mul 2 (r + 1) (t + 1)).symm
    _ < 2 ^ (2 ^ (r + 1)) := Nat.pow_lt_pow_right (by omega) hbit
    _ = 4 ^ (2 ^ r) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ']

/-! ## Dyadic exponent-completion multiplier -/

private def dyadExp (a : ℕ) : ℕ := Nat.clog 2 (a + 1)

private def dyadRank (d : ℕ) : ℕ := ∑ q ∈ d.primeFactors, dyadExp (d.factorization q)

private def dyadMul (d : ℕ) : ℕ :=
  ∏ q ∈ d.primeFactors, q ^ (2 ^ dyadExp (d.factorization q) - 1 - d.factorization q)

private theorem dyadExp_bounds {a : ℕ} (ha : 1 ≤ a) :
    1 ≤ dyadExp a ∧ a + 1 ≤ 2 ^ dyadExp a ∧ 2 ^ dyadExp a ≤ 2 * a := by
  unfold dyadExp
  have hpos : 1 ≤ Nat.clog 2 (a + 1) := Nat.clog_pos (by omega) (by omega)
  have hle : a + 1 ≤ 2 ^ Nat.clog 2 (a + 1) := Nat.le_pow_clog (by omega) (a + 1)
  refine ⟨hpos, hle, ?_⟩
  have hlt : ¬ (Nat.clog 2 (a + 1) ≤ Nat.clog 2 (a + 1) - 1) := by omega
  rw [Nat.clog_le_iff_le_pow (by omega)] at hlt
  have hpow : 2 ^ Nat.clog 2 (a + 1) = 2 * 2 ^ (Nat.clog 2 (a + 1) - 1) := by
    conv_lhs => rw [show Nat.clog 2 (a + 1) = (Nat.clog 2 (a + 1) - 1) + 1 by omega, pow_succ']
  omega

private theorem dyadMul_spec {d : ℕ} (hd : 2 ≤ d) :
    1 ≤ dyadMul d ∧ 1 ≤ dyadRank d ∧ d.primeFactors.card ≤ dyadRank d ∧
      (d * dyadMul d).divisors.card = 2 ^ dyadRank d ∧
      (d * dyadMul d).primeFactors = d.primeFactors ∧
      2 * (d * dyadMul d) ≤ d ^ 2 ∧
      (dyadRank d = 1 → d * dyadMul d = d) ∧
      (dyadRank d = 2 → (d * dyadMul d) ^ 2 ≤ d ^ 3) := by
  have hd0 : d ≠ 0 := by omega
  have hne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hd
  let b : ℕ → ℕ := fun q => 2 ^ dyadExp (d.factorization q) - 1 - d.factorization q
  have hq_spec : ∀ q ∈ d.primeFactors,
      q.Prime ∧ 1 ≤ d.factorization q ∧ 1 ≤ dyadExp (d.factorization q) ∧
        d.factorization q + b q + 1 = 2 ^ dyadExp (d.factorization q) ∧
        b q ≤ d.factorization q - 1 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have ha := Nat.Prime.factorization_pos_of_dvd hqp hd0 (Nat.dvd_of_mem_primeFactors hq)
    obtain ⟨he1, hlo, hhi⟩ := dyadExp_bounds ha
    exact ⟨hqp, ha, he1, by dsimp [b]; omega, by dsimp [b]; omega⟩
  have htm_pos : 1 ≤ dyadMul d := by
    unfold dyadMul
    simpa using nat_prod_le_prod d.primeFactors (fun _ => 1) (fun q => q ^ b q) fun q hq =>
      Nat.one_le_pow _ _ (hq_spec q hq).1.pos
  have hcard_le : d.primeFactors.card ≤ dyadRank d := by
    unfold dyadRank
    calc d.primeFactors.card = ∑ _q ∈ d.primeFactors, 1 := by simp
      _ ≤ ∑ q ∈ d.primeFactors, dyadExp (d.factorization q) :=
          Finset.sum_le_sum fun q hq => (hq_spec q hq).2.2.1
  have hrk_pos : 1 ≤ dyadRank d := le_trans (Finset.card_pos.mpr hne) hcard_le
  have hdf : d = ∏ q ∈ d.primeFactors, q ^ d.factorization q := by
    have hf := (Nat.prod_factorization_pow_eq_self hd0).symm
    rwa [Finsupp.prod, Nat.support_factorization] at hf
  have hprod : d * dyadMul d =
      ∏ q ∈ d.primeFactors, q ^ (2 ^ dyadExp (d.factorization q) - 1) := by
    have hdm : dyadMul d = ∏ q ∈ d.primeFactors, q ^ b q := rfl
    rw [hdm]; conv_lhs => arg 1; rw [hdf]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [← pow_add]; have h4 := (hq_spec q hq).2.2.2.1; congr 1; dsimp [b] at h4 ⊢; omega
  have hpf_eq : (d * dyadMul d).primeFactors = d.primeFactors := by
    ext q; constructor
    · intro hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      rcases hqp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with h1 | h2
      · exact Nat.mem_primeFactors.mpr ⟨hqp, h1, hd0⟩
      · rw [dyadMul] at h2
        obtain ⟨r, hr, hqr⟩ := Prime.exists_mem_finset_dvd hqp.prime h2
        have hreq := (Nat.prime_dvd_prime_iff_eq hqp (hq_spec r hr).1).mp
          (hqp.dvd_of_dvd_pow hqr)
        rwa [hreq]
    · intro hq
      exact Nat.mem_primeFactors.mpr ⟨(hq_spec q hq).1,
        dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hq) _,
        Nat.ne_of_gt (Nat.mul_pos (by omega) htm_pos)⟩
  have hfact_prod : ∀ q ∈ d.primeFactors,
      (d * dyadMul d).factorization q = 2 ^ dyadExp (d.factorization q) - 1 := by
    intro q hq
    rw [hprod, Nat.factorization_prod fun r hr => pow_ne_zero _ (hq_spec r hr).1.ne_zero]
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single q]
    · simp [Nat.Prime.factorization_pow (hq_spec q hq).1]
    · intro r hr hrq
      simp [Nat.Prime.factorization_pow (hq_spec r hr).1,
        Finsupp.single_eq_of_ne (Ne.symm hrq)]
    · intro hnot; exact absurd hq hnot
  have hdiv : (d * dyadMul d).divisors.card = 2 ^ dyadRank d := by
    rw [Nat.card_divisors (Nat.ne_of_gt (Nat.mul_pos (by omega) htm_pos)), hpf_eq]
    calc ∏ q ∈ d.primeFactors, ((d * dyadMul d).factorization q + 1)
        = ∏ q ∈ d.primeFactors, 2 ^ dyadExp (d.factorization q) := by
          refine Finset.prod_congr rfl fun q hq => ?_
          rw [hfact_prod q hq]
          have : 1 ≤ 2 ^ dyadExp (d.factorization q) := Nat.one_le_two_pow
          omega
      _ = 2 ^ dyadRank d := by rw [dyadRank, Finset.prod_pow_eq_pow_sum]
  have htwo_mul : 2 * dyadMul d ≤ d := by
    obtain ⟨q₀, hq₀⟩ := hne
    conv_rhs => rw [hdf]
    unfold dyadMul
    rw [← Finset.mul_prod_erase _ _ hq₀, ← mul_assoc]
    conv_rhs => rw [← Finset.mul_prod_erase _ _ hq₀]
    refine Nat.mul_le_mul ?_ (nat_prod_le_prod _ _ _ fun r hr => ?_)
    · have hbq := (hq_spec q₀ hq₀).2.2.2.2
      have haq := (hq_spec q₀ hq₀).2.1
      calc 2 * q₀ ^ b q₀ ≤ q₀ * q₀ ^ (d.factorization q₀ - 1) :=
            Nat.mul_le_mul (hq_spec q₀ hq₀).1.two_le
              (Nat.pow_le_pow_right (hq_spec q₀ hq₀).1.pos hbq)
        _ = q₀ ^ d.factorization q₀ := by
            rw [← pow_succ', show d.factorization q₀ - 1 + 1 = d.factorization q₀ by omega]
    · have hrm := Finset.mem_of_mem_erase hr
      exact Nat.pow_le_pow_right (hq_spec r hrm).1.pos
        (le_trans (hq_spec r hrm).2.2.2.2 (Nat.sub_le _ _))
  have hsq : 2 * (d * dyadMul d) ≤ d ^ 2 := by
    calc 2 * (d * dyadMul d) = d * (2 * dyadMul d) := by ring
      _ ≤ d * d := Nat.mul_le_mul_left d htwo_mul
      _ = d ^ 2 := (sq d).symm
  have hrk1 : dyadRank d = 1 → d * dyadMul d = d := by
    intro h1
    have hc1 : d.primeFactors.card = 1 := by have := Finset.card_pos.mpr hne; omega
    obtain ⟨q, hpfq⟩ := Finset.card_eq_one.mp hc1
    have hqm : q ∈ d.primeFactors := by simp [hpfq]
    have heq1 : dyadExp (d.factorization q) = 1 := by unfold dyadRank at h1; simpa [hpfq] using h1
    have ha1 : d.factorization q = 1 := by
      have ha := (hq_spec q hqm).2.1
      have hlo := (dyadExp_bounds ha).2.1; rw [heq1] at hlo; omega
    have hde1 : dyadExp 1 = 1 := by unfold dyadExp; exact Nat.clog_eq_one (by omega) (by omega)
    have htm1 : dyadMul d = 1 := by unfold dyadMul; simp [hpfq, ha1, hde1]
    rw [htm1, mul_one]
  have hrk2 : dyadRank d = 2 → (d * dyadMul d) ^ 2 ≤ d ^ 3 := by
    intro h2
    have hcc : d.primeFactors.card = 1 ∨ d.primeFactors.card = 2 := by
      have := Finset.card_pos.mpr hne; omega
    rcases hcc with hc1 | hc2
    · obtain ⟨q, hpfq⟩ := Finset.card_eq_one.mp hc1
      have hqm : q ∈ d.primeFactors := by simp [hpfq]
      have heq2 : dyadExp (d.factorization q) = 2 := by
        unfold dyadRank at h2; simpa [hpfq] using h2
      have ha23 : d.factorization q = 2 ∨ d.factorization q = 3 := by
        obtain ⟨_, hlo, hhi⟩ := dyadExp_bounds (hq_spec q hqm).2.1
        rw [heq2] at hlo hhi; omega
      have hdq : d = q ^ d.factorization q := by simpa [hpfq] using hdf
      have hpq : d * dyadMul d = q ^ 3 := by simpa [hpfq, heq2] using hprod
      rw [hpq, hdq, ← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (hq_spec q hqm).1.pos (by omega)
    · have hall1 : ∀ q ∈ d.primeFactors, dyadExp (d.factorization q) = 1 := by
        intro q hq
        have hadd : ∑ r ∈ d.primeFactors, ((dyadExp (d.factorization r) - 1) + 1) = 2 := by
          rw [← h2, dyadRank]
          exact Finset.sum_congr rfl fun r hr => by have := (hq_spec r hr).2.2.1; omega
        rw [Finset.sum_add_distrib, Finset.sum_const, hc2, smul_eq_mul, mul_one] at hadd
        have hsum : ∑ r ∈ d.primeFactors, (dyadExp (d.factorization r) - 1) = 0 := by omega
        have h0 := Nat.eq_zero_of_le_zero
          (hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq)
        have := (hq_spec q hq).2.2.1; omega
      have htm1 : dyadMul d = 1 := Finset.prod_eq_one fun q hq => by
        have he1 := hall1 q hq
        have ha := (hq_spec q hq).2.1
        have hlo := (dyadExp_bounds ha).2.1; rw [he1] at hlo
        have ha1 : d.factorization q = 1 := by omega
        have hde1 : dyadExp 1 = 1 := by
          unfold dyadExp; exact Nat.clog_eq_one (by omega) (by omega)
        simp [ha1, hde1]
      rw [htm1, mul_one, pow_succ]
      calc d ^ 2 = d ^ 2 * 1 := (mul_one _).symm
        _ ≤ d ^ 2 * d := Nat.mul_le_mul_left _ (by omega)
  exact ⟨htm_pos, hrk_pos, hcard_le, hdiv, hpf_eq, hsq, hrk1, hrk2⟩

private theorem dyad_prime_pump_obstruction {d u m bigM : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ bigM)
    (hprod : bigM ≤ d * cnt d u) (hfit : d * dyadMul d ≤ bigM - 1)
    (hrk : dyadRank d ≤ m - 1)
    (havoid : ∀ k : ℕ, 1 ≤ k → k ≤ u + 1 → a k ≠ 2 ^ (m - 1)) :
    dyadRank d ≤ m - 2 ∧
      ((Finset.Icc 1 ((bigM - 1) / (d * dyadMul d))).filter Nat.Prime).card <
        2 ^ (m - 2 - dyadRank d) + dyadRank d := by
  obtain ⟨htm1, hrk1, hcard, hdiv, hpf_eq, _, _, _⟩ := dyadMul_spec hd
  by_cases htop : dyadRank d = m - 1
  · exfalso
    have ht_lt : dyadMul d < cnt d u := by
      by_contra hge
      have := Nat.mul_le_mul_left d (by omega : cnt d u ≤ dyadMul d); omega
    obtain ⟨k, hk1, hku, _, hck, hak⟩ := exists_step_of_le_cnt htm1 (le_of_lt ht_lt)
    have hlt_u : k < u := by
      by_contra hge; have hku' : k = u := by omega
      rw [hku'] at hck; exact Nat.ne_of_lt ht_lt hck.symm
    have hdk1 : dSeq (k + 1) = 2 ^ (m - 1) := by unfold dSeq; rw [hak, hdiv, htop]
    have hcap := cnt_prime_pow_lt_of_avoid (q := 2) (m := m) (s := m - 1) (u := u)
      (by omega) (by omega) le_rfl havoid
    have hpos : 1 ≤ cnt (2 ^ (m - 1)) u := by
      rw [← hdk1]; exact le_trans (cnt_self_pos (by omega)) (cnt_mono _ (by omega))
    rw [Nat.sub_self, pow_zero] at hcap; omega
  · refine ⟨by omega, ?_⟩
    set k₀ := dyadRank d
    set P := d * dyadMul d
    set X := (bigM - 1) / P
    have hPpos : 0 < P := Nat.mul_pos (by omega) htm1
    let W : Finset ℕ := ((Finset.Icc 1 X).filter Nat.Prime) \ d.primeFactors
    have hcap := cnt_prime_pow_lt_of_avoid (q := 2) (m := m) (s := k₀ + 1) (u := u)
      (by omega) (by omega) (by omega) havoid
    let S : Finset ℕ := (Finset.Icc 1 u).filter fun j => dSeq j = 2 ^ (k₀ + 1)
    have hsub : W ⊆ S.image (fun j => a j / P) := by
      intro w hw
      have hwm := Finset.mem_sdiff.mp hw
      have hwp : w.Prime := (Finset.mem_filter.mp hwm.1).2
      have hwx : w ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hwm.1).1).2
      have hwnd : ¬ (w ∣ d) := fun hdvd =>
        hwm.2 (Nat.mem_primeFactors.mpr ⟨hwp, hdvd, by omega⟩)
      have hPw_le : P * w ≤ bigM - 1 :=
        le_trans (Nat.mul_le_mul_left P hwx) (Nat.mul_div_le (bigM - 1) P)
      have htw_lt : dyadMul d * w < cnt d u := by
        by_contra hge
        have : d * cnt d u ≤ P * w := by
          calc d * cnt d u ≤ d * (dyadMul d * w) := Nat.mul_le_mul_left d (by omega)
            _ = P * w := by dsimp [P]; ring
        omega
      obtain ⟨k, hk1, hku, _, hck, hak⟩ :=
        exists_step_of_le_cnt (Nat.mul_pos htm1 hwp.pos) (le_of_lt htw_lt)
      have hku_lt : k < u := by
        by_contra hge; have hku' : k = u := by omega
        rw [hku'] at hck; exact Nat.ne_of_lt htw_lt hck.symm
      have hwnP : ¬ (w ∣ P) := fun hdvd => by
        have hmem : w ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hwp, hdvd, by omega⟩
        rw [hpf_eq] at hmem; exact hwnd (Nat.dvd_of_mem_primeFactors hmem)
      have hcop : Nat.Coprime P w := ((Nat.Prime.coprime_iff_not_dvd hwp).mpr hwnP).symm
      have hak' : a (k + 1) = P * w := by rw [hak]; dsimp [P]; ring
      have hdj : dSeq (k + 1) = 2 ^ (k₀ + 1) := by
        unfold dSeq; rw [hak', hcop.card_divisors_mul, hdiv, (dc_pr hwp), pow_succ]
      exact Finset.mem_image.mpr
        ⟨k + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdj⟩,
          by rw [hak', Nat.mul_div_cancel_left w hPpos]⟩
    have hcard_le : W.card ≤ cnt (2 ^ (k₀ + 1)) u :=
      le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hsdiff := Finset.card_sdiff_add_card_inter ((Finset.Icc 1 X).filter Nat.Prime)
      d.primeFactors
    have hinter : (((Finset.Icc 1 X).filter Nat.Prime) ∩ d.primeFactors).card ≤
        d.primeFactors.card := Finset.card_le_card Finset.inter_subset_right
    rw [show m - 1 - (k₀ + 1) = m - 2 - k₀ by omega] at hcap
    dsimp [W] at hcard_le; omega

/-! ## Power-of-two cascade theorem -/

private theorem cascade_dyadic_arith {m k₀ : ℕ} (hm : 10 ≤ m) (hk1 : 1 ≤ k₀)
    (hk2 : k₀ ≤ m - 2) (hne : ¬ (m = 10 ∧ k₀ = 3)) :
    let t := 2 ^ (m - 2 - k₀) + k₀ - 1
    let r := if k₀ = 1 then 3 * m - 14 else if k₀ = 2 then (5 * m) / 2 - 14 else 2 * m - 13
    t + 1 ≤ 2 ^ r ∧ (r + 1) * (t + 1) < 2 ^ (r + 1) := by
  dsimp only
  rw [Nat.sub_add_cancel (le_trans hk1 (Nat.le_add_left k₀ _))]
  by_cases h1 : k₀ = 1
  · subst h1; simp only [↓reduceIte]
    have hpow1 : 2 ^ (m - 3) + 1 < 2 ^ (m - 2) := by
      have : 1 < 2 ^ (m - 3) := Nat.one_lt_pow (by omega) (by omega)
      rw [show m - 2 = (m - 3) + 1 by omega, pow_succ]; omega
    have hr1 : 3 * m - 14 + 1 < 2 ^ (2 * m - 11) := by
      set c := m - 10
      have hc : 3 * c + 17 < 2 ^ (2 * c + 9) := by
        induction c with
        | zero => norm_num
        | succ v ih =>
          rw [show 2 * (v + 1) + 9 = (2 * v + 9) + 2 by omega, pow_add]; norm_num; omega
      simpa [show 3 * m - 14 + 1 = 3 * c + 17 by omega,
        show 2 * m - 11 = 2 * c + 9 by omega] using hc
    refine ⟨le_trans (le_of_lt hpow1) (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
    calc (3 * m - 14 + 1) * (2 ^ (m - 3) + 1)
        < 2 ^ (2 * m - 11) * 2 ^ (m - 2) := Nat.mul_lt_mul'' hr1 hpow1
      _ = 2 ^ (3 * m - 14 + 1) := by rw [← pow_add]; congr 1; omega
  · by_cases h2 : k₀ = 2
    · subst h2; simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      have hpow2 : 2 ^ (m - 4) + 2 < 2 ^ (m - 3) := by
        have : 2 < 2 ^ (m - 4) := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 6)
          (Nat.pow_le_pow_right (by omega) (by omega))
        rw [show m - 3 = (m - 4) + 1 by omega, pow_succ]; omega
      have hr2 : (5 * m) / 2 - 14 + 1 < 2 ^ ((5 * m) / 2 - 14 + 1 - (m - 3)) := by
        set c := m - 10
        have hlt : 3 * c + 13 < 2 ^ (c + 5) := by
          induction c with
          | zero => norm_num
          | succ v ih =>
            rw [show v + 1 + 5 = (v + 5) + 1 by omega, pow_succ]; omega
        have hexp : c + 5 ≤ (5 * m) / 2 - 14 + 1 - (m - 3) := by omega
        exact lt_of_lt_of_le (by omega : (5 * m) / 2 - 14 + 1 < 3 * c + 13)
          (le_trans (le_of_lt hlt) (Nat.pow_le_pow_right (by omega) hexp))
      refine ⟨le_trans (le_of_lt hpow2) (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
      calc ((5 * m) / 2 - 14 + 1) * (2 ^ (m - 4) + 2)
          < 2 ^ ((5 * m) / 2 - 14 + 1 - (m - 3)) * 2 ^ (m - 3) := Nat.mul_lt_mul'' hr2 hpow2
        _ = 2 ^ ((5 * m) / 2 - 14 + 1) := by rw [← pow_add]; congr 1; omega
    · simp only [h1, h2, ↓reduceIte]
      by_cases hm10 : m = 10
      · subst hm10
        have ht_le : 2 ^ (10 - 2 - k₀) + k₀ ≤ 20 := by
          by_cases hk4 : k₀ = 4
          · subst hk4; norm_num
          · have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 10 - 2 - k₀ ≤ 3)
            omega
        constructor <;> omega
      · by_cases hm11 : m = 11
        · subst hm11
          have ht_le : 2 ^ (11 - 2 - k₀) + k₀ ≤ 67 := by
            by_cases hk3 : k₀ = 3
            · subst hk3; norm_num
            · have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 11 - 2 - k₀ ≤ 5)
              omega
          constructor <;> omega
        · have hm12 : 12 ≤ m := by omega
          have hr_lt : 2 * m - 13 + 1 < 2 ^ (m - 8) := by
            set c := m - 12
            have hc : 2 * c + 13 ≤ 2 ^ (c + 4) := by
              induction c with
              | zero => norm_num
              | succ v ih =>
                rw [show v + 1 + 4 = (v + 4) + 1 by omega, pow_succ]; omega
            exact lt_of_lt_of_le (by omega : 2 * m - 13 + 1 < 2 * c + 13)
              (by simpa [show m - 8 = c + 4 by omega] using hc)
          have ht_le : 2 ^ (m - 2 - k₀) + k₀ ≤ 2 ^ (m - 4) := by
            have hkc : k₀ < 2 ^ (m - 5) := by
              set c := m - 12
              have hc : c + 12 < 2 ^ (c + 7) := by
                induction c with
                | zero => norm_num
                | succ v ih => rw [pow_succ]; omega
              exact lt_trans (by omega : k₀ < c + 12)
                (by simpa [show m - 5 = c + 7 by omega] using hc)
            have hp_le : 2 ^ (m - 2 - k₀) ≤ 2 ^ (m - 5) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            rw [show m - 4 = (m - 5) + 1 by omega, pow_succ]; omega
          refine ⟨le_trans ht_le (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
          calc (2 * m - 13 + 1) * (2 ^ (m - 2 - k₀) + k₀)
              < 2 ^ (m - 8) * 2 ^ (m - 4) :=
                Nat.mul_lt_mul_of_lt_of_le hr_lt ht_le
                  (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
            _ = 2 ^ (2 * m - 13 + 1) := by rw [← pow_add]; congr 1; omega

/-- Master power-of-two cascade: for every `m ≥ 10` and `n ≥ 1`, once `a n` reaches
`⌈2 ^ (4 * m) / 5091⌉`, the power of two `2 ^ (m - 1)` has already appeared strictly before
index `n`. -/
theorem two_pow_occurs_before_threshold (m n : ℕ) (hm : 10 ≤ m) (hn : 1 ≤ n)
    (hbig : (2 ^ (4 * m) + 5090) / 5091 ≤ a n) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ a k = 2 ^ (m - 1) := by
  have hBm_gt : 2 ^ (m - 1) < thresh m := by
    unfold thresh
    have h2 : 2 ^ (m - 1) + 1 ≤ 2 ^ m := by
      have h1' : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
      calc 2 ^ (m - 1) + 1 ≤ 2 ^ (m - 1) + 2 ^ (m - 1) := Nat.add_le_add_left h1' _
        _ = 2 ^ m := by rw [← mul_two, ← pow_succ, show m - 1 + 1 = m by omega]
    have h1 : 5091 * (2 ^ (m - 1) + 1) < 2 ^ (4 * m) :=
      calc 5091 * (2 ^ (m - 1) + 1) ≤ 5091 * 2 ^ m := Nat.mul_le_mul_left 5091 h2
        _ < 2 ^ 13 * 2 ^ m := Nat.mul_lt_mul_of_pos_right (by norm_num)
            (Nat.pos_of_ne_zero (pow_ne_zero m (by omega)))
        _ = 2 ^ (m + 13) := by rw [← pow_add, add_comm]
        _ ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hex : ∃ j : ℕ, 1 ≤ j ∧ thresh m ≤ a j := ⟨n, hn, hbig⟩
  set n₀ := Nat.find hex
  have hn₀_spec : 1 ≤ n₀ ∧ thresh m ≤ a n₀ := Nat.find_spec hex
  have hn₀_le : n₀ ≤ n := Nat.find_min' hex ⟨hn, hbig⟩
  have hn₀_ge4 : 4 ≤ n₀ := by
    by_contra hlt
    have : n₀ = 1 ∨ n₀ = 2 ∨ n₀ = 3 := by omega
    have hB2 : 3 ≤ thresh m := le_of_lt (lt_of_le_of_lt
      (le_trans (by norm_num : 3 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by omega) (by omega))) hBm_gt)
    rcases this with h | h | h
    · rw [h, a_one] at hn₀_spec; omega
    · rw [h, a_two] at hn₀_spec; omega
    · rw [h, a_three] at hn₀_spec; omega
  set u := n₀ - 1
  have hau_lt : a u < thresh m := by
    by_contra hge; exact Nat.find_min hex (by omega : u < n₀) ⟨by omega, by omega⟩
  set d := dSeq u
  have hd2 : 2 ≤ d := dSeq_ge_two (by omega)
  have hd_lt : d < 2 ^ m := card_divisors_lt_two_pow (a_pos (by omega)) hau_lt
  have hprod : thresh m ≤ d * cnt d u := by
    have := hn₀_spec.2; rwa [← show u + 1 = n₀ by omega, a_succ_eq (by omega)] at this
  by_contra hno
  have havoid : ∀ k : ℕ, 1 ≤ k → k ≤ u + 1 → a k ≠ 2 ^ (m - 1) := by
    intro k hk1 hku hak
    by_cases hkn₀ : k = u + 1
    · rw [hkn₀, show u + 1 = n₀ by omega] at hak; omega
    · exact hno ⟨k, hk1, by omega, hak⟩
  obtain ⟨htm1, hrk_pos, _, hdiv, _, hsq, hrk1, hrk2⟩ := dyadMul_spec hd2
  set P := d * dyadMul d
  have hPpos : 0 < P := Nat.mul_pos (by omega) htm1
  have hP_le : P ≤ 2 ^ (2 * m - 1) - 1 := by
    have hd2_lt : d ^ 2 < 2 ^ (2 * m) := by
      calc d ^ 2 < (2 ^ m) ^ 2 := Nat.pow_lt_pow_left hd_lt (by omega)
        _ = 2 ^ (2 * m) := by rw [← pow_mul, mul_comm]
    have h2p : 2 * P < 2 * 2 ^ (2 * m - 1) := by
      calc 2 * P ≤ d ^ 2 := hsq
        _ < 2 ^ (2 * m) := hd2_lt
        _ = 2 ^ ((2 * m - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (2 * m - 1) := pow_succ' 2 (2 * m - 1)
    omega
  have hfit : P ≤ thresh m - 1 := by
    have h1 : 5091 * 2 ^ (2 * m - 1) < 2 ^ (4 * m) :=
      calc 5091 * 2 ^ (2 * m - 1) < 2 ^ 13 * 2 ^ (2 * m - 1) :=
            Nat.mul_lt_mul_of_pos_right (by norm_num)
              (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
        _ = 2 ^ (2 * m + 12) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    unfold thresh; omega
  have hrk_le : dyadRank d ≤ m - 1 := by
    have hlt := card_divisors_lt_two_pow hPpos (by omega : P < thresh m)
    rw [hdiv] at hlt
    by_contra hgt
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : m ≤ dyadRank d); omega
  obtain ⟨hrk_m2, hpi_lt⟩ := dyad_prime_pump_obstruction hd2 (by omega) hprod hfit hrk_le havoid
  set k₀ := dyadRank d
  set X := (thresh m - 1) / P
  set t := 2 ^ (m - 2 - k₀) + k₀ - 1
  have hpi_ge : t + 1 ≤ ((Finset.Icc 1 X).filter Nat.Prime).card := by
    by_cases hsp : m = 10 ∧ k₀ = 3
    · obtain ⟨hm10, hk3⟩ := hsp
      have hX : 411 ≤ X := by
        have hP : P ≤ 2 ^ 19 - 1 := by simpa [hm10] using hP_le
        have hB : thresh m - 1 = 215971641 := by rw [hm10]; norm_num [thresh]
        dsimp [X]; rw [hB]
        exact le_trans (by norm_num : 411 ≤ 215971641 / (2 ^ 19 - 1))
          (Nat.div_le_div_left (by omega) hPpos)
      have ht34 : t = 34 := by dsimp [t]; rw [hm10, hk3]; norm_num
      rw [ht34]
      refine prime_count_ge_of_pow_lt (by omega) (lc_pow_lt_mono (k₀ := 205) (by omega)
        (by omega) ?_)
      have hpow_step : ∀ u v : ℕ, u ≠ 0 → 9 * u < 2 * v → (2 * 205) ^ u < 4 ^ v := by
        intro u v hu0 huv
        calc (2 * 205) ^ u < (2 ^ 9) ^ u := Nat.pow_lt_pow_left (by norm_num) hu0
          _ = 2 ^ (9 * u) := (pow_mul 2 9 u).symm
          _ < 2 ^ (2 * v) := Nat.pow_lt_pow_right Nat.one_lt_two huv
          _ = 4 ^ v := by rw [pow_mul]; rfl
      exact hpow_step 35 205 (by omega) (by omega)
    · have harith := cascade_dyadic_arith hm hrk_pos hrk_m2 hsp
      set r := if k₀ = 1 then 3 * m - 14 else if k₀ = 2 then (5 * m) / 2 - 14 else 2 * m - 13
      refine prime_count_ge_of_dyadic harith.1 ?_ harith.2
      have hbound_step : ∀ a b : ℕ, P ≤ 2 ^ b - 1 → a + b ≤ 4 * m - 13 →
          5091 * (2 ^ a * P + 1) ≤ 2 ^ (4 * m) := by
        intro a b hPb hab
        have ha1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
        have hb1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        have hlt' : 2 ^ a * P < 2 ^ a * 2 ^ b :=
          Nat.mul_lt_mul_of_pos_left (by omega : P < 2 ^ b) (by omega : 0 < 2 ^ a)
        calc 5091 * (2 ^ a * P + 1) ≤ 5091 * (2 ^ a * 2 ^ b) :=
              Nat.mul_le_mul_left 5091 (by omega)
          _ ≤ 2 ^ 13 * 2 ^ (4 * m - 13) := by
              rw [← pow_add]
              exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by omega) hab)
          _ = 2 ^ (4 * m) := by rw [← pow_add]; congr 1; omega
      have hmul_le : 5091 * (2 ^ (r + 1) * P + 1) ≤ 2 ^ (4 * m) := by
        by_cases h1 : k₀ = 1
        · exact hbound_step (r + 1) m (by have he := hrk1 h1; dsimp [P]; omega)
            (by dsimp [r]; simp [h1]; omega)
        · by_cases h2 : k₀ = 2
          · have hP2 : P ≤ 2 ^ ((3 * m + 1) / 2) - 1 := by
              by_contra hgt
              have hsqP : 2 ^ (2 * ((3 * m + 1) / 2)) ≤ P ^ 2 := by
                rw [mul_comm 2, pow_mul]; exact Nat.pow_le_pow_left (by omega) 2
              have hd3 : d ^ 3 < 2 ^ (3 * m) := by
                calc d ^ 3 < (2 ^ m) ^ 3 := Nat.pow_lt_pow_left hd_lt (by omega)
                  _ = 2 ^ (3 * m) := by rw [← pow_mul, mul_comm]
              have := lt_of_le_of_lt (hrk2 h2) hd3
              have := Nat.pow_le_pow_right (by omega : 0 < 2)
                (by omega : 3 * m ≤ 2 * ((3 * m + 1) / 2))
              omega
            exact hbound_step (r + 1) ((3 * m + 1) / 2) hP2 (by dsimp [r]; simp [h2]; omega)
          · exact hbound_step (r + 1) (2 * m - 1) hP_le (by dsimp [r]; simp [h1, h2]; omega)
      exact (Nat.le_div_iff_mul_le hPpos).mpr (by unfold thresh; omega)
  have : t + 1 = 2 ^ (m - 2 - k₀) + k₀ := by dsimp [t]; omega
  omega

/-! ## Resolution of Sycamore's natural prime ordering conjecture -/

/-- Main theorem (Sycamore's conjecture on OEIS A343327): from index `4` onward (after the first
occurrence `a 3 = 2`), the prime terms of OEIS A343327 appear in strictly increasing order. -/
theorem primes_strictly_increasing :
    ∀ i j : ℕ, 4 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j := by
  intro i j hi hij hpi hpj
  by_contra hge
  have hne : a i ≠ a j := fun heq => (Nat.ne_of_lt hij) (prime_term_unique hi (by omega) hpi heq)
  have hlt : a j < a i := by omega
  set p₁ := a j
  set p₂ := a i
  have hps := a_prefix_small
  by_cases hp1_small : p₁ < 11
  · have hp1_cases : p₁ = 2 ∨ p₁ = 3 ∨ p₁ = 5 ∨ p₁ = 7 := by
      have := hpj.two_le
      by_contra hc
      have : p₁ = 4 ∨ p₁ = 6 ∨ p₁ = 8 ∨ p₁ = 9 ∨ p₁ = 10 := by omega
      rcases this with h | h | h | h | h <;> (rw [h] at hpj; norm_num at hpj)
    have hj_cases : j = 4 ∨ j = 6 ∨ j = 14 ∨ j = 42 := by
      rcases hp1_cases with h | h | h | h
      · exact Or.inl (prime_term_unique (by omega) (by omega) hpj
          (h.trans hps.2.2.2.1.symm))
      · exact Or.inr (Or.inl (prime_term_unique (by omega) (by omega) hpj
          (h.trans hps.2.2.2.2.2.1.symm)))
      · exact Or.inr (Or.inr (Or.inl (prime_term_unique (by omega) (by omega) hpj
          (h.trans hps.2.2.2.2.2.2.2.2.1.symm))))
      · exact Or.inr (Or.inr (Or.inr (prime_term_unique (by omega) (by omega) hpj
          (h.trans hps.2.2.2.2.2.2.2.2.2.2.2.1.symm))))
    have hi_cases := prime_in_4_to_42 hi (by omega) hpi
    rcases hi_cases with rfl | rfl | rfl | rfl <;>
      rcases hj_cases with rfl | rfl | rfl | rfl <;>
      simp only [p₁, p₂, hps.2.2.2.1, hps.2.2.2.2.2.1, hps.2.2.2.2.2.2.2.2.1,
        hps.2.2.2.2.2.2.2.2.2.2.2.1] at hlt hij <;> omega
  · have hi_gt : 6 ≤ i := by
      by_contra hle
      have : i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl
      · have : p₂ = 2 := hps.2.2.2.1; omega
      · have : p₂ = 4 := hps.2.2.2.2.1; omega
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
    obtain ⟨hj_eq, hcj⟩ := prime_term_eq_dSeq (by omega) hpj
    have hd_v : dSeq v = p₁ := hj_eq.symm
    have hcnt_zero : cnt p₁ (i - 1) = 0 := by
      by_contra hnz
      obtain ⟨k, hk1, hki, hdk, hck, _⟩ :=
        exists_step_of_le_cnt (d := p₁) (t := 1) le_rfl (Nat.pos_of_ne_zero hnz)
      have hcv : cnt p₁ v = 1 := by rwa [hd_v] at hcj
      have := step_unique hk1 (by omega) hdk hd_v (hck.trans hcv.symm); omega
    have havoid : ∀ q : ℕ, q.Prime → ∀ k : ℕ, 1 ≤ k → k ≤ i - 1 → a k ≠ q ^ (p₁ - 1) := by
      intro q hq k hk1 hki hak
      have hdk : dSeq k = p₁ := by
        unfold dSeq; rw [hak, Nat.divisors_prime_pow hq, Finset.card_map, Finset.card_range]; omega
      have hpos : 1 ≤ cnt p₁ (i - 1) := by
        rw [← hdk]; exact le_trans (cnt_self_pos hk1) (cnt_mono _ hki)
      omega
    obtain ⟨hi_eq, _⟩ := prime_term_eq_dSeq (n := i - 1) (by omega)
      (by rwa [show i - 1 + 1 = i by omega])
    have hd_im1 : (a (i - 1)).divisors.card = p₂ := by
      unfold dSeq at hi_eq; rw [show i - 1 + 1 = i by omega] at hi_eq; exact hi_eq.symm
    obtain ⟨q, hqp, haim1⟩ :=
      eq_prime_pow_of_card_divisors_prime (a_pos (by omega)) hpi hd_im1
    have hrec : dSeq (i - 2) * cnt (dSeq (i - 2)) (i - 2) = q ^ (p₂ - 1) := by
      rw [← a_succ_eq (by omega), show i - 2 + 1 = i - 1 by omega, haim1]
    obtain ⟨r, hr1, _, hdr, hcr⟩ :=
      mul_eq_prime_pow hqp (dSeq_ge_two (by omega)) hrec
    by_cases hr_lt : r ≤ p₁ - 1
    · have hcap := cnt_prime_pow_lt_of_avoid (q := q) (m := p₁) (s := r) (u := i - 2)
        hqp.pos hr1 hr_lt (by rw [show i - 2 + 1 = i - 1 by omega]; exact havoid q hqp)
      rw [hdr] at hcr
      have := Nat.pow_le_pow_right hqp.pos (by omega : p₁ - 1 - r ≤ p₂ - 1 - r); omega
    · have hdiv_ge : 2 ^ p₁ ≤ (a (i - 2)).divisors.card :=
        calc 2 ^ p₁ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ q ^ r := Nat.pow_le_pow_left hqp.two_le r
          _ = (a (i - 2)).divisors.card := hdr.symm
      obtain ⟨k, hk1, hkl, hak⟩ := two_pow_occurs_before_threshold p₁ (i - 2) (by omega)
        (by omega) (thresh_le_of_two_pow_le (a_pos (by omega)) hdiv_ge)
      exact havoid 2 Nat.prime_two k hk1 (by omega) hak

/-! ## Unboundedness, existence of all primes, and effective two-sided bounds -/

private theorem seq_unbounded (M : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ M ≤ a n := by
  by_contra hno
  have hall : ∀ n : ℕ, 1 ≤ n → a n ≤ M := fun n hn => by
    by_contra hgt; exact hno ⟨n, hn, by omega⟩
  have hM1 : 1 ≤ M := by simpa [a_one] using hall 1 le_rfl
  let N : ℕ := M * M + 1
  have hcard : ∀ d ∈ Finset.Icc 1 M,
      ((Finset.Icc 1 N).filter fun k => dSeq k = d).card ≤ M := by
    intro d hd
    have hd1 := (Finset.mem_Icc.mp hd).1
    by_contra hgt
    obtain ⟨k, _, _, _, _, hak⟩ :=
      exists_step_of_le_cnt (by omega : 1 ≤ M + 1) (by unfold cnt; omega : M + 1 ≤ cnt d N)
    have := hall (k + 1) (by omega)
    have := Nat.le_mul_of_pos_left (M + 1) (by omega : 0 < d); omega
  have hpart : (Finset.Icc 1 N).card ≤
      ∑ d ∈ Finset.Icc 1 M, ((Finset.Icc 1 N).filter fun k => dSeq k = d).card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun k hk => Finset.mem_biUnion.mpr ⟨dSeq k, ?_, ?_⟩
      · have hk1 := (Finset.mem_Icc.mp hk).1
        refine Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr
          (by have := a_pos hk1; omega)⟩,
          le_trans (Nat.card_divisors_le_self (a k)) (hall k hk1)⟩
      · exact Finset.mem_filter.mpr ⟨hk, rfl⟩
    · intro d₁ _ d₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  have htot : N ≤ M * M :=
    calc N = (Finset.Icc 1 N).card := by simp
      _ ≤ ∑ d ∈ Finset.Icc 1 M, ((Finset.Icc 1 N).filter fun k => dSeq k = d).card := hpart
      _ ≤ ∑ _d ∈ Finset.Icc 1 M, M := Finset.sum_le_sum hcard
      _ = M * M := by simp
  dsimp [N] at htot; omega

private theorem exists_two_pow_term (e : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ a k = 2 ^ e := by
  by_cases he : e ≤ 8
  · obtain ⟨h1, ha, _⟩ := prefix_twoPow_first he; exact ⟨twoPowIdx e, h1, ha⟩
  · obtain ⟨n, hn1, hbig⟩ := seq_unbounded (thresh (e + 1))
    obtain ⟨k, hk1, _, hak⟩ := two_pow_occurs_before_threshold (e + 1) n (by omega) hn1 hbig
    simpa using ⟨k, hk1, hak⟩

/-- Every prime `p` occurs at a unique index `i ≥ 4` in OEIS A343327, namely `primeIndex p`. -/
theorem existsUnique_prime_occurrence (p : ℕ) (hp : p.Prime) :
    4 ≤ primeIndex p ∧ a (primeIndex p) = p ∧
      ∀ i : ℕ, 4 ≤ i → a i = p → i = primeIndex p := by
  have hex : ∃ i : ℕ, 4 ≤ i ∧ a i = p := by
    by_cases hp2 : p = 2
    · subst hp2; exact ⟨4, le_rfl, a_prefix_small.2.2.2.1⟩
    · have := hp.two_le
      obtain ⟨k, hk1, hak⟩ := exists_two_pow_term (p - 1)
      have hdk : dSeq k = p := by
        unfold dSeq
        rw [hak, Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]; omega
      obtain ⟨u, hu1, _, hdu, _, hau⟩ :=
        exists_step_of_le_cnt (d := p) (t := 1) le_rfl (by rw [← hdk]; exact cnt_self_pos hk1)
      have hu3 : 3 ≤ u := by
        by_contra hlt; have := (dSeq_eq_one_iff hu1).mpr (by omega); omega
      exact ⟨u + 1, by omega, by simpa using hau⟩
  have hmem : primeIndex p ∈ {i : ℕ | 4 ≤ i ∧ a i = p} := Nat.sInf_mem hex
  exact ⟨hmem.1, hmem.2, fun i hi hai =>
    prime_term_unique hi hmem.1 (hai.symm ▸ hp) (hai.trans hmem.2.symm)⟩

/-- Canonical order isomorphism between the prime occurrences `{i ≥ 4 : (a i).Prime}` and the
prime numbers: the `k`-th prime term of OEIS A343327 from index `4` onward equals the `k`-th
prime number. -/
theorem nth_prime_occurrence_eq_nth_prime (k : ℕ) :
    a (Nat.nth (fun i : ℕ => 4 ≤ i ∧ (a i).Prime) k) = Nat.nth Nat.Prime k := by
  let P : ℕ → Prop := fun i => 4 ≤ i ∧ (a i).Prime
  have hmono : StrictMonoOn primeIndex {p : ℕ | p.Prime} := by
    intro p₁ hp₁ p₂ hp₂ hlt
    obtain ⟨h4₁, ha₁, _⟩ := existsUnique_prime_occurrence p₁ hp₁
    obtain ⟨h4₂, ha₂, _⟩ := existsUnique_prime_occurrence p₂ hp₂
    by_contra hge
    by_cases heq : primeIndex p₁ = primeIndex p₂
    · rw [heq, ha₂] at ha₁; omega
    · have hrev := primes_strictly_increasing (primeIndex p₂) (primeIndex p₁)
        h4₂ (by omega) (ha₂.symm ▸ hp₂) (ha₁.symm ▸ hp₁)
      rw [ha₂, ha₁] at hrev; omega
  have hpm : (Nat.nth Nat.Prime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  let A : Finset ℕ := (Finset.range (Nat.nth Nat.Prime k)).filter Nat.Prime
  let B : Finset ℕ := (Finset.range (primeIndex (Nat.nth Nat.Prime k))).filter
    (fun i => 4 ≤ i ∧ (a i).Prime)
  have hbij : B = A.image primeIndex := by
    ext i; simp only [A, B, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hilt, h4, hpi⟩
      have hi_eq : primeIndex (a i) = i :=
        ((existsUnique_prime_occurrence (a i) hpi).2.2 i h4 rfl).symm
      refine ⟨a i, ⟨?_, hpi⟩, hi_eq⟩
      by_contra hge
      by_cases heq : a i = Nat.nth Nat.Prime k
      · rw [heq] at hi_eq; omega
      · have := hmono hpm hpi (by omega); omega
    · rintro ⟨q, ⟨hqlt, hqp⟩, rfl⟩
      obtain ⟨h4, ha, _⟩ := existsUnique_prime_occurrence q hqp
      exact ⟨hmono hqp hpm hqlt, h4, ha.symm ▸ hqp⟩
  have hcount : Nat.count P (primeIndex (Nat.nth Nat.Prime k)) = k := by
    classical
    have hinjA : Set.InjOn primeIndex (A : Set ℕ) := fun p₁ hp₁ p₂ hp₂ h =>
      hmono.injOn (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2 h
    have hcardB : B.card = k := by
      rw [hbij, Finset.card_image_of_injOn hinjA]
      dsimp [A]
      rw [← Nat.count_eq_card_filter_range]
      exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
    rw [Nat.count_eq_card_filter_range]
    have hfeq : (Finset.range (primeIndex (Nat.nth Nat.Prime k))).filter P = B := by
      ext x; simp [B, P]
    rw [hfeq, hcardB]
  obtain ⟨h4, ha, _⟩ := existsUnique_prime_occurrence _ hpm
  have hmemP : P (primeIndex (Nat.nth Nat.Prime k)) := ⟨h4, ha.symm ▸ hpm⟩
  have hnth : Nat.nth P k = primeIndex (Nat.nth Nat.Prime k) := by
    conv_lhs => rw [← hcount]
    exact Nat.nth_count hmemP
  rw [hnth]; exact ha

private theorem card_divisors_lt_two_mul {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hlt : n < k ^ 2) : n.divisors.card < 2 * k := by
  let lo : Finset ℕ := n.divisors.filter fun d => d < k
  let hi : Finset ℕ := n.divisors.filter fun d => k ≤ d
  have hsplit : n.divisors.card = lo.card + hi.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun d => d < k)]
    congr 2; ext d; simp [hi]
  have hlo : lo.card ≤ k - 1 := by
    calc lo.card ≤ (Finset.Icc 1 (k - 1)).card := Finset.card_le_card fun d hd => by
          have hdm := Finset.mem_filter.mp hd
          have := Nat.pos_of_mem_divisors hdm.1
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      _ = k - 1 := by simp
  have hhi : hi.card ≤ k - 1 := by
    have hsub : hi.image (fun d => n / d) ⊆ Finset.Icc 1 (k - 1) := by
      intro q hq
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
      have hdm := Finset.mem_filter.mp hd
      have hmul := Nat.mul_div_cancel' (Nat.mem_divisors.mp hdm.1).1
      have hqpos : 1 ≤ n / d := by
        by_contra hz; have h0 : n / d = 0 := Nat.eq_zero_of_not_pos hz
        rw [h0, mul_zero] at hmul; omega
      have hqlt : n / d < k := by
        by_contra hge
        have : k ^ 2 ≤ d * (n / d) := by rw [sq]; exact Nat.mul_le_mul hdm.2 (by omega)
        omega
      exact Finset.mem_Icc.mpr ⟨hqpos, by omega⟩
    have hinj : Set.InjOn (fun d => n / d) hi := by
      intro d₁ hd₁ d₂ hd₂ heq
      have hm₁ := Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
      have hm₂ := Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
      have hqpos : 0 < n / d₁ := by
        by_contra hz; have h0 : n / d₁ = 0 := Nat.eq_zero_of_not_pos hz
        rw [h0, mul_zero] at hm₁; omega
      have heq' : n / d₁ = n / d₂ := heq
      rw [← heq'] at hm₂
      exact Nat.mul_right_cancel hqpos (hm₁.trans hm₂.symm)
    calc hi.card = (hi.image fun d => n / d).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (k - 1)).card := Finset.card_le_card hsub
      _ = k - 1 := by simp
  omega

private theorem harmonic_dyadic_sum {m M : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ Finset.Icc 1 (2 ^ m - 1), M / d ≤ m * M := by
  induction m with
  | zero => omega
  | succ u ih =>
    by_cases hu : u = 0
    · subst hu; simp
    · have hsplit : Finset.Icc 1 (2 ^ (u + 1) - 1) =
          Finset.Icc 1 (2 ^ u - 1) ∪ Finset.Icc (2 ^ u) (2 ^ (u + 1) - 1) := by
        have : 1 ≤ 2 ^ u := Nat.one_le_two_pow
        have : 2 ^ (u + 1) = 2 * 2 ^ u := pow_succ' 2 u
        ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (2 ^ u - 1))
          (Finset.Icc (2 ^ u) (2 ^ (u + 1) - 1)) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => by
          simp only [Finset.mem_Icc] at h1 h2; omega
      have hpos : 0 < 2 ^ u := Nat.pos_of_ne_zero (pow_ne_zero u (by omega))
      have htail : ∑ d ∈ Finset.Icc (2 ^ u) (2 ^ (u + 1) - 1), M / d ≤ M :=
        calc ∑ d ∈ Finset.Icc (2 ^ u) (2 ^ (u + 1) - 1), M / d
            ≤ ∑ _d ∈ Finset.Icc (2 ^ u) (2 ^ (u + 1) - 1), M / 2 ^ u :=
              Finset.sum_le_sum fun d hd =>
                Nat.div_le_div_left (Finset.mem_Icc.mp hd).1 hpos
          _ = 2 ^ u * (M / 2 ^ u) := by
              simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
              congr 1; rw [pow_succ']; omega
          _ ≤ M := Nat.mul_div_le M (2 ^ u)
      rw [hsplit, Finset.sum_union hdisj, add_mul, one_mul]
      exact Nat.add_le_add (ih (by omega)) htail

/-- Composite flanking and explicit effective two-sided exponential bounds on `primeIndex p` for
every odd prime `p`: `a (primeIndex p - 1) = q ^ (p - 1)` for a prime `q`, `a (primeIndex p + 1)`
is an even composite integer, `2 ^ ((p - 3) / 2) < primeIndex p`, and for every prime `p ≥ 11`,
`primeIndex p ≤ p * 2 ^ (4 * p - 12)`. -/
theorem odd_prime_flanking_and_bounds (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (∃ q : ℕ, q.Prime ∧ a (primeIndex p - 1) = q ^ (p - 1)) ∧
      Even (a (primeIndex p + 1)) ∧ ¬ (a (primeIndex p + 1)).Prime ∧
      2 ^ ((p - 3) / 2) < primeIndex p ∧
      (11 ≤ p → primeIndex p ≤ p * 2 ^ (4 * p - 12)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨h4, hai, hunique⟩ := existsUnique_prime_occurrence p hp
  set idx := primeIndex p
  have hps := a_prefix_small
  have hidx6 : 6 ≤ idx := by
    by_contra hlt
    have : idx = 4 ∨ idx = 5 := by omega
    rcases this with h | h
    · rw [h, hps.2.2.2.1] at hai; omega
    · rw [h, hps.2.2.2.2.1] at hai; rw [← hai] at hp; norm_num at hp
  obtain ⟨heq_d, _⟩ := prime_term_eq_dSeq (n := idx - 1) (by omega)
    (by rw [show idx - 1 + 1 = idx by omega, hai]; exact hp)
  have hdim1 : (a (idx - 1)).divisors.card = p := by
    unfold dSeq at heq_d; rw [show idx - 1 + 1 = idx by omega, hai] at heq_d; exact heq_d.symm
  obtain ⟨q, hqp, hpred⟩ := eq_prime_pow_of_card_divisors_prime (a_pos (by omega)) hp hdim1
  have hsucc_eq : a (idx + 1) = 2 * cnt 2 idx := by
    have hd : dSeq idx = 2 := by unfold dSeq; rw [hai]; exact (dc_pr hp)
    rw [a_succ_eq (by omega), hd]
  have hcnt2 : 3 ≤ cnt 2 idx := by
    have hsub : ({3, 4, 6} : Finset ℕ) ⊆ (Finset.Icc 1 idx).filter (fun k => dSeq k = 2) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          by unfold dSeq; rw [hps.2.2.1]; exact dc_2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          by unfold dSeq; rw [hps.2.2.2.1]; exact dc_2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          by unfold dSeq; rw [hps.2.2.2.2.2.1]; exact dc_3⟩
    exact le_trans (by norm_num : 3 ≤ ({3, 4, 6} : Finset ℕ).card) (Finset.card_le_card hsub)
  have hsucc_even : Even (a (idx + 1)) := ⟨cnt 2 idx, by rw [hsucc_eq, two_mul]⟩
  have hsucc_not_prime : ¬ (a (idx + 1)).Prime := fun hsp => by
    have := (Nat.Prime.even_iff hsp).mp hsucc_even; omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hlow : 2 ^ ((p - 3) / 2) < idx := by
    set s := (p - 1) / 2
    have hge : 2 ^ (2 * s) ≤ a (idx - 1) := by
      rw [hpred, show p - 1 = 2 * s by omega]; exact Nat.pow_le_pow_left hqp.two_le (2 * s)
    have hex : ∃ j : ℕ, 1 ≤ j ∧ 2 ^ (2 * s) ≤ a j := ⟨idx - 1, by omega, hge⟩
    set n₀ := Nat.find hex
    have hn₀ : 1 ≤ n₀ ∧ 2 ^ (2 * s) ≤ a n₀ := Nat.find_spec hex
    have hn₀_le : n₀ ≤ idx - 1 := Nat.find_min' hex ⟨by omega, hge⟩
    have hn₀2 : 2 ≤ n₀ := by
      by_contra h1
      have h4' : 4 ≤ 2 ^ (2 * s) := le_trans (by norm_num : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by omega) (by omega))
      rw [show n₀ = 1 by omega, a_one] at hn₀; omega
    have hprev : a (n₀ - 1) < (2 ^ s) ^ 2 := by
      rw [← pow_mul, mul_comm]
      by_contra hge'; exact Nat.find_min hex (by omega : n₀ - 1 < n₀) ⟨by omega, by omega⟩
    have hd_lt := card_divisors_lt_two_mul (a_pos (by omega)) Nat.one_le_two_pow hprev
    have hrec : 2 ^ (2 * s) ≤ dSeq (n₀ - 1) * cnt (dSeq (n₀ - 1)) (n₀ - 1) := by
      have := hn₀.2; rwa [← show n₀ - 1 + 1 = n₀ by omega, a_succ_eq (by omega)] at this
    have hc_gt : 2 ^ (s - 1) < cnt (dSeq (n₀ - 1)) (n₀ - 1) := by
      by_contra hle
      have hmul : dSeq (n₀ - 1) * cnt (dSeq (n₀ - 1)) (n₀ - 1) < 2 ^ (2 * s) :=
        calc dSeq (n₀ - 1) * cnt (dSeq (n₀ - 1)) (n₀ - 1)
            ≤ dSeq (n₀ - 1) * 2 ^ (s - 1) := Nat.mul_le_mul_left _ (by omega)
          _ < (2 * 2 ^ s) * 2 ^ (s - 1) :=
              Nat.mul_lt_mul_of_pos_right hd_lt (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
          _ = 2 ^ (2 * s) := by rw [← pow_succ', ← pow_add]; congr 1; omega
      omega
    have := cnt_le_self (dSeq (n₀ - 1)) (n₀ - 1)
    rw [show (p - 3) / 2 = s - 1 by omega]; omega
  have hhigh : 11 ≤ p → idx ≤ p * 2 ^ (4 * p - 12) := by
    intro hp11
    set N := idx - 2
    set M := thresh p - 1
    have hall_lt : ∀ k : ℕ, 1 ≤ k → k ≤ N + 1 → a k ≤ M := by
      intro k hk1 hkN
      by_contra hgt
      have hge_th : thresh p ≤ a k := by have : M = thresh p - 1 := rfl; omega
      obtain ⟨j, hj1, hjk, haj⟩ :=
        two_pow_occurs_before_threshold p k (by omega) hk1 hge_th
      have hdj : dSeq j = p := by
        unfold dSeq; rw [haj, Nat.divisors_prime_pow Nat.prime_two, Finset.card_map,
          Finset.card_range]; omega
      obtain ⟨w, hw1, hwj, hdw, _, haw⟩ :=
        exists_step_of_le_cnt (d := p) (t := 1) le_rfl (by rw [← hdj]; exact cnt_self_pos hj1)
      have hw3 : 3 ≤ w := by
        by_contra hlt; have := (dSeq_eq_one_iff hw1).mpr (by omega); omega
      have := hunique (w + 1) (by omega) (by simpa using haw); omega
    have hfiber : ∀ d ∈ Finset.Icc 1 (2 ^ p - 1),
        ((Finset.Icc 1 N).filter fun k => dSeq k = d).card ≤ M / d := by
      intro d hd
      have hd1 := (Finset.mem_Icc.mp hd).1
      by_contra hgt
      have hge' : M / d + 1 ≤ cnt d N := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      obtain ⟨k, _, hkN, _, _, hak⟩ := exists_step_of_le_cnt (Nat.succ_pos _) hge'
      have hle' := hall_lt (k + 1) (by omega) (by omega)
      have hmul : M < d * (M / d + 1) := Nat.lt_mul_div_succ M (by omega : 0 < d)
      exact Nat.not_le.mpr hmul (hak ▸ hle')
    have hN_le : N ≤ p * M :=
      calc N = (Finset.Icc 1 N).card := by simp
        _ ≤ ∑ d ∈ Finset.Icc 1 (2 ^ p - 1),
              ((Finset.Icc 1 N).filter fun k => dSeq k = d).card := by
            rw [← Finset.card_biUnion]
            · refine Finset.card_le_card fun k hk => Finset.mem_biUnion.mpr ⟨dSeq k, ?_, ?_⟩
              · have hkm := Finset.mem_Icc.mp hk
                have hBm1 : 1 ≤ thresh p := by
                  unfold thresh; have : 1 ≤ 2 ^ (4 * p) := Nat.one_le_two_pow; omega
                have hlt := card_divisors_lt_two_pow (m := p) (a_pos hkm.1)
                  (by have := hall_lt k hkm.1 (by omega); have : M = thresh p - 1 := rfl; omega)
                exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr
                  (by have := a_pos hkm.1; omega)⟩, Nat.le_sub_one_of_lt hlt⟩
              · exact Finset.mem_filter.mpr ⟨hk, rfl⟩
            · intro d₁ _ d₂ _ hne
              exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
        _ ≤ ∑ d ∈ Finset.Icc 1 (2 ^ p - 1), M / d := Finset.sum_le_sum hfiber
        _ ≤ p * M := harmonic_dyadic_sum (by omega)
    have hM_le : M + 1 ≤ 2 ^ (4 * p - 12) := by
      dsimp [M, thresh]
      have hpow : 2 ^ (4 * p) = 4096 * 2 ^ (4 * p - 12) := by
        rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add]; congr 1; omega
      have hge : 16 ≤ 2 ^ (4 * p - 12) := le_trans (by norm_num : 16 ≤ 2 ^ 32)
        (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    calc idx = N + 2 := by omega
      _ ≤ p * M + p := by omega
      _ = p * (M + 1) := by ring
      _ ≤ p * 2 ^ (4 * p - 12) := Nat.mul_le_mul_left p hM_le
  exact ⟨⟨q, hqp, hpred⟩, hsucc_even, hsucc_not_prime, hlow, hhigh⟩

/-! ## Strict first-occurrence ordering of powers of two -/

/-- Every power of two `2 ^ e` occurs in OEIS A343327, `firstTwoPow e` is its least occurrence
index, and `firstTwoPow : ℕ → ℕ` is unconditionally strictly increasing on all of `ℕ`. -/
theorem firstTwoPow_spec_and_strictMono :
    (∀ e : ℕ, 1 ≤ firstTwoPow e ∧ a (firstTwoPow e) = 2 ^ e ∧
      ∀ k : ℕ, 1 ≤ k → k < firstTwoPow e → a k ≠ 2 ^ e) ∧
    StrictMono firstTwoPow := by
  have hspec : ∀ e : ℕ, 1 ≤ firstTwoPow e ∧ a (firstTwoPow e) = 2 ^ e ∧
      ∀ k : ℕ, 1 ≤ k → k < firstTwoPow e → a k ≠ 2 ^ e := fun e => by
    have hmem : firstTwoPow e ∈ {n : ℕ | 1 ≤ n ∧ a n = 2 ^ e} :=
      Nat.sInf_mem (exists_two_pow_term e)
    refine ⟨hmem.1, hmem.2, fun k hk1 hkl hak => ?_⟩
    have hmem' : k ∈ {n : ℕ | 1 ≤ n ∧ a n = 2 ^ e} := ⟨hk1, hak⟩
    exact Nat.not_lt.mpr (Nat.sInf_le hmem') hkl
  have hprefix_eq : ∀ e : ℕ, e ≤ 8 → firstTwoPow e = twoPowIdx e := by
    intro e he
    obtain ⟨h1, ha, hmin⟩ := prefix_twoPow_first he
    obtain ⟨hf1, hfa, hfmin⟩ := hspec e
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hmin _ hf1 hlt hfa
    · exact hfmin _ h1 hlt ha
  refine ⟨hspec, fun e₁ e₂ hlt => ?_⟩
  by_cases he1 : e₁ ≤ 8
  · rw [hprefix_eq e₁ he1]
    by_cases he2 : e₂ ≤ 8
    · rw [hprefix_eq e₂ he2]
      have hstep8 : ∀ u : ℕ, u < 8 → twoPowIdx u < twoPowIdx (u + 1) := fun u hu => by
        match u with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => norm_num [twoPowIdx]
        | k + 8 => omega
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      induction c with
      | zero => simpa using hstep8 e₁ (by omega)
      | succ v ih =>
        simpa [Nat.add_assoc] using
          lt_trans (ih (by omega) (by omega)) (hstep8 (e₁ + 1 + v) (by omega))
    · have hidx_le : twoPowIdx e₁ ≤ 141 := by
        match e₁ with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => norm_num [twoPowIdx]
        | k + 9 => omega
      have hgt141 : 141 < firstTwoPow e₂ := by
        by_contra hle
        obtain ⟨hf1, hfa, _⟩ := hspec e₂
        have := a_le_288_of_le_141 hf1 (by omega)
        have : 512 ≤ 2 ^ e₂ := le_trans (by norm_num : 512 ≤ 2 ^ 9)
          (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      omega
  · obtain ⟨hf1, hfa, _⟩ := hspec e₂
    set j := firstTwoPow e₂
    have hf4 : 4 ≤ j := by
      by_contra hle
      have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      have h1024 : 1024 ≤ 2 ^ e₂ := le_trans (by norm_num : 1024 ≤ 2 ^ 10)
        (Nat.pow_le_pow_right (by omega) (by omega))
      rcases hj123 with h | h | h
      · rw [h, a_one] at hfa; omega
      · rw [h, a_two] at hfa; omega
      · rw [h, a_three] at hfa; omega
    have hrec : dSeq (j - 1) * cnt (dSeq (j - 1)) (j - 1) = 2 ^ e₂ := by
      rw [← a_succ_eq (by omega), show j - 1 + 1 = j by omega, hfa]
    obtain ⟨r, hr1, _, hdr, hcr⟩ :=
      mul_eq_prime_pow Nat.prime_two (dSeq_ge_two (by omega)) hrec
    by_contra hge
    have havoid : ∀ k : ℕ, 1 ≤ k → k ≤ j - 1 → a k ≠ 2 ^ e₁ := fun k hk1 hkj =>
      (hspec e₁).2.2 k hk1 (by omega)
    by_cases hr_le : r ≤ e₁
    · have hcap := cnt_prime_pow_lt_of_avoid (q := 2) (m := e₁ + 1) (s := r) (u := j - 1)
        (by omega) hr1 (by omega) fun k hk1 hkj hak => by
          by_cases hkeq : k = j
          · rw [hkeq, hfa] at hak
            exact Nat.ne_of_gt (Nat.pow_lt_pow_right (a := 2) (by omega) hlt) hak
          · exact havoid k hk1 (by omega) hak
      rw [hdr] at hcr
      have := Nat.pow_lt_pow_right (a := 2) (by omega) (by omega : e₁ - r < e₂ - r)
      simp only [Nat.add_sub_cancel] at hcap; omega
    · have hgeB : thresh (e₁ + 1) ≤ a (j - 1) :=
        thresh_le_of_two_pow_le (a_pos (by omega))
          (by change 2 ^ (e₁ + 1) ≤ dSeq (j - 1); rw [hdr]
              exact Nat.pow_le_pow_right (by omega) (by omega))
      obtain ⟨k, hk1, hkj, hak⟩ :=
        two_pow_occurs_before_threshold (e₁ + 1) (j - 1) (by omega) (by omega) hgeB
      simp only [Nat.add_sub_cancel] at hak
      exact havoid k hk1 (by omega) hak

/-! ## Global divisor-count fibers, surjectivity, and exact multiplicity -/

private theorem exists_step_of_fiber_infinite {d : ℕ}
    (hinf : {n : ℕ | 1 ≤ n ∧ dSeq n = d}.Infinite) (t : ℕ) (ht : 1 ≤ t) :
    ∃ k : ℕ, 1 ≤ k ∧ dSeq k = d ∧ a (k + 1) = d * t := by
  obtain ⟨S, hSsub, hScard⟩ := hinf.exists_subset_card_eq t
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N : ℕ := S.max' ⟨j₀, hj₀⟩
  have hsub : S ⊆ (Finset.Icc 1 N).filter (fun k => dSeq k = d) := fun k hk =>
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hSsub hk).1, Finset.le_max' S k hk⟩,
      (hSsub hk).2⟩
  obtain ⟨k, hk1, _, hdk, _, hak⟩ :=
    exists_step_of_le_cnt ht (by rw [← hScard]; exact Finset.card_le_card hsub)
  exact ⟨k, hk1, hdk, hak⟩

/-- Every divisor-count fiber `{n ≥ 1 : d(a(n)) = d}` with `d ≥ 2` is infinite. -/
theorem divisor_count_fiber_infinite (d : ℕ) (hd : 2 ≤ d) :
    {n : ℕ | 1 ≤ n ∧ (a n).divisors.card = d}.Infinite := by
  have hinf2 : {n : ℕ | 1 ≤ n ∧ dSeq n = 2}.Infinite := by
    have hinj : Set.InjOn primeIndex {p : ℕ | p.Prime} := fun p₁ hp₁ p₂ hp₂ heq => by
      have h1 := (existsUnique_prime_occurrence p₁ hp₁).2.1
      have h2 := (existsUnique_prime_occurrence p₂ hp₂).2.1
      rw [heq, h2] at h1; exact h1.symm
    refine (Nat.infinite_setOfPred_prime.image hinj).mono ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h4, ha, _⟩ := existsUnique_prime_occurrence p hp
    exact ⟨by omega, by unfold dSeq; rw [ha]; exact (dc_pr hp)⟩
  by_cases hd2 : d = 2
  · subst hd2; exact hinf2
  · have hinf_odd : {p : ℕ | p.Prime ∧ 3 ≤ p}.Infinite := by
      refine (Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)).mono ?_
      intro p ⟨hp, hne⟩
      have : p ≠ 2 := by simpa using hne
      have := hp.two_le; exact ⟨hp, by omega⟩
    have hinf_qsq : ∀ q : ℕ, q.Prime → 3 ≤ q → {n : ℕ | 1 ≤ n ∧ dSeq n = q ^ 2}.Infinite := by
      intro q hqp hq3
      let val : ℕ → ℕ := fun w => 2 ^ (q - 1) * w ^ (q - 1)
      have hex_w : ∀ w : ℕ, w.Prime → 3 ≤ w →
          ∃ n : ℕ, 1 ≤ n ∧ a n = val w ∧ dSeq n = q ^ 2 := by
        intro w hwp hw3
        have ht1 : 1 ≤ 2 ^ (q - 2) * w ^ (q - 1) :=
          Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
            (Nat.pos_of_ne_zero (pow_ne_zero _ hwp.ne_zero))
        obtain ⟨k, _, _, hak⟩ := exists_step_of_fiber_infinite hinf2 _ ht1
        have hval : a (k + 1) = val w := by
          rw [hak]; dsimp [val]; rw [← mul_assoc, ← pow_succ', show q - 2 + 1 = q - 1 by omega]
        have hcop : Nat.Coprime (2 ^ (q - 1)) (w ^ (q - 1)) :=
          Nat.Coprime.pow (q - 1) (q - 1) ((Nat.prime_two.coprime_iff_not_dvd).mpr fun hdvd => by
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hwp).mp hdvd; omega)
        have hdn : dSeq (k + 1) = q ^ 2 := by
          unfold dSeq; rw [hval]; dsimp [val]
          have h2c : (2 ^ (q - 1)).divisors.card = q := dc_pp Nat.prime_two (by omega)
          have hwc : (w ^ (q - 1)).divisors.card = q := dc_pp hwp (by omega)
          rw [hcop.card_divisors_mul, h2c, hwc, sq]
        exact ⟨k + 1, by omega, hval, hdn⟩
      let idxW : ℕ → ℕ := fun w => sInf {n : ℕ | 1 ≤ n ∧ a n = val w ∧ dSeq n = q ^ 2}
      have hinj : Set.InjOn idxW {w : ℕ | w.Prime ∧ 3 ≤ w} := by
        intro w₁ hw₁ w₂ hw₂ heq
        have hm₁ := Nat.sInf_mem (hex_w w₁ hw₁.1 hw₁.2)
        have hm₂ := Nat.sInf_mem (hex_w w₂ hw₂.1 hw₂.2)
        have ha₂ : a (idxW w₁) = val w₂ := by rw [heq]; exact hm₂.2.1
        have hpeq : w₁ ^ (q - 1) = w₂ ^ (q - 1) :=
          Nat.mul_left_cancel (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
            (hm₁.2.1.symm.trans ha₂)
        have hdvd : w₁ ∣ w₂ ^ (q - 1) := by rw [← hpeq]; exact dvd_pow_self w₁ (by omega)
        exact (Nat.prime_dvd_prime_iff_eq hw₁.1 hw₂.1).mp (hw₁.1.dvd_of_dvd_pow hdvd)
      refine (hinf_odd.image hinj).mono ?_
      rintro _ ⟨w, hw, rfl⟩
      have hm := Nat.sInf_mem (hex_w w hw.1 hw.2); exact ⟨hm.1, hm.2.2⟩
    have hex_q : ∀ q : ℕ, q.Prime → 3 ≤ q →
        ∃ n : ℕ, 1 ≤ n ∧ a n = q ^ (d - 1) ∧ dSeq n = d := by
      intro q hqp hq3
      obtain ⟨k, _, _, hak⟩ :=
        exists_step_of_fiber_infinite (hinf_qsq q hqp hq3) (q ^ (d - 3))
          (Nat.one_le_pow _ _ hqp.pos)
      have hval : a (k + 1) = q ^ (d - 1) := by
        rw [hak, ← pow_add, show 2 + (d - 3) = d - 1 by omega]
      have hdn : dSeq (k + 1) = d := by
        unfold dSeq; rw [hval, Nat.divisors_prime_pow hqp, Finset.card_map, Finset.card_range]
        omega
      exact ⟨k + 1, by omega, hval, hdn⟩
    let idxQ : ℕ → ℕ := fun q => sInf {n : ℕ | 1 ≤ n ∧ a n = q ^ (d - 1) ∧ dSeq n = d}
    have hinj : Set.InjOn idxQ {q : ℕ | q.Prime ∧ 3 ≤ q} := by
      intro q₁ hq₁ q₂ hq₂ heq
      have hm₁ := Nat.sInf_mem (hex_q q₁ hq₁.1 hq₁.2)
      have hm₂ := Nat.sInf_mem (hex_q q₂ hq₂.1 hq₂.2)
      have ha₂ : a (idxQ q₁) = q₂ ^ (d - 1) := by rw [heq]; exact hm₂.2.1
      have hpeq : q₁ ^ (d - 1) = q₂ ^ (d - 1) := hm₁.2.1.symm.trans ha₂
      have hdvd : q₁ ∣ q₂ ^ (d - 1) := by rw [← hpeq]; exact dvd_pow_self q₁ (by omega)
      exact (Nat.prime_dvd_prime_iff_eq hq₁.1 hq₂.1).mp (hq₁.1.dvd_of_dvd_pow hdvd)
    refine (hinf_odd.image hinj).mono ?_
    rintro _ ⟨q, hq, rfl⟩
    have hm := Nat.sInf_mem (hex_q q hq.1 hq.2); exact ⟨hm.1, hm.2.2⟩

/-- Global surjectivity: every positive integer appears at least once in OEIS A343327. -/
theorem surjective_pos (m : ℕ) (hm : 1 ≤ m) : ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  by_cases hm1 : m = 1
  · subst hm1; exact ⟨1, le_rfl, rfl⟩
  · obtain ⟨k, _, _, hak⟩ :=
      exists_step_of_fiber_infinite (divisor_count_fiber_infinite m (by omega)) 1 le_rfl
    exact ⟨k + 1, by omega, by simpa using hak⟩

/-- Exact closed-form multiplicity law for OEIS A343327: `1` and `2` each occur twice (at
`{1, 2}` and `{3, 4}` respectively), whereas every integer `m ≥ 3` occurs with finite multiplicity
`d(m) - 1`. -/
theorem multiplicity_eq (m : ℕ) (hm : 1 ≤ m) :
    {n : ℕ | 1 ≤ n ∧ a n = m}.ncard = if m ≤ 2 then 2 else m.divisors.card - 1 := by
  by_cases hm2 : m ≤ 2
  · rw [if_pos hm2]
    have : m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl
    · have hset : {n : ℕ | 1 ≤ n ∧ a n = 1} = ({1, 2} : Finset ℕ) := by
        ext n; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hn1, han⟩
          by_cases h3 : 3 ≤ n
          · have := a_ge_two h3; omega
          · omega
        · rintro (rfl | rfl) <;> exact ⟨by omega, rfl⟩
      rw [hset, Set.ncard_coe_finset]; norm_num
    · have hset : {n : ℕ | 1 ≤ n ∧ a n = 2} = ({3, 4} : Finset ℕ) := by
        ext n; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hn1, han⟩
          by_cases h4 : 4 ≤ n
          · exact Or.inr (prime_term_unique h4 le_rfl (han.symm ▸ Nat.prime_two)
              (han.trans a_prefix_small.2.2.2.1.symm))
          · have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
            rcases this with rfl | rfl | rfl
            · simp [a_one] at han
            · simp [a_two] at han
            · exact Or.inl rfl
        · rintro (rfl | rfl)
          · exact ⟨by omega, a_three⟩
          · exact ⟨by omega, a_prefix_small.2.2.2.1⟩
      rw [hset, Set.ncard_coe_finset]; norm_num
  · rw [if_neg hm2]
    let D : Finset ℕ := m.divisors.erase 1
    have hcardD : D.card = m.divisors.card - 1 :=
      Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr (by omega))
    have hex_d : ∀ d ∈ D, ∃ n : ℕ, 4 ≤ n ∧ dSeq (n - 1) = d ∧ a n = m := by
      intro d hd
      have hdm : d ∈ m.divisors := Finset.mem_of_mem_erase hd
      have hd1 : d ≠ 1 := Finset.ne_of_mem_erase hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hdm
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hdm).1
      have hq1 : 1 ≤ m / d := by
        have hmul := Nat.mul_div_cancel' hdvd
        by_contra hz; have h0 : m / d = 0 := Nat.eq_zero_of_not_pos hz
        rw [h0, mul_zero] at hmul; omega
      obtain ⟨k, hk1, hdk, hak⟩ :=
        exists_step_of_fiber_infinite (divisor_count_fiber_infinite d (by omega)) (m / d) hq1
      have hk3 : 3 ≤ k := by
        by_contra hlt; have := (dSeq_eq_one_iff hk1).mpr (by omega); omega
      exact ⟨k + 1, by omega, hdk, by rwa [Nat.mul_div_cancel' hdvd] at hak⟩
    let phi : ℕ → ℕ := fun d => sInf {n : ℕ | 4 ≤ n ∧ dSeq (n - 1) = d ∧ a n = m}
    have hphi : ∀ d ∈ D, 4 ≤ phi d ∧ dSeq (phi d - 1) = d ∧ a (phi d) = m :=
      fun d hd => Nat.sInf_mem (hex_d d hd)
    have hset : {n : ℕ | 1 ≤ n ∧ a n = m} = (D.image phi : Finset ℕ) := by
      ext n; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨hn1, han⟩
        have hn4 : 4 ≤ n := by
          by_contra hlt
          have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
          rcases this with rfl | rfl | rfl
          · rw [a_one] at han; omega
          · rw [a_two] at han; omega
          · rw [a_three] at han; omega
        set d := dSeq (n - 1)
        have hd2 : 2 ≤ d := dSeq_ge_two (by omega)
        have hrec : d * cnt d (n - 1) = m := by
          rw [← a_succ_eq (by omega), show n - 1 + 1 = n by omega, han]
        have hdD : d ∈ D := Finset.mem_erase.mpr
          ⟨by omega, Nat.mem_divisors.mpr ⟨⟨cnt d (n - 1), hrec.symm⟩, by omega⟩⟩
        obtain ⟨hp4, hpd, hpa⟩ := hphi d hdD
        have hrec' : d * cnt d (phi d - 1) = m := by
          calc d * cnt d (phi d - 1)
              = dSeq (phi d - 1) * cnt (dSeq (phi d - 1)) (phi d - 1) := by rw [hpd]
            _ = a (phi d) := by rw [← a_succ_eq (by omega), show phi d - 1 + 1 = phi d by omega]
            _ = m := hpa
        have hkeq := step_unique (by omega) (by omega) hpd rfl
          (Nat.mul_left_cancel (by omega) (hrec'.trans hrec.symm))
        exact ⟨d, hdD, by omega⟩
      · rintro ⟨d, hdD, rfl⟩
        obtain ⟨hp4, _, hpa⟩ := hphi d hdD; exact ⟨by omega, hpa⟩
    have hinj : Set.InjOn phi D := fun d₁ hd₁ d₂ hd₂ heq => by
      have h1 := (hphi d₁ hd₁).2.1
      have h2 := (hphi d₂ hd₂).2.1
      rw [heq] at h1; exact h1.symm.trans h2
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, hcardD]

/-! ## Sycamore's predecessor law `a (primeIndex p - 1) = 2 ^ (p - 1)` -/

private theorem two_pow_le_five_pow {a : ℕ} (ha : 1 ≤ a) :
    2 ^ ((23 * a) / 10 - 1) ≤ 5 ^ a := by
  set q := a / 10
  set r := a % 10
  have ha_eq : a = 10 * q + r := by omega
  by_cases hr0 : r = 0
  · calc 2 ^ ((23 * a) / 10 - 1) ≤ 2 ^ (23 * q) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (2 ^ 23) ^ q := pow_mul 2 23 q
      _ ≤ (5 ^ 10) ^ q := Nat.pow_le_pow_left (by norm_num) q
      _ = 5 ^ a := by rw [← pow_mul, ha_eq, hr0, add_zero]
  · have hr_bound : 2 ^ ((23 * r) / 10 - 1) ≤ 5 ^ r := by
      have : r < 10 := Nat.mod_lt a (by omega)
      match r with
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => norm_num
      | 0 => exact absurd rfl hr0
      | k + 10 => omega
    rw [show (23 * a) / 10 - 1 = 23 * q + ((23 * r) / 10 - 1) by omega,
      pow_add, ha_eq, pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num : 2 ^ 23 ≤ 5 ^ 10) q) hr_bound

private theorem two_pow_le_three_pow {a : ℕ} (ha : 1 ≤ a) :
    2 ^ ((11 * a) / 7 - 1) ≤ 3 ^ a := by
  set q := a / 7
  set r := a % 7
  have ha_eq : a = 7 * q + r := by omega
  by_cases hr0 : r = 0
  · calc 2 ^ ((11 * a) / 7 - 1) ≤ 2 ^ (11 * q) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (2 ^ 11) ^ q := pow_mul 2 11 q
      _ ≤ (3 ^ 7) ^ q := Nat.pow_le_pow_left (by norm_num) q
      _ = 3 ^ a := by rw [← pow_mul, ha_eq, hr0, add_zero]
  · have hr_bound : 2 ^ ((11 * r) / 7 - 1) ≤ 3 ^ r := by
      have : r < 7 := Nat.mod_lt a (by omega)
      match r with
      | 1 | 2 | 3 | 4 | 5 | 6 => norm_num
      | 0 => exact absurd rfl hr0
      | k + 7 => omega
    rw [show (11 * a) / 7 - 1 = 11 * q + ((11 * r) / 7 - 1) by omega,
      pow_add, ha_eq, pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num : 2 ^ 11 ≤ 3 ^ 7) q) hr_bound

private theorem add_one_lt_two_pow_of_ge {r c : ℕ} (hc : 7 ≤ c) (hrc : r ≤ 16 * c) :
    r + 1 < 2 ^ c := by
  set u := c - 7
  have hu : 16 * u + 113 < 2 ^ (u + 7) := by
    induction u with
    | zero => norm_num
    | succ v ih => rw [show v + 1 + 7 = (v + 7) + 1 by omega, pow_succ]; omega
  exact lt_of_le_of_lt (by omega : r + 1 ≤ 16 * u + 113)
    (by simpa [show u + 7 = c by omega] using hu)

/-- For every prime `p ≥ 59`, no prime power `q ^ (p - 1)` with `q ≥ 5` can precede the first
occurrence of `2 ^ (p - 1)`; hence `a (primeIndex p - 1)` equals `2 ^ (p - 1)` or
`3 ^ (p - 1)`. -/
theorem prime_predecessor_two_or_three_pow (p : ℕ) (hp : p.Prime) (hp59 : 59 ≤ p) :
    a (primeIndex p - 1) = 2 ^ (p - 1) ∨ a (primeIndex p - 1) = 3 ^ (p - 1) := by
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  obtain ⟨⟨q, hqp, hpred⟩, _, _, _, _⟩ := odd_prime_flanking_and_bounds p hp hp2
  by_cases hq2 : q = 2
  · exact Or.inl (by rwa [hq2] at hpred)
  · by_cases hq3 : q = 3
    · exact Or.inr (by rwa [hq3] at hpred)
    · exfalso
      have hq5 : 5 ≤ q := by
        have := hqp.two_le
        by_contra hlt; rw [show q = 4 by omega] at hqp; norm_num at hqp
      obtain ⟨h4, _, hunique⟩ := existsUnique_prime_occurrence p hp
      set idx := primeIndex p
      have havoid_idx : ∀ k : ℕ, 1 ≤ k → k < idx - 1 → a k ≠ 2 ^ (p - 1) := by
        intro k hk1 hkl hak
        have hdk : dSeq k = p := by
          unfold dSeq; rw [hak, Nat.divisors_prime_pow Nat.prime_two, Finset.card_map,
            Finset.card_range]; omega
        obtain ⟨w, hw1, hwk, hdw, _, haw⟩ :=
          exists_step_of_le_cnt (d := p) (t := 1) le_rfl (by rw [← hdk]; exact cnt_self_pos hk1)
        have hw3 : 3 ≤ w := by
          by_contra hlt; have := (dSeq_eq_one_iff hw1).mpr (by omega); omega
        have := hunique (w + 1) (by omega) (by simpa using haw); omega
      set m := (p - 1) / 2
      have hp_eq : p - 1 = 2 * m := by omega
      have hge5 : 5 ^ (2 * m) ≤ a (idx - 1) := by
        rw [hpred, hp_eq]; exact Nat.pow_le_pow_left hq5 (2 * m)
      have hex : ∃ j : ℕ, 1 ≤ j ∧ 5 ^ (2 * m) ≤ a j := ⟨idx - 1, by omega, hge5⟩
      set n₀ := Nat.find hex
      have hn₀ : 1 ≤ n₀ ∧ 5 ^ (2 * m) ≤ a n₀ := Nat.find_spec hex
      have hn₀_le : n₀ ≤ idx - 1 := Nat.find_min' hex ⟨by omega, hge5⟩
      by_cases hgeB : thresh p ≤ a n₀
      · obtain ⟨k, hk1, hkn, hak⟩ :=
          two_pow_occurs_before_threshold p n₀ (by omega) hn₀.1 hgeB
        exact havoid_idx k hk1 (by omega) hak
      · have hn₀4 : 4 ≤ n₀ := by
          by_contra hlt
          have hn123 : n₀ = 1 ∨ n₀ = 2 ∨ n₀ = 3 := by omega
          have h25 : 25 ≤ 5 ^ (2 * m) := le_trans (by norm_num : 25 ≤ 5 ^ 2)
            (Nat.pow_le_pow_right (by omega) (by omega))
          rcases hn123 with h | h | h
          · rw [h, a_one] at hn₀; omega
          · rw [h, a_two] at hn₀; omega
          · rw [h, a_three] at hn₀; omega
        set u := n₀ - 1
        have hau_lt : a u < 5 ^ (2 * m) := by
          by_contra hge; exact Nat.find_min hex (by omega : u < n₀) ⟨by omega, by omega⟩
        set d := dSeq u
        have hd2 : 2 ≤ d := dSeq_ge_two (by omega)
        have hd4 : d ^ 4 < 5091 * 5 ^ (2 * m) :=
          lt_of_le_of_lt (card_divisors_pow_four_le (a_pos (by omega)))
            (Nat.mul_lt_mul_of_pos_left hau_lt (by omega))
        have h5lt2 : 5091 * 5 ^ (2 * m) < 2 ^ (4 * p) := by
          calc 5091 * 5 ^ (2 * m) = 5091 * 25 ^ m := by rw [pow_mul]; norm_num
            _ < 2 ^ 13 * 32 ^ m :=
                Nat.mul_lt_mul'' (by norm_num) (Nat.pow_lt_pow_left (by norm_num) (by omega))
            _ = 2 ^ (5 * m + 13) := by
                rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_add, add_comm]
            _ ≤ 2 ^ (4 * p) := Nat.pow_le_pow_right (by omega) (by omega)
        obtain ⟨htm1, _, _, hdiv, _, hsq, hk1_eq, hk2_le⟩ := dyadMul_spec hd2
        set P := d * dyadMul d
        have hPpos : 0 < P := Nat.mul_pos (by omega) htm1
        have hP_bound : P < 36 * 5 ^ m := by
          have hd2_lt : d ^ 2 < 72 * 5 ^ m := by
            by_contra hge
            have h1 : (72 * 5 ^ m) ^ 2 ≤ d ^ 4 := by
              rw [show d ^ 4 = (d ^ 2) ^ 2 by rw [← pow_mul]]
              exact Nat.pow_le_pow_left (by omega) 2
            have h2 : (72 * 5 ^ m) ^ 2 = 5184 * 5 ^ (2 * m) := by
              rw [mul_pow, ← pow_mul, mul_comm m 2]; norm_num
            omega
          omega
        have h37 : 37 ≤ 5 ^ m := le_trans (by norm_num : 37 ≤ 5 ^ 3)
          (Nat.pow_le_pow_right (by omega) (by omega))
        have hfit : P ≤ 5 ^ (2 * m) - 1 := by
          have := Nat.mul_lt_mul_of_pos_right (by omega : 36 < 5 ^ m) (by omega : 0 < 5 ^ m)
          rw [← pow_add, ← two_mul] at this; omega
        have hrk_le : dyadRank d ≤ p - 1 := by
          have h5B : 5 ^ (2 * m) ≤ thresh p := by unfold thresh; omega
          have hlt := card_divisors_lt_two_pow hPpos (by omega : P < thresh p)
          rw [hdiv] at hlt
          by_contra hgt
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : p ≤ dyadRank d); omega
        have hprod : 5 ^ (2 * m) ≤ d * cnt d u := by
          have := hn₀.2; rwa [← show u + 1 = n₀ by omega, a_succ_eq (by omega)] at this
        have havoid : ∀ k : ℕ, 1 ≤ k → k ≤ u + 1 → a k ≠ 2 ^ (p - 1) := by
          intro k hk1 hku hak
          by_cases hkn : k = u + 1
          · rw [hkn, show u + 1 = n₀ by omega, hp_eq] at hak
            have := Nat.pow_lt_pow_left (by omega : 2 < 5) (by omega : 2 * m ≠ 0); omega
          · exact havoid_idx k hk1 (by omega) hak
        obtain ⟨hrk_p2, hpi_lt⟩ :=
          dyad_prime_pump_obstruction hd2 (by omega) hprod hfit hrk_le havoid
        set k₀ := dyadRank d
        set X := (5 ^ (2 * m) - 1) / P
        set t := 2 ^ (p - 2 - k₀) + k₀ - 1
        have ht_eq : t + 1 = 2 ^ (p - 2 - k₀) + k₀ := by dsimp [t]; omega
        have hpi_ge : t + 1 ≤ ((Finset.Icc 1 X).filter Nat.Prime).card := by
          by_cases h1 : k₀ = 1
          · set r := (69 * m) / 20 - 6
            have hX : 2 ^ (r + 1) ≤ X := by
              refine (Nat.le_div_iff_mul_le hPpos).mpr ?_
              have h2p : 2 ^ (r + 1) * P + 1 ≤ 2 ^ (r + 2) * d := by
                have he := hk1_eq h1; rw [show P = d from he]
                have h1d : 1 ≤ 2 ^ (r + 1) * d :=
                  Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))) (by omega)
                calc 2 ^ (r + 1) * d + 1 ≤ 2 * (2 ^ (r + 1) * d) := by omega
                  _ = 2 ^ (r + 2) * d := by
                      rw [← mul_assoc, ← pow_succ', show r + 1 + 1 = r + 2 by omega]
              have h4le : (2 ^ (r + 1) * P + 1) ^ 4 ≤ (5 ^ (2 * m)) ^ 4 :=
                calc (2 ^ (r + 1) * P + 1) ^ 4 ≤ (2 ^ (r + 2) * d) ^ 4 :=
                      Nat.pow_le_pow_left h2p 4
                  _ ≤ 2 ^ (4 * (r + 2)) * (5091 * 5 ^ (2 * m)) := by
                      rw [mul_pow, ← pow_mul, mul_comm (r + 2) 4]
                      exact Nat.mul_le_mul_left _ (le_of_lt hd4)
                  _ ≤ 2 ^ (4 * r + 21) * 5 ^ (2 * m) := by
                      rw [← mul_assoc]; refine Nat.mul_le_mul_right _ ?_
                      rw [show 4 * r + 21 = 4 * (r + 2) + 13 by omega, pow_add]
                      exact Nat.mul_le_mul_left _ (by norm_num)
                  _ ≤ 5 ^ (6 * m) * 5 ^ (2 * m) := Nat.mul_le_mul_right _
                      (le_trans (Nat.pow_le_pow_right (by omega) (by omega))
                        (two_pow_le_five_pow (by omega)))
                  _ = (5 ^ (2 * m)) ^ 4 := by rw [← pow_add, ← pow_mul]; congr 1; omega
              by_contra hgt
              have := Nat.pow_lt_pow_left (by omega : 5 ^ (2 * m) < 2 ^ (r + 1) * P + 1)
                (by omega : 4 ≠ 0); omega
            have ht_lt : t + 1 < 2 ^ (p - 2) := by
              rw [ht_eq, h1]
              have : 1 < 2 ^ (p - 3) := Nat.one_lt_pow (by omega) (by omega)
              calc 2 ^ (p - 3) + 1 < 2 ^ (p - 3) + 2 ^ (p - 3) := by omega
                _ = 2 ^ (p - 2) := by rw [← mul_two, ← pow_succ, show p - 3 + 1 = p - 2 by omega]
            have hr_lt : r + 1 < 2 ^ (r + 1 - (p - 2)) :=
              add_one_lt_two_pow_of_ge (by omega) (by omega)
            refine prime_count_ge_of_dyadic
              (le_trans (le_of_lt ht_lt) (Nat.pow_le_pow_right (by omega) (by omega))) hX ?_
            calc (r + 1) * (t + 1) < 2 ^ (r + 1 - (p - 2)) * 2 ^ (p - 2) :=
                  Nat.mul_lt_mul'' hr_lt ht_lt
              _ = 2 ^ (r + 1) := by rw [← pow_add]; congr 1; omega
          · by_cases h2 : k₀ = 2
            · set r := (115 * m) / 40 - 7
              have hX : 2 ^ (r + 1) ≤ X := by
                refine (Nat.le_div_iff_mul_le hPpos).mpr ?_
                have h2p : 2 ^ (r + 1) * P + 1 ≤ 2 ^ (r + 2) * P := by
                  have h1P : 1 ≤ 2 ^ (r + 1) * P :=
                    Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))) hPpos
                  calc 2 ^ (r + 1) * P + 1 ≤ 2 * (2 ^ (r + 1) * P) := by omega
                    _ = 2 ^ (r + 2) * P := by
                        rw [← mul_assoc, ← pow_succ', show r + 1 + 1 = r + 2 by omega]
                have hP8 : P ^ 8 ≤ 5091 ^ 3 * 5 ^ (6 * m) :=
                  calc P ^ 8 = (P ^ 2) ^ 4 := by rw [← pow_mul]
                    _ ≤ (d ^ 3) ^ 4 := Nat.pow_le_pow_left (hk2_le h2) 4
                    _ = (d ^ 4) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm 3 4]
                    _ ≤ (5091 * 5 ^ (2 * m)) ^ 3 := Nat.pow_le_pow_left (le_of_lt hd4) 3
                    _ = 5091 ^ 3 * 5 ^ (6 * m) := by
                        rw [mul_pow, ← pow_mul]; congr 2; ring
                have h8le : (2 ^ (r + 1) * P + 1) ^ 8 ≤ (5 ^ (2 * m)) ^ 8 :=
                  calc (2 ^ (r + 1) * P + 1) ^ 8 ≤ (2 ^ (r + 2) * P) ^ 8 :=
                        Nat.pow_le_pow_left h2p 8
                    _ ≤ 2 ^ (8 * (r + 2)) * (5091 ^ 3 * 5 ^ (6 * m)) := by
                        rw [mul_pow, ← pow_mul, mul_comm (r + 2) 8]
                        exact Nat.mul_le_mul_left _ hP8
                    _ ≤ 2 ^ (8 * r + 53) * 5 ^ (6 * m) := by
                        rw [← mul_assoc]; refine Nat.mul_le_mul_right _ ?_
                        rw [show 8 * r + 53 = 8 * (r + 2) + 37 by omega, pow_add]
                        exact Nat.mul_le_mul_left _ (by norm_num)
                    _ ≤ 5 ^ (10 * m) * 5 ^ (6 * m) := Nat.mul_le_mul_right _
                        (le_trans (Nat.pow_le_pow_right (by omega) (by omega))
                          (two_pow_le_five_pow (by omega)))
                    _ = (5 ^ (2 * m)) ^ 8 := by rw [← pow_add, ← pow_mul]; congr 1; omega
                by_contra hgt
                have := Nat.pow_lt_pow_left (by omega : 5 ^ (2 * m) < 2 ^ (r + 1) * P + 1)
                  (by omega : 8 ≠ 0); omega
              have ht_lt : t + 1 < 2 ^ (p - 3) := by
                rw [ht_eq, h2]
                have : 2 < 2 ^ (p - 4) := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 6)
                  (Nat.pow_le_pow_right (by omega) (by omega))
                calc 2 ^ (p - 4) + 2 < 2 ^ (p - 4) + 2 ^ (p - 4) := by omega
                  _ = 2 ^ (p - 3) := by rw [← mul_two, ← pow_succ, show p - 4 + 1 = p - 3 by omega]
              have hr_lt : r + 1 < 2 ^ (r + 1 - (p - 3)) :=
                add_one_lt_two_pow_of_ge (by omega) (by omega)
              refine prime_count_ge_of_dyadic
                (le_trans (le_of_lt ht_lt) (Nat.pow_le_pow_right (by omega) (by omega))) hX ?_
              calc (r + 1) * (t + 1) < 2 ^ (r + 1 - (p - 3)) * 2 ^ (p - 3) :=
                    Nat.mul_lt_mul'' hr_lt ht_lt
                _ = 2 ^ (r + 1) := by rw [← pow_add]; congr 1; omega
            · have hkp_lt : k₀ < 2 ^ (p - 5) := lt_of_le_of_lt (by omega : k₀ ≤ p)
                (lt_of_lt_of_le (by omega : p < p + 1)
                  (le_of_lt (add_one_lt_two_pow_of_ge (by omega) (by omega))))
              have ht_lt : t + 1 < 2 ^ (p - 4) := by
                rw [ht_eq]
                have := Nat.pow_le_pow_right (by omega : 0 < 2)
                  (by omega : p - 2 - k₀ ≤ p - 5)
                rw [show p - 4 = (p - 5) + 1 by omega, pow_succ]; omega
              have hrun : ∀ r : ℕ, 72 * (2 ^ r + 1) ≤ 5 ^ m → p + 2 ≤ r →
                  r ≤ 16 * (r + 1 - (p - 4)) →
                  t + 1 ≤ ((Finset.Icc 1 X).filter Nat.Prime).card := by
                intro r h72 hpr hrr
                have hX : 2 ^ (r + 1) ≤ X := by
                  refine (Nat.le_div_iff_mul_le hPpos).mpr ?_
                  have hlt : 2 ^ (r + 1) * P < 5 ^ (2 * m) :=
                    calc 2 ^ (r + 1) * P < 2 ^ (r + 1) * (36 * 5 ^ m) :=
                          Nat.mul_lt_mul_of_pos_left hP_bound
                            (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
                      _ = 72 * 2 ^ r * 5 ^ m := by rw [pow_succ']; ring
                      _ < 5 ^ m * 5 ^ m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
                      _ = 5 ^ (2 * m) := by rw [← pow_add, ← two_mul]
                  omega
                have hr_lt := add_one_lt_two_pow_of_ge (r := r) (c := r + 1 - (p - 4))
                  (by omega) hrr
                refine prime_count_ge_of_dyadic
                  (le_trans (le_of_lt ht_lt) (Nat.pow_le_pow_right (by omega) (by omega))) hX ?_
                calc (r + 1) * (t + 1) < 2 ^ (r + 1 - (p - 4)) * 2 ^ (p - 4) :=
                      Nat.mul_lt_mul'' hr_lt ht_lt
                  _ = 2 ^ (r + 1) := by rw [← pow_add]; congr 1; omega
              by_cases hp83 : 83 ≤ p
              · set r := (23 * m) / 10 - 8
                have hr_def : r = (23 * m) / 10 - 8 := rfl
                refine hrun r ?_ (by omega) (by omega)
                have : 8 ≤ 2 ^ r := le_trans (by norm_num : 8 ≤ 2 ^ 3)
                  (Nat.pow_le_pow_right (by omega) (by omega))
                calc 72 * (2 ^ r + 1) ≤ 128 * 2 ^ r := by omega
                  _ = 2 ^ (r + 7) := by rw [pow_add, mul_comm]; norm_num
                  _ = 2 ^ ((23 * m) / 10 - 1) := by congr 1; omega
                  _ ≤ 5 ^ m := two_pow_le_five_pow (by omega)
              · have hp_fin : p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 := by
                  by_contra hc
                  have : p = 63 ∨ p = 65 ∨ p = 69 ∨ p = 75 ∨ p = 77 ∨ p = 81 := by omega
                  rcases this with h | h | h | h | h | h <;> (rw [h] at hp; norm_num at hp)
                rcases hp_fin with hp' | hp' | hp' | hp' | hp' | hp'
                · exact hrun 61 (by rw [show m = 29 by omega]; norm_num) (by omega) (by omega)
                · exact hrun 63 (by rw [show m = 30 by omega]; norm_num) (by omega) (by omega)
                · exact hrun 70 (by rw [show m = 33 by omega]; norm_num) (by omega) (by omega)
                · exact hrun 75 (by rw [show m = 35 by omega]; norm_num) (by omega) (by omega)
                · exact hrun 77 (by rw [show m = 36 by omega]; norm_num) (by omega) (by omega)
                · exact hrun 84 (by rw [show m = 39 by omega]; norm_num) (by omega) (by omega)
        omega

private theorem three_pow_divisors_lower_bound {n r c : ℕ} (hn : 1 ≤ n) (hc : 72748 ≤ c)
    (hd : n.divisors.card = 3 ^ r) : 2 ^ (26 * r) ≤ 2 ^ c * n := by
  have hn0 : n ≠ 0 := by omega
  let uFn : ℕ → ℕ := fun w => Nat.log 3 (n.factorization w + 1)
  have hu_spec : ∀ w ∈ n.primeFactors, 1 ≤ uFn w ∧ n.factorization w = 3 ^ uFn w - 1 := by
    intro w hw
    have hpos := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hw) hn0
      (Nat.dvd_of_mem_primeFactors hw)
    have hdvd : n.factorization w + 1 ∣ 3 ^ r := by
      rw [← hd, Nat.card_divisors hn0]; exact Finset.dvd_prod_of_mem _ hw
    obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hdvd
    have hu1 : 1 ≤ u := by
      by_cases hu0 : u = 0
      · subst hu0; simp at hu; omega
      · omega
    have heq : uFn w = u := by dsimp [uFn]; rw [hu, Nat.log_pow (by omega)]
    exact ⟨by omega, by rw [heq]; omega⟩
  have hsum_u : ∑ w ∈ n.primeFactors, uFn w = r := by
    exact Nat.pow_right_injective (by omega : 2 ≤ 3) (by
      change 3 ^ (∑ w ∈ n.primeFactors, uFn w) = 3 ^ r
      rw [← Finset.prod_pow_eq_pow_sum, ← hd, Nat.card_divisors hn0]
      refine Finset.prod_congr rfl fun w hw => ?_
      have := (hu_spec w hw).2
      have : 1 ≤ 3 ^ uFn w := Nat.one_le_pow _ _ (by omega)
      omega)
  have h3u_2 : ∀ u : ℕ, 1 ≤ u → 2 * u ≤ 3 ^ u - 1 := fun u hu => by
    induction u with
    | zero => omega
    | succ v ih =>
      by_cases hv : v = 0
      · subst hv; norm_num
      · have := ih (by omega); rw [pow_succ]; omega
  have h3u_7 : ∀ u : ℕ, 1 ≤ u → 26 * u ≤ 26 + 7 * (3 ^ u - 1) := fun u hu => by
    match u with
    | 0 => omega
    | 1 | 2 | 3 => norm_num
    | m + 4 =>
      induction m with
      | zero => norm_num
      | succ v ih => rw [pow_succ]; omega
  have h3u_1 : ∀ u : ℕ, 1 ≤ u → 26 * u ≤ 52 + (3 ^ u - 1) := fun u hu => by
    match u with
    | 0 => omega
    | 1 | 2 | 3 | 4 => norm_num
    | m + 5 =>
      induction m with
      | zero => norm_num
      | succ v ih => rw [pow_succ]; omega
  let pen : ℕ → ℕ := fun w => if w < 128 then 52 else if w < 8192 then 26 else 0
  have hlocal : ∀ w ∈ n.primeFactors,
      2 ^ (26 * uFn w) ≤ 2 ^ pen w * w ^ n.factorization w := by
    intro w hw
    have hwp := Nat.prime_of_mem_primeFactors hw
    obtain ⟨hu1, hfw⟩ := hu_spec w hw
    rw [hfw]; dsimp [pen]
    by_cases h128 : w < 128
    · rw [if_pos h128]
      calc 2 ^ (26 * uFn w) ≤ 2 ^ (52 + (3 ^ uFn w - 1)) :=
            Nat.pow_le_pow_right (by omega) (h3u_1 _ hu1)
        _ = 2 ^ 52 * 2 ^ (3 ^ uFn w - 1) := pow_add 2 52 _
        _ ≤ 2 ^ 52 * w ^ (3 ^ uFn w - 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hwp.two_le _)
    · rw [if_neg h128]
      by_cases h8192 : w < 8192
      · rw [if_pos h8192]
        calc 2 ^ (26 * uFn w) ≤ 2 ^ (26 + 7 * (3 ^ uFn w - 1)) :=
              Nat.pow_le_pow_right (by omega) (h3u_7 _ hu1)
          _ = 2 ^ 26 * (2 ^ 7) ^ (3 ^ uFn w - 1) := by rw [pow_add, pow_mul]
          _ ≤ 2 ^ 26 * w ^ (3 ^ uFn w - 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      · rw [if_neg h8192, pow_zero, one_mul]
        calc 2 ^ (26 * uFn w) = (2 ^ 13) ^ (2 * uFn w) := by rw [← pow_mul]; congr 1; ring
          _ ≤ (2 ^ 13) ^ (3 ^ uFn w - 1) := Nat.pow_le_pow_right (by omega) (h3u_2 _ hu1)
          _ ≤ w ^ (3 ^ uFn w - 1) := Nat.pow_le_pow_left (by omega) _
  have hpen_sum : ∑ w ∈ n.primeFactors, pen w ≤ 72748 := by
    let P1 : Finset ℕ := (Finset.range 8192).filter Nat.Prime
    let P0 : Finset ℕ := (Finset.range 128).filter Nat.Prime
    have hP1 : P1.card ≤ 2733 := by
      let U : Finset ℕ := ({2, 3} : Finset ℕ) ∪
        ((Finset.range 1366).image fun k => 6 * k + 1) ∪
        ((Finset.range 1365).image fun k => 6 * k + 5)
      have hsub : P1 ⊆ U := by
        intro w hw
        have hwm := Finset.mem_filter.mp hw
        have hlt := Finset.mem_range.mp hwm.1
        have hwp := hwm.2
        have hmod : w = 2 ∨ w = 3 ∨ w % 6 = 1 ∨ w % 6 = 5 := by
          have := hwp.two_le
          by_contra hc
          have : (2 ∣ w ∧ w ≠ 2) ∨ (3 ∣ w ∧ w ≠ 3) := by omega
          rcases this with ⟨hd2, hne2⟩ | ⟨hd3, hne3⟩
          · exact hne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hwp).mp hd2).symm
          · exact hne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hwp).mp hd3).symm
        simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_range]
        rcases hmod with rfl | rfl | h1 | h5
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr rfl))
        · exact Or.inl (Or.inr ⟨w / 6, by omega, by omega⟩)
        · exact Or.inr ⟨w / 6, by omega, by omega⟩
      calc P1.card ≤ U.card := Finset.card_le_card hsub
        _ ≤ ({2, 3} : Finset ℕ).card +
              ((Finset.range 1366).image fun k => 6 * k + 1).card +
              ((Finset.range 1365).image fun k => 6 * k + 5).card :=
            le_trans (Finset.card_union_le _ _)
              (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        _ ≤ 2 + 1366 + 1365 := Nat.add_le_add
            (Nat.add_le_add (by norm_num) (le_trans Finset.card_image_le (by simp)))
            (le_trans Finset.card_image_le (by simp))
        _ = 2733 := by norm_num
    have hP0 : P0.card ≤ 65 := by
      let V : Finset ℕ := insert 2 ((Finset.range 64).image fun k => 2 * k + 1)
      have hsub : P0 ⊆ V := by
        intro w hw
        have hwm := Finset.mem_filter.mp hw
        have hlt := Finset.mem_range.mp hwm.1
        rcases hwm.2.eq_two_or_odd with rfl | hodd
        · exact Finset.mem_insert_self 2 _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨w / 2, Finset.mem_range.mpr (by omega), by omega⟩)
      calc P0.card ≤ V.card := Finset.card_le_card hsub
        _ ≤ ((Finset.range 64).image fun k => 2 * k + 1).card + 1 :=
            Finset.card_insert_le 2 _
        _ ≤ 64 + 1 := Nat.add_le_add_right (le_trans Finset.card_image_le (by simp)) 1
        _ = 65 := rfl
    have hsplit : ∀ w : ℕ, pen w =
        (if w < 8192 then 26 else 0) + (if w < 128 then 26 else 0) := fun w => by
      dsimp [pen]; split_ifs <;> omega
    have hle_P : ∑ w ∈ n.primeFactors, pen w ≤ 26 * P1.card + 26 * P0.card := by
      simp_rw [hsplit, Finset.sum_add_distrib]
      refine Nat.add_le_add ?_ ?_
      · rw [← Finset.sum_filter]
        have hsub : n.primeFactors.filter (fun w => w < 8192) ⊆ P1 := fun w hw => by
          have hm := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm.2,
            Nat.prime_of_mem_primeFactors hm.1⟩
        simpa [mul_comm] using Nat.mul_le_mul_left 26 (Finset.card_le_card hsub)
      · rw [← Finset.sum_filter]
        have hsub : n.primeFactors.filter (fun w => w < 128) ⊆ P0 := fun w hw => by
          have hm := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm.2,
            Nat.prime_of_mem_primeFactors hm.1⟩
        simpa [mul_comm] using Nat.mul_le_mul_left 26 (Finset.card_le_card hsub)
    omega
  have hnf : n = ∏ w ∈ n.primeFactors, w ^ n.factorization w := by
    have hf := (Nat.prod_factorization_pow_eq_self hn0).symm
    rwa [Finsupp.prod, Nat.support_factorization] at hf
  calc 2 ^ (26 * r) = ∏ w ∈ n.primeFactors, 2 ^ (26 * uFn w) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hsum_u]
    _ ≤ ∏ w ∈ n.primeFactors, (2 ^ pen w * w ^ n.factorization w) :=
        nat_prod_le_prod _ _ _ hlocal
    _ = 2 ^ (∑ w ∈ n.primeFactors, pen w) * n := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hnf]
    _ ≤ 2 ^ c * n := Nat.mul_le_mul_right n
        (Nat.pow_le_pow_right Nat.two_pos (le_trans hpen_sum hc))

/-- Sycamore's predecessor law: for `p ∈ {3, 5, 7}` and for every prime `p ≥ 250000`, the term
immediately preceding `a (primeIndex p) = p` is `2 ^ (p - 1)`, and `primeIndex p - 1` equals its
first occurrence `firstTwoPow (p - 1)`. -/
theorem prime_predecessor_eq_two_pow (p : ℕ) (hp : p.Prime)
    (h : p = 3 ∨ p = 5 ∨ p = 7 ∨ 250000 ≤ p) :
    a (primeIndex p - 1) = 2 ^ (p - 1) ∧ primeIndex p - 1 = firstTwoPow (p - 1) := by
  obtain ⟨h4, hai, hunique⟩ := existsUnique_prime_occurrence p hp
  have hfirst_of_eq : a (primeIndex p - 1) = 2 ^ (p - 1) →
      primeIndex p - 1 = firstTwoPow (p - 1) := by
    intro hpred
    obtain ⟨hf1, hfa, hfmin⟩ := firstTwoPow_spec_and_strictMono.1 (p - 1)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hfmin _ (by omega) hlt hpred
    · have hp3 : 3 ≤ p := by rcases h with rfl | rfl | rfl | _ <;> omega
      have hdk : dSeq (firstTwoPow (p - 1)) = p := by
        unfold dSeq; rw [hfa, Nat.divisors_prime_pow Nat.prime_two, Finset.card_map,
          Finset.card_range]; omega
      obtain ⟨w, hw1, hwf, hdw, _, haw⟩ :=
        exists_step_of_le_cnt (d := p) (t := 1) le_rfl (by rw [← hdk]; exact cnt_self_pos hf1)
      have hw3 : 3 ≤ w := by
        by_contra hle; have := (dSeq_eq_one_iff hw1).mpr (by omega); omega
      have := hunique (w + 1) (by omega) (by simpa using haw); omega
  have hpred : a (primeIndex p - 1) = 2 ^ (p - 1) := by
    have hps := a_prefix_small
    rcases h with rfl | rfl | rfl | hpbig
    · rw [(hunique 6 (by omega) hps.2.2.2.2.2.1).symm]; simpa using hps.2.2.2.2.1
    · rw [(hunique 14 (by omega) hps.2.2.2.2.2.2.2.2.1).symm]
      simpa using hps.2.2.2.2.2.2.2.1
    · rw [(hunique 42 (by omega) hps.2.2.2.2.2.2.2.2.2.2.2.1).symm]
      simpa using hps.2.2.2.2.2.2.2.2.2.2.1
    · rcases prime_predecessor_two_or_three_pow p hp (by omega) with h2 | h3
      · exact h2
      · exfalso
        set idx := primeIndex p
        have hidx6 : 6 ≤ idx := by
          by_contra hlt
          have : idx = 4 ∨ idx = 5 := by omega
          rcases this with hi | hi
          · rw [hi, hps.2.2.2.1] at hai; omega
          · rw [hi, hps.2.2.2.2.1] at hai; omega
        have havoid : ∀ k : ℕ, 1 ≤ k → k ≤ idx - 1 → a k ≠ 2 ^ (p - 1) := by
          intro k hk1 hkl hak
          by_cases hkeq : k = idx - 1
          · rw [hkeq, h3] at hak
            have := Nat.pow_lt_pow_left (by omega : 2 < 3) (by omega : p - 1 ≠ 0); omega
          · have hdk : dSeq k = p := by
              unfold dSeq; rw [hak, Nat.divisors_prime_pow Nat.prime_two, Finset.card_map,
                Finset.card_range]; omega
            obtain ⟨w, hw1, hwk, hdw, _, haw⟩ :=
              exists_step_of_le_cnt (d := p) (t := 1) le_rfl (by rw [← hdk]; exact cnt_self_pos hk1)
            have hw3 : 3 ≤ w := by
              by_contra hlt; have := (dSeq_eq_one_iff hw1).mpr (by omega); omega
            have := hunique (w + 1) (by omega) (by simpa using haw); omega
        set u := idx - 2
        have hrec : dSeq u * cnt (dSeq u) u = 3 ^ (p - 1) := by
          rw [← a_succ_eq (by omega), show u + 1 = idx - 1 by omega, h3]
        obtain ⟨r, hr1, _, hdr, _⟩ :=
          mul_eq_prime_pow (by norm_num : Nat.Prime 3) (dSeq_ge_two (by omega)) hrec
        by_cases hr_small : 6 * r < p
        · set d := dSeq u
          have hd2 : 2 ≤ d := by
            rw [hdr]; exact le_trans (by norm_num : 2 ≤ 3 ^ 1)
              (Nat.pow_le_pow_right (by omega) hr1)
          have hpf_d : d.primeFactors = {3} := by
            rw [hdr]; exact Nat.primeFactors_prime_pow (by omega) (by norm_num)
          have hfd3 : d.factorization 3 = r := by
            rw [hdr, Nat.Prime.factorization_pow (by norm_num)]; simp
          set e := dyadExp r
          have heb := dyadExp_bounds hr1
          have he1 : 1 ≤ e := heb.1
          have h2e_hi : 2 ^ e ≤ 2 * r := heb.2.2
          have h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_two_pow
          set twoE : ℕ := 2 ^ e
          have htwoE_hi : twoE ≤ 2 * r := h2e_hi
          have htwoE_pos : 1 ≤ twoE := h2e_pos
          have hrk_eq : dyadRank d = e := by
            unfold dyadRank; rw [hpf_d, Finset.sum_singleton, hfd3]
          have hP_eq : d * dyadMul d = 3 ^ (2 ^ e - 1) := by
            have hm : dyadMul d = 3 ^ (2 ^ e - 1 - r) := by
              unfold dyadMul; rw [hpf_d, Finset.prod_singleton, hfd3]
            rw [hm, hdr, ← pow_add]; congr 1; omega
          have h2e_lt_p : twoE < p := by omega
          have hfit : d * dyadMul d ≤ 3 ^ (p - 1) - 1 := by
            rw [hP_eq]
            exact Nat.le_sub_one_of_lt
              (Nat.pow_lt_pow_right (by norm_num : 1 < 3) (by omega : 2 ^ e - 1 < p - 1))
          have he_lt_2e : e < 2 ^ e := Nat.lt_two_pow_self
          have he_le : dyadRank d ≤ p - 1 := by rw [hrk_eq]; omega
          obtain ⟨he_p2, hpi_lt⟩ := dyad_prime_pump_obstruction hd2
            (Nat.one_le_pow _ _ (by omega)) (le_of_eq hrec.symm) hfit he_le
            (by rwa [show u + 1 = idx - 1 by omega])
          set aExp := p - 1 - (2 ^ e - 1)
          have haExp_eq : aExp = p - 1 - (2 ^ e - 1) := rfl
          have hX_ge : 3 ^ aExp - 1 ≤ (3 ^ (p - 1) - 1) / (d * dyadMul d) := by
            rw [hP_eq]
            refine (Nat.le_div_iff_mul_le
              (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))).mpr ?_
            have h3pos : 1 ≤ 3 ^ (2 ^ e - 1) := Nat.one_le_pow _ _ (by omega)
            have hsum_e : aExp + (2 ^ e - 1) = p - 1 := by omega
            rw [Nat.sub_one_mul, ← pow_add, hsum_e]
            exact Nat.sub_le_sub_left h3pos _
          set rr := (11 * aExp) / 7 - 3
          have hrr_eq : rr = (11 * aExp) / 7 - 3 := rfl
          have h2rr : 2 ^ (rr + 1) ≤ 3 ^ aExp - 1 := by
            have h3a := two_pow_le_three_pow (a := aExp) (by omega)
            have hrr_lt' : rr + 1 < (11 * aExp) / 7 - 1 := by omega
            have h2lt : 2 ^ (rr + 1) < 2 ^ ((11 * aExp) / 7 - 1) :=
              Nat.pow_lt_pow_right Nat.one_lt_two hrr_lt'
            exact Nat.le_sub_one_of_lt (lt_of_lt_of_le h2lt h3a)
          set t := 2 ^ (p - 2 - e) + e - 1
          have ht_eq' : t + 1 = 2 ^ (p - 2 - e) + e :=
            Nat.sub_add_cancel (le_trans he1 (Nat.le_add_left e _))
          have ht_le : t + 1 ≤ 2 ^ (p - 2) := by
            rw [ht_eq']
            by_cases he1' : e = 1
            · rw [he1']
              have h1' : 1 ≤ 2 ^ (p - 3) := Nat.one_le_two_pow
              calc 2 ^ (p - 2 - 1) + 1 ≤ 2 ^ (p - 3) + 2 ^ (p - 3) := by
                    rw [show p - 2 - 1 = p - 3 by omega]; omega
                _ = 2 ^ (p - 2) := by
                    rw [← mul_two, ← pow_succ, show p - 3 + 1 = p - 2 by omega]
            · have hp4 : 2 ^ (p - 2 - e) ≤ 2 ^ (p - 4) :=
                Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
              have he4 : e < 2 ^ (p - 4) := lt_of_le_of_lt (by omega : e ≤ p + 1)
                (add_one_lt_two_pow_of_ge (by omega) (by omega))
              calc 2 ^ (p - 2 - e) + e ≤ 4 * 2 ^ (p - 4) := by omega
                _ = 2 ^ (p - 2) := by
                    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
          have haExp_ge : p - 2 * r ≤ aExp := by change p - 2 * r ≤ p - 1 - (twoE - 1); omega
          have hrr_lt : rr + 1 < 2 ^ (rr + 1 - (p - 2)) := by
            have h24 : ∀ u : ℕ, 24 * u + 217 < 2 ^ (u + 9) := fun u => by
              induction u with
              | zero => norm_num
              | succ v ih => rw [show v + 1 + 9 = (v + 9) + 1 by omega, pow_succ]; omega
            set cc := rr + 1 - (p - 2)
            have hcc : 9 ≤ cc ∧ rr + 1 ≤ 24 * (cc - 9) + 217 := by
              have : cc = rr + 1 - (p - 2) := rfl; omega
            exact lt_of_le_of_lt hcc.2 (by simpa [show cc - 9 + 9 = cc by omega] using h24 (cc - 9))
          have hpi_ge : t + 1 ≤
              ((Finset.Icc 1 ((3 ^ (p - 1) - 1) / (d * dyadMul d))).filter Nat.Prime).card :=
            prime_count_ge_of_dyadic
              (le_trans ht_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))
              (le_trans h2rr hX_ge)
              (calc (rr + 1) * (t + 1)
                  < 2 ^ (rr + 1 - (p - 2)) * 2 ^ (p - 2) :=
                    Nat.mul_lt_mul_of_lt_of_le hrr_lt ht_le
                      (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
                _ = 2 ^ (rr + 1) := by
                    have hadd' : rr + 1 - (p - 2) + (p - 2) = rr + 1 := by omega
                    rw [← pow_add, hadd'])
          rw [hrk_eq] at hpi_lt; omega
        · set penMax : ℕ := 72748
          have hpm_eq : penMax = 72748 := rfl
          have hlow := three_pow_divisors_lower_bound (c := penMax) (a_pos (by omega))
            le_rfl hdr
          have hau_gt : 2 ^ (4 * p) < a u := by
            by_contra hle
            have hmul' : 2 ^ penMax * a u ≤ 2 ^ (penMax + 4 * p) := by
              rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.le_of_not_gt hle)
            have hlt' : 2 ^ (penMax + 4 * p) < 2 ^ (26 * r) :=
              Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
            exact Nat.not_le.mpr (lt_of_le_of_lt hmul' hlt') hlow
          have hgeB : thresh p ≤ a u := by
            unfold thresh; have : 1 ≤ 2 ^ (4 * p) := Nat.one_le_two_pow; omega
          obtain ⟨k, hk1, hku, hak⟩ :=
            two_pow_occurs_before_threshold p u (by omega) (by omega) hgeB
          exact havoid k hk1 (by omega) hak
  exact ⟨hpred, hfirst_of_eq hpred⟩

end OeisA343327

theorem OMA.solution : type_of% @OMA.S_oeis_a343327.main := by
  have hterms : ∀ n : ℕ, OMA.S_oeis_a343327.terms n = OeisA343327.terms n := fun n => by
    induction n with
    | zero => rfl
    | succ m ih =>
        simp only [OMA.S_oeis_a343327.terms, OeisA343327.terms, OMA.S_oeis_a343327.next,
          OeisA343327.next, ih]
  have ha : ∀ n : ℕ, OMA.S_oeis_a343327.a n = OeisA343327.a n := fun n => by
    simp only [OMA.S_oeis_a343327.a, OeisA343327.a, hterms]
  intro i j hi hij hpi hpj
  rw [ha i] at hpi ⊢
  rw [ha j] at hpj ⊢
  exact OeisA343327.primes_strictly_increasing i j hi hij hpi hpj
