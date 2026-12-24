-- Credit: @MBimrose
import OMAReductions.R_oeis_a248133_R1

-- Step oeis-a248133.R1.H1: hypothesis H1 of reduction oeis-a248133.R1
-- Reduction author: @dasante78 (merged reduction; cited only, no body is ported from it).
-- Route (power-of-two witness + the A002426 mod-4 formula): wpk-serv-20, 2026-12-11, prose in
--   notes/oeis-a248133.md and ledger L11203 / h1_power2.py. That was notes-level only -- `oma competition
--   oeis-a248133` = CLEAR and `grep -rl` over proofs/ scratch/ reductions/ found no Lean file for it -- so
--   so the Lean proof below was written for this step from scratch (digit-sum/parity bricks and the
--   mod-4 central-trinomial brick are part of this file).
-- H1 := ∀ n : ℕ, 3 ≤ n → n ≠ 274 → ¬(∃ p : ℕ, (n < p ∧ p ≤ n^2+1) ∧ p.Prime ∧ (p : ℤ) ∣       (-3 : ℤ)^(n-1) * T n +         (if (p-1)%3 = 0 then (1:ℤ) else if (p-1)%3 = 1 then -1 else 0) * T (n-1)) →   ∃ q : ℕ, (n < q ∧ q ≤ n^2+1) ∧ ¬q.Prime ∧       (∀ p ∈ q.primeFactors, p ∣ ((Nat.digits p (q-n)).map T).prod + ((Nat.digits p n).map T).prod) ∧       (∀ p : ℕ, p.Prime → p^2 ∣ q → p^2 ∣ T (q-n) + T n)

/-!
# Step `oeis-a248133.R1.H1` — assembly

Reduction `oeis-a248133.R1` (merged, @dasante78) splits Sun's A248133 conjecture into

* `H1`: if no prime `p ≤ n²+1` passes the reflection test, then there is a **composite**
  `q ∈ (n, n²+1]` with the base-`p` digit test at every prime `p ∣ q` and the prime-square
  test at every `p` with `p² ∣ q`;
* `H2`: the higher prime-power lifting.

This file proves `H1`. The route (found by wpk-serv-20 in 2026-12-11, ledger L11203, never
formalized) takes `q` to be a power of two. With `s2` the binary digit sum:

* `T r ≡ 1 + 2·((s2 r + r % 2) % 2)  [MOD 4]`                    (`T_mod_four`)
* `s2 (2^k − n) = k − s2 (n − 1)`  for `1 ≤ n ≤ 2^k`             (`s2_two_pow_sub`)
* hence `4 ∣ T (2^k − n) + T n ↔ Odd (k + s2 (n−1) + s2 n)`      (`mod4_criterion`)

and consecutive exponents have opposite parity, so for `n ≥ 4` one of `q = 2^k`,
`q = 2^(k+1)` (with `2^k` the least power of two above `n`) is divisible by `4`, which
gives the prime-square test at `p = 2` (the only prime with `p² ∣ 2^e`); the digit test at
`p = 2` is trivial because binary digits are `0`/`1` and `T 0 = T 1 = 1`. For `n = 3` the
antecedent is false: `p = 5` passes the reflection test (`5 ∣ 9·T 3 − T 2 = 60`).
-/

/-! ## Mod-4 brick (standalone file from the worker, spliced verbatim) -/

namespace OMA.A248133Mod4
open OMA.S_oeis_a248133

/-- binary digit sum -/
def s2 (r : ℕ) : ℕ := (Nat.digits 2 r).sum

theorem s2_two_mul (m : ℕ) : s2 (2 * m) = s2 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [s2]
  · rw [s2, Nat.digits_def' (by norm_num) (by omega), s2]
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : (2 * m) / 2 = m := by omega
    rw [h1, h2]
    simp

theorem s2_two_mul_add_one (m : ℕ) : s2 (2 * m + 1) = s2 m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [s2]
  · rw [s2, Nat.digits_def' (by norm_num) (by omega), s2]
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [h1, h2]
    simp only [List.sum_cons]
    omega

/-- The binary digit sum is the number of set binary digits. -/
theorem s2_eq_length (n : ℕ) : s2 n = n.bitIndices.length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [s2]
    have hn2 : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hdiv : n / 2 < n := Nat.div_lt_self hn (by norm_num)
    have hrec : n = 2 * (n / 2) + n % 2 := by omega
    interval_cases h : n % 2
    · rw [show n = 2 * (n / 2) by omega, s2_two_mul, ih (n / 2) hdiv,
        Nat.bitIndices_two_mul]
      simp
    · rw [show n = 2 * (n / 2) + 1 by omega, s2_two_mul_add_one, ih (n / 2) hdiv,
        Nat.bitIndices_two_mul_add_one]
      simp

theorem s2_eq_zero_iff (n : ℕ) : s2 n = 0 ↔ n = 0 := by
  rw [s2_eq_length]
  constructor
  · intro h
    have := Nat.sum_map_two_pow_bitIndices n
    rw [List.eq_nil_of_length_eq_zero h] at this
    simpa using this.symm
  · rintro rfl
    simp

theorem s2_two_pow (i : ℕ) : s2 (2 ^ i) = 1 := by
  rw [s2_eq_length, Nat.bitIndices_two_pow]
  simp

theorem s2_eq_one_iff (n : ℕ) : s2 n = 1 ↔ ∃ i, n = 2 ^ i := by
  constructor
  · intro h
    rw [s2_eq_length] at h
    obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp h
    refine ⟨i, ?_⟩
    have hs := Nat.sum_map_two_pow_bitIndices n
    rw [hi] at hs
    simpa using hs.symm
  · rintro ⟨i, rfl⟩
    exact s2_two_pow i

/-- Legendre's formula at p = 2: v₂(n!) = n - s2(n). -/
theorem legendre_two (n : ℕ) : padicValNat 2 n.factorial + s2 n = n := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  have hle := Nat.digit_sum_le 2 n
  simp only [Nat.add_one_sub_one, one_mul] at h
  have hs : s2 n = (Nat.digits 2 n).sum := rfl
  omega

/-- v₂ of the central binomial coefficient is the binary digit sum: v₂(C(2m,m)) = s2(m). -/
theorem v2_centralBinom (m : ℕ) : m.centralBinom.factorization 2 = s2 m := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.factorization_def _ Nat.prime_two]
  have hfac : m.centralBinom * m.factorial * m.factorial = (2 * m).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
    rwa [show 2 * m - m = m by omega] at this
  have hC : m.centralBinom ≠ 0 := (Nat.centralBinom_pos m).ne'
  have hF : m.factorial ≠ 0 := Nat.factorial_ne_zero m
  have hv := congrArg (padicValNat 2) hfac
  rw [padicValNat.mul (mul_ne_zero hC hF) hF, padicValNat.mul hC hF] at hv
  have l1 := legendre_two m
  have l2 := legendre_two (2 * m)
  rw [s2_two_mul] at l2
  omega

/-- C(2m,m) modulo 4 only depends on the binary digit sum of m. -/
theorem centralBinom_mod_four (k : ℕ) :
    k.centralBinom % 4 = if k = 0 then 1 else if s2 k = 1 then 2 else 0 := by
  have hpos : 0 < k.centralBinom := Nat.centralBinom_pos k
  have hv : k.centralBinom.factorization 2 = s2 k := v2_centralBinom k
  have hfac1 : 2 ^ 1 ∣ k.centralBinom ↔ 1 ≤ s2 k := by
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos.ne', hv]
  have hfac2 : 2 ^ 2 ∣ k.centralBinom ↔ 2 ≤ s2 k := by
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos.ne', hv]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  by_cases h1 : s2 k = 1
  · rw [if_neg (by omega), if_pos h1]
    obtain ⟨q, hq⟩ := hfac1.mpr (by omega)
    have hq2 : k.centralBinom = 2 * q := by
      rw [hq]
      norm_num
    have hqodd : q % 2 = 1 := by
      have h4 : ¬ (2 ^ 2 ∣ k.centralBinom) := by
        rw [hfac2]
        omega
      rcases Nat.even_or_odd q with he | ho
      · obtain ⟨s, hs⟩ := he
        exact absurd ⟨s, by rw [hq2, hs]; ring⟩ h4
      · exact Nat.odd_iff.mp ho
    obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m + 1 := ⟨q / 2, by omega⟩
    rw [hq2]
    omega
  · rw [if_neg (by omega), if_neg h1]
    have h2 : 2 ≤ s2 k := by
      have h0 : s2 k ≠ 0 := fun h0 => hk.ne' ((s2_eq_zero_iff k).mp h0)
      omega
    obtain ⟨q, hq⟩ := hfac2.mpr h2
    have hq4 : k.centralBinom = 4 * q := by
      rw [hq]
      norm_num
    rw [hq4]
    simp

/-- The mod-4 residue of C(2m,m) as an element of `ZMod 4`. -/
theorem centralBinom_cast_four (k : ℕ) :
    (k.centralBinom : ZMod 4)
      = ((if k = 0 then 1 else if s2 k = 1 then 2 else 0 : ℕ) : ZMod 4) := by
  rw [ZMod.natCast_eq_natCast_iff', centralBinom_mod_four]
  split_ifs <;> simp

/-- Lucas mod 2 at a power of two: C(r, 2^j) is odd iff the (j+1)-st binary digit of r is set. -/
theorem choose_two_pow_parity (r j : ℕ) : r.choose (2 ^ j) % 2 = (r / 2 ^ j) % 2 := by
  induction j generalizing r with
  | zero => rw [pow_zero, Nat.div_one, Nat.choose_one_right]
  | succ j ih =>
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hmod : r.choose (2 ^ (j + 1)) % 2 = (r / 2).choose (2 ^ j) % 2 := by
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := r) (k := 2 ^ (j + 1))
        (p := 2)
      have e1 : (2 ^ (j + 1)) % 2 = 0 := by
        rw [pow_succ]
        simp
      have e2 : (2 ^ (j + 1)) / 2 = 2 ^ j := by
        rw [pow_succ]
        simp
      rw [e1, e2, Nat.choose_zero_right, one_mul] at h
      exact h
    have e : (r / 2) / 2 ^ j = r / 2 ^ (j + 1) := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
      congr 1
      omega
    rw [hmod, ih (r / 2), e]

/-- In `ZMod 4`, twice an integer is twice its parity. -/
theorem two_mul_mod_four (x : ℕ) : ((x : ZMod 4) * 2) = ((2 * (x % 2) : ℕ) : ZMod 4) := by
  have h : ((x : ZMod 4) * 2) = ((x * 2 : ℕ) : ZMod 4) := by
    push_cast
    ring
  rw [h, ZMod.natCast_eq_natCast_iff']
  omega

/-- `T r` as a sum in `ZMod 4`, with the central binomial coefficients exposed. -/
theorem T_cast_four (r : ℕ) :
    (T r : ZMod 4) = ∑ k ∈ Finset.range (r / 2 + 1),
      ((r.choose (2 * k) : ZMod 4) * (k.centralBinom : ZMod 4)) := by
  rw [T, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast
  rw [Nat.centralBinom_eq_two_mul_choose]

/-- The summand of `T r` at `k = 2^j`, modulo 4. -/
theorem term_four (r j : ℕ) :
    ((r.choose (2 * 2 ^ j) : ZMod 4) * ((2 ^ j).centralBinom : ZMod 4))
      = ((2 * (r / 2 ^ (j + 1) % 2) : ℕ) : ZMod 4) := by
  have hne : (2 : ℕ) ^ j ≠ 0 := by positivity
  have h := two_mul_mod_four (r.choose (2 * 2 ^ j))
  rw [centralBinom_cast_four, if_neg hne, if_pos (s2_two_pow j)]
  rw [show 2 * 2 ^ j = 2 ^ (j + 1) by rw [pow_succ]; ring] at h ⊢
  simp only [Nat.cast_ofNat] at h ⊢
  rw [h, choose_two_pow_parity]

/-- The digits of `r` other than the zeroth one number `s2 r - r % 2`. -/
theorem sum_bits_range (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), r / 2 ^ (j + 1) % 2 = s2 r - r % 2 := by
  set B : Finset ℕ := r.bitIndices.toFinset with hBdef
  have hmem : ∀ i : ℕ, i ∈ B ↔ r / 2 ^ i % 2 = 1 := by
    intro i
    rw [hBdef, List.mem_toFinset, Nat.mem_bitIndices, Nat.testBit_eq_decide_div_mod_eq]
    simp
  have h1 : ∑ j ∈ Finset.range (r + 1), r / 2 ^ (j + 1) % 2
      = ∑ j ∈ Finset.range (r + 1), (if r / 2 ^ (j + 1) % 2 = 1 then 1 else 0) :=
    Finset.sum_congr rfl (fun j _ => by
      rcases Nat.mod_two_eq_zero_or_one (r / 2 ^ (j + 1)) with h | h <;> simp [h])
  rw [h1, Finset.sum_boole]
  have h2 : ((Finset.range (r + 1)).filter (fun j => r / 2 ^ (j + 1) % 2 = 1)).card
      = (B.filter (fun i => 1 ≤ i)).card := by
    refine Finset.card_bij (fun j _ => j + 1) ?_ ?_ ?_
    · rintro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨?_, by omega⟩
      rw [hmem]
      exact hj.2
    · rintro j1 _ j2 _ h
      omega
    · rintro i hi
      simp only [Finset.mem_filter] at hi
      have hib : i ∈ r.bitIndices := by
        have h1 : i ∈ B := hi.1
        rwa [hBdef, List.mem_toFinset] at h1
      have hbit : 2 ^ i ≤ r := Nat.two_pow_le_of_mem_bitIndices hib
      have hiz : i ≤ r := by
        have := Nat.lt_two_pow_self (n := i)
        omega
      refine ⟨i - 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel hi.2]
      exact (hmem i).mp hi.1
  rw [h2]
  have hBc : B.card = s2 r := by
    rw [hBdef, List.toFinset_card_of_nodup Nat.bitIndices_nodup, ← s2_eq_length]
  have hsplit := Finset.card_filter_add_card_filter_not (s := B) (p := fun i => 1 ≤ i)
  simp only [Nat.cast_id]
  have hzero : (B.filter (fun i => ¬ 1 ≤ i)).card = r % 2 := by
    have hsub : B.filter (fun i => ¬ 1 ≤ i) ⊆ ({0} : Finset ℕ) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_singleton] at hi ⊢
      omega
    have hmem0 : (0 : ℕ) ∈ B ↔ r % 2 = 1 := by
      rw [hmem]
      norm_num
    rcases Finset.subset_singleton_iff.mp hsub with h | h
    · rw [h, Finset.card_empty]
      have h0 : (0 : ℕ) ∉ B := by
        intro h0
        have hc : (0 : ℕ) ∈ B.filter (fun i => ¬ 1 ≤ i) := by
          simp only [Finset.mem_filter]
          exact ⟨h0, by omega⟩
        rw [h] at hc
        simpa using hc
      rw [hmem0] at h0
      omega
    · rw [h, Finset.card_singleton]
      have h0 : (0 : ℕ) ∈ B.filter (fun i => ¬ 1 ≤ i) := by
        rw [h]
        simp
      simp only [Finset.mem_filter] at h0
      rw [hmem0] at h0
      omega
  omega

/-- Halving drops exactly the zeroth binary digit. -/
theorem s2_div_two (r : ℕ) : s2 r = s2 (r / 2) + r % 2 := by
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · have hr : r = 2 * (r / 2) := by omega
    conv_lhs => rw [hr]
    rw [s2_two_mul]
    omega
  · have hr : r = 2 * (r / 2) + 1 := by omega
    conv_lhs => rw [hr]
    rw [s2_two_mul_add_one]
    omega

/-- `T r` modulo 4, in terms of the binary digits of `r` above the zeroth one. -/
theorem T_digit_cast (r : ℕ) :
    (T r : ZMod 4) = 1 + ((2 * (s2 r - r % 2) : ℕ) : ZMod 4) := by
  set J : Finset ℕ := (Finset.range (r + 1)).filter (fun j => 2 ^ (j + 1) ≤ r) with hJ
  set t : Finset ℕ := ((Finset.range (r / 2 + 1)).erase 0).filter (fun k => s2 k = 1) with ht
  have hJmem : ∀ j, j ∈ J ↔ j < r + 1 ∧ 2 ^ (j + 1) ≤ r := by
    intro j
    simp only [hJ, Finset.mem_filter, Finset.mem_range]
  have htmem : ∀ k, k ∈ t ↔ k ≠ 0 ∧ k < r / 2 + 1 ∧ s2 k = 1 := by
    intro k
    simp only [ht, Finset.mem_filter, Finset.mem_erase, Finset.mem_range, and_assoc]
  have hvan : ∑ k ∈ (Finset.range (r / 2 + 1)).erase 0,
        ((r.choose (2 * k) : ZMod 4) * (k.centralBinom : ZMod 4))
      = ∑ k ∈ t, ((r.choose (2 * k) : ZMod 4) * (k.centralBinom : ZMod 4)) := by
    refine (Finset.sum_subset (s₁ := t) (s₂ := (Finset.range (r / 2 + 1)).erase 0) ?_ ?_).symm
    · intro x hx
      simp only [htmem x] at hx
      simp only [Finset.mem_erase, Finset.mem_range]
      exact ⟨hx.1, by omega⟩
    · intro k hk hkt
      simp only [htmem k] at hkt
      simp only [Finset.mem_erase, Finset.mem_range] at hk
      have hk1 : k ≠ 0 := hk.1
      have hs : s2 k ≠ 1 := fun h => hkt ⟨hk1, hk.2, h⟩
      rw [centralBinom_cast_four, if_neg hk1, if_neg hs]
      simp
  have hbij : ∑ k ∈ t, ((r.choose (2 * k) : ZMod 4) * (k.centralBinom : ZMod 4))
      = ∑ j ∈ J, ((r.choose (2 * (2 ^ j)) : ZMod 4) * ((2 ^ j).centralBinom : ZMod 4)) := by
    refine (Finset.sum_bij (fun j _ => 2 ^ j) ?_ ?_ ?_ ?_).symm
    · rintro j hj
      simp only [htmem (2 ^ j)]
      have hj2 : 2 ^ (j + 1) ≤ r := ((hJmem j).mp hj).2
      have he : 2 ^ (j + 1) = 2 * 2 ^ j := by
        rw [pow_succ]
        ring
      rw [he] at hj2
      have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
      exact ⟨by omega, by omega, s2_two_pow j⟩
    · rintro j1 _ j2 _ h
      exact Nat.pow_right_injective (by norm_num) h
    · rintro b hb
      simp only [htmem b] at hb
      obtain ⟨hb0, hbr, hbs⟩ := hb
      obtain ⟨j, hj⟩ := (s2_eq_one_iff b).mp hbs
      subst hj
      have hlt := Nat.lt_two_pow_self (n := j)
      refine ⟨j, ?_, rfl⟩
      rw [hJmem j]
      refine ⟨by omega, ?_⟩
      have he : 2 ^ (j + 1) = 2 * 2 ^ j := by
        rw [pow_succ]
        ring
      rw [he]
      omega
    · intro j _
      rfl
  have hwe : ∑ j ∈ J, ((2 * (r / 2 ^ (j + 1) % 2) : ℕ) : ZMod 4)
      = ∑ j ∈ Finset.range (r + 1), ((2 * (r / 2 ^ (j + 1) % 2) : ℕ) : ZMod 4) := by
    refine Finset.sum_subset (s₁ := J) (s₂ := Finset.range (r + 1)) ?_ ?_
    · intro j hj
      simp only [hJmem j] at hj
      simp only [Finset.mem_range]
      omega
    · intro j hj hjn
      have hj2 : ¬ (2 ^ (j + 1) ≤ r) := by
        intro hcon
        exact hjn ((hJmem j).mpr ⟨by simpa using hj, hcon⟩)
      have hz : r / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hz]
      simp
  rw [T_cast_four]
  rw [← Finset.add_sum_erase (Finset.range (r / 2 + 1))
    (fun k => ((r.choose (2 * k) : ZMod 4) * (k.centralBinom : ZMod 4))) (a := 0) (by simp)]
  have hF0 : (r.choose (2 * 0) : ZMod 4) * ((0 : ℕ).centralBinom : ZMod 4) = 1 := by
    simp [Nat.centralBinom_zero]
  rw [hF0, hvan, hbij]
  rw [Finset.sum_congr rfl (fun (j : ℕ) (_ : j ∈ J) => term_four r j)]
  have hfin : ∑ j ∈ J, ((2 * (r / 2 ^ (j + 1) % 2) : ℕ) : ZMod 4)
      = ((2 * (s2 r - r % 2) : ℕ) : ZMod 4) := by
    rw [hwe, ← Nat.cast_sum, ← Finset.mul_sum, sum_bits_range]
  rw [hfin]

/-- A002426 modulo 4 is determined by the parity of the binary digit sum. -/
theorem T_mod_four (r : ℕ) : T r % 4 = (1 + 2 * ((s2 r + r % 2) % 2)) % 4 := by
  have hZ : (T r : ZMod 4) = ((1 + 2 * ((s2 r + r % 2) % 2) : ℕ) : ZMod 4) := by
    rw [T_digit_cast]
    have h1 : (1 : ZMod 4) + ((2 * (s2 r - r % 2) : ℕ) : ZMod 4)
        = (((1 + 2 * (s2 r - r % 2)) : ℕ) : ZMod 4) := by
      push_cast
      ring
    rw [h1, ZMod.natCast_eq_natCast_iff']
    have hb : r % 2 ≤ 1 := by omega
    have h2 : r % 2 ≤ s2 r := by
      rw [s2_div_two]
      omega
    omega
  exact (ZMod.natCast_eq_natCast_iff' (T r) (1 + 2 * ((s2 r + r % 2) % 2)) 4).mp hZ

end OMA.A248133Mod4

namespace OMA.A248133H1

open OMA.S_oeis_a248133 OMA.R_oeis_a248133_R1 SunTrinomial

/-- Binary digit sum. -/
def s2 (r : ℕ) : ℕ := (Nat.digits 2 r).sum

/-! ## Bricks -/

/-- **Brick 1**: central trinomial coefficients mod `4` (the A002426 digit-sum formula). -/
theorem T_mod_four (r : ℕ) : T r % 4 = (1 + 2 * ((s2 r + r % 2) % 2)) % 4 :=
  OMA.A248133Mod4.T_mod_four r

/-! ## Bricks 2-3: digit-sum complement and the mod-4 criterion -/

lemma s2_zero : s2 0 = 0 := by simp [s2]

lemma s2_two_mul (q : ℕ) : s2 (2 * q) = s2 q := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · simp [hq, s2]
  · simp only [s2]
    rw [Nat.digits_eq_cons_digits_div (b := 2) (by norm_num) (by omega), List.sum_cons,
      Nat.mul_mod_right, Nat.mul_div_right q (by norm_num), Nat.zero_add]

lemma s2_two_mul_add_one (q : ℕ) : s2 (2 * q + 1) = s2 q + 1 := by
  simp only [s2]
  rw [Nat.digits_eq_cons_digits_div (b := 2) (by norm_num) (by omega), List.sum_cons]
  have hmod : (2 * q + 1) % 2 = 1 := by omega
  have hdiv : (2 * q + 1) / 2 = q := by
    have e : 2 * q + 1 = 1 + 2 * q := by omega
    rw [e, Nat.add_mul_div_left 1 q (by norm_num), Nat.zero_add]
  rw [hmod, hdiv]
  omega

lemma two_pow_succ_eq (k : ℕ) : 2 ^ (k + 1) = 2 * 2 ^ k := by
  rw [pow_succ, Nat.mul_comm]

lemma sub_one_two_mul (k q : ℕ) (hq : q < 2 ^ k) :
    2 ^ (k + 1) - 1 - 2 * q = 2 * (2 ^ k - 1 - q) + 1 := by
  rw [two_pow_succ_eq]
  omega

lemma sub_one_two_mul_one (k q : ℕ) (hq : q < 2 ^ k) :
    2 ^ (k + 1) - 1 - (2 * q + 1) = 2 * (2 ^ k - 1 - q) := by
  rw [two_pow_succ_eq]
  omega

lemma s2_compl (k : ℕ) : ∀ m, m < 2 ^ k → s2 (2 ^ k - 1 - m) + s2 m = k := by
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [s2]
  | succ k ih =>
    intro m hm
    have hq : m / 2 < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), Nat.mul_comm (2 ^ k) 2, ← two_pow_succ_eq]
      exact hm
    have hdm := Nat.div_add_mod m 2
    rcases Nat.mod_two_eq_zero_or_one m with hb | hb
    · have hm2 : m = 2 * (m / 2) := by omega
      have hk' := ih (m / 2) hq
      rw [hm2, sub_one_two_mul k (m / 2) hq, s2_two_mul_add_one, s2_two_mul]
      omega
    · have hm2 : m = 2 * (m / 2) + 1 := by omega
      have hk' := ih (m / 2) hq
      rw [hm2, sub_one_two_mul_one k (m / 2) hq, s2_two_mul, s2_two_mul_add_one]
      omega

/-- (1) digit-sum complement identity -/
theorem s2_two_pow_sub (k n : ℕ) (hn : 1 ≤ n) (hn2 : n ≤ 2 ^ k) :
    s2 (2 ^ k - n) = k - s2 (n - 1) := by
  have hm : n - 1 < 2 ^ k := by omega
  have h := s2_compl k (n - 1) hm
  have hsub : 2 ^ k - n = 2 ^ k - 1 - (n - 1) := by omega
  rw [hsub]
  omega

lemma four_iff (x y : ℕ) : ((1 + 2 * x) + (1 + 2 * y)) % 4 = 0 ↔ (x + y) % 2 = 1 := by
  have e : (1 + 2 * x) + (1 + 2 * y) = 2 * (1 + x + y) := by ring
  rw [e, show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_mod_mul_left]
  omega

/-- (2) the mod-4 criterion, with the mod-4 formula of T taken as a HYPOTHESIS -/
theorem mod4_criterion (T : ℕ → ℕ)
    (hT : ∀ r, T r % 4 = (1 + 2 * ((s2 r + r % 2) % 2)) % 4)
    {k n : ℕ} (hn : 1 ≤ n) (hk : n < 2 ^ k) :
    (T (2 ^ k - n) + T n) % 4 = 0 ↔ Odd (k + s2 (n - 1) + s2 n) := by
  have hnk : n ≤ 2 ^ k := le_of_lt hk
  have hcompl := s2_compl k (n - 1) (by omega : n - 1 < 2 ^ k)
  have hle : s2 (n - 1) ≤ k := by omega
  have hs2A := s2_two_pow_sub k n hn hnk
  have hA2 : (2 ^ k - n) % 2 = n % 2 := by
    have h1 : ((2 ^ k - n) + n) % 2 = 0 := by
      rw [Nat.sub_add_cancel hnk]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by rintro rfl; simp at hk; omega))
    rw [Nat.add_mod] at h1
    omega
  have hpar : ((s2 (2 ^ k - n) + (2 ^ k - n) % 2) % 2 + (s2 n + n % 2) % 2) % 2
      = (k + s2 (n - 1) + s2 n) % 2 := by
    rw [← Nat.add_mod, hA2, hs2A]
    omega
  have hstep : (T (2 ^ k - n) + T n) % 4
      = ((1 + 2 * ((s2 (2 ^ k - n) + (2 ^ k - n) % 2) % 2))
         + (1 + 2 * ((s2 n + n % 2) % 2))) % 4 := by
    rw [Nat.add_mod, hT (2 ^ k - n), hT n, ← Nat.add_mod]
  rw [hstep, four_iff, hpar, Nat.odd_iff]

/-- (3) one of two consecutive powers of two always works -/
theorem exists_pow2_works (T : ℕ → ℕ)
    (hT : ∀ r, T r % 4 = (1 + 2 * ((s2 r + r % 2) % 2)) % 4)
    {k n : ℕ} (hn : 1 ≤ n) (hk : n < 2 ^ k) :
    (T (2 ^ k - n) + T n) % 4 = 0 ∨ (T (2 ^ (k + 1) - n) + T n) % 4 = 0 := by
  have hk1 : n < 2 ^ (k + 1) := by
    rw [two_pow_succ_eq]
    omega
  have h1 := mod4_criterion T hT hn hk
  have h2 := mod4_criterion T hT hn hk1
  by_cases h : (k + s2 (n - 1) + s2 n) % 2 = 1
  · exact Or.inl (h1.mpr (Nat.odd_iff.mpr h))
  · exact Or.inr (h2.mpr (Nat.odd_iff.mpr (by omega)))


/-! ## Elementary facts about `T` on binary digits -/

theorem T_zero : T 0 = 1 := by decide

theorem T_one : T 1 = 1 := by decide

/-- Every base-2 digit of `m` contributes a factor `T 0 = 1` or `T 1 = 1`. -/
theorem digitValue_two (m : ℕ) : ((Nat.digits 2 m).map T).prod = 1 := by
  have key : ∀ l : List ℕ, (∀ d ∈ l, d < 2) → (l.map T).prod = 1 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro h
      have ha : a < 2 := h a (by simp)
      have ht : (t.map T).prod = 1 := ih fun d hd => h d (by simp [hd])
      rw [List.map_cons, List.prod_cons, ht, mul_one]
      interval_cases a
      · exact T_zero
      · exact T_one
  exact key _ fun d hd => Nat.digits_lt_base (by norm_num) hd

/-- A power of two with exponent `≥ 2` is composite. -/
theorem not_prime_pow_two {e : ℕ} (he : 2 ≤ e) : ¬ (2 ^ e).Prime := by
  intro hp
  have hdvd : 2 ∣ 2 ^ e := by
    obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
    exact ⟨2 ^ m, by rw [pow_succ']⟩
  have h2 : 2 ^ e = 2 := (hp.dvd_iff_eq (by norm_num)).mp hdvd
  have h4' : 2 ^ 2 ≤ 2 ^ e := pow_le_pow_right' (a := 2) (by norm_num) he
  simp at h4'
  omega

/-- The only prime divisor of `2 ^ e` (with `e ≠ 0`) is `2`. -/
theorem prime_of_mem_primeFactors_pow_two {e p : ℕ} (_he : e ≠ 0)
    (hp : p ∈ (2 ^ e).primeFactors) : p = 2 := by
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hdvd : p ∣ 2 ^ e := (Nat.mem_primeFactors.mp hp).2.1
  have hp2 : p ∣ 2 := hpp.dvd_of_dvd_pow hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h | h
  · exact absurd h hpp.ne_one
  · exact h


/-! ## The power-of-two witness -/

/-- Both tests hold for `q = 2^e` as soon as `4 ∣ T (2^e - n) + T n`. -/
theorem good_q_of_mod {n e : ℕ} (_hn : 1 ≤ n) (he : 2 ≤ e) (hmod : (T (2 ^ e - n) + T n) % 4 = 0) :
    ¬ (2 ^ e).Prime ∧
      (∀ p ∈ (2 ^ e).primeFactors,
        p ∣ ((Nat.digits p (2 ^ e - n)).map T).prod + ((Nat.digits p n).map T).prod) ∧
      (∀ p : ℕ, p.Prime → p ^ 2 ∣ 2 ^ e → p ^ 2 ∣ T (2 ^ e - n) + T n) := by
  refine ⟨not_prime_pow_two he, ?_, ?_⟩
  · intro p hp
    have hpe : p = 2 := prime_of_mem_primeFactors_pow_two (by omega) hp
    subst hpe
    simp [digitValue_two]
  · intro p hpp hpsq
    have hp_dvd : p ∣ 2 ^ e := dvd_trans (show p ∣ p ^ 2 from ⟨p, by ring⟩) hpsq
    have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow hp_dvd
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2
    · exact absurd h1 hpp.ne_one
    · rw [h2]
      simpa using Nat.dvd_of_mod_eq_zero hmod

/-- For `n ≥ 4` one of the two least powers of two above `n` passes both tests. -/
theorem exists_good_q (n : ℕ) (hn : 4 ≤ n) :
    ∃ q : ℕ, (n < q ∧ q ≤ n ^ 2 + 1) ∧ ¬ q.Prime ∧
      (∀ p ∈ q.primeFactors,
        p ∣ ((Nat.digits p (q - n)).map T).prod + ((Nat.digits p n).map T).prod) ∧
      (∀ p : ℕ, p.Prime → p ^ 2 ∣ q → p ^ 2 ∣ T (q - n) + T n) := by
  have hn0 : n ≠ 0 := by omega
  set k : ℕ := Nat.log 2 n + 1 with hk
  have hk_gt : n < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) n
  have hk_le : 2 ^ k ≤ 2 * n := by
    have hp := Nat.pow_log_le_self 2 hn0
    rw [hk, pow_succ]
    omega
  have hk2 : 2 ≤ k := by
    have hlog : 2 ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by norm_num) (x := 2) (y := n) (by rw [pow_two]; omega)
    omega
  have hk1_le : 2 ^ (k + 1) ≤ 4 * n := by
    rw [two_pow_succ_eq]
    omega
  rcases exists_pow2_works T (fun r => T_mod_four r) (by omega) hk_gt with hmod | hmod
  · refine ⟨2 ^ k, ⟨hk_gt, by nlinarith⟩, good_q_of_mod (by omega) hk2 hmod⟩
  · have hgt : n < 2 ^ (k + 1) := by rw [two_pow_succ_eq]; omega
    refine ⟨2 ^ (k + 1), ⟨hgt, by nlinarith⟩, good_q_of_mod (by omega) (by omega) hmod⟩

/-- Step `oeis-a248133.R1.H1`: no prime reflection witness implies a composite witness. -/
theorem H1_proof : H1 := by
  intro n hn3 hn274 hno
  rcases lt_or_ge n 4 with hlt | hge
  · have hn : n = 3 := by omega
    subst hn
    refine absurd ⟨5, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩ hno
    decide
  · obtain ⟨q, hq⟩ := exists_good_q n hge
    exact ⟨q, hq⟩

end OMA.A248133H1

/-- Step `oeis-a248133.R1.H1`: no prime reflection witness implies a composite witness. -/
theorem OMA.solution : OMA.R_oeis_a248133_R1.H1 := OMA.A248133H1.H1_proof
