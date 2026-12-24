import FormalConjectures.Paper.PartitionParity

-- Problem: Parities of partition numbers — odd
-- Upstream: formal-conjectures FormalConjectures/Paper/PartitionParity.lean:136 (declaration PartitionParity.bellaiche_green_soundararajan.odd)
-- Credit: @gearashi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/029f2122f27be4d713002e0c8ecd1fcc711dc712/proofs/PartitionParity.zheng.odd.lean (via LTS Wiki)

/-!
# The Bellaïche–Green–Soundararajan bound for odd partition numbers

The number of `n ≤ X` with `p(n)` odd is `≫ √X / log log X`.

This follows from the stronger bound `≫ √X` of Zheng (appendix to Ono–Swaminathan). Everything below except the
last theorem is the accepted Left to Solve proof of `PartitionParity.zheng.odd` linked above, copied without
changes. Only the last theorem, `OMA.solution`, is new: `√X / log log X ≤ √X` as soon as `log log X ≥ 1`.
-/


section Sec_mod1

/-
Scratch Module 1 & 2:
- Euler's pentagonal number theorem and Jacobi's cube identity via finite q-binomial theorem
- Partition generating function `eulerProd * partSeries = 1`
- Mod-2 coefficients of `C`, `C^3`, `C^12`, `C^5`, `C^7`
- `c5(d) = 1` for primes `d ≡ 5 (mod 24)` and `c7(s) = 1` for primes `s ≡ 7 (mod 24)`
-/

open Finset Polynomial PowerSeries
open scoped Classical

namespace ScratchMod1

/- ### Part 1: Finite q-binomial coefficients and homogenized q-binomial theorem -/

noncomputable def qBinom : ℕ → ℕ → Polynomial ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qBinom n (k + 1) + Polynomial.X ^ (n - k) * qBinom n k

lemma qBinom_zero_left (k : ℕ) : qBinom 0 (k + 1) = 0 := rfl

lemma qBinom_zero_right (n : ℕ) : qBinom n 0 = 1 := by
  cases n <;> rfl

lemma qBinom_of_gt : ∀ {n k : ℕ}, n < k → qBinom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [qBinom]
    rw [qBinom_of_gt (by omega), qBinom_of_gt (by omega)]
    ring

lemma qBinom_self : ∀ n : ℕ, qBinom n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [qBinom, Nat.sub_self, pow_zero, one_mul]
    rw [qBinom_of_gt (by omega), zero_add, qBinom_self n]

noncomputable def qFac (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n, (1 - Polynomial.X ^ (j + 1))

lemma qFac_zero : qFac 0 = 1 := by simp [qFac]

lemma qFac_succ (n : ℕ) : qFac (n + 1) = qFac n * (1 - Polynomial.X ^ (n + 1)) := by
  simp [qFac, Finset.prod_range_succ]

lemma qBinom_mul_qFac : ∀ (n k : ℕ), k ≤ n → qBinom n k * qFac k * qFac (n - k) = qFac n
  | 0, 0, _ => by simp [qBinom, qFac_zero]
  | n + 1, 0, _ => by simp [qBinom_zero_right, qFac_zero]
  | n + 1, k + 1, hk => by
    by_cases hkn : k = n
    · subst hkn
      simp [qBinom_self, qFac_zero]
    · have hk1 : k + 1 ≤ n := by omega
      have hkn' : k ≤ n := by omega
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub1, qBinom]
      have ih1 := qBinom_mul_qFac n (k + 1) hk1
      have ih2 := qBinom_mul_qFac n k hkn'
      have hf1 : qFac (n - k) = qFac (n - (k + 1)) * (1 - Polynomial.X ^ (n - k)) := by
        conv_lhs => rw [hsub2, qFac_succ]
        rw [← hsub2]
      have hf2 : qFac (k + 1) = qFac k * (1 - Polynomial.X ^ (k + 1)) := qFac_succ k
      calc
        (qBinom n (k + 1) + Polynomial.X ^ (n - k) * qBinom n k) * qFac (k + 1) * qFac (n - k)
          = qBinom n (k + 1) * qFac (k + 1) * (qFac (n - (k + 1)) * (1 - Polynomial.X ^ (n - k))) +
            Polynomial.X ^ (n - k) * (qBinom n k * (qFac k * (1 - Polynomial.X ^ (k + 1))) * qFac (n - k)) := by
              conv_lhs => rw [add_mul, add_mul]
              congr 1
              · rw [hf1]
              · rw [hf2]; ring
        _ = (qBinom n (k + 1) * qFac (k + 1) * qFac (n - (k + 1))) * (1 - Polynomial.X ^ (n - k)) +
            Polynomial.X ^ (n - k) * (qBinom n k * qFac k * qFac (n - k)) * (1 - Polynomial.X ^ (k + 1)) := by
              ring
        _ = qFac n * (1 - Polynomial.X ^ (n - k)) +
            Polynomial.X ^ (n - k) * qFac n * (1 - Polynomial.X ^ (k + 1)) := by
              rw [ih1, ih2]
        _ = qFac n * (1 - Polynomial.X ^ (n - k) * Polynomial.X ^ (k + 1)) := by ring
        _ = qFac n * (1 - Polynomial.X ^ (n + 1)) := by
              rw [← pow_add, show n - k + (k + 1) = n + 1 by omega]
        _ = qFac (n + 1) := (qFac_succ n).symm

lemma prod_C_add_X_pow_mul (a : Polynomial ℤ) : ∀ n : ℕ,
    ∏ j ∈ Finset.range n,
      (Polynomial.C a + Polynomial.C (Polynomial.X ^ j) * Polynomial.X : Polynomial (Polynomial ℤ)) =
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (qBinom n k * a ^ (n - k) * Polynomial.X ^ (k * (k - 1) / 2)) * Polynomial.X ^ k
  | 0 => by simp [qBinom]
  | n + 1 => by
    rw [Finset.prod_range_succ, prod_C_add_X_pow_mul a n]
    rw [mul_add, Finset.sum_mul, Finset.sum_mul]
    have hsplit_lhs1 :
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (qBinom n k * a ^ (n - k) * Polynomial.X ^ (k * (k - 1) / 2)) * Polynomial.X ^ k *
            Polynomial.C a =
        Polynomial.C (a ^ (n + 1)) +
        ∑ j ∈ Finset.range n,
          Polynomial.C (qBinom n (j + 1) * a ^ (n - j) * Polynomial.X ^ ((j + 1) * j / 2)) *
            Polynomial.X ^ (j + 1) := by
      rw [Finset.sum_range_succ']
      simp only [qBinom_zero_right, Nat.sub_zero, zero_mul, Nat.zero_div, pow_zero, mul_one,
        one_mul, ← map_mul, pow_succ]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hsub : n - (j + 1) + 1 = n - j := by omega
      have htri : (j + 1) * (j + 1 - 1) / 2 = (j + 1) * j / 2 := by simp
      rw [htri]
      calc
        Polynomial.C (qBinom n (j + 1) * a ^ (n - (j + 1)) * Polynomial.X ^ ((j + 1) * j / 2)) *
            Polynomial.X ^ (j + 1) * Polynomial.C a
          = Polynomial.C (qBinom n (j + 1) * (a ^ (n - (j + 1)) * a) * Polynomial.X ^ ((j + 1) * j / 2)) *
              Polynomial.X ^ (j + 1) := by simp only [map_mul]; ring
        _ = Polynomial.C (qBinom n (j + 1) * a ^ (n - j) * Polynomial.X ^ ((j + 1) * j / 2)) *
              Polynomial.X ^ (j + 1) := by rw [← pow_succ, hsub]
    have hsplit_lhs2 :
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (qBinom n k * a ^ (n - k) * Polynomial.X ^ (k * (k - 1) / 2)) * Polynomial.X ^ k *
            (Polynomial.C (Polynomial.X ^ n) * Polynomial.X) =
        (∑ j ∈ Finset.range n,
          Polynomial.C (Polynomial.X ^ (n - j) * qBinom n j * a ^ (n - j) * Polynomial.X ^ ((j + 1) * j / 2)) *
            Polynomial.X ^ (j + 1)) +
        Polynomial.C (Polynomial.X ^ ((n + 1) * n / 2)) * Polynomial.X ^ (n + 1) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hexp : j * (j - 1) / 2 + n = (n - j) + (j + 1) * j / 2 := by
          have h1 : 2 * (j * (j - 1) / 2) = j * (j - 1) := by
            have := Nat.even_mul_pred_self j
            exact Nat.two_mul_div_two_of_even this
          have h2 : 2 * ((j + 1) * j / 2) = (j + 1) * j := by
            have := Nat.even_mul_succ_self j
            rw [mul_comm] at this
            exact Nat.two_mul_div_two_of_even this
          have h3 : (j + 1) * j = j * (j - 1) + 2 * j := by
            cases j with
            | zero => simp
            | succ m => simp only [Nat.add_sub_cancel]; ring
          omega
        calc
          Polynomial.C (qBinom n j * a ^ (n - j) * Polynomial.X ^ (j * (j - 1) / 2)) * Polynomial.X ^ j *
              (Polynomial.C (Polynomial.X ^ n) * Polynomial.X)
            = Polynomial.C (qBinom n j * a ^ (n - j) * (Polynomial.X ^ (j * (j - 1) / 2) * Polynomial.X ^ n)) *
                (Polynomial.X ^ j * Polynomial.X) := by simp only [map_mul]; ring
          _ = Polynomial.C (Polynomial.X ^ (n - j) * qBinom n j * a ^ (n - j) * Polynomial.X ^ ((j + 1) * j / 2)) *
                Polynomial.X ^ (j + 1) := by
                rw [← pow_add, hexp, pow_add, ← pow_succ]
                congr 1; simp only [map_mul]; ring
      · simp only [qBinom_self, Nat.sub_self, pow_zero, one_mul, mul_one]
        have hexp : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
          have h1 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
            Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
          have h2 : 2 * ((n + 1) * n / 2) = (n + 1) * n := by
            have := Nat.even_mul_succ_self n; rw [mul_comm] at this
            exact Nat.two_mul_div_two_of_even this
          have h3 : (n + 1) * n = n * (n - 1) + 2 * n := by
            cases n with
            | zero => simp
            | succ m => simp only [Nat.add_sub_cancel]; ring
          omega
        calc
          Polynomial.C (Polynomial.X ^ (n * (n - 1) / 2)) * Polynomial.X ^ n *
              (Polynomial.C (Polynomial.X ^ n) * Polynomial.X)
            = Polynomial.C (Polynomial.X ^ (n * (n - 1) / 2) * Polynomial.X ^ n) *
                (Polynomial.X ^ n * Polynomial.X) := by simp only [map_mul]; ring
          _ = Polynomial.C (Polynomial.X ^ ((n + 1) * n / 2)) * Polynomial.X ^ (n + 1) := by
                rw [← pow_add, hexp, ← pow_succ]
    rw [hsplit_lhs1, hsplit_lhs2]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [qBinom_zero_right, qBinom_self, Nat.sub_zero, Nat.sub_self, zero_mul, Nat.zero_div,
      pow_zero, mul_one, one_mul, Nat.add_sub_cancel]
    have hmid :
        (∑ j ∈ Finset.range n,
          Polynomial.C (qBinom n (j + 1) * a ^ (n - j) * Polynomial.X ^ ((j + 1) * j / 2)) *
            Polynomial.X ^ (j + 1)) +
        (∑ j ∈ Finset.range n,
          Polynomial.C (Polynomial.X ^ (n - j) * qBinom n j * a ^ (n - j) * Polynomial.X ^ ((j + 1) * j / 2)) *
            Polynomial.X ^ (j + 1)) =
        ∑ j ∈ Finset.range n,
          Polynomial.C (qBinom (n + 1) (j + 1) * a ^ (n + 1 - (j + 1)) * Polynomial.X ^ ((j + 1) * j / 2)) *
            Polynomial.X ^ (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [qBinom, Nat.add_sub_add_right, ← add_mul, ← map_add]
    rw [← hmid]
    ring

def tri (k N : ℕ) : ℕ :=
  if N ≤ k then (k - N) * (k - N + 1) / 2 else (N - k) * (N - k - 1) / 2

lemma tri_identity {k N : ℕ} (hN : 1 ≤ N) (hk : k ≤ 2 * N) :
    (N - 1) * (2 * N - k) + k * (k - 1) / 2 = 3 * N * (N - 1) / 2 + tri k N := by
  have hk2 : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self k)
  have hN2 : 2 * (3 * N * (N - 1) / 2) = 3 * N * (N - 1) := by
    have hev : Even (3 * N * (N - 1)) := by
      rw [mul_assoc]
      exact (Nat.even_mul_pred_self N).mul_left 3
    exact Nat.two_mul_div_two_of_even hev
  unfold tri
  split_ifs with h
  · have ht2 : 2 * ((k - N) * (k - N + 1) / 2) = (k - N) * (k - N + 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (k - N))
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel] at hk2 ⊢
      zify [hN, hk, h] at hk2 hN2 ht2 ⊢
      linarith
  · have hlt : k < N := by omega
    have ht2 : 2 * ((N - k) * (N - k - 1) / 2) = (N - k) * (N - k - 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (N - k))
    have hNk1 : 1 ≤ N - k := by omega
    cases k with
    | zero =>
      simp only [Nat.sub_zero, zero_mul, Nat.zero_div, add_zero] at hk2 ht2 ⊢
      zify [hN] at hN2 ht2 ⊢
      linarith
    | succ k' =>
      have h1k : 1 ≤ k' + 1 := by omega
      zify [hN, hk, hlt.le, hNk1, h1k] at hk2 hN2 ht2 ⊢
      linarith

lemma finite_triple_product (N : ℕ) (hN : 1 ≤ N) :
    (1 - Polynomial.X : Polynomial (Polynomial ℤ)) *
      (∏ j ∈ Finset.range (N - 1), (Polynomial.C (Polynomial.X ^ (j + 1)) - Polynomial.X)) *
      (∏ j ∈ Finset.range N, (1 - Polynomial.C (Polynomial.X ^ (j + 1)) * Polynomial.X)) =
    ∑ k ∈ Finset.range (2 * N + 1),
      (-1 : Polynomial (Polynomial ℤ)) ^ k *
        Polynomial.C (qBinom (2 * N) k * Polynomial.X ^ (tri k N)) * Polynomial.X ^ k := by
  -- Evaluate `prod_C_add_X_pow_mul` at `a = X^(N-1)`, `n = 2*N`, and compose with `w ↦ -w`
  have hbase := prod_C_add_X_pow_mul (Polynomial.X ^ (N - 1)) (2 * N)
  have heval := congrArg (Polynomial.comp · (-Polynomial.X)) hbase
  simp only [Polynomial.prod_comp, Polynomial.sum_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp] at heval
  -- Simplify RHS of `heval`
  have hrhs :
      ∑ k ∈ Finset.range (2 * N + 1),
        Polynomial.C (qBinom (2 * N) k * (Polynomial.X ^ (N - 1)) ^ (2 * N - k) *
          Polynomial.X ^ (k * (k - 1) / 2)) * (-Polynomial.X) ^ k =
      Polynomial.C (Polynomial.X ^ (3 * N * (N - 1) / 2)) *
        ∑ k ∈ Finset.range (2 * N + 1),
          (-1 : Polynomial (Polynomial ℤ)) ^ k *
            Polynomial.C (qBinom (2 * N) k * Polynomial.X ^ (tri k N)) * Polynomial.X ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hnegX : (-Polynomial.X : Polynomial (Polynomial ℤ)) ^ k = (-1) ^ k * Polynomial.X ^ k := by
      rw [show (-Polynomial.X : Polynomial (Polynomial ℤ)) = (-1) * Polynomial.X by ring, mul_pow]
    rw [← pow_mul, mul_assoc (qBinom (2 * N) k), ← pow_add, tri_identity hN (by omega), pow_add,
      hnegX]
    simp only [map_mul]
    ring
  -- Split LHS product over `range (2*N)` into `[0, N-1)`, `{N-1}`, `[N, 2*N)`
  let qX : Polynomial ℤ := Polynomial.X
  let wX : Polynomial (Polynomial ℤ) := Polynomial.X
  have hlhs :
      ∏ j ∈ Finset.range (2 * N),
        (Polynomial.C (qX ^ (N - 1)) + Polynomial.C (qX ^ j) * (-wX)) =
      Polynomial.C (qX ^ (3 * N * (N - 1) / 2)) *
        ((1 - wX) *
          (∏ j ∈ Finset.range (N - 1), (Polynomial.C (qX ^ (j + 1)) - wX)) *
          (∏ j ∈ Finset.range N, (1 - Polynomial.C (qX ^ (j + 1)) * wX))) := by
    have hsplit1 : 2 * N = N + N := by omega
    have hsplit2 : N = (N - 1) + 1 := by omega
    rw [hsplit1, Finset.prod_range_add]
    conv_lhs =>
      enter [1]
      rw [hsplit2, Finset.prod_range_succ]
    -- Part A: j ∈ range (N - 1), factor out C (qX^j)
    have hA :
        ∏ j ∈ Finset.range (N - 1),
          (Polynomial.C (qX ^ (N - 1)) + Polynomial.C (qX ^ j) * (-wX)) =
        Polynomial.C (qX ^ ((N - 1) * (N - 2) / 2)) *
          ∏ j ∈ Finset.range (N - 1), (Polynomial.C (qX ^ (j + 1)) - wX) := by
      have hrev :
          ∏ j ∈ Finset.range (N - 1),
            (Polynomial.C (qX ^ (N - 1)) + Polynomial.C (qX ^ j) * (-wX)) =
          ∏ j ∈ Finset.range (N - 1),
            (Polynomial.C (qX ^ j) * (Polynomial.C (qX ^ (N - 1 - j)) - wX)) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [mul_sub, ← map_mul, ← pow_add, show j + (N - 1 - j) = N - 1 by omega]
        ring
      rw [hrev, Finset.prod_mul_distrib]
      congr 1
      · rw [← map_prod, Finset.prod_pow_eq_pow_sum]
        congr 1
        rw [Finset.sum_range_id, Nat.sub_sub]
      · refine Finset.prod_bij (fun j _ => N - 2 - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
        · intro j hj; rw [Finset.mem_range] at hj; exact ⟨N - 2 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_range] at hj; congr 3; omega
    -- Part B: j = N - 1
    have hB :
        (Polynomial.C (qX ^ (N - 1)) + Polynomial.C (qX ^ (N - 1)) * (-wX)) =
        Polynomial.C (qX ^ (N - 1)) * (1 - wX) := by ring
    -- Part C: j = N + i for i ∈ range N
    have hC :
        ∏ i ∈ Finset.range N,
          (Polynomial.C (qX ^ (N - 1)) + Polynomial.C (qX ^ (N + i)) * (-wX)) =
        Polynomial.C (qX ^ (N * (N - 1))) *
          ∏ i ∈ Finset.range N, (1 - Polynomial.C (qX ^ (i + 1)) * wX) := by
      have hfac :
          ∏ i ∈ Finset.range N,
            (Polynomial.C (qX ^ (N - 1)) + Polynomial.C (qX ^ (N + i)) * (-wX)) =
          ∏ i ∈ Finset.range N,
            (Polynomial.C (qX ^ (N - 1)) * (1 - Polynomial.C (qX ^ (i + 1)) * wX)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, ← pow_add, show N - 1 + (i + 1) = N + i by omega]
        ring
      rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← map_pow, ← pow_mul, mul_comm (N - 1) N]
    simp only [Nat.add_sub_cancel]
    rw [hA, hB, hC]
    have hexp : (N - 1) * (N - 2) / 2 + (N - 1) + N * (N - 1) = 3 * N * (N - 1) / 2 := by
      have h1 : 2 * ((N - 1) * (N - 2) / 2) = (N - 1) * (N - 2) := by
        have := Nat.even_mul_pred_self (N - 1)
        simpa [Nat.sub_sub] using Nat.two_mul_div_two_of_even this
      have h2 : 2 * (3 * N * (N - 1) / 2) = 3 * N * (N - 1) := by
        have hev : Even (3 * N * (N - 1)) := by
          rw [mul_assoc]; exact (Nat.even_mul_pred_self N).mul_left 3
        exact Nat.two_mul_div_two_of_even hev
      cases N with
      | zero => omega
      | succ m =>
        cases m with
        | zero => simp
        | succ m' =>
          simp only [Nat.add_sub_cancel, show m' + 1 + 1 - 2 = m' by omega] at h1 h2 ⊢
          nlinarith
    have hpow :
        Polynomial.C (qX ^ ((N - 1) * (N - 2) / 2)) *
          Polynomial.C (qX ^ (N - 1)) *
          Polynomial.C (qX ^ (N * (N - 1))) =
        Polynomial.C (qX ^ (3 * N * (N - 1) / 2)) := by
      rw [← map_mul, ← map_mul, ← pow_add, ← pow_add, hexp]
    rw [← hpow]
    ring
  change ∏ j ∈ Finset.range (2 * N), (Polynomial.C (qX ^ (N - 1)) + Polynomial.C (qX ^ j) * (-wX)) = _ at heval
  rw [hlhs, hrhs] at heval
  have hne : (Polynomial.C (Polynomial.X ^ (3 * N * (N - 1) / 2)) : Polynomial (Polynomial ℤ)) ≠ 0 := by
    simp
  exact mul_left_cancel₀ hne heval

/- ### Part 2: Euler product, Partition generating function, Pentagonal & Jacobi cube identities -/

lemma qFac_coeff_eq_of_le {m n : ℕ} (h : m ≤ n) :
    (qFac n).coeff m = (qFac m).coeff m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ k ih =>
    by_cases hmk : m ≤ k
    · rw [qFac_succ, mul_sub, mul_one, Polynomial.coeff_sub,
        Polynomial.coeff_mul_X_pow', if_neg (by omega), sub_zero]
      exact ih hmk
    · have hm : m = k + 1 := by omega
      subst hm; rfl

lemma qFac_coeff_eq_of_ge {m n₁ n₂ : ℕ} (h1 : m ≤ n₁) (h2 : m ≤ n₂) :
    (qFac n₁).coeff m = (qFac n₂).coeff m := by
  rw [qFac_coeff_eq_of_le h1, qFac_coeff_eq_of_le h2]

noncomputable def eulerProd : PowerSeries ℤ :=
  PowerSeries.mk fun m => (qFac m).coeff m

lemma coeff_eulerProd (m : ℕ) : eulerProd.coeff m = (qFac m).coeff m :=
  PowerSeries.coeff_mk m _

lemma coeff_eulerProd_eq_qFac {m n : ℕ} (h : m ≤ n) :
    eulerProd.coeff m = (qFac n).coeff m := by
  rw [coeff_eulerProd, qFac_coeff_eq_of_le h]

lemma constantCoeff_eulerProd : PowerSeries.constantCoeff eulerProd = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_eulerProd, qFac_zero, Polynomial.coeff_one_zero]

noncomputable def partSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Nat.partitionNumber n : ℤ)

lemma coeff_partSeries (n : ℕ) : partSeries.coeff n = (Nat.partitionNumber n : ℤ) :=
  PowerSeries.coeff_mk n _

lemma eulerProd_mul_partSeries : eulerProd * partSeries = 1 := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have : IsTopologicalRing ℤ :=
    { continuous_add := continuous_of_discreteTopology
      continuous_mul := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  open PowerSeries.WithPiTopology in
  have hpart : Nat.Partition.genFun (fun _ _ => (1 : ℤ)) = partSeries := by
    ext n
    simp [Nat.Partition.coeff_genFun, coeff_partSeries, Nat.partitionNumber]
  have hprod_part := Nat.Partition.hasProd_genFun (R := ℤ) (fun _ _ => (1 : ℤ))
  rw [hpart] at hprod_part
  have hprod_euler :
      HasProd (fun i : ℕ => (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)) eulerProd := by
    rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d
    refine tendsto_atTop_of_eventually_const (i₀ := Finset.range d) fun s hs => ?_
    have hsplit :
        ∏ i ∈ s, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ) =
        (∏ i ∈ Finset.range d, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)) *
        (∏ i ∈ s \ Finset.range d, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hs]
    rw [hsplit]
    have htail :
        ∀ t : Finset ℕ, (∀ i ∈ t, d ≤ i) →
        ∀ m ≤ d, (∏ i ∈ t, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)).coeff m =
          if m = 0 then 1 else 0 := by
      intro t ht
      induction t using Finset.induction_on with
      | empty =>
        intro m _
        simp [PowerSeries.coeff_one]
      | insert a t ha ih =>
        intro m hm
        rw [Finset.prod_insert ha, mul_comm, mul_sub, mul_one, map_sub,
          PowerSeries.coeff_mul_X_pow']
        have had : d ≤ a := ht a (Finset.mem_insert_self a t)
        rw [if_neg (by omega), sub_zero]
        exact ih (fun i hi => ht i (Finset.mem_insert_of_mem hi)) m hm
    rw [PowerSeries.coeff_mul]
    have hsum :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
          (∏ i ∈ Finset.range d, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)).coeff x.1 *
          (∏ i ∈ s \ Finset.range d, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)).coeff x.2 =
        (∏ i ∈ Finset.range d, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)).coeff d := by
      rw [Finset.sum_eq_single (d, 0)]
      · rw [htail (s \ Finset.range d) (fun i hi => by
          have := (Finset.mem_sdiff.mp hi).2; rw [Finset.mem_range] at this; omega) 0 (Nat.zero_le d)]
        simp
      · intro x hx hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hx2_ne : x.2 ≠ 0 := by intro h0; apply hne; ext <;> omega
        rw [htail (s \ Finset.range d) (fun i hi => by
          have := (Finset.mem_sdiff.mp hi).2; rw [Finset.mem_range] at this; omega) x.2 (by omega),
          if_neg hx2_ne, mul_zero]
      · intro hnot
        exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d))
    rw [hsum, coeff_eulerProd]
    have hcoe : (qFac d : PowerSeries ℤ) =
        ∏ i ∈ Finset.range d, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, qFac, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    rw [← hcoe, Polynomial.coeff_coe]
  have hmul := hprod_euler.mul hprod_part
  have hterm_one : ∀ i : ℕ,
      (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ) *
        (1 + ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) = 1 := by
    intro i
    ext n
    have hs := Nat.Partition.summable_genFun_term (R := ℤ) (fun _ _ => (1 : ℤ)) i
    have hgeom : ∀ m : ℕ,
        (1 + ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))).coeff m =
        if (i + 1) ∣ m then 1 else 0 := by
      intro m
      rw [map_add]
      have htsum_eq : (PowerSeries.coeff m) (∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) =
          ∑' j : ℕ, (PowerSeries.coeff m) ((1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) :=
        ((hs.hasSum).map (PowerSeries.coeff m) (PowerSeries.WithPiTopology.continuous_coeff ℤ m)).tsum_eq.symm
      rw [htsum_eq]
      by_cases hm0 : m = 0
      · subst hm0
        have hzero_fn : ∀ j : ℕ, (PowerSeries.coeff 0) ((1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) = 0 := by
          intro j
          rw [map_smul, PowerSeries.coeff_X_pow, if_neg (by positivity), smul_zero]
        simp only [hzero_fn, tsum_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_one, add_zero,
          dvd_zero, ↓reduceIte]
      · rw [PowerSeries.coeff_one, if_neg hm0, zero_add]
        by_cases hdvd : (i + 1) ∣ m
        · rcases hdvd with ⟨q, hq⟩
          have hqpos : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with rfl | hpos
            · simp at hq; omega
            · exact hpos
          rw [if_pos ⟨q, hq⟩, tsum_eq_single (q - 1)]
          · rw [map_smul, one_smul, PowerSeries.coeff_X_pow, if_pos]
            have hq1 : q - 1 + 1 = q := by omega
            rw [hq1, hq]
          · intro b hb
            rw [map_smul, one_smul, PowerSeries.coeff_X_pow, if_neg]
            intro heq
            have : b + 1 = q := mul_left_cancel₀ (Nat.succ_ne_zero i) (by linarith)
            omega
        · have hzero_fn : ∀ j : ℕ, (PowerSeries.coeff m) ((1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) = 0 := by
            intro j
            rw [map_smul, one_smul, PowerSeries.coeff_X_pow, if_neg]
            intro heq; exact hdvd ⟨j + 1, heq⟩
          simp only [if_neg hdvd, hzero_fn, tsum_zero]
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', hgeom n, PowerSeries.coeff_one]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [if_neg hn0]
      by_cases hle : i + 1 ≤ n
      · rw [if_pos hle, hgeom (n - (i + 1))]
        have hiff : (i + 1) ∣ n ↔ (i + 1) ∣ (n - (i + 1)) := by
          constructor
          · rintro ⟨q, hq⟩
            cases q with
            | zero => simp at hq; omega
            | succ q' =>
              have hmul' : (i + 1) * (q' + 1) = (i + 1) * q' + (i + 1) := by ring
              exact ⟨q', by omega⟩
          · rintro ⟨q, hq⟩; exact ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
        by_cases hd : (i + 1) ∣ n
        · rw [if_pos hd, if_pos (hiff.mp hd), sub_self]
        · rw [if_neg hd, if_neg (mt hiff.mpr hd), sub_self]
      · rw [if_neg hle, sub_zero]
        have hnd : ¬ (i + 1) ∣ n := fun ⟨q, hq⟩ => by
          cases q with
          | zero => simp at hq; omega
          | succ q' => nlinarith
        rw [if_neg hnd]
  have hprod_one : HasProd (fun _ : ℕ => (1 : PowerSeries ℤ)) 1 := hasProd_one
  have hmul' : HasProd (fun _ : ℕ => (1 : PowerSeries ℤ)) (eulerProd * partSeries) := by
    convert hmul using 1
    exact (funext hterm_one).symm
  exact hmul'.unique hprod_one

lemma coeff_mul_congr {R : Type*} [CommRing R] {f₁ f₂ g₁ g₂ : PowerSeries R} {M : ℕ}
    (hf : ∀ m ≤ M, f₁.coeff m = f₂.coeff m) (hg : ∀ m ≤ M, g₁.coeff m = g₂.coeff m) :
    ∀ m ≤ M, (f₁ * g₁).coeff m = (f₂ * g₂).coeff m := by
  intro m hm
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [hf x.1 (by omega), hg x.2 (by omega)]

lemma qFac_mul_qBinom_coeff {M N k m : ℕ} (hN : 2 * M + 2 ≤ N) (hk1 : N - M ≤ k)
    (hk2 : k ≤ N + M) (hm : m ≤ M) :
    (qFac N * qBinom (2 * N) k).coeff m = if m = 0 then 1 else 0 := by
  have hk_le : k ≤ 2 * N := by omega
  have hid := qBinom_mul_qFac (2 * N) k hk_le
  have hid2 : (qFac N * qBinom (2 * N) k) * (qFac k * qFac (2 * N - k)) = qFac N * qFac (2 * N) := by
    linear_combination qFac N * hid
  have hps : ((qFac N * qBinom (2 * N) k : Polynomial ℤ) : PowerSeries ℤ) *
      ((qFac k : Polynomial ℤ) * (qFac (2 * N - k) : Polynomial ℤ) : PowerSeries ℤ) =
      ((qFac N : Polynomial ℤ) * (qFac (2 * N) : Polynomial ℤ) : PowerSeries ℤ) := by
    exact_mod_cast hid2
  have hqfac_eq : ∀ n ≥ M, ∀ r ≤ M, ((qFac n : Polynomial ℤ) : PowerSeries ℤ).coeff r = eulerProd.coeff r := by
    intro n hn r hr
    rw [Polynomial.coeff_coe, ← coeff_eulerProd_eq_qFac (by omega)]
  have he2_l : ∀ r ≤ M,
      (((qFac k : Polynomial ℤ) : PowerSeries ℤ) * ((qFac (2 * N - k) : Polynomial ℤ) : PowerSeries ℤ)).coeff r =
      (eulerProd * eulerProd).coeff r :=
    coeff_mul_congr (hqfac_eq k (by omega)) (hqfac_eq (2 * N - k) (by omega))
  have he2_r : ∀ r ≤ M,
      (((qFac N : Polynomial ℤ) : PowerSeries ℤ) * ((qFac (2 * N) : Polynomial ℤ) : PowerSeries ℤ)).coeff r =
      (eulerProd * eulerProd).coeff r :=
    coeff_mul_congr (hqfac_eq N (by omega)) (hqfac_eq (2 * N) (by omega))
  have h1 : ∀ r ≤ M,
      (((qFac N * qBinom (2 * N) k : Polynomial ℤ) : PowerSeries ℤ) * (eulerProd * eulerProd)).coeff r =
      ((1 : PowerSeries ℤ) * (eulerProd * eulerProd)).coeff r := by
    intro r hr
    rw [one_mul, ← he2_r r hr, ← hps]
    exact (coeff_mul_congr (fun _ _ => rfl) he2_l r hr).symm
  have h2 := coeff_mul_congr h1 (fun _ _ => rfl) m hm (g₁ := partSeries * partSeries) (g₂ := partSeries * partSeries)
  have hcancel : (eulerProd * eulerProd) * (partSeries * partSeries) = 1 := by
    calc
      (eulerProd * eulerProd) * (partSeries * partSeries)
        = (eulerProd * partSeries) * (eulerProd * partSeries) := by ring
      _ = 1 * 1 := by rw [eulerProd_mul_partSeries]
      _ = 1 := one_mul 1
  rw [mul_assoc, hcancel, mul_one, mul_assoc, hcancel, mul_one, Polynomial.coeff_coe,
    PowerSeries.coeff_one] at h2
  exact h2

/- ### Jacobi's cube identity -/

lemma finite_jacobi_cube (N : ℕ) (hN : 1 ≤ N) :
    (-1 : Polynomial ℤ) ^ N * (1 - Polynomial.X ^ N) * (qFac (N - 1)) ^ 2 =
    ∑ k ∈ Finset.range (2 * N + 1),
      (-1 : Polynomial ℤ) ^ k * (k : Polynomial ℤ) * qBinom (2 * N) k * Polynomial.X ^ (tri k N) := by
  have hft := finite_triple_product N hN
  have hderiv := congrArg Polynomial.derivative hft
  have heval := congrArg (Polynomial.eval (1 : Polynomial ℤ)) hderiv
  -- Evaluate LHS derivative at w = 1: derivative ((1 - w) * G) at w = 1 is -G(1)
  set G : Polynomial (Polynomial ℤ) :=
    (∏ j ∈ Finset.range (N - 1), (Polynomial.C (Polynomial.X ^ (j + 1)) - Polynomial.X)) *
    (∏ j ∈ Finset.range N, (1 - Polynomial.C (Polynomial.X ^ (j + 1)) * Polynomial.X))
  have hlhs_deriv : Polynomial.derivative ((1 - Polynomial.X : Polynomial (Polynomial ℤ)) * G) =
      -G + (1 - Polynomial.X) * Polynomial.derivative G := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X]
    ring
  have hlhs_eval :
      Polynomial.eval (1 : Polynomial ℤ)
        (Polynomial.derivative ((1 - Polynomial.X : Polynomial (Polynomial ℤ)) * G)) =
      (-1 : Polynomial ℤ) ^ N * (1 - Polynomial.X ^ N) * (qFac (N - 1)) ^ 2 := by
    rw [hlhs_deriv, Polynomial.eval_add, Polynomial.eval_neg,
      Polynomial.eval_mul (p := (1 - Polynomial.X : Polynomial (Polynomial ℤ))),
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_mul, add_zero]
    simp only [G, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, mul_one]
    have h1 : ∏ j ∈ Finset.range (N - 1), (Polynomial.X ^ (j + 1) - 1 : Polynomial ℤ) =
        (-1 : Polynomial ℤ) ^ (N - 1) * qFac (N - 1) := by
      unfold qFac
      have hneg : ∀ j, (Polynomial.X ^ (j + 1) - 1 : Polynomial ℤ) = (-1) * (1 - Polynomial.X ^ (j + 1)) := by
        intro j; ring
      simp_rw [hneg]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have h2 : ∏ j ∈ Finset.range N, (1 - Polynomial.X ^ (j + 1) : Polynomial ℤ) =
        qFac (N - 1) * (1 - Polynomial.X ^ N) := by
      have hN' : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN', ← qFac, qFac_succ, ← hN']
    rw [h1, h2]
    have hsign : -((-1 : Polynomial ℤ) ^ (N - 1)) = (-1 : Polynomial ℤ) ^ N := by
      have hN' : N = (N - 1) + 1 := by omega
      conv_rhs => rw [hN', pow_succ]
      ring
    calc
      -((-1 : Polynomial ℤ) ^ (N - 1) * qFac (N - 1) * (qFac (N - 1) * (1 - Polynomial.X ^ N)))
        = (-((-1 : Polynomial ℤ) ^ (N - 1))) * (1 - Polynomial.X ^ N) * (qFac (N - 1)) ^ 2 := by ring
      _ = (-1 : Polynomial ℤ) ^ N * (1 - Polynomial.X ^ N) * (qFac (N - 1)) ^ 2 := by rw [hsign]
  -- Evaluate RHS derivative at w = 1
  have hrhs_eval :
      Polynomial.eval (1 : Polynomial ℤ)
        (Polynomial.derivative
          (∑ k ∈ Finset.range (2 * N + 1),
            (-1 : Polynomial (Polynomial ℤ)) ^ k *
              Polynomial.C (qBinom (2 * N) k * Polynomial.X ^ (tri k N)) * Polynomial.X ^ k)) =
      ∑ k ∈ Finset.range (2 * N + 1),
        (-1 : Polynomial ℤ) ^ k * (k : Polynomial ℤ) * qBinom (2 * N) k * Polynomial.X ^ (tri k N) := by
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcoeff_C : (-1 : Polynomial (Polynomial ℤ)) ^ k *
        Polynomial.C (qBinom (2 * N) k * Polynomial.X ^ (tri k N)) =
        Polynomial.C ((-1 : Polynomial ℤ) ^ k * qBinom (2 * N) k * Polynomial.X ^ (tri k N)) := by
      simp only [map_mul, map_pow, map_neg, map_one]; ring
    rw [hcoeff_C, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    ring
  rw [mul_assoc] at hft
  rw [show (1 - Polynomial.X) * (∏ j ∈ Finset.range (N - 1), (Polynomial.C (Polynomial.X ^ (j + 1)) - Polynomial.X)) *
      (∏ j ∈ Finset.range N, (1 - Polynomial.C (Polynomial.X ^ (j + 1)) * Polynomial.X)) =
      (1 - Polynomial.X) * G by simp [G, mul_assoc]] at heval
  rw [hlhs_eval, hrhs_eval] at heval
  exact heval

lemma eulerProd_cube_coeff (m : ℕ) :
    (eulerProd ^ 3).coeff m =
      ∑ n ∈ Finset.range (m + 1), if n * (n + 1) / 2 = m then (-1 : ℤ) ^ n * (2 * n + 1) else 0 := by
  set M : ℕ := m + 1
  set N : ℕ := 2 * M + 2
  have hN1 : 1 ≤ N := by omega
  have hfc := congrArg (qFac N * ·) (finite_jacobi_cube N hN1)
  have hlhs_coeff :
      (qFac N * ((-1 : Polynomial ℤ) ^ N * (1 - Polynomial.X ^ N) * (qFac (N - 1)) ^ 2)).coeff m =
      (-1 : ℤ) ^ N * (eulerProd ^ 3).coeff m := by
    have hrew : qFac N * ((-1 : Polynomial ℤ) ^ N * (1 - Polynomial.X ^ N) * (qFac (N - 1)) ^ 2) =
        (-1 : Polynomial ℤ) ^ N * ((1 - Polynomial.X ^ N) * (qFac N * qFac (N - 1) * qFac (N - 1))) := by
      ring
    rw [hrew, show (-1 : Polynomial ℤ) ^ N = Polynomial.C ((-1 : ℤ) ^ N) by simp,
      Polynomial.coeff_C_mul, sub_mul, one_mul, Polynomial.coeff_sub,
      show Polynomial.X ^ N * (qFac N * qFac (N - 1) * qFac (N - 1)) =
        (qFac N * qFac (N - 1) * qFac (N - 1)) * Polynomial.X ^ N by ring,
      Polynomial.coeff_mul_X_pow', if_neg (by omega), sub_zero]
    congr 1
    have hqfac_eq : ∀ n ≥ m, ∀ r ≤ m,
        ((qFac n : Polynomial ℤ) : PowerSeries ℤ).coeff r = eulerProd.coeff r := by
      intro n hn r hr
      rw [Polynomial.coeff_coe, ← coeff_eulerProd_eq_qFac (by omega)]
    have h3 : (qFac N * qFac (N - 1) * qFac (N - 1) : Polynomial ℤ).coeff m =
        ((eulerProd * eulerProd) * eulerProd).coeff m := by
      rw [← Polynomial.coeff_coe]
      push_cast
      exact coeff_mul_congr
        (coeff_mul_congr (hqfac_eq N (by omega)) (hqfac_eq (N - 1) (by omega)))
        (hqfac_eq (N - 1) (by omega)) m le_rfl
    rw [h3]
    congr 1; ring
  rw [Finset.mul_sum] at hfc
  have hcoeff_eq := congrArg (fun p : Polynomial ℤ => p.coeff m) hfc
  rw [hlhs_coeff, Polynomial.finsetSum_coeff] at hcoeff_eq
  have hterm : ∀ k ∈ Finset.range (2 * N + 1),
      (qFac N * ((-1 : Polynomial ℤ) ^ k * (k : Polynomial ℤ) * qBinom (2 * N) k *
        Polynomial.X ^ (tri k N))).coeff m =
      if tri k N = m then (-1 : ℤ) ^ k * (k : ℤ) else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hrew : qFac N * ((-1 : Polynomial ℤ) ^ k * (k : Polynomial ℤ) * qBinom (2 * N) k *
        Polynomial.X ^ (tri k N)) =
        Polynomial.C ((-1 : ℤ) ^ k * (k : ℤ)) * ((qFac N * qBinom (2 * N) k) * Polynomial.X ^ (tri k N)) := by
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
    rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
    by_cases hle : tri k N ≤ m
    · rw [if_pos hle]
      have hk_bd : N - M ≤ k ∧ k ≤ N + M := by
        unfold tri at hle
        split_ifs at hle with h
        · have : k - N ≤ m := by
            by_contra hgt; push Not at hgt
            have h1 : m + 1 ≤ k - N := by omega
            have h2 : (m + 1) * (m + 2) / 2 ≤ (k - N) * (k - N + 1) / 2 :=
              Nat.div_le_div_right (Nat.mul_le_mul h1 (by omega))
            have h3 : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) :=
              Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (m + 1))
            nlinarith
          omega
        · have : N - k ≤ m + 1 := by
            by_contra hgt; push Not at hgt
            have h1 : m + 2 ≤ N - k := by omega
            have h2 : (m + 2) * (m + 1) / 2 ≤ (N - k) * (N - k - 1) / 2 :=
              Nat.div_le_div_right (Nat.mul_le_mul h1 (by omega))
            have h3 : 2 * ((m + 2) * (m + 1) / 2) = (m + 2) * (m + 1) := by
              have := Nat.even_mul_succ_self (m + 1); rw [mul_comm] at this
              exact Nat.two_mul_div_two_of_even this
            nlinarith
          omega
      rw [qFac_mul_qBinom_coeff (M := M) (by omega) hk_bd.1 hk_bd.2 (by omega)]
      by_cases heq : tri k N = m
      · rw [if_pos (by omega), mul_one, if_pos heq]
      · rw [if_neg (by omega), mul_zero, if_neg heq]
    · rw [if_neg hle, mul_zero, if_neg (by omega)]
  rw [Finset.sum_congr rfl hterm] at hcoeff_eq
  -- Pair k = N + n and k' = N - 1 - n for n ∈ range N (and note k = 2*N has tri (2*N) N = N*(N+1)/2 > m)
  have h2N : tri (2 * N) N ≠ m := by
    unfold tri
    rw [if_pos (by omega), show 2 * N - N = N by omega]
    have h2 : 2 * (N * (N + 1) / 2) = N * (N + 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self N)
    have hNm : m < N := by omega
    nlinarith only [h2, hNm]
  rw [Finset.sum_range_succ, if_neg h2N, add_zero] at hcoeff_eq
  have hsplit :
      ∑ k ∈ Finset.range (2 * N), (if tri k N = m then (-1 : ℤ) ^ k * (k : ℤ) else 0) =
      ∑ n ∈ Finset.range N,
        ((if tri (N + n) N = m then (-1 : ℤ) ^ (N + n) * ((N + n : ℕ) : ℤ) else 0) +
         (if tri (N - 1 - n) N = m then (-1 : ℤ) ^ (N - 1 - n) * ((N - 1 - n : ℕ) : ℤ) else 0)) := by
    rw [show 2 * N = N + N by omega, Finset.sum_range_add, Finset.sum_add_distrib, add_comm]
    congr 1
    refine Finset.sum_bij (fun k _ => N - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_range] at hk₁ hk₂; omega
    · intro n hn; rw [Finset.mem_range] at hn; exact ⟨N - 1 - n, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_range] at hk; congr 3 <;> omega
  rw [hsplit] at hcoeff_eq
  have hpair : ∀ n ∈ Finset.range N,
      (if tri (N + n) N = m then (-1 : ℤ) ^ (N + n) * ((N + n : ℕ) : ℤ) else 0) +
      (if tri (N - 1 - n) N = m then (-1 : ℤ) ^ (N - 1 - n) * ((N - 1 - n : ℕ) : ℤ) else 0) =
      (-1 : ℤ) ^ N * (if n * (n + 1) / 2 = m then (-1 : ℤ) ^ n * (2 * (n : ℤ) + 1) else 0) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have ht1 : tri (N + n) N = n * (n + 1) / 2 := by
      unfold tri; rw [if_pos (by omega), Nat.add_sub_cancel_left]
    have ht2 : tri (N - 1 - n) N = n * (n + 1) / 2 := by
      unfold tri
      rw [if_neg (by omega), show N - (N - 1 - n) = n + 1 by omega, show n + 1 - 1 = n by omega, mul_comm]
    rw [ht1, ht2]
    by_cases hm : n * (n + 1) / 2 = m
    · rw [if_pos hm, if_pos hm, if_pos hm]
      have hs1 : (-1 : ℤ) ^ (N + n) = (-1 : ℤ) ^ N * (-1 : ℤ) ^ n := pow_add (-1) N n
      have hs2 : (-1 : ℤ) ^ (N - 1 - n) = -((-1 : ℤ) ^ N * (-1 : ℤ) ^ n) := by
        have heq : (N - 1 - n) + (n + 1) = N := by omega
        have h1 : (-1 : ℤ) ^ (N - 1 - n) * (-1 : ℤ) ^ (n + 1) = (-1 : ℤ) ^ N := by
          rw [← pow_add, heq]
        have h2 : (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) := by rw [pow_succ]; ring
        have hsq : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [h2] at h1
        calc
          (-1 : ℤ) ^ (N - 1 - n)
            = (-1 : ℤ) ^ (N - 1 - n) * ((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) := by rw [hsq, mul_one]
          _ = -(((-1 : ℤ) ^ (N - 1 - n) * -((-1 : ℤ) ^ n)) * (-1 : ℤ) ^ n) := by ring
          _ = -((-1 : ℤ) ^ N * (-1 : ℤ) ^ n) := by rw [h1]
      rw [hs1, hs2]
      have hsubN : ((N - 1 - n : ℕ) : ℤ) = (N : ℤ) - 1 - (n : ℤ) := by omega
      have haddN : ((N + n : ℕ) : ℤ) = (N : ℤ) + (n : ℤ) := by omega
      rw [hsubN, haddN]
      ring
    · simp [hm]
  rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum] at hcoeff_eq
  have hsign_ne : (-1 : ℤ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  have hcancel := mul_left_cancel₀ hsign_ne hcoeff_eq
  rw [hcancel]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun n hn hnot => ?_
  rw [Finset.mem_range] at hn hnot
  rw [if_neg]
  intro heq
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hge : m + 1 ≤ n := by omega
  nlinarith only [heq, h2, hge]

/- ### Euler's pentagonal number theorem -/

def pent (k N : ℕ) : ℕ := 3 * tri k N + k - (N - 1)

lemma pent_ge_aux {k N : ℕ} (hN : 1 ≤ N) (_hk : k ≤ 2 * N) :
    N - 1 ≤ 3 * tri k N + k := by
  unfold tri
  split_ifs with h
  · omega
  · have hlt : k < N := by omega
    have h2 : 2 * ((N - k) * (N - k - 1) / 2) = (N - k) * (N - k - 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (N - k))
    set d := N - k
    have hd1 : 1 ≤ d := by omega
    have h3 : 2 * d - 2 ≤ 3 * (d * (d - 1)) := by
      cases d with
      | zero => omega
      | succ d' =>
        simp only [Nat.add_sub_cancel]
        have : 2 * (d' + 1) - 2 = 2 * d' := by omega
        rw [this]
        nlinarith only []
    omega

lemma pent_eq_int {k N : ℕ} (hN : 1 ≤ N) (hk : k ≤ 2 * N) :
    2 * (pent k N : ℤ) = ((k : ℤ) - (N : ℤ) + 1) * (3 * ((k : ℤ) - (N : ℤ) + 1) - 1) := by
  have hge := pent_ge_aux hN hk
  unfold pent tri at hge ⊢
  split_ifs at hge ⊢ with h
  · have h2 : 2 * ((k - N) * (k - N + 1) / 2) = (k - N) * (k - N + 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (k - N))
    zify [hN, h, hge] at h2 ⊢
    linarith
  · have hlt : k < N := by omega
    have h2 : 2 * ((N - k) * (N - k - 1) / 2) = (N - k) * (N - k - 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (N - k))
    have hNk1 : 1 ≤ N - k := by omega
    zify [hN, hlt.le, hNk1, hge] at h2 ⊢
    linarith

lemma finite_pentagonal (N : ℕ) (hN : 1 ≤ N) :
    qFac (3 * N + 1) =
    (1 - Polynomial.X ^ (3 * N - 1)) *
      ∑ k ∈ Finset.range (2 * N + 1),
        (-1 : Polynomial ℤ) ^ ((N - 1) + k) *
          (qFac N * qBinom (2 * N) k).comp (Polynomial.X ^ 3) * Polynomial.X ^ (pent k N) := by
  -- Apply hom φ : Polynomial (Polynomial ℤ) →+* Polynomial ℤ sending inner X ↦ X^3 and outer X ↦ X
  let φ : Polynomial (Polynomial ℤ) →+* Polynomial ℤ :=
    Polynomial.eval₂RingHom (Polynomial.compRingHom (Polynomial.X ^ 3)) Polynomial.X
  have hft := congrArg φ (finite_triple_product N hN)
  have hφ_C : ∀ p : Polynomial ℤ, φ (Polynomial.C p) = p.comp (Polynomial.X ^ 3) := fun p => by
    simp [φ]
  have hφ_X : φ Polynomial.X = Polynomial.X := by simp [φ]
  -- Evaluate LHS of hft
  have hlhs :
      φ ((1 - Polynomial.X : Polynomial (Polynomial ℤ)) *
        (∏ j ∈ Finset.range (N - 1), (Polynomial.C (Polynomial.X ^ (j + 1)) - Polynomial.X)) *
        (∏ j ∈ Finset.range N, (1 - Polynomial.C (Polynomial.X ^ (j + 1)) * Polynomial.X))) =
      (-1 : Polynomial ℤ) ^ (N - 1) * Polynomial.X ^ (N - 1) *
        ((1 - Polynomial.X) *
          (∏ j ∈ Finset.range (N - 1), (1 - Polynomial.X ^ (3 * j + 2))) *
          (∏ j ∈ Finset.range N, (1 - Polynomial.X ^ (3 * j + 4)))) := by
    simp only [map_mul, map_sub, map_one, map_prod, hφ_C, hφ_X, Polynomial.pow_comp,
      Polynomial.X_comp, ← pow_mul]
    have hA :
        ∏ j ∈ Finset.range (N - 1), (Polynomial.X ^ (3 * (j + 1)) - Polynomial.X) =
        (-1 : Polynomial ℤ) ^ (N - 1) * Polynomial.X ^ (N - 1) *
          ∏ j ∈ Finset.range (N - 1), (1 - Polynomial.X ^ (3 * j + 2)) := by
      have hfac : ∀ j, (Polynomial.X ^ (3 * (j + 1)) - Polynomial.X : Polynomial ℤ) =
          ((-1 : Polynomial ℤ) * Polynomial.X) * (1 - Polynomial.X ^ (3 * j + 2)) := by
        intro j
        rw [mul_sub, mul_one, mul_assoc, ← pow_succ']
        have : 3 * (j + 1) = 3 * j + 2 + 1 := by omega
        rw [this]; ring
      simp_rw [hfac]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_pow]
    have hB :
        ∏ j ∈ Finset.range N, (1 - Polynomial.X ^ (3 * (j + 1)) * Polynomial.X : Polynomial ℤ) =
        ∏ j ∈ Finset.range N, (1 - Polynomial.X ^ (3 * j + 4) : Polynomial ℤ) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← pow_succ, show 3 * (j + 1) + 1 = 3 * j + 4 by omega]
    rw [hA, hB]; ring
  -- Evaluate RHS of hft
  have hrhs :
      φ (∑ k ∈ Finset.range (2 * N + 1),
        (-1 : Polynomial (Polynomial ℤ)) ^ k *
          Polynomial.C (qBinom (2 * N) k * Polynomial.X ^ (tri k N)) * Polynomial.X ^ k) =
      Polynomial.X ^ (N - 1) *
        ∑ k ∈ Finset.range (2 * N + 1),
          (-1 : Polynomial ℤ) ^ k * (qBinom (2 * N) k).comp (Polynomial.X ^ 3) *
            Polynomial.X ^ (pent k N) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp only [map_mul, map_pow, map_neg, map_one, hφ_C, hφ_X, Polynomial.X_comp, ← pow_mul]
    have hkle : k ≤ 2 * N := by omega
    have hge := pent_ge_aux hN hkle
    have hexp : 3 * tri k N + k = (N - 1) + pent k N := by unfold pent; omega
    calc
      (-1 : Polynomial ℤ) ^ k * ((qBinom (2 * N) k).comp (Polynomial.X ^ 3) * Polynomial.X ^ (3 * tri k N)) *
          Polynomial.X ^ k
        = (-1 : Polynomial ℤ) ^ k * (qBinom (2 * N) k).comp (Polynomial.X ^ 3) *
            (Polynomial.X ^ (3 * tri k N) * Polynomial.X ^ k) := by ring
      _ = (-1 : Polynomial ℤ) ^ k * (qBinom (2 * N) k).comp (Polynomial.X ^ 3) *
            (Polynomial.X ^ (N - 1) * Polynomial.X ^ (pent k N)) := by
            rw [← pow_add, hexp, pow_add]
      _ = Polynomial.X ^ (N - 1) *
            ((-1 : Polynomial ℤ) ^ k * (qBinom (2 * N) k).comp (Polynomial.X ^ 3) * Polynomial.X ^ (pent k N)) := by
            ring
  rw [hlhs, hrhs] at hft
  -- Multiply both sides by (qFac N).comp (X^3) * (1 - X^(3*N - 1)) * (-1)^(N-1)
  have hmul := congrArg (fun p =>
    (-1 : Polynomial ℤ) ^ (N - 1) * (qFac N).comp (Polynomial.X ^ 3) * (1 - Polynomial.X ^ (3 * N - 1)) * p) hft
  -- Cancel X^(N - 1)
  have hXne : (Polynomial.X ^ (N - 1) : Polynomial ℤ) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  -- Check that product on LHS equals X^(N-1) * qFac (3*N + 1)
  have hqfac_split :
      (qFac N).comp (Polynomial.X ^ 3) * (1 - Polynomial.X ^ (3 * N - 1)) *
        ((1 - Polynomial.X) *
          (∏ j ∈ Finset.range (N - 1), (1 - Polynomial.X ^ (3 * j + 2))) *
          (∏ j ∈ Finset.range N, (1 - Polynomial.X ^ (3 * j + 4)))) =
      qFac (3 * N + 1) := by
    have hqN : (qFac N).comp (Polynomial.X ^ 3) =
        ∏ j ∈ Finset.range N, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 3)) := by
      unfold qFac
      rw [Polynomial.prod_comp]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp,
        ← pow_mul]
      rw [show 3 * (j + 1) = 3 * j + 3 by omega]
    have hmod2 : (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * N - 1)) *
        (∏ j ∈ Finset.range (N - 1), (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 2))) =
        ∏ j ∈ Finset.range N, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 2)) := by
      have hN' : N = (N - 1) + 1 := by omega
      conv_rhs => rw [hN', Finset.prod_range_succ]
      rw [mul_comm, show 3 * (N - 1) + 2 = 3 * N - 1 by omega]
    have hmod1_all : ∀ M : ℕ, (1 - (Polynomial.X : Polynomial ℤ)) *
        (∏ j ∈ Finset.range M, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 4))) =
        (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * M + 1)) *
        ∏ j ∈ Finset.range M, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have : 3 * m + 4 = 3 * (m + 1) + 1 := by omega
        rw [this]
        linear_combination (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * (m + 1) + 1)) * ih
    have hmod1 := hmod1_all N
    have h3N_all : ∀ M : ℕ,
        (∏ j ∈ Finset.range M, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1))) *
        (∏ j ∈ Finset.range M, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 2))) *
        (∏ j ∈ Finset.range M, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 3))) =
        qFac (3 * M) := by
      intro M
      induction M with
      | zero => simp [qFac]
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
        rw [show 3 * (m + 1) = 3 * m + 3 by omega, qFac_succ, qFac_succ, qFac_succ]
        linear_combination (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * m + 1)) *
          (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * m + 2)) *
          (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * m + 3)) * ih
    have h3N := h3N_all N
    rw [hqN]
    let qX : Polynomial ℤ := Polynomial.X
    change (∏ j ∈ Finset.range N, (1 - qX ^ (3 * j + 3))) * (1 - qX ^ (3 * N - 1)) *
          ((1 - qX) * (∏ j ∈ Finset.range (N - 1), (1 - qX ^ (3 * j + 2))) *
            (∏ j ∈ Finset.range N, (1 - qX ^ (3 * j + 4)))) = qFac (3 * N + 1)
    calc
      (∏ j ∈ Finset.range N, (1 - qX ^ (3 * j + 3))) * (1 - qX ^ (3 * N - 1)) *
          ((1 - qX) * (∏ j ∈ Finset.range (N - 1), (1 - qX ^ (3 * j + 2))) *
            (∏ j ∈ Finset.range N, (1 - qX ^ (3 * j + 4))))
        = ((1 - qX) * (∏ j ∈ Finset.range N, (1 - qX ^ (3 * j + 4)))) *
          ((1 - qX ^ (3 * N - 1)) * (∏ j ∈ Finset.range (N - 1), (1 - qX ^ (3 * j + 2)))) *
          (∏ j ∈ Finset.range N, (1 - qX ^ (3 * j + 3))) := by ring
      _ = (1 - qX ^ (3 * N + 1)) *
          ((∏ j ∈ Finset.range N, (1 - qX ^ (3 * j + 1))) *
            (∏ j ∈ Finset.range N, (1 - qX ^ (3 * j + 2))) *
            (∏ j ∈ Finset.range N, (1 - qX ^ (3 * j + 3)))) := by
            rw [hmod1, hmod2]; ring
      _ = (1 - qX ^ (3 * N + 1)) * qFac (3 * N) := by rw [h3N]
      _ = qFac (3 * N + 1) := by rw [qFac_succ, mul_comm]
  have hsign2 : (-1 : Polynomial ℤ) ^ (N - 1) * (-1 : Polynomial ℤ) ^ (N - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  apply mul_left_cancel₀ hXne
  calc
    Polynomial.X ^ (N - 1) * qFac (3 * N + 1)
      = ((-1 : Polynomial ℤ) ^ (N - 1) * (-1 : Polynomial ℤ) ^ (N - 1)) *
          (Polynomial.X ^ (N - 1) *
            ((qFac N).comp (Polynomial.X ^ 3) * (1 - Polynomial.X ^ (3 * N - 1)) *
              ((1 - Polynomial.X) *
                (∏ j ∈ Finset.range (N - 1), (1 - Polynomial.X ^ (3 * j + 2))) *
                (∏ j ∈ Finset.range N, (1 - Polynomial.X ^ (3 * j + 4)))))) := by
        rw [hsign2, one_mul, hqfac_split]
    _ = (-1 : Polynomial ℤ) ^ (N - 1) * (qFac N).comp (Polynomial.X ^ 3) * (1 - Polynomial.X ^ (3 * N - 1)) *
          ((-1 : Polynomial ℤ) ^ (N - 1) * Polynomial.X ^ (N - 1) *
            ((1 - Polynomial.X) *
              (∏ j ∈ Finset.range (N - 1), (1 - Polynomial.X ^ (3 * j + 2))) *
              (∏ j ∈ Finset.range N, (1 - Polynomial.X ^ (3 * j + 4))))) := by ring
    _ = (-1 : Polynomial ℤ) ^ (N - 1) * (qFac N).comp (Polynomial.X ^ 3) * (1 - Polynomial.X ^ (3 * N - 1)) *
          (Polynomial.X ^ (N - 1) *
            ∑ k ∈ Finset.range (2 * N + 1),
              (-1 : Polynomial ℤ) ^ k * (qBinom (2 * N) k).comp (Polynomial.X ^ 3) *
                Polynomial.X ^ (pent k N)) := hmul
    _ = Polynomial.X ^ (N - 1) * (1 - Polynomial.X ^ (3 * N - 1)) *
          ((-1 : Polynomial ℤ) ^ (N - 1) * (qFac N).comp (Polynomial.X ^ 3) *
            ∑ k ∈ Finset.range (2 * N + 1),
              (-1 : Polynomial ℤ) ^ k * (qBinom (2 * N) k).comp (Polynomial.X ^ 3) *
                Polynomial.X ^ (pent k N)) := by ring
    _ = Polynomial.X ^ (N - 1) *
          ((1 - Polynomial.X ^ (3 * N - 1)) *
            ∑ k ∈ Finset.range (2 * N + 1),
              (-1 : Polynomial ℤ) ^ (N - 1 + k) *
                (qFac N * qBinom (2 * N) k).comp (Polynomial.X ^ 3) * Polynomial.X ^ (pent k N)) := by
        rw [mul_assoc (Polynomial.X ^ (N - 1)), Finset.mul_sum]
        congr 2
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_add, Polynomial.mul_comp]
        ring

lemma eulerProd_pentagonal_mod2 (m : ℕ) :
    (PowerSeries.map (Int.castRingHom (ZMod 2)) eulerProd).coeff m =
      if ∃ z : ℤ, z * (3 * z - 1) = 2 * (m : ℤ) then 1 else 0 := by
  set M : ℕ := m + 1
  set N : ℕ := 2 * M + 2
  have hN1 : 1 ≤ N := by omega
  have hfp := congrArg (fun p : Polynomial ℤ => p.coeff m) (finite_pentagonal N hN1)
  rw [← coeff_eulerProd_eq_qFac (by omega)] at hfp
  rw [sub_mul, one_mul, Polynomial.coeff_sub,
    show Polynomial.X ^ (3 * N - 1) * _ = _ * Polynomial.X ^ (3 * N - 1) from mul_comm _ _,
    Polynomial.coeff_mul_X_pow', if_neg (by omega), sub_zero, Polynomial.finsetSum_coeff] at hfp
  have hterm : ∀ k ∈ Finset.range (2 * N + 1),
      ((-1 : Polynomial ℤ) ^ (N - 1 + k) *
        (qFac N * qBinom (2 * N) k).comp (Polynomial.X ^ 3) * Polynomial.X ^ (pent k N)).coeff m =
      if pent k N = m then (-1 : ℤ) ^ (N - 1 + k) else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hrew : (-1 : Polynomial ℤ) ^ (N - 1 + k) *
        (qFac N * qBinom (2 * N) k).comp (Polynomial.X ^ 3) * Polynomial.X ^ (pent k N) =
        Polynomial.C ((-1 : ℤ) ^ (N - 1 + k)) *
          ((qFac N * qBinom (2 * N) k).comp (Polynomial.X ^ 3) * Polynomial.X ^ (pent k N)) := by
      simp only [map_pow, map_neg, map_one]; ring
    rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
    by_cases hle : pent k N ≤ m
    · rw [if_pos hle]
      -- If pent k N ≤ m, then N - M ≤ k ≤ N + M
      have hz := pent_eq_int hN1 (by omega : k ≤ 2 * N)
      have hk_bd : N - M ≤ k ∧ k ≤ N + M := by
        set z : ℤ := (k : ℤ) - (N : ℤ) + 1
        have hbd : z * (3 * z - 1) ≤ 2 * (m : ℤ) := by linarith
        have hz_lo : -(m : ℤ) ≤ z := by nlinarith
        have hz_hi : z ≤ (m : ℤ) + 1 := by nlinarith
        omega
      -- Evaluate coeff (m - pent k N) of (qFac N * qBinom (2*N) k).comp (X^3)
      have hcomp_coeff : ∀ (p : Polynomial ℤ) (r : ℕ),
          (p.comp (Polynomial.X ^ 3)).coeff r = if 3 ∣ r then p.coeff (r / 3) else 0 := by
        intro p r
        induction p using Polynomial.induction_on' with
        | add p q ihp ihq =>
          rw [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, Polynomial.coeff_add]
          split_ifs <;> simp
        | monomial n a =>
          rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial,
            Polynomial.coeff_monomial, Polynomial.coeff_monomial]
          by_cases hd : 3 ∣ r
          · rw [if_pos hd]
            rcases hd with ⟨q, rfl⟩
            rw [Nat.mul_div_cancel_left q (by omega)]
            by_cases hnq : 3 * n = 3 * q
            · rw [if_pos hnq, if_pos (by omega)]
            · rw [if_neg hnq, if_neg (by omega)]
          · rw [if_neg hd, if_neg]
            intro heq; exact hd ⟨n, by omega⟩
      rw [hcomp_coeff]
      by_cases hd : 3 ∣ (m - pent k N)
      · rw [if_pos hd, qFac_mul_qBinom_coeff (M := M) (by omega) hk_bd.1 hk_bd.2 (by omega)]
        by_cases heq : pent k N = m
        · rw [if_pos (by omega), mul_one, if_pos heq]
        · have hne0 : (m - pent k N) / 3 ≠ 0 := by
            rcases hd with ⟨q, hq⟩
            have : q ≠ 0 := by omega
            omega
          rw [if_neg hne0, mul_zero, if_neg heq]
      · rw [if_neg hd, mul_zero, if_neg]
        intro heq; apply hd; rw [heq, Nat.sub_self]; exact dvd_zero 3
    · rw [if_neg hle, mul_zero, if_neg (by omega)]
  rw [Finset.sum_congr rfl hterm] at hfp
  simp only [PowerSeries.coeff_map, Int.coe_castRingHom, hfp, Int.cast_sum]
  -- Every term has (-1)^... ≡ 1 (mod 2), and at most one k ∈ range (2*N+1) has pent k N = m
  have huniq : ∀ z₁ z₂ : ℤ, z₁ * (3 * z₁ - 1) = z₂ * (3 * z₂ - 1) → z₁ = z₂ := by
    intro z₁ z₂ h
    have hsq : (6 * z₁ - 1) ^ 2 = (6 * z₂ - 1) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2 <;> omega
  by_cases hex : ∃ z : ℤ, z * (3 * z - 1) = 2 * (m : ℤ)
  · rw [if_pos hex]
    rcases hex with ⟨z, hz⟩
    have hz_lo : -(m : ℤ) ≤ z := by nlinarith
    have hz_hi : z ≤ (m : ℤ) + 1 := by nlinarith
    set k₀ : ℕ := (z + (N : ℤ) - 1).toNat
    have hk0_eq : (k₀ : ℤ) = z + (N : ℤ) - 1 := by
      dsimp only [k₀]; omega
    have hk0_mem : k₀ ∈ Finset.range (2 * N + 1) := by
      rw [Finset.mem_range]; omega
    have hk0_pent : pent k₀ N = m := by
      have h1 := pent_eq_int hN1 (by omega : k₀ ≤ 2 * N)
      rw [hk0_eq] at h1
      have h2 : (2 * (pent k₀ N : ℤ)) = 2 * (m : ℤ) := by
        linarith
      omega
    rw [Finset.sum_eq_single k₀]
    · rw [if_pos hk0_pent, Int.cast_pow, Int.cast_neg, Int.cast_one]
      have hneg1 : (-1 : ZMod 2) = 1 := rfl
      rw [hneg1, one_pow]
    · intro k hk hne
      rw [Finset.mem_range] at hk
      rw [if_neg (fun hpk => by
        have h1 := pent_eq_int hN1 (by omega : k ≤ 2 * N)
        rw [hpk] at h1
        have hzeq := huniq ((k : ℤ) - (N : ℤ) + 1) z (by linarith)
        omega), Int.cast_zero]
    · intro hnot; exact (hnot hk0_mem).elim
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [if_neg (fun hpk => by
      have h1 := pent_eq_int hN1 (by omega : k ≤ 2 * N)
      rw [hpk] at h1
      exact hex ⟨(k : ℤ) - (N : ℤ) + 1, h1.symm⟩), Int.cast_zero]

/- ### Part 3: Mod-2 power series C, C^3, C^12, C^5, C^7 and prime values -/

lemma zmod2_sq_eq_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

lemma powerSeries_sq_zmod2 (f : PowerSeries (ZMod 2)) :
    f ^ 2 = f.expand 2 (by omega) := by
  ext n
  rw [sq, PowerSeries.coeff_mul, PowerSeries.coeff_expand]
  have hsymm :
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, f.coeff x.1 * f.coeff x.2 =
      if 2 ∣ n then f.coeff (n / 2) * f.coeff (n / 2) else 0 := by
    have hsplit : Finset.HasAntidiagonal.antidiagonal n =
        (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 = x.2) ∪
        (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 < x.2) ∪
        (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.2 < x.1) := by
      ext x
      by_cases hx : x ∈ Finset.HasAntidiagonal.antidiagonal n
      · simp only [Finset.mem_union, Finset.mem_filter, hx, true_and, true_iff]; omega
      · simp only [Finset.mem_union, Finset.mem_filter, hx, false_and, or_self]
    have hdisj1 : Disjoint ((Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 = x.2))
        ((Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 < x.2)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hdisj2 : Disjoint
        ((Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 = x.2) ∪
          (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 < x.2))
        ((Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.2 < x.1)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hpair :
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.2 < x.1), f.coeff x.1 * f.coeff x.2 =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 < x.2), f.coeff x.1 * f.coeff x.2 := by
      refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
        exact ⟨by omega, hx.2⟩
      · intro x₁ _ x₂ _ h; ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
      · intro x hx; simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
        exact ⟨(x.2, x.1), ⟨by omega, hx.2⟩, rfl⟩
      · intro x _; exact mul_comm _ _
    rw [add_assoc, hpair, zmod2_add_self, add_zero]
    by_cases hd : 2 ∣ n
    · rw [if_pos hd]
      have hsing : (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 = x.2) = {(n / 2, n / 2)} := by
        ext x
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.mem_singleton, Prod.ext_iff]
        rcases hd with ⟨q, rfl⟩; omega
      rw [hsing, Finset.sum_singleton]
    · rw [if_neg hd]
      have hemp : (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 = x.2) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.notMem_empty, iff_false]
        intro ⟨h1, h2⟩; exact hd ⟨x.1, by omega⟩
      rw [hemp, Finset.sum_empty]
  rw [hsymm]
  split_ifs
  · exact zmod2_sq_eq_self _
  · rfl

lemma powerSeries_pow4_zmod2 (f : PowerSeries (ZMod 2)) :
    f ^ 4 = f.expand 4 (by omega) := by
  have h1 : f ^ 4 = (f ^ 2) ^ 2 := by ring
  rw [h1, powerSeries_sq_zmod2, powerSeries_sq_zmod2, ← PowerSeries.expand_mul]

noncomputable def eulerProd2 : PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2)) eulerProd

noncomputable def partSeries2 : PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2)) partSeries

lemma eulerProd2_mul_partSeries2 : eulerProd2 * partSeries2 = 1 := by
  unfold eulerProd2 partSeries2
  rw [← map_mul, eulerProd_mul_partSeries, map_one]

noncomputable def C_ser : PowerSeries (ZMod 2) :=
  PowerSeries.X * eulerProd2.expand 24 (by omega)

lemma C_ser_coeff (n : ℕ) :
    C_ser.coeff n = if ∃ u : ℕ, u % 2 = 1 ∧ u % 3 ≠ 0 ∧ u ^ 2 = n then 1 else 0 := by
  unfold C_ser
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, if_neg]
    rintro ⟨u, hu2, _, hsq⟩
    have : u = 0 := by nlinarith
    omega
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand]
    by_cases h24 : 24 ∣ m
    · rw [if_pos h24]
      rcases h24 with ⟨q, rfl⟩
      rw [Nat.mul_div_cancel_left q (by omega), eulerProd2, eulerProd_pentagonal_mod2]
      have hiff : (∃ z : ℤ, z * (3 * z - 1) = 2 * (q : ℤ)) ↔
          (∃ u : ℕ, u % 2 = 1 ∧ u % 3 ≠ 0 ∧ u ^ 2 = 24 * q + 1) := by
        constructor
        · rintro ⟨z, hz⟩
          refine ⟨(6 * z - 1).natAbs, ?_, ?_, ?_⟩
          · have : (6 * z - 1) % 2 = 1 := by omega
            omega
          · have : (6 * z - 1) % 3 = 2 := by omega
            omega
          · zify
            rw [sq_abs]
            linarith
        · rintro ⟨u, hu2, hu3, hsq⟩
          have hmod6 : u % 6 = 1 ∨ u % 6 = 5 := by omega
          rcases hmod6 with h1 | h5
          · refine ⟨-((u - 1) / 6 : ℕ), ?_⟩
            have hu : (u : ℤ) = 6 * ((u - 1) / 6 : ℕ) + 1 := by omega
            zify at hsq
            nlinarith only [hu, hsq]
          · refine ⟨((u + 1) / 6 : ℕ), ?_⟩
            have hu : (u : ℤ) = 6 * ((u + 1) / 6 : ℕ) - 1 := by omega
            zify at hsq
            nlinarith only [hu, hsq]
      simp only [hiff]
    · rw [if_neg h24, if_neg]
      rintro ⟨u, hu2, hu3, hsq⟩
      have : (u ^ 2) % 24 = 1 := by
        have h6 : u % 6 = 1 ∨ u % 6 = 5 := by omega
        have h24u : u % 24 = 1 ∨ u % 24 = 5 ∨ u % 24 = 7 ∨ u % 24 = 11 ∨
            u % 24 = 13 ∨ u % 24 = 17 ∨ u % 24 = 19 ∨ u % 24 = 23 := by omega
        rw [Nat.pow_mod]
        rcases h24u with h | h | h | h | h | h | h | h <;> simp [h]
      omega

lemma C_ser_pow3_coeff (n : ℕ) :
    (C_ser ^ 3).coeff n = if ∃ v : ℕ, v % 2 = 1 ∧ 3 * v ^ 2 = n then 1 else 0 := by
  have hC3 : C_ser ^ 3 = PowerSeries.X ^ 3 * (eulerProd2 ^ 3).expand 24 (by omega) := by
    unfold C_ser
    rw [mul_pow, map_pow]
  rw [hC3, PowerSeries.coeff_X_pow_mul']
  by_cases h3 : 3 ≤ n
  · rw [if_pos h3, PowerSeries.coeff_expand]
    by_cases h24 : 24 ∣ (n - 3)
    · rw [if_pos h24]
      rcases h24 with ⟨q, hq⟩
      rw [hq, Nat.mul_div_cancel_left q (by omega)]
      have he3 : (eulerProd2 ^ 3).coeff q = if ∃ k : ℕ, k * (k + 1) / 2 = q then 1 else 0 := by
        unfold eulerProd2
        simp only [← map_pow, PowerSeries.coeff_map, Int.coe_castRingHom, eulerProd_cube_coeff, Int.cast_sum]
        have huniq : ∀ k₁ k₂ : ℕ, k₁ * (k₁ + 1) / 2 = k₂ * (k₂ + 1) / 2 → k₁ = k₂ := by
          intro k₁ k₂ h
          have h1 := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k₁)
          have h2 := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k₂)
          nlinarith
        by_cases hex : ∃ k : ℕ, k * (k + 1) / 2 = q
        · rw [if_pos hex]
          rcases hex with ⟨k₀, hk0⟩
          have hk0_mem : k₀ ∈ Finset.range (q + 1) := by
            rw [Finset.mem_range]
            have h1 := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k₀)
            nlinarith
          rw [Finset.sum_eq_single k₀]
          · rw [if_pos hk0]
            have hneg1 : (-1 : ZMod 2) = 1 := rfl
            have htwo : (2 : ZMod 2) = 0 := rfl
            simp [hneg1, htwo]
          · intro k _ hne; rw [if_neg (fun hk => hne (huniq k k₀ (hk.trans hk0.symm))), Int.cast_zero]
          · intro hnot; exact (hnot hk0_mem).elim
        · rw [if_neg hex]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [if_neg (fun hk => hex ⟨k, hk⟩), Int.cast_zero]
      rw [he3]
      have hiff : (∃ k : ℕ, k * (k + 1) / 2 = q) ↔ (∃ v : ℕ, v % 2 = 1 ∧ 3 * v ^ 2 = n) := by
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨2 * k + 1, by omega, ?_⟩
          have h1 := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
          have hn3 : n = 24 * q + 3 := by omega
          nlinarith only [hn3, hk, h1]
        · rintro ⟨v, hv, hsq⟩
          refine ⟨v / 2, ?_⟩
          have h1 := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (v / 2))
          have hv2 : v = 2 * (v / 2) + 1 := by omega
          have hn3 : n = 24 * q + 3 := by omega
          nlinarith only [hn3, hsq, h1, hv2]
      simp only [hiff]
    · rw [if_neg h24, if_neg]
      rintro ⟨v, hv, hsq⟩
      have hv8 : (v ^ 2) % 8 = 1 := by
        have : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
        rw [Nat.pow_mod]
        rcases this with h | h | h | h <;> simp [h]
      apply h24
      refine ⟨(v ^ 2 - 1) / 8, ?_⟩
      omega
  · rw [if_neg h3, if_neg]
    rintro ⟨v, hv, hsq⟩
    have : 1 ≤ v := by omega
    nlinarith

lemma C_ser_pow4_coeff (n : ℕ) :
    (C_ser ^ 4).coeff n = if ∃ u : ℕ, u % 2 = 1 ∧ u % 3 ≠ 0 ∧ 4 * u ^ 2 = n then 1 else 0 := by
  rw [powerSeries_pow4_zmod2, PowerSeries.coeff_expand]
  by_cases h4 : 4 ∣ n
  · rw [if_pos h4, C_ser_coeff]
    rcases h4 with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left q (by omega)]
    have hiff : (∃ u : ℕ, u % 2 = 1 ∧ u % 3 ≠ 0 ∧ u ^ 2 = q) ↔
        (∃ u : ℕ, u % 2 = 1 ∧ u % 3 ≠ 0 ∧ 4 * u ^ 2 = 4 * q) := by
      constructor <;> rintro ⟨u, h1, h2, h3⟩ <;> exact ⟨u, h1, h2, by omega⟩
    simp only [hiff]
  · rw [if_neg h4, if_neg]
    rintro ⟨u, _, _, hsq⟩
    exact h4 ⟨u ^ 2, hsq.symm⟩

lemma C_ser_pow12_coeff (n : ℕ) :
    (C_ser ^ 12).coeff n = if ∃ v : ℕ, v % 2 = 1 ∧ 12 * v ^ 2 = n then 1 else 0 := by
  rw [show (12 : ℕ) = 3 * 4 by norm_num, pow_mul, powerSeries_pow4_zmod2, PowerSeries.coeff_expand]
  by_cases h4 : 4 ∣ n
  · rw [if_pos h4, C_ser_pow3_coeff]
    rcases h4 with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left q (by omega)]
    have hiff : (∃ v : ℕ, v % 2 = 1 ∧ 3 * v ^ 2 = q) ↔
        (∃ v : ℕ, v % 2 = 1 ∧ 12 * v ^ 2 = 4 * q) := by
      constructor <;> rintro ⟨v, h1, h2⟩ <;> exact ⟨v, h1, by omega⟩
    simp only [hiff]
  · rw [if_neg h4, if_neg]
    rintro ⟨v, _, hsq⟩
    exact h4 ⟨3 * v ^ 2, by omega⟩

lemma C_ser_pow_coeff_zero_of_mod24 (j n : ℕ) (h : j % 24 ≠ n % 24) :
    (C_ser ^ j).coeff n = 0 := by
  have hCj : C_ser ^ j = PowerSeries.X ^ j * (eulerProd2 ^ j).expand 24 (by omega) := by
    unfold C_ser; rw [mul_pow, map_pow]
  rw [hCj, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [PowerSeries.coeff_expand, if_neg]
    intro hdvd
    apply h
    rcases hdvd with ⟨q, hq⟩
    omega
  · rfl

/- ### Part 4: c_5(d) = 1 for primes d ≡ 5 (mod 24) and c_7(s) = 1 for primes s ≡ 7 (mod 24) -/

lemma C_ser_pow5_prime {d : ℕ} (hd : d.Prime) (hd24 : d % 24 = 5) :
    (C_ser ^ 5).coeff d = 1 := by
  rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_add, pow_one, PowerSeries.coeff_mul]
  -- Existence from Fermat's two-square theorem
  have : Fact d.Prime := ⟨hd⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := d) (by omega)
  -- One of a, b is even and one is odd
  have h_ex : ∃ u v : ℕ, u % 2 = 1 ∧ u % 3 ≠ 0 ∧ v % 2 = 1 ∧ v % 3 ≠ 0 ∧ 4 * u ^ 2 + v ^ 2 = d := by
    have hpar : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 0) := by
      have ha2 : a ^ 2 % 2 = a % 2 := by rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
      have hb2 : b ^ 2 % 2 = b % 2 := by rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h]
      omega
    have hstep : ∀ x y : ℕ, x ^ 2 + y ^ 2 = d → x % 2 = 0 → y % 2 = 1 →
        ∃ u v : ℕ, u % 2 = 1 ∧ u % 3 ≠ 0 ∧ v % 2 = 1 ∧ v % 3 ≠ 0 ∧ 4 * u ^ 2 + v ^ 2 = d := by
      intro x y hxy hx hy
      have hsq : 4 * (x / 2) ^ 2 + y ^ 2 = d := by
        have : x = 2 * (x / 2) := by omega
        nlinarith only [hxy, this]
      refine ⟨x / 2, y, ?_, ?_, hy, ?_, hsq⟩
      · have hy8 : y ^ 2 % 8 = 1 := by
          have : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
          rw [Nat.pow_mod]; rcases this with h | h | h | h <;> simp [h]
        have hu4 : (x / 2) ^ 2 % 2 = (x / 2) % 2 := by
          rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one (x / 2) with h | h <;> simp [h]
        omega
      · intro h3
        have hy3 : y ^ 2 % 3 = 0 ∨ y ^ 2 % 3 = 1 := by
          rw [Nat.pow_mod]; have : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
          rcases this with h | h | h <;> simp [h]
        have hx3 : (x / 2) ^ 2 % 3 = 0 := by rw [Nat.pow_mod, h3]
        omega
      · intro h3
        have hx3 : (x / 2) ^ 2 % 3 = 0 ∨ (x / 2) ^ 2 % 3 = 1 := by
          rw [Nat.pow_mod]; have : (x / 2) % 3 = 0 ∨ (x / 2) % 3 = 1 ∨ (x / 2) % 3 = 2 := by omega
          rcases this with h | h | h <;> simp [h]
        have hy3 : y ^ 2 % 3 = 0 := by rw [Nat.pow_mod, h3]
        omega
    rcases hpar with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hstep a b hab ha hb
    · exact hstep b a (by linarith) hb ha
  obtain ⟨u₀, v₀, hu0_2, hu0_3, hv0_2, hv0_3, huv0⟩ := h_ex
  -- Uniqueness of (4*u^2, v^2)
  have h_uniq : ∀ u₁ v₁ u₂ v₂ : ℕ, v₁ % 2 = 1 → v₂ % 2 = 1 →
      4 * u₁ ^ 2 + v₁ ^ 2 = d → 4 * u₂ ^ 2 + v₂ ^ 2 = d → 4 * u₁ ^ 2 = 4 * u₂ ^ 2 := by
    intro u₁ v₁ u₂ v₂ hv1 hv2 h1 h2
    have h1Z : 4 * (u₁ : ℤ) ^ 2 + (v₁ : ℤ) ^ 2 = (d : ℤ) := by exact_mod_cast h1
    have h2Z : 4 * (u₂ : ℤ) ^ 2 + (v₂ : ℤ) ^ 2 = (d : ℤ) := by exact_mod_cast h2
    have hprod : ((2 * u₁ * v₂ : ℤ) - 2 * u₂ * v₁) * (2 * u₁ * v₂ + 2 * u₂ * v₁) =
        (d : ℤ) * ((v₂ : ℤ) ^ 2 - (v₁ : ℤ) ^ 2) := by
      linear_combination (v₂ : ℤ) ^ 2 * h1Z - (v₁ : ℤ) ^ 2 * h2Z
    have hdvd : (d : ℤ) ∣ ((2 * u₁ * v₂ : ℤ) - 2 * u₂ * v₁) * (2 * u₁ * v₂ + 2 * u₂ * v₁) :=
      ⟨(v₂ : ℤ) ^ 2 - (v₁ : ℤ) ^ 2, hprod⟩
    have hprimeZ : Prime (d : ℤ) := Nat.prime_iff_prime_int.mp hd
    have hbrah : (2 * (u₁ : ℤ) * v₂ + 2 * u₂ * v₁) ^ 2 + (4 * (u₁ : ℤ) * u₂ - v₁ * v₂) ^ 2 = (d : ℤ) ^ 2 := by
      calc
        (2 * (u₁ : ℤ) * v₂ + 2 * u₂ * v₁) ^ 2 + (4 * (u₁ : ℤ) * u₂ - v₁ * v₂) ^ 2
          = (4 * (u₁ : ℤ) ^ 2 + (v₁ : ℤ) ^ 2) * (4 * (u₂ : ℤ) ^ 2 + (v₂ : ℤ) ^ 2) := by ring
        _ = (d : ℤ) * (d : ℤ) := by rw [h1Z, h2Z]
        _ = (d : ℤ) ^ 2 := by ring
    have hsum_pos : 0 < 2 * (u₁ : ℤ) * v₂ + 2 * u₂ * v₁ := by
      have hu1_pos : 0 < u₁ := by
        by_contra h0; push Not at h0
        have hu10 : u₁ = 0 := by omega
        rw [hu10] at h1; simp at h1
        have := hd.not_isSquare; exact this ⟨v₁, by linarith⟩
      have hv2_pos : 0 < v₂ := by omega
      positivity
    have hsum_lt : 2 * (u₁ : ℤ) * v₂ + 2 * u₂ * v₁ < d := by
      have hd_pos : (0 : ℤ) < d := by omega
      have hsq_le : (2 * (u₁ : ℤ) * v₂ + 2 * u₂ * v₁) ^ 2 ≤ (d : ℤ) ^ 2 := by
        nlinarith only [hbrah, sq_nonneg (4 * (u₁ : ℤ) * u₂ - v₁ * v₂)]
      have hle : 2 * (u₁ : ℤ) * v₂ + 2 * u₂ * v₁ ≤ d := by nlinarith only [hsq_le, hsum_pos, hd_pos]
      by_contra hge; push Not at hge
      have heq : 2 * (u₁ : ℤ) * v₂ + 2 * u₂ * v₁ = d := by omega
      have hzero : 4 * (u₁ : ℤ) * u₂ - v₁ * v₂ = 0 := by
        rw [heq] at hbrah
        nlinarith only [hbrah]
      have hodd : ((v₁ : ℤ) * (v₂ : ℤ)) % 2 = 1 := by
        have : (v₁ * v₂) % 2 = 1 := by rw [Nat.mul_mod, hv1, hv2]
        have : ((v₁ * v₂ : ℕ) : ℤ) % 2 = 1 := by omega
        simpa [Nat.cast_mul] using this
      have heven : ((v₁ : ℤ) * (v₂ : ℤ)) = 4 * ((u₁ : ℤ) * (u₂ : ℤ)) := by linarith only [hzero]
      omega
    have hndvd_sum : ¬ (d : ℤ) ∣ (2 * (u₁ : ℤ) * v₂ + 2 * u₂ * v₁) := by
      intro ⟨k, hk⟩
      have hk_pos : 1 ≤ k := by nlinarith only [hk, hsum_pos, show (0 : ℤ) < d by omega]
      nlinarith only [hk, hk_pos, hsum_lt]
    have hdvd_diff : (d : ℤ) ∣ ((2 * u₁ * v₂ : ℤ) - 2 * u₂ * v₁) :=
      (hprimeZ.dvd_or_dvd hdvd).resolve_right hndvd_sum
    have hdiff_zero : (2 * u₁ * v₂ : ℤ) - 2 * u₂ * v₁ = 0 := by
      rcases hdvd_diff with ⟨k, hk⟩
      have hu1v2 : 0 ≤ (u₁ : ℤ) * v₂ := by positivity
      have hu2v1 : 0 ≤ (u₂ : ℤ) * v₁ := by positivity
      have habs : |(2 * u₁ * v₂ : ℤ) - 2 * u₂ * v₁| < d := by
        rw [abs_lt]; constructor <;> linarith
      have hk0 : k = 0 := by
        by_contra hkne
        have h1k : 1 ≤ |k| := Int.one_le_abs hkne
        have hge : (d : ℤ) ≤ |(d : ℤ) * k| := by
          rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < d)]
          nlinarith only [h1k, show (0 : ℤ) < d by omega]
        rw [← hk] at hge
        omega
      rw [hk0, mul_zero] at hk; exact hk
    have hv_eq : (d : ℤ) * ((v₂ : ℤ) ^ 2 - (v₁ : ℤ) ^ 2) = 0 := by
      rw [← hprod, hdiff_zero, zero_mul]
    have hv2_eq : (v₂ : ℤ) ^ 2 = (v₁ : ℤ) ^ 2 := by
      have : (v₂ : ℤ) ^ 2 - (v₁ : ℤ) ^ 2 = 0 := (mul_eq_zero.mp hv_eq).resolve_left (by omega)
      linarith
    have : 4 * (u₁ : ℤ) ^ 2 = 4 * (u₂ : ℤ) ^ 2 := by linarith only [h1Z, h2Z, hv2_eq]
    exact_mod_cast this
  rw [Finset.sum_eq_single (4 * u₀ ^ 2, v₀ ^ 2)]
  · rw [C_ser_pow4_coeff, C_ser_coeff, if_pos ⟨u₀, hu0_2, hu0_3, rfl⟩,
      if_pos ⟨v₀, hv0_2, hv0_3, rfl⟩, mul_one]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [C_ser_pow4_coeff, C_ser_coeff]
    split_ifs with h1 h2
    · exfalso
      rcases h1 with ⟨u, _, _, hu⟩
      rcases h2 with ⟨v, hv2, _, hv⟩
      have heq1 := h_uniq u v u₀ v₀ hv2 hv0_2 (by omega) huv0
      apply hne; ext <;> omega
    · simp
    · simp
    · simp
  · intro hnot; exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr huv0)

lemma exists_sq_add_three_sq_of_prime {s : ℕ} (hs : s.Prime) (hs3 : s % 3 = 1) :
    ∃ a b : ℕ, a ^ 2 + 3 * b ^ 2 = s := by
  have : Fact s.Prime := ⟨hs⟩
  -- Step 1: find r : ℕ with s ∣ r^2 + 3
  have hr_ex : ∃ r : ℕ, (s : ℤ) ∣ (r : ℤ) ^ 2 + 3 := by
    have hcard : Fintype.card (ZMod s)ˣ = s - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hs]
    have h3dvd : 3 ∣ Fintype.card (ZMod s)ˣ := by rw [hcard]; omega
    obtain ⟨ω, hω⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
    have hω3 : (ω : ZMod s) ^ 3 = 1 := by
      have : ω ^ 3 = 1 := by rw [← hω, pow_orderOf_eq_one]
      rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
    have hω_ne1 : (ω : ZMod s) ≠ 1 := by
      intro h1
      have : ω = 1 := Units.ext h1
      rw [this, orderOf_one] at hω; omega
    have hquad : (ω : ZMod s) ^ 2 + (ω : ZMod s) + 1 = 0 := by
      have hfac : ((ω : ZMod s) - 1) * ((ω : ZMod s) ^ 2 + (ω : ZMod s) + 1) = 0 := by
        linear_combination hω3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)
    set z : ZMod s := 2 * (ω : ZMod s) + 1
    have hz2 : z ^ 2 + 3 = 0 := by
      dsimp only [z]; linear_combination 4 * hquad
    refine ⟨z.val, ?_⟩
    have hzZ : (((z.val : ℤ) ^ 2 + 3 : ℤ) : ZMod s) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hz2
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ s).mp hzZ
  obtain ⟨r, hr⟩ := hr_ex
  -- Step 2: Thue's pigeonhole lemma with K = Nat.sqrt s
  set K : ℕ := Nat.sqrt s
  have hK_lt : s < (K + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt s; nlinarith only [this]
  have hK_le : K ^ 2 ≤ s := by rw [sq]; exact Nat.sqrt_le s
  have hcard_lt : Fintype.card (ZMod s) < Fintype.card (Fin (K + 1) × Fin (K + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  let f : Fin (K + 1) × Fin (K + 1) → ZMod s := fun p => ((p.1.val + r * p.2.val : ℕ) : ZMod s)
  obtain ⟨p₁, p₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  set a : ℤ := (p₁.1.val : ℤ) - (p₂.1.val : ℤ)
  set b : ℤ := (p₁.2.val : ℤ) - (p₂.2.val : ℤ)
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0; push Not at h0
    apply hne; ext <;> omega
  have ha_le : a ^ 2 ≤ s := by
    have h1 : |a| ≤ K := by rw [abs_le]; constructor <;> omega
    have h2 : a ^ 2 ≤ (K : ℤ) ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
    zify at hK_le; linarith
  have hb_le : b ^ 2 ≤ s := by
    have h1 : |b| ≤ K := by rw [abs_le]; constructor <;> omega
    have h2 : b ^ 2 ≤ (K : ℤ) ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
    zify at hK_le; linarith
  have ha_lt : a ^ 2 < s := by
    rcases lt_or_eq_of_le ha_le with h | heq
    · exact h
    · exfalso; exact hs.not_isSquare ⟨a.natAbs, by zify; rw [← sq, sq_abs]; exact heq.symm⟩
  have hb_lt : b ^ 2 < s := by
    rcases lt_or_eq_of_le hb_le with h | heq
    · exact h
    · exfalso; exact hs.not_isSquare ⟨b.natAbs, by zify; rw [← sq, sq_abs]; exact heq.symm⟩
  have hdvd_lin : (s : ℤ) ∣ a + (r : ℤ) * b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : ((a + (r : ℤ) * b : ℤ) : ZMod s) = f p₁ - f p₂ := by
      simp only [f, a, b]; push_cast; ring
    rw [this, hfeq, sub_self]
  have hdvd_quad : (s : ℤ) ∣ a ^ 2 + 3 * b ^ 2 := by
    have h1 : (s : ℤ) ∣ (a + (r : ℤ) * b) * (a - (r : ℤ) * b) := dvd_mul_of_dvd_left hdvd_lin _
    have h2 : (s : ℤ) ∣ ((r : ℤ) ^ 2 + 3) * b ^ 2 := dvd_mul_of_dvd_left hr _
    have h3 : a ^ 2 + 3 * b ^ 2 = (a + (r : ℤ) * b) * (a - (r : ℤ) * b) + ((r : ℤ) ^ 2 + 3) * b ^ 2 := by ring
    rw [h3]; exact dvd_add h1 h2
  rcases hdvd_quad with ⟨m, hm⟩
  have hpos : 0 < a ^ 2 + 3 * b ^ 2 := by
    rcases hab_ne with ha | hb
    · have : 0 < a ^ 2 := sq_pos_of_ne_zero ha; nlinarith [sq_nonneg b]
    · have : 0 < b ^ 2 := sq_pos_of_ne_zero hb; nlinarith [sq_nonneg a]
  have hm_range : m = 1 ∨ m = 2 ∨ m = 3 := by
    have hlt4 : a ^ 2 + 3 * b ^ 2 < 4 * (s : ℤ) := by linarith
    have hm_pos : 1 ≤ m := by nlinarith
    have hm_lt4 : m < 4 := by nlinarith
    omega
  rcases hm_range with rfl | rfl | rfl
  · refine ⟨a.natAbs, b.natAbs, ?_⟩
    zify; rw [sq_abs, sq_abs]; linarith
  · -- Impossible: a^2 + 3*b^2 = 2*s fails mod 4 (s is odd since s = 1 mod 3 and prime; wait s=2 is 2 mod 3)
    exfalso
    have hs_odd : s % 2 = 1 := by
      rcases hs.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hmod4 : (a ^ 2 + 3 * b ^ 2) % 4 ≠ 2 := by
      have ha4 : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
        have hrem : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
        have hsq : a ^ 2 % 4 = (a % 4 * (a % 4)) % 4 := by rw [sq, Int.mul_emod]
        rw [hsq]; rcases hrem with h | h | h | h <;> simp [h]
      have hb4 : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
        have hrem : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
        have hsq : b ^ 2 % 4 = (b % 4 * (b % 4)) % 4 := by rw [sq, Int.mul_emod]
        rw [hsq]; rcases hrem with h | h | h | h <;> simp [h]
      omega
    omega
  · -- a^2 + 3*b^2 = 3*s implies 3 ∣ a
    have h3a : (3 : ℤ) ∣ a := by
      have h3a2 : (3 : ℤ) ∣ a * a := ⟨(s : ℤ) - b ^ 2, by linarith⟩
      exact (Int.prime_three.dvd_or_dvd h3a2).elim id id
    rcases h3a with ⟨a', ha'⟩
    refine ⟨b.natAbs, a'.natAbs, ?_⟩
    zify
    rw [sq_abs, sq_abs]
    rw [ha'] at hm
    linarith

lemma C_ser_pow7_prime {s : ℕ} (hs : s.Prime) (hs24 : s % 24 = 7) :
    (C_ser ^ 7).coeff s = 1 := by
  rw [show (7 : ℕ) = 4 + 3 by norm_num, pow_add, PowerSeries.coeff_mul]
  obtain ⟨a, b, hab⟩ := exists_sq_add_three_sq_of_prime hs (by omega)
  -- Since s ≡ 7 (mod 8), a = 2*u with u odd, b odd; since s ≡ 1 (mod 3), 3 ∤ u
  have h_ex : ∃ u v : ℕ, u % 2 = 1 ∧ u % 3 ≠ 0 ∧ v % 2 = 1 ∧ 4 * u ^ 2 + 3 * v ^ 2 = s := by
    have ha8 : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
      rw [Nat.pow_mod]
      have : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨
             a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> simp [h]
    have hb8 : b ^ 2 % 8 = 0 ∨ b ^ 2 % 8 = 1 ∨ b ^ 2 % 8 = 4 := by
      rw [Nat.pow_mod]
      have : b % 8 = 0 ∨ b % 8 = 1 ∨ b % 8 = 2 ∨ b % 8 = 3 ∨
             b % 8 = 4 ∨ b % 8 = 5 ∨ b % 8 = 6 ∨ b % 8 = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> simp [h]
    have ha4 : a ^ 2 % 8 = 4 := by omega
    have hb1 : b ^ 2 % 8 = 1 := by omega
    have ha_even : a % 2 = 0 := by
      have : a ^ 2 % 2 = a % 2 := by
        rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
      omega
    have hb_odd : b % 2 = 1 := by
      have : b ^ 2 % 2 = b % 2 := by
        rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h]
      omega
    have ha2 : a = 2 * (a / 2) := by omega
    have ha2sq : a ^ 2 = 4 * (a / 2) ^ 2 := by nlinarith only [ha2]
    refine ⟨a / 2, b, ?_, ?_, hb_odd, by omega⟩
    · have : (a / 2) ^ 2 % 2 = (a / 2) % 2 := by
        rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one (a / 2) with h | h <;> simp [h]
      omega
    · intro h3
      have h3a : 3 ∣ a := by omega
      have : 3 ∣ s := by
        rcases h3a with ⟨q, hq⟩
        exact ⟨3 * q ^ 2 + b ^ 2, by nlinarith only [hab, hq]⟩
      omega
  obtain ⟨u₀, v₀, hu0_2, hu0_3, hv0_2, huv0⟩ := h_ex
  -- Uniqueness of (4*u^2, 3*v^2)
  have h_uniq : ∀ u₁ v₁ u₂ v₂ : ℕ, u₁ % 2 = 1 → u₂ % 2 = 1 → v₁ % 2 = 1 → v₂ % 2 = 1 →
      4 * u₁ ^ 2 + 3 * v₁ ^ 2 = s → 4 * u₂ ^ 2 + 3 * v₂ ^ 2 = s → 4 * u₁ ^ 2 = 4 * u₂ ^ 2 := by
    intro u₁ v₁ u₂ v₂ hu1 hu2 hv1 hv2 h1 h2
    have h1Z : 4 * (u₁ : ℤ) ^ 2 + 3 * (v₁ : ℤ) ^ 2 = (s : ℤ) := by exact_mod_cast h1
    have h2Z : 4 * (u₂ : ℤ) ^ 2 + 3 * (v₂ : ℤ) ^ 2 = (s : ℤ) := by exact_mod_cast h2
    have hprod : ((2 * u₁ * v₂ : ℤ) - 2 * u₂ * v₁) * (2 * u₁ * v₂ + 2 * u₂ * v₁) =
        (s : ℤ) * ((v₂ : ℤ) ^ 2 - (v₁ : ℤ) ^ 2) := by
      linear_combination (v₂ : ℤ) ^ 2 * h1Z - (v₁ : ℤ) ^ 2 * h2Z
    have hdvd : (s : ℤ) ∣ ((2 * u₁ * v₂ : ℤ) - 2 * u₂ * v₁) * (2 * u₁ * v₂ + 2 * u₂ * v₁) :=
      ⟨(v₂ : ℤ) ^ 2 - (v₁ : ℤ) ^ 2, hprod⟩
    have hprimeZ : Prime (s : ℤ) := Nat.prime_iff_prime_int.mp hs
    have hbrah : (4 * (u₁ : ℤ) * u₂ - 3 * v₁ * v₂) ^ 2 + 3 * (2 * (u₁ : ℤ) * v₂ + 2 * u₂ * v₁) ^ 2 = (s : ℤ) ^ 2 := by
      calc
        (4 * (u₁ : ℤ) * u₂ - 3 * v₁ * v₂) ^ 2 + 3 * (2 * (u₁ : ℤ) * v₂ + 2 * u₂ * v₁) ^ 2
          = (4 * (u₁ : ℤ) ^ 2 + 3 * (v₁ : ℤ) ^ 2) * (4 * (u₂ : ℤ) ^ 2 + 3 * (v₂ : ℤ) ^ 2) := by ring
        _ = (s : ℤ) * (s : ℤ) := by rw [h1Z, h2Z]
        _ = (s : ℤ) ^ 2 := by ring
    have hsum_pos : 0 < 2 * (u₁ : ℤ) * v₂ + 2 * u₂ * v₁ := by
      have : 0 < u₁ := by omega
      have : 0 < v₂ := by omega
      positivity
    have hsum_lt : 2 * (u₁ : ℤ) * v₂ + 2 * u₂ * v₁ < s := by
      have hs_pos : (0 : ℤ) < s := by omega
      have h3le : 3 * (2 * (u₁ : ℤ) * v₂ + 2 * u₂ * v₁) ^ 2 ≤ (s : ℤ) ^ 2 := by
        nlinarith only [hbrah, sq_nonneg (4 * (u₁ : ℤ) * u₂ - 3 * v₁ * v₂)]
      nlinarith only [h3le, hsum_pos, hs_pos]
    have hndvd_sum : ¬ (s : ℤ) ∣ (2 * (u₁ : ℤ) * v₂ + 2 * u₂ * v₁) := by
      intro ⟨k, hk⟩
      have hk_pos : 1 ≤ k := by nlinarith only [hk, hsum_pos, show (0 : ℤ) < s by omega]
      nlinarith only [hk, hk_pos, hsum_lt]
    have hdvd_diff : (s : ℤ) ∣ ((2 * u₁ * v₂ : ℤ) - 2 * u₂ * v₁) :=
      (hprimeZ.dvd_or_dvd hdvd).resolve_right hndvd_sum
    have hdiff_zero : (2 * u₁ * v₂ : ℤ) - 2 * u₂ * v₁ = 0 := by
      rcases hdvd_diff with ⟨k, hk⟩
      have hu1v2 : 0 ≤ (u₁ : ℤ) * v₂ := by positivity
      have hu2v1 : 0 ≤ (u₂ : ℤ) * v₁ := by positivity
      have habs : |(2 * u₁ * v₂ : ℤ) - 2 * u₂ * v₁| < s := by
        rw [abs_lt]; constructor <;> linarith
      have hk0 : k = 0 := by
        by_contra hkne
        have h1k : 1 ≤ |k| := Int.one_le_abs hkne
        have hge : (s : ℤ) ≤ |(s : ℤ) * k| := by
          rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < s)]
          nlinarith only [h1k, show (0 : ℤ) < s by omega]
        rw [← hk] at hge
        omega
      rw [hk0, mul_zero] at hk; exact hk
    have hv_eq : (s : ℤ) * ((v₂ : ℤ) ^ 2 - (v₁ : ℤ) ^ 2) = 0 := by
      rw [← hprod, hdiff_zero, zero_mul]
    have hv2_eq : (v₂ : ℤ) ^ 2 = (v₁ : ℤ) ^ 2 := by
      have : (v₂ : ℤ) ^ 2 - (v₁ : ℤ) ^ 2 = 0 := (mul_eq_zero.mp hv_eq).resolve_left (by omega)
      linarith
    have : 4 * (u₁ : ℤ) ^ 2 = 4 * (u₂ : ℤ) ^ 2 := by linarith only [h1Z, h2Z, hv2_eq]
    exact_mod_cast this
  rw [Finset.sum_eq_single (4 * u₀ ^ 2, 3 * v₀ ^ 2)]
  · rw [C_ser_pow4_coeff, C_ser_pow3_coeff, if_pos ⟨u₀, hu0_2, hu0_3, rfl⟩,
      if_pos ⟨v₀, hv0_2, rfl⟩, mul_one]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [C_ser_pow4_coeff, C_ser_pow3_coeff]
    split_ifs with h1 h2
    · exfalso
      rcases h1 with ⟨u, hu2, _, hu⟩
      rcases h2 with ⟨v, hv2, hv⟩
      have heq1 := h_uniq u v u₀ v₀ hu2 hu0_2 hv2 hv0_2 (by omega) huv0
      apply hne; ext <;> omega
    · simp
    · simp
    · simp
  · intro hnot; exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr huv0)

end ScratchMod1


end Sec_mod1


section Sec_mod3

/-
Scratch Module 3:
Mod-2 Faber polynomials `Q_poly`, shifted evaluation `evalShift`,
symmetry `B_mod2 d s = B_mod2 s d`, and the `a = 12` congruence relation.
-/

open Finset Polynomial PowerSeries
open scoped Classical

namespace ScratchMod3

abbrev F2 := ZMod 2
abbrev R := PowerSeries F2

lemma f2_add_self (a : F2) : a + a = 0 := by fin_cases a <;> rfl
lemma f2_neg_eq (a : F2) : -a = a := by fin_cases a <;> rfl
lemma f2_sub_eq_add (a b : F2) : a - b = a + b := by fin_cases a <;> fin_cases b <;> rfl

lemma ps_add_self (f : R) : f + f = 0 := by
  ext n; rw [map_add, map_zero]; exact f2_add_self _

lemma ps_sub_eq_add (f g : R) : f - g = f + g := by
  ext n; rw [map_sub, map_add]; exact f2_sub_eq_add _ _

lemma ps2_add_self (f : PowerSeries R) : f + f = 0 := by
  ext d s; rw [map_add, map_add, map_zero, map_zero]; exact f2_add_self _

lemma ps2_sub_eq_add (f g : PowerSeries R) : f - g = f + g := by
  ext d s; rw [map_sub, map_sub, map_add, map_add]; exact f2_sub_eq_add _ _

/-- Transpose ring automorphism on `(ZMod 2)⟦q⟧⟦t⟧` exchanging `q` and `t`. -/
noncomputable def swap2 (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun d => PowerSeries.mk fun s => (f.coeff s).coeff d

@[simp]
lemma coeff_swap2 (f : PowerSeries R) (d s : ℕ) :
    ((swap2 f).coeff d).coeff s = (f.coeff s).coeff d := by
  simp [swap2]

lemma swap2_invol (f : PowerSeries R) : swap2 (swap2 f) = f := by
  ext d s; simp

lemma swap2_one : swap2 1 = 1 := by
  ext d s
  simp only [coeff_swap2, PowerSeries.coeff_one]
  by_cases hs : s = 0 <;> by_cases hd : d = 0 <;> simp [hs, hd, PowerSeries.coeff_one]

lemma swap2_add (f g : PowerSeries R) : swap2 (f + g) = swap2 f + swap2 g := by
  ext d s; simp

lemma swap2_mul (f g : PowerSeries R) : swap2 (f * g) = swap2 f * swap2 g := by
  ext d s
  simp only [coeff_swap2, PowerSeries.coeff_mul, map_sum]
  exact Finset.sum_comm

lemma swap2_C_mul (a : R) (f : PowerSeries R) :
    swap2 (PowerSeries.C a * f) = swap2 (PowerSeries.C a) * swap2 f :=
  swap2_mul _ _

/-- Ring hom `t ↦ q * u` from `R⟦t⟧` to `R⟦u⟧`. -/
noncomputable def substQU (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun d => PowerSeries.X ^ d * f.coeff d

@[simp]
lemma coeff_substQU (f : PowerSeries R) (d : ℕ) :
    (substQU f).coeff d = PowerSeries.X ^ d * f.coeff d :=
  PowerSeries.coeff_mk d _

lemma substQU_one : substQU 1 = 1 := by
  refine PowerSeries.ext fun d => ?_
  rw [coeff_substQU, PowerSeries.coeff_one]
  split_ifs with hd
  · subst hd; simp
  · simp

lemma substQU_add (f g : PowerSeries R) : substQU (f + g) = substQU f + substQU g := by
  refine PowerSeries.ext fun d => ?_
  simp [mul_add]

lemma substQU_mul (f g : PowerSeries R) : substQU (f * g) = substQU f * substQU g := by
  refine PowerSeries.ext fun d => ?_
  simp only [coeff_substQU, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, pow_add]; ring

lemma substQU_C (a : R) : substQU (PowerSeries.C a) = PowerSeries.C a := by
  refine PowerSeries.ext fun d => ?_
  rw [coeff_substQU, PowerSeries.coeff_C]
  split_ifs with hd
  · subst hd; simp
  · simp

lemma substQU_X : substQU (PowerSeries.X : PowerSeries R) = PowerSeries.C PowerSeries.X * PowerSeries.X := by
  refine PowerSeries.ext fun d => ?_
  rw [coeff_substQU, PowerSeries.coeff_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs with hd
  · subst hd; simp
  · simp

/-- `evalShift d P U` is `q^d * P(q⁻¹ * U)` inside `R = (ZMod 2)⟦q⟧`, for `P` of degree `≤ d`. -/
noncomputable def evalShift (d : ℕ) (P : Polynomial F2) (U : R) : R :=
  ∑ j ∈ Finset.range (d + 1), PowerSeries.C (P.coeff j) * PowerSeries.X ^ (d - j) * U ^ j

lemma evalShift_add (d : ℕ) (P₁ P₂ : Polynomial F2) (U : R) :
    evalShift d (P₁ + P₂) U = evalShift d P₁ U + evalShift d P₂ U := by
  unfold evalShift
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.coeff_add, map_add]; ring

lemma evalShift_zero_of_coeff_zero {d : ℕ} {P : Polynomial F2} {U : R}
    (hU : PowerSeries.constantCoeff U = 1)
    (h0 : ∀ m ≤ d, (evalShift d P U).coeff m = 0) :
    ∀ j ≤ d, P.coeff j = 0 := by
  -- Strong downward induction on `j` from `d` down to `0`
  suffices ∀ k ≤ d, ∀ j, d - k ≤ j → j ≤ d → P.coeff j = 0 by
    intro j hj
    exact this d le_rfl j (by omega) hj
  intro k hk
  induction k with
  | zero =>
    intro j hj1 hj2
    have hjd : j = d := by omega
    subst j
    have hm := h0 0 (Nat.zero_le d)
    unfold evalShift at hm
    rw [map_sum] at hm
    have hsing :
        ∑ i ∈ Finset.range (d + 1), (PowerSeries.C (P.coeff i) * PowerSeries.X ^ (d - i) * U ^ i).coeff 0 =
        P.coeff d := by
      rw [Finset.sum_eq_single d]
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, hU]
      · intro i hi hne
        rw [Finset.mem_range] at hi
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    rw [hsing] at hm
    exact hm
  | succ k ih =>
    intro j hj1 hj2
    by_cases hgt : d - k ≤ j
    · exact ih (by omega) j hgt hj2
    · have hjeq : j = d - (k + 1) := by omega
      subst hjeq
      have hm := h0 (k + 1) hk
      unfold evalShift at hm
      rw [map_sum] at hm
      have hsing :
          ∑ i ∈ Finset.range (d + 1),
            (PowerSeries.C (P.coeff i) * PowerSeries.X ^ (d - i) * U ^ i).coeff (k + 1) =
          P.coeff (d - (k + 1)) := by
        rw [Finset.sum_eq_single (d - (k + 1))]
        · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
          have hsub : d - (d - (k + 1)) = k + 1 := by omega
          rw [hsub, if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
            map_pow, hU, one_pow, mul_one]
        · intro i hi hne
          rw [Finset.mem_range] at hi
          by_cases hilt : i < d - (k + 1)
          · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
              if_neg (by omega), mul_zero]
          · have hige : d - k ≤ i := by omega
            rw [ih (by omega) i hige (by omega), map_zero, zero_mul, zero_mul, map_zero]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      rw [hsing] at hm
      exact hm

section FaberTheory

variable (E_half : R) (E_unit M_unit : R)
variable (hE_expand : E_unit = E_half.expand 2 (by omega))
variable (hE_const : PowerSeries.constantCoeff E_unit = 1)
variable (hEM : E_unit * M_unit = 1)

/-- Mod-2 Faber polynomial `Q_d(X) = ∑_{j=0}^d ([q^d] C_q^j) X^j`. -/
noncomputable def Q_poly (E_unit : R) (d : ℕ) : Polynomial F2 :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C (((PowerSeries.X * E_unit) ^ j).coeff d) * Polynomial.X ^ j

lemma coeff_Q_poly (E_unit : R) (d j : ℕ) :
    (Q_poly E_unit d).coeff j = if j ≤ d then ((PowerSeries.X * E_unit) ^ j).coeff d else 0 := by
  unfold Q_poly
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j ≤ d
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp [show j ≠ i by omega]

/-- `S(q, u) = ∑_{d ≥ 0} evalShift d (Q_poly E_unit d) M_unit * u^d`. -/
noncomputable def S_ser (E_unit M_unit : R) : PowerSeries R :=
  PowerSeries.mk fun d => evalShift d (Q_poly E_unit d) M_unit

/-- `E_qu(q, u) = E_unit(q * u)` in `R⟦u⟧`. -/
noncomputable def E_qu (E_unit : R) : PowerSeries R :=
  PowerSeries.mk fun n => PowerSeries.C (E_unit.coeff n) * PowerSeries.X ^ n

private lemma S_ser_eq_aux_step (E_unit M_unit : R) (d' : ℕ) :
    M_unit * ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d',
        (E_qu E_unit).coeff x.1 * (S_ser E_unit M_unit).coeff x.2 =
      ∑ j ∈ Finset.range (d' + 1),
        PowerSeries.C (((PowerSeries.X * E_unit) ^ (j + 1)).coeff (d' + 1)) *
          PowerSeries.X ^ (d' - j) * M_unit ^ (j + 1) := by
  simp only [E_qu, S_ser, PowerSeries.coeff_mk, evalShift, coeff_Q_poly]
  have h1 :
      M_unit * ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d',
          (PowerSeries.C (E_unit.coeff x.1) * PowerSeries.X ^ x.1) *
          ∑ j ∈ Finset.range (x.2 + 1),
            PowerSeries.C (if j ≤ x.2 then ((PowerSeries.X * E_unit) ^ j).coeff x.2 else 0) *
              PowerSeries.X ^ (x.2 - j) * M_unit ^ j =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d',
        ∑ j ∈ Finset.range (d' + 1),
          PowerSeries.C (E_unit.coeff x.1 * ((PowerSeries.X * E_unit) ^ j).coeff x.2) *
            PowerSeries.X ^ (d' - j) * M_unit ^ (j + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Finset.mul_sum, Finset.mul_sum]
    have hzero_tail : ∀ j ∈ Finset.range (d' + 1), j ∉ Finset.range (x.2 + 1) →
        PowerSeries.C (E_unit.coeff x.1 * ((PowerSeries.X * E_unit) ^ j).coeff x.2) *
          PowerSeries.X ^ (d' - j) * M_unit ^ (j + 1) = 0 := by
      intro j _ hnot
      rw [Finset.mem_range] at hnot
      have h0 : ((PowerSeries.X * E_unit) ^ j).coeff x.2 = 0 := by
        rw [mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
      rw [h0, mul_zero, map_zero, zero_mul, zero_mul]
    rw [← Finset.sum_subset (Finset.range_mono (by omega)) hzero_tail]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [if_pos (by omega)]
    have hexp : (PowerSeries.X : R) ^ x.1 * PowerSeries.X ^ (x.2 - j) = PowerSeries.X ^ (d' - j) := by
      rw [← pow_add, show x.1 + (x.2 - j) = d' - j by omega]
    rw [map_mul, pow_succ, ← hexp]
    ac_rfl
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum]
  have hcoeff : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d',
      E_unit.coeff x.1 * ((PowerSeries.X * E_unit) ^ j).coeff x.2 =
      ((PowerSeries.X * E_unit) ^ (j + 1)).coeff (d' + 1) := by
    rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
  rw [hcoeff]

lemma S_ser_eq_aux (_hE_const : PowerSeries.constantCoeff E_unit = 1) (hEM : E_unit * M_unit = 1) :
    (PowerSeries.C E_unit + PowerSeries.X * E_qu E_unit) * S_ser E_unit M_unit =
      PowerSeries.C E_unit := by
  have h1 : (1 + PowerSeries.C M_unit * (PowerSeries.X * E_qu E_unit)) * S_ser E_unit M_unit = 1 := by
    refine PowerSeries.ext fun d => ?_
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_one]
    cases d with
    | zero =>
      rw [if_pos rfl, mul_assoc (PowerSeries.C M_unit), PowerSeries.coeff_C_mul,
        mul_assoc PowerSeries.X, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero]
      simp [S_ser, evalShift, coeff_Q_poly]
    | succ d' =>
      rw [if_neg (Nat.succ_ne_zero d')]
      rw [mul_assoc (PowerSeries.C M_unit), PowerSeries.coeff_C_mul,
        mul_assoc PowerSeries.X, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
        S_ser_eq_aux_step E_unit M_unit d']
      simp only [S_ser, PowerSeries.coeff_mk, evalShift, coeff_Q_poly]
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_le, ↓reduceIte, pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero,
        map_zero, zero_mul, add_zero]
      have heq_sums :
          ∑ k ∈ Finset.range (d' + 1),
            PowerSeries.C (if k + 1 ≤ d' + 1 then ((PowerSeries.X * E_unit) ^ (k + 1)).coeff (d' + 1) else 0) *
              PowerSeries.X ^ (d' + 1 - (k + 1)) * M_unit ^ (k + 1) =
          ∑ j ∈ Finset.range (d' + 1),
            PowerSeries.C (((PowerSeries.X * E_unit) ^ (j + 1)).coeff (d' + 1)) *
              PowerSeries.X ^ (d' - j) * M_unit ^ (j + 1) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [if_pos (by omega), Nat.add_sub_add_right]
      rw [heq_sums]
      exact ps_add_self _
  calc
    (PowerSeries.C E_unit + PowerSeries.X * E_qu E_unit) * S_ser E_unit M_unit
      = PowerSeries.C E_unit * ((1 + PowerSeries.C M_unit * (PowerSeries.X * E_qu E_unit)) *
          S_ser E_unit M_unit) := by
        conv_rhs =>
          rw [← mul_assoc, mul_add, mul_one, ← mul_assoc, ← map_mul, hEM, map_one, one_mul]
    _ = PowerSeries.C E_unit * 1 := by rw [h1]
    _ = PowerSeries.C E_unit := mul_one _

/-- Explicit symmetric `H₂(q, t) = ∑_{a, b ≥ 0} e_{a+b+1} q^{2a} t^{2b}` in `R⟦t⟧`. -/
noncomputable def H2_ser (E_half : R) : PowerSeries R :=
  PowerSeries.mk fun d => PowerSeries.mk fun s =>
    if 2 ∣ d ∧ 2 ∣ s then E_half.coeff (d / 2 + s / 2 + 1) else 0

lemma swap2_H2_ser (E_half : R) : swap2 (H2_ser E_half) = H2_ser E_half := by
  ext d s
  simp only [coeff_swap2, H2_ser, PowerSeries.coeff_mk]
  by_cases h : 2 ∣ d ∧ 2 ∣ s
  · rw [if_pos ⟨h.2, h.1⟩, if_pos h, add_comm (s / 2) (d / 2)]
  · have h' : ¬ (2 ∣ s ∧ 2 ∣ d) := fun ⟨hs, hd⟩ => h ⟨hd, hs⟩
    rw [if_neg h', if_neg h]

/-- `C(q)` and `C(t)` in `R⟦t⟧`. -/
noncomputable def Eq_ser (E_unit : R) : PowerSeries R := PowerSeries.C E_unit
noncomputable def Et_ser (E_unit : R) : PowerSeries R := PowerSeries.map PowerSeries.C E_unit
noncomputable def Cq_ser (E_unit : R) : PowerSeries R := PowerSeries.C (PowerSeries.X * E_unit)
noncomputable def Ct_ser (E_unit : R) : PowerSeries R := PowerSeries.X * Et_ser E_unit

lemma swap2_Eq_ser (E_unit : R) : swap2 (Eq_ser E_unit) = Et_ser E_unit := by
  ext d s
  simp only [coeff_swap2, Eq_ser, Et_ser, PowerSeries.coeff_C, PowerSeries.coeff_map]
  by_cases hs : s = 0
  · subst hs; simp
  · simp [hs]

lemma swap2_Et_ser (E_unit : R) : swap2 (Et_ser E_unit) = Eq_ser E_unit := by
  rw [← swap2_Eq_ser, swap2_invol]

lemma swap2_X_ser : swap2 (PowerSeries.X : PowerSeries R) = PowerSeries.C PowerSeries.X := by
  ext d s
  simp only [coeff_swap2, PowerSeries.coeff_X, PowerSeries.coeff_C]
  by_cases hd : d = 0 <;> by_cases hs : s = 1 <;> simp [hd, hs, PowerSeries.coeff_X]

lemma swap2_CX_ser : swap2 (PowerSeries.C PowerSeries.X : PowerSeries R) = PowerSeries.X := by
  rw [← swap2_X_ser, swap2_invol]

lemma q_add_t_sq_mul_H2 (hE_expand : E_unit = E_half.expand 2 (by omega)) :
    (PowerSeries.C PowerSeries.X + PowerSeries.X) ^ 2 * H2_ser E_half =
      Eq_ser E_unit + Et_ser E_unit := by
  have hsq : (PowerSeries.C PowerSeries.X + PowerSeries.X : PowerSeries R) ^ 2 =
      PowerSeries.C (PowerSeries.X ^ 2) + PowerSeries.X ^ 2 := by
    have hcross : PowerSeries.C PowerSeries.X * PowerSeries.X +
        PowerSeries.C PowerSeries.X * PowerSeries.X = (0 : PowerSeries R) := ps2_add_self _
    calc
      (PowerSeries.C PowerSeries.X + PowerSeries.X : PowerSeries R) ^ 2
        = PowerSeries.C PowerSeries.X * PowerSeries.C PowerSeries.X +
          (PowerSeries.C PowerSeries.X * PowerSeries.X + PowerSeries.C PowerSeries.X * PowerSeries.X) +
          PowerSeries.X ^ 2 := by ring
      _ = PowerSeries.C (PowerSeries.X ^ 2) + PowerSeries.X ^ 2 := by
          rw [hcross, add_zero, ← map_mul, ← sq]
  rw [hsq, add_mul]
  ext d s
  rw [map_add, map_add, map_add, map_add]
  have hL1 : ((PowerSeries.C (PowerSeries.X ^ 2) * H2_ser E_half).coeff d).coeff s =
      if 2 ∣ d ∧ 2 ∣ s ∧ 2 ≤ s then E_half.coeff (d / 2 + s / 2) else 0 := by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hs2 : 2 ≤ s
    · rw [if_pos hs2]
      simp only [H2_ser, PowerSeries.coeff_mk]
      by_cases h : 2 ∣ d ∧ 2 ∣ s
      · rcases h.2 with ⟨q, hq⟩
        have h2 : 2 ∣ d ∧ 2 ∣ (s - 2) := ⟨h.1, ⟨q - 1, by omega⟩⟩
        rw [if_pos h2, if_pos ⟨h.1, ⟨q, hq⟩, hs2⟩]
        rw [show d / 2 + (s - 2) / 2 + 1 = d / 2 + s / 2 by omega]
      · have h2 : ¬ (2 ∣ d ∧ 2 ∣ (s - 2)) := by
          intro ⟨hd, hs'⟩; apply h; refine ⟨hd, ?_⟩
          rcases hs' with ⟨q, hq⟩; exact ⟨q + 1, by omega⟩
        rw [if_neg h2, if_neg (by tauto)]
    · rw [if_neg hs2, if_neg (by omega)]
  have hL2 : ((PowerSeries.X ^ 2 * H2_ser E_half).coeff d).coeff s =
      if 2 ∣ d ∧ 2 ∣ s ∧ 2 ≤ d then E_half.coeff (d / 2 + s / 2) else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hd2 : 2 ≤ d
    · rw [if_pos hd2]
      simp only [H2_ser, PowerSeries.coeff_mk]
      by_cases h : 2 ∣ d ∧ 2 ∣ s
      · rcases h.1 with ⟨q, hq⟩
        have h2 : 2 ∣ (d - 2) ∧ 2 ∣ s := ⟨⟨q - 1, by omega⟩, h.2⟩
        rw [if_pos h2, if_pos ⟨⟨q, hq⟩, h.2, hd2⟩]
        rw [show (d - 2) / 2 + s / 2 + 1 = d / 2 + s / 2 by omega]
      · have h2 : ¬ (2 ∣ (d - 2) ∧ 2 ∣ s) := by
          intro ⟨hd', hs⟩; apply h; refine ⟨?_, hs⟩
          rcases hd' with ⟨q, hq⟩; exact ⟨q + 1, by omega⟩
        rw [if_neg h2, if_neg (by tauto)]
    · rw [if_neg hd2, map_zero, if_neg (by omega)]
  have hR1 : ((Eq_ser E_unit).coeff d).coeff s =
      if d = 0 ∧ 2 ∣ s then E_half.coeff (s / 2) else 0 := by
    simp only [Eq_ser, PowerSeries.coeff_C, hE_expand]
    by_cases hd : d = 0
    · subst hd; simp [PowerSeries.coeff_expand]
    · simp [hd]
  have hR2 : ((Et_ser E_unit).coeff d).coeff s =
      if s = 0 ∧ 2 ∣ d then E_half.coeff (d / 2) else 0 := by
    simp only [Et_ser, PowerSeries.coeff_map, PowerSeries.coeff_C, hE_expand]
    by_cases hs : s = 0
    · subst hs; simp [PowerSeries.coeff_expand]
    · simp [hs]
  rw [hL1, hL2, hR1, hR2]
  by_cases hd : 2 ∣ d <;> by_cases hs : 2 ∣ s
  · rcases hd with ⟨a, rfl⟩; rcases hs with ⟨b, rfl⟩
    cases a with
    | zero =>
      cases b with
      | zero => simp [f2_add_self]
      | succ b' => simp
    | succ a' =>
      cases b with
      | zero => simp
      | succ b' => simp [f2_add_self]
  · have hs0 : s ≠ 0 := fun h => hs (h ▸ dvd_zero 2)
    simp [hd, hs, hs0]
  · have hd0 : d ≠ 0 := fun h => hd (h ▸ dvd_zero 2)
    simp [hd, hs, hd0]
  · have hd0 : d ≠ 0 := fun h => hd (h ▸ dvd_zero 2)
    have hs0 : s ≠ 0 := fun h => hs (h ▸ dvd_zero 2)
    simp [hd, hs, hd0, hs0]

noncomputable def U_ser (E_half E_unit : R) : PowerSeries R :=
  Eq_ser E_unit + PowerSeries.X * (PowerSeries.C PowerSeries.X + PowerSeries.X) * H2_ser E_half

lemma U_ser_mul_q_add_t (hE_expand : E_unit = E_half.expand 2 (by omega)) :
    (PowerSeries.C PowerSeries.X + PowerSeries.X) * U_ser E_half E_unit =
      Cq_ser E_unit + Ct_ser E_unit := by
  unfold U_ser Cq_ser Ct_ser
  have h1 := q_add_t_sq_mul_H2 E_half E_unit hE_expand
  calc
    (PowerSeries.C PowerSeries.X + PowerSeries.X) *
        (Eq_ser E_unit + PowerSeries.X * (PowerSeries.C PowerSeries.X + PowerSeries.X) * H2_ser E_half)
      = (PowerSeries.C PowerSeries.X + PowerSeries.X) * Eq_ser E_unit +
        PowerSeries.X * ((PowerSeries.C PowerSeries.X + PowerSeries.X) ^ 2 * H2_ser E_half) := by ring
    _ = (PowerSeries.C PowerSeries.X + PowerSeries.X) * Eq_ser E_unit +
        PowerSeries.X * (Eq_ser E_unit + Et_ser E_unit) := by rw [h1]
    _ = PowerSeries.C PowerSeries.X * Eq_ser E_unit + PowerSeries.X * Et_ser E_unit +
        (PowerSeries.X * Eq_ser E_unit + PowerSeries.X * Eq_ser E_unit) := by ring
    _ = PowerSeries.C (PowerSeries.X * E_unit) + PowerSeries.X * Et_ser E_unit := by
        rw [ps2_add_self, add_zero, Eq_ser, ← map_mul]

lemma swap2_U_ser (hE_expand : E_unit = E_half.expand 2 (by omega)) :
    swap2 (U_ser E_half E_unit) = U_ser E_half E_unit := by
  unfold U_ser
  rw [swap2_add, swap2_Eq_ser, swap2_mul, swap2_mul, swap2_X_ser, swap2_add, swap2_CX_ser,
    swap2_X_ser, swap2_H2_ser]
  have h1 := q_add_t_sq_mul_H2 E_half E_unit hE_expand
  have h2 : Eq_ser E_unit + Et_ser E_unit + Eq_ser E_unit = Et_ser E_unit := by
    rw [add_comm (Eq_ser E_unit) (Et_ser E_unit), add_assoc, ps2_add_self, add_zero]
  have h3 : (PowerSeries.C PowerSeries.X + PowerSeries.X) ^ 2 * H2_ser E_half + Eq_ser E_unit =
      Et_ser E_unit := by rw [h1]; exact h2
  rw [← h3]
  have hadd : (PowerSeries.C PowerSeries.X * (PowerSeries.C PowerSeries.X + PowerSeries.X) * H2_ser E_half) +
      (PowerSeries.C PowerSeries.X * (PowerSeries.C PowerSeries.X + PowerSeries.X) * H2_ser E_half) = 0 :=
    ps2_add_self _
  calc
    (PowerSeries.C PowerSeries.X + PowerSeries.X) ^ 2 * H2_ser E_half + Eq_ser E_unit +
        PowerSeries.C PowerSeries.X * (PowerSeries.X + PowerSeries.C PowerSeries.X) * H2_ser E_half
      = Eq_ser E_unit + PowerSeries.X * (PowerSeries.C PowerSeries.X + PowerSeries.X) * H2_ser E_half +
        ((PowerSeries.C PowerSeries.X * (PowerSeries.C PowerSeries.X + PowerSeries.X) * H2_ser E_half) +
         (PowerSeries.C PowerSeries.X * (PowerSeries.C PowerSeries.X + PowerSeries.X) * H2_ser E_half)) := by ring
    _ = Eq_ser E_unit + PowerSeries.X * (PowerSeries.C PowerSeries.X + PowerSeries.X) * H2_ser E_half := by
        rw [hadd, add_zero]

lemma constantCoeff_U_ser : PowerSeries.constantCoeff (U_ser E_half E_unit) = E_unit := by
  unfold U_ser Eq_ser
  simp

/-- The generating series `G(q, t) = q * t * H₂(q, t) * U(q, t)⁻¹` in `R⟦t⟧`. -/
noncomputable def G_ser (E_half E_unit M_unit : R) (hEM : E_unit * M_unit = 1) : PowerSeries R :=
  let uE : Rˣ := ⟨E_unit, M_unit, hEM, mul_comm E_unit M_unit ▸ hEM⟩
  PowerSeries.C PowerSeries.X * PowerSeries.X * H2_ser E_half *
    PowerSeries.invOfUnit (U_ser E_half E_unit) uE

lemma swap2_G_ser (hE_expand : E_unit = E_half.expand 2 (by omega)) (hEM : E_unit * M_unit = 1) :
    swap2 (G_ser E_half E_unit M_unit hEM) = G_ser E_half E_unit M_unit hEM := by
  unfold G_ser
  set uE : Rˣ := ⟨E_unit, M_unit, hEM, mul_comm E_unit M_unit ▸ hEM⟩
  have hU_inv : U_ser E_half E_unit * PowerSeries.invOfUnit (U_ser E_half E_unit) uE = 1 :=
    PowerSeries.mul_invOfUnit _ uE (constantCoeff_U_ser E_half E_unit)
  have hinv_swap : swap2 (PowerSeries.invOfUnit (U_ser E_half E_unit) uE) =
      PowerSeries.invOfUnit (U_ser E_half E_unit) uE := by
    have h1 := congrArg swap2 hU_inv
    rw [swap2_mul, swap2_U_ser E_half E_unit hE_expand, swap2_one] at h1
    calc
      swap2 (PowerSeries.invOfUnit (U_ser E_half E_unit) uE)
        = (PowerSeries.invOfUnit (U_ser E_half E_unit) uE * U_ser E_half E_unit) *
            swap2 (PowerSeries.invOfUnit (U_ser E_half E_unit) uE) := by
            rw [mul_comm (PowerSeries.invOfUnit _ _), hU_inv, one_mul]
      _ = PowerSeries.invOfUnit (U_ser E_half E_unit) uE *
            (U_ser E_half E_unit * swap2 (PowerSeries.invOfUnit (U_ser E_half E_unit) uE)) := by ring
      _ = PowerSeries.invOfUnit (U_ser E_half E_unit) uE := by rw [h1, mul_one]
  rw [swap2_mul, swap2_mul, swap2_mul, swap2_CX_ser, swap2_X_ser, swap2_H2_ser, hinv_swap]
  ring

lemma G_ser_func_eq (hE_expand : E_unit = E_half.expand 2 (by omega)) (hEM : E_unit * M_unit = 1) :
    (PowerSeries.C PowerSeries.X + PowerSeries.X) * (Cq_ser E_unit + Ct_ser E_unit) *
      G_ser E_half E_unit M_unit hEM =
    PowerSeries.X * Cq_ser E_unit + PowerSeries.C PowerSeries.X * Ct_ser E_unit := by
  unfold G_ser
  set uE : Rˣ := ⟨E_unit, M_unit, hEM, mul_comm E_unit M_unit ▸ hEM⟩
  have hU_inv : U_ser E_half E_unit * PowerSeries.invOfUnit (U_ser E_half E_unit) uE = 1 :=
    PowerSeries.mul_invOfUnit _ uE (constantCoeff_U_ser E_half E_unit)
  rw [← U_ser_mul_q_add_t E_half E_unit hE_expand]
  calc
    (PowerSeries.C PowerSeries.X + PowerSeries.X) *
        ((PowerSeries.C PowerSeries.X + PowerSeries.X) * U_ser E_half E_unit) *
        (PowerSeries.C PowerSeries.X * PowerSeries.X * H2_ser E_half *
          PowerSeries.invOfUnit (U_ser E_half E_unit) uE)
      = PowerSeries.C PowerSeries.X * PowerSeries.X *
        ((PowerSeries.C PowerSeries.X + PowerSeries.X) ^ 2 * H2_ser E_half) *
        (U_ser E_half E_unit * PowerSeries.invOfUnit (U_ser E_half E_unit) uE) := by ring
    _ = PowerSeries.C PowerSeries.X * PowerSeries.X * (Eq_ser E_unit + Et_ser E_unit) * 1 := by
        rw [q_add_t_sq_mul_H2 E_half E_unit hE_expand, hU_inv]
    _ = PowerSeries.X * Cq_ser E_unit + PowerSeries.C PowerSeries.X * Ct_ser E_unit := by
        unfold Cq_ser Ct_ser Eq_ser
        rw [mul_one, mul_add, map_mul]
        ring

/-- Key identity: `q^d * (G.coeff d) = evalShift d (Q_poly E_unit d) M_unit + 1`. -/
lemma evalShift_Q_poly_eq_one_add_X_pow_mul_G
    (hE_expand : E_unit = E_half.expand 2 (by omega))
    (hE_const : PowerSeries.constantCoeff E_unit = 1)
    (hEM : E_unit * M_unit = 1) (d : ℕ) :
    evalShift d (Q_poly E_unit d) M_unit =
      1 + PowerSeries.X ^ d * (G_ser E_half E_unit M_unit hEM).coeff d := by
  -- Apply substQU to G_ser_func_eq
  have hfe := congrArg substQU (G_ser_func_eq E_half E_unit M_unit hE_expand hEM)
  have hsub_Et : substQU (Et_ser E_unit) = E_qu E_unit := by
    ext n
    simp only [coeff_substQU, Et_ser, E_qu, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    ring
  have hsub_Ct : substQU (Ct_ser E_unit) = PowerSeries.C PowerSeries.X * PowerSeries.X * E_qu E_unit := by
    unfold Ct_ser
    rw [substQU_mul, substQU_X, hsub_Et]
  have hsub_Cq : substQU (Cq_ser E_unit) = PowerSeries.C (PowerSeries.X * E_unit) := substQU_C _
  rw [substQU_mul, substQU_mul, substQU_add, substQU_add, substQU_add, substQU_mul, substQU_mul,
    substQU_C, substQU_X, hsub_Cq, hsub_Ct] at hfe
  -- Factor C(X^2) from both sides of hfe
  have hL :
      (PowerSeries.C PowerSeries.X + PowerSeries.C PowerSeries.X * PowerSeries.X) *
      (PowerSeries.C (PowerSeries.X * E_unit) + PowerSeries.C PowerSeries.X * PowerSeries.X * E_qu E_unit) *
      substQU (G_ser E_half E_unit M_unit hEM) =
      PowerSeries.C (PowerSeries.X ^ 2) *
      ((1 + PowerSeries.X) * (PowerSeries.C E_unit + PowerSeries.X * E_qu E_unit) *
        substQU (G_ser E_half E_unit M_unit hEM)) := by
    simp only [map_pow, map_mul]; ring
  have hR :
      PowerSeries.C PowerSeries.X * PowerSeries.X * PowerSeries.C (PowerSeries.X * E_unit) +
      PowerSeries.C PowerSeries.X * (PowerSeries.C PowerSeries.X * PowerSeries.X * E_qu E_unit) =
      PowerSeries.C (PowerSeries.X ^ 2) *
      (PowerSeries.X * (PowerSeries.C E_unit + E_qu E_unit)) := by
    simp only [map_pow, map_mul]; ring
  rw [hL, hR] at hfe
  have hX2_ne : (PowerSeries.C (PowerSeries.X ^ 2) : PowerSeries R) ≠ 0 := by
    intro h0
    have := congrArg (fun f : PowerSeries R => ((f.coeff 0).coeff 2)) h0
    simp [PowerSeries.coeff_X_pow] at this
  have hcancel1 :
      (1 + PowerSeries.X) * (PowerSeries.C E_unit + PowerSeries.X * E_qu E_unit) *
        substQU (G_ser E_half E_unit M_unit hEM) =
      PowerSeries.X * (PowerSeries.C E_unit + E_qu E_unit) :=
    mul_left_cancel₀ hX2_ne hfe
  -- Compare with G_u = S_ser + ∑ u^d
  set geom : PowerSeries R := PowerSeries.mk fun _ => (1 : R)
  have hgeom : (1 + PowerSeries.X) * geom = 1 := by
    ext n
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_one]
    cases n with
    | zero => simp [geom]
    | succ k => simp [geom, ps_add_self]
  set Gu : PowerSeries R := S_ser E_unit M_unit + geom
  have hGu_eq :
      (1 + PowerSeries.X) * (PowerSeries.C E_unit + PowerSeries.X * E_qu E_unit) * Gu =
      PowerSeries.X * (PowerSeries.C E_unit + E_qu E_unit) := by
    dsimp only [Gu]
    rw [mul_add]
    have hA : (1 + PowerSeries.X) * (PowerSeries.C E_unit + PowerSeries.X * E_qu E_unit) *
        S_ser E_unit M_unit = (1 + PowerSeries.X) * PowerSeries.C E_unit := by
      rw [mul_assoc, S_ser_eq_aux E_unit M_unit hE_const hEM]
    have hB : (1 + PowerSeries.X) * (PowerSeries.C E_unit + PowerSeries.X * E_qu E_unit) * geom =
        PowerSeries.C E_unit + PowerSeries.X * E_qu E_unit := by
      calc
        (1 + PowerSeries.X) * (PowerSeries.C E_unit + PowerSeries.X * E_qu E_unit) * geom
          = (PowerSeries.C E_unit + PowerSeries.X * E_qu E_unit) * ((1 + PowerSeries.X) * geom) := by ring
        _ = PowerSeries.C E_unit + PowerSeries.X * E_qu E_unit := by rw [hgeom, mul_one]
    rw [hA, hB]
    have hadd : PowerSeries.C E_unit + PowerSeries.C E_unit = (0 : PowerSeries R) := ps2_add_self _
    calc
      (1 + PowerSeries.X) * PowerSeries.C E_unit + (PowerSeries.C E_unit + PowerSeries.X * E_qu E_unit)
        = (PowerSeries.C E_unit + PowerSeries.C E_unit) +
          PowerSeries.X * (PowerSeries.C E_unit + E_qu E_unit) := by ring
      _ = PowerSeries.X * (PowerSeries.C E_unit + E_qu E_unit) := by rw [hadd, zero_add]
  -- Cancel the unit (1 + X) * (C E_unit + X * E_qu)
  have hmul_eq :
      (1 + PowerSeries.X) * (PowerSeries.C E_unit + PowerSeries.X * E_qu E_unit) *
        substQU (G_ser E_half E_unit M_unit hEM) =
      (1 + PowerSeries.X) * (PowerSeries.C E_unit + PowerSeries.X * E_qu E_unit) * Gu :=
    hcancel1.trans hGu_eq.symm
  have hunit_mul : IsUnit ((1 + PowerSeries.X) * (PowerSeries.C E_unit + PowerSeries.X * E_qu E_unit)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, map_add, map_add, map_one,
      PowerSeries.constantCoeff_X, add_zero, one_mul, PowerSeries.constantCoeff_C,
      map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero]
    exact ⟨⟨E_unit, M_unit, hEM, mul_comm E_unit M_unit ▸ hEM⟩, rfl⟩
  have hsub_eq : substQU (G_ser E_half E_unit M_unit hEM) = Gu :=
    hunit_mul.mul_left_cancel hmul_eq
  have hd := congrArg (fun f : PowerSeries R => f.coeff d) hsub_eq
  simp only [coeff_substQU, Gu, map_add, S_ser, geom, PowerSeries.coeff_mk] at hd
  calc
    evalShift d (Q_poly E_unit d) M_unit
      = (evalShift d (Q_poly E_unit d) M_unit + 1) + 1 := by
        rw [add_assoc, ps_add_self, add_zero]
    _ = 1 + PowerSeries.X ^ d * (G_ser E_half E_unit M_unit hEM).coeff d := by
        rw [← hd, add_comm]

/-- `B_mod2 d s = [q^s] Q_d(M) = [q^{d+s}] (evalShift d (Q_d) M_unit)` for `d, s ≥ 1`. -/
noncomputable def B_mod2 (E_unit M_unit : R) (d s : ℕ) : F2 :=
  (evalShift d (Q_poly E_unit d) M_unit).coeff (d + s)

lemma B_mod2_eq_G_coeff (hE_expand : E_unit = E_half.expand 2 (by omega))
    (hE_const : PowerSeries.constantCoeff E_unit = 1) (hEM : E_unit * M_unit = 1)
    {d s : ℕ} (hs : 1 ≤ s) :
    B_mod2 E_unit M_unit d s = ((G_ser E_half E_unit M_unit hEM).coeff d).coeff s := by
  unfold B_mod2
  rw [evalShift_Q_poly_eq_one_add_X_pow_mul_G E_half E_unit M_unit hE_expand hE_const hEM d,
    map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add, add_comm d s, PowerSeries.coeff_X_pow_mul]

lemma B_mod2_symm (hE_expand : E_unit = E_half.expand 2 (by omega))
    (hE_const : PowerSeries.constantCoeff E_unit = 1) (hEM : E_unit * M_unit = 1)
    {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) :
    B_mod2 E_unit M_unit d s = B_mod2 E_unit M_unit s d := by
  rw [B_mod2_eq_G_coeff E_half E_unit M_unit hE_expand hE_const hEM hs,
    B_mod2_eq_G_coeff E_half E_unit M_unit hE_expand hE_const hEM hd]
  have hsw := swap2_G_ser E_half E_unit M_unit hE_expand hEM
  have := congrArg (fun f : PowerSeries R => (f.coeff d).coeff s) hsw
  simpa only [coeff_swap2] using this.symm

lemma evalShift_Q_poly_coeff_le (hE_expand : E_unit = E_half.expand 2 (by omega))
    (hE_const : PowerSeries.constantCoeff E_unit = 1) (hEM : E_unit * M_unit = 1)
    {d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ d) :
    (evalShift d (Q_poly E_unit d) M_unit).coeff m = if m = 0 then 1 else 0 := by
  rw [evalShift_Q_poly_eq_one_add_X_pow_mul_G E_half E_unit M_unit hE_expand hE_const hEM d,
    map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul']
  by_cases hmd : d ≤ m
  · have heq : m = d := by omega
    subst heq
    rw [if_pos le_rfl, Nat.sub_self, if_neg (by omega), zero_add]
    -- Constant term of G.coeff d is 0 because G has a factor C(X)
    unfold G_ser
    set uE : Rˣ := ⟨E_unit, M_unit, hEM, mul_comm E_unit M_unit ▸ hEM⟩
    rw [mul_assoc (PowerSeries.C PowerSeries.X), mul_assoc (PowerSeries.C PowerSeries.X),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
  · rw [if_neg hmd, add_zero]

private lemma cm_rearr1 (a x1 e c x2 m : R) :
    (a * (x1 * e)) * (c * x2 * m) = c * a * (x1 * x2) * (e * m) := by
  rw [mul_assoc c x2 m, mul_comm (a * (x1 * e)) (c * (x2 * m)), mul_assoc c,
    mul_comm (x2 * m) (a * (x1 * e)), mul_assoc a, mul_assoc x1,
    ← mul_assoc e x2 m, mul_comm e x2, mul_assoc x2 e m,
    ← mul_assoc x1 x2 (e * m), ← mul_assoc a (x1 * x2) (e * m),
    ← mul_assoc c (a * (x1 * x2)) (e * m), ← mul_assoc c a (x1 * x2)]

private lemma cm_rearr2 (c a x : R) :
    c * a * x = c * x * a := by
  rw [mul_assoc, mul_comm a x, ← mul_assoc]

private lemma cm_rearr3 (c x1 x2 e m1 m2 : R) :
    c * (x1 * x2) * (e * m1) * m2 = x1 * e * (c * x2 * (m1 * m2)) := by
  rw [mul_assoc (c * (x1 * x2)) (e * m1) m2, mul_assoc e m1 m2,
    ← mul_assoc c x1 x2, mul_comm c x1, mul_assoc x1 c x2,
    mul_assoc x1 (c * x2), ← mul_assoc (c * x2) e (m1 * m2),
    mul_comm (c * x2) e, mul_assoc e (c * x2) (m1 * m2), ← mul_assoc x1 e]

private lemma cm_rearr4 (x1 c x2 m : R) :
    x1 * (c * x2 * m) = c * (x1 * x2) * m := by
  rw [← mul_assoc x1, ← mul_assoc x1, mul_comm x1 c, mul_assoc c x1 x2]

private lemma cm_rearr5 (c x1 x2 e : R) :
    c * x1 * (x2 * e) = (x1 * x2) * (c * e) := by
  rw [mul_comm c x1, mul_assoc x1 c, ← mul_assoc c x2 e, mul_comm c x2,
    mul_assoc x2 c e, ← mul_assoc x1 x2]

private lemma ca_rearr (a b c : R) :
    (a + c) + b = a + b + c := by
  rw [add_assoc, add_comm c b, ← add_assoc]

private lemma C12_mul_evalShift_Q_poly_part1_gen
    (hEM : E_unit * M_unit = 1)
    (hC_mod24 : ∀ j n : ℕ, j % 24 ≠ n % 24 → ((PowerSeries.X * E_unit) ^ j).coeff n = 0)
    {a b c d : ℕ} (ha : a = c + b) (hb_lt : b < a) (hb_le : b ≤ d)
    (huniq : ∀ j < a, j ≠ b → j % 24 ≠ d % 24) :
    ∑ j ∈ (Finset.range (d + 1)).filter (fun j => j < a),
      (PowerSeries.X * E_unit) ^ a *
        (PowerSeries.C ((Q_poly E_unit d).coeff j) * PowerSeries.X ^ (d - j) * M_unit ^ j) =
    PowerSeries.C (((PowerSeries.X * E_unit) ^ b).coeff d) * PowerSeries.X ^ d * (PowerSeries.X * E_unit) ^ c := by
  rw [Finset.sum_eq_single b]
  · rw [coeff_Q_poly, if_pos hb_le]
    have h12 : (PowerSeries.X * E_unit) ^ a =
        (PowerSeries.X * E_unit) ^ c * (PowerSeries.X ^ b * E_unit ^ b) := by
      rw [ha, pow_add, mul_pow (PowerSeries.X : R) E_unit b]
    have hEMb : E_unit ^ b * M_unit ^ b = 1 := by rw [← mul_pow, hEM, one_pow]
    have hXd : (PowerSeries.X : R) ^ b * PowerSeries.X ^ (d - b) = PowerSeries.X ^ d := by
      rw [← pow_add, Nat.add_sub_of_le hb_le]
    rw [h12, cm_rearr1, hXd, hEMb, mul_one, cm_rearr2]
  · intro j hj hne
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rw [coeff_Q_poly, if_pos (by omega), hC_mod24 j d (huniq j hj.2 hne),
      map_zero, zero_mul, zero_mul, mul_zero]
  · intro hnot
    exfalso; apply hnot
    simp only [Finset.mem_filter, Finset.mem_range]; omega

private lemma C12_mul_evalShift_Q_poly_part2_gen
    (hEM : E_unit * M_unit = 1) (a d : ℕ) :
    ∑ j ∈ (Finset.range (d + 1)).filter (fun j => a ≤ j),
      (PowerSeries.X * E_unit) ^ a *
        (PowerSeries.C ((Q_poly E_unit d).coeff j) * PowerSeries.X ^ (d - j) * M_unit ^ j) =
    ∑ k ∈ Finset.range (d + 1),
      PowerSeries.C (if a + k ≤ d then ((PowerSeries.X * E_unit) ^ (a + k)).coeff d else 0) *
        PowerSeries.X ^ (d - k) * M_unit ^ k := by
  have hEMa : E_unit ^ a * M_unit ^ a = 1 := by rw [← mul_pow, hEM, one_pow]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1)) (fun k => a + k ≤ d)]
  have htail0 :
      ∑ k ∈ (Finset.range (d + 1)).filter (fun k => ¬ a + k ≤ d),
        PowerSeries.C (if a + k ≤ d then ((PowerSeries.X * E_unit) ^ (a + k)).coeff d else 0) *
          PowerSeries.X ^ (d - k) * M_unit ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_filter] at hk; rw [if_neg hk.2, map_zero, zero_mul, zero_mul]
  rw [htail0, add_zero]
  refine Finset.sum_bij (fun k _ => a + k) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
  · intro k₁ _ k₂ _ h; omega
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨j - a, ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    rw [if_pos hk.2, coeff_Q_poly, if_pos hk.2, mul_pow (PowerSeries.X : R) E_unit a, pow_add M_unit a k]
    have hX : (PowerSeries.X : R) ^ a * PowerSeries.X ^ (d - (a + k)) = PowerSeries.X ^ (d - k) := by
      rw [← pow_add, show a + (d - (a + k)) = d - k by omega]
    rw [← cm_rearr3, hX, hEMa, mul_one]

private lemma X_pow_mul_evalShift_Q_poly (d t : ℕ) (ht : t < d) :
    PowerSeries.X ^ t * evalShift (d - t) (Q_poly E_unit (d - t)) M_unit =
    evalShift d (Q_poly E_unit (d - t)) M_unit := by
  unfold evalShift
  rw [Finset.mul_sum]
  have hzero_tail : ∀ j ∈ Finset.range (d + 1), j ∉ Finset.range (d - t + 1) →
      PowerSeries.C ((Q_poly E_unit (d - t)).coeff j) * PowerSeries.X ^ (d - j) * M_unit ^ j = 0 := by
    intro j _ hnot
    rw [Finset.mem_range] at hnot
    rw [coeff_Q_poly, if_neg (by omega), map_zero, zero_mul, zero_mul]
  rw [← Finset.sum_subset (Finset.range_mono (by omega)) hzero_tail]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hexp : t + (d - t - j) = d - j := by omega
  rw [cm_rearr4, ← pow_add, hexp]

private lemma C12_mul_evalShift_Q_poly_L_split_gen
    (hEM : E_unit * M_unit = 1)
    (hC_mod24 : ∀ j n : ℕ, j % 24 ≠ n % 24 → ((PowerSeries.X * E_unit) ^ j).coeff n = 0)
    {a b c d : ℕ} (ha : a = c + b) (hb_lt : b < a) (hb_le : b ≤ d)
    (huniq : ∀ j < a, j ≠ b → j % 24 ≠ d % 24) :
    (PowerSeries.X * E_unit) ^ a * evalShift d (Q_poly E_unit d) M_unit +
    PowerSeries.C (((PowerSeries.X * E_unit) ^ b).coeff d) * PowerSeries.X ^ d * (PowerSeries.X * E_unit) ^ c =
    evalShift d (∑ k ∈ Finset.range (d + 1),
      if a + k ≤ d then
        Polynomial.C (((PowerSeries.X * E_unit) ^ (a + k)).coeff d) * Polynomial.X ^ k
      else 0) M_unit := by
  unfold evalShift
  rw [Finset.mul_sum]
  have hcoeff_P : ∀ j ∈ Finset.range (d + 1),
      (∑ k ∈ Finset.range (d + 1),
        if a + k ≤ d then
          Polynomial.C (((PowerSeries.X * E_unit) ^ (a + k)).coeff d) * Polynomial.X ^ k
        else 0).coeff j =
      if a + j ≤ d then ((PowerSeries.X * E_unit) ^ (a + j)).coeff d else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · split_ifs <;> simp
    · intro k _ hne; split_ifs <;> simp [Ne.symm hne]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hj)
  have hsplit_j : Finset.range (d + 1) =
      (Finset.range (d + 1)).filter (fun j => j < a) ∪
      (Finset.range (d + 1)).filter (fun j => a ≤ j) := by
    ext j
    by_cases hj : j ∈ Finset.range (d + 1)
    · simp only [Finset.mem_union, Finset.mem_filter, hj, true_and, true_iff]; omega
    · simp only [Finset.mem_union, Finset.mem_filter, hj, false_and, or_self]
  have hdisj_j : Disjoint ((Finset.range (d + 1)).filter (fun j => j < a))
      ((Finset.range (d + 1)).filter (fun j => a ≤ j)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  conv_lhs => rw [hsplit_j, Finset.sum_union hdisj_j]
  rw [C12_mul_evalShift_Q_poly_part1_gen E_unit M_unit hEM hC_mod24 ha hb_lt hb_le huniq,
    C12_mul_evalShift_Q_poly_part2_gen E_unit M_unit hEM a d,
    add_comm (PowerSeries.C _ * _ * _), add_assoc, ps_add_self, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hcoeff_P k hk]

private lemma C12_mul_evalShift_Q_poly_hT1
    (hE_expand : E_unit = E_half.expand 2 (by omega))
    (hE_const : PowerSeries.constantCoeff E_unit = 1)
    (hEM : E_unit * M_unit = 1)
    {a d m : ℕ} (hd_pos : 1 ≤ d) (hm : m ≤ d) :
    ((PowerSeries.X * E_unit) ^ a * evalShift d (Q_poly E_unit d) M_unit).coeff m =
    ((PowerSeries.X * E_unit) ^ a).coeff m := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (m, 0)]
  · rw [evalShift_Q_poly_coeff_le E_half E_unit M_unit hE_expand hE_const hEM hd_pos (Nat.zero_le d),
      if_pos rfl, mul_one]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hx2_ne : x.2 ≠ 0 := by intro h0; apply hne; ext <;> omega
    rw [evalShift_Q_poly_coeff_le E_half E_unit M_unit hE_expand hE_const hEM hd_pos (by omega),
      if_neg hx2_ne, mul_zero]
  · intro hnot; exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero m))

private lemma C12_mul_evalShift_Q_poly_hT2
    (hE_expand : E_unit = E_half.expand 2 (by omega))
    (hE_const : PowerSeries.constantCoeff E_unit = 1)
    (hEM : E_unit * M_unit = 1)
    {a d m : ℕ} (ha_pos : 1 ≤ a) (hm : m ≤ d)
    (hndvd : ∀ v : ℕ, v % 2 = 1 → a * v ^ 2 ≠ d)
    (hCa : ∀ n : ℕ, ((PowerSeries.X * E_unit) ^ a).coeff n =
      if ∃ v : ℕ, v % 2 = 1 ∧ a * v ^ 2 = n then 1 else 0) :
    (∑ v ∈ (Finset.range d).filter (fun v => v % 2 = 1 ∧ a * v ^ 2 < d),
      PowerSeries.X ^ (a * v ^ 2) *
        evalShift (d - a * v ^ 2) (Q_poly E_unit (d - a * v ^ 2)) M_unit).coeff m =
    ((PowerSeries.X * E_unit) ^ a).coeff m := by
  set S_v : Finset ℕ := (Finset.range d).filter (fun v => v % 2 = 1 ∧ a * v ^ 2 < d)
  rw [map_sum, hCa m]
  have hterm_v : ∀ v ∈ S_v,
      (PowerSeries.X ^ (a * v ^ 2) *
        evalShift (d - a * v ^ 2) (Q_poly E_unit (d - a * v ^ 2)) M_unit).coeff m =
      if a * v ^ 2 = m then 1 else 0 := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hle : a * v ^ 2 ≤ m
    · rw [if_pos hle, evalShift_Q_poly_coeff_le E_half E_unit M_unit hE_expand hE_const hEM
        (by omega) (by omega)]
      by_cases heq : a * v ^ 2 = m
      · rw [if_pos (by omega), if_pos heq]
      · rw [if_neg (by omega), if_neg heq]
    · rw [if_neg hle, if_neg (by omega)]
  rw [Finset.sum_congr rfl hterm_v]
  by_cases hex : ∃ v : ℕ, v % 2 = 1 ∧ a * v ^ 2 = m
  · rw [if_pos hex]
    rcases hex with ⟨v₀, hv0_odd, hv0_eq⟩
    have hv0_lt : a * v₀ ^ 2 < d := by
      have hne_d : m ≠ d := by
        intro hmd; exact hndvd v₀ hv0_odd (hv0_eq.trans hmd)
      omega
    have hv0_mem : v₀ ∈ S_v := by
      simp only [S_v, Finset.mem_filter, Finset.mem_range]
      have hv0_le_sq : v₀ ≤ v₀ ^ 2 := Nat.le_self_pow (by omega) v₀
      have hv0_sq_le : v₀ ^ 2 ≤ a * v₀ ^ 2 := Nat.le_mul_of_pos_left _ ha_pos
      exact ⟨by omega, hv0_odd, hv0_lt⟩
    rw [Finset.sum_eq_single v₀]
    · rw [if_pos hv0_eq]
    · intro v _ hne
      rw [if_neg]
      intro hveq
      apply hne
      have hsq : v ^ 2 = v₀ ^ 2 := Nat.eq_of_mul_eq_mul_left ha_pos (hveq.trans hv0_eq.symm)
      exact (Nat.pow_left_inj (by omega : 2 ≠ 0)).mp hsq
    · intro hnot; exact (hnot hv0_mem).elim
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hv' := (Finset.mem_filter.mp hv).2
    rw [if_neg]; intro hveq; exact hex ⟨v, hv'.1, hveq⟩

private lemma eq_of_add_add_eq_zero_R {x y z : R} (h : 0 = (x + y) + z) : x = y + z := by
  have h1 : x + (y + z) = 0 := by
    rw [← add_assoc]
    exact h.symm
  rw [← add_zero x, ← ps_add_self (y + z), ← add_assoc, h1, zero_add]

private lemma C12_mul_evalShift_Q_poly_gen
    (hE_expand : E_unit = E_half.expand 2 (by omega))
    (hE_const : PowerSeries.constantCoeff E_unit = 1)
    (hEM : E_unit * M_unit = 1)
    (hC_mod24 : ∀ j n : ℕ, j % 24 ≠ n % 24 → ((PowerSeries.X * E_unit) ^ j).coeff n = 0)
    {a b c d : ℕ} (ha : a = c + b) (ha_pos : 1 ≤ a) (hb_lt : b < a) (hb_le : b ≤ d)
    (hc_pos : 1 ≤ c) (hd_pos : 1 ≤ d)
    (huniq : ∀ j < a, j ≠ b → j % 24 ≠ d % 24)
    (hndvd : ∀ v : ℕ, v % 2 = 1 → a * v ^ 2 ≠ d)
    (hCa : ∀ n : ℕ, ((PowerSeries.X * E_unit) ^ a).coeff n =
      if ∃ v : ℕ, v % 2 = 1 ∧ a * v ^ 2 = n then 1 else 0) :
    (PowerSeries.X * E_unit) ^ a * evalShift d (Q_poly E_unit d) M_unit =
      (∑ v ∈ (Finset.range d).filter (fun v => v % 2 = 1 ∧ a * v ^ 2 < d),
        PowerSeries.X ^ (a * v ^ 2) * evalShift (d - a * v ^ 2) (Q_poly E_unit (d - a * v ^ 2)) M_unit) +
      PowerSeries.C (((PowerSeries.X * E_unit) ^ b).coeff d) * PowerSeries.X ^ d * (PowerSeries.X * E_unit) ^ c := by
  have hL_split := C12_mul_evalShift_Q_poly_L_split_gen E_unit M_unit hEM hC_mod24 ha hb_lt hb_le huniq
  set P1 : Polynomial F2 := ∑ k ∈ Finset.range (d + 1),
    if a + k ≤ d then Polynomial.C (((PowerSeries.X * E_unit) ^ (a + k)).coeff d) * Polynomial.X ^ k else 0
  set S_v : Finset ℕ := (Finset.range d).filter (fun v => v % 2 = 1 ∧ a * v ^ 2 < d)
  set P2 : Polynomial F2 := ∑ v ∈ S_v, Q_poly E_unit (d - a * v ^ 2)
  have hsum_evalShift :
      ∑ v ∈ S_v, PowerSeries.X ^ (a * v ^ 2) * evalShift (d - a * v ^ 2) (Q_poly E_unit (d - a * v ^ 2)) M_unit =
      evalShift d P2 M_unit := by
    have h1 : ∑ v ∈ S_v, PowerSeries.X ^ (a * v ^ 2) *
        evalShift (d - a * v ^ 2) (Q_poly E_unit (d - a * v ^ 2)) M_unit =
        ∑ v ∈ S_v, evalShift d (Q_poly E_unit (d - a * v ^ 2)) M_unit :=
      Finset.sum_congr rfl fun v hv => X_pow_mul_evalShift_Q_poly E_unit M_unit d (a * v ^ 2)
        (Finset.mem_filter.mp hv).2.2
    rw [h1]
    dsimp only [P2]
    clear h1
    induction S_v using Finset.induction_on with
    | empty => simp [evalShift]
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, evalShift_add, ih]
  have hdiff_eq :
      evalShift d (P1 + P2) M_unit =
      (PowerSeries.X * E_unit) ^ a * evalShift d (Q_poly E_unit d) M_unit +
      (∑ v ∈ S_v, PowerSeries.X ^ (a * v ^ 2) *
        evalShift (d - a * v ^ 2) (Q_poly E_unit (d - a * v ^ 2)) M_unit) +
      PowerSeries.C (((PowerSeries.X * E_unit) ^ b).coeff d) * PowerSeries.X ^ d * (PowerSeries.X * E_unit) ^ c := by
    rw [evalShift_add, ← hL_split, ← hsum_evalShift]
    exact ca_rearr _ _ _
  have hvanish : ∀ m ≤ d, (evalShift d (P1 + P2) M_unit).coeff m = 0 := by
    intro m hm
    rw [hdiff_eq, map_add, map_add,
      C12_mul_evalShift_Q_poly_hT1 E_half E_unit M_unit hE_expand hE_const hEM hd_pos hm,
      C12_mul_evalShift_Q_poly_hT2 E_half E_unit M_unit hE_expand hE_const hEM ha_pos hm hndvd hCa]
    have hT3 : (PowerSeries.C (((PowerSeries.X * E_unit) ^ b).coeff d) * PowerSeries.X ^ d *
        (PowerSeries.X * E_unit) ^ c).coeff m = 0 := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, mul_pow (PowerSeries.X : R) E_unit c,
        ← mul_assoc, ← pow_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]
    rw [hT3, add_zero, f2_add_self]
  have hM_const : PowerSeries.constantCoeff M_unit = 1 := by
    have := congrArg PowerSeries.constantCoeff hEM
    rw [map_mul, map_one, hE_const, one_mul] at this
    exact this
  have hP_zero := evalShift_zero_of_coeff_zero hM_const hvanish
  have hzero : evalShift d (P1 + P2) M_unit = 0 := by
    unfold evalShift
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hP_zero j (by omega), map_zero, zero_mul, zero_mul]
  rw [hzero] at hdiff_eq
  exact eq_of_add_add_eq_zero_R hdiff_eq

/-- The `a = 12` polynomial identity in `R = (ZMod 2)⟦q⟧` for `d ≡ 5 (mod 24)`:
`C_q^12 * (evalShift d (Q_d) M_unit) = ∑_{12*v^2 < d, v odd} q^{12*v^2} * (evalShift (d - 12*v^2) (Q_{d-12*v^2}) M_unit) + c_5(d) * q^d * C_q^7`. -/
lemma C12_mul_evalShift_Q_poly
    (hE_expand : E_unit = E_half.expand 2 (by omega))
    (hE_const : PowerSeries.constantCoeff E_unit = 1)
    (hEM : E_unit * M_unit = 1)
    (hC_mod24 : ∀ j n : ℕ, j % 24 ≠ n % 24 → ((PowerSeries.X * E_unit) ^ j).coeff n = 0)
    (hC12 : ∀ n : ℕ, ((PowerSeries.X * E_unit) ^ 12).coeff n =
      if ∃ v : ℕ, v % 2 = 1 ∧ 12 * v ^ 2 = n then 1 else 0)
    {d : ℕ} (hd24 : d % 24 = 5) :
    (PowerSeries.X * E_unit) ^ 12 * evalShift d (Q_poly E_unit d) M_unit =
      (∑ v ∈ (Finset.range d).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < d),
        PowerSeries.X ^ (12 * v ^ 2) * evalShift (d - 12 * v ^ 2) (Q_poly E_unit (d - 12 * v ^ 2)) M_unit) +
      PowerSeries.C (((PowerSeries.X * E_unit) ^ 5).coeff d) * PowerSeries.X ^ d * (PowerSeries.X * E_unit) ^ 7 :=
  C12_mul_evalShift_Q_poly_gen E_half E_unit M_unit hE_expand hE_const hEM hC_mod24
    (a := 12) (b := 5) (c := 7) rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun j hj hne => by omega)
    (fun v _ h => by have : 12 ∣ d := ⟨v ^ 2, h.symm⟩; omega) hC12

/-- Extracting the coefficient of `q^{d + s}` gives the `a = 12` congruence for `B_mod2`! -/
lemma B_mod2_congruence_a12
    (hE_expand : E_unit = E_half.expand 2 (by omega))
    (hE_const : PowerSeries.constantCoeff E_unit = 1)
    (hEM : E_unit * M_unit = 1)
    (hC_mod24 : ∀ j n : ℕ, j % 24 ≠ n % 24 → ((PowerSeries.X * E_unit) ^ j).coeff n = 0)
    (hC12 : ∀ n : ℕ, ((PowerSeries.X * E_unit) ^ 12).coeff n =
      if ∃ v : ℕ, v % 2 = 1 ∧ 12 * v ^ 2 = n then 1 else 0)
    {d s : ℕ} (hd24 : d % 24 = 5) (hs24 : s % 24 = 7) :
    (∑ v ∈ (Finset.range s).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < s),
        B_mod2 E_unit M_unit d (s - 12 * v ^ 2)) +
    (∑ v ∈ (Finset.range d).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < d),
        B_mod2 E_unit M_unit s (d - 12 * v ^ 2)) =
    ((PowerSeries.X * E_unit) ^ 5).coeff d * ((PowerSeries.X * E_unit) ^ 7).coeff s +
      if ∃ v : ℕ, v % 2 = 1 ∧ 12 * v ^ 2 = d + s then 1 else 0 := by
  have hd_pos : 1 ≤ d := by omega
  have hs_pos : 1 ≤ s := by omega
  have hid := congrArg (fun f : R => f.coeff (d + s))
    (C12_mul_evalShift_Q_poly E_half E_unit M_unit hE_expand hE_const hEM hC_mod24 hC12 hd24)
  -- LHS coeff (d + s): antidiagonal sum of C^12 and evalShift d Q_d M
  have hLHS :
      ((PowerSeries.X * E_unit) ^ 12 * evalShift d (Q_poly E_unit d) M_unit).coeff (d + s) =
      (if ∃ v : ℕ, v % 2 = 1 ∧ 12 * v ^ 2 = d + s then 1 else 0) +
      ∑ v ∈ (Finset.range s).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < s),
        B_mod2 E_unit M_unit d (s - 12 * v ^ 2) := by
    rw [PowerSeries.coeff_mul]
    -- Split x = (x.1, x.2) into x.2 = 0 (gives C^12.coeff (d + s)) vs 1 ≤ x.2 ≤ d (vanishes!) vs x.2 > d
    have hsplit : Finset.HasAntidiagonal.antidiagonal (d + s) =
        {(d + s, 0)} ∪
        ((Finset.HasAntidiagonal.antidiagonal (d + s)).filter (fun x => 1 ≤ x.2 ∧ x.2 ≤ d)) ∪
        ((Finset.HasAntidiagonal.antidiagonal (d + s)).filter (fun x => d < x.2)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.HasAntidiagonal.mem_antidiagonal, Prod.ext_iff]
      omega
    have hdisj1 : Disjoint ({(d + s, 0)} : Finset (ℕ × ℕ))
        ((Finset.HasAntidiagonal.antidiagonal (d + s)).filter (fun x => 1 ≤ x.2 ∧ x.2 ≤ d)) := by
      simp [Finset.disjoint_singleton_left]
    have hdisj2 : Disjoint
        ({(d + s, 0)} ∪ (Finset.HasAntidiagonal.antidiagonal (d + s)).filter (fun x => 1 ≤ x.2 ∧ x.2 ≤ d))
        ((Finset.HasAntidiagonal.antidiagonal (d + s)).filter (fun x => d < x.2)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at h1 h2
        rcases h1 with rfl | h1' <;> omega
    rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    have hT0 : ((PowerSeries.X * E_unit) ^ 12).coeff (d + s) *
        (evalShift d (Q_poly E_unit d) M_unit).coeff 0 =
        if ∃ v : ℕ, v % 2 = 1 ∧ 12 * v ^ 2 = d + s then 1 else 0 := by
      rw [hC12, evalShift_Q_poly_coeff_le E_half E_unit M_unit hE_expand hE_const hEM hd_pos (Nat.zero_le d),
        if_pos rfl, mul_one]
    have hTmid : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (d + s)).filter (fun x => 1 ≤ x.2 ∧ x.2 ≤ d),
        ((PowerSeries.X * E_unit) ^ 12).coeff x.1 *
          (evalShift d (Q_poly E_unit d) M_unit).coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := (Finset.mem_filter.mp hx).2
      rw [evalShift_Q_poly_coeff_le E_half E_unit M_unit hE_expand hE_const hEM hd_pos hx'.2,
        if_neg (by omega), mul_zero]
    have hThi :
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (d + s)).filter (fun x => d < x.2),
          ((PowerSeries.X * E_unit) ^ 12).coeff x.1 *
            (evalShift d (Q_poly E_unit d) M_unit).coeff x.2 =
        ∑ v ∈ (Finset.range s).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < s),
          B_mod2 E_unit M_unit d (s - 12 * v ^ 2) := by
      -- Restrict to x where C^12.coeff x.1 ≠ 0, i.e., x.1 = 12 * v^2 with v odd
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun x => ∃ v : ℕ, v % 2 = 1 ∧ 12 * v ^ 2 = x.1)]
      have hzero_rest :
          ∑ x ∈ ((Finset.HasAntidiagonal.antidiagonal (d + s)).filter (fun x => d < x.2)).filter
              (fun x => ¬ ∃ v : ℕ, v % 2 = 1 ∧ 12 * v ^ 2 = x.1),
            ((PowerSeries.X * E_unit) ^ 12).coeff x.1 *
              (evalShift d (Q_poly E_unit d) M_unit).coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.mem_filter] at hx
        rw [hC12, if_neg hx.2, zero_mul]
      rw [hzero_rest, add_zero]
      symm
      refine Finset.sum_bij (fun v _ => (12 * v ^ 2, d + (s - 12 * v ^ 2))) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hv ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨v, hv.2.1, rfl⟩⟩
      · intro v₁ _ v₂ _ h
        have h1 : 12 * v₁ ^ 2 = 12 * v₂ ^ 2 := congrArg Prod.fst h
        nlinarith
      · intro x hx
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rcases hx.2 with ⟨v, hv_odd, hv_eq⟩
        refine ⟨v, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by nlinarith, hv_odd, by omega⟩
        · ext <;> omega
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_range] at hv
        rw [hC12, if_pos ⟨v, hv.2.1, rfl⟩, one_mul, B_mod2]
    rw [hT0, hTmid, add_zero, hThi]
  -- RHS coeff (d + s)
  rw [map_add, map_sum] at hid
  have hR1 :
      ∑ v ∈ (Finset.range d).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < d),
        (PowerSeries.X ^ (12 * v ^ 2) *
          evalShift (d - 12 * v ^ 2) (Q_poly E_unit (d - 12 * v ^ 2)) M_unit).coeff (d + s) =
      ∑ v ∈ (Finset.range d).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < d),
        B_mod2 E_unit M_unit s (d - 12 * v ^ 2) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' := (Finset.mem_filter.mp hv).2
    rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega),
      show d + s - 12 * v ^ 2 = (d - 12 * v ^ 2) + s by omega]
    change B_mod2 E_unit M_unit (d - 12 * v ^ 2) s = B_mod2 E_unit M_unit s (d - 12 * v ^ 2)
    exact B_mod2_symm E_half E_unit M_unit hE_expand hE_const hEM (by omega) hs_pos
  have hR2 :
      (PowerSeries.C (((PowerSeries.X * E_unit) ^ 5).coeff d) * PowerSeries.X ^ d *
        (PowerSeries.X * E_unit) ^ 7).coeff (d + s) =
      ((PowerSeries.X * E_unit) ^ 5).coeff d * ((PowerSeries.X * E_unit) ^ 7).coeff s := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, add_comm d s, PowerSeries.coeff_X_pow_mul]
  rw [hLHS, hR1, hR2] at hid
  -- From `γ + A = B + c` in ZMod 2, deduce `A + B = c + γ`!
  set γ : F2 := if ∃ v : ℕ, v % 2 = 1 ∧ 12 * v ^ 2 = d + s then 1 else 0
  set A : F2 := ∑ v ∈ (Finset.range s).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < s),
    B_mod2 E_unit M_unit d (s - 12 * v ^ 2)
  set B : F2 := ∑ v ∈ (Finset.range d).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < d),
    B_mod2 E_unit M_unit s (d - 12 * v ^ 2)
  set c : F2 := ((PowerSeries.X * E_unit) ^ 5).coeff d * ((PowerSeries.X * E_unit) ^ 7).coeff s
  calc
    A + B = (γ + A) + B + γ := by
        have : γ + γ = 0 := f2_add_self γ; linear_combination -this
    _ = (B + c) + B + γ := by rw [hid]
    _ = c + γ := by
        have : B + B = 0 := f2_add_self B; linear_combination this

end FaberTheory

end ScratchMod3

end Sec_mod3


section Sec_mod4

/-
Scratch Module 4:
Modular Hecke-Faber identity for `H(z) = E₄(3z) / η(3z)^8` and mod-2 reduction
`B(ℓ, s) ≡ p((ℓ*s + 1)/24) (mod 2)` for prime `ℓ > 3`, `ℓ ∤ s`, `24 ∣ (ℓ*s + 1)`.
-/

open Finset Filter Topology ModularForm ModularGroup MatrixGroups
open Complex hiding eta
open UpperHalfPlane hiding I
open Function (Periodic)
open scoped Real

namespace ScratchMod4

/- ### Part 1: Explicit character `phi3` on `SL(2, ℤ)` factoring through `SL(2, ZMod 3)` -/

def phi3Raw (a b c d : ZMod 3) : ZMod 3 :=
  -(a + d) * c - a * b * (1 - c ^ 2)

lemma phi3Raw_mul_S (a b c d : ZMod 3) (hdet : a * d - b * c = 1) :
    phi3Raw b (-a) d (-c) = phi3Raw a b c d := by
  revert a b c d hdet
  decide

lemma phi3Raw_mul_T (a b c d : ZMod 3) (hdet : a * d - b * c = 1) :
    phi3Raw a (a + b) c (c + d) = phi3Raw a b c d + 2 := by
  revert a b c d hdet
  decide

def phi3 (g : SL(2, ℤ)) : ZMod 3 :=
  phi3Raw (g 0 0 : ZMod 3) (g 0 1 : ZMod 3) (g 1 0 : ZMod 3) (g 1 1 : ZMod 3)

lemma phi3_one : phi3 1 = 0 := by
  unfold phi3 phi3Raw
  change -((1 : ZMod 3) + 1) * 0 - 1 * 0 * (1 - 0 ^ 2) = 0
  decide

lemma phi3_S : phi3 S = 0 := by
  unfold phi3 phi3Raw S
  change -((0 : ZMod 3) + 0) * 1 - 0 * (-1) * (1 - 1 ^ 2) = 0
  decide

lemma phi3_T : phi3 T = 2 := by
  unfold phi3 phi3Raw T
  change -((1 : ZMod 3) + 1) * 0 - 1 * 1 * (1 - 0 ^ 2) = 2
  decide

lemma sl2_det_mod3 (g : SL(2, ℤ)) :
    (g 0 0 : ZMod 3) * (g 1 1 : ZMod 3) - (g 0 1 : ZMod 3) * (g 1 0 : ZMod 3) = 1 := by
  have hdet := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two] at hdet
  have := congrArg (Int.cast (R := ZMod 3)) hdet
  simpa using this

lemma phi3_mul_S (g : SL(2, ℤ)) : phi3 (g * S) = phi3 g := by
  unfold phi3
  have h00 : ((g * S : SL(2, ℤ)) 0 0 : ZMod 3) = (g 0 1 : ZMod 3) := by
    change (((g.1 * S.1) 0 0 : ℤ) : ZMod 3) = (g.1 0 1 : ZMod 3)
    simp [Matrix.mul_apply, Fin.sum_univ_two, S]
  have h01 : ((g * S : SL(2, ℤ)) 0 1 : ZMod 3) = -(g 0 0 : ZMod 3) := by
    change (((g.1 * S.1) 0 1 : ℤ) : ZMod 3) = -(g.1 0 0 : ZMod 3)
    simp [Matrix.mul_apply, Fin.sum_univ_two, S]
  have h10 : ((g * S : SL(2, ℤ)) 1 0 : ZMod 3) = (g 1 1 : ZMod 3) := by
    change (((g.1 * S.1) 1 0 : ℤ) : ZMod 3) = (g.1 1 1 : ZMod 3)
    simp [Matrix.mul_apply, Fin.sum_univ_two, S]
  have h11 : ((g * S : SL(2, ℤ)) 1 1 : ZMod 3) = -(g 1 0 : ZMod 3) := by
    change (((g.1 * S.1) 1 1 : ℤ) : ZMod 3) = -(g.1 1 0 : ZMod 3)
    simp [Matrix.mul_apply, Fin.sum_univ_two, S]
  rw [h00, h01, h10, h11]
  exact phi3Raw_mul_S _ _ _ _ (sl2_det_mod3 g)

lemma phi3_mul_T (g : SL(2, ℤ)) : phi3 (g * T) = phi3 g + 2 := by
  unfold phi3
  have h00 : ((g * T : SL(2, ℤ)) 0 0 : ZMod 3) = (g 0 0 : ZMod 3) := by
    change (((g.1 * T.1) 0 0 : ℤ) : ZMod 3) = (g.1 0 0 : ZMod 3)
    simp [Matrix.mul_apply, Fin.sum_univ_two, T]
  have h01 : ((g * T : SL(2, ℤ)) 0 1 : ZMod 3) = (g 0 0 : ZMod 3) + (g 0 1 : ZMod 3) := by
    change (((g.1 * T.1) 0 1 : ℤ) : ZMod 3) = (g.1 0 0 : ZMod 3) + (g.1 0 1 : ZMod 3)
    simp [Matrix.mul_apply, Fin.sum_univ_two, T]
  have h10 : ((g * T : SL(2, ℤ)) 1 0 : ZMod 3) = (g 1 0 : ZMod 3) := by
    change (((g.1 * T.1) 1 0 : ℤ) : ZMod 3) = (g.1 1 0 : ZMod 3)
    simp [Matrix.mul_apply, Fin.sum_univ_two, T]
  have h11 : ((g * T : SL(2, ℤ)) 1 1 : ZMod 3) = (g 1 0 : ZMod 3) + (g 1 1 : ZMod 3) := by
    change (((g.1 * T.1) 1 1 : ℤ) : ZMod 3) = (g.1 1 0 : ZMod 3) + (g.1 1 1 : ZMod 3)
    simp [Matrix.mul_apply, Fin.sum_univ_two, T]
  rw [h00, h01, h10, h11]
  exact phi3Raw_mul_T _ _ _ _ (sl2_det_mod3 g)

lemma phi3_mul (g₁ g₂ : SL(2, ℤ)) : phi3 (g₁ * g₂) = phi3 g₁ + phi3 g₂ := by
  have hmem : g₂ ∈ Subgroup.closure ({S, T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  revert g₁
  refine Subgroup.closure_induction (p := fun g₂ _ => ∀ g₁ : SL(2, ℤ), phi3 (g₁ * g₂) = phi3 g₁ + phi3 g₂)
    ?_ ?_ ?_ ?_ hmem
  · intro x hx g₁
    rcases hx with rfl | rfl
    · rw [phi3_mul_S, phi3_S, add_zero]
    · rw [phi3_mul_T, phi3_T]
  · intro g₁; rw [mul_one, phi3_one, add_zero]
  · intro x y _ _ ihx ihy g₁
    rw [← mul_assoc, ihy (g₁ * x), ihx g₁, ihy x]; ring
  · intro x _ ihx g₁
    have h1 := ihx (g₁ * x⁻¹)
    rw [inv_mul_cancel_right] at h1
    have h2 := ihx (x⁻¹)
    rw [inv_mul_cancel, phi3_one] at h2
    have h3 : phi3 x⁻¹ = -phi3 x := eq_neg_of_add_eq_zero_left h2.symm
    rw [h3]
    linear_combination -h1

lemma phi3_eq_zero_of_diag_zero {g : SL(2, ℤ)} (h00 : (g 0 0 : ZMod 3) = 0)
    (h11 : (g 1 1 : ZMod 3) = 0) : phi3 g = 0 := by
  unfold phi3 phi3Raw
  rw [h00, h11]
  simp

/- ### Part 2: `F(w) = E₄(w) / η(w)^8` and its `SL(2, ℤ)` transformation -/

noncomputable def ζ₃ : ℂ := Complex.exp (2 * π * I / 3)

lemma ζ₃_pow_three : ζ₃ ^ 3 = 1 := by
  unfold ζ₃
  rw [← Complex.exp_nat_mul]
  have : (3 : ℕ) * (2 * π * I / 3) = 2 * π * I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

lemma ζ₃_ne_zero : ζ₃ ≠ 0 := Complex.exp_ne_zero _

lemma ζ₃_inv_eq_sq : ζ₃⁻¹ = ζ₃ ^ 2 := by
  refine mul_left_cancel₀ ζ₃_ne_zero ?_
  rw [mul_inv_cancel₀ ζ₃_ne_zero, ← pow_succ', ζ₃_pow_three]

lemma ζ₃_pow_zmod3_add (a b : ZMod 3) :
    ζ₃ ^ (a + b).val = ζ₃ ^ a.val * ζ₃ ^ b.val := by
  rw [← pow_add]
  have hmod : (a + b).val = (a.val + b.val) % 3 := ZMod.val_add a b
  rw [hmod]
  have hdiv : a.val + b.val = 3 * ((a.val + b.val) / 3) + (a.val + b.val) % 3 :=
    (Nat.div_add_mod _ 3).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, ζ₃_pow_three, one_pow, one_mul]

lemma ζ₃_pow_mod3 (n : ℕ) : ζ₃ ^ n = ζ₃ ^ (n % 3) := by
  have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, ζ₃_pow_three, one_pow, one_mul]

lemma ζ₃_zpow_mod3 (m : ℤ) : ζ₃ ^ m = ζ₃ ^ ((m : ZMod 3).val) := by
  have h3 : ((3 : ℕ) : ℤ) ∣ m - ((m : ZMod 3).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  rcases h3 with ⟨q, hq⟩
  have hm : m = 3 * q + ((m : ZMod 3).val : ℤ) := by push_cast at hq; linarith
  conv_lhs => rw [hm]
  rw [zpow_add₀ ζ₃_ne_zero, zpow_mul, zpow_ofNat, ζ₃_pow_three, one_zpow, one_mul, zpow_natCast]

noncomputable def F_fn (w : ℍ) : ℂ := E₄ w / eta w ^ 8

lemma F_fn_T (w : ℍ) : F_fn (T • w) = ζ₃ ^ (2 : ℕ) * F_fn w := by
  unfold F_fn
  have hE : E₄ (T • w) = E₄ w := by
    rw [modular_T_smul]
    have h1 := SlashInvariantFormClass.eq_cuspFunction E₄ ((1 : ℝ) +ᵥ w) one_mem_strictPeriods_SL one_ne_zero
    have h2 := SlashInvariantFormClass.eq_cuspFunction E₄ w one_mem_strictPeriods_SL one_ne_zero
    rw [← h1, ← h2]
    congr 1
    simp only [Periodic.qParam, UpperHalfPlane.coe_vadd, ofReal_one, div_one, mul_add, mul_one]
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have heta : eta (T • w : ℍ) ^ 8 = ζ₃ * eta w ^ 8 := by
    rw [modular_T_smul]
    unfold eta
    have hq : Periodic.qParam 24 ((1 : ℝ) +ᵥ w : ℍ) = Complex.exp (2 * π * I / 24) * Periodic.qParam 24 w := by
      simp only [Periodic.qParam, UpperHalfPlane.coe_vadd, ofReal_one]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hprod : ∏' n, (1 - eta_q n ((1 : ℝ) +ᵥ w : ℍ)) = ∏' n, (1 - eta_q n w) := by
      refine tprod_congr fun n => ?_
      congr 1
      rw [eta_q_eq_pow, eta_q_eq_pow]
      congr 1
      simp only [UpperHalfPlane.coe_vadd, ofReal_one, mul_add, mul_one]
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
    rw [hq, hprod, mul_assoc, mul_pow, ← Complex.exp_nat_mul]
    congr 1
    unfold ζ₃
    congr 1; push_cast; ring
  rw [hE, heta, ← ζ₃_inv_eq_sq]
  field_simp [ζ₃_ne_zero, eta_ne_zero w.2]

lemma F_fn_S (w : ℍ) : F_fn (S • w) = F_fn w := by
  unfold F_fn
  have hE : E₄ (S • w) = (w : ℂ) ^ 4 * E₄ w := by
    have h := congrFun (E₄.slash_action_eq' _ ⟨S, rfl⟩) w
    change ((⇑E₄ ∣[(4 : ℤ)] S) w) = E₄ w at h
    rw [SL_slash_apply, ModularGroup.denom_S, zpow_neg, zpow_ofNat] at h
    have hw : ((w : ℂ) ^ 4) ≠ 0 := pow_ne_zero 4 w.ne_zero
    calc
      E₄ (S • w) = (E₄ (S • w) * ((w : ℂ) ^ 4)⁻¹) * (w : ℂ) ^ 4 := by
        rw [mul_assoc, inv_mul_cancel₀ hw, mul_one]
      _ = E₄ w * (w : ℂ) ^ 4 := by rw [h]
      _ = (w : ℂ) ^ 4 * E₄ w := mul_comm _ _
  have heta : eta (S • w : ℍ) ^ 8 = (w : ℂ) ^ 4 * eta w ^ 8 := by
    have hS_coe : ((S • w : ℍ) : ℂ) = -1 / (w : ℂ) := by
      rw [modular_S_smul]; simp [neg_div, one_div]
    rw [hS_coe]
    have htr := eta_comp_eq_csqrt_I_inv w.2
    simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at htr
    rw [htr, mul_pow, mul_pow, inv_pow]
    have hsqrt8 : ∀ {z : ℂ}, z ≠ 0 → Complex.sqrt z ^ 8 = z ^ 4 := by
      intro z hz
      rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul]
      rw [show (8 : ℕ) * (Complex.log z / 2) = (4 : ℕ) * Complex.log z by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_log hz]
    have hI8 : Complex.sqrt I ^ 8 = 1 := by
      rw [hsqrt8 I_ne_zero, Complex.I_pow_four]
    have hw8 : Complex.sqrt (w : ℂ) ^ 8 = (w : ℂ) ^ 4 := hsqrt8 w.ne_zero
    rw [hI8, hw8, inv_one, one_mul]
  rw [hE, heta]
  have hw4 : (w : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 w.ne_zero
  field_simp [w.ne_zero, hw4, eta_ne_zero w.2]

lemma F_fn_SL2Z (g : SL(2, ℤ)) (w : ℍ) : F_fn (g • w) = ζ₃ ^ (phi3 g).val * F_fn w := by
  have hmem : g ∈ Subgroup.closure ({S, T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  revert w
  refine Subgroup.closure_induction (p := fun g _ => ∀ w : ℍ, F_fn (g • w) = ζ₃ ^ (phi3 g).val * F_fn w)
    ?_ ?_ ?_ ?_ hmem
  · intro x hx w
    rcases hx with rfl | rfl
    · rw [phi3_S, ZMod.val_zero, pow_zero, one_mul, F_fn_S]
    · rw [phi3_T]; exact F_fn_T w
  · intro w; rw [one_smul, phi3_one, ZMod.val_zero, pow_zero, one_mul]
  · intro x y _ _ ihx ihy w
    rw [mul_smul, ihx (y • w), ihy w, phi3_mul, ζ₃_pow_zmod3_add]; ring
  · intro x _ ihx w
    have h1 := ihx (x⁻¹ • w)
    rw [smul_inv_smul] at h1
    have hinv : phi3 x + phi3 x⁻¹ = 0 := by rw [← phi3_mul, mul_inv_cancel, phi3_one]
    have hprod : ζ₃ ^ (phi3 x⁻¹).val * ζ₃ ^ (phi3 x).val = 1 := by
      rw [← ζ₃_pow_zmod3_add, add_comm, hinv, ZMod.val_zero, pow_zero]
    calc
      F_fn (x⁻¹ • w)
        = (ζ₃ ^ (phi3 x⁻¹).val * ζ₃ ^ (phi3 x).val) * F_fn (x⁻¹ • w) := by rw [hprod, one_mul]
      _ = ζ₃ ^ (phi3 x⁻¹).val * (ζ₃ ^ (phi3 x).val * F_fn (x⁻¹ • w)) := by ring
      _ = ζ₃ ^ (phi3 x⁻¹).val * F_fn w := by rw [← h1]

lemma F_fn_add_int (m : ℤ) (w : ℍ) : F_fn ((m : ℝ) +ᵥ w) = ζ₃ ^ (-m) * F_fn w := by
  have hTm : (T ^ m) • w = (m : ℝ) +ᵥ w := modular_T_zpow_smul w m
  rw [← hTm, F_fn_SL2Z]
  have hphi_Tm : phi3 (T ^ m) = -(m : ZMod 3) := by
    have hpow : ∀ n : ℕ, phi3 (T ^ n) = (n : ZMod 3) * 2 := by
      intro n
      induction n with
      | zero => simp [phi3_one]
      | succ k ih => rw [pow_succ, phi3_mul, ih, phi3_T]; push_cast; ring
    have h2eq : (2 : ZMod 3) = -1 := by decide
    cases m with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, hpow, h2eq]; simp
    | negSucc n =>
      rw [zpow_negSucc]
      have hinv : phi3 ((T ^ (n + 1))⁻¹) = -phi3 (T ^ (n + 1)) := by
        have := phi3_mul (T ^ (n + 1)) (T ^ (n + 1))⁻¹
        rw [mul_inv_cancel, phi3_one] at this
        exact eq_neg_of_add_eq_zero_right this.symm
      rw [hinv, hpow, h2eq]
      push_cast; ring
  rw [hphi_Tm, ζ₃_zpow_mod3]
  congr 2; simp

lemma F_fn_differentiableAt {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    DifferentiableAt ℂ (F_fn ∘ UpperHalfPlane.ofComplex) z := by
  have hE : DifferentiableAt ℂ (E₄ ∘ UpperHalfPlane.ofComplex) z := by
    have h := (UpperHalfPlane.mdifferentiable_iff.mp E₄.holo') z hz
    exact h.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have heta : DifferentiableAt ℂ (fun x => eta x ^ 8) z :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 8
  have hdiv := hE.div heta (pow_ne_zero 8 (eta_ne_zero hz))
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  simp [F_fn, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

/- ### Part 3: Hecke sum `G_ℓ(w) = F(ℓ*w) + ∑_{k=0}^{ℓ-1} F((w + 3k)/ℓ)` and its `S, T` invariance -/

noncomputable def mulNatH (ℓ : ℕ) (hℓ : 0 < ℓ) (w : ℍ) : ℍ :=
  ⟨(ℓ : ℂ) * (w : ℂ), by
    have := w.im_pos
    simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]; positivity⟩

noncomputable def divAddH (ℓ : ℕ) (hℓ : 0 < ℓ) (k : ℕ) (w : ℍ) : ℍ :=
  ⟨((w : ℂ) + (3 * k : ℂ)) / (ℓ : ℂ), by
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    have : (((w : ℂ) + (3 * k : ℂ)) / (ℓ : ℂ)).im = w.im / (ℓ : ℝ) := by
      rw [show (ℓ : ℂ) = ((ℓ : ℝ) : ℂ) by simp, div_ofReal_im]
      simp
    rw [this]; positivity⟩

noncomputable def G_ell (ℓ : ℕ) (hℓ : 0 < ℓ) (w : ℍ) : ℂ :=
  F_fn (mulNatH ℓ hℓ w) + ∑ k ∈ Finset.range ℓ, F_fn (divAddH ℓ hℓ k w)

lemma G_ell_T {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) (w : ℍ) :
    G_ell ℓ hℓ.pos (T • w) = ζ₃ ^ (-(ℓ : ℤ)) * G_ell ℓ hℓ.pos w := by
  unfold G_ell
  rw [mul_add]
  congr 1
  · have h1 : mulNatH ℓ hℓ.pos (T • w) = ((ℓ : ℤ) : ℝ) +ᵥ mulNatH ℓ hℓ.pos w := by
      ext
      change (ℓ : ℂ) * ((T • w : ℍ) : ℂ) = (((ℓ : ℤ) : ℝ) +ᵥ mulNatH ℓ hℓ.pos w : ℍ)
      rw [modular_T_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd]
      simp [mulNatH, mul_add]
    rw [h1, F_fn_add_int]
  · -- Bijection on k ∈ range ℓ: 3*k + 1 = 3*k' + m*ℓ
    have hcop : Nat.Coprime 3 ℓ := by
      rw [Nat.coprime_comm]
      exact hℓ.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd (by norm_num) hd; omega
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have h3unit : (3 : ZMod ℓ) ≠ 0 := by
      intro h0
      have : ℓ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 ℓ).mp h0
      have := Nat.le_of_dvd (by norm_num) this; omega
    let step : ℕ → ℕ := fun k => (((3 : ZMod ℓ)⁻¹ * ((3 * k + 1 : ℕ) : ZMod ℓ)).val)
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => step k) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_range.mpr (ZMod.val_lt _)
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_range] at hk₁ hk₂
      have hz : ((3 : ZMod ℓ)⁻¹ * ((3 * k₁ + 1 : ℕ) : ZMod ℓ)) =
          ((3 : ZMod ℓ)⁻¹ * ((3 * k₂ + 1 : ℕ) : ZMod ℓ)) := by
        exact (ZMod.val_injective ℓ) heq
      have hz2 : ((3 * k₁ + 1 : ℕ) : ZMod ℓ) = ((3 * k₂ + 1 : ℕ) : ZMod ℓ) :=
        mul_left_cancel₀ (inv_ne_zero h3unit) hz
      push_cast at hz2
      have hz3 : (3 : ZMod ℓ) * (k₁ : ZMod ℓ) = (3 : ZMod ℓ) * (k₂ : ZMod ℓ) := by linear_combination hz2
      have hz4 : (k₁ : ZMod ℓ) = (k₂ : ZMod ℓ) := mul_left_cancel₀ h3unit hz3
      have hmod := (ZMod.natCast_eq_natCast_iff' k₁ k₂ ℓ).mp hz4
      rwa [Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at hmod
    · intro k' hk'
      rw [Finset.mem_range] at hk'
      set k : ℕ := (((3 : ZMod ℓ)⁻¹ * ((3 * k' : ℕ) - 1 : ZMod ℓ)).val)
      refine ⟨k, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      dsimp only [step]
      have h1 : ((3 * k + 1 : ℕ) : ZMod ℓ) = (3 * k' : ZMod ℓ) := by
        push_cast
        rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ h3unit, one_mul]
        push_cast; ring
      rw [h1]
      have h2 : (3 : ZMod ℓ)⁻¹ * (3 * (k' : ZMod ℓ)) = (k' : ZMod ℓ) := by
        rw [← mul_assoc, inv_mul_cancel₀ h3unit, one_mul]
      rw [h2, ZMod.val_natCast_of_lt hk']
    · intro k hk
      set k' := step k
      have hcong : ((3 * k' : ℕ) : ZMod ℓ) = ((3 * k + 1 : ℕ) : ZMod ℓ) := by
        dsimp only [k', step]
        push_cast
        rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ h3unit, one_mul]
      have hdvd : (ℓ : ℤ) ∣ (3 * (k : ℤ) + 1) - 3 * (k' : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have : (3 : ZMod ℓ) * (k' : ZMod ℓ) = (3 : ZMod ℓ) * (k : ZMod ℓ) + 1 := by
          simpa using hcong
        linear_combination -this
      rcases hdvd with ⟨m, hm⟩
      have hshift : divAddH ℓ hℓ.pos k (T • w) = (m : ℝ) +ᵥ divAddH ℓ hℓ.pos k' w := by
        ext
        change (((T • w : ℍ) : ℂ) + 3 * (k : ℂ)) / (ℓ : ℂ) = (((m : ℝ) +ᵥ divAddH ℓ hℓ.pos k' w : ℍ) : ℂ)
        rw [modular_T_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd]
        simp only [divAddH, ofReal_one, ofReal_intCast, UpperHalfPlane.coe_mk]
        have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
        have hmC : 3 * (k : ℂ) + 1 - 3 * (k' : ℂ) = (ℓ : ℂ) * (m : ℂ) := by exact_mod_cast hm
        field_simp [hℓC]
        linear_combination hmC
      rw [hshift, F_fn_add_int]
      -- Show m ≡ ℓ (mod 3), hence ζ₃ ^ (-m) = ζ₃ ^ (-ℓ)
      have hm_mod3 : (m : ZMod 3) = (ℓ : ZMod 3) := by
        have h1 : ((ℓ : ℤ) * m : ZMod 3) = 1 := by
          have := congrArg (Int.cast (R := ZMod 3)) hm
          have h30 : (3 : ZMod 3) = 0 := by decide
          simpa [h30] using this.symm
        have hℓ_ne0 : (ℓ : ZMod 3) ≠ 0 := by
          intro h0
          have : 3 ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ 3).mp h0
          rcases (Nat.dvd_prime hℓ).mp this with h | h <;> omega
        have hℓ_sq : (ℓ : ZMod 3) * (ℓ : ZMod 3) = 1 := by
          generalize h : (ℓ : ZMod 3) = x
          rw [h] at hℓ_ne0
          fin_cases x
          · exact (hℓ_ne0 rfl).elim
          · decide
          · decide
        calc
          (m : ZMod 3) = ((ℓ : ZMod 3) * (ℓ : ZMod 3)) * (m : ZMod 3) := by rw [hℓ_sq, one_mul]
          _ = (ℓ : ZMod 3) * ((ℓ : ZMod 3) * (m : ZMod 3)) := by ring
          _ = (ℓ : ZMod 3) * 1 := by rw [show (ℓ : ZMod 3) * (m : ZMod 3) = ((ℓ : ℤ) * m : ZMod 3) by push_cast; rfl, h1]
          _ = (ℓ : ZMod 3) := mul_one _
      rw [ζ₃_zpow_mod3 (-m), ζ₃_zpow_mod3 (-(ℓ : ℤ))]
      congr 2
      push_cast; rw [hm_mod3]

lemma G_ell_S {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) (w : ℍ) :
    G_ell ℓ hℓ.pos (S • w) = G_ell ℓ hℓ.pos w := by
  unfold G_ell
  have h0_mem : 0 ∈ Finset.range ℓ := Finset.mem_range.mpr hℓ.pos
  have hsplit : ∀ u : ℍ,
      F_fn (mulNatH ℓ hℓ.pos u) + ∑ k ∈ Finset.range ℓ, F_fn (divAddH ℓ hℓ.pos k u) =
      (F_fn (mulNatH ℓ hℓ.pos u) + F_fn (divAddH ℓ hℓ.pos 0 u)) +
      ∑ k ∈ (Finset.range ℓ).erase 0, F_fn (divAddH ℓ hℓ.pos k u) := by
    intro u
    rw [← Finset.add_sum_erase _ _ h0_mem]; ring
  rw [hsplit (S • w), hsplit w]
  -- First pair: mulNatH ℓ (S • w) = S • (divAddH ℓ 0 w), and divAddH ℓ 0 (S • w) = S • (mulNatH ℓ w)
  have hswap1 : mulNatH ℓ hℓ.pos (S • w) = S • divAddH ℓ hℓ.pos 0 w := by
    ext
    simp only [mulNatH, divAddH, modular_S_smul, Nat.cast_zero, mul_zero, add_zero,
      UpperHalfPlane.coe_mk]
    have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    field_simp [hℓC, w.ne_zero]
  have hswap2 : divAddH ℓ hℓ.pos 0 (S • w) = S • mulNatH ℓ hℓ.pos w := by
    ext
    simp only [mulNatH, divAddH, modular_S_smul, Nat.cast_zero, mul_zero, add_zero,
      UpperHalfPlane.coe_mk]
    have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    field_simp [hℓC, w.ne_zero]
  have hpair0 : F_fn (mulNatH ℓ hℓ.pos (S • w)) + F_fn (divAddH ℓ hℓ.pos 0 (S • w)) =
      F_fn (mulNatH ℓ hℓ.pos w) + F_fn (divAddH ℓ hℓ.pos 0 w) := by
    rw [hswap1, hswap2, F_fn_S, F_fn_S, add_comm]
  rw [hpair0]
  congr 1
  -- Bijection on {1, ..., ℓ - 1}: (3*k)*(3*k') ≡ -1 (mod ℓ)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have h3unit : (3 : ZMod ℓ) ≠ 0 := by
    intro h0
    have : ℓ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 ℓ).mp h0
    have := Nat.le_of_dvd (by norm_num) this; omega
  let partner : ℕ → ℕ := fun k => (-(9 * (k : ZMod ℓ))⁻¹).val
  have hpartner_mem : ∀ k ∈ (Finset.range ℓ).erase 0, partner k ∈ (Finset.range ℓ).erase 0 := by
    intro k hk
    rw [Finset.mem_erase, Finset.mem_range] at hk ⊢
    refine ⟨?_, ZMod.val_lt _⟩
    intro hval0
    have hz : -(9 * (k : ZMod ℓ))⁻¹ = 0 := by
      have := (ZMod.val_eq_zero _).mp hval0; exact this
    have hk_ne : (k : ZMod ℓ) ≠ 0 := by
      intro h0
      have : ℓ ∣ k := (ZMod.natCast_eq_zero_iff k ℓ).mp h0
      have := Nat.le_of_dvd (by omega) this; omega
    have h9_ne : (9 : ZMod ℓ) ≠ 0 := by
      rw [show (9 : ZMod ℓ) = 3 * 3 by norm_num]
      exact mul_ne_zero h3unit h3unit
    have hne0 : -(9 * (k : ZMod ℓ))⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero h9_ne hk_ne))
    exact hne0 hz
  have hpartner_invol : ∀ k ∈ (Finset.range ℓ).erase 0, partner (partner k) = k := by
    intro k hk
    rw [Finset.mem_erase, Finset.mem_range] at hk
    have hk_ne : (k : ZMod ℓ) ≠ 0 := by
      intro h0; have : ℓ ∣ k := (ZMod.natCast_eq_zero_iff k ℓ).mp h0
      have := Nat.le_of_dvd (by omega) this; omega
    have h9_ne : (9 : ZMod ℓ) ≠ 0 := by
      rw [show (9 : ZMod ℓ) = 3 * 3 by norm_num]; exact mul_ne_zero h3unit h3unit
    dsimp only [partner]
    rw [ZMod.natCast_zmod_val]
    have heq : -(9 * -(9 * (k : ZMod ℓ))⁻¹)⁻¹ = (k : ZMod ℓ) := by
      field_simp [h9_ne, hk_ne]
    rw [heq, ZMod.val_natCast_of_lt hk.2]
  refine Finset.sum_bij (fun k _ => partner k) hpartner_mem
    (fun k₁ hk₁ k₂ hk₂ heq => by rw [← hpartner_invol k₁ hk₁, ← hpartner_invol k₂ hk₂, heq])
    (fun k' hk' => ⟨partner k', hpartner_mem k' hk', hpartner_invol k' hk'⟩) ?_
  intro k hk
  set k' := partner k
  rw [Finset.mem_erase, Finset.mem_range] at hk
  have hk_ne : (k : ZMod ℓ) ≠ 0 := by
    intro h0; have : ℓ ∣ k := (ZMod.natCast_eq_zero_iff k ℓ).mp h0
    have := Nat.le_of_dvd (by omega) this; omega
  have h9_ne : (9 : ZMod ℓ) ≠ 0 := by
    rw [show (9 : ZMod ℓ) = 3 * 3 by norm_num]; exact mul_ne_zero h3unit h3unit
  have hcong : ((9 * k * k' + 1 : ℕ) : ZMod ℓ) = 0 := by
    dsimp only [k', partner]
    push_cast
    rw [ZMod.natCast_zmod_val]
    field_simp [h9_ne, hk_ne]
    ring
  have hdvd : ℓ ∣ 9 * k * k' + 1 := (ZMod.natCast_eq_zero_iff _ ℓ).mp hcong
  rcases hdvd with ⟨c, hc⟩
  let γ : SL(2, ℤ) := ⟨!![(3 * k : ℤ), -(c : ℤ); (ℓ : ℤ), -(3 * k' : ℤ)], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcZ : 9 * (k : ℤ) * (k' : ℤ) + 1 = (ℓ : ℤ) * (c : ℤ) := by exact_mod_cast hc
    linarith⟩
  have hγ_act : divAddH ℓ hℓ.pos k (S • w) = γ • divAddH ℓ hℓ.pos k' w := by
    ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [divAddH, modular_S_smul, γ, UpperHalfPlane.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast,
      Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast,
      ofReal_mul, ofReal_neg, ofReal_ofNat, ofReal_natCast]
    have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    have hcC : 9 * (k : ℂ) * (k' : ℂ) + 1 = (ℓ : ℂ) * (c : ℂ) := by exact_mod_cast hc
    have hden_ne : (ℓ : ℂ) * (((w : ℂ) + 3 * (k' : ℂ)) / (ℓ : ℂ)) + -(3 * (k' : ℂ)) ≠ 0 := by
      have : (ℓ : ℂ) * (((w : ℂ) + 3 * (k' : ℂ)) / (ℓ : ℂ)) + -(3 * (k' : ℂ)) = (w : ℂ) := by
        field_simp [hℓC]; ring
      rw [this]; exact w.ne_zero
    field_simp [hℓC, w.ne_zero, hden_ne]
    linear_combination -(w : ℂ) * hcC
  have hφ0 : phi3 γ = 0 := by
    apply phi3_eq_zero_of_diag_zero
    · change ((3 * (k : ℤ) : ℤ) : ZMod 3) = 0
      push_cast
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30, zero_mul]
    · change ((-(3 * (k' : ℤ)) : ℤ) : ZMod 3) = 0
      push_cast
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30, zero_mul, neg_zero]
  rw [hγ_act, F_fn_SL2Z, hφ0, ZMod.val_zero, pow_zero, one_mul]

/- ### Part 4: Holomorphic q-expansion of `tildeH_fn`, Integer Faber polynomials `P_H`, and `D ≡ 0` -/

noncomputable def E4_ser : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 m : ℤ)

lemma E4_qExpansion_eq (m : ℕ) :
    (qExpansion 1 (E₄ : ℍ → ℂ)).coeff m = (E4_ser.coeff m : ℂ) := by
  have h4 := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ m
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  rw [E4_ser, PowerSeries.coeff_mk]
  change (qExpansion 1 (E (by norm_num : 3 ≤ 4))).coeff m = _
  rw [h4, hb4]
  split_ifs
  · simp
  · push_cast; norm_num

/-- Helper: Taylor power series of a holomorphic function on the unit ball. -/
noncomputable def taylorPS (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m => ((m.factorial : ℂ))⁻¹ * iteratedDeriv m f 0

lemma taylorPS_coeff (f : ℂ → ℂ) (m : ℕ) :
    (taylorPS f).coeff m = ((m.factorial : ℂ))⁻¹ * iteratedDeriv m f 0 :=
  PowerSeries.coeff_mk m _

lemma taylorPS_hasSum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ => (taylorPS f).coeff m * q ^ m) (f q) := by
  have h := hasSum_taylorSeries_on_ball hf (show q ∈ Metric.ball 0 1 by simpa using hq)
  refine h.congr_fun fun m => ?_
  rw [taylorPS_coeff, sub_zero, smul_eq_mul, smul_eq_mul]
  ring

lemma taylorPS_mul {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    taylorPS (fun q => f q * g q) = taylorPS f * taylorPS g := by
  have hfC : ContDiffAt ℂ ⊤ f 0 :=
    (hf.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).contDiffAt
  have hgC : ContDiffAt ℂ ⊤ g 0 :=
    (hg.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).contDiffAt
  ext n
  rw [taylorPS_coeff, PowerSeries.coeff_mul]
  have hleib := iteratedDeriv_mul (n := n) (hfC.of_le le_top) (hgC.of_le le_top)
  change ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (f * g) 0 = _
  rw [hleib, Finset.mul_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (taylorPS f).coeff i * (taylorPS g).coeff j) n]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [taylorPS_coeff, taylorPS_coeff]
  have hch : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hnf, hkf, hnkf]
  linear_combination iteratedDeriv k f 0 * iteratedDeriv (n - k) g 0 * hch

lemma taylorPS_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    taylorPS (fun q => f q ^ k) = (taylorPS f) ^ k := by
  induction k with
  | zero =>
    ext m
    simp only [pow_zero, taylorPS_coeff, PowerSeries.coeff_one]
    cases m with
    | zero => simp
    | succ m' => simp [iteratedDeriv_const]
  | succ k ih =>
    simp_rw [pow_succ]
    rw [taylorPS_mul (hf.fun_pow k) hf, ih]

lemma hasFPowerSeriesOnBall_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun m : ℕ => c m * q ^ m) (f q)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    rcases eq_or_ne r 0 with rfl | hr'
    · simp
    · lift r to NNReal using hr.ne_top
      let : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
      apply FormalMultilinearSeries.le_radius_of_summable
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, mul_comm] using
        (hc (r : ℂ) (by simpa using hr)).summable.norm
  · simp
  · intro y hy
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hc y hy

lemma taylorPS_eq_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun m : ℕ => c m * q ^ m) (f q)) (m : ℕ) :
    (taylorPS f).coeff m = c m := by
  have h1 := hasFPowerSeriesOnBall_of_hasSum hc
  have h2 := hasFPowerSeriesOnBall_of_hasSum (fun q hq => taylorPS_hasSum hf hq)
  have heq := h2.hasFPowerSeriesAt.eq_formalMultilinearSeries h1.hasFPowerSeriesAt
  simpa using congrArg (FormalMultilinearSeries.coeff · m) heq

lemma taylorPS_comp_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {k : ℕ} (hk : k ≠ 0) :
    taylorPS (fun q => f (q ^ k)) = (taylorPS f).expand k hk := by
  have hdiff : DifferentiableOn ℂ (fun q => f (q ^ k)) (Metric.ball 0 1) := by
    refine hf.comp (differentiable_pow k).differentiableOn fun q hq => ?_
    simp only [Metric.mem_ball, dist_zero_right, norm_pow] at hq ⊢
    exact pow_lt_one₀ (norm_nonneg q) hq hk
  ext m
  rw [taylorPS_eq_of_hasSum hdiff (c := fun n => ((taylorPS f).expand k hk).coeff n)]
  intro q hq
  have hqk : ‖q ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk
  have hs := taylorPS_hasSum hf hqk
  have hcomp := (hasSum_iff_hasSum_of_ne_zero_bij
    (f := fun n : ℕ => ((taylorPS f).expand k hk).coeff n * q ^ n)
    (g := fun n : ℕ => (taylorPS f).coeff n * (q ^ k) ^ n)
    (i := fun x => k * x.1)
    (fun a b h => Subtype.ext (mul_left_cancel₀ hk h)) ?_ ?_).mpr hs
  · exact hcomp
  · intro n hn
    have hdvd : k ∣ n := by
      by_contra hnot
      apply hn
      dsimp only
      rw [PowerSeries.coeff_expand, if_neg hnot, zero_mul]
    rcases hdvd with ⟨q', rfl⟩
    have hq'_supp : q' ∈ Function.support (fun n : ℕ => (taylorPS f).coeff n * (q ^ k) ^ n) := by
      intro h0
      apply hn
      dsimp only at h0 ⊢
      rw [PowerSeries.coeff_expand_mul, pow_mul]
      exact h0
    exact ⟨⟨q', hq'_supp⟩, rfl⟩
  · intro x
    rw [PowerSeries.coeff_expand_mul, pow_mul]

lemma tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {p : Filter ι} [p.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hdiff : ∀ᶠ i in p, DifferentiableOn ℂ (F i) U)
    (htend : TendstoLocallyUniformlyOn F f p U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv k (F i)) (iteratedDeriv k f) p U := by
  have hdiff_iter : ∀ n (g : ℂ → ℂ), DifferentiableOn ℂ g U → DifferentiableOn ℂ (iteratedDeriv n g) U := by
    intro n
    induction n with
    | zero => intro g hg; simpa using hg
    | succ n ih => intro g hg; simpa only [iteratedDeriv_succ] using (ih g hg).deriv hU
  induction k with
  | zero => simpa using htend
  | succ k ih =>
    have hdiff_k : ∀ᶠ i in p, DifferentiableOn ℂ (iteratedDeriv k (F i)) U := by
      filter_upwards [hdiff] with i hi
      exact hdiff_iter k (F i) hi
    have hder := ih.deriv hdiff_k hU
    simpa only [Function.comp_def, iteratedDeriv_succ] using hder

section ModularHeckeFaber

noncomputable def etaProdFn (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))

lemma etaProdFn_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : etaProdFn q ≠ 0 := by
  unfold etaProdFn
  have h := tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -q ^ (n + 1)) ?_ ?_
  · simpa only [sub_eq_add_neg] using h
  · intro n
    have hlt : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
    intro h0
    have heq : q ^ (n + 1) = 1 := by linear_combination -h0
    rw [heq, norm_one] at hlt
    exact lt_irrefl _ hlt
  · simpa [norm_neg, norm_pow] using
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)

lemma taylorPS_etaProdFn
    (qFac : ℕ → Polynomial ℤ) (eulerProd : PowerSeries ℤ)
    (hqFac_def : ∀ n, qFac n = ∏ j ∈ Finset.range n, (1 - Polynomial.X ^ (j + 1)))
    (heuler_qFac : ∀ {m n : ℕ}, m ≤ n → eulerProd.coeff m = (qFac n).coeff m) :
    taylorPS etaProdFn = PowerSeries.map (Int.castRingHom ℂ) eulerProd := by
  have hlu_range : TendstoLocallyUniformlyOn
      (fun N : ℕ => fun q : ℂ => ∏ n ∈ Finset.range N, (1 - q ^ (n + 1))) etaProdFn atTop (Metric.ball 0 1) :=
    multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  ext m
  rw [taylorPS_coeff, PowerSeries.coeff_map, Int.coe_castRingHom]
  have hder := tendstoLocallyUniformlyOn_iteratedDeriv Metric.isOpen_ball
    (Filter.Eventually.of_forall fun N =>
      (Differentiable.fun_finsetProd fun _ _ => by fun_prop).differentiableOn)
    hlu_range m
  have hpt : Tendsto (fun N : ℕ => iteratedDeriv m (fun q : ℂ => ∏ n ∈ Finset.range N, (1 - q ^ (n + 1))) 0)
      atTop (𝓝 (iteratedDeriv m etaProdFn 0)) :=
    hder.tendsto_at (Metric.mem_ball_self one_pos)
  have hev : ∀ N ≥ m,
      iteratedDeriv m (fun q : ℂ => ∏ n ∈ Finset.range N, (1 - q ^ (n + 1))) 0 =
      (m.factorial : ℂ) * (eulerProd.coeff m : ℂ) := by
    intro N hN
    have hpoly : (fun q : ℂ => ∏ n ∈ Finset.range N, (1 - q ^ (n + 1))) =
        fun q : ℂ => ((qFac N).map (Int.castRingHom ℂ)).eval q := by
      ext q
      rw [hqFac_def N, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun j _ => by simp
    rw [hpoly]
    have hev_deriv : iteratedDeriv m (fun q : ℂ => ((qFac N).map (Int.castRingHom ℂ)).eval q) 0 =
        (m.factorial : ℂ) * (((qFac N).map (Int.castRingHom ℂ)).coeff m) := by
      -- Standard Taylor formula for polynomials at 0
      set P : Polynomial ℂ := (qFac N).map (Int.castRingHom ℂ)
      have hP_hasSum : ∀ q : ℂ, ‖q‖ < 1 →
          HasSum (fun k : ℕ => P.coeff k * q ^ k) (P.eval q) := by
        intro q _
        have hfin : ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * q ^ k = P.eval q := by
          rw [Polynomial.eval_eq_sum_range]
        rw [← hfin]
        refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      have hcoef := taylorPS_eq_of_hasSum (f := fun q => P.eval q) (c := fun k => P.coeff k)
        P.differentiable.differentiableOn hP_hasSum m
      rw [taylorPS_coeff] at hcoef
      have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      calc
        iteratedDeriv m (fun q : ℂ => P.eval q) 0
          = (m.factorial : ℂ) * ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun q : ℂ => P.eval q) 0) := by
              field_simp [hmf]
        _ = (m.factorial : ℂ) * P.coeff m := by rw [hcoef]
    rw [hev_deriv, Polynomial.coeff_map, Int.coe_castRingHom, ← heuler_qFac hN]
  have hconst : Tendsto (fun N : ℕ => iteratedDeriv m (fun q : ℂ => ∏ n ∈ Finset.range N, (1 - q ^ (n + 1))) 0)
      atTop (𝓝 ((m.factorial : ℂ) * (eulerProd.coeff m : ℂ))) :=
    tendsto_atTop_of_eventually_const hev
  have heq := tendsto_nhds_unique hpt hconst
  rw [heq]
  have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hmf]

noncomputable def tildeH_fn (q : ℂ) : ℂ :=
  cuspFunction 1 (E₄ : ℍ → ℂ) (q ^ 3) / (etaProdFn (q ^ 3)) ^ 8

noncomputable def tildeH_ser (partSeries : PowerSeries ℤ) : PowerSeries ℤ :=
  (E4_ser * partSeries ^ 8).expand 3 (by omega)

lemma tildeH_fn_differentiableOn :
    DifferentiableOn ℂ tildeH_fn (Metric.ball 0 1) := by
  unfold tildeH_fn
  have hq3 : Set.MapsTo (fun q : ℂ => q ^ 3) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro q hq
    simp only [Metric.mem_ball, dist_zero_right, norm_pow] at hq ⊢
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hE4_diff : DifferentiableOn ℂ (cuspFunction 1 (E₄ : ℍ → ℂ)) (Metric.ball 0 1) := by
    intro q hq
    exact (ModularFormClass.differentiableAt_cuspFunction E₄ one_pos one_mem_strictPeriods_SL
      (mem_ball_zero_iff.mp hq)).differentiableWithinAt
  have hnum : DifferentiableOn ℂ (fun q : ℂ => cuspFunction 1 (E₄ : ℍ → ℂ) (q ^ 3)) (Metric.ball 0 1) :=
    hE4_diff.comp (differentiable_pow 3).differentiableOn hq3
  have hden : DifferentiableOn ℂ (fun q : ℂ => (etaProdFn (q ^ 3)) ^ 8) (Metric.ball 0 1) :=
    (differentiableOn_tprod_one_sub_pow.comp (differentiable_pow 3).differentiableOn hq3).pow 8
  exact hnum.div hden fun q hq => pow_ne_zero 8 (etaProdFn_ne_zero (by simpa using hq3 hq))

lemma taylorPS_tildeH_fn
    (qFac : ℕ → Polynomial ℤ) (eulerProd partSeries : PowerSeries ℤ)
    (hqFac_def : ∀ n, qFac n = ∏ j ∈ Finset.range n, (1 - Polynomial.X ^ (j + 1)))
    (heuler_qFac : ∀ {m n : ℕ}, m ≤ n → eulerProd.coeff m = (qFac n).coeff m)
    (heuler_mul_part : eulerProd * partSeries = 1) :
    taylorPS tildeH_fn = PowerSeries.map (Int.castRingHom ℂ) (tildeH_ser partSeries) := by
  have hq3 : Set.MapsTo (fun q : ℂ => q ^ 3) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro q hq
    simp only [Metric.mem_ball, dist_zero_right, norm_pow] at hq ⊢
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hE4_diff : DifferentiableOn ℂ (cuspFunction 1 (E₄ : ℍ → ℂ)) (Metric.ball 0 1) := by
    intro q hq
    exact (ModularFormClass.differentiableAt_cuspFunction E₄ one_pos one_mem_strictPeriods_SL
      (mem_ball_zero_iff.mp hq)).differentiableWithinAt
  have hden_diff : DifferentiableOn ℂ (fun q : ℂ => (etaProdFn (q ^ 3)) ^ 8) (Metric.ball 0 1) :=
    (differentiableOn_tprod_one_sub_pow.comp (differentiable_pow 3).differentiableOn hq3).pow 8
  have hprod_eq : Set.EqOn (fun q => tildeH_fn q * (etaProdFn (q ^ 3)) ^ 8)
      (fun q => cuspFunction 1 (E₄ : ℍ → ℂ) (q ^ 3)) (Metric.ball 0 1) := by
    intro q hq
    unfold tildeH_fn
    exact div_mul_cancel₀ _ (pow_ne_zero 8 (etaProdFn_ne_zero (by simpa using hq3 hq)))
  have htaylor_eq : taylorPS (fun q => tildeH_fn q * (etaProdFn (q ^ 3)) ^ 8) =
      taylorPS (fun q => cuspFunction 1 (E₄ : ℍ → ℂ) (q ^ 3)) := by
    ext m
    rw [taylorPS_coeff, taylorPS_coeff]
    congr 1
    exact Filter.EventuallyEq.iteratedDeriv_eq m
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)) hprod_eq)
  rw [taylorPS_mul tildeH_fn_differentiableOn hden_diff] at htaylor_eq
  -- Identify taylorPS of denominator and numerator
  have htaylor_E4 : taylorPS (cuspFunction 1 (E₄ : ℍ → ℂ)) =
      PowerSeries.map (Int.castRingHom ℂ) E4_ser := by
    ext m
    simp only [taylorPS_coeff, PowerSeries.coeff_map, Int.coe_castRingHom, ← E4_qExpansion_eq,
      UpperHalfPlane.qExpansion_coeff]
  have htaylor_num : taylorPS (fun q => cuspFunction 1 (E₄ : ℍ → ℂ) (q ^ 3)) =
      (PowerSeries.map (Int.castRingHom ℂ) E4_ser).expand 3 (by omega) := by
    rw [taylorPS_comp_pow hE4_diff (by omega), htaylor_E4]
  have htaylor_den : taylorPS (fun q => (etaProdFn (q ^ 3)) ^ 8) =
      ((PowerSeries.map (Int.castRingHom ℂ) eulerProd).expand 3 (by omega)) ^ 8 := by
    have heta : DifferentiableOn ℂ etaProdFn (Metric.ball 0 1) := differentiableOn_tprod_one_sub_pow
    have heta3 : DifferentiableOn ℂ (fun q : ℂ => etaProdFn (q ^ 3)) (Metric.ball 0 1) :=
      heta.comp (differentiable_pow 3).differentiableOn hq3
    rw [taylorPS_pow heta3 8,
      taylorPS_comp_pow heta (by omega),
      taylorPS_etaProdFn qFac eulerProd hqFac_def heuler_qFac]
  rw [htaylor_num, htaylor_den] at htaylor_eq
  -- Multiply by ((map partSeries).expand 3)^8
  have hinv : ((PowerSeries.map (Int.castRingHom ℂ) eulerProd).expand 3 (by omega)) ^ 8 *
      ((PowerSeries.map (Int.castRingHom ℂ) partSeries).expand 3 (by omega)) ^ 8 = 1 := by
    rw [← mul_pow, ← map_mul, ← map_mul, heuler_mul_part, map_one, map_one, one_pow]
  calc
    taylorPS tildeH_fn
      = taylorPS tildeH_fn * (((PowerSeries.map (Int.castRingHom ℂ) eulerProd).expand 3 (by omega)) ^ 8 *
          ((PowerSeries.map (Int.castRingHom ℂ) partSeries).expand 3 (by omega)) ^ 8) := by
          rw [hinv, mul_one]
    _ = (taylorPS tildeH_fn * ((PowerSeries.map (Int.castRingHom ℂ) eulerProd).expand 3 (by omega)) ^ 8) *
          ((PowerSeries.map (Int.castRingHom ℂ) partSeries).expand 3 (by omega)) ^ 8 := by ring
    _ = (PowerSeries.map (Int.castRingHom ℂ) E4_ser).expand 3 (by omega) *
          ((PowerSeries.map (Int.castRingHom ℂ) partSeries).expand 3 (by omega)) ^ 8 := by rw [htaylor_eq]
    _ = PowerSeries.map (Int.castRingHom ℂ) (tildeH_ser partSeries) := by
          unfold tildeH_ser
          rw [PowerSeries.map_expand, map_mul, map_pow, map_mul, map_pow]

lemma F_fn_three_mul (z : ℍ) :
    F_fn (mulNatH 3 (by omega) z) = (Periodic.qParam 1 z)⁻¹ * tildeH_fn (Periodic.qParam 1 z) := by
  unfold F_fn tildeH_fn
  set q : ℂ := Periodic.qParam 1 z
  have hq3 : q ^ 3 = Periodic.qParam 1 (mulNatH 3 (by omega) z) := by
    simp only [q, Periodic.qParam, mulNatH, ofReal_one, div_one, UpperHalfPlane.coe_mk,
      ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hE : E₄ (mulNatH 3 (by omega) z) = cuspFunction 1 (E₄ : ℍ → ℂ) (q ^ 3) := by
    rw [hq3]
    exact (SlashInvariantFormClass.eq_cuspFunction E₄ (mulNatH 3 (by omega) z) one_mem_strictPeriods_SL one_ne_zero).symm
  have heta : eta (mulNatH 3 (by omega) z : ℍ) ^ 8 = q * (etaProdFn (q ^ 3)) ^ 8 := by
    unfold eta etaProdFn
    rw [mul_pow]
    congr 1
    · simp only [q, Periodic.qParam, mulNatH, ofReal_one, div_one, UpperHalfPlane.coe_mk,
        ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    · congr 1
      refine tprod_congr fun n => ?_
      rw [eta_q, ← hq3]
  rw [hE, heta]
  have hq_ne : q ≠ 0 := Periodic.qParam_ne_zero z
  have hden_ne : (etaProdFn (q ^ 3)) ^ 8 ≠ 0 :=
    pow_ne_zero 8 (etaProdFn_ne_zero (by rw [hq3]; exact Periodic.norm_qParam_lt_one one_pos (mulNatH 3 (by omega) z).im_pos))
  field_simp [hq_ne, hden_ne]

/- ### Part 5: Integer Faber polynomials `P_H` and `evalShiftZ` -/

noncomputable def evalShiftZ (d : ℕ) (P : Polynomial ℤ) (U : PowerSeries ℤ) : PowerSeries ℤ :=
  ∑ j ∈ Finset.range (d + 1), PowerSeries.C (P.coeff j) * PowerSeries.X ^ (d - j) * U ^ j

noncomputable def P_H (U : PowerSeries ℤ) : ℕ → Polynomial ℤ
  | 0 => 1
  | d + 1 =>
    Polynomial.X ^ (d + 1) -
      ∑ k ∈ (Finset.range (d + 1)).attach,
        Polynomial.C ((U ^ (d + 1)).coeff (d + 1 - k.1)) * P_H U k.1
termination_by d => d
decreasing_by
  have hk := Finset.mem_range.mp k.2
  omega

lemma P_H_zero (U : PowerSeries ℤ) : P_H U 0 = 1 := by rw [P_H]

lemma P_H_succ (U : PowerSeries ℤ) (d : ℕ) :
    P_H U (d + 1) = Polynomial.X ^ (d + 1) -
      ∑ k ∈ Finset.range (d + 1), Polynomial.C ((U ^ (d + 1)).coeff (d + 1 - k)) * P_H U k := by
  conv_lhs => rw [P_H]
  congr 1
  exact Finset.sum_attach (Finset.range (d + 1))
    (fun k => Polynomial.C ((U ^ (d + 1)).coeff (d + 1 - k)) * P_H U k)

lemma P_H_coeff_gt (U : PowerSeries ℤ) : ∀ d j : ℕ, d < j → (P_H U d).coeff j = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro j hj
    cases d with
    | zero =>
      simp [P_H_zero, Polynomial.coeff_one, show j ≠ 0 by omega]
    | succ d' =>
      simp only [P_H_succ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (show j ≠ d' + 1 by omega),
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      have h0 : ∑ k ∈ Finset.range (d' + 1), (U ^ (d' + 1)).coeff (d' + 1 - k) * (P_H U k).coeff j = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [ih k (by omega) j (by omega), mul_zero]
      rw [h0, sub_zero]

lemma P_H_coeff_mod3 (U : PowerSeries ℤ)
    (hU3 : ∀ n, ¬ 3 ∣ n → U.coeff n = 0) :
    ∀ d j : ℕ, j % 3 ≠ d % 3 → (P_H U d).coeff j = 0 := by
  have hUpow3 : ∀ m n : ℕ, ¬ 3 ∣ n → (U ^ m).coeff n = 0 := by
    intro m
    induction m with
    | zero =>
      intro n hn
      rw [pow_zero, PowerSeries.coeff_one, if_neg]
      intro h0; subst h0; exact hn (dvd_zero 3)
    | succ m ih =>
      intro n hn
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h1 : 3 ∣ x.1
      · have h2 : ¬ 3 ∣ x.2 := fun h2 => hn (hx ▸ dvd_add h1 h2)
        rw [hU3 x.2 h2, mul_zero]
      · rw [ih x.1 h1, zero_mul]
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro j hj
    cases d with
    | zero =>
      simp [P_H_zero, Polynomial.coeff_one, show j ≠ 0 by omega]
    | succ d' =>
      simp only [P_H_succ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (show j ≠ d' + 1 by omega),
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      have h0 : ∑ k ∈ Finset.range (d' + 1), (U ^ (d' + 1)).coeff (d' + 1 - k) * (P_H U k).coeff j = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        by_cases h3 : 3 ∣ (d' + 1 - k)
        · rw [ih k (by omega) j (by omega), mul_zero]
        · rw [hUpow3 (d' + 1) (d' + 1 - k) h3, zero_mul]
      rw [h0, sub_zero]

lemma evalShiftZ_P_H_coeff_le (U : PowerSeries ℤ) (hU0 : PowerSeries.constantCoeff U = 1) :
    ∀ d m : ℕ, m ≤ d → (evalShiftZ d (P_H U d) U).coeff m = if m = 0 then 1 else 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro m hm
    cases d with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; simp [evalShiftZ, P_H_zero]
    | succ d' =>
      -- Expand evalShiftZ (d'+1) (P_H U (d'+1)) U
      have heval_lin :
          evalShiftZ (d' + 1) (P_H U (d' + 1)) U =
          U ^ (d' + 1) -
          ∑ k ∈ Finset.range (d' + 1),
            PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k)) *
              PowerSeries.X ^ (d' + 1 - k) * evalShiftZ k (P_H U k) U := by
        unfold evalShiftZ
        simp only [P_H_succ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul]
        have hsub :
            ∑ j ∈ Finset.range (d' + 1 + 1),
              PowerSeries.C ((if j = d' + 1 then 1 else 0) -
                ∑ k ∈ Finset.range (d' + 1), (U ^ (d' + 1)).coeff (d' + 1 - k) * (P_H U k).coeff j) *
                PowerSeries.X ^ (d' + 1 - j) * U ^ j =
            U ^ (d' + 1) -
            ∑ j ∈ Finset.range (d' + 1 + 1),
              (∑ k ∈ Finset.range (d' + 1),
                PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k) * (P_H U k).coeff j) *
                  PowerSeries.X ^ (d' + 1 - j) * U ^ j) := by
          have h1 : ∀ j ∈ Finset.range (d' + 1 + 1),
              PowerSeries.C ((if j = d' + 1 then 1 else 0) -
                ∑ k ∈ Finset.range (d' + 1), (U ^ (d' + 1)).coeff (d' + 1 - k) * (P_H U k).coeff j) *
                PowerSeries.X ^ (d' + 1 - j) * U ^ j =
              PowerSeries.C (if j = d' + 1 then (1 : ℤ) else 0) * PowerSeries.X ^ (d' + 1 - j) * U ^ j -
              ∑ k ∈ Finset.range (d' + 1),
                PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k) * (P_H U k).coeff j) *
                  PowerSeries.X ^ (d' + 1 - j) * U ^ j := by
            intro j _
            rw [map_sub, map_sum, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.sum_eq_single (d' + 1)]
          · simp
          · intro j _ hne; simp [hne]
          · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
        rw [hsub]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [Finset.mul_sum]
        have htail : ∀ j ∈ Finset.range (d' + 1 + 1), j ∉ Finset.range (k + 1) →
            PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k) * (P_H U k).coeff j) *
              PowerSeries.X ^ (d' + 1 - j) * U ^ j = 0 := by
          intro j _ hnot
          rw [Finset.mem_range] at hnot
          rw [P_H_coeff_gt U k j (by omega), mul_zero, map_zero, zero_mul, zero_mul]
        rw [← Finset.sum_subset (Finset.range_mono (by omega)) htail]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hexp : (d' + 1 - k) + (k - j) = d' + 1 - j := by omega
        rw [map_mul]
        calc
          PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k)) * PowerSeries.C ((P_H U k).coeff j) *
              PowerSeries.X ^ (d' + 1 - j) * U ^ j
            = PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k)) *
                (PowerSeries.X ^ (d' + 1 - k) * PowerSeries.X ^ (k - j)) *
                (PowerSeries.C ((P_H U k).coeff j) * U ^ j) := by rw [← pow_add, hexp]; ring
          _ = PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k)) * PowerSeries.X ^ (d' + 1 - k) *
                (PowerSeries.C ((P_H U k).coeff j) * PowerSeries.X ^ (k - j) * U ^ j) := by ring
      rw [heval_lin, map_sub, map_sum]
      by_cases hm0 : m = 0
      · subst hm0
        have hsum0 : ∑ k ∈ Finset.range (d' + 1),
            (PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k)) * PowerSeries.X ^ (d' + 1 - k) *
              evalShiftZ k (P_H U k) U).coeff 0 = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]
        rw [hsum0, sub_zero, if_pos rfl, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hU0, one_pow]
      · rw [if_neg hm0]
        set k₀ : ℕ := d' + 1 - m
        have hk0_mem : k₀ ∈ Finset.range (d' + 1) := Finset.mem_range.mpr (by omega)
        have hsum_m : ∑ k ∈ Finset.range (d' + 1),
            (PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k)) * PowerSeries.X ^ (d' + 1 - k) *
              evalShiftZ k (P_H U k) U).coeff m = (U ^ (d' + 1)).coeff m := by
          rw [Finset.sum_eq_single k₀]
          · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
            have hsub : d' + 1 - k₀ = m := by omega
            rw [hsub, if_pos le_rfl, Nat.sub_self, ih k₀ (by omega) 0 (Nat.zero_le _), if_pos rfl, mul_one]
          · intro k hk hne
            rw [Finset.mem_range] at hk
            rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
            by_cases hle : d' + 1 - k ≤ m
            · rw [if_pos hle, ih k (by omega) (m - (d' + 1 - k)) (by omega), if_neg (by omega), mul_zero]
            · rw [if_neg hle, mul_zero]
          · intro hnot; exact (hnot hk0_mem).elim
        rw [hsum_m, sub_self]

lemma eval_P_H_ζ₃ {ℓ : ℕ} (_hℓ3 : ℓ % 3 ≠ 0) (U : PowerSeries ℤ)
    (hU3 : ∀ n, ¬ 3 ∣ n → U.coeff n = 0) (x : ℂ) :
    ((P_H U ℓ).map (Int.castRingHom ℂ)).eval (ζ₃ ^ (2 : ℕ) * x) =
    ζ₃ ^ (-(ℓ : ℤ)) * ((P_H U ℓ).map (Int.castRingHom ℂ)).eval x := by
  have hdeg : ((P_H U ℓ).map (Int.castRingHom ℂ)).natDegree ≤ ℓ := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    simp only [Polynomial.coeff_map, Int.coe_castRingHom, P_H_coeff_gt U ℓ j hj, Int.cast_zero]
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self ℓ)),
    Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self ℓ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.coeff_map, Int.coe_castRingHom]
  by_cases hj3 : j % 3 = ℓ % 3
  · rw [mul_pow, ← pow_mul]
    have hpow : ζ₃ ^ (2 * j) = ζ₃ ^ (-(ℓ : ℤ)) := by
      rw [ζ₃_pow_mod3 (2 * j), ζ₃_zpow_mod3 (-(ℓ : ℤ))]
      congr 1
      have h1 : (2 * j) % 3 = (2 * (j % 3)) % 3 := by omega
      have h2 : (-(ℓ : ZMod 3)).val = (2 * (ℓ % 3)) % 3 := by
        have hval : (-(ℓ : ZMod 3)) = ((2 * (ℓ % 3) : ℕ) : ZMod 3) := by
          have : (2 : ZMod 3) = -1 := by decide
          push_cast; rw [this, ZMod.natCast_mod]; ring
        rw [hval, ZMod.val_natCast]
      simp only [Int.cast_neg, Int.cast_natCast]
      rw [h1, h2, hj3]
    rw [hpow]; ring
  · simp only [P_H_coeff_mod3 U hU3 ℓ j hj3, Int.cast_zero, zero_mul, mul_zero]

/-- **MAIN THEOREM OF MODULE 4**: For every prime `ℓ > 3` and every `s ≥ 1`:
`(evalShiftZ ℓ (P_H (tildeH_ser partSeries) ℓ) (tildeH_ser partSeries)).coeff (ℓ + s) =
  ℓ * (tildeH_ser partSeries).coeff (ℓ * s + 1) +
  if ℓ ∣ s then (tildeH_ser partSeries).coeff (1 + s / ℓ) else 0`. -/
theorem hecke_faber_identity_Z
    (qFac : ℕ → Polynomial ℤ) (eulerProd partSeries : PowerSeries ℤ)
    (hqFac_def : ∀ n, qFac n = ∏ j ∈ Finset.range n, (1 - Polynomial.X ^ (j + 1)))
    (heuler_qFac : ∀ {m n : ℕ}, m ≤ n → eulerProd.coeff m = (qFac n).coeff m)
    (heuler_mul_part : eulerProd * partSeries = 1)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) (s : ℕ) (hs : 1 ≤ s) :
    (evalShiftZ ℓ (P_H (tildeH_ser partSeries) ℓ) (tildeH_ser partSeries)).coeff (ℓ + s) =
      (ℓ : ℤ) * (tildeH_ser partSeries).coeff (ℓ * s + 1) +
      if ℓ ∣ s then (tildeH_ser partSeries).coeff (1 + s / ℓ) else 0 := by
  set U : PowerSeries ℤ := tildeH_ser partSeries
  have hU3 : ∀ n, ¬ 3 ∣ n → U.coeff n = 0 := fun n hn => by
    dsimp only [U, tildeH_ser]
    exact PowerSeries.coeff_expand_of_not_dvd 3 (by omega) _ hn
  have hU0 : PowerSeries.constantCoeff U = 1 := by
    dsimp only [U, tildeH_ser]
    rw [PowerSeries.constantCoeff_expand, map_mul, map_pow]
    have hE4_0 : PowerSeries.constantCoeff E4_ser = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, E4_ser, PowerSeries.coeff_mk, if_pos rfl]
    have hP0 : PowerSeries.constantCoeff partSeries = 1 := by
      have h1 := congrArg PowerSeries.constantCoeff heuler_mul_part
      have hE0 : PowerSeries.constantCoeff eulerProd = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, heuler_qFac (le_refl 0), hqFac_def 0]
        simp
      rw [map_mul, map_one, hE0, one_mul] at h1
      exact h1
    rw [hE4_0, hP0, one_pow, mul_one]
  -- Define D(w) = G_ℓ(w) - (P_H U ℓ)(F(w))
  set Pℂ : Polynomial ℂ := (P_H U ℓ).map (Int.castRingHom ℂ)
  let D : ℍ → ℂ := fun w => G_ell ℓ hℓ.pos w - Pℂ.eval (F_fn w)
  have hℓ_mod3 : ℓ % 3 ≠ 0 := by
    intro h0
    have : 3 ∣ ℓ := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hℓ).mp this with h | h <;> omega
  -- 1. Transformation of D under T and S
  have hD_T : ∀ w : ℍ, D (T • w) = ζ₃ ^ (-(ℓ : ℤ)) * D w := by
    intro w
    dsimp only [D, Pℂ]
    rw [G_ell_T hℓ hℓ3 w, F_fn_T w, eval_P_H_ζ₃ hℓ_mod3 U hU3 (F_fn w)]
    ring
  have hD_S : ∀ w : ℍ, D (S • w) = D w := by
    intro w
    dsimp only [D]
    rw [G_ell_S hℓ hℓ3 w, F_fn_S w]
  -- 2. Compute the convergent q-expansion of D(w) in terms of q = 𝕢 3 w = exp(2πiw/3)!
  set Δ : ℕ → ℤ := fun m =>
    (if ℓ ∣ m then U.coeff (m / ℓ) else 0) +
    (if ℓ < m then (ℓ : ℤ) * U.coeff (ℓ * (m - ℓ) + 1) else 0) -
    (evalShiftZ ℓ (P_H U ℓ) U).coeff m
  have hΔ_le : ∀ m ≤ ℓ, Δ m = 0 := by
    intro m hm
    dsimp only [Δ]
    rw [if_neg (show ¬ ℓ < m by omega), add_zero, evalShiftZ_P_H_coeff_le U hU0 ℓ m hm]
    by_cases hm0 : m = 0
    · subst hm0
      rw [if_pos (dvd_zero ℓ), Nat.zero_div, PowerSeries.coeff_zero_eq_constantCoeff, hU0,
        if_pos rfl, sub_self]
    · rw [if_neg hm0, sub_zero]
      by_cases hdvd : ℓ ∣ m
      · rw [if_pos hdvd]
        have hmeq : m = ℓ := by
          rcases hdvd with ⟨q, hq⟩
          have hq1 : q = 1 := by
            cases q with
            | zero => simp at hq; omega
            | succ q' =>
              cases q' with
              | zero => rfl
              | succ q'' => nlinarith
          rw [hq1, mul_one] at hq
          exact hq
        subst hmeq
        rw [Nat.div_self hℓ.pos]
        exact hU3 1 (by omega)
      · rw [if_neg hdvd]
  -- Helper: Taylor series of q ↦ ∑ j ≤ ℓ, (P_H U ℓ).coeff j * q^(ℓ - j) * tildeH_fn q ^ j
  set polyFn : ℂ → ℂ := fun q =>
    ∑ j ∈ Finset.range (ℓ + 1),
      ((P_H U ℓ).coeff j : ℂ) * q ^ (ℓ - j) * tildeH_fn q ^ j
  have hpolyFn_diff : DifferentiableOn ℂ polyFn (Metric.ball 0 1) := by
    refine DifferentiableOn.fun_sum fun j _ => ?_
    exact ((differentiableOn_const _).mul (differentiable_pow (ℓ - j)).differentiableOn).mul
      (tildeH_fn_differentiableOn.pow j)
  have hpolyFn_taylor :
      taylorPS polyFn = PowerSeries.map (Int.castRingHom ℂ) (evalShiftZ ℓ (P_H U ℓ) U) := by
    have ht_sum : ∀ (S : Finset ℕ) (f : ℕ → ℂ → ℂ),
        (∀ j ∈ S, DifferentiableOn ℂ (f j) (Metric.ball 0 1)) →
        taylorPS (fun q => ∑ j ∈ S, f j q) = ∑ j ∈ S, taylorPS (f j) := by
      intro S f hf
      induction S using Finset.induction_on with
      | empty =>
        ext m; simp only [Finset.sum_empty, taylorPS_coeff, map_zero]
        have : iteratedDeriv m (fun _ : ℂ => (0 : ℂ)) 0 = 0 := by
          cases m with
          | zero => simp
          | succ m' => simp
        rw [this, mul_zero]
      | insert a s ha ih =>
        have hsum_fn : (fun q => ∑ j ∈ insert a s, f j q) =
            fun q => f a q + ∑ j ∈ s, f j q := by
          ext q; exact Finset.sum_insert ha
        rw [hsum_fn, Finset.sum_insert ha, ← ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
        have hfa : ContDiffAt ℂ ⊤ (f a) 0 := ((hf a (Finset.mem_insert_self a s)).analyticAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).contDiffAt
        have hfs : ContDiffAt ℂ ⊤ (fun q => ∑ j ∈ s, f j q) 0 := by
          have hd : DifferentiableOn ℂ (fun q => ∑ j ∈ s, f j q) (Metric.ball 0 1) :=
            DifferentiableOn.fun_sum fun j hj => hf j (Finset.mem_insert_of_mem hj)
          exact (hd.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).contDiffAt
        ext m
        rw [taylorPS_coeff, map_add, taylorPS_coeff, taylorPS_coeff]
        have hadd := iteratedDeriv_add (n := m) (f := f a) (g := fun q => ∑ j ∈ s, f j q)
          (hfa.of_le le_top) (hfs.of_le le_top)
        change ((m.factorial : ℂ))⁻¹ * iteratedDeriv m (f a + fun q => ∑ j ∈ s, f j q) 0 = _
        rw [hadd, mul_add]
    have hpolyFn_sum := ht_sum (Finset.range (ℓ + 1))
      (fun j q => ((P_H U ℓ).coeff j : ℂ) * q ^ (ℓ - j) * tildeH_fn q ^ j)
      (fun j _ => ((differentiableOn_const _).mul (differentiable_pow (ℓ - j)).differentiableOn).mul
        (tildeH_fn_differentiableOn.pow j))
    dsimp only [polyFn]
    rw [hpolyFn_sum]
    unfold evalShiftZ
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [taylorPS_mul (f := fun q : ℂ => ((P_H U ℓ).coeff j : ℂ) * q ^ (ℓ - j))
        (g := fun q : ℂ => tildeH_fn q ^ j)
        (by fun_prop) (tildeH_fn_differentiableOn.fun_pow j),
      taylorPS_pow tildeH_fn_differentiableOn j,
      taylorPS_tildeH_fn qFac eulerProd partSeries hqFac_def heuler_qFac heuler_mul_part,
      map_mul, map_mul, PowerSeries.map_C, Int.coe_castRingHom, map_pow, PowerSeries.map_X, map_pow]
    congr 1
    ext m
    have hmon : ∀ q : ℂ, ‖q‖ < 1 →
        HasSum (fun n : ℕ => (PowerSeries.C (((P_H U ℓ).coeff j : ℂ)) * PowerSeries.X ^ (ℓ - j)).coeff n * q ^ n)
          (((P_H U ℓ).coeff j : ℂ) * q ^ (ℓ - j)) := by
      intro q _
      convert hasSum_single (ℓ - j) (f := fun n : ℕ =>
          (PowerSeries.C (((P_H U ℓ).coeff j : ℂ)) * PowerSeries.X ^ (ℓ - j)).coeff n * q ^ n)
        (fun n hn => by
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hn, mul_zero, zero_mul]) using 1
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl, mul_one]
    exact taylorPS_eq_of_hasSum (f := fun q : ℂ => ((P_H U ℓ).coeff j : ℂ) * q ^ (ℓ - j))
      (by fun_prop) hmon m
  -- 3. Prove HasSum (fun t => (Δ (ℓ + t) : ℂ) * (𝕢 3 w)^t) (D w) for all w : ℍ!
  have hD_hasSum : ∀ w : ℍ, HasSum (fun t : ℕ => (Δ (ℓ + t) : ℂ) • Periodic.qParam 3 w ^ t) (D w) := by
    intro w
    set q : ℂ := Periodic.qParam 3 w
    have hq_norm : ‖q‖ < 1 := Periodic.norm_qParam_lt_one (by norm_num : (0 : ℝ) < 3) w.im_pos
    have hq_ne : q ≠ 0 := Periodic.qParam_ne_zero w
    have hqℓ_ne : q ^ ℓ ≠ 0 := pow_ne_zero ℓ hq_ne
    -- Relate w = mulNatH 3 _ z
    set z : ℍ := ⟨(w : ℂ) / 3, by
      have him3 : ((w : ℂ) / 3).im = w.im / 3 := by
        rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, div_ofReal_im]; rfl
      have hw_pos := w.im_pos
      rw [him3]; positivity⟩
    have hw_eq : mulNatH 3 (by omega) z = w := by ext; simp [mulNatH, z]; ring
    have hqz : Periodic.qParam 1 z = q := by
      simp only [q, Periodic.qParam, z, ofReal_one, div_one]
      congr 1; push_cast; ring
    -- Term 1: q^ℓ * F_fn (mulNatH ℓ w) = tildeH_fn (q^ℓ)
    have hT1_val : q ^ ℓ * F_fn (mulNatH ℓ hℓ.pos w) = tildeH_fn (q ^ ℓ) := by
      have h3ℓ : mulNatH ℓ hℓ.pos w = mulNatH 3 (by omega) (mulNatH ℓ hℓ.pos z) := by
        ext; simp [mulNatH, z]; ring
      have hqℓ : Periodic.qParam 1 (mulNatH ℓ hℓ.pos z) = q ^ ℓ := by
        simp only [q, Periodic.qParam, mulNatH, z, ofReal_one, div_one, UpperHalfPlane.coe_mk,
          ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [h3ℓ, F_fn_three_mul, hqℓ]
      field_simp [hqℓ_ne]
    have hT1_sum : HasSum (fun m : ℕ => (if ℓ ∣ m then (U.coeff (m / ℓ) : ℂ) else 0) * q ^ m)
        (q ^ ℓ * F_fn (mulNatH ℓ hℓ.pos w)) := by
      rw [hT1_val]
      have hqℓ_norm : ‖q ^ ℓ‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq_norm hℓ.ne_zero
      have hs := taylorPS_hasSum tildeH_fn_differentiableOn hqℓ_norm
      rw [taylorPS_tildeH_fn qFac eulerProd partSeries hqFac_def heuler_qFac heuler_mul_part] at hs
      have hs' : HasSum (fun n : ℕ => (U.coeff n : ℂ) * (q ^ ℓ) ^ n) (tildeH_fn (q ^ ℓ)) := by
        refine hs.congr_fun fun n => ?_
        simp only [PowerSeries.coeff_map, Int.coe_castRingHom]
        rfl
      refine (hasSum_iff_hasSum_of_ne_zero_bij
        (f := fun m : ℕ => (if ℓ ∣ m then (U.coeff (m / ℓ) : ℂ) else 0) * q ^ m)
        (g := fun n : ℕ => (U.coeff n : ℂ) * (q ^ ℓ) ^ n)
        (i := fun x => ℓ * x.1)
        (fun a b h => Subtype.ext (mul_left_cancel₀ hℓ.ne_zero h)) ?_ ?_).mpr hs'
      · intro m hm
        have hdvd : ℓ ∣ m := by
          by_contra hnot; apply hm; dsimp only; rw [if_neg hnot, zero_mul]
        rcases hdvd with ⟨n, rfl⟩
        have hn_supp : n ∈ Function.support (fun n : ℕ => (U.coeff n : ℂ) * (q ^ ℓ) ^ n) := by
          intro h0; apply hm
          dsimp only at h0 ⊢
          rw [if_pos (dvd_mul_right ℓ n), Nat.mul_div_cancel_left n hℓ.pos, pow_mul]
          exact h0
        exact ⟨⟨n, hn_supp⟩, rfl⟩
      · intro x
        rw [if_pos (dvd_mul_right ℓ x.1), Nat.mul_div_cancel_left x.1 hℓ.pos, pow_mul]
    -- Term 2: q^ℓ * ∑ k < ℓ, F_fn (divAddH ℓ k w)
    have hT2_sum : HasSum
        (fun m : ℕ => (if ℓ < m then ((ℓ : ℤ) * U.coeff (ℓ * (m - ℓ) + 1) : ℂ) else 0) * q ^ m)
        (q ^ ℓ * ∑ k ∈ Finset.range ℓ, F_fn (divAddH ℓ hℓ.pos k w)) := by
      set r : ℂ := Complex.exp (2 * π * I * (w : ℂ) / (3 * (ℓ : ℂ)))
      set ζℓ : ℂ := Complex.exp (2 * π * I / (ℓ : ℂ))
      have hr_norm : ‖r‖ < 1 := by
        have hpos : 0 < ((w : ℂ) / (3 * (ℓ : ℂ))).im := by
          have h3ℓ : (3 * (ℓ : ℂ)) = (((3 * ℓ : ℕ) : ℝ) : ℂ) := by push_cast; rfl
          rw [h3ℓ, div_ofReal_im]
          have := w.im_pos
          have : (0 : ℝ) < (3 * ℓ : ℕ) := by positivity
          positivity
        have heq : r = Periodic.qParam 1 (⟨(w : ℂ) / (3 * (ℓ : ℂ)), hpos⟩ : ℍ) := by
          simp only [r, Periodic.qParam, ofReal_one, div_one]
          congr 1; ring
        rw [heq]; exact Periodic.norm_qParam_lt_one one_pos hpos
      have hr_ne : r ≠ 0 := Complex.exp_ne_zero _
      have hr_pow : r ^ ℓ = q := by
        simp only [r, q, Periodic.qParam, ← Complex.exp_nat_mul]
        have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
        congr 1; field_simp [hℓC]; push_cast; ring
      have hζ_norm : ∀ k : ℕ, ‖ζℓ ^ k * r‖ < 1 := by
        intro k
        rw [norm_mul, norm_pow]
        have hζ1 : ‖ζℓ‖ = 1 := by
          dsimp only [ζℓ]
          rw [show 2 * π * I / (ℓ : ℂ) = ((2 * π / (ℓ : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [hζ1, one_pow, one_mul]; exact hr_norm
      have hζ_ne1 : ζℓ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨n, hn⟩
        have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
        have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
        have h2 : (n : ℂ) * (ℓ : ℂ) = 1 := by
          rw [div_eq_iff hℓC] at hn
          have hfac : (2 * π * I : ℂ) * ((n : ℂ) * (ℓ : ℂ) - 1) = 0 := by linear_combination -hn
          have := (mul_eq_zero.mp hfac).resolve_left hpi
          linear_combination this
        have h2Z : n * (ℓ : ℤ) = 1 := by exact_mod_cast h2
        have hℓdvd : (ℓ : ℤ) ∣ 1 := ⟨n, by linarith⟩
        have hℓle : ℓ ≤ 1 := by
          have := Int.natAbs_dvd_natAbs.mpr hℓdvd
          simpa using Nat.le_of_dvd one_pos this
        omega
      have hζ_pow : ζℓ ^ ℓ = 1 := by
        dsimp only [ζℓ]
        rw [← Complex.exp_nat_mul]
        have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
        have : (ℓ : ℂ) * (2 * π * I / (ℓ : ℂ)) = 2 * π * I := by field_simp [hℓC]
        rw [this, Complex.exp_two_pi_mul_I]
      have hFk_sum : ∀ k ∈ Finset.range ℓ,
          HasSum (fun n : ℕ => (U.coeff n : ℂ) * ((ζℓ ^ k * r)⁻¹ * (ζℓ ^ k * r) ^ n))
            (F_fn (divAddH ℓ hℓ.pos k w)) := by
        intro k _
        set zk : ℍ := ⟨((w : ℂ) + 3 * (k : ℂ)) / (3 * (ℓ : ℂ)), by
          have h3ℓ : (3 * (ℓ : ℂ)) = (((3 * ℓ : ℕ) : ℝ) : ℂ) := by push_cast; rfl
          rw [h3ℓ, div_ofReal_im]
          have him_eq : (((w : ℂ) + 3 * (k : ℂ))).im = w.im := by simp
          have hw_pos := w.im_pos
          have h3ℓ_pos : (0 : ℝ) < (3 * ℓ : ℕ) := by positivity
          rw [him_eq]; positivity⟩
        have h3zk : mulNatH 3 (by omega) zk = divAddH ℓ hℓ.pos k w := by
          ext; simp only [mulNatH, divAddH, zk, UpperHalfPlane.coe_mk]
          have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
          field_simp [hℓC]; ring
        have hqzk : Periodic.qParam 1 zk = ζℓ ^ k * r := by
          simp only [Periodic.qParam, zk, ζℓ, r, ofReal_one, div_one,
            ← Complex.exp_nat_mul, ← Complex.exp_add]
          have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
          congr 1; field_simp [hℓC]; ring
        rw [← h3zk, F_fn_three_mul, hqzk]
        have hs := (taylorPS_hasSum tildeH_fn_differentiableOn (hζ_norm k)).mul_left (ζℓ ^ k * r)⁻¹
        rw [taylorPS_tildeH_fn qFac eulerProd partSeries hqFac_def heuler_qFac heuler_mul_part] at hs
        refine hs.congr_fun fun n => ?_
        simp only [PowerSeries.coeff_map, Int.coe_castRingHom]; ring
      have hsum_all := hasSum_sum hFk_sum
      -- Evaluate inner character sum over k ∈ range ℓ
      have hchar_sum : ∀ n : ℕ,
          (∑ k ∈ Finset.range ℓ, (U.coeff n : ℂ) * ((ζℓ ^ k * r)⁻¹ * (ζℓ ^ k * r) ^ n)) =
          if n ≥ 1 ∧ ℓ ∣ (n - 1) then (ℓ : ℂ) * (U.coeff n : ℂ) * r ^ (n - 1) else 0 := by
        intro n
        have hζ_ne : ζℓ ≠ 0 := Complex.exp_ne_zero _
        cases n with
        | zero =>
          rw [if_neg (by omega)]
          have hgeom : ∑ k ∈ Finset.range ℓ, (ζℓ⁻¹) ^ k = 0 := by
            have hinv_ne1 : ζℓ⁻¹ ≠ 1 := fun h => hζ_ne1 (inv_eq_one.mp h)
            rw [geom_sum_eq hinv_ne1, inv_pow, hζ_pow, inv_one, sub_self, zero_div]
          calc
            ∑ k ∈ Finset.range ℓ, (U.coeff 0 : ℂ) * ((ζℓ ^ k * r)⁻¹ * (ζℓ ^ k * r) ^ 0)
              = (U.coeff 0 : ℂ) * r⁻¹ * ∑ k ∈ Finset.range ℓ, (ζℓ⁻¹) ^ k := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [pow_zero, mul_one, mul_inv, inv_pow]; ring
            _ = 0 := by rw [hgeom, mul_zero]
        | succ n' =>
          have hsimp :
              ∑ k ∈ Finset.range ℓ, (U.coeff (n' + 1) : ℂ) * ((ζℓ ^ k * r)⁻¹ * (ζℓ ^ k * r) ^ (n' + 1)) =
              (U.coeff (n' + 1) : ℂ) * r ^ n' * ∑ k ∈ Finset.range ℓ, (ζℓ ^ n') ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hne : ζℓ ^ k * r ≠ 0 := mul_ne_zero (pow_ne_zero k hζ_ne) hr_ne
            rw [pow_succ']
            field_simp [hne]
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k n']
            ring
          rw [hsimp]
          by_cases hdvd : ℓ ∣ n'
          · rw [if_pos ⟨by omega, by simpa using hdvd⟩]
            rcases hdvd with ⟨t, rfl⟩
            have h1 : ζℓ ^ (ℓ * t) = 1 := by rw [pow_mul, hζ_pow, one_pow]
            rw [h1, Finset.sum_congr rfl (fun _ _ => one_pow _), Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
            ring
          · rw [if_neg (fun h => hdvd (by simpa using h.2))]
            have hne1 : ζℓ ^ n' ≠ 1 := by
              intro h1
              dsimp only [ζℓ] at h1
              rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
              rcases h1 with ⟨c, hc⟩
              have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
              have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
              have h2 : (n' : ℂ) = (c : ℂ) * (ℓ : ℂ) := by
                rw [mul_div_assoc', div_eq_iff hℓC] at hc
                have hfac : (2 * π * I : ℂ) * ((n' : ℂ) - (c : ℂ) * (ℓ : ℂ)) = 0 := by
                  linear_combination hc
                have := (mul_eq_zero.mp hfac).resolve_left hpi
                linear_combination this
              have h2Z : (n' : ℤ) = c * (ℓ : ℤ) := by exact_mod_cast h2
              have : ℓ ∣ n' := by
                have hdvdZ : (ℓ : ℤ) ∣ (n' : ℤ) := ⟨c, by linarith⟩
                have := Int.natAbs_dvd_natAbs.mpr hdvdZ
                simpa using this
              exact hdvd this
            rw [geom_sum_eq hne1, ← pow_mul, mul_comm n' ℓ, pow_mul, hζ_pow, one_pow, sub_self,
              zero_div, mul_zero]
      have hsum_all' := (hsum_all.congr_fun fun n => (hchar_sum n).symm).mul_left (q ^ ℓ)
      -- Reindex nonzero terms n = ℓ * t + 1 (t ≥ 1, since n = 1 has U.coeff 1 = 0) to m = ℓ + t
      refine (hasSum_iff_hasSum_of_ne_zero_bij
        (f := fun n : ℕ => q ^ ℓ * if n ≥ 1 ∧ ℓ ∣ (n - 1) then (ℓ : ℂ) * (U.coeff n : ℂ) * r ^ (n - 1) else 0)
        (g := fun m : ℕ => (if ℓ < m then ((ℓ : ℤ) * U.coeff (ℓ * (m - ℓ) + 1) : ℂ) else 0) * q ^ m)
        (i := fun x => ℓ * (x.1 - ℓ) + 1) ?_ ?_ ?_).mp hsum_all'
      · intro a b heq
        dsimp only at heq
        have ha_gt : ℓ < a.1 := by
          by_contra hle; apply a.2; dsimp only; rw [if_neg hle, zero_mul]
        have hb_gt : ℓ < b.1 := by
          by_contra hle; apply b.2; dsimp only; rw [if_neg hle, zero_mul]
        have : ℓ * (a.1 - ℓ) = ℓ * (b.1 - ℓ) := by omega
        have := mul_left_cancel₀ hℓ.ne_zero this
        exact Subtype.ext (by omega)
      · intro n hn
        have hcond : n ≥ 1 ∧ ℓ ∣ (n - 1) := by
          by_contra hc; apply hn; dsimp only; rw [if_neg hc, mul_zero]
        rcases hcond.2 with ⟨t, ht⟩
        have ht_pos : 1 ≤ t := by
          by_contra ht0
          have ht0' : t = 0 := by omega
          rw [ht0', mul_zero] at ht
          have hn1 : n = 1 := by omega
          apply hn; dsimp only; rw [hn1, hU3 1 (by omega)]; simp
        have hlt : ℓ < ℓ + t := by omega
        have hm_supp : ℓ + t ∈ Function.support
            (fun m : ℕ => (if ℓ < m then ((ℓ : ℤ) * U.coeff (ℓ * (m - ℓ) + 1) : ℂ) else 0) * q ^ m) := by
          intro h0; apply hn
          dsimp only at h0 ⊢
          rw [if_pos hcond, ht, pow_mul, hr_pow]
          have h1 : (if ℓ < ℓ + t then ((ℓ : ℤ) * U.coeff (ℓ * (ℓ + t - ℓ) + 1) : ℂ) else 0) * q ^ (ℓ + t) = 0 := h0
          rw [if_pos hlt, Nat.add_sub_cancel_left, show ℓ * t + 1 = n by omega, pow_add] at h1
          have h2 : q ^ ℓ * ((ℓ : ℂ) * (U.coeff n : ℂ) * q ^ t) =
              ((ℓ : ℤ) * U.coeff n : ℂ) * (q ^ ℓ * q ^ t) := by push_cast; ring
          rw [h2]; exact h1
        exact ⟨⟨ℓ + t, hm_supp⟩, by dsimp; rw [Nat.add_sub_cancel_left]; omega⟩
      · intro x
        have hm_gt : ℓ < x.1 := by by_contra hle; apply x.2; dsimp only; rw [if_neg hle, zero_mul]
        rw [if_pos hm_gt, if_pos ⟨by omega, by rw [Nat.add_sub_cancel]; exact dvd_mul_right ℓ _⟩,
          Nat.add_sub_cancel, pow_mul, hr_pow]
        have hqm : q ^ x.1 = q ^ ℓ * q ^ (x.1 - ℓ) := by rw [← pow_add, show ℓ + (x.1 - ℓ) = x.1 by omega]
        rw [hqm]; push_cast; ring
    -- Term 3: q^ℓ * Pℂ.eval (F_fn w) = polyFn q
    have hT3_val : q ^ ℓ * Pℂ.eval (F_fn w) = polyFn q := by
      rw [← hw_eq, F_fn_three_mul, hqz]
      have hdeg : Pℂ.natDegree ≤ ℓ := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
        dsimp only [Pℂ]; simp only [Polynomial.coeff_map, Int.coe_castRingHom, P_H_coeff_gt U ℓ j hj, Int.cast_zero]
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self ℓ)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      dsimp only [Pℂ, polyFn]
      simp only [Polynomial.coeff_map, Int.coe_castRingHom, mul_pow, inv_pow]
      have hqsplit : q ^ ℓ = q ^ (ℓ - j) * q ^ j := by rw [← pow_add, show ℓ - j + j = ℓ by omega]
      rw [hqsplit]
      have hqj_ne : q ^ j ≠ 0 := pow_ne_zero j hq_ne
      field_simp [hqj_ne]
    have hT3_sum : HasSum (fun m : ℕ => ((evalShiftZ ℓ (P_H U ℓ) U).coeff m : ℂ) * q ^ m)
        (q ^ ℓ * Pℂ.eval (F_fn w)) := by
      rw [hT3_val]
      have hs := taylorPS_hasSum hpolyFn_diff hq_norm
      rw [hpolyFn_taylor] at hs
      refine hs.congr_fun fun m => ?_
      simp only [PowerSeries.coeff_map, Int.coe_castRingHom]
    -- Combine Terms 1 + 2 - 3
    have hcomb := (hT1_sum.add hT2_sum).sub hT3_sum
    have hD_val : q ^ ℓ * F_fn (mulNatH ℓ hℓ.pos w) +
        q ^ ℓ * ∑ k ∈ Finset.range ℓ, F_fn (divAddH ℓ hℓ.pos k w) -
        q ^ ℓ * Pℂ.eval (F_fn w) = q ^ ℓ * D w := by
      dsimp only [D, G_ell]; ring
    rw [hD_val] at hcomb
    have hcomb' : HasSum (fun m : ℕ => (Δ m : ℂ) * q ^ m) (q ^ ℓ * D w) := by
      refine hcomb.congr_fun fun m => ?_
      dsimp only [Δ]
      push_cast; split_ifs <;> ring
    -- Shift by ℓ using Δ m = 0 for m < ℓ, then cancel q^ℓ
    have hshift : HasSum (fun t : ℕ => (Δ (ℓ + t) : ℂ) * q ^ (ℓ + t)) (q ^ ℓ * D w) := by
      rw [← hasSum_nat_add_iff' ℓ] at hcomb'
      have hfin0 : ∑ m ∈ Finset.range ℓ, (Δ m : ℂ) * q ^ m = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_range] at hm
        rw [hΔ_le m (by omega), Int.cast_zero, zero_mul]
      rw [hfin0, sub_zero] at hcomb'
      simpa [add_comm] using hcomb'
    have hdiv := hshift.mul_left (q ^ ℓ)⁻¹
    rw [inv_mul_cancel_left₀ hqℓ_ne] at hdiv
    refine hdiv.congr_fun fun t => ?_
    rw [pow_add, smul_eq_mul]
    field_simp [hqℓ_ne]
  -- 4. Deduce D → 0 at i∞
  have hD_tend0 : Tendsto D atImInfty (𝓝 0) := by
    have hc0 : (Δ ℓ : ℂ) = 0 := by rw [hΔ_le ℓ le_rfl, Int.cast_zero]
    have hupd : HasFPowerSeriesOnBall
        (Function.update (cuspFunction 3 D) 0 (Δ (ℓ + 0) : ℂ))
        (FormalMultilinearSeries.ofScalars ℂ fun t => (Δ (ℓ + t) : ℂ)) 0 1 := by
      -- Build directly as in QExpansion.lean
      constructor
      · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
        rcases eq_or_ne r 0 with rfl | hr'
        · simp
        · lift r to NNReal using hr.ne_top
          let : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
          apply FormalMultilinearSeries.le_radius_of_summable
          have hr_lt1 : ‖(r : ℂ)‖ < 1 := by simpa using hr
          have hr_ne0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr'
          have him := Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num : (0 : ℝ) < 3) hr_lt1 hr_ne0
          let τ : ℍ := ⟨Periodic.invQParam 3 (r : ℂ), him⟩
          have hqτ : Periodic.qParam 3 τ = (r : ℂ) :=
            Periodic.qParam_right_inv (by norm_num : (3 : ℝ) ≠ 0) hr_ne0
          have hs := (hD_hasSum τ).summable.norm
          rw [hqτ] at hs
          simpa [FormalMultilinearSeries.ofScalars_norm, smul_eq_mul, norm_mul, norm_pow, mul_comm] using hs
      · simp
      · intro y hy
        rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
        rcases eq_or_ne y 0 with rfl | hy'
        · simpa +contextual [zero_pow_eq] using hasSum_ite_eq 0 (Δ (ℓ + 0) : ℂ)
        · have him := Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num : (0 : ℝ) < 3) hy hy'
          let τ : ℍ := ⟨Periodic.invQParam 3 y, him⟩
          have hqτ : Periodic.qParam 3 τ = y := Periodic.qParam_right_inv (by norm_num : (3 : ℝ) ≠ 0) hy'
          have hcf : cuspFunction 3 D y = D τ := by
            have := Periodic.cuspFunction_eq_of_nonzero 3 (D ∘ UpperHalfPlane.ofComplex) hy'
            simpa [cuspFunction, UpperHalfPlane.ofComplex_apply_of_im_pos him] using this
          rw [zero_add, Function.update_of_ne hy', hcf]
          have hs := hD_hasSum τ
          rw [hqτ] at hs
          simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs
    have hD_eq_upd : D = fun w : ℍ => Function.update (cuspFunction 3 D) 0 (Δ (ℓ + 0) : ℂ) (Periodic.qParam 3 w) := by
      funext w
      have hne : Periodic.qParam 3 w ≠ 0 := Periodic.qParam_ne_zero w
      rw [Function.update_of_ne hne]
      have h1 := hupd.hasSum (y := Periodic.qParam 3 w) (by
        rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff]
        exact Periodic.norm_qParam_lt_one (by norm_num : (0 : ℝ) < 3) w.im_pos)
      rw [zero_add, Function.update_of_ne hne] at h1
      have h2 := hD_hasSum w
      exact h2.unique (by simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using h1)
    rw [hD_eq_upd]
    have hcomp := hupd.hasFPowerSeriesAt.continuousAt.tendsto.comp
      (UpperHalfPlane.qParam_tendsto_atImInfty (by norm_num : (0 : ℝ) < 3))
    simpa [Function.update_self, hc0, Function.comp_def] using hcomp
  -- 5. Construct ModularForm 𝒮ℒ 0 for D^3 and deduce D ≡ 0 via levelOne_weight_zero_const!
  have hD3_S : (fun w : ℍ => D w ^ 3) ∣[(0 : ℤ)] S = fun w : ℍ => D w ^ 3 := by
    ext w
    rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, hD_S w]
  have hD3_T : (fun w : ℍ => D w ^ 3) ∣[(0 : ℤ)] T = fun w : ℍ => D w ^ 3 := by
    ext w
    rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, hD_T w, mul_pow]
    have hζ3 : (ζ₃ ^ (-(ℓ : ℤ))) ^ 3 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ζ₃_pow_three, one_zpow]
    rw [hζ3, one_mul]
  have hD_diff : DifferentiableOn ℂ (D ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet := by
    intro w hw
    have hF_w : DifferentiableAt ℂ (F_fn ∘ UpperHalfPlane.ofComplex) w := F_fn_differentiableAt hw
    have h1 : DifferentiableAt ℂ (fun x => F_fn (mulNatH ℓ hℓ.pos (UpperHalfPlane.ofComplex x))) w := by
      have hlin : DifferentiableAt ℂ (fun x : ℂ => (ℓ : ℂ) * x) w := by fun_prop
      have hmem : (ℓ : ℂ) * w ∈ upperHalfPlaneSet := by
        change 0 < ((ℓ : ℂ) * w).im
        simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
        have : 0 < w.im := hw
        positivity
      have hcomp := (F_fn_differentiableAt hmem).comp w hlin
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with x hx
      have hmemx : 0 < ((ℓ : ℂ) * x).im := by
        simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
        have : 0 < x.im := hx; positivity
      simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hx,
        UpperHalfPlane.ofComplex_apply_of_im_pos hmemx, mulNatH]
    have h2 : DifferentiableAt ℂ
        (fun x => ∑ k ∈ Finset.range ℓ, F_fn (divAddH ℓ hℓ.pos k (UpperHalfPlane.ofComplex x))) w := by
      refine DifferentiableAt.fun_sum fun k _ => ?_
      have hlin : DifferentiableAt ℂ (fun x : ℂ => (x + 3 * (k : ℂ)) / (ℓ : ℂ)) w := by fun_prop
      have hmem : (w + 3 * (k : ℂ)) / (ℓ : ℂ) ∈ upperHalfPlaneSet := by
        change 0 < ((w + 3 * (k : ℂ)) / (ℓ : ℂ)).im
        rw [show (ℓ : ℂ) = ((ℓ : ℝ) : ℂ) by simp, div_ofReal_im]
        have : (w + 3 * (k : ℂ)).im = w.im := by simp
        rw [this]; have : 0 < w.im := hw; positivity
      have hcomp := (F_fn_differentiableAt hmem).comp w hlin
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with x hx
      have hmemx : 0 < ((x + 3 * (k : ℂ)) / (ℓ : ℂ)).im := by
        rw [show (ℓ : ℂ) = ((ℓ : ℝ) : ℂ) by simp, div_ofReal_im]
        have : (x + 3 * (k : ℂ)).im = x.im := by simp
        rw [this]; have : 0 < x.im := hx; positivity
      simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hx,
        UpperHalfPlane.ofComplex_apply_of_im_pos hmemx, divAddH]
    have h3 : DifferentiableAt ℂ (fun x => Pℂ.eval ((F_fn ∘ UpperHalfPlane.ofComplex) x)) w :=
      Pℂ.differentiableAt.comp w hF_w
    have hall := (h1.add h2).sub h3
    exact hall.differentiableWithinAt
  let D3_MF : ModularForm 𝒮ℒ 0 :=
    { toFun := fun w => D w ^ 3
      slash_action_eq' := by
        rintro _ ⟨A, rfl⟩
        exact SlashInvariantForm.slash_action_generators_SL2Z hD3_S hD3_T A
      holo' := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        exact (hD_diff.pow 3).congr fun z hz => by simp [Pi.pow_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [SlashInvariantForm.slash_action_generators_SL2Z hD3_S hD3_T]
        have ht3 : Tendsto (fun w : ℍ => D w ^ 3) atImInfty (𝓝 0) := by
          simpa using hD_tend0.pow 3
        exact ht3.isBigO_one ℝ }
  obtain ⟨c_const, hc_const⟩ := ModularFormClass.levelOne_weight_zero_const D3_MF
  have hc_zero : c_const = 0 := by
    have ht3 : Tendsto (fun w : ℍ => D w ^ 3) atImInfty (𝓝 0) := by
      simpa using hD_tend0.pow 3
    have htc : Tendsto (fun w : ℍ => D w ^ 3) atImInfty (𝓝 c_const) := by
      have hfun : (fun w : ℍ => D w ^ 3) = Function.const ℍ c_const := hc_const
      rw [hfun]; exact tendsto_const_nhds
    exact tendsto_nhds_unique htc ht3
  have hD_zero : ∀ w : ℍ, D w = 0 := by
    intro w
    have h1 : D w ^ 3 = 0 := by
      have hfun : (fun x : ℍ => D x ^ 3) = Function.const ℍ c_const := hc_const
      have := congrFun hfun w
      rw [hc_zero] at this
      exact this
    exact eq_zero_of_pow_eq_zero h1
  -- 6. Uniqueness of power series coefficients: Δ (ℓ + s) = 0!
  have hcoeff_zero : (Δ (ℓ + s) : ℂ) = 0 := by
    have hfps1 : HasFPowerSeriesOnBall (fun _ : ℂ => (0 : ℂ))
        (FormalMultilinearSeries.ofScalars ℂ fun t => (Δ (ℓ + t) : ℂ)) 0 1 := by
      constructor
      · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
        rcases eq_or_ne r 0 with rfl | hr'
        · simp
        · lift r to NNReal using hr.ne_top
          let : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
          apply FormalMultilinearSeries.le_radius_of_summable
          have hr_lt1 : ‖(r : ℂ)‖ < 1 := by simpa using hr
          have hr_ne0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr'
          have him := Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num : (0 : ℝ) < 3) hr_lt1 hr_ne0
          let τ : ℍ := ⟨Periodic.invQParam 3 (r : ℂ), him⟩
          have hqτ : Periodic.qParam 3 τ = (r : ℂ) :=
            Periodic.qParam_right_inv (by norm_num : (3 : ℝ) ≠ 0) hr_ne0
          have hs := (hD_hasSum τ).summable.norm
          rw [hqτ] at hs
          simpa [FormalMultilinearSeries.ofScalars_norm, smul_eq_mul, norm_mul, norm_pow, mul_comm] using hs
      · simp
      · intro y hy
        rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
        rcases eq_or_ne y 0 with rfl | hy'
        · have hc0 : (Δ ℓ : ℂ) = 0 := by rw [hΔ_le ℓ le_rfl, Int.cast_zero]
          refine hasSum_zero.congr_fun fun n => ?_
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
          by_cases hn : n = 0
          · subst hn; simp [hc0]
          · simp [hn]
        · have him := Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num : (0 : ℝ) < 3) hy hy'
          let τ : ℍ := ⟨Periodic.invQParam 3 y, him⟩
          have hqτ : Periodic.qParam 3 τ = y := Periodic.qParam_right_inv (by norm_num : (3 : ℝ) ≠ 0) hy'
          have hs := hD_hasSum τ
          rw [hqτ, hD_zero τ] at hs
          simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs
    have heq := hfps1.hasFPowerSeriesAt.eq_formalMultilinearSeries
      (hasFPowerSeriesAt_const (𝕜 := ℂ) (e := (0 : ℂ)) (c := (0 : ℂ)))
    have hval := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p s (fun _ => (1 : ℂ))) heq
    simpa [FormalMultilinearSeries.ofScalars_apply_eq,
      constFormalMultilinearSeries_apply_of_nonzero (show s ≠ 0 by omega)] using hval
  have hΔs : Δ (ℓ + s) = 0 := by exact_mod_cast hcoeff_zero
  dsimp only [Δ] at hΔs
  rw [if_pos (show ℓ < ℓ + s by omega), Nat.add_sub_cancel_left] at hΔs
  have hdvd_iff : ℓ ∣ (ℓ + s) ↔ ℓ ∣ s := by
    constructor
    · intro h; exact (Nat.dvd_add_right (dvd_refl ℓ)).mp h
    · intro h; exact dvd_add (dvd_refl ℓ) h
  by_cases hd : ℓ ∣ s
  · rw [if_pos (hdvd_iff.mpr hd)] at hΔs
    rw [if_pos hd]
    rw [Nat.add_div_left s hℓ.pos, add_comm (s / ℓ) 1] at hΔs
    linarith
  · rw [if_neg (mt hdvd_iff.mp hd)] at hΔs
    rw [if_neg hd]
    linarith

end ModularHeckeFaber

end ScratchMod4

end Sec_mod4


section Sec_mod5

/-
Scratch Module 5:
Self-contained Prime Number Theorem in Arithmetic Progressions via rectangular
Newman-Zagier Tauberian theorem (adapted from our fleet's verified Newman-Zagier proof
and Mathlib's `ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux`).
-/

open Finset Filter MeasureTheory Complex Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ScratchMod5

/- ### Section 1: Rectangular Newman-Zagier Tauberian Theorem -/

noncomputable def rectB (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
  (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
  I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I))

private lemma hasDerivAt_arctan_div {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.arctan (t / a)) (a / (a ^ 2 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t / a) (1 / a) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const a⁻¹
  have h2 := (Real.hasDerivAt_arctan (x / a)).comp x h1
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hden : a ^ 2 + x ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg ha2 (sq_nonneg x)).ne'
  have heq : 1 / (1 + (x / a) ^ 2) * (1 / a) = a / (a ^ 2 + x ^ 2) := by
    have hrew : 1 + (x / a) ^ 2 = (a ^ 2 + x ^ 2) / a ^ 2 := by field_simp [ha]
    rw [hrew]
    field_simp [ha, hden]
  rw [heq] at h2
  exact h2

private lemma hasDerivAt_half_log_sq_add {a : ℝ} (ha : a ≠ 0) (y : ℝ) :
    HasDerivAt (fun t : ℝ => (2 : ℝ)⁻¹ * Real.log (a ^ 2 + t ^ 2))
      (y / (a ^ 2 + y ^ 2)) y := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hpos : 0 < a ^ 2 + y ^ 2 := add_pos_of_pos_of_nonneg ha2 (sq_nonneg y)
  have h1 : HasDerivAt (fun t : ℝ => a ^ 2 + t ^ 2) (0 + (2 : ℕ) * y ^ (2 - 1)) y :=
    (hasDerivAt_const y (a ^ 2)).add (hasDerivAt_pow 2 y)
  have h2 := (h1.log hpos.ne').const_mul (2 : ℝ)⁻¹
  have heq : (2 : ℝ)⁻¹ * ((0 + (2 : ℕ) * y ^ (2 - 1)) / (a ^ 2 + y ^ 2)) = y / (a ^ 2 + y ^ 2) := by
    simp only [zero_add, Nat.cast_ofNat]
    ring
  rw [heq] at h2
  exact h2

private lemma integral_real_div_sq_add {a c d : ℝ} (ha : a ≠ 0) :
    (∫ t : ℝ in c..d, a / (a ^ 2 + t ^ 2)) = Real.arctan (d / a) - Real.arctan (c / a) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_arctan_div ha x) ?_
  refine Continuous.intervalIntegrable ?_ c d
  exact continuous_const.div (continuous_const.add (continuous_pow 2))
    (fun x => (add_pos_of_pos_of_nonneg ha2 (sq_nonneg x)).ne')

private lemma integral_real_id_div_sq_add_symm {a R : ℝ} (ha : a ≠ 0) :
    (∫ y : ℝ in (-R)..R, y / (a ^ 2 + y ^ 2)) = 0 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
    (fun y _ => hasDerivAt_half_log_sq_add ha y)
    (Continuous.intervalIntegrable
      (continuous_id.div (continuous_const.add (continuous_pow 2))
        (fun y => (add_pos_of_pos_of_nonneg ha2 (sq_nonneg y)).ne')) _ _)
  rw [h]
  simp

private lemma integral_inv_vertical {a R : ℝ} (ha : a ≠ 0) :
    I * (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * I)⁻¹) =
      (2 * Real.arctan (R / a) : ℝ) * I := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have heq : ∀ y : ℝ, I * ((a : ℂ) + (y : ℂ) * I)⁻¹ =
      ((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ) + ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) * I := by
    intro y
    have hpos : (a ^ 2 + y ^ 2 : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg ha2 (sq_nonneg y)).ne'
    have hposC : ((a : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos
    have hne : (a : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      exact ha hre
    rw [mul_inv_eq_iff_eq_mul₀ hne]
    push_cast
    field_simp [hposC]
    linear_combination -(a : ℂ) * (y : ℂ) * I_sq
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [heq]
  have hint1 : IntervalIntegrable (fun y : ℝ => ((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-R) R :=
    (Complex.continuous_ofReal.comp (continuous_id.div
      (continuous_const.add (continuous_pow 2))
      (fun y => (add_pos_of_pos_of_nonneg ha2 (sq_nonneg y)).ne'))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun y : ℝ => ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) * I) volume (-R) R :=
    ((Complex.continuous_ofReal.comp (continuous_const.div
      (continuous_const.add (continuous_pow 2))
      (fun y => (add_pos_of_pos_of_nonneg ha2 (sq_nonneg y)).ne'))).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_real_id_div_sq_add_symm ha, integral_real_div_sq_add ha]
  simp only [ofReal_zero, zero_add, neg_div, Real.arctan_neg, sub_neg_eq_add]
  push_cast
  ring

private lemma rectB_inv_eq {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    rectB (fun z => z⁻¹) (-δ) R (-R) R = 2 * (Real.pi : ℂ) * I := by
  unfold rectB
  have hint_bot : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) volume (-δ) R := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.inv₀ (by fun_prop) fun x h0 => ?_
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have hint_top : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (R : ℂ) * I)⁻¹) volume (-δ) R := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.inv₀ (by fun_prop) fun x h0 => ?_
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have hhoriz : (∫ x : ℝ in (-δ)..R, ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-δ)..R, ((x : ℂ) + (R : ℂ) * I)⁻¹) =
      ((2 * (Real.arctan 1 + Real.arctan (δ / R)) : ℝ) : ℂ) * I := by
    rw [← intervalIntegral.integral_sub hint_bot hint_top]
    have heq : ∀ x : ℝ, ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹ - ((x : ℂ) + (R : ℂ) * I)⁻¹ =
        (2 : ℂ) * I * ((R / (R ^ 2 + x ^ 2) : ℝ) : ℂ) := by
      intro x
      have hpos : (R ^ 2 + x ^ 2 : ℝ) ≠ 0 := by positivity
      have hposC : ((R : ℂ) ^ 2 + (x : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos
      have h1 : (x : ℂ) - (R : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
      have h2 : (x : ℂ) + (R : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
      have hprod : ((x : ℂ) - (R : ℂ) * I) * ((x : ℂ) + (R : ℂ) * I) = (R : ℂ) ^ 2 + (x : ℂ) ^ 2 := by
        linear_combination -(R : ℂ) ^ 2 * I_sq
      push_cast
      rw [show (x : ℂ) + -(R : ℂ) * I = (x : ℂ) - (R : ℂ) * I by ring,
        inv_sub_inv h1 h2, hprod]
      field_simp [hposC]
      ring
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_real_div_sq_add hR.ne', div_self hR.ne', neg_div, Real.arctan_neg, sub_neg_eq_add]
    push_cast
    ring
  rw [hhoriz, integral_inv_vertical hR.ne', integral_inv_vertical (neg_ne_zero.mpr hδ.ne')]
  rw [div_self hR.ne', div_neg, Real.arctan_neg, Real.arctan_one]
  have hinv : Real.arctan (R / δ) = Real.pi / 2 - Real.arctan (δ / R) := by
    have := Real.arctan_inv_of_pos (div_pos hδ hR)
    rwa [inv_div] at this
  rw [hinv]
  push_cast
  ring

private lemma rectB_eq_zero_of_diff {f : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : DifferentiableOn ℂ f (Set.Icc a b ×ℂ Set.Icc c d)) :
    rectB f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
    add_im, mul_im, zero_add, Set.uIcc_of_le hab, Set.uIcc_of_le hcd, smul_eq_mul] at h
  exact h hf

private lemma rectB_cauchy_zero {h : ℂ → ℂ} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) {U : Set ℂ}
    (hU : IsOpen U) (hsub : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U)
    (hh : DifferentiableOn ℂ h U) :
    rectB (fun z => h z / z) (-δ) R (-R) R = 2 * (Real.pi : ℂ) * I * h 0 := by
  have h0_mem : (0 : ℂ) ∈ U := hsub ⟨by simp [hδ.le, hR.le], by simp [hR.le]⟩
  have hQ_diff : DifferentiableOn ℂ (dslope h 0) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0_mem)).mpr hh
  have hQ_zero : rectB (dslope h 0) (-δ) R (-R) R = 0 :=
    rectB_eq_zero_of_diff (by linarith) (by linarith) (hQ_diff.mono hsub)
  have h_eq : ∀ z : ℂ, z ≠ 0 → dslope h 0 z = h z / z - h 0 * z⁻¹ := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field, sub_zero, sub_div, div_eq_mul_inv]
    ring
  have hcont_h : ContinuousOn h (Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) :=
    (hh.mono hsub).continuousOn
  have hint_edge_horiz : ∀ y : ℝ, y = -R ∨ y = R →
      IntervalIntegrable (fun x : ℝ => h ((x : ℂ) + (y : ℂ) * I) / ((x : ℂ) + (y : ℂ) * I)) volume (-δ) R ∧
      IntervalIntegrable (fun x : ℝ => h 0 * ((x : ℂ) + (y : ℂ) * I)⁻¹) volume (-δ) R := by
    intro y hy
    have hy0 : y ≠ 0 := by rcases hy with rfl | rfl <;> linarith
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h0 => by
      have := congrArg Complex.im h0; simp at this; exact hy0 this
    have hmem : ∀ x ∈ Set.uIcc (-δ) R, (x : ℂ) + (y : ℂ) * I ∈ Set.Icc (-δ) R ×ℂ Set.Icc (-R) R := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      refine ⟨by simpa using hx, ?_⟩
      rcases hy with rfl | rfl <;> simp [hR.le]
    have hc1 : ContinuousOn (fun x : ℝ => h ((x : ℂ) + (y : ℂ) * I)) (Set.uIcc (-δ) R) :=
      hcont_h.comp (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I)).continuousOn hmem
    have hc2 : ContinuousOn (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I)⁻¹) (Set.uIcc (-δ) R) :=
      (Continuous.inv₀ (by fun_prop) hne).continuousOn
    exact ⟨(hc1.div (by fun_prop : ContinuousOn (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) _)
      (fun x _ => hne x)).intervalIntegrable,
      (continuousOn_const.mul hc2).intervalIntegrable⟩
  have hint_edge_vert : ∀ x : ℝ, x = -δ ∨ x = R →
      IntervalIntegrable (fun y : ℝ => h ((x : ℂ) + (y : ℂ) * I) / ((x : ℂ) + (y : ℂ) * I)) volume (-R) R ∧
      IntervalIntegrable (fun y : ℝ => h 0 * ((x : ℂ) + (y : ℂ) * I)⁻¹) volume (-R) R := by
    intro x hx
    have hx0 : x ≠ 0 := by rcases hx with rfl | rfl <;> linarith
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h0 => by
      have := congrArg Complex.re h0; simp at this; exact hx0 this
    have hmem : ∀ y ∈ Set.uIcc (-R) R, (x : ℂ) + (y : ℂ) * I ∈ Set.Icc (-δ) R ×ℂ Set.Icc (-R) R := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      refine ⟨?_, by simpa using hy⟩
      rcases hx with rfl | rfl <;> constructor <;> simp <;> linarith
    have hc1 : ContinuousOn (fun y : ℝ => h ((x : ℂ) + (y : ℂ) * I)) (Set.uIcc (-R) R) :=
      hcont_h.comp (by fun_prop : Continuous (fun y : ℝ => (x : ℂ) + (y : ℂ) * I)).continuousOn hmem
    have hc2 : ContinuousOn (fun y : ℝ => ((x : ℂ) + (y : ℂ) * I)⁻¹) (Set.uIcc (-R) R) :=
      (Continuous.inv₀ (by fun_prop) hne).continuousOn
    exact ⟨(hc1.div (by fun_prop : ContinuousOn (fun y : ℝ => (x : ℂ) + (y : ℂ) * I) _)
      (fun y _ => hne y)).intervalIntegrable,
      (continuousOn_const.mul hc2).intervalIntegrable⟩
  have hB : rectB (dslope h 0) (-δ) R (-R) R =
      rectB (fun z => h z / z) (-δ) R (-R) R - h 0 * rectB (fun z => z⁻¹) (-δ) R (-R) R := by
    unfold rectB
    have hb1 : ∀ x : ℝ, dslope h 0 ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
        h ((x : ℂ) + ((-R : ℝ) : ℂ) * I) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I) -
        h 0 * ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹ := fun x => h_eq _ (fun h0 => by
      have := congrArg Complex.im h0; simp at this; linarith)
    have hb2 : ∀ x : ℝ, dslope h 0 ((x : ℂ) + (R : ℂ) * I) =
        h ((x : ℂ) + (R : ℂ) * I) / ((x : ℂ) + (R : ℂ) * I) -
        h 0 * ((x : ℂ) + (R : ℂ) * I)⁻¹ := fun x => h_eq _ (fun h0 => by
      have := congrArg Complex.im h0; simp at this; linarith)
    have hb3 : ∀ y : ℝ, dslope h 0 ((R : ℂ) + (y : ℂ) * I) =
        h ((R : ℂ) + (y : ℂ) * I) / ((R : ℂ) + (y : ℂ) * I) -
        h 0 * ((R : ℂ) + (y : ℂ) * I)⁻¹ := fun y => h_eq _ (fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith)
    have hb4 : ∀ y : ℝ, dslope h 0 (((-δ : ℝ) : ℂ) + (y : ℂ) * I) =
        h (((-δ : ℝ) : ℂ) + (y : ℂ) * I) / (((-δ : ℝ) : ℂ) + (y : ℂ) * I) -
        h 0 * (((-δ : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun y => h_eq _ (fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith)
    simp_rw [hb1, hb2, hb3, hb4]
    rw [intervalIntegral.integral_sub (hint_edge_horiz (-R) (Or.inl rfl)).1
          (hint_edge_horiz (-R) (Or.inl rfl)).2,
        intervalIntegral.integral_sub (hint_edge_horiz R (Or.inr rfl)).1
          (hint_edge_horiz R (Or.inr rfl)).2,
        intervalIntegral.integral_sub (hint_edge_vert R (Or.inr rfl)).1
          (hint_edge_vert R (Or.inr rfl)).2,
        intervalIntegral.integral_sub (hint_edge_vert (-δ) (Or.inl rfl)).1
          (hint_edge_vert (-δ) (Or.inl rfl)).2]
    simp only [intervalIntegral.integral_const_mul]
    ring
  rw [hB, rectB_inv_eq hδ hR, sub_eq_zero] at hQ_zero
  rw [hQ_zero, mul_comm]

private lemma differentiable_laplace_trunc {f : ℝ → ℂ} {M T : ℝ} (hT : 0 ≤ T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M) :
    Differentiable ℂ (fun z : ℂ => ∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z t => f t * Complex.exp (-z * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t => f t * (-(t : ℂ) * Complex.exp (-z * (t : ℂ)))
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hf_bdd 0 le_rfl)
  let B : ℝ := M * T * Real.exp ((‖z₀‖ + 1) * T)
  have hmeas_uIoc : AEStronglyMeasurable f (volume.restrict (Set.uIoc 0 T)) := by
    rw [Set.uIoc_of_le hT]
    exact hf_meas.mono_set Set.Ioc_subset_Ioi_self
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Set.uIoc 0 T)) := fun z =>
    hmeas_uIoc.mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
  have hF_int : IntervalIntegrable (F z₀) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine Integrable.mono' (g := fun _ : ℝ => M * Real.exp (‖z₀‖ * T))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (by rw [← Set.uIoc_of_le hT]; exact hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have h1 : -z₀.re ≤ ‖z₀‖ := (neg_le_abs z₀.re).trans (Complex.abs_re_le_norm z₀)
      nlinarith [ht.1, ht.2, norm_nonneg z₀]
    exact mul_le_mul (hf_bdd t ht.1.le) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hM0
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.uIoc 0 T)) :=
    hmeas_uIoc.mul (((continuous_neg.comp Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ B := by
    refine Filter.Eventually.of_forall fun t ht z hz => ?_
    rw [Set.uIoc_of_le hT] at ht
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := Metric.mem_ball.mp hz
      have htri := norm_sub_norm_le z z₀
      rw [dist_eq_norm] at this
      linarith
    simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
      Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have h1 : -z.re ≤ ‖z‖ := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
      nlinarith [ht.1, ht.2, norm_nonneg z₀]
    have hstep1 : t * Real.exp (-z * (t : ℂ)).re ≤ T * Real.exp ((‖z₀‖ + 1) * T) :=
      mul_le_mul ht.2 (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hT
    calc
      ‖f t‖ * (t * Real.exp (-z * (t : ℂ)).re)
        ≤ M * (T * Real.exp ((‖z₀‖ + 1) * T)) :=
          mul_le_mul (hf_bdd t ht.1.le) hstep1 (mul_nonneg ht.1.le (Real.exp_pos _).le) hM0
      _ = B := by ring
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w => F w t) (F' z t) z := by
    refine Filter.Eventually.of_forall fun t _ z _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg).mul_const (t : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => Complex.exp (-w * (t : ℂ)))
        (Complex.exp (-z * (t : ℂ)) * -(t : ℂ)) z := h1.cexp
    simpa [F, F', mul_comm, mul_left_comm, mul_assoc] using h2.const_mul (f t)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one) (Filter.Eventually.of_forall hF_meas)
    hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2.differentiableAt

private lemma integral_Ioi_exp_neg_mul {a T : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Set.Ioi T, Real.exp (-a * t)) = Real.exp (-a * T) / a := by
  have hderiv : ∀ t ∈ Set.Ici T,
      HasDerivAt (fun x : ℝ => -Real.exp (-a * x) / a) (Real.exp (-a * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -a * x) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    have h2 : HasDerivAt (fun x : ℝ => -Real.exp (-a * x) / a) (-(Real.exp (-a * t) * -a) / a) t :=
      ((h1.exp).neg).div_const a
    rw [show -(Real.exp (-a * t) * -a) / a = Real.exp (-a * t) by
      rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ ha.ne']] at h2
    exact h2
  have htend : Tendsto (fun x : ℝ => -Real.exp (-a * x) / a) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -a * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
    have h2 := Real.tendsto_exp_atBot.comp h1
    simpa using (h2.neg).div_const a
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) T) htend
  rw [h]
  ring

private lemma norm_laplace_tail_le {f : ℝ → ℂ} {M T : ℝ} (hT : 0 ≤ T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M) {z : ℂ} (hz : 0 < z.re) :
    ‖(∫ t : ℝ in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) -
      (∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ)))‖ ≤
      M * Real.exp (-z.re * T) / z.re := by
  have hre : ∀ t : ℝ, (-z * (t : ℂ)).re = -z.re * t := fun t => by simp [neg_mul]
  have hint_all : IntegrableOn (fun t : ℝ => f t * Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
    refine Integrable.mono'
      (g := fun t : ℝ => M * Real.exp (-z.re * t))
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul M)
      (hf_meas.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_exp, hre]
    exact mul_le_mul_of_nonneg_right (hf_bdd t ht.le) (Real.exp_pos _).le
  have hsplit : (∫ t : ℝ in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) =
      (∫ t : ℝ in Set.Ioc (0 : ℝ) T, f t * Complex.exp (-z * (t : ℂ))) +
      (∫ t : ℝ in Set.Ioi T, f t * Complex.exp (-z * (t : ℂ))) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint_all.mono_set Set.Ioc_subset_Ioi_self)
      (hint_all.mono_set (Set.Ioi_subset_Ioi hT)), Set.Ioc_union_Ioi_eq_Ioi hT]
  rw [intervalIntegral.integral_of_le hT, hsplit, add_sub_cancel_left]
  calc
    ‖∫ t : ℝ in Set.Ioi T, f t * Complex.exp (-z * (t : ℂ))‖
      ≤ ∫ t : ℝ in Set.Ioi T, ‖f t * Complex.exp (-z * (t : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ in Set.Ioi T, M * Real.exp (-z.re * t) := by
        refine setIntegral_mono_on (hint_all.mono_set (Set.Ioi_subset_Ioi hT)).norm
          ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) T).const_mul M) measurableSet_Ioi ?_
        intro t ht
        rw [norm_mul, Complex.norm_exp, hre]
        exact mul_le_mul_of_nonneg_right (hf_bdd t (hT.trans ht.le)) (Real.exp_pos _).le
    _ = M * Real.exp (-z.re * T) / z.re := by
        rw [integral_const_mul, integral_Ioi_exp_neg_mul hz, mul_div_assoc]

private lemma norm_exp_mul_laplace_trunc_le {f : ℝ → ℂ} {M T : ℝ} (hT : 0 ≤ T)
    (hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M) {z : ℂ} (hz : z.re < 0) :
    ‖Complex.exp ((T : ℂ) * z) *
      (∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ)))‖ ≤ M / (-z.re) := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hf_bdd 0 le_rfl)
  have ha : 0 < -z.re := neg_pos.mpr hz
  have hre : ∀ t : ℝ, (-z * (t : ℂ)).re = (-z.re) * t := fun t => by simp [neg_mul]
  have h_int : (∫ t : ℝ in (0 : ℝ)..T, M * Real.exp ((-z.re) * t)) =
      M * (Real.exp ((-z.re) * T) - 1) / (-z.re) := by
    rw [intervalIntegral.integral_const_mul]
    have hderiv : ∀ t ∈ Set.uIcc 0 T,
        HasDerivAt (fun x : ℝ => Real.exp ((-z.re) * x) / (-z.re)) (Real.exp ((-z.re) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (-z.re) * x) (-z.re) t := by
        simpa using (hasDerivAt_id t).const_mul (-z.re)
      have h2 : HasDerivAt (fun x : ℝ => Real.exp ((-z.re) * x) / (-z.re))
          (Real.exp ((-z.re) * t) * (-z.re) / (-z.re)) t := (h1.exp).div_const (-z.re)
      rw [mul_div_cancel_right₀ _ ha.ne'] at h2
      exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.exp_zero]
    ring
  have hbound : ‖∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))‖ ≤
      M * Real.exp ((-z.re) * T) / (-z.re) := by
    calc
      ‖∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))‖
        ≤ ∫ t : ℝ in (0 : ℝ)..T, M * Real.exp ((-z.re) * t) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hT ?_
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          refine Filter.Eventually.of_forall fun t ht => ?_
          rw [norm_mul, Complex.norm_exp, hre]
          exact mul_le_mul_of_nonneg_right (hf_bdd t ht.1.le) (Real.exp_pos _).le
      _ = M * (Real.exp ((-z.re) * T) - 1) / (-z.re) := h_int
      _ ≤ M * Real.exp ((-z.re) * T) / (-z.re) := by
          gcongr
          linarith
  rw [norm_mul, Complex.norm_exp]
  have hreT : ((T : ℂ) * z).re = T * z.re := by simp
  rw [hreT]
  calc
    Real.exp (T * z.re) * ‖∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))‖
      ≤ Real.exp (T * z.re) * (M * Real.exp ((-z.re) * T) / (-z.re)) :=
        mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = M / (-z.re) := by
        rw [mul_div_assoc', ← mul_assoc, mul_comm (Real.exp (T * z.re)) M, mul_assoc,
          ← Real.exp_add]
        have : T * z.re + (-z.re) * T = 0 := by ring
        rw [this, Real.exp_zero, mul_one]

noncomputable def newmanK (R : ℝ) (z : ℂ) : ℂ := z⁻¹ + z / (R : ℂ) ^ 2

private lemma norm_newmanK_horiz {R x sgn : ℝ} (hR : 0 < R) (hx : |x| ≤ R)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ‖newmanK R ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 * |x| / R ^ 2 := by
  set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hz_ne : z ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [z] at him
    rcases hsgn with rfl | rfl <;> simp [hR.ne'] at him
  have hR_ne : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have hK : newmanK R z = ((x : ℂ) * ((x : ℂ) + (2 * sgn * R : ℝ) * I)) / ((R : ℂ) ^ 2 * z) := by
    unfold newmanK
    field_simp [hz_ne, hR_ne]
    simp only [z]
    push_cast
    ring_nf
    simp only [I_sq]
    have hsgnC : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn2
    linear_combination (R : ℂ) ^ 2 * (-hsgnC)
  rw [hK, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have h1 : ‖(x : ℂ) + (2 * sgn * R : ℝ) * I‖ ≤ 3 * R := by
    calc
      ‖(x : ℂ) + (2 * sgn * R : ℝ) * I‖
        ≤ ‖(x : ℂ)‖ + ‖((2 * sgn * R : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + |2 * sgn * R| := by simp [Complex.norm_real]
      _ ≤ R + 2 * R := by
          have : |2 * sgn * R| = 2 * R := by
            rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
          linarith
      _ = 3 * R := by ring
  have h2 : R ≤ ‖z‖ := by
    have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hzim : |z.im| = R := by
      simp only [z, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
    linarith
  calc
    |x| * ‖(x : ℂ) + (2 * sgn * R : ℝ) * I‖ / (R ^ 2 * ‖z‖)
      ≤ |x| * (3 * R) / (R ^ 2 * R) := by gcongr
    _ = 3 * |x| / R ^ 2 := by field_simp [hR.ne']

private lemma norm_newmanK_vert {R y sgn : ℝ} (hR : 0 < R) (hy : |y| ≤ R)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ‖newmanK R (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 3 / R := by
  set z : ℂ := ((sgn * R : ℝ) : ℂ) + (y : ℂ) * I
  have hz_ge : R ≤ ‖z‖ := by
    have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have hzre : |z.re| = R := by
      simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero]
      rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
    linarith
  have hz_le : ‖z‖ ≤ 2 * R := by
    calc
      ‖z‖ ≤ ‖((sgn * R : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = |sgn * R| + |y| := by simp [Complex.norm_real]
      _ ≤ R + R := by
          have : |sgn * R| = R := by rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
          linarith
      _ = 2 * R := by ring
  unfold newmanK
  calc
    ‖z⁻¹ + z / (R : ℂ) ^ 2‖
      ≤ ‖z⁻¹‖ + ‖z / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = ‖z‖⁻¹ + ‖z‖ / R ^ 2 := by
        rw [norm_inv, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    _ ≤ R⁻¹ + (2 * R) / R ^ 2 := by gcongr
    _ = 3 / R := by field_simp [hR.ne']; ring

private lemma newman_tauberian {f : ℝ → ℂ} {g : ℂ → ℂ} {M : ℝ} {U : Set ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M)
    (hU_open : IsOpen U)
    (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hg_diff : DifferentiableOn ℂ g U)
    (hg_eq : ∀ z : ℂ, 0 < z.re →
      g z = ∫ t : ℝ in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T, f t) atTop (𝓝 (g 0)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hf_bdd 0 le_rfl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR_pos, hR_big⟩ : ∃ R : ℝ, 0 < R ∧ 24 * M / (2 * Real.pi * R) < ε / 2 := by
    refine ⟨max 1 (48 * M / (Real.pi * ε) + 1), by positivity, ?_⟩
    have hR1 : 48 * M / (Real.pi * ε) < max 1 (48 * M / (Real.pi * ε) + 1) := by
      have : 48 * M / (Real.pi * ε) < 48 * M / (Real.pi * ε) + 1 := by linarith
      exact this.trans_le (le_max_right _ _)
    have hRpos : 0 < max 1 (48 * M / (Real.pi * ε) + 1) := by positivity
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : 0 < Real.pi * ε)).mp hR1
    nlinarith [Real.pi_pos]
  have hK_comp : IsCompact (Set.Icc (0 : ℝ) R ×ℂ Set.Icc (-R) R) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : Set.Icc (0 : ℝ) R ×ℂ Set.Icc (-R) R ⊆ U := fun z hz => hU_sub hz.1.1
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hU_open hK_sub
  set δ : ℝ := min (δ₀ / 2) R
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) hR_pos
  have hδ_le_R : δ ≤ R := min_le_right _ _
  have hrect_sub : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U := by
    intro z hz
    by_cases hre : 0 ≤ z.re
    · exact hU_sub hre
    · push Not at hre
      apply hthick
      rw [Metric.mem_thickening_iff]
      refine ⟨(0 : ℂ) + (z.im : ℂ) * I, ⟨by simp [hR_pos.le], by simpa using hz.2⟩, ?_⟩
      have hdist : dist z ((0 : ℂ) + (z.im : ℂ) * I) = |z.re| := by
        rw [dist_eq_norm]
        have hsub : z - ((0 : ℂ) + (z.im : ℂ) * I) = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      rw [hdist, abs_of_neg hre]
      have h1 : -z.re ≤ δ := by linarith [hz.1.1]
      have h2 : δ ≤ δ₀ / 2 := min_le_left _ _
      linarith
  have hKg_cont : ContinuousOn (fun z => newmanK R z * g z)
      ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) := by
    have hK_cont : ContinuousOn (newmanK R) ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) :=
      (continuousOn_inv₀.mono fun z hz => hz.2).add (continuousOn_id.div_const _)
    exact hK_cont.mul ((hg_diff.mono hrect_sub).continuousOn.mono Set.sdiff_subset)
  have h_top_bdd : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x ∈ Set.Icc (-δ) 0,
      ‖newmanK R ((x : ℂ) + (R : ℂ) * I) * g ((x : ℂ) + (R : ℂ) * I)‖ ≤ C₁ := by
    have hc : ContinuousOn (fun x : ℝ => newmanK R ((x : ℂ) + (R : ℂ) * I) * g ((x : ℂ) + (R : ℂ) * I))
        (Set.Icc (-δ) 0) := by
      refine hKg_cont.comp (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (R : ℂ) * I)).continuousOn ?_
      intro x hx
      refine ⟨⟨⟨by simpa using hx.1, by simp; linarith [hx.2, hR_pos]⟩, by simp [hR_pos.le]⟩, ?_⟩
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  have h_bot_bdd : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x ∈ Set.Icc (-δ) 0,
      ‖newmanK R ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ C₂ := by
    have hc : ContinuousOn (fun x : ℝ => newmanK R ((x : ℂ) + ((-R : ℝ) : ℂ) * I) *
        g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc (-δ) 0) := by
      refine hKg_cont.comp (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + ((-R : ℝ) : ℂ) * I)).continuousOn ?_
      intro x hx
      refine ⟨⟨⟨by simpa using hx.1, by simp; linarith [hx.2, hR_pos]⟩, by simp [hR_pos.le]⟩, ?_⟩
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  have h_left_bdd : ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ y ∈ Set.Icc (-R) R,
      ‖newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I) * g (((-δ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ C₃ := by
    have hc : ContinuousOn (fun y : ℝ => newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I) *
        g (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
      refine hKg_cont.comp (by fun_prop : Continuous (fun y : ℝ => ((-δ : ℝ) : ℂ) + (y : ℂ) * I)).continuousOn ?_
      intro y hy
      refine ⟨⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩, ?_⟩
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩
  obtain ⟨C₁, hC₁, hC₁_le⟩ := h_top_bdd
  obtain ⟨C₂, hC₂, hC₂_le⟩ := h_bot_bdd
  obtain ⟨C₃, hC₃, hC₃_le⟩ := h_left_bdd
  have hG3_tend : Tendsto (fun T : ℝ => ((C₁ + C₂) / T + 2 * R * C₃ * Real.exp (-T * δ)) / (2 * Real.pi))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => (C₁ + C₂) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun T : ℝ => 2 * R * C₃ * Real.exp (-T * δ)) atTop (𝓝 0) := by
      have ha : Tendsto (fun T : ℝ => -T * δ) atTop atBot := by
        have hrew : (fun T : ℝ => -T * δ) = (fun T : ℝ => (-δ) * T) := by ext T; ring
        rw [hrew]
        exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ_pos) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp ha).const_mul (2 * R * C₃)
    simpa using (h1.add h2).div_const (2 * Real.pi)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hG3_tend.eventually (gt_mem_nhds (half_pos hε))] with T hT_pos hT_err
  set gT : ℂ → ℂ := fun z => ∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))
  have hgT_diff : Differentiable ℂ gT := differentiable_laplace_trunc hT_pos.le hf_meas hf_bdd
  have hgT0 : gT 0 = ∫ t : ℝ in (0 : ℝ)..T, f t := by simp [gT]
  rw [dist_comm, dist_eq_norm, ← hgT0]
  let h : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / (R : ℂ) ^ 2) * (g z - gT z)
  have hh_diff : DifferentiableOn ℂ h U := by
    refine (((Differentiable.cexp (differentiable_id.const_mul (T : ℂ))).mul
      (differentiable_const 1 |>.add ((differentiable_pow 2).div_const ((R : ℂ) ^ 2)))).differentiableOn).mul
      (hg_diff.sub hgT_diff.differentiableOn)
  have hh0 : h 0 = g 0 - gT 0 := by simp [h]
  let F : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * newmanK R z * (g z - gT z)
  let H : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * newmanK R z * g z
  let HT : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * newmanK R z * gT z
  have hF_eq_hdiv : ∀ z : ℂ, z ≠ 0 → h z / z = F z := by
    intro z hz
    simp only [h, F, newmanK]
    field_simp [hz, ofReal_ne_zero.mpr hR_pos.ne']
  have hF_sub : ∀ z : ℂ, F z = H z - HT z := fun z => by simp only [F, H, HT]; ring
  have hcauchy : 2 * (Real.pi : ℂ) * I * (g 0 - gT 0) = rectB F (-δ) R (-R) R := by
    rw [← hh0, ← rectB_cauchy_zero hδ_pos hR_pos hU_open hrect_sub hh_diff]
    unfold rectB
    congr 1; congr 1; congr 1
    · exact intervalIntegral.integral_congr fun x _ => hF_eq_hdiv _ (fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith)
    · exact intervalIntegral.integral_congr fun x _ => hF_eq_hdiv _ (fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith)
    · congr 1; exact intervalIntegral.integral_congr fun y _ => hF_eq_hdiv _ (fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith)
    · congr 1; exact intervalIntegral.integral_congr fun y _ => hF_eq_hdiv _ (fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith)
  have hHT_R2 : rectB HT (-R) (-δ) (-R) R = 0 := by
    refine rectB_eq_zero_of_diff (by linarith) (by linarith) ?_
    have hK_diff : DifferentiableOn ℂ (newmanK R) (Set.Icc (-R) (-δ) ×ℂ Set.Icc (-R) R) := by
      refine DifferentiableOn.add (differentiableOn_inv.mono fun z hz h0 => ?_)
        (differentiable_id.div_const _).differentiableOn
      have hre := hz.1.2
      rw [h0] at hre
      simp at hre
      linarith
    exact (((Differentiable.cexp (differentiable_id.const_mul (T : ℂ))).differentiableOn).mul
      hK_diff).mul hgT_diff.differentiableOn
  have hint_H_horiz : ∀ y : ℝ, y = -R ∨ y = R →
      IntervalIntegrable (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * I)) volume (-δ) 0 := by
    intro y hy
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h0 => by
      have := congrArg Complex.im h0; simp at this; rcases hy with rfl | rfl <;> linarith
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    have hc1 : ContinuousOn (fun x : ℝ => Complex.exp ((T : ℂ) * ((x : ℂ) + (y : ℂ) * I)))
        (Set.Icc (-δ) 0) := by fun_prop
    have hc2 : ContinuousOn (fun x : ℝ => newmanK R ((x : ℂ) + (y : ℂ) * I) *
        g ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-δ) 0) := by
      refine hKg_cont.comp (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I)).continuousOn ?_
      intro x hx
      refine ⟨⟨⟨by simpa using hx.1, by simp; linarith [hx.2, hR_pos]⟩, ?_⟩, hne x⟩
      rcases hy with rfl | rfl <;> simp [hR_pos.le]
    have hprod : ContinuousOn (fun x : ℝ => Complex.exp ((T : ℂ) * ((x : ℂ) + (y : ℂ) * I)) *
        (newmanK R ((x : ℂ) + (y : ℂ) * I) * g ((x : ℂ) + (y : ℂ) * I))) (Set.Icc (-δ) 0) :=
      hc1.mul hc2
    exact hprod.congr fun x _ => by simp only [H]; ring
  have hint_HT_horiz : ∀ y : ℝ, y = -R ∨ y = R → ∀ a b : ℝ,
      IntervalIntegrable (fun x : ℝ => HT ((x : ℂ) + (y : ℂ) * I)) volume a b := by
    intro y hy a b
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h0 => by
      have := congrArg Complex.im h0; simp at this; rcases hy with rfl | rfl <;> linarith
    refine Continuous.intervalIntegrable ?_ a b
    have hK_c : Continuous (fun x : ℝ => newmanK R ((x : ℂ) + (y : ℂ) * I)) :=
      (Continuous.inv₀ (by fun_prop) hne).add
        ((by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I)).div_const _)
    exact (((Complex.continuous_exp.comp (continuous_const.mul (by fun_prop))).mul hK_c).mul
      (hgT_diff.continuous.comp (by fun_prop)))
  have hint_F_horiz : ∀ y : ℝ, y = -R ∨ y = R → ∀ a b : ℝ, -δ ≤ a → a ≤ b → b ≤ R →
      IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * I)) volume a b := by
    intro y hy a b ha hab hb
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h0 => by
      have := congrArg Complex.im h0; simp at this; rcases hy with rfl | rfl <;> linarith
    refine ContinuousOn.intervalIntegrable ?_
    have hcF : ContinuousOn F ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) := by
      have hc1 : ContinuousOn (fun z => Complex.exp ((T : ℂ) * z))
          ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) := by fun_prop
      have hc2 : ContinuousOn (newmanK R) ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) :=
        (continuousOn_inv₀.mono fun z hz => hz.2).add (continuousOn_id.div_const _)
      have hc3 : ContinuousOn (fun z => g z - gT z) ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) :=
        ((hg_diff.mono hrect_sub).continuousOn.sub hgT_diff.continuous.continuousOn).mono Set.sdiff_subset
      exact (hc1.mul hc2).mul hc3
    refine hcF.comp (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I)).continuousOn ?_
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    refine ⟨⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, ?_⟩, hne x⟩
    rcases hy with rfl | rfl <;> simp [hR_pos.le]
  have hint_H_left : IntervalIntegrable (fun y : ℝ => H (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) volume (-R) R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    have hc1 : ContinuousOn (fun y : ℝ => Complex.exp ((T : ℂ) * (((-δ : ℝ) : ℂ) + (y : ℂ) * I)))
        (Set.Icc (-R) R) := by fun_prop
    have hc2 : ContinuousOn (fun y : ℝ => newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I) *
        g (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
      refine hKg_cont.comp (by fun_prop : Continuous (fun y : ℝ => ((-δ : ℝ) : ℂ) + (y : ℂ) * I)).continuousOn ?_
      intro y hy
      refine ⟨⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩, ?_⟩
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hprod : ContinuousOn (fun y : ℝ => Complex.exp ((T : ℂ) * (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) *
        (newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I) * g (((-δ : ℝ) : ℂ) + (y : ℂ) * I))) (Set.Icc (-R) R) :=
      hc1.mul hc2
    exact hprod.congr fun y _ => by simp only [H]; ring
  have hint_HT_left : IntervalIntegrable (fun y : ℝ => HT (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) volume (-R) R := by
    refine Continuous.intervalIntegrable ?_ (-R) R
    have hne : ∀ y : ℝ, ((-δ : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := fun y h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have hK_c : Continuous (fun y : ℝ => newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) :=
      (Continuous.inv₀ (by fun_prop) hne).add
        ((by fun_prop : Continuous (fun y : ℝ => ((-δ : ℝ) : ℂ) + (y : ℂ) * I)).div_const _)
    exact (((Complex.continuous_exp.comp (continuous_const.mul (by fun_prop))).mul hK_c).mul
      (hgT_diff.continuous.comp (by fun_prop)))
  let I1b : ℂ := ∫ x : ℝ in (0 : ℝ)..R, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)
  let I1t : ℂ := ∫ x : ℝ in (0 : ℝ)..R, F ((x : ℂ) + (R : ℂ) * I)
  let I1r : ℂ := I * (∫ y : ℝ in (-R)..R, F ((R : ℂ) + (y : ℂ) * I))
  let I2b : ℂ := ∫ x : ℝ in (-R)..(0 : ℝ), HT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)
  let I2t : ℂ := ∫ x : ℝ in (-R)..(0 : ℝ), HT ((x : ℂ) + (R : ℂ) * I)
  let I2l : ℂ := I * (∫ y : ℝ in (-R)..R, HT (((-R : ℝ) : ℂ) + (y : ℂ) * I))
  let I3b : ℂ := ∫ x : ℝ in (-δ)..(0 : ℝ), H ((x : ℂ) + ((-R : ℝ) : ℂ) * I)
  let I3t : ℂ := ∫ x : ℝ in (-δ)..(0 : ℝ), H ((x : ℂ) + (R : ℂ) * I)
  let I3l : ℂ := I * (∫ y : ℝ in (-R)..R, H (((-δ : ℝ) : ℂ) + (y : ℂ) * I))
  have hdecomp : 2 * (Real.pi : ℂ) * I * (g 0 - gT 0) =
      (I1b - I1t + I1r) + (-I2b + I2t + I2l) + (I3b - I3t - I3l) := by
    have hcomb : 2 * (Real.pi : ℂ) * I * (g 0 - gT 0) =
        rectB F (-δ) R (-R) R - rectB HT (-R) (-δ) (-R) R := by
      rw [hcauchy, hHT_R2, sub_zero]
    rw [hcomb]
    unfold rectB
    have hFb := (intervalIntegral.integral_add_adjacent_intervals
      (hint_F_horiz (-R) (Or.inl rfl) (-δ) 0 le_rfl (by linarith) hR_pos.le)
      (hint_F_horiz (-R) (Or.inl rfl) 0 R (by linarith) hR_pos.le le_rfl)).symm
    have hFt := (intervalIntegral.integral_add_adjacent_intervals
      (hint_F_horiz R (Or.inr rfl) (-δ) 0 le_rfl (by linarith) hR_pos.le)
      (hint_F_horiz R (Or.inr rfl) 0 R (by linarith) hR_pos.le le_rfl)).symm
    rw [hFb, hFt]
    have hF_bot_mid : (∫ x : ℝ in (-δ)..(0 : ℝ), F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) =
        I3b - (∫ x : ℝ in (-δ)..(0 : ℝ), HT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) := by
      simp_rw [hF_sub]
      exact intervalIntegral.integral_sub (hint_H_horiz (-R) (Or.inl rfl))
        (hint_HT_horiz (-R) (Or.inl rfl) (-δ) 0)
    have hF_top_mid : (∫ x : ℝ in (-δ)..(0 : ℝ), F ((x : ℂ) + (R : ℂ) * I)) =
        I3t - (∫ x : ℝ in (-δ)..(0 : ℝ), HT ((x : ℂ) + (R : ℂ) * I)) := by
      simp_rw [hF_sub]
      exact intervalIntegral.integral_sub (hint_H_horiz R (Or.inr rfl))
        (hint_HT_horiz R (Or.inr rfl) (-δ) 0)
    have hF_left_mid : (∫ y : ℝ in (-R)..R, F (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) =
        (∫ y : ℝ in (-R)..R, H (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-R)..R, HT (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) := by
      simp_rw [hF_sub]
      exact intervalIntegral.integral_sub hint_H_left hint_HT_left
    have hHT_bot : (∫ x : ℝ in (-R)..(-δ), HT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
        (∫ x : ℝ in (-δ)..(0 : ℝ), HT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) = I2b :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint_HT_horiz (-R) (Or.inl rfl) (-R) (-δ))
        (hint_HT_horiz (-R) (Or.inl rfl) (-δ) 0)
    have hHT_top : (∫ x : ℝ in (-R)..(-δ), HT ((x : ℂ) + (R : ℂ) * I)) +
        (∫ x : ℝ in (-δ)..(0 : ℝ), HT ((x : ℂ) + (R : ℂ) * I)) = I2t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint_HT_horiz R (Or.inr rfl) (-R) (-δ))
        (hint_HT_horiz R (Or.inr rfl) (-δ) 0)
    rw [hF_bot_mid, hF_top_mid, hF_left_mid]
    dsimp only [I1b, I1t, I1r, I2l, I3l]
    linear_combination -hHT_bot + hHT_top
  have hF_point_horiz : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → ∀ x ∈ Set.uIoc (0 : ℝ) R,
      ‖F ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
    intro sgn hsgn x hx
    rw [Set.uIoc_of_le hR_pos.le] at hx
    set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I
    have hzre : z.re = x := by simp [z]
    have hxpos : 0 < x := hx.1
    have hK := norm_newmanK_horiz hR_pos (by rw [abs_of_pos hxpos]; exact hx.2) hsgn
    have htail : ‖g z - gT z‖ ≤ M * Real.exp (-x * T) / x := by
      rw [hg_eq z (by linarith [hzre])]
      simpa [hzre, gT] using norm_laplace_tail_le hT_pos.le hf_meas hf_bdd (z := z) (by linarith [hzre])
    have hexp : ‖Complex.exp ((T : ℂ) * z)‖ = Real.exp (T * x) := by
      rw [Complex.norm_exp]; simp [z]
    simp only [F, norm_mul, hexp]
    rw [abs_of_pos hxpos] at hK
    calc
      Real.exp (T * x) * ‖newmanK R z‖ * ‖g z - gT z‖
        ≤ Real.exp (T * x) * (3 * x / R ^ 2) * (M * Real.exp (-x * T) / x) := by gcongr
      _ = 3 * M / R ^ 2 := by
          rw [show -x * T = -(T * x) by ring, Real.exp_neg]
          have hexp_ne : Real.exp (T * x) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hxpos.ne', hR_pos.ne', hexp_ne]
  have hG1_bot : ‖I1b‖ ≤ 3 * M / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (a := 0) (b := R) (C := 3 * M / R ^ 2)
      (fun x hx => by
        have h1 := hF_point_horiz (-1) (Or.inr rfl) x hx
        simpa [neg_one_mul] using h1)
    rw [sub_zero, abs_of_pos hR_pos] at h
    exact h.trans_eq (by field_simp [hR_pos.ne'])
  have hG1_top : ‖I1t‖ ≤ 3 * M / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => F ((x : ℂ) + (R : ℂ) * I)) (a := 0) (b := R) (C := 3 * M / R ^ 2)
      (fun x hx => by
        have h1 := hF_point_horiz 1 (Or.inl rfl) x hx
        simpa [one_mul] using h1)
    rw [sub_zero, abs_of_pos hR_pos] at h
    exact h.trans_eq (by field_simp [hR_pos.ne'])
  have hG1_right : ‖I1r‖ ≤ 6 * M / R := by
    dsimp only [I1r]
    rw [norm_mul, norm_I, one_mul]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => F ((R : ℂ) + (y : ℂ) * I)) (a := -R) (b := R) (C := 3 * M / R ^ 2)
      (fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        set z : ℂ := (R : ℂ) + (y : ℂ) * I
        have hzre : z.re = R := by simp [z]
        have hyabs : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2⟩
        have hK := norm_newmanK_vert hR_pos hyabs (Or.inl rfl)
        simp only [one_mul] at hK
        have htail : ‖g z - gT z‖ ≤ M * Real.exp (-R * T) / R := by
          rw [hg_eq z (by linarith [hzre])]
          simpa [hzre, gT] using norm_laplace_tail_le hT_pos.le hf_meas hf_bdd (z := z) (by linarith [hzre])
        have hexp : ‖Complex.exp ((T : ℂ) * z)‖ = Real.exp (T * R) := by
          rw [Complex.norm_exp]; simp [z]
        simp only [F, norm_mul, hexp]
        calc
          Real.exp (T * R) * ‖newmanK R z‖ * ‖g z - gT z‖
            ≤ Real.exp (T * R) * (3 / R) * (M * Real.exp (-R * T) / R) := by gcongr
          _ = 3 * M / R ^ 2 := by
              rw [show -R * T = -(T * R) by ring, Real.exp_neg]
              have hexp_ne : Real.exp (T * R) ≠ 0 := (Real.exp_pos _).ne'
              field_simp [hR_pos.ne', hexp_ne])
    have hlen : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [hlen] at h
    exact h.trans_eq (by field_simp [hR_pos.ne']; ring)
  have hHT_point_horiz : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → ∀ x ∈ Set.uIoc (-R) (0 : ℝ),
      ‖HT ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
    intro sgn hsgn x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I
    rcases eq_or_lt_of_le hx.2 with rfl | hxneg
    · have hK0 : newmanK R z = 0 := by
        have hK := norm_newmanK_horiz hR_pos (x := 0) (by simp [hR_pos.le]) hsgn
        simp only [abs_zero, mul_zero, zero_div] at hK
        exact norm_le_zero_iff.mp hK
      simp only [HT, hK0, mul_zero, zero_mul, norm_zero]
      positivity
    · have hnx : 0 < -x := neg_pos.mpr hxneg
      have hzre : z.re = x := by simp [z]
      have hxabs : |x| = -x := abs_of_neg hxneg
      have hK := norm_newmanK_horiz hR_pos (by rw [hxabs]; linarith [hx.1]) hsgn
      rw [hxabs] at hK
      have htr := norm_exp_mul_laplace_trunc_le hT_pos.le hf_bdd (z := z) (by linarith [hzre])
      rw [hzre] at htr
      have hrew : HT z = newmanK R z * (Complex.exp ((T : ℂ) * z) * gT z) := by
        simp only [HT]; ring
      rw [hrew, norm_mul]
      calc
        ‖newmanK R z‖ * ‖Complex.exp ((T : ℂ) * z) * gT z‖
          ≤ (3 * (-x) / R ^ 2) * (M / (-x)) :=
            mul_le_mul hK htr (norm_nonneg _) (by positivity)
        _ = 3 * M / R ^ 2 := by
            field_simp [hxneg.ne, hR_pos.ne']
  have hG2_bot : ‖I2b‖ ≤ 3 * M / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => HT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (a := -R) (b := 0) (C := 3 * M / R ^ 2)
      (fun x hx => by
        have h1 := hHT_point_horiz (-1) (Or.inr rfl) x hx
        simpa [neg_one_mul] using h1)
    rw [sub_neg_eq_add, zero_add, abs_of_pos hR_pos] at h
    exact h.trans_eq (by field_simp [hR_pos.ne'])
  have hG2_top : ‖I2t‖ ≤ 3 * M / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => HT ((x : ℂ) + (R : ℂ) * I)) (a := -R) (b := 0) (C := 3 * M / R ^ 2)
      (fun x hx => by
        have h1 := hHT_point_horiz 1 (Or.inl rfl) x hx
        simpa [one_mul] using h1)
    rw [sub_neg_eq_add, zero_add, abs_of_pos hR_pos] at h
    exact h.trans_eq (by field_simp [hR_pos.ne'])
  have hG2_left : ‖I2l‖ ≤ 6 * M / R := by
    dsimp only [I2l]
    rw [norm_mul, norm_I, one_mul]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => HT (((-R : ℝ) : ℂ) + (y : ℂ) * I)) (a := -R) (b := R) (C := 3 * M / R ^ 2)
      (fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        set z : ℂ := ((-R : ℝ) : ℂ) + (y : ℂ) * I
        have hzre : z.re = -R := by simp [z]
        have hyabs : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2⟩
        have hK := norm_newmanK_vert hR_pos hyabs (Or.inr rfl)
        simp only [neg_one_mul] at hK
        have htr := norm_exp_mul_laplace_trunc_le hT_pos.le hf_bdd (z := z) (by linarith [hzre])
        rw [hzre, neg_neg] at htr
        have hrew : HT z = newmanK R z * (Complex.exp ((T : ℂ) * z) * gT z) := by
          simp only [HT]; ring
        rw [hrew, norm_mul]
        calc
          ‖newmanK R z‖ * ‖Complex.exp ((T : ℂ) * z) * gT z‖
            ≤ (3 / R) * (M / R) := by gcongr
          _ = 3 * M / R ^ 2 := by field_simp [hR_pos.ne'])
    have hlen : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [hlen] at h
    exact h.trans_eq (by field_simp [hR_pos.ne']; ring)
  have h_exp_int : (∫ x : ℝ in (-δ)..(0 : ℝ), Real.exp (T * x)) ≤ 1 / T := by
    have hderiv : ∀ x ∈ Set.uIcc (-δ) 0,
        HasDerivAt (fun t : ℝ => Real.exp (T * t) / T) (Real.exp (T * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => T * t) T x := by
        simpa using (hasDerivAt_id x).const_mul T
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (T * t) / T) (Real.exp (T * x) * T / T) x :=
        (h1.exp).div_const T
      rw [mul_div_cancel_right₀ _ hT_pos.ne'] at h2
      exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.exp_zero]
    have : 0 ≤ Real.exp (T * -δ) / T := by positivity
    linarith
  have hG3_bot : ‖I3b‖ ≤ C₂ / T := by
    dsimp only [I3b]
    calc
      ‖∫ x : ℝ in (-δ)..(0 : ℝ), H ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖
        ≤ ∫ x : ℝ in (-δ)..(0 : ℝ), C₂ * Real.exp (T * x) := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          refine Filter.Eventually.of_forall fun x hx => ?_
          have hrew : H ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
              Complex.exp ((T : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) *
              (newmanK R ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) := by
            simp only [H]; ring
          rw [hrew, norm_mul, Complex.norm_exp]
          have hre : ((T : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * I)).re = T * x := by simp
          rw [hre, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC₂_le x ⟨hx.1.le, hx.2⟩) (Real.exp_pos _).le
      _ = C₂ * ∫ x : ℝ in (-δ)..(0 : ℝ), Real.exp (T * x) := intervalIntegral.integral_const_mul _ _
      _ ≤ C₂ * (1 / T) := mul_le_mul_of_nonneg_left h_exp_int hC₂
      _ = C₂ / T := by ring
  have hG3_top : ‖I3t‖ ≤ C₁ / T := by
    dsimp only [I3t]
    calc
      ‖∫ x : ℝ in (-δ)..(0 : ℝ), H ((x : ℂ) + (R : ℂ) * I)‖
        ≤ ∫ x : ℝ in (-δ)..(0 : ℝ), C₁ * Real.exp (T * x) := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          refine Filter.Eventually.of_forall fun x hx => ?_
          have hrew : H ((x : ℂ) + (R : ℂ) * I) =
              Complex.exp ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I)) *
              (newmanK R ((x : ℂ) + (R : ℂ) * I) * g ((x : ℂ) + (R : ℂ) * I)) := by
            simp only [H]; ring
          rw [hrew, norm_mul, Complex.norm_exp]
          have hre : ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I)).re = T * x := by simp
          rw [hre, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC₁_le x ⟨hx.1.le, hx.2⟩) (Real.exp_pos _).le
      _ = C₁ * ∫ x : ℝ in (-δ)..(0 : ℝ), Real.exp (T * x) := intervalIntegral.integral_const_mul _ _
      _ ≤ C₁ * (1 / T) := mul_le_mul_of_nonneg_left h_exp_int hC₁
      _ = C₁ / T := by ring
  have hG3_left : ‖I3l‖ ≤ 2 * R * C₃ * Real.exp (-T * δ) := by
    dsimp only [I3l]
    rw [norm_mul, norm_I, one_mul]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => H (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (a := -R) (b := R)
      (C := C₃ * Real.exp (-T * δ)) (fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        have hrew : H (((-δ : ℝ) : ℂ) + (y : ℂ) * I) =
            Complex.exp ((T : ℂ) * (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) *
            (newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I) * g (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) := by
          simp only [H]; ring
        rw [hrew, norm_mul, Complex.norm_exp]
        have hre : ((T : ℂ) * (((-δ : ℝ) : ℂ) + (y : ℂ) * I)).re = -T * δ := by simp
        rw [hre, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC₃_le y ⟨hy.1.le, hy.2⟩) (Real.exp_pos _).le)
    have hlen : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [hlen] at h
    linarith
  have hnorm_lhs : ‖2 * (Real.pi : ℂ) * I * (g 0 - gT 0)‖ = 2 * Real.pi * ‖g 0 - gT 0‖ := by
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  have htotal : 2 * Real.pi * ‖g 0 - gT 0‖ ≤
      24 * M / R + ((C₁ + C₂) / T + 2 * R * C₃ * Real.exp (-T * δ)) := by
    rw [← hnorm_lhs, hdecomp]
    have htri1 := norm_add_le ((I1b - I1t + I1r) + (-I2b + I2t + I2l)) (I3b - I3t - I3l)
    have htri2 := norm_add_le (I1b - I1t + I1r) (-I2b + I2t + I2l)
    have hsum12 : 3 * M / R + 3 * M / R + 6 * M / R = 12 * M / R := by ring
    have hsum24 : 12 * M / R + 12 * M / R = 24 * M / R := by ring
    have hg1 : ‖I1b - I1t + I1r‖ ≤ 12 * M / R := by
      have ha := norm_add_le (I1b - I1t) I1r
      have hb := norm_sub_le I1b I1t
      linarith
    have hg2 : ‖-I2b + I2t + I2l‖ ≤ 12 * M / R := by
      have ha := norm_add_le (-I2b + I2t) I2l
      have hb := norm_add_le (-I2b) I2t
      rw [norm_neg] at hb
      linarith
    have hg3 : ‖I3b - I3t - I3l‖ ≤ (C₁ + C₂) / T + 2 * R * C₃ * Real.exp (-T * δ) := by
      have ha := norm_sub_le (I3b - I3t) I3l
      have hb := norm_sub_le I3b I3t
      rw [add_div]
      linarith
    linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdiv : ‖g 0 - gT 0‖ ≤ 24 * M / (2 * Real.pi * R) +
      ((C₁ + C₂) / T + 2 * R * C₃ * Real.exp (-T * δ)) / (2 * Real.pi) := by
    have h1 := (div_le_div_iff_of_pos_right hpi).mpr htotal
    rw [mul_div_cancel_left₀ _ hpi.ne', add_div, div_div, mul_comm R (2 * Real.pi)] at h1
    exact h1
  linarith

private lemma tendsto_div_self_of_monotone_of_integral_tendsto {A : ℝ → ℝ} {L : ℝ}
    (hA_mono : ∀ ⦃x y : ℝ⦄, 1 ≤ x → x ≤ y → A x ≤ A y)
    (hA_int : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t : ℝ => A (Real.exp t) / Real.exp t - 1) volume 0 T)
    (hL : Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T, (A (Real.exp t) / Real.exp t - 1))
      atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => A x / x) atTop (𝓝 1) := by
  let F : ℝ → ℝ := fun T => ∫ t : ℝ in (0 : ℝ)..T, (A (Real.exp t) / Real.exp t - 1)
  have hF_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      F b - F a = ∫ t : ℝ in a..b, (A (Real.exp t) / Real.exp t - 1) := by
    intro a b ha hab
    have hint_ab : IntervalIntegrable (fun t : ℝ => A (Real.exp t) / Real.exp t - 1) volume a b := by
      refine (hA_int b (ha.trans hab)).mono_set ?_
      rw [Set.uIcc_of_le (ha.trans hab), Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc_left ha
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hA_int a ha) hint_ab
    dsimp only [F]
    linarith
  have hint_exp_sub : ∀ (r a b : ℝ),
      (∫ s : ℝ in a..b, (r * Real.exp (a - s) - 1)) =
      r * (1 - Real.exp (a - b)) - (b - a) := by
    intro r a b
    have hderiv : ∀ s ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => -r * Real.exp (a - t) - t) (r * Real.exp (a - s) - 1) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ => a - t) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub a
      have h2 : HasDerivAt (fun t : ℝ => -r * Real.exp (a - t) - t)
          (-r * (Real.exp (a - s) * -1) - 1) s := ((h1.exp).const_mul (-r)).sub (hasDerivAt_id s)
      rw [show -r * (Real.exp (a - s) * -1) - 1 = r * Real.exp (a - s) - 1 by ring] at h2
      exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [sub_self, Real.exp_zero, mul_one]
    ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have h_upper : ∀ᶠ x : ℝ in atTop, A x / x < 1 + δ := by
    set r : ℝ := 1 + δ
    have hr_gt1 : 1 < r := by linarith
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt1
    set c : ℝ := (r - 1) - Real.log r
    have hc_pos : 0 < c := by
      have := Real.log_lt_sub_one_of_pos (by linarith : 0 < r) hr_gt1.ne'
      linarith
    have hdiff_tend : Tendsto (fun t : ℝ => F (t + Real.log r) - F t) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => F (t + Real.log r)) atTop (𝓝 L) :=
        hL.comp (tendsto_atTop_add_const_right atTop (Real.log r) tendsto_id)
      simpa using h1.sub hL
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hdiff_tend.eventually (gt_mem_nhds hc_pos))
    refine eventually_atTop.mpr ⟨Real.exp (max T₀ 0), fun x hx => ?_⟩
    have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx
    set t : ℝ := Real.log x
    have ht_ge_T0 : T₀ ≤ t := by
      have h1 : Real.log (Real.exp (max T₀ 0)) ≤ t := Real.log_le_log (Real.exp_pos _) hx
      rw [Real.log_exp] at h1
      exact (le_max_left T₀ 0).trans h1
    have ht_nonneg : 0 ≤ t := by
      have h1 : Real.log (Real.exp (max T₀ 0)) ≤ t := Real.log_le_log (Real.exp_pos _) hx
      rw [Real.log_exp] at h1
      exact (le_max_right T₀ 0).trans h1
    have hexpt : Real.exp t = x := Real.exp_log hx_pos
    by_contra hnot
    push Not at hnot
    have hAt : r * Real.exp t ≤ A (Real.exp t) := by
      rw [hexpt]
      exact (le_div_iff₀ hx_pos).mp hnot
    have hint_ab : IntervalIntegrable (fun s : ℝ => A (Real.exp s) / Real.exp s - 1)
        volume t (t + Real.log r) := by
      refine (hA_int (t + Real.log r) (by linarith)).mono_set ?_
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_left ht_nonneg
    have hmono_int : (∫ s : ℝ in t..(t + Real.log r), (r * Real.exp (t - s) - 1)) ≤
        ∫ s : ℝ in t..(t + Real.log r), (A (Real.exp s) / Real.exp s - 1) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (Continuous.intervalIntegrable (by fun_prop) _ _) hint_ab fun s hs => ?_
      have h1_le_et : 1 ≤ Real.exp t := Real.one_le_exp ht_nonneg
      have het_le_es : Real.exp t ≤ Real.exp s := Real.exp_le_exp.mpr hs.1
      have hAs : r * Real.exp t ≤ A (Real.exp s) := hAt.trans (hA_mono h1_le_et het_le_es)
      have hdiv : r * Real.exp (t - s) ≤ A (Real.exp s) / Real.exp s := by
        rw [Real.exp_sub, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hAs (Real.exp_pos s).le
      linarith
    rw [← hF_sub ht_nonneg (by linarith), hint_exp_sub] at hmono_int
    have hr_eval : r * (1 - Real.exp (t - (t + Real.log r))) - (t + Real.log r - t) = c := by
      rw [show t - (t + Real.log r) = -Real.log r by ring, Real.exp_neg,
        Real.exp_log (by linarith : 0 < r)]
      field_simp [(by linarith : r ≠ 0)]
      dsimp only [c]
      ring
    rw [hr_eval] at hmono_int
    linarith [hT₀ t ht_ge_T0]
  have h_lower : ∀ᶠ x : ℝ in atTop, 1 - δ < A x / x := by
    set μ : ℝ := 1 - δ
    have hμ_pos : 0 < μ := by linarith
    have hμ_lt1 : μ < 1 := by linarith
    set hstep : ℝ := -Real.log μ
    have hh_pos : 0 < hstep := neg_pos.mpr (Real.log_neg hμ_pos hμ_lt1)
    set c' : ℝ := (μ - 1) - Real.log μ
    have hc'_pos : 0 < c' := by
      have := Real.log_lt_sub_one_of_pos hμ_pos hμ_lt1.ne
      linarith
    have hdiff_tend : Tendsto (fun t : ℝ => F t - F (t - hstep)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => F (t - hstep)) atTop (𝓝 L) :=
        hL.comp (tendsto_atTop_add_const_right atTop (-hstep) tendsto_id)
      simpa using hL.sub h1
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hdiff_tend.eventually (lt_mem_nhds (neg_lt_zero.mpr hc'_pos)))
    refine eventually_atTop.mpr ⟨Real.exp (max T₀ hstep), fun x hx => ?_⟩
    have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx
    set t : ℝ := Real.log x
    have ht_ge_T0 : T₀ ≤ t := by
      have h1 : Real.log (Real.exp (max T₀ hstep)) ≤ t := Real.log_le_log (Real.exp_pos _) hx
      rw [Real.log_exp] at h1
      exact (le_max_left T₀ hstep).trans h1
    have ht_ge_h : hstep ≤ t := by
      have h1 : Real.log (Real.exp (max T₀ hstep)) ≤ t := Real.log_le_log (Real.exp_pos _) hx
      rw [Real.log_exp] at h1
      exact (le_max_right T₀ hstep).trans h1
    have hexpt : Real.exp t = x := Real.exp_log hx_pos
    by_contra hnot
    push Not at hnot
    have hAt : A (Real.exp t) ≤ μ * Real.exp t := by
      rw [hexpt]
      exact (div_le_iff₀ hx_pos).mp hnot
    have hint_ab : IntervalIntegrable (fun s : ℝ => A (Real.exp s) / Real.exp s - 1)
        volume (t - hstep) t := by
      refine (hA_int t (by linarith)).mono_set ?_
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_left (by linarith)
    have hmono_int : (∫ s : ℝ in (t - hstep)..t, (A (Real.exp s) / Real.exp s - 1)) ≤
        ∫ s : ℝ in (t - hstep)..t, (μ * Real.exp (t - s) - 1) := by
      refine intervalIntegral.integral_mono_on (by linarith) hint_ab
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
      have h1_le_es : 1 ≤ Real.exp s := Real.one_le_exp (by linarith [hs.1])
      have hes_le_et : Real.exp s ≤ Real.exp t := Real.exp_le_exp.mpr hs.2
      have hAs : A (Real.exp s) ≤ μ * Real.exp t := (hA_mono h1_le_es hes_le_et).trans hAt
      have hdiv : A (Real.exp s) / Real.exp s ≤ μ * Real.exp (t - s) := by
        rw [Real.exp_sub, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hAs (Real.exp_pos s).le
      linarith
    have h_eval_lower : (∫ s : ℝ in (t - hstep)..t, (μ * Real.exp (t - s) - 1)) = -c' := by
      have hderiv : ∀ s ∈ Set.uIcc (t - hstep) t,
          HasDerivAt (fun u : ℝ => -μ * Real.exp (t - u) - u) (μ * Real.exp (t - s) - 1) s := by
        intro s _
        have h1 : HasDerivAt (fun u : ℝ => t - u) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub t
        have h2 : HasDerivAt (fun u : ℝ => -μ * Real.exp (t - u) - u)
            (-μ * (Real.exp (t - s) * -1) - 1) s := ((h1.exp).const_mul (-μ)).sub (hasDerivAt_id s)
        rw [show -μ * (Real.exp (t - s) * -1) - 1 = μ * Real.exp (t - s) - 1 by ring] at h2
        exact h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [sub_self, Real.exp_zero, mul_one, show t - (t - hstep) = hstep by ring]
      have hexph : Real.exp hstep = μ⁻¹ := by
        dsimp only [hstep]
        rw [Real.exp_neg, Real.exp_log hμ_pos]
      rw [hexph]
      dsimp only [c', hstep]
      field_simp [hμ_pos.ne']
      ring
    rw [← hF_sub (by linarith) (by linarith), h_eval_lower] at hmono_int
    linarith [hT₀ t ht_ge_T0]
  filter_upwards [h_upper, h_lower] with x hup hlo
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma laplace_step_eq_LSeries_div {a : ℕ → ℂ}
    (hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖a k‖) =O[atTop] fun n : ℕ => (n : ℝ))
    {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
      ((∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) / (Real.exp t : ℂ)) * Complex.exp (-z * (t : ℂ))) =
    LSeries a (z + 1) / (z + 1) := by
  set s : ℂ := z + 1
  have hs_re : (1 : ℝ) < s.re := by simp [s, hz]
  have hs_ne : s ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [s] at this; linarith
  have hO' : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖a k‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    simpa using hO
  have hL := LSeries_eq_mul_integral' a zero_le_one hs_re hO'
  have hdiv : LSeries a s / s =
      ∫ u : ℝ in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊u⌋₊, a k) * (u : ℂ) ^ (-(s + 1)) := by
    rw [hL, mul_div_cancel_left₀ _ hs_ne]
  rw [hdiv]
  have hcomp := MeasureTheory.integral_comp_exp_Ioi
    (fun u : ℝ => (∑ k ∈ Icc 1 ⌊u⌋₊, a k) * (u : ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at hcomp
  rw [← hcomp]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [Complex.real_smul]
  have hcpow : ((Real.exp t : ℝ) : ℂ) ^ (-(s + 1)) = Complex.exp (-(s + 1) * (t : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, mul_comm]
  rw [hcpow, Complex.ofReal_exp]
  have hexp_eq : Complex.exp (t : ℂ) * Complex.exp (-(s + 1) * (t : ℂ)) =
      (Complex.exp (t : ℂ))⁻¹ * Complex.exp (-z * (t : ℂ)) := by
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [s]
    ring
  rw [div_eq_mul_inv]
  calc
    (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) * (Complex.exp (t : ℂ))⁻¹ * Complex.exp (-z * (t : ℂ))
      = (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) * ((Complex.exp (t : ℂ))⁻¹ * Complex.exp (-z * (t : ℂ))) := by ring
    _ = (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) * (Complex.exp (t : ℂ) * Complex.exp (-(s + 1) * (t : ℂ))) := by
        rw [hexp_eq]
    _ = Complex.exp (t : ℂ) * ((∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) * Complex.exp (-(s + 1) * (t : ℂ))) := by ring

private lemma integral_Ioi_cexp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ))) = z⁻¹ := by
  have hz_ne : z ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -Complex.exp (-z * (x : ℂ)) / z) (Complex.exp (-z * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -z * (x : ℂ)) (-z) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-z)
    have h2 : HasDerivAt (fun x : ℝ => -Complex.exp (-z * (x : ℂ)) / z)
        (-(Complex.exp (-z * (t : ℂ)) * -z) / z) t := ((h1.cexp).neg).div_const z
    rw [show -(Complex.exp (-z * (t : ℂ)) * -z) / z = Complex.exp (-z * (t : ℂ)) by
      rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ hz_ne]] at h2
    exact h2
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
    refine Integrable.mono' (g := fun t : ℝ => Real.exp (-z.re * t))
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0)
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Complex.norm_exp]
    simp [neg_mul]
  have htend : Tendsto (fun x : ℝ => -Complex.exp (-z * (x : ℂ)) / z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun x : ℝ => -z.re * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hz) tendsto_id
    have h2 : Tendsto (fun x : ℝ => Real.exp (-z.re * x) / ‖z‖) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h1).div_const ‖z‖
    refine h2.congr fun x => ?_
    rw [norm_div, norm_neg, Complex.norm_exp]
    simp [neg_mul]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, zero_sub, neg_div, neg_neg, one_div] at h
  exact h

private lemma measurable_step_sum {α : Type*} [AddCommMonoid α] [MeasurableSpace α]
    (a : ℕ → α) : Measurable (fun t : ℝ => ∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) := by
  have h1 : Measurable (fun n : ℕ => ∑ k ∈ Icc 1 n, a k) := measurable_of_countable _
  exact h1.comp (Nat.measurable_floor.comp Real.measurable_exp)

/- ### Section 2: Prime Number Theorem in Arithmetic Progressions -/

noncomputable def psiAP {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a k

noncomputable def thetaAP {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt.residueClass a p

lemma psiAP_nonneg {q : ℕ} (a : ZMod q) (x : ℝ) : 0 ≤ psiAP a x :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg a _

lemma psiAP_le_psi {q : ℕ} (a : ZMod q) (x : ℝ) : psiAP a x ≤ Chebyshev.psi x := by
  unfold psiAP Chebyshev.psi
  have hIcc : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext k; simp only [mem_Icc, mem_Ioc]; omega
  rw [hIcc]
  exact Finset.sum_le_sum fun k _ => ArithmeticFunction.vonMangoldt.residueClass_le a k

lemma psiAP_sub_thetaAP_le {q : ℕ} (a : ZMod q) (x : ℝ) :
    0 ≤ psiAP a x - thetaAP a x ∧ psiAP a x - thetaAP a x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  unfold psiAP thetaAP Chebyshev.psi Chebyshev.theta
  have hIcc : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext k; simp only [mem_Icc, mem_Ioc]; omega
  rw [hIcc]
  have hsub1 : (∑ k ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a k) -
      (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt.residueClass a p) =
      ∑ k ∈ (Ioc 0 ⌊x⌋₊).filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt.residueClass a k := by
    have := Finset.sum_filter_add_sum_filter_not (Ioc 0 ⌊x⌋₊) Nat.Prime
      (fun k => ArithmeticFunction.vonMangoldt.residueClass a k)
    linarith
  have hsub2 : (∑ k ∈ Ioc 0 ⌊x⌋₊, Λ k) -
      (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) =
      ∑ k ∈ (Ioc 0 ⌊x⌋₊).filter (fun k => ¬ k.Prime), Λ k := by
    have hlog : ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) =
        ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, Λ p :=
      Finset.sum_congr rfl fun p hp => (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
    rw [hlog]
    have := Finset.sum_filter_add_sum_filter_not (Ioc 0 ⌊x⌋₊) Nat.Prime (fun k => Λ k)
    linarith
  rw [hsub1, hsub2]
  exact ⟨Finset.sum_nonneg fun k _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg a k,
    Finset.sum_le_sum fun k _ => ArithmeticFunction.vonMangoldt.residueClass_le a k⟩

lemma psiAP_pnt {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ => (q.totient : ℝ) * psiAP a x / x) atTop (𝓝 1) := by
  have hq_pos : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
  have hqC_ne : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  let f : ℝ → ℂ := fun t => (((q.totient : ℝ) * psiAP a (Real.exp t) / Real.exp t - 1 : ℝ) : ℂ)
  let G : ℂ → ℂ := fun z =>
    ((q.totient : ℂ) * ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (z + 1) - 1) / (z + 1)
  let U : Set ℂ :=
    {z : ℂ | DirichletCharacter.LFunctionTrivChar₁ q (z + 1) ≠ 0 ∧
      (∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → DirichletCharacter.LFunction χ (z + 1) ≠ 0) ∧
      z + 1 ≠ 0}
  have hL1_diff : Differentiable ℂ (DirichletCharacter.LFunctionTrivChar₁ q) :=
    DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | DirichletCharacter.LFunctionTrivChar₁ q (z + 1) ≠ 0} :=
      isOpen_ne.preimage (hL1_diff.continuous.comp (continuous_id.add continuous_const))
    have h2 : IsOpen {z : ℂ | ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        DirichletCharacter.LFunction χ (z + 1) ≠ 0} := by
      have heq : {z : ℂ | ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          DirichletCharacter.LFunction χ (z + 1) ≠ 0} =
          ⋂ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ q)),
            {z : ℂ | DirichletCharacter.LFunction χ (z + 1) ≠ 0} := by
        ext z; simp
      rw [heq]
      refine isOpen_biInter_finset fun χ hχ => ?_
      have hne1 : χ ≠ 1 := by simpa using hχ
      exact isOpen_ne.preimage ((DirichletCharacter.differentiable_LFunction hne1).continuous.comp
        (continuous_id.add continuous_const))
    have h3 : IsOpen {z : ℂ | z + 1 ≠ 0} := isOpen_ne.preimage (continuous_id.add continuous_const)
    exact h1.inter (h2.inter h3)
  have hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    change 0 ≤ z.re at hz
    have hs_re : (1 : ℝ) ≤ (z + 1).re := by simp; linarith
    refine ⟨?_, ?_, fun h0 => by have := congrArg Complex.re h0; simp at this; linarith⟩
    · by_cases h1 : z + 1 = 1
      · rw [h1]; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
      · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h1]
        exact mul_ne_zero (sub_ne_zero.mpr h1)
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ q)
            (Or.inr h1) hs_re)
    · intro χ hne1
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne1) hs_re
  have hG_diff : DifferentiableOn ℂ G U := by
    intro z hz
    have hcomp1 : DifferentiableAt ℂ (fun w => DirichletCharacter.LFunctionTrivChar₁ q (w + 1)) z :=
      (hL1_diff (z + 1)).comp z (differentiableAt_id.add (differentiableAt_const 1))
    have hcomp1_d : DifferentiableAt ℂ (fun w => deriv (DirichletCharacter.LFunctionTrivChar₁ q) (w + 1)) z :=
      (hL1_diff.deriv (z + 1)).comp z (differentiableAt_id.add (differentiableAt_const 1))
    have hterm1 : DifferentiableAt ℂ
        (fun w => -deriv (DirichletCharacter.LFunctionTrivChar₁ q) (w + 1) /
          DirichletCharacter.LFunctionTrivChar₁ q (w + 1)) z :=
      hcomp1_d.neg.div hcomp1 hz.1
    have haux : DifferentiableAt ℂ
        (fun w => ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (w + 1)) z := by
      unfold ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux
      refine (differentiableAt_const _).fun_mul (hterm1.fun_sub ?_)
      refine DifferentiableAt.fun_sum fun χ hχ => ?_
      have hne1 : χ ≠ 1 := by simpa using hχ
      have hL := DirichletCharacter.differentiable_LFunction hne1
      have hc : DifferentiableAt ℂ (fun w => DirichletCharacter.LFunction χ (w + 1)) z :=
        (hL (z + 1)).comp z (differentiableAt_id.add (differentiableAt_const 1))
      have hcd : DifferentiableAt ℂ (fun w => deriv (DirichletCharacter.LFunction χ) (w + 1)) z :=
        (hL.deriv (z + 1)).comp z (differentiableAt_id.add (differentiableAt_const 1))
      exact ((differentiableAt_const _).fun_mul hcd).fun_div hc (hz.2.1 χ hne1)
    exact ((((differentiableAt_const _).fun_mul haux).fun_sub (differentiableAt_const 1)).fun_div
      (differentiableAt_id.fun_add (differentiableAt_const 1)) hz.2.2).differentiableWithinAt
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) := by
    have hm : Measurable (fun t : ℝ => psiAP a (Real.exp t)) :=
      measurable_step_sum (fun k => ArithmeticFunction.vonMangoldt.residueClass a k)
    exact (Complex.continuous_ofReal.measurable.comp
      (((measurable_const.mul hm).div Real.measurable_exp).sub measurable_const)).aestronglyMeasurable
  set M : ℝ := (q.totient : ℝ) * (Real.log 4 + 4) + 1
  have hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M := by
    intro t _
    simp only [f, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < Real.exp t := Real.exp_pos t
    have h0 : 0 ≤ (q.totient : ℝ) * psiAP a (Real.exp t) / Real.exp t :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (psiAP_nonneg a _)) hpos.le
    have h1 : psiAP a (Real.exp t) ≤ (Real.log 4 + 4) * Real.exp t :=
      (psiAP_le_psi a _).trans (Chebyshev.psi_le_const_mul_self hpos.le)
    have h2 : (q.totient : ℝ) * psiAP a (Real.exp t) / Real.exp t ≤ (q.totient : ℝ) * (Real.log 4 + 4) := by
      rw [div_le_iff₀ hpos]
      calc
        (q.totient : ℝ) * psiAP a (Real.exp t)
          ≤ (q.totient : ℝ) * ((Real.log 4 + 4) * Real.exp t) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = (q.totient : ℝ) * (Real.log 4 + 4) * Real.exp t := by ring
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hqt : (0 : ℝ) ≤ (q.totient : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    dsimp only [M]
    constructor <;> nlinarith
  have hO_res : (fun n : ℕ => ∑ k ∈ Icc 1 n,
      ‖((q.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)‖) =O[atTop]
      fun n : ℕ => (n : ℝ) := by
    refine Asymptotics.IsBigO.of_bound ((q.totient : ℝ) * (Real.log 4 + 4))
      (eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
    have hsum : (∑ k ∈ Icc 1 n, ‖((q.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)‖) =
        (q.totient : ℝ) * psiAP a n := by
      unfold psiAP
      rw [Nat.floor_natCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (ArithmeticFunction.vonMangoldt.residueClass_nonneg a k))]
    rw [hsum, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (psiAP_nonneg a _)),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
    have h1 := (psiAP_le_psi a n).trans (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n))
    calc
      (q.totient : ℝ) * psiAP a n ≤ (q.totient : ℝ) * ((Real.log 4 + 4) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = (q.totient : ℝ) * (Real.log 4 + 4) * (n : ℝ) := by ring
  have hG_eq : ∀ z : ℂ, 0 < z.re →
      G z = ∫ t : ℝ in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ)) := by
    intro z hz
    set s : ℂ := z + 1
    have hs_re : (1 : ℝ) < s.re := by simp [s, hz]
    have hs_ne0 : s ≠ 0 := by intro h0; rw [h0] at hs_re; simp at hs_re; linarith
    have hz_ne : z ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
    have hG_L : G z =
        LSeries (fun k => ((q.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) s / s - z⁻¹ := by
      have heq := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux ha
        (show s ∈ {w : ℂ | 1 < w.re} from hs_re)
      have hLscale :
          LSeries (fun k => ((q.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) s =
          (q.totient : ℂ) * LSeries (fun k => (ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) s := by
        have hrew : (fun k => ((q.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) =
            (q.totient : ℂ) • (fun k => (ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) := by
          ext k; simp
        rw [hrew, LSeries_smul]
      dsimp only [G]
      change ((q.totient : ℂ) * ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a s - 1) / s = _
      rw [heq, hLscale]
      dsimp only
      have hs1 : s - 1 = z := by dsimp only [s]; ring
      rw [hs1]
      have hs_eq : s = z + 1 := rfl
      field_simp [hs_ne0, hz_ne, hqC_ne]
      rw [hs_eq]
      ring
    rw [hG_L, ← laplace_step_eq_LSeries_div hO_res hz, ← integral_Ioi_cexp_neg_mul hz]
    have hint1 : IntegrableOn (fun t : ℝ =>
        ((∑ k ∈ Icc 1 ⌊Real.exp t⌋₊,
            ((q.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) /
          (Real.exp t : ℂ)) * Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
      refine Integrable.mono'
        (g := fun t : ℝ => ((q.totient : ℝ) * (Real.log 4 + 4)) * Real.exp (-z.re * t))
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul _)
        (((measurable_step_sum _).div
          (Complex.continuous_ofReal.measurable.comp Real.measurable_exp)).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hsum : (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊,
            ((q.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) =
          (((q.totient : ℝ) * psiAP a (Real.exp t) : ℝ) : ℂ) := by
        unfold psiAP; push_cast; rw [Finset.mul_sum]
      rw [hsum, ← ofReal_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (psiAP_nonneg a _)) (Real.exp_pos t).le),
        Complex.norm_exp]
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have h1 := (psiAP_le_psi a (Real.exp t)).trans (Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le)
      have h2 : (q.totient : ℝ) * psiAP a (Real.exp t) / Real.exp t ≤ (q.totient : ℝ) * (Real.log 4 + 4) := by
        rw [div_le_iff₀ (Real.exp_pos t)]
        calc
          (q.totient : ℝ) * psiAP a (Real.exp t)
            ≤ (q.totient : ℝ) * ((Real.log 4 + 4) * Real.exp t) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = (q.totient : ℝ) * (Real.log 4 + 4) * Real.exp t := by ring
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    have hint2 : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
      refine Integrable.mono' (g := fun t : ℝ => Real.exp (-z.re * t))
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0)
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Complex.norm_exp]; simp [neg_mul]
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hsum : (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊,
          ((q.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) =
        (((q.totient : ℝ) * psiAP a (Real.exp t) : ℝ) : ℂ) := by
      unfold psiAP; push_cast; rw [Finset.mul_sum]
    simp only [f, hsum]
    push_cast
    ring
  have hnewm := newman_tauberian hf_meas hf_bdd hU_open hU_sub hG_diff hG_eq
  have hre_tend : Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T,
      ((q.totient : ℝ) * psiAP a (Real.exp t) / Real.exp t - 1)) atTop (𝓝 (G 0).re) := by
    have h := (Complex.continuous_re.tendsto (G 0)).comp hnewm
    refine h.congr fun T => ?_
    change (∫ t : ℝ in (0 : ℝ)..T,
      (((q.totient : ℝ) * psiAP a (Real.exp t) / Real.exp t - 1 : ℝ) : ℂ)).re = _
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have hint_real : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t : ℝ => (q.totient : ℝ) * psiAP a (Real.exp t) / Real.exp t - 1) volume 0 T := by
    intro T hT
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hm : Measurable (fun t : ℝ => (q.totient : ℝ) * psiAP a (Real.exp t) / Real.exp t - 1) := by
      unfold psiAP
      exact (((measurable_const.mul (measurable_step_sum _)).div Real.measurable_exp).sub measurable_const)
    refine Integrable.mono' (g := fun _ : ℝ => M)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hb := hf_bdd t ht.1.le
    simpa only [f, Complex.norm_real, Real.norm_eq_abs] using hb
  have hmono : ∀ ⦃x y : ℝ⦄, 1 ≤ x → x ≤ y → (q.totient : ℝ) * psiAP a x ≤ (q.totient : ℝ) * psiAP a y := by
    intro x y _ hxy
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    unfold psiAP
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
      (fun _ _ _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg a _)
  exact tendsto_div_self_of_monotone_of_integral_tendsto hmono hint_real hre_tend

lemma thetaAP_pnt {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ => (q.totient : ℝ) * thetaAP a x / x) atTop (𝓝 1) := by
  have hpnt := psiAP_pnt ha
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hdiff : Tendsto (fun x : ℝ => (q.totient : ℝ) * (psiAP a x - thetaAP a x) / x) atTop (𝓝 0) := by
    have hupper : Tendsto (fun x : ℝ => ((q.totient : ℝ) * C) / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (psiAP_sub_thetaAP_le a x).1) hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hle : psiAP a x - thetaAP a x ≤ C * Real.sqrt x :=
        (psiAP_sub_thetaAP_le a x).2.trans (hC x)
      calc
        (q.totient : ℝ) * (psiAP a x - thetaAP a x) / x
          ≤ (q.totient : ℝ) * (C * Real.sqrt x) / x :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) hx.le
        _ = ((q.totient : ℝ) * C) * Real.sqrt x / (Real.sqrt x * Real.sqrt x) := by rw [hsq]; ring
        _ = (q.totient : ℝ) * C / Real.sqrt x := mul_div_mul_right _ _ hsq_pos.ne'
  have hsub := hpnt.sub hdiff
  rw [sub_zero] at hsub
  refine hsub.congr fun x => ?_
  ring

/-- Quantitative dyadic lower bound on primes `p ∈ [Y, 2*Y]` with `p % 24 = r` for `r ∈ {5, 7}` (or any unit mod 24). -/
lemma primes_mod24_dyadic_lb {r : ℕ} (hr_lt : r < 24) (hr_cop : r.Coprime 24) :
    ∀ᶠ Y : ℝ in atTop,
      Y / (10 * Real.log (2 * Y)) ≤
        (((Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p % 24 = r)).card : ℝ) := by
  have hunit : IsUnit (r : ZMod 24) := (ZMod.isUnit_iff_coprime r 24).mpr hr_cop
  have htheta := thetaAP_pnt (q := 24) hunit
  have htot : (24 : ℕ).totient = 8 := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime_pow Nat.prime_two (by norm_num), Nat.totient_prime Nat.prime_three]
    norm_num
  rw [htot] at htheta
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htheta (1 / 20) (by norm_num))
  refine eventually_atTop.mpr ⟨max X₀ 2, fun Y hY => ?_⟩
  have hY2 : 2 ≤ Y := (le_max_right X₀ 2).trans hY
  have hYX : X₀ ≤ Y := (le_max_left X₀ 2).trans hY
  have h2YX : X₀ ≤ 2 * Y := by linarith
  have h1 := hX₀ Y hYX
  have h2 := hX₀ (2 * Y) h2YX
  rw [Real.dist_eq, abs_lt] at h1 h2
  push_cast at h1 h2
  have htY : (8 : ℝ) * thetaAP (r : ZMod 24) Y < (21 / 20 : ℝ) * Y :=
    (div_lt_iff₀ (by linarith : 0 < Y)).mp (by linarith [h1.2])
  have ht2Y : (19 / 20 : ℝ) * (2 * Y) < (8 : ℝ) * thetaAP (r : ZMod 24) (2 * Y) :=
    (lt_div_iff₀ (by linarith : 0 < 2 * Y)).mp (by linarith [h2.1])
  have hdiff_lb : (17 / 160 : ℝ) * Y < thetaAP (r : ZMod 24) (2 * Y) - thetaAP (r : ZMod 24) Y := by
    linarith
  -- Upper bound on thetaAP(2Y) - thetaAP(Y) by card * log(2Y)
  have hdiff_ub : thetaAP (r : ZMod 24) (2 * Y) - thetaAP (r : ZMod 24) Y ≤
      (((Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p % 24 = r)).card : ℝ) * Real.log (2 * Y) := by
    unfold thetaAP
    have hsub_eq :
        (∑ p ∈ (Icc 1 ⌊2 * Y⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt.residueClass (r : ZMod 24) p) -
        (∑ p ∈ (Icc 1 ⌊Y⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt.residueClass (r : ZMod 24) p) =
        ∑ p ∈ (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt.residueClass (r : ZMod 24) p := by
      have hunion : (Icc 1 ⌊Y⌋₊).filter Nat.Prime ∪ (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime =
          (Icc 1 ⌊2 * Y⌋₊).filter Nat.Prime := by
        ext p; simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
        have hfl1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by norm_num; linarith)
        have hfl2 : ⌊Y⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_mono (by linarith)
        by_cases hp : p.Prime
        · simp only [hp, and_true]; omega
        · simp only [hp, and_false, or_self]
      have hdisj : Disjoint ((Icc 1 ⌊Y⌋₊).filter Nat.Prime) ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime) :=
        Finset.disjoint_left.mpr fun p h1 h2 => by
          simp only [mem_filter, mem_Icc, mem_Ioc] at h1 h2; omega
      rw [← hunion, Finset.sum_union hdisj]; ring
    rw [hsub_eq]
    -- Restrict to p with p % 24 = r
    have hfilt :
        ∑ p ∈ (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt.residueClass (r : ZMod 24) p =
        ∑ p ∈ (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p % 24 = r), Real.log (p : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime) (fun p => p % 24 = r)]
      have hzero : ∑ p ∈ ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime).filter (fun p => ¬ p % 24 = r),
          ArithmeticFunction.vonMangoldt.residueClass (r : ZMod 24) p = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        simp only [mem_filter] at hp
        unfold ArithmeticFunction.vonMangoldt.residueClass
        rw [Set.indicator_of_notMem]
        intro hmem
        apply hp.2
        have hmod : p % 24 = r % 24 := (ZMod.natCast_eq_natCast_iff' p r 24).mp hmem
        rwa [Nat.mod_eq_of_lt hr_lt] at hmod
      rw [hzero, add_zero, Finset.filter_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [mem_filter] at hp
      unfold ArithmeticFunction.vonMangoldt.residueClass
      rw [Set.indicator_of_mem, ArithmeticFunction.vonMangoldt_apply_prime hp.2.1]
      change (p : ZMod 24) = (r : ZMod 24)
      rw [ZMod.natCast_eq_natCast_iff', hp.2.2, Nat.mod_eq_of_lt hr_lt]
    rw [hfilt]
    have hsubset : (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p % 24 = r) ⊆
        (Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p % 24 = r) := by
      intro p hp
      simp only [mem_filter, mem_Ioc, mem_Icc] at hp ⊢
      refine ⟨⟨?_, hp.1.2⟩, hp.2⟩
      have hlt : Y < (p : ℝ) := (Nat.floor_lt (by linarith)).mp hp.1.1
      exact Nat.ceil_le.mpr hlt.le
    calc
      ∑ p ∈ (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p % 24 = r), Real.log (p : ℝ)
        ≤ ∑ p ∈ (Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p % 24 = r), Real.log (p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsubset fun p hp _ => ?_
          simp only [mem_filter] at hp
          exact Real.log_nonneg (by exact_mod_cast hp.2.1.one_lt.le)
      _ ≤ ∑ _p ∈ (Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p % 24 = r), Real.log (2 * Y) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [mem_filter, mem_Icc] at hp
          refine Real.log_le_log (Nat.cast_pos.mpr hp.2.1.pos) ?_
          exact (Nat.le_floor_iff (by linarith)).mp hp.1.2
      _ = (((Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p % 24 = r)).card : ℝ) * Real.log (2 * Y) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hlog_pos : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  rw [div_le_iff₀ (by positivity)]
  have h1 : Y / 10 ≤ thetaAP (r : ZMod 24) (2 * Y) - thetaAP (r : ZMod 24) Y := by linarith
  have h2 : Y / 10 ≤ (((Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p % 24 = r)).card : ℝ) * Real.log (2 * Y) :=
    h1.trans hdiff_ub
  linarith

end ScratchMod5

end Sec_mod5


section Sec_mod6

/-
Scratch Module 6:
Combinatorial double-counting argument connecting the `a = 12` parity congruence
and dyadic prime lower bounds in progressions `5, 7 (mod 24)` to `PartitionParity.zheng.odd`.
-/

open Finset Filter Real Topology Asymptotics
open scoped Classical

namespace ScratchMod6

lemma odd_of_zmod2_ne_zero {m : ℕ} (h : (m : ZMod 2) ≠ 0) : Odd m := by
  have h1 : m % 2 = 1 := by
    by_contra hne
    have h0 : m % 2 = 0 := by omega
    apply h
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero h0
  exact Nat.odd_iff.mpr h1

lemma primeFactors_dyadic_card_le_two {Y : ℝ} (hY : 5 < Y) {n : ℕ}
    (hn_pos : 0 < 24 * n - 1) (hn_lt : ((24 * n - 1 : ℕ) : ℝ) < 4 * Y ^ 2) :
    ((24 * n - 1).primeFactors.filter (fun ℓ => ⌈Y⌉₊ ≤ ℓ ∧ ℓ ≤ ⌊2 * Y⌋₊)).card ≤ 2 := by
  set P := (24 * n - 1).primeFactors.filter (fun ℓ => ⌈Y⌉₊ ≤ ℓ ∧ ℓ ≤ ⌊2 * Y⌋₊)
  by_contra hgt
  push Not at hgt
  have hcard3 : 3 ≤ P.card := by omega
  have hdvd : ∏ ℓ ∈ P, ℓ ∣ (24 * n - 1) := by
    have h1 : ∏ ℓ ∈ P, ℓ ∣ ∏ ℓ ∈ (24 * n - 1).primeFactors, ℓ :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    exact h1.trans (Nat.prod_primeFactors_dvd (24 * n - 1))
  have hprod_le : ∏ ℓ ∈ P, ℓ ≤ 24 * n - 1 := Nat.le_of_dvd hn_pos hdvd
  have hprod_ge : Y ^ P.card ≤ ((∏ ℓ ∈ P, ℓ : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    calc
      Y ^ P.card = ∏ _ℓ ∈ P, Y := by rw [Finset.prod_const]
      _ ≤ ∏ ℓ ∈ P, (ℓ : ℝ) := by
        refine Finset.prod_le_prod (fun _ _ => by linarith) fun ℓ hℓ => ?_
        have hceil : ⌈Y⌉₊ ≤ ℓ := (Finset.mem_filter.mp hℓ).2.1
        exact (Nat.le_ceil Y).trans (Nat.cast_le.mpr hceil)
  have hY3_le : Y ^ 3 ≤ Y ^ P.card := by
    exact pow_le_pow_right₀ (by linarith) hcard3
  have hlt : Y ^ 3 < 4 * Y ^ 2 := by
    have hleR : ((∏ ℓ ∈ P, ℓ : ℕ) : ℝ) ≤ ((24 * n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hprod_le
    linarith
  nlinarith

private def pairEmb (n : ℕ) : ℕ × ℕ ↪ ℕ × ℕ × ℕ :=
  ⟨fun p => (n, p.1, p.2), fun p q h => by
    rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    simp only [Prod.mk.injEq] at h ⊢; exact h.2⟩

private lemma witness_in_TY {Y : ℝ} (hY10 : 10 ≤ Y) {a b v : ℕ}
    (ha_prime : a.Prime) (ha_icc : ⌈Y⌉₊ ≤ a ∧ a ≤ ⌊2 * Y⌋₊)
    (ha_le : (a : ℝ) ≤ 2 * Y) (hb_le : (b : ℝ) ≤ 2 * Y)
    (hv_odd : v % 2 = 1) (hv_lt : 12 * v ^ 2 < b)
    (hab_mod : (a * (b - 12 * v ^ 2)) % 24 = 23)
    (hodd : (Nat.partitionNumber ((a * (b - 12 * v ^ 2) + 1) / 24) : ZMod 2) ≠ 0) :
    let n : ℕ := (a * (b - 12 * v ^ 2) + 1) / 24
    let W_Y := (Finset.range (⌊4 * Y ^ 2⌋₊ + 1)).filter
      (fun m => 0 < 24 * m - 1 ∧ ((24 * m - 1 : ℕ) : ℝ) < 4 * Y ^ 2 ∧ Odd (Nat.partitionNumber m))
    let T_Y : Finset (ℕ × ℕ × ℕ) :=
      W_Y.biUnion fun m =>
        (((24 * m - 1).primeFactors.filter (fun ℓ => ⌈Y⌉₊ ≤ ℓ ∧ ℓ ≤ ⌊2 * Y⌋₊)) ×ˢ
          Finset.range (⌊Real.sqrt Y⌋₊ + 1)).map (pairEmb m)
    (n, a, v) ∈ T_Y ∧ (24 * n - 1) / a + 12 * v ^ 2 = b := by
  intro n W_Y T_Y
  have h24 : 24 ∣ (a * (b - 12 * v ^ 2) + 1) := by omega
  have h24n : 24 * n - 1 = a * (b - 12 * v ^ 2) := by
    have := Nat.mul_div_cancel' h24; omega
  have hn_pos : 0 < 24 * n - 1 := by
    rw [h24n]; exact Nat.mul_pos ha_prime.pos (by omega)
  have hn_lt : ((24 * n - 1 : ℕ) : ℝ) < 4 * Y ^ 2 := by
    rw [h24n]
    have hlt_ab : a * (b - 12 * v ^ 2) < a * b := by
      have hv1 : 1 ≤ v := by omega
      have hv12 : 1 ≤ 12 * v ^ 2 := by nlinarith
      exact Nat.mul_lt_mul_of_pos_left (by omega) ha_prime.pos
    have hab_le : ((a * b : ℕ) : ℝ) ≤ 4 * Y ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
    exact lt_of_lt_of_le (Nat.cast_lt.mpr hlt_ab) hab_le
  have hn_mem : n ∈ W_Y := by
    simp only [W_Y, mem_filter, mem_range]
    refine ⟨?_, hn_pos, hn_lt, odd_of_zmod2_ne_zero hodd⟩
    have hn_le : (n : ℝ) < 4 * Y ^ 2 := by
      have h1 : n ≤ 24 * n - 1 := by omega
      exact lt_of_le_of_lt (Nat.cast_le.mpr h1) hn_lt
    exact Nat.lt_succ_of_le (Nat.le_floor hn_le.le)
  have hv_mem : v ∈ Finset.range (⌊Real.sqrt Y⌋₊ + 1) := by
    have hv2 : (v : ℝ) ^ 2 ≤ Y := by
      have h12 : (12 : ℝ) * (v : ℝ) ^ 2 < (b : ℝ) := by exact_mod_cast hv_lt
      linarith
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
      ((Real.le_sqrt (Nat.cast_nonneg v) (by linarith)).mpr hv2)))
  have ha_pf : a ∈ (24 * n - 1).primeFactors.filter (fun ℓ => ⌈Y⌉₊ ≤ ℓ ∧ ℓ ≤ ⌊2 * Y⌋₊) := by
    simp only [mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨ha_prime, ⟨b - 12 * v ^ 2, h24n⟩, hn_pos.ne'⟩, ha_icc.1, ha_icc.2⟩
  refine ⟨?_, ?_⟩
  · simp only [T_Y, Finset.mem_biUnion, Finset.mem_map, Finset.mem_product]
    exact ⟨n, hn_mem, (a, v), ⟨ha_pf, hv_mem⟩, rfl⟩
  · rw [h24n, Nat.mul_div_cancel_left _ ha_prime.pos]; omega

private lemma card_WY_ge_step
    (hcong : ∀ {d s : ℕ}, d.Prime → s.Prime → d % 24 = 5 → s % 24 = 7 →
      ∀ {Y : ℝ}, 5 < Y → Y ≤ (d : ℝ) → (d : ℝ) ≤ 2 * Y → Y ≤ (s : ℝ) → (s : ℝ) ≤ 2 * Y →
      (¬ ∃ v : ℕ, v % 2 = 1 ∧ 12 * v ^ 2 = d + s) →
      (∑ v ∈ (Finset.range s).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < s),
          (Nat.partitionNumber ((d * (s - 12 * v ^ 2) + 1) / 24) : ZMod 2)) +
      (∑ v ∈ (Finset.range d).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < d),
          (Nat.partitionNumber ((s * (d - 12 * v ^ 2) + 1) / 24) : ZMod 2)) = 1)
    {Y : ℝ} (hY10 : 10 ≤ Y)
    (hD5 : Y / (10 * Real.log (2 * Y)) ≤
        (((Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p % 24 = 5)).card : ℝ))
    (hS7 : Y / (10 * Real.log (2 * Y)) ≤
        (((Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p % 24 = 7)).card : ℝ))
    (hlog1 : 800 * (Real.log (2 * Y)) ^ 2 ≤ Real.sqrt Y)
    (hlog2 : 20 * Real.log (2 * Y) ≤ Real.sqrt Y) :
    Y ≤ (((Finset.range (⌊4 * Y ^ 2⌋₊ + 1)).filter
      (fun n => 0 < 24 * n - 1 ∧ ((24 * n - 1 : ℕ) : ℝ) < 4 * Y ^ 2 ∧
        Odd (Nat.partitionNumber n))).card : ℝ) := by
  set D_Y := (Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p % 24 = 5)
  set S_Y := (Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p % 24 = 7)
  set G_Y := (D_Y ×ˢ S_Y).filter (fun p => ¬ ∃ v : ℕ, v % 2 = 1 ∧ 12 * v ^ 2 = p.1 + p.2)
  set Bad_Y := (D_Y ×ˢ S_Y).filter (fun p => ∃ v : ℕ, v % 2 = 1 ∧ 12 * v ^ 2 = p.1 + p.2)
  set W_Y := (Finset.range (⌊4 * Y ^ 2⌋₊ + 1)).filter
    (fun n => 0 < 24 * n - 1 ∧ ((24 * n - 1 : ℕ) : ℝ) < 4 * Y ^ 2 ∧ Odd (Nat.partitionNumber n))
  have hsqrtY_pos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr (by linarith)
  have hlog_pos : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  have hfl_sqrt : ((⌊Real.sqrt Y⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt Y := by
    have h1 : (⌊Real.sqrt Y⌋₊ : ℝ) ≤ Real.sqrt Y := Nat.floor_le hsqrtY_pos.le
    have h2 : 1 ≤ Real.sqrt Y := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    push_cast; linarith
  -- Lower bound on |G_Y|
  have hBad_card : Bad_Y.card ≤ D_Y.card * (⌊Real.sqrt Y⌋₊ + 1) := by
    have hsub_inj : Bad_Y.card ≤ (D_Y ×ˢ Finset.range (⌊Real.sqrt Y⌋₊ + 1)).card := by
      have hex : ∀ p ∈ Bad_Y, ∃ v ∈ Finset.range (⌊Real.sqrt Y⌋₊ + 1), 12 * v ^ 2 = p.1 + p.2 := by
        intro p hp
        simp only [Bad_Y, mem_filter, mem_product] at hp
        rcases hp.2 with ⟨v, _, hv⟩
        have hp1 : (p.1 : ℝ) ≤ 2 * Y := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp (mem_filter.mp hp.1.1).1).2
        have hp2 : (p.2 : ℝ) ≤ 2 * Y := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp (mem_filter.mp hp.1.2).1).2
        have hv2 : (v : ℝ) ^ 2 ≤ Y := by
          have hvR : 12 * (v : ℝ) ^ 2 = (p.1 : ℝ) + (p.2 : ℝ) := by exact_mod_cast hv
          linarith
        have hv_le : (v : ℝ) ≤ Real.sqrt Y := by
          rw [Real.le_sqrt (Nat.cast_nonneg v) (by linarith)]; exact hv2
        exact ⟨v, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hv_le)), hv⟩
      choose f hf_mem hf_eq using hex
      refine Finset.card_le_card_of_injOn (fun p => (p.1, if h : p ∈ Bad_Y then f p h else 0)) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe] at hp ⊢
        simp only [hp, ↓reduceDIte, mem_product]
        exact ⟨(mem_product.mp (mem_filter.mp hp).1).1, hf_mem p hp⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_coe] at hp₁ hp₂
        simp only [hp₁, hp₂, ↓reduceDIte, Prod.mk.injEq] at heq
        have h1 := hf_eq p₁ hp₁
        have h2 := hf_eq p₂ hp₂
        rw [heq.1, heq.2] at h1
        ext
        · exact heq.1
        · omega
    simpa [Finset.card_product, Finset.card_range] using hsub_inj
  have hG_add_Bad : G_Y.card + Bad_Y.card = D_Y.card * S_Y.card := by
    have h := Finset.card_filter_add_card_filter_not (s := D_Y ×ˢ S_Y)
      (p := fun p => ∃ v : ℕ, v % 2 = 1 ∧ 12 * v ^ 2 = p.1 + p.2)
    rw [Finset.card_product] at h
    change Bad_Y.card + G_Y.card = D_Y.card * S_Y.card at h
    omega
  have hGY_lb : Y ^ 2 / (200 * (Real.log (2 * Y)) ^ 2) ≤ (G_Y.card : ℝ) := by
    have hS_half : ((⌊Real.sqrt Y⌋₊ + 1 : ℕ) : ℝ) ≤ (S_Y.card : ℝ) / 2 := by
      have h1 : 2 * Real.sqrt Y ≤ Y / (20 * Real.log (2 * Y)) := by
        rw [le_div_iff₀ (by positivity)]
        have : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (by linarith)
        nlinarith
      have h2 : Y / (20 * Real.log (2 * Y)) ≤ (S_Y.card : ℝ) / 2 := by
        have : Y / (20 * Real.log (2 * Y)) = (Y / (10 * Real.log (2 * Y))) / 2 := by ring
        rw [this]; exact div_le_div_of_nonneg_right hS7 (by norm_num)
      linarith
    have hG_real : (D_Y.card : ℝ) * ((S_Y.card : ℝ) / 2) ≤ (G_Y.card : ℝ) := by
      have h1 : (G_Y.card : ℝ) + (Bad_Y.card : ℝ) = (D_Y.card : ℝ) * (S_Y.card : ℝ) := by
        exact_mod_cast hG_add_Bad
      have h2 : (Bad_Y.card : ℝ) ≤ (D_Y.card : ℝ) * ((⌊Real.sqrt Y⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hBad_card
      nlinarith [Nat.cast_nonneg (α := ℝ) D_Y.card]
    have hprod_lb : Y ^ 2 / (200 * (Real.log (2 * Y)) ^ 2) ≤ (D_Y.card : ℝ) * ((S_Y.card : ℝ) / 2) := by
      have hmul := mul_le_mul hD5 (div_le_div_of_nonneg_right hS7 (by norm_num : (0 : ℝ) ≤ 2))
        (by positivity) (Nat.cast_nonneg _)
      calc
        Y ^ 2 / (200 * (Real.log (2 * Y)) ^ 2)
          = (Y / (10 * Real.log (2 * Y))) * ((Y / (10 * Real.log (2 * Y))) / 2) := by ring
        _ ≤ (D_Y.card : ℝ) * ((S_Y.card : ℝ) / 2) := hmul
    exact hprod_lb.trans hG_real
  -- Upper bound on |G_Y| via injection G_Y ↪ T_Y
  let T_Y : Finset (ℕ × ℕ × ℕ) :=
    W_Y.biUnion fun n =>
      (((24 * n - 1).primeFactors.filter (fun ℓ => ⌈Y⌉₊ ≤ ℓ ∧ ℓ ≤ ⌊2 * Y⌋₊)) ×ˢ
        Finset.range (⌊Real.sqrt Y⌋₊ + 1)).map (pairEmb n)
  have hTY_card : T_Y.card ≤ W_Y.card * (2 * (⌊Real.sqrt Y⌋₊ + 1)) := by
    calc
      T_Y.card ≤ ∑ n ∈ W_Y,
          ((((24 * n - 1).primeFactors.filter (fun ℓ => ⌈Y⌉₊ ≤ ℓ ∧ ℓ ≤ ⌊2 * Y⌋₊)) ×ˢ
            Finset.range (⌊Real.sqrt Y⌋₊ + 1)).map (pairEmb n)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _n ∈ W_Y, (2 * (⌊Real.sqrt Y⌋₊ + 1)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.card_map, Finset.card_product, Finset.card_range]
        have hn' := (Finset.mem_filter.mp hn).2
        have hle2 := primeFactors_dyadic_card_le_two (by linarith) hn'.1 hn'.2.1
        exact Nat.mul_le_mul_right _ hle2
      _ = W_Y.card * (2 * (⌊Real.sqrt Y⌋₊ + 1)) := by rw [Finset.sum_const, smul_eq_mul]
  have hG_to_T : ∀ p ∈ G_Y, ∃ t ∈ T_Y,
      (t.2.1 % 24 = 5 ∧ t.2.1 = p.1 ∧ (24 * t.1 - 1) / t.2.1 + 12 * t.2.2 ^ 2 = p.2) ∨
      (t.2.1 % 24 = 7 ∧ t.2.1 = p.2 ∧ (24 * t.1 - 1) / t.2.1 + 12 * t.2.2 ^ 2 = p.1) := by
    intro p hp
    rcases p with ⟨d, s⟩
    simp only [G_Y, mem_filter, mem_product] at hp
    have hd_mem := Finset.mem_filter.mp hp.1.1
    have hs_mem := Finset.mem_filter.mp hp.1.2
    have hd_icc := Finset.mem_Icc.mp hd_mem.1
    have hs_icc := Finset.mem_Icc.mp hs_mem.1
    have hd_ge : Y ≤ (d : ℝ) := (Nat.le_ceil Y).trans (Nat.cast_le.mpr hd_icc.1)
    have hd_le : (d : ℝ) ≤ 2 * Y := (Nat.le_floor_iff (by linarith)).mp hd_icc.2
    have hs_ge : Y ≤ (s : ℝ) := (Nat.le_ceil Y).trans (Nat.cast_le.mpr hs_icc.1)
    have hs_le : (s : ℝ) ≤ 2 * Y := (Nat.le_floor_iff (by linarith)).mp hs_icc.2
    have hsum1 := hcong hd_mem.2.1 hs_mem.2.1 hd_mem.2.2 hs_mem.2.2 (by linarith)
      hd_ge hd_le hs_ge hs_le hp.2
    have hor :
        (∃ v ∈ (Finset.range s).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < s),
          (Nat.partitionNumber ((d * (s - 12 * v ^ 2) + 1) / 24) : ZMod 2) ≠ 0) ∨
        (∃ v ∈ (Finset.range d).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < d),
          (Nat.partitionNumber ((s * (d - 12 * v ^ 2) + 1) / 24) : ZMod 2) ≠ 0) := by
      by_contra hnone
      push Not at hnone
      have h1 : ∑ v ∈ (Finset.range s).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < s),
          (Nat.partitionNumber ((d * (s - 12 * v ^ 2) + 1) / 24) : ZMod 2) = 0 :=
        Finset.sum_eq_zero hnone.1
      have h2 : ∑ v ∈ (Finset.range d).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < d),
          (Nat.partitionNumber ((s * (d - 12 * v ^ 2) + 1) / 24) : ZMod 2) = 0 :=
        Finset.sum_eq_zero hnone.2
      rw [h1, h2, add_zero] at hsum1
      exact zero_ne_one hsum1
    rcases hor with ⟨v, hv, hodd⟩ | ⟨v, hv, hodd⟩
    · have hv' := (Finset.mem_filter.mp hv).2
      have hmul24 : (d * (s - 12 * v ^ 2)) % 24 = 23 := by
        have hv8 : (v ^ 2) % 8 = 1 := by
          have : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
          rw [Nat.pow_mod]; rcases this with h | h | h | h <;> simp [h]
        have h12 : (12 * v ^ 2) % 24 = 12 := by omega
        have hsub24 : (s - 12 * v ^ 2) % 24 = 19 := by omega
        rw [Nat.mul_mod, hd_mem.2.2, hsub24]
      have hw := witness_in_TY hY10 hd_mem.2.1 hd_icc hd_le hs_le hv'.1 hv'.2 hmul24 hodd
      exact ⟨((d * (s - 12 * v ^ 2) + 1) / 24, d, v), hw.1, Or.inl ⟨hd_mem.2.2, rfl, hw.2⟩⟩
    · have hv' := (Finset.mem_filter.mp hv).2
      have hmul24 : (s * (d - 12 * v ^ 2)) % 24 = 23 := by
        have hv8 : (v ^ 2) % 8 = 1 := by
          have : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
          rw [Nat.pow_mod]; rcases this with h | h | h | h <;> simp [h]
        have h12 : (12 * v ^ 2) % 24 = 12 := by omega
        have hsub24 : (d - 12 * v ^ 2) % 24 = 17 := by omega
        rw [Nat.mul_mod, hs_mem.2.2, hsub24]
      have hw := witness_in_TY hY10 hs_mem.2.1 hs_icc hs_le hd_le hv'.1 hv'.2 hmul24 hodd
      exact ⟨((s * (d - 12 * v ^ 2) + 1) / 24, s, v), hw.1, Or.inr ⟨hs_mem.2.2, rfl, hw.2⟩⟩
  choose g hg_mem hg_prop using hG_to_T
  have hG_le_T : G_Y.card ≤ T_Y.card := by
    refine Finset.card_le_card_of_injOn (fun p => if h : p ∈ G_Y then g p h else (0, 0, 0)) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      simp only [hp, ↓reduceDIte]; exact hg_mem p hp
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe] at hp₁ hp₂
      simp only [hp₁, hp₂, ↓reduceDIte] at heq
      have h1 := hg_prop p₁ hp₁
      have h2 := hg_prop p₂ hp₂
      rw [heq] at h1
      rcases h1 with ⟨hm1, hd1, hs1⟩ | ⟨hm1, hs1, hd1⟩ <;>
      rcases h2 with ⟨hm2, hd2, hs2⟩ | ⟨hm2, hs2, hd2⟩
      · ext <;> omega
      · omega
      · omega
      · ext <;> omega
  have hGY_ub : (G_Y.card : ℝ) ≤ 4 * (W_Y.card : ℝ) * Real.sqrt Y := by
    have h1 : (G_Y.card : ℝ) ≤ (W_Y.card : ℝ) * (2 * ((⌊Real.sqrt Y⌋₊ + 1 : ℕ) : ℝ)) := by
      exact_mod_cast hG_le_T.trans hTY_card
    nlinarith [Nat.cast_nonneg (α := ℝ) W_Y.card, hfl_sqrt]
  have hineq : Y ^ 2 / (200 * (Real.log (2 * Y)) ^ 2) ≤ 4 * (W_Y.card : ℝ) * Real.sqrt Y :=
    hGY_lb.trans hGY_ub
  have hYsq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (by linarith)
  have hstep1 : Y ^ 2 ≤ 800 * (Real.log (2 * Y)) ^ 2 * ((W_Y.card : ℝ) * Real.sqrt Y) := by
    have := (div_le_iff₀ (by positivity : 0 < 200 * (Real.log (2 * Y)) ^ 2)).mp hineq
    linarith
  have hstep2 : Y ^ 2 ≤ Real.sqrt Y * ((W_Y.card : ℝ) * Real.sqrt Y) := by
    have hnn : 0 ≤ (W_Y.card : ℝ) * Real.sqrt Y := by positivity
    exact hstep1.trans (mul_le_mul_of_nonneg_right hlog1 hnn)
  have hstep3 : Y * Y ≤ (W_Y.card : ℝ) * Y := by
    calc
      Y * Y = Y ^ 2 := (sq Y).symm
      _ ≤ Real.sqrt Y * ((W_Y.card : ℝ) * Real.sqrt Y) := hstep2
      _ = (W_Y.card : ℝ) * (Real.sqrt Y * Real.sqrt Y) := by ring
      _ = (W_Y.card : ℝ) * Y := by rw [hYsq]
  exact le_of_mul_le_mul_right hstep3 (by linarith)

lemma main_from_hypotheses
    (hcong : ∀ {d s : ℕ}, d.Prime → s.Prime → d % 24 = 5 → s % 24 = 7 →
      ∀ {Y : ℝ}, 5 < Y → Y ≤ (d : ℝ) → (d : ℝ) ≤ 2 * Y → Y ≤ (s : ℝ) → (s : ℝ) ≤ 2 * Y →
      (¬ ∃ v : ℕ, v % 2 = 1 ∧ 12 * v ^ 2 = d + s) →
      (∑ v ∈ (Finset.range s).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < s),
          (Nat.partitionNumber ((d * (s - 12 * v ^ 2) + 1) / 24) : ZMod 2)) +
      (∑ v ∈ (Finset.range d).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < d),
          (Nat.partitionNumber ((s * (d - 12 * v ^ 2) + 1) / 24) : ZMod 2)) = 1)
    (hP5 : ∀ᶠ Y : ℝ in atTop,
      Y / (10 * Real.log (2 * Y)) ≤
        (((Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p % 24 = 5)).card : ℝ))
    (hP7 : ∀ᶠ Y : ℝ in atTop,
      Y / (10 * Real.log (2 * Y)) ≤
        (((Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p % 24 = 7)).card : ℝ)) :
    (fun X : ℝ => Real.sqrt X) =O[atTop]
      fun X : ℝ => ({n : ℕ | (n : ℝ) ≤ X ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ) := by
  -- Step 1: Log growth control: eventually 800 * (log (2*Y))^2 ≤ √Y and 20 * log (2*Y) ≤ √Y
  have hlog_small : ∀ᶠ Y : ℝ in atTop,
      800 * (Real.log (2 * Y)) ^ 2 ≤ Real.sqrt Y ∧ 20 * Real.log (2 * Y) ≤ Real.sqrt Y := by
    have hlo : (fun u : ℝ => Real.log u) =o[atTop] fun u : ℝ => u ^ ((1 / 4 : ℝ)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have hcomp : (fun Y : ℝ => Real.log (2 * Y)) =o[atTop] fun Y : ℝ => (2 * Y) ^ ((1 / 4 : ℝ)) :=
      hlo.comp_tendsto (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hbd := hcomp.bound (c := 1 / 100) (by norm_num)
    filter_upwards [hbd, eventually_ge_atTop (4 : ℝ)] with Y hY hY4
    have h2Y_pos : 0 < 2 * Y := by linarith
    have hlog_nonneg : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    have hrpow_nonneg : 0 ≤ (2 * Y) ^ (1 / 4 : ℝ) := Real.rpow_nonneg h2Y_pos.le _
    rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg hrpow_nonneg] at hY
    have h2rpow : ((2 * Y) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (2 * Y) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2Y_pos.le, Real.sqrt_eq_rpow]
      congr 1; norm_num
    have hsq2Y : Real.sqrt (2 * Y) ≤ 2 * Real.sqrt Y := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg Y]
    have hsq_bound : (Real.log (2 * Y)) ^ 2 ≤ (1 / 10000 : ℝ) * (2 * Real.sqrt Y) := by
      have hsq1 : (Real.log (2 * Y)) ^ 2 ≤ ((1 / 100 : ℝ) * (2 * Y) ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog_nonneg hY 2
      rw [mul_pow, h2rpow] at hsq1
      have : ((1 / 100 : ℝ) ^ 2) = 1 / 10000 := by norm_num
      rw [this] at hsq1
      nlinarith
    have hsqrtY_ge : 2 ≤ Real.sqrt Y := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
    constructor
    · nlinarith [Real.sqrt_nonneg Y]
    · have hlog_le : Real.log (2 * Y) ≤ 1 ∨ 1 ≤ Real.log (2 * Y) := le_total _ _
      rcases hlog_le with h1 | h1
      · nlinarith [hsq_bound, hsqrtY_ge]
      · have : Real.log (2 * Y) ≤ (Real.log (2 * Y)) ^ 2 := by nlinarith
        nlinarith [hsq_bound]
  -- Step 2: For large Y, |W_Y| ≥ Y
  have hWY_ge : ∀ᶠ Y : ℝ in atTop,
      Y ≤ (((Finset.range (⌊4 * Y ^ 2⌋₊ + 1)).filter
        (fun n => 0 < 24 * n - 1 ∧ ((24 * n - 1 : ℕ) : ℝ) < 4 * Y ^ 2 ∧
          Odd (Nat.partitionNumber n))).card : ℝ) := by
    filter_upwards [hP5, hP7, hlog_small, eventually_ge_atTop (10 : ℝ)] with Y hD5 hS7 ⟨hlog1, hlog2⟩ hY10
    exact card_WY_ge_step hcong hY10 hD5 hS7 hlog1 hlog2
  -- Step 3: Set Y = √X and deduce Big-O
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  have hcomp := Real.tendsto_sqrt_atTop.eventually hWY_ge
  filter_upwards [hcomp, eventually_ge_atTop (4 : ℝ)] with X hWX hX4
  set Y := Real.sqrt X
  have hY2 : Y ^ 2 = X := Real.sq_sqrt (by linarith)
  set W_Y := (Finset.range (⌊4 * Y ^ 2⌋₊ + 1)).filter
    (fun n => 0 < 24 * n - 1 ∧ ((24 * n - 1 : ℕ) : ℝ) < 4 * Y ^ 2 ∧ Odd (Nat.partitionNumber n))
  set S_X : Set ℕ := {n : ℕ | (n : ℝ) ≤ X ∧ Odd (Nat.partitionNumber n)}
  have hS_fin : S_X.Finite :=
    (Finset.range (⌊X⌋₊ + 1)).finite_toSet.subset fun n hn => by
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.le_floor hn.1)
  have hW_sub : (W_Y : Set ℕ) ⊆ S_X := by
    intro n hn
    simp only [W_Y, Finset.mem_coe, mem_filter, mem_range] at hn
    refine ⟨?_, hn.2.2.2⟩
    have h24 : ((24 * n - 1 : ℕ) : ℝ) < 4 * X := by
      have hlt := hn.2.2.1
      rwa [hY2] at hlt
    have h1 : 1 ≤ n := by omega
    have h24' : 24 * (n : ℝ) - 1 < 4 * X := by
      have : ((24 * n - 1 : ℕ) : ℝ) = 24 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      linarith
    linarith
  have hcard_le : (W_Y.card : ℝ) ≤ (S_X.ncard : ℝ) := by
    have hnat : W_Y.card ≤ S_X.ncard := by
      rw [← Set.ncard_coe_finset W_Y]
      exact Set.ncard_le_ncard hW_sub hS_fin
    exact_mod_cast hnat
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg X), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact hWX.trans hcard_le

end ScratchMod6

end Sec_mod6


section Bridge
open Finset Filter Topology PowerSeries Asymptotics
open scoped Classical

namespace Bridge

open ScratchMod1 ScratchMod3 ScratchMod4 ScratchMod5 ScratchMod6

noncomputable def E_half_24 : PowerSeries (ZMod 2) :=
  eulerProd2.expand 12 (by omega)

noncomputable def E_unit_24 : PowerSeries (ZMod 2) :=
  eulerProd2.expand 24 (by omega)

noncomputable def M_unit_24 : PowerSeries (ZMod 2) :=
  partSeries2.expand 24 (by omega)

lemma E_unit_24_eq_expand : E_unit_24 = E_half_24.expand 2 (by omega) := by
  unfold E_unit_24 E_half_24
  have := PowerSeries.expand_mul (p := 2) (by omega) 12 (by omega) eulerProd2
  simpa using this

lemma constantCoeff_E_unit_24 : PowerSeries.constantCoeff E_unit_24 = 1 := by
  unfold E_unit_24 eulerProd2
  simp only [PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_map, Int.coe_castRingHom]
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eulerProd, Int.cast_one]

lemma E_unit_24_mul_M_unit_24 : E_unit_24 * M_unit_24 = 1 := by
  unfold E_unit_24 M_unit_24
  rw [← map_mul, eulerProd2_mul_partSeries2, map_one]

lemma constantCoeff_M_unit_24 : PowerSeries.constantCoeff M_unit_24 = 1 := by
  have := congrArg PowerSeries.constantCoeff E_unit_24_mul_M_unit_24
  rw [map_mul, map_one, constantCoeff_E_unit_24, one_mul] at this
  exact this

lemma tildeH_ser_mod2 :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (tildeH_ser partSeries) = M_unit_24 := by
  have hE4_mod2 : PowerSeries.map (Int.castRingHom (ZMod 2)) E4_ser = 1 := by
    ext m
    simp only [PowerSeries.coeff_map, Int.coe_castRingHom, E4_ser, PowerSeries.coeff_mk,
      PowerSeries.coeff_one]
    split_ifs with hm
    · simp
    · push_cast
      have h240 : (240 : ZMod 2) = 0 := rfl
      rw [h240, zero_mul]
  have hP8 : partSeries2 ^ 8 = partSeries2.expand 8 (by omega) := by
    calc
      partSeries2 ^ 8 = (partSeries2 ^ 4) ^ 2 := by ring
      _ = (partSeries2.expand 4 (by omega)).expand 2 (by omega) := by
          rw [powerSeries_pow4_zmod2, powerSeries_sq_zmod2]
      _ = partSeries2.expand 8 (by omega) := by
          have := PowerSeries.expand_mul (p := 2) (by omega) 4 (by omega) partSeries2
          simpa using this.symm
  unfold tildeH_ser M_unit_24
  rw [PowerSeries.map_expand, map_mul, map_pow, hE4_mod2, one_mul]
  change (partSeries2 ^ 8).expand 3 (by omega) = partSeries2.expand 24 (by omega)
  rw [hP8]
  have := PowerSeries.expand_mul (p := 3) (by omega) 8 (by omega) partSeries2
  simpa using this.symm

lemma evalShift_P_H_mod2 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    PowerSeries.map (Int.castRingHom (ZMod 2))
      (evalShiftZ ℓ (P_H (tildeH_ser partSeries) ℓ) (tildeH_ser partSeries)) =
    evalShift ℓ (Q_poly E_unit_24 ℓ) M_unit_24 := by
  set U := tildeH_ser partSeries
  have hU0 : PowerSeries.constantCoeff U = 1 := by
    dsimp only [U, tildeH_ser]
    rw [PowerSeries.constantCoeff_expand, map_mul, map_pow]
    have hE4_0 : PowerSeries.constantCoeff E4_ser = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, E4_ser, PowerSeries.coeff_mk, if_pos rfl]
    have hP0 : PowerSeries.constantCoeff partSeries = 1 := by
      have h1 := congrArg PowerSeries.constantCoeff eulerProd_mul_partSeries
      rw [map_mul, map_one, constantCoeff_eulerProd, one_mul] at h1
      exact h1
    rw [hE4_0, hP0, one_pow, mul_one]
  set Pmod2 : Polynomial (ZMod 2) := (P_H U ℓ).map (Int.castRingHom (ZMod 2))
  have hmap_eval :
      PowerSeries.map (Int.castRingHom (ZMod 2)) (evalShiftZ ℓ (P_H U ℓ) U) =
      evalShift ℓ Pmod2 M_unit_24 := by
    unfold evalShiftZ evalShift
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X, map_pow,
      tildeH_ser_mod2]
    simp [Pmod2, Polynomial.coeff_map]
  rw [hmap_eval]
  have hvanish : ∀ m ≤ ℓ, (evalShift ℓ (Pmod2 + Q_poly E_unit_24 ℓ) M_unit_24).coeff m = 0 := by
    intro m hm
    simp only [evalShift_add, map_add, ← hmap_eval, PowerSeries.coeff_map, Int.coe_castRingHom,
      evalShiftZ_P_H_coeff_le U hU0 ℓ m hm,
      evalShift_Q_poly_coeff_le E_half_24 E_unit_24 M_unit_24
        E_unit_24_eq_expand constantCoeff_E_unit_24 E_unit_24_mul_M_unit_24 hℓ hm]
    split_ifs <;> simp [f2_add_self]
  have hcoeff0 := evalShift_zero_of_coeff_zero constantCoeff_M_unit_24 hvanish
  have hsum0 : evalShift ℓ (Pmod2 + Q_poly E_unit_24 ℓ) M_unit_24 = 0 := by
    unfold evalShift
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hcoeff0 j (by omega), map_zero, zero_mul, zero_mul]
  rw [evalShift_add] at hsum0
  calc
    evalShift ℓ Pmod2 M_unit_24
      = (evalShift ℓ Pmod2 M_unit_24 + evalShift ℓ (Q_poly E_unit_24 ℓ) M_unit_24) +
        evalShift ℓ (Q_poly E_unit_24 ℓ) M_unit_24 := by
          rw [add_assoc, ps_add_self, add_zero]
    _ = evalShift ℓ (Q_poly E_unit_24 ℓ) M_unit_24 := by rw [hsum0, zero_add]

lemma B_mod2_eq_partition_mod2 {ℓ s : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) (hs : 1 ≤ s)
    (hndvd : ¬ ℓ ∣ s) (h24 : 24 ∣ ℓ * s + 1) :
    B_mod2 E_unit_24 M_unit_24 ℓ s = (Nat.partitionNumber ((ℓ * s + 1) / 24) : ZMod 2) := by
  unfold B_mod2
  rw [← evalShift_P_H_mod2 hℓ.one_le, PowerSeries.coeff_map]
  simp only [Int.coe_castRingHom,
    hecke_faber_identity_Z qFac eulerProd partSeries (fun _ => rfl)
      (fun h => coeff_eulerProd_eq_qFac h) eulerProd_mul_partSeries hℓ hℓ3 s hs,
    if_neg hndvd, add_zero, Int.cast_mul, Int.cast_natCast]
  have hℓ_odd : (ℓ : ZMod 2) = 1 := by
    have hodd : ℓ % 2 = 1 := by
      rcases hℓ.eq_two_or_odd with rfl | h
      · omega
      · exact h
    rw [← ZMod.natCast_mod, hodd]; rfl
  rw [hℓ_odd, one_mul]
  have hU_coeff : ((tildeH_ser partSeries).coeff (ℓ * s + 1) : ZMod 2) =
      M_unit_24.coeff (ℓ * s + 1) := by
    have := congrArg (fun f : PowerSeries (ZMod 2) => f.coeff (ℓ * s + 1)) tildeH_ser_mod2
    simpa [PowerSeries.coeff_map, Int.coe_castRingHom] using this
  rw [hU_coeff]
  unfold M_unit_24
  rw [PowerSeries.coeff_expand, if_pos h24]
  unfold partSeries2
  simp only [PowerSeries.coeff_map, Int.coe_castRingHom, coeff_partSeries, Int.cast_natCast]

lemma hcong_a12 {d s : ℕ} (hd : d.Prime) (hs : s.Prime) (hd24 : d % 24 = 5) (hs24 : s % 24 = 7)
    {Y : ℝ} (_hY : 5 < Y) (hd_lo : Y ≤ (d : ℝ)) (hd_hi : (d : ℝ) ≤ 2 * Y)
    (hs_lo : Y ≤ (s : ℝ)) (hs_hi : (s : ℝ) ≤ 2 * Y)
    (hbad : ¬ ∃ v : ℕ, v % 2 = 1 ∧ 12 * v ^ 2 = d + s) :
    (∑ v ∈ (Finset.range s).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < s),
        (Nat.partitionNumber ((d * (s - 12 * v ^ 2) + 1) / 24) : ZMod 2)) +
    (∑ v ∈ (Finset.range d).filter (fun v => v % 2 = 1 ∧ 12 * v ^ 2 < d),
        (Nat.partitionNumber ((s * (d - 12 * v ^ 2) + 1) / 24) : ZMod 2)) = 1 := by
  have hbase := B_mod2_congruence_a12 E_half_24 E_unit_24 M_unit_24
    E_unit_24_eq_expand constantCoeff_E_unit_24 E_unit_24_mul_M_unit_24
    (fun j n h => C_ser_pow_coeff_zero_of_mod24 j n h)
    C_ser_pow12_coeff hd24 hs24
  have h5 : ((PowerSeries.X * E_unit_24) ^ 5).coeff d = 1 := C_ser_pow5_prime hd hd24
  have h7 : ((PowerSeries.X * E_unit_24) ^ 7).coeff s = 1 := C_ser_pow7_prime hs hs24
  rw [h5, h7, mul_one, if_neg hbad, add_zero] at hbase
  rw [← hbase]
  congr 1
  · refine Finset.sum_congr rfl fun v hv => ?_
    have hv' := (Finset.mem_filter.mp hv).2
    have hv8 : (v ^ 2) % 8 = 1 := by
      have : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
      rw [Nat.pow_mod]; rcases this with h | h | h | h <;> simp [h]
    have h12 : (12 * v ^ 2) % 24 = 12 := by omega
    have hsub24 : (s - 12 * v ^ 2) % 24 = 19 := by omega
    have h24 : 24 ∣ d * (s - 12 * v ^ 2) + 1 := by
      have hmul : (d * (s - 12 * v ^ 2)) % 24 = 23 := by
        rw [Nat.mul_mod, hd24, hsub24]
      omega
    have hndvd : ¬ d ∣ (s - 12 * v ^ 2) := by
      rintro ⟨k, hk⟩
      have hlt2d : s - 12 * v ^ 2 < 2 * d := by
        have h1 : (s : ℝ) ≤ 2 * (d : ℝ) := by linarith
        have h1N : s ≤ 2 * d := by exact_mod_cast h1
        have hv1 : 1 ≤ v := by omega
        have : 12 ≤ 12 * v ^ 2 := by nlinarith
        omega
      have hk1 : k = 1 := by
        cases k with
        | zero => simp at hk; omega
        | succ k' =>
          cases k' with
          | zero => rfl
          | succ k'' => nlinarith
      rw [hk1, mul_one] at hk
      omega
    exact (B_mod2_eq_partition_mod2 hd (by omega) (by omega) hndvd h24).symm
  · refine Finset.sum_congr rfl fun v hv => ?_
    have hv' := (Finset.mem_filter.mp hv).2
    have hv8 : (v ^ 2) % 8 = 1 := by
      have : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
      rw [Nat.pow_mod]; rcases this with h | h | h | h <;> simp [h]
    have h12 : (12 * v ^ 2) % 24 = 12 := by omega
    have hsub24 : (d - 12 * v ^ 2) % 24 = 17 := by omega
    have h24 : 24 ∣ s * (d - 12 * v ^ 2) + 1 := by
      have hmul : (s * (d - 12 * v ^ 2)) % 24 = 23 := by
        rw [Nat.mul_mod, hs24, hsub24]
      omega
    have hndvd : ¬ s ∣ (d - 12 * v ^ 2) := by
      rintro ⟨k, hk⟩
      have hlt2s : d - 12 * v ^ 2 < 2 * s := by
        have h1 : (d : ℝ) ≤ 2 * (s : ℝ) := by linarith
        have h1N : d ≤ 2 * s := by exact_mod_cast h1
        have hv1 : 1 ≤ v := by omega
        have : 12 ≤ 12 * v ^ 2 := by nlinarith
        omega
      have hk1 : k = 1 := by
        cases k with
        | zero => simp at hk; omega
        | succ k' =>
          cases k' with
          | zero => rfl
          | succ k'' => nlinarith
      rw [hk1, mul_one] at hk
      omega
    exact (B_mod2_eq_partition_mod2 hs (by omega) (by omega) hndvd h24).symm

theorem main_theorem :
    (fun X : ℝ => Real.sqrt X) =O[atTop]
      fun X : ℝ => ({n : ℕ | (n : ℝ) ≤ X ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ) :=
  main_from_hypotheses
    (fun {_ _} hd hs hd24 hs24 {_} hY hd_lo hd_hi hs_lo hs_hi hbad =>
      hcong_a12 hd hs hd24 hs24 hY hd_lo hd_hi hs_lo hs_hi hbad)
    (primes_mod24_dyadic_lb (r := 5) (by norm_num) (by norm_num [Nat.Coprime]))
    (primes_mod24_dyadic_lb (r := 7) (by norm_num) (by norm_num [Nat.Coprime]))

end Bridge
end Bridge

/-- The Bellaïche–Green–Soundararajan bound: `√X / log log X` is eventually at most `√X`, so it
follows from the bound `≫ √X` proved above. -/
theorem OMA.solution : type_of% @PartitionParity.bellaiche_green_soundararajan.odd := by
  have hll : Filter.Tendsto (fun X : ℝ => Real.log (Real.log X)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound 1 ?_) Bridge.main_theorem
  filter_upwards [hll.eventually_ge_atTop 1] with X hX
  rw [one_mul, norm_div]
  exact div_le_self (norm_nonneg _) (hX.trans (Real.le_norm_self _))
