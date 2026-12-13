-- Credit: @Qwer2077

import OMAReductions.R_oeis_a220947_R1

/-!
# Proof of oeis-a220947.R1.H1

Certifies for every `1 ≤ n ≤ 100` a prime `p ≤ n ^ 2 + 12` such that
`f p n = ∑ k ∈ range (n + 1), Nat.fib (k + 1) * X ^ (n - k)` is irreducible in `(ZMod p)[X]`.
Uses base-`2^36` Kronecker-packed polynomials over `ZMod p`, Frobenius matrix iteration,
and 12-bit packed inverse witnesses for Rabin coprimality.
-/

namespace OMAProofA220947

open Finset Polynomial

private def B : ℕ := 68719476736 -- 2 ^ 36

private theorem hB_pos : 0 < B := by decide

private def powB : ℕ → ℕ
  | 0 => 1
  | k + 1 => powB k * B

private theorem powB_eq : ∀ k : ℕ, powB k = B ^ k
  | 0 => rfl
  | k + 1 => by simp [powB, powB_eq k, pow_succ]

private theorem noDiv_sound {p : ℕ} :
    ∀ {qs : List ℕ},
      (qs.foldr (fun q acc => if q * q ≤ p then (p % q != 0) && acc else acc) true) = true →
      ∀ q ∈ qs, q * q ≤ p → p % q ≠ 0
  | [], _, _, h, _ => by cases h
  | r :: rs, h, q, hmem, hsq => by
    simp only [List.foldr_cons] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [if_pos hsq] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      exact h.1
    · split_ifs at h with hr
      · simp only [Bool.and_eq_true] at h
        exact noDiv_sound h.2 q hmem' hsq
      · exact noDiv_sound h q hmem' hsq

private def primesLt64 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def isPrime4096 (p : ℕ) : Bool :=
  2 ≤ p && primesLt64.foldr
    (fun q acc => if q * q ≤ p then (p % q != 0) && acc else acc) true

private theorem prime_lt64_mem : ∀ q < 64, q.Prime → q ∈ primesLt64 := by
  decide +kernel

private theorem isPrime4096_sound {p : ℕ} (hp : p < 4096) (h : isPrime4096 p = true) :
    p.Prime := by
  simp only [isPrime4096, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  set q := p.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ p := Nat.minFac_dvd p
  have hqsq : q * q ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hq64 : q < 64 := by nlinarith
  exact noDiv_sound h.2 q (prime_lt64_mem q hq64 hqp) hqsq (Nat.mod_eq_zero_of_dvd hqd)

private def Packed (n : ℕ) (c : ℕ → ℕ) (V : ℕ) : Prop :=
  V = ∑ i ∈ range n, c i * B ^ i ∧ ∀ i < n, c i < B

private noncomputable def polyOf (p n : ℕ) (c : ℕ → ℕ) : (ZMod p)[X] :=
  ∑ i ∈ range n, C ((c i : ℕ) : ZMod p) * X ^ i

private theorem sum_lt_powB (c : ℕ → ℕ) :
    ∀ k : ℕ, (∀ i < k, c i < B) → ∑ i ∈ range k, c i * B ^ i < B ^ k
  | 0, _ => by simp
  | k + 1, hc => by
    rw [sum_range_succ]
    have ih := sum_lt_powB c k (fun i hi => hc i (by omega))
    have hk : c k + 1 ≤ B := hc k (by omega)
    have hpow : B ^ (k + 1) = B * B ^ k := pow_succ' B k
    have : (c k + 1) * B ^ k ≤ B * B ^ k := Nat.mul_le_mul_right _ hk
    nlinarith

private theorem packed_split_top {m : ℕ} {c : ℕ → ℕ} {V : ℕ} (hP : Packed (m + 1) c V) :
    V / B ^ m = c m ∧ Packed m c (V % B ^ m) := by
  rcases hP with ⟨rfl, hc⟩
  rw [sum_range_succ]
  set lo := ∑ i ∈ range m, c i * B ^ i
  have hlo : lo < B ^ m := sum_lt_powB c m (fun i hi => hc i (by omega))
  have hpos : 0 < B ^ m := pow_pos hB_pos m
  refine ⟨?_, ?_, fun i hi => hc i (by omega)⟩
  · rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]

private theorem packed_split_bot {m : ℕ} {c : ℕ → ℕ} {V : ℕ} (hP : Packed (m + 1) c V) :
    V % B = c 0 ∧ Packed m (fun i => c (i + 1)) (V / B) := by
  rcases hP with ⟨rfl, hc⟩
  rw [sum_range_succ']
  have hfac : ∑ i ∈ range m, c (i + 1) * B ^ (i + 1) =
      (∑ i ∈ range m, c (i + 1) * B ^ i) * B := by
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ, mul_assoc]
  rw [hfac, pow_zero, mul_one, add_comm]
  refine ⟨?_, ?_, fun i hi => hc (i + 1) (by omega)⟩
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hc 0 (by omega))]
  · rw [Nat.add_mul_div_right _ _ hB_pos, Nat.div_eq_of_lt (hc 0 (by omega)), zero_add]

private theorem packed_add {n : ℕ} {a b : ℕ → ℕ} {A U : ℕ}
    (ha : Packed n a A) (hb : Packed n b U) (hbd : ∀ i < n, a i + b i < B) :
    Packed n (fun i => a i + b i) (A + U) := by
  refine ⟨?_, hbd⟩
  rw [ha.1, hb.1, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => by ring

private theorem packed_smul_shift {n k s : ℕ} {a : ℕ → ℕ} {A : ℕ}
    (ha : Packed n a A) (hbd : ∀ i < n, s * a i < B) :
    Packed (n + k) (fun i => if k ≤ i then s * a (i - k) else 0) (s * A * B ^ k) := by
  refine ⟨?_, ?_⟩
  · rw [ha.1, mul_sum, sum_mul, add_comm n k, sum_range_add]
    have h0 : ∑ i ∈ range k, (if k ≤ i then s * a (i - k) else 0) * B ^ i = 0 := by
      apply sum_eq_zero; intro i hi; rw [mem_range] at hi; simp [show ¬ k ≤ i by omega]
    rw [h0, zero_add]
    refine sum_congr rfl fun i _ => ?_
    simp only [show k ≤ k + i by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [pow_add]; ring
  · intro i hi
    dsimp only
    split_ifs with hki
    · exact hbd (i - k) (by omega)
    · exact hB_pos

private def convFn (n : ℕ) (a b : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ range n, if i ≤ t ∧ t - i < n then a i * b (t - i) else 0

private theorem convFn_le {n p : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ i < n, a i < p) (hb : ∀ j < n, b j < p) (t : ℕ) :
    convFn n a b t ≤ n * (p * p) := by
  unfold convFn
  calc ∑ i ∈ range n, (if i ≤ t ∧ t - i < n then a i * b (t - i) else 0)
      ≤ ∑ _i ∈ range n, (p * p) := by
        apply sum_le_sum; intro i hi; rw [mem_range] at hi
        split_ifs with h
        · exact Nat.mul_le_mul (le_of_lt (ha i hi)) (le_of_lt (hb (t - i) h.2))
        · exact Nat.zero_le _
    _ = n * (p * p) := by rw [sum_const, card_range, smul_eq_mul]

private theorem packed_mul {n : ℕ} {a b : ℕ → ℕ} {A U : ℕ}
    (ha : Packed n a A) (hb : Packed n b U)
    (hbd : ∀ t < 2 * n, convFn n a b t < B) :
    Packed (2 * n) (convFn n a b) (A * U) := by
  refine ⟨?_, hbd⟩
  rw [ha.1, hb.1, sum_mul_sum]
  symm
  calc ∑ t ∈ range (2 * n), convFn n a b t * B ^ t
      = ∑ t ∈ range (2 * n), ∑ i ∈ range n,
          (if i ≤ t ∧ t - i < n then a i * b (t - i) * B ^ t else 0) := by
        refine sum_congr rfl fun t _ => ?_
        unfold convFn; rw [sum_mul]
        refine sum_congr rfl fun i _ => by split_ifs <;> simp
    _ = ∑ i ∈ range n, ∑ t ∈ range (2 * n),
          (if i ≤ t ∧ t - i < n then a i * b (t - i) * B ^ t else 0) := sum_comm
    _ = ∑ i ∈ range n, ∑ j ∈ range n, a i * B ^ i * (b j * B ^ j) := by
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [show ∑ t ∈ range (2 * n),
              (if i ≤ t ∧ t - i < n then a i * b (t - i) * B ^ t else 0) =
            ∑ t ∈ Ico i (i + n), a i * b (t - i) * B ^ t by
          rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [mem_filter, mem_range, mem_Ico]; omega]
        refine sum_nbij' (fun t => t - i) (fun j => i + j) ?_ ?_ ?_ ?_ ?_
        · intro t ht; rw [mem_Ico] at ht; rw [mem_range]; omega
        · intro j hj; rw [mem_range] at hj; rw [mem_Ico]; omega
        · intro t ht; rw [mem_Ico] at ht; omega
        · intro j _; omega
        · intro t ht; rw [mem_Ico] at ht
          have hp : B ^ t = B ^ i * B ^ (t - i) := by rw [← pow_add, Nat.add_sub_cancel' ht.1]
          rw [hp]; ring

private theorem polyOf_mul {p n : ℕ} (a b : ℕ → ℕ) :
    polyOf p (2 * n) (convFn n a b) = polyOf p n a * polyOf p n b := by
  unfold polyOf
  rw [sum_mul_sum]
  calc ∑ t ∈ range (2 * n), C ((convFn n a b t : ℕ) : ZMod p) * X ^ t
      = ∑ t ∈ range (2 * n), ∑ i ∈ range n,
          (if i ≤ t ∧ t - i < n then C (((a i * b (t - i) : ℕ) : ZMod p)) * X ^ t else 0) := by
        refine sum_congr rfl fun t _ => ?_
        unfold convFn; rw [Nat.cast_sum, map_sum, sum_mul]
        refine sum_congr rfl fun i _ => by split_ifs <;> simp
    _ = ∑ i ∈ range n, ∑ t ∈ range (2 * n),
          (if i ≤ t ∧ t - i < n then C (((a i * b (t - i) : ℕ) : ZMod p)) * X ^ t else 0) :=
        sum_comm
    _ = ∑ i ∈ range n, ∑ j ∈ range n,
          C ((a i : ℕ) : ZMod p) * X ^ i * (C ((b j : ℕ) : ZMod p) * X ^ j) := by
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [show ∑ t ∈ range (2 * n),
              (if i ≤ t ∧ t - i < n then C (((a i * b (t - i) : ℕ) : ZMod p)) * X ^ t else 0) =
            ∑ t ∈ Ico i (i + n), C (((a i * b (t - i) : ℕ) : ZMod p)) * X ^ t by
          rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [mem_filter, mem_range, mem_Ico]; omega]
        refine sum_nbij' (fun t => t - i) (fun j => i + j) ?_ ?_ ?_ ?_ ?_
        · intro t ht; rw [mem_Ico] at ht; rw [mem_range]; omega
        · intro j hj; rw [mem_range] at hj; rw [mem_Ico]; omega
        · intro t ht; rw [mem_Ico] at ht; omega
        · intro j _; omega
        · intro t ht; rw [mem_Ico] at ht
          have hp : (X : (ZMod p)[X]) ^ t = X ^ i * X ^ (t - i) := by
            rw [← pow_add, Nat.add_sub_cancel' ht.1]
          rw [hp, Nat.cast_mul, map_mul]; ring

private theorem polyOf_add {p n : ℕ} (a b : ℕ → ℕ) :
    polyOf p n (fun i => a i + b i) = polyOf p n a + polyOf p n b := by
  unfold polyOf; rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => by rw [Nat.cast_add, map_add, add_mul]

private theorem polyOf_smul_shift {p n k s : ℕ} (a : ℕ → ℕ) :
    polyOf p (n + k) (fun i => if k ≤ i then s * a (i - k) else 0) =
      C ((s : ℕ) : ZMod p) * polyOf p n a * X ^ k := by
  unfold polyOf
  rw [add_comm n k, sum_range_add]
  have h0 : ∑ i ∈ range k,
      C (((if k ≤ i then s * a (i - k) else 0 : ℕ) : ZMod p)) * X ^ i = 0 := by
    apply sum_eq_zero; intro i hi; rw [mem_range] at hi; simp [show ¬ k ≤ i by omega]
  rw [h0, zero_add, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [show k ≤ k + i by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [pow_add, Nat.cast_mul, map_mul]; ring

private theorem polyOf_mod {p n : ℕ} (a : ℕ → ℕ) :
    polyOf p n (fun i => a i % p) = polyOf p n a := by
  unfold polyOf
  refine sum_congr rfl fun i _ => by rw [ZMod.natCast_mod]

private def reduceLanes (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, v => (v % B) % p + B * reduceLanes p k (v / B)

private theorem reduceLanes_spec {p : ℕ} (hp0 : 0 < p) (hpB : p < B) :
    ∀ (k : ℕ) (a : ℕ → ℕ) (v : ℕ), Packed k a v →
      Packed k (fun i => a i % p) (reduceLanes p k v) ∧ ∀ i < k, a i % p < p
  | 0, _, _, _ => ⟨⟨by simp [reduceLanes], fun _ h => by omega⟩, fun _ h => by omega⟩
  | k + 1, a, v, hP => by
    obtain ⟨hbot, hrest⟩ := packed_split_bot hP
    obtain ⟨⟨hsum, _⟩, _⟩ := reduceLanes_spec hp0 hpB k (fun i => a (i + 1)) (v / B) hrest
    refine ⟨⟨?_, fun i _ => lt_trans (Nat.mod_lt _ hp0) hpB⟩, fun i _ => Nat.mod_lt _ hp0⟩
    simp only [reduceLanes, hbot, hsum, mul_sum]
    rw [sum_range_succ', pow_zero, mul_one, add_comm]
    congr 1
    refine sum_congr rfl fun i _ => by rw [pow_succ]; ring

private def unpack12 (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, w => (w % 4096) % p + B * unpack12 p k (w / 4096)

private theorem unpack12_spec {p : ℕ} (hp0 : 0 < p) (hpB : p < B) :
    ∀ (k w : ℕ), ∃ c : ℕ → ℕ, Packed k c (unpack12 p k w) ∧ ∀ i < k, c i < p
  | 0, _ => ⟨fun _ => 0, ⟨by simp [unpack12], fun _ h => by omega⟩, fun _ h => by omega⟩
  | k + 1, w => by
    obtain ⟨c, ⟨hsum, _⟩, hcp⟩ := unpack12_spec hp0 hpB k (w / 4096)
    let c' : ℕ → ℕ := fun i => match i with | 0 => (w % 4096) % p | j + 1 => c j
    refine ⟨c', ⟨?_, ?_⟩, ?_⟩
    · simp only [unpack12, hsum, mul_sum]
      rw [sum_range_succ', pow_zero, mul_one, add_comm]
      congr 1
      refine sum_congr rfl fun i _ => by simp only [c']; rw [pow_succ]; ring
    · intro i hi
      cases i with
      | zero => exact lt_trans (Nat.mod_lt _ hp0) hpB
      | succ j => exact lt_trans (hcp j (by omega)) hpB
    · intro i hi
      cases i with
      | zero => exact Nat.mod_lt _ hp0
      | succ j => exact hcp j (by omega)

private def subPoly (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b => (a % B + p - b % B) % p + B * subPoly p k (a / B) (b / B)

private theorem subPoly_spec {p : ℕ} (hp0 : 0 < p) (hpB : p < B) :
    ∀ (k : ℕ) (a b : ℕ → ℕ) (A U : ℕ),
      Packed k a A → Packed k b U → (∀ i < k, b i < p) →
      ∃ c : ℕ → ℕ, Packed k c (subPoly p k A U) ∧ (∀ i < k, c i < p) ∧
        polyOf p k c = polyOf p k a - polyOf p k b
  | 0, _, _, _, _, _, _, _ =>
    ⟨fun _ => 0, ⟨by simp [subPoly], fun _ h => by omega⟩, fun _ h => by omega, by simp [polyOf]⟩
  | k + 1, a, b, A, U, hA, hU, hbp => by
    obtain ⟨ha0, hAr⟩ := packed_split_bot hA
    obtain ⟨hb0, hUr⟩ := packed_split_bot hU
    obtain ⟨c, ⟨hsum, _⟩, hcp, hpoly⟩ :=
      subPoly_spec hp0 hpB k (fun i => a (i + 1)) (fun i => b (i + 1)) (A / B) (U / B)
        hAr hUr (fun i hi => hbp (i + 1) (by omega))
    let c' : ℕ → ℕ := fun i => match i with | 0 => (a 0 + p - b 0) % p | j + 1 => c j
    refine ⟨c', ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [subPoly, ha0, hb0, hsum, mul_sum]
      rw [sum_range_succ', pow_zero, mul_one, add_comm]
      congr 1
      refine sum_congr rfl fun i _ => by simp only [c']; rw [pow_succ]; ring
    · intro i hi; cases i with
      | zero => exact lt_trans (Nat.mod_lt _ hp0) hpB
      | succ j => exact lt_trans (hcp j (by omega)) hpB
    · intro i hi; cases i with
      | zero => exact Nat.mod_lt _ hp0
      | succ j => exact hcp j (by omega)
    · have h0cast : (((a 0 + p - b 0) % p : ℕ) : ZMod p) = (a 0 : ZMod p) - (b 0 : ZMod p) := by
        rw [ZMod.natCast_mod]
        have hle : b 0 ≤ a 0 + p := by have := hbp 0 (by omega); omega
        rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
      have hshift : ∀ (d : ℕ → ℕ),
          polyOf p (k + 1) d = C ((d 0 : ℕ) : ZMod p) + X * polyOf p k (fun i => d (i + 1)) := by
        intro d; unfold polyOf; rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
        congr 1; refine sum_congr rfl fun i _ => by rw [pow_succ']; ring
      rw [hshift c', hshift a, hshift b]
      change C (((a 0 + p - b 0) % p : ℕ) : ZMod p) + X * polyOf p k c = _
      rw [h0cast, hpoly, map_sub]; ring

private def remLoop (p g : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, c => c
  | k + 1, shHi, shLo, c =>
    let hi := c / shHi
    let lo := c % shHi
    let top := hi % p
    let c' := if top == 0 then lo else lo + top * g * shLo
    remLoop p g k (shHi / B) (shLo / B) c'

private theorem remLoop_spec {p n g : ℕ} {gc : ℕ → ℕ} {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp0 : 0 < p) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc) :
    ∀ (k : ℕ) (hk : k ≤ n) (a : ℕ → ℕ) (c : ℕ),
      Packed (n + k) a c →
      (∀ i < n + k, a i ≤ (2 * n - k) * (p * p)) →
      ∃ r : ℕ → ℕ, Packed n r (remLoop p g k (B ^ (n + k - 1)) (B ^ (k - 1)) c) ∧
        f ∣ polyOf p n r - polyOf p (n + k) a
  | 0, _, a, c, hP, _ => ⟨a, by simpa [remLoop] using hP, by simp⟩
  | k + 1, hk, a, c, hP, hbd => by
    have hshHi : B ^ (n + (k + 1) - 1) = B ^ (n + k) := rfl
    have hshLo : B ^ ((k + 1) - 1) = B ^ k := rfl
    have hdivHi : B ^ (n + k) / B = B ^ (n + k - 1) := by
      conv_lhs => rw [show n + k = (n + k - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ hB_pos]
    have hdivLo : k = 0 ∨ B ^ k / B = B ^ (k - 1) := by
      cases k with
      | zero => left; rfl
      | succ k' => right; rw [pow_succ, Nat.mul_div_cancel _ hB_pos]; rfl
    have hP_assoc : Packed (n + k + 1) a c := by rwa [← add_assoc] at hP
    simp only [remLoop, hshHi, hshLo, hdivHi]
    rw [show n + (k + 1) = n + k + 1 by omega]
    obtain ⟨hhi, hlo⟩ := packed_split_top (m := n + k) hP_assoc
    rw [hhi]
    set top := a (n + k) % p
    have htop_lt : top < p := Nat.mod_lt _ hp0
    have hB_big : 2 * n * (p * p) < B := by
      have h1 : n * (p * p) ≤ 100 * (4096 * 4096) :=
        Nat.mul_le_mul hn100 (Nat.mul_le_mul (le_of_lt hp4) (le_of_lt hp4))
      have h2 : B = 68719476736 := rfl
      rw [h2, mul_assoc]; omega
    have hstep_poly : polyOf p (n + k + 1) a =
        polyOf p (n + k) a + C ((top : ℕ) : ZMod p) * X ^ (n + k) := by
      unfold polyOf; rw [sum_range_succ, ZMod.natCast_mod]
    by_cases ht0 : top == 0
    · rw [if_pos ht0]
      have ht0' : top = 0 := beq_iff_eq.mp ht0
      have hbd' : ∀ i < n + k, a i ≤ (2 * n - k) * (p * p) := fun i hi =>
        le_trans (hbd i (by omega)) (Nat.mul_le_mul_right _ (by omega))
      have hrec : ∃ r : ℕ → ℕ,
          Packed n r (remLoop p g k (B ^ (n + k - 1)) (B ^ k / B) (c % B ^ (n + k))) ∧
          f ∣ polyOf p n r - polyOf p (n + k) a := by
        rcases hdivLo with rfl | hdl
        · exact ⟨a, by simpa [remLoop] using hlo, by simp⟩
        · rw [hdl]; exact remLoop_spec hn hn100 hp0 hp4 hg hgp hf k (by omega) a _ hlo hbd'
      obtain ⟨r, hrP, hrd⟩ := hrec
      refine ⟨r, hrP, ?_⟩
      rw [hstep_poly, ht0', Nat.cast_zero, map_zero, zero_mul, add_zero]
      exact hrd
    · rw [if_neg ht0]
      let addc : ℕ → ℕ := fun i => if k ≤ i then top * gc (i - k) else 0
      have hsm : Packed (n + k) addc (top * g * B ^ k) :=
        packed_smul_shift hg (fun i hi => by
          have : top * gc i ≤ p * p := Nat.mul_le_mul (le_of_lt htop_lt) (le_of_lt (hgp i hi))
          nlinarith)
      have hbd' : ∀ i < n + k, a i + addc i ≤ (2 * n - k) * (p * p) := by
        intro i hi
        have h1 := hbd i (by omega)
        have h2 : addc i ≤ p * p := by
          dsimp only [addc]; split_ifs with hki
          · exact Nat.mul_le_mul (le_of_lt htop_lt) (le_of_lt (hgp (i - k) (by omega)))
          · exact Nat.zero_le _
        have hsub : (2 * n - (k + 1)) + 1 = 2 * n - k := by omega
        calc a i + addc i ≤ (2 * n - (k + 1)) * (p * p) + p * p := Nat.add_le_add h1 h2
          _ = (2 * n - (k + 1) + 1) * (p * p) := by ring
          _ = (2 * n - k) * (p * p) := by rw [hsub]
      have hP' : Packed (n + k) (fun i => a i + addc i) (c % B ^ (n + k) + top * g * B ^ k) :=
        packed_add hlo hsm (fun i hi => lt_of_le_of_lt (hbd' i hi)
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hB_big))
      have hrec : ∃ r : ℕ → ℕ,
          Packed n r (remLoop p g k (B ^ (n + k - 1)) (B ^ k / B)
            (c % B ^ (n + k) + top * g * B ^ k)) ∧
          f ∣ polyOf p n r - polyOf p (n + k) (fun i => a i + addc i) := by
        rcases hdivLo with rfl | hdl
        · exact ⟨fun i => a i + addc i, by simpa [remLoop] using hP', by simp⟩
        · rw [hdl]; exact remLoop_spec hn hn100 hp0 hp4 hg hgp hf k (by omega) _ _ hP' hbd'
      obtain ⟨r, hrP, hrd⟩ := hrec
      refine ⟨r, hrP, ?_⟩
      have hdiff : polyOf p (n + k) (fun i => a i + addc i) - polyOf p (n + k + 1) a =
          -(C ((top : ℕ) : ZMod p) * X ^ k * f) := by
        rw [polyOf_add, polyOf_smul_shift, hstep_poly, hf, pow_add]; ring
      have hd1 : f ∣ polyOf p (n + k) (fun i => a i + addc i) - polyOf p (n + k + 1) a := by
        rw [hdiff]; exact dvd_neg.mpr (dvd_mul_left f _)
      have hsum : polyOf p n r - polyOf p (n + k + 1) a =
          (polyOf p n r - polyOf p (n + k) (fun i => a i + addc i)) +
          (polyOf p (n + k) (fun i => a i + addc i) - polyOf p (n + k + 1) a) := by ring
      rw [hsum]; exact dvd_add hrd hd1

private def mulMod (p n g shHi shLo a b : ℕ) : ℕ :=
  reduceLanes p n (remLoop p g n shHi shLo (a * b))

private theorem mulMod_spec {p n g : ℕ} {gc a b : ℕ → ℕ} {A U : ℕ} {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp0 : 0 < p) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc)
    (hA : Packed n a A) (hap : ∀ i < n, a i < p)
    (hU : Packed n b U) (hbp : ∀ i < n, b i < p) :
    ∃ r : ℕ → ℕ, Packed n r (mulMod p n g (powB (2 * n - 1)) (powB (n - 1)) A U) ∧
      (∀ i < n, r i < p) ∧ f ∣ polyOf p n r - polyOf p n a * polyOf p n b := by
  have hpB : p < B := by have : B = 68719476736 := rfl; omega
  have hB_big : n * (p * p) < B := by
    have : n * (p * p) ≤ 100 * (4096 * 4096) :=
      Nat.mul_le_mul hn100 (Nat.mul_le_mul (le_of_lt hp4) (le_of_lt hp4))
    have : B = 68719476736 := rfl; omega
  have hmul : Packed (2 * n) (convFn n a b) (A * U) :=
    packed_mul hA hU (fun t _ => lt_of_le_of_lt (convFn_le hap hbp t) hB_big)
  have hbd : ∀ i < n + n, convFn n a b i ≤ (2 * n - n) * (p * p) := fun i _ => by
    rw [show 2 * n - n = n by omega]; exact convFn_le hap hbp i
  have hmul' : Packed (n + n) (convFn n a b) (A * U) := by
    simpa [two_mul] using hmul
  obtain ⟨r0, hr0P, hr0d⟩ :=
    remLoop_spec hn hn100 hp0 hp4 hg hgp hf n le_rfl (convFn n a b) (A * U) hmul' hbd
  obtain ⟨hrP, hrp⟩ := reduceLanes_spec hp0 hpB n r0 _ hr0P
  refine ⟨fun i => r0 i % p, ?_, hrp, ?_⟩
  · simpa [mulMod, powB_eq, two_mul] using hrP
  · rw [polyOf_mod, ← polyOf_mul]
    simpa [two_mul] using hr0d

private def powModAux (p n g shHi shLo : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, e, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then mulMod p n g shHi shLo acc base else acc
      powModAux p n g shHi shLo fuel (mulMod p n g shHi shLo base base) (e / 2) acc'

private theorem packed_one {n : ℕ} (hn : 1 ≤ n) :
    Packed n (fun i => if i = 0 then 1 else 0) 1 := by
  refine ⟨?_, ?_⟩
  · cases n with
    | zero => omega
    | succ m =>
      rw [sum_range_succ']; simp
  · intro i _; dsimp only; split_ifs <;> decide

private theorem polyOf_one {p n : ℕ} (hn : 1 ≤ n) :
    polyOf p n (fun i => if i = 0 then 1 else 0) = 1 := by
  cases n with
  | zero => omega
  | succ m => unfold polyOf; rw [sum_range_succ']; simp

private theorem dvd_sub_mul {R : Type*} [CommRing R] {f a a' b b' : R}
    (ha : f ∣ a - a') (hb : f ∣ b - b') : f ∣ a * b - a' * b' := by
  have : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [this]; exact dvd_add (dvd_mul_of_dvd_left ha b) (dvd_mul_of_dvd_right hb a')

private theorem powModAux_spec {p n g : ℕ} {gc : ℕ → ℕ} {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp0 : 0 < p) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc) :
    ∀ (fuel : ℕ) (bc ac : ℕ → ℕ) (base e acc : ℕ) (bP aP : (ZMod p)[X]),
      e < 2 ^ fuel →
      Packed n bc base → (∀ i < n, bc i < p) → f ∣ polyOf p n bc - bP →
      Packed n ac acc → (∀ i < n, ac i < p) → f ∣ polyOf p n ac - aP →
      ∃ rc : ℕ → ℕ, Packed n rc (powModAux p n g (powB (2 * n - 1)) (powB (n - 1)) fuel base e acc) ∧
        (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - aP * bP ^ e
  | 0, _, ac, _, e, acc, _, aP, he, _, _, _, hA, hap, hAd => by
    have : e = 0 := by omega
    subst this; exact ⟨ac, by simpa [powModAux] using hA, hap, by simpa using hAd⟩
  | fuel + 1, bc, ac, base, e, acc, bP, aP, he, hB', hbp, hBd, hA, hap, hAd => by
    unfold powModAux
    by_cases he0 : e == 0
    · rw [if_pos he0]
      have : e = 0 := beq_iff_eq.mp he0
      subst this; exact ⟨ac, hA, hap, by simpa using hAd⟩
    · rw [if_neg he0]
      have he2 : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      obtain ⟨b2c, hB2, hb2p, hB2d⟩ :=
        mulMod_spec hn hn100 hp0 hp4 hg hgp hf hB' hbp hB' hbp
      have hB2d' : f ∣ polyOf p n b2c - bP ^ 2 := by
        have h1 : f ∣ polyOf p n bc * polyOf p n bc - bP * bP := dvd_sub_mul hBd hBd
        have h2 : polyOf p n b2c - bP ^ 2 =
            (polyOf p n b2c - polyOf p n bc * polyOf p n bc) +
            (polyOf p n bc * polyOf p n bc - bP * bP) := by ring
        rw [h2]; exact dvd_add hB2d h1
      by_cases hodd : e % 2 == 1
      · rw [if_pos hodd]
        have hodd' : e % 2 = 1 := beq_iff_eq.mp hodd
        obtain ⟨a'c, hA', ha'p, hA'd⟩ :=
          mulMod_spec hn hn100 hp0 hp4 hg hgp hf hA hap hB' hbp
        have hA'd' : f ∣ polyOf p n a'c - aP * bP := by
          have h1 : f ∣ polyOf p n ac * polyOf p n bc - aP * bP := dvd_sub_mul hAd hBd
          have h2 : polyOf p n a'c - aP * bP =
              (polyOf p n a'c - polyOf p n ac * polyOf p n bc) +
              (polyOf p n ac * polyOf p n bc - aP * bP) := by ring
          rw [h2]; exact dvd_add hA'd h1
        obtain ⟨rc, hR, hrp, hRd⟩ :=
          powModAux_spec hn hn100 hp0 hp4 hg hgp hf fuel b2c a'c _ (e / 2) _ (bP ^ 2) (aP * bP)
            he2 hB2 hb2p hB2d' hA' ha'p hA'd'
        refine ⟨rc, hR, hrp, ?_⟩
        have hexp : aP * bP * (bP ^ 2) ^ (e / 2) = aP * bP ^ e := by
          rw [← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
        rwa [hexp] at hRd
      · rw [if_neg hodd]
        have heven : e % 2 = 0 := by have := beq_iff_eq.not.mp hodd; omega
        obtain ⟨rc, hR, hrp, hRd⟩ :=
          powModAux_spec hn hn100 hp0 hp4 hg hgp hf fuel b2c ac _ (e / 2) _ (bP ^ 2) aP
            he2 hB2 hb2p hB2d' hA hap hAd
        refine ⟨rc, hR, hrp, ?_⟩
        have hexp : aP * (bP ^ 2) ^ (e / 2) = aP * bP ^ e := by
          rw [← pow_mul, show 2 * (e / 2) = e by omega]
        rwa [hexp] at hRd

private def buildRows (p n g shHi shLo xp : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, cur => cur :: buildRows p n g shHi shLo xp k (mulMod p n g shHi shLo cur xp)

private theorem buildRows_spec {p n g xp : ℕ} {gc xpc : ℕ → ℕ} {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp0 : 0 < p) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc)
    (hxp : Packed n xpc xp) (hxpp : ∀ i < n, xpc i < p)
    (hxpd : f ∣ polyOf p n xpc - X ^ p) :
    ∀ (k j cur : ℕ) (cc : ℕ → ℕ),
      Packed n cc cur → (∀ i < n, cc i < p) → f ∣ polyOf p n cc - (X ^ p) ^ j →
      (buildRows p n g (powB (2 * n - 1)) (powB (n - 1)) xp k cur).length = k ∧
      ∀ t, t < k → ∃ rc : ℕ → ℕ,
        Packed n rc ((buildRows p n g (powB (2 * n - 1)) (powB (n - 1)) xp k cur).getD t 0) ∧
        (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - (X ^ p) ^ (j + t)
  | 0, _, _, _, _, _, _ => ⟨rfl, fun _ ht => by omega⟩
  | k + 1, j, cur, cc, hC, hcp, hCd => by
    obtain ⟨nc, hN, hnp, hNd⟩ :=
      mulMod_spec hn hn100 hp0 hp4 hg hgp hf hC hcp hxp hxpp
    have hNd' : f ∣ polyOf p n nc - (X ^ p) ^ (j + 1) := by
      have h1 := dvd_sub_mul hCd hxpd
      have h2 : polyOf p n nc - (X ^ p) ^ (j + 1) =
          (polyOf p n nc - polyOf p n cc * polyOf p n xpc) +
          (polyOf p n cc * polyOf p n xpc - (X ^ p) ^ j * X ^ p) := by rw [pow_succ]; ring
      rw [h2]; exact dvd_add hNd h1
    obtain ⟨hlen, hget⟩ :=
      buildRows_spec hn hn100 hp0 hp4 hg hgp hf hxp hxpp hxpd k (j + 1) _ nc hN hnp hNd'
    refine ⟨by simp [buildRows, hlen], fun t ht => ?_⟩
    cases t with
    | zero => exact ⟨cc, by simpa [buildRows] using hC, hcp, by simpa using hCd⟩
    | succ t' =>
      obtain ⟨rc, hR, hrp, hRd⟩ := hget t' (by omega)
      refine ⟨rc, by simpa [buildRows] using hR, hrp, ?_⟩
      rwa [show j + 1 + t' = j + (t' + 1) by omega] at hRd

private def frobAccum : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | row :: rows, h, acc =>
    let c := h % B
    let acc' := if c == 0 then acc else acc + c * row
    frobAccum rows (h / B) acc'

private theorem frobAccum_spec {p n : ℕ} {f : (ZMod p)[X]}
    (hn100 : n ≤ 100) (hp4 : p < 4096) :
    ∀ (rows : List ℕ) (m h acc j : ℕ) (hc ac : ℕ → ℕ),
      rows.length = m → m + j ≤ n →
      Packed m hc h → (∀ t < m, hc t < p) →
      Packed n ac acc → (∀ i < n, ac i ≤ j * (p * p)) →
      (∀ t < m, ∃ rc : ℕ → ℕ, Packed n rc (rows.getD t 0) ∧
        (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - (X ^ p) ^ (j + t)) →
      ∃ out : ℕ → ℕ, Packed n out (frobAccum rows h acc) ∧
        f ∣ polyOf p n out - (polyOf p n ac +
          ∑ t ∈ range m, C ((hc t : ℕ) : ZMod p) * (X ^ p) ^ (j + t))
  | [], 0, _, acc, _, _, ac, _, _, _, _, hA, _, _ =>
    ⟨ac, by simpa [frobAccum] using hA, by simp⟩
  | [], _ + 1, _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, 0, _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | row :: rows, m + 1, h, acc, j, hc, ac, hlen, hmj, hH, hhp, hA, habd, hrows => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    obtain ⟨hh0, hHr⟩ := packed_split_bot hH
    obtain ⟨r0c, hR0, hr0p, hR0d⟩ := hrows 0 (by omega)
    simp only [List.getD_cons_zero, add_zero] at hR0 hR0d
    have hrows' : ∀ t < m, ∃ rc : ℕ → ℕ, Packed n rc (rows.getD t 0) ∧
        (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - (X ^ p) ^ (j + 1 + t) := by
      intro t ht
      obtain ⟨rc, hR, hrp, hRd⟩ := hrows (t + 1) (by omega)
      exact ⟨rc, by simpa using hR, hrp, by rwa [show j + (t + 1) = j + 1 + t by omega] at hRd⟩
    have hsum_split : ∑ t ∈ range (m + 1), C ((hc t : ℕ) : ZMod p) * (X ^ p) ^ (j + t) =
        C ((hc 0 : ℕ) : ZMod p) * (X ^ p) ^ j +
        ∑ t ∈ range m, C ((hc (t + 1) : ℕ) : ZMod p) * (X ^ p) ^ (j + 1 + t) := by
      rw [sum_range_succ', add_zero, add_comm]
      congr 1; refine sum_congr rfl fun t _ => by rw [show j + (t + 1) = j + 1 + t by omega]
    simp only [frobAccum, hh0]
    have hB_big : n * (p * p) < B := by
      have : n * (p * p) ≤ 100 * (4096 * 4096) :=
        Nat.mul_le_mul hn100 (Nat.mul_le_mul (le_of_lt hp4) (le_of_lt hp4))
      have : B = 68719476736 := rfl; omega
    by_cases h0 : hc 0 == 0
    · rw [if_pos h0]
      have h0' : hc 0 = 0 := beq_iff_eq.mp h0
      obtain ⟨out, hO, hOd⟩ :=
        frobAccum_spec hn100 hp4 rows m (h / B) acc (j + 1) (fun t => hc (t + 1)) ac
          hlen (by omega) hHr (fun t ht => hhp (t + 1) (by omega)) hA
          (fun i hi => le_trans (habd i hi) (Nat.mul_le_mul_right _ (by omega))) hrows'
      refine ⟨out, hO, ?_⟩
      rw [hsum_split, h0', Nat.cast_zero, map_zero, zero_mul, zero_add]
      exact hOd
    · rw [if_neg h0]
      have hsm : Packed n (fun i => hc 0 * r0c i) (hc 0 * row) := by
        have := packed_smul_shift (k := 0) (s := hc 0) hR0 (fun i hi => by
          have : hc 0 * r0c i ≤ p * p :=
            Nat.mul_le_mul (le_of_lt (hhp 0 (by omega))) (le_of_lt (hr0p i hi))
          nlinarith)
        simpa using this
      have habd' : ∀ i < n, ac i + hc 0 * r0c i ≤ (j + 1) * (p * p) := by
        intro i hi
        have h1 := habd i hi
        have h2 : hc 0 * r0c i ≤ p * p :=
          Nat.mul_le_mul (le_of_lt (hhp 0 (by omega))) (le_of_lt (hr0p i hi))
        nlinarith
      have hA' : Packed n (fun i => ac i + hc 0 * r0c i) (acc + hc 0 * row) :=
        packed_add hA hsm (fun i hi => lt_of_le_of_lt (habd' i hi)
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hB_big))
      obtain ⟨out, hO, hOd⟩ :=
        frobAccum_spec hn100 hp4 rows m (h / B) (acc + hc 0 * row) (j + 1)
          (fun t => hc (t + 1)) (fun i => ac i + hc 0 * r0c i)
          hlen (by omega) hHr (fun t ht => hhp (t + 1) (by omega)) hA' habd' hrows'
      refine ⟨out, hO, ?_⟩
      have hpa' : polyOf p n (fun i => ac i + hc 0 * r0c i) =
          polyOf p n ac + C ((hc 0 : ℕ) : ZMod p) * polyOf p n r0c := by
        rw [polyOf_add]; congr 1
        have := polyOf_smul_shift (p := p) (n := n) (k := 0) (s := hc 0) r0c
        simpa using this
      rw [hpa'] at hOd
      rw [hsum_split]
      have hstep : f ∣ C ((hc 0 : ℕ) : ZMod p) * polyOf p n r0c -
          C ((hc 0 : ℕ) : ZMod p) * (X ^ p) ^ j := by
        rw [← mul_sub]; exact dvd_mul_of_dvd_right hR0d _
      have hcomb : polyOf p n out - (polyOf p n ac +
            (C ((hc 0 : ℕ) : ZMod p) * (X ^ p) ^ j +
             ∑ t ∈ range m, C ((hc (t + 1) : ℕ) : ZMod p) * (X ^ p) ^ (j + 1 + t))) =
          (polyOf p n out - (polyOf p n ac + C ((hc 0 : ℕ) : ZMod p) * polyOf p n r0c +
            ∑ t ∈ range m, C ((hc (t + 1) : ℕ) : ZMod p) * (X ^ p) ^ (j + 1 + t))) +
          (C ((hc 0 : ℕ) : ZMod p) * polyOf p n r0c -
            C ((hc 0 : ℕ) : ZMod p) * (X ^ p) ^ j) := by ring
      rw [hcomb]; exact dvd_add hOd hstep

private theorem polyOf_pow_prime {p n : ℕ} (hp : p.Prime) (c : ℕ → ℕ) :
    (polyOf p n c) ^ p = ∑ t ∈ range n, C ((c t : ℕ) : ZMod p) * (X ^ p) ^ t := by
  have : Fact p.Prime := ⟨hp⟩
  unfold polyOf
  induction n with
  | zero => simp [zero_pow hp.ne_zero]
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, add_pow_char, ih, mul_pow, ← map_pow,
      ZMod.pow_card, ← pow_mul, ← pow_mul, mul_comm m p]

private def applyFrob (p n : ℕ) (rows : List ℕ) (h : ℕ) : ℕ :=
  reduceLanes p n (frobAccum rows h 0)

private def buildFrobSeq (p n : ℕ) (rows : List ℕ) : ℕ → ℕ → List ℕ
  | 0, cur => [cur]
  | k + 1, cur => cur :: buildFrobSeq p n rows k (applyFrob p n rows cur)

private theorem buildFrobSeq_spec {p n : ℕ} {rows : List ℕ} {f : (ZMod p)[X]}
    (hn100 : n ≤ 100) (hp : p.Prime) (hp4 : p < 4096)
    (hrlen : rows.length = n)
    (hrows : ∀ t < n, ∃ rc : ℕ → ℕ, Packed n rc (rows.getD t 0) ∧
      (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - (X ^ p) ^ t) :
    ∀ (k s cur : ℕ) (cc : ℕ → ℕ),
      Packed n cc cur → (∀ i < n, cc i < p) → f ∣ polyOf p n cc - X ^ (p ^ s) →
      ∀ t ≤ k, ∃ rc : ℕ → ℕ,
        Packed n rc ((buildFrobSeq p n rows k cur).getD t 0) ∧
        (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - X ^ (p ^ (s + t))
  | 0, s, cur, cc, hC, hcp, hCd, t, ht => by
    have : t = 0 := by omega
    subst this; exact ⟨cc, by simpa [buildFrobSeq] using hC, hcp, by simpa using hCd⟩
  | k + 1, s, cur, cc, hC, hcp, hCd, t, ht => by
    have hpB : p < B := by have : B = 68719476736 := rfl; omega
    have hzero : Packed n (fun _ => 0) 0 := ⟨by simp, fun _ _ => hB_pos⟩
    obtain ⟨out, hO, hOd⟩ :=
      frobAccum_spec hn100 hp4 rows n cur 0 0 cc (fun _ => 0)
        hrlen (by omega) hC hcp hzero (fun _ _ => Nat.zero_le _)
        (by simpa using hrows)
    obtain ⟨hNP, hnp⟩ := reduceLanes_spec hp.pos hpB n out _ hO
    have hNd : f ∣ polyOf p n (fun i => out i % p) - X ^ (p ^ (s + 1)) := by
      rw [polyOf_mod]
      have h0p : polyOf p n (fun _ => 0) = 0 := by simp [polyOf]
      simp only [h0p, zero_add] at hOd
      rw [← polyOf_pow_prime hp cc] at hOd
      have hpowd : f ∣ (polyOf p n cc) ^ p - (X ^ (p ^ s)) ^ p :=
        dvd_trans hCd (sub_dvd_pow_sub_pow _ _ p)
      have heq : (X ^ (p ^ s) : (ZMod p)[X]) ^ p = X ^ (p ^ (s + 1)) := by
        rw [← pow_mul, pow_succ]
      rw [heq] at hpowd
      have hcomb : polyOf p n out - X ^ (p ^ (s + 1)) =
          (polyOf p n out - (polyOf p n cc) ^ p) + ((polyOf p n cc) ^ p - X ^ (p ^ (s + 1))) := by
        ring
      rw [hcomb]; exact dvd_add hOd hpowd
    cases t with
    | zero => exact ⟨cc, by simpa [buildFrobSeq] using hC, hcp, by simpa using hCd⟩
    | succ t' =>
      obtain ⟨rc, hR, hrp, hRd⟩ :=
        buildFrobSeq_spec hn100 hp hp4 hrlen hrows k (s + 1) _ (fun i => out i % p)
          hNP hnp hNd t' (by omega)
      refine ⟨rc, by simpa [buildFrobSeq, applyFrob] using hR, hrp, ?_⟩
      rwa [show s + 1 + t' = s + (t' + 1) by omega] at hRd

private def stripFactor (q : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if m % q == 0 then stripFactor q fuel (m / q) else m

private theorem stripFactor_prime_dvd {r q : ℕ} (hr : r.Prime) (hq : q.Prime) :
    ∀ fuel m : ℕ, r ∣ m → ¬ r ∣ stripFactor q fuel m → r = q
  | 0, _, hrm, hnr => absurd hrm hnr
  | fuel + 1, m, hrm, hnr => by
    unfold stripFactor at hnr
    split_ifs at hnr with hd
    · have hqm : q ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)
      have hmul : q * (m / q) = m := Nat.mul_div_cancel' hqm
      rw [← hmul] at hrm
      rcases hr.dvd_mul.mp hrm with hrq | hrd
      · exact (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
      · exact stripFactor_prime_dvd hr hq fuel (m / q) hrd hnr
    · exact absurd hrm hnr

private def checkInvs (p n g shHi shLo x1 : ℕ) (hs : List ℕ) :
    List (ℕ × ℕ) → ℕ → Bool
  | [], rem => rem == 1
  | (q, inv12) :: rest, rem =>
    if isPrime4096 q && q ≤ n && n % q == 0 then
      let hm := hs.getD (n / q) 0
      let diff := subPoly p n hm x1
      let v := unpack12 p n inv12
      if mulMod p n g shHi shLo v diff == 1 then
        checkInvs p n g shHi shLo x1 hs rest (stripFactor q 8 rem)
      else false
    else false

private theorem rabin_irreducible {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {f : (ZMod p)[X]} (hmon : f.Monic) (hdeg : f.natDegree = n)
    (hdvd : f ∣ X ^ (p ^ n) - X)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ n →
      ∃ v : (ZMod p)[X], f ∣ 1 - v * (X ^ (p ^ (n / q)) - X)) :
    Irreducible f := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hf_nu : ¬ IsUnit f := by
    intro hu; have := natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨g, hgi, hgf⟩ := WfDvdMonoid.exists_irreducible_factor hf_nu hmon.ne_zero
  have hgd_pos : 0 < g.natDegree := hgi.natDegree_pos
  have hgd_dvd : g.natDegree ∣ n := by
    have h1 := hgi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (n := n)
      (by rw [hcard]; exact dvd_trans hgf hdvd)
    exact h1
  have hgd_eq : g.natDegree = n := by
    by_contra hne
    have hgd_le : g.natDegree ≤ n := Nat.le_of_dvd (by omega) hgd_dvd
    have hquot_gt : 1 < n / g.natDegree := by
      have hm := Nat.mul_div_cancel' hgd_dvd
      by_contra hle
      have h1 : n / g.natDegree ≤ 1 := by omega
      have h2 := Nat.mul_le_mul_left g.natDegree h1
      omega
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : n / g.natDegree ≠ 1)
    have hqn : q ∣ n := dvd_trans hqd (Nat.div_dvd_of_dvd hgd_dvd)
    have hgd_nq : g.natDegree ∣ n / q := by
      obtain ⟨c, hc⟩ := hqd
      refine ⟨c, ?_⟩
      have h1 : g.natDegree * (q * c) = n := by rw [← hc]; exact Nat.mul_div_cancel' hgd_dvd
      have h2 : q * (g.natDegree * c) = q * (n / q) := by
        rw [Nat.mul_div_cancel' hqn]; linarith
      exact Nat.eq_of_mul_eq_mul_left hqp.pos h2.symm
    have hgx : g ∣ X ^ (p ^ (n / q)) - X := by
      have := hgi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n / q) |>.mp hgd_nq
      rwa [hcard] at this
    obtain ⟨v, hv⟩ := hcop q hqp hqn
    have hg1 : g ∣ 1 := by
      have h1 : g ∣ 1 - v * (X ^ (p ^ (n / q)) - X) := dvd_trans hgf hv
      have h2 : g ∣ v * (X ^ (p ^ (n / q)) - X) := dvd_mul_of_dvd_right hgx v
      simpa using dvd_add h1 h2
    exact hgi.not_isUnit (isUnit_of_dvd_one hg1)
  obtain ⟨h, hfh⟩ := hgf
  have hh_ne : h ≠ 0 := by intro h0; rw [h0, mul_zero] at hfh; exact hmon.ne_zero hfh
  have hdeg_add : f.natDegree = g.natDegree + h.natDegree := by
    rw [hfh, natDegree_mul hgi.ne_zero hh_ne]
  have hh_deg : h.natDegree = 0 := by omega
  have hh_unit : IsUnit h := by
    rw [eq_C_of_natDegree_eq_zero hh_deg]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      intro h0; apply hh_ne; rw [eq_C_of_natDegree_eq_zero hh_deg, h0, map_zero]))
  rw [hfh]; exact (associated_mul_unit_right g h hh_unit).irreducible hgi

private theorem checkInvs_sound {p n g x1 : ℕ} {gc x1c : ℕ → ℕ} {hs : List ℕ} {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp : p.Prime) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc)
    (hx1 : Packed n x1c x1) (hx1p : ∀ i < n, x1c i < p) (hx1d : f ∣ polyOf p n x1c - X)
    (hhs : ∀ t ≤ n, ∃ rc : ℕ → ℕ, Packed n rc (hs.getD t 0) ∧
      (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - X ^ (p ^ t)) :
    ∀ (qs : List (ℕ × ℕ)) (rem : ℕ),
      checkInvs p n g (powB (2 * n - 1)) (powB (n - 1)) x1 hs qs rem = true →
      ∀ r : ℕ, r.Prime → r ∣ rem →
        ∃ v : (ZMod p)[X], f ∣ 1 - v * (X ^ (p ^ (n / r)) - X)
  | [], rem, h, r, hr, hrr => by
    simp only [checkInvs, beq_iff_eq] at h
    subst h; exact absurd (Nat.dvd_one.mp hrr) hr.ne_one
  | (q, inv12) :: rest, rem, h, r, hr, hrr => by
    have hpB : p < B := by have : B = 68719476736 := rfl; omega
    simp only [checkInvs] at h
    split_ifs at h with hcond hmul
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      obtain ⟨⟨hqpB, hqn⟩, _⟩ := hcond
      have hqp : q.Prime := isPrime4096_sound (by omega) hqpB
      by_cases hrd : r ∣ stripFactor q 8 rem
      · exact checkInvs_sound hn hn100 hp hp4 hg hgp hf hx1 hx1p hx1d hhs rest _ h r hr hrd
      · have hrq : r = q := stripFactor_prime_dvd hr hqp 8 rem hrr hrd
        subst hrq
        have hnq_le : n / r ≤ n := Nat.div_le_self n r
        obtain ⟨hmc, hHM, hmp, hHMd⟩ := hhs (n / r) hnq_le
        obtain ⟨dc, hD, hdp, hDpoly⟩ := subPoly_spec hp.pos hpB n hmc x1c _ _ hHM hx1 hx1p
        obtain ⟨vc, hV, hvp⟩ := unpack12_spec hp.pos hpB n inv12
        obtain ⟨rc, hR, hrp, hRd⟩ :=
          mulMod_spec hn hn100 hp.pos hp4 hg hgp hf hV hvp hD hdp
        have hmul1 := beq_iff_eq.mp hmul
        rw [hmul1] at hR
        have hrc_eq : ∀ i < n, rc i = if i = 0 then 1 else 0 := by
          have h1 := packed_one hn
          have huniq : ∀ (k : ℕ) (a b : ℕ → ℕ) (V : ℕ),
              Packed k a V → Packed k b V → ∀ i < k, a i = b i := by
            intro k; induction k with
            | zero => intro _ _ _ _ _ _ hi; omega
            | succ k' ih =>
              intro a b V ha hb i hi
              obtain ⟨ha0, har⟩ := packed_split_bot ha
              obtain ⟨hb0, hbr⟩ := packed_split_bot hb
              cases i with
              | zero => omega
              | succ j => exact ih _ _ _ har hbr j (by omega)
          exact huniq n rc _ 1 hR h1
        have hpoly_one : polyOf p n rc = 1 := by
          rw [← polyOf_one (p := p) hn]
          unfold polyOf
          refine sum_congr rfl fun i hi => by rw [hrc_eq i (mem_range.mp hi)]
        rw [hpoly_one] at hRd
        refine ⟨polyOf p n vc, ?_⟩
        have hdd : f ∣ polyOf p n dc - (X ^ (p ^ (n / r)) - X) := by
          rw [hDpoly]
          have : polyOf p n hmc - polyOf p n x1c - (X ^ (p ^ (n / r)) - X) =
              (polyOf p n hmc - X ^ (p ^ (n / r))) - (polyOf p n x1c - X) := by ring
          rw [this]; exact dvd_sub hHMd hx1d
        have hcomb : 1 - polyOf p n vc * (X ^ (p ^ (n / r)) - X) =
            (1 - polyOf p n vc * polyOf p n dc) +
            polyOf p n vc * (polyOf p n dc - (X ^ (p ^ (n / r)) - X)) := by ring
        rw [hcomb]; exact dvd_add hRd (dvd_mul_of_dvd_right hdd _)

private def checkIrredG (p n g : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  let shHi := powB (2 * n - 1)
  let shLo := powB (n - 1)
  let x1 := if n == 1 then g else B
  let xp := powModAux p n g shHi shLo 12 x1 p 1
  let rows := buildRows p n g shHi shLo xp n 1
  let hs := buildFrobSeq p n rows n x1
  (hs.getD n 0 == x1) && checkInvs p n g shHi shLo x1 hs qs n

private theorem checkIrredG_sound {p n g : ℕ} {gc : ℕ → ℕ} {qs : List (ℕ × ℕ)}
    {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp : p.Prime) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc)
    (hchk : checkIrredG p n g qs = true) : Irreducible f := by
  have : Fact p.Prime := ⟨hp⟩
  have hpB : p < B := by have : B = 68719476736 := rfl; omega
  simp only [checkIrredG, Bool.and_eq_true, beq_iff_eq] at hchk
  set shHi := powB (2 * n - 1)
  set shLo := powB (n - 1)
  set x1 := if n = 1 then g else B
  have hx1_ex : ∃ x1c : ℕ → ℕ, Packed n x1c x1 ∧ (∀ i < n, x1c i < p) ∧
      f ∣ polyOf p n x1c - X := by
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨gc, by simpa [x1] using hg, hgp, ?_⟩
      rw [hf]; simp only [pow_one]
      have : polyOf p 1 gc - X = -(X - polyOf p 1 gc) := by ring
      rw [this]; exact dvd_neg.mpr dvd_rfl
    · have h1lt : 1 < n := by omega
      let x1c : ℕ → ℕ := fun i => if i = 1 then 1 else 0
      refine ⟨x1c, ⟨?_, ?_⟩, ?_, ?_⟩
      · simp only [x1, if_neg hn1]
        rw [Finset.sum_eq_single 1]
        · simp [x1c]
        · intro i _ hi; simp [x1c, hi]
        · intro h1; exact absurd (mem_range.mpr h1lt) h1
      · intro i _; dsimp only [x1c]; split_ifs <;> decide
      · intro i _; dsimp only [x1c]; split_ifs; exact hp.one_lt; exact hp.pos
      · have : polyOf p n x1c = X := by
          unfold polyOf
          rw [Finset.sum_eq_single 1]
          · simp [x1c]
          · intro i _ hi; simp [x1c, hi]
          · intro h1; exact absurd (mem_range.mpr h1lt) h1
        rw [this, sub_self]; exact dvd_zero f
  obtain ⟨x1c, hX1, hx1p, hX1d⟩ := hx1_ex
  have h1c := packed_one hn
  have h1p : ∀ i < n, (if i = 0 then 1 else 0) < p := fun i _ => by
    split_ifs; exact hp.one_lt; exact hp.pos
  have h1d : f ∣ polyOf p n (fun i => if i = 0 then 1 else 0) - 1 := by
    rw [polyOf_one hn, sub_self]; exact dvd_zero f
  obtain ⟨xpc, hXP, hxpp, hXPd⟩ :=
    powModAux_spec hn hn100 hp.pos hp4 hg hgp hf 12 x1c _ x1 p 1 X 1
      (by omega) hX1 hx1p hX1d h1c h1p h1d
  rw [one_mul] at hXPd
  obtain ⟨hrlen, hrows⟩ :=
    buildRows_spec hn hn100 hp.pos hp4 hg hgp hf hXP hxpp hXPd n 0 1 _ h1c h1p (by simpa using h1d)
  have hhs := buildFrobSeq_spec hn100 hp hp4 hrlen (by simpa using hrows) n 0 x1 x1c
    hX1 hx1p (by simpa using hX1d)
  have hdvd_full : f ∣ X ^ (p ^ n) - X := by
    obtain ⟨hnc, hHN, _, hHNd⟩ := hhs n le_rfl
    rw [zero_add] at hHNd
    have hchk1 := hchk.1; dsimp only [shHi, shLo] at hchk1; rw [hchk1] at hHN
    have huniq : ∀ (k : ℕ) (a b : ℕ → ℕ) (V : ℕ),
        Packed k a V → Packed k b V → ∀ i < k, a i = b i := by
      intro k; induction k with
      | zero => intro _ _ _ _ _ _ hi; omega
      | succ k' ih =>
        intro a b V ha hb i hi
        obtain ⟨ha0, har⟩ := packed_split_bot ha
        obtain ⟨hb0, hbr⟩ := packed_split_bot hb
        cases i with
        | zero => omega
        | succ j => exact ih _ _ _ har hbr j (by omega)
    have hpeq : polyOf p n hnc = polyOf p n x1c := by
      unfold polyOf; refine sum_congr rfl fun i hi => by
        rw [huniq n hnc x1c x1 hHN hX1 i (mem_range.mp hi)]
    rw [hpeq] at hHNd
    have : X ^ (p ^ n) - X = (polyOf p n x1c - X) - (polyOf p n x1c - X ^ (p ^ n)) := by ring
    rw [this]; exact dvd_sub hX1d hHNd
  have hcop := checkInvs_sound hn hn100 hp hp4 hg hgp hf hX1 hx1p hX1d
    (by simpa using hhs) qs n (by simpa [shHi, shLo, x1] using hchk.2)
  have hdeg_g : (polyOf p n gc).natDegree < n := by
    by_cases h0 : polyOf p n gc = 0
    · rw [h0, natDegree_zero]; omega
    · refine (natDegree_sum_le (range n) _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun i hi => ?_⟩
      rw [mem_range] at hi
      exact (natDegree_C_mul_X_pow_le _ _).trans_lt hi
  have hmon : f.Monic := by
    rw [hf]
    refine (monic_X_pow n).sub_of_left ?_
    rw [degree_X_pow]
    by_cases h0 : polyOf p n gc = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe n
    · rw [degree_eq_natDegree h0]; exact_mod_cast hdeg_g
  have hdeg : f.natDegree = n := by
    rw [hf, natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow n
    · rw [natDegree_X_pow]; exact hdeg_g
  exact rabin_irreducible hp hn hmon hdeg hdvd_full hcop

private def packGAux (p : ℕ) (coeff : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | idx, k + 1 => (p - coeff idx % p) % p + B * packGAux p coeff (idx + 1) k

private theorem packGAux_spec {p : ℕ} (hp0 : 0 < p) (hpB : p < B) (coeff : ℕ → ℕ) :
    ∀ k idx : ℕ,
      Packed k (fun i => (p - coeff (idx + i) % p) % p) (packGAux p coeff idx k) ∧
      ∀ i < k, (p - coeff (idx + i) % p) % p < p
  | 0, _ => ⟨⟨by simp [packGAux], fun _ h => by omega⟩, fun _ h => by omega⟩
  | k + 1, idx => by
    obtain ⟨⟨hsum, _⟩, _⟩ := packGAux_spec hp0 hpB coeff k (idx + 1)
    refine ⟨⟨?_, fun _ _ => lt_trans (Nat.mod_lt _ hp0) hpB⟩, fun _ _ => Nat.mod_lt _ hp0⟩
    simp only [packGAux, hsum, mul_sum]
    rw [sum_range_succ', pow_zero, mul_one, add_comm, add_zero]
    congr 1
    refine sum_congr rfl fun i _ => by
      rw [show idx + 1 + i = idx + (i + 1) by omega, pow_succ]; ring


private def fibModAux (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k + 1, a, b => fibModAux p k b ((a + b) % p)

private theorem fibModAux_eq (p : ℕ) :
    ∀ k m : ℕ, fibModAux p k (Nat.fib m % p) (Nat.fib (m + 1) % p) = Nat.fib (m + k) % p
  | 0, m => by simp [fibModAux]
  | k + 1, m => by
    simp only [fibModAux]
    have hadd : (Nat.fib m % p + Nat.fib (m + 1) % p) % p = Nat.fib (m + 2) % p := by
      rw [Nat.fib_add_two, ← Nat.add_mod]
    rw [hadd, fibModAux_eq p k (m + 1), show m + 1 + k = m + (k + 1) by omega]

private def fibMod (p k : ℕ) : ℕ := fibModAux p k 0 (1 % p)

private theorem fibMod_eq (p k : ℕ) : fibMod p k = Nat.fib k % p := by
  have := fibModAux_eq p k 0
  simpa [fibMod, Nat.fib_zero, Nat.fib_one] using this

private def checkEntry (n p : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  1 ≤ n && n ≤ 100 && p < 4096 && p ≤ n * n + 12 && isPrime4096 p &&
    checkIrredG p n (packGAux p (fun j => fibMod p (n - j + 1)) 0 n) qs

private theorem checkEntry_sound {n p : ℕ} {qs : List (ℕ × ℕ)}
    (h : checkEntry n p qs = true) :
    p.Prime ∧ p ≤ n ^ 2 + 12 ∧ Irreducible (OMA.S_oeis_a220947.f p n) := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hn1, hn100⟩, hp4⟩, hpbd⟩, hppB⟩, hirr⟩ := h
  have hp : p.Prime := isPrime4096_sound hp4 hppB
  have hpB : p < B := by have : B = 68719476736 := rfl; omega
  obtain ⟨hg, hgp⟩ := packGAux_spec hp.pos hpB (fun j => fibMod p (n - j + 1)) n 0
  simp only [zero_add] at hg hgp
  refine ⟨hp, by nlinarith, ?_⟩
  apply checkIrredG_sound hn1 hn100 hp hp4 hg hgp ?_ hirr
  unfold OMA.S_oeis_a220947.f polyOf
  rw [sum_range_succ', Nat.sub_zero, zero_add, Nat.fib_one, Nat.cast_one, map_one, one_mul,
    add_comm, sub_eq_add_neg, add_left_cancel_iff, ← sum_neg_distrib]
  refine sum_nbij' (fun k => n - 1 - k) (fun j => n - 1 - j) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_range] at hk; rw [mem_range]; omega
  · intro j hj; rw [mem_range] at hj; rw [mem_range]; omega
  · intro k hk; rw [mem_range] at hk; omega
  · intro j hj; rw [mem_range] at hj; omega
  · intro k hk
    rw [mem_range] at hk
    have he1 : n - (k + 1) = n - 1 - k := by omega
    have he2 : n - (n - 1 - k) + 1 = k + 1 + 1 := by omega
    dsimp only; rw [he1, he2, ← neg_mul, ← map_neg]
    congr 1; congr 1
    rw [fibMod_eq, ZMod.natCast_mod, Nat.cast_sub (le_of_lt (Nat.mod_lt _ hp.pos)),
      ZMod.natCast_self, zero_sub, neg_neg, ZMod.natCast_mod, ZMod.natCast_mod]

private def checkList : ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | i, (n, p, qs) :: rest => (n == i) && checkEntry n p qs && checkList (i + 1) rest

private theorem checkList_sound :
    ∀ (i : ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ))),
      checkList i L = true →
      ∀ n, i ≤ n → n < i + L.length →
        ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + 12 ∧ Irreducible (OMA.S_oeis_a220947.f p n)
  | _, [], _, _, hi, hlt => by simp at hlt; omega
  | i, (m, p, qs) :: rest, h, n, hi, hlt => by
    simp only [checkList, Bool.and_eq_true, beq_iff_eq] at h
    rcases eq_or_lt_of_le hi with rfl | hgt
    · rw [h.1.1] at h
      exact ⟨p, checkEntry_sound h.1.2⟩
    · simp only [List.length_cons] at hlt
      exact checkList_sound (i + 1) rest h.2 n (by omega) (by omega)

private def w0 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1, 2, []),
  (2, 3, [(2, 8193)])
]

set_option maxRecDepth 8192 in
private theorem ok0 : checkList 1 w0 = true := by decide +kernel

private def w1 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (3, 2, [(3, 4096)]),
  (4, 11, [(2, 481086672900)])
]

set_option maxRecDepth 8192 in
private theorem ok1 : checkList 3 w1 = true := by decide +kernel

private def w2 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (5, 3, [(5, 562949986975746)]),
  (6, 2, [(2, 1), (3, 16781312)])
]

set_option maxRecDepth 8192 in
private theorem ok2 : checkList 5 w2 = true := by decide +kernel

private def w3 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (7, 5, [(7, 14169405854705558495232)]),
  (8, 3, [(2, 19352260152924427748646913)])
]

set_option maxRecDepth 8192 in
private theorem ok3 : checkList 7 w3 = true := by decide +kernel

private def w4 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (9, 2, [(3, 1153202979583561729)]),
  (10, 11, [(2, 2596544705493850951740126002192389), (5, 1298074292004959363313453750067209)])
]

set_option maxRecDepth 8192 in
private theorem ok4 : checkList 9 w4 = true := by decide +kernel

private def w5 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (11, 5, [(11, 1330526386970246965676568368644112385)]),
  (12, 41, [(2, 157941538002626268724095114765439139393543), (3, 217812625390433815224267593499257851645959)])
]

set_option maxRecDepth 8192 in
private theorem ok5 : checkList 11 w5 = true := by decide +kernel

private def w6 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (13, 181, [(13, 892606941462235291381764163244530353091969076)]),
  (14, 31, [(2, 2557873227978092686214026933205310214092550639616), (7, 1644746925989361181176116227603281755191627526173)])
]

set_option maxRecDepth 8192 in
private theorem ok6 : checkList 13 w6 = true := by decide +kernel

private def w7 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (15, 73, [(3, 3373238081983684714255966114884447428644931534700606), (5, 22449213502796657159035367898538543374960600970960896)]),
  (16, 89, [(2, 93508051996334876667144703249389086991657893165523058712)])
]

set_option maxRecDepth 8192 in
private theorem ok7 : checkList 15 w7 = true := by decide +kernel

private def w8 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (17, 5, [(17, 25114538046417497960432846572095612530758959623398297178116)]),
  (18, 7, [(2, 154284892750539414808613213353779824236928836076956762006118404), (3, 102856589037542728717452472168829615581009063459370065436094464)])
]

set_option maxRecDepth 8192 in
private theorem ok8 : checkList 17 w8 = true := by decide +kernel

private def w9 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (19, 71, [(19, 5055812909296969154083368630939843185261011875343838812912476078150)]),
  (20, 11, [(2, 947939198902589945628291077989221064008958094005184499546834632704), (5, 2588576334907487016400836588385096774543107546056373760347837153976322)])
]

set_option maxRecDepth 8192 in
private theorem ok9 : checkList 19 w9 = true := by decide +kernel

private def w10 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (21, 29, [(3, 44180237899865192984740253196277041272734583184697813623100343637866725391), (7, 8844157954045246023128552032985577818262164865013189378139937986387709953)]),
  (22, 5, [(2, 7242306549991159189634364638160524615033024625382343088819920834184179879939), (11, 7242306118631909677467928830840678449781602819755392748821583013928322994179)])
]

set_option maxRecDepth 8192 in
private theorem ok10 : checkList 21 w10 = true := by decide +kernel

private def w11 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (23, 193, [(23, 1097911726948836177501780282468818178429654587958601802438142256903625432988487772)]),
  (24, 41, [(2, 1215235407458130412246312945341704482726714986267910435636728716517392391147530317827), (3, 1578418496674458433790727463361599540765090342036418785899235062316382958704960622613)])
]

set_option maxRecDepth 8192 in
private theorem ok11 : checkList 23 w11 = true := by decide +kernel

private def w12 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (25, 89, [(5, 5472256503167211086486777506873461537699970116254031599226435365575535911442426951405644)]),
  (26, 61, [(2, 44814798037348401900516776978272330992306620801392092625098249754421891387132533907545686028), (13, 99839133622858368177764945125279481031315294275810241416723559578730369666154673008655134740)])
]

set_option maxRecDepth 8192 in
private theorem ok12 : checkList 25 w12 = true := by decide +kernel

private def w13 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (27, 2, [(3, 8343699856510708232143309770836274354724813555070323749405576727483689371330271492187684343809)]),
  (28, 43, [(2, 854686849961018831408975504032798901539032817769799979998355147508199055831304509816281970751123479), (7, 1059750004115723158647229640166919524046251129513150318557271495133003952641830829269627411101732890)])
]

set_option maxRecDepth 8192 in
private theorem ok13 : checkList 27 w13 = true := by decide +kernel

private def w14 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (29, 3, [(29, 279968109459625239098322408908670125211566109024450109354537206745244550435171563750443562699145084930)]),
  (30, 31, [(2, 10321444649318075647287908708214231670370466085597119002393223447795313795051434416506379166333489949827087), (3, 4016842963100530256367230011622695474618871273578561424054106228303793335313087783098695696274898938880026), (5, 13191117019044630116302395518754307775047874617928074318141889725390422499454713602258119666585901820141578)])
]

set_option maxRecDepth 8192 in
private theorem ok14 : checkList 29 w14 = true := by decide +kernel

private def w15 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (31, 13, [(31, 11744433038138757527912687250222729904909298535705536848574900393694801551053826527117679169310639747479130112)]),
  (32, 191, [(2, 1067926986897790229061060972092814233591419366112973791459273065769938850464351038914126602581977474355363676823656)])
]

set_option maxRecDepth 8192 in
private theorem ok15 : checkList 31 w15 = true := by decide +kernel

private def w16 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (33, 2, [(3, 2348542582808017364164071547428726530487267832897801114359866911577161833452533526806937295986403292238315520), (11, 9621978961764412965187626395132727819281312354272896415878540726912733674232275434846753822182550204837286383617)]),
  (34, 61, [(2, 8232576668964774464829139796651430742529017870258870638203063543057541486336382039380725121277909033328455518432893513768), (17, 2907238115880503567360186896159892269797681949858923655063307630037669432680625954140417510241851888965343775727466729476)])
]

set_option maxRecDepth 8192 in
private theorem ok16 : checkList 33 w16 = true := by decide +kernel

private def w17 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (35, 103, [(5, 9923910047792196421440544207344021054140786840862762225585329263807265143293543084062718305409782969080631417183898087845949), (7, 59506983131542305811544412108572029592855617926453926587094353915179225432035721551835665361080187049123332624946784329031702)]),
  (36, 97, [(2, 67741049346561487132431044488357622747039305003825487424180810720025760367832704510912493823085910269469972050057272354408878134), (3, 132730128020307917571394338909399588718150216099384809848221336575974955121855072210443664698438201406031489483699398720499085313)])
]

set_option maxRecDepth 8192 in
private theorem ok17 : checkList 35 w17 = true := by decide +kernel

private def w18 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (37, 103, [(37, 11310014505125715810227152866143046079466593349691334303968559601843240721680394711146355958627563528629975066199681171116865486889)]),
  (38, 47, [(2, 454584774193302651290987344154821841805525429356757351588680670309904122293399372295445285913682502152277229356442731545916697529651228), (19, 454362955218924531484829943058776825060667523765172539190039693940918261167572953334710402834582252963437593399316850473603221306785831)])
]

set_option maxRecDepth 8192 in
private theorem ok18 : checkList 37 w18 = true := by decide +kernel

private def w19 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (39, 383, [(3, 37586877828568778123014058519338758141074866544278953900224611453644066832189274217732872338544277028362915271064514592277566508087920091403), (13, 14527054837003257428974076713038847513663024541683436935077364662141904263144573151453244316852490474280710304666338265198556645145560580299)]),
  (40, 367, [(2, 33553583124736538218682698172763964090673788808399244643485321529440833080706670381863531593876787176005301870846395102817427007943671124824117), (5, 178406835830701276347423742096767542773889767327540970641203951956333745038495451069731694614817395891965991289992234135997014973636389028868110)])
]

set_option maxRecDepth 8192 in
private theorem ok19 : checkList 39 w19 = true := by decide +kernel

private def w20 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (41, 89, [(41, 71842142668900391726502823705205318929874412444847636605955884695697276292083331679713468545626528805502651768860083716882213823171422068882624520)]),
  (42, 17, [(2, 179032289270376482505727549076191182834168431817395974560634676825578775500647122903596166276379250751317298184973217214020344220365268657836738523140), (3, 63980246449224916999438933126092456067337465777309955778755092463467572106267875210027552866903177754143604124132021575279850229305245340060860022785), (7, 127894919407595196778803249311457216985799609727966447436282482780642790112650342282146909916144609241143718489666160709730847922154299163168219357185)])
]

set_option maxRecDepth 8192 in
private theorem ok20 : checkList 41 w20 = true := by decide +kernel

private def w21 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (43, 191, [(43, 4871764640971377410584879107132777099340331527040328093175658906084143957157481137388260897203656725005331753665371528691381173832823725461092249958129727)]),
  (44, 1627, [(2, 24100284853790320823018321617937915252884347454335854555104119276018522938705877755104361907319972193732671107651093669030526403697141619655105431851061958130), (11, 198252579153167938864895678975520123831079569764223747619705750317582705952645631064576364613393474044937128586629670799286076952437871069845969381275832197174)])
]

set_option maxRecDepth 8192 in
private theorem ok21 : checkList 43 w21 = true := by decide +kernel

private def w22 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (45, 193, [(3, 81732719524134568244552283086835481847048467703288316547426536086240044766490978387885345825856261427461074891800163730679880008490020135847692014546829607170103), (5, 140611223047469365383776062816073382680609583638771034033446334078979745457179389705601112823046668156262041044502225858764080547062434841004686619052247616200788)]),
  (46, 163, [(2, 28924880510301947773715629038664960813969784544812813243607930566822391447963594640653183700254821467048300658204711116654700847965136597469687763255946890399015069), (23, 136767013468553082331580839900683913568676556882857435815305948678740871714558265002484817072117833250802900384856380573889627293710856582615056549360439335869550620)])
]

set_option maxRecDepth 8192 in
private theorem ok22 : checkList 45 w22 = true := by decide +kernel

private def w23 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (47, 5, [(47, 44233322185766010082810555212952262425969757118337457380247189124733887969549897311406295486444669630286270531425428409043588538052081631232760225860142996138816970752)]),
  (48, 337, [(2, 5618678901226401617639809988733045760962078393659475416567771183750687972460995424164966654033172561218969677055661013990594824726210414815717958683929191913260084712362201), (3, 6159519728039206458338924342590293037995948687004132819767423232968504766664494694772788170187048553057960210242007943651983496464905297643735852735871311981607450369695917)])
]

set_option maxRecDepth 8192 in
private theorem ok23 : checkList 47 w23 = true := by decide +kernel

private def w24 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (49, 349, [(7, 22523372573480643309433130559221084444274195198659400799273819485859981157608209352477053092528754458796418137936347148099583788054513911529345059028526205355055666258791931921)]),
  (50, 23, [(2, 14184151435821073691358710651061867572314677623660926529942782668579302413500125307723978759080734620967597872665373198183289330289753706367693971660736879067252165976830328758272), (5, 19248488555145745887198145334064770152015391389924698525285540065346197117209312853815783064582716542671652357776395145213145145468367004160100350046587861305670809570754250678288)])
]

set_option maxRecDepth 8192 in
private theorem ok24 : checkList 49 w24 = true := by decide +kernel

private def w25 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (51, 149, [(3, 195127556376248936631192212726850448164908225927147054355589398854386953853272203623195228552588657720805835517697772263532680976679357215227790469966433611869503998687583195172577302), (17, 83101781202155421707975670099466609726696223376220058796021497482600043395330897107398298745634167193588133426107731345286960180858104238773063771454261871295275298961596103462965)]),
  (52, 193, [(2, 2702538010092302629341561352109613806868602000110160219328179297973158342288687666507016515730281850609508905997683879035882784848276115918927199518939516166822919242431338296850428129408), (13, 1870149513772572329709209732231867454806837930540064764616537594574619470355733505318599367617791874231584536918152794314293308050166691507173468496329359510672327387530520756833617027223)])
]

set_option maxRecDepth 8192 in
private theorem ok25 : checkList 51 w25 = true := by decide +kernel

private def w26 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (53, 199, [(53, 6823415316881501047532940917846880755774727177432781781935141963239276652731085121639003467713592887805015143062802223362914688634512690741965642409056596816045798212621465847074610117017786)]),
  (54, 233, [(2, 62175856019769819694197110547469551105963178388093847185923051421873149429713631901644157797418876282455528741767881065090407290190189250829061193697460375661979243541966236552406977741454684211), (3, 46777758391388558289046279380096472737765433291734745156894791328816142862074942751167529347683793766552361834772347317760246184421902138267109948671674037912602448491839905817989328224897224796)])
]

set_option maxRecDepth 8192 in
private theorem ok26 : checkList 53 w26 = true := by decide +kernel

private def w27 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (55, 173, [(5, 128527094586372793569720640886072131332887484675389789574483944291639006360981768267798965796660949162098375953028032468675428788982929338379088143768299737154538166104997030635881122312473775714356), (11, 174038583488983586559775096358397790504839453004318384583991272655913544466308440140287794767549431141944436492119670104600346700688607949784907363636178882848343468001410042170852150524753394155538)]),
  (56, 617, [(2, 1650677928673328784783053259651976923910676715883085523121778056712066522491411499302780653452697739833310143328218443883059238928211474267974813674804215234735037190276223190775537631711802124076962297), (7, 756489821214352183247689073359922227248082593416566784460265729141980064455950454977358657445275458177902316041914957734748795225641684992971718688268460125811209242476248663943198066393071275196068021)])
]

set_option maxRecDepth 8192 in
private theorem ok27 : checkList 55 w27 = true := by decide +kernel

private def w28 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (57, 593, [(3, 11112528913148210396129554165413843454685691178229193386116514370753452498676291687381900998346069367119349040812182835882032903223647306460595619167599563863610854451706129704842691134963890547287115755876), (19, 1725019514785481355924700151692882068593509835978363255825393545204040961700530720808853696908583526264264923730945214378158043539739025973522301579999807459064764061446698271964622204890316757189142401183)]),
  (58, 59, [(2, 2568523911804104567197760058243819480439985333056498602173185976771130332970232548233223126132160095938585715377247068681471200658277333159864697303508379638741716693823166229926966044006416888611056661012509), (29, 321268891962871285787068632749635645456447087523372417059470203525991216533940202027728560301891857053847600190230311410566651119001553530211047283662942389374411660056810477521474153918678229782526463025209)])
]

set_option maxRecDepth 8192 in
private theorem ok28 : checkList 57 w28 = true := by decide +kernel

private def w29 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (59, 113, [(59, 1977849105696955426537676236508919603428647085705097536644728955451944196751457085674714022957090302712261134663749997116350617367705379788008813881617122191039785340720954090270340144702012208652828049657782358)]),
  (60, 151, [(2, 102346797009653534867052017337095861919871928635434793218951545592467930790121212140381843826548637577778970970236126344411221850761768432183042949534635482756532926750414011907150535140446341640923721111826593972326), (3, 144091895771339979627929032808187679577633912871513184596356744140028170453031656757085647394233242099142585753823409267449210815757805560577115147745175786405091853511208353882677314617991697005367424517713860898944), (5, 32332088456500357977338022715502223570647245101265616411511727681966046244596945055442707989585623716395329545327076202172136155481101223186877912233713806994970864405787557007758161915584093114388816226958327611534)])
]

set_option maxRecDepth 8192 in
private theorem ok29 : checkList 59 w29 = true := by decide +kernel

private def w30 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (61, 197, [(61, 838558244727465388596189877593908105656837156590812206074201181331778469377149696071075365483745474787191387332736600400788384773293123763935167212007517412936373394355989650280505664630395061894107158166200676436684918)]),
  (62, 29, [(2, 587510748276520554870560909792803766368794325536156383525509470675048872271608758333111525957250938216889242979559714950074834300589184612453406786089229501617492402885578853727336347224305312731940081017880385939090522117), (31, 90390534878606009983148514697664686423331542133576395753879326185684258503878568015788198343285309930055976650091324580891184180885338355736595637455893953020751101062395331167660280563766067277330707295199101837643956233)])
]

set_option maxRecDepth 8192 in
private theorem ok30 : checkList 61 w30 = true := by decide +kernel

private def w31 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (63, 131, [(3, 2036385285528000382176944656471513884959459389402959030662558852942820893768436848889626384430423449610584596812445783674792025690855885347479207463732252027815045743298948038897254885642642508134133129665520191582327774863443), (7, 5182201635893004728153715123547643703230660533270519843437609540271213516902555228331213135965681063032340771896517303055825774908353840479721235446368674568489081098175605336903105654902632538080414067712836032880166467498043)]),
  (64, 569, [(2, 176671645990389911204925839738844362005828057185715827408127379800976870384209215775966246413122172497221062882385559111986365184686777854573229199242758067771535836999259502428610986571668276615076817645101383782437264898741170303)])
]

set_option maxRecDepth 8192 in
private theorem ok31 : checkList 63 w31 = true := by decide +kernel

private def w32 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (65, 863, [(5, 417757064229013379752952347248759122932168218526241531217133971633715375342047716480226647087612818365517112038733910464962091058090050493827234341795290866249061096884575868696836753063009316841854622830834633551318160242951575445748), (13, 1013886079068290565827352563573150631537683101218361483521319611421563640544946601993415875472306457084493572036446875950774252180922062305024641887299546173641238337221782775716255270340071153326450027057796161905066308225912576483912)]),
  (66, 61, [(2, 120871302901529826362576680521842303618640939862946991320014355809317996011348794579196507258036659706190511244552512070527580428428933277918352586563654359649739742626534226764217209069563767145423454064606871029525807912737286190714886), (3, 222590746780246026131649647064102917349361296237013613491764360521083775277290971783031253049538198949037883122860845684431958810121867479280775330726066442815637119108393615954593744156082873465125052675734242189683814204755265787539464), (11, 19094442760188888402204539086408177423168108644721145220676266114268044402131981951010083956763027226308535496776441368662823103858625647266195513280952959706024617217080072578192591937646834504017586631343948979271400197277298131697721)])
]

set_option maxRecDepth 8192 in
private theorem ok32 : checkList 65 w32 = true := by decide +kernel

private def w33 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (67, 71, [(67, 312849386361904132064127570058887597565843657687100135395885429513886940946040453027741070767453993656661473764543873255050530408785836221844246234183496466827239078978025651173601039899548874813932219585865082493505120415655180852164399123)]),
  (68, 269, [(2, 2563461831387393269142565638388195814980130199217050276734001732595243061669243420023376420312930341183705884809053174176561693564505220606824534233965598245447258976802986137877685862007829327649555425952274697959761454811038732776690858447045), (17, 4801804141515751325465434193874197254570928769418917531229075741173284129564013032992476941712624062957432123997903187916073896540068167780597105410362143693154123979706597466894200737215314514920879482673194951894381791777797576778012932374632)])
]

set_option maxRecDepth 8192 in
private theorem ok33 : checkList 67 w33 = true := by decide +kernel

private def w34 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (69, 659, [(3, 29319634200367822630424278734640699490241002766465442133565634851503955009149488599403244123495951531341156121651145914681567632207676619130260733789564821416557678094793766712578590870831461585046621565557482628856500840085028601715507075121205565), (23, 38519789087414076478723453689036956853883739159893306298623332328178185363448192723669409849562029499708130691609274745325583570058469188732409458355416835610164052014341578550166749669144289983810756806420205699726041393681512291843630027726164047)]),
  (70, 71, [(2, 68019586903033974660297889286270484106355160326100087584559737758500226247180606598529403493112016772503965297214518296210537530140062378972413778561361349325284379500149231828754371283097757835444505159524846639788342228771859135636677966553084616739), (5, 110988867975214925595472731415688605523475596805459388236501465043545488178901365207270687871826736002345332019503730504554343780657551338576608743398824419581466872387287968041819420606697449597804539311856473643659240389927555005446611310571247919115), (7, 112780548410810374864969247130323204918599496082650962619901323384554762092285702004392777701219506067904400330692311911163806807879632587028498538294305334499084735328120959432855929561204061276649054162681375394466640464458628629779861551042424758282)])
]

set_option maxRecDepth 8192 in
private theorem ok34 : checkList 69 w34 = true := by decide +kernel

private def w35 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (71, 53, [(71, 308011429560206827947079341953135601344134892976816487726326779611444782976613172629431232394348728892565034052223899006300468862221947193518643866652912182116411033281963992113042964062573319542866405512676500460377255661792741522649737431867397138083868)]),
  (72, 241, [(2, 510635816674632806636367912832627228966083249346853579890855126742680376503560356756629696750014368716272285581451414451109447831087087948920709440567950050624854637485598560459799432469530411843570010931503390602866357762320429690242993206891843510657228981), (3, 5797327956279611051072857552333342210417071505839418784969870645960518439005701109526147143746579201203034178294078297340308169164920120630882542482238710173135504032982574056953792704385065937384873478497543436029409992601785668142162546027414150739665764566)])
]

set_option maxRecDepth 8192 in
private theorem ok35 : checkList 71 w35 = true := by decide +kernel

private def w36 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (73, 463, [(73, 19196690926730105989200760077021503550465519047819179331332969760050840850799599162381259562324108981025012841825806002760801615788841144235565112540310273077851562854269934854521734671218367761326963428195393737521022329912774035956946646800798530224065816641568)]),
  (74, 1213, [(2, 62586989156094557440843197697152473708303973392911149308172421229920889854591714509503261405215297785813230317729153770059229355183111681760064851788480478718294032665413269368844509321113061662176390316790337514281292212899584469903883008503856784587761065229935804), (37, 311386306258696456128086338742770985206631476735303797768709829661512350422750528650065439531096547920791092588150348997518711478935800049277529435230341785277706058574894983735739423473731222426003854684697878581895427015163521091336481186884242844771538263595487304)])
]

set_option maxRecDepth 8192 in
private theorem ok36 : checkList 73 w36 = true := by decide +kernel

private def w37 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (75, 1129, [(3, 741057212903414590045527836704692452617363508418447320610433965607461181582691464551504283853404707935428577432458170360860800515225193184023761267500864949964385464170415923273213003816296265485644848015764247448847555085571830684108444775704776780174199593408458912337), (5, 1188934780894723948123583193988523889098067143089313611094075282916880628317713599528673738768881629640652705603733963400268214008770185581596750260625353631648639899968228311969565402879639925354947535423318290033913921539772921925812117984499399489768312934723440963818)]),
  (76, 181, [(2, 1471116640096398127264793049568263673287932295782822756344169934717546379385194532553838982720185193718335714284663856440023390450152397997891702575677580160047944864433598987182053276400600668863102265312618084210229691850828050272954498143603123250718926229832517049270285), (19, 1403482551661733998699811683111336834789530947692325037952778923966224362849047873124080595010618431000807431388900674309422123851186185843899002932351038355498696914977140207328530069421114923853109866512365772924507260983118809871614613523409185770128362996401722054197401)])
]

set_option maxRecDepth 8192 in
private theorem ok37 : checkList 75 w37 = true := by decide +kernel

private def w38 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (77, 3, [(7, 8454777156570810696850284105719240085161678408531566911894146582331228692828289793455007520003440702940487844484048274825267004558917654701304549413427426146820095221271004390126943174996817624679188140040560772648951592265768052150557444139714454797553288816767983951872), (11, 69253075561666419048429986829695118783071979168656379731783891887757180832597464965224151493944861760027338610080996365510831071230373368848581605916826783885220179536107929622394003374477471474126388606267228231180219186606522013859802913010435846405190734670735583781847040)]),
  (78, 79, [(2, 5956318852588385822737333445917606135087123252486890797768853104346877543837223545448696012636505005067999135628713113701132071888072759838966248075133242295288025585254344628463020718732270996719482818737871299561020165415470739822577832608154242392677136809504642906013850460199), (3, 2413002463940375831014447042171348494713157017525196987721180442078517396984325214223575954459801937147518427044554671512304170580881190455939749630864629977363450378425042547008291504212889061014206580164464450847290848281201074546437646631533067349895345960571490421436066357312), (13, 7517785220309600383257317412152347707056644779626657042755162788486650390737582108406809678293982196944700207606587608300391149167307637559963610257013265396678733877639867266856902928471396759573778671896957822121645919289428632916517810920884542941990843867595968325929367035932)])
]

set_option maxRecDepth 8192 in
private theorem ok38 : checkList 77 w38 = true := by decide +kernel

private def w39 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (79, 241, [(79, 56928130947417003782006878249818091181790168875540757877713827507167149131832112257028936276090807408585017346752953541885651543157630019049201570168729937963687501101423736436400382512092512321575115172236505813230196953369408576281154428061158389737359353889362308617098585035890704)]),
  (80, 1303, [(2, 752384699636678328243884231918359319368536566102545760527867379820232129995046466213074489260780540714436048084348603237460921537794762030025882476370014108315411256835531308035150962362652055057706593672271675273104304655428518945254315299490637313614697493082561724689687030998623572910), (5, 882847236738531455267144784858365165002578768722924599927311872329510130678549007207790493853608394835310978452879607606886229291817868486974455557090868409053717147404957487453600867484357479164223638840279457196727858398386591560903369865807836005099060509387722735996901329959423419595)])
]

set_option maxRecDepth 8192 in
private theorem ok39 : checkList 79 w39 = true := by decide +kernel

private def w40 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (81, 157, [(3, 273013948986249071912589214111537967377701250920837956112883315250052982748394404093388501479451978074177305452336892668125974774186848788298785348301765292740069790542240024454649006298689585184916722438308277450929836092673455530493271940159603335004146087596472067713028797378481300766817)]),
  (82, 17, [(2, 479138132480248937671159113538498161449970646994670253285856359960498413378682124090121281016128466670501620002891040761948356847327766658532165521996464098812788063947790067270605470017130416644186754953909038101954259373587999833674314250056154732384384334354248628814802052577348253682520077), (41, 479099155983818751047444830292967247229543964147748009464797989374049516499795915998661655344194250090264677730427872442887212671251957926712854284317939483180348048405218772799451825780922721058706928127029722855073227420128028981034756457597593698617100468679303547208944548960449702748291082)])
]

set_option maxRecDepth 8192 in
private theorem ok40 : checkList 81 w40 = true := by decide +kernel

private def w41 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (83, 1559, [(83, 225504848274639403790238670817856120676844678042608992788059588658983754965060463585897720497942490728837723441073184878153702759331568860989148705961359452521479516955409283165701820694352655598547312534670113089599645624584406767951406888830098175910461327178067029741124262172979776833046231180057)]),
  (84, 569, [(2, 331576946123014892553531577780511397924277881408664313278458655636430327700842419199837658542694485458327863786935472662299240096654068855547896721671669996341987801923800661705003315625240613194446107417533285889825349289663791025975248137833064160851716965978880703161376793936281504016937660234809589), (3, 153360495644527888747131338196989797506209513545262898245935564523608981336973733877191211132771835973982608546248507008430648187075737573368963073125371508176942935784509921607899118360885961448428086237632494069381729422737394323258145793003000661364159478573791512368319920239083024451934948683362794), (7, 255908538865554633670291001238096788860577645945174044434447039404458490700325020541982904446122035593060968045097425948289900854811448092624407101734447057772073057986961751090580871490744001033009425466871132527699764789455585098725898209056592511978765694590978057611720444563746970760485945378525483)])
]

set_option maxRecDepth 8192 in
private theorem ok41 : checkList 83 w41 = true := by decide +kernel

private def w42 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (85, 241, [(5, 400625715172993699828168529272655924337867952877561363035265420552177373350138437538575639369867096495828139804639020013382049134110482541004514648463333924901157467603382815134476060511857267659977533326276751741976285197211856363536807173467898361454463811311213392142748012423307787549742928326652420145), (17, 337491063794588587579922087960812515095440039386684773864078008300188900048535124621505143419099381184446458503443181250754485637396903003579243566101154813456677972631608491772854250205784641178153847076466794811721211224558587328868886066869369393855049482169669347587804130647226479334537998244130402311)]),
  (86, 17, [(2, 112355824948851151587157162467480439196964066519910223168075460723193249778343907808509485229664839668269532379216961284760170919878858272167943996163594255675825311082095461696221699090983924559135971098522510350228198786375044163739661030702711161424443779183678558925316493030125658479775985331030865252361), (43, 56213578976902243957554843743759805650524587378851938501841295233655742261192195082847287260515250710561124998541159102772030363881606167683661298407897504499234952579826386743668868642618766585044733824836206459806454909465969076391420652601726577293024388300945466615691916606710252716992427809096608043016)])
]

set_option maxRecDepth 8192 in
private theorem ok42 : checkList 85 w42 = true := by decide +kernel

private def w43 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (87, 11, [(3, 230217088058232730855995616011156793265640232279284917426221247636829528371647332052108380302395688913126743809691140519488473188106553902338230593826995382539475793469481476550342039855461214899382781228429050832500533260416778300122176701389309458216938811819526253760344279433348597911743719302365842707087360), (29, 56177911804160528821713528831548122859382454809988240327830168034005223363334447792991364603867143906633037154091829594593148158661465175636021198337972545035278052922933616653488993849172016551677341859951378899535603054094985877691037796508469805804435510102334404945775879038367775448214584800951650000906)]),
  (88, 179, [(2, 20171855511095728801955146542049175501779964293363493558866458581656666145771253515245278894695789163194095090458790267851312765804195457152051811710383363463285841544124690924810649226584428954414811624137572848718998567866682895276507214674303884334029973021739472117178643237324501943298108976949762974458143084559), (11, 22243258717520095348918779698404485329489700505684214025335049636272044992763820052049071604481861447041459043760246739528627481093471208772464557787003957836434425003481949525847924565020883871572886839615269167490607071942012995170543006701800808281995506350225613883008712454457703528454514570459553516036406399034)])
]

set_option maxRecDepth 8192 in
private theorem ok43 : checkList 87 w43 = true := by decide +kernel

private def w44 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (89, 277, [(89, 118950669736956304080671873629923362305792302252828957038259483897913598966047011916376215486356717858817018957283721190729675894250879626366747551731008036722180973684723257739538478028236604355919513179308459381546172849757020016378691181243516739537689313764269781888727994353586548539470191985705045356800323262709816)]),
  (90, 2339, [(2, 589735748937845337231358259911774285301146417100391466158264211267143998002004347572798748402395296470291358738552310065469538905098630354217759136733099189229389458508082458763196803105916830279230732069683811773335302304358838632210029528387733057080728441692941472856934403056309923329666399610059291348859405224264876163), (3, 3909385440882085882618794144733899714060930871835993842607816350707181651517504597608608043794420568900804273951582259434803213489580347893400523948928232800058091629333949355531573227280241931087302487703517013809417966115279578264960883932581817311759385022467698269160809630052664224481001924214796829596962480723902400249), (5, 5507329614208855224294006180100499675935781939197841296145772508705440701506812440009431709306025608190194940350218476604154605717047826783041315658587830991470278131036527485149548988093829606210799371719404271213094571082395681611646889731949128668661515884543089079235200303350667177394640424666498346000631698931805611308)])
]

set_option maxRecDepth 8192 in
private theorem ok44 : checkList 89 w44 = true := by decide +kernel

private def w45 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (91, 5, [(7, 12650141397304352222185312080532017738831355976029332006189428127621970476973314951015916161839444359079763243430683923080193547730293203975443837563693681665316239599586640519180757068990593041640116848731824862180686968435395273167074817183811787331806823142798252236077429018237587156487406506159017289850153914823876612), (13, 9490694791122392702868851099149548918969856725154520978017398170730010517905974352151682826641447156713961670008979542815246569089491634708858862826410108080908719906907069878263683683974218320026883311288225835008046587584067579691558540131800410327460781319368670495564750329136039521440683099776654228718239107497590785)]),
  (92, 809, [(2, 33860000823622883917956852416596213883822477793600327065933330362976361799824259598723150582168752141322844505254449010094480432502843693670751223307527254812385675927061628847960651769008022035307081573459524854288390630885079754306053473960643893299920844875636564368134158287848183594074908090995097711066185943059566526190284917), (23, 42610655684696167187464949196236197521353123481480698526288251212553973030209160410724230133681652013530467575150043796133269354586642879070830332433194629740267482548116113123252886895286783174606169201439828317962816263681535203879954616002419590856340086368345085581415126182385633146860091760080724987647411277654615276729475813)])
]

set_option maxRecDepth 8192 in
private theorem ok45 : checkList 91 w45 = true := by decide +kernel

private def w46 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (93, 719, [(3, 26546569789730312248955050755398468526923245886499089548709497694876399558025205109519936879720147372341439439935489800014845370167269474709400989613905273920851846129404010533947018767591518200615290877794617177095236893582350681709133479075267231123150950181457639500670144436448441990017466759243116522179183077042235380985448603985), (31, 126075098510642639667793827382162079784486556540983359021548792524827234652021644443549363733321308632412277386509218761861179761584483938188633520645045618687846695091409644742077007058874355422118194317459359010034288926744247220859213556493979896397445779469747974518207493982286822997070441608664059631070221493250103032093681992281)]),
  (94, 607, [(2, 345404030280539055841942899337772894817006190583829165330146289882067129883615607482731942621391672128323114348741331970414525578422441328029231267693960947779591910308148179318347300783317876560306283228425214221907252583110654899758513574737634420193904274888857010231200943501648935529194981743451984656579228219926896538612971895611886), (47, 51737272411162441170413154999981231983168613111604020390727085106790683849222061203519842691873173232317371246208644101953252539981682801802249382659698492055401368230847618737885483903388179113901725084138920846313134629683222448884164116627340702407539675290967578914146040118507113125569033540697496502308761211757634411977378321629549)])
]

set_option maxRecDepth 8192 in
private theorem ok46 : checkList 93 w46 = true := by decide +kernel

private def w47 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (95, 1123, [(5, 566022162551256161406064766628333228917874745524245592201501052376096293438787763989781077193162809809561493341917899106872854996016247773341705555882162728354494377232382025063776141825655789515205831928821857349592273318565229841882703779564859068463593748103940586393454589824827804592694136684184230353412590689072689836212455390511317902), (19, 1553917145984246636609712397651113423955874898952575928571614541576062969909077405819019350749925435450756478072864818864170240768073414800875578641034325062983830741328989746111649509470385137241313520436152782693886829071494393238012812410536836776552195283505655349317238925373885032647141182568410736923744746933796725174363930842332668073)]),
  (96, 2, [(2, 14938296421658661581693278289260827885162553355248322900474238156927543908880295719710080993274325893890110425711860451958528316679433566732136780119488519614568888577798693114730649119715433078410179488779596783674063714621129211191312021998220939343997086111542137210722097399430813778962746859290640622141744150928263745672432147140276387840), (3, 14934651156982943626662210568996098401511601383587091105311709844608746226500548813847697510242849414779905827116628843373627249459925877364104187854911153605416872461999065322029169942212045649555025578299471154984893289653801559344823261307900407537648591076184228579266650770571623174314621118973660988571121361872812928544547730608420294657)])
]

set_option maxRecDepth 8192 in
private theorem ok47 : checkList 95 w47 = true := by decide +kernel

private def w48 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (97, 109, [(97, 5567473491523846359867344673621553690365095028279381224416782915175235357769414183914415014810838937208220942708820329498007551575243509984423068839888792228332946967791902177138972038454814463835756871254901587262421718507180591227088347522801415915345752916452234685278343146475632102104675281910017579978319095145362340255880563341913593041252380)]),
  (98, 239, [(2, 35092669419542231969377529617939129857278218007670237259803287029232927452079559825621638917833319242637257300408329004172990614122970685121152898784155307345929061744794611335565964078032798327752404559948559737679459452476303714804407671127784339488257908808716600226593322747721312730392852967901518052811811459513751796936947108480682962941486141551), (7, 28565338506603644757332395292177180762846270919440988918788989926934493671231796689373002901436932575704957448231130316587078166949075010504319672921165642444162425109707728770196930493406152432586722316691833147956321332043714795025042553661902411697902618753058654325803354148388344327556502222805294299556238625298613588588623036954398346272397557954)])
]

set_option maxRecDepth 8192 in
private theorem ok48 : checkList 97 w48 = true := by decide +kernel

private def w49 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (99, 419, [(3, 92386690669574239527987257738490464408284193776735960535111269920693705904177351357238916701912674652670455490269641017398540101303446729347222205715752867392904264618673682505320073165120640318732375620099984045920518205239015203315672793442735398032111765573047027110676829157456763024827564441965081153830860529316150359016737763691054763752058529030305), (11, 419803615426789283825517366053976792892868269599417259438631673307900206354540527704499365192597269249756953359334051061271093287873268836489534934906007181723066279283667761520136728321857906600078682667588685261496870446258352670561593196481303451998800704131643397251000767222897183830777317499896223923585821594643198249772073068091003812530367297646905)]),
  (100, 479, [(2, 80139779141489614503413964761805666698121123529246224549994559306017090288093229274573213525416711973835726890340587365334837912614029719406739934958035535208992654457199245081180365313169927012900022741388528444839004482945648956944153305230654727560592147160580505811939729691726892822116966583355893488424444539579953219597302726000029402648584966550266063), (5, 1812248126038595650294578552121331450167545776871222969284493339888396361944770611824734173311656344593246006025302550400416626832813529088827252077061801900802191862205582233052238309376548720436336842035007443012943206601926510134038865638199836329350617286179820992333578555162749589709930838494208962934159343659542477632907771506230545711469388792251003353)])
]

set_option maxRecDepth 8192 in
private theorem ok49 : checkList 99 w49 = true := by decide +kernel

end OMAProofA220947

theorem OMA.solution : OMA.R_oeis_a220947_R1.H1 := by
  intro n hn1 hn100
  if h_0_24 : n ≤ 50 then
    if h_0_12 : n ≤ 26 then
      if h_0_6 : n ≤ 14 then
        if h_0_3 : n ≤ 8 then
          if h_0_1 : n ≤ 4 then
            if h_0_0 : n ≤ 2 then
              exact OMAProofA220947.checkList_sound 1 OMAProofA220947.w0 OMAProofA220947.ok0 n (by omega) (by rw [show OMAProofA220947.w0.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 3 OMAProofA220947.w1 OMAProofA220947.ok1 n (by omega) (by rw [show OMAProofA220947.w1.length = 2 by decide]; omega)
          else
            if h_2_2 : n ≤ 6 then
              exact OMAProofA220947.checkList_sound 5 OMAProofA220947.w2 OMAProofA220947.ok2 n (by omega) (by rw [show OMAProofA220947.w2.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 7 OMAProofA220947.w3 OMAProofA220947.ok3 n (by omega) (by rw [show OMAProofA220947.w3.length = 2 by decide]; omega)
        else
          if h_4_5 : n ≤ 12 then
            if h_4_4 : n ≤ 10 then
              exact OMAProofA220947.checkList_sound 9 OMAProofA220947.w4 OMAProofA220947.ok4 n (by omega) (by rw [show OMAProofA220947.w4.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 11 OMAProofA220947.w5 OMAProofA220947.ok5 n (by omega) (by rw [show OMAProofA220947.w5.length = 2 by decide]; omega)
          else
            exact OMAProofA220947.checkList_sound 13 OMAProofA220947.w6 OMAProofA220947.ok6 n (by omega) (by rw [show OMAProofA220947.w6.length = 2 by decide]; omega)
      else
        if h_7_9 : n ≤ 20 then
          if h_7_8 : n ≤ 18 then
            if h_7_7 : n ≤ 16 then
              exact OMAProofA220947.checkList_sound 15 OMAProofA220947.w7 OMAProofA220947.ok7 n (by omega) (by rw [show OMAProofA220947.w7.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 17 OMAProofA220947.w8 OMAProofA220947.ok8 n (by omega) (by rw [show OMAProofA220947.w8.length = 2 by decide]; omega)
          else
            exact OMAProofA220947.checkList_sound 19 OMAProofA220947.w9 OMAProofA220947.ok9 n (by omega) (by rw [show OMAProofA220947.w9.length = 2 by decide]; omega)
        else
          if h_10_11 : n ≤ 24 then
            if h_10_10 : n ≤ 22 then
              exact OMAProofA220947.checkList_sound 21 OMAProofA220947.w10 OMAProofA220947.ok10 n (by omega) (by rw [show OMAProofA220947.w10.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 23 OMAProofA220947.w11 OMAProofA220947.ok11 n (by omega) (by rw [show OMAProofA220947.w11.length = 2 by decide]; omega)
          else
            exact OMAProofA220947.checkList_sound 25 OMAProofA220947.w12 OMAProofA220947.ok12 n (by omega) (by rw [show OMAProofA220947.w12.length = 2 by decide]; omega)
    else
      if h_13_18 : n ≤ 38 then
        if h_13_15 : n ≤ 32 then
          if h_13_14 : n ≤ 30 then
            if h_13_13 : n ≤ 28 then
              exact OMAProofA220947.checkList_sound 27 OMAProofA220947.w13 OMAProofA220947.ok13 n (by omega) (by rw [show OMAProofA220947.w13.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 29 OMAProofA220947.w14 OMAProofA220947.ok14 n (by omega) (by rw [show OMAProofA220947.w14.length = 2 by decide]; omega)
          else
            exact OMAProofA220947.checkList_sound 31 OMAProofA220947.w15 OMAProofA220947.ok15 n (by omega) (by rw [show OMAProofA220947.w15.length = 2 by decide]; omega)
        else
          if h_16_17 : n ≤ 36 then
            if h_16_16 : n ≤ 34 then
              exact OMAProofA220947.checkList_sound 33 OMAProofA220947.w16 OMAProofA220947.ok16 n (by omega) (by rw [show OMAProofA220947.w16.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 35 OMAProofA220947.w17 OMAProofA220947.ok17 n (by omega) (by rw [show OMAProofA220947.w17.length = 2 by decide]; omega)
          else
            exact OMAProofA220947.checkList_sound 37 OMAProofA220947.w18 OMAProofA220947.ok18 n (by omega) (by rw [show OMAProofA220947.w18.length = 2 by decide]; omega)
      else
        if h_19_21 : n ≤ 44 then
          if h_19_20 : n ≤ 42 then
            if h_19_19 : n ≤ 40 then
              exact OMAProofA220947.checkList_sound 39 OMAProofA220947.w19 OMAProofA220947.ok19 n (by omega) (by rw [show OMAProofA220947.w19.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 41 OMAProofA220947.w20 OMAProofA220947.ok20 n (by omega) (by rw [show OMAProofA220947.w20.length = 2 by decide]; omega)
          else
            exact OMAProofA220947.checkList_sound 43 OMAProofA220947.w21 OMAProofA220947.ok21 n (by omega) (by rw [show OMAProofA220947.w21.length = 2 by decide]; omega)
        else
          if h_22_23 : n ≤ 48 then
            if h_22_22 : n ≤ 46 then
              exact OMAProofA220947.checkList_sound 45 OMAProofA220947.w22 OMAProofA220947.ok22 n (by omega) (by rw [show OMAProofA220947.w22.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 47 OMAProofA220947.w23 OMAProofA220947.ok23 n (by omega) (by rw [show OMAProofA220947.w23.length = 2 by decide]; omega)
          else
            exact OMAProofA220947.checkList_sound 49 OMAProofA220947.w24 OMAProofA220947.ok24 n (by omega) (by rw [show OMAProofA220947.w24.length = 2 by decide]; omega)
  else
    if h_25_37 : n ≤ 76 then
      if h_25_31 : n ≤ 64 then
        if h_25_28 : n ≤ 58 then
          if h_25_26 : n ≤ 54 then
            if h_25_25 : n ≤ 52 then
              exact OMAProofA220947.checkList_sound 51 OMAProofA220947.w25 OMAProofA220947.ok25 n (by omega) (by rw [show OMAProofA220947.w25.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 53 OMAProofA220947.w26 OMAProofA220947.ok26 n (by omega) (by rw [show OMAProofA220947.w26.length = 2 by decide]; omega)
          else
            if h_27_27 : n ≤ 56 then
              exact OMAProofA220947.checkList_sound 55 OMAProofA220947.w27 OMAProofA220947.ok27 n (by omega) (by rw [show OMAProofA220947.w27.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 57 OMAProofA220947.w28 OMAProofA220947.ok28 n (by omega) (by rw [show OMAProofA220947.w28.length = 2 by decide]; omega)
        else
          if h_29_30 : n ≤ 62 then
            if h_29_29 : n ≤ 60 then
              exact OMAProofA220947.checkList_sound 59 OMAProofA220947.w29 OMAProofA220947.ok29 n (by omega) (by rw [show OMAProofA220947.w29.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 61 OMAProofA220947.w30 OMAProofA220947.ok30 n (by omega) (by rw [show OMAProofA220947.w30.length = 2 by decide]; omega)
          else
            exact OMAProofA220947.checkList_sound 63 OMAProofA220947.w31 OMAProofA220947.ok31 n (by omega) (by rw [show OMAProofA220947.w31.length = 2 by decide]; omega)
      else
        if h_32_34 : n ≤ 70 then
          if h_32_33 : n ≤ 68 then
            if h_32_32 : n ≤ 66 then
              exact OMAProofA220947.checkList_sound 65 OMAProofA220947.w32 OMAProofA220947.ok32 n (by omega) (by rw [show OMAProofA220947.w32.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 67 OMAProofA220947.w33 OMAProofA220947.ok33 n (by omega) (by rw [show OMAProofA220947.w33.length = 2 by decide]; omega)
          else
            exact OMAProofA220947.checkList_sound 69 OMAProofA220947.w34 OMAProofA220947.ok34 n (by omega) (by rw [show OMAProofA220947.w34.length = 2 by decide]; omega)
        else
          if h_35_36 : n ≤ 74 then
            if h_35_35 : n ≤ 72 then
              exact OMAProofA220947.checkList_sound 71 OMAProofA220947.w35 OMAProofA220947.ok35 n (by omega) (by rw [show OMAProofA220947.w35.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 73 OMAProofA220947.w36 OMAProofA220947.ok36 n (by omega) (by rw [show OMAProofA220947.w36.length = 2 by decide]; omega)
          else
            exact OMAProofA220947.checkList_sound 75 OMAProofA220947.w37 OMAProofA220947.ok37 n (by omega) (by rw [show OMAProofA220947.w37.length = 2 by decide]; omega)
    else
      if h_38_43 : n ≤ 88 then
        if h_38_40 : n ≤ 82 then
          if h_38_39 : n ≤ 80 then
            if h_38_38 : n ≤ 78 then
              exact OMAProofA220947.checkList_sound 77 OMAProofA220947.w38 OMAProofA220947.ok38 n (by omega) (by rw [show OMAProofA220947.w38.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 79 OMAProofA220947.w39 OMAProofA220947.ok39 n (by omega) (by rw [show OMAProofA220947.w39.length = 2 by decide]; omega)
          else
            exact OMAProofA220947.checkList_sound 81 OMAProofA220947.w40 OMAProofA220947.ok40 n (by omega) (by rw [show OMAProofA220947.w40.length = 2 by decide]; omega)
        else
          if h_41_42 : n ≤ 86 then
            if h_41_41 : n ≤ 84 then
              exact OMAProofA220947.checkList_sound 83 OMAProofA220947.w41 OMAProofA220947.ok41 n (by omega) (by rw [show OMAProofA220947.w41.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 85 OMAProofA220947.w42 OMAProofA220947.ok42 n (by omega) (by rw [show OMAProofA220947.w42.length = 2 by decide]; omega)
          else
            exact OMAProofA220947.checkList_sound 87 OMAProofA220947.w43 OMAProofA220947.ok43 n (by omega) (by rw [show OMAProofA220947.w43.length = 2 by decide]; omega)
      else
        if h_44_46 : n ≤ 94 then
          if h_44_45 : n ≤ 92 then
            if h_44_44 : n ≤ 90 then
              exact OMAProofA220947.checkList_sound 89 OMAProofA220947.w44 OMAProofA220947.ok44 n (by omega) (by rw [show OMAProofA220947.w44.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 91 OMAProofA220947.w45 OMAProofA220947.ok45 n (by omega) (by rw [show OMAProofA220947.w45.length = 2 by decide]; omega)
          else
            exact OMAProofA220947.checkList_sound 93 OMAProofA220947.w46 OMAProofA220947.ok46 n (by omega) (by rw [show OMAProofA220947.w46.length = 2 by decide]; omega)
        else
          if h_47_48 : n ≤ 98 then
            if h_47_47 : n ≤ 96 then
              exact OMAProofA220947.checkList_sound 95 OMAProofA220947.w47 OMAProofA220947.ok47 n (by omega) (by rw [show OMAProofA220947.w47.length = 2 by decide]; omega)
            else
              exact OMAProofA220947.checkList_sound 97 OMAProofA220947.w48 OMAProofA220947.ok48 n (by omega) (by rw [show OMAProofA220947.w48.length = 2 by decide]; omega)
          else
            exact OMAProofA220947.checkList_sound 99 OMAProofA220947.w49 OMAProofA220947.ok49 n (by omega) (by rw [show OMAProofA220947.w49.length = 2 by decide]; omega)
