-- Credit: @Qwer2077

import OMAReductions.R_oeis_a224480_R1

/-!
# Proof of oeis-a224480.R1.H1

Certifies for every `1 ≤ n ≤ 100` a prime `q ≤ (n + 4) * (n + 5) + 1` such that
`P n = X ^ n + ∑ k ∈ Icc 1 n, p_k * X ^ (n - k)` is irreducible in `(ZMod q)[X]`.
Uses base-`2^36` Kronecker-packed polynomials over `ZMod q`, Frobenius matrix iteration,
and 12-bit packed inverse witnesses for Rabin coprimality.
-/

namespace OMAProofA224480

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


private def first100Primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

private theorem first100Primes_eq :
    ∀ k < 100, Nat.nth Nat.Prime k = first100Primes.getD k 0 := by
  have hlen : first100Primes.length = 100 := by decide
  have hstrict : first100Primes.Pairwise (· < ·) := by decide +kernel
  have hmem_iff : ∀ x < 542, x.Prime ↔ x ∈ first100Primes := by decide +kernel
  have hcnt : ∀ k < 100, Nat.count Nat.Prime (first100Primes.getD k 0) = k := by
    intro k hk
    have hlt : first100Primes.getD k 0 < 542 := by
      have : ∀ i < 100, first100Primes.getD i 0 < 542 := by decide +kernel
      exact this k hk
    rw [Nat.count_eq_card_filter_range]
    have hbij : (range (first100Primes.getD k 0)).filter Nat.Prime =
        (range k).image (fun i => first100Primes.getD i 0) := by
      ext x
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · intro ⟨hxl, hxp⟩
        have hxm : x ∈ first100Primes := (hmem_iff x (by omega)).mp hxp
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxm
        have hik : i < k := by
          by_contra hge
          have hki : k ≤ i := by omega
          rcases eq_or_lt_of_le hki with rfl | hklt
          · rw [List.getD_eq_getElem _ _ (by omega : k < first100Primes.length)] at hxl; omega
          · have hlt2 := List.pairwise_iff_getElem.mp hstrict k i (by omega) hi hklt
            rw [List.getD_eq_getElem _ _ (by omega : k < first100Primes.length)] at hxl
            omega
        exact ⟨i, hik, List.getD_eq_getElem _ _ hi⟩
      · rintro ⟨i, hik, rfl⟩
        have hi : i < first100Primes.length := by omega
        have hkl : k < first100Primes.length := by omega
        simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hkl]
        have hlt2 := List.pairwise_iff_getElem.mp hstrict i k hi hkl hik
        have hxm : first100Primes[i] ∈ first100Primes := List.getElem_mem hi
        have hxp : first100Primes[i].Prime := (hmem_iff _ (by
          rw [List.getD_eq_getElem _ _ hkl] at hlt; omega)).mpr hxm
        exact ⟨hlt2, hxp⟩
    rw [hbij, card_image_of_injOn, card_range]
    intro i hi j hj heq
    rw [Finset.mem_coe, mem_range] at hi hj
    have hil : i < first100Primes.length := by omega
    have hjl : j < first100Primes.length := by omega
    dsimp only at heq
    rw [List.getD_eq_getElem _ _ hil, List.getD_eq_getElem _ _ hjl] at heq
    rcases lt_trichotomy i j with h | h | h
    · exact absurd heq (ne_of_lt (List.pairwise_iff_getElem.mp hstrict i j hil hjl h))
    · exact h
    · exact absurd heq.symm (ne_of_lt (List.pairwise_iff_getElem.mp hstrict j i hjl hil h))
  intro k hk
  have hkl : k < first100Primes.length := by omega
  have hlt : first100Primes.getD k 0 < 542 := by
    have : ∀ i < 100, first100Primes.getD i 0 < 542 := by decide +kernel
    exact this k hk
  have hkp : (first100Primes.getD k 0).Prime := by
    rw [List.getD_eq_getElem _ _ hkl]
    exact (hmem_iff _ (by rw [List.getD_eq_getElem _ _ hkl] at hlt; exact hlt)).mpr
      (List.getElem_mem hkl)
  conv_lhs => rw [← hcnt k hk, Nat.nth_count hkp]

private def checkEntry (n q : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  1 ≤ n && n ≤ 100 && q < 4096 && q ≤ (n + 4) * (n + 5) + 1 && isPrime4096 q &&
    checkIrredG q n (packGAux q (fun j => first100Primes.getD (n - j - 1) 0) 0 n) qs

private theorem checkEntry_sound {n q : ℕ} {qs : List (ℕ × ℕ)}
    (h : checkEntry n q qs = true) :
    q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧
      Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q))) := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hn1, hn100⟩, hq4⟩, hqbd⟩, hqpB⟩, hirr⟩ := h
  have hq : q.Prime := isPrime4096_sound hq4 hqpB
  have hqB : q < B := by have : B = 68719476736 := rfl; omega
  obtain ⟨hg, hgp⟩ := packGAux_spec hq.pos hqB (fun j => first100Primes.getD (n - j - 1) 0) n 0
  simp only [zero_add] at hg hgp
  refine ⟨hq, hqbd, ?_⟩
  apply checkIrredG_sound hn1 hn100 hq hq4 hg hgp ?_ hirr
  unfold OMA.S_oeis_a224480.P polyOf
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Int.coe_castRingHom]
  rw [sub_eq_add_neg, add_left_cancel_iff, ← sum_neg_distrib]
  refine sum_nbij' (fun k => n - k) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_Icc] at hk; rw [mem_range]; omega
  · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
  · intro k hk; rw [mem_Icc] at hk; omega
  · intro j hj; rw [mem_range] at hj; omega
  · intro k hk
    rw [mem_Icc] at hk
    have he1 : n - (n - k) - 1 = k - 1 := by omega
    rw [he1, ← neg_mul, ← map_neg]
    congr 1; congr 1
    rw [first100Primes_eq (k - 1) (by omega), ZMod.natCast_mod,
      Nat.cast_sub (le_of_lt (Nat.mod_lt _ hq.pos)), ZMod.natCast_self, zero_sub, neg_neg,
      ZMod.natCast_mod, Int.cast_natCast]

private def checkList : ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | i, (n, q, qs) :: rest => (n == i) && checkEntry n q qs && checkList (i + 1) rest

private theorem checkList_sound :
    ∀ (i : ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ))),
      checkList i L = true →
      ∀ n, i ≤ n → n < i + L.length →
        ∃ q : ℕ, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧
          Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)))
  | _, [], _, _, hi, hlt => by simp at hlt; omega
  | i, (m, q, qs) :: rest, h, n, hi, hlt => by
    simp only [checkList, Bool.and_eq_true, beq_iff_eq] at h
    rcases eq_or_lt_of_le hi with rfl | hgt
    · rw [h.1.1] at h
      exact ⟨q, checkEntry_sound h.1.2⟩
    · simp only [List.length_cons] at hlt
      exact checkList_sound (i + 1) rest h.2 n (by omega) (by omega)

private def w0 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1, 2, []),
  (2, 5, [(2, 16388)])
]

set_option maxRecDepth 8192 in
private theorem ok0 : checkList 1 w0 = true := by decide +kernel

private def w1 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (3, 2, [(3, 4097)]),
  (4, 5, [(2, 206158438401)])
]

set_option maxRecDepth 8192 in
private theorem ok1 : checkList 3 w1 = true := by decide +kernel

private def w2 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (5, 2, [(5, 68736253953)]),
  (6, 59, [(2, 62265082416317259788), (3, 64572894444647469057)])
]

set_option maxRecDepth 8192 in
private theorem ok2 : checkList 5 w2 = true := by decide +kernel

private def w3 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (7, 2, [(7, 1153202979600334849)]),
  (8, 43, [(2, 444955565944658776352161811)])
]

set_option maxRecDepth 8192 in
private theorem ok3 : checkList 7 w3 = true := by decide +kernel

private def w4 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (9, 13, [(3, 950776692475022574784734048264)]),
  (10, 3, [(2, 649037146011926720043262872125442), (5, 79228162514264337730999689218)])
]

set_option maxRecDepth 8192 in
private theorem ok4 : checkList 9 w4 = true := by decide +kernel

private def w5 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (11, 5, [(11, 3988008505966448651879999708585799683)]),
  (12, 67, [(2, 250477079349406583171117307953244291698721), (3, 304976761921716050418695865496325322928164)])
]

set_option maxRecDepth 8192 in
private theorem ok5 : checkList 11 w5 = true := by decide +kernel

private def w6 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (13, 2, [(13, 5445847098810028498523528627906754379777)]),
  (14, 5, [(2, 44612382091583384951764796709928322600013827), (7, 365442311570979777411915647079697158681447645184)])
]

set_option maxRecDepth 8192 in
private theorem ok6 : checkList 13 w6 = true := by decide +kernel

private def w7 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (15, 2, [(3, 374144419156711147060222545337883870572560594763777), (5, 374235785309789527023154189017853860133422090948609)]),
  (16, 109, [(2, 82791431023711855479835951920020393171948419044985802776)])
]

set_option maxRecDepth 8192 in
private theorem ok7 : checkList 15 w7 = true := by decide +kernel

private def w8 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (17, 43, [(17, 18868096700815253906908184117002269412585179671921246212130)]),
  (18, 157, [(2, 1491797167154491594516326260971175001442138230073299806657785896), (3, 1928645865022360214908243291465427208888847898803220791722840127)])
]

set_option maxRecDepth 8192 in
private theorem ok8 : checkList 17 w8 = true := by decide +kernel

private def w9 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (19, 17, [(19, 205706907100339901159809678496909294230654662393698246186827792)]),
  (20, 3, [(2, 862718293355099108034416470894781333697900039790657820693573679452161), (5, 862928943655722032287134762549344028245350827506768292110261731463170)])
]

set_option maxRecDepth 8192 in
private theorem ok9 : checkList 19 w9 = true := by decide +kernel

private def w10 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (21, 131, [(3, 116647720354582400539699463378263129781723182074890843668067256297731649562), (7, 91914870852734494994778720067575841919649295246494583240426775472074956881)]),
  (22, 71, [(2, 50701449848008295052489224084491045278900916760117229710661951454125811138589), (11, 123076803571632432811708665677781071813721012279942549123064975841689776246798)])
]

set_option maxRecDepth 8192 in
private theorem ok10 : checkList 21 w10 = true := by decide +kernel

private def w11 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (23, 2, [(23, 7238772424502352896248429156772777408322336199867444177123385751692908691457)]),
  (24, 5, [(2, 242863254310129137999069775030212877120066464776931267898531820272156899998104043522), (3, 121535384105794491425929787726323737049991021866122273642265487675322698104660049924)])
]

set_option maxRecDepth 8192 in
private theorem ok11 : checkList 23 w11 = true := by decide +kernel

private def w12 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (25, 137, [(5, 15430013913651931743310475382849724085067602023317968942347405558246425250619497113702439)]),
  (26, 293, [(2, 175278597291261277050805716776170141350693010091302916017049428079295753830942304102370078955), (13, 588746666835338233922141749593357426931169731324103211280063651456615585006001125345740304560)])
]

set_option maxRecDepth 8192 in
private theorem ok12 : checkList 25 w12 = true := by decide +kernel

private def w13 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (27, 13, [(3, 66751635391103103235644462714882141561103914532866184638413146964525016139263368457205644808203)]),
  (28, 47, [(2, 957097460718936327711948997844214338959396497279099971851593013233641434758335609478217328249327627), (7, 136870083003234366414576224752372194460643845233126278095051219907264228460410283219472225956679717)])
]

set_option maxRecDepth 8192 in
private theorem ok13 : checkList 27 w13 = true := by decide +kernel

private def w14 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (29, 509, [(29, 60618358453023104737993030397480701827890297625937111914848660123688663231271568944888508281627116499449)]),
  (30, 97, [(2, 11472113783884751760309100454724860373745301330363099905485047602423086207855367974014924054446926721253451), (3, 19495719593991371849490244007927634930098487689799882272944194073802121807602743883289788467681567663521818), (5, 3451868172572450152461669248161213945275959929046308993559184768153128461031276747962253784536002792161356)])
]

set_option maxRecDepth 8192 in
private theorem ok14 : checkList 29 w14 = true := by decide +kernel

private def w15 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (31, 137, [(31, 63427278302821478048370976855266713659622523011578187339970164052178491371879956482659711736038738141647118375)]),
  (32, 79, [(2, 538849627402529173163001518047289431511012761349112045912493919865795001801882107831406785607023930279242139447344)])
]

set_option maxRecDepth 8192 in
private theorem ok15 : checkList 31 w15 = true := by decide +kernel

private def w16 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (33, 877, [(3, 11393318775813902119096793269231297649862199329319405039250320867336282246232090407847225414992759885166885593271063165), (11, 21319593275174070209900453363230040086966706767063597358206546264380834669928657508175985240286030554842253663371461436)]),
  (34, 313, [(2, 43585159846053137602030992725300823799758832085005958901709592890903415125514088852600769888269171560130619370209039503494), (17, 47129567477291281835284270952507061063680200196625385109643997534275791075283220637596367050401366046492751101485946994718)])
]

set_option maxRecDepth 8192 in
private theorem ok16 : checkList 33 w16 = true := by decide +kernel

private def w17 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (35, 13, [(5, 6610882823870745232447710227324047839459377770806328100976017019941271107958880144152976520522243054830241062365540607090695), (7, 7933317621413053950290050216202968882114519543679039236725323516205742416932409413591687680958363376555570074730192105914377)]),
  (36, 41, [(2, 56866681403995739693908665591284093472236268132894675092278130752890425361289587628275904216449721921158885959214536112654520337), (3, 37908919945013737245932246921676672781851699437826977430958067969815195624230171805603431117436265786107628081513043718356090894)])
]

set_option maxRecDepth 8192 in
private theorem ok17 : checkList 35 w17 = true := by decide +kernel

private def w18 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (37, 2, [(37, 2708346304173050518450934218980429947979217745860281376390416715598563203031758954418109803519811449324946984913877379567321089)]),
  (38, 151, [(2, 6724666883882245453691767010670515107031863427641080763308114345832850578785883542325506679247000129030504540297990075091384225164021787), (19, 1637050766737696956024211384205463994658792452262552274440936118535492753976900257763755688285069857207028004740452153872674090396483734)])
]

set_option maxRecDepth 8192 in
private theorem ok18 : checkList 37 w18 = true := by decide +kernel

private def w19 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (39, 389, [(3, 26797002759688694322867445283033397528008518692692445358386244635340819187210631520550037984537149106139719462637877805790674157386688917841), (13, 70151524302986446257523267522727679261682887018950150729561217301723695006952083766858309921342971105110380556041539198507155241403889828194)]),
  (40, 397, [(2, 8421563124487026802482226004181575955898634738601892225248364337098846055626475869990449382056454001465244758112815204932081451217165461467154), (5, 40436706233567678613269156439823906130701951672028995265273906623743727939097636734934978286679686344546063533506966868740882412913570608521359)])
]

set_option maxRecDepth 8192 in
private theorem ok19 : checkList 39 w19 = true := by decide +kernel

private def w20 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (41, 277, [(41, 515224180173499759059526953767016277126914863869385333680326244819423285338780290808003965727468414452035966083158249859741836124911791708983365841)]),
  (42, 7, [(2, 15610267229071313015576153501937529697706077664348078229942566323371686528244860400532738506906886841491192019270296725177117884971684621640007681), (3, 38366293494484033067747689187524424748196016307096380691367221579846389516220095115965434519077711649490614784889881369937317541039805638198341672965), (7, 12796051881177499030507204487575454361471631423177678502110492711721567821321017350873696779648095929256683826104381110170690118980745136930331566086)])
]

set_option maxRecDepth 8192 in
private theorem ok20 : checkList 41 w20 = true := by decide +kernel

private def w21 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (43, 433, [(43, 3876257540201102431098188820887005473859024424097369410225258201541758534812186473791604310265077134200210652491559838049221860250144753955558785083044251)]),
  (44, 83, [(2, 13732528482895255303188492633816755867378061715270196992543975012217141323169406231630294085052763181608012447292310026620675015564572824803790832237436514330), (11, 10083405173636158248303814336238002887946591880441037118523837930946063405818955213480961346331502796428358636110105999499656113629431257694796007134445211659)])
]

set_option maxRecDepth 8192 in
private theorem ok21 : checkList 43 w21 = true := by decide +kernel

private def w22 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (45, 107, [(3, 81719626747636415348846915914643936989281204031988689145260432771809103651466875371098279717774766310745968448989382818704574566379001440391998222457694056648719), (5, 75584857937469076501019188333541480488573378998406800973523147609449901918407774384106383913668343757110248628371178002345782379159403474029961874862115997716547)]),
  (46, 179, [(2, 568775199644444951314061492002207007669337341181208524556740888001136584089077789039780063031992798412362430750714274012567920988376811008313833115525033126300631124), (23, 194468214676524583271897025793843802973236430608804893173980009896233188657653195335035631970845273232670877222034343037454843106160096872394942883595014413322874989)])
]

set_option maxRecDepth 8192 in
private theorem ok22 : checkList 45 w22 = true := by decide +kernel

private def w23 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (47, 2, [(47, 3600009729787428077140035495757995682313208518483109618188080612854151477357157396364127942577490759170191068147809808293495254388669065839995740646981972334215169)]),
  (48, 283, [(2, 11838758263142817310926581841608665448967481425360783279447579245785564260895715845864987381474850854865854049853688010341137247376893969564655882656692219911041991149944955), (3, 6161082661490594773208406930868098938791528726321864101162853554705350026235295156452848831935217130779759797629973926661488938663004953790208927196832858704877193702400000)])
]

set_option maxRecDepth 8192 in
private theorem ok23 : checkList 47 w23 = true := by decide +kernel

private def w24 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (49, 79, [(7, 16328457124585395936603938884569146911966315264123511337246065503367152129943551819662555520806396438031230537449764137011143099938104211365351790289325891155586785256860061774)]),
  (50, 67, [(2, 6184226304059530242224208156516750681721105484577067406705895433629046231273963352808308763152928562057493346688570786016792129913206815921898183383060225965902841952572813369), (5, 30405317145179026944006908125782906407996697786976949910299643220798595172294084256367912254363881402411280476268989561428122468831352167474854780970190892686743260502183924412457)])
]

set_option maxRecDepth 8192 in
private theorem ok24 : checkList 49 w24 = true := by decide +kernel

private def w25 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (51, 571, [(3, 1273958028618066794661067798694249712481797207554823055969634246004010355768698219449285899225340207656910655457539412962721810121162517926495020999721654880663117844617419085809062047), (17, 2075326143053184657767336478587062543916385566840726455564752888732428226371381082263776156391151823786969740588530290065301737095057680254988835143665065931826918806188758688502714699)]),
  (52, 11, [(2, 85015279027742472357416685102031120372731380477651864653215358929258175511386532698484394374269914215487619013436421896180729637164470447550663386467734019180400270163833875176991264768), (13, 67985669160175149690466637550027640685953865186398637710212091965213709425796730552603012354360032333480638106897622801115088383479422768778621413578646926906195389936896970498519375877)])
]

set_option maxRecDepth 8192 in
private theorem ok25 : checkList 51 w25 = true := by decide +kernel

private def w26 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (53, 463, [(53, 29035998654389035981102117539305447873521770596800031323093267862438402893591247086474550926618641804037815476615949944838217597844647874898464034220750029338335037993547934176650671420936504)]),
  (54, 43, [(2, 4849473503767778749014573328760063535882270146412528151730049453580458221348426722471216666381019243187353271601121134116953730339651577407780630295667359051970365019824964525863636640406224923), (3, 7984967271029364881890946264142525041535217619099539760883818203362949222763465844217191445220965661161851345496018152914282866043611076790360620794570940928933373839110934649819352464405594124)])
]

set_option maxRecDepth 8192 in
private theorem ok26 : checkList 53 w26 = true := by decide +kernel

private def w27 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (55, 53, [(5, 56067262654549759977756919017339915066689964216418141446547842579006634029633417273653473659393201247626880567186433505453279659547267637460331840953931393133363111640981774423643565298578834526223), (11, 11685266297679176893041111939935686547613383923387496213841536951575046330357411080580254857799863003331010657910469435709477304338252841604575531537634030109520115509314639943956747873873540841477)]),
  (56, 557, [(2, 665291256722496725268820263313875567648132203076841708901445227002445341915456768396970111941144723855308800878037200616907329195754966694760807298496866807643889953202749427006369011775884781956747712), (7, 1511767208298677721952065292708909606659442823471660930899901362224280615961182422029611645249732303853654523838708406100832329375494944190273817280062258738706430924695185561105360069735451607241531508)])
]

set_option maxRecDepth 8192 in
private theorem ok27 : checkList 55 w27 = true := by decide +kernel

private def w28 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (57, 547, [(3, 2547960117216213489744490783232423571375960652871637801580397923613793609086404133017225067754774747314835661132799888676597163970960424939749878010024263390389341482244328485157345786989634237452987195867), (19, 4625540995226948249237733726186384194365892505573707720885774983576858400828402631021416077019895730357914081315146581817049692852710976837540410032945552174407131190425878892230455865350482202064201019665)]),
  (58, 73, [(2, 3612123163552507591697427966000474207043005054532136888683038843966362280995432129907699429753380607917597412653261388663569720407128337789469406431636910575397144867500657651436502686617969200405092201742376), (29, 2648865636391269439654205134779014355867017380031551469853431557730246899426872721205928913937972174843083791049607629256524072535734473063175385554229226712856573716866395448458146419092641765816225046278201)])
]

set_option maxRecDepth 8192 in
private theorem ok28 : checkList 57 w28 = true := by decide +kernel

private def w29 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (59, 97, [(59, 14799751830515688313942393598445228733400335687805401325466231335525952628701243959187908829229029590472188517123885211269697439699665474674520140344377464148267788367131106380205022355044409102405386268613865526)]),
  (60, 127, [(2, 154875831242827762904701501574347298769955193658383483247768651148143027109277332022560348717247488050411392139768780146526512624134070233679537271463600201307560341300764120219038109886308504280567820327645283180597), (3, 122561167389287469895596506420425203580935301951655873835425326865430275372003914251977321672175853871520423534862240059249865026780912995136415483454476076364011813188551320471808619340700921277539340229748852019240), (5, 102348110759651651529797865791588031681497322440235982507615845132940251625061689353028715816431270941427819776714444487559065646698277796801100712267374517830593398029842759231733357599360188516619202885525369348115)])
]

set_option maxRecDepth 8192 in
private theorem ok29 : checkList 59 w29 = true := by decide +kernel

private def w30 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (61, 97, [(61, 336566565610378549585285638634264859784883738664534151357294692527796897395036903413260076793217336237483687859035133012089699447596009506943804384072232915911829528738829001070932354367900409635497432251742415514243119)]),
  (62, 61, [(2, 384176238361475917465713043956575644354007589580163425041434309956910525110661047819444449651387681157475742230136639273253337710809019084635185365771380382296849254580396315022039303775238232338607350108169582411558129672), (31, 1242704077583383111522565059118316441615366368582399443769980395026975593306279598207095483446605028563034215134104644032788197851996716907197941212491305053973682888835654982370214516300770113646240842996679331369699000370)])
]

set_option maxRecDepth 8192 in
private theorem ok30 : checkList 61 w30 = true := by decide +kernel

private def w31 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (63, 2, [(3, 22592113016260611035285434467247205844602859321351622675883772658579325408187685163972227330689862006380883784828428746372329559515492035779888492363774288159556814250452922827351825234226826983700365237419869569168703488), (7, 92559881511967460309557530750340395239582128440699728420791901074810256436299960022940456612759597640309977669874951161828166996218177283151635038853688914384774744299676218247725734693337238591976081131310194164099184594944)]),
  (64, 43, [(2, 15919838040569766808807759154233803493831535762692568695853628239010198475523253429732775531116523058212384380124969124978437166865784328639691803647930207974867128475734627006423834570259605411359713126580852136324029413800837160)])
]

set_option maxRecDepth 8192 in
private theorem ok31 : checkList 63 w31 = true := by decide +kernel

private def w32 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (65, 983, [(5, 246887201061003824525411003094343918860250049221299016128074436998214662896942178029518267546718246510633431100317550075463351215205678397044932905859220709769568836939653866135228587228195976863155702685252277042221719610054805598487), (13, 846441127496777864548589307836974641234570781388473941357927966109821776153050454327374759994959071791263286473789224503825802504443510261145314457356149905753625490642766061884986904946518146116989073027289571887776658850044716630061)]),
  (66, 1783, [(2, 1904037784536141619993420995168063019188308083888640123241738209259350606624183789947057084472287774199858302710843815369997462328938101093937899401832345835071272411402333817951355156121739799290635250215014214267653767606750240536936970), (3, 1222532235144738163417507129437348889252108762999692822375267925133329916221734812366153095939385914345156372852120640603133806312093009188235717724078943822337253754642941016648965822195722992767110035270749620932022023566365527380533409), (11, 1528667261094856648981455499374056257402839685772701268800341304271040520089621739992012945587630183256778295590777579377451901816122520658893271588503649859655257286673517768552415983236991040534487227294512845421184606247425121250899072)])
]

set_option maxRecDepth 8192 in
private theorem ok32 : checkList 65 w32 = true := by decide +kernel

private def w33 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (67, 157, [(67, 3777262986871873159092119276494755275660590274457933248763753374050513189360714101399966164918995622151787904763541711984936112875326062042329226600321638240209749348588973379585742749458246287599209183540976552577647568467503904999799324799)]),
  (68, 23, [(2, 2134207549927436797302415684829511022340863972427667649637598802056956537950052616459738422952665065373545753663386138396280109233854936228768629547043543319492172388020107082222403430179948307588559173236316992070588470123061623418313527824396), (17, 320064737319977832254291090197012614498686872570673739423060705786393372597421325616586982132690623611458760498443584428255185850854288034518628816060169082167918357891020883249849715771957663538590079308200467124673647063520725449445885419529)])
]

set_option maxRecDepth 8192 in
private theorem ok33 : checkList 67 w33 = true := by decide +kernel

private def w34 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (69, 103, [(3, 39774013738918850567168357097733023213073027455025845774859251150385704116219179903604000464383429883635494237458458966817780492141044224538254196925995123466993407495702945134051707143773672685731787767532140462642582137974397818377367255691702290), (23, 11370618302227090689377360175746999231446540189187182730339730855391504845088672801385067311377790789450937724241840177385171420487279561466105906598084379057162867530671254694503066265572962856035985209229971032746000033205532964221079710526165051)]),
  (70, 83, [(2, 105631742612563460077108246102515925847798893234831142159293667706389585379558122633735001380774451237316291643019629604262262843542286333423888801829526066219864622196004545052581757262247245371502064803389845430684678104091575448572177343836011368495), (5, 143222932590690702149240885659651927817000922835543838688046129776801802869649000835261984607855112544360978737031340911223023965613254259386935312127766872630503549366859378166317195768033521979844653872981163736048611442833116682933442538241083572298), (7, 42972777033590978183516882921432700569782491130830964871738135375604184510993873287822655993999759937094058875424865933753762733122400414010154736451114658569916218985406169281841004394123546788325433697669580671156017904252700061733997650943187939382)])
]

set_option maxRecDepth 8192 in
private theorem ok34 : checkList 69 w34 = true := by decide +kernel

private def w35 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (71, 293, [(71, 1994295208592893005462640652212599517638679817192294403711759869403009250782985415063369260309185810276579989894116825704804713253510283082877740888532394161970467577478357233163464108685883887855847458392725870874210096018679435272017289387713846171009314)]),
  (72, 103, [(2, 1261680735107602260311993308334012794983083773583230152209636335130545436115767511876349037770805188778662040514922126629615282392947540045513139633279955947694640559978202361215922894031568452473039387480605500058803846022203007854840771473359510024397099017), (3, 2432479615553139114473227833712922128687145120799542244769780672519217356354558159255318014376769786706688128320798973641895268537677380630169358054650745023523144486717205666357473917065521130857776936785781677756682776770829683069198971723428051950965678178)])
]

set_option maxRecDepth 8192 in
private theorem ok35 : checkList 71 w35 = true := by decide +kernel

private def w36 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (73, 547, [(73, 2598805882305191261576091063800336973946721153070851224544399321975995508235333707121519259903959070922375903648536744922625006903237186160564249979964841964433597120550066412570850601523369116784641349761547223073880670825954986139118750984929071375389706506635)]),
  (74, 19, [(2, 6046466486345679490570719542326901781393920386587338848707568194289841344374975209874592579013679641450127440211056879228161368888388284030522830735527928360223464654927346408172309676480053906935871956080348962192734429726047164369235408056192444401515065189122059), (37, 1512692839120551237136920929317260100822944644607569283761221573265212207327848632321521686524150519146850481724252584951492910590445902355491475456068852681731392279689180558852189420116819685665454877852151279605689490202784010070198489932529331344380746071560206)])
]

set_option maxRecDepth 8192 in
private theorem ok36 : checkList 73 w36 = true := by decide +kernel

private def w37 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (75, 3, [(3, 1007887857995381673305033477790625466703046564768671669350003803066802660963075346086627516043613632094675894880775587940310412485282170782838493741204664509143671947817336663231669532338330575677848346822898746278109118628787084551301475292033784611512754844475394), (5, 1007641881721332486015328434130222620125193396075499754576794115195970473217623093186420656026206837235762280184107284265309496048955393926000288939542052194065287183504250332156587868511729600502158029749791243709850553764218166449350430948157301258541463091810305)]),
  (76, 23, [(2, 109897644381752016629497924501205431464696698486410642018638167179392502638216219181871344283745973860851848271494851751889625259113792177388064410919213834507909976371087492997878993048819480569923284192638026738091448247908001055841826931573280850323249518125736781713426), (19, 67623771193683690971403774900662407154965464403529331435854750043159056680545936802677041194257258117051610118286656397511446350264569248592117368066338078498739844967469573509951806966565340993461976726057195441823121969278125892585140185083965699044553552079147531001857)])
]

set_option maxRecDepth 8192 in
private theorem ok37 : checkList 75 w37 = true := by decide +kernel

private def w38 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (77, 137, [(7, 3740316951600956269325792562701984167954858335042069421212820275620081088437312599008249426552480862844366114199419109494271747854652399656788622623757877849392899212387727676633639914025058455671743061611566715467009176124976061870259182332583796967151712375617980870355816551), (11, 4570170466173532590116757916851692536037540144636815839207647551642894476726718254212446763618426927750516880929803049833394171959067843524901129449969583118787668900077702937638831232483607226703058120717724950539377325686319040979753123992822972505064751905246306927747924020)]),
  (78, 3, [(2, 141847622587654310356197751509003996097870045052099228677286076641065811484594179437056856291355724737650537022911135485194893419640932230803063225197571929666297753368879678144845128260762582800548270988733960614319578157880859722045074796073319842771709913076885220046583894017), (3, 283660605955362304926217746756776348229369729606248833794940310187386223504304405598417820800611013745946181713211482430795839221131617466640840426446853609058853088178416424290292613363439694914945518897003920161594308974879981824867043715247293849429690615614129658833802362880), (13, 283625966739545305202264439733416841807904029762689063639009731808938771733947893929286079172077500507825879197790212035711472640498334568874606670822856194849051035905767398242221798500720456392293313225458402992177067725045035931571781998138610974726911755773699287241845637122)])
]

set_option maxRecDepth 8192 in
private theorem ok38 : checkList 77 w38 = true := by decide +kernel

private def w39 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (79, 211, [(79, 86572005017048587589427574060932312632940276810540492789701637918227373145261854394478582667440735934944257823904250023267091777708592730077974005464439151414896046889556881843061432380587345335645861563984606836618176521545909036102625369714012746118466342765421129106213465332715525)]),
  (80, 1567, [(2, 1518640007760183881046707830560040652210771823004493137533648989353907695635435498906804043415464361264712567879645028276818434290344385576155984558605915321329975000352147979714030578309282505899560795906899158592046250374425534993045872386482378783307078273503061919592407415552680850229), (5, 2196259017421595001781508157666963254986286395243429660170888454195214421896978314693125807952603435638131737930964735516923317056396755160969073674891637793583384408490440229990421502241013369644871272558506992792809088862691312306663026639281977029594882988108898324884290126306002637033)])
]

set_option maxRecDepth 8192 in
private theorem ok39 : checkList 79 w39 = true := by decide +kernel

private def w40 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (81, 773, [(3, 4503995858659577928374911269500922960719106751426528845784091050650783839130228891047462025772331082890949312050115654125738112358683442750844368306438886454128293773277865235648957579677182526448607650680692081649264573318413934422811494459214385146857490002081328600853564245245483011928814)]),
  (82, 67, [(2, 1277776377715035632838656190354365664510766841171519537056668968833508570496105446435283205487091727184670478352163530077642496460734164091697079007018413996859806012499188348365771197712644788116891144854605881305676005624953654322764670522755220935557676068413497934396092968340012080279289902), (41, 2155829231982902565812048104494680062750041693509256680666997368935372768683614805073378444709793281700338041242111462339355558638237814384587873909230260276049235107873167691828876018988316191246570738837070666806158857865140718575654982190416935888532722247347323292805876794493208362387419174)])
]

set_option maxRecDepth 8192 in
private theorem ok40 : checkList 81 w40 = true := by decide +kernel

private def w41 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (83, 457, [(83, 38434777232499233359315205110201200474379956039689475060634979184064467991902408869895334496821246434598536196178275600225230567236226500777735328729430266557989055575024193885003203816774499244392774827657627187967682179423467854615281600247773913203886820381076296142883664744390834456638892683290)]),
  (84, 229, [(2, 75010675890748253233621510080683877593102522369702490318666991437749913088687258823095871270129032427458673188461413797140079856502624829664384262981076205907845323697176463769344513417302492237756018614714500111616749939740448536051317957109934051794588175052845158405717807954479330404396039781306566), (3, 86396432323731753850407246724472855307668690990078925874789798288777254715186671330521466766801305544126278455658272856341898061168168477742963401635581325750910893796192897702705763667545088202502976502450221283117606835922489566386905288154940993053298919252421782755646645417522057500263107126644934), (7, 88399464684956968971302559724311123101279331829428002642522629297055856037508896126438218238378338014007045235725259484577401772339301399309151330698798743276065528470015319464903589375266071786843072129950790240384300641272037412921855069034361669080865562396375338098702861410304714562582283654328521)])
]

set_option maxRecDepth 8192 in
private theorem ok41 : checkList 83 w41 = true := by decide +kernel

private def w42 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (85, 2, [(5, 163539154963275522374950659918348966766216944945850531257109068328339151477063940480716917425865319022134430260372198544000136999124708950194173424103005054352352511483964112244044530977440526798451229895666430080515156735418358949823499215638765484181953322882497056712570446321596366085458755584), (17, 2743062034396854089321206721004743566997489538755124702445419934956836298072808765360427809417164943772064194936614459066152624280998315376031241444655814615247876678031203599326365989590068980783400574862275428430242370267279456009403934814966442008130241629464079631040921071982467224923571265646624768)]),
  (86, 457, [(2, 1832626321859074640839477331078868589827774618823391423727216596018682756760365495181899926804139937455671490544594655668521659775770078357118808799571054057403507742192232722032676359434153592186678651933879320867702203748159053623229661525229739250570732010651529195634319387562713939970947151525279311179960), (43, 2618294017893301054372395144686161025564755753703131744963370830198310359869735383347290989297251468198658093611553487189498767351304596112250309891961844222542895547422524259861331671293770719405064443977439426808985203283768978884280637057169848703827262676813886475937810843152385727505655972858137803239841)])
]

set_option maxRecDepth 8192 in
private theorem ok42 : checkList 85 w42 = true := by decide +kernel

private def w43 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (87, 691, [(3, 16937190941222314136309452437358781594175886235661600915032474713957100518779601755340964076037429541083791930388679570445602961224458422775567530832358060994683531639203118241402288205585869078398873549392941347544133651020646716778322513452597908233141926025602668421564417988365677607302828225937175630358241926), (29, 22050673746765876723435295985001284388505833615294315046908690735181471604487918347044756409854820506278984179673618882655846219658404185424943087094296946295930923009146302819926870669402095586816663658625972739894169611986949710487820875946227116483531088857453164496287047763594158687307360962374793904576966750)]),
  (88, 2087, [(2, 318219693394755435105959563691943573861965763255172540024912687717136994330697497570801014575810809095790028994048735794321185506036404440337311108878898476260078697885434629379998216085246558555346451008365886639805246343357243151988844972578246469393456468105793131205593688710555486588985462746338803604592214193230), (11, 28338237938137948291505642915098829688247007340611999537627916483684062173345479504468749313777055922091985123783983283422605807407742692351208286724578538177968227690537766901261320985033582470453223222600882417215488292315336470911313976709249747055753074319313553411148785504848830487420645048057572209738540759035)])
]

set_option maxRecDepth 8192 in
private theorem ok43 : checkList 87 w43 = true := by decide +kernel

private def w44 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (89, 1361, [(89, 707459871154646699150392263119613273937388681679574609246226790771426243189762156915708305901165531264365009536457014777877717239867224877200172456671394255151482185320976853024124198206416815785570295127256000729179932897191082702285811976700644944439623889416453279907738236179253074077296774504978373472859045790880001)]),
  (90, 337, [(2, 101248249469878023345071981424790528410291220678597261315009424248812199667584458053654451981548731939325860829590251120687741367239570656314739465909403212842478891851280022064297446766669243865156427813839775457236185944822747448425192698223588370213520911246607718439263412689046425948597332689371175807192282520022434128), (3, 702197088585981678012031546632808434571227072214665425407880812055255585753358947427126395984751408286798452238784518601908283380824254538725548999121562634882817298407184597221145232703673924933132645553349193319343801230649178184717513318118477109131950872344325949554486788773120249047721476217934312446120608627665088561), (5, 72895068812775886581552136662790795733801844274183561460148998533996263929403844578436330370770625041851379197469761570343830502721842348046252560969673611642291643387287917403274658120150476371114368858526193842905808585930076535356897802006196708173679406094057675124965362810847358695780212425222612585102091832607867190)])
]

set_option maxRecDepth 8192 in
private theorem ok44 : checkList 89 w44 = true := by decide +kernel

private def w45 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (91, 1787, [(7, 15013554815514073328731770380737258473070029765827703355246770948372787289232110454340541500442601659893381962445265839114377383675622085097790602591853112814622482132805151047496975301651044950134826318738827737850151079535302886635378601020387982376965415453945367134808682050627377193269681167241852483314135451653033767252227), (13, 14278656937948838045485027906835174586757982738354551726553109084842032711100293769414213127414751025130751750343549604004977615389087190784927877648498548110472621087577391195641477297831158275921007445938140165747441131101484690638840446670502043523533781375864737657344443375905684384951394892610348992290222238563583643481759)]),
  (92, 521, [(2, 16188009633536683164104797265986291329067124106259375929129191903129568461500052761319818603403806902830490008679366095289451474391089404912497575764439959420778042690770151463618969353849470916036046866790463928339034300223753345006702686753487411182620952916770775728120442165251743469940476920243799328632895746723158327622648081), (23, 17191846670146963491090269343179737619713645604013819074346059160825734413329373134379857392974289699878258056669245867094095841504833645529928794438618463494440140679041758879006305145315544906383024910121431559114654648661506987682618314466906047656831778579420638650253983471782144955844183674528599398098136192848459108558897176)])
]

set_option maxRecDepth 8192 in
private theorem ok45 : checkList 91 w45 = true := by decide +kernel

private def w46 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (93, 3433, [(3, 44919663816678037722132266460282334550244836281378124824389745701426782092251866463396047406604937085812520591912147977881751331170952685167761108536415142982469985141733585675559135815010549357772681075078970917685443822947732358514018608277442491841850326646361959606432555412983095620081087438128381914516380922241989389123487365167), (31, 380196751822215618427998745407695981530620753391770383931023089409453479466215249910422249932731446933978604470116652993520092386690984294041806875288491505186794614496524373484405497178881093699762371834636653794801760516004202503239415310678728795173420213692657314094692983898906716904894469568802493759054763368785452064020993563946)]),
  (94, 419, [(2, 107758731975157227939440482983164789971157462438310971799656925585666430187398839640479168243882100608298814097132055629386540649242463292535201980503581160358507922082386125110235657655408180062852820031641957416062514071982229967731778566509466601151055930969646314772698369457542212309759934129024854388556785555729959089846245288349838), (47, 340974440609476330133487912967400475564263990095304565370738303930664571370521205680252386939615904794161111332664885947094839357539797623605606402797202204520653416932425989888556992698777577818189062047750002953651324674469588521037712474607977023655705702314259552042621724438211935856232924806612533917313935643585875564382622636884228)])
]

set_option maxRecDepth 8192 in
private theorem ok46 : checkList 93 w46 = true := by decide +kernel

private def w47 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (95, 383, [(5, 937078717896538654164542236966139704654315846307765714249917217004748986505833545571852885560460494546759739905145949456591076637259822468645693640830093398066547435151831011658931627111937277060515088586932847363669590655818411833137618382121733456190308888994961562243674003865835440171027592282489604003285590950326022131765996144883683408), (19, 1123334430937764038345250366801760966725429203295366840341385677390445937445195259652639276687420142487846163264205292100759934221796754121685040629499167649891798512621919344062708907761070950253784918244319412859969402185687429781687979981306023367344459489516958432616886784020485122081003822734835811881219882984463224579844924219994091793)]),
  (96, 2579, [(2, 35418013984116733532771617645370990385808917648578257194870891490414068834831773453424532831600201475445505948888806127147172999502721062606057664747616107869855435514004365678519572820523237205833305856569560652754960155600137503249281181303839318174274716066795810794755385821967318669723596783723852146595957649495494366489317456430141717701821), (3, 13922554791870704330672089170955626802775422218517164282322607029256144287959298637156845419341673612615229526089243354339548027237598336547284993688440239481192861954293487529548986273817313738917210923618896581306375662634324653476213113661661084808123078512939222277169415737829737634957660605841983593363427914337694553033643069551575240418850)])
]

set_option maxRecDepth 8192 in
private theorem ok47 : checkList 95 w47 = true := by decide +kernel

private def w48 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (97, 43, [(97, 856920435943604948817890003042229042079247980246948416497301615686886898329102906622317971163608231766628582368957110402849725657071244631830260858393561497873469537058439964576719587649372118752670881555619976238029399927630280476163117096447872068447253701710354913928952825512913153012529648198371587133131835376942099886723161129454298223210500)]),
  (98, 97, [(2, 13283449123265040709990629168958407698502869843540050716119364406494713749149225841322492693778562922207984494605011887349425432419092176131818220515704046352407083598488673367630910414197047281900979852396830136186204446996430198254290751471140486350988551790499933324581425545226266390697067312598312374150433627879136120749264323650685689959335129139), (7, 23806312644578823833419844450742087587246234167594474812774493610649882216451938413690940903737302778360267332092100631979854313498003109234200583029633624366270535938764649011608529985453862682828520308254966906570751864850343873209469036366633993344180306127743057454462702806809998214290747419300360952539815490267922161749006449963857162821282377815)])
]

set_option maxRecDepth 8192 in
private theorem ok48 : checkList 97 w48 = true := by decide +kernel

private def w49 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (99, 2111, [(3, 637811302993833248267157632596329159542804067543010532238403835137346566946445798283557160542343627026553908727217509004127077686203802392044251238107253914137017572072480571549279271359445554802569176207204571176375314260316489627046257600369503861721925427893204418222452003685027072255736283728080117267700259409262756102811406169297220259401195642495241), (11, 863392595901479851728065575860639919360331992166392974745012352966638962833952535419818524318204861639670877834515704577844621477265070816521087595702189130717400985976544328781093743591894581322752015072938139903634660278222662727138718042394164714006488636594071688795701255283379140297443334479465197595860868108253115834058009565057486507482842048155781)]),
  (100, 263, [(2, 391069063399898636659656484871919678383814691043510436150962641952294605838970404719232166897982236363660940728708909170496657486586867858453796007027258539802324644397614530193833319654480762043299046932203879846532105394909222557397906789834121667830934592945931628755199150115297755798245786961377435018728661264557660116933310867895501065255221249130033218), (5, 542443389509114694446700622984304057929690587124371942633589583352796472918295915706103881528874838633503759096993502518249092020857345644474742789629610244865523521128247688912720694767182140384868683597303441302180780356705802616532756709232587800372903231759675986549691454166307266432221910512148989132465186470980479756699775431782647491572107469465432120)])
]

set_option maxRecDepth 8192 in
private theorem ok49 : checkList 99 w49 = true := by decide +kernel

end OMAProofA224480

theorem OMA.solution : OMA.R_oeis_a224480_R1.H1 := by
  intro n hn1 hn100
  if h_0_24 : n ≤ 50 then
    if h_0_12 : n ≤ 26 then
      if h_0_6 : n ≤ 14 then
        if h_0_3 : n ≤ 8 then
          if h_0_1 : n ≤ 4 then
            if h_0_0 : n ≤ 2 then
              exact OMAProofA224480.checkList_sound 1 OMAProofA224480.w0 OMAProofA224480.ok0 n (by omega) (by rw [show OMAProofA224480.w0.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 3 OMAProofA224480.w1 OMAProofA224480.ok1 n (by omega) (by rw [show OMAProofA224480.w1.length = 2 by decide]; omega)
          else
            if h_2_2 : n ≤ 6 then
              exact OMAProofA224480.checkList_sound 5 OMAProofA224480.w2 OMAProofA224480.ok2 n (by omega) (by rw [show OMAProofA224480.w2.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 7 OMAProofA224480.w3 OMAProofA224480.ok3 n (by omega) (by rw [show OMAProofA224480.w3.length = 2 by decide]; omega)
        else
          if h_4_5 : n ≤ 12 then
            if h_4_4 : n ≤ 10 then
              exact OMAProofA224480.checkList_sound 9 OMAProofA224480.w4 OMAProofA224480.ok4 n (by omega) (by rw [show OMAProofA224480.w4.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 11 OMAProofA224480.w5 OMAProofA224480.ok5 n (by omega) (by rw [show OMAProofA224480.w5.length = 2 by decide]; omega)
          else
            exact OMAProofA224480.checkList_sound 13 OMAProofA224480.w6 OMAProofA224480.ok6 n (by omega) (by rw [show OMAProofA224480.w6.length = 2 by decide]; omega)
      else
        if h_7_9 : n ≤ 20 then
          if h_7_8 : n ≤ 18 then
            if h_7_7 : n ≤ 16 then
              exact OMAProofA224480.checkList_sound 15 OMAProofA224480.w7 OMAProofA224480.ok7 n (by omega) (by rw [show OMAProofA224480.w7.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 17 OMAProofA224480.w8 OMAProofA224480.ok8 n (by omega) (by rw [show OMAProofA224480.w8.length = 2 by decide]; omega)
          else
            exact OMAProofA224480.checkList_sound 19 OMAProofA224480.w9 OMAProofA224480.ok9 n (by omega) (by rw [show OMAProofA224480.w9.length = 2 by decide]; omega)
        else
          if h_10_11 : n ≤ 24 then
            if h_10_10 : n ≤ 22 then
              exact OMAProofA224480.checkList_sound 21 OMAProofA224480.w10 OMAProofA224480.ok10 n (by omega) (by rw [show OMAProofA224480.w10.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 23 OMAProofA224480.w11 OMAProofA224480.ok11 n (by omega) (by rw [show OMAProofA224480.w11.length = 2 by decide]; omega)
          else
            exact OMAProofA224480.checkList_sound 25 OMAProofA224480.w12 OMAProofA224480.ok12 n (by omega) (by rw [show OMAProofA224480.w12.length = 2 by decide]; omega)
    else
      if h_13_18 : n ≤ 38 then
        if h_13_15 : n ≤ 32 then
          if h_13_14 : n ≤ 30 then
            if h_13_13 : n ≤ 28 then
              exact OMAProofA224480.checkList_sound 27 OMAProofA224480.w13 OMAProofA224480.ok13 n (by omega) (by rw [show OMAProofA224480.w13.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 29 OMAProofA224480.w14 OMAProofA224480.ok14 n (by omega) (by rw [show OMAProofA224480.w14.length = 2 by decide]; omega)
          else
            exact OMAProofA224480.checkList_sound 31 OMAProofA224480.w15 OMAProofA224480.ok15 n (by omega) (by rw [show OMAProofA224480.w15.length = 2 by decide]; omega)
        else
          if h_16_17 : n ≤ 36 then
            if h_16_16 : n ≤ 34 then
              exact OMAProofA224480.checkList_sound 33 OMAProofA224480.w16 OMAProofA224480.ok16 n (by omega) (by rw [show OMAProofA224480.w16.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 35 OMAProofA224480.w17 OMAProofA224480.ok17 n (by omega) (by rw [show OMAProofA224480.w17.length = 2 by decide]; omega)
          else
            exact OMAProofA224480.checkList_sound 37 OMAProofA224480.w18 OMAProofA224480.ok18 n (by omega) (by rw [show OMAProofA224480.w18.length = 2 by decide]; omega)
      else
        if h_19_21 : n ≤ 44 then
          if h_19_20 : n ≤ 42 then
            if h_19_19 : n ≤ 40 then
              exact OMAProofA224480.checkList_sound 39 OMAProofA224480.w19 OMAProofA224480.ok19 n (by omega) (by rw [show OMAProofA224480.w19.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 41 OMAProofA224480.w20 OMAProofA224480.ok20 n (by omega) (by rw [show OMAProofA224480.w20.length = 2 by decide]; omega)
          else
            exact OMAProofA224480.checkList_sound 43 OMAProofA224480.w21 OMAProofA224480.ok21 n (by omega) (by rw [show OMAProofA224480.w21.length = 2 by decide]; omega)
        else
          if h_22_23 : n ≤ 48 then
            if h_22_22 : n ≤ 46 then
              exact OMAProofA224480.checkList_sound 45 OMAProofA224480.w22 OMAProofA224480.ok22 n (by omega) (by rw [show OMAProofA224480.w22.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 47 OMAProofA224480.w23 OMAProofA224480.ok23 n (by omega) (by rw [show OMAProofA224480.w23.length = 2 by decide]; omega)
          else
            exact OMAProofA224480.checkList_sound 49 OMAProofA224480.w24 OMAProofA224480.ok24 n (by omega) (by rw [show OMAProofA224480.w24.length = 2 by decide]; omega)
  else
    if h_25_37 : n ≤ 76 then
      if h_25_31 : n ≤ 64 then
        if h_25_28 : n ≤ 58 then
          if h_25_26 : n ≤ 54 then
            if h_25_25 : n ≤ 52 then
              exact OMAProofA224480.checkList_sound 51 OMAProofA224480.w25 OMAProofA224480.ok25 n (by omega) (by rw [show OMAProofA224480.w25.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 53 OMAProofA224480.w26 OMAProofA224480.ok26 n (by omega) (by rw [show OMAProofA224480.w26.length = 2 by decide]; omega)
          else
            if h_27_27 : n ≤ 56 then
              exact OMAProofA224480.checkList_sound 55 OMAProofA224480.w27 OMAProofA224480.ok27 n (by omega) (by rw [show OMAProofA224480.w27.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 57 OMAProofA224480.w28 OMAProofA224480.ok28 n (by omega) (by rw [show OMAProofA224480.w28.length = 2 by decide]; omega)
        else
          if h_29_30 : n ≤ 62 then
            if h_29_29 : n ≤ 60 then
              exact OMAProofA224480.checkList_sound 59 OMAProofA224480.w29 OMAProofA224480.ok29 n (by omega) (by rw [show OMAProofA224480.w29.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 61 OMAProofA224480.w30 OMAProofA224480.ok30 n (by omega) (by rw [show OMAProofA224480.w30.length = 2 by decide]; omega)
          else
            exact OMAProofA224480.checkList_sound 63 OMAProofA224480.w31 OMAProofA224480.ok31 n (by omega) (by rw [show OMAProofA224480.w31.length = 2 by decide]; omega)
      else
        if h_32_34 : n ≤ 70 then
          if h_32_33 : n ≤ 68 then
            if h_32_32 : n ≤ 66 then
              exact OMAProofA224480.checkList_sound 65 OMAProofA224480.w32 OMAProofA224480.ok32 n (by omega) (by rw [show OMAProofA224480.w32.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 67 OMAProofA224480.w33 OMAProofA224480.ok33 n (by omega) (by rw [show OMAProofA224480.w33.length = 2 by decide]; omega)
          else
            exact OMAProofA224480.checkList_sound 69 OMAProofA224480.w34 OMAProofA224480.ok34 n (by omega) (by rw [show OMAProofA224480.w34.length = 2 by decide]; omega)
        else
          if h_35_36 : n ≤ 74 then
            if h_35_35 : n ≤ 72 then
              exact OMAProofA224480.checkList_sound 71 OMAProofA224480.w35 OMAProofA224480.ok35 n (by omega) (by rw [show OMAProofA224480.w35.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 73 OMAProofA224480.w36 OMAProofA224480.ok36 n (by omega) (by rw [show OMAProofA224480.w36.length = 2 by decide]; omega)
          else
            exact OMAProofA224480.checkList_sound 75 OMAProofA224480.w37 OMAProofA224480.ok37 n (by omega) (by rw [show OMAProofA224480.w37.length = 2 by decide]; omega)
    else
      if h_38_43 : n ≤ 88 then
        if h_38_40 : n ≤ 82 then
          if h_38_39 : n ≤ 80 then
            if h_38_38 : n ≤ 78 then
              exact OMAProofA224480.checkList_sound 77 OMAProofA224480.w38 OMAProofA224480.ok38 n (by omega) (by rw [show OMAProofA224480.w38.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 79 OMAProofA224480.w39 OMAProofA224480.ok39 n (by omega) (by rw [show OMAProofA224480.w39.length = 2 by decide]; omega)
          else
            exact OMAProofA224480.checkList_sound 81 OMAProofA224480.w40 OMAProofA224480.ok40 n (by omega) (by rw [show OMAProofA224480.w40.length = 2 by decide]; omega)
        else
          if h_41_42 : n ≤ 86 then
            if h_41_41 : n ≤ 84 then
              exact OMAProofA224480.checkList_sound 83 OMAProofA224480.w41 OMAProofA224480.ok41 n (by omega) (by rw [show OMAProofA224480.w41.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 85 OMAProofA224480.w42 OMAProofA224480.ok42 n (by omega) (by rw [show OMAProofA224480.w42.length = 2 by decide]; omega)
          else
            exact OMAProofA224480.checkList_sound 87 OMAProofA224480.w43 OMAProofA224480.ok43 n (by omega) (by rw [show OMAProofA224480.w43.length = 2 by decide]; omega)
      else
        if h_44_46 : n ≤ 94 then
          if h_44_45 : n ≤ 92 then
            if h_44_44 : n ≤ 90 then
              exact OMAProofA224480.checkList_sound 89 OMAProofA224480.w44 OMAProofA224480.ok44 n (by omega) (by rw [show OMAProofA224480.w44.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 91 OMAProofA224480.w45 OMAProofA224480.ok45 n (by omega) (by rw [show OMAProofA224480.w45.length = 2 by decide]; omega)
          else
            exact OMAProofA224480.checkList_sound 93 OMAProofA224480.w46 OMAProofA224480.ok46 n (by omega) (by rw [show OMAProofA224480.w46.length = 2 by decide]; omega)
        else
          if h_47_48 : n ≤ 98 then
            if h_47_47 : n ≤ 96 then
              exact OMAProofA224480.checkList_sound 95 OMAProofA224480.w47 OMAProofA224480.ok47 n (by omega) (by rw [show OMAProofA224480.w47.length = 2 by decide]; omega)
            else
              exact OMAProofA224480.checkList_sound 97 OMAProofA224480.w48 OMAProofA224480.ok48 n (by omega) (by rw [show OMAProofA224480.w48.length = 2 by decide]; omega)
          else
            exact OMAProofA224480.checkList_sound 99 OMAProofA224480.w49 OMAProofA224480.ok49 n (by omega) (by rw [show OMAProofA224480.w49.length = 2 by decide]; omega)
