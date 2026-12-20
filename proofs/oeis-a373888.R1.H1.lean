import OMAReductions.R_oeis_a373888_R1
import Mathlib

/-!
# Finite verification for oeis-a373888.R1.H1 (13 ≤ n ≤ 9592)

This file proves `OMA.R_oeis_a373888_R1.H1`: for every `13 ≤ n ≤ 9592`, the `n`-th prime
`p = Nat.nth Nat.Prime (n - 1)` ends a 3-term arithmetic progression of primes (`3 ≤ a n`).
We certify primality for all `p < 317^2 = 100489` via `Nat.gcd p PROD313 = 1` where `PROD313`
is the product of all 65 primes below `317`, then sweep all 49,996 odd integers up to `99991`
in binary-tree chunks to simultaneously certify `Nat.count Nat.Prime 99992 ≥ 9592` and an
explicit 3-term prime AP `(q, (p + q) / 2, p)` for every prime `41 ≤ p ≤ 99991`.
-/

namespace OMA.P_oeis_a373888_R1_H1

open OMA.S_oeis_a373888

-- ============================================================================
-- PART 1: Fast primality for p < 317^2 = 100489 via gcd with PROD313
-- ============================================================================

private def smallPrimes317 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]

private def PROD313 : ℕ :=
  61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210

private lemma PROD313_eq : PROD313 = smallPrimes317.prod := by
  decide

private def oddPrimes557 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557]

private def allPow2 (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => f lo
  | k + 1 => allPow2 f lo k && allPow2 f (lo + 2 ^ k) k

private lemma allPow2_sound (f : ℕ → Bool) :
    ∀ (k lo n : ℕ), allPow2 f lo k = true → lo ≤ n → n < lo + 2 ^ k → f n = true
  | 0, lo, n, h, h1, h2 => by
    have heq : n = lo := by omega
    subst heq
    exact h
  | k + 1, lo, n, h, h1, h2 => by
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hlt : n < lo + 2 ^ k
    · exact allPow2_sound f k lo n h.1 h1 hlt
    · exact allPow2_sound f k (lo + 2 ^ k) n h.2 (by omega) (by rw [pow_succ] at h2; omega)

private def isPrimeLt317Check (d : ℕ) : Bool :=
  decide (2 ≤ d) && decide (d < 317) &&
    ([2, 3, 5, 7, 11, 13, 17] : List ℕ).all (fun k => decide (d ≤ k) || decide (d % k ≠ 0))

private lemma prime_lt_19_mem (p : ℕ) (hp : p < 19) (hpr : p.Prime) :
    p ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ) := by
  have h2 := hpr.two_le
  interval_cases p <;> first | decide | exact absurd hpr (by decide)

private lemma smallPrimes317_all_prime_lt :
    ∀ d ∈ smallPrimes317, d.Prime ∧ d < 317 := by
  have hall : smallPrimes317.all isPrimeLt317Check = true := by decide
  intro d hd
  have h1 := List.all_eq_true.mp hall d hd
  unfold isPrimeLt317Check at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases h1 with ⟨⟨hd2, hd317⟩, hdiv⟩
  refine ⟨?_, hd317⟩
  by_contra hnp
  let k := d.minFac
  have hk_prime : k.Prime := Nat.minFac_prime (by omega)
  have hk_dvd : k ∣ d := Nat.minFac_dvd d
  have hk_sq : k * k ≤ d := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hk_lt_d : k < d := by
    have hle := Nat.le_of_dvd (by omega) hk_dvd
    rcases eq_or_lt_of_le hle with hkd | hlt'
    · exact absurd (hkd ▸ hk_prime) hnp
    · exact hlt'
  have hk_lt19 : k < 19 := by nlinarith
  have hk_mem := prime_lt_19_mem k hk_lt19 hk_prime
  have hchk := List.all_eq_true.mp hdiv k hk_mem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with hle | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hk_dvd)

private def checkCovered317 (d : ℕ) : Bool :=
  decide (d < 2) || decide (317 ≤ d) || decide (d ∈ smallPrimes317) ||
    ([2, 3, 5, 7, 11, 13, 17] : List ℕ).any (fun k => decide (k < d) && decide (d % k = 0))

private lemma prime_lt_317_mem (d : ℕ) (hd : d < 317) (hp : d.Prime) :
    d ∈ smallPrimes317 := by
  have hall : allPow2 checkCovered317 0 9 = true := by decide
  have h1 := allPow2_sound checkCovered317 9 0 d hall (Nat.zero_le d) (by omega)
  unfold checkCovered317 at h1
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h1
  have hd2 := hp.two_le
  rcases h1 with ((hlt2 | hge) | hmem) | ⟨k, hk_mem, hkd, hmod⟩
  · omega
  · omega
  · exact hmem
  · have hk2 : 2 ≤ k := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
      omega
    rcases hp.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private lemma coprime_list_prod :
    ∀ (l : List ℕ) (p : ℕ), (∀ q ∈ l, Nat.Coprime p q) → Nat.Coprime p l.prod
  | [], _, _ => Nat.coprime_one_right _
  | q :: qs, p, h =>
    Nat.Coprime.mul_right (h q List.mem_cons_self)
      (coprime_list_prod qs p fun r hr => h r (List.mem_cons_of_mem q hr))

private def isPrimeFast (p : ℕ) : Bool :=
  if p < 317 then decide (p ∈ smallPrimes317)
  else Nat.gcd p PROD313 == 1

private lemma isPrimeFast_iff {p : ℕ} (hlt : p < 100489) :
    isPrimeFast p = true ↔ p.Prime := by
  unfold isPrimeFast
  split_ifs with hp317
  · simp only [decide_eq_true_eq]
    exact ⟨fun h => (smallPrimes317_all_prime_lt p h).1, prime_lt_317_mem p hp317⟩
  · simp only [beq_iff_eq]
    constructor
    · intro hgcd
      by_contra hnp
      let d := p.minFac
      have hd_prime : d.Prime := Nat.minFac_prime (by omega)
      have hd_dvd_p : d ∣ p := Nat.minFac_dvd p
      have hd_sq : d * d ≤ p := by
        have := Nat.minFac_sq_le_self (by omega) hnp
        simpa [sq] using this
      have hd_lt317 : d < 317 := by nlinarith
      have hd_mem : d ∈ smallPrimes317 := prime_lt_317_mem d hd_lt317 hd_prime
      have hd_dvd_prod : d ∣ PROD313 := by
        rw [PROD313_eq]; exact List.dvd_prod hd_mem
      have hd_dvd_1 : d ∣ 1 := by
        rw [← hgcd]; exact Nat.dvd_gcd hd_dvd_p hd_dvd_prod
      exact hd_prime.not_dvd_one hd_dvd_1
    · intro hp
      rw [PROD313_eq]
      exact coprime_list_prod smallPrimes317 p fun q hq => by
        obtain ⟨hq_pr, hq_lt⟩ := smallPrimes317_all_prime_lt q hq
        exact (Nat.coprime_primes hp hq_pr).mpr (by omega)

private lemma oddPrimes557_spec :
    ∀ q ∈ oddPrimes557, q.Prime ∧ q % 2 = 1 := by
  have hall : oddPrimes557.all (fun q => decide (q < 100489) && decide (q % 2 = 1) && isPrimeFast q) = true := by
    decide
  intro q hq
  have h1 := List.all_eq_true.mp hall q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨(isPrimeFast_iff h1.1.1).mp h1.2, h1.1.2⟩

-- ============================================================================
-- PART 2: Simultaneous odd-prime counting and 3-AP certification
-- ============================================================================

private def checkOdd (k : ℕ) : Option ℕ :=
  let p := 2 * k + 1
  if isPrimeFast p then
    if decide (p < 41) || oddPrimes557.any (fun q => decide (q < p) && isPrimeFast ((p + q) / 2))
    then some 1
    else none
  else some 0

private def runPow2 (lo : ℕ) : ℕ → Option ℕ
  | 0 => checkOdd lo
  | e + 1 =>
    match runPow2 lo e, runPow2 (lo + 2 ^ e) e with
    | some a, some b => some (a + b)
    | _, _ => none

private def SegOK (a b cnt : ℕ) : Prop :=
  ((Finset.Ico a b).filter (fun k => (2 * k + 1).Prime)).card = cnt ∧
  ∀ k, a ≤ k → k < b → (2 * k + 1).Prime → 41 ≤ 2 * k + 1 → HasAP (2 * k + 1) 3

private lemma combine_seg {a b c c1 c2 : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : SegOK a b c1) (h2 : SegOK b c c2) : SegOK a c (c1 + c2) := by
  refine ⟨?_, fun k hk1 hk2 hpr h41 => ?_⟩
  · have hunion : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c :=
      (Finset.Ico_union_Ico_eq_Ico hab hbc).symm
    have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b c) :=
      Finset.Ico_disjoint_Ico_consecutive a b c
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj), h1.1, h2.1]
  · by_cases hkb : k < b
    · exact h1.2 k hk1 hkb hpr h41
    · exact h2.2 k (by omega) hk2 hpr h41

private lemma checkOdd_sound {k cnt : ℕ} (hk : 2 * k + 1 < 100489) (h : checkOdd k = some cnt) :
    SegOK k (k + 1) cnt := by
  unfold checkOdd at h
  dsimp only at h
  have hico : Finset.Ico k (k + 1) = {k} := Nat.Ico_succ_singleton k
  by_cases hpr : isPrimeFast (2 * k + 1) = true
  · rw [if_pos hpr] at h
    split_ifs at h with hap
    · cases h
      have hp : (2 * k + 1).Prime := (isPrimeFast_iff hk).mp hpr
      refine ⟨by rw [hico, Finset.filter_singleton, if_pos hp, Finset.card_singleton], ?_⟩
      intro k' hk1 hk2 _ h41
      have hk_eq : k' = k := by omega
      subst k'
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at hap
      rcases hap with hlt41 | ⟨q, hq_mem, hq_lt, hmid_chk⟩
      · omega
      · obtain ⟨hq_pr, hq_odd⟩ := oddPrimes557_spec q hq_mem
        have hmid_lt : (2 * k + 1 + q) / 2 < 100489 := by omega
        have hmid_pr : ((2 * k + 1 + q) / 2).Prime := (isPrimeFast_iff hmid_lt).mp hmid_chk
        let d := (2 * k + 1 - q) / 2
        refine ⟨d, Finset.mem_range.mpr (by omega), by omega, fun j hj => ?_⟩
        interval_cases j
        · exact ⟨by omega, by simpa using hp⟩
        · refine ⟨by omega, ?_⟩
          have heq : 2 * k + 1 - 1 * d = (2 * k + 1 + q) / 2 := by dsimp [d]; omega
          rw [heq]; exact hmid_pr
        · refine ⟨by omega, ?_⟩
          have heq : 2 * k + 1 - 2 * d = q := by dsimp [d]; omega
          rw [heq]; exact hq_pr
  · rw [if_neg hpr] at h
    cases h
    have hnp : ¬ (2 * k + 1).Prime := fun hp => hpr ((isPrimeFast_iff hk).mpr hp)
    refine ⟨by rw [hico, Finset.filter_singleton, if_neg hnp, Finset.card_empty], ?_⟩
    intro k' hk1 hk2 hp' _
    have hk_eq : k' = k := by omega
    subst k'
    exact absurd hp' hnp

private lemma runPow2_sound :
    ∀ (lo e cnt : ℕ), runPow2 lo e = some cnt → 2 * (lo + 2 ^ e) ≤ 100489 →
      SegOK lo (lo + 2 ^ e) cnt
  | lo, 0, cnt, h, hlt => checkOdd_sound (by omega) h
  | lo, e + 1, cnt, h, hlt => by
    unfold runPow2 at h
    cases h1 : runPow2 lo e with
    | none => rw [h1] at h; simp at h
    | some a =>
      cases h2 : runPow2 (lo + 2 ^ e) e with
      | none => rw [h1, h2] at h; simp at h
      | some b =>
        rw [h1, h2] at h
        injection h with hcnt
        subst hcnt
        have hlt1 : 2 * (lo + 2 ^ e) ≤ 100489 := by rw [pow_succ] at hlt; omega
        have hlt2 : 2 * (lo + 2 ^ e + 2 ^ e) ≤ 100489 := by rw [pow_succ] at hlt; omega
        have hs1 := runPow2_sound lo e a h1 hlt1
        have hs2 := runPow2_sound (lo + 2 ^ e) e b h2 hlt2
        have hpow : lo + 2 ^ (e + 1) = lo + 2 ^ e + 2 ^ e := by rw [pow_succ]; omega
        rw [hpow]
        exact combine_seg (Nat.le_add_right lo (2 ^ e)) (Nat.le_add_right _ (2 ^ e)) hs1 hs2

-- ============================================================================
-- PART 3: 53 verified chunks covering k ∈ [0, 49996) (all odd numbers ≤ 99991)
-- ============================================================================

private lemma chk_00 : runPow2 0 10 = some 308 := by decide
private lemma chk_01 : runPow2 1024 10 = some 255 := by decide
private lemma chk_02 : runPow2 2048 10 = some 237 := by decide
private lemma chk_03 : runPow2 3072 10 = some 227 := by decide
private lemma chk_04 : runPow2 4096 10 = some 226 := by decide
private lemma chk_05 : runPow2 5120 10 = some 215 := by decide
private lemma chk_06 : runPow2 6144 10 = some 212 := by decide
private lemma chk_07 : runPow2 7168 10 = some 219 := by decide
private lemma chk_08 : runPow2 8192 10 = some 210 := by decide
private lemma chk_09 : runPow2 9216 10 = some 202 := by decide
private lemma chk_10 : runPow2 10240 10 = some 205 := by decide
private lemma chk_11 : runPow2 11264 10 = some 208 := by decide
private lemma chk_12 : runPow2 12288 10 = some 193 := by decide
private lemma chk_13 : runPow2 13312 10 = some 206 := by decide
private lemma chk_14 : runPow2 14336 10 = some 190 := by decide
private lemma chk_15 : runPow2 15360 10 = some 198 := by decide
private lemma chk_16 : runPow2 16384 10 = some 204 := by decide
private lemma chk_17 : runPow2 17408 10 = some 192 := by decide
private lemma chk_18 : runPow2 18432 10 = some 190 := by decide
private lemma chk_19 : runPow2 19456 10 = some 190 := by decide
private lemma chk_20 : runPow2 20480 10 = some 207 := by decide
private lemma chk_21 : runPow2 21504 10 = some 183 := by decide
private lemma chk_22 : runPow2 22528 10 = some 180 := by decide
private lemma chk_23 : runPow2 23552 10 = some 193 := by decide
private lemma chk_24 : runPow2 24576 10 = some 188 := by decide
private lemma chk_25 : runPow2 25600 10 = some 193 := by decide
private lemma chk_26 : runPow2 26624 10 = some 184 := by decide
private lemma chk_27 : runPow2 27648 10 = some 198 := by decide
private lemma chk_28 : runPow2 28672 10 = some 189 := by decide
private lemma chk_29 : runPow2 29696 10 = some 176 := by decide
private lemma chk_30 : runPow2 30720 10 = some 184 := by decide
private lemma chk_31 : runPow2 31744 10 = some 179 := by decide
private lemma chk_32 : runPow2 32768 10 = some 192 := by decide
private lemma chk_33 : runPow2 33792 10 = some 172 := by decide
private lemma chk_34 : runPow2 34816 10 = some 189 := by decide
private lemma chk_35 : runPow2 35840 10 = some 186 := by decide
private lemma chk_36 : runPow2 36864 10 = some 184 := by decide
private lemma chk_37 : runPow2 37888 10 = some 184 := by decide
private lemma chk_38 : runPow2 38912 10 = some 175 := by decide
private lemma chk_39 : runPow2 39936 10 = some 185 := by decide
private lemma chk_40 : runPow2 40960 10 = some 178 := by decide
private lemma chk_41 : runPow2 41984 10 = some 176 := by decide
private lemma chk_42 : runPow2 43008 10 = some 185 := by decide
private lemma chk_43 : runPow2 44032 10 = some 179 := by decide
private lemma chk_44 : runPow2 45056 10 = some 172 := by decide
private lemma chk_45 : runPow2 46080 10 = some 188 := by decide
private lemma chk_46 : runPow2 47104 10 = some 184 := by decide
private lemma chk_47 : runPow2 48128 10 = some 168 := by decide
private lemma chk_48 : runPow2 49152 9 = some 94 := by decide
private lemma chk_49 : runPow2 49664 8 = some 47 := by decide
private lemma chk_50 : runPow2 49920 6 = some 9 := by decide
private lemma chk_51 : runPow2 49984 3 = some 1 := by decide
private lemma chk_52 : runPow2 49992 2 = some 2 := by decide

private lemma all_odds_ok : SegOK 0 49996 9591 := by
  have h00 := runPow2_sound 0 10 308 chk_00 (by omega)
  have h01 := combine_seg (a := 0) (b := 1024) (c := 2048) (c1 := 308) (c2 := 255) (by omega) (by omega) h00 (runPow2_sound 1024 10 255 chk_01 (by omega))
  have h02 := combine_seg (a := 0) (b := 2048) (c := 3072) (c1 := 563) (c2 := 237) (by omega) (by omega) h01 (runPow2_sound 2048 10 237 chk_02 (by omega))
  have h03 := combine_seg (a := 0) (b := 3072) (c := 4096) (c1 := 800) (c2 := 227) (by omega) (by omega) h02 (runPow2_sound 3072 10 227 chk_03 (by omega))
  have h04 := combine_seg (a := 0) (b := 4096) (c := 5120) (c1 := 1027) (c2 := 226) (by omega) (by omega) h03 (runPow2_sound 4096 10 226 chk_04 (by omega))
  have h05 := combine_seg (a := 0) (b := 5120) (c := 6144) (c1 := 1253) (c2 := 215) (by omega) (by omega) h04 (runPow2_sound 5120 10 215 chk_05 (by omega))
  have h06 := combine_seg (a := 0) (b := 6144) (c := 7168) (c1 := 1468) (c2 := 212) (by omega) (by omega) h05 (runPow2_sound 6144 10 212 chk_06 (by omega))
  have h07 := combine_seg (a := 0) (b := 7168) (c := 8192) (c1 := 1680) (c2 := 219) (by omega) (by omega) h06 (runPow2_sound 7168 10 219 chk_07 (by omega))
  have h08 := combine_seg (a := 0) (b := 8192) (c := 9216) (c1 := 1899) (c2 := 210) (by omega) (by omega) h07 (runPow2_sound 8192 10 210 chk_08 (by omega))
  have h09 := combine_seg (a := 0) (b := 9216) (c := 10240) (c1 := 2109) (c2 := 202) (by omega) (by omega) h08 (runPow2_sound 9216 10 202 chk_09 (by omega))
  have h10 := combine_seg (a := 0) (b := 10240) (c := 11264) (c1 := 2311) (c2 := 205) (by omega) (by omega) h09 (runPow2_sound 10240 10 205 chk_10 (by omega))
  have h11 := combine_seg (a := 0) (b := 11264) (c := 12288) (c1 := 2516) (c2 := 208) (by omega) (by omega) h10 (runPow2_sound 11264 10 208 chk_11 (by omega))
  have h12 := combine_seg (a := 0) (b := 12288) (c := 13312) (c1 := 2724) (c2 := 193) (by omega) (by omega) h11 (runPow2_sound 12288 10 193 chk_12 (by omega))
  have h13 := combine_seg (a := 0) (b := 13312) (c := 14336) (c1 := 2917) (c2 := 206) (by omega) (by omega) h12 (runPow2_sound 13312 10 206 chk_13 (by omega))
  have h14 := combine_seg (a := 0) (b := 14336) (c := 15360) (c1 := 3123) (c2 := 190) (by omega) (by omega) h13 (runPow2_sound 14336 10 190 chk_14 (by omega))
  have h15 := combine_seg (a := 0) (b := 15360) (c := 16384) (c1 := 3313) (c2 := 198) (by omega) (by omega) h14 (runPow2_sound 15360 10 198 chk_15 (by omega))
  have h16 := combine_seg (a := 0) (b := 16384) (c := 17408) (c1 := 3511) (c2 := 204) (by omega) (by omega) h15 (runPow2_sound 16384 10 204 chk_16 (by omega))
  have h17 := combine_seg (a := 0) (b := 17408) (c := 18432) (c1 := 3715) (c2 := 192) (by omega) (by omega) h16 (runPow2_sound 17408 10 192 chk_17 (by omega))
  have h18 := combine_seg (a := 0) (b := 18432) (c := 19456) (c1 := 3907) (c2 := 190) (by omega) (by omega) h17 (runPow2_sound 18432 10 190 chk_18 (by omega))
  have h19 := combine_seg (a := 0) (b := 19456) (c := 20480) (c1 := 4097) (c2 := 190) (by omega) (by omega) h18 (runPow2_sound 19456 10 190 chk_19 (by omega))
  have h20 := combine_seg (a := 0) (b := 20480) (c := 21504) (c1 := 4287) (c2 := 207) (by omega) (by omega) h19 (runPow2_sound 20480 10 207 chk_20 (by omega))
  have h21 := combine_seg (a := 0) (b := 21504) (c := 22528) (c1 := 4494) (c2 := 183) (by omega) (by omega) h20 (runPow2_sound 21504 10 183 chk_21 (by omega))
  have h22 := combine_seg (a := 0) (b := 22528) (c := 23552) (c1 := 4677) (c2 := 180) (by omega) (by omega) h21 (runPow2_sound 22528 10 180 chk_22 (by omega))
  have h23 := combine_seg (a := 0) (b := 23552) (c := 24576) (c1 := 4857) (c2 := 193) (by omega) (by omega) h22 (runPow2_sound 23552 10 193 chk_23 (by omega))
  have h24 := combine_seg (a := 0) (b := 24576) (c := 25600) (c1 := 5050) (c2 := 188) (by omega) (by omega) h23 (runPow2_sound 24576 10 188 chk_24 (by omega))
  have h25 := combine_seg (a := 0) (b := 25600) (c := 26624) (c1 := 5238) (c2 := 193) (by omega) (by omega) h24 (runPow2_sound 25600 10 193 chk_25 (by omega))
  have h26 := combine_seg (a := 0) (b := 26624) (c := 27648) (c1 := 5431) (c2 := 184) (by omega) (by omega) h25 (runPow2_sound 26624 10 184 chk_26 (by omega))
  have h27 := combine_seg (a := 0) (b := 27648) (c := 28672) (c1 := 5615) (c2 := 198) (by omega) (by omega) h26 (runPow2_sound 27648 10 198 chk_27 (by omega))
  have h28 := combine_seg (a := 0) (b := 28672) (c := 29696) (c1 := 5813) (c2 := 189) (by omega) (by omega) h27 (runPow2_sound 28672 10 189 chk_28 (by omega))
  have h29 := combine_seg (a := 0) (b := 29696) (c := 30720) (c1 := 6002) (c2 := 176) (by omega) (by omega) h28 (runPow2_sound 29696 10 176 chk_29 (by omega))
  have h30 := combine_seg (a := 0) (b := 30720) (c := 31744) (c1 := 6178) (c2 := 184) (by omega) (by omega) h29 (runPow2_sound 30720 10 184 chk_30 (by omega))
  have h31 := combine_seg (a := 0) (b := 31744) (c := 32768) (c1 := 6362) (c2 := 179) (by omega) (by omega) h30 (runPow2_sound 31744 10 179 chk_31 (by omega))
  have h32 := combine_seg (a := 0) (b := 32768) (c := 33792) (c1 := 6541) (c2 := 192) (by omega) (by omega) h31 (runPow2_sound 32768 10 192 chk_32 (by omega))
  have h33 := combine_seg (a := 0) (b := 33792) (c := 34816) (c1 := 6733) (c2 := 172) (by omega) (by omega) h32 (runPow2_sound 33792 10 172 chk_33 (by omega))
  have h34 := combine_seg (a := 0) (b := 34816) (c := 35840) (c1 := 6905) (c2 := 189) (by omega) (by omega) h33 (runPow2_sound 34816 10 189 chk_34 (by omega))
  have h35 := combine_seg (a := 0) (b := 35840) (c := 36864) (c1 := 7094) (c2 := 186) (by omega) (by omega) h34 (runPow2_sound 35840 10 186 chk_35 (by omega))
  have h36 := combine_seg (a := 0) (b := 36864) (c := 37888) (c1 := 7280) (c2 := 184) (by omega) (by omega) h35 (runPow2_sound 36864 10 184 chk_36 (by omega))
  have h37 := combine_seg (a := 0) (b := 37888) (c := 38912) (c1 := 7464) (c2 := 184) (by omega) (by omega) h36 (runPow2_sound 37888 10 184 chk_37 (by omega))
  have h38 := combine_seg (a := 0) (b := 38912) (c := 39936) (c1 := 7648) (c2 := 175) (by omega) (by omega) h37 (runPow2_sound 38912 10 175 chk_38 (by omega))
  have h39 := combine_seg (a := 0) (b := 39936) (c := 40960) (c1 := 7823) (c2 := 185) (by omega) (by omega) h38 (runPow2_sound 39936 10 185 chk_39 (by omega))
  have h40 := combine_seg (a := 0) (b := 40960) (c := 41984) (c1 := 8008) (c2 := 178) (by omega) (by omega) h39 (runPow2_sound 40960 10 178 chk_40 (by omega))
  have h41 := combine_seg (a := 0) (b := 41984) (c := 43008) (c1 := 8186) (c2 := 176) (by omega) (by omega) h40 (runPow2_sound 41984 10 176 chk_41 (by omega))
  have h42 := combine_seg (a := 0) (b := 43008) (c := 44032) (c1 := 8362) (c2 := 185) (by omega) (by omega) h41 (runPow2_sound 43008 10 185 chk_42 (by omega))
  have h43 := combine_seg (a := 0) (b := 44032) (c := 45056) (c1 := 8547) (c2 := 179) (by omega) (by omega) h42 (runPow2_sound 44032 10 179 chk_43 (by omega))
  have h44 := combine_seg (a := 0) (b := 45056) (c := 46080) (c1 := 8726) (c2 := 172) (by omega) (by omega) h43 (runPow2_sound 45056 10 172 chk_44 (by omega))
  have h45 := combine_seg (a := 0) (b := 46080) (c := 47104) (c1 := 8898) (c2 := 188) (by omega) (by omega) h44 (runPow2_sound 46080 10 188 chk_45 (by omega))
  have h46 := combine_seg (a := 0) (b := 47104) (c := 48128) (c1 := 9086) (c2 := 184) (by omega) (by omega) h45 (runPow2_sound 47104 10 184 chk_46 (by omega))
  have h47 := combine_seg (a := 0) (b := 48128) (c := 49152) (c1 := 9270) (c2 := 168) (by omega) (by omega) h46 (runPow2_sound 48128 10 168 chk_47 (by omega))
  have h48 := combine_seg (a := 0) (b := 49152) (c := 49664) (c1 := 9438) (c2 := 94) (by omega) (by omega) h47 (runPow2_sound 49152 9 94 chk_48 (by omega))
  have h49 := combine_seg (a := 0) (b := 49664) (c := 49920) (c1 := 9532) (c2 := 47) (by omega) (by omega) h48 (runPow2_sound 49664 8 47 chk_49 (by omega))
  have h50 := combine_seg (a := 0) (b := 49920) (c := 49984) (c1 := 9579) (c2 := 9) (by omega) (by omega) h49 (runPow2_sound 49920 6 9 chk_50 (by omega))
  have h51 := combine_seg (a := 0) (b := 49984) (c := 49992) (c1 := 9588) (c2 := 1) (by omega) (by omega) h50 (runPow2_sound 49984 3 1 chk_51 (by omega))
  have h52 := combine_seg (a := 0) (b := 49992) (c := 49996) (c1 := 9589) (c2 := 2) (by omega) (by omega) h51 (runPow2_sound 49992 2 2 chk_52 (by omega))
  exact h52

private lemma count_prime_41 : Nat.count Nat.Prime 41 = 12 := by
  decide

private lemma count_prime_99992_ge : 9592 ≤ Nat.count Nat.Prime 99992 := by
  rw [Nat.count_eq_card_filter_range]
  let S_odd := ((Finset.Ico 0 49996).filter (fun k => (2 * k + 1).Prime)).image (fun k => 2 * k + 1)
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by dsimp only at h; omega
  have hcard_odd : S_odd.card = 9591 := by
    rw [Finset.card_image_of_injective _ hinj, all_odds_ok.1]
  have h2_not : 2 ∉ S_odd := by
    intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    omega
  have hsub : insert 2 S_odd ⊆ (Finset.range 99992).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨hk_ico, hk_pr⟩ := Finset.mem_filter.mp hk
      have hk_lt : k < 49996 := (Finset.mem_Ico.mp hk_ico).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk_pr⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem h2_not, hcard_odd] at hle
  omega

private theorem H1_proof : OMA.R_oeis_a373888_R1.H1 := by
  intro n h1 h2
  let p := Nat.nth Nat.Prime (n - 1)
  have hp_prime : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hp_ge41 : 41 ≤ p := by
    by_contra hlt
    push Not at hlt
    have hcnt : Nat.count Nat.Prime p < Nat.count Nat.Prime 41 :=
      Nat.count_strict_mono hp_prime hlt
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime, count_prime_41] at hcnt
    omega
  have hp_lt : p < 99992 := by
    have hlt_cnt : n - 1 < Nat.count Nat.Prime 99992 := by
      have := count_prime_99992_ge; omega
    exact Nat.nth_lt_of_lt_count hlt_cnt
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with h2p | hodd
    · omega
    · exact hodd
  have hp_eq : 2 * (p / 2) + 1 = p := by omega
  have hap : HasAP p 3 := by
    rw [← hp_eq]
    exact all_odds_ok.2 (p / 2) (Nat.zero_le _) (by omega) (hp_eq.symm ▸ hp_prime) (by omega)
  unfold a
  exact Nat.le_findGreatest (by omega) hap

end OMA.P_oeis_a373888_R1_H1

theorem OMA.solution : OMA.R_oeis_a373888_R1.H1 :=
  OMA.P_oeis_a373888_R1_H1.H1_proof
