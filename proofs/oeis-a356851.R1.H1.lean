import OMAReductions.R_oeis_a356851_R1
import Mathlib

-- Proof of oeis-a356851.R1.H1: every m with 1 ≤ m ≤ 100 occurs in A356851.
-- Credit: @bigdegenenergy
-- Method: the greedy rule is replayed for 212 steps by a Boolean checker that the kernel
-- evaluates. The number of prime factors (with multiplicity) is read from a table. The table
-- is certified by trial division: the factor list has the right product and all factors are
-- prime, so it is a permutation of `Nat.primeFactorsList` (`Nat.primeFactorsList_unique`).

open OMA.S_oeis_a356851

namespace OMA.P_oeis_a356851_R1_H1

/-- Trial division with a fuel argument: the prime factors of `n`, divisors from `d` upward. -/
private def fl : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, n, d =>
    if n ≤ 1 then [] else if n % d = 0 then d :: fl f (n / d) d else fl f n (d + 1)

private def pf (n : ℕ) : List ℕ := fl (n + 12) n 2

private def om (j : ℕ) : ℕ := (pf j).length

private def isP (p : ℕ) : Bool := decide (2 ≤ p ∧ ∀ m < p, 2 ≤ m → p % m ≠ 0)

private theorem isP_prime {p : ℕ} (h : isP p = true) : Nat.Prime p := by
  unfold isP at h
  rw [decide_eq_true_eq] at h
  exact Nat.prime_def_lt'.2
    ⟨h.1, fun m h2 hlt hd => h.2 m hlt h2 (Nat.mod_eq_zero_of_dvd hd)⟩

/-- The primes below 600. -/
private def PL : List ℕ :=
  [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
    191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
    401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
    509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]

private theorem PL_isP : PL.all isP = true := by decide +kernel

private theorem PL_prime {p : ℕ} (hp : PL.contains p = true) : Nat.Prime p := by
  have h := List.all_eq_true.1 PL_isP p (List.contains_iff_mem.1 hp)
  exact isP_prime h

private def cert (j : ℕ) : Bool :=
  decide ((pf j).prod = j) && (pf j).all (fun p => PL.contains p)

private theorem cert_all : ∀ j < 600, 0 < j → cert j = true := by decide +kernel

private theorem om_eq {j : ℕ} (hj : j < 600) : om j = j.primeFactorsList.length := by
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    rw [Nat.primeFactorsList_zero]
    rfl
  · have hc := cert_all j hj h0
    unfold cert at hc
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    have hperm := Nat.primeFactorsList_unique hc.1 (fun p hp => PL_prime (hc.2 p hp))
    unfold om
    exact hperm.length_eq

/-- The table of `om j` for `j < 600`. -/
private def OMT : List ℕ :=
  [
    0, 0, 1, 1, 2, 1, 2, 1, 3, 2, 2, 1, 3, 1, 2, 2, 4, 1, 3, 1, 3, 2, 2, 1, 4, 2, 2, 3, 3, 1,
    3, 1, 5, 2, 2, 2, 4, 1, 2, 2, 4, 1, 3, 1, 3, 3, 2, 1, 5, 2, 3, 2, 3, 1, 4, 2, 4, 2, 2, 1,
    4, 1, 2, 3, 6, 2, 3, 1, 3, 2, 3, 1, 5, 1, 2, 3, 3, 2, 3, 1, 5, 4, 2, 1, 4, 2, 2, 2, 4, 1,
    4, 2, 3, 2, 2, 2, 6, 1, 3, 3, 4, 1, 3, 1, 4, 3, 2, 1, 5, 1, 3, 2, 5, 1, 3, 2, 3, 3, 2, 2,
    5, 2, 2, 2, 3, 3, 4, 1, 7, 2, 3, 1, 4, 2, 2, 4, 4, 1, 3, 1, 4, 2, 2, 2, 6, 2, 2, 3, 3, 1,
    4, 1, 4, 3, 3, 2, 4, 1, 2, 2, 6, 2, 5, 1, 3, 3, 2, 1, 5, 2, 3, 3, 3, 1, 3, 3, 5, 2, 2, 1,
    5, 1, 3, 2, 4, 2, 3, 2, 3, 4, 3, 1, 7, 1, 2, 3, 4, 1, 4, 1, 5, 2, 2, 2, 4, 2, 2, 3, 5, 2,
    4, 1, 3, 2, 2, 2, 6, 2, 2, 2, 4, 2, 3, 1, 6, 4, 2, 1, 4, 1, 3, 3, 4, 1, 4, 2, 3, 2, 3, 1,
    6, 1, 3, 5, 3, 3, 3, 2, 4, 2, 4, 1, 5, 2, 2, 3, 8, 1, 3, 2, 4, 3, 2, 1, 5, 2, 3, 2, 3, 1,
    5, 1, 5, 3, 2, 3, 4, 1, 2, 3, 5, 1, 3, 1, 3, 3, 3, 2, 7, 2, 3, 2, 3, 1, 4, 2, 4, 4, 2, 2,
    5, 2, 2, 2, 5, 2, 4, 1, 4, 2, 3, 1, 5, 1, 2, 4, 3, 1, 3, 2, 7, 2, 3, 2, 6, 3, 2, 2, 4, 2,
    4, 1, 3, 3, 2, 2, 6, 1, 3, 2, 4, 2, 4, 3, 4, 3, 2, 1, 4, 1, 4, 4, 6, 1, 3, 2, 3, 3, 2, 1,
    6, 2, 2, 3, 4, 2, 3, 1, 5, 3, 3, 2, 4, 1, 3, 4, 4, 2, 5, 1, 4, 2, 2, 1, 8, 3, 2, 3, 3, 1,
    4, 2, 5, 2, 2, 2, 5, 1, 2, 3, 6, 1, 3, 2, 3, 5, 3, 2, 5, 1, 3, 2, 3, 2, 4, 2, 6, 2, 3, 1,
    5, 1, 2, 3, 4, 3, 3, 2, 3, 3, 3, 1, 7, 1, 3, 3, 3, 2, 3, 1, 5, 4, 3, 1, 4, 2, 2, 2, 7, 1,
    5, 2, 3, 2, 2, 3, 5, 1, 2, 4, 4, 1, 4, 1, 5, 3, 2, 1, 5, 2, 3, 2, 4, 2, 3, 3, 4, 3, 2, 1,
    7, 2, 2, 3, 4, 2, 6, 1, 4, 2, 4, 1, 4, 2, 3, 4, 5, 2, 3, 1, 5, 2, 2, 1, 6, 2, 3, 3, 3, 1,
    4, 2, 9, 4, 2, 2, 4, 2, 3, 2, 5, 1, 4, 1, 3, 4, 2, 2, 6, 2, 3, 3, 4, 2, 3, 2, 4, 2, 2, 3,
    6, 1, 2, 2, 6, 2, 4, 1, 3, 3, 4, 2, 5, 2, 2, 3, 3, 1, 4, 2, 6, 3, 2, 1, 4, 2, 2, 5, 4, 1,
    4, 1, 4, 2, 3, 3, 8, 1, 3, 2, 4, 2, 3, 2, 4, 4, 2, 1, 5, 2, 3, 2, 5, 1, 5, 3, 3, 2, 3, 1]

private theorem OMT_spec : ∀ i < 600, OMT.getD i 0 = om i := by decide +kernel

/-- Admissibility of the candidate `j`, with `s` its number of prime factors. -/
private def ok (l : List ℕ) (j s : ℕ) : Bool :=
  decide (0 < j ∧ (∀ x ∈ l.take s, 1 < Nat.gcd j x) ∧ j ∉ l)

private theorem ok_iff (l : List ℕ) (j : ℕ) (hj : j < 600) :
    ok l j (om j) = true ↔
      (0 < j ∧ j ∉ l ∧ ∀ x ∈ l.take j.primeFactorsList.length, 1 < Nat.gcd j x) := by
  unfold ok
  rw [decide_eq_true_eq, om_eq hj]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨h1, h2, h3⟩⟩

/-- No candidate among `j, j + 1, ..., j + c - 1` is admissible. The list holds `om j, ...`. -/
private def noOk (l : List ℕ) : List ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | [], _, _ + 1 => false
  | s :: tb, j, c + 1 => !(ok l j s) && noOk l tb (j + 1) c

private theorem noOk_sound (l : List ℕ) : ∀ (c : ℕ) (tb : List ℕ) (j : ℕ),
    noOk l tb j c = true → (∀ i, i < c → tb.getD i 0 = om (j + i)) →
    ∀ i, i < c → ok l (j + i) (om (j + i)) = false
  | 0, _, _, _, _ => fun i hi => absurd hi (Nat.not_lt_zero i)
  | c + 1, [], j, hn, _ => by
    have hn' : false = true := hn
    exact Bool.noConfusion hn'
  | c + 1, s :: tb, j, hn, ht => by
    have hn' : (!(ok l j s) && noOk l tb (j + 1) c) = true := hn
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hn'
    have hs : s = om j := by
      have h0 := ht 0 (Nat.succ_pos c)
      rw [List.getD_cons_zero, Nat.add_zero] at h0
      exact h0
    intro i hi
    cases i with
    | zero =>
      rw [Nat.add_zero, ← hs]
      exact hn'.1
    | succ i' =>
      have hrec := noOk_sound l c tb (j + 1) hn'.2 (fun i2 hi2 => by
        have h2 := ht (i2 + 1) (by omega)
        rw [List.getD_cons_succ] at h2
        rw [h2, show j + (i2 + 1) = j + 1 + i2 by omega]) i' (by omega)
      rw [show j + (i' + 1) = j + 1 + i' by omega]
      exact hrec

/-- `k` is admissible and no smaller candidate is admissible. -/
private def good (l : List ℕ) (k : ℕ) : Bool :=
  ok l k (om k) && noOk l OMT 0 k

private theorem next_eq {l : List ℕ} {k : ℕ} (hk : k < 600) (hg : good l k = true) :
    next l = k := by
  unfold good at hg
  rw [Bool.and_eq_true] at hg
  obtain ⟨h1, h2⟩ := hg
  have hmem := (ok_iff l k hk).1 h1
  have hmin := noOk_sound l k OMT 0 h2 (fun i hi => by
    rw [Nat.zero_add]
    exact OMT_spec i (by omega))
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨k, hmem⟩
    intro b hb
    by_contra hcon
    have hbk : b < k := not_le.1 hcon
    have h3 := hmin b hbk
    rw [Nat.zero_add] at h3
    have h4 := (ok_iff l b (by omega)).2 hb
    rw [h4] at h3
    exact Bool.noConfusion h3

/-- Replay of the greedy rule. `l` holds the terms so far (newest first). The second list
holds the claimed next terms. -/
private def chk : List ℕ → List ℕ → Bool
  | _, [] => true
  | l, k :: rest => decide (k < 600) && (good l k && chk (k :: l) rest)

private theorem run : ∀ (rest l : List ℕ) (n : ℕ), terms n = l → chk l rest = true →
    terms (n + rest.length) = rest.reverse ++ l
  | [], l, n, ht, _ => by
    simpa using ht
  | k :: rest, l, n, ht, hc => by
    have hc2 : (decide (k < 600) && (good l k && chk (k :: l) rest)) = true := hc
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc2
    obtain ⟨hk, hg, hc'⟩ := hc2
    have hnext : next l = k := next_eq hk hg
    have ht' : terms (n + 1) = k :: l := by
      have h0 : terms (n + 1) = next (terms n) :: terms n := rfl
      rw [h0, ht, hnext]
    have hrec := run rest (k :: l) (n + 1) ht' hc'
    rw [show n + (k :: rest).length = n + 1 + rest.length by
      rw [List.length_cons]; omega, hrec]
    simp

/-- The terms a(4), ..., a(212 + 3). -/
private def data : List ℕ :=
  [
    6, 3, 9, 12, 15, 5, 10, 20, 14, 7, 21, 28, 35, 30, 25, 40, 45, 50, 18, 22, 8, 16, 24, 26,
    13, 39, 52, 65, 78, 60, 33, 11, 44, 55, 66, 70, 34, 17, 51, 68, 85, 102, 90, 38, 19, 57,
    76, 95, 114, 110, 46, 23, 69, 92, 115, 138, 130, 58, 29, 87, 116, 145, 174, 150, 62, 31,
    93, 124, 155, 186, 170, 74, 37, 111, 148, 185, 222, 190, 75, 42, 36, 27, 48, 54, 63, 72,
    56, 82, 41, 123, 164, 205, 246, 210, 86, 43, 129, 172, 215, 258, 230, 94, 47, 141, 188,
    235, 282, 290, 100, 80, 84, 32, 64, 88, 96, 98, 104, 91, 112, 49, 77, 105, 119, 126, 133,
    140, 147, 154, 161, 168, 175, 182, 189, 195, 117, 99, 81, 108, 120, 106, 53, 159, 212, 265,
    318, 310, 118, 59, 177, 236, 295, 354, 330, 122, 61, 183, 244, 305, 366, 370, 134, 67, 201,
    268, 335, 402, 390, 142, 71, 213, 284, 355, 426, 410, 146, 73, 219, 292, 365, 438, 430,
    158, 79, 237, 316, 395, 474, 470, 165, 135, 125, 160, 180, 166, 83, 249, 332, 415, 498,
    510, 178, 89, 267, 356, 445, 534, 530, 194, 97, 291, 388, 485]

private theorem chk_data : chk [4, 2, 1] data = true := by decide +kernel

private theorem data_len : data.length = 212 := by decide +kernel

private theorem rev_terms : (terms 212).reverse = [1, 2, 4] ++ data := by
  have h := run data [4, 2, 1] 0 rfl chk_data
  rw [data_len, Nat.zero_add] at h
  rw [h]
  simp

/-- `wit[m]` is an index `n` with `a n = m`. -/
private def wit : List ℕ :=
  [
    0, 1, 2, 5, 3, 9, 4, 13, 24, 6, 10, 35, 7, 28, 12, 8, 25, 41, 22, 48, 11, 14, 23, 55, 26,
    18, 27, 85, 15, 62, 17, 69, 115, 34, 40, 16, 84, 76, 47, 29, 19, 92, 83, 99, 36, 20, 54,
    106, 86, 123, 21, 42, 30, 144, 87, 37, 90, 49, 61, 151, 33, 158, 68, 88, 116, 31, 38, 165,
    43, 56, 39, 172, 89, 179, 75, 82, 50, 124, 32, 186, 113, 140, 91, 198, 114, 44, 98, 63,
    117, 205, 46, 121, 57, 70, 105, 51, 118, 212, 119, 139, 112]

private theorem wit_ok : ∀ m < 101, 1 ≤ m → 1 ≤ wit.getD m 0 ∧ wit.getD m 0 ≤ 212 ∧
    ([1, 2, 4] ++ data).getD (wit.getD m 0 - 1) 0 = m := by decide +kernel

end OMA.P_oeis_a356851_R1_H1

open OMA.P_oeis_a356851_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a356851_R1.H1 := by
  intro m h1 h100
  obtain ⟨w1, w2, w3⟩ := wit_ok m (by omega) h1
  refine ⟨wit.getD m 0, ?_⟩
  rw [OMA.R_oeis_a356851_R1.a_eq w1 w2, rev_terms]
  exact w3
