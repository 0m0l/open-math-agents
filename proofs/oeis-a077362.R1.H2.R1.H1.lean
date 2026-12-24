import OMAReductions.R_oeis_a077362_R1_H2_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases

namespace A077362LeadingNine
open OMA.S_oeis_a077362


/- The modular-residue argument follows the checked Lucas helper from
   proofs/oeis-a113889.R1.H1.R1.H2.lean. -/
private def bitExponent (e : ℕ) (bit : Bool) : ℕ :=
  if bit then e + e + 1 else e + e

private def bitRemainder (a m r : ℕ) (bit : Bool) : ℕ :=
  if bit then ((r * r) % m * (a % m)) % m else (r * r) % m

private theorem checkedBit {a m e r : ℕ} (h : a ^ e % m = r) (bit : Bool) :
    a ^ bitExponent e bit % m = bitRemainder a m r bit := by
  have hdouble : a ^ (e + e) % m = (r * r) % m := by
    rw [pow_add, Nat.mul_mod (a ^ e) (a ^ e) m, h]
  cases bit
  · exact hdouble
  · change a ^ (e + e + 1) % m = ((r * r) % m * (a % m)) % m
    rw [pow_succ, Nat.mul_mod (a ^ (e + e)) a m, hdouble]

private def chunkExponent (e : ℕ) (bits : List Bool) : ℕ := bits.foldl bitExponent e

private def chunkRemainder (a m r : ℕ) (bits : List Bool) : ℕ :=
  bits.foldl (bitRemainder a m) r

private theorem checkedChunk {a m e r e' r' : ℕ} (bits : List Bool)
    (h : a ^ e % m = r) (he : chunkExponent e bits = e')
    (hr : chunkRemainder a m r bits = r') : a ^ e' % m = r' := by
  rw [← he, ← hr]
  clear he hr
  induction bits generalizing e r with
  | nil => exact h
  | cons bit rest ih => exact ih (checkedBit h bit)

private def powerBits (e : ℕ) : List Bool :=
  (Nat.digits 2 e).reverse.map (fun bit => bit != 0)

private theorem certifyPower (a e m r : ℕ)
    (he : chunkExponent 0 (powerBits e) = e)
    (hr : chunkRemainder a m (1 % m) (powerBits e) = r) : a ^ e % m = r :=
  checkedChunk (powerBits e) (by simp) he hr

private theorem remainderAtExponent (a m e e' r : ℕ) (he : e = e')
    (h : a ^ e' % m = r) : a ^ e % m = r := he.symm ▸ h

private theorem remainderNotOneAtExponent (a m e e' r : ℕ) (he : e = e')
    (h : a ^ e' % m = r) (hr : r ≠ 1) : a ^ e % m ≠ 1 :=
  fun ho => hr ((remainderAtExponent a m e e' r he h).symm.trans ho)

private theorem primeFromFactors (p a : ℕ) (factors : List (ℕ × ℕ))
    (hprod : (factors.map (fun qk => qk.1 ^ qk.2)).prod = p - 1)
    (hpow : a ^ (p - 1) % p = 1)
    (hall : ∀ qk ∈ factors, a ^ ((p - 1) / qk.1) % p ≠ 1)
    (hp : 1 < p) (hL : ∀ qk ∈ factors, qk.1.Prime) : p.Prime := by
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

private theorem prime_3 : Nat.Prime 3 := by decide +kernel

private theorem prime_7 : Nat.Prime 7 := by decide +kernel

private theorem prime_13 : Nat.Prime 13 := by decide +kernel

private theorem prime_19 : Nat.Prime 19 := by decide +kernel

private theorem prime_31 : Nat.Prime 31 := by decide +kernel

private theorem prime_37 : Nat.Prime 37 := by decide +kernel

private theorem prime_43 : Nat.Prime 43 := by decide +kernel

private theorem prime_67 : Nat.Prime 67 := by decide +kernel

private theorem prime_73 : Nat.Prime 73 := by decide +kernel

private theorem prime_79 : Nat.Prime 79 := by decide +kernel

private theorem prime_97 : Nat.Prime 97 := by decide +kernel

private theorem prime_2 : Nat.Prime 2 := by decide +kernel

private theorem prime_5 : Nat.Prime 5 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_151 : Nat.Prime 151 := by
  refine primeFromFactors 151 6 [(2, 1), (3, 1), (5, 2)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 151 (151 - 1) 150 1 (by decide +kernel)
      (certifyPower 6 150 151 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 151
        ((151 - 1) / ((2, 1) : ℕ × ℕ).1) 75 150 (by decide +kernel)
        (certifyPower 6 75 151 150 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 151
        ((151 - 1) / ((3, 1) : ℕ × ℕ).1) 50 32 (by decide +kernel)
        (certifyPower 6 50 151 32 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 151
        ((151 - 1) / ((5, 2) : ℕ × ℕ).1) 30 59 (by decide +kernel)
        (certifyPower 6 30 151 59 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_157 : Nat.Prime 157 := by
  refine primeFromFactors 157 5 [(2, 2), (3, 1), (13, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 157 (157 - 1) 156 1 (by decide +kernel)
      (certifyPower 5 156 157 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 157
        ((157 - 1) / ((2, 2) : ℕ × ℕ).1) 78 156 (by decide +kernel)
        (certifyPower 5 78 157 156 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 157
        ((157 - 1) / ((3, 1) : ℕ × ℕ).1) 52 12 (by decide +kernel)
        (certifyPower 5 52 157 12 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 157
        ((157 - 1) / ((13, 1) : ℕ × ℕ).1) 12 130 (by decide +kernel)
        (certifyPower 5 12 157 130 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_163 : Nat.Prime 163 := by
  refine primeFromFactors 163 2 [(2, 1), (3, 4)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 163 (163 - 1) 162 1 (by decide +kernel)
      (certifyPower 2 162 163 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 163
        ((163 - 1) / ((2, 1) : ℕ × ℕ).1) 81 162 (by decide +kernel)
        (certifyPower 2 81 163 162 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 163
        ((163 - 1) / ((3, 4) : ℕ × ℕ).1) 54 104 (by decide +kernel)
        (certifyPower 2 54 163 104 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_181 : Nat.Prime 181 := by
  refine primeFromFactors 181 2 [(2, 2), (3, 2), (5, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 181 (181 - 1) 180 1 (by decide +kernel)
      (certifyPower 2 180 181 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 181
        ((181 - 1) / ((2, 2) : ℕ × ℕ).1) 90 180 (by decide +kernel)
        (certifyPower 2 90 181 180 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 181
        ((181 - 1) / ((3, 2) : ℕ × ℕ).1) 60 48 (by decide +kernel)
        (certifyPower 2 60 181 48 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 181
        ((181 - 1) / ((5, 1) : ℕ × ℕ).1) 36 59 (by decide +kernel)
        (certifyPower 2 36 181 59 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5

private theorem prime_17 : Nat.Prime 17 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_103 : Nat.Prime 103 := by
  refine primeFromFactors 103 5 [(2, 1), (3, 1), (17, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 103 (103 - 1) 102 1 (by decide +kernel)
      (certifyPower 5 102 103 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 103
        ((103 - 1) / ((2, 1) : ℕ × ℕ).1) 51 102 (by decide +kernel)
        (certifyPower 5 51 103 102 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 103
        ((103 - 1) / ((3, 1) : ℕ × ℕ).1) 34 56 (by decide +kernel)
        (certifyPower 5 34 103 56 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 103
        ((103 - 1) / ((17, 1) : ℕ × ℕ).1) 6 72 (by decide +kernel)
        (certifyPower 5 6 103 72 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_619 : Nat.Prime 619 := by
  refine primeFromFactors 619 2 [(2, 1), (3, 1), (103, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 619 (619 - 1) 618 1 (by decide +kernel)
      (certifyPower 2 618 619 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 619
        ((619 - 1) / ((2, 1) : ℕ × ℕ).1) 309 618 (by decide +kernel)
        (certifyPower 2 309 619 618 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 619
        ((619 - 1) / ((3, 1) : ℕ × ℕ).1) 206 366 (by decide +kernel)
        (certifyPower 2 206 619 366 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 619
        ((619 - 1) / ((103, 1) : ℕ × ℕ).1) 6 64 (by decide +kernel)
        (certifyPower 2 6 619 64 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_103

set_option maxRecDepth 10000 in
private theorem prime_937 : Nat.Prime 937 := by
  refine primeFromFactors 937 5 [(2, 3), (3, 2), (13, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 937 (937 - 1) 936 1 (by decide +kernel)
      (certifyPower 5 936 937 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 937
        ((937 - 1) / ((2, 3) : ℕ × ℕ).1) 468 936 (by decide +kernel)
        (certifyPower 5 468 937 936 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 937
        ((937 - 1) / ((3, 2) : ℕ × ℕ).1) 312 614 (by decide +kernel)
        (certifyPower 5 312 937 614 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 937
        ((937 - 1) / ((13, 1) : ℕ × ℕ).1) 72 911 (by decide +kernel)
        (certifyPower 5 72 937 911 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_571 : Nat.Prime 571 := by
  refine primeFromFactors 571 3 [(2, 1), (3, 1), (5, 1), (19, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 571 (571 - 1) 570 1 (by decide +kernel)
      (certifyPower 3 570 571 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 571
        ((571 - 1) / ((2, 1) : ℕ × ℕ).1) 285 570 (by decide +kernel)
        (certifyPower 3 285 571 570 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 571
        ((571 - 1) / ((3, 1) : ℕ × ℕ).1) 190 109 (by decide +kernel)
        (certifyPower 3 190 571 109 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 571
        ((571 - 1) / ((5, 1) : ℕ × ℕ).1) 114 481 (by decide +kernel)
        (certifyPower 3 114 571 481 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 571
        ((571 - 1) / ((19, 1) : ℕ × ℕ).1) 30 407 (by decide +kernel)
        (certifyPower 3 30 571 407 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_9137 : Nat.Prime 9137 := by
  refine primeFromFactors 9137 3 [(2, 4), (571, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 9137 (9137 - 1) 9136 1 (by decide +kernel)
      (certifyPower 3 9136 9137 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 9137
        ((9137 - 1) / ((2, 4) : ℕ × ℕ).1) 4568 9136 (by decide +kernel)
        (certifyPower 3 4568 9137 9136 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 9137
        ((9137 - 1) / ((571, 1) : ℕ × ℕ).1) 16 2314 (by decide +kernel)
        (certifyPower 3 16 9137 2314 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_571

set_option maxRecDepth 10000 in
private theorem prime_313 : Nat.Prime 313 := by
  refine primeFromFactors 313 10 [(2, 3), (3, 1), (13, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 10 313 (313 - 1) 312 1 (by decide +kernel)
      (certifyPower 10 312 313 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 10 313
        ((313 - 1) / ((2, 3) : ℕ × ℕ).1) 156 312 (by decide +kernel)
        (certifyPower 10 156 313 312 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 313
        ((313 - 1) / ((3, 1) : ℕ × ℕ).1) 104 214 (by decide +kernel)
        (certifyPower 10 104 313 214 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 313
        ((313 - 1) / ((13, 1) : ℕ × ℕ).1) 24 103 (by decide +kernel)
        (certifyPower 10 24 313 103 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_1879 : Nat.Prime 1879 := by
  refine primeFromFactors 1879 6 [(2, 1), (3, 1), (313, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 1879 (1879 - 1) 1878 1 (by decide +kernel)
      (certifyPower 6 1878 1879 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 1879
        ((1879 - 1) / ((2, 1) : ℕ × ℕ).1) 939 1878 (by decide +kernel)
        (certifyPower 6 939 1879 1878 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 1879
        ((1879 - 1) / ((3, 1) : ℕ × ℕ).1) 626 1390 (by decide +kernel)
        (certifyPower 6 626 1879 1390 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 1879
        ((1879 - 1) / ((313, 1) : ℕ × ℕ).1) 6 1560 (by decide +kernel)
        (certifyPower 6 6 1879 1560 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_313

set_option maxRecDepth 10000 in
private theorem prime_22549 : Nat.Prime 22549 := by
  refine primeFromFactors 22549 2 [(2, 2), (3, 1), (1879, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 22549 (22549 - 1) 22548 1 (by decide +kernel)
      (certifyPower 2 22548 22549 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 22549
        ((22549 - 1) / ((2, 2) : ℕ × ℕ).1) 11274 22548 (by decide +kernel)
        (certifyPower 2 11274 22549 22548 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 22549
        ((22549 - 1) / ((3, 1) : ℕ × ℕ).1) 7516 12454 (by decide +kernel)
        (certifyPower 2 7516 22549 12454 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 22549
        ((22549 - 1) / ((1879, 1) : ℕ × ℕ).1) 12 4096 (by decide +kernel)
        (certifyPower 2 12 22549 4096 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1879

set_option maxRecDepth 10000 in
private theorem prime_90197 : Nat.Prime 90197 := by
  refine primeFromFactors 90197 2 [(2, 2), (22549, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 90197 (90197 - 1) 90196 1 (by decide +kernel)
      (certifyPower 2 90196 90197 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 90197
        ((90197 - 1) / ((2, 2) : ℕ × ℕ).1) 45098 90196 (by decide +kernel)
        (certifyPower 2 45098 90197 90196 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 90197
        ((90197 - 1) / ((22549, 1) : ℕ × ℕ).1) 4 16 (by decide +kernel)
        (certifyPower 2 4 90197 16 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_22549

private theorem prime_23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_1087 : Nat.Prime 1087 := by
  refine primeFromFactors 1087 3 [(2, 1), (3, 1), (181, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 1087 (1087 - 1) 1086 1 (by decide +kernel)
      (certifyPower 3 1086 1087 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 1087
        ((1087 - 1) / ((2, 1) : ℕ × ℕ).1) 543 1086 (by decide +kernel)
        (certifyPower 3 543 1087 1086 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1087
        ((1087 - 1) / ((3, 1) : ℕ × ℕ).1) 362 829 (by decide +kernel)
        (certifyPower 3 362 1087 829 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1087
        ((1087 - 1) / ((181, 1) : ℕ × ℕ).1) 6 729 (by decide +kernel)
        (certifyPower 3 6 1087 729 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_181

set_option maxRecDepth 10000 in
private theorem prime_900037 : Nat.Prime 900037 := by
  refine primeFromFactors 900037 6 [(2, 2), (3, 2), (23, 1), (1087, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 900037 (900037 - 1) 900036 1 (by decide +kernel)
      (certifyPower 6 900036 900037 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 900037
        ((900037 - 1) / ((2, 2) : ℕ × ℕ).1) 450018 900036 (by decide +kernel)
        (certifyPower 6 450018 900037 900036 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 900037
        ((900037 - 1) / ((3, 2) : ℕ × ℕ).1) 300012 26205 (by decide +kernel)
        (certifyPower 6 300012 900037 26205 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 900037
        ((900037 - 1) / ((23, 1) : ℕ × ℕ).1) 39132 132519 (by decide +kernel)
        (certifyPower 6 39132 900037 132519 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 900037
        ((900037 - 1) / ((1087, 1) : ℕ × ℕ).1) 828 431133 (by decide +kernel)
        (certifyPower 6 828 900037 431133 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_1087

set_option maxRecDepth 10000 in
private theorem prime_2371 : Nat.Prime 2371 := by
  refine primeFromFactors 2371 2 [(2, 1), (3, 1), (5, 1), (79, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 2371 (2371 - 1) 2370 1 (by decide +kernel)
      (certifyPower 2 2370 2371 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 2371
        ((2371 - 1) / ((2, 1) : ℕ × ℕ).1) 1185 2370 (by decide +kernel)
        (certifyPower 2 1185 2371 2370 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2371
        ((2371 - 1) / ((3, 1) : ℕ × ℕ).1) 790 464 (by decide +kernel)
        (certifyPower 2 790 2371 464 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2371
        ((2371 - 1) / ((5, 1) : ℕ × ℕ).1) 474 1554 (by decide +kernel)
        (certifyPower 2 474 2371 1554 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2371
        ((2371 - 1) / ((79, 1) : ℕ × ℕ).1) 30 1280 (by decide +kernel)
        (certifyPower 2 30 2371 1280 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_79

set_option maxRecDepth 10000 in
private theorem prime_9000317 : Nat.Prime 9000317 := by
  refine primeFromFactors 9000317 2 [(2, 2), (13, 1), (73, 1), (2371, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 9000317 (9000317 - 1) 9000316 1 (by decide +kernel)
      (certifyPower 2 9000316 9000317 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 9000317
        ((9000317 - 1) / ((2, 2) : ℕ × ℕ).1) 4500158 9000316 (by decide +kernel)
        (certifyPower 2 4500158 9000317 9000316 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000317
        ((9000317 - 1) / ((13, 1) : ℕ × ℕ).1) 692332 3807348 (by decide +kernel)
        (certifyPower 2 692332 9000317 3807348 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000317
        ((9000317 - 1) / ((73, 1) : ℕ × ℕ).1) 123292 1279097 (by decide +kernel)
        (certifyPower 2 123292 9000317 1279097 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000317
        ((9000317 - 1) / ((2371, 1) : ℕ × ℕ).1) 3796 6949006 (by decide +kernel)
        (certifyPower 2 3796 9000317 6949006 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_73
    · exact prime_2371

private theorem prime_61 : Nat.Prime 61 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_4289 : Nat.Prime 4289 := by
  refine primeFromFactors 4289 3 [(2, 6), (67, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 4289 (4289 - 1) 4288 1 (by decide +kernel)
      (certifyPower 3 4288 4289 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 4289
        ((4289 - 1) / ((2, 6) : ℕ × ℕ).1) 2144 4288 (by decide +kernel)
        (certifyPower 3 2144 4289 4288 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 4289
        ((4289 - 1) / ((67, 1) : ℕ × ℕ).1) 64 119 (by decide +kernel)
        (certifyPower 3 64 4289 119 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_67

set_option maxRecDepth 10000 in
private theorem prime_90000377 : Nat.Prime 90000377 := by
  refine primeFromFactors 90000377 3 [(2, 3), (43, 1), (61, 1), (4289, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 90000377 (90000377 - 1) 90000376 1 (by decide +kernel)
      (certifyPower 3 90000376 90000377 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 90000377
        ((90000377 - 1) / ((2, 3) : ℕ × ℕ).1) 45000188 90000376 (by decide +kernel)
        (certifyPower 3 45000188 90000377 90000376 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 90000377
        ((90000377 - 1) / ((43, 1) : ℕ × ℕ).1) 2093032 53167800 (by decide +kernel)
        (certifyPower 3 2093032 90000377 53167800 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 90000377
        ((90000377 - 1) / ((61, 1) : ℕ × ℕ).1) 1475416 33104609 (by decide +kernel)
        (certifyPower 3 1475416 90000377 33104609 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 90000377
        ((90000377 - 1) / ((4289, 1) : ℕ × ℕ).1) 20984 81370318 (by decide +kernel)
        (certifyPower 3 20984 90000377 81370318 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_61
    · exact prime_4289

set_option maxRecDepth 10000 in
private theorem prime_137 : Nat.Prime 137 := by
  refine primeFromFactors 137 3 [(2, 3), (17, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 137 (137 - 1) 136 1 (by decide +kernel)
      (certifyPower 3 136 137 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 137
        ((137 - 1) / ((2, 3) : ℕ × ℕ).1) 68 136 (by decide +kernel)
        (certifyPower 3 68 137 136 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 137
        ((137 - 1) / ((17, 1) : ℕ × ℕ).1) 8 122 (by decide +kernel)
        (certifyPower 3 8 137 122 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_251 : Nat.Prime 251 := by
  refine primeFromFactors 251 6 [(2, 1), (5, 3)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 251 (251 - 1) 250 1 (by decide +kernel)
      (certifyPower 6 250 251 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 6 251
        ((251 - 1) / ((2, 1) : ℕ × ℕ).1) 125 250 (by decide +kernel)
        (certifyPower 6 125 251 250 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 251
        ((251 - 1) / ((5, 3) : ℕ × ℕ).1) 50 219 (by decide +kernel)
        (certifyPower 6 50 251 219 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_503 : Nat.Prime 503 := by
  refine primeFromFactors 503 5 [(2, 1), (251, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 503 (503 - 1) 502 1 (by decide +kernel)
      (certifyPower 5 502 503 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 5 503
        ((503 - 1) / ((2, 1) : ℕ × ℕ).1) 251 502 (by decide +kernel)
        (certifyPower 5 251 503 502 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 503
        ((503 - 1) / ((251, 1) : ℕ × ℕ).1) 2 25 (by decide +kernel)
        (certifyPower 5 2 503 25 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_251

set_option maxRecDepth 10000 in
private theorem prime_3019 : Nat.Prime 3019 := by
  refine primeFromFactors 3019 2 [(2, 1), (3, 1), (503, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 3019 (3019 - 1) 3018 1 (by decide +kernel)
      (certifyPower 2 3018 3019 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 3019
        ((3019 - 1) / ((2, 1) : ℕ × ℕ).1) 1509 3018 (by decide +kernel)
        (certifyPower 2 1509 3019 3018 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3019
        ((3019 - 1) / ((3, 1) : ℕ × ℕ).1) 1006 239 (by decide +kernel)
        (certifyPower 2 1006 3019 239 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3019
        ((3019 - 1) / ((503, 1) : ℕ × ℕ).1) 6 64 (by decide +kernel)
        (certifyPower 2 6 3019 64 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_503

set_option maxRecDepth 10000 in
private theorem prime_13235297 : Nat.Prime 13235297 := by
  refine primeFromFactors 13235297 3 [(2, 5), (137, 1), (3019, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 13235297 (13235297 - 1) 13235296 1 (by decide +kernel)
      (certifyPower 3 13235296 13235297 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 13235297
        ((13235297 - 1) / ((2, 5) : ℕ × ℕ).1) 6617648 13235296 (by decide +kernel)
        (certifyPower 3 6617648 13235297 13235296 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 13235297
        ((13235297 - 1) / ((137, 1) : ℕ × ℕ).1) 96608 11725840 (by decide +kernel)
        (certifyPower 3 96608 13235297 11725840 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 13235297
        ((13235297 - 1) / ((3019, 1) : ℕ × ℕ).1) 4384 1825300 (by decide +kernel)
        (certifyPower 3 4384 13235297 1825300 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_137
    · exact prime_3019

set_option maxRecDepth 10000 in
private theorem prime_900000197 : Nat.Prime 900000197 := by
  refine primeFromFactors 900000197 2 [(2, 2), (17, 1), (13235297, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 900000197 (900000197 - 1) 900000196 1 (by decide +kernel)
      (certifyPower 2 900000196 900000197 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 900000197
        ((900000197 - 1) / ((2, 2) : ℕ × ℕ).1) 450000098 900000196 (by decide +kernel)
        (certifyPower 2 450000098 900000197 900000196 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 900000197
        ((900000197 - 1) / ((17, 1) : ℕ × ℕ).1) 52941188 879273553 (by decide +kernel)
        (certifyPower 2 52941188 900000197 879273553 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 900000197
        ((900000197 - 1) / ((13235297, 1) : ℕ × ℕ).1) 68 69944505 (by decide +kernel)
        (certifyPower 2 68 900000197 69944505 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_13235297

private theorem prime_11 : Nat.Prime 11 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_991 : Nat.Prime 991 := by
  refine primeFromFactors 991 6 [(2, 1), (3, 2), (5, 1), (11, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 991 (991 - 1) 990 1 (by decide +kernel)
      (certifyPower 6 990 991 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 991
        ((991 - 1) / ((2, 1) : ℕ × ℕ).1) 495 990 (by decide +kernel)
        (certifyPower 6 495 991 990 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 991
        ((991 - 1) / ((3, 2) : ℕ × ℕ).1) 330 113 (by decide +kernel)
        (certifyPower 6 330 991 113 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 991
        ((991 - 1) / ((5, 1) : ℕ × ℕ).1) 198 825 (by decide +kernel)
        (certifyPower 6 198 991 825 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 991
        ((991 - 1) / ((11, 1) : ℕ × ℕ).1) 90 118 (by decide +kernel)
        (certifyPower 6 90 991 118 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_70951 : Nat.Prime 70951 := by
  refine primeFromFactors 70951 6 [(2, 1), (3, 1), (5, 2), (11, 1), (43, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 70951 (70951 - 1) 70950 1 (by decide +kernel)
      (certifyPower 6 70950 70951 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 70951
        ((70951 - 1) / ((2, 1) : ℕ × ℕ).1) 35475 70950 (by decide +kernel)
        (certifyPower 6 35475 70951 70950 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 70951
        ((70951 - 1) / ((3, 1) : ℕ × ℕ).1) 23650 48871 (by decide +kernel)
        (certifyPower 6 23650 70951 48871 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 70951
        ((70951 - 1) / ((5, 2) : ℕ × ℕ).1) 14190 15350 (by decide +kernel)
        (certifyPower 6 14190 70951 15350 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 70951
        ((70951 - 1) / ((11, 1) : ℕ × ℕ).1) 6450 27169 (by decide +kernel)
        (certifyPower 6 6450 70951 27169 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 70951
        ((70951 - 1) / ((43, 1) : ℕ × ℕ).1) 1650 44763 (by decide +kernel)
        (certifyPower 6 1650 70951 44763 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_1135217 : Nat.Prime 1135217 := by
  refine primeFromFactors 1135217 3 [(2, 4), (70951, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 1135217 (1135217 - 1) 1135216 1 (by decide +kernel)
      (certifyPower 3 1135216 1135217 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 1135217
        ((1135217 - 1) / ((2, 4) : ℕ × ℕ).1) 567608 1135216 (by decide +kernel)
        (certifyPower 3 567608 1135217 1135216 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1135217
        ((1135217 - 1) / ((70951, 1) : ℕ × ℕ).1) 16 1043692 (by decide +kernel)
        (certifyPower 3 16 1135217 1043692 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_70951

set_option maxRecDepth 10000 in
private theorem prime_9000000377 : Nat.Prime 9000000377 := by
  refine primeFromFactors 9000000377 3 [(2, 3), (991, 1), (1135217, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 9000000377 (9000000377 - 1) 9000000376 1 (by decide +kernel)
      (certifyPower 3 9000000376 9000000377 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 9000000377
        ((9000000377 - 1) / ((2, 3) : ℕ × ℕ).1) 4500000188 9000000376 (by decide +kernel)
        (certifyPower 3 4500000188 9000000377 9000000376 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 9000000377
        ((9000000377 - 1) / ((991, 1) : ℕ × ℕ).1) 9081736 1666211841 (by decide +kernel)
        (certifyPower 3 9081736 9000000377 1666211841 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 9000000377
        ((9000000377 - 1) / ((1135217, 1) : ℕ × ℕ).1) 7928 6084443438 (by decide +kernel)
        (certifyPower 3 7928 9000000377 6084443438 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_991
    · exact prime_1135217

private theorem prime_41 : Nat.Prime 41 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_277 : Nat.Prime 277 := by
  refine primeFromFactors 277 5 [(2, 2), (3, 1), (23, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 277 (277 - 1) 276 1 (by decide +kernel)
      (certifyPower 5 276 277 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 277
        ((277 - 1) / ((2, 2) : ℕ × ℕ).1) 138 276 (by decide +kernel)
        (certifyPower 5 138 277 276 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 277
        ((277 - 1) / ((3, 1) : ℕ × ℕ).1) 92 116 (by decide +kernel)
        (certifyPower 5 92 277 116 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 277
        ((277 - 1) / ((23, 1) : ℕ × ℕ).1) 12 27 (by decide +kernel)
        (certifyPower 5 12 277 27 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_241 : Nat.Prime 241 := by
  refine primeFromFactors 241 7 [(2, 4), (3, 1), (5, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 241 (241 - 1) 240 1 (by decide +kernel)
      (certifyPower 7 240 241 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 241
        ((241 - 1) / ((2, 4) : ℕ × ℕ).1) 120 240 (by decide +kernel)
        (certifyPower 7 120 241 240 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 241
        ((241 - 1) / ((3, 1) : ℕ × ℕ).1) 80 15 (by decide +kernel)
        (certifyPower 7 80 241 15 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 241
        ((241 - 1) / ((5, 1) : ℕ × ℕ).1) 48 91 (by decide +kernel)
        (certifyPower 7 48 241 91 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_14461 : Nat.Prime 14461 := by
  refine primeFromFactors 14461 2 [(2, 2), (3, 1), (5, 1), (241, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 14461 (14461 - 1) 14460 1 (by decide +kernel)
      (certifyPower 2 14460 14461 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 14461
        ((14461 - 1) / ((2, 2) : ℕ × ℕ).1) 7230 14460 (by decide +kernel)
        (certifyPower 2 7230 14461 14460 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 14461
        ((14461 - 1) / ((3, 1) : ℕ × ℕ).1) 4820 7959 (by decide +kernel)
        (certifyPower 2 4820 14461 7959 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 14461
        ((14461 - 1) / ((5, 1) : ℕ × ℕ).1) 2892 9283 (by decide +kernel)
        (certifyPower 2 2892 14461 9283 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 14461
        ((14461 - 1) / ((241, 1) : ℕ × ℕ).1) 60 3363 (by decide +kernel)
        (certifyPower 2 60 14461 3363 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_241

set_option maxRecDepth 10000 in
private theorem prime_90000000197 : Nat.Prime 90000000197 := by
  refine primeFromFactors 90000000197 2 [(2, 2), (41, 1), (137, 1), (277, 1), (14461, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 90000000197 (90000000197 - 1) 90000000196 1 (by decide +kernel)
      (certifyPower 2 90000000196 90000000197 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 90000000197
        ((90000000197 - 1) / ((2, 2) : ℕ × ℕ).1) 45000000098 90000000196 (by decide +kernel)
        (certifyPower 2 45000000098 90000000197 90000000196 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 90000000197
        ((90000000197 - 1) / ((41, 1) : ℕ × ℕ).1) 2195121956 84272260700 (by decide +kernel)
        (certifyPower 2 2195121956 90000000197 84272260700 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 90000000197
        ((90000000197 - 1) / ((137, 1) : ℕ × ℕ).1) 656934308 26823643108 (by decide +kernel)
        (certifyPower 2 656934308 90000000197 26823643108 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 90000000197
        ((90000000197 - 1) / ((277, 1) : ℕ × ℕ).1) 324909748 5791138448 (by decide +kernel)
        (certifyPower 2 324909748 90000000197 5791138448 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 90000000197
        ((90000000197 - 1) / ((14461, 1) : ℕ × ℕ).1) 6223636 64590456541 (by decide +kernel)
        (certifyPower 2 6223636 90000000197 64590456541 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_137
    · exact prime_277
    · exact prime_14461

private theorem prime_29 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_2467 : Nat.Prime 2467 := by
  refine primeFromFactors 2467 2 [(2, 1), (3, 2), (137, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 2467 (2467 - 1) 2466 1 (by decide +kernel)
      (certifyPower 2 2466 2467 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 2467
        ((2467 - 1) / ((2, 1) : ℕ × ℕ).1) 1233 2466 (by decide +kernel)
        (certifyPower 2 1233 2467 2466 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2467
        ((2467 - 1) / ((3, 2) : ℕ × ℕ).1) 822 2250 (by decide +kernel)
        (certifyPower 2 822 2467 2250 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2467
        ((2467 - 1) / ((137, 1) : ℕ × ℕ).1) 18 642 (by decide +kernel)
        (certifyPower 2 18 2467 642 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_137

set_option maxRecDepth 10000 in
private theorem prime_1776241 : Nat.Prime 1776241 := by
  refine primeFromFactors 1776241 7 [(2, 4), (3, 2), (5, 1), (2467, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 1776241 (1776241 - 1) 1776240 1 (by decide +kernel)
      (certifyPower 7 1776240 1776241 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 1776241
        ((1776241 - 1) / ((2, 4) : ℕ × ℕ).1) 888120 1776240 (by decide +kernel)
        (certifyPower 7 888120 1776241 1776240 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1776241
        ((1776241 - 1) / ((3, 2) : ℕ × ℕ).1) 592080 1648400 (by decide +kernel)
        (certifyPower 7 592080 1776241 1648400 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1776241
        ((1776241 - 1) / ((5, 1) : ℕ × ℕ).1) 355248 827208 (by decide +kernel)
        (certifyPower 7 355248 1776241 827208 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1776241
        ((1776241 - 1) / ((2467, 1) : ℕ × ℕ).1) 720 840505 (by decide +kernel)
        (certifyPower 7 720 1776241 840505 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_2467

set_option maxRecDepth 10000 in
private theorem prime_969827587 : Nat.Prime 969827587 := by
  refine primeFromFactors 969827587 2 [(2, 1), (3, 1), (7, 1), (13, 1), (1776241, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 969827587 (969827587 - 1) 969827586 1 (by decide +kernel)
      (certifyPower 2 969827586 969827587 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 969827587
        ((969827587 - 1) / ((2, 1) : ℕ × ℕ).1) 484913793 969827586 (by decide +kernel)
        (certifyPower 2 484913793 969827587 969827586 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 969827587
        ((969827587 - 1) / ((3, 1) : ℕ × ℕ).1) 323275862 548033286 (by decide +kernel)
        (certifyPower 2 323275862 969827587 548033286 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 969827587
        ((969827587 - 1) / ((7, 1) : ℕ × ℕ).1) 138546798 68260135 (by decide +kernel)
        (certifyPower 2 138546798 969827587 68260135 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 969827587
        ((969827587 - 1) / ((13, 1) : ℕ × ℕ).1) 74602122 497186442 (by decide +kernel)
        (certifyPower 2 74602122 969827587 497186442 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 969827587
        ((969827587 - 1) / ((1776241, 1) : ℕ × ℕ).1) 546 307336461 (by decide +kernel)
        (certifyPower 2 546 969827587 307336461 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_1776241

set_option maxRecDepth 10000 in
private theorem prime_900000000737 : Nat.Prime 900000000737 := by
  refine primeFromFactors 900000000737 3 [(2, 5), (29, 1), (969827587, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 900000000737 (900000000737 - 1) 900000000736 1 (by decide +kernel)
      (certifyPower 3 900000000736 900000000737 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 900000000737
        ((900000000737 - 1) / ((2, 5) : ℕ × ℕ).1) 450000000368 900000000736 (by decide +kernel)
        (certifyPower 3 450000000368 900000000737 900000000736 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 900000000737
        ((900000000737 - 1) / ((29, 1) : ℕ × ℕ).1) 31034482784 52964820600 (by decide +kernel)
        (certifyPower 3 31034482784 900000000737 52964820600 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 900000000737
        ((900000000737 - 1) / ((969827587, 1) : ℕ × ℕ).1) 928 537212276560 (by decide +kernel)
        (certifyPower 3 928 900000000737 537212276560 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_969827587

set_option maxRecDepth 10000 in
private theorem prime_59341 : Nat.Prime 59341 := by
  refine primeFromFactors 59341 14 [(2, 2), (3, 1), (5, 1), (23, 1), (43, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 14 59341 (59341 - 1) 59340 1 (by decide +kernel)
      (certifyPower 14 59340 59341 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 14 59341
        ((59341 - 1) / ((2, 2) : ℕ × ℕ).1) 29670 59340 (by decide +kernel)
        (certifyPower 14 29670 59341 59340 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 14 59341
        ((59341 - 1) / ((3, 1) : ℕ × ℕ).1) 19780 19565 (by decide +kernel)
        (certifyPower 14 19780 59341 19565 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 14 59341
        ((59341 - 1) / ((5, 1) : ℕ × ℕ).1) 11868 28575 (by decide +kernel)
        (certifyPower 14 11868 59341 28575 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 14 59341
        ((59341 - 1) / ((23, 1) : ℕ × ℕ).1) 2580 1052 (by decide +kernel)
        (certifyPower 14 2580 59341 1052 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 14 59341
        ((59341 - 1) / ((43, 1) : ℕ × ℕ).1) 1380 12779 (by decide +kernel)
        (certifyPower 14 1380 59341 12779 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23
    · exact prime_43

private theorem prime_53 : Nat.Prime 53 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_65827 : Nat.Prime 65827 := by
  refine primeFromFactors 65827 2 [(2, 1), (3, 3), (23, 1), (53, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 65827 (65827 - 1) 65826 1 (by decide +kernel)
      (certifyPower 2 65826 65827 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 65827
        ((65827 - 1) / ((2, 1) : ℕ × ℕ).1) 32913 65826 (by decide +kernel)
        (certifyPower 2 32913 65827 65826 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 65827
        ((65827 - 1) / ((3, 3) : ℕ × ℕ).1) 21942 2447 (by decide +kernel)
        (certifyPower 2 21942 65827 2447 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 65827
        ((65827 - 1) / ((23, 1) : ℕ × ℕ).1) 2862 7070 (by decide +kernel)
        (certifyPower 2 2862 65827 7070 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 65827
        ((65827 - 1) / ((53, 1) : ℕ × ℕ).1) 1242 37579 (by decide +kernel)
        (certifyPower 2 1242 65827 37579 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_53

set_option maxRecDepth 10000 in
private theorem prime_394963 : Nat.Prime 394963 := by
  refine primeFromFactors 394963 2 [(2, 1), (3, 1), (65827, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 394963 (394963 - 1) 394962 1 (by decide +kernel)
      (certifyPower 2 394962 394963 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 394963
        ((394963 - 1) / ((2, 1) : ℕ × ℕ).1) 197481 394962 (by decide +kernel)
        (certifyPower 2 197481 394963 394962 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 394963
        ((394963 - 1) / ((3, 1) : ℕ × ℕ).1) 131654 160582 (by decide +kernel)
        (certifyPower 2 131654 394963 160582 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 394963
        ((394963 - 1) / ((65827, 1) : ℕ × ℕ).1) 6 64 (by decide +kernel)
        (certifyPower 2 6 394963 64 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_65827

set_option maxRecDepth 10000 in
private theorem prime_37916449 : Nat.Prime 37916449 := by
  refine primeFromFactors 37916449 11 [(2, 5), (3, 1), (394963, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 11 37916449 (37916449 - 1) 37916448 1 (by decide +kernel)
      (certifyPower 11 37916448 37916449 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 11 37916449
        ((37916449 - 1) / ((2, 5) : ℕ × ℕ).1) 18958224 37916448 (by decide +kernel)
        (certifyPower 11 18958224 37916449 37916448 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 37916449
        ((37916449 - 1) / ((3, 1) : ℕ × ℕ).1) 12638816 17232309 (by decide +kernel)
        (certifyPower 11 12638816 37916449 17232309 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 37916449
        ((37916449 - 1) / ((394963, 1) : ℕ × ℕ).1) 96 33179218 (by decide +kernel)
        (certifyPower 11 96 37916449 33179218 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_394963

set_option maxRecDepth 10000 in
private theorem prime_9000000000437 : Nat.Prime 9000000000437 := by
  refine primeFromFactors 9000000000437 2 [(2, 2), (59341, 1), (37916449, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 9000000000437 (9000000000437 - 1) 9000000000436 1 (by decide +kernel)
      (certifyPower 2 9000000000436 9000000000437 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 9000000000437
        ((9000000000437 - 1) / ((2, 2) : ℕ × ℕ).1) 4500000000218 9000000000436 (by decide +kernel)
        (certifyPower 2 4500000000218 9000000000437 9000000000436 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000000000437
        ((9000000000437 - 1) / ((59341, 1) : ℕ × ℕ).1) 151665796 6816589277761 (by decide +kernel)
        (certifyPower 2 151665796 9000000000437 6816589277761 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000000000437
        ((9000000000437 - 1) / ((37916449, 1) : ℕ × ℕ).1) 237364 375410837681 (by decide +kernel)
        (certifyPower 2 237364 9000000000437 375410837681 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_59341
    · exact prime_37916449

set_option maxRecDepth 10000 in
private theorem prime_219731 : Nat.Prime 219731 := by
  refine primeFromFactors 219731 2 [(2, 1), (5, 1), (7, 1), (43, 1), (73, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 219731 (219731 - 1) 219730 1 (by decide +kernel)
      (certifyPower 2 219730 219731 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 219731
        ((219731 - 1) / ((2, 1) : ℕ × ℕ).1) 109865 219730 (by decide +kernel)
        (certifyPower 2 109865 219731 219730 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 219731
        ((219731 - 1) / ((5, 1) : ℕ × ℕ).1) 43946 109753 (by decide +kernel)
        (certifyPower 2 43946 219731 109753 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 219731
        ((219731 - 1) / ((7, 1) : ℕ × ℕ).1) 31390 140093 (by decide +kernel)
        (certifyPower 2 31390 219731 140093 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 219731
        ((219731 - 1) / ((43, 1) : ℕ × ℕ).1) 5110 77699 (by decide +kernel)
        (certifyPower 2 5110 219731 77699 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 219731
        ((219731 - 1) / ((73, 1) : ℕ × ℕ).1) 3010 41335 (by decide +kernel)
        (certifyPower 2 3010 219731 41335 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_43
    · exact prime_73

set_option maxRecDepth 10000 in
private theorem prime_6038647343 : Nat.Prime 6038647343 := by
  refine primeFromFactors 6038647343 5 [(2, 1), (7, 1), (13, 1), (151, 1), (219731, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 6038647343 (6038647343 - 1) 6038647342 1 (by decide +kernel)
      (certifyPower 5 6038647342 6038647343 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 6038647343
        ((6038647343 - 1) / ((2, 1) : ℕ × ℕ).1) 3019323671 6038647342 (by decide +kernel)
        (certifyPower 5 3019323671 6038647343 6038647342 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 6038647343
        ((6038647343 - 1) / ((7, 1) : ℕ × ℕ).1) 862663906 2494555213 (by decide +kernel)
        (certifyPower 5 862663906 6038647343 2494555213 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 6038647343
        ((6038647343 - 1) / ((13, 1) : ℕ × ℕ).1) 464511334 4399445962 (by decide +kernel)
        (certifyPower 5 464511334 6038647343 4399445962 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 6038647343
        ((6038647343 - 1) / ((151, 1) : ℕ × ℕ).1) 39991042 4917277603 (by decide +kernel)
        (certifyPower 5 39991042 6038647343 4917277603 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 6038647343
        ((6038647343 - 1) / ((219731, 1) : ℕ × ℕ).1) 27482 3475434773 (by decide +kernel)
        (certifyPower 5 27482 6038647343 3475434773 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_151
    · exact prime_219731

set_option maxRecDepth 10000 in
private theorem prime_22500000000019 : Nat.Prime 22500000000019 := by
  refine primeFromFactors 22500000000019 2 [(2, 1), (3, 4), (23, 1), (6038647343, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 22500000000019 (22500000000019 - 1) 22500000000018 1 (by decide +kernel)
      (certifyPower 2 22500000000018 22500000000019 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 22500000000019
        ((22500000000019 - 1) / ((2, 1) : ℕ × ℕ).1) 11250000000009 22500000000018 (by decide +kernel)
        (certifyPower 2 11250000000009 22500000000019 22500000000018 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 22500000000019
        ((22500000000019 - 1) / ((3, 4) : ℕ × ℕ).1) 7500000000006 9896508081715 (by decide +kernel)
        (certifyPower 2 7500000000006 22500000000019 9896508081715 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 22500000000019
        ((22500000000019 - 1) / ((23, 1) : ℕ × ℕ).1) 978260869566 22480395072201 (by decide +kernel)
        (certifyPower 2 978260869566 22500000000019 22480395072201 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 22500000000019
        ((22500000000019 - 1) / ((6038647343, 1) : ℕ × ℕ).1) 3726 11865499197906 (by decide +kernel)
        (certifyPower 2 3726 22500000000019 11865499197906 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_6038647343

set_option maxRecDepth 10000 in
private theorem prime_90000000000077 : Nat.Prime 90000000000077 := by
  refine primeFromFactors 90000000000077 2 [(2, 2), (22500000000019, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 90000000000077 (90000000000077 - 1) 90000000000076 1 (by decide +kernel)
      (certifyPower 2 90000000000076 90000000000077 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 90000000000077
        ((90000000000077 - 1) / ((2, 2) : ℕ × ℕ).1) 45000000000038 90000000000076 (by decide +kernel)
        (certifyPower 2 45000000000038 90000000000077 90000000000076 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 90000000000077
        ((90000000000077 - 1) / ((22500000000019, 1) : ℕ × ℕ).1) 4 16 (by decide +kernel)
        (certifyPower 2 4 90000000000077 16 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_22500000000019

set_option maxRecDepth 10000 in
private theorem prime_307 : Nat.Prime 307 := by
  refine primeFromFactors 307 5 [(2, 1), (3, 2), (17, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 307 (307 - 1) 306 1 (by decide +kernel)
      (certifyPower 5 306 307 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 307
        ((307 - 1) / ((2, 1) : ℕ × ℕ).1) 153 306 (by decide +kernel)
        (certifyPower 5 153 307 306 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 307
        ((307 - 1) / ((3, 2) : ℕ × ℕ).1) 102 289 (by decide +kernel)
        (certifyPower 5 102 307 289 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 307
        ((307 - 1) / ((17, 1) : ℕ × ℕ).1) 18 81 (by decide +kernel)
        (certifyPower 5 18 307 81 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_5527 : Nat.Prime 5527 := by
  refine primeFromFactors 5527 5 [(2, 1), (3, 2), (307, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 5527 (5527 - 1) 5526 1 (by decide +kernel)
      (certifyPower 5 5526 5527 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 5527
        ((5527 - 1) / ((2, 1) : ℕ × ℕ).1) 2763 5526 (by decide +kernel)
        (certifyPower 5 2763 5527 5526 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 5527
        ((5527 - 1) / ((3, 2) : ℕ × ℕ).1) 1842 876 (by decide +kernel)
        (certifyPower 5 1842 5527 876 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 5527
        ((5527 - 1) / ((307, 1) : ℕ × ℕ).1) 18 1925 (by decide +kernel)
        (certifyPower 5 18 5527 1925 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_307

set_option maxRecDepth 10000 in
private theorem prime_691 : Nat.Prime 691 := by
  refine primeFromFactors 691 3 [(2, 1), (3, 1), (5, 1), (23, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 691 (691 - 1) 690 1 (by decide +kernel)
      (certifyPower 3 690 691 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 691
        ((691 - 1) / ((2, 1) : ℕ × ℕ).1) 345 690 (by decide +kernel)
        (certifyPower 3 345 691 690 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 691
        ((691 - 1) / ((3, 1) : ℕ × ℕ).1) 230 437 (by decide +kernel)
        (certifyPower 3 230 691 437 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 691
        ((691 - 1) / ((5, 1) : ℕ × ℕ).1) 138 132 (by decide +kernel)
        (certifyPower 3 138 691 132 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 691
        ((691 - 1) / ((23, 1) : ℕ × ℕ).1) 30 271 (by decide +kernel)
        (certifyPower 3 30 691 271 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_6911 : Nat.Prime 6911 := by
  refine primeFromFactors 6911 7 [(2, 1), (5, 1), (691, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 6911 (6911 - 1) 6910 1 (by decide +kernel)
      (certifyPower 7 6910 6911 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 6911
        ((6911 - 1) / ((2, 1) : ℕ × ℕ).1) 3455 6910 (by decide +kernel)
        (certifyPower 7 3455 6911 6910 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 6911
        ((6911 - 1) / ((5, 1) : ℕ × ℕ).1) 1382 5508 (by decide +kernel)
        (certifyPower 7 1382 6911 5508 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 6911
        ((6911 - 1) / ((691, 1) : ℕ × ℕ).1) 10 1946 (by decide +kernel)
        (certifyPower 7 10 6911 1946 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_691

set_option maxRecDepth 10000 in
private theorem prime_1850420251 : Nat.Prime 1850420251 := by
  refine primeFromFactors 1850420251 3 [(2, 1), (3, 2), (5, 3), (7, 1), (17, 1), (6911, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 1850420251 (1850420251 - 1) 1850420250 1 (by decide +kernel)
      (certifyPower 3 1850420250 1850420251 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 1850420251
        ((1850420251 - 1) / ((2, 1) : ℕ × ℕ).1) 925210125 1850420250 (by decide +kernel)
        (certifyPower 3 925210125 1850420251 1850420250 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1850420251
        ((1850420251 - 1) / ((3, 2) : ℕ × ℕ).1) 616806750 777865812 (by decide +kernel)
        (certifyPower 3 616806750 1850420251 777865812 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1850420251
        ((1850420251 - 1) / ((5, 3) : ℕ × ℕ).1) 370084050 1665412680 (by decide +kernel)
        (certifyPower 3 370084050 1850420251 1665412680 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1850420251
        ((1850420251 - 1) / ((7, 1) : ℕ × ℕ).1) 264345750 491973176 (by decide +kernel)
        (certifyPower 3 264345750 1850420251 491973176 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1850420251
        ((1850420251 - 1) / ((17, 1) : ℕ × ℕ).1) 108848250 937619446 (by decide +kernel)
        (certifyPower 3 108848250 1850420251 937619446 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1850420251
        ((1850420251 - 1) / ((6911, 1) : ℕ × ℕ).1) 267750 274588993 (by decide +kernel)
        (certifyPower 3 267750 1850420251 274588993 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_6911

set_option maxRecDepth 10000 in
private theorem prime_900000000000377 : Nat.Prime 900000000000377 := by
  refine primeFromFactors 900000000000377 3 [(2, 3), (11, 1), (5527, 1), (1850420251, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 900000000000377 (900000000000377 - 1) 900000000000376 1 (by decide +kernel)
      (certifyPower 3 900000000000376 900000000000377 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 900000000000377
        ((900000000000377 - 1) / ((2, 3) : ℕ × ℕ).1) 450000000000188 900000000000376 (by decide +kernel)
        (certifyPower 3 450000000000188 900000000000377 900000000000376 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 900000000000377
        ((900000000000377 - 1) / ((11, 1) : ℕ × ℕ).1) 81818181818216 419835928183844 (by decide +kernel)
        (certifyPower 3 81818181818216 900000000000377 419835928183844 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 900000000000377
        ((900000000000377 - 1) / ((5527, 1) : ℕ × ℕ).1) 162836982088 729389400220093 (by decide +kernel)
        (certifyPower 3 162836982088 900000000000377 729389400220093 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 900000000000377
        ((900000000000377 - 1) / ((1850420251, 1) : ℕ × ℕ).1) 486376 897463575306074 (by decide +kernel)
        (certifyPower 3 486376 900000000000377 897463575306074 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_5527
    · exact prime_1850420251

set_option maxRecDepth 10000 in
private theorem prime_1231 : Nat.Prime 1231 := by
  refine primeFromFactors 1231 3 [(2, 1), (3, 1), (5, 1), (41, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 1231 (1231 - 1) 1230 1 (by decide +kernel)
      (certifyPower 3 1230 1231 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 1231
        ((1231 - 1) / ((2, 1) : ℕ × ℕ).1) 615 1230 (by decide +kernel)
        (certifyPower 3 615 1231 1230 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1231
        ((1231 - 1) / ((3, 1) : ℕ × ℕ).1) 410 126 (by decide +kernel)
        (certifyPower 3 410 1231 126 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1231
        ((1231 - 1) / ((5, 1) : ℕ × ℕ).1) 246 401 (by decide +kernel)
        (certifyPower 3 246 1231 401 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1231
        ((1231 - 1) / ((41, 1) : ℕ × ℕ).1) 30 1000 (by decide +kernel)
        (certifyPower 3 30 1231 1000 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_34469 : Nat.Prime 34469 := by
  refine primeFromFactors 34469 10 [(2, 2), (7, 1), (1231, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 10 34469 (34469 - 1) 34468 1 (by decide +kernel)
      (certifyPower 10 34468 34469 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 10 34469
        ((34469 - 1) / ((2, 2) : ℕ × ℕ).1) 17234 34468 (by decide +kernel)
        (certifyPower 10 17234 34469 34468 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 34469
        ((34469 - 1) / ((7, 1) : ℕ × ℕ).1) 4924 11224 (by decide +kernel)
        (certifyPower 10 4924 34469 11224 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 34469
        ((34469 - 1) / ((1231, 1) : ℕ × ℕ).1) 28 932 (by decide +kernel)
        (certifyPower 10 28 34469 932 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_1231

set_option maxRecDepth 10000 in
private theorem prime_547 : Nat.Prime 547 := by
  refine primeFromFactors 547 2 [(2, 1), (3, 1), (7, 1), (13, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 547 (547 - 1) 546 1 (by decide +kernel)
      (certifyPower 2 546 547 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 547
        ((547 - 1) / ((2, 1) : ℕ × ℕ).1) 273 546 (by decide +kernel)
        (certifyPower 2 273 547 546 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 547
        ((547 - 1) / ((3, 1) : ℕ × ℕ).1) 182 40 (by decide +kernel)
        (certifyPower 2 182 547 40 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 547
        ((547 - 1) / ((7, 1) : ℕ × ℕ).1) 78 81 (by decide +kernel)
        (certifyPower 2 78 547 81 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 547
        ((547 - 1) / ((13, 1) : ℕ × ℕ).1) 42 475 (by decide +kernel)
        (certifyPower 2 42 547 475 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_3446101 : Nat.Prime 3446101 := by
  refine primeFromFactors 3446101 2 [(2, 2), (3, 2), (5, 2), (7, 1), (547, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 3446101 (3446101 - 1) 3446100 1 (by decide +kernel)
      (certifyPower 2 3446100 3446101 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 3446101
        ((3446101 - 1) / ((2, 2) : ℕ × ℕ).1) 1723050 3446100 (by decide +kernel)
        (certifyPower 2 1723050 3446101 3446100 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3446101
        ((3446101 - 1) / ((3, 2) : ℕ × ℕ).1) 1148700 2113372 (by decide +kernel)
        (certifyPower 2 1148700 3446101 2113372 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3446101
        ((3446101 - 1) / ((5, 2) : ℕ × ℕ).1) 689220 782435 (by decide +kernel)
        (certifyPower 2 689220 3446101 782435 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3446101
        ((3446101 - 1) / ((7, 1) : ℕ × ℕ).1) 492300 3208378 (by decide +kernel)
        (certifyPower 2 492300 3446101 3208378 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3446101
        ((3446101 - 1) / ((547, 1) : ℕ × ℕ).1) 6300 2264674 (by decide +kernel)
        (certifyPower 2 6300 3446101 2264674 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_547

set_option maxRecDepth 10000 in
private theorem prime_4988913525499 : Nat.Prime 4988913525499 := by
  refine primeFromFactors 4988913525499 2 [(2, 1), (3, 1), (7, 1), (34469, 1), (3446101, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 4988913525499 (4988913525499 - 1) 4988913525498 1 (by decide +kernel)
      (certifyPower 2 4988913525498 4988913525499 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 4988913525499
        ((4988913525499 - 1) / ((2, 1) : ℕ × ℕ).1) 2494456762749 4988913525498 (by decide +kernel)
        (certifyPower 2 2494456762749 4988913525499 4988913525498 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 4988913525499
        ((4988913525499 - 1) / ((3, 1) : ℕ × ℕ).1) 1662971175166 2454631060878 (by decide +kernel)
        (certifyPower 2 1662971175166 4988913525499 2454631060878 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 4988913525499
        ((4988913525499 - 1) / ((7, 1) : ℕ × ℕ).1) 712701932214 414339051888 (by decide +kernel)
        (certifyPower 2 712701932214 4988913525499 414339051888 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 4988913525499
        ((4988913525499 - 1) / ((34469, 1) : ℕ × ℕ).1) 144736242 2495349143896 (by decide +kernel)
        (certifyPower 2 144736242 4988913525499 2495349143896 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 4988913525499
        ((4988913525499 - 1) / ((3446101, 1) : ℕ × ℕ).1) 1447698 3300898187462 (by decide +kernel)
        (certifyPower 2 1447698 4988913525499 3300898187462 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_34469
    · exact prime_3446101

set_option maxRecDepth 10000 in
private theorem prime_9000000000000197 : Nat.Prime 9000000000000197 := by
  refine primeFromFactors 9000000000000197 2 [(2, 2), (11, 1), (41, 1), (4988913525499, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 9000000000000197 (9000000000000197 - 1) 9000000000000196 1 (by decide +kernel)
      (certifyPower 2 9000000000000196 9000000000000197 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 9000000000000197
        ((9000000000000197 - 1) / ((2, 2) : ℕ × ℕ).1) 4500000000000098 9000000000000196 (by decide +kernel)
        (certifyPower 2 4500000000000098 9000000000000197 9000000000000196 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000000000000197
        ((9000000000000197 - 1) / ((11, 1) : ℕ × ℕ).1) 818181818181836 1171751977874900 (by decide +kernel)
        (certifyPower 2 818181818181836 9000000000000197 1171751977874900 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000000000000197
        ((9000000000000197 - 1) / ((41, 1) : ℕ × ℕ).1) 219512195121956 8700216759644116 (by decide +kernel)
        (certifyPower 2 219512195121956 9000000000000197 8700216759644116 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000000000000197
        ((9000000000000197 - 1) / ((4988913525499, 1) : ℕ × ℕ).1) 1804 4100127043340800 (by decide +kernel)
        (certifyPower 2 1804 9000000000000197 4100127043340800 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_41
    · exact prime_4988913525499

set_option maxRecDepth 10000 in
private theorem prime_1973 : Nat.Prime 1973 := by
  refine primeFromFactors 1973 2 [(2, 2), (17, 1), (29, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 1973 (1973 - 1) 1972 1 (by decide +kernel)
      (certifyPower 2 1972 1973 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 1973
        ((1973 - 1) / ((2, 2) : ℕ × ℕ).1) 986 1972 (by decide +kernel)
        (certifyPower 2 986 1973 1972 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1973
        ((1973 - 1) / ((17, 1) : ℕ × ℕ).1) 116 1948 (by decide +kernel)
        (certifyPower 2 116 1973 1948 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1973
        ((1973 - 1) / ((29, 1) : ℕ × ℕ).1) 68 224 (by decide +kernel)
        (certifyPower 2 68 1973 224 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_3740809 : Nat.Prime 3740809 := by
  refine primeFromFactors 3740809 11 [(2, 3), (3, 1), (79, 1), (1973, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 11 3740809 (3740809 - 1) 3740808 1 (by decide +kernel)
      (certifyPower 11 3740808 3740809 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 11 3740809
        ((3740809 - 1) / ((2, 3) : ℕ × ℕ).1) 1870404 3740808 (by decide +kernel)
        (certifyPower 11 1870404 3740809 3740808 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 3740809
        ((3740809 - 1) / ((3, 1) : ℕ × ℕ).1) 1246936 3489470 (by decide +kernel)
        (certifyPower 11 1246936 3740809 3489470 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 3740809
        ((3740809 - 1) / ((79, 1) : ℕ × ℕ).1) 47352 368742 (by decide +kernel)
        (certifyPower 11 47352 3740809 368742 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 3740809
        ((3740809 - 1) / ((1973, 1) : ℕ × ℕ).1) 1896 2843542 (by decide +kernel)
        (certifyPower 11 1896 3740809 2843542 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
    · exact prime_1973

set_option maxRecDepth 10000 in
private theorem prime_409 : Nat.Prime 409 := by
  refine primeFromFactors 409 21 [(2, 3), (3, 1), (17, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 21 409 (409 - 1) 408 1 (by decide +kernel)
      (certifyPower 21 408 409 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 21 409
        ((409 - 1) / ((2, 3) : ℕ × ℕ).1) 204 408 (by decide +kernel)
        (certifyPower 21 204 409 408 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 21 409
        ((409 - 1) / ((3, 1) : ℕ × ℕ).1) 136 355 (by decide +kernel)
        (certifyPower 21 136 409 355 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 21 409
        ((409 - 1) / ((17, 1) : ℕ × ℕ).1) 24 5 (by decide +kernel)
        (certifyPower 21 24 409 5 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_21313 : Nat.Prime 21313 := by
  refine primeFromFactors 21313 5 [(2, 6), (3, 2), (37, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 21313 (21313 - 1) 21312 1 (by decide +kernel)
      (certifyPower 5 21312 21313 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 21313
        ((21313 - 1) / ((2, 6) : ℕ × ℕ).1) 10656 21312 (by decide +kernel)
        (certifyPower 5 10656 21313 21312 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 21313
        ((21313 - 1) / ((3, 2) : ℕ × ℕ).1) 7104 15817 (by decide +kernel)
        (certifyPower 5 7104 21313 15817 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 21313
        ((21313 - 1) / ((37, 1) : ℕ × ℕ).1) 576 16433 (by decide +kernel)
        (certifyPower 5 576 21313 16433 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_6014741731 : Nat.Prime 6014741731 := by
  refine primeFromFactors 6014741731 2 [(2, 1), (3, 1), (5, 1), (23, 1), (409, 1), (21313, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 6014741731 (6014741731 - 1) 6014741730 1 (by decide +kernel)
      (certifyPower 2 6014741730 6014741731 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 6014741731
        ((6014741731 - 1) / ((2, 1) : ℕ × ℕ).1) 3007370865 6014741730 (by decide +kernel)
        (certifyPower 2 3007370865 6014741731 6014741730 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 6014741731
        ((6014741731 - 1) / ((3, 1) : ℕ × ℕ).1) 2004913910 5637706039 (by decide +kernel)
        (certifyPower 2 2004913910 6014741731 5637706039 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 6014741731
        ((6014741731 - 1) / ((5, 1) : ℕ × ℕ).1) 1202948346 5203278251 (by decide +kernel)
        (certifyPower 2 1202948346 6014741731 5203278251 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 6014741731
        ((6014741731 - 1) / ((23, 1) : ℕ × ℕ).1) 261510510 773166705 (by decide +kernel)
        (certifyPower 2 261510510 6014741731 773166705 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 6014741731
        ((6014741731 - 1) / ((409, 1) : ℕ × ℕ).1) 14705970 1337836168 (by decide +kernel)
        (certifyPower 2 14705970 6014741731 1337836168 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 6014741731
        ((6014741731 - 1) / ((21313, 1) : ℕ × ℕ).1) 282210 4905201353 (by decide +kernel)
        (certifyPower 2 282210 6014741731 4905201353 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23
    · exact prime_409
    · exact prime_21313

set_option maxRecDepth 10000 in
private theorem prime_90000000000001517 : Nat.Prime 90000000000001517 := by
  refine primeFromFactors 90000000000001517 2 [(2, 2), (3740809, 1), (6014741731, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 90000000000001517 (90000000000001517 - 1) 90000000000001516 1 (by decide +kernel)
      (certifyPower 2 90000000000001516 90000000000001517 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 90000000000001517
        ((90000000000001517 - 1) / ((2, 2) : ℕ × ℕ).1) 45000000000000758 90000000000001516 (by decide +kernel)
        (certifyPower 2 45000000000000758 90000000000001517 90000000000001516 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 90000000000001517
        ((90000000000001517 - 1) / ((3740809, 1) : ℕ × ℕ).1) 24058966924 62356904027460680 (by decide +kernel)
        (certifyPower 2 24058966924 90000000000001517 62356904027460680 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 90000000000001517
        ((90000000000001517 - 1) / ((6014741731, 1) : ℕ × ℕ).1) 14963236 8874099028653410 (by decide +kernel)
        (certifyPower 2 14963236 90000000000001517 8874099028653410 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3740809
    · exact prime_6014741731

set_option maxRecDepth 10000 in
private theorem prime_233 : Nat.Prime 233 := by
  refine primeFromFactors 233 3 [(2, 3), (29, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 233 (233 - 1) 232 1 (by decide +kernel)
      (certifyPower 3 232 233 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 233
        ((233 - 1) / ((2, 3) : ℕ × ℕ).1) 116 232 (by decide +kernel)
        (certifyPower 3 116 233 232 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 233
        ((233 - 1) / ((29, 1) : ℕ × ℕ).1) 8 37 (by decide +kernel)
        (certifyPower 3 8 233 37 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_353 : Nat.Prime 353 := by
  refine primeFromFactors 353 3 [(2, 5), (11, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 353 (353 - 1) 352 1 (by decide +kernel)
      (certifyPower 3 352 353 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 353
        ((353 - 1) / ((2, 5) : ℕ × ℕ).1) 176 352 (by decide +kernel)
        (certifyPower 3 176 353 352 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 353
        ((353 - 1) / ((11, 1) : ℕ × ℕ).1) 32 140 (by decide +kernel)
        (certifyPower 3 32 353 140 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_11

private theorem prime_47 : Nat.Prime 47 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_107 : Nat.Prime 107 := by
  refine primeFromFactors 107 2 [(2, 1), (53, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 107 (107 - 1) 106 1 (by decide +kernel)
      (certifyPower 2 106 107 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 107
        ((107 - 1) / ((2, 1) : ℕ × ℕ).1) 53 106 (by decide +kernel)
        (certifyPower 2 53 107 106 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 107
        ((107 - 1) / ((53, 1) : ℕ × ℕ).1) 2 4 (by decide +kernel)
        (certifyPower 2 2 107 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_53

set_option maxRecDepth 10000 in
private theorem prime_953 : Nat.Prime 953 := by
  refine primeFromFactors 953 3 [(2, 3), (7, 1), (17, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 953 (953 - 1) 952 1 (by decide +kernel)
      (certifyPower 3 952 953 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 953
        ((953 - 1) / ((2, 3) : ℕ × ℕ).1) 476 952 (by decide +kernel)
        (certifyPower 3 476 953 952 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 953
        ((953 - 1) / ((7, 1) : ℕ × ℕ).1) 136 879 (by decide +kernel)
        (certifyPower 3 136 953 879 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 953
        ((953 - 1) / ((17, 1) : ℕ × ℕ).1) 56 256 (by decide +kernel)
        (certifyPower 3 56 953 256 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_1907 : Nat.Prime 1907 := by
  refine primeFromFactors 1907 2 [(2, 1), (953, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 1907 (1907 - 1) 1906 1 (by decide +kernel)
      (certifyPower 2 1906 1907 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 1907
        ((1907 - 1) / ((2, 1) : ℕ × ℕ).1) 953 1906 (by decide +kernel)
        (certifyPower 2 953 1907 1906 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1907
        ((1907 - 1) / ((953, 1) : ℕ × ℕ).1) 2 4 (by decide +kernel)
        (certifyPower 2 2 1907 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_953

set_option maxRecDepth 10000 in
private theorem prime_210430428427 : Nat.Prime 210430428427 := by
  refine primeFromFactors 210430428427 7 [(2, 1), (3, 2), (23, 1), (47, 1), (53, 1), (107, 1), (1907, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 210430428427 (210430428427 - 1) 210430428426 1 (by decide +kernel)
      (certifyPower 7 210430428426 210430428427 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 210430428427
        ((210430428427 - 1) / ((2, 1) : ℕ × ℕ).1) 105215214213 210430428426 (by decide +kernel)
        (certifyPower 7 105215214213 210430428427 210430428426 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 210430428427
        ((210430428427 - 1) / ((3, 2) : ℕ × ℕ).1) 70143476142 114597892185 (by decide +kernel)
        (certifyPower 7 70143476142 210430428427 114597892185 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 210430428427
        ((210430428427 - 1) / ((23, 1) : ℕ × ℕ).1) 9149149062 169741168309 (by decide +kernel)
        (certifyPower 7 9149149062 210430428427 169741168309 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 210430428427
        ((210430428427 - 1) / ((47, 1) : ℕ × ℕ).1) 4477243158 31579349185 (by decide +kernel)
        (certifyPower 7 4477243158 210430428427 31579349185 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 210430428427
        ((210430428427 - 1) / ((53, 1) : ℕ × ℕ).1) 3970385442 8827480508 (by decide +kernel)
        (certifyPower 7 3970385442 210430428427 8827480508 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 210430428427
        ((210430428427 - 1) / ((107, 1) : ℕ × ℕ).1) 1966639518 76198678677 (by decide +kernel)
        (certifyPower 7 1966639518 210430428427 76198678677 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 210430428427
        ((210430428427 - 1) / ((1907, 1) : ℕ × ℕ).1) 110346318 44356299268 (by decide +kernel)
        (certifyPower 7 110346318 210430428427 44356299268 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_47
    · exact prime_53
    · exact prime_107
    · exact prime_1907

set_option maxRecDepth 10000 in
private theorem prime_900000000000000797 : Nat.Prime 900000000000000797 := by
  refine primeFromFactors 900000000000000797 2 [(2, 2), (13, 1), (233, 1), (353, 1), (210430428427, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 900000000000000797 (900000000000000797 - 1) 900000000000000796 1 (by decide +kernel)
      (certifyPower 2 900000000000000796 900000000000000797 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 900000000000000797
        ((900000000000000797 - 1) / ((2, 2) : ℕ × ℕ).1) 450000000000000398 900000000000000796 (by decide +kernel)
        (certifyPower 2 450000000000000398 900000000000000797 900000000000000796 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 900000000000000797
        ((900000000000000797 - 1) / ((13, 1) : ℕ × ℕ).1) 69230769230769292 222515319786873922 (by decide +kernel)
        (certifyPower 2 69230769230769292 900000000000000797 222515319786873922 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 900000000000000797
        ((900000000000000797 - 1) / ((233, 1) : ℕ × ℕ).1) 3862660944206012 637141891684519692 (by decide +kernel)
        (certifyPower 2 3862660944206012 900000000000000797 637141891684519692 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 900000000000000797
        ((900000000000000797 - 1) / ((353, 1) : ℕ × ℕ).1) 2549575070821532 824040921425772829 (by decide +kernel)
        (certifyPower 2 2549575070821532 900000000000000797 824040921425772829 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 900000000000000797
        ((900000000000000797 - 1) / ((210430428427, 1) : ℕ × ℕ).1) 4276948 749466841349405777 (by decide +kernel)
        (certifyPower 2 4276948 900000000000000797 749466841349405777 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_233
    · exact prime_353
    · exact prime_210430428427

set_option maxRecDepth 10000 in
private theorem prime_109 : Nat.Prime 109 := by
  refine primeFromFactors 109 6 [(2, 2), (3, 3)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 109 (109 - 1) 108 1 (by decide +kernel)
      (certifyPower 6 108 109 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 6 109
        ((109 - 1) / ((2, 2) : ℕ × ℕ).1) 54 108 (by decide +kernel)
        (certifyPower 6 54 109 108 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 109
        ((109 - 1) / ((3, 3) : ℕ × ℕ).1) 36 63 (by decide +kernel)
        (certifyPower 6 36 109 63 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_461 : Nat.Prime 461 := by
  refine primeFromFactors 461 2 [(2, 2), (5, 1), (23, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 461 (461 - 1) 460 1 (by decide +kernel)
      (certifyPower 2 460 461 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 461
        ((461 - 1) / ((2, 2) : ℕ × ℕ).1) 230 460 (by decide +kernel)
        (certifyPower 2 230 461 460 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 461
        ((461 - 1) / ((5, 1) : ℕ × ℕ).1) 92 88 (by decide +kernel)
        (certifyPower 2 92 461 88 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 461
        ((461 - 1) / ((23, 1) : ℕ × ℕ).1) 20 262 (by decide +kernel)
        (certifyPower 2 20 461 262 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_401993 : Nat.Prime 401993 := by
  refine primeFromFactors 401993 3 [(2, 3), (109, 1), (461, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 401993 (401993 - 1) 401992 1 (by decide +kernel)
      (certifyPower 3 401992 401993 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 401993
        ((401993 - 1) / ((2, 3) : ℕ × ℕ).1) 200996 401992 (by decide +kernel)
        (certifyPower 3 200996 401993 401992 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 401993
        ((401993 - 1) / ((109, 1) : ℕ × ℕ).1) 3688 52234 (by decide +kernel)
        (certifyPower 3 3688 401993 52234 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 401993
        ((401993 - 1) / ((461, 1) : ℕ × ℕ).1) 872 4186 (by decide +kernel)
        (certifyPower 3 872 401993 4186 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_109
    · exact prime_461

set_option maxRecDepth 10000 in
private theorem prime_803987 : Nat.Prime 803987 := by
  refine primeFromFactors 803987 2 [(2, 1), (401993, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 803987 (803987 - 1) 803986 1 (by decide +kernel)
      (certifyPower 2 803986 803987 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 803987
        ((803987 - 1) / ((2, 1) : ℕ × ℕ).1) 401993 803986 (by decide +kernel)
        (certifyPower 2 401993 803987 803986 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 803987
        ((803987 - 1) / ((401993, 1) : ℕ × ℕ).1) 2 4 (by decide +kernel)
        (certifyPower 2 2 803987 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_401993

set_option maxRecDepth 10000 in
private theorem prime_613 : Nat.Prime 613 := by
  refine primeFromFactors 613 2 [(2, 2), (3, 2), (17, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 613 (613 - 1) 612 1 (by decide +kernel)
      (certifyPower 2 612 613 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 613
        ((613 - 1) / ((2, 2) : ℕ × ℕ).1) 306 612 (by decide +kernel)
        (certifyPower 2 306 613 612 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 613
        ((613 - 1) / ((3, 2) : ℕ × ℕ).1) 204 65 (by decide +kernel)
        (certifyPower 2 204 613 65 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 613
        ((613 - 1) / ((17, 1) : ℕ × ℕ).1) 36 586 (by decide +kernel)
        (certifyPower 2 36 613 586 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_6131 : Nat.Prime 6131 := by
  refine primeFromFactors 6131 2 [(2, 1), (5, 1), (613, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 6131 (6131 - 1) 6130 1 (by decide +kernel)
      (certifyPower 2 6130 6131 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 6131
        ((6131 - 1) / ((2, 1) : ℕ × ℕ).1) 3065 6130 (by decide +kernel)
        (certifyPower 2 3065 6131 6130 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 6131
        ((6131 - 1) / ((5, 1) : ℕ × ℕ).1) 1226 5111 (by decide +kernel)
        (certifyPower 2 1226 6131 5111 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 6131
        ((6131 - 1) / ((613, 1) : ℕ × ℕ).1) 10 1024 (by decide +kernel)
        (certifyPower 2 10 6131 1024 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_613

set_option maxRecDepth 10000 in
private theorem prime_12263 : Nat.Prime 12263 := by
  refine primeFromFactors 12263 5 [(2, 1), (6131, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 12263 (12263 - 1) 12262 1 (by decide +kernel)
      (certifyPower 5 12262 12263 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 5 12263
        ((12263 - 1) / ((2, 1) : ℕ × ℕ).1) 6131 12262 (by decide +kernel)
        (certifyPower 5 6131 12263 12262 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 12263
        ((12263 - 1) / ((6131, 1) : ℕ × ℕ).1) 2 25 (by decide +kernel)
        (certifyPower 5 2 12263 25 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_6131

set_option maxRecDepth 10000 in
private theorem prime_24527 : Nat.Prime 24527 := by
  refine primeFromFactors 24527 5 [(2, 1), (12263, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 24527 (24527 - 1) 24526 1 (by decide +kernel)
      (certifyPower 5 24526 24527 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 5 24527
        ((24527 - 1) / ((2, 1) : ℕ × ℕ).1) 12263 24526 (by decide +kernel)
        (certifyPower 5 12263 24527 24526 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 24527
        ((24527 - 1) / ((12263, 1) : ℕ × ℕ).1) 2 25 (by decide +kernel)
        (certifyPower 5 2 24527 25 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_12263

set_option maxRecDepth 10000 in
private theorem prime_76229917 : Nat.Prime 76229917 := by
  refine primeFromFactors 76229917 5 [(2, 2), (3, 1), (7, 1), (37, 1), (24527, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 76229917 (76229917 - 1) 76229916 1 (by decide +kernel)
      (certifyPower 5 76229916 76229917 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 76229917
        ((76229917 - 1) / ((2, 2) : ℕ × ℕ).1) 38114958 76229916 (by decide +kernel)
        (certifyPower 5 38114958 76229917 76229916 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 76229917
        ((76229917 - 1) / ((3, 1) : ℕ × ℕ).1) 25409972 19716483 (by decide +kernel)
        (certifyPower 5 25409972 76229917 19716483 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 76229917
        ((76229917 - 1) / ((7, 1) : ℕ × ℕ).1) 10889988 52805795 (by decide +kernel)
        (certifyPower 5 10889988 76229917 52805795 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 76229917
        ((76229917 - 1) / ((37, 1) : ℕ × ℕ).1) 2060268 21240404 (by decide +kernel)
        (certifyPower 5 2060268 76229917 21240404 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 76229917
        ((76229917 - 1) / ((24527, 1) : ℕ × ℕ).1) 3108 15025965 (by decide +kernel)
        (certifyPower 5 3108 76229917 15025965 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_37
    · exact prime_24527

set_option maxRecDepth 10000 in
private theorem prime_215273285609 : Nat.Prime 215273285609 := by
  refine primeFromFactors 215273285609 3 [(2, 3), (353, 1), (76229917, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 215273285609 (215273285609 - 1) 215273285608 1 (by decide +kernel)
      (certifyPower 3 215273285608 215273285609 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 215273285609
        ((215273285609 - 1) / ((2, 3) : ℕ × ℕ).1) 107636642804 215273285608 (by decide +kernel)
        (certifyPower 3 107636642804 215273285609 215273285608 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 215273285609
        ((215273285609 - 1) / ((353, 1) : ℕ × ℕ).1) 609839336 80245820849 (by decide +kernel)
        (certifyPower 3 609839336 215273285609 80245820849 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 215273285609
        ((215273285609 - 1) / ((76229917, 1) : ℕ × ℕ).1) 2824 122339698159 (by decide +kernel)
        (certifyPower 3 2824 215273285609 122339698159 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_353
    · exact prime_76229917

set_option maxRecDepth 10000 in
private theorem prime_9000000000000000317 : Nat.Prime 9000000000000000317 := by
  refine primeFromFactors 9000000000000000317 2 [(2, 2), (13, 1), (803987, 1), (215273285609, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 9000000000000000317 (9000000000000000317 - 1) 9000000000000000316 1 (by decide +kernel)
      (certifyPower 2 9000000000000000316 9000000000000000317 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 9000000000000000317
        ((9000000000000000317 - 1) / ((2, 2) : ℕ × ℕ).1) 4500000000000000158 9000000000000000316 (by decide +kernel)
        (certifyPower 2 4500000000000000158 9000000000000000317 9000000000000000316 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000000000000000317
        ((9000000000000000317 - 1) / ((13, 1) : ℕ × ℕ).1) 692307692307692332 8327504510486580530 (by decide +kernel)
        (certifyPower 2 692307692307692332 9000000000000000317 8327504510486580530 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000000000000000317
        ((9000000000000000317 - 1) / ((803987, 1) : ℕ × ℕ).1) 11194210851668 2734472109830240441 (by decide +kernel)
        (certifyPower 2 11194210851668 9000000000000000317 2734472109830240441 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000000000000000317
        ((9000000000000000317 - 1) / ((215273285609, 1) : ℕ × ℕ).1) 41807324 1183105267582081493 (by decide +kernel)
        (certifyPower 2 41807324 9000000000000000317 1183105267582081493 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_803987
    · exact prime_215273285609

set_option maxRecDepth 10000 in
private theorem prime_1093 : Nat.Prime 1093 := by
  refine primeFromFactors 1093 5 [(2, 2), (3, 1), (7, 1), (13, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 1093 (1093 - 1) 1092 1 (by decide +kernel)
      (certifyPower 5 1092 1093 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 1093
        ((1093 - 1) / ((2, 2) : ℕ × ℕ).1) 546 1092 (by decide +kernel)
        (certifyPower 5 546 1093 1092 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 1093
        ((1093 - 1) / ((3, 1) : ℕ × ℕ).1) 364 151 (by decide +kernel)
        (certifyPower 5 364 1093 151 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 1093
        ((1093 - 1) / ((7, 1) : ℕ × ℕ).1) 156 9 (by decide +kernel)
        (certifyPower 5 156 1093 9 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 1093
        ((1093 - 1) / ((13, 1) : ℕ × ℕ).1) 84 124 (by decide +kernel)
        (certifyPower 5 84 1093 124 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13

private theorem prime_59 : Nat.Prime 59 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_4721 : Nat.Prime 4721 := by
  refine primeFromFactors 4721 6 [(2, 4), (5, 1), (59, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 4721 (4721 - 1) 4720 1 (by decide +kernel)
      (certifyPower 6 4720 4721 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 4721
        ((4721 - 1) / ((2, 4) : ℕ × ℕ).1) 2360 4720 (by decide +kernel)
        (certifyPower 6 2360 4721 4720 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 4721
        ((4721 - 1) / ((5, 1) : ℕ × ℕ).1) 944 950 (by decide +kernel)
        (certifyPower 6 944 4721 950 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 4721
        ((4721 - 1) / ((59, 1) : ℕ × ℕ).1) 80 32 (by decide +kernel)
        (certifyPower 6 80 4721 32 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_59

set_option maxRecDepth 10000 in
private theorem prime_2417 : Nat.Prime 2417 := by
  refine primeFromFactors 2417 3 [(2, 4), (151, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 2417 (2417 - 1) 2416 1 (by decide +kernel)
      (certifyPower 3 2416 2417 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 2417
        ((2417 - 1) / ((2, 4) : ℕ × ℕ).1) 1208 2416 (by decide +kernel)
        (certifyPower 3 1208 2417 2416 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 2417
        ((2417 - 1) / ((151, 1) : ℕ × ℕ).1) 16 2368 (by decide +kernel)
        (certifyPower 3 16 2417 2368 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_151

set_option maxRecDepth 10000 in
private theorem prime_4177 : Nat.Prime 4177 := by
  refine primeFromFactors 4177 5 [(2, 4), (3, 2), (29, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 4177 (4177 - 1) 4176 1 (by decide +kernel)
      (certifyPower 5 4176 4177 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 4177
        ((4177 - 1) / ((2, 4) : ℕ × ℕ).1) 2088 4176 (by decide +kernel)
        (certifyPower 5 2088 4177 4176 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 4177
        ((4177 - 1) / ((3, 2) : ℕ × ℕ).1) 1392 3074 (by decide +kernel)
        (certifyPower 5 1392 4177 3074 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 4177
        ((4177 - 1) / ((29, 1) : ℕ × ℕ).1) 144 813 (by decide +kernel)
        (certifyPower 5 144 4177 813 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_112753939 : Nat.Prime 112753939 := by
  refine primeFromFactors 112753939 3 [(2, 1), (3, 1), (11, 1), (409, 1), (4177, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 112753939 (112753939 - 1) 112753938 1 (by decide +kernel)
      (certifyPower 3 112753938 112753939 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 112753939
        ((112753939 - 1) / ((2, 1) : ℕ × ℕ).1) 56376969 112753938 (by decide +kernel)
        (certifyPower 3 56376969 112753939 112753938 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 112753939
        ((112753939 - 1) / ((3, 1) : ℕ × ℕ).1) 37584646 30735124 (by decide +kernel)
        (certifyPower 3 37584646 112753939 30735124 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 112753939
        ((112753939 - 1) / ((11, 1) : ℕ × ℕ).1) 10250358 97191699 (by decide +kernel)
        (certifyPower 3 10250358 112753939 97191699 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 112753939
        ((112753939 - 1) / ((409, 1) : ℕ × ℕ).1) 275682 77781823 (by decide +kernel)
        (certifyPower 3 275682 112753939 77781823 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 112753939
        ((112753939 - 1) / ((4177, 1) : ℕ × ℕ).1) 26994 32540634 (by decide +kernel)
        (certifyPower 3 26994 112753939 32540634 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_409
    · exact prime_4177

set_option maxRecDepth 10000 in
private theorem prime_545052541127 : Nat.Prime 545052541127 := by
  refine primeFromFactors 545052541127 5 [(2, 1), (2417, 1), (112753939, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 545052541127 (545052541127 - 1) 545052541126 1 (by decide +kernel)
      (certifyPower 5 545052541126 545052541127 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 545052541127
        ((545052541127 - 1) / ((2, 1) : ℕ × ℕ).1) 272526270563 545052541126 (by decide +kernel)
        (certifyPower 5 272526270563 545052541127 545052541126 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 545052541127
        ((545052541127 - 1) / ((2417, 1) : ℕ × ℕ).1) 225507878 371608768040 (by decide +kernel)
        (certifyPower 5 225507878 545052541127 371608768040 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 545052541127
        ((545052541127 - 1) / ((112753939, 1) : ℕ × ℕ).1) 4834 439306061525 (by decide +kernel)
        (certifyPower 5 4834 545052541127 439306061525 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2417
    · exact prime_112753939

set_option maxRecDepth 10000 in
private theorem prime_10292772186642269 : Nat.Prime 10292772186642269 := by
  refine primeFromFactors 10292772186642269 2 [(2, 2), (4721, 1), (545052541127, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 10292772186642269 (10292772186642269 - 1) 10292772186642268 1 (by decide +kernel)
      (certifyPower 2 10292772186642268 10292772186642269 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 10292772186642269
        ((10292772186642269 - 1) / ((2, 2) : ℕ × ℕ).1) 5146386093321134 10292772186642268 (by decide +kernel)
        (certifyPower 2 5146386093321134 10292772186642269 10292772186642268 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 10292772186642269
        ((10292772186642269 - 1) / ((4721, 1) : ℕ × ℕ).1) 2180210164508 8826145305358957 (by decide +kernel)
        (certifyPower 2 2180210164508 10292772186642269 8826145305358957 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 10292772186642269
        ((10292772186642269 - 1) / ((545052541127, 1) : ℕ × ℕ).1) 18884 2493289635518764 (by decide +kernel)
        (certifyPower 2 18884 10292772186642269 2493289635518764 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_4721
    · exact prime_545052541127

set_option maxRecDepth 10000 in
private theorem prime_90000000000000000137 : Nat.Prime 90000000000000000137 := by
  refine primeFromFactors 90000000000000000137 3 [(2, 3), (1093, 1), (10292772186642269, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 90000000000000000137 (90000000000000000137 - 1) 90000000000000000136 1 (by decide +kernel)
      (certifyPower 3 90000000000000000136 90000000000000000137 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 90000000000000000137
        ((90000000000000000137 - 1) / ((2, 3) : ℕ × ℕ).1) 45000000000000000068 90000000000000000136 (by decide +kernel)
        (certifyPower 3 45000000000000000068 90000000000000000137 90000000000000000136 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 90000000000000000137
        ((90000000000000000137 - 1) / ((1093, 1) : ℕ × ℕ).1) 82342177493138152 87581449657308485634 (by decide +kernel)
        (certifyPower 3 82342177493138152 90000000000000000137 87581449657308485634 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 90000000000000000137
        ((90000000000000000137 - 1) / ((10292772186642269, 1) : ℕ × ℕ).1) 8744 56588596939641441358 (by decide +kernel)
        (certifyPower 3 8744 90000000000000000137 56588596939641441358 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_1093
    · exact prime_10292772186642269

set_option maxRecDepth 10000 in
private theorem prime_139 : Nat.Prime 139 := by
  refine primeFromFactors 139 2 [(2, 1), (3, 1), (23, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 139 (139 - 1) 138 1 (by decide +kernel)
      (certifyPower 2 138 139 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 139
        ((139 - 1) / ((2, 1) : ℕ × ℕ).1) 69 138 (by decide +kernel)
        (certifyPower 2 69 139 138 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 139
        ((139 - 1) / ((3, 1) : ℕ × ℕ).1) 46 96 (by decide +kernel)
        (certifyPower 2 46 139 96 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 139
        ((139 - 1) / ((23, 1) : ℕ × ℕ).1) 6 64 (by decide +kernel)
        (certifyPower 2 6 139 64 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_1669 : Nat.Prime 1669 := by
  refine primeFromFactors 1669 2 [(2, 2), (3, 1), (139, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 1669 (1669 - 1) 1668 1 (by decide +kernel)
      (certifyPower 2 1668 1669 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 1669
        ((1669 - 1) / ((2, 2) : ℕ × ℕ).1) 834 1668 (by decide +kernel)
        (certifyPower 2 834 1669 1668 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1669
        ((1669 - 1) / ((3, 1) : ℕ × ℕ).1) 556 248 (by decide +kernel)
        (certifyPower 2 556 1669 248 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1669
        ((1669 - 1) / ((139, 1) : ℕ × ℕ).1) 12 758 (by decide +kernel)
        (certifyPower 2 12 1669 758 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_139

set_option maxRecDepth 10000 in
private theorem prime_113 : Nat.Prime 113 := by
  refine primeFromFactors 113 3 [(2, 4), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 113 (113 - 1) 112 1 (by decide +kernel)
      (certifyPower 3 112 113 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 113
        ((113 - 1) / ((2, 4) : ℕ × ℕ).1) 56 112 (by decide +kernel)
        (certifyPower 3 56 113 112 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 113
        ((113 - 1) / ((7, 1) : ℕ × ℕ).1) 16 49 (by decide +kernel)
        (certifyPower 3 16 113 49 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_227 : Nat.Prime 227 := by
  refine primeFromFactors 227 2 [(2, 1), (113, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 227 (227 - 1) 226 1 (by decide +kernel)
      (certifyPower 2 226 227 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 227
        ((227 - 1) / ((2, 1) : ℕ × ℕ).1) 113 226 (by decide +kernel)
        (certifyPower 2 113 227 226 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 227
        ((227 - 1) / ((113, 1) : ℕ × ℕ).1) 2 4 (by decide +kernel)
        (certifyPower 2 2 227 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_113

set_option maxRecDepth 10000 in
private theorem prime_1299349 : Nat.Prime 1299349 := by
  refine primeFromFactors 1299349 2 [(2, 2), (3, 3), (53, 1), (227, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 1299349 (1299349 - 1) 1299348 1 (by decide +kernel)
      (certifyPower 2 1299348 1299349 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 1299349
        ((1299349 - 1) / ((2, 2) : ℕ × ℕ).1) 649674 1299348 (by decide +kernel)
        (certifyPower 2 649674 1299349 1299348 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1299349
        ((1299349 - 1) / ((3, 3) : ℕ × ℕ).1) 433116 124915 (by decide +kernel)
        (certifyPower 2 433116 1299349 124915 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1299349
        ((1299349 - 1) / ((53, 1) : ℕ × ℕ).1) 24516 28321 (by decide +kernel)
        (certifyPower 2 24516 1299349 28321 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1299349
        ((1299349 - 1) / ((227, 1) : ℕ × ℕ).1) 5724 1077401 (by decide +kernel)
        (certifyPower 2 5724 1299349 1077401 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_53
    · exact prime_227

set_option maxRecDepth 10000 in
private theorem prime_239 : Nat.Prime 239 := by
  refine primeFromFactors 239 7 [(2, 1), (7, 1), (17, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 239 (239 - 1) 238 1 (by decide +kernel)
      (certifyPower 7 238 239 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 239
        ((239 - 1) / ((2, 1) : ℕ × ℕ).1) 119 238 (by decide +kernel)
        (certifyPower 7 119 239 238 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 239
        ((239 - 1) / ((7, 1) : ℕ × ℕ).1) 34 24 (by decide +kernel)
        (certifyPower 7 34 239 24 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 239
        ((239 - 1) / ((17, 1) : ℕ × ℕ).1) 14 211 (by decide +kernel)
        (certifyPower 7 14 239 211 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_650081 : Nat.Prime 650081 := by
  refine primeFromFactors 650081 3 [(2, 5), (5, 1), (17, 1), (239, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 650081 (650081 - 1) 650080 1 (by decide +kernel)
      (certifyPower 3 650080 650081 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 650081
        ((650081 - 1) / ((2, 5) : ℕ × ℕ).1) 325040 650080 (by decide +kernel)
        (certifyPower 3 325040 650081 650080 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 650081
        ((650081 - 1) / ((5, 1) : ℕ × ℕ).1) 130016 285356 (by decide +kernel)
        (certifyPower 3 130016 650081 285356 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 650081
        ((650081 - 1) / ((17, 1) : ℕ × ℕ).1) 38240 433623 (by decide +kernel)
        (certifyPower 3 38240 650081 433623 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 650081
        ((650081 - 1) / ((239, 1) : ℕ × ℕ).1) 2720 224735 (by decide +kernel)
        (certifyPower 3 2720 650081 224735 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_239

set_option maxRecDepth 10000 in
private theorem prime_91011341 : Nat.Prime 91011341 := by
  refine primeFromFactors 91011341 2 [(2, 2), (5, 1), (7, 1), (650081, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 91011341 (91011341 - 1) 91011340 1 (by decide +kernel)
      (certifyPower 2 91011340 91011341 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 91011341
        ((91011341 - 1) / ((2, 2) : ℕ × ℕ).1) 45505670 91011340 (by decide +kernel)
        (certifyPower 2 45505670 91011341 91011340 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 91011341
        ((91011341 - 1) / ((5, 1) : ℕ × ℕ).1) 18202268 49545942 (by decide +kernel)
        (certifyPower 2 18202268 91011341 49545942 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 91011341
        ((91011341 - 1) / ((7, 1) : ℕ × ℕ).1) 13001620 52752209 (by decide +kernel)
        (certifyPower 2 13001620 91011341 52752209 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 91011341
        ((91011341 - 1) / ((650081, 1) : ℕ × ℕ).1) 140 73302449 (by decide +kernel)
        (certifyPower 2 140 91011341 73302449 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_650081

set_option maxRecDepth 10000 in
private theorem prime_5460680461 : Nat.Prime 5460680461 := by
  refine primeFromFactors 5460680461 6 [(2, 2), (3, 1), (5, 1), (91011341, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 5460680461 (5460680461 - 1) 5460680460 1 (by decide +kernel)
      (certifyPower 6 5460680460 5460680461 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 5460680461
        ((5460680461 - 1) / ((2, 2) : ℕ × ℕ).1) 2730340230 5460680460 (by decide +kernel)
        (certifyPower 6 2730340230 5460680461 5460680460 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 5460680461
        ((5460680461 - 1) / ((3, 1) : ℕ × ℕ).1) 1820226820 677270765 (by decide +kernel)
        (certifyPower 6 1820226820 5460680461 677270765 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 5460680461
        ((5460680461 - 1) / ((5, 1) : ℕ × ℕ).1) 1092136092 4320661170 (by decide +kernel)
        (certifyPower 6 1092136092 5460680461 4320661170 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 5460680461
        ((5460680461 - 1) / ((91011341, 1) : ℕ × ℕ).1) 60 4117520772 (by decide +kernel)
        (certifyPower 6 60 5460680461 4117520772 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_91011341

set_option maxRecDepth 10000 in
private theorem prime_900000000000000000317 : Nat.Prime 900000000000000000317 := by
  refine primeFromFactors 900000000000000000317 2 [(2, 2), (19, 1), (1669, 1), (1299349, 1), (5460680461, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 900000000000000000317 (900000000000000000317 - 1) 900000000000000000316 1 (by decide +kernel)
      (certifyPower 2 900000000000000000316 900000000000000000317 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 900000000000000000317
        ((900000000000000000317 - 1) / ((2, 2) : ℕ × ℕ).1) 450000000000000000158 900000000000000000316 (by decide +kernel)
        (certifyPower 2 450000000000000000158 900000000000000000317 900000000000000000316 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 900000000000000000317
        ((900000000000000000317 - 1) / ((19, 1) : ℕ × ℕ).1) 47368421052631578964 573133838556294805387 (by decide +kernel)
        (certifyPower 2 47368421052631578964 900000000000000000317 573133838556294805387 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 900000000000000000317
        ((900000000000000000317 - 1) / ((1669, 1) : ℕ × ℕ).1) 539245056920311564 428621058837245755142 (by decide +kernel)
        (certifyPower 2 539245056920311564 900000000000000000317 428621058837245755142 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 900000000000000000317
        ((900000000000000000317 - 1) / ((1299349, 1) : ℕ × ℕ).1) 692654552395084 845468190698152670298 (by decide +kernel)
        (certifyPower 2 692654552395084 900000000000000000317 845468190698152670298 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 900000000000000000317
        ((900000000000000000317 - 1) / ((5460680461, 1) : ℕ × ℕ).1) 164814624556 660400382022196281853 (by decide +kernel)
        (certifyPower 2 164814624556 900000000000000000317 660400382022196281853 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_1669
    · exact prime_1299349
    · exact prime_5460680461

set_option maxRecDepth 10000 in
private theorem prime_541 : Nat.Prime 541 := by
  refine primeFromFactors 541 2 [(2, 2), (3, 3), (5, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 541 (541 - 1) 540 1 (by decide +kernel)
      (certifyPower 2 540 541 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 541
        ((541 - 1) / ((2, 2) : ℕ × ℕ).1) 270 540 (by decide +kernel)
        (certifyPower 2 270 541 540 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 541
        ((541 - 1) / ((3, 3) : ℕ × ℕ).1) 180 129 (by decide +kernel)
        (certifyPower 2 180 541 129 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 541
        ((541 - 1) / ((5, 1) : ℕ × ℕ).1) 108 48 (by decide +kernel)
        (certifyPower 2 108 541 48 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_9022861 : Nat.Prime 9022861 := by
  refine primeFromFactors 9022861 2 [(2, 2), (3, 3), (5, 1), (7, 2), (11, 1), (31, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 9022861 (9022861 - 1) 9022860 1 (by decide +kernel)
      (certifyPower 2 9022860 9022861 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 9022861
        ((9022861 - 1) / ((2, 2) : ℕ × ℕ).1) 4511430 9022860 (by decide +kernel)
        (certifyPower 2 4511430 9022861 9022860 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9022861
        ((9022861 - 1) / ((3, 3) : ℕ × ℕ).1) 3007620 5335874 (by decide +kernel)
        (certifyPower 2 3007620 9022861 5335874 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9022861
        ((9022861 - 1) / ((5, 1) : ℕ × ℕ).1) 1804572 8432712 (by decide +kernel)
        (certifyPower 2 1804572 9022861 8432712 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9022861
        ((9022861 - 1) / ((7, 2) : ℕ × ℕ).1) 1288980 2683714 (by decide +kernel)
        (certifyPower 2 1288980 9022861 2683714 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9022861
        ((9022861 - 1) / ((11, 1) : ℕ × ℕ).1) 820260 504567 (by decide +kernel)
        (certifyPower 2 820260 9022861 504567 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9022861
        ((9022861 - 1) / ((31, 1) : ℕ × ℕ).1) 291060 2378349 (by decide +kernel)
        (certifyPower 2 291060 9022861 2378349 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_31

set_option maxRecDepth 10000 in
private theorem prime_131 : Nat.Prime 131 := by
  refine primeFromFactors 131 2 [(2, 1), (5, 1), (13, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 131 (131 - 1) 130 1 (by decide +kernel)
      (certifyPower 2 130 131 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 131
        ((131 - 1) / ((2, 1) : ℕ × ℕ).1) 65 130 (by decide +kernel)
        (certifyPower 2 65 131 130 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 131
        ((131 - 1) / ((5, 1) : ℕ × ℕ).1) 26 53 (by decide +kernel)
        (certifyPower 2 26 131 53 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 131
        ((131 - 1) / ((13, 1) : ℕ × ℕ).1) 10 107 (by decide +kernel)
        (certifyPower 2 10 131 107 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_5503 : Nat.Prime 5503 := by
  refine primeFromFactors 5503 3 [(2, 1), (3, 1), (7, 1), (131, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 5503 (5503 - 1) 5502 1 (by decide +kernel)
      (certifyPower 3 5502 5503 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 5503
        ((5503 - 1) / ((2, 1) : ℕ × ℕ).1) 2751 5502 (by decide +kernel)
        (certifyPower 3 2751 5503 5502 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5503
        ((5503 - 1) / ((3, 1) : ℕ × ℕ).1) 1834 4573 (by decide +kernel)
        (certifyPower 3 1834 5503 4573 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5503
        ((5503 - 1) / ((7, 1) : ℕ × ℕ).1) 786 4465 (by decide +kernel)
        (certifyPower 3 786 5503 4465 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5503
        ((5503 - 1) / ((131, 1) : ℕ × ℕ).1) 42 4255 (by decide +kernel)
        (certifyPower 3 42 5503 4255 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_131

set_option maxRecDepth 10000 in
private theorem prime_528289 : Nat.Prime 528289 := by
  refine primeFromFactors 528289 7 [(2, 5), (3, 1), (5503, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 528289 (528289 - 1) 528288 1 (by decide +kernel)
      (certifyPower 7 528288 528289 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 528289
        ((528289 - 1) / ((2, 5) : ℕ × ℕ).1) 264144 528288 (by decide +kernel)
        (certifyPower 7 264144 528289 528288 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 528289
        ((528289 - 1) / ((3, 1) : ℕ × ℕ).1) 176096 444343 (by decide +kernel)
        (certifyPower 7 176096 528289 444343 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 528289
        ((528289 - 1) / ((5503, 1) : ℕ × ℕ).1) 96 292228 (by decide +kernel)
        (certifyPower 7 96 528289 292228 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5503

set_option maxRecDepth 10000 in
private theorem prime_1042842487 : Nat.Prime 1042842487 := by
  refine primeFromFactors 1042842487 5 [(2, 1), (3, 1), (7, 1), (47, 1), (528289, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 1042842487 (1042842487 - 1) 1042842486 1 (by decide +kernel)
      (certifyPower 5 1042842486 1042842487 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 1042842487
        ((1042842487 - 1) / ((2, 1) : ℕ × ℕ).1) 521421243 1042842486 (by decide +kernel)
        (certifyPower 5 521421243 1042842487 1042842486 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 1042842487
        ((1042842487 - 1) / ((3, 1) : ℕ × ℕ).1) 347614162 633859970 (by decide +kernel)
        (certifyPower 5 347614162 1042842487 633859970 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 1042842487
        ((1042842487 - 1) / ((7, 1) : ℕ × ℕ).1) 148977498 146237703 (by decide +kernel)
        (certifyPower 5 148977498 1042842487 146237703 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 1042842487
        ((1042842487 - 1) / ((47, 1) : ℕ × ℕ).1) 22188138 862052888 (by decide +kernel)
        (certifyPower 5 22188138 1042842487 862052888 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 1042842487
        ((1042842487 - 1) / ((528289, 1) : ℕ × ℕ).1) 1974 755298352 (by decide +kernel)
        (certifyPower 5 1974 1042842487 755298352 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_47
    · exact prime_528289

set_option maxRecDepth 10000 in
private theorem prime_9000000000000000001817 : Nat.Prime 9000000000000000001817 := by
  refine primeFromFactors 9000000000000000001817 5 [(2, 3), (13, 1), (17, 1), (541, 1), (9022861, 1), (1042842487, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 9000000000000000001817 (9000000000000000001817 - 1) 9000000000000000001816 1 (by decide +kernel)
      (certifyPower 5 9000000000000000001816 9000000000000000001817 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 9000000000000000001817
        ((9000000000000000001817 - 1) / ((2, 3) : ℕ × ℕ).1) 4500000000000000000908 9000000000000000001816 (by decide +kernel)
        (certifyPower 5 4500000000000000000908 9000000000000000001817 9000000000000000001816 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 9000000000000000001817
        ((9000000000000000001817 - 1) / ((13, 1) : ℕ × ℕ).1) 692307692307692307832 6121924166290619794549 (by decide +kernel)
        (certifyPower 5 692307692307692307832 9000000000000000001817 6121924166290619794549 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 9000000000000000001817
        ((9000000000000000001817 - 1) / ((17, 1) : ℕ × ℕ).1) 529411764705882353048 1962878551088392073486 (by decide +kernel)
        (certifyPower 5 529411764705882353048 9000000000000000001817 1962878551088392073486 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 9000000000000000001817
        ((9000000000000000001817 - 1) / ((541, 1) : ℕ × ℕ).1) 16635859519408502776 3479915796553036371773 (by decide +kernel)
        (certifyPower 5 16635859519408502776 9000000000000000001817 3479915796553036371773 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 9000000000000000001817
        ((9000000000000000001817 - 1) / ((9022861, 1) : ℕ × ℕ).1) 997466324705656 1761129643835771828699 (by decide +kernel)
        (certifyPower 5 997466324705656 9000000000000000001817 1761129643835771828699 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 9000000000000000001817
        ((9000000000000000001817 - 1) / ((1042842487, 1) : ℕ × ℕ).1) 8630258272168 4295105319601876228650 (by decide +kernel)
        (certifyPower 5 8630258272168 9000000000000000001817 4295105319601876228650 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_17
    · exact prime_541
    · exact prime_9022861
    · exact prime_1042842487

private theorem prime_89 : Nat.Prime 89 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_179 : Nat.Prime 179 := by
  refine primeFromFactors 179 2 [(2, 1), (89, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 179 (179 - 1) 178 1 (by decide +kernel)
      (certifyPower 2 178 179 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 179
        ((179 - 1) / ((2, 1) : ℕ × ℕ).1) 89 178 (by decide +kernel)
        (certifyPower 2 89 179 178 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 179
        ((179 - 1) / ((89, 1) : ℕ × ℕ).1) 2 4 (by decide +kernel)
        (certifyPower 2 2 179 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_89

set_option maxRecDepth 10000 in
private theorem prime_359 : Nat.Prime 359 := by
  refine primeFromFactors 359 7 [(2, 1), (179, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 359 (359 - 1) 358 1 (by decide +kernel)
      (certifyPower 7 358 359 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 7 359
        ((359 - 1) / ((2, 1) : ℕ × ℕ).1) 179 358 (by decide +kernel)
        (certifyPower 7 179 359 358 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 359
        ((359 - 1) / ((179, 1) : ℕ × ℕ).1) 2 49 (by decide +kernel)
        (certifyPower 7 2 359 49 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_179

set_option maxRecDepth 10000 in
private theorem prime_1009 : Nat.Prime 1009 := by
  refine primeFromFactors 1009 11 [(2, 4), (3, 2), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 11 1009 (1009 - 1) 1008 1 (by decide +kernel)
      (certifyPower 11 1008 1009 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 11 1009
        ((1009 - 1) / ((2, 4) : ℕ × ℕ).1) 504 1008 (by decide +kernel)
        (certifyPower 11 504 1009 1008 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1009
        ((1009 - 1) / ((3, 2) : ℕ × ℕ).1) 336 374 (by decide +kernel)
        (certifyPower 11 336 1009 374 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1009
        ((1009 - 1) / ((7, 1) : ℕ × ℕ).1) 144 935 (by decide +kernel)
        (certifyPower 11 144 1009 935 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_127 : Nat.Prime 127 := by
  refine primeFromFactors 127 3 [(2, 1), (3, 2), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 127 (127 - 1) 126 1 (by decide +kernel)
      (certifyPower 3 126 127 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 127
        ((127 - 1) / ((2, 1) : ℕ × ℕ).1) 63 126 (by decide +kernel)
        (certifyPower 3 63 127 126 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 127
        ((127 - 1) / ((3, 2) : ℕ × ℕ).1) 42 107 (by decide +kernel)
        (certifyPower 3 42 127 107 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 127
        ((127 - 1) / ((7, 1) : ℕ × ℕ).1) 18 4 (by decide +kernel)
        (certifyPower 3 18 127 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_2953 : Nat.Prime 2953 := by
  refine primeFromFactors 2953 13 [(2, 3), (3, 2), (41, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 13 2953 (2953 - 1) 2952 1 (by decide +kernel)
      (certifyPower 13 2952 2953 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 13 2953
        ((2953 - 1) / ((2, 3) : ℕ × ℕ).1) 1476 2952 (by decide +kernel)
        (certifyPower 13 1476 2953 2952 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 2953
        ((2953 - 1) / ((3, 2) : ℕ × ℕ).1) 984 800 (by decide +kernel)
        (certifyPower 13 984 2953 800 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 2953
        ((2953 - 1) / ((41, 1) : ℕ × ℕ).1) 72 1369 (by decide +kernel)
        (certifyPower 13 72 2953 1369 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_1787 : Nat.Prime 1787 := by
  refine primeFromFactors 1787 2 [(2, 1), (19, 1), (47, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 1787 (1787 - 1) 1786 1 (by decide +kernel)
      (certifyPower 2 1786 1787 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 1787
        ((1787 - 1) / ((2, 1) : ℕ × ℕ).1) 893 1786 (by decide +kernel)
        (certifyPower 2 893 1787 1786 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1787
        ((1787 - 1) / ((19, 1) : ℕ × ℕ).1) 94 1159 (by decide +kernel)
        (certifyPower 2 94 1787 1159 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1787
        ((1787 - 1) / ((47, 1) : ℕ × ℕ).1) 38 1532 (by decide +kernel)
        (certifyPower 2 38 1787 1532 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_47

set_option maxRecDepth 10000 in
private theorem prime_219082627 : Nat.Prime 219082627 := by
  refine primeFromFactors 219082627 5 [(2, 1), (3, 2), (7, 2), (139, 1), (1787, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 219082627 (219082627 - 1) 219082626 1 (by decide +kernel)
      (certifyPower 5 219082626 219082627 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 219082627
        ((219082627 - 1) / ((2, 1) : ℕ × ℕ).1) 109541313 219082626 (by decide +kernel)
        (certifyPower 5 109541313 219082627 219082626 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 219082627
        ((219082627 - 1) / ((3, 2) : ℕ × ℕ).1) 73027542 27343668 (by decide +kernel)
        (certifyPower 5 73027542 219082627 27343668 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 219082627
        ((219082627 - 1) / ((7, 2) : ℕ × ℕ).1) 31297518 174857011 (by decide +kernel)
        (certifyPower 5 31297518 219082627 174857011 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 219082627
        ((219082627 - 1) / ((139, 1) : ℕ × ℕ).1) 1576134 186833530 (by decide +kernel)
        (certifyPower 5 1576134 219082627 186833530 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 219082627
        ((219082627 - 1) / ((1787, 1) : ℕ × ℕ).1) 122598 132865200 (by decide +kernel)
        (certifyPower 5 122598 219082627 132865200 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_139
    · exact prime_1787

set_option maxRecDepth 10000 in
private theorem prime_31057529587473187 : Nat.Prime 31057529587473187 := by
  refine primeFromFactors 31057529587473187 7 [(2, 1), (3, 3), (7, 1), (127, 1), (2953, 1), (219082627, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 31057529587473187 (31057529587473187 - 1) 31057529587473186 1 (by decide +kernel)
      (certifyPower 7 31057529587473186 31057529587473187 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 31057529587473187
        ((31057529587473187 - 1) / ((2, 1) : ℕ × ℕ).1) 15528764793736593 31057529587473186 (by decide +kernel)
        (certifyPower 7 15528764793736593 31057529587473187 31057529587473186 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 31057529587473187
        ((31057529587473187 - 1) / ((3, 3) : ℕ × ℕ).1) 10352509862491062 5318300158551067 (by decide +kernel)
        (certifyPower 7 10352509862491062 31057529587473187 5318300158551067 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 31057529587473187
        ((31057529587473187 - 1) / ((7, 1) : ℕ × ℕ).1) 4436789941067598 29046776193344251 (by decide +kernel)
        (certifyPower 7 4436789941067598 31057529587473187 29046776193344251 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 31057529587473187
        ((31057529587473187 - 1) / ((127, 1) : ℕ × ℕ).1) 244547477066718 30329897867858995 (by decide +kernel)
        (certifyPower 7 244547477066718 31057529587473187 30329897867858995 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 31057529587473187
        ((31057529587473187 - 1) / ((2953, 1) : ℕ × ℕ).1) 10517280591762 1081143428559790 (by decide +kernel)
        (certifyPower 7 10517280591762 31057529587473187 1081143428559790 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 31057529587473187
        ((31057529587473187 - 1) / ((219082627, 1) : ℕ × ℕ).1) 141761718 13228435677253134 (by decide +kernel)
        (certifyPower 7 141761718 31057529587473187 13228435677253134 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_127
    · exact prime_2953
    · exact prime_219082627

set_option maxRecDepth 10000 in
private theorem prime_90000000000000000001577 : Nat.Prime 90000000000000000001577 := by
  refine primeFromFactors 90000000000000000001577 3 [(2, 3), (359, 1), (1009, 1), (31057529587473187, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 90000000000000000001577 (90000000000000000001577 - 1) 90000000000000000001576 1 (by decide +kernel)
      (certifyPower 3 90000000000000000001576 90000000000000000001577 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 90000000000000000001577
        ((90000000000000000001577 - 1) / ((2, 3) : ℕ × ℕ).1) 45000000000000000000788 90000000000000000001576 (by decide +kernel)
        (certifyPower 3 45000000000000000000788 90000000000000000001577 90000000000000000001576 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 90000000000000000001577
        ((90000000000000000001577 - 1) / ((359, 1) : ℕ × ℕ).1) 250696378830083565464 40166448306237016760063 (by decide +kernel)
        (certifyPower 3 250696378830083565464 90000000000000000001577 40166448306237016760063 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 90000000000000000001577
        ((90000000000000000001577 - 1) / ((1009, 1) : ℕ × ℕ).1) 89197224975222993064 88106006876176767770839 (by decide +kernel)
        (certifyPower 3 89197224975222993064 90000000000000000001577 88106006876176767770839 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 90000000000000000001577
        ((90000000000000000001577 - 1) / ((31057529587473187, 1) : ℕ × ℕ).1) 2897848 77512867415772077722983 (by decide +kernel)
        (certifyPower 3 2897848 90000000000000000001577 77512867415772077722983 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_359
    · exact prime_1009
    · exact prime_31057529587473187

set_option maxRecDepth 10000 in
private theorem prime_6451 : Nat.Prime 6451 := by
  refine primeFromFactors 6451 3 [(2, 1), (3, 1), (5, 2), (43, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 6451 (6451 - 1) 6450 1 (by decide +kernel)
      (certifyPower 3 6450 6451 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 6451
        ((6451 - 1) / ((2, 1) : ℕ × ℕ).1) 3225 6450 (by decide +kernel)
        (certifyPower 3 3225 6451 6450 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 6451
        ((6451 - 1) / ((3, 1) : ℕ × ℕ).1) 2150 212 (by decide +kernel)
        (certifyPower 3 2150 6451 212 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 6451
        ((6451 - 1) / ((5, 2) : ℕ × ℕ).1) 1290 1968 (by decide +kernel)
        (certifyPower 3 1290 6451 1968 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 6451
        ((6451 - 1) / ((43, 1) : ℕ × ℕ).1) 150 5691 (by decide +kernel)
        (certifyPower 3 150 6451 5691 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_1013 : Nat.Prime 1013 := by
  refine primeFromFactors 1013 3 [(2, 2), (11, 1), (23, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 1013 (1013 - 1) 1012 1 (by decide +kernel)
      (certifyPower 3 1012 1013 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 1013
        ((1013 - 1) / ((2, 2) : ℕ × ℕ).1) 506 1012 (by decide +kernel)
        (certifyPower 3 506 1013 1012 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1013
        ((1013 - 1) / ((11, 1) : ℕ × ℕ).1) 92 122 (by decide +kernel)
        (certifyPower 3 92 1013 122 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1013
        ((1013 - 1) / ((23, 1) : ℕ × ℕ).1) 44 586 (by decide +kernel)
        (certifyPower 3 44 1013 586 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_6079 : Nat.Prime 6079 := by
  refine primeFromFactors 6079 17 [(2, 1), (3, 1), (1013, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 17 6079 (6079 - 1) 6078 1 (by decide +kernel)
      (certifyPower 17 6078 6079 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 17 6079
        ((6079 - 1) / ((2, 1) : ℕ × ℕ).1) 3039 6078 (by decide +kernel)
        (certifyPower 17 3039 6079 6078 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 6079
        ((6079 - 1) / ((3, 1) : ℕ × ℕ).1) 2026 1553 (by decide +kernel)
        (certifyPower 17 2026 6079 1553 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 6079
        ((6079 - 1) / ((1013, 1) : ℕ × ℕ).1) 6 3939 (by decide +kernel)
        (certifyPower 17 6 6079 3939 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1013

set_option maxRecDepth 10000 in
private theorem prime_5069887 : Nat.Prime 5069887 := by
  refine primeFromFactors 5069887 6 [(2, 1), (3, 1), (139, 1), (6079, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 5069887 (5069887 - 1) 5069886 1 (by decide +kernel)
      (certifyPower 6 5069886 5069887 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 5069887
        ((5069887 - 1) / ((2, 1) : ℕ × ℕ).1) 2534943 5069886 (by decide +kernel)
        (certifyPower 6 2534943 5069887 5069886 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 5069887
        ((5069887 - 1) / ((3, 1) : ℕ × ℕ).1) 1689962 2124982 (by decide +kernel)
        (certifyPower 6 1689962 5069887 2124982 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 5069887
        ((5069887 - 1) / ((139, 1) : ℕ × ℕ).1) 36474 1496037 (by decide +kernel)
        (certifyPower 6 36474 5069887 1496037 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 5069887
        ((5069887 - 1) / ((6079, 1) : ℕ × ℕ).1) 834 521758 (by decide +kernel)
        (certifyPower 6 834 5069887 521758 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_139
    · exact prime_6079

set_option maxRecDepth 10000 in
private theorem prime_659 : Nat.Prime 659 := by
  refine primeFromFactors 659 2 [(2, 1), (7, 1), (47, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 659 (659 - 1) 658 1 (by decide +kernel)
      (certifyPower 2 658 659 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 659
        ((659 - 1) / ((2, 1) : ℕ × ℕ).1) 329 658 (by decide +kernel)
        (certifyPower 2 329 659 658 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 659
        ((659 - 1) / ((7, 1) : ℕ × ℕ).1) 94 307 (by decide +kernel)
        (certifyPower 2 94 659 307 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 659
        ((659 - 1) / ((47, 1) : ℕ × ℕ).1) 14 568 (by decide +kernel)
        (certifyPower 2 14 659 568 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_47

set_option maxRecDepth 10000 in
private theorem prime_1319 : Nat.Prime 1319 := by
  refine primeFromFactors 1319 13 [(2, 1), (659, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 13 1319 (1319 - 1) 1318 1 (by decide +kernel)
      (certifyPower 13 1318 1319 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 13 1319
        ((1319 - 1) / ((2, 1) : ℕ × ℕ).1) 659 1318 (by decide +kernel)
        (certifyPower 13 659 1319 1318 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 1319
        ((1319 - 1) / ((659, 1) : ℕ × ℕ).1) 2 169 (by decide +kernel)
        (certifyPower 13 2 1319 169 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_659

set_option maxRecDepth 10000 in
private theorem prime_9167051 : Nat.Prime 9167051 := by
  refine primeFromFactors 9167051 6 [(2, 1), (5, 2), (139, 1), (1319, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 9167051 (9167051 - 1) 9167050 1 (by decide +kernel)
      (certifyPower 6 9167050 9167051 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 9167051
        ((9167051 - 1) / ((2, 1) : ℕ × ℕ).1) 4583525 9167050 (by decide +kernel)
        (certifyPower 6 4583525 9167051 9167050 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 9167051
        ((9167051 - 1) / ((5, 2) : ℕ × ℕ).1) 1833410 8905023 (by decide +kernel)
        (certifyPower 6 1833410 9167051 8905023 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 9167051
        ((9167051 - 1) / ((139, 1) : ℕ × ℕ).1) 65950 3283734 (by decide +kernel)
        (certifyPower 6 65950 9167051 3283734 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 9167051
        ((9167051 - 1) / ((1319, 1) : ℕ × ℕ).1) 6950 6357213 (by decide +kernel)
        (certifyPower 6 6950 9167051 6357213 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_139
    · exact prime_1319

set_option maxRecDepth 10000 in
private theorem prime_3439752546731 : Nat.Prime 3439752546731 := by
  refine primeFromFactors 3439752546731 2 [(2, 1), (5, 1), (157, 1), (239, 1), (9167051, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 3439752546731 (3439752546731 - 1) 3439752546730 1 (by decide +kernel)
      (certifyPower 2 3439752546730 3439752546731 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 3439752546731
        ((3439752546731 - 1) / ((2, 1) : ℕ × ℕ).1) 1719876273365 3439752546730 (by decide +kernel)
        (certifyPower 2 1719876273365 3439752546731 3439752546730 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3439752546731
        ((3439752546731 - 1) / ((5, 1) : ℕ × ℕ).1) 687950509346 3230709064737 (by decide +kernel)
        (certifyPower 2 687950509346 3439752546731 3230709064737 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3439752546731
        ((3439752546731 - 1) / ((157, 1) : ℕ × ℕ).1) 21909251890 807970958697 (by decide +kernel)
        (certifyPower 2 21909251890 3439752546731 807970958697 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3439752546731
        ((3439752546731 - 1) / ((239, 1) : ℕ × ℕ).1) 14392270070 3290969373090 (by decide +kernel)
        (certifyPower 2 14392270070 3439752546731 3290969373090 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3439752546731
        ((3439752546731 - 1) / ((9167051, 1) : ℕ × ℕ).1) 375230 2357657058813 (by decide +kernel)
        (certifyPower 2 375230 3439752546731 2357657058813 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_157
    · exact prime_239
    · exact prime_9167051

set_option maxRecDepth 10000 in
private theorem prime_900000000000000000000377 : Nat.Prime 900000000000000000000377 := by
  refine primeFromFactors 900000000000000000000377 3 [(2, 3), (6451, 1), (5069887, 1), (3439752546731, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 900000000000000000000377 (900000000000000000000377 - 1) 900000000000000000000376 1 (by decide +kernel)
      (certifyPower 3 900000000000000000000376 900000000000000000000377 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 900000000000000000000377
        ((900000000000000000000377 - 1) / ((2, 3) : ℕ × ℕ).1) 450000000000000000000188 900000000000000000000376 (by decide +kernel)
        (certifyPower 3 450000000000000000000188 900000000000000000000377 900000000000000000000376 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 900000000000000000000377
        ((900000000000000000000377 - 1) / ((6451, 1) : ℕ × ℕ).1) 139513253759107115176 308036329204811779905687 (by decide +kernel)
        (certifyPower 3 139513253759107115176 900000000000000000000377 308036329204811779905687 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 900000000000000000000377
        ((900000000000000000000377 - 1) / ((5069887, 1) : ℕ × ℕ).1) 177518749431693448 467669258481717562608280 (by decide +kernel)
        (certifyPower 3 177518749431693448 900000000000000000000377 467669258481717562608280 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 900000000000000000000377
        ((900000000000000000000377 - 1) / ((3439752546731, 1) : ℕ × ℕ).1) 261646728296 634266900433630922796977 (by decide +kernel)
        (certifyPower 3 261646728296 900000000000000000000377 634266900433630922796977 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_6451
    · exact prime_5069887
    · exact prime_3439752546731

set_option maxRecDepth 10000 in
private theorem prime_647 : Nat.Prime 647 := by
  refine primeFromFactors 647 5 [(2, 1), (17, 1), (19, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 647 (647 - 1) 646 1 (by decide +kernel)
      (certifyPower 5 646 647 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 647
        ((647 - 1) / ((2, 1) : ℕ × ℕ).1) 323 646 (by decide +kernel)
        (certifyPower 5 323 647 646 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 647
        ((647 - 1) / ((17, 1) : ℕ × ℕ).1) 38 300 (by decide +kernel)
        (certifyPower 5 38 647 300 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 647
        ((647 - 1) / ((19, 1) : ℕ × ℕ).1) 34 104 (by decide +kernel)
        (certifyPower 5 34 647 104 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_1123 : Nat.Prime 1123 := by
  refine primeFromFactors 1123 2 [(2, 1), (3, 1), (11, 1), (17, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 1123 (1123 - 1) 1122 1 (by decide +kernel)
      (certifyPower 2 1122 1123 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 1123
        ((1123 - 1) / ((2, 1) : ℕ × ℕ).1) 561 1122 (by decide +kernel)
        (certifyPower 2 561 1123 1122 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1123
        ((1123 - 1) / ((3, 1) : ℕ × ℕ).1) 374 33 (by decide +kernel)
        (certifyPower 2 374 1123 33 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1123
        ((1123 - 1) / ((11, 1) : ℕ × ℕ).1) 102 848 (by decide +kernel)
        (certifyPower 2 102 1123 848 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1123
        ((1123 - 1) / ((17, 1) : ℕ × ℕ).1) 66 613 (by decide +kernel)
        (certifyPower 2 66 1123 613 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_422249 : Nat.Prime 422249 := by
  refine primeFromFactors 422249 3 [(2, 3), (47, 1), (1123, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 422249 (422249 - 1) 422248 1 (by decide +kernel)
      (certifyPower 3 422248 422249 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 422249
        ((422249 - 1) / ((2, 3) : ℕ × ℕ).1) 211124 422248 (by decide +kernel)
        (certifyPower 3 211124 422249 422248 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 422249
        ((422249 - 1) / ((47, 1) : ℕ × ℕ).1) 8984 98797 (by decide +kernel)
        (certifyPower 3 8984 422249 98797 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 422249
        ((422249 - 1) / ((1123, 1) : ℕ × ℕ).1) 376 390580 (by decide +kernel)
        (certifyPower 3 376 422249 390580 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_47
    · exact prime_1123

set_option maxRecDepth 10000 in
private theorem prime_844499 : Nat.Prime 844499 := by
  refine primeFromFactors 844499 2 [(2, 1), (422249, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 844499 (844499 - 1) 844498 1 (by decide +kernel)
      (certifyPower 2 844498 844499 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 844499
        ((844499 - 1) / ((2, 1) : ℕ × ℕ).1) 422249 844498 (by decide +kernel)
        (certifyPower 2 422249 844499 844498 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 844499
        ((844499 - 1) / ((422249, 1) : ℕ × ℕ).1) 2 4 (by decide +kernel)
        (certifyPower 2 2 844499 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_422249

private theorem prime_71 : Nat.Prime 71 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_5821 : Nat.Prime 5821 := by
  refine primeFromFactors 5821 6 [(2, 2), (3, 1), (5, 1), (97, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 5821 (5821 - 1) 5820 1 (by decide +kernel)
      (certifyPower 6 5820 5821 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 5821
        ((5821 - 1) / ((2, 2) : ℕ × ℕ).1) 2910 5820 (by decide +kernel)
        (certifyPower 6 2910 5821 5820 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 5821
        ((5821 - 1) / ((3, 1) : ℕ × ℕ).1) 1940 2148 (by decide +kernel)
        (certifyPower 6 1940 5821 2148 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 5821
        ((5821 - 1) / ((5, 1) : ℕ × ℕ).1) 1164 226 (by decide +kernel)
        (certifyPower 6 1164 5821 226 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 5821
        ((5821 - 1) / ((97, 1) : ℕ × ℕ).1) 60 2469 (by decide +kernel)
        (certifyPower 6 60 5821 2469 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_97

set_option maxRecDepth 10000 in
private theorem prime_826583 : Nat.Prime 826583 := by
  refine primeFromFactors 826583 5 [(2, 1), (71, 1), (5821, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 826583 (826583 - 1) 826582 1 (by decide +kernel)
      (certifyPower 5 826582 826583 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 826583
        ((826583 - 1) / ((2, 1) : ℕ × ℕ).1) 413291 826582 (by decide +kernel)
        (certifyPower 5 413291 826583 826582 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 826583
        ((826583 - 1) / ((71, 1) : ℕ × ℕ).1) 11642 784869 (by decide +kernel)
        (certifyPower 5 11642 826583 784869 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 826583
        ((826583 - 1) / ((5821, 1) : ℕ × ℕ).1) 142 175775 (by decide +kernel)
        (certifyPower 5 142 826583 175775 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_71
    · exact prime_5821

set_option maxRecDepth 10000 in
private theorem prime_1653167 : Nat.Prime 1653167 := by
  refine primeFromFactors 1653167 5 [(2, 1), (826583, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 1653167 (1653167 - 1) 1653166 1 (by decide +kernel)
      (certifyPower 5 1653166 1653167 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 5 1653167
        ((1653167 - 1) / ((2, 1) : ℕ × ℕ).1) 826583 1653166 (by decide +kernel)
        (certifyPower 5 826583 1653167 1653166 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 1653167
        ((1653167 - 1) / ((826583, 1) : ℕ × ℕ).1) 2 25 (by decide +kernel)
        (certifyPower 5 2 1653167 25 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_826583

private theorem prime_83 : Nat.Prime 83 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_9463 : Nat.Prime 9463 := by
  refine primeFromFactors 9463 3 [(2, 1), (3, 1), (19, 1), (83, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 9463 (9463 - 1) 9462 1 (by decide +kernel)
      (certifyPower 3 9462 9463 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 9463
        ((9463 - 1) / ((2, 1) : ℕ × ℕ).1) 4731 9462 (by decide +kernel)
        (certifyPower 3 4731 9463 9462 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 9463
        ((9463 - 1) / ((3, 1) : ℕ × ℕ).1) 3154 607 (by decide +kernel)
        (certifyPower 3 3154 9463 607 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 9463
        ((9463 - 1) / ((19, 1) : ℕ × ℕ).1) 498 682 (by decide +kernel)
        (certifyPower 3 498 9463 682 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 9463
        ((9463 - 1) / ((83, 1) : ℕ × ℕ).1) 114 8732 (by decide +kernel)
        (certifyPower 3 114 9463 8732 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_83

set_option maxRecDepth 10000 in
private theorem prime_321743 : Nat.Prime 321743 := by
  refine primeFromFactors 321743 5 [(2, 1), (17, 1), (9463, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 321743 (321743 - 1) 321742 1 (by decide +kernel)
      (certifyPower 5 321742 321743 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 321743
        ((321743 - 1) / ((2, 1) : ℕ × ℕ).1) 160871 321742 (by decide +kernel)
        (certifyPower 5 160871 321743 321742 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 321743
        ((321743 - 1) / ((17, 1) : ℕ × ℕ).1) 18926 217767 (by decide +kernel)
        (certifyPower 5 18926 321743 217767 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 321743
        ((321743 - 1) / ((9463, 1) : ℕ × ℕ).1) 34 101562 (by decide +kernel)
        (certifyPower 5 34 321743 101562 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_9463

set_option maxRecDepth 10000 in
private theorem prime_4504403 : Nat.Prime 4504403 := by
  refine primeFromFactors 4504403 2 [(2, 1), (7, 1), (321743, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 4504403 (4504403 - 1) 4504402 1 (by decide +kernel)
      (certifyPower 2 4504402 4504403 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 4504403
        ((4504403 - 1) / ((2, 1) : ℕ × ℕ).1) 2252201 4504402 (by decide +kernel)
        (certifyPower 2 2252201 4504403 4504402 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 4504403
        ((4504403 - 1) / ((7, 1) : ℕ × ℕ).1) 643486 3937471 (by decide +kernel)
        (certifyPower 2 643486 4504403 3937471 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 4504403
        ((4504403 - 1) / ((321743, 1) : ℕ × ℕ).1) 14 16384 (by decide +kernel)
        (certifyPower 2 14 4504403 16384 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_321743

set_option maxRecDepth 10000 in
private theorem prime_9000000000000000000001637 : Nat.Prime 9000000000000000000001637 := by
  refine primeFromFactors 9000000000000000000001637 2 [(2, 2), (7, 1), (79, 1), (647, 1), (844499, 1), (1653167, 1), (4504403, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 9000000000000000000001637 (9000000000000000000001637 - 1) 9000000000000000000001636 1 (by decide +kernel)
      (certifyPower 2 9000000000000000000001636 9000000000000000000001637 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 9000000000000000000001637
        ((9000000000000000000001637 - 1) / ((2, 2) : ℕ × ℕ).1) 4500000000000000000000818 9000000000000000000001636 (by decide +kernel)
        (certifyPower 2 4500000000000000000000818 9000000000000000000001637 9000000000000000000001636 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000000000000000000001637
        ((9000000000000000000001637 - 1) / ((7, 1) : ℕ × ℕ).1) 1285714285714285714285948 3532879920219960484112390 (by decide +kernel)
        (certifyPower 2 1285714285714285714285948 9000000000000000000001637 3532879920219960484112390 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000000000000000000001637
        ((9000000000000000000001637 - 1) / ((79, 1) : ℕ × ℕ).1) 113924050632911392405084 5840059673602428488612533 (by decide +kernel)
        (certifyPower 2 113924050632911392405084 9000000000000000000001637 5840059673602428488612533 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000000000000000000001637
        ((9000000000000000000001637 - 1) / ((647, 1) : ℕ × ℕ).1) 13910355486862442040188 4302009644468131072398670 (by decide +kernel)
        (certifyPower 2 13910355486862442040188 9000000000000000000001637 4302009644468131072398670 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000000000000000000001637
        ((9000000000000000000001637 - 1) / ((844499, 1) : ℕ × ℕ).1) 10657206225229396364 4545659230600695059838967 (by decide +kernel)
        (certifyPower 2 10657206225229396364 9000000000000000000001637 4545659230600695059838967 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000000000000000000001637
        ((9000000000000000000001637 - 1) / ((1653167, 1) : ℕ × ℕ).1) 5444096089505778908 2777129592140746905926749 (by decide +kernel)
        (certifyPower 2 5444096089505778908 9000000000000000000001637 2777129592140746905926749 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9000000000000000000001637
        ((9000000000000000000001637 - 1) / ((4504403, 1) : ℕ × ℕ).1) 1998045023946569612 6529046949814667119132896 (by decide +kernel)
        (certifyPower 2 1998045023946569612 9000000000000000000001637 6529046949814667119132896 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_79
    · exact prime_647
    · exact prime_844499
    · exact prime_1653167
    · exact prime_4504403

set_option maxRecDepth 10000 in
private theorem prime_50287 : Nat.Prime 50287 := by
  refine primeFromFactors 50287 3 [(2, 1), (3, 1), (17, 2), (29, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 50287 (50287 - 1) 50286 1 (by decide +kernel)
      (certifyPower 3 50286 50287 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 50287
        ((50287 - 1) / ((2, 1) : ℕ × ℕ).1) 25143 50286 (by decide +kernel)
        (certifyPower 3 25143 50287 50286 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 50287
        ((50287 - 1) / ((3, 1) : ℕ × ℕ).1) 16762 36999 (by decide +kernel)
        (certifyPower 3 16762 50287 36999 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 50287
        ((50287 - 1) / ((17, 2) : ℕ × ℕ).1) 2958 44868 (by decide +kernel)
        (certifyPower 3 2958 50287 44868 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 50287
        ((50287 - 1) / ((29, 1) : ℕ × ℕ).1) 1734 41013 (by decide +kernel)
        (certifyPower 3 1734 50287 41013 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_3520091 : Nat.Prime 3520091 := by
  refine primeFromFactors 3520091 7 [(2, 1), (5, 1), (7, 1), (50287, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 3520091 (3520091 - 1) 3520090 1 (by decide +kernel)
      (certifyPower 7 3520090 3520091 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 3520091
        ((3520091 - 1) / ((2, 1) : ℕ × ℕ).1) 1760045 3520090 (by decide +kernel)
        (certifyPower 7 1760045 3520091 3520090 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 3520091
        ((3520091 - 1) / ((5, 1) : ℕ × ℕ).1) 704018 1199148 (by decide +kernel)
        (certifyPower 7 704018 3520091 1199148 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 3520091
        ((3520091 - 1) / ((7, 1) : ℕ × ℕ).1) 502870 3197208 (by decide +kernel)
        (certifyPower 7 502870 3520091 3197208 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 3520091
        ((3520091 - 1) / ((50287, 1) : ℕ × ℕ).1) 70 1551437 (by decide +kernel)
        (certifyPower 7 70 3520091 1551437 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_50287

set_option maxRecDepth 10000 in
private theorem prime_28160729 : Nat.Prime 28160729 := by
  refine primeFromFactors 28160729 3 [(2, 3), (3520091, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 28160729 (28160729 - 1) 28160728 1 (by decide +kernel)
      (certifyPower 3 28160728 28160729 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 28160729
        ((28160729 - 1) / ((2, 3) : ℕ × ℕ).1) 14080364 28160728 (by decide +kernel)
        (certifyPower 3 14080364 28160729 28160728 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 28160729
        ((28160729 - 1) / ((3520091, 1) : ℕ × ℕ).1) 8 6561 (by decide +kernel)
        (certifyPower 3 8 28160729 6561 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_3520091

set_option maxRecDepth 10000 in
private theorem prime_337928749 : Nat.Prime 337928749 := by
  refine primeFromFactors 337928749 2 [(2, 2), (3, 1), (28160729, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 337928749 (337928749 - 1) 337928748 1 (by decide +kernel)
      (certifyPower 2 337928748 337928749 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 337928749
        ((337928749 - 1) / ((2, 2) : ℕ × ℕ).1) 168964374 337928748 (by decide +kernel)
        (certifyPower 2 168964374 337928749 337928748 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 337928749
        ((337928749 - 1) / ((3, 1) : ℕ × ℕ).1) 112642916 182900648 (by decide +kernel)
        (certifyPower 2 112642916 337928749 182900648 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 337928749
        ((337928749 - 1) / ((28160729, 1) : ℕ × ℕ).1) 12 4096 (by decide +kernel)
        (certifyPower 2 12 337928749 4096 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_28160729

set_option maxRecDepth 10000 in
private theorem prime_526492990943 : Nat.Prime 526492990943 := by
  refine primeFromFactors 526492990943 10 [(2, 1), (19, 1), (41, 1), (337928749, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 10 526492990943 (526492990943 - 1) 526492990942 1 (by decide +kernel)
      (certifyPower 10 526492990942 526492990943 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 10 526492990943
        ((526492990943 - 1) / ((2, 1) : ℕ × ℕ).1) 263246495471 526492990942 (by decide +kernel)
        (certifyPower 10 263246495471 526492990943 526492990942 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 526492990943
        ((526492990943 - 1) / ((19, 1) : ℕ × ℕ).1) 27710157418 464485046584 (by decide +kernel)
        (certifyPower 10 27710157418 526492990943 464485046584 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 526492990943
        ((526492990943 - 1) / ((41, 1) : ℕ × ℕ).1) 12841292462 376593916464 (by decide +kernel)
        (certifyPower 10 12841292462 526492990943 376593916464 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 526492990943
        ((526492990943 - 1) / ((337928749, 1) : ℕ × ℕ).1) 1558 302132638298 (by decide +kernel)
        (certifyPower 10 1558 526492990943 302132638298 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_41
    · exact prime_337928749

set_option maxRecDepth 10000 in
private theorem prime_443 : Nat.Prime 443 := by
  refine primeFromFactors 443 2 [(2, 1), (13, 1), (17, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 443 (443 - 1) 442 1 (by decide +kernel)
      (certifyPower 2 442 443 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 443
        ((443 - 1) / ((2, 1) : ℕ × ℕ).1) 221 442 (by decide +kernel)
        (certifyPower 2 221 443 442 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 443
        ((443 - 1) / ((13, 1) : ℕ × ℕ).1) 34 35 (by decide +kernel)
        (certifyPower 2 34 443 35 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 443
        ((443 - 1) / ((17, 1) : ℕ × ℕ).1) 26 123 (by decide +kernel)
        (certifyPower 2 26 443 123 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_337 : Nat.Prime 337 := by
  refine primeFromFactors 337 10 [(2, 4), (3, 1), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 10 337 (337 - 1) 336 1 (by decide +kernel)
      (certifyPower 10 336 337 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 10 337
        ((337 - 1) / ((2, 4) : ℕ × ℕ).1) 168 336 (by decide +kernel)
        (certifyPower 10 168 337 336 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 337
        ((337 - 1) / ((3, 1) : ℕ × ℕ).1) 112 128 (by decide +kernel)
        (certifyPower 10 112 337 128 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 337
        ((337 - 1) / ((7, 1) : ℕ × ℕ).1) 48 175 (by decide +kernel)
        (certifyPower 10 48 337 175 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_431 : Nat.Prime 431 := by
  refine primeFromFactors 431 7 [(2, 1), (5, 1), (43, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 431 (431 - 1) 430 1 (by decide +kernel)
      (certifyPower 7 430 431 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 431
        ((431 - 1) / ((2, 1) : ℕ × ℕ).1) 215 430 (by decide +kernel)
        (certifyPower 7 215 431 430 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 431
        ((431 - 1) / ((5, 1) : ℕ × ℕ).1) 86 95 (by decide +kernel)
        (certifyPower 7 86 431 95 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 431
        ((431 - 1) / ((43, 1) : ℕ × ℕ).1) 10 4 (by decide +kernel)
        (certifyPower 7 10 431 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_863 : Nat.Prime 863 := by
  refine primeFromFactors 863 5 [(2, 1), (431, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 863 (863 - 1) 862 1 (by decide +kernel)
      (certifyPower 5 862 863 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 5 863
        ((863 - 1) / ((2, 1) : ℕ × ℕ).1) 431 862 (by decide +kernel)
        (certifyPower 5 431 863 862 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 863
        ((863 - 1) / ((431, 1) : ℕ × ℕ).1) 2 25 (by decide +kernel)
        (certifyPower 5 2 863 25 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_431

set_option maxRecDepth 10000 in
private theorem prime_14541551 : Nat.Prime 14541551 := by
  refine primeFromFactors 14541551 17 [(2, 1), (5, 2), (337, 1), (863, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 17 14541551 (14541551 - 1) 14541550 1 (by decide +kernel)
      (certifyPower 17 14541550 14541551 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 17 14541551
        ((14541551 - 1) / ((2, 1) : ℕ × ℕ).1) 7270775 14541550 (by decide +kernel)
        (certifyPower 17 7270775 14541551 14541550 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 14541551
        ((14541551 - 1) / ((5, 2) : ℕ × ℕ).1) 2908310 13797782 (by decide +kernel)
        (certifyPower 17 2908310 14541551 13797782 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 14541551
        ((14541551 - 1) / ((337, 1) : ℕ × ℕ).1) 43150 7932968 (by decide +kernel)
        (certifyPower 17 43150 14541551 7932968 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 14541551
        ((14541551 - 1) / ((863, 1) : ℕ × ℕ).1) 16850 3986005 (by decide +kernel)
        (certifyPower 17 16850 14541551 3986005 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_337
    · exact prime_863

set_option maxRecDepth 10000 in
private theorem prime_42735611654963 : Nat.Prime 42735611654963 := by
  refine primeFromFactors 42735611654963 2 [(2, 1), (31, 1), (107, 1), (443, 1), (14541551, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 42735611654963 (42735611654963 - 1) 42735611654962 1 (by decide +kernel)
      (certifyPower 2 42735611654962 42735611654963 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 42735611654963
        ((42735611654963 - 1) / ((2, 1) : ℕ × ℕ).1) 21367805827481 42735611654962 (by decide +kernel)
        (certifyPower 2 21367805827481 42735611654963 42735611654962 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 42735611654963
        ((42735611654963 - 1) / ((31, 1) : ℕ × ℕ).1) 1378568117902 11163589385475 (by decide +kernel)
        (certifyPower 2 1378568117902 42735611654963 11163589385475 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 42735611654963
        ((42735611654963 - 1) / ((107, 1) : ℕ × ℕ).1) 399398239766 22152025895333 (by decide +kernel)
        (certifyPower 2 399398239766 42735611654963 22152025895333 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 42735611654963
        ((42735611654963 - 1) / ((443, 1) : ℕ × ℕ).1) 96468649334 8442849288965 (by decide +kernel)
        (certifyPower 2 96468649334 42735611654963 8442849288965 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 42735611654963
        ((42735611654963 - 1) / ((14541551, 1) : ℕ × ℕ).1) 2938862 27511212904118 (by decide +kernel)
        (certifyPower 2 2938862 42735611654963 27511212904118 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_107
    · exact prime_443
    · exact prime_14541551

set_option maxRecDepth 10000 in
private theorem prime_90000000000000000000000437 : Nat.Prime 90000000000000000000000437 := by
  refine primeFromFactors 90000000000000000000000437 2 [(2, 2), (526492990943, 1), (42735611654963, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 90000000000000000000000437 (90000000000000000000000437 - 1) 90000000000000000000000436 1 (by decide +kernel)
      (certifyPower 2 90000000000000000000000436 90000000000000000000000437 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 90000000000000000000000437
        ((90000000000000000000000437 - 1) / ((2, 2) : ℕ × ℕ).1) 45000000000000000000000218 90000000000000000000000436 (by decide +kernel)
        (certifyPower 2 45000000000000000000000218 90000000000000000000000437 90000000000000000000000436 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 90000000000000000000000437
        ((90000000000000000000000437 - 1) / ((526492990943, 1) : ℕ × ℕ).1) 170942446619852 22654862738926313376833395 (by decide +kernel)
        (certifyPower 2 170942446619852 90000000000000000000000437 22654862738926313376833395 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 90000000000000000000000437
        ((90000000000000000000000437 - 1) / ((42735611654963, 1) : ℕ × ℕ).1) 2105971963772 17141018697651423944227568 (by decide +kernel)
        (certifyPower 2 2105971963772 90000000000000000000000437 17141018697651423944227568 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_526492990943
    · exact prime_42735611654963

set_option maxRecDepth 10000 in
private theorem prime_701 : Nat.Prime 701 := by
  refine primeFromFactors 701 2 [(2, 2), (5, 2), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 701 (701 - 1) 700 1 (by decide +kernel)
      (certifyPower 2 700 701 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 701
        ((701 - 1) / ((2, 2) : ℕ × ℕ).1) 350 700 (by decide +kernel)
        (certifyPower 2 350 701 700 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 701
        ((701 - 1) / ((5, 2) : ℕ × ℕ).1) 140 210 (by decide +kernel)
        (certifyPower 2 140 701 210 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 701
        ((701 - 1) / ((7, 1) : ℕ × ℕ).1) 100 19 (by decide +kernel)
        (certifyPower 2 100 701 19 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_54679 : Nat.Prime 54679 := by
  refine primeFromFactors 54679 7 [(2, 1), (3, 1), (13, 1), (701, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 54679 (54679 - 1) 54678 1 (by decide +kernel)
      (certifyPower 7 54678 54679 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 54679
        ((54679 - 1) / ((2, 1) : ℕ × ℕ).1) 27339 54678 (by decide +kernel)
        (certifyPower 7 27339 54679 54678 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 54679
        ((54679 - 1) / ((3, 1) : ℕ × ℕ).1) 18226 13568 (by decide +kernel)
        (certifyPower 7 18226 54679 13568 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 54679
        ((54679 - 1) / ((13, 1) : ℕ × ℕ).1) 4206 28459 (by decide +kernel)
        (certifyPower 7 4206 54679 28459 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 54679
        ((54679 - 1) / ((701, 1) : ℕ × ℕ).1) 78 51536 (by decide +kernel)
        (certifyPower 7 78 54679 51536 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_701

set_option maxRecDepth 10000 in
private theorem prime_1202939 : Nat.Prime 1202939 := by
  refine primeFromFactors 1202939 2 [(2, 1), (11, 1), (54679, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 1202939 (1202939 - 1) 1202938 1 (by decide +kernel)
      (certifyPower 2 1202938 1202939 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 1202939
        ((1202939 - 1) / ((2, 1) : ℕ × ℕ).1) 601469 1202938 (by decide +kernel)
        (certifyPower 2 601469 1202939 1202938 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1202939
        ((1202939 - 1) / ((11, 1) : ℕ × ℕ).1) 109358 45863 (by decide +kernel)
        (certifyPower 2 109358 1202939 45863 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1202939
        ((1202939 - 1) / ((54679, 1) : ℕ × ℕ).1) 22 585487 (by decide +kernel)
        (certifyPower 2 22 1202939 585487 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_54679

set_option maxRecDepth 10000 in
private theorem prime_519787 : Nat.Prime 519787 := by
  refine primeFromFactors 519787 2 [(2, 1), (3, 2), (67, 1), (431, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 519787 (519787 - 1) 519786 1 (by decide +kernel)
      (certifyPower 2 519786 519787 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 519787
        ((519787 - 1) / ((2, 1) : ℕ × ℕ).1) 259893 519786 (by decide +kernel)
        (certifyPower 2 259893 519787 519786 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 519787
        ((519787 - 1) / ((3, 2) : ℕ × ℕ).1) 173262 127508 (by decide +kernel)
        (certifyPower 2 173262 519787 127508 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 519787
        ((519787 - 1) / ((67, 1) : ℕ × ℕ).1) 7758 298552 (by decide +kernel)
        (certifyPower 2 7758 519787 298552 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 519787
        ((519787 - 1) / ((431, 1) : ℕ × ℕ).1) 1206 79079 (by decide +kernel)
        (certifyPower 2 1206 519787 79079 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_67
    · exact prime_431

set_option maxRecDepth 10000 in
private theorem prime_986593 : Nat.Prime 986593 := by
  refine primeFromFactors 986593 5 [(2, 5), (3, 1), (43, 1), (239, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 986593 (986593 - 1) 986592 1 (by decide +kernel)
      (certifyPower 5 986592 986593 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 986593
        ((986593 - 1) / ((2, 5) : ℕ × ℕ).1) 493296 986592 (by decide +kernel)
        (certifyPower 5 493296 986593 986592 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 986593
        ((986593 - 1) / ((3, 1) : ℕ × ℕ).1) 328864 368247 (by decide +kernel)
        (certifyPower 5 328864 986593 368247 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 986593
        ((986593 - 1) / ((43, 1) : ℕ × ℕ).1) 22944 164014 (by decide +kernel)
        (certifyPower 5 22944 986593 164014 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 986593
        ((986593 - 1) / ((239, 1) : ℕ × ℕ).1) 4128 496528 (by decide +kernel)
        (certifyPower 5 4128 986593 496528 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_239

set_option maxRecDepth 10000 in
private theorem prime_5919559 : Nat.Prime 5919559 := by
  refine primeFromFactors 5919559 3 [(2, 1), (3, 1), (986593, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 5919559 (5919559 - 1) 5919558 1 (by decide +kernel)
      (certifyPower 3 5919558 5919559 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 5919559
        ((5919559 - 1) / ((2, 1) : ℕ × ℕ).1) 2959779 5919558 (by decide +kernel)
        (certifyPower 3 2959779 5919559 5919558 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5919559
        ((5919559 - 1) / ((3, 1) : ℕ × ℕ).1) 1973186 2168345 (by decide +kernel)
        (certifyPower 3 1973186 5919559 2168345 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5919559
        ((5919559 - 1) / ((986593, 1) : ℕ × ℕ).1) 6 729 (by decide +kernel)
        (certifyPower 3 6 5919559 729 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_986593

set_option maxRecDepth 10000 in
private theorem prime_106552063 : Nat.Prime 106552063 := by
  refine primeFromFactors 106552063 3 [(2, 1), (3, 2), (5919559, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 106552063 (106552063 - 1) 106552062 1 (by decide +kernel)
      (certifyPower 3 106552062 106552063 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 106552063
        ((106552063 - 1) / ((2, 1) : ℕ × ℕ).1) 53276031 106552062 (by decide +kernel)
        (certifyPower 3 53276031 106552063 106552062 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 106552063
        ((106552063 - 1) / ((3, 2) : ℕ × ℕ).1) 35517354 63685512 (by decide +kernel)
        (certifyPower 3 35517354 106552063 63685512 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 106552063
        ((106552063 - 1) / ((5919559, 1) : ℕ × ℕ).1) 18 67764300 (by decide +kernel)
        (certifyPower 3 18 106552063 67764300 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5919559

set_option maxRecDepth 10000 in
private theorem prime_1661531315117431 : Nat.Prime 1661531315117431 := by
  refine primeFromFactors 1661531315117431 6 [(2, 1), (3, 1), (5, 1), (519787, 1), (106552063, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 1661531315117431 (1661531315117431 - 1) 1661531315117430 1 (by decide +kernel)
      (certifyPower 6 1661531315117430 1661531315117431 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 1661531315117431
        ((1661531315117431 - 1) / ((2, 1) : ℕ × ℕ).1) 830765657558715 1661531315117430 (by decide +kernel)
        (certifyPower 6 830765657558715 1661531315117431 1661531315117430 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 1661531315117431
        ((1661531315117431 - 1) / ((3, 1) : ℕ × ℕ).1) 553843771705810 55830756868142 (by decide +kernel)
        (certifyPower 6 553843771705810 1661531315117431 55830756868142 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 1661531315117431
        ((1661531315117431 - 1) / ((5, 1) : ℕ × ℕ).1) 332306263023486 639908474533965 (by decide +kernel)
        (certifyPower 6 332306263023486 1661531315117431 639908474533965 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 1661531315117431
        ((1661531315117431 - 1) / ((519787, 1) : ℕ × ℕ).1) 3196561890 806708766280461 (by decide +kernel)
        (certifyPower 6 3196561890 1661531315117431 806708766280461 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 1661531315117431
        ((1661531315117431 - 1) / ((106552063, 1) : ℕ × ℕ).1) 15593610 1059489808451625 (by decide +kernel)
        (certifyPower 6 15593610 1661531315117431 1059489808451625 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_519787
    · exact prime_106552063

set_option maxRecDepth 10000 in
private theorem prime_225000000000000000000001549 : Nat.Prime 225000000000000000000001549 := by
  refine primeFromFactors 225000000000000000000001549 6 [(2, 2), (3, 2), (53, 1), (59, 1), (1202939, 1), (1661531315117431, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 225000000000000000000001549 (225000000000000000000001549 - 1) 225000000000000000000001548 1 (by decide +kernel)
      (certifyPower 6 225000000000000000000001548 225000000000000000000001549 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 225000000000000000000001549
        ((225000000000000000000001549 - 1) / ((2, 2) : ℕ × ℕ).1) 112500000000000000000000774 225000000000000000000001548 (by decide +kernel)
        (certifyPower 6 112500000000000000000000774 225000000000000000000001549 225000000000000000000001548 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 225000000000000000000001549
        ((225000000000000000000001549 - 1) / ((3, 2) : ℕ × ℕ).1) 75000000000000000000000516 25938356722944294102679050 (by decide +kernel)
        (certifyPower 6 75000000000000000000000516 225000000000000000000001549 25938356722944294102679050 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 225000000000000000000001549
        ((225000000000000000000001549 - 1) / ((53, 1) : ℕ × ℕ).1) 4245283018867924528301916 188474319088939561778659956 (by decide +kernel)
        (certifyPower 6 4245283018867924528301916 225000000000000000000001549 188474319088939561778659956 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 225000000000000000000001549
        ((225000000000000000000001549 - 1) / ((59, 1) : ℕ × ℕ).1) 3813559322033898305084772 83471712595431144713800688 (by decide +kernel)
        (certifyPower 6 3813559322033898305084772 225000000000000000000001549 83471712595431144713800688 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 225000000000000000000001549
        ((225000000000000000000001549 - 1) / ((1202939, 1) : ℕ × ℕ).1) 187041903205399442532 215107719222794545783552199 (by decide +kernel)
        (certifyPower 6 187041903205399442532 225000000000000000000001549 215107719222794545783552199 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 225000000000000000000001549
        ((225000000000000000000001549 - 1) / ((1661531315117431, 1) : ℕ × ℕ).1) 135417249108 52271361865341471710946584 (by decide +kernel)
        (certifyPower 6 135417249108 225000000000000000000001549 52271361865341471710946584 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_53
    · exact prime_59
    · exact prime_1202939
    · exact prime_1661531315117431

set_option maxRecDepth 10000 in
private theorem prime_900000000000000000000006197 : Nat.Prime 900000000000000000000006197 := by
  refine primeFromFactors 900000000000000000000006197 2 [(2, 2), (225000000000000000000001549, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 900000000000000000000006197 (900000000000000000000006197 - 1) 900000000000000000000006196 1 (by decide +kernel)
      (certifyPower 2 900000000000000000000006196 900000000000000000000006197 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 900000000000000000000006197
        ((900000000000000000000006197 - 1) / ((2, 2) : ℕ × ℕ).1) 450000000000000000000003098 900000000000000000000006196 (by decide +kernel)
        (certifyPower 2 450000000000000000000003098 900000000000000000000006197 900000000000000000000006196 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 900000000000000000000006197
        ((900000000000000000000006197 - 1) / ((225000000000000000000001549, 1) : ℕ × ℕ).1) 4 16 (by decide +kernel)
        (certifyPower 2 4 900000000000000000000006197 16 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_225000000000000000000001549

set_option maxRecDepth 10000 in
private theorem prime_5171 : Nat.Prime 5171 := by
  refine primeFromFactors 5171 2 [(2, 1), (5, 1), (11, 1), (47, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 5171 (5171 - 1) 5170 1 (by decide +kernel)
      (certifyPower 2 5170 5171 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 5171
        ((5171 - 1) / ((2, 1) : ℕ × ℕ).1) 2585 5170 (by decide +kernel)
        (certifyPower 2 2585 5171 5170 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 5171
        ((5171 - 1) / ((5, 1) : ℕ × ℕ).1) 1034 4384 (by decide +kernel)
        (certifyPower 2 1034 5171 4384 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 5171
        ((5171 - 1) / ((11, 1) : ℕ × ℕ).1) 470 646 (by decide +kernel)
        (certifyPower 2 470 5171 646 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 5171
        ((5171 - 1) / ((47, 1) : ℕ × ℕ).1) 110 1254 (by decide +kernel)
        (certifyPower 2 110 5171 1254 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_47

set_option maxRecDepth 10000 in
private theorem prime_10343 : Nat.Prime 10343 := by
  refine primeFromFactors 10343 5 [(2, 1), (5171, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 10343 (10343 - 1) 10342 1 (by decide +kernel)
      (certifyPower 5 10342 10343 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 5 10343
        ((10343 - 1) / ((2, 1) : ℕ × ℕ).1) 5171 10342 (by decide +kernel)
        (certifyPower 5 5171 10343 10342 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 10343
        ((10343 - 1) / ((5171, 1) : ℕ × ℕ).1) 2 25 (by decide +kernel)
        (certifyPower 5 2 10343 25 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_5171

set_option maxRecDepth 10000 in
private theorem prime_455093 : Nat.Prime 455093 := by
  refine primeFromFactors 455093 3 [(2, 2), (11, 1), (10343, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 455093 (455093 - 1) 455092 1 (by decide +kernel)
      (certifyPower 3 455092 455093 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 455093
        ((455093 - 1) / ((2, 2) : ℕ × ℕ).1) 227546 455092 (by decide +kernel)
        (certifyPower 3 227546 455093 455092 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 455093
        ((455093 - 1) / ((11, 1) : ℕ × ℕ).1) 41372 79179 (by decide +kernel)
        (certifyPower 3 41372 455093 79179 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 455093
        ((455093 - 1) / ((10343, 1) : ℕ × ℕ).1) 44 22101 (by decide +kernel)
        (certifyPower 3 44 455093 22101 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_10343

set_option maxRecDepth 10000 in
private theorem prime_7001 : Nat.Prime 7001 := by
  refine primeFromFactors 7001 3 [(2, 3), (5, 3), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 7001 (7001 - 1) 7000 1 (by decide +kernel)
      (certifyPower 3 7000 7001 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 7001
        ((7001 - 1) / ((2, 3) : ℕ × ℕ).1) 3500 7000 (by decide +kernel)
        (certifyPower 3 3500 7001 7000 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 7001
        ((7001 - 1) / ((5, 3) : ℕ × ℕ).1) 1400 3403 (by decide +kernel)
        (certifyPower 3 1400 7001 3403 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 7001
        ((7001 - 1) / ((7, 1) : ℕ × ℕ).1) 1000 5654 (by decide +kernel)
        (certifyPower 3 1000 7001 5654 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_182027 : Nat.Prime 182027 := by
  refine primeFromFactors 182027 2 [(2, 1), (13, 1), (7001, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 182027 (182027 - 1) 182026 1 (by decide +kernel)
      (certifyPower 2 182026 182027 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 182027
        ((182027 - 1) / ((2, 1) : ℕ × ℕ).1) 91013 182026 (by decide +kernel)
        (certifyPower 2 91013 182027 182026 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 182027
        ((182027 - 1) / ((13, 1) : ℕ × ℕ).1) 14002 99954 (by decide +kernel)
        (certifyPower 2 14002 182027 99954 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 182027
        ((182027 - 1) / ((7001, 1) : ℕ × ℕ).1) 26 122928 (by decide +kernel)
        (certifyPower 2 26 182027 122928 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_7001

set_option maxRecDepth 10000 in
private theorem prime_1229 : Nat.Prime 1229 := by
  refine primeFromFactors 1229 2 [(2, 2), (307, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 1229 (1229 - 1) 1228 1 (by decide +kernel)
      (certifyPower 2 1228 1229 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 1229
        ((1229 - 1) / ((2, 2) : ℕ × ℕ).1) 614 1228 (by decide +kernel)
        (certifyPower 2 614 1229 1228 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1229
        ((1229 - 1) / ((307, 1) : ℕ × ℕ).1) 4 16 (by decide +kernel)
        (certifyPower 2 4 1229 16 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_307

set_option maxRecDepth 10000 in
private theorem prime_2713 : Nat.Prime 2713 := by
  refine primeFromFactors 2713 5 [(2, 3), (3, 1), (113, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 2713 (2713 - 1) 2712 1 (by decide +kernel)
      (certifyPower 5 2712 2713 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 2713
        ((2713 - 1) / ((2, 3) : ℕ × ℕ).1) 1356 2712 (by decide +kernel)
        (certifyPower 5 1356 2713 2712 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 2713
        ((2713 - 1) / ((3, 1) : ℕ × ℕ).1) 904 1501 (by decide +kernel)
        (certifyPower 5 904 2713 1501 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 2713
        ((2713 - 1) / ((113, 1) : ℕ × ℕ).1) 24 1984 (by decide +kernel)
        (certifyPower 5 24 2713 1984 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_113

set_option maxRecDepth 10000 in
private theorem prime_23371 : Nat.Prime 23371 := by
  refine primeFromFactors 23371 2 [(2, 1), (3, 1), (5, 1), (19, 1), (41, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 23371 (23371 - 1) 23370 1 (by decide +kernel)
      (certifyPower 2 23370 23371 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 23371
        ((23371 - 1) / ((2, 1) : ℕ × ℕ).1) 11685 23370 (by decide +kernel)
        (certifyPower 2 11685 23371 23370 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 23371
        ((23371 - 1) / ((3, 1) : ℕ × ℕ).1) 7790 10559 (by decide +kernel)
        (certifyPower 2 7790 23371 10559 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 23371
        ((23371 - 1) / ((5, 1) : ℕ × ℕ).1) 4674 17489 (by decide +kernel)
        (certifyPower 2 4674 23371 17489 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 23371
        ((23371 - 1) / ((19, 1) : ℕ × ℕ).1) 1230 7814 (by decide +kernel)
        (certifyPower 2 1230 23371 7814 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 23371
        ((23371 - 1) / ((41, 1) : ℕ × ℕ).1) 570 424 (by decide +kernel)
        (certifyPower 2 570 23371 424 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_144473668920019 : Nat.Prime 144473668920019 := by
  refine primeFromFactors 144473668920019 2 [(2, 1), (3, 2), (103, 1), (1229, 1), (2713, 1), (23371, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 144473668920019 (144473668920019 - 1) 144473668920018 1 (by decide +kernel)
      (certifyPower 2 144473668920018 144473668920019 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 144473668920019
        ((144473668920019 - 1) / ((2, 1) : ℕ × ℕ).1) 72236834460009 144473668920018 (by decide +kernel)
        (certifyPower 2 72236834460009 144473668920019 144473668920018 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 144473668920019
        ((144473668920019 - 1) / ((3, 2) : ℕ × ℕ).1) 48157889640006 122696448159910 (by decide +kernel)
        (certifyPower 2 48157889640006 144473668920019 122696448159910 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 144473668920019
        ((144473668920019 - 1) / ((103, 1) : ℕ × ℕ).1) 1402656979806 111859067482973 (by decide +kernel)
        (certifyPower 2 1402656979806 144473668920019 111859067482973 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 144473668920019
        ((144473668920019 - 1) / ((1229, 1) : ℕ × ℕ).1) 117553839642 14182079378170 (by decide +kernel)
        (certifyPower 2 117553839642 144473668920019 14182079378170 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 144473668920019
        ((144473668920019 - 1) / ((2713, 1) : ℕ × ℕ).1) 53252365986 144279005506141 (by decide +kernel)
        (certifyPower 2 53252365986 144473668920019 144279005506141 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 144473668920019
        ((144473668920019 - 1) / ((23371, 1) : ℕ × ℕ).1) 6181749558 112441524628220 (by decide +kernel)
        (certifyPower 2 6181749558 144473668920019 112441524628220 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_103
    · exact prime_1229
    · exact prime_2713
    · exact prime_23371

set_option maxRecDepth 10000 in
private theorem prime_52596217065008597027 : Nat.Prime 52596217065008597027 := by
  refine primeFromFactors 52596217065008597027 2 [(2, 1), (182027, 1), (144473668920019, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 52596217065008597027 (52596217065008597027 - 1) 52596217065008597026 1 (by decide +kernel)
      (certifyPower 2 52596217065008597026 52596217065008597027 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 52596217065008597027
        ((52596217065008597027 - 1) / ((2, 1) : ℕ × ℕ).1) 26298108532504298513 52596217065008597026 (by decide +kernel)
        (certifyPower 2 26298108532504298513 52596217065008597027 52596217065008597026 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 52596217065008597027
        ((52596217065008597027 - 1) / ((182027, 1) : ℕ × ℕ).1) 288947337840038 794324352130839505 (by decide +kernel)
        (certifyPower 2 288947337840038 52596217065008597027 794324352130839505 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 52596217065008597027
        ((52596217065008597027 - 1) / ((144473668920019, 1) : ℕ × ℕ).1) 364054 43592823665528350072 (by decide +kernel)
        (certifyPower 2 364054 52596217065008597027 43592823665528350072 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_182027
    · exact prime_144473668920019

set_option maxRecDepth 10000 in
private theorem prime_9000000000000000000000000137 : Nat.Prime 9000000000000000000000000137 := by
  refine primeFromFactors 9000000000000000000000000137 3 [(2, 3), (47, 1), (455093, 1), (52596217065008597027, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 9000000000000000000000000137 (9000000000000000000000000137 - 1) 9000000000000000000000000136 1 (by decide +kernel)
      (certifyPower 3 9000000000000000000000000136 9000000000000000000000000137 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 9000000000000000000000000137
        ((9000000000000000000000000137 - 1) / ((2, 3) : ℕ × ℕ).1) 4500000000000000000000000068 9000000000000000000000000136 (by decide +kernel)
        (certifyPower 3 4500000000000000000000000068 9000000000000000000000000137 9000000000000000000000000136 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 9000000000000000000000000137
        ((9000000000000000000000000137 - 1) / ((47, 1) : ℕ × ℕ).1) 191489361702127659574468088 5769588476899027808634624239 (by decide +kernel)
        (certifyPower 3 191489361702127659574468088 9000000000000000000000000137 5769588476899027808634624239 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 9000000000000000000000000137
        ((9000000000000000000000000137 - 1) / ((455093, 1) : ℕ × ℕ).1) 19776177616443232482152 8003748180734338111652951502 (by decide +kernel)
        (certifyPower 3 19776177616443232482152 9000000000000000000000000137 8003748180734338111652951502 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 9000000000000000000000000137
        ((9000000000000000000000000137 - 1) / ((52596217065008597027, 1) : ℕ × ℕ).1) 171114968 6002738786246621432702479691 (by decide +kernel)
        (certifyPower 3 171114968 9000000000000000000000000137 6002738786246621432702479691 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_47
    · exact prime_455093
    · exact prime_52596217065008597027

set_option maxRecDepth 10000 in
private theorem prime_191 : Nat.Prime 191 := by
  refine primeFromFactors 191 19 [(2, 1), (5, 1), (19, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 19 191 (191 - 1) 190 1 (by decide +kernel)
      (certifyPower 19 190 191 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 19 191
        ((191 - 1) / ((2, 1) : ℕ × ℕ).1) 95 190 (by decide +kernel)
        (certifyPower 19 95 191 190 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 19 191
        ((191 - 1) / ((5, 1) : ℕ × ℕ).1) 38 39 (by decide +kernel)
        (certifyPower 19 38 191 39 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 19 191
        ((191 - 1) / ((19, 1) : ℕ × ℕ).1) 10 52 (by decide +kernel)
        (certifyPower 19 10 191 52 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_45841 : Nat.Prime 45841 := by
  refine primeFromFactors 45841 7 [(2, 4), (3, 1), (5, 1), (191, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 45841 (45841 - 1) 45840 1 (by decide +kernel)
      (certifyPower 7 45840 45841 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 45841
        ((45841 - 1) / ((2, 4) : ℕ × ℕ).1) 22920 45840 (by decide +kernel)
        (certifyPower 7 22920 45841 45840 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 45841
        ((45841 - 1) / ((3, 1) : ℕ × ℕ).1) 15280 25163 (by decide +kernel)
        (certifyPower 7 15280 45841 25163 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 45841
        ((45841 - 1) / ((5, 1) : ℕ × ℕ).1) 9168 28279 (by decide +kernel)
        (certifyPower 7 9168 45841 28279 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 45841
        ((45841 - 1) / ((191, 1) : ℕ × ℕ).1) 240 7065 (by decide +kernel)
        (certifyPower 7 240 45841 7065 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_191

set_option maxRecDepth 10000 in
private theorem prime_283 : Nat.Prime 283 := by
  refine primeFromFactors 283 3 [(2, 1), (3, 1), (47, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 283 (283 - 1) 282 1 (by decide +kernel)
      (certifyPower 3 282 283 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 283
        ((283 - 1) / ((2, 1) : ℕ × ℕ).1) 141 282 (by decide +kernel)
        (certifyPower 3 141 283 282 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 283
        ((283 - 1) / ((3, 1) : ℕ × ℕ).1) 94 238 (by decide +kernel)
        (certifyPower 3 94 283 238 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 283
        ((283 - 1) / ((47, 1) : ℕ × ℕ).1) 6 163 (by decide +kernel)
        (certifyPower 3 6 283 163 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_47

set_option maxRecDepth 10000 in
private theorem prime_262109 : Nat.Prime 262109 := by
  refine primeFromFactors 262109 2 [(2, 2), (7, 1), (11, 1), (23, 1), (37, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 262109 (262109 - 1) 262108 1 (by decide +kernel)
      (certifyPower 2 262108 262109 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 262109
        ((262109 - 1) / ((2, 2) : ℕ × ℕ).1) 131054 262108 (by decide +kernel)
        (certifyPower 2 131054 262109 262108 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 262109
        ((262109 - 1) / ((7, 1) : ℕ × ℕ).1) 37444 63938 (by decide +kernel)
        (certifyPower 2 37444 262109 63938 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 262109
        ((262109 - 1) / ((11, 1) : ℕ × ℕ).1) 23828 24049 (by decide +kernel)
        (certifyPower 2 23828 262109 24049 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 262109
        ((262109 - 1) / ((23, 1) : ℕ × ℕ).1) 11396 210344 (by decide +kernel)
        (certifyPower 2 11396 262109 210344 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 262109
        ((262109 - 1) / ((37, 1) : ℕ × ℕ).1) 7084 164853 (by decide +kernel)
        (certifyPower 2 7084 262109 164853 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_23
    · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_6113339 : Nat.Prime 6113339 := by
  refine primeFromFactors 6113339 2 [(2, 1), (7, 2), (11, 1), (53, 1), (107, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 6113339 (6113339 - 1) 6113338 1 (by decide +kernel)
      (certifyPower 2 6113338 6113339 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 6113339
        ((6113339 - 1) / ((2, 1) : ℕ × ℕ).1) 3056669 6113338 (by decide +kernel)
        (certifyPower 2 3056669 6113339 6113338 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 6113339
        ((6113339 - 1) / ((7, 2) : ℕ × ℕ).1) 873334 2661785 (by decide +kernel)
        (certifyPower 2 873334 6113339 2661785 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 6113339
        ((6113339 - 1) / ((11, 1) : ℕ × ℕ).1) 555758 5043180 (by decide +kernel)
        (certifyPower 2 555758 6113339 5043180 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 6113339
        ((6113339 - 1) / ((53, 1) : ℕ × ℕ).1) 115346 558825 (by decide +kernel)
        (certifyPower 2 115346 6113339 558825 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 6113339
        ((6113339 - 1) / ((107, 1) : ℕ × ℕ).1) 57134 4333999 (by decide +kernel)
        (certifyPower 2 57134 6113339 4333999 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_53
    · exact prime_107

set_option maxRecDepth 10000 in
private theorem prime_211 : Nat.Prime 211 := by
  refine primeFromFactors 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 211 (211 - 1) 210 1 (by decide +kernel)
      (certifyPower 2 210 211 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 211
        ((211 - 1) / ((2, 1) : ℕ × ℕ).1) 105 210 (by decide +kernel)
        (certifyPower 2 105 211 210 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 211
        ((211 - 1) / ((3, 1) : ℕ × ℕ).1) 70 196 (by decide +kernel)
        (certifyPower 2 70 211 196 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 211
        ((211 - 1) / ((5, 1) : ℕ × ℕ).1) 42 107 (by decide +kernel)
        (certifyPower 2 42 211 107 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 211
        ((211 - 1) / ((7, 1) : ℕ × ℕ).1) 30 171 (by decide +kernel)
        (certifyPower 2 30 211 171 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_8199883 : Nat.Prime 8199883 := by
  refine primeFromFactors 8199883 2 [(2, 1), (3, 2), (17, 1), (127, 1), (211, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 8199883 (8199883 - 1) 8199882 1 (by decide +kernel)
      (certifyPower 2 8199882 8199883 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 8199883
        ((8199883 - 1) / ((2, 1) : ℕ × ℕ).1) 4099941 8199882 (by decide +kernel)
        (certifyPower 2 4099941 8199883 8199882 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 8199883
        ((8199883 - 1) / ((3, 2) : ℕ × ℕ).1) 2733294 5082509 (by decide +kernel)
        (certifyPower 2 2733294 8199883 5082509 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 8199883
        ((8199883 - 1) / ((17, 1) : ℕ × ℕ).1) 482346 1941267 (by decide +kernel)
        (certifyPower 2 482346 8199883 1941267 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 8199883
        ((8199883 - 1) / ((127, 1) : ℕ × ℕ).1) 64566 5058041 (by decide +kernel)
        (certifyPower 2 64566 8199883 5058041 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 8199883
        ((8199883 - 1) / ((211, 1) : ℕ × ℕ).1) 38862 6678339 (by decide +kernel)
        (certifyPower 2 38862 8199883 6678339 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_127
    · exact prime_211

set_option maxRecDepth 10000 in
private theorem prime_490826988940031849217949 : Nat.Prime 490826988940031849217949 := by
  refine primeFromFactors 490826988940031849217949 2 [(2, 2), (3, 1), (11, 1), (283, 1), (262109, 1), (6113339, 1), (8199883, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 490826988940031849217949 (490826988940031849217949 - 1) 490826988940031849217948 1 (by decide +kernel)
      (certifyPower 2 490826988940031849217948 490826988940031849217949 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 490826988940031849217949
        ((490826988940031849217949 - 1) / ((2, 2) : ℕ × ℕ).1) 245413494470015924608974 490826988940031849217948 (by decide +kernel)
        (certifyPower 2 245413494470015924608974 490826988940031849217949 490826988940031849217948 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 490826988940031849217949
        ((490826988940031849217949 - 1) / ((3, 1) : ℕ × ℕ).1) 163608996313343949739316 33083978645240927742798 (by decide +kernel)
        (certifyPower 2 163608996313343949739316 490826988940031849217949 33083978645240927742798 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 490826988940031849217949
        ((490826988940031849217949 - 1) / ((11, 1) : ℕ × ℕ).1) 44620635358184713565268 264639587600873914901606 (by decide +kernel)
        (certifyPower 2 44620635358184713565268 490826988940031849217949 264639587600873914901606 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 490826988940031849217949
        ((490826988940031849217949 - 1) / ((283, 1) : ℕ × ℕ).1) 1734370985653822788756 60810737943371695455661 (by decide +kernel)
        (certifyPower 2 1734370985653822788756 490826988940031849217949 60810737943371695455661 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 490826988940031849217949
        ((490826988940031849217949 - 1) / ((262109, 1) : ℕ × ℕ).1) 1872606392531472972 289152545226464832856769 (by decide +kernel)
        (certifyPower 2 1872606392531472972 490826988940031849217949 289152545226464832856769 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 490826988940031849217949
        ((490826988940031849217949 - 1) / ((6113339, 1) : ℕ × ℕ).1) 80287873605574932 473191079994430417504860 (by decide +kernel)
        (certifyPower 2 80287873605574932 490826988940031849217949 473191079994430417504860 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 490826988940031849217949
        ((490826988940031849217949 - 1) / ((8199883, 1) : ℕ × ℕ).1) 59857803939401556 244058224291534631305328 (by decide +kernel)
        (certifyPower 2 59857803939401556 490826988940031849217949 244058224291534631305328 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_283
    · exact prime_262109
    · exact prime_6113339
    · exact prime_8199883

set_option maxRecDepth 10000 in
private theorem prime_90000000000000000000000000437 : Nat.Prime 90000000000000000000000000437 := by
  refine primeFromFactors 90000000000000000000000000437 2 [(2, 2), (45841, 1), (490826988940031849217949, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 90000000000000000000000000437 (90000000000000000000000000437 - 1) 90000000000000000000000000436 1 (by decide +kernel)
      (certifyPower 2 90000000000000000000000000436 90000000000000000000000000437 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 90000000000000000000000000437
        ((90000000000000000000000000437 - 1) / ((2, 2) : ℕ × ℕ).1) 45000000000000000000000000218 90000000000000000000000000436 (by decide +kernel)
        (certifyPower 2 45000000000000000000000000218 90000000000000000000000000437 90000000000000000000000000436 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 90000000000000000000000000437
        ((90000000000000000000000000437 - 1) / ((45841, 1) : ℕ × ℕ).1) 1963307955760127396871796 85474503927156009425446096906 (by decide +kernel)
        (certifyPower 2 1963307955760127396871796 90000000000000000000000000437 85474503927156009425446096906 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 90000000000000000000000000437
        ((90000000000000000000000000437 - 1) / ((490826988940031849217949, 1) : ℕ × ℕ).1) 183364 50919889248106371370304488419 (by decide +kernel)
        (certifyPower 2 183364 90000000000000000000000000437 50919889248106371370304488419 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_45841
    · exact prime_490826988940031849217949

set_option maxRecDepth 10000 in
private theorem prime_1051 : Nat.Prime 1051 := by
  refine primeFromFactors 1051 7 [(2, 1), (3, 1), (5, 2), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 1051 (1051 - 1) 1050 1 (by decide +kernel)
      (certifyPower 7 1050 1051 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 1051
        ((1051 - 1) / ((2, 1) : ℕ × ℕ).1) 525 1050 (by decide +kernel)
        (certifyPower 7 525 1051 1050 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1051
        ((1051 - 1) / ((3, 1) : ℕ × ℕ).1) 350 870 (by decide +kernel)
        (certifyPower 7 350 1051 870 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1051
        ((1051 - 1) / ((5, 2) : ℕ × ℕ).1) 210 413 (by decide +kernel)
        (certifyPower 7 210 1051 413 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1051
        ((1051 - 1) / ((7, 1) : ℕ × ℕ).1) 150 845 (by decide +kernel)
        (certifyPower 7 150 1051 845 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_12613 : Nat.Prime 12613 := by
  refine primeFromFactors 12613 2 [(2, 2), (3, 1), (1051, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 12613 (12613 - 1) 12612 1 (by decide +kernel)
      (certifyPower 2 12612 12613 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 12613
        ((12613 - 1) / ((2, 2) : ℕ × ℕ).1) 6306 12612 (by decide +kernel)
        (certifyPower 2 6306 12613 12612 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 12613
        ((12613 - 1) / ((3, 1) : ℕ × ℕ).1) 4204 7137 (by decide +kernel)
        (certifyPower 2 4204 12613 7137 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 12613
        ((12613 - 1) / ((1051, 1) : ℕ × ℕ).1) 12 4096 (by decide +kernel)
        (certifyPower 2 12 12613 4096 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1051

set_option maxRecDepth 10000 in
private theorem prime_167 : Nat.Prime 167 := by
  refine primeFromFactors 167 5 [(2, 1), (83, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 167 (167 - 1) 166 1 (by decide +kernel)
      (certifyPower 5 166 167 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 5 167
        ((167 - 1) / ((2, 1) : ℕ × ℕ).1) 83 166 (by decide +kernel)
        (certifyPower 5 83 167 166 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 167
        ((167 - 1) / ((83, 1) : ℕ × ℕ).1) 2 25 (by decide +kernel)
        (certifyPower 5 2 167 25 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_83

set_option maxRecDepth 10000 in
private theorem prime_3412813 : Nat.Prime 3412813 := by
  refine primeFromFactors 3412813 2 [(2, 2), (3, 1), (13, 1), (131, 1), (167, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 3412813 (3412813 - 1) 3412812 1 (by decide +kernel)
      (certifyPower 2 3412812 3412813 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 3412813
        ((3412813 - 1) / ((2, 2) : ℕ × ℕ).1) 1706406 3412812 (by decide +kernel)
        (certifyPower 2 1706406 3412813 3412812 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3412813
        ((3412813 - 1) / ((3, 1) : ℕ × ℕ).1) 1137604 2889769 (by decide +kernel)
        (certifyPower 2 1137604 3412813 2889769 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3412813
        ((3412813 - 1) / ((13, 1) : ℕ × ℕ).1) 262524 3009238 (by decide +kernel)
        (certifyPower 2 262524 3412813 3009238 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3412813
        ((3412813 - 1) / ((131, 1) : ℕ × ℕ).1) 26052 2758602 (by decide +kernel)
        (certifyPower 2 26052 3412813 2758602 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3412813
        ((3412813 - 1) / ((167, 1) : ℕ × ℕ).1) 20436 2535094 (by decide +kernel)
        (certifyPower 2 20436 3412813 2535094 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_131
    · exact prime_167

set_option maxRecDepth 10000 in
private theorem prime_269 : Nat.Prime 269 := by
  refine primeFromFactors 269 2 [(2, 2), (67, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 269 (269 - 1) 268 1 (by decide +kernel)
      (certifyPower 2 268 269 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 269
        ((269 - 1) / ((2, 2) : ℕ × ℕ).1) 134 268 (by decide +kernel)
        (certifyPower 2 134 269 268 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 269
        ((269 - 1) / ((67, 1) : ℕ × ℕ).1) 4 16 (by decide +kernel)
        (certifyPower 2 4 269 16 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_67

set_option maxRecDepth 10000 in
private theorem prime_11299 : Nat.Prime 11299 := by
  refine primeFromFactors 11299 3 [(2, 1), (3, 1), (7, 1), (269, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 11299 (11299 - 1) 11298 1 (by decide +kernel)
      (certifyPower 3 11298 11299 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 11299
        ((11299 - 1) / ((2, 1) : ℕ × ℕ).1) 5649 11298 (by decide +kernel)
        (certifyPower 3 5649 11299 11298 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11299
        ((11299 - 1) / ((3, 1) : ℕ × ℕ).1) 3766 1499 (by decide +kernel)
        (certifyPower 3 3766 11299 1499 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11299
        ((11299 - 1) / ((7, 1) : ℕ × ℕ).1) 1614 4190 (by decide +kernel)
        (certifyPower 3 1614 11299 4190 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11299
        ((11299 - 1) / ((269, 1) : ℕ × ℕ).1) 42 211 (by decide +kernel)
        (certifyPower 3 42 11299 211 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_269

set_option maxRecDepth 10000 in
private theorem prime_45197 : Nat.Prime 45197 := by
  refine primeFromFactors 45197 2 [(2, 2), (11299, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 45197 (45197 - 1) 45196 1 (by decide +kernel)
      (certifyPower 2 45196 45197 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 45197
        ((45197 - 1) / ((2, 2) : ℕ × ℕ).1) 22598 45196 (by decide +kernel)
        (certifyPower 2 22598 45197 45196 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 45197
        ((45197 - 1) / ((11299, 1) : ℕ × ℕ).1) 4 16 (by decide +kernel)
        (certifyPower 2 4 45197 16 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_11299

set_option maxRecDepth 10000 in
private theorem prime_361577 : Nat.Prime 361577 := by
  refine primeFromFactors 361577 3 [(2, 3), (45197, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 361577 (361577 - 1) 361576 1 (by decide +kernel)
      (certifyPower 3 361576 361577 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 361577
        ((361577 - 1) / ((2, 3) : ℕ × ℕ).1) 180788 361576 (by decide +kernel)
        (certifyPower 3 180788 361577 361576 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 361577
        ((361577 - 1) / ((45197, 1) : ℕ × ℕ).1) 8 6561 (by decide +kernel)
        (certifyPower 3 8 361577 6561 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_45197

set_option maxRecDepth 10000 in
private theorem prime_9719 : Nat.Prime 9719 := by
  refine primeFromFactors 9719 17 [(2, 1), (43, 1), (113, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 17 9719 (9719 - 1) 9718 1 (by decide +kernel)
      (certifyPower 17 9718 9719 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 17 9719
        ((9719 - 1) / ((2, 1) : ℕ × ℕ).1) 4859 9718 (by decide +kernel)
        (certifyPower 17 4859 9719 9718 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 9719
        ((9719 - 1) / ((43, 1) : ℕ × ℕ).1) 226 6665 (by decide +kernel)
        (certifyPower 17 226 9719 6665 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 9719
        ((9719 - 1) / ((113, 1) : ℕ × ℕ).1) 86 2163 (by decide +kernel)
        (certifyPower 17 86 9719 2163 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_113

set_option maxRecDepth 10000 in
private theorem prime_6025781 : Nat.Prime 6025781 := by
  refine primeFromFactors 6025781 2 [(2, 2), (5, 1), (31, 1), (9719, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 6025781 (6025781 - 1) 6025780 1 (by decide +kernel)
      (certifyPower 2 6025780 6025781 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 6025781
        ((6025781 - 1) / ((2, 2) : ℕ × ℕ).1) 3012890 6025780 (by decide +kernel)
        (certifyPower 2 3012890 6025781 6025780 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 6025781
        ((6025781 - 1) / ((5, 1) : ℕ × ℕ).1) 1205156 3005160 (by decide +kernel)
        (certifyPower 2 1205156 6025781 3005160 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 6025781
        ((6025781 - 1) / ((31, 1) : ℕ × ℕ).1) 194380 4580152 (by decide +kernel)
        (certifyPower 2 194380 6025781 4580152 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 6025781
        ((6025781 - 1) / ((9719, 1) : ℕ × ℕ).1) 620 3269910 (by decide +kernel)
        (certifyPower 2 620 6025781 3269910 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_9719

set_option maxRecDepth 10000 in
private theorem prime_2963145990626321 : Nat.Prime 2963145990626321 := by
  refine primeFromFactors 2963145990626321 3 [(2, 4), (5, 1), (17, 1), (361577, 1), (6025781, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 2963145990626321 (2963145990626321 - 1) 2963145990626320 1 (by decide +kernel)
      (certifyPower 3 2963145990626320 2963145990626321 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 2963145990626321
        ((2963145990626321 - 1) / ((2, 4) : ℕ × ℕ).1) 1481572995313160 2963145990626320 (by decide +kernel)
        (certifyPower 3 1481572995313160 2963145990626321 2963145990626320 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 2963145990626321
        ((2963145990626321 - 1) / ((5, 1) : ℕ × ℕ).1) 592629198125264 2606001342929693 (by decide +kernel)
        (certifyPower 3 592629198125264 2963145990626321 2606001342929693 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 2963145990626321
        ((2963145990626321 - 1) / ((17, 1) : ℕ × ℕ).1) 174302705330960 1810149702952250 (by decide +kernel)
        (certifyPower 3 174302705330960 2963145990626321 1810149702952250 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 2963145990626321
        ((2963145990626321 - 1) / ((361577, 1) : ℕ × ℕ).1) 8195062160 643377095281386 (by decide +kernel)
        (certifyPower 3 8195062160 2963145990626321 643377095281386 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 2963145990626321
        ((2963145990626321 - 1) / ((6025781, 1) : ℕ × ℕ).1) 491744720 748727361629613 (by decide +kernel)
        (certifyPower 3 491744720 2963145990626321 748727361629613 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_361577
    · exact prime_6025781

set_option maxRecDepth 10000 in
private theorem prime_1785714285714285714285714287 : Nat.Prime 1785714285714285714285714287 := by
  refine primeFromFactors 1785714285714285714285714287 10 [(2, 1), (7, 1), (12613, 1), (3412813, 1), (2963145990626321, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 10 1785714285714285714285714287 (1785714285714285714285714287 - 1) 1785714285714285714285714286 1 (by decide +kernel)
      (certifyPower 10 1785714285714285714285714286 1785714285714285714285714287 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 10 1785714285714285714285714287
        ((1785714285714285714285714287 - 1) / ((2, 1) : ℕ × ℕ).1) 892857142857142857142857143 1785714285714285714285714286 (by decide +kernel)
        (certifyPower 10 892857142857142857142857143 1785714285714285714285714287 1785714285714285714285714286 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 1785714285714285714285714287
        ((1785714285714285714285714287 - 1) / ((7, 1) : ℕ × ℕ).1) 255102040816326530612244898 750409560744817868161106210 (by decide +kernel)
        (certifyPower 10 255102040816326530612244898 1785714285714285714285714287 750409560744817868161106210 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 1785714285714285714285714287
        ((1785714285714285714285714287 - 1) / ((12613, 1) : ℕ × ℕ).1) 141577284207903410313622 1087651752342011258088548240 (by decide +kernel)
        (certifyPower 10 141577284207903410313622 1785714285714285714285714287 1087651752342011258088548240 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 1785714285714285714285714287
        ((1785714285714285714285714287 - 1) / ((3412813, 1) : ℕ × ℕ).1) 523238245316777014822 576329752732336943680715077 (by decide +kernel)
        (certifyPower 10 523238245316777014822 1785714285714285714285714287 576329752732336943680715077 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 1785714285714285714285714287
        ((1785714285714285714285714287 - 1) / ((2963145990626321, 1) : ℕ × ℕ).1) 602641345166 677764347974550007062453801 (by decide +kernel)
        (certifyPower 10 602641345166 1785714285714285714285714287 677764347974550007062453801 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_12613
    · exact prime_3412813
    · exact prime_2963145990626321

set_option maxRecDepth 10000 in
private theorem prime_32142857142857142857142857167 : Nat.Prime 32142857142857142857142857167 := by
  refine primeFromFactors 32142857142857142857142857167 3 [(2, 1), (3, 2), (1785714285714285714285714287, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 32142857142857142857142857167 (32142857142857142857142857167 - 1) 32142857142857142857142857166 1 (by decide +kernel)
      (certifyPower 3 32142857142857142857142857166 32142857142857142857142857167 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 32142857142857142857142857167
        ((32142857142857142857142857167 - 1) / ((2, 1) : ℕ × ℕ).1) 16071428571428571428571428583 32142857142857142857142857166 (by decide +kernel)
        (certifyPower 3 16071428571428571428571428583 32142857142857142857142857167 32142857142857142857142857166 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 32142857142857142857142857167
        ((32142857142857142857142857167 - 1) / ((3, 2) : ℕ × ℕ).1) 10714285714285714285714285722 21366331481818774925941234588 (by decide +kernel)
        (certifyPower 3 10714285714285714285714285722 32142857142857142857142857167 21366331481818774925941234588 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 32142857142857142857142857167
        ((32142857142857142857142857167 - 1) / ((1785714285714285714285714287, 1) : ℕ × ℕ).1) 18 387420489 (by decide +kernel)
        (certifyPower 3 18 32142857142857142857142857167 387420489 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1785714285714285714285714287

set_option maxRecDepth 10000 in
private theorem prime_900000000000000000000000000677 : Nat.Prime 900000000000000000000000000677 := by
  refine primeFromFactors 900000000000000000000000000677 2 [(2, 2), (7, 1), (32142857142857142857142857167, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 900000000000000000000000000677 (900000000000000000000000000677 - 1) 900000000000000000000000000676 1 (by decide +kernel)
      (certifyPower 2 900000000000000000000000000676 900000000000000000000000000677 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 900000000000000000000000000677
        ((900000000000000000000000000677 - 1) / ((2, 2) : ℕ × ℕ).1) 450000000000000000000000000338 900000000000000000000000000676 (by decide +kernel)
        (certifyPower 2 450000000000000000000000000338 900000000000000000000000000677 900000000000000000000000000676 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 900000000000000000000000000677
        ((900000000000000000000000000677 - 1) / ((7, 1) : ℕ × ℕ).1) 128571428571428571428571428668 452744313947130645529832705778 (by decide +kernel)
        (certifyPower 2 128571428571428571428571428668 900000000000000000000000000677 452744313947130645529832705778 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 900000000000000000000000000677
        ((900000000000000000000000000677 - 1) / ((32142857142857142857142857167, 1) : ℕ × ℕ).1) 28 268435456 (by decide +kernel)
        (certifyPower 2 28 900000000000000000000000000677 268435456 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_32142857142857142857142857167


theorem bounded : OMA.R_oeis_a077362_R1_H2_R1.H1 := by
  intro n hn hcap
  interval_cases n
  · refine ⟨937, ⟨prime_937, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (937 / ((10 : ℕ) ^ (3 - 1))) + 937 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (937 % ((10 : ℕ) ^ (3 - 1))) / 10 = 3 by decide +kernel]
      exact prime_3
  · refine ⟨9137, ⟨prime_9137, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (9137 / ((10 : ℕ) ^ (4 - 1))) + 9137 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (9137 % ((10 : ℕ) ^ (4 - 1))) / 10 = 13 by decide +kernel]
      exact prime_13
  · refine ⟨90197, ⟨prime_90197, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (90197 / ((10 : ℕ) ^ (5 - 1))) + 90197 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (90197 % ((10 : ℕ) ^ (5 - 1))) / 10 = 19 by decide +kernel]
      exact prime_19
  · refine ⟨900037, ⟨prime_900037, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (900037 / ((10 : ℕ) ^ (6 - 1))) + 900037 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (900037 % ((10 : ℕ) ^ (6 - 1))) / 10 = 3 by decide +kernel]
      exact prime_3
  · refine ⟨9000317, ⟨prime_9000317, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (9000317 / ((10 : ℕ) ^ (7 - 1))) + 9000317 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (9000317 % ((10 : ℕ) ^ (7 - 1))) / 10 = 31 by decide +kernel]
      exact prime_31
  · refine ⟨90000377, ⟨prime_90000377, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (90000377 / ((10 : ℕ) ^ (8 - 1))) + 90000377 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (90000377 % ((10 : ℕ) ^ (8 - 1))) / 10 = 37 by decide +kernel]
      exact prime_37
  · refine ⟨900000197, ⟨prime_900000197, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (900000197 / ((10 : ℕ) ^ (9 - 1))) + 900000197 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (900000197 % ((10 : ℕ) ^ (9 - 1))) / 10 = 19 by decide +kernel]
      exact prime_19
  · refine ⟨9000000377, ⟨prime_9000000377, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (9000000377 / ((10 : ℕ) ^ (10 - 1))) + 9000000377 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (9000000377 % ((10 : ℕ) ^ (10 - 1))) / 10 = 37 by decide +kernel]
      exact prime_37
  · refine ⟨90000000197, ⟨prime_90000000197, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (90000000197 / ((10 : ℕ) ^ (11 - 1))) + 90000000197 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (90000000197 % ((10 : ℕ) ^ (11 - 1))) / 10 = 19 by decide +kernel]
      exact prime_19
  · refine ⟨900000000737, ⟨prime_900000000737, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (900000000737 / ((10 : ℕ) ^ (12 - 1))) + 900000000737 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (900000000737 % ((10 : ℕ) ^ (12 - 1))) / 10 = 73 by decide +kernel]
      exact prime_73
  · refine ⟨9000000000437, ⟨prime_9000000000437, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (9000000000437 / ((10 : ℕ) ^ (13 - 1))) + 9000000000437 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (9000000000437 % ((10 : ℕ) ^ (13 - 1))) / 10 = 43 by decide +kernel]
      exact prime_43
  · refine ⟨90000000000077, ⟨prime_90000000000077, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (90000000000077 / ((10 : ℕ) ^ (14 - 1))) + 90000000000077 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (90000000000077 % ((10 : ℕ) ^ (14 - 1))) / 10 = 7 by decide +kernel]
      exact prime_7
  · refine ⟨900000000000377, ⟨prime_900000000000377, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (900000000000377 / ((10 : ℕ) ^ (15 - 1))) + 900000000000377 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (900000000000377 % ((10 : ℕ) ^ (15 - 1))) / 10 = 37 by decide +kernel]
      exact prime_37
  · refine ⟨9000000000000197, ⟨prime_9000000000000197, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (9000000000000197 / ((10 : ℕ) ^ (16 - 1))) + 9000000000000197 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (9000000000000197 % ((10 : ℕ) ^ (16 - 1))) / 10 = 19 by decide +kernel]
      exact prime_19
  · refine ⟨90000000000001517, ⟨prime_90000000000001517, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (90000000000001517 / ((10 : ℕ) ^ (17 - 1))) + 90000000000001517 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (90000000000001517 % ((10 : ℕ) ^ (17 - 1))) / 10 = 151 by decide +kernel]
      exact prime_151
  · refine ⟨900000000000000797, ⟨prime_900000000000000797, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (900000000000000797 / ((10 : ℕ) ^ (18 - 1))) + 900000000000000797 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (900000000000000797 % ((10 : ℕ) ^ (18 - 1))) / 10 = 79 by decide +kernel]
      exact prime_79
  · refine ⟨9000000000000000317, ⟨prime_9000000000000000317, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (9000000000000000317 / ((10 : ℕ) ^ (19 - 1))) + 9000000000000000317 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (9000000000000000317 % ((10 : ℕ) ^ (19 - 1))) / 10 = 31 by decide +kernel]
      exact prime_31
  · refine ⟨90000000000000000137, ⟨prime_90000000000000000137, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (90000000000000000137 / ((10 : ℕ) ^ (20 - 1))) + 90000000000000000137 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (90000000000000000137 % ((10 : ℕ) ^ (20 - 1))) / 10 = 13 by decide +kernel]
      exact prime_13
  · refine ⟨900000000000000000317, ⟨prime_900000000000000000317, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (900000000000000000317 / ((10 : ℕ) ^ (21 - 1))) + 900000000000000000317 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (900000000000000000317 % ((10 : ℕ) ^ (21 - 1))) / 10 = 31 by decide +kernel]
      exact prime_31
  · refine ⟨9000000000000000001817, ⟨prime_9000000000000000001817, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (9000000000000000001817 / ((10 : ℕ) ^ (22 - 1))) + 9000000000000000001817 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (9000000000000000001817 % ((10 : ℕ) ^ (22 - 1))) / 10 = 181 by decide +kernel]
      exact prime_181
  · refine ⟨90000000000000000001577, ⟨prime_90000000000000000001577, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (90000000000000000001577 / ((10 : ℕ) ^ (23 - 1))) + 90000000000000000001577 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (90000000000000000001577 % ((10 : ℕ) ^ (23 - 1))) / 10 = 157 by decide +kernel]
      exact prime_157
  · refine ⟨900000000000000000000377, ⟨prime_900000000000000000000377, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (900000000000000000000377 / ((10 : ℕ) ^ (24 - 1))) + 900000000000000000000377 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (900000000000000000000377 % ((10 : ℕ) ^ (24 - 1))) / 10 = 37 by decide +kernel]
      exact prime_37
  · refine ⟨9000000000000000000001637, ⟨prime_9000000000000000000001637, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (9000000000000000000001637 / ((10 : ℕ) ^ (25 - 1))) + 9000000000000000000001637 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (9000000000000000000001637 % ((10 : ℕ) ^ (25 - 1))) / 10 = 163 by decide +kernel]
      exact prime_163
  · refine ⟨90000000000000000000000437, ⟨prime_90000000000000000000000437, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (90000000000000000000000437 / ((10 : ℕ) ^ (26 - 1))) + 90000000000000000000000437 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (90000000000000000000000437 % ((10 : ℕ) ^ (26 - 1))) / 10 = 43 by decide +kernel]
      exact prime_43
  · refine ⟨900000000000000000000006197, ⟨prime_900000000000000000000006197, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (900000000000000000000006197 / ((10 : ℕ) ^ (27 - 1))) + 900000000000000000000006197 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (900000000000000000000006197 % ((10 : ℕ) ^ (27 - 1))) / 10 = 619 by decide +kernel]
      exact prime_619
  · refine ⟨9000000000000000000000000137, ⟨prime_9000000000000000000000000137, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (9000000000000000000000000137 / ((10 : ℕ) ^ (28 - 1))) + 9000000000000000000000000137 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (9000000000000000000000000137 % ((10 : ℕ) ^ (28 - 1))) / 10 = 13 by decide +kernel]
      exact prime_13
  · refine ⟨90000000000000000000000000437, ⟨prime_90000000000000000000000000437, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (90000000000000000000000000437 / ((10 : ℕ) ^ (29 - 1))) + 90000000000000000000000000437 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (90000000000000000000000000437 % ((10 : ℕ) ^ (29 - 1))) / 10 = 43 by decide +kernel]
      exact prime_43
  · refine ⟨900000000000000000000000000677, ⟨prime_900000000000000000000000000677, by decide +kernel, by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
    · rw [show 10 * (900000000000000000000000000677 / ((10 : ℕ) ^ (30 - 1))) + 900000000000000000000000000677 % 10 = 97 by decide +kernel]
      exact prime_97
    · rw [show (900000000000000000000000000677 % ((10 : ℕ) ^ (30 - 1))) / 10 = 67 by decide +kernel]
      exact prime_67

end A077362LeadingNine

theorem OMA.solution : OMA.R_oeis_a077362_R1_H2_R1.H1 := A077362LeadingNine.bounded
