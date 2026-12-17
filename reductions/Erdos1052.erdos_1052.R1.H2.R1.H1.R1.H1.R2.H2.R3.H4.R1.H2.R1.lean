import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3_H4_R1
import Mathlib

/-!
# Binary roots above the ternary factor

Write e and m for the exponents of three and two. Beyond 1+3^e every ordinary
prime is connected by increasing successor-divisibility edges to a prime
dividing 2^m+1. The first hypothesis counts selected binary roots. The second
counts only strict selected descendants of a single root. The complement of
the selected set is bounded by the ternary budget in the registered ancestor.

The 21 dyadic exclusions use the factor propagation lemma of the common
ancestor. The cases at levels 6, 7 and 9 also occur in the reductions by
@adammcarter, and level 15 in the sibling reduction using 65537 and 786433.
Seed factors above level 20 include entries reported by Paul Bourdelais in
OEIS A171381. FactorDB supplies candidate divisors at levels 13 and 14.
The arithmetic below checks each candidate independently.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3_H4_R1_H2_R1
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3 (pow_mod_msb_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)

private theorem lucas_rows {p a k : ℕ} (fac : List (ℕ × ℕ))
    (hp : 1 < p) (hbound : p - 1 < 2 ^ k)
    (hprod : (fac.map (fun t => t.1 ^ t.2)).prod = p - 1)
    (hprimes : ∀ t ∈ fac, t.1.Prime)
    (hfull : (List.range k).foldr (fun i r => (r ^ 2 *
        (if ((p-1) / 2^i) % 2 == 1 then a else 1)) % p) 1 = 1)
    (htest : fac.all (fun t => (List.range k).foldr (fun i r => (r ^ 2 *
        (if (((p-1)/t.1) / 2^i) % 2 == 1 then a else 1)) % p) 1 != 1) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · have er := (pow_mod_msb_eq (a := a) hp hbound).symm.trans hfull
    have hm : a^(p-1) ≡ 1 [MOD p] := er.trans (Nat.mod_eq_of_lt hp).symm
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hm
  · intro q hq hd
    rw [← hprod] at hd
    obtain ⟨v,hv,hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    have eq := (Nat.prime_dvd_prime_iff_eq hq (hprimes t ht)).mp (hq.dvd_of_dvd_pow hqv)
    subst q
    have raw := List.all_eq_true.mp htest t ht
    have hn : a ^ ((p-1)/t.1) % p ≠ 1 := by
      rw [← pow_mod_msb_eq (k := k) hp ((Nat.div_le_self _ _).trans_lt hbound)]
      simpa using raw
    intro hone
    have hm : a^((p-1)/t.1) ≡ 1 [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
      simpa using hone
    exact hn ((show a^((p-1)/t.1) % p = 1 % p from hm).trans (Nat.mod_eq_of_lt hp))

private theorem dyadic_seed {p j : ℕ}
    (h : (((fun x : ℕ => x ^ 2 % p)^[j] (3 % p)) + 1) % p = 0) :
    p ∣ 1 + 3^(2^j) := by
  have eval_pow (i : ℕ) : (fun x : ℕ => x ^ 2 % p)^[i] (3 % p) = (3^(2^i)) % p := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ 2 i, pow_mul]
      exact (Nat.pow_mod _ _ _).symm
  rw [eval_pow] at h
  apply Nat.dvd_of_mod_eq_zero
  rw [add_comm, Nat.add_mod, ← Nat.mod_mod (3 ^ (2 ^ j)) p, ← Nat.add_mod]
  exact h

private theorem pc2 : Nat.Prime 2 := by norm_num

private theorem pc3 : Nat.Prime 3 := by norm_num

private theorem pc5 : Nat.Prime 5 := by norm_num

private theorem pc7 : Nat.Prime 7 := by norm_num

private theorem pc11 : Nat.Prime 11 := by norm_num

private theorem pc13 : Nat.Prime 13 := by norm_num

private theorem pc17 : Nat.Prime 17 := by norm_num

private theorem pc19 : Nat.Prime 19 := by norm_num

private theorem pc23 : Nat.Prime 23 := by norm_num

private theorem pc29 : Nat.Prime 29 := by norm_num

private theorem pc31 : Nat.Prime 31 := by norm_num

private theorem pc37 : Nat.Prime 37 := by norm_num

private theorem pc41 : Nat.Prime 41 := by norm_num

private theorem pc43 : Nat.Prime 43 := by norm_num

private theorem pc53 : Nat.Prime 53 := by norm_num

private theorem pc59 : Nat.Prime 59 := by norm_num

private theorem pc61 : Nat.Prime 61 := by norm_num

private theorem pc67 : Nat.Prime 67 := by norm_num

private theorem pc71 : Nat.Prime 71 := by norm_num

private theorem pc73 : Nat.Prime 73 := by norm_num

private theorem pc89 : Nat.Prime 89 := by norm_num

private theorem pc97 : Nat.Prime 97 := by norm_num

private theorem pc107 : Nat.Prime 107 := by norm_num

private theorem pc113 : Nat.Prime 113 := by norm_num

private theorem pc127 : Nat.Prime 127 := by norm_num

private theorem pc131 : Nat.Prime 131 := by norm_num

private theorem pc139 : Nat.Prime 139 := by norm_num

private theorem pc149 : Nat.Prime 149 := by norm_num

private theorem pc151 : Nat.Prime 151 := by norm_num

private theorem pc179 : Nat.Prime 179 := by norm_num

private theorem pc193 : Nat.Prime 193 := by norm_num

private theorem pc197 : Nat.Prime 197 := by norm_num

private theorem pc211 : Nat.Prime 211 := by norm_num

private theorem pc227 : Nat.Prime 227 := by norm_num

private theorem pc233 : Nat.Prime 233 := by norm_num

private theorem pc241 : Nat.Prime 241 := by norm_num

private theorem pc263 : Nat.Prime 263 := by norm_num

private theorem pc313 : Nat.Prime 313 := by norm_num

private theorem pc379 : Nat.Prime 379 := by norm_num

private theorem pc421 : Nat.Prime 421 := by norm_num

private theorem pc439 : Nat.Prime 439 := by norm_num

private theorem pc443 : Nat.Prime 443 := by norm_num

private theorem pc449 : Nat.Prime 449 := by norm_num

private theorem pc463 : Nat.Prime 463 := by norm_num

private theorem pc499 : Nat.Prime 499 := by norm_num

private theorem pc509 : Nat.Prime 509 := by norm_num

private theorem pc569 : Nat.Prime 569 := by norm_num

private theorem pc601 : Nat.Prime 601 := by norm_num

private theorem pc619 : Nat.Prime 619 := by norm_num

private theorem pc641 : Nat.Prime 641 := by norm_num

private theorem pc967 : Nat.Prime 967 := by norm_num

private theorem pc1117 : Nat.Prime 1117 := by norm_num

private theorem pc1123 : Nat.Prime 1123 := by norm_num

private theorem pc1151 : Nat.Prime 1151 := by norm_num

private theorem pc1693 : Nat.Prime 1693 := by norm_num

private theorem pc1787 : Nat.Prime 1787 := by norm_num

private theorem pc1801 : Nat.Prime 1801 := by norm_num

set_option maxRecDepth 6000 in
private theorem pc2113 : Nat.Prime 2113 := by
  apply lucas_rows (a := 5) (k := 12) [(2, 6), (3, 1), (11, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc11
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc2297 : Nat.Prime 2297 := by
  apply lucas_rows (a := 5) (k := 12) [(2, 3), (7, 1), (41, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc7
    · exact pc41
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc2549 : Nat.Prime 2549 := by
  apply lucas_rows (a := 2) (k := 12) [(2, 2), (7, 2), (13, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc7
    · exact pc13
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc2699 : Nat.Prime 2699 := by
  apply lucas_rows (a := 2) (k := 12) [(2, 1), (19, 1), (71, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc19
    · exact pc71
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc2719 : Nat.Prime 2719 := by
  apply lucas_rows (a := 3) (k := 12) [(2, 1), (3, 2), (151, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc151
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc2797 : Nat.Prime 2797 := by
  apply lucas_rows (a := 2) (k := 12) [(2, 2), (3, 1), (233, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc233
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc3187 : Nat.Prime 3187 := by
  apply lucas_rows (a := 2) (k := 12) [(2, 1), (3, 3), (59, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc59
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc3221 : Nat.Prime 3221 := by
  apply lucas_rows (a := 10) (k := 12) [(2, 2), (5, 1), (7, 1), (23, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc5
    · exact pc7
    · exact pc23
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc3499 : Nat.Prime 3499 := by
  apply lucas_rows (a := 2) (k := 12) [(2, 1), (3, 1), (11, 1), (53, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc11
    · exact pc53
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc3541 : Nat.Prime 3541 := by
  apply lucas_rows (a := 7) (k := 12) [(2, 2), (3, 1), (5, 1), (59, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc5
    · exact pc59
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc3613 : Nat.Prime 3613 := by
  apply lucas_rows (a := 2) (k := 12) [(2, 2), (3, 1), (7, 1), (43, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc7
    · exact pc43
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc3853 : Nat.Prime 3853 := by
  apply lucas_rows (a := 2) (k := 12) [(2, 2), (3, 2), (107, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc107
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc4297 : Nat.Prime 4297 := by
  apply lucas_rows (a := 5) (k := 13) [(2, 3), (3, 1), (179, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc179
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc4721 : Nat.Prime 4721 := by
  apply lucas_rows (a := 6) (k := 13) [(2, 4), (5, 1), (59, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc5
    · exact pc59
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc4957 : Nat.Prime 4957 := by
  apply lucas_rows (a := 2) (k := 13) [(2, 2), (3, 1), (7, 1), (59, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc7
    · exact pc59
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc5003 : Nat.Prime 5003 := by
  apply lucas_rows (a := 2) (k := 13) [(2, 1), (41, 1), (61, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc41
    · exact pc61
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc5081 : Nat.Prime 5081 := by
  apply lucas_rows (a := 3) (k := 13) [(2, 3), (5, 1), (127, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc5
    · exact pc127
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc5399 : Nat.Prime 5399 := by
  apply lucas_rows (a := 7) (k := 13) [(2, 1), (2699, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc2699
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc6907 : Nat.Prime 6907 := by
  apply lucas_rows (a := 2) (k := 13) [(2, 1), (3, 1), (1151, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc1151
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc10007 : Nat.Prime 10007 := by
  apply lucas_rows (a := 5) (k := 14) [(2, 1), (5003, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc5003
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc10163 : Nat.Prime 10163 := by
  apply lucas_rows (a := 2) (k := 14) [(2, 1), (5081, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc5081
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc10243 : Nat.Prime 10243 := by
  apply lucas_rows (a := 7) (k := 14) [(2, 1), (3, 2), (569, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc569
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc15289 : Nat.Prime 15289 := by
  apply lucas_rows (a := 11) (k := 14) [(2, 3), (3, 1), (7, 2), (13, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc7
    · exact pc13
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc15413 : Nat.Prime 15413 := by
  apply lucas_rows (a := 2) (k := 14) [(2, 2), (3853, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc3853
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc16829 : Nat.Prime 16829 := by
  apply lucas_rows (a := 2) (k := 15) [(2, 2), (7, 1), (601, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc7
    · exact pc601
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc20327 : Nat.Prime 20327 := by
  apply lucas_rows (a := 5) (k := 15) [(2, 1), (10163, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc10163
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc25357 : Nat.Prime 25357 := by
  apply lucas_rows (a := 2) (k := 15) [(2, 2), (3, 1), (2113, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc2113
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc29633 : Nat.Prime 29633 := by
  apply lucas_rows (a := 3) (k := 15) [(2, 6), (463, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc463
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc32189 : Nat.Prime 32189 := by
  apply lucas_rows (a := 2) (k := 15) [(2, 2), (13, 1), (619, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc13
    · exact pc619
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc79841 : Nat.Prime 79841 := by
  apply lucas_rows (a := 3) (k := 17) [(2, 5), (5, 1), (499, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc5
    · exact pc499
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc91397 : Nat.Prime 91397 := by
  apply lucas_rows (a := 2) (k := 17) [(2, 2), (73, 1), (313, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc73
    · exact pc313
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc103813 : Nat.Prime 103813 := by
  apply lucas_rows (a := 6) (k := 17) [(2, 2), (3, 1), (41, 1), (211, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc41
    · exact pc211
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc103837 : Nat.Prime 103837 := by
  apply lucas_rows (a := 5) (k := 17) [(2, 2), (3, 1), (17, 1), (509, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc17
    · exact pc509
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc122399 : Nat.Prime 122399 := by
  apply lucas_rows (a := 7) (k := 17) [(2, 1), (19, 1), (3221, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc19
    · exact pc3221
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc128189 : Nat.Prime 128189 := by
  apply lucas_rows (a := 2) (k := 17) [(2, 2), (73, 1), (439, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc73
    · exact pc439
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc128663 : Nat.Prime 128663 := by
  apply lucas_rows (a := 5) (k := 17) [(2, 1), (23, 1), (2797, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc23
    · exact pc2797
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc141481 : Nat.Prime 141481 := by
  apply lucas_rows (a := 11) (k := 18) [(2, 3), (3, 3), (5, 1), (131, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc5
    · exact pc131
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc159683 : Nat.Prime 159683 := by
  apply lucas_rows (a := 2) (k := 18) [(2, 1), (79841, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc79841
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc184957 : Nat.Prime 184957 := by
  apply lucas_rows (a := 2) (k := 18) [(2, 2), (3, 1), (15413, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc15413
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc194167 : Nat.Prime 194167 := by
  apply lucas_rows (a := 6) (k := 18) [(2, 1), (3, 2), (7, 1), (23, 1), (67, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc7
    · exact pc23
    · exact pc67
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc212869 : Nat.Prime 212869 := by
  apply lucas_rows (a := 2) (k := 18) [(2, 2), (3, 6), (73, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc73
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc272809 : Nat.Prime 272809 := by
  apply lucas_rows (a := 7) (k := 19) [(2, 3), (3, 4), (421, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc421
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc275201 : Nat.Prime 275201 := by
  apply lucas_rows (a := 6) (k := 19) [(2, 8), (5, 2), (43, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc5
    · exact pc43
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc644411 : Nat.Prime 644411 := by
  apply lucas_rows (a := 14) (k := 20) [(2, 1), (5, 1), (13, 1), (4957, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc5
    · exact pc13
    · exact pc4957
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc739829 : Nat.Prime 739829 := by
  apply lucas_rows (a := 2) (k := 20) [(2, 2), (184957, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc184957
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc1025513 : Nat.Prime 1025513 := by
  apply lucas_rows (a := 3) (k := 20) [(2, 3), (128189, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc128189
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc1132639 : Nat.Prime 1132639 := by
  apply lucas_rows (a := 3) (k := 21) [(2, 1), (3, 1), (13, 2), (1117, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc13
    · exact pc1117
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc1490171 : Nat.Prime 1490171 := by
  apply lucas_rows (a := 6) (k := 21) [(2, 1), (5, 1), (11, 1), (19, 1), (23, 1), (31, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc5
    · exact pc11
    · exact pc19
    · exact pc23
    · exact pc31
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc1540949 : Nat.Prime 1540949 := by
  apply lucas_rows (a := 2) (k := 21) [(2, 2), (17, 2), (31, 1), (43, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc17
    · exact pc31
    · exact pc43
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc4363889 : Nat.Prime 4363889 := by
  apply lucas_rows (a := 3) (k := 23) [(2, 4), (107, 1), (2549, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc107
    · exact pc2549
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc4631867 : Nat.Prime 4631867 := by
  apply lucas_rows (a := 2) (k := 23) [(2, 1), (641, 1), (3613, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc641
    · exact pc3613
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc13631489 : Nat.Prime 13631489 := by
  apply lucas_rows (a := 15) (k := 24) [(2, 20), (13, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc13
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc20387503 : Nat.Prime 20387503 := by
  apply lucas_rows (a := 3) (k := 25) [(2, 1), (3, 2), (1132639, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc1132639
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc21523361 : Nat.Prime 21523361 := by
  apply lucas_rows (a := 6) (k := 25) [(2, 5), (5, 1), (17, 1), (41, 1), (193, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc5
    · exact pc17
    · exact pc41
    · exact pc193
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc25049627 : Nat.Prime 25049627 := by
  apply lucas_rows (a := 2) (k := 25) [(2, 1), (7, 1), (379, 1), (4721, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc7
    · exact pc379
    · exact pc4721
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc71225809 : Nat.Prime 71225809 := by
  apply lucas_rows (a := 13) (k := 27) [(2, 4), (3, 1), (73, 1), (20327, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc73
    · exact pc20327
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc99622693 : Nat.Prime 99622693 := by
  apply lucas_rows (a := 5) (k := 27) [(2, 2), (3, 2), (13, 1), (212869, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc13
    · exact pc212869
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc103813001 : Nat.Prime 103813001 := by
  apply lucas_rows (a := 3) (k := 27) [(2, 3), (5, 3), (103813, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc5
    · exact pc103813
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc134382593 : Nat.Prime 134382593 := by
  apply lucas_rows (a := 5) (k := 28) [(2, 10), (19, 1), (6907, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc19
    · exact pc6907
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc155189249 : Nat.Prime 155189249 := by
  apply lucas_rows (a := 6) (k := 28) [(2, 22), (37, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc37
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc3221225473 : Nat.Prime 3221225473 := by
  apply lucas_rows (a := 5) (k := 32) [(2, 30), (3, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc3
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc23486268919 : Nat.Prime 23486268919 := by
  apply lucas_rows (a := 3) (k := 35) [(2, 1), (3, 1), (7, 1), (29, 2), (31, 1), (89, 1), (241, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc7
    · exact pc29
    · exact pc31
    · exact pc89
    · exact pc241
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc77309411329 : Nat.Prime 77309411329 := by
  apply lucas_rows (a := 7) (k := 37) [(2, 33), (3, 2)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc3
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc94312369069 : Nat.Prime 94312369069 := by
  apply lucas_rows (a := 6) (k := 37) [(2, 2), (3, 1), (1801, 1), (4363889, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc1801
    · exact pc4363889
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc206158430209 : Nat.Prime 206158430209 := by
  apply lucas_rows (a := 22) (k := 38) [(2, 36), (3, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc3
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc424410304141 : Nat.Prime 424410304141 := by
  apply lucas_rows (a := 2) (k := 39) [(2, 2), (3, 2), (5, 1), (3187, 1), (739829, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc5
    · exact pc3187
    · exact pc739829
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc2858057432561 : Nat.Prime 2858057432561 := by
  apply lucas_rows (a := 3) (k := 42) [(2, 4), (5, 1), (11, 2), (43, 2), (159683, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc5
    · exact pc11
    · exact pc43
    · exact pc159683
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc4638564679681 : Nat.Prime 4638564679681 := by
  apply lucas_rows (a := 17) (k := 43) [(2, 35), (3, 3), (5, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc5
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc6597069766657 : Nat.Prime 6597069766657 := by
  apply lucas_rows (a := 5) (k := 43) [(2, 41), (3, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc3
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc13015106931523 : Nat.Prime 13015106931523 := by
  apply lucas_rows (a := 2) (k := 44) [(2, 1), (3, 1), (23, 1), (94312369069, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc23
    · exact pc94312369069
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc42000192859967 : Nat.Prime 42000192859967 := by
  apply lucas_rows (a := 10) (k := 46) [(2, 1), (11, 1), (17, 1), (19, 1), (43, 1), (1123, 1), (122399, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc11
    · exact pc17
    · exact pc19
    · exact pc43
    · exact pc1123
    · exact pc122399
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc46179488366593 : Nat.Prime 46179488366593 := by
  apply lucas_rows (a := 11) (k := 46) [(2, 41), (3, 1), (7, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc7
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc50474455662593 : Nat.Prime 50474455662593 := by
  apply lucas_rows (a := 5) (k := 46) [(2, 35), (13, 1), (113, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc13
    · exact pc113
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc50936852403113 : Nat.Prime 50936852403113 := by
  apply lucas_rows (a := 3) (k := 46) [(2, 3), (13, 1), (3541, 1), (4297, 1), (32189, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc13
    · exact pc3541
    · exact pc4297
    · exact pc32189
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc71223061199629 : Nat.Prime 71223061199629 := by
  apply lucas_rows (a := 6) (k := 47) [(2, 2), (3, 1), (13, 1), (197, 1), (25357, 1), (91397, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc13
    · exact pc197
    · exact pc25357
    · exact pc91397
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc284892244798517 : Nat.Prime 284892244798517 := by
  apply lucas_rows (a := 2) (k := 49) [(2, 2), (71223061199629, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc71223061199629
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc911220261519361 : Nat.Prime 911220261519361 := by
  apply lucas_rows (a := 22) (k := 50) [(2, 38), (3, 1), (5, 1), (13, 1), (17, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc5
    · exact pc13
    · exact pc17
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc926510094425921 : Nat.Prime 926510094425921 := by
  apply lucas_rows (a := 7) (k := 50) [(2, 6), (5, 1), (17, 1), (41, 1), (193, 1), (21523361, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc5
    · exact pc17
    · exact pc41
    · exact pc193
    · exact pc21523361
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc7881299347898369 : Nat.Prime 7881299347898369 := by
  apply lucas_rows (a := 6) (k := 53) [(2, 50), (7, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc7
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc8468256208273409 : Nat.Prime 8468256208273409 := by
  apply lucas_rows (a := 6) (k := 53) [(2, 14), (151, 1), (2297, 1), (1490171, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc151
    · exact pc2297
    · exact pc1490171
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc13004161318152551 : Nat.Prime 13004161318152551 := by
  apply lucas_rows (a := 7) (k := 54) [(2, 1), (5, 2), (7, 1), (13, 1), (2858057432561, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc5
    · exact pc7
    · exact pc13
    · exact pc2858057432561
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc15586676835352577 : Nat.Prime 15586676835352577 := by
  apply lucas_rows (a := 5) (k := 54) [(2, 45), (443, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc443
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc16044073672507393 : Nat.Prime 16044073672507393 := by
  apply lucas_rows (a := 5) (k := 54) [(2, 48), (3, 1), (19, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc19
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc180143985094819841 : Nat.Prime 180143985094819841 := by
  apply lucas_rows (a := 6) (k := 58) [(2, 55), (5, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact pc2
    · exact pc5
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc891712726219358209 : Nat.Prime 891712726219358209 := by
  apply lucas_rows (a := 7) (k := 60) [(2, 53), (3, 2), (11, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc11
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc951901181416549122049 : Nat.Prime 951901181416549122049 := by
  apply lucas_rows (a := 13) (k := 70) [(2, 18), (3, 2), (31, 1), (13015106931523, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc31
    · exact pc13015106931523
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc11938706232886612075417 : Nat.Prime 11938706232886612075417 := by
  apply lucas_rows (a := 5) (k := 74) [(2, 3), (3, 1), (13, 1), (19, 1), (59, 1), (194167, 1), (272809, 1), (644411, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc13
    · exact pc19
    · exact pc59
    · exact pc194167
    · exact pc272809
    · exact pc644411
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc95867708233338231742548383 : Nat.Prime 95867708233338231742548383 := by
  apply lucas_rows (a := 5) (k := 87) [(2, 1), (37, 1), (99622693, 1), (13004161318152551, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc37
    · exact pc99622693
    · exact pc13004161318152551
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc746809447137704825274451903571 : Nat.Prime 746809447137704825274451903571 := by
  apply lucas_rows (a := 2) (k := 100) [(2, 1), (5, 1), (19, 1), (41, 1), (95867708233338231742548383, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc5
    · exact pc19
    · exact pc41
    · exact pc95867708233338231742548383
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc1716841910146256242328924544641 : Nat.Prime 1716841910146256242328924544641 := by
  apply lucas_rows (a := 6) (k := 101) [(2, 7), (5, 1), (17, 1), (41, 1), (193, 1), (21523361, 1), (926510094425921, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc5
    · exact pc17
    · exact pc41
    · exact pc193
    · exact pc21523361
    · exact pc926510094425921
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 6000 in
private theorem pc48453474888340457194894615152904765441 : Nat.Prime 48453474888340457194894615152904765441 := by
  apply lucas_rows (a := 13) (k := 126) [(2, 17), (3, 2), (5, 1), (11, 1), (746809447137704825274451903571, 1)] (by decide) (by decide) (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact pc2
    · exact pc3
    · exact pc5
    · exact pc11
    · exact pc746809447137704825274451903571
  · decide +kernel
  · decide +kernel

private theorem exclude_layer {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2^m+1)*(1+3^e)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^e*(∏ p ∈ P, p)) :
    ∀ j ∈ ([6, 7, 9, 13, 14, 15, 19, 21, 26, 29, 31, 32, 34, 36, 38, 39, 44, 45, 49, 51, 54] : List ℕ), e % (2 * 2^j) ≠ 2^j := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨edge, _, unique, _, _, square, seed, _⟩ := facts hP hK bal
  have start {j p : ℕ} (cls : e % (2 * 2^j) = 2^j) (pr : p.Prime) (gt : 3 < p)
      (res : (((fun x : ℕ => x^2%p)^[j] (3%p))+1)%p = 0) : p ∈ P :=
    seed p pr (by omega) (by simpa using (show p ≠ 3 by omega))
      ((dyadic_seed res).trans (one_add_pow_dvd_of_odd_mul cls))
  have follow {r p : ℕ} (pr : r.Prime) (gt : 3 < r) (mem : p ∈ P) (div : r ∣ p+1) : r ∈ P :=
    edge r pr (by omega) (by simpa using (show r ≠ 3 by omega)) p mem div
  intro j hj cls
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have g1716841910146256242328924544641 : 1716841910146256242328924544641 ∈ P := start cls pc1716841910146256242328924544641 (by decide) (by decide +kernel)
    exact square 7 pc7 (by decide) (by decide) 1716841910146256242328924544641 g1716841910146256242328924544641 (by decide)
  · have g275201 : 275201 ∈ P := start cls pc275201 (by decide) (by decide +kernel)
    have g15289 : 15289 ∈ P := follow pc15289 (by decide) g275201 (by decide)
    have g139 : 139 ∈ P := follow pc139 (by decide) g15289 (by decide)
    exact (by decide : 15289 ≠ 139) (unique 5 pc5 (by decide) (by decide) 15289 g15289 139 g139 (by decide) (by decide))
  · have g134382593 : 134382593 ∈ P := start cls pc134382593 (by decide) (by decide +kernel)
    have g3499 : 3499 ∈ P := follow pc3499 (by decide) g134382593 (by decide)
    exact square 5 pc5 (by decide) (by decide) 3499 g3499 (by decide)
  · have g8468256208273409 : 8468256208273409 ∈ P := start cls pc8468256208273409 (by decide) (by decide +kernel)
    have g141481 : 141481 ∈ P := follow pc141481 (by decide) g8468256208273409 (by decide)
    have g59 : 59 ∈ P := follow pc59 (by decide) g141481 (by decide)
    exact (by decide : 8468256208273409 ≠ 59) (unique 5 pc5 (by decide) (by decide) 8468256208273409 g8468256208273409 59 g59 (by decide) (by decide))
  · have g48453474888340457194894615152904765441 : 48453474888340457194894615152904765441 ∈ P := start cls pc48453474888340457194894615152904765441 (by decide) (by decide +kernel)
    have g11938706232886612075417 : 11938706232886612075417 ∈ P := follow pc11938706232886612075417 (by decide) g48453474888340457194894615152904765441 (by decide)
    have g193 : 193 ∈ P := follow pc193 (by decide) g11938706232886612075417 (by decide)
    have g97 : 97 ∈ P := follow pc97 (by decide) g193 (by decide)
    exact square 7 pc7 (by decide) (by decide) 97 g97 (by decide)
  · have g951901181416549122049 : 951901181416549122049 ∈ P := start cls pc951901181416549122049 (by decide) (by decide +kernel)
    exact square 5 pc5 (by decide) (by decide) 951901181416549122049 g951901181416549122049 (by decide)
  · have g13631489 : 13631489 ∈ P := start cls pc13631489 (by decide) (by decide +kernel)
    have g16829 : 16829 ∈ P := follow pc16829 (by decide) g13631489 (by decide)
    exact (by decide : 13631489 ≠ 16829) (unique 5 pc5 (by decide) (by decide) 13631489 g13631489 16829 g16829 (by decide) (by decide))
  · have g155189249 : 155189249 ∈ P := start cls pc155189249 (by decide) (by decide +kernel)
    exact square 5 pc5 (by decide) (by decide) 155189249 g155189249 (by decide)
  · have g3221225473 : 3221225473 ∈ P := start cls pc3221225473 (by decide) (by decide +kernel)
    have g20387503 : 20387503 ∈ P := follow pc20387503 (by decide) g3221225473 (by decide)
    have g29633 : 29633 ∈ P := follow pc29633 (by decide) g20387503 (by decide)
    have g449 : 449 ∈ P := follow pc449 (by decide) g29633 (by decide)
    exact square 5 pc5 (by decide) (by decide) 449 g449 (by decide)
  · have g77309411329 : 77309411329 ∈ P := start cls pc77309411329 (by decide) (by decide +kernel)
    have g1540949 : 1540949 ∈ P := follow pc1540949 (by decide) g77309411329 (by decide)
    exact square 5 pc5 (by decide) (by decide) 1540949 g1540949 (by decide)
  · have g4638564679681 : 4638564679681 ∈ P := start cls pc4638564679681 (by decide) (by decide +kernel)
    have g4631867 : 4631867 ∈ P := follow pc4631867 (by decide) g4638564679681 (by decide)
    have g128663 : 128663 ∈ P := follow pc128663 (by decide) g4631867 (by decide)
    have g1787 : 1787 ∈ P := follow pc1787 (by decide) g128663 (by decide)
    have g149 : 149 ∈ P := follow pc149 (by decide) g1787 (by decide)
    exact square 5 pc5 (by decide) (by decide) 149 g149 (by decide)
  · have g206158430209 : 206158430209 ∈ P := start cls pc206158430209 (by decide) (by decide +kernel)
    have g25049627 : 25049627 ∈ P := follow pc25049627 (by decide) g206158430209 (by decide)
    have g1693 : 1693 ∈ P := follow pc1693 (by decide) g25049627 (by decide)
    exact square 11 pc11 (by decide) (by decide) 1693 g1693 (by decide)
  · have g50474455662593 : 50474455662593 ∈ P := start cls pc50474455662593 (by decide) (by decide +kernel)
    have g103837 : 103837 ∈ P := follow pc103837 (by decide) g50474455662593 (by decide)
    have g1025513 : 1025513 ∈ P := follow pc1025513 (by decide) g50474455662593 (by decide)
    exact (by decide : 103837 ≠ 1025513) (unique 7 pc7 (by decide) (by decide) 103837 g103837 1025513 g1025513 (by decide) (by decide))
  · have g911220261519361 : 911220261519361 ∈ P := start cls pc911220261519361 (by decide) (by decide +kernel)
    have g19 : 19 ∈ P := follow pc19 (by decide) g911220261519361 (by decide)
    have g23486268919 : 23486268919 ∈ P := follow pc23486268919 (by decide) g911220261519361 (by decide)
    exact (by decide : 19 ≠ 23486268919) (unique 5 pc5 (by decide) (by decide) 19 g19 23486268919 g23486268919 (by decide) (by decide))
  · have g6597069766657 : 6597069766657 ∈ P := start cls pc6597069766657 (by decide) (by decide +kernel)
    have g10243 : 10243 ∈ P := follow pc10243 (by decide) g6597069766657 (by decide)
    have g13 : 13 ∈ P := follow pc13 (by decide) g10243 (by decide)
    exact (by decide : 6597069766657 ≠ 13) (unique 7 pc7 (by decide) (by decide) 6597069766657 g6597069766657 13 g13 (by decide) (by decide))
  · have g46179488366593 : 46179488366593 ∈ P := start cls pc46179488366593 (by decide) (by decide +kernel)
    have g263 : 263 ∈ P := follow pc263 (by decide) g46179488366593 (by decide)
    exact (by decide : 46179488366593 ≠ 263) (unique 11 pc11 (by decide) (by decide) 46179488366593 g46179488366593 263 g263 (by decide) (by decide))
  · have g15586676835352577 : 15586676835352577 ∈ P := start cls pc15586676835352577 (by decide) (by decide +kernel)
    have g50936852403113 : 50936852403113 ∈ P := follow pc50936852403113 (by decide) g15586676835352577 (by decide)
    have g71225809 : 71225809 ∈ P := follow pc71225809 (by decide) g50936852403113 (by decide)
    have g89 : 89 ∈ P := follow pc89 (by decide) g71225809 (by decide)
    exact (by decide : 71225809 ≠ 89) (unique 5 pc5 (by decide) (by decide) 71225809 g71225809 89 g89 (by decide) (by decide))
  · have g16044073672507393 : 16044073672507393 ∈ P := start cls pc16044073672507393 (by decide) (by decide +kernel)
    have g42000192859967 : 42000192859967 ∈ P := follow pc42000192859967 (by decide) g16044073672507393 (by decide)
    have g967 : 967 ∈ P := follow pc967 (by decide) g42000192859967 (by decide)
    exact square 11 pc11 (by decide) (by decide) 967 g967 (by decide)
  · have g7881299347898369 : 7881299347898369 ∈ P := start cls pc7881299347898369 (by decide) (by decide +kernel)
    have g424410304141 : 424410304141 ∈ P := follow pc424410304141 (by decide) g7881299347898369 (by decide)
    have g5399 : 5399 ∈ P := follow pc5399 (by decide) g424410304141 (by decide)
    exact square 5 pc5 (by decide) (by decide) 5399 g5399 (by decide)
  · have g891712726219358209 : 891712726219358209 ∈ P := start cls pc891712726219358209 (by decide) (by decide +kernel)
    have g284892244798517 : 284892244798517 ∈ P := follow pc284892244798517 (by decide) g891712726219358209 (by decide)
    have g2719 : 2719 ∈ P := follow pc2719 (by decide) g284892244798517 (by decide)
    exact (by decide : 891712726219358209 ≠ 2719) (unique 5 pc5 (by decide) (by decide) 891712726219358209 g891712726219358209 2719 g2719 (by decide) (by decide))
  · have g180143985094819841 : 180143985094819841 ∈ P := start cls pc180143985094819841 (by decide) (by decide +kernel)
    have g10007 : 10007 ∈ P := follow pc10007 (by decide) g180143985094819841 (by decide)
    have g139 : 139 ∈ P := follow pc139 (by decide) g10007 (by decide)
    have g103813001 : 103813001 ∈ P := follow pc103813001 (by decide) g180143985094819841 (by decide)
    have g227 : 227 ∈ P := follow pc227 (by decide) g103813001 (by decide)
    have g19 : 19 ∈ P := follow pc19 (by decide) g227 (by decide)
    exact (by decide : 139 ≠ 19) (unique 5 pc5 (by decide) (by decide) 139 g139 19 g19 (by decide) (by decide))


private theorem grows {p r : ℕ} (pp : p.Prime) (rp : r.Prime) (p2 : p ≠ 2) (r2 : r ≠ 2)
    (d : p ∣ r+1) : p < r := by
  have dp := Nat.le_of_dvd (Nat.succ_pos _) d
  have op := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have orr := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  have ne : p ≠ r := by
    rintro rfl
    have h : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp d
    exact pp.ne_one (Nat.dvd_one.mp h)
  omega

private theorem large_binary_root {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2^m+1)*(1+3^e)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^e*(∏ p ∈ P, p))
    (eb : 1+3^e ≤ b) {p : ℕ} (pm : p ∈ P) (large : b < p) :
    ∃ r ∈ P, b < r ∧ r ∣ 2^m+1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y ∈ P ∧ x ∣ y+1) p r := by
  classical
  let A := P.filter (fun r => Relation.ReflTransGen (fun x y : ℕ => y ∈ P ∧ x ∣ y+1) p r)
  have pa : p ∈ A := Finset.mem_filter.mpr ⟨pm, Relation.ReflTransGen.refl⟩
  let r := A.max' ⟨p,pa⟩
  have ra : r ∈ A := Finset.max'_mem _ _
  obtain ⟨rm,path⟩ := Finset.mem_filter.mp ra
  have bound : b < r := large.trans_le (Finset.le_max' A p pa)
  refine ⟨r,rm,bound,?_,path⟩
  have base : r ∣ ∏ x ∈ P, x := Finset.dvd_prod_of_mem (fun x => x) rm
  have numerator : r ∣ (2^m+1)*(1+3^e)*∏ x ∈ P, (x+1) := by
    rw [bal]
    exact base.mul_left _
  rcases (hP r rm).1.dvd_mul.mp numerator with hr | hr
  · rcases (hP r rm).1.dvd_mul.mp hr with binary | ternary
    · exact binary
    · have := Nat.le_of_dvd (by positivity : 0 < 1+3^e) ternary
      omega
  · obtain ⟨q,qm,d⟩ := (Prime.dvd_finsetProd_iff (hP r rm).1.prime _).mp hr
    have aq : q ∈ A := Finset.mem_filter.mpr ⟨qm,path.tail ⟨qm,d⟩⟩
    exact False.elim ((grows (hP r rm).1 (hP q qm).1 (hP r rm).2 (hP q qm).2 d).not_ge
      (Finset.le_max' A q aq))

private theorem component_count {m e b t L D : ℕ} {P G : Finset ℕ} (sub : G ⊆ P)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2^m+1)*(1+3^e)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^e*(∏ p ∈ P, p))
    (eb : 1+3^e ≤ b) (other : (P \ G).card ≤ t)
    (roots : (G.filter (fun r => b < r ∧ r ∣ 2^m+1)).card ≤ L)
    (parts : ∀ r ∈ P, b < r → r ∣ 2^m+1 →
      (G.filter (fun p => b < p ∧ p ≠ r ∧
        Relation.ReflTransGen (fun x y : ℕ => y ∈ P ∧ x ∣ y+1) p r)).card ≤ D) :
    G.card ≤ b+1+(L+t)*(D+1) := by
  classical
  let R := P.filter (fun r => b < r ∧ r ∣ 2^m+1)
  let T := fun r => G.filter (fun p => b < p ∧ p ≠ r ∧
    Relation.ReflTransGen (fun x y : ℕ => y ∈ P ∧ x ∣ y+1) p r)
  have rootSub : R ⊆ G.filter (fun r => b < r ∧ r ∣ 2^m+1) ∪ (P \ G) := by
    intro r hr
    obtain ⟨hp,hg⟩ := Finset.mem_filter.mp hr
    by_cases h : r ∈ G
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hg⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp,h⟩)
  have cr : R.card ≤ L+t := (Finset.card_le_card rootSub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add roots other))
  have cover : G ⊆ Finset.range (b+1) ∪ R.biUnion (fun r => insert r (T r)) := by
    intro p pg
    by_cases small : p ≤ b
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    obtain ⟨r,rm,rb,rd,path⟩ := large_binary_root hP bal eb (sub pg) (by omega)
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨r,Finset.mem_filter.mpr ⟨rm,rb,rd⟩,?_⟩
    by_cases eq : p = r
    · simp [eq]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨pg,by omega,eq,path⟩)
  have widths : ∀ r ∈ R, (insert r (T r)).card ≤ D+1 := by
    intro r hr
    obtain ⟨rm,rb,rd⟩ := Finset.mem_filter.mp hr
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (parts r rm rb rd) 1)
  calc
    G.card ≤ (Finset.range (b+1) ∪ R.biUnion (fun r => insert r (T r))).card := Finset.card_le_card cover
    _ ≤ (Finset.range (b+1)).card + (R.biUnion (fun r => insert r (T r))).card := Finset.card_union_le _ _
    _ ≤ b+1+∑ r ∈ R, (insert r (T r)).card := by rw [Finset.card_range]; gcongr; exact Finset.card_biUnion_le
    _ ≤ b+1+∑ _r ∈ R, (D+1) := by gcongr with r hr; exact widths r hr
    _ ≤ b+1+(L+t)*(D+1) := by simpa [nsmul_eq_mul] using Nat.add_le_add_left (Nat.mul_le_mul_right (D+1) cr) (b+1)


private theorem restrict_exponent {e : ℕ} (div : 64 ∣ e) (pos : 64 ≤ e)
    (d8 : e % 512 ≠ 256) (d10 : e % 2048 ≠ 1024) (d11 : e % 4096 ≠ 2048)
    (rows : ∀ j ∈ ([6, 7, 9, 13, 14, 15, 19, 21, 26, 29, 31, 32, 34, 36, 38, 39, 44, 45, 49, 51, 54] : List ℕ), e % (2 * 2^j) ≠ 2^j) :
    4096 ≤ e ∧ (e % 8192 = 4096 ∨ 65536 ∣ e) ∧
      ∀ j ∈ ([19, 21, 26, 29, 31, 32, 34, 36, 38, 39, 44, 45, 49, 51, 54] : List ℕ), e % (2 * 2^j) ≠ 2^j := by
  have d6 : e % 128 ≠ 64 := rows 6 (by decide)
  have d7 : e % 256 ≠ 128 := rows 7 (by decide)
  have d9 : e % 1024 ≠ 512 := rows 9 (by decide)
  have d13 : e % 16384 ≠ 8192 := rows 13 (by decide)
  have d14 : e % 32768 ≠ 16384 := rows 14 (by decide)
  have d15 : e % 65536 ≠ 32768 := rows 15 (by decide)
  have step {d : ℕ} (h : d ∣ e) (hn : e % (2*d) ≠ d) : 2*d ∣ e := by
    have dp : 0 < d := Nat.pos_of_dvd_of_pos h (by omega)
    obtain ⟨k,hk⟩ := h
    rcases Nat.even_or_odd k with ⟨v,hv⟩ | ⟨v,hv⟩
    · exact ⟨v, by rw [hk,hv]; ring⟩
    · exfalso
      apply hn
      rw [hk,hv,show d*(2*v+1)=d+v*(2*d) by ring, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (by omega)
  have q7 : 128 ∣ e := step div d6
  have q8 : 256 ∣ e := step q7 d7
  have q9 : 512 ∣ e := step q8 d8
  have q10 : 1024 ∣ e := step q9 d9
  have q11 : 2048 ∣ e := step q10 d10
  have q12 : 4096 ∣ e := step q11 d11
  refine ⟨Nat.le_of_dvd (by omega) q12, ?_, ?_⟩
  · by_cases h : e % 8192 = 4096
    · exact Or.inl h
    · have q13 : 8192 ∣ e := step q12 h
      have q14 : 16384 ∣ e := step q13 d13
      have q15 : 32768 ∣ e := step q14 d14
      exact Or.inr (step q15 d15)
  · intro j hj
    apply rows j
    exact (show ([19, 21, 26, 29, 31, 32, 34, 36, 38, 39, 44, 45, 49, 51, 54] : List ℕ) ⊆ [6, 7, 9, 13, 14, 15, 19, 21, 26, 29, 31, 32, 34, 36, 38, 39, 44, 45, 49, 51, 54] by decide) hj

/-- Selected ordinary prime divisors of the binary factor above the ternary factor. -/
def H1 : Prop :=
  ∀ E : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 ≤ E →
    (4096 ≤ n.factorization 3 ∧
      (n.factorization 3 % 8192 = 4096 ∨ 65536 ∣ n.factorization 3) ∧
      ∀ j ∈ ([19, 21, 26, 29, 31, 32, 34, 36, 38, 39, 44, 45, 49, 51, 54] : List ℕ), n.factorization 3 % (2 * 2^j) ≠ 2^j) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 194, 196} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
    let G := P.filter (fun p => p%3 = 1 ∧ ∀ q ∈ P, q%3 = 2 → ¬ q ∣ p+1)
    let b := 1 + 3^(n.factorization 3)
    (G.filter (fun r => b < r ∧ r ∣ 2^(n.factorization 2)+1)).card ≤ K

/-- Large selected strict descendants of one specified binary root. -/
def H2 : Prop :=
  ∀ E : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 ≤ E →
    (4096 ≤ n.factorization 3 ∧
      (n.factorization 3 % 8192 = 4096 ∨ 65536 ∣ n.factorization 3) ∧
      ∀ j ∈ ([19, 21, 26, 29, 31, 32, 34, 36, 38, 39, 44, 45, 49, 51, 54] : List ℕ), n.factorization 3 % (2 * 2^j) ≠ 2^j) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 194, 196} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
    let G := P.filter (fun p => p%3 = 1 ∧ ∀ q ∈ P, q%3 = 2 → ¬ q ∣ p+1)
    let b := 1 + 3^(n.factorization 3)
    ∀ r ∈ P, b < r → r ∣ 2^(n.factorization 2)+1 →
      (G.filter (fun p => b < p ∧ p ≠ r ∧
        Relation.ReflTransGen (fun x y : ℕ => y ∈ P ∧ x ∣ y+1) p r)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3_H4_R1.H2 := by
  classical
  intro h1 h2 E
  obtain ⟨L,rootBound⟩ := h1 E
  obtain ⟨D,partBound⟩ := h2 E
  refine ⟨(1+3^E)+1+(L+(2+2*E))*(D+1), ?_⟩
  intro n hn unique _ _ cap branch last
  let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
  let G := P.filter (fun p => p%3=1 ∧ ∀ q ∈ P, q%3=2 → ¬ q ∣ p+1)
  have psub : P ⊆ n.primeFactors := fun p h => Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1
  have gsub : G ⊆ P := Finset.filter_subset _ _
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    (show 3 ∣ 3^2 by decide).trans ((unique 3).mpr rfl).2.2, hn.2.ne'⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r rm r2 r3
    have rp := Nat.prime_of_mem_primeFactors rm
    have pos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rm)
    have small : ¬ 2 ≤ n.factorization r := fun hi =>
      r3 ((unique r).mp ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr hi⟩)
    omega
  obtain ⟨hp0, bal0⟩ := kernel_balance_one hn h3 (by decide) simple
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by simpa [P] using hp0
  have bal : (2^n.factorization 2+1)*(1+3^n.factorization 3)*(∏ p ∈ P, (p+1)) =
      2^(n.factorization 2+1)*3^n.factorization 3*(∏ p ∈ P, p) := by simpa [P] using bal0
  have classes := restrict_exponent branch.1 branch.2.1
    (branch.2.2.1 256 (by decide)) (branch.2.2.1 1024 (by decide))
    (last 2048 (by decide)) (exclude_layer hp bal)
  have cr := rootBound n hn unique cap classes branch.2.2.2
  have cd := partBound n hn unique cap classes branch.2.2.2
  have budget := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2.prime_count_bound hn unique
  change n.primeFactors.card ≤ 2+2*n.factorization 3+G.card at budget
  have other : (P \ G).card ≤ 2+2*E := by
    have h := Finset.card_le_card psub
    have h' := Finset.card_sdiff_add_card_eq_card gsub
    omega
  have result := component_count gsub hp bal (le_refl _) other cr cd
  change G.card ≤ _
  apply result.trans
  have powCap := Nat.pow_le_pow_right (by decide : 0 < 3) cap
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3_H4_R1_H2_R1
