import OMAReductions.R_oeis_a232802_R1_H2_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic

-- Reduction target: https://lefttosolve.com/p/oeis-a232802.R1.H2.R1.H2

/-!
For the large-cofactor branch of Brocard's problem, the cubic residue
lifts to the fourth-order inverse of the quadratic equation. Factorial
growth eliminates the interval below `B^4` from 2781 onward.
The remaining indices are handled by Wilson reflection and a
quadratic nonresidue certificate for each index.
-/

-- Source: https://doi.org/10.1023/A:1009873805276
-- Credit: @TheBeems

open Finset

namespace OMA.R_oeis_a232802_R1_H2_R1_H2_R2

-- The shifted prime lemmas are reused from the accepted Brocard reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/230782
private theorem factorial_at_shift {n k p : ℕ} [Fact p.Prime]
    (hp : p = n + k + 1) :
    (n.factorial : ZMod p) * (k.factorial : ZMod p) = (-1) ^ (k + 1) := by
  have htail : ((n + 1).ascFactorial k : ZMod p) =
      (-1) ^ k * (k.factorial : ZMod p) := by
    calc
      _ = ∏ i ∈ range k, ((n + 1 + i : ℕ) : ZMod p) := by
        rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
      _ = ∏ i ∈ range k, - ((k - 1 - i + 1 : ℕ) : ZMod p) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hlt := Finset.mem_range.mp hi
        have he : n + 1 + i + (k - 1 - i + 1) = p := by omega
        have hadd : ((n + 1 + i : ℕ) : ZMod p) + ((k - 1 - i + 1 : ℕ) : ZMod p) = 0 := by
          rw [← Nat.cast_add, he, ZMod.natCast_self]
        linear_combination hadd
      _ = ∏ i ∈ range k, - ((i + 1 : ℕ) : ZMod p) :=
        Finset.prod_range_reflect (fun i => - ((i + 1 : ℕ) : ZMod p)) k
      _ = ∏ i ∈ range k, (-1 : ZMod p) * ((i + 1 : ℕ) : ZMod p) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [neg_one_mul]
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hfac := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.factorial_mul_ascFactorial n k)
  have hpre : n + k = p - 1 := by omega
  simp only [Nat.cast_mul, htail, hpre, ZMod.wilsons_lemma] at hfac
  have hs : (-1 : ZMod p) ^ k * (-1) ^ k = 1 := by
    rw [← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
    simp
  calc
    (n.factorial : ZMod p) * k.factorial =
        ((-1 : ZMod p) ^ k * (-1) ^ k) * (n.factorial * k.factorial) := by rw [hs, one_mul]
    _ = (-1 : ZMod p) ^ k * ((n.factorial : ZMod p) * ((-1) ^ k * k.factorial)) := by ring
    _ = _ := by rw [hfac, pow_succ]

/-- Every shifted prime gives a square-residue test for a Brocard solution. -/
theorem shifted_prime_filter {n y p k : ℕ} [Fact p.Prime]
    (hp : p = n + k + 1) (hy : n.factorial + 1 = y ^ 2) :
    IsSquare ((k.factorial : ZMod p) * ((k.factorial : ZMod p) + (-1) ^ (k + 1))) := by
  have hshift := factorial_at_shift hp
  have hcast := congrArg (fun x : ℕ => (x : ZMod p)) hy
  push_cast at hcast
  refine (isSquare_iff_exists_sq _).2 ⟨(k.factorial : ZMod p) * y, ?_⟩
  rw [mul_pow, ← hcast, ← hshift]
  ring

/-- The Wilson-prime obstruction when the first successor is prime.
This special case is recorded at https://mathoverflow.net/q/227792. -/
theorem wilson_prime_condition {n y : ℕ} (hp : (n + 1).Prime)
    (hy : n.factorial + 1 = y ^ 2) : (n + 1) ^ 2 ∣ n.factorial + 1 := by
  letI : Fact (n + 1).Prime := ⟨hp⟩
  have hW : (n.factorial : ZMod (n + 1)) = -1 := by
    simpa using factorial_at_shift (n := n) (k := 0) (p := n + 1) (by omega)
  have hz : ((n.factorial + 1 : ℕ) : ZMod (n + 1)) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, hW, neg_add_cancel]
  have hdiv : n + 1 ∣ n.factorial + 1 := (ZMod.natCast_eq_zero_iff ..).mp hz
  rw [hy] at hdiv ⊢
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hdiv) 2

private def factorialResidue (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | n+1 => ((n+1)*factorialResidue p n) % p

private theorem factorialResidue_eq (p n : ℕ) : factorialResidue p n = n.factorial % p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factorialResidue, ih, Nat.factorial_succ,
      Nat.mul_mod (n+1) n.factorial p, Nat.mul_mod (n+1) (n.factorial % p) p, Nat.mod_mod]

private def paritySign (p j : ℕ) : ℕ := if Even (j+1) then 1 else p-1

private theorem paritySign_cast {p j : ℕ} (hp : p.Prime) :
    (paritySign p j : ZMod p) = (-1 : ZMod p)^(j+1) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases h : Even (j+1)
  · rw [paritySign,if_pos h,Nat.cast_one,h.neg_one_pow]
  · have hh := Nat.not_even_iff_odd.mp h
    rw [paritySign,if_neg h,Nat.cast_sub hp.one_le,Nat.cast_one,ZMod.natCast_self,zero_sub,hh.neg_one_pow]

private def reflectedResidue (p j : ℕ) : ℕ :=
  let r := factorialResidue p j
  (r*(r+paritySign p j))%p

private theorem reflectedResidue_cast {p j : ℕ} (hp : p.Prime) :
    (reflectedResidue p j : ZMod p) =
      (j.factorial : ZMod p) * ((j.factorial : ZMod p) + (-1)^(j+1)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hr : (factorialResidue p j : ZMod p) = (j.factorial : ZMod p) := by
    rw [factorialResidue_eq,ZMod.natCast_mod]
  change (((factorialResidue p j*(factorialResidue p j+paritySign p j))%p : ℕ) : ZMod p) = _
  rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_add,hr,paritySign_cast hp]

private theorem field_nonsquare {p s : ℕ} (hp : p.Prime) (hp2 : 2<p)
    (hTest : s^((p-1)/2)%p = p-1) :
    ¬ IsSquare (s : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpOdd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hDouble : 2*((p-1)/2)=p-1 := by omega
  have hPositive : 0 < (p-1)/2 := by omega
  have hResid : (s : ZMod p)^((p-1)/2) = -1 := by
    have hc := congrArg (fun x : ℕ => (x : ZMod p)) hTest
    rw [ZMod.natCast_mod,Nat.cast_pow,Nat.cast_sub hp.one_le,Nat.cast_one,ZMod.natCast_self,zero_sub] at hc
    exact hc
  intro hSquare
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp hSquare
  by_cases hz : a=0
  · have hZero : (s : ZMod p)^((p-1)/2) = 0 := by
      rw [ha,hz,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_pow hPositive.ne']
    exact (neg_ne_zero.mpr one_ne_zero) (hResid.symm.trans hZero)
  · have hOne := ZMod.pow_card_sub_one_eq_one hz
    rw [ha,← pow_mul,hDouble] at hResid
    have hSign := hResid.symm.trans hOne
    have hTwo : (2 : ZMod p)=0 := by linear_combination -hSign
    have hDiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hTwo)
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hDiv)

-- Separate chunk definitions give the kernel a bounded lookup for each row.
private def modulusChunk0 : Array ℕ := #[
  263, 269, 263, 269, 269, 269, 293, 283, 269, 269, 269, 311, 277, 277, 281, 277,
  277, 277, 277, 307, 281, 311, 307, 283, 283, 293, 311, 293, 307, 293, 293, 293,
  293, 293, 293, 311, 307, 311, 307, 307, 331, 311, 307, 307, 307, 307, 331, 307,
  307, 311, 313, 313, 313, 317, 317, 331, 347, 317, 317, 331, 331, 331, 331, 331
]

private def modulusChunk1 : Array ℕ := #[
  349, 359, 331, 331, 337, 331, 331, 331, 331, 347, 337, 337, 359, 359, 347, 349,
  349, 347, 349, 347, 349, 349, 349, 347, 347, 349, 349, 353, 367, 359, 359, 373,
  367, 367, 359, 379, 373, 379, 367, 373, 379, 367, 367, 373, 373, 373, 383, 389,
  373, 373, 373, 379, 397, 389, 379, 379, 379, 389, 401, 389, 397, 397, 401, 389
]

private def modulusChunk2 : Array ℕ := #[
  419, 389, 389, 431, 409, 397, 401, 397, 409, 397, 397, 409, 401, 419, 409, 419,
  409, 409, 421, 421, 409, 421, 419, 421, 419, 421, 421, 421, 419, 419, 419, 419,
  419, 421, 421, 443, 431, 431, 431, 439, 439, 433, 431, 433, 433, 439, 449, 443,
  439, 461, 439, 461, 461, 449, 457, 443, 443, 449, 449, 449, 449, 479, 463, 463
]

private def modulusChunk3 : Array ℕ := #[
  457, 457, 457, 457, 461, 463, 467, 463, 461, 461, 461, 467, 479, 467, 467, 467,
  467, 499, 499, 479, 487, 479, 491, 487, 491, 491, 487, 487, 491, 487, 491, 487,
  491, 491, 491, 491, 491, 499, 503, 491, 491, 499, 499, 499, 509, 499, 499, 499,
  499, 509, 587, 509, 509, 509, 521, 523, 509, 509, 509, 521, 541, 547, 521, 521
]

private def modulusChunk4 : Array ℕ := #[
  521, 523, 521, 523, 523, 557, 547, 523, 523, 541, 541, 541, 547, 557, 547, 569,
  541, 557, 541, 541, 547, 557, 541, 541, 541, 541, 541, 571, 547, 547, 547, 547,
  547, 557, 557, 557, 557, 563, 557, 557, 569, 557, 557, 563, 569, 563, 563, 563,
  563, 569, 569, 577, 569, 577, 571, 571, 571, 577, 577, 599, 577, 593, 587, 593
]

private def modulusChunk5 : Array ℕ := #[
  607, 587, 587, 593, 593, 593, 587, 587, 587, 601, 607, 593, 599, 601, 599, 601,
  601, 599, 599, 607, 601, 617, 607, 607, 619, 613, 607, 631, 613, 613, 617, 631,
  613, 613, 613, 631, 617, 631, 631, 619, 619, 631, 631, 647, 641, 631, 631, 631,
  631, 631, 641, 691, 641, 643, 641, 643, 647, 641, 641, 647, 641, 653, 647, 643
]

private def modulusChunk6 : Array ℕ := #[
  643, 647, 653, 661, 653, 653, 653, 659, 659, 653, 653, 661, 659, 659, 661, 659,
  659, 661, 661, 683, 673, 673, 677, 677, 673, 673, 673, 677, 683, 683, 677, 677,
  677, 677, 677, 683, 709, 701, 709, 683, 683, 691, 701, 709, 701, 691, 701, 691,
  691, 701, 701, 701, 709, 701, 709, 701, 709, 701, 701, 719, 719, 709, 709, 719
]

private def modulusChunk7 : Array ℕ := #[
  709, 709, 709, 733, 719, 719, 757, 727, 727, 719, 727, 727, 733, 727, 727, 743,
  733, 727, 727, 733, 739, 733, 739, 739, 739, 733, 733, 739, 751, 739, 739, 739,
  739, 757, 743, 761, 751, 761, 751, 751, 751, 751, 761, 757, 757, 761, 761, 773,
  757, 757, 757, 761, 769, 821, 811, 787, 769, 797, 773, 769, 769, 773, 773, 773
]

private def modulusChunk8 : Array ℕ := #[
  773, 773, 773, 787, 787, 787, 809, 809, 787, 827, 787, 787, 787, 797, 797, 787,
  787, 797, 797, 809, 811, 797, 797, 797, 797, 797, 797, 811, 811, 809, 811, 809,
  839, 811, 809, 809, 809, 811, 821, 811, 811, 821, 821, 829, 823, 821, 827, 827,
  827, 821, 821, 829, 829, 827, 829, 827, 827, 829, 829, 839, 877, 853, 853, 839
]

private def modulusChunk9 : Array ℕ := #[
  859, 857, 853, 853, 857, 853, 859, 853, 863, 859, 857, 853, 857, 857, 859, 853,
  863, 853, 853, 857, 881, 859, 877, 859, 859, 863, 863, 887, 881, 881, 877, 883,
  881, 881, 877, 887, 877, 881, 887, 877, 877, 877, 877, 883, 883, 883, 883, 883,
  883, 887, 907, 907, 919, 907, 911, 941, 911, 907, 919, 907, 907, 937, 907, 907
]

private def modulusChunk10 : Array ℕ := #[
  907, 907, 911, 907, 907, 929, 907, 907, 907, 919, 911, 937, 919, 929, 919, 919,
  919, 919, 937, 947, 947, 929, 937, 929, 929, 937, 929, 929, 937, 947, 947, 937,
  941, 941, 937, 937, 937, 953, 947, 941, 941, 941, 941, 947, 967, 977, 953, 947,
  947, 953, 967, 967, 953, 971, 983, 967, 971, 971, 967, 971, 977, 971, 971, 971
]

private def modulusChunk11 : Array ℕ := #[
  1009, 983, 991, 971, 971, 971, 971, 971, 971, 983, 1009, 983, 977, 983, 983, 983,
  983, 991, 991, 991, 997, 991, 991, 997, 991, 1009, 997, 1031, 1009, 1013, 1021, 997,
  1009, 997, 997, 1019, 1013, 1039, 1009, 1013, 1019, 1013, 1031, 1009, 1019, 1013, 1013, 1031,
  1013, 1013, 1013, 1019, 1019, 1019, 1021, 1019, 1019, 1021, 1021, 1033, 1031, 1031, 1031, 1031
]

private def modulusChunk12 : Array ℕ := #[
  1033, 1039, 1031, 1033, 1039, 1049, 1049, 1039, 1039, 1063, 1039, 1049, 1051, 1061, 1049, 1051,
  1049, 1049, 1049, 1051, 1087, 1051, 1051, 1051, 1051, 1061, 1061, 1061, 1063, 1061, 1063, 1063,
  1087, 1061, 1061, 1069, 1069, 1091, 1069, 1103, 1087, 1069, 1069, 1087, 1087, 1091, 1091, 1091,
  1087, 1097, 1093, 1087, 1087, 1103, 1091, 1087, 1109, 1103, 1093, 1091, 1091, 1091, 1091, 1091
]

private def modulusChunk13 : Array ℕ := #[
  1091, 1093, 1093, 1097, 1103, 1103, 1123, 1109, 1103, 1151, 1103, 1109, 1109, 1129, 1117, 1109,
  1109, 1109, 1109, 1153, 1117, 1123, 1129, 1117, 1117, 1117, 1117, 1123, 1123, 1129, 1129, 1123,
  1123, 1129, 1151, 1153, 1163, 1153, 1163, 1151, 1151, 1151, 1151, 1153, 1181, 1153, 1151, 1171,
  1153, 1163, 1163, 1153, 1151, 1151, 1153, 1151, 1171, 1151, 1153, 1181, 1153, 1163, 1163, 1163
]

private def modulusChunk14 : Array ℕ := #[
  1163, 1181, 1171, 1187, 1171, 1181, 1171, 1163, 1163, 1171, 1171, 1171, 1181, 1201, 1171, 1171,
  1171, 1187, 1181, 1181, 1181, 1181, 1213, 1187, 1181, 1181, 1181, 1201, 1193, 1187, 1193, 1187,
  1187, 1201, 1213, 1231, 1229, 1231, 1201, 1213, 1213, 1213, 1217, 1201, 1223, 1223, 1223, 1217,
  1213, 1223, 1213, 1217, 1213, 1217, 1217, 1229, 1213, 1213, 1213, 1223, 1229, 1223, 1223, 1229
]

private def modulusChunk15 : Array ℕ := #[
  1223, 1223, 1231, 1229, 1237, 1229, 1289, 1229, 1231, 1229, 1229, 1259, 1259, 1237, 1259, 1237,
  1249, 1237, 1237, 1249, 1277, 1279, 1249, 1249, 1249, 1249, 1289, 1249, 1249, 1259, 1259, 1277,
  1259, 1277, 1279, 1259, 1259, 1259, 1259, 1259, 1259, 1277, 1277, 1277, 1277, 1277, 1277, 1279,
  1279, 1277, 1277, 1279, 1283, 1277, 1277, 1279, 1277, 1277, 1277, 1283, 1289, 1291, 1289, 1283
]

private def modulusChunk16 : Array ℕ := #[
  1283, 1289, 1289, 1289, 1289, 1291, 1301, 1291, 1291, 1297, 1297, 1301, 1301, 1301, 1307, 1303,
  1301, 1301, 1301, 1319, 1319, 1307, 1307, 1307, 1307, 1321, 1319, 1319, 1319, 1319, 1367, 1319,
  1321, 1319, 1327, 1321, 1321, 1327, 1427, 1327, 1361, 1361, 1367, 1361, 1367, 1361, 1373, 1367,
  1373, 1373, 1361, 1361, 1361, 1433, 1367, 1361, 1367, 1399, 1367, 1367, 1361, 1367, 1367, 1361
]

private def modulusChunk17 : Array ℕ := #[
  1367, 1361, 1367, 1367, 1373, 1367, 1373, 1361, 1361, 1399, 1361, 1361, 1373, 1399, 1381, 1373,
  1367, 1381, 1367, 1373, 1373, 1381, 1373, 1381, 1423, 1373, 1373, 1399, 1399, 1399, 1381, 1381,
  1381, 1381, 1381, 1399, 1409, 1399, 1399, 1409, 1399, 1399, 1399, 1399, 1399, 1399, 1409, 1423,
  1399, 1399, 1399, 1423, 1423, 1427, 1409, 1409, 1439, 1409, 1409, 1409, 1409, 1423, 1427, 1427
]

private def modulusChunk18 : Array ℕ := #[
  1423, 1447, 1427, 1423, 1429, 1423, 1427, 1423, 1427, 1423, 1427, 1429, 1447, 1429, 1427, 1427,
  1427, 1429, 1429, 1439, 1439, 1439, 1439, 1439, 1447, 1439, 1439, 1447, 1447, 1447, 1447, 1453,
  1453, 1447, 1447, 1451, 1451, 1453, 1471, 1451, 1451, 1453, 1453, 1459, 1471, 1471, 1487, 1459,
  1459, 1471, 1471, 1471, 1471, 1471, 1471, 1487, 1471, 1471, 1481, 1483, 1481, 1483, 1483, 1483
]

private def modulusChunk19 : Array ℕ := #[
  1483, 1481, 1481, 1481, 1481, 1493, 1487, 1483, 1483, 1489, 1511, 1489, 1489, 1499, 1493, 1493,
  1511, 1493, 1493, 1499, 1499, 1523, 1511, 1499, 1499, 1511, 1511, 1511, 1511, 1511, 1559, 1523,
  1523, 1511, 1523, 1523, 1531, 1531, 1549, 1523, 1523, 1523, 1531, 1523, 1531, 1523, 1531, 1523,
  1523, 1531, 1549, 1531, 1549, 1531, 1543, 1531, 1531, 1549, 1543, 1549, 1543, 1553, 1543, 1567
]

private def modulusChunk20 : Array ℕ := #[
  1549, 1553, 1543, 1549, 1559, 1567, 1549, 1549, 1549, 1549, 1549, 1553, 1559, 1571, 1597, 1559,
  1571, 1559, 1579, 1567, 1567, 1567, 1567, 1567, 1579, 1571, 1567, 1579, 1571, 1571, 1571, 1571,
  1571, 1583, 1579, 1583, 1597, 1583, 1579, 1579, 1579, 1597, 1583, 1601, 1597, 1597, 1597, 1609,
  1619, 1601, 1609, 1601, 1597, 1601, 1607, 1619, 1597, 1597, 1597, 1607, 1607, 1613, 1609, 1621
]

private def modulusChunk21 : Array ℕ := #[
  1607, 1609, 1607, 1609, 1609, 1613, 1613, 1621, 1613, 1613, 1613, 1619, 1619, 1657, 1621, 1619,
  1619, 1621, 1621, 1637, 1627, 1637, 1637, 1627, 1627, 1663, 1663, 1637, 1657, 1657, 1637, 1657,
  1637, 1637, 1637, 1657, 1657, 1663, 1657, 1657, 1657, 1657, 1693, 1663, 1657, 1657, 1667, 1663,
  1667, 1669, 1657, 1667, 1657, 1663, 1693, 1667, 1667, 1663, 1693, 1667, 1669, 1667, 1669, 1667
]

private def modulusChunk22 : Array ℕ := #[
  1667, 1669, 1669, 1693, 1709, 1699, 1699, 1693, 1693, 1699, 1693, 1721, 1693, 1697, 1693, 1697,
  1693, 1721, 1697, 1693, 1699, 1699, 1697, 1697, 1709, 1693, 1693, 1697, 1723, 1709, 1783, 1699,
  1699, 1721, 1709, 1721, 1723, 1709, 1723, 1709, 1733, 1709, 1709, 1721, 1753, 1721, 1721, 1741,
  1721, 1741, 1721, 1723, 1723, 1733, 1723, 1723, 1723, 1733, 1741, 1733, 1733, 1733, 1733, 1741
]

private def modulusChunk23 : Array ℕ := #[
  1759, 1733, 1733, 1747, 1741, 1741, 1741, 1741, 1753, 1741, 1741, 1753, 1747, 1759, 1747, 1747,
  1747, 1753, 1753, 1753, 1753, 1759, 1759, 1759, 1759, 1759, 1783, 1777, 1783, 1777, 1787, 1777,
  1783, 1777, 1777, 1787, 1787, 1777, 1783, 1783, 1787, 1777, 1777, 1787, 1777, 1783, 1783, 1783,
  1787, 1789, 1783, 1787, 1801, 1861, 1789, 1787, 1787, 1789, 1789, 1811, 1801, 1811, 1801, 1801
]

private def modulusChunk24 : Array ℕ := #[
  1823, 1811, 1823, 1801, 1823, 1823, 1811, 1823, 1823, 1811, 1861, 1811, 1811, 1811, 1811, 1811,
  1811, 1823, 1847, 1831, 1823, 1847, 1823, 1823, 1823, 1823, 1831, 1831, 1847, 1847, 1831, 1847,
  1831, 1831, 1867, 1861, 1871, 1873, 1847, 1847, 1847, 1847, 1871, 1847, 1847, 1847, 1847, 1847,
  1847, 1873, 1861, 1861, 1867, 1861, 1861, 1867, 1867, 1861, 1877, 1861, 1861, 1861, 1861, 1867
]

private def modulusChunk25 : Array ℕ := #[
  1867, 1861, 1861, 1867, 1867, 1867, 1871, 1867, 1867, 1871, 1871, 1873, 1877, 1907, 1877, 1877,
  1879, 1877, 1877, 1889, 1889, 1901, 1901, 1889, 1889, 1913, 1889, 1889, 1901, 1901, 1901, 1907,
  1901, 1913, 1901, 1901, 1907, 1901, 1913, 1901, 1907, 1901, 1901, 1907, 1913, 1907, 1907, 1907,
  1907, 1931, 1931, 1913, 1913, 1973, 1949, 1931, 1931, 1973, 1931, 1933, 1931, 1933, 1933, 1931
]

private def modulusChunk26 : Array ℕ := #[
  1933, 1973, 1949, 1933, 1931, 1931, 1931, 1931, 1931, 1933, 1933, 1951, 1949, 1949, 1949, 1949,
  1951, 1951, 1951, 1949, 1949, 1949, 1979, 1949, 1949, 1949, 1949, 1973, 1973, 1979, 1973, 1979,
  1993, 1973, 1997, 1979, 1973, 1973, 1979, 1973, 1979, 1973, 1973, 1979, 1979, 1973, 1973, 1979,
  1973, 1973, 1973, 1979, 1979, 2027, 1979, 1979, 1979, 1993, 1987, 1993, 1987, 1987, 1993, 1987
]

private def modulusChunk27 : Array ℕ := #[
  1987, 1993, 1993, 1993, 1993, 1999, 1997, 1997, 1999, 1997, 1997, 2017, 2027, 2017, 2027, 2003,
  2003, 2011, 2011, 2011, 2017, 2029, 2011, 2011, 2011, 2053, 2017, 2039, 2027, 2027, 2063, 2027,
  2027, 2063, 2029, 2027, 2029, 2029, 2029, 2027, 2027, 2029, 2029, 2053, 2039, 2063, 2039, 2053,
  2063, 2081, 2039, 2063, 2053, 2053, 2069, 2063, 2063, 2053, 2053, 2063, 2053, 2069, 2069, 2053
]

private def modulusChunk28 : Array ℕ := #[
  2053, 2053, 2053, 2063, 2063, 2089, 2063, 2081, 2063, 2063, 2081, 2069, 2081, 2083, 2081, 2069,
  2087, 2069, 2069, 2083, 2081, 2081, 2081, 2081, 2083, 2083, 2081, 2083, 2081, 2083, 2083, 2083,
  2083, 2099, 2087, 2089, 2089, 2111, 2113, 2099, 2099, 2129, 2111, 2113, 2099, 2113, 2099, 2099,
  2099, 2113, 2143, 2129, 2111, 2113, 2111, 2111, 2137, 2111, 2111, 2113, 2113, 2129, 2129, 2129
]

private def modulusChunk29 : Array ℕ := #[
  2131, 2129, 2129, 2137, 2129, 2131, 2129, 2131, 2143, 2129, 2129, 2129, 2129, 2137, 2137, 2131,
  2131, 2141, 2137, 2137, 2141, 2141, 2179, 2143, 2141, 2141, 2141, 2153, 2179, 2153, 2161, 2161,
  2153, 2179, 2179, 2207, 2153, 2161, 2161, 2207, 2161, 2237, 2203, 2161, 2161, 2221, 2203, 2203,
  2203, 2207, 2207, 2179, 2213, 2203, 2203, 2203, 2213, 2203, 2179, 2213, 2203, 2203, 2179, 2179
]

private def modulusChunk30 : Array ℕ := #[
  2179, 2207, 2203, 2203, 2213, 2213, 2213, 2203, 2213, 2213, 2213, 2221, 2203, 2203, 2207, 2213,
  2203, 2203, 2203, 2203, 2203, 2203, 2213, 2203, 2203, 2243, 2207, 2213, 2213, 2213, 2213, 2213,
  2239, 2213, 2213, 2239, 2237, 2251, 2221, 2221, 2221, 2221, 2221, 2237, 2239, 2237, 2237, 2269,
  2237, 2237, 2239, 2267, 2237, 2237, 2237, 2267, 2239, 2237, 2237, 2243, 2251, 2269, 2243, 2243
]

private def modulusChunk31 : Array ℕ := #[
  2243, 2273, 2251, 2273, 2273, 2267, 2251, 2251, 2251, 2267, 2267, 2287, 2269, 2273, 2267, 2273,
  2267, 2267, 2267, 2267, 2281, 2273, 2267, 2267, 2267, 2269, 2269, 2287, 2281, 2287, 2311, 2281,
  2281, 2287, 2293, 2287, 2281, 2311, 2287, 2293, 2293, 2287, 2287, 2293, 2293, 2297, 2341, 2293,
  2293, 2293, 2293, 2309, 2297, 2339, 2311, 2309, 2309, 2339, 2311, 2309, 2309, 2309, 2311, 2333
]

private def modulusChunk32 : Array ℕ := #[
  2309, 2309, 2309, 2339, 2339, 2333, 2339, 2339, 2333, 2333, 2333, 2333, 2333, 2351, 2341, 2339,
  2339, 2357, 2333, 2357, 2333, 2341, 2333, 2333, 2339, 2333, 2333, 2339, 2339, 2341, 2341, 2339,
  2339, 2341, 2341, 2347, 2347, 2347, 2347, 2347, 2347, 2371, 2371, 2357, 2371, 2357, 2357, 2357,
  2357, 2357, 2357, 2371, 2371, 2371, 2371, 2371, 2377, 2381, 2399, 2371, 2377, 2371, 2377, 2371
]

private def modulusChunk33 : Array ℕ := #[
  2371, 2393, 2377, 2393, 2389, 2383, 2383, 2389, 2411, 2381, 2381, 2393, 2423, 2393, 2389, 2393,
  2389, 2389, 2389, 2393, 2423, 2411, 2411, 2399, 2417, 2441, 2417, 2417, 2423, 2411, 2411, 2411,
  2411, 2417, 2417, 2417, 2411, 2411, 2411, 2411, 2411, 2417, 2437, 2417, 2417, 2423, 2437, 2423,
  2423, 2423, 2423, 2473, 2437, 2467, 2437, 2437, 2441, 2437, 2437, 2437, 2437, 2437, 2441, 2459
]

private def modulusChunk34 : Array ℕ := #[
  2437, 2437, 2437, 2441, 2447, 2459, 2459, 2459, 2447, 2447, 2447, 2459, 2473, 2459, 2459, 2473,
  2459, 2459, 2459, 2459, 2459, 2459, 2467, 2459, 2459, 2477, 2467, 2473, 2467, 2467, 2473, 2467,
  2467, 2477, 2473, 2503, 2531, 2477, 2477, 2539, 2477, 2477, 2477, 2503, 2503, 2531, 2503, 2503,
  2521, 2503, 2503, 2521, 2521, 2503, 2543, 2539, 2521, 2579, 2503, 2521, 2531, 2503, 2521, 2503
]

private def modulusChunk35 : Array ℕ := #[
  2539, 2503, 2521, 2521, 2531, 2531, 2521, 2539, 2539, 2521, 2531, 2521, 2531, 2531, 2521, 2521,
  2543, 2549, 2539, 2521, 2531, 2543, 2549, 2543, 2539, 2539, 2531, 2531, 2531, 2539, 2539, 2531,
  2531, 2539, 2549, 2539, 2543, 2539, 2549, 2539, 2539, 2543, 2543, 2551, 2557, 2551, 2557, 2549,
  2551, 2549, 2549, 2557, 2557, 2557, 2579, 2557, 2557, 2557, 2557, 2591, 2579, 2579, 2591, 2617
]

private def modulusChunk36 : Array ℕ := #[
  2579, 2593, 2609, 2579, 2593, 2621, 2617, 2579, 2591, 2593, 2591, 2579, 2579, 2593, 2579, 2579,
  2579, 2591, 2591, 2591, 2609, 2609, 2591, 2591, 2617, 2609, 2591, 2593, 2593, 2609, 2609, 2633,
  2609, 2617, 2617, 2609, 2647, 2609, 2617, 2621, 2609, 2633, 2609, 2621, 2633, 2621, 2621, 2621,
  2621, 2633, 2617, 2621, 2617, 2657, 2647, 2621, 2621, 2621, 2621, 2633, 2633, 2633, 2633, 2633
]

private def modulusChunk37 : Array ℕ := #[
  2633, 2647, 2647, 2657, 2633, 2657, 2647, 2657, 2647, 2647, 2647, 2671, 2657, 2647, 2657, 2659,
  2659, 2659, 2677, 2671, 2657, 2657, 2659, 2663, 2657, 2657, 2671, 2657, 2657, 2663, 2663, 2659,
  2659, 2663, 2677, 2671, 2671, 2677, 2671, 2671, 2671, 2677, 2677, 2687, 2683, 2677, 2687, 2677,
  2683, 2677, 2677, 2687, 2683, 2687, 2683, 2683, 2683, 2689, 2699, 2689, 2699, 2699, 2693, 2711
]

private def modulusChunk38 : Array ℕ := #[
  2693, 2693, 2693, 2719, 2699, 2741, 2713, 2699, 2699, 2707, 2707, 2707, 2707, 2707, 2711, 2707,
  2707, 2719, 2711, 2713, 2719, 2753, 2729, 2719, 2719, 2719, 2719, 2749, 2749, 2731, 2741, 2731,
  2729, 2729, 2729, 2749, 2741, 2741, 2731, 2731, 2731, 2741, 2741, 2749, 2749, 2741, 2777, 2777,
  2767, 2741, 2741, 2767, 2749, 2777, 2749, 2749, 2753, 2749, 2749, 2753, 2753, 2767, 2767, 2791
]

private def modulusChunk39 : Array ℕ := #[
  2767, 2767, 2777, 2767, 2767, 2777, 2777, 2803, 2789, 2767, 2789, 2777, 2789, 2777, 2777, 2777,
  2797, 2777, 2789, 2791, 2791, 2789, 2789, 2789, 2789, 2789, 2789, 2791
]

private def modulusChunks : Array (Array ℕ) := #[
  modulusChunk0, modulusChunk1, modulusChunk2, modulusChunk3, modulusChunk4,
  modulusChunk5, modulusChunk6, modulusChunk7, modulusChunk8, modulusChunk9,
  modulusChunk10, modulusChunk11, modulusChunk12, modulusChunk13, modulusChunk14,
  modulusChunk15, modulusChunk16, modulusChunk17, modulusChunk18, modulusChunk19,
  modulusChunk20, modulusChunk21, modulusChunk22, modulusChunk23, modulusChunk24,
  modulusChunk25, modulusChunk26, modulusChunk27, modulusChunk28, modulusChunk29,
  modulusChunk30, modulusChunk31, modulusChunk32, modulusChunk33, modulusChunk34,
  modulusChunk35, modulusChunk36, modulusChunk37, modulusChunk38, modulusChunk39
]

private def modulusAt (i : ℕ) : ℕ :=
  let chunk := modulusChunks[i / 64]!
  chunk[i % 64]!

-- Every prime less than 53 divides this product.
private def trialProduct : ℕ :=
  2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47

set_option maxRecDepth 8192 in
private theorem small_prime_dvd_trialProduct :
    ∀ q : Fin 53, q.val.Prime → q.val ∣ trialProduct := by
  decide +kernel

-- A composite modulus below 53² has a prime factor less than 53.
private theorem prime_of_trial_check {p : ℕ} (hp : 1 < p) (hBound : p < 53^2)
    (hCoprime : Nat.gcd p trialProduct = 1) : p.Prime := by
  by_contra hn
  have hp0 : 0 < p := by omega
  have hp1 : p ≠ 1 := by omega
  have hMinSq := Nat.minFac_sq_le_self hp0 hn
  have hSmall : p.minFac < 53 := by
    by_contra! h
    exact (not_le_of_gt hBound) ((Nat.pow_le_pow_left h 2).trans hMinSq)
  have hPrime := Nat.minFac_prime hp1
  have hDiv := Nat.dvd_gcd (Nat.minFac_dvd p)
    (small_prime_dvd_trialProduct ⟨p.minFac, hSmall⟩ hPrime)
  rw [hCoprime] at hDiv
  exact hPrime.not_dvd_one hDiv

private def checkedEntry (i p : ℕ) : Prop :=
  257 + i < p ∧ p < 53^2 ∧ Nat.gcd p trialProduct = 1 ∧
    (reflectedResidue p (p - 1 - (257 + i)))^((p - 1) / 2) % p = p - 1

private instance (i p : ℕ) : Decidable (checkedEntry i p) := by
  unfold checkedEntry
  infer_instance

private def residueBlock (b : Fin 40) : Prop :=
  ∀ i : Fin 64, 64 * b.val + i.val < 2524 →
    checkedEntry (64 * b.val + i.val) (modulusAt (64 * b.val + i.val))

private instance (b : Fin 40) : Decidable (residueBlock b) := by
  unfold residueBlock
  infer_instance

-- Separate declarations keep each kernel computation local to one block.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_0 : residueBlock 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_1 : residueBlock 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_2 : residueBlock 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_3 : residueBlock 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_4 : residueBlock 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_5 : residueBlock 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_6 : residueBlock 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_7 : residueBlock 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_8 : residueBlock 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_9 : residueBlock 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_10 : residueBlock 10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_11 : residueBlock 11 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_12 : residueBlock 12 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_13 : residueBlock 13 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_14 : residueBlock 14 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_15 : residueBlock 15 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_16 : residueBlock 16 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_17 : residueBlock 17 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_18 : residueBlock 18 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_19 : residueBlock 19 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_20 : residueBlock 20 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_21 : residueBlock 21 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_22 : residueBlock 22 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_23 : residueBlock 23 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_24 : residueBlock 24 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_25 : residueBlock 25 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_26 : residueBlock 26 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_27 : residueBlock 27 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_28 : residueBlock 28 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_29 : residueBlock 29 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_30 : residueBlock 30 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_31 : residueBlock 31 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_32 : residueBlock 32 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_33 : residueBlock 33 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_34 : residueBlock 34 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_35 : residueBlock 35 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_36 : residueBlock 36 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_37 : residueBlock 37 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_38 : residueBlock 38 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem certificate_39 : residueBlock 39 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem checked_residues (c : Fin 40) : residueBlock c := by
  fin_cases c
  · exact certificate_0
  · exact certificate_1
  · exact certificate_2
  · exact certificate_3
  · exact certificate_4
  · exact certificate_5
  · exact certificate_6
  · exact certificate_7
  · exact certificate_8
  · exact certificate_9
  · exact certificate_10
  · exact certificate_11
  · exact certificate_12
  · exact certificate_13
  · exact certificate_14
  · exact certificate_15
  · exact certificate_16
  · exact certificate_17
  · exact certificate_18
  · exact certificate_19
  · exact certificate_20
  · exact certificate_21
  · exact certificate_22
  · exact certificate_23
  · exact certificate_24
  · exact certificate_25
  · exact certificate_26
  · exact certificate_27
  · exact certificate_28
  · exact certificate_29
  · exact certificate_30
  · exact certificate_31
  · exact certificate_32
  · exact certificate_33
  · exact certificate_34
  · exact certificate_35
  · exact certificate_36
  · exact certificate_37
  · exact certificate_38
  · exact certificate_39

private theorem modular_certificates :
    ∀ i : Fin 2524, checkedEntry i.val (modulusAt i.val) := by
  intro i
  let b : Fin 40 := ⟨i.val / 64, by omega⟩
  let j : Fin 64 := ⟨i.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + j.val = i.val := by dsimp [b, j]; omega
  have h := checked_residues b j
  rw [he] at h
  exact h i.isLt

private theorem no_square_between {n y : ℕ} (hlo : 257 ≤ n) (hhi : n < 2781) :
    n.factorial+1 ≠ y^2 := by
  intro hy
  let p := modulusAt (n-257)
  have hc : checkedEntry (n-257) p := modular_certificates ⟨n-257,by omega⟩
  unfold checkedEntry at hc
  rw [show 257+(n-257)=n by omega] at hc
  obtain ⟨hpN,hBound,hCoprime,hTest⟩ := hc
  have hp : p.Prime := prime_of_trial_check (by omega) hBound hCoprime
  letI : Fact p.Prime := ⟨hp⟩
  let j := p-1-n
  have hMod : IsSquare ((reflectedResidue p j : ℕ) : ZMod p) := by
    rw [reflectedResidue_cast hp]
    exact shifted_prime_filter (k := j) (by change p=n+(p-1-n)+1; omega) hy
  exact field_nonsquare hp (by omega) hTest hMod

private theorem larger_side_square {n a : ℕ} (ha : 0 < a)
    (h : n.factorial = 4*(a-1)*a) : n.factorial+1 = (2*a-1)^2 := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [h, hu, Nat.succ_sub_one, show 2*u.succ-1 = 2*u+1 by omega, Nat.succ_eq_add_one]
  ring

private theorem factorial_two_factorization_lt {n : ℕ} (hn : 0 < n) :
    n.factorial.factorization 2 < n := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.factorization_def n.factorial Nat.prime_two]
  simpa using sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := 2) hn.ne'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem factorial_at_cutoff : (2 : ℕ)^(10*2781+2) ≤ (2781 : ℕ).factorial := by
  decide +kernel

private theorem factorial_lower {n : ℕ} (hn : 2781 ≤ n) :
    (2 : ℕ)^(10*n+2) ≤ n.factorial := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact factorial_at_cutoff
  | succ d ih =>
    have hExp : 10*(2781+d.succ)+2 = (10*(2781+d)+2)+10 := by omega
    have hMul : (2 : ℕ)^10 ≤ 2781+d+1 := by
      rw [show (2 : ℕ)^10=1024 by decide]
      omega
    calc
      _ = (2 : ℕ)^(10*(2781+d)+2) * 2^10 := by rw [hExp,pow_add]
      _ ≤ (2781+d).factorial*(2781+d+1) := Nat.mul_le_mul (ih (by omega)) hMul
      _ = (2781+d.succ).factorial := by
        rw [show 2781+d.succ=(2781+d)+1 by omega,Nat.factorial_succ]
        exact mul_comm _ _

private theorem subquartic_upper {n B k : ℕ} (hn : 0 < n) (hB : 0 < B) (hk : 0 < k)
    (hBase : B = 2^(n.factorial.factorization 2-2)) (hSmall : k < B^4)
    (he : n.factorial = 4*(B*k-1)*(B*k)) : n.factorial < (2 : ℕ)^(10*n+2) := by
  let a := B*k
  let d := B^5
  have ha : 0 < a := Nat.mul_pos hB hk
  have hd : 0 < d := by dsimp [d]; positivity
  have hAd : a < d := by
    change B*k < B^5
    rw [show (5 : ℕ)=4+1 by decide,pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hSmall hB
  have hSquare : a*a < d*d :=
    (Nat.mul_lt_mul_of_pos_right hAd ha).trans (Nat.mul_lt_mul_of_pos_left hAd hd)
  have hv := factorial_two_factorization_lt hn
  have hBN : B ≤ 2^n := by
    rw [hBase]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hPow : (((2 : ℕ)^n)^5)^2 = (2 : ℕ)^(10*n) := calc
    _ = ((2 : ℕ)^n)^(5*2) := (pow_mul _ _ _).symm
    _ = (2 : ℕ)^(n*(5*2)) := (pow_mul _ _ _).symm
    _ = _ := by rw [show n*(5*2)=10*n by omega]
  calc
    _ = 4*(a-1)*a := he
    _ ≤ 4*(a*a) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right a (Nat.sub_le a 1))
    _ < 4*(d*d) := Nat.mul_lt_mul_of_pos_left hSquare (by decide)
    _ = 4*(B^5)^2 := by rw [pow_two]
    _ ≤ 4*(((2 : ℕ)^n)^5)^2 := Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hBN 5) 2)
    _ = (2 : ℕ)^(10*n+2) := by
      rw [hPow,pow_add]
      exact Nat.mul_comm _ _

private def fourthCongruence (n B k : ℕ) : Prop :=
  let O := n.factorial/(4*B)
  (B : ℤ)^4 ∣ (k : ℤ)+(O : ℤ)-(B : ℤ)*(O : ℤ)^2+
    2*(B : ℤ)^2*(O : ℤ)^3-5*(B : ℤ)^3*(O : ℤ)^4

private theorem fourth_inverse {n B k : ℕ} (hB : 0 < B) (hk : 0 < k)
    (he : n.factorial = 4*(B*k-1)*(B*k)) : fourthCongruence n B k := by
  let O := n.factorial/(4*B)
  have hFac : n.factorial=(4*B)*((B*k-1)*k) := by rw [he]; ring
  have hO : O=(B*k-1)*k := by
    dsimp only [O]
    rw [hFac,Nat.mul_div_cancel_left _ (by positivity)]
  have ha : 1 ≤ B*k := Nat.mul_pos hB hk
  have hInt : (O : ℤ)=((B : ℤ)*(k : ℤ)-1)*(k : ℤ) := by
    rw [hO,Nat.cast_mul,Nat.cast_sub ha,Nat.cast_mul,Nat.cast_one]
  have hQ : (O : ℤ)=(B : ℤ)*(k : ℤ)^2-k := by linear_combination hInt
  change (B : ℤ)^4 ∣ (k : ℤ)+(O : ℤ)-(B : ℤ)*(O : ℤ)^2+
    2*(B : ℤ)^2*(O : ℤ)^3-5*(B : ℤ)^3*(O : ℤ)^4
  refine ⟨14*(k : ℤ)^5-28*(B : ℤ)*(k : ℤ)^6+20*(B : ℤ)^2*(k : ℤ)^7-
    5*(B : ℤ)^3*(k : ℤ)^8,?_⟩
  rw [hQ]
  ring

/-- A prime successor forces the Wilson-prime obstruction and the quartic residue. -/
def H1 : Prop := ∀ n k : ℕ, 2781 ≤ n → Odd k → (n+1).Prime →
  (n+1)^2 ∣ n.factorial+1 →
  (∀ j : ℕ, (n+j+1).Prime →
    IsSquare ((j.factorial : ZMod (n+j+1))*((j.factorial : ZMod (n+j+1))+(-1)^(j+1)))) →
  let B := 2^(n.factorial.factorization 2-2)
  B^4 ≤ k → fourthCongruence n B k → n.factorial ≠ 4*(B*k-1)*(B*k)

/-- For a nonprime successor, the quartic and all shifted-prime tests still apply. -/
def H2 : Prop := ∀ n k : ℕ, 2781 ≤ n → Odd k → ¬ (n+1).Prime →
  (∀ j : ℕ, (n+j+1).Prime →
    IsSquare ((j.factorial : ZMod (n+j+1))*((j.factorial : ZMod (n+j+1))+(-1)^(j+1)))) →
  let B := 2^(n.factorial.factorization 2-2)
  B^4 ≤ k → fourthCongruence n B k → n.factorial ≠ 4*(B*k-1)*(B*k)

theorem main : H1 → H2 → OMA.R_oeis_a232802_R1_H2_R1.H2 := by
  intro hOne hTwo n k hn hOdd
  dsimp only
  intro _ _ he
  let B := 2^(n.factorial.factorization 2-2)
  change n.factorial=4*(B*k-1)*(B*k) at he
  have hB : 0 < B := by dsimp [B]; positivity
  have hk : 0 < k := by obtain ⟨j,hj⟩ := hOdd; omega
  have hSquare := larger_side_square (Nat.mul_pos hB hk) he
  by_cases hn' : n < 2781
  · exact no_square_between (by omega) hn' hSquare
  have hN : 2781 ≤ n := by omega
  have hLarge : B^4 ≤ k := by
    by_contra! hSmall
    exact (not_lt_of_ge (factorial_lower hN)) (subquartic_upper (by omega) hB hk rfl hSmall he)
  have hFourth := fourth_inverse hB hk he
  have hShift (j : ℕ) (hp : (n+j+1).Prime) :
      IsSquare ((j.factorial : ZMod (n+j+1))*((j.factorial : ZMod (n+j+1))+(-1)^(j+1))) := by
    letI : Fact (n+j+1).Prime := ⟨hp⟩
    exact shifted_prime_filter (k := j) rfl hSquare
  by_cases hp : (n+1).Prime
  · exact hOne n k hN hOdd hp (wilson_prime_condition hp hSquare) hShift hLarge hFourth he
  · exact hTwo n k hN hOdd hp hShift hLarge hFourth he

end OMA.R_oeis_a232802_R1_H2_R1_H2_R2
